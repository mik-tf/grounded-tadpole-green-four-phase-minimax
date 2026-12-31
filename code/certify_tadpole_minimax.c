/*
 * Zero-libm exact-rational C99 certifier for the four-phase water-filling
 * minimax theorem on the grounded C4 + P1 tadpole graph.
 *
 * Uses checked __int128 rational arithmetic (no libm, no floating-point FMA).
 * Supports --selftest (MT-424 paired control + sabotaged mutant rejection).
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef __int128 i128;
typedef __uint128_t u128;

typedef struct {
    i128 n;
    i128 d; /* always > 0 */
} rat_t;

static i128 i128_max_val(void) {
    return (i128)(((__uint128_t)1 << 127) - 1);
}

static i128 i128_min_val(void) {
    return -i128_max_val() - 1;
}

static u128 i128_uabs(i128 x) {
    return x < 0 ? (u128)(-(x + 1)) + 1 : (u128)x;
}

static u128 u128_gcd(u128 a, u128 b) {
    while (b != 0) {
        u128 r = a % b;
        a = b;
        b = r;
    }
    return a == 0 ? 1 : a;
}

static i128 i128_add_checked(i128 a, i128 b) {
    i128 hi = i128_max_val();
    i128 lo = i128_min_val();
    if ((b > 0 && a > hi - b) || (b < 0 && a < lo - b)) {
        fprintf(stderr, "FATAL: signed i128 addition overflow\n");
        exit(3);
    }
    return a + b;
}

static i128 i128_mul_checked(i128 a, i128 b) {
    if (a == 0 || b == 0) return 0;
    i128 hi = i128_max_val();
    i128 lo = i128_min_val();
    if (a == lo || b == lo) {
        if (a == 1) return b;
        if (b == 1) return a;
        fprintf(stderr, "FATAL: signed i128 multiplication overflow (min)\n");
        exit(3);
    }
    i128 aa = a < 0 ? -a : a;
    i128 bb = b < 0 ? -b : b;
    if (aa > hi / bb) {
        fprintf(stderr, "FATAL: signed i128 multiplication overflow\n");
        exit(3);
    }
    return a * b;
}

static rat_t rat_norm(i128 n, i128 d) {
    if (d == 0) {
        fprintf(stderr, "FATAL: division by zero in rat_norm\n");
        exit(2);
    }
    if (n == i128_min_val() || d == i128_min_val()) {
        fprintf(stderr, "FATAL: INT128_MIN overflow in rat_norm\n");
        exit(3);
    }
    if (d < 0) {
        n = -n;
        d = -d;
    }
    if (n == 0) return (rat_t){0, 1};
    u128 g = u128_gcd(i128_uabs(n), i128_uabs(d));
    n /= (i128)g;
    d /= (i128)g;
    i128 limit = ((i128)1 << 110);
    if (i128_uabs(n) > (u128)limit || d > limit) {
        fprintf(stderr, "FATAL: rational overflow guard triggered in rat_norm\n");
        exit(3);
    }
    return (rat_t){n, d};
}

static rat_t r_int(int64_t a) { return (rat_t){(i128)a, 1}; }
static rat_t r_mk(int64_t n, int64_t d) { return rat_norm((i128)n, (i128)d); }

static rat_t r_add(rat_t a, rat_t b) {
    u128 g = u128_gcd(i128_uabs(a.d), i128_uabs(b.d));
    i128 da = a.d / (i128)g;
    i128 db = b.d / (i128)g;
    i128 t1 = i128_mul_checked(a.n, db);
    i128 t2 = i128_mul_checked(b.n, da);
    return rat_norm(i128_add_checked(t1, t2), i128_mul_checked(a.d, db));
}

static rat_t r_sub(rat_t a, rat_t b) {
    if (b.n == i128_min_val()) {
        fprintf(stderr, "FATAL: negation overflow in r_sub\n");
        exit(3);
    }
    return r_add(a, (rat_t){-b.n, b.d});
}

static rat_t r_mul(rat_t a, rat_t b) {
    u128 g1 = u128_gcd(i128_uabs(a.n), i128_uabs(b.d));
    u128 g2 = u128_gcd(i128_uabs(b.n), i128_uabs(a.d));
    return rat_norm(i128_mul_checked(a.n / (i128)g1, b.n / (i128)g2),
                    i128_mul_checked(a.d / (i128)g2, b.d / (i128)g1));
}

static rat_t r_div(rat_t a, rat_t b) {
    return r_mul(a, rat_norm(b.d, b.n));
}

static int r_cmp(rat_t a, rat_t b) {
    rat_t d = r_sub(a, b);
    return (d.n > 0) - (d.n < 0);
}

static int r_eq(rat_t a, rat_t b) { return a.n == b.n && a.d == b.d; }

/* Build 5x5 tadpole matrix L(z, x, y, h) and verify L * G == I_5 */
static void build_L(rat_t L[5][5], rat_t z, rat_t x, rat_t y, rat_t h) {
    for (int i = 0; i < 5; i++)
        for (int j = 0; j < 5; j++) L[i][j] = r_int(0);
    L[0][0] = r_add(r_int(3), z);
    L[1][1] = r_add(r_int(2), x);
    L[2][2] = r_add(r_int(2), y);
    L[3][3] = r_add(r_int(2), x);
    L[4][4] = h;
    L[0][1] = L[1][0] = r_int(-1);
    L[1][2] = L[2][1] = r_int(-1);
    L[2][3] = L[3][2] = r_int(-1);
    L[3][0] = L[0][3] = r_int(-1);
    L[0][4] = L[4][0] = r_int(-1);
}

/* Exact symbolic inverse G(z, x, y, h) for symmetric parameters */
static void eval_G_exact(rat_t G[5][5], rat_t z, rat_t x, rat_t y, rat_t h) {
    rat_t one = r_int(1), two = r_int(2), four = r_int(4);
    rat_t u = r_sub(r_add(z, one), r_div(one, h));
    /* D = u*x*y + 2*u*x + 2*u*y + 2*u + 2*x*y + 4*x + 2*y */
    rat_t xy = r_mul(x, y);
    rat_t D = r_mul(u, xy);
    D = r_add(D, r_mul(two, r_mul(u, x)));
    D = r_add(D, r_mul(two, r_mul(u, y)));
    D = r_add(D, r_mul(two, u));
    D = r_add(D, r_mul(two, xy));
    D = r_add(D, r_mul(four, x));
    D = r_add(D, r_mul(two, y));

    rat_t x2 = r_add(x, two);
    rat_t G00 = r_div(r_add(r_add(xy, r_mul(two, x)), r_add(r_mul(two, y), two)), D);
    rat_t G01 = r_div(r_add(y, two), D);
    rat_t G02 = r_div(two, D);
    rat_t G11_num = r_mul(u, xy);
    G11_num = r_add(G11_num, r_mul(two, r_mul(u, x)));
    G11_num = r_add(G11_num, r_mul(two, r_mul(u, y)));
    G11_num = r_add(G11_num, r_mul(r_int(3), u));
    G11_num = r_add(G11_num, r_mul(two, xy));
    G11_num = r_add(G11_num, r_mul(four, x));
    G11_num = r_add(G11_num, r_mul(r_int(3), y));
    G11_num = r_add(G11_num, four);
    rat_t G11 = r_div(G11_num, r_mul(x2, D));
    rat_t G12 = r_div(r_add(u, two), D);
    rat_t G13 = r_div(r_add(r_add(u, y), four), r_mul(x2, D));
    rat_t G22 = r_div(r_add(r_add(r_mul(u, x), r_mul(two, u)), r_add(r_mul(two, x), two)), D);

    G[0][0] = G00;
    G[0][1] = G[1][0] = G[0][3] = G[3][0] = G01;
    G[0][2] = G[2][0] = G02;
    G[1][1] = G[3][3] = G11;
    G[1][2] = G[2][1] = G[2][3] = G[3][2] = G12;
    G[1][3] = G[3][1] = G13;
    G[2][2] = G22;

    for (int j = 0; j < 4; j++) {
        rat_t val = r_div(G[0][j], h);
        G[4][j] = val;
        G[j][4] = val;
    }
    G[4][4] = r_add(r_div(one, h), r_div(G00, r_mul(h, h)));
}

static int verify_inverse(rat_t L[5][5], rat_t G[5][5]) {
    for (int i = 0; i < 5; i++) {
        for (int j = 0; j < 5; j++) {
            rat_t s = r_int(0);
            for (int k = 0; k < 5; k++) {
                s = r_add(s, r_mul(L[i][k], G[k][j]));
            }
            if (!r_eq(s, r_int(i == j ? 1 : 0))) return 0;
        }
    }
    return 1;
}

static void compute_Kp(rat_t G[5][5], rat_t p[5], rat_t Kp[5]) {
    for (int i = 0; i < 5; i++) {
        rat_t s = r_int(0);
        for (int j = 0; j < 5; j++) {
            s = r_add(s, r_mul(r_mul(G[i][j], G[i][j]), p[j]));
        }
        Kp[i] = s;
    }
}

typedef struct {
    int corrupt_m1;
    int corrupt_b2_y;
    int corrupt_b3_z;
    int corrupt_kkt_p;
    int corrupt_b4_p4;
} sabotage_t;

static int run_certificate(sabotage_t sab, int verbose) {
    /* 1. Phase 1 checks: M in {1/64, 1/32, 1/16, 3/32, 1/8} */
    rat_t m1_list[5] = {r_mk(1, 64), r_mk(1, 32), r_mk(1, 16), r_mk(3, 32), r_mk(1, 8)};
    if (sab.corrupt_m1) m1_list[4] = r_mk(1, 7); /* sabotaged switch M1 */

    for (int idx = 0; idx < 5; idx++) {
        rat_t M = m1_list[idx];
        rat_t L[5][5], G[5][5], p[5], Kp[5];
        build_L(L, r_int(0), r_int(0), M, r_int(2));
        eval_G_exact(G, r_int(0), r_int(0), M, r_int(2));
        if (!verify_inverse(L, G)) return 10;

        rat_t S1 = r_div(r_int(3), r_add(r_int(1), r_mul(r_int(3), M)));
        if (!r_eq(G[2][2], S1)) return 11;
        if (r_cmp(G[1][1], S1) > 0 || r_cmp(G[0][0], S1) > 0 || r_cmp(G[4][4], S1) > 0) return 12;

        rat_t t = r_add(r_int(1), r_mul(r_int(3), M));
        p[0] = p[1] = p[3] = p[4] = r_int(0);
        p[2] = r_div(r_mul(t, t), r_int(9));
        if (sab.corrupt_kkt_p) p[2] = r_add(p[2], r_mk(1, 10));
        compute_Kp(G, p, Kp);
        if (!r_eq(Kp[2], r_int(1))) return 13;
        for (int i = 0; i < 5; i++) {
            if (r_cmp(Kp[i], r_int(1)) > 0) return 14;
        }
    }
    if (verbose) printf("[OK] Phase 1: 5 exact rational checkpoints, tie at M1=1/8 (S*=24/11)\n");

    /* 2. Phase 2 checks: x in {0, 1/16, 1/8, 1/4, 3/8, 1/2} */
    rat_t x2_list[6] = {r_int(0), r_mk(1, 16), r_mk(1, 8), r_mk(1, 4), r_mk(3, 8), r_mk(1, 2)};
    for (int idx = 0; idx < 6; idx++) {
        rat_t x = x2_list[idx];
        rat_t y = r_div(r_mul(r_add(x, r_int(1)), r_add(r_mul(r_int(5), x), r_int(1))),
                        r_add(r_mul(r_int(5), x), r_int(8)));
        if (sab.corrupt_b2_y) y = r_add(y, r_mk(1, 20));
        rat_t L[5][5], G[5][5], p[5], Kp[5];
        build_L(L, r_int(0), x, y, r_int(2));
        eval_G_exact(G, r_int(0), x, y, r_int(2));
        if (!verify_inverse(L, G)) return 20;

        rat_t S2 = r_div(r_mul(r_add(r_mul(r_int(5), x), r_int(6)), r_add(r_mul(r_int(5), x), r_int(8))),
                         r_mul(r_add(x, r_int(2)),
                               r_mul(r_add(r_mul(r_int(5), x), r_int(1)), r_add(r_mul(r_int(5), x), r_int(11)))));
        if (!r_eq(G[1][1], S2) || !r_eq(G[2][2], S2) || !r_eq(G[3][3], S2)) return 21;
        if (r_cmp(G[0][0], S2) > 0 || r_cmp(G[4][4], S2) > 0) return 22;

        rat_t x2 = r_mul(x, x), x3 = r_mul(x2, x), x4 = r_mul(x3, x);
        rat_t D2 = r_add(r_mul(r_int(625), x4),
                   r_add(r_mul(r_int(3500), x3),
                   r_add(r_mul(r_int(8025), x2),
                   r_add(r_mul(r_int(9460), x), r_int(4748)))));
        rat_t f1 = r_add(x, r_int(2)), f2 = r_add(r_mul(r_int(5), x), r_int(1)), f3 = r_add(r_mul(r_int(5), x), r_int(11));
        rat_t num_com = r_mul(r_mul(f1, f1), r_mul(r_mul(f2, f2), r_mul(f3, f3)));
        rat_t f58 = r_add(r_mul(r_int(5), x), r_int(8));
        rat_t qpoly = r_add(r_mul(r_int(25), x2), r_add(r_mul(r_int(80), x), r_int(43)));
        p[0] = r_int(0);
        p[1] = p[3] = r_div(num_com, D2);
        p[2] = r_div(r_mul(num_com, qpoly), r_mul(r_mul(f58, f58), D2));
        p[4] = r_int(0);
        compute_Kp(G, p, Kp);
        if (!r_eq(Kp[1], r_int(1)) || !r_eq(Kp[2], r_int(1)) || !r_eq(Kp[3], r_int(1))) return 23;
        if (r_cmp(Kp[0], r_int(1)) >= 0 || r_cmp(Kp[4], r_int(1)) >= 0) return 24;
    }
    if (verbose) printf("[OK] Phase 2: 6 exact rational checkpoints, ties at M1=1/8 (24/11) and M2=3/2 (34/45)\n");

    /* 3. Phase 3 checks: q in {1/2, 11/20, 29/50, 595/1000} */
    rat_t q3_list[4] = {r_mk(1, 2), r_mk(11, 20), r_mk(29, 50), r_mk(595, 1000)};
    for (int idx = 0; idx < 4; idx++) {
        rat_t q = q3_list[idx];
        rat_t z = r_sub(q, r_mk(1, 2));
        if (sab.corrupt_b3_z) z = r_sub(q, r_mk(1, 3));
        rat_t L[5][5], G[5][5], p[5], Kp[5];
        build_L(L, z, q, q, r_int(2));
        eval_G_exact(G, z, q, q, r_int(2));
        if (!verify_inverse(L, G)) return 30;

        rat_t Fq = r_div(r_add(r_div(r_int(1), q),
                         r_add(r_div(r_int(2), r_add(q, r_int(2))),
                               r_div(r_int(1), r_add(q, r_int(4))))), r_int(4));
        for (int i = 0; i < 4; i++) {
            if (!r_eq(G[i][i], Fq)) return 31;
        }
        if (r_cmp(G[4][4], Fq) > 0) return 32;

        rat_t q2 = r_mul(q, q), q3 = r_mul(q2, q), q4 = r_mul(q3, q);
        rat_t d1 = r_add(q, r_int(2)), d2 = r_add(q, r_int(4));
        rat_t SK_num = r_add(q4, r_add(r_mul(r_int(8), q3), r_add(r_mul(r_int(22), q2), r_add(r_mul(r_int(24), q), r_int(16)))));
        rat_t SK_den = r_mul(q2, r_mul(r_mul(d1, d1), r_mul(d2, d2)));
        rat_t p_cyc = r_div(SK_den, SK_num);
        p[0] = p[1] = p[2] = p[3] = p_cyc;
        p[4] = r_int(0);
        compute_Kp(G, p, Kp);
        for (int i = 0; i < 4; i++) {
            if (!r_eq(Kp[i], r_int(1))) return 33;
        }
        if (!r_eq(Kp[4], r_mk(1, 4))) return 34;
    }

    /* Certify exact rational bracket of q0 (where 2*q^3 + 9*q^2 + 4*q - 6 == 0) */
    rat_t ql = r_mk(595741251LL, 1000000000LL);
    rat_t qr = r_mk(595741252LL, 1000000000LL);
    rat_t pl = r_sub(r_add(r_mul(r_int(2), r_mul(ql, r_mul(ql, ql))),
                     r_add(r_mul(r_int(9), r_mul(ql, ql)), r_mul(r_int(4), ql))), r_int(6));
    rat_t pr = r_sub(r_add(r_mul(r_int(2), r_mul(qr, r_mul(qr, qr))),
                     r_add(r_mul(r_int(9), r_mul(qr, qr)), r_mul(r_int(4), qr))), r_int(6));
    if (!(r_cmp(pl, r_int(0)) < 0 && r_cmp(pr, r_int(0)) > 0)) return 35;
    if (verbose) printf("[OK] Phase 3: 4 checkpoints + rational q0 bracket [0.595741251, 0.595741252]\n");

    /* Cross-branch exact endpoint tie check at M1=1/8 and M2=3/2 */
    {
        rat_t G1_m1[5][5], G2_m1[5][5], G2_m2[5][5], G3_m2[5][5];
        eval_G_exact(G1_m1, r_int(0), r_int(0), r_mk(1, 8), r_int(2));
        eval_G_exact(G2_m1, r_int(0), r_int(0), r_mk(1, 8), r_int(2));
        eval_G_exact(G2_m2, r_int(0), r_mk(1, 2), r_mk(1, 2), r_int(2));
        eval_G_exact(G3_m2, r_int(0), r_mk(1, 2), r_mk(1, 2), r_int(2));
        if (!r_eq(G1_m1[2][2], r_mk(24, 11)) || !r_eq(G2_m1[1][1], r_mk(24, 11))) return 36;
        if (!r_eq(G2_m2[1][1], r_mk(34, 45)) || !r_eq(G3_m2[0][0], r_mk(34, 45))) return 37;
    }

    /* 4. Phase 4 checks: exact rational inverse + 14-step bisected h for q in {3/5, 3/4, 1, 2} */
    rat_t q4_list[4] = {r_mk(3, 5), r_mk(3, 4), r_int(1), r_int(2)};
    rat_t tol = r_mk(1, 1600); /* 6.25e-4 certified rational bracket with 14-step bisection */
    for (int idx = 0; idx < 4; idx++) {
        rat_t q = q4_list[idx];
        rat_t Fq = r_div(r_add(r_div(r_int(1), q),
                         r_add(r_div(r_int(2), r_add(q, r_int(2))),
                               r_div(r_int(1), r_add(q, r_int(4))))), r_int(4));
        /* Bisect h on [2, 10] solving Fq*h^2 - h - Fq = 0 with 14 bisections */
        rat_t lo = r_int(2), hi = r_int(10);
        for (int b = 0; b < 14; b++) {
            rat_t mid = r_div(r_add(lo, hi), r_int(2));
            rat_t val = r_sub(r_sub(r_mul(Fq, r_mul(mid, mid)), mid), Fq);
            if (r_cmp(val, r_int(0)) < 0) lo = mid; else hi = mid;
        }
        /* Verify sign-change bracket [lo, hi] around exact Fq*h^2 - h - Fq = 0 */
        rat_t vlo = r_sub(r_sub(r_mul(Fq, r_mul(lo, lo)), lo), Fq);
        rat_t vhi = r_sub(r_sub(r_mul(Fq, r_mul(hi, hi)), hi), Fq);
        if (!(r_cmp(vlo, r_int(0)) <= 0 && r_cmp(vhi, r_int(0)) >= 0)) return 45;

        /* Use midpoint h_mid (exact rational) for exact L*G = I5 and check |G44 - Fq| < tol, |Kp_i - 1| < tol */
        rat_t h = r_div(r_add(lo, hi), r_int(2));
        rat_t z = r_add(r_sub(q, r_int(1)), r_div(r_int(1), h));
        rat_t L[5][5], G[5][5], p[5], Kp[5];
        build_L(L, z, q, q, h);
        eval_G_exact(G, z, q, q, h);
        if (!verify_inverse(L, G)) return 40;
        for (int i = 0; i < 4; i++) {
            if (!r_eq(G[i][i], Fq)) return 41;
        }
        rat_t diff44 = r_sub(G[4][4], Fq);
        if (diff44.n < 0) diff44.n = -diff44.n;
        if (r_cmp(diff44, tol) >= 0) return 42;

        rat_t q2 = r_mul(q, q), q3 = r_mul(q2, q), q4 = r_mul(q3, q);
        rat_t d1 = r_add(q, r_int(2)), d2 = r_add(q, r_int(4));
        rat_t SK_num = r_add(q4, r_add(r_mul(r_int(8), q3), r_add(r_mul(r_int(22), q2), r_add(r_mul(r_int(24), q), r_int(16)))));
        rat_t SK_den = r_mul(q2, r_mul(r_mul(d1, d1), r_mul(d2, d2)));
        rat_t p1 = r_div(SK_den, SK_num);
        rat_t h2 = r_mul(h, h);
        rat_t hm1 = r_sub(h2, r_int(1));
        rat_t p4 = r_div(r_mul(hm1, hm1), r_add(h2, r_int(1)));
        if (sab.corrupt_b4_p4) p4 = r_add(p4, r_mk(1, 10));
        rat_t p0 = r_sub(p1, r_div(p4, h2));
        if (r_cmp(p0, r_int(0)) <= 0 || r_cmp(p1, r_int(0)) <= 0 || r_cmp(p4, r_int(0)) <= 0) return 43;
        p[0] = p0; p[1] = p[2] = p[3] = p1; p[4] = p4;
        compute_Kp(G, p, Kp);
        for (int i = 0; i < 5; i++) {
            rat_t err = r_sub(Kp[i], r_int(1));
            if (err.n < 0) err.n = -err.n;
            if (r_cmp(err, tol) >= 0) return 44;
        }
    }
    if (verbose) printf("[OK] Phase 4: 4 rational-q + 14-step bisected-h checkpoints (|G44-F(q)| < 6.25e-4, |Kp-1| < 6.25e-4, p>0)\n");
    return 0;
}

static int run_selftest(void) {
    sabotage_t control_clean = {0, 0, 0, 0, 0};
    int rc_control = run_certificate(control_clean, 0);
    if (rc_control != 0) {
        fprintf(stderr, "FAIL: unsabotaged control failed with code %d\n", rc_control);
        return 1;
    }
    printf("[SELFTEST] Unsabotaged control: PASS (exit 0)\n");

    sabotage_t mutants[5] = {
        {1, 0, 0, 0, 0},
        {0, 1, 0, 0, 0},
        {0, 0, 1, 0, 0},
        {0, 0, 0, 1, 0},
        {0, 0, 0, 0, 1},
    };
    const char *names[5] = {
        "corrupt_m1_switch",
        "corrupt_branch2_y",
        "corrupt_branch3_z",
        "corrupt_kkt_multiplier",
        "corrupt_branch4_p4",
    };
    for (int m = 0; m < 5; m++) {
        int rc_mut = run_certificate(mutants[m], 0);
        if (rc_mut == 0) {
            fprintf(stderr, "FAIL: sabotaged mutant %s was NOT rejected\n", names[m]);
            return 2;
        }
        printf("[SELFTEST] Sabotaged mutant %-24s -> REJECTED (code %d)\n", names[m], rc_mut);
    }
    printf("[SELFTEST] Control PASS and all 5 sabotaged mutants REJECTED.\n");
    return 0;
}

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "--selftest") == 0) {
        return run_selftest();
    }
    sabotage_t clean = {0, 0, 0, 0, 0};
    int rc = run_certificate(clean, 1);
    if (rc != 0) {
        fprintf(stderr, "Certificate failed with code %d\n", rc);
        return rc;
    }
    printf("ALL C99 EXACT RATIONAL CHECKS PASSED.\n");
    return 0;
}
