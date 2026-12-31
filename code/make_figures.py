#!/usr/bin/env python3
"""Generate publication-quality figures for the grounded C4 + P1 tadpole minimax paper.

Pure NumPy/mpmath/Matplotlib (no SciPy).
"""
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches
import mpmath as mp
import numpy as np

mp.mp.dps = 30

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.linewidth": 0.9,
    "lines.linewidth": 1.8,
})


def build_L0():
    return np.array([
        [3.0, -1.0, 0.0, -1.0, -1.0],
        [-1.0, 2.0, -1.0, 0.0, 0.0],
        [0.0, -1.0, 2.0, -1.0, 0.0],
        [-1.0, 0.0, -1.0, 2.0, 0.0],
        [-1.0, 0.0, 0.0, 0.0, 2.0],
    ], dtype=np.float64)


def exact_F(q):
    return (1.0 / q + 2.0 / (q + 2.0) + 1.0 / (q + 4.0)) / 4.0


def bisect_root(fn, a, b, tol=1e-13):
    fa, fb = fn(a), fn(b)
    for _ in range(90):
        mid = 0.5 * (a + b)
        fm = fn(mid)
        if abs(fm) < tol or (b - a) < tol:
            return mid
        if fa * fm <= 0:
            b, fb = mid, fm
        else:
            a, fa = mid, fm
    return 0.5 * (a + b)


Q0 = bisect_root(lambda q: exact_F(q) - 2.0 / 3.0, 0.4, 0.8)
M1 = 0.125
M2 = 1.5
M3 = 4.0 * Q0 - 0.5


def solve_M(M_val):
    if M_val <= M1:
        w = np.array([0.0, 0.0, M_val, 0.0, 0.0])
        S = 3.0 / (1.0 + 3.0 * M_val)
        p = np.array([0.0, 0.0, (1.0 + 3.0 * M_val) ** 2 / 9.0, 0.0, 0.0])
        phase = 1
    elif M_val <= M2:
        a, b, c = 15.0, 22.0 - 5.0 * M_val, 1.0 - 8.0 * M_val
        x = (-b + np.sqrt(b * b - 4.0 * a * c)) / (2.0 * a)
        y = (x + 1.0) * (5.0 * x + 1.0) / (5.0 * x + 8.0)
        w = np.array([0.0, x, y, x, 0.0])
        S = (5.0 * x + 6.0) * (5.0 * x + 8.0) / ((x + 2.0) * (5.0 * x + 1.0) * (5.0 * x + 11.0))
        D2 = 625.0 * x ** 4 + 3500.0 * x ** 3 + 8025.0 * x ** 2 + 9460.0 * x + 4748.0
        num_com = (x + 2.0) ** 2 * (5.0 * x + 1.0) ** 2 * (5.0 * x + 11.0) ** 2
        p1 = num_com / D2
        p2 = num_com * (25.0 * x ** 2 + 80.0 * x + 43.0) / ((5.0 * x + 8.0) ** 2 * D2)
        p = np.array([0.0, p1, p2, p1, 0.0])
        phase = 2
    elif M_val <= M3:
        q = (M_val + 0.5) / 4.0
        z = q - 0.5
        w = np.array([z, q, q, q, 0.0])
        S = exact_F(q)
        SK = (q ** 4 + 8.0 * q ** 3 + 22.0 * q ** 2 + 24.0 * q + 16.0) / (
            q ** 2 * (q + 2.0) ** 2 * (q + 4.0) ** 2
        )
        p_cyc = 1.0 / SK
        p = np.array([p_cyc, p_cyc, p_cyc, p_cyc, 0.0])
        phase = 3
    else:
        def resid(q):
            Fq = exact_F(q)
            h = (1.0 + np.sqrt(1.0 + 4.0 * Fq * Fq)) / (2.0 * Fq)
            return 4.0 * q - 3.0 + h + 1.0 / h - M_val
        q = bisect_root(resid, Q0, max(Q0 + 0.5, M_val / 3.0 + 1.0))
        Fq = exact_F(q)
        h = (1.0 + np.sqrt(1.0 + 4.0 * Fq * Fq)) / (2.0 * Fq)
        z = q - 1.0 + 1.0 / h
        w = np.array([z, q, q, q, h - 2.0])
        S = Fq
        SK = (q ** 4 + 8.0 * q ** 3 + 22.0 * q ** 2 + 24.0 * q + 16.0) / (
            q ** 2 * (q + 2.0) ** 2 * (q + 4.0) ** 2
        )
        p1 = 1.0 / SK
        p4 = (h ** 2 - 1.0) ** 2 / (h ** 2 + 1.0)
        p0 = p1 - p4 / (h ** 2)
        p = np.array([p0, p1, p1, p1, p4])
        phase = 4

    L0 = build_L0()
    G = np.linalg.inv(L0 + np.diag(w))
    Kp = (G ** 2) @ p
    return phase, w, S, np.diag(G), Kp


def make_fig1(fig_dir):
    Ms = np.concatenate([
        np.linspace(0.0, M1, 60, endpoint=False),
        np.linspace(M1, M2, 160, endpoint=False),
        np.linspace(M2, M3, 80, endpoint=False),
        np.linspace(M3, 3.0, 140),
    ])
    L0 = build_L0()
    Ss, Sunif, Ws = [], [], []
    for M in Ms:
        _, w, S, _, _ = solve_M(M)
        Ss.append(S)
        Ws.append(w)
        G_u = np.linalg.inv(L0 + (M / 5.0) * np.eye(5))
        Sunif.append(np.max(np.diag(G_u)))
    Ss = np.array(Ss)
    Sunif = np.array(Sunif)
    Ws = np.array(Ws)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3), dpi=200)

    # Left: S*(M) vs uniform
    ax1.axvspan(0.0, M1, color="#f4a261", alpha=0.14)
    ax1.axvspan(M1, M2, color="#2a9d8f", alpha=0.10)
    ax1.axvspan(M2, M3, color="#457b9d", alpha=0.12)
    ax1.axvspan(M3, 3.0, color="#8d99ae", alpha=0.12)

    for xv in (M1, M2, M3):
        ax1.axvline(xv, color="#555555", linestyle=":", linewidth=0.9)

    ax1.plot(Ms, Sunif, color="#7f8c8d", linestyle="--", linewidth=1.6, label=r"Uniform $w_v = M/5$")
    ax1.plot(Ms, Ss, color="#1d3557", linewidth=2.2, label=r"Optimal minimax $S^*(M)$")

    # Switch markers
    pts = [(M1, 24.0 / 11.0, r"$M_1=\frac{1}{8}$"), (M2, 34.0 / 45.0, r"$M_2=\frac{3}{2}$"), (M3, 2.0 / 3.0, r"$M_3$")]
    ax1.scatter([p[0] for p in pts], [p[1] for p in pts], color="#d62828", zorder=5, s=26)

    ax1.annotate(r"$M_1=\frac{1}{8},\ S^*=\frac{24}{11}$", xy=(M1, 24.0 / 11.0), xytext=(0.36, 2.38),
                 arrowprops=dict(arrowstyle="->", color="#444444", lw=0.8), fontsize=8.0)
    ax1.annotate(r"$M_2=\frac{3}{2},\ S^*=\frac{34}{45}$", xy=(M2, 34.0 / 45.0), xytext=(0.82, 0.42),
                 arrowprops=dict(arrowstyle="->", color="#444444", lw=0.8), fontsize=8.0)
    ax1.annotate(r"$M_3 \approx 1.883,\ S^*=\frac{2}{3}$", xy=(M3, 2.0 / 3.0), xytext=(1.96, 0.42),
                 arrowprops=dict(arrowstyle="->", color="#444444", lw=0.8), fontsize=8.0)

    ax1.set_xlim(0.0, 3.0)
    ax1.set_ylim(0.25, 3.55)
    ax1.set_xlabel(r"Total potential budget $M$")
    ax1.set_ylabel(r"Worst diagonal Green's value $\max_v G_{vv}$")
    ax1.set_title("(a) Optimal Four-Phase Curve vs. Uniform Allocation")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.95, edgecolor="#cccccc")

    # Right: optimal potentials w_v*(M)
    for xv in (M1, M2, M3):
        ax2.axvline(xv, color="#555555", linestyle=":", linewidth=0.9)

    ax2.plot(Ms, Ws[:, 2], color="#2a9d8f", linewidth=2.1, label=r"$w_2^*$ (antipodal)")
    ax2.plot(Ms, Ws[:, 1], color="#1d3557", linewidth=2.0, label=r"$w_1^* = w_3^*$ (cycle flank)")
    ax2.plot(Ms, Ws[:, 0], color="#d62828", linestyle="-.", linewidth=1.9, label=r"$w_0^*$ (junction)")
    ax2.plot(Ms, Ws[:, 4], color="#e76f51", linestyle="--", linewidth=1.9, label=r"$w_4^*$ (grounded stem)")

    ax2.text(0.06, 0.90, "P1", fontsize=8.2, ha="center", color="#444444")
    ax2.text(0.80, 0.90, "P2: {1,2,3}", fontsize=8.2, ha="center", color="#444444")
    ax2.text(1.69, 0.90, "P3", fontsize=8.2, ha="center", color="#444444")
    ax2.text(2.45, 0.90, "P4: {0,1,2,3,4}", fontsize=8.2, ha="center", color="#444444")

    ax2.set_xlim(0.0, 3.0)
    ax2.set_ylim(-0.04, 1.38)
    ax2.set_xlabel(r"Total potential budget $M$")
    ax2.set_ylabel(r"Optimal vertex potentials $w_v^*(M)$")
    ax2.set_title("(b) Progressive Water-Filling Activation Schedule")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.95, edgecolor="#cccccc")

    fig.tight_layout(w_pad=2.2)
    out = os.path.join(fig_dir, "fig1_four_phase_curve.png")
    fig.savefig(out, dpi=200)
    plt.close(fig)
    print(f"Saved {out}")


def make_fig2(fig_dir):
    # Sample strictly inside each open phase to show smooth curve branches cleanly
    M_p1 = np.linspace(0.0, M1 - 1e-4, 50)
    M_p2 = np.linspace(M1 + 1e-4, M2 - 1e-4, 120)
    M_p3 = np.linspace(M2 + 1e-4, M3 - 1e-4, 60)
    M_p4 = np.linspace(M3 + 1e-4, 3.0, 100)
    segs = [M_p1, M_p2, M_p3, M_p4]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3), dpi=200)

    Ms_all = np.concatenate(segs)
    diags = np.array([solve_M(m)[3] for m in Ms_all])
    for xv in (M1, M2, M3):
        ax1.axvline(xv, color="#555555", linestyle=":", linewidth=0.9)
        ax2.axvline(xv, color="#555555", linestyle=":", linewidth=0.9)

    ax1.plot(Ms_all, diags[:, 2], color="#2a9d8f", linewidth=2.2, label=r"$G_{22}$ (antipodal)")
    ax1.plot(Ms_all, diags[:, 1], color="#1d3557", linestyle="--", linewidth=1.9, label=r"$G_{11}=G_{33}$ (flank)")
    ax1.plot(Ms_all, diags[:, 0], color="#d62828", linestyle="-.", linewidth=1.8, label=r"$G_{00}$ (junction)")
    ax1.plot(Ms_all, diags[:, 4], color="#e76f51", linestyle=":", linewidth=2.0, label=r"$G_{44}$ (stem)")
    ax1.set_xlim(0.0, 3.0)
    ax1.set_ylim(0.35, 3.45)
    ax1.set_xlabel(r"Total potential budget $M$")
    ax1.set_ylabel(r"Diagonal Green's values $G_{vv}(w^*(M))$")
    ax1.set_title("(a) Progressive Equalization of Diagonal Green's Entries")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.95, edgecolor="#cccccc")

    # Right: Hadamard-square KKT dual scores (Kp)_i per segment (avoid connecting jumps vertically)
    styles = [
        (2, "#2a9d8f", "-", r"$(Kp)_2$ (always active)"),
        (1, "#1d3557", "--", r"$(Kp)_1 = (Kp)_3$"),
        (0, "#d62828", "-.", r"$(Kp)_0$ (junction)"),
        (4, "#e76f51", ":", r"$(Kp)_4$ (stem)"),
    ]
    ax2.axhspan(0.0, 1.0, color="#2a9d8f", alpha=0.07)
    ax2.axhline(1.0, color="#222222", linestyle="-", linewidth=1.0, alpha=0.6)

    for seg_idx, seg in enumerate(segs):
        kps = np.array([solve_M(m)[4] for m in seg])
        for v_idx, col, ls, lbl in styles:
            ax2.plot(seg, kps[:, v_idx], color=col, linestyle=ls, linewidth=2.0,
                     label=lbl if seg_idx == 0 else None)

    ax2.text(0.80, 1.06, r"Dual feasibility ceiling $(Kp)_i \leq 1$", fontsize=8.2, ha="center", color="#333333")
    ax2.set_xlim(0.0, 3.0)
    ax2.set_ylim(0.0, 1.38)
    ax2.set_xlabel(r"Total potential budget $M$")
    ax2.set_ylabel(r"Hadamard-square dual score $(K p^*)_i$")
    ax2.set_title(r"(b) Hadamard-Square KKT Dual Scores $K_{AA} p_A^* = 1$")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.95, edgecolor="#cccccc")

    fig.tight_layout(w_pad=2.2)
    out = os.path.join(fig_dir, "fig2_diagonal_and_dual.png")
    fig.savefig(out, dpi=200)
    plt.close(fig)
    print(f"Saved {out}")


def make_fig3(fig_dir):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.2), dpi=200)

    # Left: clean graph schematic of C4 + P1 grounded tadpole
    ax1.set_xlim(-1.6, 3.3)
    ax1.set_ylim(-1.45, 1.45)
    ax1.axis("off")
    ax1.set_title(r"(a) Grounded $C_4 + P_1$ Tadpole & Activation Order")

    pos = {
        2: (-1.0, 0.0),
        1: (-0.15, 0.85),
        3: (-0.15, -0.85),
        0: (0.7, 0.0),
        4: (1.8, 0.0),
        "g": (2.8, 0.0),
    }
    edges = [(2, 1), (1, 0), (0, 3), (3, 2), (0, 4)]
    for u, v in edges:
        x0, y0 = pos[u]
        x1, y1 = pos[v]
        ax1.plot([x0, x1], [y0, y1], color="#333333", linewidth=1.8, zorder=1)
    # Grounding edge dashed
    ax1.plot([pos[4][0], pos["g"][0]], [pos[4][1], pos["g"][1]], color="#d62828", linestyle="--", linewidth=1.8, zorder=1)

    node_colors = {2: "#2a9d8f", 1: "#1d3557", 3: "#1d3557", 0: "#d62828", 4: "#e76f51"}
    for idx in [0, 1, 2, 3, 4]:
        cx, cy = pos[idx]
        circ = patches.Circle((cx, cy), 0.22, facecolor=node_colors[idx], edgecolor="#111111", linewidth=1.2, zorder=3)
        ax1.add_patch(circ)
        ax1.text(cx, cy, str(idx), color="white", fontsize=10, fontweight="bold", ha="center", va="center", zorder=4)

    # Ground symbol at "g"
    gx, gy = pos["g"]
    sq = patches.Rectangle((gx - 0.16, gy - 0.16), 0.32, 0.32, facecolor="#eeeeee", edgecolor="#d62828", linewidth=1.4, zorder=3)
    ax1.add_patch(sq)
    ax1.text(gx, gy, r"$\partial$", color="#d62828", fontsize=10, fontweight="bold", ha="center", va="center", zorder=4)

    ax1.text(-1.0, -0.45, "Phase 1\n($M > 0$)", ha="center", va="top", fontsize=8.0, color="#2a9d8f")
    ax1.text(-0.15, 1.18, r"Phase 2 ($M > \frac{1}{8}$)", ha="center", va="bottom", fontsize=8.0, color="#1d3557")
    ax1.text(-0.15, -1.18, r"Phase 2 ($M > \frac{1}{8}$)", ha="center", va="top", fontsize=8.0, color="#1d3557")
    ax1.text(0.7, 0.42, "Phase 3\n" + r"($M > \frac{3}{2}$)", ha="center", va="bottom", fontsize=8.0, color="#d62828")
    ax1.text(1.8, 0.42, "Phase 4\n" + r"($M > M_3$)", ha="center", va="bottom", fontsize=8.0, color="#e76f51")
    ax1.text(2.8, -0.35, "Dirichlet\nground", ha="center", va="top", fontsize=8.0, color="#d62828")

    # Right: Empirical strict convexity & uniqueness gap scatter across 4 phases
    L0 = build_L0()
    rng = np.random.default_rng(12345)
    sample_specs = [
        (0.08, "#2a9d8f", "o", r"Phase 1 ($M=0.08$)"),
        (0.80, "#1d3557", "s", r"Phase 2 ($M=0.80$)"),
        (1.70, "#d62828", "^", r"Phase 3 ($M=1.70$)"),
        (2.50, "#e76f51", "D", r"Phase 4 ($M=2.50$)"),
    ]
    for M_val, col, mk, lbl in sample_specs:
        _, w_star, S_star, _, _ = solve_M(M_val)
        xs, ys = [], []
        for k in range(250):
            if k < 120:
                w = rng.dirichlet(np.ones(5)) * M_val
            else:
                pert = rng.normal(0.0, 0.08 * M_val, size=5)
                w = np.maximum(0.0, w_star + pert)
                w = w / np.sum(w) * M_val
            d2 = np.sum((w - w_star) ** 2)
            if d2 < 1e-10:
                continue
            H = np.linalg.inv(L0 + np.diag(w))
            gap = np.max(np.diag(H)) - S_star
            xs.append(d2)
            ys.append(gap)
        ax2.scatter(xs, ys, color=col, marker=mk, s=14, alpha=0.65, label=lbl)

    # Reference quadratic slope line placed below the cloud
    xref = np.logspace(-5, 1, 50)
    ax2.plot(xref, 0.004 * xref, color="#333333", linestyle="--", linewidth=1.3, label=r"Empirical reference $4\times 10^{-3}\|w-w^*\|_2^2$")

    ax2.set_xscale("log")
    ax2.set_yscale("log")
    ax2.set_xlim(1e-5, 2e1)
    ax2.set_ylim(1e-8, 3e1)
    ax2.set_xlabel(r"Squared perturbation $\|w - w^*(M)\|_2^2$")
    ax2.set_ylabel(r"Excess objective $\max_v G_{vv}(w) - S^*(M)$")
    ax2.set_title("(b) Strict Uniqueness Margin Across All Four Phases")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.95, edgecolor="#cccccc", fontsize=7.6)

    fig.tight_layout(w_pad=2.0)
    out = os.path.join(fig_dir, "fig3_tadpole_and_convexity.png")
    fig.savefig(out, dpi=200)
    plt.close(fig)
    print(f"Saved {out}")


if __name__ == "__main__":
    base_dir = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    fig_dir = os.path.join(base_dir, "figures")
    os.makedirs(fig_dir, exist_ok=True)
    make_fig1(fig_dir)
    make_fig2(fig_dir)
    make_fig3(fig_dir)
