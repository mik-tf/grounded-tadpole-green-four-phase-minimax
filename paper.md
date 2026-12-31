---
title: "Exact Four-Phase Water-Filling Minimax of the Grounded Laplacian Green Diagonal on the Tadpole Graph"
description: "We compute the exact piecewise-algebraic minimax curve S*(M) minimizing max_v ((L0 + diag(w))^{-1})_{vv} over nonnegative potentials sum w_v = M on the grounded C4+P1 tadpole graph. The unique symmetric minimizer traverses four exact phases separated at M1 = 1/8, M2 = 3/2, and M3 = 4 q0 - 1/2, certified globally via Hadamard-square KKT multipliers."
author: "Michaël Perreault"
date: "2026-12-31"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header-includes:
  - \usepackage{float}
  - \floatplacement{figure}{H}
header_title: "Four-phase minimax on the grounded tadpole"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** Let $L_0$ be the $5 \times 5$ grounded graph Laplacian on the unicyclic tadpole graph $C_4 + P_1$, consisting of the four-cycle $0$-$1$-$2$-$3$-$0$ attached at vertex $0$ to a stem vertex $4$ grounded by a unit edge to a Dirichlet boundary vertex. For every potential budget $M > 0$, consider the minimax Green diagonal problem $S^*(M) := \min_{w \ge 0,\, \sum_{v=0}^4 w_v = M} \max_{0 \le v \le 4} ((L_0 + \mathrm{diag}(w))^{-1})_{vv}$. We prove that across the entire positive half-line $M \in (0, \infty)$, the minimizer $w^*(M) = (z, x, y, x, h - 2)$ is strictly unique, preserves the cycle reflection $1 \leftrightarrow 3$, and traverses four exact piecewise-algebraic phases separated by exact critical budgets $M_1 = 1/8$, $M_2 = 3/2$, and $M_3 = 4 q_0 - 1/2 \approx 1.882965$, where $q_0 \approx 0.595741$ is the unique positive root of $2 q_0^3 + 9 q_0^2 + 4 q_0 - 6 = 0$. The active maximum set grows strictly at the three transitions, equalizing over $\{2\}$ on $(0, M_1)$, $\{1,2,3\}$ on $[M_1, M_2)$, $\{0,1,2,3\}$ on $[M_2, M_3)$, and $\{0,1,2,3,4\}$ on $[M_3, \infty)$. This trajectory contrasts sharply with grounded symmetric trees, where cycle-free factorization yields exponential Green kernels across the upper regime. Global optimality and strict uniqueness are proved via the exact matrix resolvent remainder identity and explicit nonnegative dual multipliers for the Hadamard-square kernel $K_{ij} = G_{ij}^2$, and all seven core algebraic and phase-uniqueness theorems are formally verified in Lean 4 alongside a C99 rational certifier and 50-digit numerical checks.

**Keywords.** Grounded Laplacian, Green's function, minimax optimization, $M$-matrices, Hadamard square, water-filling, tadpole graph, Lean 4 formalization.

**MSC 2020.** 05C50 (primary); 15B48, 90C47, 90C46 (secondary).

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25822636](https://doi.org/10.5281/zenodo.25822636). Research paper. The text is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

```{=latex}
\newtheorem{proposition}[theorem]{Proposition}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}
```

# Introduction {#sec.intro}

## Setup and problem statement {#sec.setup}

Let $\mathcal T_{4,1}$ denote the unicyclic tadpole graph obtained from the four-cycle $(0, 1, 2, 3, 0)$ by attaching a single pendant stem edge $\{0, 4\}$ at the junction vertex $0$, and ground vertex $4$ with a unit conductance edge to an external Dirichlet sink held at zero potential. Removing the sink row and column gives the $5 \times 5$ symmetric grounded graph Laplacian
$$
L_0 =
\begin{pmatrix}
3 & -1 & 0 & -1 & -1 \\
-1 & 2 & -1 & 0 & 0 \\
0 & -1 & 2 & -1 & 0 \\
-1 & 0 & -1 & 2 & 0 \\
-1 & 0 & 0 & 0 & 2
\end{pmatrix}.
$$
Adding a nonnegative vertex-potential vector $w = (w_0, w_1, w_2, w_3, w_4) \in \mathbb R_{\ge 0}^5$ produces the Schrödinger-type operator $L(w) := L_0 + \mathrm{diag}(w)$. Because every connected component of $\mathcal T_{4,1}$ is coupled to the Dirichlet sink through vertex $4$ with unit grounding conductance, $L(w)$ is an irreducibly diagonally dominant symmetric $M$-matrix (a Stieltjes matrix) for all $w \ge 0$ [BP94]. In particular, $L(w)$ is strictly positive definite and its resolvent Green matrix
$$
G(w) := (L_0 + \mathrm{diag}(w))^{-1}
$$
has strictly positive entries $G_{ij}(w) > 0$ for all $0 \le i, j \le 4$. Without the unit grounding edge at vertex $4$, the ungrounded combinatorial Laplacian is singular at $M = 0$ (though connectedness still makes it positive definite whenever $\sum w_v = M > 0$); grounding ensures uniform invertibility from $M = 0$ upward.

Given a total nonnegative potential budget $M > 0$, we study the diagonal Green minimax problem:
$$
S^*(M) := \min_{\substack{w \in \mathbb R_{\ge 0}^5 \\ \sum_{v=0}^4 w_v = M}} \max_{0 \le v \le 4} G_{vv}(w). \tag{1}
$$
At zero budget $M = 0$, Gaussian elimination on $L_0$ yields $\mathrm{diag}(L_0^{-1}) = (2, 11/4, 3, 11/4, 1)$, so the unperturbed maximum Green diagonal is $3$, attained uniquely at the antipodal cycle vertex $2$. As potential budget $M > 0$ increases, raising $w_v$ at vertex $v$ depresses $G_{uu}(w)$ at all vertices through $\partial G_{uu}/\partial w_v = -G_{uv}(w)^2$ (note that the self-sensitivity $G_{vv}^2$ need not be strictly largest in its column: for instance, placing all potential at stem vertex $4$ yields $G_{i4} = 1/(1+M)$ identically for all $0 \le i \le 4$). This creates a convex water-filling trajectory over the active set
$$
A(M) := \{v \in \{0,1,2,3,4\} : G_{vv}(w^*(M)) = S^*(M)\}
$$
whose phase structure reflects the competition between the cycle symmetry and the grounded stem.

## Literature context and contrast with grounded trees {#sec.literature}

Spectral and potential-theoretic properties of grounded Laplacians were developed systematically by Miekkala [Mie93] for matrix splittings and by Pirani and Sundaram [PS16, Theorem 1] for the smallest eigenvalue $\lambda_1(L_g)$ via cut indicators and eigenvector components. In electrical network theory, Ghosh, Boyd, and Saberi [GBS08, eq. (13) and Section 8] showed that minimizing total effective resistance $n\,\mathrm{Tr}(L^\dagger)$ (as well as maximum all-pairs resistance) over edge conductances reduces to convex semidefinite programming, while Bapat [Bap14] synthesizes matrix-tree formulas for Green's functions and resistance distances. For inverse $M$-matrices, Dellacherie, Martínez, and San Martín [DMS12, Theorem 2.1 and Section 3] studied Hadamard powers $K^{(r)}_{ij} = G_{ij}^r$, establishing when $K^{(2)}$ (our Hadamard-square Jacobian matrix $K_{ij} = G_{ij}^2$) preserves inverse $M$-matrix structure and yields nonnegative square-kernel equilibrium weights for $f(t) = t^2$.

On grounded symmetric trees with uniform leaf groundings, the absence of cycles causes discrete Green's functions along equalized branches to satisfy three-term difference equations that factor into single geometric-ratio exponential kernels across the upper budget regime. On the unicyclic tadpole $\mathcal T_{4,1}$, by contrast, the four-cycle $0$-$1$-$2$-$3$-$0$ obstructs tree factorization: current injected at vertex $0$ splits along two parallel paths $0$-$1$-$2$ and $0$-$3$-$2$, equalizing symmetrically when $w_1 = w_3$ and coupling vertices $1$ and $3$ both through vertex $2$ and back through the grounded junction $0$. As a result, equalizing the diagonal entries produces four algebraically distinct regimes in which $A(M)$ enlarges strictly at the switches, governed on Phases 3 and 4 by the cycle resolvent average
$$
F(q) := \frac{1}{4}\left(\frac{1}{q} + \frac{2}{q+2} + \frac{1}{q+4}\right) = \frac{q^2 + 4q + 2}{q(q+2)(q+4)} \qquad (q > 0). \tag{2}
$$
Even though vertex $0$ touches three neighbors and sits next to the grounded stem $4$, $w_0$ stays zero throughout Phases 1 and 2 ($0 < M \le 3/2$), while vertex $4$ remains completely unperturbed ($w_4 = 0$, $h = 2$) all the way until $M = M_3 \approx 1.882965$ after the entire cycle $\{0,1,2,3\}$ has equalized to $G_{00} = G_{11} = G_{22} = G_{33} = 2/3$.

## Main theorems and article organization {#sec.main}

We summarize our exact analytical solution across the entire positive budget half-line $(0, \infty)$ in two theorems.

```{=latex}
\begin{theorem}[Complete exact four-phase minimax curve on $\mathcal T_{4,1}$]\label{thm:four_phase}
```

For every $M > 0$, the minimax problem (1) has a strictly unique minimizer $w^*(M) = (z, x, y, x, h - 2)$ with $z, x, y \ge 0$ and $h \ge 2$. Let $q_0 \approx 0.5957412517$ be the unique positive real root of $F(q) = 2/3$, equivalently $2 q_0^3 + 9 q_0^2 + 4 q_0 - 6 = 0$, and define the three exact critical budgets
$$M_1 = \frac{1}{8}, \qquad M_2 = \frac{3}{2}, \qquad M_3 = 4 q_0 - \frac{1}{2} \approx 1.8829650069.$$
Across $(0, \infty)$, $S^*(M)$ is $C^0$ continuous, strictly decreasing, and piecewise algebraic across four exact primal branches that agree continuously at the transitions (the active set $A(M)$ is constant on each right-open phase interval and enlarges strictly at the three switches):

1. **Phase 1 ($0 < M \le M_1$, with $A(M) = \{2\}$ on $(0, M_1)$ and $\{1,2,3\}$ at $M_1$):** $w^*(M) = (0, 0, M, 0, 0)$ and
$$S^*(M) = \frac{3}{1 + 3 M}, \qquad S^*(M_1) = \frac{24}{11}.$$
2. **Phase 2 ($M_1 \le M \le M_2$, with $A(M) = \{1, 2, 3\}$ on $[M_1, M_2)$ and $\{0,1,2,3\}$ at $M_2$):** parameterized uniquely by $x \in [0, 1/2]$, we have $z = 0$, $h = 2$,
$$y(x) = \frac{(x+1)(5x+1)}{5x+8} = x - \frac{2}{5} + \frac{21/25}{x + 8/5}, \qquad M(x) = 2x + y(x),$$
and
$$S^*(M(x)) = \frac{(5x+6)(5x+8)}{(x+2)(5x+1)(5x+11)}, \qquad S^*(M_2) = \frac{34}{45}.$$
3. **Phase 3 ($M_2 \le M \le M_3$, with $A(M) = \{0, 1, 2, 3\}$ on $[M_2, M_3)$ and $\{0,1,2,3,4\}$ at $M_3$):** parameterized uniquely by $q \in [1/2, q_0]$, we have $w^*(M) = (q - 1/2, q, q, q, 0)$, $M(q) = 4q - 1/2$, and
$$S^*(M(q)) = F(q), \qquad S^*(M_3) = \frac{2}{3}.$$
4. **Phase 4 ($M \ge M_3$, with $A(M) = \{0, 1, 2, 3, 4\}$):** parameterized uniquely by $h \in [2, \infty)$ with $q = q(h) \ge q_0$ solving $F(q) = h / (h^2 - 1)$, we have $w^*(M) = (q - 1 + 1/h,\, q,\, q,\, q,\, h - 2)$, $M(q,h) = 4q - 3 + h + 1/h$, and $S^*(M) = F(q)$.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.four_phase
label: PROVED
-->

Our second theorem provides the dual global optimality and strict uniqueness certificate underpinning Theorem \ref{thm:four_phase}.

```{=latex}
\begin{theorem}[Global Hadamard-square KKT sufficiency and strict uniqueness]\label{thm:kkt}
```

Fix any $w \in \mathbb R_{\ge 0}^5$ with $\sum_{v=0}^4 w_v = M$, write $G = (L_0 + \mathrm{diag}(w))^{-1}$ and $K_{ij} = G_{ij}^2$, and suppose there exist $S > 0$ and a dual multiplier vector $p \in \mathbb R_{\ge 0}^5$ with $\sum_{i=0}^4 p_i > 0$ satisfying:

1. $G_{ii} \le S$ for all $i \in \{0,\dots,4\}$, with $p_i > 0 \implies G_{ii} = S$; and
2. $(Kp)_j \le 1$ for all $j \in \{0,\dots,4\}$, with $w_j > 0 \implies (Kp)_j = 1$.

Then for every other feasible $w' \in \mathbb R_{\ge 0}^5$ with $\sum_{v=0}^4 w'_v = M$ and $w' \neq w$, writing $H = (L_0 + \mathrm{diag}(w'))^{-1}$, one has the strict inequality
$$S < \max_{0 \le v \le 4} H_{vv}.$$
In particular, explicit nonnegative multipliers $p^{(k)}$ supported on the active sets of Phases $1$ to $4$ satisfy conditions (1) and (2) throughout each phase interval, establishing global optimality and strict uniqueness on $(0, \infty)$.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.kkt
label: PROVED
-->

Table 1 summarizes the four exact phases and their boundary values.

| Phase | Right-open $M$ | Active $A(M)$ | Weights $w^*(M)$ | $S^*(M)$ |
|:-------:|:---------------|:----------------:|:---------------------------------------|:----------------|
| 1 | $0<M<1/8$ | $\{2\}$ | $y=M,\, x=z=0,\, h=2$ | $3 \to 24/11$ |
| 2 | $1/8\le M<3/2$ | $\{1,2,3\}$ | $0\le x<1/2,\, y=y(x),\, z=0$ | $24/11 \to 34/45$ |
| 3 | $3/2\le M<M_3$ | $\{0,1,2,3\}$ | $1/2\le q<q_0,\, x=y=q,\, z=q-1/2$ | $34/45 \to 2/3$ |
| 4 | $M\ge M_3$ | $\{0,1,2,3,4\}$ | $h\ge 2,\, F=h/(h^2-1),\, z=q-1+1/h$ | $2/3 \to 0$ |

: Exact four-phase water-filling regimes, right-open active sets (with continuous primal extension to each upper switch), and endpoint minimax values on $\mathcal T_{4,1}$.

Section $\ref{sec.algebra}$ derives the symmetric inverse matrix $G(z, x, y, h)$, proves the exact resolvent remainder identity, and establishes Theorem $\ref{thm:kkt}$. Section $\ref{sec.phases}$ constructs the explicit primal branches and positive Hadamard-square KKT multipliers across Phases 1 to 4, proving Theorem $\ref{thm:four_phase}$ and verifying phase continuity and large-$M$ equipartition. Section $\ref{sec.verification}$ describes the Lean 4 formalization, exact C99 rational certifier, and numerical checks.

# Symmetry, Matrix Remainder, and KKT Sufficiency {#sec.algebra}

## Symmetric parameterization and exact inverse Green matrix {#sec.inverse}

Let $w = (z, x, y, x, h - 2)$ with $z, x, y \ge 0$ and $h \ge 2$, so that $w_1 = w_3 = x$, $w_0 = z$, $w_2 = y$, and $w_4 = h - 2 \ge 0$. Under this parameterization the grounded Laplacian becomes
$$
L_{\mathrm{sym}}(z, x, y, h) = L_0 + \mathrm{diag}(z, x, y, x, h - 2)
= \begin{pmatrix}
z + 3 & -1 & 0 & -1 & -1 \\
-1 & x + 2 & -1 & 0 & 0 \\
0 & -1 & y + 2 & -1 & 0 \\
-1 & 0 & -1 & x + 2 & 0 \\
-1 & 0 & 0 & 0 & h
\end{pmatrix}. \tag{3}
$$
Because $x, y, z \ge 0$ and $h \ge 2$, all scalar denominators in the Schur complement along the antisymmetric and stem modes are strictly positive. Define $a := (x+2)(y+2) - 2$ and
$$
A(z, x, y, h) := (h z + 3h - 1) a - 2h(y+2),
$$
and note that for $z, x, y \ge 0$ and $h \ge 2$, we have $a \ge 2(y+2) - 2 = 2y + 2$ and $h z + 3h - 1 \ge 3h - 1$. Minimizing in $x$ and $z$ first yields
$$
A(z, x, y, h) \ge (3h - 1)(2y + 2) - 2h(y + 2) = 4hy + 2h - 2y - 2 = (6y + 2) + (h - 2)(4y + 2) > 0.
$$
Similarly $x + 2 \ge 2$ and $h \ge 2$, so $2(x+2) A(z, x, y, h) > 0$. A direct blockwise inversion (or verification of every matrix product entry) gives the exact inverse Green matrix $G_{\mathrm{sym}}(z, x, y, h) = L_{\mathrm{sym}}(z, x, y, h)^{-1}$.

```{=latex}
\begin{lemma}[Exact symmetric tadpole Green matrix]\label{lem:gsym}
```

For all $z, x, y \ge 0$ and $h \ge 2$, let $a = (x+2)(y+2) - 2$ and $A = (h z + 3 h - 1) a - 2 h (y+2)$. Then $L_{\mathrm{sym}}(z, x, y, h)\, G_{\mathrm{sym}}(z, x, y, h) = I_5$, where the entries of the symmetric matrix $G_{\mathrm{sym}}(z, x, y, h)$ are
$$
\begin{aligned}
G_{00} &= \frac{h a}{A}, &
G_{01} = G_{03} &= \frac{h(y+2)}{A}, \\
G_{02} &= \frac{2 h}{A}, &
G_{04} &= \frac{a}{A}, \\
G_{11} = G_{33} &= \frac{1}{2(x+2)} + \frac{h(z+3)(y+2) - (y+2)}{2 A}, &
G_{12} = G_{23} &= \frac{h z + 3h - 1}{A}, \\
G_{13} &= -\frac{1}{2(x+2)} + \frac{h(z+3)(y+2) - (y+2)}{2 A}, &
G_{14} = G_{34} &= \frac{y+2}{A}, \\
G_{22} &= \frac{(h z + 3h - 1)(x+2) - 2h}{A}, &
G_{24} &= \frac{2}{A}, \\
G_{44} &= \frac{1}{h} + \frac{a}{h A}. & &
\end{aligned}
$$
Moreover, every entry of $G_{\mathrm{sym}}(z, x, y, h)$ is strictly positive.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.gsym
label: PROVED
-->

*Proof of Lemma $\ref{lem:gsym}$.* Multiplying $L_{\mathrm{sym}}(z, x, y, h)$ by the stated matrix shows that every $(i, j)$ entry of $L_{\mathrm{sym}} G_{\mathrm{sym}} - I_5$ vanishes identically upon clearing the nonzero denominators $(x+2)$, $h$, and $A$; this exact identity is also checked symbolically in `code/verify.py`, identically across rational checkpoints in C99, and formally in Lean 4 as `tadpole_inv_right`. For strict positivity, every numerator except possibly $G_{13}$ is visibly positive; for $G_{13}$, clearing the positive denominator $2(x+2) A$ gives
$$(x+2)\big(h(z+3)(y+2) - (y+2)\big) - A = 2(hz + 3h - 1) + 2h(y+2) > 0. \qquad \square$$

The reflection $1 \leftrightarrow 3$ preserves vertices $0$, $2$, and $4$ while swapping $1$ and $3$. For any fixed budget $M > 0$, equation (5) implies a strictly positive quadratic uniqueness constant $c(M) = \min_{i,j} G_{ij}(w^*(M))^2 / (\lambda_{\max}(L_0) + M) > 0$ (which vanishes as $M \to \infty$ as $S^*(M)^2 \sim 25/M^2$). Figure $\ref{fig:tadpole}$ displays the graph topology, its four-phase activation hierarchy, and the finite-range empirical uniqueness margin above the reference curve $4 \times 10^{-3} \|w - w^*(M)\|_2^2$ across $M \in \{0.08, 0.80, 1.70, 2.50\}$.

![Tadpole graph topology, activation order, and strict convexity margin across all four phases.](figures/fig3_tadpole_and_convexity.png){#fig:tadpole width=96%}

<!-- audio-description
Figure 1 shows two panels side by side. Panel (a) draws the five-vertex grounded C4 plus P1 tadpole graph: vertex 2 on the left (teal, Phase 1, M > 0) connects to flank vertices 1 and 3 (dark blue, Phase 2, M > 1/8), which connect to junction vertex 0 (red, Phase 3, M > 3/2), connected to stem vertex 4 (orange, Phase 4, M > M3), which connects by a dashed red edge to the Dirichlet ground square. Panel (b) is a log-log scatter plot of excess objective max_v G_vv(w) - S*(M) versus squared perturbation norm ||w - w*(M)||_2^2 across four budgets (M = 0.08, 0.80, 1.70, 2.50), with all sample points lying cleanly above the dashed empirical reference slope 4e-3 ||w - w*||_2^2.
-->

The empirical gap ratios in Figure $\ref{fig:tadpole}$(b) confirm that distinct feasible perturbations stay cleanly bounded away from zero across all four phases; we now establish this strict convexity analytically via an exact matrix remainder identity.

## Resolvent remainder identity and strict convexity {#sec.remainder}

```{=latex}
\begin{lemma}[Exact resolvent remainder identity]\label{lem:remainder}
```

Let $L, G, H, D \in \mathbb R^{5 \times 5}$ satisfy $L G = I_5$ and $H (L + D) = I_5$. Then
$$H - G + G D G = G D H D G. \tag{4}$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.remainder
label: PROVED
-->

*Proof of Lemma $\ref{lem:remainder}$.* Left-multiplication gives $G L = I_5$ and $(L + D) H = I_5$. Therefore $H L G = H$, so adding $H D G$ gives $H + H D G = H (L + D) G = G$, i.e., $G - H = H D G$. Similarly, $G L H = H$ gives $H + G D H = G (L + D) H = G$, hence $G - H = G D H$. Substituting into the left-hand side of $(4)$ yields
$$
H - G + G D G = G D G - (G - H) = G D (G - H) = G D H D G. \qquad \square
$$

Now specialize $L = L(w)$, $D = \mathrm{diag}(w' - w)$ with $w' \neq w \in \mathbb R_{\ge 0}^5$, $G = L(w)^{-1}$, and $H = L(w')^{-1}$. By Lemma $\ref{lem:gsym}$ (more generally by Stieltjes inverse positivity for any nonnegative potential $w$), $G$ is symmetric and $G_{ij} > 0$ for all $i, j$. Taking the $(i, i)$ diagonal entry of $(4)$ gives
$$
H_{ii} - G_{ii} + \sum_{j=0}^4 G_{ij}^2 (w'_j - w_j) = (G D H D G)_{ii} = u_i^\top H u_i, \tag{5}
$$
where $u_i = D G e_i$ has components $(u_i)_k = (w'_k - w_k) G_{ki}$. Since $L(w')$ is strictly positive definite, its inverse $H$ is strictly positive definite ($v^\top H v > 0$ for every nonzero $v$, verified in Lean 4 as `L_pot_inv_pos_def`). Since $w' \neq w$, there exists $k$ with $w'_k \neq w_k$; since $G_{ki} > 0$, $(u_i)_k \neq 0$, so $u_i \neq 0$ and thus $u_i^\top H u_i > 0$. Consequently every diagonal function $w \mapsto G_{ii}(w)$ is strictly convex on $\mathbb R_{\ge 0}^5$, with Jacobian entry $\partial G_{ii}/\partial w_j = -G_{ij}^2 = -K_{ij}$.

## Proof of Theorem 2 (Global KKT sufficiency) {#sec.kkt_proof}

*Proof of Theorem $\ref{thm:kkt}$.* Let $w, w' \in \mathbb R_{\ge 0}^5$ satisfy $\sum_{j=0}^4 w'_j = \sum_{j=0}^4 w_j$ and $w' \neq w$, with $G = L(w)^{-1}$ and $H = L(w')^{-1}$. By $(5)$ and the argument immediately following Lemma $\ref{lem:remainder}$, every vertex $i \in \{0, \dots, 4\}$ obeys the strict inequality
$$
H_{ii} > G_{ii} - \sum_{j=0}^4 K_{ij} (w'_j - w_j).
$$
Multiplying each inequality by $p_i \ge 0$ and summing over $i$ (since $\sum_{i=0}^4 p_i > 0$, at least one $p_i > 0$ contributes strictly) gives
$$
\begin{aligned}
\left(\sum_{i=0}^4 p_i\right) \max_{0 \le v \le 4} H_{vv}
&\ge \sum_{i=0}^4 p_i H_{ii} \\
&> \sum_{i=0}^4 p_i G_{ii} - \sum_{j=0}^4 (K p)_j (w'_j - w_j).
\end{aligned}
$$
By condition (1), $p_i > 0 \implies G_{ii} = S$, so $\sum_{i=0}^4 p_i G_{ii} = S \sum_{i=0}^4 p_i$. By condition (2), for every $j$:
- if $w_j = 0$, then $w'_j \ge 0$ gives $w'_j - w_j \ge 0$ and $(Kp)_j \le 1$, so $(Kp)_j (w'_j - w_j) \le w'_j - w_j$;
- if $w_j > 0$, then $(Kp)_j = 1$, so $(Kp)_j (w'_j - w_j) = w'_j - w_j$ holds with equality.

Summing over $j \in \{0, \dots, 4\}$ and using $\sum_{j=0}^4 (w'_j - w_j) = M - M = 0$ yields
$$
\sum_{j=0}^4 (Kp)_j (w'_j - w_j) \le \sum_{j=0}^4 (w'_j - w_j) = 0,
$$
and therefore $(\sum_i p_i) \max_v H_{vv} > S \sum_i p_i$. Dividing by $\sum_i p_i > 0$ establishes $S < \max_{0 \le v \le 4} H_{vv}$. $\square$

Finally, Theorem $\ref{thm:kkt}$ automatically enforces reflection symmetry $w^*_1(M) = w^*_3(M)$: once we exhibit a symmetric candidate $w^*(M)$ satisfying Conditions (1) and (2) of Theorem $\ref{thm:kkt}$, every other feasible $w' \neq w^*(M)$ yields a strictly larger minimax value, so no asymmetric minimizer can exist.

# Exact Four-Phase Solution across All Budgets {#sec.phases}

*Proof of Theorem $\ref{thm:four_phase}$.* We now construct $w^*(M)$ and explicit Hadamard-square KKT multipliers $p \in \mathbb R_{\ge 0}^5$ for each phase of Theorem $\ref{thm:four_phase}$, verify $p \ge 0$ ($\sum p_i > 0$), $G_{ii} \le S^*$ ($p_i > 0 \implies G_{ii} = S^*$), $(Kp)_j \le 1$ ($w_j > 0 \implies (Kp)_j = 1$), and prove continuity and monotonicity of the parameterization across all phase transitions.

## Phase 1: Single cycle peak $0 < M \le 1/8$ {#sec.phase1}

Set $z = x = 0$, $y = M$, and $h = 2$, so $w^{(1)}(M) = (0, 0, M, 0, 0)$ with $\sum w_v = M$. Evaluating Lemma $\ref{lem:gsym}$ gives $a = 2(M+1)$ and $A = 2(1 + 3M)$, so the inverse Green matrix is
$$
G^{(1)}(M) = \frac{1}{1 + 3 M}
\begin{pmatrix}
2 M + 2 & M + 2 & 2 & M + 2 & M + 1 \\
M + 2 & \frac{8 M + 11}{4} & \frac{5}{2} & \frac{2 M + 9}{4} & \frac{M + 2}{2} \\
2 & \frac{5}{2} & 3 & \frac{5}{2} & 1 \\
M + 2 & \frac{2 M + 9}{4} & \frac{5}{2} & \frac{8 M + 11}{4} & \frac{M + 2}{2} \\
M + 1 & \frac{M + 2}{2} & 1 & \frac{M + 2}{2} & 2 M + 1
\end{pmatrix}.
$$
Thus the exact diagonal of $G^{(1)}(M)$ is
$$
\mathrm{diag}(G^{(1)}(M)) = \frac{1}{1 + 3M}\left(2M+2,\; \frac{8M + 11}{4},\; 3,\; \frac{8M + 11}{4},\; 2M + 1\right). \tag{6}
$$
Comparing all five entries against $S_1(M) := G_{22}^{(1)}(M) = \frac{3}{1 + 3M}$ for $M \in (0, 1/8]$:
- $S_1 - G_{00} = \frac{1 - 2M}{1 + 3M} > 0$,
- $S_1 - G_{11} = S_1 - G_{33} = \frac{1 - 8M}{4(1 + 3M)} \ge 0$ (zero cleanly at $M = M_1 = 1/8$, giving $S^*(1/8) = 24/11$),
- $S_1 - G_{44} = \frac{2(1 - M)}{1 + 3M} > 0$.

Now choose the Phase 1 KKT vector $p^{(1)}(M) := \left(0,\, 0,\, \frac{(1 + 3M)^2}{9},\, 0,\, 0\right)^\top \ge 0$, which satisfies $\sum p_i > 0$ and is supported solely on $\{2\}$. Since row $2$ of $G^{(1)}(M)$ is $\frac{1}{1+3M}(2,\, \frac{5}{2},\, 3,\, \frac{5}{2},\, 1)$, the Hadamard-square image $K p^{(1)}$ equals
$$
K(w^{(1)}) p^{(1)} = \left(\frac{4}{9},\; \frac{25}{36},\; 1,\; \frac{25}{36},\; \frac{1}{9}\right)^\top,
$$
which equals $1$ at $j = 2$ (the unique positive potential $w_2 = M > 0$) and is strictly below $1$ at $j \in \{0, 1, 3, 4\}$. By Theorem $\ref{thm:kkt}$, $w^{(1)}(M)$ is the strictly unique global minimizer for every $M \in (0, 1/8]$.

## Phase 2: Cycle triple $\{1, 2, 3\}$ equalized, $1/8 \le M \le 3/2$ {#sec.phase2}

Once $M$ crosses $1/8$, vertices $1$ and $3$ meet vertex $2$ at the common maximum while $z = w_0 = 0$ and $w_4 = 0$ ($h = 2$). Solving $G_{11}(0, x, y, 2) = G_{22}(0, x, y, 2)$ under Lemma $\ref{lem:gsym}$ gives $A = 5a - 4(y+2) = (5x + 6)y + 10x + 2$, and equating
$$
\frac{1}{2(x+2)} + \frac{5(y+2)}{2 A} = \frac{5(x+2) - 4}{A}
$$
clears denominators to $A + 5(x+2)(y+2) = 2(x+2)(5x+6)$. Substituting $A = 5((x+2)(y+2) - 2) - 4(y+2)$ yields $(10x + 16)(y + 2) = 10x^2 + 32x + 34$, hence
$$
y(x) = \frac{(x+1)(5x+1)}{5x + 8} = x - \frac{2}{5} + \frac{21/25}{x + 8/5}. \tag{7}
$$
Observe immediately that $y(0) = 1/8$, $y(1/2) = 1/2$, and
$$
\frac{dy}{dx} = 1 - \frac{21/25}{(x + 8/5)^2} = \frac{25x^2 + 80x + 43}{(5x+8)^2} > 0 \qquad (x \ge 0),
$$
so $M(x) = 2x + y(x)$ increases strictly from $M(0) = 1/8$ to $M(1/2) = 3/2$ as $x$ ranges over $[0, 1/2]$. Direct substitution into Lemma $\ref{lem:gsym}$ gives $A(0, x, y(x), 2) = \frac{(x+2)(5x+1)(5x+11)}{5x+8}$ (taking value $11/4$ at $x = 0$) and the exact common maximum
$$
S_2(x) := G_{11} = G_{22} = G_{33} = \frac{(5x+6)(5x+8)}{(x+2)(5x+1)(5x+11)}, \tag{8}
$$
with $S_2(0) = 24/11$ and $S_2(1/2) = 34/45$. Differentiating $(8)$ gives
$$
S_2'(x) = -\frac{D_2(x)}{(x+2)^2 (5x+1)^2 (5x+11)^2} < 0,
$$
where $D_2(x) := 625 x^4 + 3500 x^3 + 8025 x^2 + 9460 x + 4748 > 0$, so $S_2$ decreases strictly across $[0, 1/2]$. Moreover, the remaining two diagonal entries satisfy
$$
\begin{aligned}
S_2(x) - G_{00} &= \frac{(1 - 2x)(5x + 6)}{(5x + 1)(5x + 11)} \ge 0, \\
S_2(x) - G_{44} &= \frac{28 - 15x - 43x^2 - 15x^3}{(x + 2)(5x + 1)(5x + 11)} > 0
\end{aligned}
\qquad \text{for all } x \in [0, 1/2],
$$
because on $[0, 1/2]$ we have $28 - 15x - 43x^2 - 15x^3 \ge 28 - 7.5 - 10.75 - 1.875 = 7.875 > 0$. Equality $G_{00} = S_2(x)$ occurs uniquely at the Phase 2/3 transition $x = 1/2$ ($M = 3/2$).

For the dual certificate on $A = \{1, 2, 3\}$, solve the linear system $K_{AA} p_A = \mathbf{1}_3$. By $1 \leftrightarrow 3$ symmetry, $p_1 = p_3$. Define the everywhere-positive quartic
$$
D_2(x) := 625 x^4 + 3500 x^3 + 8025 x^2 + 9460 x + 4748 > 0.
$$
Explicit Gaussian elimination on the $2 \times 2$ reduced system $\begin{pmatrix} G_{11}^2 + G_{13}^2 & G_{12}^2 \\ 2 G_{12}^2 & G_{22}^2 \end{pmatrix} \begin{pmatrix} p_1 \\ p_2 \end{pmatrix} = \begin{pmatrix} 1 \\ 1 \end{pmatrix}$ yields the closed-form rational multipliers
$$
p_1^{(2)}(x) = p_3^{(2)}(x) = \frac{(x+2)^2 (5x+1)^2 (5x+11)^2}{D_2(x)} > 0, \qquad
p_2^{(2)}(x) = p_1^{(2)}(x)\, \frac{25 x^2 + 80 x + 43}{(5x + 8)^2} > 0,
$$
with $p_0^{(2)} = p_4^{(2)} = 0$. Clearly $(Kp^{(2)})_1 = (Kp^{(2)})_2 = (Kp^{(2)})_3 = 1$, covering all indices $j$ with $w_j > 0$. On the inactive vertices $j \in \{0, 4\}$, direct rational algebra gives
$$
\begin{aligned}
1 - (K p^{(2)})_0 &= \frac{(x+2)^2 (425 x^2 + 520 x + 437)}{D_2(x)} > 0, \\
1 - (K p^{(2)})_4 &= \frac{575 x^4 + 3180 x^3 + 7073 x^2 + 8052 x + 3998}{D_2(x)} > 0
\end{aligned}
\qquad \text{for all } x \ge 0.
$$
Thus both conditions of Theorem $\ref{thm:kkt}$ hold on all of $x \in [0, 1/2]$, certifying Phase 2 across $[1/8, 3/2]$.

## Phase 3: Full cycle equalized $\{0, 1, 2, 3\}$, $3/2 \le M \le M_3$ {#sec.phase3}

At $M = 3/2$, $G_{00}$ reaches $G_{11} = G_{22} = G_{33}$ with $z = 0$, and for $M > 3/2$ the junction potential activates ($z > 0$) while the stem remains unperturbed ($w_4 = 0$, $h = 2$). By Lemma $\ref{lem:gsym}$ with $x = y = q$ and $z = q - 1/2$ ($q \ge 1/2$), the cycle submatrix becomes circulant! Indeed, direct evaluation gives
$$
a = (q + 2)^2 - 2 = q^2 + 4q + 2, \qquad
A = (2q + 4)(q^2 + 4q + 2) - 4(q + 2) = 2(q + 2)(q^2 + 4q) = 2 q(q + 2)(q + 4),
$$
so all four cycle diagonals coincide exactly with the circulant spectral average $(2)$:
$$
G_{00} = G_{11} = G_{22} = G_{33} = \frac{2(q^2 + 4q + 2)}{2 q(q+2)(q+4)} = F(q) = \frac{1}{4}\left(\frac{1}{q} + \frac{2}{q+2} + \frac{1}{q+4}\right). \tag{9}
$$
Why does $z = q - 1/2$ equalize all four cycle diagonals? In $L_0$, the bare cycle diagonal $2$ at vertex $0$ is augmented by the unit stem edge conductance $1$, giving $(L_0)_{00} = 2 + 1 = 3$. Eliminating vertex $4$ with $L_{44} = h = 2$ subtracts $L_{04}^2 / L_{44} = (-1)^2 / 2 = 1/2$ from $(L_0)_{00} + z = 3 + z$, leaving net effective cycle-offset potential $z + (1 - 1/2) = z + 1/2 = q$ on vertex $0$ and equalizing all four cycle vertices to effective potential $q$! Under $C_4$ symmetry, the $4 \times 4$ cycle resolvent is $(L_{C_4} + q I_4)^{-1}$, whose diagonal is the trace normalized by $4$ over the $C_4$ eigenvalues $\{0, 2, 2, 4\}$, yielding $F(q)$.

Meanwhile the remaining stem diagonal entry is
$$
G_{44}^{(3)}(q) = \frac{1}{2} + \frac{q^2 + 4q + 2}{4 q(q+2)(q+4)} = \frac{1}{2} + \frac{1}{4} F(q),
$$
so the Phase 3 feasibility gap against vertex $4$ is
$$
F(q) - G_{44}^{(3)}(q) = \frac{3}{4} F(q) - \frac{1}{2} = \frac{6 - 4q - 9q^2 - 2q^3}{4 q(q+2)(q+4)}.
$$
The numerator $P_3(q) := 6 - 4q - 9q^2 - 2q^3$ is strictly decreasing on $q > 0$, with $P_3(1/2) = 3/2 > 0$ and $P_3(1) = -9 < 0$, so it vanishes at a unique positive root $q_0 \in (1/2, 1)$ solving $F(q_0) = 2/3$, namely
$$
2 q_0^3 + 9 q_0^2 + 4 q_0 - 6 = 0, \qquad q_0 \approx 0.5957412517143630.
$$
Thus $G_{44}^{(3)}(q) \le F(q)$ holds for all $q \in [1/2, q_0]$, which corresponds monotonically via $M = 4q - 1/2$ to $M \in [M_2, M_3]$ with $M_2 = 3/2$ ($S^* = F(1/2) = 34/45$) and $M_3 = 4 q_0 - 1/2 \approx 1.8829650069$ ($S^* = 2/3$).

Because the $4 \times 4$ cycle submatrix $G_{AA}$ ($A = \{0,1,2,3\}$) is circulant, its Hadamard square $K_{AA}$ is also circulant with constant row sum
$$
\begin{aligned}
S_K(q) := \sum_{j=0}^3 G_{0j}^2
&= \frac{1}{4}\left(\frac{1}{q^2} + \frac{2}{(q+2)^2} + \frac{1}{(q+4)^2}\right) \\
&= -F'(q) = \frac{q^4 + 8 q^3 + 22 q^2 + 24 q + 16}{q^2 (q+2)^2 (q+4)^2} > 0,
\end{aligned} \tag{10}
$$
where the identity $\sum_{j=0}^3 G_{0j}^2 = (G_{AA}^2)_{00} = -F'(q)$ reflects exact $C_4$ spectral diagonalization! Setting
$$
p^{(3)}(q) := \left(\frac{1}{S_K(q)},\; \frac{1}{S_K(q)},\; \frac{1}{S_K(q)},\; \frac{1}{S_K(q)},\; 0\right)^\top
$$
gives $(K p^{(3)})_j = 1$ for every $j \in \{0, 1, 2, 3\}$. On the inactive stem vertex $4$, observe from Lemma $\ref{lem:gsym}$ that on the four cycle rows $j \in \{0, 1, 2, 3\}$, column $4$ of $G^{(3)}(q)$ satisfies $G_{j4} = \frac{1}{2} G_{0j}$. Hence
$$
(K p^{(3)})_4 = \sum_{j=0}^3 G_{4j}^2 \frac{1}{S_K(q)} = \frac{1}{4 S_K(q)} \sum_{j=0}^3 G_{0j}^2 = \frac{1}{4} < 1,
$$
independently of $q$! Theorem $\ref{thm:kkt}$ therefore certifies Phase 3 across $[3/2, M_3]$.

## Phase 4: All five vertices active, $M \ge M_3$ {#sec.phase4}

For $M > M_3$, vertex $4$ activates ($w_4 = h - 2 > 0$, $h > 2$). Writing $(L(w))_{00} = 2 + 1 + z$ where $1$ is the bare stem edge conductance, eliminating vertex $4$ subtracts $L_{04}^2 / L_{44} = 1/h$, shifting vertex $0$'s effective potential above the bare cycle diagonal $2$ to $z + 1 - 1/h$. Setting
$$
z = q - 1 + \frac{1}{h}
$$
again equalizes the effective potential seen by the four-cycle to $q I_4 + L_{C_4}$, giving $A = h q(q + 2)(q + 4)$ and making the cycle $4 \times 4$ block strictly circulant with
$$
G_{00} = G_{11} = G_{22} = G_{33} = F(q).
$$
Meanwhile, the stem diagonal entry becomes $G_{44} = \frac{1}{h} + \frac{1}{h^2} F(q)$. Equating $G_{44} = F(q)$ gives $(1 - 1/h^2) F(q) = 1/h$, i.e., the exact Phase 4 state curve
$$
F(q) = \frac{h}{h^2 - 1} \qquad (h \ge 2). \tag{11}
$$
Because $F : (0, \infty) \to (0, \infty)$ is strictly decreasing with $F(0^+) = \infty$ and $F(\infty) = 0$, while $h \mapsto h/(h^2 - 1)$ decreases strictly from $2/3$ at $h = 2$ to $0$ as $h \to \infty$, equation $(11)$ defines a unique smooth bijection $h \mapsto q(h)$ mapping $[2, \infty)$ onto $[q_0, \infty)$, with $q(h)$ strictly increasing from $q(2) = q_0$. To verify primal feasibility $z(h) = q(h) - (1 - 1/h) > 0$ for all $h \ge 2$, note that since $F$ is strictly decreasing, $q(h) > 1 - 1/h$ holds if and only if $F(q(h)) < F(1 - 1/h)$. Substituting $F(q(h)) = h/(h^2 - 1)$ and clearing denominators yields
$$
F\left(1 - \frac{1}{h}\right) - \frac{h}{h^2 - 1} = \frac{h^2 \big(7 h(h - 2) + 3\big)}{(h - 1)(h + 1)(3h - 1)(5h - 1)} > 0 \qquad \text{for all } h \ge 2,
$$
proving $z(h) > 0$ on $[2, \infty)$. Moreover, differentiating $(11)$ implicitly with respect to $h$ and using $F'(q) = -S_K(q) < 0$ gives
$$
\frac{dq}{dh} = \frac{h^2 + 1}{(h^2 - 1)^2 S_K(q)} > 0,
$$
so the total budget $M(h) = 4 q(h) - 3 + h + 1/h$ satisfies
$$
\frac{d M}{d h} = \left(1 - \frac{1}{h^2}\right) + \frac{4(h^2 + 1)}{(h^2 - 1)^2 S_K(q)} > 0 \qquad \text{for all } h \ge 2.
$$
Thus $M(h)$ maps $[2, \infty)$ strictly monotonically onto $[M_3, \infty)$.

To construct the Phase 4 KKT multiplier $p^{(4)}(q, h)$ solving $K p^{(4)} = \mathbf{1}_5$, observe from Lemma $\ref{lem:gsym}$ that on the cycle rows $j \in \{0, 1, 2, 3\}$ we have $G_{j4} = \frac{1}{h} G_{0j}$, while $G_{44} = G_{00} = F(q)$. Setting $p_1 = p_2 = p_3 = \frac{1}{S_K(q)} > 0$ and imposing $p_0 + \frac{1}{h^2} p_4 = p_1$, the circulant cycle row sum $(10)$ makes rows $0, 1, 2, 3$ of $K p^{(4)}$ satisfy
$$
(K p^{(4)})_j = \sum_{k=0}^3 G_{jk}^2 p_1 + G_{j0}^2 \left(p_0 - p_1 + \frac{1}{h^2} p_4\right) = S_K(q) p_1 = 1 \qquad (0 \le j \le 3).
$$
Substituting $p_0 = p_1 - \frac{1}{h^2} p_4$ into row $4$ then gives
$$
(K p^{(4)})_4 = \frac{1}{h^2}\left(1 - \frac{G_{00}^2}{h^2} p_4\right) + G_{44}^2 p_4 = \frac{1}{h^2} + F(q)^2 \left(1 - \frac{1}{h^4}\right) p_4.
$$
Setting $(K p^{(4)})_4 = 1$ with $F(q) = \frac{h}{h^2 - 1}$ yields
$$
\frac{h^2}{(h^2 - 1)^2} \frac{h^4 - 1}{h^4} p_4 = \frac{h^2 - 1}{h^2}
\implies p_4^{(4)} = \frac{(h^2 - 1)^2}{h^2 + 1} > 0,
\qquad
p_0^{(4)} = \frac{1}{S_K(q)} - \frac{(h^2 - 1)^2}{h^2 (h^2 + 1)}.
$$
To prove $p_0^{(4)} > 0$ for all $h \ge 2$, substitute $F(q) = h/(h^2 - 1)$ to write $\frac{(h^2 - 1)^2}{h^2 (h^2 + 1)} = \frac{1}{(h^2 + 1) F(q)^2} \le \frac{1}{5 F(q)^2}$ since $h^2 + 1 \ge 5$. Moreover, the rational identity
$$
4 F(q)^2 - S_K(q) = \frac{3 q^2 + 12 q + 10}{q (q+2)^2 (q+4)} > 0 \qquad \forall\, q > 0
$$
implies $S_K(q) < 4 F(q)^2$, and hence
$$
p_0^{(4)} = \frac{1}{S_K(q)} - \frac{1}{(h^2 + 1) F(q)^2} > \frac{1}{4 F(q)^2} - \frac{1}{5 F(q)^2} = \frac{1}{20 F(q)^2} > 0.
$$
Every component of $p^{(4)}(q, h)$ is therefore strictly positive for all $h \ge 2$, and $K p^{(4)} = \mathbf{1}_5$. Theorem $\ref{thm:kkt}$ certifies global optimality and strict uniqueness across Phase 4 ($M \ge M_3$).

## Continuity across switches and large-$M$ asymptotics {#sec.asymptotics}

At each transition budget, both adjacent phases agree identically in $w^*$, $S^*$, and active diagonal profiles:

- At $M_1 = 1/8$ ($x = 0$): $w^{(1)}(1/8) = (0, 0, 1/8, 0, 0) = w^{(2)}(0)$ and $S_1(1/8) = 24/11 = S_2(0)$.
- At $M_2 = 3/2$ ($x = 1/2$, $q = 1/2$): $w^{(2)}(1/2) = (0, 1/2, 1/2, 1/2, 0) = w^{(3)}(1/2)$ and $S_2(1/2) = 34/45 = F(1/2)$.
- At $M_3 = 4 q_0 - 1/2$ ($h = 2$, $q = q_0$): $w^{(3)}(q_0) = (q_0 - 1/2, q_0, q_0, q_0, 0) = w^{(4)}(q_0, 2)$ and $S^*(M_3) = F(q_0) = 2/3$.

As $M \to \infty$, equation $(11)$ implies $1/F(q) = q + 2 - 2/q + O(q^{-2}) = h - 1/h$, hence $q = h - 2 + O(h^{-1})$. Substituting into $M = 4q - 3 + h + 1/h$ yields $M = 5h - 11 + O(h^{-1})$, or $h = M/5 + 11/5 + O(M^{-1})$. Consequently $x = y = q = M/5 + 1/5 + O(M^{-1})$, $w_4 = h - 2 = M/5 + 1/5 + O(M^{-1})$, and $z = q - 1 + 1/h = M/5 - 4/5 + O(M^{-1})$, so $w^*(M)$ approaches equipartition up to the constant zero-sum offset $(-4/5, 1/5, 1/5, 1/5, 1/5)$, and
$$
S^*(M) = \frac{5}{M} + O\left(\frac{1}{M^2}\right) \qquad (M \to \infty). \tag{12}
$$
Figure $\ref{fig:curve}$ compares the four-phase minimax value $S^*(M)$ against uniform potential allocation $w_v = M/5$ and displays the sequential activation of the vertex potentials $w_v^*(M)$.

![Exact four-phase minimax curve $S^*(M)$ against uniform allocation and progressive water-filling activation schedule across $M_1 = 1/8$, $M_2 = 3/2$, and $M_3 \approx 1.8830$.](figures/fig1_four_phase_curve.png){#fig:curve width=96%}

<!-- audio-description
Figure 2 has two panels over total potential budget M from 0 to 3. Panel (a) compares the solid dark-blue four-phase optimal minimax curve S*(M) against the dashed gray uniform allocation w_v = M/5 across four shaded phase bands, marking the three transition points M1 = 1/8 (S* = 24/11), M2 = 3/2 (S* = 34/45), and M3 near 1.883 (S* = 2/3). Panel (b) plots the optimal vertex potentials w_v*(M): w_2* activates at M = 0, w_1* = w_3* activate at M1 = 1/8, w_0* activates at M2 = 3/2, and w_4* activates last at M3.
-->

Figure $\ref{fig:dual}$ complements the primal minimax trajectory by plotting the five Green diagonal profiles $G_{vv}(w^*(M))$ joining sequentially at the active ceiling $S^*(M)$, together with the inactive Hadamard-square KKT response values $(Kp)_i \le 1$ that confirm optimality across every regime.

![Sequential equalization of vertex Green diagonals $G_{vv}(w^*(M))$ and Hadamard-square dual response $(Kp)_i \le 1$ across Phases 1 to 4.](figures/fig2_diagonal_and_dual.png){#fig:dual width=96%}

<!-- audio-description
Figure 3 shows two panels over budget M from 0 to 3 across the four phases. Panel (a) plots the diagonal Green entries G_vv(w*(M)): G_22 starts at 3 and meets G_11 = G_33 at M1 = 1/8, the three meet G_00 at M2 = 3/2, and all four meet G_44 at M3 near 1.883. Panel (b) plots the Hadamard-square KKT dual response (Kp*)_i across the four segments inside the shaded feasible region below the horizontal ceiling line at 1, showing (Kp*)_i = 1 on each phase's active set and strict inequality (< 1) on inactive vertices.
-->

Together, Figures $\ref{fig:curve}$ and $\ref{fig:dual}$ summarize the primal equalization hierarchy and its complementary Hadamard-square KKT slack structure across the full budget axis.

# Formalization and Computational Verification {#sec.verification}

The algebraic identities, KKT sufficiency theorem, and branch optimality certificates are verified across three complementary layers archived alongside this paper, summarized in Table 2.

| Layer | Environment | Scope certified | Outcome |
|:------|:--------------|:-----------------------|:-----------------|
| Lean 4 | Lean 4.36.0, Mathlib, `leanchecker` | Inverse, remainder, KKT sufficiency, Phase 1 to 4 uniqueness | 0 `sorry`, standard axioms |
| C99 cert | GCC 13.3 / 15.2 (`-mno-fma`) | 19 checkpoints, ties, $q_0$ bracket, Phase 4 bisection, 5 mutants | Identical `SHA-256`, `FMA=0` |
| Python | SymPy, `mpmath`, NumPy | Symbolic identities, 50-digit checks, 12,534 trials | Residual $1.07 \times 10^{-50}$ |

: Summary of the three independent verification layers archived in `lean/`, `code/`, and `results/`.

The Lean 4 formalization in `lean/TadpoleMinimax/` defines `L_tadpole`, `L_pot`, `G_symm`, `hadamardSq`, and `maxDiag`, and proves all seven target theorems matching `lean/Challenge.lean` (checked via `lean-challenge-check`):

- `tadpole_inv_right` (exact symmetric inverse $L_{\mathrm{sym}} G_{\mathrm{sym}} = I_5$),
- `matrix_remainder_identity` ($H - G + G D G = G D H D G$),
- `kkt_global_minimax_sufficient` (Hadamard-square KKT uniqueness), and
- `phase1_optimal_unique` through `phase4_optimal_unique` (uniqueness against distinct competitors given an inverse `H`).

Single-variable root existence, continuity, and large-$M$ asymptotics are proved in prose. Kernel checking confirms dependency strictly on `[propext, Classical.choice, Quot.sound]`. The zero-libm C99 certifier checks finite rational sample parameters (5, 6, 4, and 4 checkpoints across Phases 1 to 4, with $1/1600$ tolerance on Phase 4) and exact switch ties rather than universal quantification over $(0, \infty)$, while the Python suite combines symbolic branch and KKT derivations with 5 remainder samples, 18 budgets at 50 digits, and 12,534 feasible simplex trials.

# Concluding remarks {#sec.concluding}

We have determined the exact minimax curve $S^*(M)$ for the maximum diagonal of the perturbed grounded Laplacian resolvent $(L_0 + \mathrm{diag}(w))^{-1}$ on the unicyclic tadpole graph $\mathcal T_{4,1}$ across all budgets $M \in (0, \infty)$. The unique symmetric minimizer traverses four exact piecewise-algebraic primal branches separated at $M_1 = 1/8$, $M_2 = 3/2$, and $M_3 = 4 q_0 - 1/2$, with right-open active sets $\{2\} \subset \{1,2,3\} \subset \{0,1,2,3\} \subset \{0,1,2,3,4\}$ enlarging strictly at each transition and global uniqueness certified by explicit Hadamard-square KKT multipliers and the exact resolvent remainder identity.

# Code and data {#sec.code}

The code and data are archived at https://github.com/mik-tf/grounded-tadpole-green-four-phase-minimax (DOI: 10.5281/zenodo.25822636). All Lean 4 proof sources (`lean/`), the zero-libm C99 rational certifier (`code/certify_tadpole_minimax.c`), the symbolic and 50-digit Python verification suite (`code/verify.py`), figure scripts, and SHA-256 verification outputs (`results/`) are released under the MIT license.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Claude Dellacherie, Servet Martínez, and Jaime San Martín, whose characterization of Hadamard functions preserving inverse $M$-matrices in *Hadamard Functions That Preserve Inverse $M$-Matrices* [DMS12] and to Arpita Ghosh, Stephen Boyd, and Amin Saberi, whose convex analysis of network effective resistance in *Minimizing Effective Resistance of a Graph* [GBS08], are the starting point of the Hadamard-square KKT and grounded-Laplacian water-filling analysis presented here.

# Use of AI {#sec.ai .unnumbered}

Gemini (Google), ChatGPT (OpenAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for literature screening, Lean 4 formalization, Python and C99 numerical verification, editorial review, and drafting.

# References {#sec.refs .unnumbered}

- [Bap14] R. A. Bapat, *Graphs and Matrices*, 2nd edition, Universitext, Springer, London, 2014. DOI: [10.1007/978-1-4471-6569-9](https://doi.org/10.1007/978-1-4471-6569-9).
- [BP94] A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, Classics in Applied Mathematics, Vol. 9, SIAM, Philadelphia, 1994. DOI: [10.1137/1.9781611971262](https://doi.org/10.1137/1.9781611971262).
- [DMS12] Claude Dellacherie, Servet Martinez, and Jaime San Martin, *Hadamard Functions That Preserve Inverse $M$-Matrices*, SIAM J. Matrix Anal. Appl. 33(2):501-522, 2012. DOI: [10.1137/11082275X](https://doi.org/10.1137/11082275X).
- [GBS08] Arpita Ghosh, Stephen Boyd, and Amin Saberi, *Minimizing Effective Resistance of a Graph*, SIAM Rev. 50(1):37-66, 2008. DOI: [10.1137/050645452](https://doi.org/10.1137/050645452).
- [Mie93] Ulla Miekkala, *Graph properties for splitting with grounded Laplacian matrices*, BIT Numer. Math. 33(3):485-495, 1993. DOI: [10.1007/BF01990530](https://doi.org/10.1007/BF01990530).
- [PS16] Mohammad Pirani and Shreyas Sundaram, *On the Smallest Eigenvalue of Grounded Laplacian Matrices*, IEEE Trans. Automat. Control 61(2):509-514, 2016. DOI: [10.1109/TAC.2015.2444191](https://doi.org/10.1109/TAC.2015.2444191).
