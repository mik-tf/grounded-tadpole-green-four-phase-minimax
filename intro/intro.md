---
title: "How a Five-Node Network Splits a Budget: Four Phases of Water-Filling on the Tadpole Graph"
description: "A plain-language introduction to the exact four-phase minimax water-filling curve on a five-vertex cycle-plus-tail network attached to ground."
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
header_title: "Four phases of water-filling on the tadpole graph"
---

**Abstract.** Imagine five junctions wired together like a square loop with a short handle tied to the earth. If you hold the voltage of each junction down by adding grounding weights from a fixed total budget $M$, which vertices should receive the budget to minimize the worst-case electrical resistance to ground seen at any single node? On a branching tree without loops, the weights spread cleanly in a single analytical pattern once interior vertices match. On our five-node tadpole loop, the closed square forces the optimal allocation to march through four distinct algebraic phases as the budget grows. This note walks through those four regimes geometrically and explains the accompanying research paper.

**Keywords.** Electrical networks; grounded Laplacian; minimax allocation; water-filling; tadpole graph.

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25822636](https://doi.org/10.5281/zenodo.25822636). This text is licensed under CC BY 4.0.*

# The five-node tadpole network {#sec.network}

Picture five vertices connected by unit-conductance wires: four vertices $0, 1, 2, 3$ form a square loop, and vertex $4$ hangs off vertex $0$ like the tail of a tadpole. Vertex $4$ is then wired by one unit-conductance link directly to an earth terminal at zero voltage.

If we inject one unit of electrical current at vertex $v$, the voltage produced back at vertex $v$ itself is the diagonal Green entry $G_{vv}$. With zero extra weighting ($M = 0$), vertex $2$ sits farthest from the earth connection around the square, so it experiences the highest self-resistance $G_{22} = 3$. Its two neighbors $1$ and $3$ sit at $11/4 = 2.75$, the junction vertex $0$ sits at $2$, and the grounded tail vertex $4$ sits at $1$.

Now suppose we are given a total weight budget $M > 0$ that we can distribute across the five vertices as nonnegative extra groundings $w_v \ge 0$ summing to $M$. Adding weight to any vertex lowers the self-resistance everywhere, and typically helps that vertex most (aside from degenerate ties such as weighting only the tail node $4$, where all sensitivities match). Our aim is to choose $w$ to make the largest of the five self-resistances $\max_{0 \le v \le 4} G_{vv}(w)$ as small as possible.

# Why the loop breaks tree symmetry into four phases {#sec.phases}

Because vertices $1$ and $3$ sit symmetrically opposite across the square, strict convexity ensures every optimal allocation puts $w_1 = w_3$. Beyond that symmetry, however, the loop behaves very differently from a tree. Figure 1 shows both the five-vertex network and the steep valley created when budget deviates from symmetry or optimality.

![Network layout, activation order, and strict uniqueness margin across all four phases.](../figures/fig3_tadpole_and_convexity.png){width=96%}

As $M$ increases from zero, water-filling lowers the tallest peak first:

1. **Phase 1 ($0 < M < 1/8$, tying $\{1,2,3\}$ at $M_1 = 1/8$):** All budget goes solely onto the top peak $2$, lowering $G_{22}$ from $3$ down to $24/11 = G_{11} = G_{33}$.
2. **Phase 2 ($1/8 \le M < 3/2$, tying $\{0,1,2,3\}$ at $M_2 = 3/2$):** Vertices $\{1, 2, 3\}$ share the ceiling and are lowered together while vertices $0$ and $4$ still receive zero budget, until $G_{11} = G_{22} = G_{33}$ drops to $34/45$ and catches up with junction $0$.
3. **Phase 3 ($3/2 \le M < M_3 \approx 1.883$, tying all five nodes at $M_3$):** All four loop vertices $\{0, 1, 2, 3\}$ share the ceiling. Because the tail $4$ shifts vertex $0$'s effective potential to $z + 1/2$ through its unit earth link, putting $w_0 = q - 1/2$ and $w_1 = w_2 = w_3 = q$ equalizes the square perfectly until $S^*(M)$ reaches $2/3$ at $M_3 = 4 q_0 - 1/2$.
4. **Phase 4 ($M \ge M_3$):** Only once the entire loop reaches $2/3$ does the grounded tail $4$ enter the active ceiling with $w_4 = h - 2 \ge 0$. As $M \to \infty$, all five weights converge asymptotically to $M/5 + O(1)$.

Figure 2 plots this continuous four-phase curve $S^*(M)$ against uniform potential splitting alongside the four-phase activation schedule of the vertex potentials.

![The exact four-phase minimax curve $S^*(M)$ against uniform allocation and the progressive activation schedule.](../figures/fig1_four_phase_curve.png){width=96%}

As Figure 2 illustrates, concentrating budget on the bottleneck nodes yields a substantial improvement over uniform splitting at small budgets before the weights equalize asymptotically.

# Dual verification and computer proofs {#sec.verify}

To be completely sure no hidden branch beats these formulas, the accompanying research paper pairs the exact matrix inverse with a dual optimality certificate built from squared Green couplings $K_{ij} = G_{ij}^2$ (a Hadamard square). Finding nonnegative dual weights $p_i \ge 0$ (not all zero) supported on the tied peak vertices, with $(Kp)_j \le 1$ at all vertices and $(Kp)_j = 1$ at every funded vertex $w_j > 0$, guarantees by convexity that any other budget split strictly increases the worst self-resistance. The core algebraic identities, KKT sufficiency, and distinct-competitor branch uniqueness theorems (conditional on an inverse $H$) are formalized in Lean 4, backed by finite-sample exact rational C99 checkpoints and 50-digit Python checks.

# Acknowledgements {-}

We are grateful to Claude Dellacherie, Servet Martínez, and Jaime San Martín for their work on entrywise functions that preserve inverse $M$-matrices [DMS12], and to Arpita Ghosh, Stephen Boyd, and Amin Saberi for their work on minimizing effective resistance [GBS08]. Both ideas come together in the proof that no other budget split lowers the highest resistance.

# Use of AI {-}

Gemini (Google), ChatGPT (OpenAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {-}

*Exact Four-Phase Water-Filling Minimax of the Grounded Laplacian Green Diagonal on the Tadpole Graph*, by Michaël Perreault, appears in the same archive. It gives the optimal weights in each phase and proves exactly when each vertex starts receiving funds.

# References {-}

**[DMS12]** Claude Dellacherie, Servet Martínez, and Jaime San Martín, *Hadamard Functions That Preserve Inverse $M$-Matrices*, SIAM J. Matrix Anal. Appl. 33(2):501-522, 2012. DOI: [10.1137/11082275X](https://doi.org/10.1137/11082275X).

**[GBS08]** Arpita Ghosh, Stephen Boyd, and Amin Saberi, *Minimizing Effective Resistance of a Graph*, SIAM Rev. 50(1):37-66, 2008. DOI: [10.1137/050645452](https://doi.org/10.1137/050645452).
