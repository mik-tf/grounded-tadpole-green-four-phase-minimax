# Exact Four-Phase Water-Filling Minimax of the Grounded Laplacian Green Diagonal on the Tadpole Graph

This repository contains the research paper, plain-language companion introduction, Lean 4 formalization, zero-libm C99 exact rational certifier, and pure-Python symbolic and 50-digit numerical verification suite for the minimax Green diagonal problem on the grounded $C_4 + P_1$ tadpole graph:

$$S^*(M) := \min_{w \ge 0,\; \sum_{v=0}^4 w_v = M} \max_{0 \le v \le 4} \left((L_0 + \mathrm{diag}(w))^{-1}\right)_{vv}.$$

Michaël Perreault, ORCID [0009-0003-0017-7658](https://orcid.org/0009-0003-0017-7658), Independent researcher.

Version 1.0.1, 2026-12-31. (DOI: [10.5281/zenodo.25822636](https://doi.org/10.5281/zenodo.25822636))

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25822636.svg)](https://doi.org/10.5281/zenodo.25822636)

## Main results

Across all nonnegative potential budgets $M \in (0, \infty)$, the minimax minimizer $w^*(M) = (z, x, y, x, h - 2)$ is strictly unique, preserves the $1 \leftrightarrow 3$ cycle reflection, and traverses four exact piecewise-algebraic phases separated at

$$M_1 = \frac{1}{8}, \qquad M_2 = \frac{3}{2}, \qquad M_3 = 4 q_0 - \frac{1}{2} \approx 1.8829650069,$$

where $q_0 \approx 0.5957412517$ is the unique positive root of $2 q_0^3 + 9 q_0^2 + 4 q_0 - 6 = 0$.

1. **Phase 1 ($0 < M \le 1/8$, active set `{2}` on $(0, 1/8)$, enlarging to `{1, 2, 3}` at $1/8$):** $w^* = (0, 0, M, 0, 0)$, $S^*(M) = 3 / (1 + 3M)$.
2. **Phase 2 ($1/8 \le M \le 3/2$, active set `{1, 2, 3}` on $[1/8, 3/2)$, enlarging to `{0, 1, 2, 3}` at $3/2$):** $w^* = (0, x, y(x), x, 0)$ for $0 \le x \le 1/2$, $y(x) = (x + 1)(5x + 1)/(5x + 8)$, $M = 2x + y(x)$, $S^* = (5x + 6)(5x + 8) / ((x + 2)(5x + 1)(5x + 11))$.
3. **Phase 3 ($3/2 \le M \le M_3$, active set `{0, 1, 2, 3}` on $[3/2, M_3)$, enlarging to `{0, 1, 2, 3, 4}` at $M_3$):** $w^* = (q - 1/2, q, q, q, 0)$ for $1/2 \le q \le q_0$, $M = 4q - 1/2$, $S^* = F(q) := \frac{1}{4}\left(\frac{1}{q} + \frac{2}{q+2} + \frac{1}{q+4}\right)$.
4. **Phase 4 ($M \ge M_3$, active set `{0, 1, 2, 3, 4}` on $[M_3, \infty)$):** $w^* = (q - 1 + 1/h, q, q, q, h - 2)$ for $h \ge 2$ with $F(q) = h/(h^2 - 1)$, $M = 4q - 3 + h + 1/h$, $S^* = F(q)$.

Global optimality and strict uniqueness are proved via the exact matrix remainder identity $H - G + G D G = G D H D G$ and explicit nonnegative dual multipliers for the Hadamard-square matrix $K_{ij} = G_{ij}^2$.

## Repository layout

- `paper.md` / `grounded-tadpole-green-four-phase-minimax.pdf`: Research paper.
- `intro/intro.md` / `intro/intro.pdf`: Plain-language companion introduction.
- `lean/`: Standalone Lean 4.36.0 + Mathlib formalization (`lean/TadpoleMinimax.lean`, `lean/Challenge.lean`, `lean/AxiomsCheck.lean`, `lean/TadpoleMinimax/`), proving the algebraic identities, KKT sufficiency, and distinct-competitor branch uniqueness (given an inverse `H`).
- `code/certify_tadpole_minimax.c` and `code/run_c99_cert.sh`: Zero-libm C99 exact rational certifier across 19 sample checkpoints (5+6+4+4) and switch ties with `-O0 == -O2 == UBSan` and 5 sabotage mutant controls.
- `code/verify.py` and `code/make_figures.py`: Pure SymPy/mpmath/NumPy/Matplotlib verification (symbolic branch/KKT identities, 5 remainder samples, 18 budgets at 50 digits, 12,534 feasible trials) and publication figure scripts.
- `figures/` and `results/`: Publication figures and SHA-256 checksummed verification records.

## Reproducing checks

```sh
make check    # Python symbolic + 50-digit mpmath + 12,534 simplex trials
make c99      # Zero-libm C99 exact rational certifier (-O0 == -O2 == UBSan + sabotage tests)
make figures  # Regenerate the three figures
make pdf      # Build paper and intro PDFs via mdtexpdf
make lean     # Build Lean 4 formalization and check axioms
```

## License

The paper and explanatory prose (`paper.md`, `intro/intro.md`) are licensed under [CC BY 4.0](LICENSE-paper.md). All software, Lean 4 formalizations, C99 certifiers, and Python verification scripts are licensed under the [MIT License](LICENSE).
