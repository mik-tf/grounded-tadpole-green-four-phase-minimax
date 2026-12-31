# Provenance Record

- Paper slug: `grounded-tadpole-green-four-phase-minimax`
- Version: `1.0`
- Date: `2026-12-30`
- Author model family: Gemini (Google)
- Referee model family: ChatGPT (OpenAI)
- Priority auditor model family: ChatGPT (OpenAI)
- Editorial review model family: Qwen (Alibaba), ChatGPT (OpenAI)

## Scope and Independence

All core matrix identities, resolvent remainder identities, Hadamard-square KKT sufficiency, and distinct-competitor optimality theorems across Phases 1 to 4 (conditional on an inverse `H`) are formalized in Lean 4 (`lean/TadpoleMinimax/` matching `lean/Challenge.lean`) with zero `sorry` and standard axioms only (`[propext, Classical.choice, Quot.sound]`). Finite rational checkpoints across Phases 1 to 3 (`5 + 6 + 4` parameter choices), exact switch ties at `M_1 = 1/8` and `M_2 = 3/2`, a rational bracket for `q_0`, 14-step bisected `h` brackets (`1/1600` tolerance) on 4 Phase 4 checkpoints, and 5 sabotage-mutant rejections are verified by the zero-libm C99 exact rational certifier (`-O0 == -O2 == UBSan`, `FMA=0`). Symbolic branch/KKT identities, 5 rational remainder samples, 18 budgets to 50 digits, and 12,534 feasible simplex trials are verified by `code/verify.py`.

## Unformalized-Prose Lemma Inventory

All seven core algebraic, KKT, and conditional phase-uniqueness theorems in the paper (`tadpole_inv_right`, `matrix_remainder_identity`, `kkt_global_minimax_sufficient`, and `phase1_optimal_unique` through `phase4_optimal_unique`) are formally verified in Lean 4. The following single-variable real-calculus existence and asymptotic arguments remain prose arguments:

1. **Unique root existence of `q_0` and Phase 4 inversion `q(h)` (Theorem 1):** new; verified by ChatGPT (OpenAI): strict monotonicity of `F(q)` on `(0, \infty)` and intermediate-value existence of `q_0 in (1/2, 1)` solving `2 q_0^3 + 9 q_0^2 + 4 q_0 - 6 = 0` and of `q(h) in [q_0, \infty)` solving `F(q) = h/(h^2 - 1)` for every `h >= 2`.
2. **Strict monotonicity `dM/dh > 0` on Phase 4 (Section 3.4):** new; verified by ChatGPT (OpenAI): implicit differentiation showing `dq/dh > 0` and `dM/dh = (1 - 1/h^2) + 4(h^2 + 1)/((h^2 - 1)^2 S_K(q)) > 0`.
3. **Large-budget equipartition expansion (Section 3.5):** new; verified by ChatGPT (OpenAI): asymptotic expansion `w^*(M) = (M/5) 1 + O(1)` and `S^*(M) = 5/M + O(1/M^2)` as `M -> \infty`.
4. **Phase 2 strict monotonicity and strict active-set slacks on Phases 1 to 3 (Sections 3.1 to 3.3):** new; verified by ChatGPT (OpenAI): `dM/dx > 0` and `S_2'(x) < 0` on `[0, 1/2]`, and strict inactive diagonal and dual slacks proving exact right-open active sets `{2}`, `{1,2,3}`, and `{0,1,2,3}`.
5. **Global continuity across switches and uniqueness of symmetric parameterization (Sections 2.3 and 3.5):** new; verified by ChatGPT (OpenAI): continuous agreement of adjacent primal branches at `M_1`, `M_2`, `M_3` and automatic symmetry enforcement via Theorem 2.

## Cross-Family Adversarial Priority Audit

- Priority auditor model family: ChatGPT (OpenAI)
- Outcome: Narrow novelty plausible (targeted priority search; no prior closed-form four-phase water-filling solution or explicit Hadamard-square KKT dual certificate on `C_4 + P_1` found).

An independent cross-family mathematical referee and priority audit was conducted by ChatGPT (OpenAI), inspecting proof bodies and intermediate estimates of adjacent literature alongside targeted comparison against Dellacherie, Martinez, and San Martin (2012, SIMAX, Theorem 2.1 and Section 3 on `f(t) = t^2` square-kernel equilibrium weights), Ghosh, Boyd, and Saberi (2008, SIAM Rev., eq. (13) and Section 8 on `n Tr(L^\dagger)` and maximum all-pairs resistance), Miekkala (1993, BIT), Pirani and Sundaram (2016, IEEE TAC, Theorem 1), Bapat (2014), and Berman and Plemmons (1994).
