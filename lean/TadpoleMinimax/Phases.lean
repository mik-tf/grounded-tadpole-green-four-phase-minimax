import Mathlib.Tactic
import TadpoleMinimax.KKT

noncomputable section

namespace TadpoleMinimax

open Matrix

lemma F_circ_strictAnti {a b : ℝ} (ha : 0 < a) (hab : a < b) : F_circ b < F_circ a := by
  unfold F_circ
  have hb : 0 < b := lt_trans ha hab
  have h1 : 1 / b < 1 / a := one_div_lt_one_div_of_lt ha hab
  have h2 : 2 / (b + 2) < 2 / (a + 2) :=
    div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
  have h3 : 1 / (b + 4) < 1 / (a + 4) := one_div_lt_one_div_of_lt (by linarith) (by linarith)
  linarith

lemma phase4_z_pos {q h : ℝ} (hq : 0 < q) (hh : 2 ≤ h) (hF : F_circ q = h / (h ^ 2 - 1)) :
    0 < q - 1 + 1 / h := by
  have hh_pos : 0 < h := by linarith
  have ha : 0 < 1 - 1 / h := by
    have hinv : 1 / h ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hh
    linarith
  have hcmp : F_circ q < F_circ (1 - 1 / h) := by
    rw [hF]
    unfold F_circ
    have h1p : 0 < h - 1 := by linarith
    have h3p : 0 < 3 * h - 1 := by linarith
    have h5p : 0 < 5 * h - 1 := by linarith
    have h1 : h - 1 ≠ 0 := h1p.ne'
    have h3 : 3 * h - 1 ≠ 0 := h3p.ne'
    have h5 : 5 * h - 1 ≠ 0 := h5p.ne'
    have hplus : h + 1 ≠ 0 := by linarith
    have t1 : 1 / (1 - 1 / h) = h / (h - 1) := by field_simp [hh_pos.ne', h1]
    have h2_eq : 1 - 1 / h + 2 = (3 * h - 1) / h := by field_simp [hh_pos.ne']; ring
    have t2 : 2 / (1 - 1 / h + 2) = 2 * h / (3 * h - 1) := by
      rw [h2_eq]; field_simp [hh_pos.ne', h3]
    have h4_eq : 1 - 1 / h + 4 = (5 * h - 1) / h := by field_simp [hh_pos.ne']; ring
    have t3 : 1 / (1 - 1 / h + 4) = h / (5 * h - 1) := by
      rw [h4_eq]; field_simp [hh_pos.ne', h5]
    have hid :
        (1 / (1 - 1 / h) + 2 / (1 - 1 / h + 2) + 1 / (1 - 1 / h + 4)) / 4 - h / (h ^ 2 - 1) =
          h ^ 2 * (7 * h * (h - 2) + 3) / ((h - 1) * (h + 1) * (3 * h - 1) * (5 * h - 1)) := by
      have hsq' : h ^ 2 - 1 = (h - 1) * (h + 1) := by ring
      rw [t1, t2, t3, hsq']
      have h13 : (h - 1) * (3 * h - 1) ≠ 0 := mul_ne_zero h1 h3
      have h135 : (h - 1) * (3 * h - 1) * (5 * h - 1) ≠ 0 := mul_ne_zero h13 h5
      have h1p' : (h - 1) * (h + 1) ≠ 0 := mul_ne_zero h1 hplus
      rw [div_add_div _ _ h1 h3, div_add_div _ _ h13 h5, div_div,
        div_sub_div _ _ (mul_ne_zero h135 (by norm_num)) h1p']
      have hden :
          ((h - 1) * (3 * h - 1) * (5 * h - 1) * 4) * ((h - 1) * (h + 1)) ≠ 0 := by positivity
      have hden2 : (h - 1) * (h + 1) * (3 * h - 1) * (5 * h - 1) ≠ 0 := by positivity
      rw [div_eq_div_iff hden hden2]
      ring
    have hm2 : 0 ≤ h - 2 := by linarith
    have hpos :
        0 < h ^ 2 * (7 * h * (h - 2) + 3) / ((h - 1) * (h + 1) * (3 * h - 1) * (5 * h - 1)) := by
      positivity
    linarith
  by_contra hle
  push Not at hle
  have hqle : q ≤ 1 - 1 / h := by linarith
  rcases eq_or_lt_of_le hqle with heq | hlt
  · rw [heq] at hcmp
    exact lt_irrefl _ hcmp
  · have := F_circ_strictAnti hq hlt
    linarith

lemma four_F_sq_gt_S_K {q : ℝ} (hq : 0 < q) : S_K q < 4 * (F_circ q) ^ 2 := by
  unfold S_K F_circ
  have hq2 : q + 2 ≠ 0 := by linarith
  have hq4 : q + 4 ≠ 0 := by linarith
  have hid :
      4 * ((1 / q + 2 / (q + 2) + 1 / (q + 4)) / 4) ^ 2 -
        (q ^ 4 + 8 * q ^ 3 + 22 * q ^ 2 + 24 * q + 16) / (q ^ 2 * (q + 2) ^ 2 * (q + 4) ^ 2) =
        (3 * q ^ 2 + 12 * q + 10) / (q * (q + 2) ^ 2 * (q + 4)) := by
    field_simp [hq.ne', hq2, hq4]
    ring
  have hpos : 0 < (3 * q ^ 2 + 12 * q + 10) / (q * (q + 2) ^ 2 * (q + 4)) := by positivity
  linarith

theorem phase1_optimal_unique {M : ℝ} (hM0 : 0 < M) (hM1 : M ≤ 1 / 8)
    {w' : Fin 5 → ℝ} (hw' : ∀ i, 0 ≤ w' i) (hsum : ∑ j : Fin 5, w' j = M)
    (hne : w' ≠ w_branch1 M) {H : Matrix (Fin 5) (Fin 5) ℝ} (hH : L_pot w' * H = 1) :
    3 / (1 + 3 * M) < maxDiag H := by
  let w := w_branch1 M
  let G := G_symm 0 0 M 2
  let p := p_branch1 M
  have hw_nonneg : ∀ i, 0 ≤ w i := by
    intro i; fin_cases i <;> simp [w, w_branch1, hM0.le]
  have hw_sum : ∑ j : Fin 5, w j = M := by
    simp [w, w_branch1, Fin.sum_univ_five]
  have hLG : L_pot w * G = 1 := by
    have hL : L_pot w = L_tadpole 0 0 M 2 := by
      rw [L_tadpole_eq_L_pot]
      congr 1
      ext i; fin_cases i <;> simp [w, w_branch1] <;> norm_num
    rw [hL]
    exact tadpole_inv_right le_rfl le_rfl hM0.le (by norm_num)
  have hG_sym : Gᵀ = G := G_symm_transpose 0 0 M 2
  have hG_pos : ∀ i j, 0 < G i j := G_symm_pos le_rfl le_rfl hM0.le (by norm_num)
  have hD : schurDenom 0 0 M 2 = 3 * M + 1 := by
    unfold schurDenom; ring
  have hDen0 : 1 + 3 * M ≠ 0 := by linarith
  have hG00_le : G 0 0 ≤ 3 / (1 + 3 * M) := by
    have hdiff : 3 / (1 + 3 * M) - G 0 0 = (1 - 2 * M) / (1 + 3 * M) := by
      simp [G, G_symm, hD]; field_simp [hDen0]; ring
    have : 0 ≤ (1 - 2 * M) / (1 + 3 * M) := div_nonneg (by linarith) (by linarith)
    linarith
  have hG11_le : G 1 1 ≤ 3 / (1 + 3 * M) := by
    have hdiff : 3 / (1 + 3 * M) - G 1 1 = (1 - 8 * M) / (4 * (1 + 3 * M)) := by
      simp [G, G_symm, hD]; field_simp [hDen0]; ring
    have : 0 ≤ (1 - 8 * M) / (4 * (1 + 3 * M)) := div_nonneg (by linarith) (by linarith)
    linarith
  have hG22 : G 2 2 = 3 / (1 + 3 * M) := by
    simp [G, G_symm, hD]; field_simp [hDen0]; ring
  have hG33_le : G 3 3 ≤ 3 / (1 + 3 * M) := by
    have hdiff : 3 / (1 + 3 * M) - G 3 3 = (1 - 8 * M) / (4 * (1 + 3 * M)) := by
      simp [G, G_symm, hD]; field_simp [hDen0]; ring
    have : 0 ≤ (1 - 8 * M) / (4 * (1 + 3 * M)) := div_nonneg (by linarith) (by linarith)
    linarith
  have hG44_le : G 4 4 ≤ 3 / (1 + 3 * M) := by
    have hdiff : 3 / (1 + 3 * M) - G 4 4 = (2 - 2 * M) / (1 + 3 * M) := by
      simp [G, G_symm, hD]; field_simp [hDen0]; ring
    have : 0 ≤ (2 - 2 * M) / (1 + 3 * M) := div_nonneg (by linarith) (by linarith)
    linarith
  have hS_le : ∀ i, G i i ≤ 3 / (1 + 3 * M) := by
    intro i; fin_cases i <;> [exact hG00_le; exact hG11_le; exact hG22.le; exact hG33_le; exact hG44_le]
  have hp_nonneg : ∀ i, 0 ≤ p i := by
    intro i; fin_cases i <;> simp [p, p_branch1] <;> positivity
  have hp_pos : 0 < ∑ i : Fin 5, p i := by
    simp [p, p_branch1, Fin.sum_univ_five]
    positivity
  have hS_eq : ∀ i, 0 < p i → G i i = 3 / (1 + 3 * M) := by
    intro i hi
    fin_cases i
    · simp [p, p_branch1] at hi
    · simp [p, p_branch1] at hi
    · exact hG22
    · simp [p, p_branch1] at hi
    · simp [p, p_branch1] at hi
  have hKp0 : (hadamardSq G *ᵥ p) 0 ≤ 1 := by
    have hid : (hadamardSq G *ᵥ p) 0 = 4 / 9 := by
      simp [Matrix.mulVec, dotProduct, hadamardSq, p, p_branch1, G, G_symm, hD, Fin.sum_univ_five]
      field_simp [hDen0]; ring
    linarith
  have hKp1 : (hadamardSq G *ᵥ p) 1 ≤ 1 := by
    have hid : (hadamardSq G *ᵥ p) 1 = 25 / 36 := by
      simp [Matrix.mulVec, dotProduct, hadamardSq, p, p_branch1, G, G_symm, hD, Fin.sum_univ_five]
      field_simp [hDen0]; ring
    linarith
  have hKp2 : (hadamardSq G *ᵥ p) 2 = 1 := by
    simp [Matrix.mulVec, dotProduct, hadamardSq, p, p_branch1, G, G_symm, hD, Fin.sum_univ_five]
    field_simp [hDen0]; ring
  have hKp3 : (hadamardSq G *ᵥ p) 3 ≤ 1 := by
    have hid : (hadamardSq G *ᵥ p) 3 = 25 / 36 := by
      simp [Matrix.mulVec, dotProduct, hadamardSq, p, p_branch1, G, G_symm, hD, Fin.sum_univ_five]
      field_simp [hDen0]; ring
    linarith
  have hKp4 : (hadamardSq G *ᵥ p) 4 ≤ 1 := by
    have hid : (hadamardSq G *ᵥ p) 4 = 1 / 9 := by
      simp [Matrix.mulVec, dotProduct, hadamardSq, p, p_branch1, G, G_symm, hD, Fin.sum_univ_five]
      field_simp [hDen0]; ring
    linarith
  have hKp_le : ∀ j, (hadamardSq G *ᵥ p) j ≤ 1 := by
    intro j; fin_cases j <;> [exact hKp0; exact hKp1; exact hKp2.le; exact hKp3; exact hKp4]
  have hKp_eq : ∀ j, 0 < w j → (hadamardSq G *ᵥ p) j = 1 := by
    intro j hj
    fin_cases j
    · simp [w, w_branch1] at hj
    · simp [w, w_branch1] at hj
    · exact hKp2
    · simp [w, w_branch1] at hj
    · simp [w, w_branch1] at hj
  have hmin := kkt_global_minimax_sufficient hw' (by rw [hsum, hw_sum]) hne hLG hG_sym hG_pos
    hH hp_nonneg hp_pos hS_le hS_eq hKp_le hKp_eq hw_nonneg
  have hmaxG : maxDiag G = 3 / (1 + 3 * M) := by
    apply le_antisymm (maxDiag_le hS_le)
    rw [← hG22]
    exact le_maxDiag G 2
  linarith

theorem phase2_optimal_unique {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    {w' : Fin 5 → ℝ} (hw' : ∀ i, 0 ≤ w' i)
    (hsum : ∑ j : Fin 5, w' j = 2 * x + y_branch2 x)
    (hne : w' ≠ w_branch2 x) {H : Matrix (Fin 5) (Fin 5) ℝ} (hH : L_pot w' * H = 1) :
    S_branch2 x < maxDiag H := by
  let w := w_branch2 x
  let y := y_branch2 x
  let G := G_symm 0 x y 2
  let p := p_branch2 x
  have hy_pos : 0 < y := by dsimp [y, y_branch2]; positivity
  have hw_nonneg : ∀ i, 0 ≤ w i := by
    intro i; fin_cases i <;> simp [w, w_branch2, hx0]
    exact hy_pos.le
  have hw_sum : ∑ j : Fin 5, w j = 2 * x + y := by
    simp [w, w_branch2, y, Fin.sum_univ_five]; ring
  have hLG : L_pot w * G = 1 := by
    have hL : L_pot w = L_tadpole 0 x y 2 := by
      rw [L_tadpole_eq_L_pot]
      congr 1
      ext i; fin_cases i <;> simp [w, w_branch2, y] <;> norm_num
    rw [hL]
    exact tadpole_inv_right le_rfl hx0 hy_pos.le (by norm_num)
  have hG_sym : Gᵀ = G := G_symm_transpose 0 x y 2
  have hG_pos : ∀ i j, 0 < G i j := G_symm_pos le_rfl hx0 hy_pos.le (by norm_num)
  have h58 : 5 * x + 8 ≠ 0 := by linarith
  have hD_fact : schurDenom 0 x y 2 = (x + 2) * (5 * x + 1) * (5 * x + 11) / (2 * (5 * x + 8)) := by
    unfold schurDenom; dsimp [y, y_branch2]; field_simp [h58]; ring
  have hx2 : x + 2 ≠ 0 := by linarith
  have h51 : 5 * x + 1 ≠ 0 := by linarith
  have h511 : 5 * x + 11 ≠ 0 := by linarith
  have hG00_le : G 0 0 ≤ S_branch2 x := by
    have hdiff : S_branch2 x - G 0 0 = (1 - 2 * x) * (5 * x + 6) / ((5 * x + 1) * (5 * x + 11)) := by
      simp [G, G_symm, S_branch2]; rw [hD_fact]; dsimp [y, y_branch2]
      field_simp [h58, hx2, h51, h511]; ring
    have : 0 ≤ (1 - 2 * x) * (5 * x + 6) / ((5 * x + 1) * (5 * x + 11)) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith
  have hG11 : G 1 1 = S_branch2 x := by
    simp [G, G_symm, S_branch2]; rw [hD_fact]; dsimp [y, y_branch2]
    field_simp [h58, hx2, h51, h511]; ring
  have hG22 : G 2 2 = S_branch2 x := by
    simp [G, G_symm, S_branch2]; rw [hD_fact]
    field_simp [h58, hx2, h51, h511]; ring
  have hG33 : G 3 3 = S_branch2 x := by
    simp [G, G_symm, S_branch2]; rw [hD_fact]; dsimp [y, y_branch2]
    field_simp [h58, hx2, h51, h511]; ring
  have hG44_le : G 4 4 ≤ S_branch2 x := by
    have hdiff : S_branch2 x - G 4 4 =
        (28 - 15 * x - 43 * x ^ 2 - 15 * x ^ 3) / ((x + 2) * (5 * x + 1) * (5 * x + 11)) := by
      simp [G, G_symm, S_branch2]; rw [hD_fact]; dsimp [y, y_branch2]
      field_simp [h58, hx2, h51, h511]; ring
    have hnum : 0 ≤ 28 - 15 * x - 43 * x ^ 2 - 15 * x ^ 3 := by
      have hx2_le : x ^ 2 ≤ 1 / 4 := by nlinarith
      have hx3_le : x ^ 3 ≤ 1 / 8 := by nlinarith
      linarith
    have : 0 ≤ (28 - 15 * x - 43 * x ^ 2 - 15 * x ^ 3) /
        ((x + 2) * (5 * x + 1) * (5 * x + 11)) := div_nonneg hnum (by positivity)
    linarith
  have hS_le : ∀ i, G i i ≤ S_branch2 x := by
    intro i; fin_cases i <;> [exact hG00_le; exact hG11.le; exact hG22.le; exact hG33.le; exact hG44_le]
  have hd2_pos : 0 < 625 * x ^ 4 + 3500 * x ^ 3 + 8025 * x ^ 2 + 9460 * x + 4748 := by positivity
  have hp_nonneg : ∀ i, 0 ≤ p i := by
    intro i; fin_cases i <;> simp [p, p_branch2] <;> positivity
  have hp_pos : 0 < ∑ i : Fin 5, p i := by
    simp [p, p_branch2, Fin.sum_univ_five]
    positivity
  have hS_eq : ∀ i, 0 < p i → G i i = S_branch2 x := by
    intro i hi
    fin_cases i
    · simp [p, p_branch2] at hi
    · exact hG11
    · exact hG22
    · exact hG33
    · simp [p, p_branch2] at hi
  have hKp1 : (hadamardSq G *ᵥ p) 1 = 1 := by
    simp [Matrix.mulVec, dotProduct, hadamardSq, p, p_branch2, G, G_symm, Fin.sum_univ_five]
    rw [hD_fact]; dsimp [y, y_branch2]
    field_simp [h58, hx2, h51, h511, hd2_pos.ne']; ring
  have hKp2 : (hadamardSq G *ᵥ p) 2 = 1 := by
    simp [Matrix.mulVec, dotProduct, hadamardSq, p, p_branch2, G, G_symm, Fin.sum_univ_five]
    rw [hD_fact]
    field_simp [h58, hx2, h51, h511, hd2_pos.ne']; ring
  have hKp3 : (hadamardSq G *ᵥ p) 3 = 1 := by
    simp [Matrix.mulVec, dotProduct, hadamardSq, p, p_branch2, G, G_symm, Fin.sum_univ_five]
    rw [hD_fact]; dsimp [y, y_branch2]
    field_simp [h58, hx2, h51, h511, hd2_pos.ne']; ring
  have hKp0 : (hadamardSq G *ᵥ p) 0 ≤ 1 := by
    have hid : 1 - (hadamardSq G *ᵥ p) 0 =
        (x + 2) ^ 2 * (425 * x ^ 2 + 520 * x + 437) /
          (625 * x ^ 4 + 3500 * x ^ 3 + 8025 * x ^ 2 + 9460 * x + 4748) := by
      simp [Matrix.mulVec, dotProduct, hadamardSq, p, p_branch2, G, G_symm, Fin.sum_univ_five]
      rw [hD_fact]; dsimp [y, y_branch2]
      field_simp [h58, hx2, h51, h511, hd2_pos.ne']; ring
    have : 0 ≤ (x + 2) ^ 2 * (425 * x ^ 2 + 520 * x + 437) /
        (625 * x ^ 4 + 3500 * x ^ 3 + 8025 * x ^ 2 + 9460 * x + 4748) := by positivity
    linarith
  have hKp4 : (hadamardSq G *ᵥ p) 4 ≤ 1 := by
    have hid : 1 - (hadamardSq G *ᵥ p) 4 =
        (575 * x ^ 4 + 3180 * x ^ 3 + 7073 * x ^ 2 + 8052 * x + 3998) /
          (625 * x ^ 4 + 3500 * x ^ 3 + 8025 * x ^ 2 + 9460 * x + 4748) := by
      simp [Matrix.mulVec, dotProduct, hadamardSq, p, p_branch2, G, G_symm, Fin.sum_univ_five]
      rw [hD_fact]; dsimp [y, y_branch2]
      field_simp [h58, hx2, h51, h511, hd2_pos.ne']; ring
    have : 0 ≤ (575 * x ^ 4 + 3180 * x ^ 3 + 7073 * x ^ 2 + 8052 * x + 3998) /
        (625 * x ^ 4 + 3500 * x ^ 3 + 8025 * x ^ 2 + 9460 * x + 4748) := by positivity
    linarith
  have hKp_le : ∀ j, (hadamardSq G *ᵥ p) j ≤ 1 := by
    intro j; fin_cases j <;> [exact hKp0; exact hKp1.le; exact hKp2.le; exact hKp3.le; exact hKp4]
  have hKp_eq : ∀ j, 0 < w j → (hadamardSq G *ᵥ p) j = 1 := by
    intro j hj; fin_cases j
    · simp [w, w_branch2] at hj
    · exact hKp1
    · exact hKp2
    · exact hKp3
    · simp [w, w_branch2] at hj
  have hmin := kkt_global_minimax_sufficient hw' (by rw [hsum, hw_sum]) hne hLG hG_sym hG_pos
    hH hp_nonneg hp_pos hS_le hS_eq hKp_le hKp_eq hw_nonneg
  have hmaxG : maxDiag G = S_branch2 x := by
    apply le_antisymm (maxDiag_le hS_le)
    rw [← hG22]
    exact le_maxDiag G 2
  linarith

theorem phase3_optimal_unique {q : ℝ} (hq0 : 1 / 2 ≤ q) (hq1 : 2 * q ^ 3 + 9 * q ^ 2 + 4 * q - 6 ≤ 0)
    {w' : Fin 5 → ℝ} (hw' : ∀ i, 0 ≤ w' i)
    (hsum : ∑ j : Fin 5, w' j = 4 * q - 1 / 2)
    (hne : w' ≠ w_branch3 q) {H : Matrix (Fin 5) (Fin 5) ℝ} (hH : L_pot w' * H = 1) :
    F_circ q < maxDiag H := by
  let z3 := q - 1 / 2
  let w := w_branch3 q
  let G := G_symm z3 q q 2
  let p := p_branch3 q
  have hq_pos : 0 < q := by linarith
  have hz_nonneg : 0 ≤ z3 := by dsimp [z3]; linarith
  have hw_nonneg : ∀ i, 0 ≤ w i := by
    intro i; fin_cases i <;> simp [w, w_branch3, hq_pos.le]
    linarith
  have hw_sum : ∑ j : Fin 5, w j = 4 * q - 1 / 2 := by
    simp [w, w_branch3, Fin.sum_univ_five]; ring
  have hLG : L_pot w * G = 1 := by
    have hL : L_pot w = L_tadpole z3 q q 2 := by
      rw [L_tadpole_eq_L_pot]
      congr 1
      ext i; fin_cases i <;> simp [w, w_branch3, z3] <;> norm_num
    rw [hL]
    exact tadpole_inv_right hz_nonneg hq_pos.le hq_pos.le (by norm_num)
  have hG_sym : Gᵀ = G := G_symm_transpose z3 q q 2
  have hG_pos : ∀ i j, 0 < G i j := G_symm_pos hz_nonneg hq_pos.le hq_pos.le (by norm_num)
  have hq2 : q + 2 ≠ 0 := by linarith
  have hq4 : q + 4 ≠ 0 := by linarith
  have hD_fact : schurDenom z3 q q 2 = q * (q + 2) * (q + 4) := by
    have hu3 : z3 + 1 - 1 / 2 = q := by dsimp [z3]; ring
    unfold schurDenom; dsimp only; rw [hu3]; ring
  have hG00 : G 0 0 = F_circ q := by
    simp [G, G_symm, F_circ]; rw [hD_fact]; field_simp [hq_pos.ne', hq2, hq4]; ring
  have hG11 : G 1 1 = F_circ q := by
    simp [G, G_symm, F_circ]; rw [hD_fact]; dsimp [z3]; field_simp [hq_pos.ne', hq2, hq4]; ring
  have hG22 : G 2 2 = F_circ q := by
    simp [G, G_symm, F_circ]; rw [hD_fact]; dsimp [z3]; field_simp [hq_pos.ne', hq2, hq4]; ring
  have hG33 : G 3 3 = F_circ q := by
    have h31 : G 3 3 = G 1 1 := by simp [G, G_symm]
    rw [h31, hG11]
  have hG44_le : G 4 4 ≤ F_circ q := by
    have hdiff : F_circ q - G 4 4 =
        -(2 * q ^ 3 + 9 * q ^ 2 + 4 * q - 6) / (4 * q * (q + 2) * (q + 4)) := by
      simp [G, G_symm, F_circ]; rw [hD_fact]; field_simp [hq_pos.ne', hq2, hq4]; ring
    have : 0 ≤ -(2 * q ^ 3 + 9 * q ^ 2 + 4 * q - 6) / (4 * q * (q + 2) * (q + 4)) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  have hS_le : ∀ i, G i i ≤ F_circ q := by
    intro i; fin_cases i <;> [exact hG00.le; exact hG11.le; exact hG22.le; exact hG33.le; exact hG44_le]
  have hSK_pos : 0 < S_K q := by unfold S_K; positivity
  have hp_nonneg : ∀ i, 0 ≤ p i := by
    intro i; fin_cases i <;> simp [p, p_branch3, hSK_pos.le]
  have hp_pos : 0 < ∑ i : Fin 5, p i := by
    simp [p, p_branch3, Fin.sum_univ_five]
    positivity
  have hS_eq : ∀ i, 0 < p i → G i i = F_circ q := by
    intro i hi; fin_cases i
    · exact hG00
    · exact hG11
    · exact hG22
    · exact hG33
    · simp [p, p_branch3] at hi
  have hSK_ne : q ^ 4 + 8 * q ^ 3 + 22 * q ^ 2 + 24 * q + 16 ≠ 0 := by positivity
  have hKp0 : (hadamardSq G *ᵥ p) 0 = 1 := by
    simp [Matrix.mulVec, dotProduct, hadamardSq, p, p_branch3, S_K, G, G_symm, Fin.sum_univ_five]
    rw [hD_fact]
    field_simp [hq_pos.ne', hq2, hq4, hSK_ne]; ring
  have hKp1 : (hadamardSq G *ᵥ p) 1 = 1 := by
    simp [Matrix.mulVec, dotProduct, hadamardSq, p, p_branch3, S_K, G, G_symm, Fin.sum_univ_five]
    rw [hD_fact]; dsimp [z3]
    field_simp [hq_pos.ne', hq2, hq4, hSK_ne]; ring
  have hKp2 : (hadamardSq G *ᵥ p) 2 = 1 := by
    simp [Matrix.mulVec, dotProduct, hadamardSq, p, p_branch3, S_K, G, G_symm, Fin.sum_univ_five]
    rw [hD_fact]; dsimp [z3]
    field_simp [hq_pos.ne', hq2, hq4, hSK_ne]; ring
  have hKp3 : (hadamardSq G *ᵥ p) 3 = 1 := by
    simp [Matrix.mulVec, dotProduct, hadamardSq, p, p_branch3, S_K, G, G_symm, Fin.sum_univ_five]
    rw [hD_fact]; dsimp [z3]
    field_simp [hq_pos.ne', hq2, hq4, hSK_ne]; ring
  have hKp4 : (hadamardSq G *ᵥ p) 4 ≤ 1 := by
    have h4 : (hadamardSq G *ᵥ p) 4 = 1 / 4 := by
      simp [Matrix.mulVec, dotProduct, hadamardSq, p, p_branch3, S_K, G, G_symm, Fin.sum_univ_five]
      rw [hD_fact]
      field_simp [hq_pos.ne', hq2, hq4, hSK_ne]; ring
    linarith
  have hKp_le : ∀ j, (hadamardSq G *ᵥ p) j ≤ 1 := by
    intro j; fin_cases j <;> [exact hKp0.le; exact hKp1.le; exact hKp2.le; exact hKp3.le; exact hKp4]
  have hKp_eq : ∀ j, 0 < w j → (hadamardSq G *ᵥ p) j = 1 := by
    intro j hj; fin_cases j
    · exact hKp0
    · exact hKp1
    · exact hKp2
    · exact hKp3
    · simp [w, w_branch3] at hj
  have hmin := kkt_global_minimax_sufficient hw' (by rw [hsum, hw_sum]) hne hLG hG_sym hG_pos
    hH hp_nonneg hp_pos hS_le hS_eq hKp_le hKp_eq hw_nonneg
  have hmaxG : maxDiag G = F_circ q := by
    apply le_antisymm (maxDiag_le hS_le)
    rw [← hG00]
    exact le_maxDiag G 0
  linarith

theorem phase4_optimal_unique {q h : ℝ} (hq : 0 < q) (hh : 2 ≤ h)
    (hF : F_circ q = h / (h ^ 2 - 1))
    {w' : Fin 5 → ℝ} (hw' : ∀ i, 0 ≤ w' i)
    (hsum : ∑ j : Fin 5, w' j = 4 * q - 3 + h + 1 / h)
    (hne : w' ≠ w_branch4 q h) {H : Matrix (Fin 5) (Fin 5) ℝ} (hH : L_pot w' * H = 1) :
    F_circ q < maxDiag H := by
  let z := q - 1 + 1 / h
  let w := w_branch4 q h
  let G := G_symm z q q h
  let p := p_branch4 q h
  have hz_pos : 0 < z := phase4_z_pos hq hh hF
  have hh_pos : 0 < h := by linarith
  have hw_nonneg : ∀ i, 0 ≤ w i := by
    intro i; fin_cases i <;> simp [w, w_branch4, hq.le]
    · dsimp [z] at hz_pos
      linarith [show (1 / h : ℝ) = h⁻¹ from one_div h]
    · linarith
  have hw_sum : ∑ j : Fin 5, w j = 4 * q - 3 + h + 1 / h := by
    simp [w, w_branch4, Fin.sum_univ_five]; ring
  have hLG : L_pot w * G = 1 := by
    have hL : L_pot w = L_tadpole z q q h := by
      rw [L_tadpole_eq_L_pot]
      rfl
    rw [hL]
    exact tadpole_inv_right hz_pos.le hq.le hq.le hh
  have hG_sym : Gᵀ = G := G_symm_transpose z q q h
  have hG_pos : ∀ i j, 0 < G i j := G_symm_pos hz_pos.le hq.le hq.le hh
  have hq2 : q + 2 ≠ 0 := by linarith
  have hq4 : q + 4 ≠ 0 := by linarith
  have hsp : h ^ 2 - 1 ≠ 0 := by nlinarith
  have hD_fact : schurDenom z q q h = q * (q + 2) * (q + 4) := by
    have hu : z + 1 - 1 / h = q := by dsimp [z]; ring
    unfold schurDenom; dsimp only; rw [hu]; ring
  have hG00 : G 0 0 = F_circ q := by
    simp [G, G_symm, F_circ, hD_fact]; field_simp [hq.ne', hq2, hq4]; ring
  have hG11 : G 1 1 = F_circ q := by
    simp [G, G_symm, F_circ]; rw [hD_fact]; dsimp [z]
    field_simp [hq.ne', hq2, hq4, hh_pos.ne']; ring
  have hG22 : G 2 2 = F_circ q := by
    simp [G, G_symm, F_circ]; rw [hD_fact]; dsimp [z]
    field_simp [hq.ne', hq2, hq4, hh_pos.ne']; ring
  have hG33 : G 3 3 = F_circ q := by
    have h31 : G 3 3 = G 1 1 := by simp [G, G_symm]
    rw [h31, hG11]
  have hG44 : G 4 4 = F_circ q := by
    have h4 : G 4 4 = 1 / h + G 0 0 / (h * h) := by simp [G, G_symm]
    rw [h4, hG00, hF]
    field_simp [hh_pos.ne', hsp]; ring
  have hS_le : ∀ i, G i i ≤ F_circ q := by
    intro i; fin_cases i <;> [exact hG00.le; exact hG11.le; exact hG22.le; exact hG33.le; exact hG44.le]
  have hSK_pos : 0 < S_K q := by unfold S_K; positivity
  have hF_pos : 0 < F_circ q := by unfold F_circ; positivity
  have hp0_pos : 0 < p 0 := by
    dsimp [p, p_branch4]
    have h4F : S_K q < 4 * (F_circ q) ^ 2 := four_F_sq_gt_S_K hq
    have h5 : (4 : ℝ) < h ^ 2 + 1 := by nlinarith
    have hh2 : h ^ 2 + 1 ≠ 0 := by positivity
    have hp4_eq : (h ^ 2 - 1) ^ 2 / (h ^ 2 + 1) / h ^ 2 = 1 / ((h ^ 2 + 1) * (F_circ q) ^ 2) := by
      rw [hF]
      field_simp [hh_pos.ne', hsp, hh2]
    rw [hp4_eq]
    have h1 : 1 / ((h ^ 2 + 1) * (F_circ q) ^ 2) < 1 / (4 * (F_circ q) ^ 2) :=
      one_div_lt_one_div_of_lt (by positivity) (by nlinarith [sq_pos_of_pos hF_pos])
    have h2 : 1 / (4 * (F_circ q) ^ 2) < 1 / S_K q :=
      one_div_lt_one_div_of_lt hSK_pos h4F
    linarith
  have hp_nonneg : ∀ i, 0 ≤ p i := by
    intro i; fin_cases i
    · exact hp0_pos.le
    · simp [p, p_branch4, hSK_pos.le]
    · simp [p, p_branch4, hSK_pos.le]
    · simp [p, p_branch4, hSK_pos.le]
    · simp [p, p_branch4]; positivity
  have hp_pos : 0 < ∑ i : Fin 5, p i := by
    have hsum_ge : p 0 ≤ ∑ i : Fin 5, p i :=
      Finset.single_le_sum (fun i _ => hp_nonneg i) (Finset.mem_univ 0)
    linarith
  have hS_eq : ∀ i, 0 < p i → G i i = F_circ q := by
    intro i _; fin_cases i <;> [exact hG00; exact hG11; exact hG22; exact hG33; exact hG44]
  have hSK_ne : q ^ 4 + 8 * q ^ 3 + 22 * q ^ 2 + 24 * q + 16 ≠ 0 := by positivity
  have hh21 : h ^ 2 + 1 ≠ 0 := by positivity
  have hg01 : G 0 1 = (q + 2) / (q * (q + 2) * (q + 4)) := by simp [G, G_symm, hD_fact]
  have hg02 : G 0 2 = 2 / (q * (q + 2) * (q + 4)) := by simp [G, G_symm, hD_fact]
  have hg12 : G 1 2 = (q + 2) / (q * (q + 2) * (q + 4)) := by
    simp only [G, G_symm]; rw [hD_fact]; dsimp [z]
    field_simp [hq.ne', hq2, hq4, hh_pos.ne']; ring
  have hg13 : G 1 3 = 2 / (q * (q + 2) * (q + 4)) := by
    simp only [G, G_symm]; rw [hD_fact]; dsimp [z]
    field_simp [hq.ne', hq2, hq4, hh_pos.ne']; ring
  have hcirc0 : ((G 0 0) ^ 2 + (G 0 1) ^ 2 + (G 0 2) ^ 2 + (G 0 3) ^ 2) * (1 / S_K q) = 1 := by
    have hg03 : G 0 3 = G 0 1 := by simp [G, G_symm]
    rw [hG00, hg03, hg01, hg02]
    unfold F_circ S_K
    field_simp [hq.ne', hq2, hq4, hSK_ne]; ring
  have hcirc1 : ((G 1 0) ^ 2 + (G 1 1) ^ 2 + (G 1 2) ^ 2 + (G 1 3) ^ 2) * (1 / S_K q) = 1 := by
    have hg10 : G 1 0 = G 0 1 := by simp [G, G_symm]
    rw [hg10, hG11, hg01, hg12, hg13]
    unfold F_circ S_K
    field_simp [hq.ne', hq2, hq4, hSK_ne]; ring
  have hcirc2 : ((G 2 0) ^ 2 + (G 2 1) ^ 2 + (G 2 2) ^ 2 + (G 2 3) ^ 2) * (1 / S_K q) = 1 := by
    have hg20 : G 2 0 = G 0 2 := by simp [G, G_symm]
    have hg21 : G 2 1 = G 1 2 := by simp [G, G_symm]
    have hg23 : G 2 3 = G 1 2 := by simp [G, G_symm]
    rw [hg20, hg21, hG22, hg23, hg02, hg12]
    unfold F_circ S_K
    field_simp [hq.ne', hq2, hq4, hSK_ne]; ring
  have hcirc3 : ((G 3 0) ^ 2 + (G 3 1) ^ 2 + (G 3 2) ^ 2 + (G 3 3) ^ 2) * (1 / S_K q) = 1 := by
    have hg30 : G 3 0 = G 0 1 := by simp [G, G_symm]
    have hg31 : G 3 1 = G 1 3 := by simp [G, G_symm]
    have hg32 : G 3 2 = G 1 2 := by simp [G, G_symm]
    rw [hg30, hg31, hg32, hG33, hg01, hg13, hg12]
    unfold F_circ S_K
    field_simp [hq.ne', hq2, hq4, hSK_ne]; ring
  have hp_eq : p 2 = p 1 ∧ p 3 = p 1 ∧ p 0 = p 1 - p 4 / h ^ 2 := by simp [p, p_branch4]
  have hp1_val : p 1 = 1 / S_K q := by simp [p, p_branch4]
  have hp4_val : p 4 = (h ^ 2 - 1) ^ 2 / (h ^ 2 + 1) := by simp [p, p_branch4]
  have hKp0 : (hadamardSq G *ᵥ p) 0 = 1 := by
    simp only [Matrix.mulVec, dotProduct, hadamardSq, Fin.sum_univ_five]
    have h4c : G 0 4 = G 0 0 / h := by simp [G, G_symm]
    rw [hp_eq.1, hp_eq.2.1, hp_eq.2.2, h4c]
    have hre : (G 0 0) ^ 2 * (p 1 - p 4 / h ^ 2) + (G 0 1) ^ 2 * p 1 + (G 0 2) ^ 2 * p 1 +
        (G 0 3) ^ 2 * p 1 + (G 0 0 / h) ^ 2 * p 4 =
        ((G 0 0) ^ 2 + (G 0 1) ^ 2 + (G 0 2) ^ 2 + (G 0 3) ^ 2) * p 1 := by
      field_simp [hh_pos.ne']; ring
    rw [hre, hp1_val, hcirc0]
  have hKp1 : (hadamardSq G *ᵥ p) 1 = 1 := by
    simp only [Matrix.mulVec, dotProduct, hadamardSq, Fin.sum_univ_five]
    have h4c : G 1 4 = G 1 0 / h := by simp [G, G_symm]
    rw [hp_eq.1, hp_eq.2.1, hp_eq.2.2, h4c]
    have hre : (G 1 0) ^ 2 * (p 1 - p 4 / h ^ 2) + (G 1 1) ^ 2 * p 1 + (G 1 2) ^ 2 * p 1 +
        (G 1 3) ^ 2 * p 1 + (G 1 0 / h) ^ 2 * p 4 =
        ((G 1 0) ^ 2 + (G 1 1) ^ 2 + (G 1 2) ^ 2 + (G 1 3) ^ 2) * p 1 := by
      field_simp [hh_pos.ne']; ring
    rw [hre, hp1_val, hcirc1]
  have hKp2 : (hadamardSq G *ᵥ p) 2 = 1 := by
    simp only [Matrix.mulVec, dotProduct, hadamardSq, Fin.sum_univ_five]
    have h4c : G 2 4 = G 2 0 / h := by simp [G, G_symm]
    rw [hp_eq.1, hp_eq.2.1, hp_eq.2.2, h4c]
    have hre : (G 2 0) ^ 2 * (p 1 - p 4 / h ^ 2) + (G 2 1) ^ 2 * p 1 + (G 2 2) ^ 2 * p 1 +
        (G 2 3) ^ 2 * p 1 + (G 2 0 / h) ^ 2 * p 4 =
        ((G 2 0) ^ 2 + (G 2 1) ^ 2 + (G 2 2) ^ 2 + (G 2 3) ^ 2) * p 1 := by
      field_simp [hh_pos.ne']; ring
    rw [hre, hp1_val, hcirc2]
  have hKp3 : (hadamardSq G *ᵥ p) 3 = 1 := by
    simp only [Matrix.mulVec, dotProduct, hadamardSq, Fin.sum_univ_five]
    have h4c : G 3 4 = G 3 0 / h := by simp [G, G_symm]
    rw [hp_eq.1, hp_eq.2.1, hp_eq.2.2, h4c]
    have hre : (G 3 0) ^ 2 * (p 1 - p 4 / h ^ 2) + (G 3 1) ^ 2 * p 1 + (G 3 2) ^ 2 * p 1 +
        (G 3 3) ^ 2 * p 1 + (G 3 0 / h) ^ 2 * p 4 =
        ((G 3 0) ^ 2 + (G 3 1) ^ 2 + (G 3 2) ^ 2 + (G 3 3) ^ 2) * p 1 := by
      field_simp [hh_pos.ne']; ring
    rw [hre, hp1_val, hcirc3]
  have hKp4 : (hadamardSq G *ᵥ p) 4 = 1 := by
    simp only [Matrix.mulVec, dotProduct, hadamardSq, Fin.sum_univ_five]
    have hg40 : G 4 0 = G 0 0 / h := by simp [G, G_symm]
    have hg41 : G 4 1 = G 0 1 / h := by simp [G, G_symm]
    have hg42 : G 4 2 = G 0 2 / h := by simp [G, G_symm]
    have hg43 : G 4 3 = G 0 3 / h := by simp [G, G_symm]
    rw [hg40, hg41, hg42, hg43, hG44, hp_eq.1, hp_eq.2.1, hp_eq.2.2]
    have hsplit :
        (G 0 0 / h) ^ 2 * (p 1 - p 4 / h ^ 2) + (G 0 1 / h) ^ 2 * p 1 +
          (G 0 2 / h) ^ 2 * p 1 + (G 0 3 / h) ^ 2 * p 1 + (F_circ q) ^ 2 * p 4
        = (((G 0 0) ^ 2 + (G 0 1) ^ 2 + (G 0 2) ^ 2 + (G 0 3) ^ 2) * p 1) / h ^ 2 +
          (F_circ q) ^ 2 * (1 - 1 / h ^ 4) * p 4 := by
      rw [hG00]; field_simp [hh_pos.ne']; ring
    rw [hsplit, hp1_val, hcirc0, hF, hp4_val]
    field_simp [hh_pos.ne', hsp, hh21]
    ring
  have hKp_all : ∀ j, (hadamardSq G *ᵥ p) j = 1 := by
    intro j; fin_cases j <;> [exact hKp0; exact hKp1; exact hKp2; exact hKp3; exact hKp4]
  have hKp_le : ∀ j, (hadamardSq G *ᵥ p) j ≤ 1 := fun j => (hKp_all j).le
  have hKp_eq : ∀ j, 0 < w j → (hadamardSq G *ᵥ p) j = 1 := fun j _ => hKp_all j
  have hmin := kkt_global_minimax_sufficient hw' (by rw [hsum, hw_sum]) hne hLG hG_sym hG_pos
    hH hp_nonneg hp_pos hS_le hS_eq hKp_le hKp_eq hw_nonneg
  have hmaxG : maxDiag G = F_circ q := by
    apply le_antisymm (maxDiag_le hS_le)
    rw [← hG00]
    exact le_maxDiag G 0
  linarith

end TadpoleMinimax
