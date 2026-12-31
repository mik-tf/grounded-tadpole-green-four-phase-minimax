import Mathlib.Tactic
import TadpoleMinimax.Defs

noncomputable section

namespace TadpoleMinimax

open Matrix

lemma L_tadpole_eq_L_pot (z x y h : ℝ) :
    L_tadpole z x y h = L_pot ![z, x, y, x, h - 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [L_tadpole, L_pot, Matrix.diagonal] <;> ring

lemma schurDenom_pos {z x y h : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : 2 ≤ h) :
    0 < schurDenom z x y h := by
  unfold schurDenom
  have hh_pos : (0 : ℝ) < h := by linarith
  have hinv : 1 / h ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hh
  have hu : (0 : ℝ) < z + 1 - 1 / h := by linarith
  positivity

lemma G_symm_transpose (z x y h : ℝ) : (G_symm z x y h)ᵀ = G_symm z x y h := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [G_symm, Matrix.transpose_apply]

lemma G_symm_pos {z x y h : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : 2 ≤ h)
    (i j : Fin 5) : 0 < G_symm z x y h i j := by
  have hD : 0 < schurDenom z x y h := schurDenom_pos hz hx hy hh
  have hh_pos : (0 : ℝ) < h := by linarith
  have hx2 : (0 : ℝ) < x + 2 := by linarith
  have hinv : 1 / h ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hh
  have hu : (0 : ℝ) < z + 1 - 1 / h := by linarith
  have hg00 : 0 < (x * y + 2 * x + 2 * y + 2) / schurDenom z x y h := by positivity
  have hg01 : 0 < (y + 2) / schurDenom z x y h := by positivity
  have hg02 : 0 < 2 / schurDenom z x y h := by positivity
  have hg11 : 0 < ((z + 1 - 1 / h) * x * y + 2 * (z + 1 - 1 / h) * x + 2 * (z + 1 - 1 / h) * y +
      3 * (z + 1 - 1 / h) + 2 * x * y + 4 * x + 3 * y + 4) / ((x + 2) * schurDenom z x y h) := by
    positivity
  have hg12 : 0 < (z + 1 - 1 / h + 2) / schurDenom z x y h := by positivity
  have hg13 : 0 < (z + 1 - 1 / h + y + 4) / ((x + 2) * schurDenom z x y h) := by positivity
  have hg22 : 0 < ((z + 1 - 1 / h) * x + 2 * (z + 1 - 1 / h) + 2 * x + 2) / schurDenom z x y h := by
    positivity
  fin_cases i <;> fin_cases j <;> simp only [G_symm, Matrix.of_apply] <;>
    (try positivity)
  all_goals first
    | exact hg00 | exact hg01 | exact hg02 | exact hg11 | exact hg12 | exact hg13 | exact hg22
    | exact div_pos hg00 hh_pos | exact div_pos hg01 hh_pos | exact div_pos hg02 hh_pos
    | exact add_pos (div_pos one_pos hh_pos) (div_pos hg00 (mul_pos hh_pos hh_pos))

lemma tadpole_inv_right {z x y h : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : 2 ≤ h) :
    L_tadpole z x y h * G_symm z x y h = 1 := by
  have hD : schurDenom z x y h ≠ 0 := ne_of_gt (schurDenom_pos hz hx hy hh)
  have hh0 : h ≠ 0 := by linarith
  have hx2 : x + 2 ≠ 0 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_five, L_tadpole, G_symm] <;>
    field_simp [hD, hh0, hx2] <;>
    simp only [schurDenom] <;>
    field_simp [hh0] <;>
    ring

lemma tadpole_inv_left {z x y h : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : 2 ≤ h) :
    G_symm z x y h * L_tadpole z x y h = 1 := by
  have hL_sym : (L_tadpole z x y h)ᵀ = L_tadpole z x y h := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L_tadpole, Matrix.transpose_apply]
  have hR := congrArg Matrix.transpose (tadpole_inv_right hz hx hy hh)
  rw [Matrix.transpose_mul, G_symm_transpose, hL_sym, Matrix.transpose_one] at hR
  exact hR

lemma L_pot_quad_form (w v : Fin 5 → ℝ) :
    dotProduct v (L_pot w *ᵥ v) =
      (v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + (v 2 - v 3) ^ 2 + (v 3 - v 0) ^ 2 +
      (v 0 - v 4) ^ 2 + (v 4) ^ 2 + ∑ i : Fin 5, w i * (v i) ^ 2 := by
  simp [dotProduct, Matrix.mulVec, L_pot, L_tadpole, Matrix.add_apply,
    Matrix.diagonal_apply, Fin.sum_univ_five]
  ring

lemma L_pot_pos_def {w : Fin 5 → ℝ} (hw : ∀ i, 0 ≤ w i) {v : Fin 5 → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v (L_pot w *ᵥ v) := by
  rw [L_pot_quad_form]
  have hsum : 0 ≤ ∑ i : Fin 5, w i * (v i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg (v i)))
  have hsq : 0 ≤ (v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + (v 2 - v 3) ^ 2 +
      (v 3 - v 0) ^ 2 + (v 0 - v 4) ^ 2 + (v 4) ^ 2 := by positivity
  by_contra hle
  push_neg at hle
  have hzero : (v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + (v 2 - v 3) ^ 2 +
      (v 3 - v 0) ^ 2 + (v 0 - v 4) ^ 2 + (v 4) ^ 2 = 0 := by linarith
  have h01 : (v 0 - v 1) ^ 2 = 0 := by
    linarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2), sq_nonneg (v 2 - v 3),
      sq_nonneg (v 3 - v 0), sq_nonneg (v 0 - v 4), sq_nonneg (v 4)]
  have h12 : (v 1 - v 2) ^ 2 = 0 := by
    linarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2), sq_nonneg (v 2 - v 3),
      sq_nonneg (v 3 - v 0), sq_nonneg (v 0 - v 4), sq_nonneg (v 4)]
  have h23 : (v 2 - v 3) ^ 2 = 0 := by
    linarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2), sq_nonneg (v 2 - v 3),
      sq_nonneg (v 3 - v 0), sq_nonneg (v 0 - v 4), sq_nonneg (v 4)]
  have h04 : (v 0 - v 4) ^ 2 = 0 := by
    linarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2), sq_nonneg (v 2 - v 3),
      sq_nonneg (v 3 - v 0), sq_nonneg (v 0 - v 4), sq_nonneg (v 4)]
  have h4s : (v 4) ^ 2 = 0 := by
    linarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2), sq_nonneg (v 2 - v 3),
      sq_nonneg (v 3 - v 0), sq_nonneg (v 0 - v 4), sq_nonneg (v 4)]
  have hv4 : v 4 = 0 := sq_eq_zero_iff.mp h4s
  have hv0 : v 0 = 0 := by linarith [sq_eq_zero_iff.mp h04]
  have hv1 : v 1 = 0 := by linarith [sq_eq_zero_iff.mp h01]
  have hv2 : v 2 = 0 := by linarith [sq_eq_zero_iff.mp h12]
  have hv3 : v 3 = 0 := by linarith [sq_eq_zero_iff.mp h23]
  apply hv
  ext i
  fin_cases i <;> simp [hv0, hv1, hv2, hv3, hv4]

end TadpoleMinimax
