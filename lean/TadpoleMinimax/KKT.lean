import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TadpoleMinimax.Inverses

noncomputable section

namespace TadpoleMinimax

open Matrix

lemma matrix_remainder_identity {L G H D : Matrix (Fin 5) (Fin 5) ℝ}
    (hLG : L * G = 1) (hHG : H * (L + D) = 1) :
    H - G + G * D * G = G * D * H * D * G := by
  have hGL : G * L = 1 := mul_eq_one_comm.2 hLG
  have hLH : (L + D) * H = 1 := mul_eq_one_comm.2 hHG
  have h1 : H * L * G = H := by
    calc
      H * L * G = H * (L * G) := by rw [Matrix.mul_assoc]
      _ = H := by rw [hLG, Matrix.mul_one]
  have hadd1 : H + H * D * G = G := by
    calc
      H + H * D * G = H * L * G + H * D * G := by rw [h1]
      _ = H * (L + D) * G := by noncomm_ring
      _ = G := by rw [hHG, Matrix.one_mul]
  have hGH1 : G - H = H * D * G := (eq_sub_of_add_eq' hadd1).symm
  have h2 : G * L * H = H := by rw [hGL, Matrix.one_mul]
  have hadd2 : H + G * D * H = G := by
    calc
      H + G * D * H = G * L * H + G * D * H := by rw [h2]
      _ = G * ((L + D) * H) := by noncomm_ring
      _ = G := by rw [hLH, Matrix.mul_one]
  have hGH2 : G - H = G * D * H := (eq_sub_of_add_eq' hadd2).symm
  calc
    H - G + G * D * G = G * D * G - (G - H) := by abel
    _ = G * D * G - G * D * H := by rw [hGH2]
    _ = G * D * (G - H) := by rw [Matrix.mul_sub]
    _ = G * D * (H * D * G) := by rw [hGH1]
    _ = G * D * H * D * G := by simp only [Matrix.mul_assoc]

lemma L_pot_inv_symm {w : Fin 5 → ℝ} {H : Matrix (Fin 5) (Fin 5) ℝ}
    (hH : L_pot w * H = 1) : Hᵀ = H := by
  have hLw_sym : (L_pot w)ᵀ = L_pot w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L_pot, L_tadpole, Matrix.transpose_apply]
  have hHt : Hᵀ * L_pot w = 1 := by
    have ht := congrArg Matrix.transpose hH
    simpa [Matrix.transpose_mul, hLw_sym, Matrix.transpose_one] using ht
  calc
    Hᵀ = Hᵀ * (L_pot w * H) := by rw [hH, Matrix.mul_one]
    _ = (Hᵀ * L_pot w) * H := by rw [Matrix.mul_assoc]
    _ = H := by rw [hHt, Matrix.one_mul]

lemma L_pot_inv_pos_def {w : Fin 5 → ℝ} (hw : ∀ i, 0 ≤ w i)
    {H : Matrix (Fin 5) (Fin 5) ℝ} (hH : L_pot w * H = 1)
    {u : Fin 5 → ℝ} (hu : u ≠ 0) :
    0 < dotProduct u (H *ᵥ u) := by
  set v : Fin 5 → ℝ := H *ᵥ u
  have hv : v ≠ 0 := by
    intro h0
    apply hu
    have : L_pot w *ᵥ v = L_pot w *ᵥ 0 := by rw [h0]
    simpa [v, Matrix.mulVec_mulVec, hH] using this
  have hquad : dotProduct u (H *ᵥ u) = dotProduct v (L_pot w *ᵥ v) := by
    have hLv : L_pot w *ᵥ v = u := by
      simp [v, Matrix.mulVec_mulVec, hH]
    calc
      dotProduct u (H *ᵥ u) = dotProduct (L_pot w *ᵥ v) v := by rw [hLv]
      _ = dotProduct v (L_pot w *ᵥ v) := dotProduct_comm _ _
  rw [hquad]
  exact L_pot_pos_def hw hv

lemma diag_remainder_pos {w w' : Fin 5 → ℝ} (hw' : ∀ i, 0 ≤ w' i)
    {G H : Matrix (Fin 5) (Fin 5) ℝ}
    (hG : L_pot w * G = 1) (hG_sym : Gᵀ = G) (hG_pos : ∀ i j, 0 < G i j)
    (hH : L_pot w' * H = 1) (hne : w' ≠ w) (i : Fin 5) :
    0 < H i i - G i i + ∑ j : Fin 5, (G i j) ^ 2 * (w' j - w j) := by
  let δ : Fin 5 → ℝ := fun j => w' j - w j
  let D : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal δ
  have hLw' : L_pot w' = L_pot w + D := by
    ext a b
    by_cases hab : a = b <;> simp [L_pot, D, δ, Matrix.diagonal_apply, hab]
  have hH_left : H * (L_pot w + D) = 1 := by
    rw [← hLw']
    exact mul_eq_one_comm.2 hH
  have hrem := matrix_remainder_identity hG hH_left
  have hentry : H i i - G i i + (G * D * G) i i = (G * D * H * D * G) i i := by
    have := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M i i) hrem
    simpa [Matrix.add_apply, Matrix.sub_apply] using this
  have hGDG : (G * D * G) i i = ∑ j : Fin 5, (G i j) ^ 2 * δ j := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.mul_apply]
    have hdiag : (∑ l : Fin 5, G i l * D l j) = G i j * δ j := by
      simp [D, Matrix.diagonal_apply]
    rw [hdiag]
    have hji : G j i = G i j := by
      have := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M i j) hG_sym
      simpa [Matrix.transpose_apply] using this
    rw [hji]
    ring
  let u : Fin 5 → ℝ := fun k => δ k * G k i
  have hquad : (G * D * H * D * G) i i = dotProduct u (H *ᵥ u) := by
    have hDG : ∀ k : Fin 5, (D * G) k i = u k := by
      intro k
      rw [Matrix.mul_apply]
      simp [D, Matrix.diagonal_apply, u]
    have hGD : ∀ k : Fin 5, (G * D) i k = u k := by
      intro k
      rw [Matrix.mul_apply]
      have hki : G i k = G k i := by
        have := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M k i) hG_sym
        simpa [Matrix.transpose_apply] using this
      simp [D, Matrix.diagonal_apply, u, hki, mul_comm]
    calc
      (G * D * H * D * G) i i = ((G * D) * (H * (D * G))) i i := by
        simp only [Matrix.mul_assoc]
      _ = ∑ k : Fin 5, (G * D) i k * (H * (D * G)) k i := by rw [Matrix.mul_apply]
      _ = ∑ k : Fin 5, u k * ∑ l : Fin 5, H k l * (D * G) l i := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [hGD k, Matrix.mul_apply]
      _ = dotProduct u (H *ᵥ u) := by
        simp only [dotProduct, Matrix.mulVec]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        congr 1
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [hDG l]
  rw [← hGDG, hentry, hquad]
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hne
    ext k
    have hk : δ k * G k i = 0 := congrFun hu0 k
    have hGk : G k i ≠ 0 := ne_of_gt (hG_pos k i)
    have hdk : δ k = 0 := (mul_eq_zero.mp hk).resolve_right hGk
    exact eq_of_sub_eq_zero hdk
  exact L_pot_inv_pos_def hw' hH hu_ne

lemma le_maxDiag (G : Matrix (Fin 5) (Fin 5) ℝ) (i : Fin 5) : G i i ≤ maxDiag G := by
  fin_cases i <;> simp [maxDiag, le_max_iff]

lemma maxDiag_le {G : Matrix (Fin 5) (Fin 5) ℝ} {S : ℝ} (h : ∀ i : Fin 5, G i i ≤ S) :
    maxDiag G ≤ S := by
  simp only [maxDiag, max_le_iff]
  exact ⟨h 0, h 1, h 2, h 3, h 4⟩

theorem kkt_global_minimax_sufficient
    {w w' : Fin 5 → ℝ} (hw' : ∀ i, 0 ≤ w' i) (hsum : ∑ j : Fin 5, w' j = ∑ j : Fin 5, w j)
    (hne : w' ≠ w) {G H : Matrix (Fin 5) (Fin 5) ℝ}
    (hG : L_pot w * G = 1) (hG_sym : Gᵀ = G) (hG_pos : ∀ i j, 0 < G i j)
    (hH : L_pot w' * H = 1)
    {p : Fin 5 → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i) (hp_pos : 0 < ∑ i : Fin 5, p i)
    {S : ℝ} (hS_le : ∀ i, G i i ≤ S) (hS_eq : ∀ i, 0 < p i → G i i = S)
    (hKp_le : ∀ j, (hadamardSq G *ᵥ p) j ≤ 1)
    (hKp_eq : ∀ j, 0 < w j → (hadamardSq G *ᵥ p) j = 1)
    (hw_nonneg : ∀ j, 0 ≤ w j) :
    maxDiag G < maxDiag H := by
  have hex : ∃ i0 : Fin 5, 0 < p i0 := by
    by_contra hno
    push Not at hno
    have hle : ∑ i : Fin 5, p i ≤ 0 := Finset.sum_nonpos (fun i _ => hno i)
    linarith
  obtain ⟨i0, hi0⟩ := hex
  have hmaxG : maxDiag G = S := by
    apply le_antisymm (maxDiag_le hS_le)
    rw [← hS_eq i0 hi0]
    exact le_maxDiag G i0
  rw [hmaxG]
  have hstrict : S * ∑ i : Fin 5, p i < ∑ i : Fin 5, p i * H i i := by
    have hterm : ∀ i : Fin 5,
        p i * G i i - p i * ∑ j : Fin 5, (G i j) ^ 2 * (w' j - w j) ≤ p i * H i i := by
      intro i
      have hrem := diag_remainder_pos hw' hG hG_sym hG_pos hH hne i
      nlinarith [hp_nonneg i]
    have hi0_lt :
        p i0 * G i0 i0 - p i0 * ∑ j : Fin 5, (G i0 j) ^ 2 * (w' j - w j) < p i0 * H i0 i0 := by
      have hrem := diag_remainder_pos hw' hG hG_sym hG_pos hH hne i0
      nlinarith
    have hsum_lt :
        ∑ i : Fin 5, (p i * G i i - p i * ∑ j : Fin 5, (G i j) ^ 2 * (w' j - w j)) <
          ∑ i : Fin 5, p i * H i i :=
      Finset.sum_lt_sum (fun i _ => hterm i) ⟨i0, Finset.mem_univ i0, hi0_lt⟩
    rw [Finset.sum_sub_distrib] at hsum_lt
    have h_pG : ∑ i : Fin 5, p i * G i i = S * ∑ i : Fin 5, p i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rcases lt_or_eq_of_le (hp_nonneg i) with hi_pos | hi_zero
      · rw [hS_eq i hi_pos, mul_comm]
      · simp [← hi_zero]
    have h_Kp : ∑ i : Fin 5, p i * ∑ j : Fin 5, (G i j) ^ 2 * (w' j - w j) =
        ∑ j : Fin 5, (hadamardSq G *ᵥ p) j * (w' j - w j) := by
      simp only [Finset.mul_sum, Matrix.mulVec, dotProduct, hadamardSq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hji : G j i = G i j := by
        have := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M i j) hG_sym
        simpa [Matrix.transpose_apply] using this
      rw [hji]
      ring
    have h_nonpos : ∑ j : Fin 5, (hadamardSq G *ᵥ p) j * (w' j - w j) ≤ 0 := by
      have h_sub : ∑ j : Fin 5, (hadamardSq G *ᵥ p) j * (w' j - w j) =
          ∑ j : Fin 5, ((hadamardSq G *ᵥ p) j - 1) * (w' j - w j) := by
        have h_diff0 : ∑ j : Fin 5, (w' j - w j) = 0 := by
          rw [Finset.sum_sub_distrib, hsum, sub_self]
        calc
          ∑ j : Fin 5, (hadamardSq G *ᵥ p) j * (w' j - w j)
              = ∑ j : Fin 5, ((hadamardSq G *ᵥ p) j - 1) * (w' j - w j) +
                ∑ j : Fin 5, (w' j - w j) := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl (fun j _ => ?_)
                  ring
          _ = ∑ j : Fin 5, ((hadamardSq G *ᵥ p) j - 1) * (w' j - w j) := by
                rw [h_diff0, add_zero]
      rw [h_sub]
      refine Finset.sum_nonpos (fun j _ => ?_)
      rcases lt_or_eq_of_le (hw_nonneg j) with hw_pos | hw_zero
      · rw [hKp_eq j hw_pos, sub_self, zero_mul]
      · have h1 : (hadamardSq G *ᵥ p) j - 1 ≤ 0 := sub_nonpos.mpr (hKp_le j)
        have h2 : 0 ≤ w' j - w j := by linarith [hw' j, hw_zero]
        exact mul_nonpos_of_nonpos_of_nonneg h1 h2
    linarith
  have hmax_ge : ∑ i : Fin 5, p i * H i i ≤ (∑ i : Fin 5, p i) * maxDiag H := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun i _ => ?_)
    exact mul_le_mul_of_nonneg_left (le_maxDiag H i) (hp_nonneg i)
  have h_lt : S * ∑ i : Fin 5, p i < (∑ i : Fin 5, p i) * maxDiag H := lt_of_lt_of_le hstrict hmax_ge
  by_contra hle
  push Not at hle
  have h_le : (∑ i : Fin 5, p i) * maxDiag H ≤ S * ∑ i : Fin 5, p i := by
    calc
      (∑ i : Fin 5, p i) * maxDiag H ≤ (∑ i : Fin 5, p i) * S :=
        mul_le_mul_of_nonneg_left hle hp_pos.le
      _ = S * ∑ i : Fin 5, p i := mul_comm _ _
  linarith

end TadpoleMinimax
