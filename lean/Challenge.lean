import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic

noncomputable section

namespace TadpoleMinimax

def L_tadpole (z x y h : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of
    ![ ![3 + z, -1,    0,    -1,    -1],
       ![-1,    2 + x, -1,    0,     0],
       ![0,     -1,    2 + y, -1,    0],
       ![-1,    0,     -1,    2 + x, 0],
       ![-1,    0,     0,     0,     h] ]

def L_pot (w : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  L_tadpole 0 0 0 2 + Matrix.diagonal w

def schurDenom (z x y h : ℝ) : ℝ :=
  let u := z + 1 - 1 / h
  u * x * y + 2 * u * x + 2 * u * y + 2 * u + 2 * x * y + 4 * x + 2 * y

def G_symm (z x y h : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let u := z + 1 - 1 / h
  let D := schurDenom z x y h
  let g00 := (x * y + 2 * x + 2 * y + 2) / D
  let g01 := (y + 2) / D
  let g02 := 2 / D
  let g11 := (u * x * y + 2 * u * x + 2 * u * y + 3 * u + 2 * x * y + 4 * x + 3 * y + 4) / ((x + 2) * D)
  let g12 := (u + 2) / D
  let g13 := (u + y + 4) / ((x + 2) * D)
  let g22 := (u * x + 2 * u + 2 * x + 2) / D
  Matrix.of
    ![ ![g00,     g01,     g02,     g01,     g00 / h],
       ![g01,     g11,     g12,     g13,     g01 / h],
       ![g02,     g12,     g22,     g12,     g02 / h],
       ![g01,     g13,     g12,     g11,     g01 / h],
       ![g00 / h, g01 / h, g02 / h, g01 / h, 1 / h + g00 / (h * h)] ]

def hadamardSq (G : Matrix (Fin 5) (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => (G i j) ^ 2

def maxDiag (G : Matrix (Fin 5) (Fin 5) ℝ) : ℝ :=
  max (G 0 0) (max (G 1 1) (max (G 2 2) (max (G 3 3) (G 4 4))))

def F_circ (q : ℝ) : ℝ :=
  (1 / q + 2 / (q + 2) + 1 / (q + 4)) / 4

def S_K (q : ℝ) : ℝ :=
  (q ^ 4 + 8 * q ^ 3 + 22 * q ^ 2 + 24 * q + 16) / (q ^ 2 * (q + 2) ^ 2 * (q + 4) ^ 2)

def y_branch2 (x : ℝ) : ℝ :=
  (x + 1) * (5 * x + 1) / (5 * x + 8)

def S_branch2 (x : ℝ) : ℝ :=
  (5 * x + 6) * (5 * x + 8) / ((x + 2) * (5 * x + 1) * (5 * x + 11))

def w_branch1 (M : ℝ) : Fin 5 → ℝ := ![0, 0, M, 0, 0]

def w_branch2 (x : ℝ) : Fin 5 → ℝ := ![0, x, y_branch2 x, x, 0]

def w_branch3 (q : ℝ) : Fin 5 → ℝ := ![q - 1 / 2, q, q, q, 0]

def w_branch4 (q h : ℝ) : Fin 5 → ℝ := ![q - 1 + 1 / h, q, q, q, h - 2]

def p_branch1 (M : ℝ) : Fin 5 → ℝ := ![0, 0, (1 + 3 * M) ^ 2 / 9, 0, 0]

def p_branch2 (x : ℝ) : Fin 5 → ℝ :=
  let d2 := 625 * x ^ 4 + 3500 * x ^ 3 + 8025 * x ^ 2 + 9460 * x + 4748
  let num := (x + 2) ^ 2 * (5 * x + 1) ^ 2 * (5 * x + 11) ^ 2
  let p1 := num / d2
  let p2 := num * (25 * x ^ 2 + 80 * x + 43) / ((5 * x + 8) ^ 2 * d2)
  ![0, p1, p2, p1, 0]

def p_branch3 (q : ℝ) : Fin 5 → ℝ :=
  let pc := 1 / S_K q
  ![pc, pc, pc, pc, 0]

def p_branch4 (q h : ℝ) : Fin 5 → ℝ :=
  let p1 := 1 / S_K q
  let p4 := (h ^ 2 - 1) ^ 2 / (h ^ 2 + 1)
  let p0 := p1 - p4 / h ^ 2
  ![p0, p1, p1, p1, p4]

theorem tadpole_inv_right {z x y h : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : 2 ≤ h) :
    L_tadpole z x y h * G_symm z x y h = 1 := by
  sorry

theorem matrix_remainder_identity {L G H D : Matrix (Fin 5) (Fin 5) ℝ}
    (hLG : L * G = 1) (hHG : H * (L + D) = 1) :
    H - G + G * D * G = G * D * H * D * G := by
  sorry

theorem kkt_global_minimax_sufficient
    {w w' : Fin 5 → ℝ} (hw' : ∀ i, 0 ≤ w' i) (hsum : ∑ j : Fin 5, w' j = ∑ j : Fin 5, w j)
    (hne : w' ≠ w) {G H : Matrix (Fin 5) (Fin 5) ℝ}
    (hG : L_pot w * G = 1) (hG_sym : Matrix.transpose G = G) (hG_pos : ∀ i j, 0 < G i j)
    (hH : L_pot w' * H = 1)
    {p : Fin 5 → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i) (hp_pos : 0 < ∑ i : Fin 5, p i)
    {S : ℝ} (hS_le : ∀ i, G i i ≤ S) (hS_eq : ∀ i, 0 < p i → G i i = S)
    (hKp_le : ∀ j, Matrix.mulVec (hadamardSq G) p j ≤ 1)
    (hKp_eq : ∀ j, 0 < w j → Matrix.mulVec (hadamardSq G) p j = 1)
    (hw_nonneg : ∀ j, 0 ≤ w j) :
    maxDiag G < maxDiag H := by
  sorry

theorem phase1_optimal_unique {M : ℝ} (hM0 : 0 < M) (hM1 : M ≤ 1 / 8)
    {w' : Fin 5 → ℝ} (hw' : ∀ i, 0 ≤ w' i) (hsum : ∑ j : Fin 5, w' j = M)
    (hne : w' ≠ w_branch1 M) {H : Matrix (Fin 5) (Fin 5) ℝ} (hH : L_pot w' * H = 1) :
    3 / (1 + 3 * M) < maxDiag H := by
  sorry

theorem phase2_optimal_unique {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    {w' : Fin 5 → ℝ} (hw' : ∀ i, 0 ≤ w' i)
    (hsum : ∑ j : Fin 5, w' j = 2 * x + y_branch2 x)
    (hne : w' ≠ w_branch2 x) {H : Matrix (Fin 5) (Fin 5) ℝ} (hH : L_pot w' * H = 1) :
    S_branch2 x < maxDiag H := by
  sorry

theorem phase3_optimal_unique {q : ℝ} (hq0 : 1 / 2 ≤ q) (hq1 : 2 * q ^ 3 + 9 * q ^ 2 + 4 * q - 6 ≤ 0)
    {w' : Fin 5 → ℝ} (hw' : ∀ i, 0 ≤ w' i)
    (hsum : ∑ j : Fin 5, w' j = 4 * q - 1 / 2)
    (hne : w' ≠ w_branch3 q) {H : Matrix (Fin 5) (Fin 5) ℝ} (hH : L_pot w' * H = 1) :
    F_circ q < maxDiag H := by
  sorry

theorem phase4_optimal_unique {q h : ℝ} (hq : 0 < q) (hh : 2 ≤ h)
    (hF : F_circ q = h / (h ^ 2 - 1))
    {w' : Fin 5 → ℝ} (hw' : ∀ i, 0 ≤ w' i)
    (hsum : ∑ j : Fin 5, w' j = 4 * q - 3 + h + 1 / h)
    (hne : w' ≠ w_branch4 q h) {H : Matrix (Fin 5) (Fin 5) ℝ} (hH : L_pot w' * H = 1) :
    F_circ q < maxDiag H := by
  sorry

end TadpoleMinimax
