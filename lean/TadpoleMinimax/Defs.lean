import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic

noncomputable section

namespace TadpoleMinimax

/-- Grounded 5x5 tadpole matrix L(z, x, y, h) on C4 (vertices 0,1,2,3) + grounded stem (vertex 4). -/
def L_tadpole (z x y h : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of
    ![ ![3 + z, -1,    0,    -1,    -1],
       ![-1,    2 + x, -1,    0,     0],
       ![0,     -1,    2 + y, -1,    0],
       ![-1,    0,     -1,    2 + x, 0],
       ![-1,    0,     0,     0,     h] ]

/-- Grounded Laplacian L_0 + diag(w) on C4 + P1 tadpole. -/
def L_pot (w : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  L_tadpole 0 0 0 2 + Matrix.diagonal w

/-- Schur-reduced cycle denominator D(u, x, y) where u = z + 1 - 1/h. -/
def schurDenom (z x y h : ℝ) : ℝ :=
  let u := z + 1 - 1 / h
  u * x * y + 2 * u * x + 2 * u * y + 2 * u + 2 * x * y + 4 * x + 2 * y

/-- Closed-form 5x5 inverse Green's matrix G(z, x, y, h) in the reflection-symmetric sector. -/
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

/-- Entrywise Hadamard square K_ij = G_ij^2. -/
def hadamardSq (G : Matrix (Fin 5) (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => (G i j) ^ 2

/-- Maximum diagonal entry of a 5x5 matrix. -/
def maxDiag (G : Matrix (Fin 5) (Fin 5) ℝ) : ℝ :=
  max (G 0 0) (max (G 1 1) (max (G 2 2) (max (G 3 3) (G 4 4))))

/-- Circulant C4 Green diagonal F(q) = (1/q + 2/(q+2) + 1/(q+4))/4. -/
def F_circ (q : ℝ) : ℝ :=
  (1 / q + 2 / (q + 2) + 1 / (q + 4)) / 4

/-- Circulant Hadamard-square row sum S_K(q) = -F'(q). -/
def S_K (q : ℝ) : ℝ :=
  (q ^ 4 + 8 * q ^ 3 + 22 * q ^ 2 + 24 * q + 16) / (q ^ 2 * (q + 2) ^ 2 * (q + 4) ^ 2)

/-- Branch 2 antipodal weight y(x) = (x+1)(5x+1)/(5x+8). -/
def y_branch2 (x : ℝ) : ℝ :=
  (x + 1) * (5 * x + 1) / (5 * x + 8)

/-- Branch 2 minimax value S_2(x). -/
def S_branch2 (x : ℝ) : ℝ :=
  (5 * x + 6) * (5 * x + 8) / ((x + 2) * (5 * x + 1) * (5 * x + 11))

/-- Phase 1 potential vector w(M) = (0, 0, M, 0, 0). -/
def w_branch1 (M : ℝ) : Fin 5 → ℝ := ![0, 0, M, 0, 0]

/-- Phase 2 potential vector w(x) = (0, x, y_branch2 x, x, 0). -/
def w_branch2 (x : ℝ) : Fin 5 → ℝ := ![0, x, y_branch2 x, x, 0]

/-- Phase 3 potential vector w(q) = (q - 1/2, q, q, q, 0). -/
def w_branch3 (q : ℝ) : Fin 5 → ℝ := ![q - 1 / 2, q, q, q, 0]

/-- Phase 4 potential vector w(q, h) = (q - 1 + 1/h, q, q, q, h - 2). -/
def w_branch4 (q h : ℝ) : Fin 5 → ℝ := ![q - 1 + 1 / h, q, q, q, h - 2]

/-- Phase 1 KKT multiplier vector p. -/
def p_branch1 (M : ℝ) : Fin 5 → ℝ := ![0, 0, (1 + 3 * M) ^ 2 / 9, 0, 0]

/-- Phase 2 KKT multiplier vector p. -/
def p_branch2 (x : ℝ) : Fin 5 → ℝ :=
  let d2 := 625 * x ^ 4 + 3500 * x ^ 3 + 8025 * x ^ 2 + 9460 * x + 4748
  let num := (x + 2) ^ 2 * (5 * x + 1) ^ 2 * (5 * x + 11) ^ 2
  let p1 := num / d2
  let p2 := num * (25 * x ^ 2 + 80 * x + 43) / ((5 * x + 8) ^ 2 * d2)
  ![0, p1, p2, p1, 0]

/-- Phase 3 KKT multiplier vector p. -/
def p_branch3 (q : ℝ) : Fin 5 → ℝ :=
  let pc := 1 / S_K q
  ![pc, pc, pc, pc, 0]

/-- Phase 4 KKT multiplier vector p. -/
def p_branch4 (q h : ℝ) : Fin 5 → ℝ :=
  let p1 := 1 / S_K q
  let p4 := (h ^ 2 - 1) ^ 2 / (h ^ 2 + 1)
  let p0 := p1 - p4 / h ^ 2
  ![p0, p1, p1, p1, p4]

end TadpoleMinimax
