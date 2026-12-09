import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped InnerProductSpace


/-!
# The Pythagorean theorem, proved from the inner product

We prove Pythagoras twice:

1. `pythagoras_vectors`: the vector form. If two vectors `u` and `v` in the
   Euclidean plane are perpendicular, then the squared length of their sum is
   the sum of their squared lengths.
2. `pythagoras_triangle`: the school-geometry form. If the angle at `B` in a
   triangle `A B C` is a right angle, then `AC² = AB² + BC²`.

Neither proof quotes a ready-made Pythagorean theorem from Mathlib. The vector
form is derived by expanding the inner product of `u + v` with itself and
watching the two mixed terms vanish; the triangle form is then reduced to the
vector form by writing the hypotenuse as a sum of the two leg vectors.
-/

/-- **Pythagoras, vector form.** For perpendicular vectors `u` and `v` in the
Euclidean plane, `‖u + v‖² = ‖u‖² + ‖v‖²`. -/
theorem pythagoras_vectors {u v : EuclideanSpace ℝ (Fin 2)}
    (h : ⟪u, v⟫_ℝ = 0) : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  -- Step 1: turn every squared length into an inner product of a vector
  -- with itself, using `⟪x, x⟫ = ‖x‖²`.
  rw [← real_inner_self_eq_norm_sq (u + v), ← real_inner_self_eq_norm_sq u,
    ← real_inner_self_eq_norm_sq v]
  -- Step 2: expand `⟪u + v, u + v⟫` using linearity of the inner product in
  -- each argument. This produces four terms:
  -- `⟪u, u⟫ + ⟪u, v⟫ + (⟪v, u⟫ + ⟪v, v⟫)`.
  rw [inner_add_left, inner_add_right, inner_add_right]
  -- Step 3: the mixed terms are both zero. `⟪u, v⟫ = 0` is the hypothesis;
  -- `⟪v, u⟫ = 0` follows because the real inner product is symmetric.
  have hvu : ⟪v, u⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact h
  rw [h, hvu]
  -- Step 4: what remains is `⟪u, u⟫ + 0 + (0 + ⟪v, v⟫)`, which is the goal
  -- up to rearranging additions.
  ring

/-- **Pythagoras, triangle form.** Let `A`, `B`, `C` be points of the Euclidean
plane. If the angle at `B` is a right angle, expressed here as the vectors
`A - B` and `C - B` being perpendicular, then the square of the hypotenuse
`AC` equals the sum of the squares of the legs `AB` and `BC`. -/
theorem pythagoras_triangle {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : ⟪A - B, C - B⟫_ℝ = 0) :
    dist A C ^ 2 = dist A B ^ 2 + dist B C ^ 2 := by
  -- Step 1: apply the vector form to the two leg vectors `A - B` and `B - C`.
  -- They are perpendicular because `B - C = -(C - B)`, and negating a vector
  -- only negates its inner products, so `⟪A - B, B - C⟫ = -⟪A - B, C - B⟫ = 0`.
  have hvec : ‖(A - B) + (B - C)‖ ^ 2 = ‖A - B‖ ^ 2 + ‖B - C‖ ^ 2 := by
    apply pythagoras_vectors
    have hneg : B - C = -(C - B) := by rw [neg_sub]
    rw [hneg, inner_neg_right, h, neg_zero]
  -- Step 2: the two leg vectors add up to the hypotenuse vector:
  -- `(A - B) + (B - C) = A - C`. This is pure vector algebra (`abel`).
  have hAC : (A - B) + (B - C) = A - C := by abel
  rw [hAC] at hvec
  -- Step 3: distances in the Euclidean plane are norms of differences,
  -- `dist X Y = ‖X - Y‖`, so `hvec` is exactly the claim.
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  exact hvec

/-- A concrete sanity check: the 3–4–5 triangle. The vectors `(3, 0)` and
`(0, 4)` are perpendicular, and the vector form gives `‖(3, 0) + (0, 4)‖² = 25`. -/
example : ‖EuclideanSpace.single (0 : Fin 2) (3 : ℝ)
      + EuclideanSpace.single (1 : Fin 2) (4 : ℝ)‖ ^ 2 = 25 := by
  have horth : ⟪EuclideanSpace.single (0 : Fin 2) (3 : ℝ),
      EuclideanSpace.single (1 : Fin 2) (4 : ℝ)⟫_ℝ = 0 := by
    simp [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
  have h := pythagoras_vectors horth
  simp [PiLp.norm_single] at h
  norm_num at h ⊢
  linarith

-- Transparency check: the proofs above depend only on Lean's three standard
-- axioms (`propext`, `Classical.choice`, `Quot.sound`), no `sorry`, no extra
-- axioms. The output of these commands is quoted in the README.
#print axioms pythagoras_vectors
#print axioms pythagoras_triangle
