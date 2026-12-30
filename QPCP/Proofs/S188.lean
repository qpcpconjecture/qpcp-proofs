import QPCP.Statements

namespace QPCP.Proof

open Matrix Real

-- Volume VII, Lemma 6.2. The three half-angle coordinates pair
-- the six trigonometric terms so each sine and cosine occurs once.
namespace S188Aux

private theorem bound (x y z : ℝ) :
    (cos (x + y) + cos (y - x) + cos (x + z) - cos (z - x) +
      sin (y + z) + sin (y - z)) / 2 ≤ 3 / 2 := by
  calc
    _ = cos x * cos y - sin x * sin z + sin y * cos z := by
      rw [cos_add, cos_sub, cos_add, cos_sub, sin_add, sin_sub]
      ring
    _ ≤ _ := by
      -- Twice the gap is a sum of these three squares.
      linear_combination
        (sq_nonneg (cos x - cos y) + sq_nonneg (sin x + sin z) + sq_nonneg (sin y - cos z) +
        sin_sq_add_cos_sq x + sin_sq_add_cos_sq y + sin_sq_add_cos_sq z) / 2

private theorem phases (α β γ : ℝ) :
    (cos β + cos (γ - α) + cos α - cos (γ - β) + sin γ + sin (β - α)) / 2 ≤ 3 / 2 := by
  have h := bound ((α + β - γ) / 2) ((β + γ - α) / 2) ((γ + α - β) / 2)
  ring_nf at h ⊢
  exact h

end S188Aux

open S188Aux

theorem S188 : QPCP.Statement.S188 := by
  intro α β γ X Y Z O v
  refine le_trans (le_of_eq ?_) (phases α β γ)
  simp [energyOn, O, X, Y, Z, v, mulVec, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, cos_sub, sin_sub]
  ring

end QPCP.Proof
