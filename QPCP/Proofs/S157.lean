import QPCP.Statements

namespace QPCP.Proof

-- Consolidated report, 09, "Short comparisons can be combined".
-- Apply the two-term inequality to the residuals themselves.
namespace S157Aux

private theorem pair {a b : ℂ} {p q : ℝ} (ha : ‖a‖ ≤ p) (hb : ‖b‖ ≤ q) (x y : ℂ) :
    ‖a * x + b * y‖ ^ 2 ≤ (p ^ 2 + q ^ 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h : ‖a * x + b * y‖ ≤ p * ‖x‖ + q * ‖y‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  linear_combination sq_nonneg (p * ‖y‖ - q * ‖x‖)

end S157Aux

open S157Aux

theorem S157 : QPCP.Statement.S157 := by
  intro a b c d ha hb hc hd ψ
  let X (z : Fin 2) := ψ 1 0 z - a * ψ 0 0 z - b * ψ 0 1 z
  let Y (x : Fin 2) := ψ x 1 0 - c * ψ x 0 0 - d * ψ x 0 1
  let Z (y : Fin 2) := ψ 1 y 0 - (a + b * c) * ψ 0 y 0 - b * d * ψ 0 y 1
  -- These identities hold for arbitrary amplitudes, including entangled inputs.
  have z₀ : Z 0 = X 0 + b * Y 0 := by unfold X Y Z; ring
  have z₁ : Z 1 = c * X 0 + d * X 1 + (Y 1 + -a * Y 0) := by unfold X Y Z; ring
  have one : ‖(1 : ℂ)‖ ≤ 1 := norm_one.le
  have u := pair one hb (X 0) (Y 0)
  have v := pair hc hd (X 0) (X 1)
  have w := pair one (show ‖-a‖ ≤ 1 by rwa [norm_neg]) (Y 1) (Y 0)
  have t := pair one one (c * X 0 + d * X 1) (Y 1 + -a * Y 0)
  simp only [one_mul] at u w t
  change ∑ y, ‖Z y‖ ^ 2 ≤ 12 * ∑ z, ‖X z‖ ^ 2 + 6 * ∑ x, ‖Y x‖ ^ 2
  simp only [Fin.sum_univ_two, z₀, z₁]
  linear_combination u + t + 2 * v + 2 * w + 2 * sq_nonneg ‖X 1‖ + 2 * sq_nonneg ‖Y 1‖

end QPCP.Proof
