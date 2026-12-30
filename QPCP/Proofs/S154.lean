import QPCP.Statements

namespace QPCP.Proof

open Finset Real Polynomial.Chebyshev

-- Continuation 51, E40. Keep the sine factor on the left of the cosine
-- sum identity, so the weighted estimate includes the endpoint x = 0.
theorem S154 : QPCP.Statement.S154 := by
  intro s hs F
  have pos : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s from hs)
  constructor
  · simp [F, T_eval_one, pos.ne']
  intro x hx hx'
  let a := arccos (1 - 2 * x)
  have ha : cos a = 1 - 2 * x :=
    cos_arccos (by linear_combination 2 * hx') (sub_le_self _ (by positivity))
  have half : sin (a / 2) ^ 2 = x := by
    have e := cos_two_mul_eq_one_sub (a / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), ha] at e
    linear_combination e / 2
  let C := ∑ j ∈ range s, cos (a * j)
  have eval : F x = (s : ℝ)⁻¹ * C := by
    unfold F C
    rw [one_div, ← ha]
    simp only [T_real_cos, Int.cast_natCast, mul_comm a]
  rw [eval]
  constructor
  · have h : |C| ≤ s := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simpa only [sum_const, card_range, nsmul_eq_mul, mul_one] using
        sum_le_sum (s := range s) fun j _ => abs_cos_le_one (a * j)
    rw [abs_mul, abs_of_pos (inv_pos.mpr pos), inv_mul_le_iff₀ pos, mul_one]
    exact h
  -- Multiplication by x in the squared estimate supplies exactly this sine squared.
  have prog : sin (a / 2) * C = sin (s * a / 2) * cos ((s - 1) * a / 2) := by
    simpa only [add_zero] using sin_mul_sum_cos s a 0
  have unit (u v : ℝ) : (sin u * cos v) ^ 2 ≤ 1 := by
    rw [← sq_abs, abs_mul]
    apply pow_le_one₀ (by positivity)
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (abs_sin_le_one _)
  rw [← half, mul_pow, mul_left_comm, ← mul_pow, prog, one_div, inv_pow]
  exact mul_le_of_le_one_right (by positivity) (unit _ _)

end QPCP.Proof
