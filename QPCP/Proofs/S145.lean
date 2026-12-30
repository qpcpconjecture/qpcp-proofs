import QPCP.Statements

namespace QPCP.Proof

open Finset Real

-- Continuation 47, §3.6, (9). Use the point at the midpoint of the arc
-- as a common center for both coordinates. This needs only one weighted sum.
namespace S145Aux

private theorem center {n : ℕ} {w : Fin n → ℝ} (hw : ∑ i, w i = 1)
    (f : Fin n → ℝ) (c : ℝ) :
    (∑ i, w i * f i ^ 2) - (∑ i, w i * f i) ^ 2 ≤ ∑ i, w i * (f i - c) ^ 2 := by
  have expand (i) : w i * (f i - c) ^ 2 =
      w i * f i ^ 2 - 2 * c * (w i * f i) + w i * c ^ 2 := by ring
  simp only [expand, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hw, one_mul]
  linear_combination sq_nonneg ((∑ i, w i * f i) - c)

private theorem chord (x m : ℝ) :
    (cos x - cos m) ^ 2 + (sin x - sin m) ^ 2 ≤ (x - m) ^ 2 := by
  have h : 1 - (x - m) ^ 2 / 2 ≤ cos (x - m) := by apply one_sub_sq_div_two_le_cos
  rw [cos_sub] at h
  linear_combination 2 * h + sin_sq_add_cos_sq x + sin_sq_add_cos_sq m

end S145Aux

open S145Aux

theorem S145 : QPCP.Statement.S145 := by
  intro n p θ lo hi hp hP hθ P var
  let w (i : Fin n) := p i / P
  have hw : ∑ i, w i = 1 := by
    unfold w
    rw [← Finset.sum_div]
    exact div_self hP.ne'
  let m := (lo + hi) / 2
  have radius (i : Fin n) : (θ i - m) ^ 2 ≤ (hi - lo) ^ 2 / 4 := by
    have h := mul_nonneg (sub_nonneg.mpr (hθ i).1) (sub_nonneg.mpr (hθ i).2)
    unfold m
    linear_combination h
  have a := center hw (fun i => cos (θ i)) (cos m)
  have b := center hw (fun i => sin (θ i)) (sin m)
  refine (mul_le_mul_of_nonneg_left (add_le_add a b) hP.le).trans ?_
  rw [← sum_add_distrib]
  calc
    _ ≤ P * ∑ i, w i * ((hi - lo) ^ 2 / 4) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) hP.le
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left ((chord (θ i) m).trans (radius i))
        (div_nonneg (hp i) hP.le)
    _ = _ := by rw [← Finset.sum_mul, hw, one_mul, div_mul_eq_mul_div, mul_div_assoc]

end QPCP.Proof
