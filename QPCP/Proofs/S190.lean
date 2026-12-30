import QPCP.Statements

namespace QPCP.Proof

open Finset

-- Volume IX, Lemma 8.1. Absorb the factor (1+d)² into the envelope,
-- so neither the individual estimates nor the induction need a quotient.
namespace S190Aux

private noncomputable def cap (d t x : ℝ) :=
  min (((1 + d) * x) ^ 2) ((t + d * x) ^ 2)

-- Order x and y. Only the smaller input needs a breakpoint test.
private theorem combine {d t x y : ℝ} (hd : 0 ≤ d) (eq : 2 * d ^ 2 = 1)
    (ht : 0 ≤ t) (hx : 0 ≤ x) (hxy : x ≤ y) :
    cap d t x + cap d t y ≤ cap d t (x + y) := by
  have hy := hx.trans hxy
  unfold cap
  apply le_min
  · refine (add_le_add (min_le_left _ _) (min_le_left _ _)).trans ?_
    have a : 0 ≤ 2 * ((1 + d) * x) * ((1 + d) * y) := by positivity
    linear_combination a
  · rcases le_total x t with h | h
    · refine (add_le_add (min_le_left _ _) (min_le_right _ _)).trans ?_
      have a : 0 ≤ x * ((y - x) + 2 * d * (t - x)) :=
        mul_nonneg hx (add_nonneg (sub_nonneg.mpr hxy)
          (mul_nonneg (by positivity) (sub_nonneg.mpr h)))
      linear_combination a - x * y * eq
    · refine (add_le_add (min_le_right _ _) (min_le_right _ _)).trans ?_
      have a := mul_le_mul h (h.trans hxy) ht hx
      linear_combination a - x * y * eq

end S190Aux

open S190Aux

theorem S190 : QPCP.Statement.S190 := by
  intro m W R t C d hw hr le ht block
  have hd : 0 ≤ d := by unfold d; positivity
  have eq : 2 * d ^ 2 = 1 := by
    rw [show d = 1 / Real.sqrt 2 from rfl, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hC : 0 ≤ C := add_nonneg zero_le_one hd
  have point (i : Fin m) : C ^ 2 * R i ^ 2 ≤ cap d t (W i) := by
    rw [← mul_pow]
    exact le_min (pow_le_pow_left₀ (mul_nonneg hC (hr i))
      (mul_le_mul_of_nonneg_left (le i) hC) 2)
      (pow_le_pow_left₀ (mul_nonneg hC (hr i)) (sub_le_iff_le_add.mp (block i)) 2)
  have total (S : Finset (Fin m)) :
      C ^ 2 * ∑ i ∈ S, R i ^ 2 ≤ cap d t (∑ i ∈ S, W i) := by
    induction S using Finset.induction_on with
    | empty => simp [cap, sq_nonneg]
    | @insert i S hi ih =>
      rw [sum_insert hi, sum_insert hi, mul_add]
      refine (add_le_add (point i) ih).trans ?_
      have pos := sum_nonneg (s := S) fun i _ => hw i
      rcases le_total (W i) (∑ j ∈ S, W j) with h | h
      · exact combine hd eq ht (hw i) h
      · rw [add_comm, add_comm (W i)]
        exact combine hd eq ht pos h
  have sumW : 0 ≤ ∑ i, W i := sum_nonneg fun i _ => hw i
  apply (sq_le_sq₀ (by positivity) (add_nonneg ht (mul_nonneg hd sumW))).mp
  rw [mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  exact (total univ).trans (min_le_right _ _)

end QPCP.Proof
