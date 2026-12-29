import QPCP.Statements

namespace QPCP.Proof

open Finset

-- Consolidated report, R 17. Size-bias the binomial law first.
-- Cauchy-Schwarz then only needs the mean of the shorter binomial sum.
namespace S167Aux

private noncomputable def mass (n : ℕ) (q : ℝ) (k : ℕ) :=
  (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k)

private theorem total (n : ℕ) (q : ℝ) : ∑ k ∈ range (n + 1), mass n q k = 1 := by
  have h := add_pow q (1 - q) n
  rw [add_sub_cancel, one_pow] at h
  refine Eq.trans ?_ h.symm
  exact sum_congr rfl fun k _ => by unfold mass; ac_rfl

private theorem shift (n : ℕ) (q : ℝ) (f : ℕ → ℝ) :
    ∑ k ∈ range (n + 1 + 1), mass (n + 1) q k * (k * f k) =
      ((n + 1 : ℕ) : ℝ) * q * ∑ j ∈ range (n + 1), mass n q j * f (j + 1) := by
  rw [sum_range_succ', Nat.cast_zero, zero_mul, mul_zero, add_zero, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have coeff : ((n + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
      ((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n j).symm
  rw [mass, mass, Nat.add_sub_add_right, pow_succ q, ← mul_assoc _ _ (f _),
    mul_right_comm _ _ (↑(j + 1 : ℕ) : ℝ), mul_right_comm _ _ (↑(j + 1 : ℕ) : ℝ), coeff]
  ac_rfl

private theorem mean (n : ℕ) (q : ℝ) : ∑ k ∈ range (n + 1), mass n q k * k = n * q := by
  cases n with
  | zero => simp
  | succ n =>
    simpa only [mul_one, total] using shift n q (fun _ => 1)

-- The two Cauchy-Schwarz factors contain the same mass. No division by
-- a probability is needed, so terms of mass zero cause no special case.
private theorem reciprocal (n : ℕ) {q b u : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (hb : 0 < b) (hu : 0 < u) :
    1 / (b + u * (1 + n * q)) ≤
      ∑ j ∈ range (n + 1), mass n q j / (b + u * ((j + 1 : ℕ) : ℝ)) := by
  let D (j : ℕ) := b + u * ((j + 1 : ℕ) : ℝ)
  have hd (j) : 0 < D j := by unfold D; positivity
  have hm (j) : 0 ≤ mass n q j := by
    have := sub_nonneg.mpr hq'
    unfold mass
    positivity
  have value : ∑ j ∈ range (n + 1), mass n q j * D j = b + u * (1 + n * q) := by
    have term (j) : mass n q j * D j = (b + u) * mass n q j + u * (mass n q j * j) := by
      unfold D
      rw [Nat.cast_add, Nat.cast_one]
      ring
    simp only [term, sum_add_distrib, ← Finset.mul_sum, total, mean]
    rw [mul_one, mul_add, mul_one, add_assoc]
  have cs : (∑ j ∈ range (n + 1), mass n q j) ^ 2 ≤
      (∑ j ∈ range (n + 1), mass n q j / D j) * ∑ j ∈ range (n + 1), mass n q j * D j := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => div_nonneg (hm j) (hd j).le)
      (fun j _ => mul_nonneg (hm j) (hd j).le)
    intro j _
    rw [mul_comm (mass n q j) (D j), ← mul_assoc, div_mul_cancel₀ _ (hd j).ne', sq]
  rw [total, one_pow, value] at cs
  exact (div_le_iff₀ (by positivity)).mpr cs

end S167Aux

open S167Aux

theorem S167 : QPCP.Statement.S167 := by
  intro N q b u hN hq hq' hb hu
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  intro μ
  have h := shift n q (fun k => (b + u * k)⁻¹)
  simp only [← div_eq_mul_inv] at h
  refine le_trans ?_ h.symm.le
  rw [div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (by unfold μ; positivity)
  refine le_trans ?_ (reciprocal n hq hq' hb hu)
  apply one_div_le_one_div_of_le (by positivity)
  unfold μ
  exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hq.le) _) hu.le) _

end QPCP.Proof
