import QPCP.Statements

namespace QPCP.Proof

open Finset

-- Volume I, Proposition 3.4. Multiplying a character by the i-th bit
-- gives half the difference from the character with i toggled.
namespace S185Aux

private noncomputable def sign {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :=
  ∏ i ∈ S, if x i then (-1 : ℝ) else 1

private noncomputable def avg {n : ℕ} (x : Fin n → Bool) :=
  (((univ.filter fun i => x i = true).card : ℕ) : ℝ) / n

private def toggle {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :=
  if i ∈ S then S.erase i else insert i S

private noncomputable def moment {n : ℕ} (S : Finset (Fin n)) (k : ℕ) :=
  (1 / 2 : ℝ) ^ n * ∑ x, avg x ^ k * sign S x

private theorem change_sign {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (x : Fin n → Bool) :
    sign (toggle S i) x = (if x i then (-1 : ℝ) else 1) * sign S x := by
  unfold toggle sign
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, ← mul_prod_erase S _ hi, ← mul_assoc]
    cases h : x i <;> simp
  · rw [ite_eq_right hi, prod_insert hi]

private theorem start {n : ℕ} (S : Finset (Fin n)) :
    moment S 0 = if 0 = S.card then 1 else 0 := by
  by_cases h : S = ∅
  · subst S
    simp [moment, sign]
  obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr h
  have repr (x : Fin n → Bool) :
      sign S x = ∏ j, (if j ∈ S then (if x j then (-1 : ℝ) else 1) else 1) := by
    simp [sign, ← prod_filter]
  have z : ∑ x, sign S x = 0 := by
    simp only [repr]
    rw [← Fintype.prod_sum (fun j (b : Bool) => if j ∈ S then
      (if b then (-1 : ℝ) else 1) else 1)]
    exact prod_eq_zero (mem_univ i) (by simp [hi])
  simp only [moment, pow_zero, one_mul, z, mul_zero, ite_eq_right
    (card_pos.mpr ⟨i, hi⟩).ne]

private theorem step {n : ℕ} (S : Finset (Fin n)) (k : ℕ) :
    moment S (k + 1) = (∑ i, (moment S k - moment (toggle S i) k)) / (2 * n) := by
  have point (x : Fin n → Bool) :
      (∑ i, (avg x ^ k * sign S x - avg x ^ k * sign (toggle S i) x)) =
        2 * ((univ.filter fun i => x i = true).card : ℝ) * (avg x ^ k * sign S x) := by
    have term (i) : avg x ^ k * sign S x - avg x ^ k * sign (toggle S i) x =
        if x i then 2 * (avg x ^ k * sign S x) else 0 := by
      rw [change_sign]
      cases x i <;> simp
      ring
    simp only [term, ← sum_filter, sum_const, nsmul_eq_mul]
    ring
  unfold moment
  simp only [← mul_sub, ← Finset.mul_sum]
  simp only [← sum_sub_distrib]
  rw [sum_comm (f := fun i x => avg x ^ k * sign S x - avg x ^ k * sign (toggle S i) x),
    mul_div_assoc, Finset.sum_div]
  refine congrArg _ (sum_congr rfl fun x _ => ?_)
  rw [point, pow_succ]
  unfold avg
  ring

private noncomputable def lead (n k : ℕ) :=
  (k.factorial : ℝ) * (-1) ^ k / (2 * n) ^ k

-- At the first degree that reaches S, only deletions contribute.
-- There are exactly |S| of them, yielding the factorial recursively.
private theorem coefficient {n : ℕ} (k : ℕ) (S : Finset (Fin n)) (hk : k ≤ S.card) :
    moment S k = if k = S.card then lead n k else 0 := by
  induction k generalizing S with
  | zero => simpa [lead] using start S
  | succ k ih =>
    rw [step]
    have off : moment S k = 0 := by
      rw [ih S (Nat.le_of_succ_le hk), ite_eq_right (Nat.ne_of_lt hk)]
    have each (i : Fin n) : moment S k - moment (toggle S i) k =
        if i ∈ S then -(if k + 1 = S.card then lead n k else 0) else 0 := by
      rw [off, zero_sub, toggle]
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi, ite_eq_left hi, ih _ (by rw [card_erase_of_mem hi]; omega),
          card_erase_of_mem hi]
        simp only [show k = S.card - 1 ↔ k + 1 = S.card by omega]
      · rw [ite_eq_right hi, ite_eq_right hi, ih _ (by rw [card_insert_of_notMem hi]; omega),
          card_insert_of_notMem hi, ite_eq_right (by omega), neg_zero]
    simp only [each, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    by_cases h : k + 1 = S.card
    · simp only [h, ite_true]
      rw [← h]
      simp only [lead, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      ring
    · simp [h]

end S185Aux

open S185Aux

theorem S185 : QPCP.Statement.S185 := by
  intro n r a S _ _ _ hs p
  change (1 / 2 : ℝ) ^ n * ∑ x, (∑ k ∈ range (r + 1), a k * avg x ^ k) *
      S185Aux.sign S x = _
  simp only [Finset.sum_mul, mul_assoc]
  rw [sum_comm, Finset.mul_sum]
  have term (k : ℕ) : (1 / 2 : ℝ) ^ n * ∑ x, a k * (avg x ^ k * S185Aux.sign S x) =
      a k * moment S k := by rw [← Finset.mul_sum, mul_left_comm, moment]
  simp only [term]
  rw [sum_eq_single_of_mem r (self_mem_range_succ _)]
  · rw [coefficient r S hs.ge, ite_eq_left hs.symm, lead]
    ring
  · intro k hk ne
    have lt := mem_range.mp hk
    rw [coefficient k S (by omega), ite_eq_right (by omega), mul_zero]

end QPCP.Proof
