import QPCP.Statements

namespace QPCP.Proof

open Finset

-- A single source at level j doubles in weighted cost up to j, then
-- decays by 7/8. The prefix costs at most one peak and the tail eight.
private theorem s172_column (a : ℕ → ℝ) (j N : ℕ) (hj : j ≤ N)
    (ha : ∀ i, 0 ≤ a i) (up : ∀ i, i < j → a (i + 1) = 2 * a i)
    (down : ∀ i, j ≤ i → 8 * a (i + 1) = 7 * a i) :
    ∑ i ∈ range N, a i ≤ 9 * a j := by
  have beforePeak (k : ℕ) (hk : k ≤ j) : ∑ i ∈ range k, a i ≤ a k := by
    induction k with
    | zero => simpa using ha 0
    | succ k ih =>
      rw [sum_range_succ, up k hk, two_mul]
      exact add_le_add_left (ih (Nat.le_of_succ_le hk)) _
  have tail (k : ℕ) (hk : j ≤ k) : (∑ i ∈ range k, a i) + 8 * a k ≤ 9 * a j := by
    induction k, hk using Nat.le_induction with
    | base =>
      rw [show (9 : ℝ) = 1 + 8 by norm_num, add_mul, one_mul]
      exact add_le_add_left (beforePeak j le_rfl) _
    | succ k hk ih =>
      rw [sum_range_succ, down k hk, add_assoc, ← one_add_mul, show (1 : ℝ) + 7 = 8 by norm_num]
      exact ih
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) (ha N))).trans (tail N hj)

theorem S172 : QPCP.Statement.S172 := by
  intro L b0 k n hb0 hb2 _ _ _ budget b P
  let w (i j : ℕ) := if j ≤ i then (n j : ℝ) * (7 / 4) ^ (i - j)
    else (n j : ℝ) * (1 / 4) ^ (j - i)
  have hw (i j : ℕ) : 0 ≤ w i j := by unfold w; split <;> positivity
  have hb (i : ℕ) : 0 ≤ b i := by unfold b; positivity
  have half (i : ℕ) : b (i + 1) = b i / 2 := by unfold b; rw [pow_succ, div_div]
  have step (i j : ℕ) : w (i + 1) j = w i j * (if j ≤ i then 7 / 4 else 4) := by
    by_cases h : j ≤ i
    · unfold w
      rw [ite_eq_left (Nat.le_succ_of_le h), ite_eq_left h, ite_eq_left h,
        Nat.succ_sub h, pow_succ, mul_assoc]
    have early (l : ℕ) (hl : l ≤ j) : w l j = (n j : ℝ) * (1 / 4) ^ (j - l) := by
      rcases hl.eq_or_lt with rfl | hlt
      · simp [w]
      · exact ite_eq_right hlt.not_ge
    have hd : j - i = j - (i + 1) + 1 := by
      rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt (lt_of_not_ge h))]
    rw [early (i + 1) (lt_of_not_ge h), early i (le_of_not_ge h), ite_eq_right h, hd, pow_succ]
    ring
  constructor
  · intro i _
    have bounds (j : ℕ) : w i j ≤ w (i + 1) j ∧ w (i + 1) j ≤ 4 * w i j := by
      rw [step, mul_comm 4]
      have hr : (if j ≤ i then (7 : ℝ) / 4 else 4) ∈ Set.Icc (1 : ℝ) 4 := by
        split <;> norm_num
      exact ⟨le_mul_of_one_le_right (hw i j) hr.1, mul_le_mul_of_nonneg_left hr.2 (hw i j)⟩
    refine ⟨Int.ceil_mono (sum_le_sum fun j _ => (bounds j).1), Int.ceil_le.mpr ?_⟩
    rw [Int.cast_mul, Int.cast_ofNat]
    calc
      _ ≤ ∑ j ∈ range (L + 1), 4 * w i j := sum_le_sum fun j _ => (bounds j).2
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (Int.le_ceil _) (by norm_num)
  · have col (j : ℕ) (hj : j ∈ range (L + 1)) :
        ∑ i ∈ range (L + 1), b i * w i j ≤ 9 * ((n j : ℝ) * b j) := by
      rw [mul_comm (n j : ℝ), ← show w j j = (n j : ℝ) by simp [w]]
      apply s172_column (fun i => b i * w i j) j (L + 1) (mem_range.mp hj).le
        (fun i => mul_nonneg (hb i) (hw i j))
      · intro i hi
        rw [half, step, ite_eq_right hi.not_ge]
        ring
      · intro i hi
        rw [half, step, ite_eq_left hi]
        ring
    have rounding : ∑ i ∈ range (L + 1), b i ≤ 4 := by
      calc
        _ = b0 * ∑ i ∈ range (L + 1), (1 / 2 : ℝ) ^ i := by
          simp [b, mul_sum, div_eq_mul_inv]
        _ ≤ 2 * 2 := mul_le_mul hb2 (sum_geometric_two_le _) (by positivity) (by norm_num)
        _ = _ := by norm_num
    calc
      _ ≤ ∑ i ∈ range (L + 1), b i * ((∑ j ∈ range (L + 1), w i j) + 1) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Int.ceil_lt_add_one _).le (hb i)
      _ = (∑ j ∈ range (L + 1), ∑ i ∈ range (L + 1), b i * w i j) +
          ∑ i ∈ range (L + 1), b i := by
        simp only [mul_add, mul_one, mul_sum, sum_add_distrib]
        rw [sum_comm]
      _ ≤ (∑ j ∈ range (L + 1), 9 * ((n j : ℝ) * b j)) + 4 :=
        add_le_add (sum_le_sum col) rounding
      _ ≤ 9 * (2 * (k + 1)) + 4 := by
        rw [← mul_sum]
        exact add_le_add_left (mul_le_mul_of_nonneg_left budget (by norm_num)) _
      _ = _ := by rw [← mul_assoc]; norm_num

end QPCP.Proof
