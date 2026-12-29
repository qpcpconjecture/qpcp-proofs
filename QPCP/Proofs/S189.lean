import QPCP.Statements

namespace QPCP.Proof

open Finset

-- Volume VII, Proposition 12.2. Reflect the negative part before
-- applying Pascal's identity, so one telescoping sum covers both parities.
namespace S189Aux

private noncomputable def bias (t s : ℕ) : ℝ := (t : ℝ) + 1 - 2 * s

private theorem telescope (t m : ℕ) :
    ∑ s ∈ range (m + 1), ((t + 1).choose s : ℝ) * bias t s =
      ((t : ℝ) + 1) * (t.choose m : ℝ) := by
  induction m with
  | zero => simp [bias]
  | succ m ih =>
    rw [sum_range_succ, ih]
    have h : ((t : ℝ) + 1) * (t.choose m : ℝ) =
        ((t + 1).choose (m + 1) : ℝ) * (m + 1 : ℕ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq t m
    rw [Nat.choose_succ_succ', Nat.cast_add] at h
    rw [Nat.choose_succ_succ', Nat.cast_add, bias]
    linear_combination 2 * h

private theorem absolute (t : ℕ) :
    ∑ s ∈ range (t + 1), (t.choose s : ℝ) * |bias t s| =
      ((t : ℝ) + 1) * (t.choose (t / 2) : ℝ) := by
  let p := fun s => max (bias t s) 0
  let q := fun s => max (-bias t s) 0
  have split (s) : |bias t s| = p s + q s := by
    rcases le_total 0 (bias t s) with h | h
    · simp [p, q, abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [p, q, abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  have reflect : ∑ s ∈ range (t + 1), (t.choose s : ℝ) * q s =
      ∑ s ∈ range (t + 1), (t.choose s : ℝ) * p (s + 1) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun s hs => ?_
    have hst := Nat.le_of_lt_succ (mem_range.mp hs)
    rw [Nat.add_sub_cancel, Nat.choose_symm hst]
    have e : -bias t (t - s) = bias t (s + 1) := by
      rw [bias, bias, Nat.cast_sub hst, Nat.cast_add, Nat.cast_one]
      ring
    simp only [q, p, e]
  simp_rw [split, mul_add]
  rw [sum_add_distrib, reflect, ← sum_choose_succ_mul (fun i _ => p i) t,
    ← telescope]
  -- After reflection, the positive part is supported up to the middle term.
  symm
  refine sum_congr rfl (g := fun i => ((t + 1).choose i : ℝ) * p i) ?_ |>.trans
    (sum_subset (range_mono (by omega : t / 2 + 1 ≤ t + 2)) ?_)
  · intro i hi
    have hv : 2 * i ≤ t + 1 := by have := mem_range.mp hi; omega
    have hs : 0 ≤ bias t i := sub_nonneg.mpr (by exact_mod_cast hv)
    simp only [p, max_eq_left hs]
  · intro i _ hi
    have hv : t + 1 ≤ 2 * i := by simp only [mem_range] at hi; omega
    have hs : bias t i ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hv)
    simp only [p, max_eq_right hs, mul_zero]

-- The largest binomial coefficient is at least the average.
private theorem shift_nonneg (t : ℕ) :
    0 ≤ ((t : ℝ) + 1) * (1 / 2 : ℝ) ^ t * (t.choose (t / 2) : ℝ) - 1 := by
  have h : 2 ^ t ≤ (t + 1) * t.choose (t / 2) := by
    rw [← Nat.sum_range_choose]
    exact (sum_le_sum fun i _ => Nat.choose_le_middle i t).trans_eq
      (by rw [sum_const, card_range, smul_eq_mul])
  rw [sub_nonneg, mul_right_comm, one_div, inv_pow, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast h

private noncomputable def chi {t : ℕ} (S : Finset (Fin t)) (x : Fin t → Bool) :=
  ∏ i ∈ S, if x i then (-1 : ℝ) else 1

private theorem full {t : ℕ} (S : Finset (Fin t)) :
    ∑ x, chi S x = if S = ∅ then (2 : ℝ) ^ t else 0 := by
  by_cases hs : S = ∅
  · simp [hs, chi]
  obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hs
  have e (x : Fin t → Bool) : chi S x =
      ∏ j, if j ∈ S then (if x j then (-1 : ℝ) else 1) else 1 := by
    simp [chi, ← prod_filter]
  simp only [e, ite_eq_right hs]
  rw [← Fintype.prod_sum (fun j (b : Bool) =>
    if j ∈ S then (if b then (-1 : ℝ) else 1) else 1)]
  exact prod_eq_zero (mem_univ i) (by simp [hi])

private def mark {t : ℕ} (i j : Fin t) := decide (j = i)

private def weight {t : ℕ} (x : Fin t → Bool) : ℕ := (univ.filter fun j => x j = true).card

-- The exceptional strings are zero and the t one-bit strings.
private theorem missed (t : ℕ) :
    univ.filter (fun x : Fin t → Bool => ¬ 2 ≤ weight x) =
      insert (fun _ => false) (univ.image mark) := by
  ext x
  rw [mem_filter]
  simp only [weight, mem_univ, true_and, mem_insert, mem_image]
  constructor
  · intro hx
    by_cases e : x = fun _ => false
    · exact Or.inl e
    obtain ⟨i, hi⟩ := Function.ne_iff.mp e
    have hi' : x i = true := Bool.eq_true_of_not_eq_false hi
    refine Or.inr ⟨i, ?_⟩
    have h : (univ.filter fun j => x j = true).card ≤ 1 := Nat.le_of_lt_succ (not_le.mp hx)
    funext j
    by_cases hj : j = i
    · simp [mark, hj, hi']
    have hj' : x j ≠ true := fun hj' => hj (card_le_one_iff.mp h
      (mem_filter.mpr ⟨mem_univ _, hj'⟩) (mem_filter.mpr ⟨mem_univ _, hi'⟩))
    simp [mark, hj, Bool.eq_false_of_not_eq_true hj']
  · rintro (rfl | ⟨i, rfl⟩)
    · simp
    · simp [mark, filter_eq']

private theorem low {t : ℕ} (S : Finset (Fin t)) :
    ∑ x ∈ univ.filter (fun x : Fin t → Bool => ¬ 2 ≤ weight x), chi S x = bias t S.card := by
  have h : (fun _ : Fin t => false) ∉ univ.image mark := by
    intro he
    obtain ⟨i, _, hi⟩ := mem_image.mp he
    simpa [mark] using congrFun hi i
  have hinj : Function.Injective (mark (t := t)) := by
    intro i j h
    simpa [mark] using congrFun h i
  have e (i : Fin t) : chi S (mark i) = 1 - 2 * (if i ∈ S then 1 else 0) := by
    by_cases hi : i ∈ S <;> simp [chi, mark, hi]
    norm_num
  rw [missed, sum_insert h, sum_image hinj.injOn]
  have hz : chi S (fun _ => false) = 1 := by simp [chi]
  simp only [e, hz, sum_sub_distrib, ← Finset.mul_sum, sum_ite_mem, univ_inter,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold bias
  ring

private theorem fourier {t : ℕ} (S : Finset (Fin t)) :
    (1 / 2 : ℝ) ^ t * (∑ x ∈ univ.filter (fun x : Fin t → Bool => 2 ≤ weight x), chi S x) =
      (if S = ∅ then 1 else 0) - (1 / 2 : ℝ) ^ t * bias t S.card := by
  have h := sum_filter_add_sum_filter_not univ (fun x => 2 ≤ weight x) (chi S)
  rw [low, full] at h
  rw [eq_sub_of_add_eq h, mul_sub]
  congr 1
  split
  · rw [← mul_pow, one_div, inv_mul_cancel₀ (by norm_num), one_pow]
  · rw [mul_zero]

private theorem grouped (t : ℕ) (g : ℕ → ℝ) :
    ∑ S : Finset (Fin t), g S.card = ∑ s ∈ range (t + 1), (t.choose s : ℝ) * g s := by
  rw [← powerset_univ, sum_powerset]
  simp only [sum_powersetCard _ _ g, card_univ, Fintype.card_fin, nsmul_eq_mul]

end S189Aux

open S189Aux

theorem S189 : QPCP.Statement.S189 := by
  intro t _ f fhat Fmin
  have coeff (S) : fhat S = (if S = ∅ then 1 else 0) -
      (1 / 2 : ℝ) ^ t * bias t S.card := by
    have h := fourier S
    rw [sum_filter] at h
    simpa only [fhat, f, weight, chi, ite_mul, one_mul, zero_mul] using! h
  let g := fun S : Finset (Fin t) => (1 / 2 : ℝ) ^ t * |bias t S.card|
  have hsum : (∑ S ∈ univ.filter (fun S : Finset (Fin t) => S ≠ ∅), |fhat S|) - fhat ∅ =
      (∑ S, g S) - 1 := by
    have h := sum_filter_add_sum_filter_not univ (fun S => S ≠ ∅) g
    have h0 : g ∅ = 1 - fhat ∅ := by
      unfold g
      rw [coeff, ite_eq_left rfl, sub_sub_cancel]
      rw [abs_of_nonneg (by simp [bias]; positivity : 0 ≤ bias t (∅ : Finset (Fin t)).card)]
    have hn (S : Finset (Fin t)) (hs : S ∈ univ.filter (fun S => S ≠ ∅)) :
        |fhat S| = g S := by
      rw [coeff, ite_eq_right (mem_filter.mp hs).2, zero_sub, abs_neg, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ t)]
    simp only [not_not, filter_eq', mem_univ, ite_true, sum_singleton, h0] at h
    rw [sum_congr rfl hn, ← h]
    ring
  -- Group supports of the same size before using the binomial identity.
  have eq : ∑ S, g S = ((t : ℝ) + 1) * (1 / 2 : ℝ) ^ t * (t.choose (t / 2) : ℝ) := by
    unfold g
    rw [← Finset.mul_sum, grouped t (fun s => |bias t s|), absolute, mul_left_comm,
      ← mul_assoc]
  have h := shift_nonneg t
  unfold Fmin
  rw [hsum, eq, max_eq_right h]
  refine ⟨rfl, ?_⟩
  change _ = (1 / 2 : ℝ) ^ t * (∑ s ∈ range (t + 1),
    (t.choose s : ℝ) * |bias t s|) - 1
  rw [absolute, mul_left_comm, ← mul_assoc]

end QPCP.Proof
