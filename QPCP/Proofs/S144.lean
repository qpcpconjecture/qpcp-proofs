import QPCP.Statements

namespace QPCP.Proof

open Finset

-- Continuation 47, §3.6, (10)–(13).
namespace S144Aux

-- Two applications of Cauchy-Schwarz avoid differentiating x ↦ x^(-1/2).
private theorem cubic {L : ℕ} (hL : 1 ≤ L) (a : ℕ → ℝ)
    (ha : ∀ j ∈ Icc 1 L, 0 < a j) :
    (L : ℝ) ^ 3 / (∑ j ∈ Icc 1 L, a j) ≤ (∑ j ∈ Icc 1 L, (Real.sqrt (a j))⁻¹) ^ 2 := by
  let s := Icc 1 L
  let b (j : ℕ) := Real.sqrt (a j)
  let S := ∑ j ∈ s, (b j)⁻¹
  let T := ∑ j ∈ s, b j
  have len : (∑ _j ∈ s, (1 : ℝ)) = L := by simp [s, Nat.card_Icc]
  have hb (j) (hj : j ∈ s) : 0 < b j := Real.sqrt_pos.mpr (ha j hj)
  -- L² ≤ S T and T² ≤ L ∑ aⱼ give the bound after canceling L.
  have lo : (L : ℝ) ^ 2 ≤ S * T := by
    rw [← len]
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun j hj => (inv_pos.mpr (hb j hj)).le)
      (fun j hj => (hb j hj).le)
    intro j hj
    rw [one_pow, inv_mul_cancel₀ (hb j hj).ne']
  have hi : T ^ 2 ≤ (L : ℝ) * ∑ j ∈ s, a j := by
    rw [← len]
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun _ _ => zero_le_one)
      (fun j hj => (ha j hj).le)
    intro j hj
    rw [one_mul, show b j ^ 2 = a j from Real.sq_sqrt (ha j hj).le]
  have hp : 0 < ∑ j ∈ s, a j := sum_pos ha ⟨1, mem_Icc.mpr ⟨le_rfl, hL⟩⟩
  apply (div_le_iff₀ hp).mpr
  have h : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L from hL)
  apply le_of_mul_le_mul_left _ h
  calc
    (L : ℝ) * L ^ 3 = ((L : ℝ) ^ 2) ^ 2 := by rw [← pow_succ', ← pow_mul]
    _ ≤ (S * T) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) lo 2
    _ ≤ S ^ 2 * ((L : ℝ) * ∑ j ∈ s, a j) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)
    _ = _ := mul_left_comm _ _ _

-- For a fixed time t the window indices lie in (t - k, t + k].
private theorem count_windows {L k : ℕ} {p : Fin (L + 1) → ℝ}
    (hp : ∀ t, 0 ≤ p t) (total : ∑ t, p t = 1) :
    (∑ j ∈ Icc 1 L, ∑ t : Fin (L + 1),
      if j - k ≤ t.val ∧ t.val ≤ j + k - 1 then p t else 0) ≤ 2 * k := by
  rw [sum_comm]
  have bound (t : Fin (L + 1)) :
      (∑ j ∈ Icc 1 L, if j - k ≤ t.val ∧ t.val ≤ j + k - 1 then p t else 0) ≤
        2 * (k : ℝ) * p t := by
    let s := (Icc 1 L).filter fun j => j - k ≤ t.val ∧ t.val ≤ j + k - 1
    have sub : s ⊆ Ioc (t.val - k) (t.val + k) := by
      intro j hj
      obtain ⟨hj, h₁, h₂⟩ := mem_filter.mp hj
      have := (mem_Icc.mp hj).1
      exact mem_Ioc.mpr ⟨by omega, Nat.sub_le_iff_le_add.mp h₁⟩
    have card : s.card ≤ 2 * k := by
      refine (card_le_card sub).trans ?_
      rw [Nat.card_Ioc]
      omega
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (hp t)
  refine (sum_le_sum fun t _ => bound t).trans_eq ?_
  rw [← Finset.mul_sum, total, mul_one]

private theorem endpoint {L : ℕ} (a : ℕ → ℝ) {S : ℝ}
    (hs : S = ∑ j ∈ Icc 1 L, (Real.sqrt (a j))⁻¹) (hp : 0 < S) :
    ∑ j ∈ Icc 1 L, Real.pi / (2 * S * Real.sqrt (a j)) = Real.pi / 2 := by
  have step (b : ℝ) : Real.pi / (2 * S * b) = (Real.pi / 2 / S) * b⁻¹ := by
    rw [← div_div, ← div_div, div_eq_mul_inv _ b]
  simp only [step, ← Finset.mul_sum, ← hs]
  exact div_mul_cancel₀ _ hp.ne'

-- Every edge of [m,m+r] sees the entire interval when r ≤ k.
private theorem interval {L k : ℕ} {p : Fin (L + 1) → ℝ}
    (hp : ∀ t, 0 ≤ p t) (m r : ℕ) (hr : r ≤ k)
    (a : ℕ → ℝ) (ha : ∀ j, a j =
      ∑ t : Fin (L + 1), if j - k ≤ t.val ∧ t.val ≤ j + k - 1 then p t else 0)
    {S : ℝ} (hs : 0 < S) :
    let C := ∑ t : Fin (L + 1), if m ≤ t.val ∧ t.val ≤ m + r then p t else 0
    0 < C → (∑ j ∈ Icc 1 (m + r), Real.pi / (2 * S * Real.sqrt (a j))) -
      (∑ j ∈ Icc 1 m, Real.pi / (2 * S * Real.sqrt (a j))) ≤
      Real.pi * r / (2 * S * Real.sqrt C) := by
  intro C hc
  have sub : Icc 1 m ⊆ Icc 1 (m + r) := Icc_subset_Icc le_rfl (Nat.le_add_right m r)
  have diff : Icc 1 (m + r) \ Icc 1 m = Ioc m (m + r) := by
    ext j
    simp only [mem_sdiff, mem_Icc, mem_Ioc]
    omega
  rw [← sum_sdiff sub, diff, add_sub_cancel_right]
  have lower (j : ℕ) (hj : j ∈ Ioc m (m + r)) : C ≤ a j := by
    obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hj
    unfold C
    rw [ha, ← sum_filter, ← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ => hp t)
    intro t ht
    obtain ⟨ht, lo, hi⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ht, by omega⟩
  calc
    _ ≤ ∑ _j ∈ Ioc m (m + r), Real.pi / (2 * S * Real.sqrt C) := by
      refine sum_le_sum fun j hj => ?_
      apply div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (lower j hj)) (by positivity)
    _ = _ := by
      rw [sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul, ← mul_div_assoc,
        mul_comm (r : ℝ)]

end S144Aux

open S144Aux

theorem S144 : QPCP.Statement.S144 := by
  intro L k p hk hkl hp total a ha S θ
  have hL := hk.trans hkl
  have pos (j : ℕ) (hj : j ∈ Icc 1 L) : 0 < a j :=
    ha j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
  have hs : 0 < S := sum_pos (fun j hj => inv_pos.mpr (Real.sqrt_pos.mpr (pos j hj)))
    ⟨1, mem_Icc.mpr ⟨le_rfl, hL⟩⟩
  exact ⟨endpoint a rfl hs, cubic hL a pos, count_windows hp total,
    fun m r hr _ => interval hp m r hr a (fun _ => rfl) hs⟩

end QPCP.Proof
