import QPCP.Statements

namespace QPCP.Proof

open Finset

-- A parity has mean 1 - 2p at each selected bit and mean 1 elsewhere.
private theorem s206_mean {t : ℕ} (s : Finset (Fin t)) (p : ℝ) :
    ∑ x : Fin t → Bool, (∏ i, if x i then p else 1 - p) *
      (∏ j ∈ s, if x j then (-1 : ℝ) else 1) = (1 - 2 * p) ^ s.card := by
  let g (i : Fin t) (b : Bool) : ℝ :=
    (if b then p else 1 - p) * (if i ∈ s then (if b then -1 else 1) else 1)
  calc
    _ = ∑ x : Fin t → Bool, ∏ i, g i (x i) := by
      refine sum_congr rfl fun x _ => ?_
      simp only [g, prod_mul_distrib, prod_ite_mem_eq]
    _ = ∏ i, ∑ b, g i b := (Fintype.prod_sum g).symm
    _ = ∏ i, if i ∈ s then 1 - 2 * p else 1 := by
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ s <;> simp [g, hi]
      ring
    _ = _ := by rw [prod_ite_mem_eq, prod_const]

-- For a positive sign, dividing by the noise rate gives a geometric sum.
-- For a negative sign the numerator itself decreases.
private theorem s206_ratio (n : ℕ) {σ p q : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ 1 / 2) :
    (1 - σ * (1 - 2 * q) ^ n) / q ≤ (1 - σ * (1 - 2 * p) ^ n) / p := by
  have hq0 : 0 ≤ 1 - 2 * q := sub_nonneg.mpr ((le_div_iff₀' zero_lt_two).mp hq)
  have hbase : 1 - 2 * q ≤ 1 - 2 * p :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left hpq zero_le_two) _
  rcases hσ with rfl | rfl
  · have geom (x : ℝ) (hx : 0 < x) :
        (1 - (1 - 2 * x) ^ n) / x = (∑ i ∈ range n, (1 - 2 * x) ^ i) * 2 := by
      rw [← geom_sum_mul_neg, sub_sub_cancel, ← mul_assoc, mul_div_cancel_right₀ _ hx.ne']
    rw [one_mul, one_mul, geom q (hp.trans_le hpq), geom p hp]
    exact mul_le_mul_of_nonneg_right
      (sum_le_sum fun i _ => pow_le_pow_left₀ hq0 hbase i) zero_le_two
  · simp only [neg_one_mul, sub_neg_eq_add]
    exact div_le_div₀ (add_nonneg zero_le_one (pow_nonneg (hq0.trans hbase) _))
      (add_le_add_right (pow_le_pow_left₀ hq0 hbase n) _) hp hpq

theorem S206 : QPCP.Statement.S206 := by
  -- The geometric identity also covers empty supports.
  intro t m S w σ c hc hw hσ _ f F
  have expand (p : ℝ) :
      F p = c + ∑ k, w k * (1 - σ k * (1 - 2 * p) ^ (S k).card) / 2 := by
    let μ (x : Fin t → Bool) := ∏ j, if x j then p else 1 - p
    have mass : ∑ x, μ x = 1 := by simpa [μ] using s206_mean (t := t) ∅ p
    change ∑ x, μ x * f x = _
    simp only [f, mul_add, mul_sum, sum_add_distrib, ← sum_mul, mass, one_mul]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    calc
      _ = w k * ((∑ x, μ x) - σ k * ∑ x, μ x *
          (∏ j ∈ S k, if x j then (-1 : ℝ) else 1)) / 2 := by
        simp only [mul_sum, ← sum_sub_distrib, sum_div]
        refine sum_congr rfl fun x _ => ?_
        rw [← mul_div_assoc, mul_left_comm (μ x), mul_sub, mul_one, mul_left_comm (μ x)]
      _ = _ := by
        rw [mass]
        exact congrArg (fun z => w k * (1 - σ k * z) / 2) (s206_mean (S k) p)
  have mono (p q : ℝ) (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ 1 / 2) :
      F q / q ≤ F p / p := by
    rw [expand q, expand p, add_div, add_div, sum_div, sum_div]
    refine add_le_add (div_le_div_of_nonneg_left hc hp hpq) (sum_le_sum fun k _ => ?_)
    rw [div_right_comm _ 2 q, div_right_comm _ 2 p, mul_div_assoc (w k) _ q,
      mul_div_assoc (w k) _ p]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (s206_ratio (S k).card (hσ k) hp hpq hq) (hw k))
      zero_le_two
  refine ⟨mono, fun a b ha hab hb => ?_⟩
  rw [div_mul_eq_mul_div, mul_comm b, ← div_mul_eq_mul_div]
  exact (div_le_iff₀ (ha.trans_le hab)).mp (mono a b ha hab hb)

end QPCP.Proof
