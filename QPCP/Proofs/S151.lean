import QPCP.Statements

namespace QPCP.Proof

open Finset

-- Continuation 51, C21. Compare fourth powers directly, using
-- n + (j+1)(n+1-j) as a telescoping lower comparison.
namespace S151Aux

private noncomputable def edge (n j : ℕ) :=
  Real.sqrt (((j : ℝ) + 1) * ((n : ℝ) - j))

private noncomputable def err (n j : ℕ) :=
  ((n : ℝ) - 2 * j - 1) / (8 * n) * (n / ((n : ℝ) + edge n j ^ 2))

private noncomputable def ratio (n j : ℕ) :=
  edge n j * (1 + err n j) / (edge n j * (1 - err n j))

private noncomputable def amp (n j : ℕ) := ∏ i ∈ range j, ratio n i

private noncomputable def width (n j : ℕ) := 1 + ((min j (n - j) : ℕ) : ℝ)

private noncomputable def pot (n j : ℕ) :=
  (n : ℝ) + (j + 1 : ℝ) * ((n : ℝ) + 1 - j)

private theorem edge_sq {n j : ℕ} (h : j < n) :
    edge n j ^ 2 = ((j : ℝ) + 1) * ((n : ℝ) - j) :=
  Real.sq_sqrt (mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast h.le)))

private theorem formula {n j : ℕ} (h : j < n) :
    8 * ((n : ℝ) + (j + 1 : ℝ) * ((n : ℝ) - j)) * err n j = (n : ℝ) - 2 * j - 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt h)
  have hj : (j : ℝ) < n := by exact_mod_cast h
  have hp : 0 < (n : ℝ) + (j + 1 : ℝ) * ((n : ℝ) - j) := by
    have := sub_pos.mpr hj
    positivity
  rw [err, edge_sq h]
  field_simp

private theorem small {n j : ℕ} (h : j < n) :
    -(1 / 8) ≤ err n j ∧ err n j ≤ 1 / 8 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt h)
  have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast h
  have hp : 0 ≤ ((j : ℝ) + 1) * ((n : ℝ) - j) :=
    mul_nonneg (by positivity) (by linarith)
  have hd : 0 < 8 * ((n : ℝ) + (j + 1 : ℝ) * ((n : ℝ) - j)) := by positivity
  constructor <;> apply le_of_mul_le_mul_left _ hd <;> rw [formula h] <;>
    linarith [Nat.cast_nonneg (α := ℝ) j]

private theorem ratio_eq {n j : ℕ} (h : j < n) :
    ratio n j = (1 + err n j) / (1 - err n j) := by
  have hg : 0 < edge n j := by
    have := sub_pos.mpr (by exact_mod_cast h : (j : ℝ) < n)
    unfold edge
    positivity
  exact mul_div_mul_left _ _ hg.ne'

private theorem ratio_pos {n j : ℕ} (h : j < n) : 0 < ratio n j := by
  obtain ⟨l, u⟩ := small h
  rw [ratio_eq h]
  exact div_pos (by linarith) (by linarith)

private theorem amp_pos {n j : ℕ} (h : j ≤ n) : 0 < amp n j :=
  prod_pos fun _ hi => ratio_pos (lt_of_lt_of_le (mem_range.mp hi) h)

private theorem step (n j : ℕ) : amp n (j + 1) = amp n j * ratio n j :=
  prod_range_succ _ _

private theorem backwards {n j : ℕ} (h : j < n) :
    ratio n (n - 1 - j) = (ratio n j)⁻¹ := by
  have h1 : j ≤ n - 1 := by omega
  have h2 : 1 ≤ n := by omega
  have e : err n (n - 1 - j) = -err n j := by
    have g : edge n (n - 1 - j) = edge n j := by
      unfold edge
      rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one]
      congr 1
      ring
    rw [err, g, err, Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one]
    ring
  rw [ratio_eq (by omega), e, ratio_eq h, sub_neg_eq_add, ← sub_eq_add_neg, inv_div]

private theorem reflect {n j : ℕ} (hj : j ≤ n) : amp n (n - j) = amp n j := by
  induction j with
  | zero =>
    have he : amp n n = (amp n n)⁻¹ := by
      unfold amp
      rw [← prod_inv_distrib, ← prod_range_reflect (ratio n) n]
      exact prod_congr rfl fun i hi => backwards (mem_range.mp hi)
    have hp := amp_pos (le_refl n)
    have hsq : amp n n * amp n n = 1 :=
      (congrArg (amp n n * ·) he).trans (mul_inv_cancel₀ hp.ne')
    rw [Nat.sub_zero, show amp n 0 = 1 by simp [amp]]
    nlinarith only [hp, hsq]
  | succ j ih =>
    have hl : j < n := hj
    have e : amp n j = amp n (n - 1 - j) * (ratio n j)⁻¹ := by
      rw [← ih hl.le, ← backwards hl, ← step, show n - 1 - j + 1 = n - j by omega]
    rw [step, e, mul_assoc, inv_mul_cancel₀ (ratio_pos hl).ne', mul_one,
      show n - (j + 1) = n - 1 - j by omega]

private theorem quartic {e : ℝ} (he : 0 ≤ e) (hu : e ≤ 1 / 8) :
    1 + 8 * e ≤ ((1 + e) / (1 - e)) ^ 4 ∧
    (1 - 8 * e) * ((1 + e) / (1 - e)) ^ 4 ≤ 1 := by
  have h : 0 < 1 - e := by linarith
  constructor
  · have hd : 1 + 2 * e ≤ (1 + e) / (1 - e) := by
      rw [le_div_iff₀ h]
      linarith only [sq_nonneg e]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hd 4)
    have hh := one_add_mul_le_pow (by linarith : -2 ≤ 2 * e) 4
    norm_num at hh
    linarith only [hh]
  · rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
    have hp : 0 ≤ 32 * e ^ 2 + 40 * e ^ 3 + 32 * e ^ 4 + 8 * e ^ 5 := by positivity
    linear_combination hp

-- On the first half, 8e bounds the relative increase of the lower
-- comparison. The upper comparison uses 8e(j+2) ≤ 1.
private theorem grow {n j : ℕ} (hj : 2 * j + 1 ≤ n) :
    pot n (j + 1) ≤ pot n j * ratio n j ^ 4 ∧
    ((j : ℝ) + 1) * ratio n j ^ 4 ≤ j + 2 := by
  have h : j < n := by omega
  have hj' : 2 * (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hj0 := Nat.cast_nonneg (α := ℝ) j
  have hn : (0 : ℝ) < n := by linarith
  have hd : 0 < 8 * ((n : ℝ) + (j + 1 : ℝ) * ((n : ℝ) - j)) := by
    have hsub : 0 < (n : ℝ) - j := by linarith
    positivity
  have he : 0 ≤ err n j := by
    apply nonneg_of_mul_nonneg_right _ hd
    rw [formula h]
    linarith
  have ep : 8 * ((j : ℝ) + 2) * err n j ≤ 1 := by
    apply le_of_mul_le_mul_left _ hd
    rw [mul_left_comm, formula h]
    linarith only [hj0, sq_nonneg (j : ℝ)]
  have q := quartic he (small h).2
  rw [← ratio_eq h] at q
  constructor
  · have hp : 0 ≤ pot n j := by
      unfold pot
      have : 0 ≤ (n : ℝ) + 1 - j := by linarith
      positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left q.1 hp)
    rw [pot, pot, Nat.cast_add, Nat.cast_one]
    linear_combination -(formula h) + 8 * ((j : ℝ) + 1) * he
  · have hle : (j : ℝ) + 1 ≤ ((j : ℝ) + 2) * (1 - 8 * err n j) := by
      linear_combination ep
    refine le_trans (mul_le_mul_of_nonneg_right hle (by positivity)) ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_right (by positivity) q.2

private theorem half {n j : ℕ} (hj : 2 * j ≤ n) :
    pot n j ≤ (2 * (n : ℝ) + 1) * amp n j ^ 4 ∧ amp n j ^ 4 ≤ (j : ℝ) + 1 := by
  induction j with
  | zero =>
    simp [amp, pot]
    linarith
  | succ j ih =>
    obtain ⟨l, u⟩ := ih (by omega)
    obtain ⟨hl, hu⟩ := grow (by omega : 2 * j + 1 ≤ n)
    rw [step, mul_pow, ← mul_assoc, Nat.cast_succ, add_assoc (j : ℝ), one_add_one_eq_two]
    exact ⟨hl.trans (mul_le_mul_of_nonneg_right l (by positivity)),
      (mul_le_mul_of_nonneg_right u (by positivity)).trans hu⟩

private theorem fourth {n j : ℕ} (hj : j ≤ n) :
    width n j ≤ 4 * amp n j ^ 4 ∧ amp n j ^ 4 ≤ width n j := by
  let k := min j (n - j)
  have hk : 2 * k ≤ n := by unfold k; omega
  have e : amp n j = amp n k := by
    unfold k
    rcases le_total j (n - j) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, reflect hj]
  have m : width n j = (k : ℝ) + 1 := add_comm _ _
  rw [e, m]
  obtain ⟨l, u⟩ := half hk
  refine ⟨?_, u⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * (n : ℝ) + 1)
  have hd : 2 * (k : ℝ) ≤ n := by exact_mod_cast hk
  unfold pot at l
  have hp := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (k : ℝ) + 1)
  linarith only [hp, l, Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]

private theorem pointwise {n j : ℕ} (hj : j ≤ n) :
    (1 / 4) * width n j ^ (1 / 4 : ℝ) ≤ amp n j ∧
    amp n j ≤ Real.sqrt 2 * width n j ^ (1 / 4 : ℝ) := by
  have hm : 0 < width n j := by unfold width; positivity
  have p : (width n j ^ (1 / 4 : ℝ)) ^ 4 = width n j := by
    rw [← Real.rpow_mul_natCast hm.le]
    norm_num
  obtain ⟨l, u⟩ := fourth hj
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ (0 : ℕ)) (amp_pos hj).le
    rw [mul_pow, p]
    linarith
  · apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ (0 : ℕ)) (by positivity)
    rw [mul_pow, p, show Real.sqrt 2 ^ 4 = 4 by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num]
    linarith

-- Bound each summand by twice the increment of the square root.
private theorem root_sum (n : ℕ) :
    ∑ j ∈ range n, 1 / Real.sqrt (1 + (j : ℝ)) ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ, add_comm (1 : ℝ)]
    refine (add_le_add ih le_rfl).trans ?_
    rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n),
      Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 1)]

-- Use the nearer endpoint on each of the n edges.
private theorem two_ends (n : ℕ) :
    ∑ j ∈ range n, 1 / Real.sqrt (width (n - 1) j) ≤ 4 * Real.sqrt n := by
  let u := fun j : ℕ => 1 / Real.sqrt (1 + (j : ℝ))
  have hu (j) : 0 ≤ u j := by unfold u; positivity
  calc
    _ ≤ ∑ j ∈ range n, (u j + u (n - 1 - j)) := by
      refine sum_le_sum fun j _ => ?_
      unfold width
      rcases le_total j (n - 1 - j) with h | h
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (hu _)
      · rw [min_eq_right h]
        exact le_add_of_nonneg_left (hu _)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_range_reflect]
      have h : ∑ j ∈ range n, u j ≤ 2 * Real.sqrt n := root_sum n
      linarith only [h]

private theorem compare_width {n j : ℕ} (h : j < n) :
    width (n - 1) j ≤ width n j ∧ width n j ≤ 2 * width (n - 1) j ∧
    (n : ℝ) * width (n - 1) j ≤ 2 * edge n j ^ 2 := by
  have u : width (n - 1) j ≤ (j : ℝ) + 1 := by
    unfold width
    exact_mod_cast (by omega : 1 + min j (n - 1 - j) ≤ j + 1)
  have v : width (n - 1) j ≤ (n : ℝ) - j := by
    rw [le_sub_iff_add_le]
    unfold width
    exact_mod_cast (by omega : 1 + min j (n - 1 - j) + j ≤ n)
  refine ⟨?_, ?_, ?_⟩
  · unfold width
    exact_mod_cast (by omega : 1 + min j (n - 1 - j) ≤ 1 + min j (n - j))
  · unfold width
    exact_mod_cast (by omega : 1 + min j (n - j) ≤ 2 * (1 + min j (n - 1 - j)))
  · rw [edge_sq h]
    have w : 0 ≤ width (n - 1) j := by unfold width; positivity
    have hu := mul_le_mul_of_nonneg_right u (w.trans v)
    have hv := mul_le_mul_of_nonneg_right v (w.trans u)
    linarith only [hu, hv, w]

private theorem edge_lower {n j : ℕ} (h : j < n) :
    (n : ℝ) * width (n - 1) j ≤ 4 * (edge n j * (1 - err n j)) ^ 2 := by
  have he := (small h).2
  have e : 2 ≤ 4 * (1 - err n j) ^ 2 := by
    linarith only [he, sq_nonneg (err n j)]
  rw [mul_pow]
  exact (compare_width h).2.2.trans (by
    rw [mul_left_comm (4 : ℝ)]
    exact (mul_le_mul_of_nonneg_right e (sq_nonneg (edge n j))).trans_eq (mul_comm _ _))

private theorem inv_sum {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ range (n + 1), (amp n j)⁻¹ ^ 2 ≤ 64 * Real.sqrt n := by
  have hlast : amp n n = 1 := by simpa [amp] using reflect (Nat.zero_le n)
  rw [sum_range_succ, hlast, inv_one, one_pow]
  calc
    _ ≤ ∑ j ∈ range n, 2 * (1 / Real.sqrt (width (n - 1) j)) + 1 := by
      refine add_le_add (sum_le_sum ?_) le_rfl
      intro j hj
      have h := mem_range.mp hj
      have hw : 0 < width (n - 1) j := by unfold width; positivity
      have hf := amp_pos h.le
      have e : Real.sqrt (width (n - 1) j) ≤ 2 * amp n j ^ 2 := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        refine ((compare_width h).1.trans (fourth h.le).1).trans_eq ?_
        ring
      rw [inv_pow, ← one_div, ← mul_div_assoc, mul_one,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact e
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have h1 : 1 ≤ Real.sqrt n := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by exact_mod_cast hn : (1 : ℝ) ≤ n)
      linarith only [two_ends n, h1]

private theorem edge_term {n j : ℕ} (h : j < n) :
    amp n j ^ 2 / (edge n j * (1 - err n j)) ^ 2 ≤
      (8 / (n : ℝ)) * (1 / Real.sqrt (width (n - 1) j)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt h)
  have hw : 0 < width (n - 1) j := by unfold width; positivity
  have hl := edge_lower h
  have ha : 0 < (edge n j * (1 - err n j)) ^ 2 := by
    linarith only [hl, mul_pos hn hw]
  have he : amp n j ^ 2 ≤ 2 * Real.sqrt (width (n - 1) j) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hw.le, ← pow_mul]
    norm_num
    linarith only [(fourth h.le).2, (compare_width h).2.1, hw]
  rw [div_mul_div_comm, mul_one, div_le_div_iff₀ ha (by positivity)]
  calc
    _ ≤ 2 * Real.sqrt (width (n - 1) j) * (n * Real.sqrt (width (n - 1) j)) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = 2 * ((n : ℝ) * width (n - 1) j) := by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt hw.le, mul_assoc]
    _ ≤ _ := by linarith only [hl]

private theorem edge_sum {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ range n, amp n j ^ 2 / (edge n j * (1 - err n j)) ^ 2 ≤ 32 / Real.sqrt n := by
  have h : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  refine (sum_le_sum (fun _ hj => edge_term (mem_range.mp hj))).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (two_ends n) (by positivity : (0 : ℝ) ≤ 8 / n)).trans_eq ?_
  field_simp
  rw [Real.sq_sqrt h.le]
  ring

end S151Aux

open S151Aux

theorem S151 : QPCP.Statement.S151 := by
  intro n hn g d e α β f m
  exact ⟨fun _ h => reflect h, fun _ h => pointwise h, inv_sum hn, edge_sum hn⟩

end QPCP.Proof
