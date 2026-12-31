import QPCP.Statements

namespace QPCP.Proof

open Finset Complex
open scoped Real

-- Continuation 51, D14. Shift the Fourier indices by d to absorb the
-- alternating signs. The transform of the absolute weights then has
-- constant second difference on the interior of the grid.
namespace S152Aux

private noncomputable def node (d j : ℕ) := Real.pi * (j : ℝ) / d

private noncomputable def phase (d j : ℕ) := exp ((node d j : ℂ) * I)

private noncomputable def amp (d j : ℕ) : ℝ :=
  if j = 0 then (2 * (d : ℝ) ^ 2 + 1) / 6 else 1 / (2 * Real.sin (node d j / 2) ^ 2)

private noncomputable def weight (d j : ℕ) : ℝ :=
  if j = 0 then -(2 * (d : ℝ) ^ 2 + 1) / 6
  else (-1) ^ (j + 1) / (2 * Real.sin (Real.pi * j / d / 2) ^ 2)

private theorem weight_eq (d j : ℕ) :
    weight d j = -((-1 : ℝ) ^ j) * amp d j := by
  by_cases h : j = 0
  · simp [h, weight, amp]
    ring
  simp only [weight, amp, node, ite_eq_right h, pow_succ]
  ring

private theorem phase_half {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    phase d j ^ d = (-1 : ℂ) ^ j := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [phase, ← exp_nat_mul, ← exp_pi_mul_I, ← exp_nat_mul]
  congr 1
  unfold node
  push_cast
  field_simp

private theorem phase_full {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    phase d j ^ (2 * d) = 1 := by
  rw [mul_comm, pow_mul, phase_half hd, ← pow_mul, mul_comm, pow_mul]
  simp

private theorem phase_swap (d j k : ℕ) : phase d j ^ k = phase d k ^ j := by
  simp only [phase, node, ← exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem phase_ne {d j : ℕ} (hj : 0 < j) (hlt : j < 2 * d) : phase d j ≠ 1 := by
  have e : phase d j = exp (2 * Real.pi * I * (j : ℂ) / ((↑(2 * d : ℕ)) : ℂ)) := by
    rw [phase, node]
    congr 1
    push_cast
    ring
  rw [e, Ne, exp_two_pi_mul_I_mul_div_eq_one_iff (by omega)]
  exact Nat.not_dvd_of_pos_of_lt hj hlt

private theorem ortho {d k : ℕ} (hk : 0 < k) (hlt : k < 2 * d) :
    ∑ j ∈ range (2 * d), phase d j ^ k = 0 := by
  simp_rw [fun j => phase_swap d j k]
  exact (mul_eq_zero.mp ((geom_sum_mul (phase d k) (2 * d)).trans
    (sub_eq_zero.mpr (phase_full (by omega) k)))).resolve_right
      (sub_ne_zero.mpr (phase_ne hk hlt))

private theorem chord (t : ℝ) :
    (exp ((t : ℂ) * I) - 1) ^ 2 =
      -4 * (Real.sin (t / 2) : ℂ) ^ 2 * exp ((t : ℂ) * I) := by
  let u := ((t / 2 : ℝ) : ℂ)
  have e : exp ((t : ℂ) * I) = exp (u * I) ^ 2 := by
    rw [sq, ← exp_add]
    unfold u
    push_cast
    ring_nf
  have h : 2 * (Real.sin (t / 2) : ℂ) * exp (u * I) =
      (1 - exp (u * I) ^ 2) * I := by
    rw [Complex.ofReal_sin]
    change 2 * Complex.sin u * exp (u * I) = _
    rw [Complex.sin, neg_mul, exp_neg]
    field_simp
  have h₂ := congrArg (fun z : ℂ => z ^ 2) h
  simp only [mul_pow, I_sq] at h₂
  rw [e]
  linear_combination h₂

private theorem multiplier {d j : ℕ} (hj : j ∈ range (2 * d)) :
    (amp d j : ℂ) * (phase d j - 1) ^ 2 =
      -2 * phase d j + if j = 0 then 2 else 0 := by
  by_cases h : j = 0
  · simp [h, phase, node]
  have hp := phase_ne (Nat.pos_of_ne_zero h) (mem_range.mp hj)
  have he : (phase d j - 1) ^ 2 =
      -4 * (Real.sin (node d j / 2) : ℂ) ^ 2 * phase d j := chord _
  have hn : (Real.sin (node d j / 2) : ℂ) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul] at he
    exact hp (sub_eq_zero.mp (sq_eq_zero_iff.mp he))
  rw [he, amp, ite_eq_right h, ite_eq_right h, add_zero]
  push_cast at hn ⊢
  field_simp
  norm_num

private noncomputable def moment (d k : ℕ) :=
  ∑ j ∈ range (2 * d), (amp d j : ℂ) * phase d j ^ k

private theorem second {d k : ℕ} (hk : k + 1 < 2 * d) :
    moment d (k + 2) - 2 * moment d (k + 1) + moment d k = 2 := by
  unfold moment
  rw [Finset.mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  calc
    _ = ∑ j ∈ range (2 * d), (-2 * phase d j ^ (k + 1) +
        if j = 0 then (2 : ℂ) else 0) := by
      refine sum_congr rfl fun j hj => ?_
      have h := congrArg (fun z => z * phase d j ^ k) (multiplier hj)
      rw [add_mul] at h
      have e : (if j = 0 then (2 : ℂ) else 0) * phase d j ^ k =
          if j = 0 then 2 else 0 := by
        by_cases he : j = 0 <;> simp [he, phase, node]
      rw [e] at h
      rw [pow_succ, pow_succ]
      linear_combination h
    _ = 2 := by
      rw [sum_add_distrib, ← Finset.mul_sum, ortho (by omega) hk]
      simp [show 0 < 2 * d by omega]

private theorem moment_sum {d : ℕ} (hd : 1 ≤ d) :
    ∑ k ∈ range (2 * d), moment d k =
      (2 * (d : ℂ)) * (2 * (d : ℂ) ^ 2 + 1) / 6 := by
  unfold moment
  rw [Finset.sum_comm]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp [amp, phase, node]
    ring
  intro j hj h
  rw [← Finset.mul_sum]
  simp_rw [fun k => phase_swap d j k]
  rw [ortho (Nat.pos_of_ne_zero h) (mem_range.mp hj), mul_zero]

-- Periodicity rules out a nonconstant affine correction. The zeroth
-- quadrature weight fixes the remaining constant through the mean.
private theorem flat {n : ℕ} (hn : 0 < n) (f : ℕ → ℂ)
    (hs : ∀ k, k + 1 < n → f (k + 2) - 2 * f (k + 1) + f k = 0)
    (he : f n = f 0) (hz : ∑ i ∈ range n, f i = 0) (k : ℕ) (hk : k ≤ n) : f k = 0 := by
  have hstep (i : ℕ) (hi : i < n) : f (i + 1) - f i = f 1 - f 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← ih (by omega)]
      linear_combination hs i hi
  have hl (i : ℕ) (hi : i ≤ n) : f i = f 0 + i * (f 1 - f 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ]
      linear_combination hstep i hi + ih (by omega)
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h₀ : f 1 - f 0 = 0 := by
    apply (mul_eq_zero.mp (show (n : ℂ) * (f 1 - f 0) = 0 by
      linear_combination he - hl n le_rfl)).resolve_left hn'
  have hc (i : ℕ) (hi : i ≤ n) : f i = f 0 := by rw [hl i hi, h₀, mul_zero, add_zero]
  rw [hc k hk]
  rw [sum_congr rfl (fun i (hi : i ∈ range n) => hc i (mem_range.mp hi).le),
    sum_const, card_range, nsmul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hn'

private theorem squares (d n : ℕ) :
    ∑ i ∈ range n, ((i : ℂ) - d) ^ 2 =
      n * (((n : ℂ) - 1) * (2 * n - 1) / 6 - (n - 1) * d + d ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem moment_eq {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (hk : k ≤ 2 * d) :
    moment d k = ((k : ℂ) - d) ^ 2 := by
  apply sub_eq_zero.mp
  refine flat (n := 2 * d) (by omega) (fun i => moment d i - ((i : ℂ) - d) ^ 2)
    ?_ ?_ ?_ k hk
  · intro i hi
    push_cast
    linear_combination second hi
  · have he : moment d (2 * d) = moment d 0 := by
      simp only [moment, phase_full hd, pow_zero]
    rw [he]
    push_cast
    ring
  · rw [sum_sub_distrib, moment_sum hd, squares]
    push_cast
    ring

private theorem total {d : ℕ} (hd : 1 ≤ d) :
    ∑ j ∈ range (2 * d), |weight d j| = (d : ℝ) ^ 2 := by
  have eq (j : ℕ) : |weight d j| = amp d j := by
    have hp : 0 ≤ amp d j := by unfold amp; split <;> positivity
    rw [weight_eq, abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg hp]
  simp_rw [eq]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_pow]
  simpa [moment] using moment_eq hd 0 (by omega)

private theorem frequency {d : ℕ} (hd : 1 ≤ d) (l : ℤ)
    (hl : l ∈ Icc (-(d : ℤ)) d) :
    ∑ j ∈ range (2 * d), (weight d j : ℂ) * exp (I * l * (node d j : ℂ)) =
      -((l : ℂ) ^ 2) := by
  rw [mem_Icc] at hl
  let k := (l + (d : ℤ)).toNat
  have hk : k ≤ 2 * d := by unfold k; omega
  have he : (k : ℂ) = l + d := by
    exact_mod_cast (show (k : ℤ) = l + d by unfold k; omega)
  have hp (j : ℕ) : phase d j ^ k =
      (-1 : ℂ) ^ j * exp (I * l * (node d j : ℂ)) := by
    rw [← phase_half hd j, phase, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, he]
    ring_nf
  have hm := moment_eq hd k hk
  rw [he, add_sub_cancel_right] at hm
  rw [← hm, moment, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [weight_eq, hp]
  push_cast
  ring

end S152Aux

open S152Aux

theorem S152 : QPCP.Statement.S152 := by
  intro d c hd P P'' w
  have h (x : ℝ) : P'' x =
      ∑ j ∈ range (2 * d), (weight d j : ℂ) * P (x + node d j) := by
    unfold P P''
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun l hl => ?_
    rw [← frequency hd l hl, Finset.sum_mul, Finset.sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_add, mul_add, exp_add]
    ring
  refine ⟨h, total hd, fun M hM x => ?_⟩
  rw [h]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range (2 * d), |weight d j| * M := by
      refine sum_le_sum fun j _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, total hd]

end QPCP.Proof
