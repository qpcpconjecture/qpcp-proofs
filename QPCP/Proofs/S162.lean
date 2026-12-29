import QPCP.Statements

namespace QPCP.Proof

open Finset Real Polynomial.Chebyshev

-- Consolidated report, S 11. With w/m = sin² θ the profile is an average
-- of sin²(jθ). Retaining the endpoint term in the telescoping sum makes
-- the large-angle estimate work for every k ≥ 1, including k = 1.
namespace S162Aux

private theorem last_term (f : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ Icc 1 (k + 1), f j = (∑ j ∈ Icc 1 k, f j) + f (k + 1) := by
  have eq : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
    ext j
    simp only [mem_Icc, mem_insert]
    omega
  rw [eq, sum_insert (by simp), add_comm]

private theorem sine_mul (θ : ℝ) (j : ℕ) : |sin (j * θ)| ≤ j * |sin θ| := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul, sin_add, add_mul, one_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

private theorem squares (k : ℕ) :
    (k : ℝ) ^ 3 ≤ 3 * ∑ j ∈ Icc 1 k, (j : ℝ) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [last_term, Nat.cast_succ]
    linarith only [ih, Nat.cast_nonneg (α := ℝ) k]

private theorem small_sine {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π / 2) :
    3 / 8 * x ^ 2 ≤ sin x ^ 2 := by
  have coef : (3 : ℝ) / 8 ≤ (2 / π) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 2]
  refine (mul_le_mul_of_nonneg_right coef (sq_nonneg x)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (mul_le_sin hx hx') 2

private theorem small (k : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (h : k * θ ≤ π / 2) :
    (k : ℝ) ^ 3 / 8 * sin θ ^ 2 ≤ ∑ j ∈ Icc 1 k, sin (j * θ) ^ 2 := by
  calc
    _ ≤ (3 / 8 * ∑ j ∈ Icc 1 k, (j : ℝ) ^ 2) * θ ^ 2 := by
      apply mul_le_mul _ sin_sq_le_sq (sq_nonneg _) (by positivity)
      linarith only [squares k]
    _ = ∑ j ∈ Icc 1 k, 3 / 8 * ((j : ℝ) * θ) ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact sum_congr rfl fun j _ => by rw [mul_pow, mul_assoc]
    _ ≤ _ := by
      refine sum_le_sum fun j hj => small_sine (by positivity) ?_
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Icc.mp hj).2) hθ).trans h

-- The adjacent sine differences telescope without dividing by sin θ.
private theorem telescope (k : ℕ) (θ : ℝ) :
    4 * sin θ * (∑ j ∈ Icc 1 k, sin (j * θ) ^ 2) =
      (2 * k + 1) * sin θ - sin ((2 * k + 1) * θ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : sin ((2 * ((k : ℝ) + 1) + 1) * θ) - sin ((2 * k + 1) * θ) =
        2 * sin θ * (1 - 2 * sin (((k : ℝ) + 1) * θ) ^ 2) := by
      rw [sin_sub_sin, show ((2 * ((k : ℝ) + 1) + 1) * θ - (2 * k + 1) * θ) / 2 = θ by ring,
        show ((2 * ((k : ℝ) + 1) + 1) * θ + (2 * k + 1) * θ) / 2 =
          2 * (((k : ℝ) + 1) * θ) by ring, cos_two_mul_eq_one_sub]
    rw [last_term, Nat.cast_succ]
    linear_combination ih + step

private theorem large (k : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ π / 2)
    (h : π / 2 ≤ k * θ) : (k : ℝ) / 8 ≤ ∑ j ∈ Icc 1 k, sin (j * θ) ^ 2 := by
  have ks : 1 ≤ k * sin θ := by
    calc
      (1 : ℝ) = 2 / π * (π / 2) := by field_simp
      _ ≤ 2 / π * (k * θ) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = k * (2 / π * θ) := mul_left_comm _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_sin hθ hθ') (by positivity)
  have hs : 0 < sin θ := pos_of_mul_pos_right (zero_lt_one.trans_le ks) (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_left _ hs
  linarith only [telescope k θ, ks, hs, sin_le_one ((2 * k + 1) * θ)]

private theorem upper (k : ℕ) (θ : ℝ) :
    (∑ j ∈ Icc 1 k, sin (j * θ) ^ 2) ≤ k * min 1 ((k : ℝ) ^ 2 * sin θ ^ 2) := by
  have term (j : ℕ) (hj : j ∈ Icc 1 k) :
      sin (j * θ) ^ 2 ≤ min 1 ((k : ℝ) ^ 2 * sin θ ^ 2) := by
    rw [← sq_abs]
    apply le_min (pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _))
    have h := (sine_mul θ j).trans (mul_le_mul_of_nonneg_right
      (show (j : ℝ) ≤ k by exact_mod_cast (mem_Icc.mp hj).2) (abs_nonneg _))
    simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  simpa only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] using sum_le_sum term

end S162Aux

open S162Aux

theorem S162 : QPCP.Statement.S162 := by
  intro k m w hk hm hw hw' P
  have kp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k from hk)
  have mp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  let θ := arccos (1 - 2 * w / m) / 2
  have hθ : 0 ≤ θ := div_nonneg (arccos_nonneg _) zero_le_two
  have hθ' : θ ≤ π / 2 := div_le_div_of_nonneg_right (arccos_le_pi _) (by norm_num)
  have ha : cos (2 * θ) = 1 - 2 * w / m := by
    unfold θ
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    apply cos_arccos _ (sub_le_self _ (by positivity))
    have h : 2 * w / m ≤ 2 :=
      (div_le_iff₀ mp).mpr (mul_le_mul_of_nonneg_left hw' zero_le_two)
    linear_combination h
  have hsq : sin θ ^ 2 = w / m := by
    rw [cos_two_mul_eq_one_sub, mul_div_assoc] at ha
    linear_combination -ha / 2
  have term (j : ℕ) : 1 - (T ℝ (j : ℤ)).eval (1 - 2 * w / m) = 2 * sin (j * θ) ^ 2 := by
    rw [← ha, T_real_cos, Int.cast_natCast, mul_left_comm, cos_two_mul_eq_one_sub, sub_sub_cancel]
  have eq : k * P = ∑ j ∈ Icc 1 k, sin (j * θ) ^ 2 := by
    unfold P
    simp only [term, ← Finset.mul_sum]
    rw [one_div, mul_left_comm (k : ℝ) (_⁻¹), ← mul_assoc (k : ℝ) 2, mul_comm (k : ℝ) 2,
      inv_mul_cancel_left₀ (by positivity)]
  rw [mul_div_assoc, ← hsq]
  constructor
  · apply le_of_mul_le_mul_left _ kp
    rw [eq]
    rcases le_total (k * θ) (π / 2) with h | h
    · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _)
        (by norm_num : (0 : ℝ) ≤ 1 / 8)) kp.le).trans ?_
      exact (by ring : (k : ℝ) * (1 / 8 * ((k : ℝ) ^ 2 * sin θ ^ 2)) =
        (k : ℝ) ^ 3 / 8 * sin θ ^ 2).trans_le (small k hθ h)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _)
      (by norm_num : (0 : ℝ) ≤ 1 / 8)) kp.le).trans ?_
    rw [mul_one, ← mul_div_assoc, mul_one]
    exact large k hθ hθ' h
  exact le_of_mul_le_mul_left (eq.trans_le (upper k θ)) kp

end QPCP.Proof
