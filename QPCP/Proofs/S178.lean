import QPCP.Statements

namespace QPCP.Proof

open Real

-- Consolidated report, S 05–06. Normalize by the larger input.
-- In the tail we only need R ≥ 2η, so the tangent bound for exp suffices.
namespace S178Aux

private noncomputable def rate (u η v : ℝ) :=
  4 * η + exp (u / 2) * sin (η * v) / sinh (v / 2)

private theorem chord {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    sinh (t * x) ≤ t * (exp x / 2) := by
  have cv : ConvexOn ℝ (Set.Ici 0) sinh := by
    apply MonotoneOn.convexOn_of_deriv (convex_Ici _) continuous_sinh.continuousOn
      differentiable_sinh.differentiableOn
    rw [Real.deriv_sinh]
    exact cosh_strictMonoOn.monotoneOn.mono interior_subset
  have h := cv.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr le_rfl) ht
    (sub_nonneg.mpr ht') (by ring : t + (1 - t) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, sinh_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ ht)
  rw [sinh_eq]
  exact div_le_div_of_nonneg_right (sub_le_self _ (exp_pos _).le) zero_le_two

private theorem near {u η v : ℝ} (hu : 0 < u) (he : 0 < η) (huη : η * u = 1)
    (hv : 0 < v) (h : v ≤ u) : 1 ≤ rate u η v := by
  have x : η * v ≤ 1 := (mul_le_mul_of_nonneg_left h he.le).trans_eq huη
  have sin_bound : η * v / 2 ≤ sin (η * v) := by
    have c : (η * v) ^ 3 ≤ η * v := pow_le_of_le_one (by positivity) x (by decide)
    linarith only [sin_ge_sub_cube (by positivity : 0 ≤ η * v), c, mul_pos he hv]
  have sh := chord (by positivity : 0 ≤ u / 2) (by positivity) x
  rw [show η * v * (u / 2) = v / 2 by
    calc
      _ = (η * u) * (v / 2) := by ring
      _ = _ := by rw [huη, one_mul]] at sh
  apply le_add_of_nonneg_of_le (by positivity : 0 ≤ 4 * η)
  rw [le_div_iff₀ (sinh_pos_iff.mpr (by positivity : 0 < v / 2)), one_mul]
  exact sh.trans ((show η * v * (exp (u / 2) / 2) = exp (u / 2) * (η * v / 2) by ring).le.trans
    (mul_le_mul_of_nonneg_left sin_bound (exp_pos _).le))

private theorem tail {u η v : ℝ} (hu : 0 < u) (he : 0 < η) (huη : η * u = 1)
    (hv : u ≤ v) : 2 * η ≤ rate u η v := by
  have vp := hu.trans_le hv
  have sp : 0 < sinh (v / 2) := sinh_pos_iff.mpr (by positivity)
  have ep := exp_pos (u / 2)
  unfold rate
  by_cases h : η * v ≤ π
  · have pos := sin_nonneg_of_nonneg_of_le_pi (mul_pos he vp).le h
    exact le_add_of_le_of_nonneg (by linarith only [he]) (by positivity)
  -- A negative lobe can start only after v has passed πu.
  have big : 3 * u ≤ v := by
    have p := mul_le_mul_of_nonneg_left (pi_gt_three.le.trans (le_of_not_ge h)) hu.le
    rw [← mul_assoc, mul_comm u η, huη, one_mul] at p
    exact (mul_comm _ _).le.trans p
  have gap : u * exp (u / 2) ≤ 2 * sinh (v / 2) := by
    have a := mul_le_mul_of_nonneg_right (add_one_le_exp u) ep.le
    rw [← exp_add] at a
    have b := exp_le_exp.mpr (by linarith only [big] : u + u / 2 ≤ v / 2)
    have c := exp_le_exp.mpr (by linarith only [hu, vp] : -(v / 2) ≤ u / 2)
    rw [sinh_eq]
    linear_combination a + b + c
  have bound := mul_le_mul_of_nonneg_left gap he.le
  rw [← mul_assoc, huη, one_mul] at bound
  have lo : -(2 * η) ≤ exp (u / 2) * sin (η * v) / sinh (v / 2) := by
    rw [le_div_iff₀ sp]
    have hs := mul_le_mul_of_nonneg_left (neg_one_le_sin (x := η * v)) ep.le
    linear_combination bound + hs
  linear_combination lo

private noncomputable def inc (v : ℝ) := 1 - exp (-v)

private theorem inc_nn {v : ℝ} (hv : 0 ≤ v) : 0 ≤ inc v :=
  sub_nonneg.mpr ((exp_le_exp.mpr (neg_nonpos.mpr hv)).trans_eq exp_zero)

private theorem diff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℝ) :
    a ^ s - b ^ s = a ^ s * inc (s * log (a / b)) := by
  rw [inc, mul_sub, mul_one, rpow_def_of_pos ha, rpow_def_of_pos hb, ← exp_add,
    log_div ha.ne' hb.ne']
  ring_nf

-- The exponential chord gives η(1-e⁻ᵛ) ≤ 1-e⁻⁽ηᵛ⁾. For ηv ≥ 1,
-- the right side is at least half, so the tail rate suffices.
private theorem rate_bound {u η v : ℝ} (hu : 0 < u) (he : 0 < η) (hl : η ≤ 1)
    (huη : η * u = 1) (hv : 0 < v) : η * inc v ≤ inc (η * v) * rate u η v := by
  rcases le_total v u with h | h
  · have c := convexOn_exp.2 (Set.mem_univ (-v)) (Set.mem_univ 0) he.le
      (sub_nonneg.mpr hl) (by ring : η + (1 - η) = 1)
    simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one, mul_neg] at c
    apply le_trans _ (le_mul_of_one_le_right (inc_nn (mul_pos he hv).le) (near hu he huη hv h))
    unfold inc
    linear_combination c
  · have arg : 1 ≤ η * v := huη.symm.le.trans (mul_le_mul_of_nonneg_left h he.le)
    have half : 1 / 2 ≤ inc (η * v) := by
      have lo : 2 ≤ exp (η * v) := exp_one_gt_two.le.trans (exp_le_exp.mpr arg)
      rw [inc, exp_neg, ← one_div]
      linarith only [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) lo]
    have hi : inc v ≤ 1 := sub_le_self _ (exp_pos _).le
    refine (mul_le_of_le_one_right he.le hi).trans ?_
    calc
      η = 1 / 2 * (2 * η) := by ring
      _ ≤ _ := mul_le_mul half (tail hu he huη h) (by positivity) (inc_nn (mul_pos he hv).le)

end S178Aux

open S178Aux

theorem S178 : QPCP.Statement.S178 := by
  intro u a b hu hb hba η B p R
  rcases hba.eq_or_lt with h | h
  · subst a
    simp
  have ha := hb.trans h
  have up := zero_lt_one.trans_le hu
  have he : 0 < η := div_pos one_pos up
  have hl : η ≤ 1 := (one_div_le_one_div_of_le zero_lt_one hu).trans_eq one_div_one
  have huη : η * u = 1 := one_div_mul_cancel up.ne'
  let v := log (a / b)
  have hv : 0 < v := log_pos ((one_lt_div hb).mpr h)
  have q : p / 2 ≤ 1 := by unfold p; linarith only [hl]
  have c : inc (p / 2 * v) ≤ inc v :=
    sub_le_sub_left (exp_le_exp.mpr (neg_le_neg (mul_le_of_le_one_left hv.le q))) _
  have n : 0 ≤ inc (p / 2 * v) := inc_nn (by unfold p; positivity)
  have prod : η * inc (p / 2 * v) ^ 2 ≤ inc (η * v) * inc v * R v := by
    calc
      _ ≤ η * inc v ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ n c 2) he.le
      _ = η * inc v * inc v := by ring
      _ ≤ inc (η * v) * rate u η v * inc v :=
        mul_le_mul_of_nonneg_right (rate_bound up he hl huη hv) (inc_nn hv.le)
      _ = _ := mul_right_comm _ _ _
  have pow : (a ^ (p / 2)) ^ 2 = a ^ η * a := by
    rw [← rpow_two, ← rpow_mul ha.le, div_mul_cancel₀ _ two_ne_zero,
      rpow_add ha, rpow_one, mul_comm]
  have ab : a - b = a * inc v := by simpa [v] using diff ha hb 1
  rw [diff ha hb (p / 2), diff ha hb η, ab, mul_pow, pow]
  convert mul_le_mul_of_nonneg_left prod (mul_nonneg (rpow_pos_of_pos ha η).le ha.le) using 1 <;>
    unfold v <;> ring

end QPCP.Proof
