import QPCP.Statements

namespace QPCP.Proof

-- Volume VI, Proposition 23.2. The double-root calculation becomes
-- a square after taking the square roots of the endpoint denominators.
namespace S186Aux

private theorem gap (a b g A B z : ℝ) (ha : A ^ 2 = a * (1 - a) + g * (b - a))
    (hb : B ^ 2 = b * (1 - b)) :
    g * (b - a) ^ 2 * (g * (b - z) + z * (1 - z)) -
      g * (z - a) * (b - z) * (a + b - 2 * a * b + g * (b - a) + 2 * (B * A)) =
    g * (A * (b - z) - B * (z - a)) ^ 2 := by
  linear_combination -g * (b - z) ^ 2 * ha - g * (z - a) ^ 2 * hb

end S186Aux

open S186Aux

theorem S186 : QPCP.Statement.S186 := by
  intro a b g ha hab hb hg f Δ
  have h₁ : 0 < a * (1 - a) + g * (b - a) :=
    add_pos (mul_pos ha (sub_pos.mpr (hab.trans hb))) (mul_pos hg (sub_pos.mpr hab))
  have h₂ := mul_pos (ha.trans hab) (sub_pos.mpr hb)
  let A := Real.sqrt (a * (1 - a) + g * (b - a))
  let B := Real.sqrt (b * (1 - b))
  have pa : 0 < A := Real.sqrt_pos.mpr h₁
  have pb : 0 < B := Real.sqrt_pos.mpr h₂
  let M := a + b - 2 * a * b + g * (b - a) + 2 * (B * A)
  have pm : 0 < M := by
    unfold M
    rw [show a + b - 2 * a * b = 2 * a * (1 - b) + (b - a) by ring]
    have := sub_pos.mpr hb
    have := sub_pos.mpr hab
    positivity
  have closed : Δ = g * (b - a) ^ 2 / M := by
    unfold Δ
    rw [Real.sqrt_mul h₂.le]
  have den (z : ℝ) (hz : z ∈ Set.Ioo a b) : 0 < g * (b - z) + z * (1 - z) :=
    add_pos (mul_pos hg (sub_pos.mpr hz.2))
      (mul_pos (ha.trans hz.1) (sub_pos.mpr (hz.2.trans hb)))
  have cert (z : ℝ) := gap a b g A B z (Real.sq_sqrt h₁.le) (Real.sq_sqrt h₂.le)
  -- The barycentric point makes the square vanish.
  let x := (A * b + B * a) / (A + B)
  have ps := add_pos pa pb
  have hx : x ∈ Set.Ioo a b := by
    constructor
    · apply (lt_div_iff₀ ps).mpr
      linear_combination A * hab
    · apply (div_lt_iff₀ ps).mpr
      linear_combination B * hab
  have attain : f x = Δ := by
    have eq : A * (b - x) - B * (x - a) = 0 := by
      unfold x
      field_simp
      ring
    rw [closed]
    apply (div_eq_div_iff (den x hx).ne' pm.ne').mpr
    have h := cert x
    rw [eq, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
    exact (sub_eq_zero.mp h).symm
  have best : IsGreatest (f '' Set.Ioo a b) Δ := by
    refine ⟨⟨x, hx, attain⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [closed]
    apply (div_le_div_iff₀ (den z hz) pm).mpr
    apply sub_nonneg.mp
    unfold M
    rw [cert z]
    exact mul_nonneg hg.le (sq_nonneg _)
  refine ⟨best.isLUB, ?_⟩
  have num : g * (x - a) * (b - x) ≤ g * (b - a) ^ 2 / 4 := by
    linear_combination (g / 4) * sq_nonneg (2 * x - a - b)
  have floor : a * (1 - b) ≤ g * (b - x) + x * (1 - x) :=
    (mul_le_mul hx.1.le (sub_le_sub_left hx.2.le _) (sub_nonneg.mpr hb.le)
      (ha.trans hx.1).le).trans (le_add_of_nonneg_left (mul_nonneg hg.le (sub_nonneg.mpr hx.2.le)))
  rw [← attain, mul_assoc 4 a, ← div_div]
  exact div_le_div₀ (by positivity) num (mul_pos ha (sub_pos.mpr hb)) floor

end QPCP.Proof
