import QPCP.Statements

namespace QPCP.Proof

open MeasureTheory Set Filter
open scoped Topology

-- Continuation 51, E20. Both endpoint terms use the same affine weight
-- with a different intercept.
namespace S139Aux

private theorem affine {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ℝ → E} (hg : ContDiff ℝ 1 g) (b c : ℝ) :
    (∫ t in (0 : ℝ)..1, (b - c * t) • deriv g t) =
      (b - c) • g 1 - b • g 0 + c • ∫ t in (0 : ℝ)..1, g t := by
  have hw (t : ℝ) : HasDerivAt (fun x => b - c * x) (-c) t := by
    simpa using ((hasDerivAt_id' t).const_mul c).const_sub b
  rw [intervalIntegral.integral_smul_deriv_eq_deriv_smul
    (u' := fun _ => -c) (fun t _ => hw t)
    (fun t _ => (hg.differentiable one_ne_zero t).hasDerivAt)
    intervalIntegrable_const ((hg.continuous_deriv le_rfl).intervalIntegrable _ _),
    intervalIntegral.integral_smul, neg_smul, sub_neg_eq_add, mul_zero, sub_zero, mul_one]

-- Away from 0, 1/2 and 1, the two quadratic pieces give the same ratio.
private theorem density :
    let s : ℝ → ℝ := fun t => if t ≤ 1 / 2 then 4 * t ^ 2 else 4 * (1 - t) ^ 2
    (∫ t in (0 : ℝ)..1, deriv s t ^ 2 / s t) = 16 := by
  intro s
  have h : (∫ t in (0 : ℝ)..1, deriv s t ^ 2 / s t) = ∫ _t in (0 : ℝ)..1, (16 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne (1 / 2 : ℝ), volume.ae_ne (1 : ℝ)] with t ht h₁
    intro h
    rw [uIoc_of_le zero_le_one] at h
    rcases lt_or_gt_of_ne ht with hl | hr
    · have he : s =ᶠ[𝓝 t] fun x => 4 * x ^ 2 := by
        filter_upwards [gt_mem_nhds hl] with x hx using ite_eq_left (le_of_lt hx)
      have hd := ((hasDerivAt_id' t).pow 2).const_mul 4
      simp only [Pi.pow_apply] at hd
      rw [he.deriv_eq, hd.deriv, he.eq_of_nhds]
      have ht' : 0 < t := h.1
      norm_num
      field_simp
      ring
    · have he : s =ᶠ[𝓝 t] fun x => 4 * (1 - x) ^ 2 := by
        filter_upwards [lt_mem_nhds hr] with x hx using ite_eq_right (not_le_of_gt hx)
      have hd := (((hasDerivAt_id' t).const_sub 1).pow 2).const_mul 4
      simp only [Pi.pow_apply] at hd
      rw [he.deriv_eq, hd.deriv, he.eq_of_nhds]
      have ht' : 1 - t ≠ 0 := sub_ne_zero.mpr h₁.symm
      norm_num
      field_simp
      ring
  rw [h, intervalIntegral.integral_const, sub_zero, one_smul]

end S139Aux

open S139Aux

theorem S139 : QPCP.Statement.S139 := by
  intro E _ _ _ g F₀ F_R hg a c EF s
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [show ∀ t : ℝ, a + c * (1 - t) = (a + c) - c * t from fun t => by ring]
    rw [affine hg]
    unfold EF a c
    module
  · rw [affine hg]
    unfold EF a c
    module
  · rw [density]
    norm_num [c]

end QPCP.Proof
