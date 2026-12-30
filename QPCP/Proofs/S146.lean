import QPCP.Statements

namespace QPCP.Proof

open Matrix Finset
open scoped ComplexOrder

-- Continuation 47, §3.6, (9). Subtract a kernel vector before bounding
-- the energy. Keep the complex amplitudes in both factors of the form.
namespace S146Aux

private theorem residual {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (ha : A.PosSemidef) (hle : (1 - A).PosSemidef)
    (x y : ι → ℂ) (hy : A *ᵥ y = 0) :
    energyOn A x ≤ (star (x - y) ⬝ᵥ (x - y)).re := by
  have cross : star y ⬝ᵥ (A *ᵥ x) = 0 := by
    have h : star (A *ᵥ y) ⬝ᵥ x = 0 := by rw [hy, star_zero, zero_dotProduct]
    rwa [star_mulVec, ← dotProduct_mulVec, ha.isHermitian.eq] at h
  have same : energyOn A (x - y) = energyOn A x := by
    rw [energyOn, mulVec_sub, hy, sub_zero, star_sub, sub_dotProduct, cross, sub_zero]
    rfl
  rw [← same]
  have h := (Complex.le_def.mp (hle.dotProduct_mulVec_nonneg (x - y))).1
  rw [Complex.zero_re, sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg] at h
  exact h

private theorem tensor_mass {ι : Type} [Fintype ι] {n : ℕ}
    (z : Fin n → ℂ) {u : ι → ℂ} (hu : IsStateOn u) :
    let v := fun x : Fin n × ι => z x.1 * u x.2
    (star v ⬝ᵥ v).re = ∑ t, ‖z t‖ ^ 2 := by
  intro v
  have h : star v ⬝ᵥ v = ∑ t, star (z t) * z t * (star u ⬝ᵥ u) := by
    simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, v, Finset.mul_sum]
    refine sum_congr rfl fun t _ => sum_congr rfl fun i _ => ?_
    rw [star_mul]
    ac_rfl
  rw [h, Complex.re_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [show star u ⬝ᵥ u = 1 from hu, mul_one, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re]

-- Any real center works. Use the stated weighted means in the final step.
private theorem one_coordinate {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : Fin n → ℂ} {A : Matrix (Fin n × ι) (Fin n × ι) ℂ}
    (ha : A.PosSemidef) (hle : (1 - A).PosSemidef)
    (hk : ∀ u : ι → ℂ, A *ᵥ (fun x => α x.1 * u x.2) = 0)
    {u : ι → ℂ} (hu : IsStateOn u) (f : Fin n → ℝ) (c : ℝ) :
    energyOn A (fun x => α x.1 * (f x.1 : ℂ) * u x.2) ≤
      ∑ t, ‖α t‖ ^ 2 * (f t - c) ^ 2 := by
  let z (t : Fin n) := α t * ((f t - c : ℝ) : ℂ)
  have diff : (fun x : Fin n × ι => α x.1 * (f x.1 : ℂ) * u x.2) -
      (fun x => α x.1 * ((c : ℂ) • u) x.2) = (fun x => z x.1 * u x.2) := by
    funext x
    simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, mul_sub,
      sub_mul, mul_assoc]
  refine (residual ha hle _ _ (hk ((c : ℂ) • u))).trans_eq ?_
  rw [diff]
  refine (tensor_mass z hu).trans (sum_congr rfl fun t _ => ?_)
  unfold z
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

end S146Aux

open S146Aux

theorem S146 : QPCP.Statement.S146 := by
  intro n ι _ _ α A θ φ χ ha hle _ hk hφ hχ p P fbar gbar F G
  exact add_le_add (one_coordinate ha hle hk hφ (fun t => Real.cos (θ t)) fbar)
    (one_coordinate ha hle hk hχ (fun t => Real.sin (θ t)) gbar)

end QPCP.Proof
