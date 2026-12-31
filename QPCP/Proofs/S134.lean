import QPCP.Statements

namespace QPCP.Proof

open Matrix MeasureTheory Finset
open scoped Kronecker ComplexOrder

-- Continuation 51, A05. Round the two spectra using a common shift.
-- On the band, their rounded difference is 0 or ±1, and is the average
-- of two products of signs. Integration restores the real difference.
namespace S134Aux

private noncomputable def sgn (n : ℤ) : ℝ := if n % 4 < 2 then 1 else -1

private theorem signs (n : ℤ) : sgn n = 1 ∨ sgn n = -1 := by
  unfold sgn
  split <;> simp

private theorem step (n : ℤ) : sgn (n + 2) = -sgn n := by
  unfold sgn
  split_ifs <;> norm_num <;> omega

private theorem unit (n : ℤ) : sgn n * sgn n = 1 := by
  rcases signs n with h | h <;> simp [h]

private theorem near (p q : ℤ) (hl : p ≤ q + 1) (hr : q ≤ p + 1) :
    sgn p * sgn (q + 1) - sgn (p + 1) * sgn q = 2 * ((p : ℝ) - q) := by
  rcases (show p = q ∨ p = q + 1 ∨ q = p + 1 by omega) with e | e | e
  · subst p
    ring
  · subst p
    rw [unit, show q + 1 + 1 = q + 2 by omega, step, neg_mul, unit, Int.cast_add, Int.cast_one]
    ring
  · subst q
    rw [unit, show p + 1 + 1 = p + 2 by omega, step, mul_neg, unit, Int.cast_add, Int.cast_one]
    ring

private noncomputable def rounded (x t : ℝ) : ℝ := ⌊x + t⌋

private theorem int_round (x : ℝ) : IntervalIntegrable (rounded x) volume 0 1 := by
  have h : Monotone (rounded x) := by
    intro t u h
    exact Int.cast_le.mpr (Int.floor_mono (add_le_add_right h x))
  exact h.intervalIntegrable

private theorem avg_round (x : ℝ) :
    (∫ t in (0 : ℝ)..1, rounded x t) =
      x + (∫ t in (0 : ℝ)..1, t) - ∫ t in (0 : ℝ)..1, Int.fract t := by
  have hp : Function.Periodic (fun t : ℝ => Int.fract t) 1 := Int.fract_add_one
  have he : (∫ t in (0 : ℝ)..1, Int.fract (x + t)) =
      (∫ t in (0 : ℝ)..1, Int.fract t) := by
    rw [intervalIntegral.integral_comp_add_left (fun t => Int.fract t) x, add_zero]
    simpa using hp.intervalIntegral_add_eq x 0
  have hi : IntervalIntegrable (fun t : ℝ => t) volume 0 1 :=
    (show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _
  have hr : (fun t => Int.fract (x + t)) = (fun t => x + t - rounded x t) := rfl
  rw [hr, intervalIntegral.integral_sub (intervalIntegrable_const.add hi) (int_round x),
    intervalIntegral.integral_add intervalIntegrable_const hi, intervalIntegral.integral_const,
    sub_zero, one_smul] at he
  linarith only [he]

private noncomputable def mass {I : Type} [Fintype I] (v : I → ℂ) := (star v ⬝ᵥ v).re

private noncomputable def form {I J : Type} [Fintype I] [Fintype J]
    (W : Matrix I J ℂ) (u : I → ℂ) (v : J → ℂ) := (star u ⬝ᵥ (W *ᵥ v)).re

private theorem iso {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {W : Matrix I J ℂ} (hw : Wᴴ * W = 1) (v : J → ℂ) : mass (W *ᵥ v) = mass v := by
  rw [mass, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hw, one_mulVec]
  rfl

private theorem pair_le {I : Type} [Fintype I] (u v : I → ℂ) :
    2 * (star u ⬝ᵥ v).re ≤ mass u + mass v := by
  have h := (Complex.le_def.mp (dotProduct_star_self_nonneg (u - v))).1
  have e : (star v ⬝ᵥ u).re = (star u ⬝ᵥ v).re := by
    rw [show star v ⬝ᵥ u = star (star u ⬝ᵥ v) by
      rw [star_dotProduct], Complex.star_def, Complex.conj_re]
  rw [Complex.zero_re, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    Complex.sub_re, Complex.sub_re, Complex.sub_re, e] at h
  unfold mass
  linarith only [h]

private noncomputable def mask {I : Type} (p : I → ℤ) (u : I → ℂ) :=
  fun i => (sgn (p i) : ℂ) * u i

private theorem mass_mask {I : Type} [Fintype I] (p : I → ℤ) (u : I → ℂ) :
    mass (mask p u) = mass u := by
  rw [mass, mass, dotProduct, dotProduct]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rcases signs (p i) with h | h <;> simp [mask, h]

private theorem mask_le {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {W : Matrix I J ℂ} (hw : Wᴴ * W = 1) (p : I → ℤ) (q : J → ℤ)
    (u : I → ℂ) (v : J → ℂ) :
    |2 * form W (mask p u) (mask q v)| ≤ mass u + mass v := by
  have h := pair_le (mask p u) (W *ᵥ mask q v)
  have g := pair_le (-(mask p u)) (W *ᵥ mask q v)
  rw [iso hw, mass_mask, mass_mask] at h
  rw [show mass (-(mask p u)) = mass (mask p u) by simp [mass], iso hw,
    mass_mask, mass_mask, star_neg, neg_dotProduct, Complex.neg_re] at g
  exact abs_le.mpr ⟨by unfold form; linarith only [g], h⟩

private noncomputable def entry {I J : Type} (W : Matrix I J ℂ)
    (u : I → ℂ) (v : J → ℂ) (ij : I × J) :=
  (star (u ij.1) * (W ij.1 ij.2 * v ij.2)).re

private theorem expand {I J : Type} [Fintype I] [Fintype J] (W : Matrix I J ℂ)
    (u : I → ℂ) (v : J → ℂ) : form W u v = ∑ ij : I × J, entry W u v ij := by
  simp only [form, dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, Complex.re_sum,
    Fintype.sum_prod_type, entry]

private theorem expand_mask {I J : Type} [Fintype I] [Fintype J] (W : Matrix I J ℂ)
    (p : I → ℤ) (q : J → ℤ) (u : I → ℂ) (v : J → ℂ) :
    form W (mask p u) (mask q v) =
      ∑ ij : I × J, sgn (p ij.1) * sgn (q ij.2) * entry W u v ij := by
  rw [expand]
  refine sum_congr rfl fun ij _ => ?_
  rcases signs (p ij.1) with h | h <;> rcases signs (q ij.2) with k | k <;>
    simp [entry, mask, h, k]

private theorem discrete {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {W : Matrix I J ℂ} (hw : Wᴴ * W = 1) (p : I → ℤ) (q : J → ℤ)
    (hb : ∀ i j, W i j ≠ 0 → p i ≤ q j + 1 ∧ q j ≤ p i + 1)
    (u : I → ℂ) (v : J → ℂ) :
    2 * ∑ ij : I × J, ((p ij.1 : ℝ) - q ij.2) * entry W u v ij ≤ mass u + mass v := by
  let p' := fun i => p i + 1
  let q' := fun j => q j + 1
  have he : 2 * ∑ ij : I × J, ((p ij.1 : ℝ) - q ij.2) * entry W u v ij =
      form W (mask p u) (mask q' v) - form W (mask p' u) (mask q v) := by
    rw [expand_mask, expand_mask, ← sum_sub_distrib, Finset.mul_sum]
    refine sum_congr rfl fun ij _ => ?_
    by_cases h : W ij.1 ij.2 = 0
    · simp [entry, h]
    have h' := hb _ _ h
    rw [← sub_mul, ← mul_assoc, ← near _ _ h'.1 h'.2]
  rw [he]
  linarith only [(abs_le.mp (mask_le hw p q' u v)).2, (abs_le.mp (mask_le hw p' q u v)).1]

private noncomputable def diff {I J : Type} (W : Matrix I J ℂ) (p : I → ℝ) (q : J → ℝ) :=
  Matrix.of fun i j => ((p i - q j : ℝ) : ℂ) * W i j

private theorem band_one {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {W : Matrix I J ℂ} (hw : Wᴴ * W = 1) (p : I → ℝ) (q : J → ℝ)
    (hb : ∀ i j, W i j ≠ 0 → |p i - q j| ≤ 1)
    (u : I → ℂ) (v : J → ℂ) : 2 * form (diff W p q) u v ≤ mass u + mass v := by
  let f := fun ij : I × J => fun t =>
    (rounded (p ij.1) t - rounded (q ij.2) t) * entry W u v ij
  have hi (ij : I × J) (_ : ij ∈ univ) : IntervalIntegrable (f ij) volume 0 1 :=
    ((int_round _).sub (int_round _)).mul_const _
  have h (t : ℝ) : 2 * ∑ ij, f ij t ≤ mass u + mass v := by
    refine discrete hw (fun i => ⌊p i + t⌋) (fun j => ⌊q j + t⌋) ?_ u v
    intro i j hij
    obtain ⟨hl, hr⟩ := abs_le.mp (hb i j hij)
    constructor
    · rw [← Int.floor_add_one]
      exact Int.floor_mono (by linarith only [hr])
    · rw [← Int.floor_add_one]
      exact Int.floor_mono (by linarith only [hl])
  have hi' : IntervalIntegrable (fun t => ∑ ij, f ij t) volume 0 1 := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum univ hi
  have e : (∫ t in (0 : ℝ)..1, 2 * ∑ ij, f ij t) ≤ ∫ _ in (0 : ℝ)..1, mass u + mass v :=
    intervalIntegral.integral_mono_on zero_le_one (hi'.const_mul 2)
      intervalIntegrable_const (fun t _ => h t)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hi,
    intervalIntegral.integral_const, sub_zero, one_smul] at e
  refine le_trans (le_of_eq ?_) e
  rw [expand]
  congr 1
  refine sum_congr rfl fun ij _ => ?_
  unfold f
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub (int_round _)
    (int_round _), avg_round, avg_round, sub_sub_sub_cancel_right, add_sub_add_right_eq_sub]
  rw [entry, entry, diff, of_apply, mul_assoc, mul_left_comm, Complex.re_ofReal_mul]

private theorem contraction {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {W : Matrix I J ℂ} (hw : Wᴴ * W = 1) (p : I → ℝ) (q : J → ℝ)
    (hb : ∀ i j, W i j ≠ 0 → |p i - q j| ≤ 1) (v : J → ℂ) :
    mass (diff W p q *ᵥ v) ≤ mass v := by
  have h := band_one hw p q hb (diff W p q *ᵥ v) v
  change 2 * mass (diff W p q *ᵥ v) ≤ mass (diff W p q *ᵥ v) + mass v at h
  linarith only [h]

private theorem band {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {W : Matrix I J ℂ} (hw : Wᴴ * W = 1) (p : I → ℝ) (q : J → ℝ)
    {ω : ℝ} (hω : 0 ≤ ω) (hb : ∀ i j, W i j ≠ 0 → |p i - q j| ≤ ω) (v : J → ℂ) :
    mass ((diagonal (fun i => (p i : ℂ)) * W - W * diagonal (fun j => (q j : ℂ))) *ᵥ v) ≤
      ω ^ 2 * mass v := by
  let T := diff W (fun i => p i / ω) (fun j => q j / ω)
  have h (i j) (hij : W i j ≠ 0) : |p i / ω - q j / ω| ≤ 1 := by
    rcases hω.eq_or_lt with he | hp
    · simp [← he]
    rw [← sub_div, abs_div, abs_of_pos hp, div_le_one hp]
    exact hb i j hij
  have he : diagonal (fun i => (p i : ℂ)) * W - W * diagonal (fun j => (q j : ℂ)) =
      (ω : ℂ) • T := by
    ext i j
    rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, mul_comm (W i j), ← sub_mul,
      Matrix.smul_apply, smul_eq_mul]
    unfold T diff
    rw [of_apply, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    by_cases hij : W i j = 0
    · simp [hij]
    have hij' : ω * (p i / ω - q j / ω) = p i - q j := by
      rcases hω.eq_or_lt with hz | hp
      · have ha := abs_nonpos_iff.mp ((hb i j hij).trans_eq hz.symm)
        simp [← hz, ha]
      rw [← sub_div, mul_div_cancel₀ _ hp.ne']
    rw [hij']
  rw [he, smul_mulVec, mass, star_smul, smul_dotProduct, dotProduct_smul,
    smul_smul, Complex.star_def, Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow,
    smul_eq_mul, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (contraction hw _ _ h v) (sq_nonneg _)

private theorem adjoint {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {W : Matrix I J ℂ} (hw : Wᴴ * W = 1) (v : I → ℂ) : mass (Wᴴ *ᵥ v) ≤ mass v := by
  have h := pair_le (W *ᵥ (Wᴴ *ᵥ v)) v
  rw [iso hw, star_mulVec, ← dotProduct_mulVec] at h
  change 2 * mass (Wᴴ *ᵥ v) ≤ mass (Wᴴ *ᵥ v) + mass v at h
  linarith only [h]

end S134Aux

open S134Aux

theorem S134 : QPCP.Statement.S134 := by
  intro ι E _ _ _ _ U lam W ω hu hω hw hband G GE X Y
  let V := U ⊗ₖ (1 : Matrix E E ℂ)
  let D := diagonal fun a => (lam a : ℂ)
  let p := fun i : ι × E => lam i.1
  let B := diagonal fun i => (p i : ℂ)
  let T := Vᴴ * W * U
  have hu₁ : Uᴴ * U = 1 := hu.1
  have hu₂ : U * Uᴴ = 1 := hu.2
  have hv₁ : Vᴴ * V = 1 := by
    unfold V
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hu₁,
      Matrix.one_mul, one_kronecker_one]
  have hv₂ : V * Vᴴ = 1 := by
    unfold V
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hu₂,
      Matrix.one_mul, one_kronecker_one]
  have ht : Tᴴ * T = 1 := by
    unfold T
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, Matrix.mul_assoc Uᴴ, Matrix.mul_assoc Wᴴ,
      ← Matrix.mul_assoc V Vᴴ, hv₂, Matrix.one_mul, hw, Matrix.mul_one, hu₁]
  have hb : ∀ i j, T i j ≠ 0 → |p i - lam j| ≤ ω := by
    rintro ⟨a, e⟩ j h
    exact le_of_not_gt fun hlt => h (hband a e j hlt)
  have hB : B = D ⊗ₖ (1 : Matrix E E ℂ) := by
    change B = D ⊗ₖ (diagonal (fun _ : E => (1 : ℂ)))
    unfold D
    rw [diagonal_kronecker_diagonal]
    simp only [mul_one]
    rfl
  have hge : GE = V * B * Vᴴ := by
    rw [hB]
    unfold V
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
    rfl
  have he : X = V * (B * T - T * D) * Uᴴ := by
    change GE * W - W * (U * D * Uᴴ) = _
    have ht₁ : T * Uᴴ = Vᴴ * W := by unfold T; rw [Matrix.mul_assoc, hu₂, Matrix.mul_one]
    have ht₂ : V * T = W * U := by
      unfold T
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hv₂, Matrix.one_mul]
    rw [hge, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc V (B * T),
      Matrix.mul_assoc B T, ht₁, ← Matrix.mul_assoc V T, ht₂]
    simp only [Matrix.mul_assoc]
  have hx (v : ι → ℂ) : mass (X *ᵥ v) ≤ ω ^ 2 * mass v := by
    have h := band ht p lam hω hb (Uᴴ *ᵥ v)
    rw [iso (show (Uᴴ)ᴴ * Uᴴ = 1 by rw [conjTranspose_conjTranspose, hu₂])] at h
    rw [he, ← mulVec_mulVec, ← mulVec_mulVec, iso hv₁]
    exact h
  refine ⟨hx, fun v => ?_⟩
  have hy : Y = Wᴴ * X := by
    change Wᴴ * GE * W - G = Wᴴ * (GE * W - W * G)
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ W, hw, Matrix.one_mul]
  rw [hy, ← mulVec_mulVec]
  exact (adjoint hw _).trans (hx v)

end QPCP.Proof
