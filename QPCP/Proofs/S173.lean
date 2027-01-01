import QPCP.Statements

namespace QPCP.Proof

open Polynomial Polynomial.Chebyshev Matrix Finset Real
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

-- Consolidated report, Q 04. Use the shifted Chebyshev comparison
-- polynomial, retaining the different sign conditions for odd and even m.
namespace S173Aux

private noncomputable def poly (m : ℕ) : ℝ[X] :=
  C (1 / 2) * (1 + (T ℝ m).comp (C 2 * X - 1))

private theorem degree_poly (m : ℕ) : (poly m).natDegree ≤ m := by
  have h : (C (2 : ℝ) * X - 1).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact (natDegree_C_mul_le _ _).trans (by simp)
  unfold poly
  refine (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le (by simp) ?_))
  rw [natDegree_comp, natDegree_T, Int.natAbs_natCast]
  simpa using Nat.mul_le_mul_left m h

private theorem value (m : ℕ) (x : ℝ) :
    (poly m).eval x = (1 + (T ℝ m).eval (2 * x - 1)) / 2 := by
  simp only [poly, eval_mul, eval_add, eval_sub, eval_C, eval_one, eval_comp, eval_X]
  ring

private theorem lower {m : ℕ} {x : ℝ} (hx : Odd m → 0 ≤ x) :
    0 ≤ (poly m).eval x := by
  rw [value]
  by_cases h : 0 ≤ x
  · rcases le_total x 1 with h' | h'
    · have h₁ := (eval_T_real_mem_Icc (m : ℤ)
        (show 2 * x - 1 ∈ Set.Icc (-1) 1 by constructor <;> linarith)).1
      linarith only [h₁]
    linarith only [one_le_eval_T_real (m : ℤ) (show 1 ≤ 2 * x - 1 by linarith)]
  have he : Even m := Nat.not_odd_iff_even.mp (mt hx h)
  have he' := one_le_negOnePow_mul_eval_T_real (m : ℤ)
    (show 2 * x - 1 ≤ -1 by linarith)
  rw [Int.negOnePow_even _ he.natCast] at he'
  norm_num at he'
  linarith only [he']

private theorem ceiling {m : ℕ} {x : ℝ} (hx : x ≤ 1) (hp : Even m → 0 ≤ x) :
    (poly m).eval x ≤ 1 := by
  rw [value]
  by_cases h : 0 ≤ x
  · have h₁ := (eval_T_real_mem_Icc (m : ℤ)
      (show 2 * x - 1 ∈ Set.Icc (-1) 1 by constructor <;> linarith)).2
    linarith only [h₁]
  have ho : Odd m := Nat.not_even_iff_odd.mp (mt hp h)
  have ho' := one_le_negOnePow_mul_eval_T_real (m : ℤ)
    (show 2 * x - 1 ≤ -1 by linarith)
  rw [Int.negOnePow_odd _ ho.natCast] at ho'
  norm_num at ho'
  linarith only [ho']

private theorem beyond {x : ℝ} (hx : 1 ≤ x) (m : ℕ) :
    (poly m).eval x = cosh (m * arcosh √x) ^ 2 := by
  have h : 2 * x - 1 = cosh (2 * arcosh √x) := by
    rw [cosh_two_mul]
    have he := cosh_sq_sub_sinh_sq (arcosh √x)
    rw [cosh_arcosh (one_le_sqrt.mpr hx), sq_sqrt (by linarith)] at he ⊢
    linarith
  rw [value, h, T_real_cosh, Int.cast_natCast, mul_left_comm (m : ℝ), cosh_two_mul]
  linarith only [cosh_sq_sub_sinh_sq (m * arcosh √x)]

private theorem invert {m : ℕ} {M x : ℝ} (hm : 1 ≤ m) (hM : 1 ≤ M)
    (h : (poly m).eval x ≤ M) :
    x ≤ cosh (arcosh √M / m) ^ 2 := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  rcases le_total x 1 with hx | hx
  · exact hx.trans (one_le_pow₀ (one_le_cosh _))
  rw [beyond hx] at h
  have hx' := arcosh_nonneg (one_le_sqrt.mpr hx)
  have hM' := arcosh_nonneg (one_le_sqrt.mpr hM)
  have hs : cosh (m * arcosh √x) ≤ cosh (arcosh √M) := by
    rw [cosh_arcosh (one_le_sqrt.mpr hM)]
    exact Real.le_sqrt_of_sq_le h
  rw [cosh_le_cosh, abs_of_nonneg (mul_nonneg hm'.le hx'), abs_of_nonneg hM'] at hs
  have e : cosh (arcosh √x) ≤ cosh (arcosh √M / m) := by
    rw [cosh_le_cosh, abs_of_nonneg hx', abs_of_nonneg (by positivity), le_div_iff₀ hm', mul_comm]
    exact hs
  rw [cosh_arcosh (one_le_sqrt.mpr hx)] at e
  simpa only [sq_sqrt (show 0 ≤ x by linarith)] using pow_le_pow_left₀ (sqrt_nonneg _) e 2

private theorem compression {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}
    {A B P : Matrix I I ℂ} (h : ∀ j : ℕ, j ≤ m → P * A ^ j * P = P * B ^ j * P) :
    P * aeval A (poly m) * P = P * aeval B (poly m) * P := by
  simp only [aeval_eq_sum_range, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  exact sum_congr rfl fun i hi =>
    congrArg ((poly m).coeff i • ·)
      (h i ((Nat.le_of_lt_succ (mem_range.mp hi)).trans (degree_poly m)))

-- Pinching, by expanding the sum of the positive forms with
-- multipliers M Pᵢ - I. This does not require a matrix square root.
private theorem pinching {I : Type} [Fintype I] [DecidableEq I] {M : ℕ}
    (hM : 1 ≤ M) (P : Fin M → Matrix I I ℂ) (hp : ∀ i, IsStarProjection (P i))
    (hs : ∑ i, P i = 1) {F : Matrix I I ℂ} (hf : 0 ≤ F)
    (hc : ∀ i, P i * F * P i ≤ P i) : F ≤ (M : ℝ) • 1 := by
  let D := fun i => (M : ℝ) • P i - (1 : Matrix I I ℂ)
  have hd (i) : (D i)ᴴ = D i := by
    unfold D
    rw [conjTranspose_sub, conjTranspose_smul, star_trivial, conjTranspose_one,
      show (P i)ᴴ = P i from (hp i).isSelfAdjoint]
  have ho (i) : 0 ≤ D i * F * D i := by
    have h := ((nonneg_iff_posSemidef.mp hf).conjTranspose_mul_mul_same (D i)).nonneg
    rwa [hd] at h
  have e : ∑ i, D i * F * D i = (M : ℝ) •
      ((M : ℝ) • (∑ i, P i * F * P i) - F) := by
    simp only [D, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, sum_sub_distrib, ← Finset.smul_sum,
      ← Matrix.mul_sum, ← Matrix.sum_mul, hs, sum_const, card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    module
  have h := nonneg_iff_posSemidef.mp (sum_nonneg (s := univ) fun i _ => ho i)
  rw [e] at h
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have ht := (h.smul (inv_nonneg.mpr hm.le)).nonneg
  rw [inv_smul_smul₀ hm.ne', sub_nonneg] at ht
  have hle := (sum_le_sum (s := univ) fun i _ => hc i).trans_eq hs
  refine ht.trans ?_
  rw [Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.mp hle).smul hm.le

private theorem transfer {I : Type} [Fintype I] [DecidableEq I] {M : ℕ}
    (hM : 1 ≤ M) (P : Fin M → Matrix I I ℂ) (hp : ∀ i, IsStarProjection (P i))
    (hs : ∑ i, P i = 1) {F G : Matrix I I ℂ} (hf : 0 ≤ F) (hg : G ≤ 1)
    (he : ∀ i, P i * F * P i = P i * G * P i) : F ≤ (M : ℝ) • 1 := by
  refine pinching hM P hp hs hf fun i => ?_
  rw [he, Matrix.le_iff]
  have h := (Matrix.le_iff.mp hg).conjTranspose_mul_mul_same (P i)
  rwa [show (P i)ᴴ = P i from (hp i).isSelfAdjoint, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, show P i * P i = P i from (hp i).isIdempotentElem] at h

end S173Aux

open S173Aux

theorem S173 : QPCP.Statement.S173 := by
  intro n M m A B P hM hm ha hb hp hs he hc hodd heven lam
  have h₀ : 0 ≤ aeval A (poly m) := by
    rw [← cfc_polynomial _ _ ha.isSelfAdjoint]
    apply cfc_nonneg
    exact fun x hx => lower fun h =>
      (StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) A ha.isSelfAdjoint).mp
        (hodd h).nonneg x hx
  have h₁ : aeval B (poly m) ≤ 1 := by
    rw [← cfc_polynomial _ _ hb.isSelfAdjoint]
    apply cfc_le_one
    have hB : B ≤ algebraMap ℝ _ 1 := by rw [map_one]; exact Matrix.le_iff.mpr hc
    intro x hx
    refine ceiling ((le_algebraMap_iff_spectrum_le hb.isSelfAdjoint).mp hB x hx) fun h => ?_
    exact (StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) B hb.isSelfAdjoint).mp
      (heven h).nonneg x hx
  have hu := transfer hM P hp hs h₀ h₁ fun i => compression (he i)
  rw [← cfc_polynomial _ _ ha.isSelfAdjoint, ← Algebra.algebraMap_eq_smul_one] at hu
  have hval := (cfc_le_algebraMap_iff (poly m).eval (M : ℝ) A
    (poly m).continuous.continuousOn ha.isSelfAdjoint).mp hu
  let r := cosh (arcosh (√(M : ℝ)) / m) ^ 2
  have hA : A ≤ algebraMap ℝ _ r :=
    le_algebraMap_of_spectrum_le
      (fun x hx => invert hm (by exact_mod_cast hM) (hval x hx)) ha.isSelfAdjoint
  rw [Algebra.algebraMap_eq_smul_one, Matrix.le_iff] at hA
  have hr : 0 < r := by unfold r; positivity
  have h := hA.smul (inv_nonneg.mpr hr.le)
  rw [smul_sub, inv_smul_smul₀ hr.ne', RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
  unfold lam
  rw [one_div]
  exact h

end QPCP.Proof
