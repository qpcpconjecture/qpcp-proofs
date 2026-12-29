import QPCP.Statements

namespace QPCP.Proof

open Matrix Finset

-- Continuation 18, Lemma 34.1. The two-projector estimate is the
-- weighted version of the one used in the deletion argument for S132.
namespace S216Aux

private noncomputable def len {ι : Type} [Fintype ι] (v : ι → ℂ) :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖

private theorem len_sq {ι : Type} [Fintype ι] (v : ι → ℂ) :
    len v ^ 2 = (star v ⬝ᵥ v).re := by
  unfold len
  rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rfl

private theorem gram {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    energyOn (Aᴴ * A) v = len (A *ᵥ v) ^ 2 := by
  rw [len_sq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  rfl

private theorem proj {ι : Type} [Fintype ι] {P : Matrix ι ι ℂ} (hp : IsStarProjection P)
    (v : ι → ℂ) : energyOn P v = len (P *ᵥ v) ^ 2 := by
  rw [← gram, show Pᴴ = P from hp.isSelfAdjoint, show P * P = P from hp.isIdempotentElem]

private theorem sand {ι : Type} [Fintype ι] (A H : Matrix ι ι ℂ) (v : ι → ℂ) :
    energyOn H (A *ᵥ v) = energyOn (Aᴴ * H * A) v := by
  unfold energyOn
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

private theorem form_sum {ι : Type} [Fintype ι] {J : Type} (s : Finset J)
    (P : J → Matrix ι ι ℂ) (v : ι → ℂ) :
    energyOn (∑ i ∈ s, P i) v = ∑ i ∈ s, energyOn (P i) v := by
  simp only [energyOn, sum_mulVec, dotProduct_sum, Complex.re_sum]

-- Q is the common part. What remains is sandwiched between P and R,
-- so Cauchy-Schwarz costs the lengths of the two projected vectors.
private theorem angle {ι : Type} [Fintype ι] {P R Q : Matrix ι ι ℂ}
    (hp : IsStarProjection P) (hr : IsStarProjection R) (hq : IsStarProjection Q)
    (hpq : P * Q = Q) (hrq : R * Q = Q) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ w, energyOn (((P - Q) * (R - Q))ᴴ * ((P - Q) * (R - Q))) w ≤
      c ^ 2 * (star w ⬝ᵥ w).re)
    (v : ι → ℂ) : 0 ≤ energyOn (P * R) v + len (P *ᵥ v) * c * len (R *ᵥ v) := by
  let D := P * R - Q
  have hqr : Q * R = Q := by
    have e := congrArg Matrix.conjTranspose hrq
    rwa [conjTranspose_mul, show Qᴴ = Q from hq.isSelfAdjoint,
      show Rᴴ = R from hr.isSelfAdjoint] at e
  have diff : (P - Q) * (R - Q) = D := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hpq, hqr,
      show Q * Q = Q from hq.isIdempotentElem, sub_self, sub_zero]
  rw [diff] at hb
  have hD : P * D * R = D := by
    unfold D
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, show P * P = P from hp.isIdempotentElem, hpq,
      Matrix.sub_mul, Matrix.mul_assoc, show R * R = R from hr.isIdempotentElem, hqr]
  have bound (w : ι → ℂ) : len (D *ᵥ w) ≤ c * len w := by
    rw [← sq_le_sq₀ (show 0 ≤ len (D *ᵥ w) from norm_nonneg _)
      (mul_nonneg hc (show 0 ≤ len w from norm_nonneg _)), mul_pow, ← gram, len_sq]
    exact hb w
  have hform : (star (P *ᵥ v) ⬝ᵥ (D *ᵥ (R *ᵥ v))).re = energyOn D v := by
    rw [star_mulVec, show Pᴴ = P from hp.isSelfAdjoint, ← dotProduct_mulVec,
      mulVec_mulVec, mulVec_mulVec, hD]
    rfl
  have hcs (x y : ι → ℂ) : |(star x ⬝ᵥ y).re| ≤ len x * len y := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp]
    exact norm_inner_le_norm _ _
  have h := (hcs (P *ᵥ v) (D *ᵥ (R *ᵥ v))).trans
    (mul_le_mul_of_nonneg_left (bound _) (show 0 ≤ len (P *ᵥ v) from norm_nonneg _))
  rw [hform, ← mul_assoc] at h
  have hsub : energyOn D v = energyOn (P * R) v - energyOn Q v := by
    simp only [D, energyOn, sub_mulVec, dotProduct_sub, Complex.sub_re]
  have hq0 : 0 ≤ energyOn Q v := (sq_nonneg _).trans_eq (proj hq v).symm
  exact neg_le_iff_add_nonneg.mp
    (((abs_le.mp h).1.trans_eq hsub).trans (sub_le_self _ hq0))

private theorem form_smul {ι : Type} [Fintype ι] (w : ℝ) (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    energyOn ((w : ℂ) • A) v = w * energyOn A v := by
  rw [energyOn, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rfl

-- Convert a lower bound on H² relative to H into a bound off the kernel.
private theorem nonzero_eigenvalue {ι : Type} [Fintype ι] {H : Matrix ι ι ℂ}
    {t : ℝ} (h0 : ∀ v, 0 ≤ energyOn H v)
    (hsq : ∀ v, t * energyOn H v ≤ energyOn (H * H) v)
    (μ : ℝ) (v : ι → ℂ) (hv : v ≠ 0) (he : H *ᵥ v = (μ : ℂ) • v) (hμ : μ ≠ 0) :
    t ≤ μ := by
  have hp : 0 < energyOn H v := by
    refine lt_of_le_of_ne (h0 v) (Ne.symm ?_)
    rw [energyOn, he, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, ← len_sq]
    exact mul_ne_zero hμ (pow_ne_zero _ (by simp [len, hv]))
  apply le_of_mul_le_mul_right _ hp
  refine (hsq v).trans_eq ?_
  rw [energyOn, ← mulVec_mulVec, he, mulVec_smul, dotProduct_smul, smul_eq_mul,
    Complex.re_ofReal_mul]
  rfl

end S216Aux

open S216Aux

theorem S216 : QPCP.Statement.S216 := by
  intro ι _ _ M q R c w t hq hR h₁ h₂ _ hc _ diagC commC hbound hw hcert H
  let x (v : ι → ℂ) (i : Fin M) := Real.sqrt (w i) * len (q i *ᵥ v)
  have total (v : ι → ℂ) : energyOn H v = ∑ i, x v i ^ 2 := by
    unfold H
    rw [form_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [form_smul, proj (hq i)]
    unfold x
    rw [mul_pow, Real.sq_sqrt (hw i).le]
  have h0 (v : ι → ℂ) : 0 ≤ energyOn H v := by
    rw [total]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have pair (v : ι → ℂ) (i j : Fin M) :
      len (q i *ᵥ v) * ((if i = j then 1 else 0) - c i j) * len (q j *ᵥ v) ≤
        energyOn (q i * q j) v := by
    by_cases e : i = j
    · subst j
      rw [ite_eq_left rfl, diagC, sub_zero, mul_one, ← sq,
        show q i * q i = q i from (hq i).isIdempotentElem, proj (hq i)]
    rw [ite_eq_right e, zero_sub]
    by_cases h : q i * q j = q j * q i
    · have eq : energyOn (q j) (q i *ᵥ v) = energyOn (q i * q j) v := by
        rw [sand, show (q i)ᴴ = q i from (hq i).isSelfAdjoint, Matrix.mul_assoc,
          ← h, ← Matrix.mul_assoc, show q i * q i = q i from (hq i).isIdempotentElem]
      rw [commC i j h, neg_zero, mul_zero, zero_mul, ← eq, proj (hq j)]
      exact sq_nonneg _
    rw [mul_neg, neg_mul, neg_le_iff_add_nonneg]
    exact angle (hq i) (hq j) (hR i j) (h₁ i j) (h₂ i j) (hc i j) (hbound i j h) v
  have hsq (v : ι → ℂ) : t * energyOn H v ≤ energyOn (H * H) v := by
    rw [total]
    refine (hcert (x v)).trans ?_
    unfold H
    rw [Matrix.sum_mul, form_sum]
    refine sum_le_sum fun i _ => ?_
    rw [Matrix.mul_sum, form_sum]
    refine sum_le_sum fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, form_smul, form_smul]
    have hx (l : Fin M) : x v l * Real.sqrt (w l) = w l * len (q l *ᵥ v) := by
      unfold x
      rw [mul_right_comm, Real.mul_self_sqrt (hw l).le]
    calc
      _ = w i * (w j * (len (q i *ᵥ v) * ((if i = j then 1 else 0) - c i j) *
          len (q j *ᵥ v))) := by
        rw [hx i, mul_assoc _ (Real.sqrt (w j)), mul_comm (Real.sqrt (w j)), hx j]
        ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pair v i j) (hw j).le) (hw i).le
  exact ⟨hsq, fun _ => nonzero_eigenvalue h0 hsq⟩

end QPCP.Proof
