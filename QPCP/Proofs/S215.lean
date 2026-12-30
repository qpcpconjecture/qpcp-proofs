import QPCP.Statements

namespace QPCP.Proof

open Matrix
open scoped ComplexOrder

-- Continuation 18, Lemma 29.1. The form of H - eI is unchanged on
-- subtracting any multiple of Ω. Use this both for the ground bound and
-- for the unnormalized trial QΩ - Ω.
namespace S215Aux

private noncomputable def mass {n : ℕ} (v : Fin n → ℂ) := (star v ⬝ᵥ v).re

private theorem mass_nn {n : ℕ} (v : Fin n → ℂ) : 0 ≤ mass v :=
  (Complex.le_def.mp (dotProduct_star_self_nonneg v)).1

private theorem shifted {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hh : H.IsHermitian) {Ω : Fin n → ℂ} {e : ℝ} (he : H *ᵥ Ω = (e : ℂ) • Ω)
    (v : Fin n → ℂ) (a : ℂ) :
    energyOn H (v - a • Ω) - e * mass (v - a • Ω) = energyOn H v - e * mass v := by
  let A := H - (e : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
  have form (x : Fin n → ℂ) : energyOn A x = energyOn H x - e * mass x := by
    simp only [A, energyOn, mass, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul]
  have adj : Aᴴ = A := by
    unfold A
    rw [conjTranspose_sub, conjTranspose_smul, hh.eq, conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal]
  have hz : A *ᵥ Ω = 0 := by
    simp only [A, sub_mulVec, smul_mulVec, one_mulVec, he, sub_self]
  have hzero : star Ω ⬝ᵥ (A *ᵥ v) = 0 := by
    have h : star (A *ᵥ Ω) ⬝ᵥ v = 0 := by rw [hz, star_zero, zero_dotProduct]
    rwa [star_mulVec, ← dotProduct_mulVec, adj] at h
  rw [← form, ← form]
  simp only [energyOn, mulVec_sub, mulVec_smul, hz, smul_zero, sub_zero, star_sub, star_smul,
    sub_dotProduct, smul_dotProduct, hzero]

private theorem gap_bound {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    {Ω : Fin n → ℂ} {e δ : ℝ} (hh : H.IsHermitian) (hu : IsStateOn Ω)
    (he : H *ᵥ Ω = (e : ℂ) • Ω) (hd : 0 < δ)
    (gap : ∀ v, star Ω ⬝ᵥ v = 0 → (e + δ) * mass v ≤ energyOn H v)
    (v : Fin n → ℂ) : e * mass v ≤ energyOn H v := by
  let a := star Ω ⬝ᵥ v
  have ho : star Ω ⬝ᵥ (v - a • Ω) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, show star Ω ⬝ᵥ Ω = 1 from hu, smul_eq_mul, mul_one]
    exact sub_self _
  rw [← sub_nonneg, ← shifted hh he v a, sub_nonneg]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd.le) (mass_nn _)).trans (gap _ ho)

private theorem normalized {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {v : Fin n → ℂ} {c : ℝ} (hv : 0 < mass v) (hc : energyOn A v ≤ c * mass v) :
    ∃ x, IsStateOn x ∧ energyOn A x ≤ c := by
  let r := (Real.sqrt (mass v))⁻¹
  have cancel : r * r * mass v = 1 := by
    unfold r
    rw [← sq, inv_pow, Real.sq_sqrt hv.le, inv_mul_cancel₀ hv.ne']
  have real_mass : star v ⬝ᵥ v = (mass v : ℂ) :=
    Complex.ext rfl ((Complex.im_eq_zero_iff_isSelfAdjoint _).mpr (star_dotProduct v v).symm)
  refine ⟨(r : ℂ) • v, ?_, ?_⟩
  · change star ((r : ℂ) • v) ⬝ᵥ ((r : ℂ) • v) = 1
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal, real_mass, ← mul_assoc, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, cancel, Complex.ofReal_one]
  rw [energyOn, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hc (mul_self_nonneg r)).trans_eq ?_
  rw [mul_left_comm, cancel, mul_one]

-- Eliminate the Ω-coordinate inside the given two-dimensional span.
private theorem in_span {n : ℕ} (Ω : Fin n → ℂ) {u w : Fin n → ℂ}
    (hu : IsStateOn u) (hw : IsStateOn w) (huw : star u ⬝ᵥ w = 0) :
    ∃ a b : ℂ, a • u + b • w ≠ 0 ∧ star Ω ⬝ᵥ (a • u + b • w) = 0 := by
  by_cases h : star Ω ⬝ᵥ w = 0
  · have hn : w ≠ 0 := by
      intro hz
      exact zero_ne_one ((show star w ⬝ᵥ w = 0 by rw [hz, dotProduct_zero]).symm.trans hw)
    exact ⟨0, 1, by simpa using hn, by simpa using h⟩
  refine ⟨star Ω ⬝ᵥ w, -(star Ω ⬝ᵥ u), ?_, ?_⟩
  · intro hz
    have b := congrArg (fun x => star u ⬝ᵥ x) hz
    simp only [dotProduct_add, dotProduct_smul, show star u ⬝ᵥ u = 1 from hu,
      huw, mul_zero, add_zero, smul_eq_mul, mul_one, dotProduct_zero] at b
    exact h b
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    neg_mul, mul_comm, add_neg_cancel]

private theorem proj_mass {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ} (hq : IsStarProjection Q)
    (x : Fin n → ℂ) : mass (Q *ᵥ x) = energyOn Q x := by
  rw [mass, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    show Qᴴ = Q from hq.isSelfAdjoint, show Q * Q = Q from hq.isIdempotentElem]
  rfl

private theorem trial {n : ℕ} {H Q K : Matrix (Fin n) (Fin n) ℂ}
    {Ω : Fin n → ℂ} {M e : ℝ} (hh : H.IsHermitian) (hM : ((M : ℂ) • 1 - H).PosSemidef)
    (hu : IsStateOn Ω) (he : H *ᵥ Ω = (e : ℂ) • Ω)
    (hq : IsStarProjection Q) (hε : energyOn Q Ω < 1) (hsup : K = Q * K * Q) :
    let ε := energyOn Q Ω
    ∃ x, IsStateOn x ∧ energyOn (H + K) x ≤ e + (M - e) * ε / (1 - ε) := by
  intro ε
  let v := Q *ᵥ Ω
  let y := v - Ω
  have hv : mass v = ε := proj_mass hq Ω
  have hy : mass y = 1 - ε := by
    have sign : y = -((1 - Q) *ᵥ Ω) := by rw [sub_mulVec, one_mulVec, neg_sub]
    have even (x : Fin n → ℂ) : mass (-x) = mass x := by
      rw [mass, star_neg, neg_dotProduct, dotProduct_neg, neg_neg]; rfl
    rw [sign, even, proj_mass hq.one_sub,
      energyOn, sub_mulVec, one_mulVec, dotProduct_sub, show star Ω ⬝ᵥ Ω = 1 from hu,
      Complex.sub_re, Complex.one_re]
    rfl
  have hz : Q *ᵥ y = 0 := by
    unfold y v
    rw [mulVec_sub, mulVec_mulVec, show Q * Q = Q from hq.isIdempotentElem, sub_self]
  have hk : K *ᵥ y = 0 := by rw [hsup, ← mulVec_mulVec, hz, mulVec_zero]
  have upper : energyOn H v ≤ M * ε := by
    have h : 0 ≤ energyOn ((M : ℂ) • 1 - H) v :=
      (Complex.le_def.mp (hM.dotProduct_mulVec_nonneg v)).1
    rw [← hv]
    simpa only [mass, energyOn, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, sub_nonneg] using h
  have pos : 0 < 1 - ε := sub_pos.mpr hε
  apply normalized (v := y) (hy.symm ▸ pos)
  have diff := shifted hh he v 1
  rw [one_smul, hv] at diff
  have same : energyOn (H + K) y = energyOn H y := by
    simp only [energyOn, add_mulVec, hk, add_zero]
  have cancel : (M - e) * ε / (1 - ε) * mass y = (M - e) * ε := by
    rw [hy, div_mul_cancel₀ _ pos.ne']
  rw [same, add_mul, ← sub_le_iff_le_add', cancel, sub_mul]
  exact diff.trans_le (sub_le_sub_right upper _)

end S215Aux

open S215Aux

theorem S215 : QPCP.Statement.S215 := by
  intro n H Q K Ω M e δ hh hM hΩ he hd gap _ hq ε hε hk hsup η
  have add (x : Fin n → ℂ) : energyOn H x ≤ energyOn (H + K) x := by
    have nn : 0 ≤ energyOn K x := (Complex.le_def.mp (hk.dotProduct_mulVec_nonneg x)).1
    simpa only [energyOn, add_mulVec, dotProduct_add, Complex.add_re] using
      le_add_of_nonneg_right (a := energyOn H x) nn
  refine ⟨fun x => (gap_bound hh.isHermitian hΩ he hd gap x).trans (add x),
    trial hh.isHermitian hM hΩ he hq hε hsup, ?_⟩
  intro u w hu hw huw
  obtain ⟨a, b, hn, ho⟩ := in_span Ω hu hw huw
  exact ⟨a, b, hn, (gap _ ho).trans (add _)⟩

end QPCP.Proof
