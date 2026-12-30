import QPCP.Statements

namespace QPCP.Proof

open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

-- Volume VIII, Lemma 33.2. Test the two comparisons against the
-- maximally entangled projector and its orthogonal complement.
namespace S209Aux

private theorem trace_pair_nonneg {I : Type} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  obtain ⟨U, h⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  rw [h, star_eq_conjTranspose, ← trace_mul_cycle]
  exact (Complex.le_def.mp (hb.mul_mul_conjTranspose_same U).trace_nonneg).1

private theorem density {d : ℕ} {R : Matrix (Fin d) (Fin d) ℂ}
    (hp : R.PosSemidef) (ht : R.trace = 1) : (1 - R).PosSemidef := by
  have h : ∑ i, hp.1.eigenvalues i = 1 := by
    rw [hp.1.trace_eq_sum_eigenvalues] at ht
    simpa [Complex.re_sum] using congrArg Complex.re ht
  apply nonneg_iff_posSemidef.mp
  apply sub_nonneg.mpr
  apply CFC.le_one (R := ℝ) _ hp.1.isSelfAdjoint
  rw [hp.1.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact (single_le_sum (fun j _ => hp.eigenvalues_nonneg j) (mem_univ i)).trans_eq h

private noncomputable def bell (d : ℕ) :=
  let v := (1 : Matrix (Fin d) (Fin d) ℂ).vec
  ((1 / (d : ℝ) : ℝ) : ℂ) • vecMulVec v (star v)

private theorem bell_trace {d : ℕ} (hd : 0 < d) : (bell d).trace = 1 := by
  rw [bell, trace_smul, trace_vecMulVec, dotProduct_comm, star_vec_dotProduct_vec,
    conjTranspose_one, Matrix.one_mul, trace_one, Fintype.card_fin, smul_eq_mul]
  simp [hd.ne']

private theorem bell_proj {d : ℕ} (hd : 0 < d) : IsStarProjection (bell d) := by
  constructor
  · change bell d * bell d = bell d
    unfold bell
    dsimp only
    rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec,
      star_vec_dotProduct_vec, conjTranspose_one, Matrix.one_mul, trace_one,
      Fintype.card_fin, vecMulVec_smul, smul_smul, smul_smul]
    simp [hd.ne']
  · change (bell d)ᴴ = bell d
    simp only [bell, conjTranspose_smul, conjTranspose_vecMulVec, star_star,
      Complex.star_def, Complex.conj_ofReal]

-- Vectorizing the identity gives tr(B Aᵀ)/d without expanding all d² entries.
private theorem overlap {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) (ta : A.trace = 1) (tb : B.trace = 1) :
    (bell d * kronecker A B).trace.re ≤ 1 / d := by
  have ht := trace_pair_nonneg (density hb tb) ha.transpose
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, trace_transpose, ta, Complex.sub_re,
    Complex.one_re] at ht
  rw [trace_mul_comm, bell, Matrix.mul_smul, mul_vecMulVec, trace_smul, trace_vecMulVec,
    dotProduct_comm, kronecker, kronecker_mulVec_vec, star_vec_dotProduct_vec, conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one, smul_eq_mul, Complex.re_ofReal_mul]
  exact mul_le_of_le_one_right (by positivity) (sub_nonneg.mp ht)

private theorem bounds {d x y z r a b : ℝ} (hd : 1 < d) (hx : 0 < x)
    (hy : 0 ≤ y) (ha : 0 < a) (hb : 0 < b) (hz : z ≤ 1 / d)
    (lo : a * (1 - z) ≤ r * ((d ^ 2 - 1) * x)) (hi : r * (x + y) ≤ b * z) :
    (x + y) / ((d + 1) * x) ≤ b / a := by
  have hd0 := zero_lt_one.trans hd
  have dz := (le_div_iff₀ hd0).mp hz
  have left : a ≤ d * (r * ((d + 1) * x)) := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hd)
    calc
      _ ≤ a * (d - z * d) := mul_le_mul_of_nonneg_left (sub_le_sub_left dz _) ha.le
      _ = d * (a * (1 - z)) := by ring
      _ ≤ d * (r * ((d ^ 2 - 1) * x)) := mul_le_mul_of_nonneg_left lo hd0.le
      _ = _ := by ring
  have right : d * (r * (x + y)) ≤ b := by
    calc
      _ ≤ d * (b * z) := mul_le_mul_of_nonneg_left hi hd0.le
      _ = b * (z * d) := by ring
      _ ≤ b := mul_le_of_le_one_right hb.le dz
  rw [div_le_div_iff₀ (by positivity) ha]
  calc
    _ ≤ (x + y) * (d * (r * ((d + 1) * x))) := mul_le_mul_of_nonneg_left left (by positivity)
    _ = (d * (r * (x + y))) * ((d + 1) * x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right right (by positivity)

-- The same positive trace test applies to P and its complement.
private theorem test {I : Type} [Fintype I] {P H : Matrix I I ℂ}
    (hp : IsStarProjection P) (hh : H.PosSemidef) : 0 ≤ (P * H).trace.re := by
  have h := (hh.mul_mul_conjTranspose_same P).trace_nonneg
  rw [show Pᴴ = P from hp.isSelfAdjoint, trace_mul_cycle,
    show P * P = P from hp.isIdempotentElem] at h
  exact (Complex.le_def.mp h).1

-- Keep the normalization scalar symbolic. It cancels between the two bounds.
private theorem compare {d : ℕ} {P R : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hP : IsStarProjection P) (tp : P.trace = 1) (tr : R.trace = 1)
    (hz : (P * R).trace.re ≤ 1 / d) {x y a b : ℝ} (hd : 1 < (d : ℝ))
    (hx : 0 < x) (hy : 0 ≤ y) (ha : 0 < a) (hb : 0 < b) (c : ℂ)
    (lo : (c • ((x : ℂ) • 1 + (y : ℂ) • P) - (a : ℂ) • R).PosSemidef)
    (hi : ((b : ℂ) • R - c • ((x : ℂ) • 1 + (y : ℂ) • P)).PosSemidef) :
    (x + y) / (((d : ℝ) + 1) * x) ≤ b / a := by
  refine bounds hd hx hy ha hb hz (r := c.re) ?_ ?_
  · -- The complement has trace d² - 1 and kills the rank-one term.
    have h := test hP.one_sub lo
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re, Matrix.mul_smul, Matrix.mul_add,
      Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, hP.one_sub_mul_self, smul_zero,
      add_zero, trace_smul, trace_smul, trace_sub, tp, trace_one, Fintype.card_prod,
      Fintype.card_fin, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul, trace_smul,
      trace_sub, tr, smul_eq_mul, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul,
      Complex.sub_re, Complex.one_re] at h
    rw [mul_comm _ x]
    simpa [Complex.mul_re, Complex.mul_im, sq] using sub_nonneg.mp h
  · -- On the distinguished line the two coefficients add.
    have h := test hP hi
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re, Matrix.mul_smul, trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
      Matrix.mul_smul, show P * P = P from hP.isIdempotentElem, trace_smul, trace_add,
      trace_smul, trace_smul, tp, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← Complex.ofReal_add] at h
    simpa [Complex.mul_re] using sub_nonneg.mp h

end S209Aux

open S209Aux

theorem S209 : QPCP.Statement.S209 := by
  intro d t κ a b A B hd ht ht' hk _ ha hb ta tb ha0 hab Φ G ρ h1 h2
  have hdim : 1 < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hpos : 0 < d := by omega
  have e : Φ = bell d := by
    ext x y
    by_cases h : x.1 = x.2 <;> simp [Φ, bell, vec, vecMulVec, Matrix.one_apply, h, eq_comm]
  have htr : (kronecker A B).trace = 1 := by
    rw [kronecker, trace_kronecker, ta, tb, mul_one]
  have hy := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ ht.le ht' (n := 2))) hk.le
  unfold ρ G at h1 h2
  rw [e] at h1 h2
  exact compare (bell_proj hpos) (bell_trace hpos) htr
    (overlap ha.posSemidef hb.posSemidef ta tb) hdim (pow_pos ht 2) hy
    ha0 (ha0.trans_le hab) _ h1 h2

end QPCP.Proof
