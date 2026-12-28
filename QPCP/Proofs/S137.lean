import QPCP.Statements

namespace QPCP.Proof

open Matrix

theorem S137 : QPCP.Statement.S137 := by
  intro N W W' p p' κ F F' hW hW' hp hp'
  dsimp only
  have hpp : 0 < p + p' := by linarith
  set s : ℝ := Real.sqrt (p * p' / (p + p')) with hs
  have hs2 : s ^ 2 = p * p' / (p + p') := Real.sq_sqrt (by positivity)
  have hR : 1 + p' / p = (p + p') / p := by field_simp
  have ha : Real.sqrt (p' / p / (1 + p' / p)) * Real.sqrt p = s := by
    rw [← Real.sqrt_mul (by positivity), hs, hR]
    congr 1
    field_simp
  have hb : 1 / Real.sqrt (1 + p' / p) * Real.sqrt p' = s := by
    rw [one_div_mul_eq_div, ← Real.sqrt_div' _ (by positivity), hs, hR]
    congr 1
    field_simp
  have hWW' : W'ᴴ * W' = 1 := (Matrix.mem_unitaryGroup_iff').1 hW'
  have hU : (W' * Wᴴ)ᴴ * W' = W := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hWW',
      Matrix.mul_one]
  have hrow : (κ : ℂ) • (((Real.sqrt (p' / p / (1 + p' / p)) : ℝ) : ℂ) •
        (((Real.sqrt p : ℝ) : ℂ) • (W *ᵥ F)) -
      ((1 / Real.sqrt (1 + p' / p) : ℝ) : ℂ) • ((W' * Wᴴ)ᴴ *ᵥ (((Real.sqrt p' : ℝ) : ℂ) •
        (W' *ᵥ F')))) = ((κ * s : ℝ) : ℂ) • (W *ᵥ (F - F')) := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hU, smul_smul, smul_smul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ha, hb, ← smul_sub, ← Matrix.mulVec_sub, smul_smul,
      ← Complex.ofReal_mul]
  rw [hrow]
  have hWW : Wᴴ * W = 1 := (Matrix.mem_unitaryGroup_iff').1 hW
  rw [star_smul, dotProduct_smul, smul_dotProduct, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, hWW, Matrix.vecMul_one]
  simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul, Complex.re_ofReal_mul]
  rw [← mul_assoc, show κ * s * (κ * s) = κ ^ 2 * s ^ 2 by ring, hs2]

end QPCP.Proof
