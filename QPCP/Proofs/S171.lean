import QPCP.Statements

namespace QPCP.Proof

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

-- Continuation 51, B12. Write Young's inequality as a single positive
-- congruence. This does not require S to commute with either block.
namespace S171Aux

private theorem norm_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℂ} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ x : ι → ℂ, (star (S *ᵥ x) ⬝ᵥ (S *ᵥ x)).re ≤ s ^ 2 * (star x ⬝ᵥ x).re) :
    ‖S‖ ≤ s := by
  have sq (x : ι → ℂ) :
      ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ ^ 2 = (star x ⬝ᵥ x).re := by
    rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    rfl
  rw [l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff hs]
  intro x
  change ‖(WithLp.toLp 2 (S *ᵥ x.ofLp) : EuclideanSpace ℂ ι)‖ ≤
    s * ‖(WithLp.toLp 2 x.ofLp : EuclideanSpace ℂ ι)‖
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hs (norm_nonneg _)), mul_pow, sq, sq]
  exact h _

private theorem compress {ι : Type} [Fintype ι] [DecidableEq ι]
    {Q A : Matrix ι ι ℂ} (hq : IsStarProjection Q) {a : ℝ}
    (ha : A ≤ a • (1 : Matrix ι ι ℂ)) : Q * A * Q ≤ a • Q := by
  have b := (Matrix.le_iff.mp ha).conjTranspose_mul_mul_same Q
  rw [show Qᴴ = Q from hq.isSelfAdjoint, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul, show Q * Q = Q from hq.isIdempotentElem] at b
  exact Matrix.le_iff.mpr b

private theorem young {ι : Type} [Fintype ι] [DecidableEq ι]
    {S Q : Matrix ι ι ℂ} (hs : S.PosSemidef) (hq : Qᴴ = Q) {θ : ℝ} (ht : 0 < θ) :
    (1 - Q) * S * (1 - Q) ≤ (1 + θ) • S + (1 + 1 / θ) • (Q * S * Q) := by
  -- The difference is θ Bᴴ S B for B = I + Q/θ.
  let B := 1 + θ⁻¹ • Q
  have he : (1 + θ) • S + (1 + 1 / θ) • (Q * S * Q) - (1 - Q) * S * (1 - Q) =
      θ • (Bᴴ * S * B) := by
    simp only [B, conjTranspose_add, conjTranspose_one, conjTranspose_smul, star_trivial, hq,
      Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, one_div, add_smul, one_smul, smul_add,
      smul_smul, mul_inv_cancel₀ ht.ne', mul_inv_cancel_left₀ ht.ne']
    abel
  rw [Matrix.le_iff, he]
  exact (hs.conjTranspose_mul_mul_same B).smul ht.le

end S171Aux

open S171Aux

theorem S171 : QPCP.Statement.S171 := by
  intro ι _ _ P S X s θ hp hs _ hx commute agree hsn hnorm ht
  let Q := 1 - P
  have hq : IsStarProjection Q := hp.one_sub
  -- Commutation splits X into valid and invalid blocks.
  have split : X = P * S * P + Q * X * Q := by
    have h : Q * X * Q = X * Q := by
      rw [show Q * X = X * Q by
        simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, commute],
        Matrix.mul_assoc, show Q * Q = Q from hq.isIdempotentElem]
    rw [h, agree, ← Matrix.mul_add, show P + Q = 1 from add_sub_cancel _ _, Matrix.mul_one]
  have le : S ≤ s • (1 : Matrix ι ι ℂ) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (CStarAlgebra.norm_le_iff_le_algebraMap S hsn hs.nonneg).mp (norm_bound hsn hnorm)
  have qx : Q * X * Q ≤ Q := by
    simpa only [one_smul] using compress hq (a := 1) (A := X)
      (by rw [one_smul]; exact Matrix.le_iff.mpr hx)
  have b := young hs (show Qᴴ = Q from hq.isSelfAdjoint) ht
  rw [show 1 - Q = P from sub_sub_cancel _ _] at b
  rw [← Matrix.le_iff, Complex.coe_smul, Complex.coe_smul]
  calc
    X = P * S * P + Q * X * Q := split
    _ ≤ ((1 + θ) • S + (1 + 1 / θ) • (s • Q)) + Q :=
      add_le_add (b.trans (add_le_add_right
        (smul_le_smul_of_nonneg_left (compress hq le) (by positivity)) _)) qx
    _ = _ := by
      rw [smul_smul, add_assoc, add_comm _ Q, add_smul (1 : ℝ) ((1 + 1 / θ) * s), one_smul]

end QPCP.Proof
