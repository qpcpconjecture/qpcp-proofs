import QPCP.Statements

namespace QPCP.Proof

open Matrix
open scoped ComplexOrder

-- Consolidated report, R 06. Both bounds have explicit positive
-- certificates. In particular D itself never needs to be invertible.
namespace S159Aux

private theorem right_inv {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℂ} (h : T.PosDef) : T * T⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit)

-- Test the block matrix on (x,-R x), then pay for the enlargement
-- of the bottom block using a second positive congruence.
private theorem lower {ι : Type} [Fintype ι] [DecidableEq ι]
    {X D Y T R : Matrix ι ι ℂ} (block : (fromBlocks X D D Y).PosSemidef)
    (bound : (D * T - Y).PosSemidef) (inv : T * R = 1) :
    (X - D * R).PosSemidef := by
  have tested := block.conjTranspose_mul_mul_same (fromRows (1 : Matrix ι ι ℂ) (-R))
  rw [Matrix.mul_assoc, fromBlocks_mul_fromRows, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromRows, conjTranspose_one, conjTranspose_neg, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_one, Matrix.mul_neg, Matrix.mul_neg, Matrix.neg_mul] at tested
  have pay := bound.conjTranspose_mul_mul_same R
  rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_assoc D T R, inv, Matrix.mul_one] at pay
  simpa only [← sub_eq_add_neg, sub_add_cancel] using tested.add pay

-- Split I = R + S with D R = S. The error is a sum of congruences
-- of X, D - X and I - X, with no reordering of noncommuting factors.
private theorem upper {ι : Type} [Fintype ι] [DecidableEq ι]
    {X D R : Matrix ι ι ℂ} (hx : X.PosSemidef) (hi : (1 - X).PosSemidef)
    (hd : (D - X).PosSemidef) (inv : (1 + D) * R = 1) :
    ((2 : ℂ) • (1 - R) - X).PosSemidef := by
  let S := 1 - R
  have sum : R + S = 1 := add_sub_cancel _ _
  have dr : D * R = S := by
    rw [Matrix.add_mul, Matrix.one_mul] at inv
    exact eq_sub_of_add_eq' inv
  have pieces : Rᴴ * D * R + Sᴴ * S = S := by
    rw [Matrix.mul_assoc, dr, ← Matrix.add_mul, ← conjTranspose_add, sum,
      conjTranspose_one, Matrix.one_mul]
  have cert : (2 : ℂ) • S - X = (R - S)ᴴ * X * (R - S) +
      (2 : ℂ) • (Rᴴ * (D - X) * R + Sᴴ * (1 - X) * S) := by
    calc
      _ = (2 : ℂ) • (Rᴴ * D * R + Sᴴ * S) - (R + S)ᴴ * X * (R + S) := by
        rw [pieces, sum, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by
        simp only [two_smul, conjTranspose_add, conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
        abel
  change ((2 : ℂ) • S - X).PosSemidef
  rw [cert]
  exact (hx.conjTranspose_mul_mul_same _).add
    (((hd.conjTranspose_mul_mul_same R).add (hi.conjTranspose_mul_mul_same S)).smul zero_le_two)

end S159Aux

open S159Aux

theorem S159 : QPCP.Statement.S159 := by
  intro ι _ _ X D Y u v hd block hu hv bound
  let T := (u : ℂ) • (1 : Matrix ι ι ℂ) + (v : ℂ) • D
  have ht : T.PosDef := by
    unfold T
    rw [Complex.coe_smul, Complex.coe_smul]
    exact (PosDef.one.smul hu).add_posSemidef (hd.smul hv)
  have le : (D * T - Y).PosSemidef := by
    unfold T
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
    exact bound
  refine ⟨lower block le (right_inv ht), ?_⟩
  intro hi hd'
  have hx : X.PosSemidef := block.submatrix Sum.inl
  exact upper hx hi hd' (right_inv (PosDef.one.add_posSemidef hd))

end QPCP.Proof
