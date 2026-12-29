import QPCP.Statements

namespace QPCP.Proof

open Matrix
open scoped ComplexOrder MatrixOrder

-- Consolidated report, R 21. Complete the square at (I + A)⁻¹,
-- then use the same quadratic estimate with two different splittings.
namespace S160Aux

private noncomputable def cost {ι : Type} [Fintype ι] [DecidableEq ι]
    (A X : Matrix ι ι ℂ) := Xᴴ * A * X + (1 - X)ᴴ * (1 - X)

private theorem right_inv {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (ha : A.PosSemidef) :
    (1 + A) * (1 + A)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (PosDef.one.add_posSemidef ha).isUnit)

private theorem value {ι : Type} [Fintype ι] [DecidableEq ι]
    {A R : Matrix ι ι ℂ} (hr : (1 + A) * R = 1) : cost A R = 1 - R := by
  rw [Matrix.add_mul, Matrix.one_mul] at hr
  rw [cost, Matrix.mul_assoc, eq_sub_of_add_eq' hr, ← Matrix.add_mul, ← conjTranspose_add,
    add_sub_cancel, conjTranspose_one, Matrix.one_mul]

-- The excess over the minimum is (X - R)ᴴ (I + A) (X - R).
private theorem minimum {ι : Type} [Fintype ι] [DecidableEq ι]
    {A R : Matrix ι ι ℂ} (ha : A.PosSemidef) (hr : (1 + A) * R = 1) (X : Matrix ι ι ℂ) :
    1 - R ≤ cost A X := by
  have hl := congrArg Matrix.conjTranspose hr
  rw [conjTranspose_mul, conjTranspose_add, conjTranspose_one, ha.isHermitian.eq] at hl
  have eq : cost A X - (1 - R) = (X - R)ᴴ * (1 + A) * (X - R) := by
    rw [conjTranspose_sub, Matrix.sub_mul, hl, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_assoc Xᴴ (1 + A) R, hr]
    simp only [cost, conjTranspose_sub, conjTranspose_one, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  rw [Matrix.le_iff, eq]
  exact (PosSemidef.one.add ha).conjTranspose_mul_mul_same _

private theorem add_cost {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B X : Matrix ι ι ℂ) : cost (A + B) X = cost A X + Xᴴ * B * X := by
  simp only [cost, Matrix.mul_add, Matrix.add_mul]
  exact add_right_comm _ _ _

private theorem split_bound {ι : Type} [Fintype ι]
    {B : Matrix ι ι ℂ} (hb : B.PosSemidef) (X Y : Matrix ι ι ℂ) :
    (X + Y)ᴴ * B * (X + Y) ≤ (2 : ℂ) • (Xᴴ * B * X + Yᴴ * B * Y) := by
  rw [Matrix.le_iff]
  have eq : (2 : ℂ) • (Xᴴ * B * X + Yᴴ * B * Y) - (X + Y)ᴴ * B * (X + Y) =
      (X - Y)ᴴ * B * (X - Y) := by
    simp only [two_smul, conjTranspose_add, conjTranspose_sub, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [eq]
  exact hb.conjTranspose_mul_mul_same _

private theorem sandwich {ι : Type} [Fintype ι]
    {A B : Matrix ι ι ℂ} (h : A ≤ B) (X : Matrix ι ι ℂ) : Xᴴ * A * X ≤ Xᴴ * B * X := by
  have p := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same X
  rwa [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.le_iff] at p

-- Evaluate the split at I = R + (I - R).
private theorem twice {ι : Type} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hb : B.PosSemidef) (hle : B ≤ 1)
    (A R : Matrix ι ι ℂ) (ha : B ≤ A) : B ≤ (2 : ℂ) • cost A R := by
  have h := split_bound hb R (1 - R)
  rw [add_sub_cancel, conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at h
  have d := sandwich hle (1 - R)
  rw [Matrix.mul_one] at d
  refine h.trans ?_
  rw [two_smul, two_smul]
  have le := add_le_add (sandwich ha R) d
  exact add_le_add le le

-- Evaluate it at R = I - (I - R).
private theorem weighted {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) (hle : B ≤ 1)
    (R : Matrix ι ι ℂ) : Rᴴ * B * R ≤ (2 : ℂ) • (B + cost A R) := by
  have h := split_bound hb 1 (-(1 - R))
  rw [← sub_eq_add_neg, sub_sub_cancel, conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
    conjTranspose_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg] at h
  have d := sandwich hle (1 - R)
  rw [Matrix.mul_one] at d
  have le : (1 - R)ᴴ * B * (1 - R) ≤ cost A R :=
    d.trans (le_add_of_nonneg_left (ha.conjTranspose_mul_mul_same R).nonneg)
  refine h.trans ?_
  rw [two_smul, two_smul]
  have le' := add_le_add_right le B
  exact add_le_add le' le'

end S160Aux

open S160Aux

theorem S160 : QPCP.Statement.S160 := by
  intro ι _ _ A B ha hb hi F R
  let S := (1 + (A + B))⁻¹
  have hr : (1 + A) * R = 1 := right_inv ha
  have hs : (1 + (A + B)) * S = 1 := right_inv (ha.add hb)
  have hle : B ≤ 1 := Matrix.le_iff.mpr hi
  have h : F (A + B) ≤ F A + Rᴴ * B * R := by
    have v := minimum (ha.add hb) hs R
    rw [add_cost, value hr] at v
    exact v
  refine ⟨Matrix.le_iff.mp ?_, Matrix.le_iff.mp ?_, Matrix.le_iff.mp ?_, Matrix.le_iff.mp ?_⟩
  · have adj : Rᴴ = R := (Matrix.isHermitian_one.add ha.isHermitian).inv.eq
    rw [adj] at h
    exact sub_le_iff_le_add'.mpr h
  · have w := weighted ha hb hle R
    rw [value hr] at w
    refine h.trans ((add_le_add_right w (F A)).trans_eq ?_)
    change F A + (2 : ℂ) • (B + F A) = _
    rw [show (3 : ℂ) = 2 + 1 by norm_num, add_smul, one_smul, two_smul, two_smul, two_smul]
    ac_rfl
  · have h' := minimum ha hr S
    refine h'.trans ((le_add_of_nonneg_right (hb.conjTranspose_mul_mul_same S).nonneg).trans_eq ?_)
    rw [← add_cost, value hs]
  have h' := twice hb hle (A + B) S (le_add_of_nonneg_left ha.nonneg)
  rw [value hs] at h'
  exact h'

end QPCP.Proof
