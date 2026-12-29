import QPCP.Statements

namespace QPCP.Proof

open Matrix
open scoped ComplexOrder MatrixOrder

-- Consolidated report, V 41. Complete a rectangular square with the
-- exact off-diagonal blocks, leaving two positive diagonal remainders.
namespace S168Aux

private theorem blocks {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℂ}
    (hx : X.PosSemidef) (hy : Y.PosSemidef) : (fromBlocks X 0 0 Y).PosSemidef := by
  have a := hx.conjTranspose_mul_mul_same (fromCols (1 : Matrix (Fin n) (Fin n) ℂ)
    (0 : Matrix (Fin n) (Fin n) ℂ))
  have b := hy.conjTranspose_mul_mul_same (fromCols (0 : Matrix (Fin n) (Fin n) ℂ)
    (1 : Matrix (Fin n) (Fin n) ℂ))
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul_fromCols] at a b
  simpa only [conjTranspose_one, conjTranspose_zero, Matrix.one_mul,
    Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, fromBlocks_add, add_zero, zero_add]
    using a.add b

private theorem square {n : ℕ} {D : Matrix (Fin n) (Fin n) ℂ}
    (hd : D.IsHermitian) (a b : ℝ) :
    (fromBlocks ((↑(a ^ 2) : ℂ) • (D * D)) ((↑(a * b : ℝ) : ℂ) • D)
      ((↑(a * b : ℝ) : ℂ) • D) ((↑(b ^ 2) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (fromCols ((a : ℂ) • D)
    ((b : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)))
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols] at h
  simpa only [conjTranspose_smul, show star (a : ℂ) = a by simp, show star (b : ℂ) = b by simp,
    hd.eq, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, Complex.ofReal_pow, Complex.ofReal_mul, sq, mul_comm (b : ℂ) (a : ℂ)] using h

private theorem scale {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (ha : A.PosSemidef) {x : ℝ} (hx : 0 ≤ x) : ((x : ℂ) • A).PosSemidef :=
  ha.smul (show (0 : ℂ) ≤ (x : ℂ) by exact_mod_cast hx)

end S168Aux

open S168Aux

theorem S168 : QPCP.Statement.S168 := by
  intro n P Q x η hp hq hx he he' S D gap o B
  have hs : S.PosSemidef := hp.nonneg.posSemidef.add hq.nonneg.posSemidef
  have ht : ((2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - S).PosSemidef := by
    convert hp.one_sub_nonneg.posSemidef.add hq.one_sub_nonneg.posSemidef using 1
    rw [two_smul]
    unfold S
    abel
  have hd : D.IsHermitian := hp.nonneg.posSemidef.isHermitian.sub hq.nonneg.posSemidef.isHermitian
  have dd : D * D = (2 : ℂ) • S - S * S := by
    simp only [D, S, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      hp.isIdempotentElem.eq, hq.isIdempotentElem.eq, two_smul]
    abel
  let u := min 1 x / 256
  -- The reciprocal weights 64/127 and 127/64 leave room for
  -- u S on each side while their product preserves the cross term.
  let a := Real.sqrt (64 * x / 127)
  let b := -Real.sqrt (127 * (1 - η) / 64)
  have ht' : 0 ≤ 1 - η := by linarith only [he']
  have aa : a ^ 2 = 64 * x / 127 := Real.sq_sqrt (by positivity)
  have bb : b ^ 2 = 127 * (1 - η) / 64 := by
    unfold b
    rw [neg_sq, Real.sq_sqrt (by positivity)]
  have ab : (↑(a * b : ℝ) : ℂ) = o := by
    unfold a b o
    rw [mul_neg, ← Real.sqrt_mul (by positivity),
      show 64 * x / 127 * (127 * (1 - η) / 64) = x * (1 - η) by ring]
  have rem₁ : ((x : ℂ) • S - (u : ℂ) • S - (↑(a ^ 2) : ℂ) • (D * D)).PosSemidef := by
    -- The remaining coefficient of S is x/127 - u.
    have h : 0 ≤ x / 127 - u := by
      unfold u
      linarith only [hx, min_le_right (1 : ℝ) x]
    convert (scale gap (by positivity : 0 ≤ 64 * x / 127)).add (scale hs h) using 1
    rw [aa, dd]
    push_cast
    module
  have rem₂ : ((2 : ℂ) • 1 - (η : ℂ) • S - (u : ℂ) • S -
      (↑(b ^ 2) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
    -- Write the remainder as a sum of multiples of 2I - S and I.
    have h : 0 ≤ (1 - η) / 64 - 2 * u := by
      unfold u
      linarith only [he', min_le_left (1 : ℝ) x]
    have hu : 0 ≤ u := by unfold u; positivity
    convert (scale ht (add_nonneg he.le hu)).add (scale PosSemidef.one h) using 1
    rw [bb]
    push_cast
    module
  have h := (blocks rem₁ rem₂).add (square hd a b)
  rw [fromBlocks_add, sub_add_cancel, sub_add_cancel, zero_add, ab] at h
  unfold B
  rw [sub_eq_add_neg, fromBlocks_smul, fromBlocks_neg, fromBlocks_add]
  simpa only [smul_zero, neg_zero, add_zero, ← sub_eq_add_neg] using h

end QPCP.Proof
