import QPCP.Statements

namespace QPCP.Proof

open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

-- Continuation 22, Proposition 4.4. It suffices to examine the
-- pairwise overlaps of the readouts and one square of their sum.
namespace S218Aux

-- Compression supported on P already forces the range of Vᴴ R into P.
private theorem supported {D d : ℕ} (V : Matrix (Fin D) (Fin d) ℂ)
    {R : Matrix (Fin D) (Fin D) ℂ} (hr : R.PosSemidef)
    {P : Matrix (Fin d) (Fin d) ℂ} (hp : IsStarProjection P)
    {c : ℂ} (h : Vᴴ * R * V = c • P) :
    P * (Vᴴ * R) = Vᴴ * R := by
  have zero : (1 - P) * (Vᴴ * R * V) = 0 := by
    rw [h, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul,
      show P * P = P from hp.isIdempotentElem, sub_self, smul_zero]
  obtain ⟨B, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hr.nonneg
  change R = Bᴴ * B at hb
  have hz : (1 - P) * Vᴴ * Bᴴ = 0 := by
    apply self_mul_conjTranspose_eq_zero.mp
    calc
      _ = (1 - P) * (Vᴴ * R * V) * (1 - P)ᴴ := by
        rw [hb]
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 0 := by rw [zero, Matrix.zero_mul]
  have eq : (1 - P) * (Vᴴ * R) = 0 := by
    rw [hb, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hz, Matrix.zero_mul]
  rw [Matrix.sub_mul, Matrix.one_mul] at eq
  exact (sub_eq_zero.mp eq).symm

-- A nonzero matrix fixed on the left by two projections witnesses
-- a common vector. If the first has rank one its entire range is fixed.
private theorem fixed {d : ℕ} {P Q X : Matrix (Fin d) (Fin d) ℂ}
    (rank : ∃ u w, P = vecMulVec u w) (px : P * X = X) (qx : Q * X = X)
    (hx : X ≠ 0) : Q * P = P := by
  obtain ⟨u, w, hw⟩ := rank
  have zero : (1 - Q) * X = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, qx, sub_self]
  rw [← px, hw, vecMulVec_mul, mul_vecMulVec, vecMulVec_eq_zero] at zero
  have h : (1 - Q) * P = 0 := by
    rcases zero with hu | hw'
    · rw [hw, mul_vecMulVec, hu, zero_vecMulVec]
    · exact (hx (by rw [← px, hw, vecMulVec_mul, hw', vecMulVec_zero])).elim
  rw [Matrix.sub_mul, Matrix.one_mul] at h
  exact (sub_eq_zero.mp h).symm

private theorem variance {D : ℕ} {R : Matrix (Fin D) (Fin D) ℂ}
    (h : R.PosSemidef) (h' : (1 - R).PosSemidef) : (R - R * R).PosSemidef := by
  have c : Commute R (1 - R) := (Commute.one_right R).sub_right (Commute.refl R)
  simpa only [Matrix.mul_sub, Matrix.mul_one] using
    (c.mul_nonneg h.nonneg h'.nonneg).posSemidef

end S218Aux

open S218Aux

theorem S218 : QPCP.Statement.S218 := by
  intro D d m V R P ρ hv hr hc comm hp _ rank distinct comp
  have left (i j : Fin m) : P i * (Vᴴ * (R i * R j) * V) = Vᴴ * (R i * R j) * V := by
    rw [← Matrix.mul_assoc Vᴴ, ← Matrix.mul_assoc (P i), ← Matrix.mul_assoc (P i),
      supported V (hr i) (hp i) (comp i)]
  -- Commutativity puts the same overlap in two distinct rank-one ranges.
  have cross (i j : Fin m) (ij : i ≠ j) : Vᴴ * (R i * R j) * V = 0 := by
    by_contra hx
    have right := left j i
    rw [comm j i] at right
    have a := congrArg Matrix.conjTranspose (fixed (rank i) (left i j) right hx)
    rw [conjTranspose_mul, show (P i)ᴴ = P i from (hp i).isSelfAdjoint,
      show (P j)ᴴ = P j from (hp j).isSelfAdjoint] at a
    exact distinct i j ij (a.symm.trans (fixed (rank j) right (left i j) hx))
  let T := ∑ i, R i
  have diag : Vᴴ * (T * T) * V = Vᴴ * (∑ i, R i * R i) * V := by
    unfold T
    rw [Matrix.sum_mul]
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    exact sum_eq_single_of_mem i (mem_univ _) fun j _ h => cross i j h.symm
  have self : Tᴴ = T := by
    simp only [T, conjTranspose_sum, fun i => (hr i).isHermitian.eq]
  -- The compressed square of 1 - T plus the individual variances is
  -- exactly the compression of 1 - T, since all mixed terms vanish.
  have ps := (posSemidef_conjTranspose_mul_self (1 - T)).conjTranspose_mul_mul_same V
  rw [conjTranspose_sub, conjTranspose_one, self] at ps
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hv, diag] at ps
  have pv : (T - ∑ i, R i * R i).PosSemidef := by
    unfold T
    rw [← sum_sub_distrib]
    exact posSemidef_sum _ fun i _ => variance (hr i) (hc i)
  have q := pv.conjTranspose_mul_mul_same V
  rw [Matrix.mul_sub, Matrix.sub_mul] at q
  have result := ps.add q
  rw [sub_add_cancel] at result
  simpa only [T, Matrix.mul_sum, Matrix.sum_mul, comp] using result

end QPCP.Proof
