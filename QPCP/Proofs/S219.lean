import QPCP.Statements

namespace QPCP.Proof

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

private theorem s219_sq {n : ℕ} (x : Fin n → ℂ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin n))‖ ^ 2 = (star x ⬝ᵥ x).re := by
  rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rfl

-- Translate the statement's quadratic form convention once in each direction.
private theorem s219_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {d : ℝ} (hd : 0 ≤ d) :
    ‖A‖ ≤ d ↔ ∀ v : Fin n → ℂ,
      (star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)).re ≤ d ^ 2 * (star v ⬝ᵥ v).re := by
  have point (v : Fin n → ℂ) :
      ‖(WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℂ (Fin n))‖ ≤
        d * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))‖ ↔
      (star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)).re ≤ d ^ 2 * (star v ⬝ᵥ v).re := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg _)), mul_pow,
      s219_sq, s219_sq]
  rw [l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff hd]
  exact ⟨fun h v => (point v).mp (h (WithLp.toLp 2 v)), fun h v => (point v.ofLp).mpr (h _)⟩

private theorem s219_proj {k : ℕ} {P : Matrix (Fin k) (Fin k) ℂ}
    (hp : IsStarProjection P) : ‖P‖ ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg P hp.nonneg).mpr (sub_nonneg.mp hp.one_sub.nonneg)

private theorem s219_iso {n k : ℕ} {V : Matrix (Fin n) (Fin k) ℂ}
    (hV : Vᴴ * V = 1) {P : Matrix (Fin k) (Fin k) ℂ} (hp : IsStarProjection P) :
    ‖V * P‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow, sq, ← l2_opNorm_conjTranspose_mul_self, conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, one_mul, show Pᴴ = P from hp.isSelfAdjoint,
    show P * P = P from hp.isIdempotentElem]
  exact s219_proj hp

-- R² ≤ R turns the bound on the compression into a bound on R V P.
private theorem s219_leak {n k : ℕ} (V : Matrix (Fin n) (Fin k) ℂ)
    {P : Matrix (Fin k) (Fin k) ℂ} (hp : IsStarProjection P)
    {R : Matrix (Fin n) (Fin n) ℂ} (hr : R.PosSemidef) (hr' : (1 - R).PosSemidef)
    {d : ℝ} (h : ((d : ℂ) • P - P * Vᴴ * R * V * P).PosSemidef) :
    ‖R * (V * P)‖ ≤ Real.sqrt d := by
  have hsq : R * R ≤ R := CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one hr.nonneg
    ((CStarAlgebra.norm_le_one_iff_of_nonneg _ hr.nonneg).mpr (Matrix.le_iff.mpr hr'))
  let A := R * (V * P)
  have hle : Aᴴ * A ≤ (d : ℂ) • P := by
    refine le_trans ?_ (Matrix.le_iff.mpr h)
    rw [Matrix.le_iff]
    simpa only [A, conjTranspose_mul, show Pᴴ = P from hp.isSelfAdjoint, hr.isHermitian.eq,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using
      (Matrix.le_iff.mp hsq).conjTranspose_mul_mul_same (V * P)
  -- The hypotheses allow a negative constant on a zero projection.
  have hd : d ≤ (Real.sqrt d) ^ 2 := by
    rw [Real.sq_sqrt']
    exact le_max_left _ _
  have hscale : (d : ℂ) • P ≤ (((Real.sqrt d) ^ 2 : ℝ) : ℂ) • P := by
    rw [Matrix.le_iff, ← sub_smul]
    exact (Matrix.nonneg_iff_posSemidef.mp hp.nonneg).smul
      (sub_nonneg.mpr (Complex.real_le_real.mpr hd))
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg d)).mp
  rw [sq, ← l2_opNorm_conjTranspose_mul_self]
  refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg (hle.trans hscale)
    (posSemidef_conjTranspose_mul_self A).nonneg).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) (s219_proj hp)

-- T and its adjoint have orthogonal supports. The commutator has exactly
-- the norm of this one off-diagonal block.
private theorem s219_off {k : ℕ} {P M : Matrix (Fin k) (Fin k) ℂ}
    (hp : IsStarProjection P) (hm : M.IsHermitian) :
    ‖P * M - M * P‖ = ‖P * M * (1 - P)‖ := by
  let T := P * M * (1 - P)
  have zero : T * T = 0 := by
    have hz : T * P = 0 := by
      unfold T
      rw [Matrix.mul_assoc, hp.one_sub_mul_self, mul_zero]
    change T * (P * M * (1 - P)) = 0
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc T, hz, zero_mul, zero_mul]
  have ho : IsStarOrtho T (star T) := by
    constructor <;> rw [star_star, zero]
  have heq : P * M - M * P = T - star T := by
    change P * M - M * P = T - Tᴴ
    unfold T
    rw [conjTranspose_mul, conjTranspose_mul, show Pᴴ = P from hp.isSelfAdjoint,
      show (1 - P)ᴴ = 1 - P from hp.one_sub.isSelfAdjoint, hm.eq,
      Matrix.mul_sub, Matrix.sub_mul, mul_one, one_mul, ← Matrix.mul_assoc]
    abel
  rw [heq, ho.norm_sub, norm_star, max_self]

theorem S219 : QPCP.Statement.S219 := by
  intro n k V h R O a b hV hh hR hR' ha hb hO hc hcomm C
  have normO : ‖O‖ ≤ 1 := (s219_bound O zero_le_one).mpr (by simpa using hc)
  let A := V * h
  let B := V * (1 - h)
  -- Move R across O so each summand has one controlled factor.
  have eq : h * (Vᴴ * O * V) * (1 - h) =
      Aᴴ * O * (R * B) + ((1 - R) * A)ᴴ * (O * B) := by
    have splitO : O * R + (1 - R) * O = O := by
      rw [hcomm, Matrix.sub_mul, one_mul, add_sub_cancel]
    calc
      _ = Aᴴ * O * B := by
        simp only [A, B, conjTranspose_mul, show hᴴ = h from hh.isSelfAdjoint, Matrix.mul_assoc]
      _ = Aᴴ * (O * R + (1 - R) * O) * B := by rw [splitO]
      _ = _ := by
        simp only [conjTranspose_mul, hR'.isHermitian.eq, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_assoc]
  have nA : ‖Aᴴ * O‖ ≤ 1 := by
    apply (l2_opNorm_mul _ _).trans
    rw [l2_opNorm_conjTranspose]
    exact (mul_le_of_le_one_left (norm_nonneg _) (s219_iso hV hh)).trans normO
  have nB : ‖O * B‖ ≤ 1 :=
    (l2_opNorm_mul _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) normO).trans (s219_iso hV hh.one_sub))
  apply (s219_bound C (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))).mp
  unfold C
  rw [s219_off hh (isHermitian_conjTranspose_mul_mul V hO), eq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) nA).trans
      (s219_leak V hh.one_sub hR hR' ha))
  · refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) nB).trans ?_)
    rw [l2_opNorm_conjTranspose]
    exact s219_leak V hh hR' (by rw [sub_sub_cancel]; exact hR) hb

end QPCP.Proof
