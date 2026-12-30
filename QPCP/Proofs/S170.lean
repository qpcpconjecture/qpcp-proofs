import QPCP.Statements

namespace QPCP.Proof

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

-- Continuation 51, A15. Center an effect by taking the difference
-- of its two outcomes, so the identity cancels under the isometry.
namespace S170Aux

private theorem len_sq {n : ℕ} (x : Fin n → ℂ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin n))‖ ^ 2 = (star x ⬝ᵥ x).re := by
  rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rfl

-- Move between the statement's quadratic bounds and the rectangular operator norm.
private theorem bound {n N : ℕ} (A : Matrix (Fin N) (Fin n) ℂ) {d : ℝ} (hd : 0 ≤ d) :
    ‖A‖ ≤ d ↔ ∀ v : Fin n → ℂ,
      (star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)).re ≤ d ^ 2 * (star v ⬝ᵥ v).re := by
  have point (v : Fin n → ℂ) :
      ‖(WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℂ (Fin N))‖ ≤
        d * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))‖ ↔
      (star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)).re ≤ d ^ 2 * (star v ⬝ᵥ v).re := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg _)), mul_pow,
      len_sq, len_sq]
  rw [l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff hd]
  exact ⟨fun h v => (point v).mp (h (WithLp.toLp 2 v)), fun h v => (point v.ofLp).mpr (h _)⟩

private theorem gram_bound {n N : ℕ} {V D : Matrix (Fin N) (Fin n) ℂ}
    (hv : Vᴴ * V = 1) (hd : ‖D‖ ≤ 1) :
    (V - D)ᴴ * (V - D) ≤ -((Vᴴ * D - 1) + (Vᴴ * D - 1)ᴴ) := by
  have le : Dᴴ * D ≤ 1 := by
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _
      (posSemidef_conjTranspose_mul_self D).nonneg).mp
    rw [l2_opNorm_conjTranspose_mul_self]
    exact (mul_le_of_le_one_right (norm_nonneg _) hd).trans hd
  have diff : -((Vᴴ * D - 1) + (Vᴴ * D - 1)ᴴ) - (V - D)ᴴ * (V - D) = 1 - Dᴴ * D := by
    simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, hv]
    abel
  rw [← sub_nonneg, diff, sub_nonneg]
  exact le

private theorem distance {n N : ℕ} {V D : Matrix (Fin N) (Fin n) ℂ} {ε : ℝ}
    (hv : Vᴴ * V = 1) (hd : ‖D‖ ≤ 1) (hj : ‖Vᴴ * D - 1‖ ≤ ε) :
    ‖V - D‖ ^ 2 ≤ 2 * ε := by
  rw [sq, ← l2_opNorm_conjTranspose_mul_self]
  refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (gram_bound hv hd) (posSemidef_conjTranspose_mul_self (V - D)).nonneg).trans ?_
  rw [norm_neg, two_mul]
  refine (norm_add_le _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  exact add_le_add hj hj

private theorem expand {n N : ℕ} {D : Matrix (Fin N) (Fin n) ℂ}
    (V : Matrix (Fin N) (Fin n) ℂ) {M : Matrix (Fin n) (Fin n) ℂ}
    {Mt : Matrix (Fin N) (Fin N) ℂ} (hm : M.IsHermitian) (ht : Mt.IsHermitian)
    (he : Mt * D = D * M) :
    Vᴴ * Mt * V - M = (V - D)ᴴ * Mt * (V - D) + (Vᴴ * D - 1) * M +
      M * ((Vᴴ * D)ᴴ - 1) - (Dᴴ * D - 1) * M := by
  have adj := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul, conjTranspose_mul, hm.eq, ht.eq] at adj
  have commute : Dᴴ * (Mt * V) = M * (Dᴴ * V) := by
    rw [← Matrix.mul_assoc, adj, Matrix.mul_assoc]
  simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, he, commute]
  abel

private theorem center {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (h : M.PosSemidef) (h' : (1 - M).PosSemidef) : ‖M - (1 - M)‖ ≤ 1 := by
  refine (CStarAlgebra.norm_sub_le_max_of_nonneg h.nonneg h'.nonneg).trans (max_le ?_ ?_)
  · exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ h.nonneg).mpr (Matrix.le_iff.mpr h')
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ h'.nonneg).mpr (sub_le_self _ h.nonneg)

-- For contractions the four terms cost 2ε, ε, ε, ε respectively.
private theorem error_bound {n N : ℕ} {V D : Matrix (Fin N) (Fin n) ℂ}
    {M : Matrix (Fin n) (Fin n) ℂ} {Mt : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ}
    (hm : M.IsHermitian) (ht : Mt.IsHermitian) (he : Mt * D = D * M)
    (hm' : ‖M‖ ≤ 1) (ht' : ‖Mt‖ ≤ 1)
    (hd : ‖V - D‖ ^ 2 ≤ 2 * ε) (hj : ‖Vᴴ * D - 1‖ ≤ ε) (hk : ‖Dᴴ * D - 1‖ ≤ ε) :
    ‖Vᴴ * Mt * V - M‖ ≤ 5 * ε := by
  have left (B : Matrix (Fin n) (Fin n) ℂ) (hb : ‖B‖ ≤ ε) : ‖B * M‖ ≤ ε :=
    (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hm').trans hb)
  have right : ‖M * ((Vᴴ * D)ᴴ - 1)‖ ≤ ε := by
    rw [← l2_opNorm_conjTranspose, conjTranspose_mul, hm.eq, conjTranspose_sub,
      conjTranspose_conjTranspose, conjTranspose_one]
    exact left _ hj
  have quad : ‖(V - D)ᴴ * Mt * (V - D)‖ ≤ 2 * ε := by
    refine (l2_opNorm_mul _ _).trans (le_trans ?_ hd)
    rw [sq]
    refine mul_le_mul_of_nonneg_right ((l2_opNorm_mul _ _).trans ?_) (norm_nonneg _)
    rw [l2_opNorm_conjTranspose]
    exact mul_le_of_le_one_right (norm_nonneg _) ht'
  rw [expand V hm ht he]
  have total : 2 * ε + ε + ε + ε = 5 * ε := by ring
  refine le_trans ?_ total.le
  refine (norm_sub_le _ _).trans (add_le_add ?_ (left _ hk))
  refine (norm_add_le _ _).trans (add_le_add ?_ right)
  exact (norm_add_le _ _).trans (add_le_add quad (left _ hj))

end S170Aux

open S170Aux

theorem S170 : QPCP.Statement.S170 := by
  intro n N V D M Mt ε hv hd hm ht he hε J hj hk
  have d : ‖D‖ ≤ 1 := (bound D zero_le_one).mpr (by simpa only [one_pow, one_mul] using hd)
  have j := (bound _ hε).mpr hj
  have k := (bound _ hε).mpr hk
  have dist := distance hv d j
  refine ⟨?_, expand V hm ht he, ?_⟩
  · intro x
    refine ((bound (V - D) (norm_nonneg _)).mp le_rfl x).trans ?_
    rw [← len_sq]
    exact mul_le_mul_of_nonneg_right dist (sq_nonneg _)
  intro m m' t t'
  apply (bound _ (by positivity : 0 ≤ 5 * ε / 2)).mp
  -- Apply the same expansion to the centered pair. Its compression error
  -- is twice the original error because Vᴴ V = 1.
  have centered : (Mt - (1 - Mt)) * D = D * (M - (1 - M)) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, he]
  have b := error_bound (hm.sub (Matrix.isHermitian_one.sub hm))
    (ht.sub (Matrix.isHermitian_one.sub ht)) centered (center m m') (center t t') dist j k
  have cancel : Vᴴ * (Mt - (1 - Mt)) * V - (M - (1 - M)) =
      (2 : ℝ) • (Vᴴ * Mt * V - M) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hv, two_smul]
    abel
  rw [cancel, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at b
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
  exact b

end QPCP.Proof
