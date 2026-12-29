import QPCP.Statements

namespace QPCP.Proof

open Matrix
open scoped ComplexOrder

-- Volume V, Proposition 2.2. Use the normal equation on the given
-- eigenvector. This avoids choosing a basis or dividing by c.
namespace S182Aux

private theorem project {ι : Type} [Fintype ι] {A K : Matrix ι ι ℂ}
    (hk : IsStarProjection K) (hr : LinearMap.range K.mulVecLin = LinearMap.range A.mulVecLin)
    (y : ι → ℂ) (d : ℂ) (h : Aᴴ *ᵥ (A *ᵥ y) = d • (Aᴴ *ᵥ y)) :
    d • (K *ᵥ y) = A *ᵥ y := by
  have fix (v : ι → ℂ) : K *ᵥ (K *ᵥ v) = K *ᵥ v := by
    rw [mulVec_mulVec, hk.isIdempotentElem.eq]
  have in_range : A *ᵥ y ∈ LinearMap.range K.mulVecLin := hr.symm ▸ ⟨y, rfl⟩
  obtain ⟨w, hw⟩ := in_range
  change K *ᵥ w = A *ᵥ y at hw
  have stable : K *ᵥ (A *ᵥ y) = A *ᵥ y := by rw [← hw, fix]
  -- The residual is orthogonal to ran A, which equals ran K.
  let z := d • y - A *ᵥ y
  have ortho : Aᴴ *ᵥ z = 0 := by
    rw [mulVec_sub, mulVec_smul, h, sub_self]
  have ker : K *ᵥ z = 0 := by
    have im : K *ᵥ z ∈ LinearMap.range A.mulVecLin := hr ▸ ⟨z, rfl⟩
    obtain ⟨u, hu⟩ := im
    change A *ᵥ u = K *ᵥ z at hu
    apply dotProduct_star_self_eq_zero.mp
    calc
      _ = star (K *ᵥ z) ⬝ᵥ z := by
        rw [star_mulVec, ← dotProduct_mulVec, ← dotProduct_mulVec,
          show Kᴴ = K from hk.isSelfAdjoint, fix]
      _ = 0 := by rw [← hu, star_mulVec, ← dotProduct_mulVec, ortho, dotProduct_zero]
  rw [mulVec_sub, mulVec_smul, stable] at ker
  exact sub_eq_zero.mp ker

private theorem filter_sq {ι : Type} [Fintype ι] [DecidableEq ι] {J : Matrix ι ι ℂ}
    (hj : IsStarProjection J) (f : ℂ) :
    (J + f • (1 - J)) * (J + f • (1 - J)) = J + f ^ 2 • (1 - J) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    hj.isIdempotentElem.eq, hj.one_sub.isIdempotentElem.eq, hj.mul_one_sub_self,
    hj.one_sub_mul_self, smul_zero, zero_add, add_zero, smul_smul, sq]

end S182Aux

open S182Aux

theorem S182 : QPCP.Statement.S182 := by
  intro ι _ _ P J K f c y hp hj hf F hk hr hy hev hc hc'
  let d := c + f ^ 2 * (1 - c)
  have pd : 0 < d := by
    rcases hc.eq_or_lt with h | h
    · simpa [d, ← h] using sq_pos_of_pos hf
    · exact add_pos_of_pos_of_nonneg h (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hc'))
  have self : Fᴴ = F := by
    unfold F
    rw [conjTranspose_add, conjTranspose_smul, conjTranspose_sub, conjTranspose_one,
      show Jᴴ = J from hj.isSelfAdjoint, show star (f : ℂ) = f by simp]
  have fy : F *ᵥ y = y := by
    simp only [F, add_mulVec, smul_mulVec, sub_mulVec, one_mulVec, hy,
      sub_self, smul_zero, add_zero]
  have jf : J * F = J := by
    rw [Matrix.mul_add, hj.isIdempotentElem.eq, Matrix.mul_smul, hj.mul_one_sub_self,
      smul_zero, add_zero]
  have ev : J *ᵥ (P *ᵥ y) = (c : ℂ) • y := by
    rwa [← mulVec_mulVec, hy, ← mulVec_mulVec] at hev
  -- The normal equation P F² P y = d P y also holds when P y vanishes.
  have normal : (F * P)ᴴ *ᵥ ((F * P) *ᵥ y) = (d : ℂ) • ((F * P)ᴴ *ᵥ y) := by
    rw [conjTranspose_mul, self, show Pᴴ = P from hp.isSelfAdjoint,
      ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, fy, mulVec_mulVec _ F F,
      filter_sq hj, add_mulVec, smul_mulVec, sub_mulVec, one_mulVec, ev,
      mulVec_add, mulVec_smul, mulVec_smul, mulVec_sub, mulVec_smul,
      mulVec_mulVec _ P P, hp.isIdempotentElem.eq]
    simp only [d, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_sub, Complex.ofReal_one]
    module
  have eq := project hk hr y d normal
  have kj : (d : ℂ) • (J *ᵥ (K *ᵥ y)) = (c : ℂ) • y := by
    rw [← mulVec_smul, eq, ← mulVec_mulVec, mulVec_mulVec _ J F, jf, ev]
  apply smul_right_injective (ι → ℂ) (show (d : ℂ) ≠ 0 by exact_mod_cast pd.ne')
  dsimp only
  rw [← mulVec_mulVec, hy, ← mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub,
    hy, smul_sub, kj, ← sub_smul, smul_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
  rw [show c + f ^ 2 * (1 - c) = d from rfl, mul_div_cancel₀ _ pd.ne',
    show d - c = f ^ 2 * (1 - c) by unfold d; ring]

end QPCP.Proof
