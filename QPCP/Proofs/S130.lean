import QPCP.Statements

namespace QPCP.Proof

open Matrix

-- Discussion #376, comment 20650538. The two environment vectors are (1,0)
-- and (t,u). Their overlap t preserves the input Gram matrix since tΓ = γ.
theorem S130 : QPCP.Statement.S130 := by
  intro γ Γ hγ hle hΓ v r₀ r₁ f
  obtain ⟨t, ht, ht'⟩ : ∃ t : ℝ, t * Γ = γ ∧ t ^ 2 ≤ 1 := by
    rcases eq_or_lt_of_le hle with rfl | h
    · exact ⟨1, one_mul _, (one_pow _).le⟩
    have hp := hγ.trans_lt h
    exact ⟨γ / Γ, div_mul_cancel₀ _ hp.ne',
      pow_le_one₀ (div_nonneg hγ hp.le) ((div_le_one hp).2 h.le)⟩
  let s := Real.sqrt (1 - γ ^ 2)
  let S := Real.sqrt (1 - Γ ^ 2)
  let u := Real.sqrt (1 - t ^ 2)
  have hs0 : 0 < 1 - γ ^ 2 := sub_pos.mpr (pow_lt_one₀ hγ (hle.trans_lt hΓ) two_ne_zero)
  have hs : s ^ 2 = 1 - γ ^ 2 := Real.sq_sqrt hs0.le
  have hS : S ^ 2 = 1 - Γ ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ (hγ.trans hle) hΓ.le))
  have hu : u ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (sub_nonneg.mpr ht')
  have hsn : s ≠ 0 := (Real.sqrt_pos.2 hs0).ne'
  let z := S / s
  let d := t * z
  let e := u / s
  -- K₀ sends v γ to t • v Γ, K₁ sends it to u • v Γ. Only K₀ preserves |0⟩.
  let w : Fin 2 → ℂ := ![0, e]
  let K : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    ![!![1, 0; 0, d], vecMulVec (v Γ) w]
  have hv : star (v Γ) ⬝ᵥ v Γ = 1 := by
    rw [vec2_dotProduct]
    simp [v]
    norm_cast
    rw [← sq Γ, ← sq S, hS, add_sub_cancel]
  have hz : z ^ 2 = (1 - Γ ^ 2) / (1 - γ ^ 2) := by
    unfold z
    rw [div_pow, hS, hs]
  refine ⟨2, K, ?_, ?_, ?_⟩
  · -- Trace preservation reduces to d² + e² = 1.
    have hK : (K 1)ᴴ * K 1 = vecMulVec (star w) w := by
      change (vecMulVec (v Γ) w)ᴴ * vecMulVec (v Γ) w = _
      rw [conjTranspose_vecMulVec, vecMulVec_mul_vecMulVec, hv, one_smul]
    rw [Fin.sum_univ_two, hK]
    apply Matrix.ext
    simp only [Fin.forall_fin_two]
    simp [K, w, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec]
    norm_cast
    rw [← sq, ← sq, show d = t * S / s from (mul_div_assoc _ _ _).symm]
    dsimp only [e]
    rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero _ hsn), one_mul,
      mul_pow, hu, hS, hs, ← ht]
    ring
  · -- The first rejection has weight (t² + u²) z² on |1⟩.
    apply Matrix.ext
    simp only [Fin.forall_fin_two]
    simp [K, v, w, r₀, f, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, vecMulVec]
    norm_cast
    have he : S * e = u * z := by rw [mul_comm S, div_mul_eq_mul_div, mul_div_assoc]
    rw [he, ← sq, ← sq, mul_pow, mul_pow, ← add_mul, hu, add_sub_cancel, one_mul, hz]
  · -- The second Kraus image is in the kernel of the second rejection.
    have hK : r₁ Γ * K 1 = 0 := by
      change (1 - vecMulVec (v Γ) (star (v Γ))) * vecMulVec (v Γ) w = 0
      rw [sub_mul, one_mul, vecMulVec_mul_vecMulVec, hv, one_smul, sub_self]
    rw [Fin.sum_univ_two, Matrix.mul_assoc (K 1)ᴴ, hK, mul_zero, add_zero]
    apply Matrix.ext
    simp only [Fin.forall_fin_two]
    simp [K, v, r₁, f, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, vecMulVec]
    norm_cast
    have hd : Γ * d = γ * z := by rw [← ht, mul_comm t Γ, mul_assoc]
    have hcross : Γ * S * d = z ^ 2 * (γ * s) := by
      rw [mul_right_comm, hd, ← show z * s = S from div_mul_cancel₀ _ hsn]
      rw [sq z]
      ac_rfl
    rw [hz] at hcross
    refine ⟨⟨?_, hcross⟩, ?_, ?_⟩
    · rw [← sq, ← sq, div_mul_cancel₀ _ hs0.ne']
    · rw [mul_comm d, mul_comm S, mul_comm s]
      exact hcross
    · rw [← sq S, ← sq s, hS, hs, sub_sub_cancel, sub_sub_cancel]
      calc
        d * Γ ^ 2 * d = (Γ * d) ^ 2 := by rw [mul_pow, sq d, mul_comm d, mul_assoc]
        _ = _ := by rw [hd, mul_pow, hz, mul_comm]

end QPCP.Proof
