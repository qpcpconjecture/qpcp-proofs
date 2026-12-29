import QPCP.Statements

namespace QPCP.Proof

open Matrix Polynomial Finset
open scoped Pointwise

-- Continuation 17, Lemma 55.1. Use the first nonzero coefficient
-- of the characteristic polynomial after clearing denominators.
namespace S193Aux

private theorem gaussian_gap (z : GaussianInt) (h : 0 < ‖(z : ℂ)‖) : 1 ≤ ‖(z : ℂ)‖ := by
  -- Its squared modulus is a positive integer.
  have hz := GaussianInt.norm_pos.mpr (GaussianInt.toComplex_eq_zero.not.mp (norm_pos_iff.mp h))
  rw [← sq_le_sq₀ zero_le_one h.le, one_pow, ← Complex.normSq_eq_norm_sq,
    ← GaussianInt.intCast_real_norm]
  exact_mod_cast Int.add_one_le_of_lt hz

private theorem integral_coeff {n b : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}
    (he : ∀ i j, ∃ x y : ℤ, R i j = ((x : ℂ) + (y : ℂ) * Complex.I) / (2 : ℂ) ^ b)
    (k : ℕ) :
    ∃ z : GaussianInt, ((2 : ℂ) ^ b • R).charpoly.coeff k = (z : ℂ) := by
  choose x y h using he
  let G : Matrix (Fin n) (Fin n) GaussianInt := Matrix.of fun i j => ⟨x i j, y i j⟩
  have e : (2 : ℂ) ^ b • R = G.map GaussianInt.toComplex := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, h, mul_div_cancel₀ _ (pow_ne_zero b (by norm_num))]
    rfl
  exact ⟨G.charpoly.coeff k, by rw [e, charpoly_map, coeff_map]⟩

private theorem scaled_charpoly {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}
    (h : R.IsHermitian) (c : ℂ) :
    (c • R).charpoly = ∏ i, (X - C (c * (h.eigenvalues i : ℂ))) := by
  conv_lhs =>
    rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply, ← smul_mul_assoc,
      charpoly_mul_comm, ← mul_smul_comm, ← mul_assoc]
  simp [charpoly_diagonal, ← diagonal_smul]

-- The zero eigenvalues supply exactly the trailing power of X.
private theorem coeff_norm {n : ℕ} (e : Fin n → ℝ) (h₀ : ∀ i, 0 ≤ e i)
    (c : ℝ) (hc : 0 ≤ c) (s : Finset (Fin n)) (hz : ∀ i ∈ sᶜ, e i = 0) :
    ‖(∏ i, (X - C ((c : ℂ) * e i))).coeff sᶜ.card‖ = c ^ s.card * ∏ i ∈ s, e i := by
  let f := fun i => X - C ((c : ℂ) * e i)
  have ht : ∏ i ∈ sᶜ, f i = X ^ sᶜ.card := by
    rw [← prod_const]
    exact prod_congr rfl fun i hi => by simp [f, hz i hi]
  have shift := coeff_mul_X_pow (∏ i ∈ s, f i) sᶜ.card 0
  rw [zero_add] at shift
  rw [← prod_mul_prod_compl s f, ht, shift]
  change ‖constantCoeff (∏ i ∈ s, f i)‖ = _
  simp [f, map_prod, norm_prod, Complex.norm_real, Real.norm_of_nonneg hc,
    Real.norm_of_nonneg (h₀ _), prod_mul_distrib]

end S193Aux

open S193Aux

theorem S193 : QPCP.Statement.S193 := by
  intro n b R hp hc he _ μ w hw hev hm
  have hmem : μ ∈ spectrum ℝ R := by
    apply spectrum.of_algebraMap_mem ℂ
    rw [← Matrix.spectrum_toLin']
    have hv : Module.End.HasEigenvector R.toLin' (μ : ℂ) w :=
      ⟨Module.End.mem_eigenspace_iff.mpr hev, hw⟩
    exact (Module.End.hasEigenvalue_of_hasEigenvector hv).mem_spectrum
  rw [hp.1.spectrum_real_eq_range_eigenvalues] at hmem
  obtain ⟨j, rfl⟩ := hmem
  have hu (i) : hp.1.eigenvalues i ≤ 1 := by
    have hs : 1 - hp.1.eigenvalues i ∈ spectrum ℝ (1 - R) := by
      rw [← map_one (algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ)), ← spectrum.singleton_sub_eq]
      exact Set.sub_mem_sub (Set.mem_singleton 1) (hp.1.eigenvalues_mem_spectrum_real i)
    rw [hc.1.spectrum_real_eq_range_eigenvalues] at hs
    obtain ⟨l, hl⟩ := hs
    exact sub_nonneg.mp (hl ▸ hc.eigenvalues_nonneg l)
  -- Each factor is at most one, so the product is bounded by the chosen eigenvalue.
  let s := univ.filter fun i => hp.1.eigenvalues i ≠ 0
  have hj : j ∈ s := mem_filter.mpr ⟨mem_univ _, hm⟩
  have hr : R.rank = s.card := hp.1.rank_eq_card_non_zero_eigs.trans (Fintype.card_subtype _)
  have hpos : 0 < ∏ i ∈ s, hp.1.eigenvalues i :=
    prod_pos fun i hi => (hp.eigenvalues_nonneg i).lt_of_ne (mem_filter.mp hi).2.symm
  have hle : ∏ i ∈ s, hp.1.eigenvalues i ≤ hp.1.eigenvalues j := by
    simpa using prod_le_prod_of_subset_of_le_one₀ (singleton_subset_iff.mpr hj)
      (fun i _ => hp.eigenvalues_nonneg i) (fun i _ _ => hu i)
  refine le_trans ?_ hle
  rw [hr, pow_mul, inv_le_iff_one_le_mul₀' (by positivity)]
  -- Taking the norm also removes the sign of the coefficient.
  obtain ⟨z, hz⟩ := integral_coeff he sᶜ.card
  have h := congrArg (‖·‖) hz
  rw [scaled_charpoly hp.1, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow,
    coeff_norm _ hp.eigenvalues_nonneg _ (by positivity) s (by simp [s])] at h
  rw [h]
  exact gaussian_gap z (h ▸ mul_pos (by positivity) hpos)

end QPCP.Proof
