import QPCP.Statements

namespace QPCP.Proof

open Finset Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

-- Continuation 49, Theorem 1.2. Use a product vector maximizing
-- overlap with a top eigenvector of the average pass operator.
namespace S201Aux

private noncomputable def len {J : Type} [Fintype J] (x : J → ℂ) : ℝ :=
  Real.sqrt (star x ⬝ᵥ x).re

private theorem norm_eq_len {J : Type} [Fintype J] (x : EuclideanSpace ℂ J) :
    ‖x‖ = len x.ofLp := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]
  rfl

private theorem unit_iff {J : Type} [Fintype J] (x : EuclideanSpace ℂ J) :
    IsStateOn x.ofLp ↔ ‖x‖ = 1 := by
  constructor
  · intro hx
    rw [norm_eq_len, len, show star x.ofLp ⬝ᵥ x.ofLp = 1 from hx, Complex.one_re, Real.sqrt_one]
  · intro hx
    rw [IsStateOn, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct x x]
    exact inner_self_eq_one_of_norm_eq_one hx

private theorem compact_states (J : Type) [Fintype J] :
    IsCompact {x : J → ℂ | IsStateOn x} := by
  have h : {x : J → ℂ | IsStateOn x} =
      WithLp.ofLp '' Metric.sphere (0 : EuclideanSpace ℂ J) 1 := by
    ext x
    constructor
    · intro hx
      refine ⟨WithLp.toLp 2 x, ?_, rfl⟩
      rw [Metric.mem_sphere, dist_zero_right, ← unit_iff]
      exact hx
    · rintro ⟨v, hv, rfl⟩
      simpa only [Set.mem_ofPred_eq, unit_iff, Metric.mem_sphere, dist_zero_right] using hv
  rw [h]
  exact (isCompact_sphere _ _).image (PiLp.continuous_ofLp 2 (fun _ : J => ℂ))

-- The original state supplies a unit direction even for a zero output.
private theorem direction {J : Type} [Fintype J] {u : J → ℂ} (hu : IsStateOn u)
    (v : J → ℂ) : ∃ x : J → ℂ, IsStateOn x ∧ v = (len v : ℂ) • x := by
  let y : EuclideanSpace ℂ J := WithLp.toLp 2 v
  by_cases h : y = 0
  · have hv : v = 0 := congrArg WithLp.ofLp h
    exact ⟨u, hu, by simp [hv, len]⟩
  refine ⟨(NormedSpace.normalize y).ofLp, (unit_iff _).mpr (NormedSpace.norm_normalize h), ?_⟩
  have e := congrArg WithLp.ofLp (NormedSpace.norm_smul_normalize y).symm
  rw [WithLp.ofLp_smul, RCLike.real_smul_eq_coe_smul (K := ℂ), norm_eq_len] at e
  exact e

private theorem top {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {B : Matrix J J ℂ} (hB : B.IsHermitian) {ψ : J → ℂ} (hψ : IsStateOn ψ) :
    ∃ (c : ℝ) (z : J → ℂ), z ≠ 0 ∧ B *ᵥ z = (c : ℂ) • z ∧ energyOn B ψ ≤ c := by
  obtain ⟨j, _, hj⟩ := exists_max_image univ hB.eigenvalues univ_nonempty
  have hu : B ≤ algebraMap ℝ (Matrix J J ℂ) (hB.eigenvalues j) := by
    apply le_algebraMap_of_spectrum_le _ hB.isSelfAdjoint
    rw [hB.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    exact hj i (mem_univ _)
  refine ⟨hB.eigenvalues j, (hB.eigenvectorBasis j).ofLp, (WithLp.ofLp_eq_zero 2).ne.mpr
    (hB.eigenvectorBasis.orthonormal.ne_zero j), ?_, ?_⟩
  · exact (hB.mulVec_eigenvectorBasis j).trans (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _)
  · have h := (nonneg_iff_posSemidef.mp (sub_nonneg.mpr hu)).re_dotProduct_nonneg ψ
    rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, show star ψ ⬝ᵥ ψ = 1 from hψ, Complex.real_smul, mul_one] at h
    exact sub_nonneg.mp h

private noncomputable def productVec {r : ℕ} {ι : Fin r → Type}
    (x : (j : Fin r) → ι j → ℂ) (a : ∀ j, ι j) := ∏ j, x j (a j)

private noncomputable def tensor {r : ℕ} {ι : Fin r → Type}
    (A : (j : Fin r) → Matrix (ι j) (ι j) ℂ) : Matrix (∀ j, ι j) (∀ j, ι j) ℂ :=
  Matrix.of fun a b => ∏ j, A j (a j) (b j)

private theorem productVec_dot {r : ℕ} {ι : Fin r → Type} [∀ j, Fintype (ι j)]
    (x y : (j : Fin r) → ι j → ℂ) :
    star (productVec x) ⬝ᵥ productVec y = ∏ j, star (x j) ⬝ᵥ y j := by
  simp only [dotProduct, Pi.star_apply, productVec, star_prod, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun j a => star (x j a) * y j a)).symm

private theorem productVec_unit {r : ℕ} {ι : Fin r → Type} [∀ j, Fintype (ι j)]
    {x : (j : Fin r) → ι j → ℂ} (hx : ∀ j, IsStateOn (x j)) : IsStateOn (productVec x) := by
  simp only [IsStateOn, productVec_dot, show ∀ j, star (x j) ⬝ᵥ x j = 1 from hx, prod_const_one]

private theorem tensor_act {r : ℕ} {ι : Fin r → Type} [∀ j, Fintype (ι j)]
    (A : (j : Fin r) → Matrix (ι j) (ι j) ℂ) (x : (j : Fin r) → ι j → ℂ) :
    tensor A *ᵥ productVec x = productVec (fun j => A j *ᵥ x j) := by
  funext a
  simp only [mulVec, dotProduct, tensor, of_apply, productVec, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun j b => A j (a j) b * x j b)).symm

private theorem tensor_herm {r : ℕ} {ι : Fin r → Type}
    {A : (j : Fin r) → Matrix (ι j) (ι j) ℂ}
    (hp : ∀ j, (A j).IsHermitian) : (tensor A).IsHermitian := by
  ext a b
  simp only [tensor, conjTranspose_apply, of_apply, star_prod]
  exact prod_congr rfl fun j _ => congrArg (fun M => M (a j) (b j)) (hp j).eq

private theorem basis_prod {r : ℕ} {ι : Fin r → Type} [∀ j, DecidableEq (ι j)]
    (a : ∀ j, ι j) : productVec (fun j => Pi.single (a j) 1) = Pi.single a 1 := by
  funext b
  by_cases h : b = a
  · simp [h, productVec]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    rw [Pi.single_eq_of_ne h, productVec]
    exact prod_eq_zero (mem_univ j) (Pi.single_eq_of_ne hj _)

-- A nonzero coordinate of z witnesses a strictly positive overlap.
private theorem max_overlap {r : ℕ} {ι : Fin r → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    {z : (∀ j, ι j) → ℂ} (hz : z ≠ 0) :
    ∃ x : (j : Fin r) → ι j → ℂ, (∀ j, IsStateOn (x j)) ∧
      0 < ‖star (productVec x) ⬝ᵥ z‖ ∧
      ∀ y : (j : Fin r) → ι j → ℂ, (∀ j, IsStateOn (y j)) →
        ‖star (productVec y) ⬝ᵥ z‖ ≤ ‖star (productVec x) ⬝ᵥ z‖ := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hz
  let u : (j : Fin r) → ι j → ℂ := fun j => Pi.single (a j) 1
  have hu (j) : IsStateOn (u j) := by simp [IsStateOn, u]
  let s := Set.pi Set.univ fun j : Fin r => {v : ι j → ℂ | IsStateOn v}
  have hs : IsCompact s := isCompact_univ_pi fun j => compact_states (ι j)
  have hus : u ∈ s := fun j _ => hu j
  have hcont : Continuous fun x : (j : Fin r) → ι j → ℂ => ‖star (productVec x) ⬝ᵥ z‖ := by
    simp only [dotProduct, Pi.star_apply, productVec]
    fun_prop
  obtain ⟨x, hx, hmax⟩ := hs.exists_isMaxOn ⟨u, hus⟩ hcont.continuousOn
  refine ⟨x, fun j => hx j (Set.mem_univ _), lt_of_lt_of_le ?_ (hmax hus),
    fun y hy => hmax (show y ∈ s from fun j _ => hy j)⟩
  simpa [u, basis_prod] using norm_pos_iff.mpr (show z a ≠ 0 from ha)

private noncomputable def gain {r : ℕ} {ι : Fin r → Type} [∀ j, Fintype (ι j)]
    (A : (j : Fin r) → Matrix (ι j) (ι j) ℂ) (x : (j : Fin r) → ι j → ℂ) :=
  ∏ j, len (A j *ᵥ x j)

private theorem row_overlap {r : ℕ} {ι : Fin r → Type} [∀ j, Fintype (ι j)]
    {A : (j : Fin r) → Matrix (ι j) (ι j) ℂ} (hp : ∀ j, (A j).IsHermitian)
    {x : (j : Fin r) → ι j → ℂ} (hx : ∀ j, IsStateOn (x j))
    {z : (∀ j, ι j) → ℂ}
    (hmax : ∀ y : (j : Fin r) → ι j → ℂ, (∀ j, IsStateOn (y j)) →
      ‖star (productVec y) ⬝ᵥ z‖ ≤ ‖star (productVec x) ⬝ᵥ z‖) :
    ‖star (productVec x) ⬝ᵥ (tensor A *ᵥ z)‖ ≤ gain A x * ‖star (productVec x) ⬝ᵥ z‖ := by
  have hgain : 0 ≤ gain A x := prod_nonneg fun _ _ => Real.sqrt_nonneg _
  choose y hy e using fun j => direction (hx j) (A j *ᵥ x j)
  have he : tensor A *ᵥ productVec x = (gain A x : ℂ) • productVec y := by
    rw [tensor_act, funext e]
    funext a
    simp only [productVec, Pi.smul_apply, smul_eq_mul, prod_mul_distrib, gain, Complex.ofReal_prod]
  rw [dotProduct_mulVec, ← (tensor_herm hp).eq, ← star_mulVec, he, star_smul, smul_dotProduct,
    smul_eq_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hgain]
  exact mul_le_mul_of_nonneg_left (hmax y hy) hgain

private noncomputable def average {r m : ℕ} {ι : Fin r → Type}
    (w : Fin m → ℝ) (A : Fin m → (j : Fin r) → Matrix (ι j) (ι j) ℂ) :=
  ∑ i, (w i : ℂ) • tensor (A i)

-- Cancel the positive maximum overlap before estimating the norm average.
private theorem compare {r m : ℕ} {ι : Fin r → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [Nonempty (∀ j, ι j)]
    {A : Fin m → (j : Fin r) → Matrix (ι j) (ι j) ℂ}
    (hp : ∀ i j, (A i j).IsHermitian) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {ψ : (∀ j, ι j) → ℂ} (hψ : IsStateOn ψ) :
    ∃ x : (j : Fin r) → ι j → ℂ, (∀ j, IsStateOn (x j)) ∧
      energyOn (average w A) ψ ≤ ∑ i, w i * gain (A i) x := by
  have hb : (average w A).IsHermitian := by
    simp [IsHermitian, average, conjTranspose_sum, fun i => (tensor_herm (hp i)).eq]
  obtain ⟨c, z, hz, he, htop⟩ := top hb hψ
  obtain ⟨x, hx, hpos, hmax⟩ := max_overlap hz
  refine ⟨x, hx, htop.trans (le_of_mul_le_mul_right ?_ hpos)⟩
  calc
    _ ≤ |c| * ‖star (productVec x) ⬝ᵥ z‖ := mul_le_mul_of_nonneg_right (le_abs_self c) hpos.le
    _ = ‖star (productVec x) ⬝ᵥ (average w A *ᵥ z)‖ := by
      rw [he, dotProduct_smul, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ _ := by
      rw [average, sum_mulVec, dotProduct_sum, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hw i).le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (row_overlap (hp i) hx hmax) (hw i).le

-- The row estimate only needs A² ≤ A on each separate factor.
private theorem len_sq {J : Type} [Fintype J] [DecidableEq J]
    {A : Matrix J J ℂ} (hp : A.PosSemidef) (hc : (1 - A).PosSemidef) (x : J → ℂ) :
    len (A *ᵥ x) ^ 2 ≤ energyOn A x := by
  have h : 0 ≤ A * (1 - A) :=
    Commute.mul_nonneg hp.nonneg hc.nonneg ((Commute.one_right A).sub_right (Commute.refl A))
  rw [Matrix.mul_sub, Matrix.mul_one] at h
  have e := (nonneg_iff_posSemidef.mp h).re_dotProduct_nonneg x
  rw [sub_mulVec, dotProduct_sub] at e
  rw [len, Real.sq_sqrt (Complex.le_def.mp (dotProduct_star_self_nonneg _)).1,
    star_mulVec, ← dotProduct_mulVec, hp.isHermitian.eq, mulVec_mulVec]
  exact sub_nonneg.mp e

private theorem gain_sq {r : ℕ} {ι : Fin r → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    {A : (j : Fin r) → Matrix (ι j) (ι j) ℂ}
    (hp : ∀ j, (A j).PosSemidef) (hc : ∀ j, (1 - A j).PosSemidef)
    (x : (j : Fin r) → ι j → ℂ) :
    gain A x ^ 2 ≤ energyOn (tensor A) (productVec x) := by
  have real (j) : star (x j) ⬝ᵥ (A j *ᵥ x j) = (energyOn (A j) (x j) : ℂ) := by
    apply Complex.ext
    · rfl
    · exact (Complex.le_def.mp ((hp j).dotProduct_mulVec_nonneg (x j))).2.symm
  rw [energyOn, tensor_act, productVec_dot, gain, ← prod_pow]
  simp only [real, ← Complex.ofReal_prod, Complex.ofReal_re]
  exact prod_le_prod₀ (fun _ _ => sq_nonneg _) fun j _ => len_sq (hp j) (hc j) (x j)

-- Weighted Cauchy–Schwarz combines the rows without expanding any tensor square.
private theorem mean_sq {r m : ℕ} {ι : Fin r → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    {A : Fin m → (j : Fin r) → Matrix (ι j) (ι j) ℂ}
    (hp : ∀ i j, (A i j).PosSemidef) (hc : ∀ i j, (1 - A i j).PosSemidef)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (x : (j : Fin r) → ι j → ℂ) :
    (∑ i, w i * gain (A i) x) ^ 2 ≤ energyOn (average w A) (productVec x) := by
  let E := fun i => energyOn (tensor (A i)) (productVec x)
  have h (i) : gain (A i) x ^ 2 ≤ E i := gain_sq (hp i) (hc i) x
  have hE (i) : 0 ≤ E i := (sq_nonneg _).trans (h i)
  have he : energyOn (average w A) (productVec x) = ∑ i, w i * E i := by
    simp only [average, E, energyOn, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul,
      smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul]
  rw [he]
  calc
    _ ≤ (∑ i, w i) * ∑ i, w i * E i := by
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => (hw i).le)
        (fun i _ => mul_nonneg (hw i).le (hE i)) fun i _ => ?_
      rw [mul_pow, ← mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)
    _ = _ := by rw [hw1, one_mul]

end S201Aux

open S201Aux

theorem S201 : QPCP.Statement.S201 := by
  intro r m ι _ _ A w _ hι hp hc hw hw1 T G prod mid
  let : Nonempty (∀ j, ι j) := ⟨fun j => Classical.choice (hι j)⟩
  have hg {v} (hv : IsStateOn v) : energyOn G v = 1 - energyOn (average w A) v := by
    change energyOn (1 - average w A) v = _
    rw [energyOn, sub_mulVec, one_mulVec, dotProduct_sub, show star v ⬝ᵥ v = 1 from hv,
      Complex.sub_re, Complex.one_re]
    rfl
  have hm (x) : mid x = 1 - ∑ i, w i * gain (A i) x := by
    simp only [mid, gain, len, mul_sub, mul_one, sum_sub_distrib, hw1]
  refine ⟨fun x hx => ⟨prod x, productVec_unit hx, le_rfl⟩, ?_, ?_, ?_⟩
  · intro ψ hψ
    obtain ⟨x, hx, hxψ⟩ := compare (fun i j => (hp i j).isHermitian) hw hψ
    exact ⟨x, hx, by rw [hm, hg hψ]; exact sub_le_sub_left hxψ 1⟩
  · intro x hx
    refine ⟨x, hx, ?_⟩
    rw [hm, hg (show IsStateOn (prod x) from productVec_unit hx), sub_sub_cancel]
    exact sub_le_sub_left (Real.le_sqrt_of_sq_le (mean_sq hp hc hw hw1 x)) 1
  · intro y hy
    -- The last gap is half the square of one minus the square root.
    refine ⟨y, hy, ?_⟩
    rw [hg (show IsStateOn (prod y) from productVec_unit hy), sub_sub_cancel]
    have h := (sq_nonneg _).trans (mean_sq hp hc hw hw1 y)
    change (1 - energyOn (average w A) (productVec y)) / 2 ≤ 1 - Real.sqrt (energyOn (average w A) (productVec y))
    linear_combination (sq_nonneg (Real.sqrt (energyOn (average w A) (productVec y)) - 1) +
      Real.sq_sqrt h) / 2

end QPCP.Proof
