import QPCP.Statements

namespace QPCP.Proof

open Finset Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

-- Consolidated report A05 and Continuation 49, Theorems 1.2–1.3.
-- First bound the mean pass by comparing a top eigenvector with a
-- product vector of maximal overlap, as in the proof of S201.
namespace S166Aux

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

private noncomputable def productVec {r : ℕ} {ι : Type}
    (x : Fin r → ι → ℂ) (a : Fin r → ι) := ∏ j, x j (a j)

private noncomputable def tensor (r : ℕ) {ι : Type}
    (A : Matrix ι ι ℂ) : Matrix (Fin r → ι) (Fin r → ι) ℂ :=
  Matrix.of fun a b => ∏ j, A (a j) (b j)

private theorem productVec_dot {r : ℕ} {ι : Type} [Fintype ι]
    (x y : Fin r → ι → ℂ) :
    star (productVec x) ⬝ᵥ productVec y = ∏ j, star (x j) ⬝ᵥ y j := by
  simp only [dotProduct, Pi.star_apply, productVec, star_prod, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun j a => star (x j a) * y j a)).symm

private theorem productVec_unit {r : ℕ} {ι : Type} [Fintype ι]
    {x : Fin r → ι → ℂ} (hx : ∀ j, IsStateOn (x j)) : IsStateOn (productVec x) := by
  simp only [IsStateOn, productVec_dot, show ∀ j, star (x j) ⬝ᵥ x j = 1 from hx, prod_const_one]

private theorem tensor_act {r : ℕ} {ι : Type} [Fintype ι]
    (A : Matrix ι ι ℂ) (x : Fin r → ι → ℂ) :
    tensor r A *ᵥ productVec x = productVec (fun j => A *ᵥ x j) := by
  funext a
  simp only [mulVec, dotProduct, tensor, of_apply, productVec, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun j b => A (a j) b * x j b)).symm

private theorem tensor_herm (r : ℕ) {ι : Type}
    {A : Matrix ι ι ℂ}
    (hp : A.IsHermitian) : (tensor r A).IsHermitian := by
  ext a b
  simp only [tensor, conjTranspose_apply, of_apply, star_prod]
  exact prod_congr rfl fun j _ => congrArg (fun M => M (a j) (b j)) hp.eq

private theorem basis_prod {r : ℕ} {ι : Type} [DecidableEq ι]
    (a : Fin r → ι) : productVec (fun j => Pi.single (a j) 1) = Pi.single a 1 := by
  funext b
  by_cases h : b = a
  · simp [h, productVec]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    rw [Pi.single_eq_of_ne h, productVec]
    exact prod_eq_zero (mem_univ j) (Pi.single_eq_of_ne hj _)

-- A nonzero coordinate of z witnesses a strictly positive overlap.
private theorem max_overlap {r : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι]
    {z : (Fin r → ι) → ℂ} (hz : z ≠ 0) :
    ∃ x : Fin r → ι → ℂ, (∀ j, IsStateOn (x j)) ∧
      0 < ‖star (productVec x) ⬝ᵥ z‖ ∧
      ∀ y : Fin r → ι → ℂ, (∀ j, IsStateOn (y j)) →
        ‖star (productVec y) ⬝ᵥ z‖ ≤ ‖star (productVec x) ⬝ᵥ z‖ := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hz
  let u : Fin r → ι → ℂ := fun j => Pi.single (a j) 1
  have hu (j) : IsStateOn (u j) := by simp [IsStateOn, u]
  let s := Set.pi Set.univ fun _ : Fin r => {v : ι → ℂ | IsStateOn v}
  have hs : IsCompact s := isCompact_univ_pi fun _ => compact_states ι
  have hus : u ∈ s := fun j _ => hu j
  have hcont : Continuous fun x : Fin r → ι → ℂ => ‖star (productVec x) ⬝ᵥ z‖ := by
    simp only [dotProduct, Pi.star_apply, productVec]
    fun_prop
  obtain ⟨x, hx, hmax⟩ := hs.exists_isMaxOn ⟨u, hus⟩ hcont.continuousOn
  refine ⟨x, fun j => hx j (Set.mem_univ _), lt_of_lt_of_le ?_ (hmax hus),
    fun y hy => hmax (show y ∈ s from fun j _ => hy j)⟩
  simpa [u, basis_prod] using norm_pos_iff.mpr (show z a ≠ 0 from ha)

private noncomputable def gain {r : ℕ} {ι : Type} [Fintype ι]
    (A : Matrix ι ι ℂ) (x : Fin r → ι → ℂ) :=
  ∏ j, len (A *ᵥ x j)

private theorem row_overlap {r : ℕ} {ι : Type} [Fintype ι]
    {A : Matrix ι ι ℂ} (hp : A.IsHermitian)
    {x : Fin r → ι → ℂ} (hx : ∀ j, IsStateOn (x j))
    {z : (Fin r → ι) → ℂ}
    (hmax : ∀ y : Fin r → ι → ℂ, (∀ j, IsStateOn (y j)) →
      ‖star (productVec y) ⬝ᵥ z‖ ≤ ‖star (productVec x) ⬝ᵥ z‖) :
    ‖star (productVec x) ⬝ᵥ (tensor r A *ᵥ z)‖ ≤ gain A x * ‖star (productVec x) ⬝ᵥ z‖ := by
  have hgain : 0 ≤ gain A x := prod_nonneg fun _ _ => Real.sqrt_nonneg _
  choose y hy e using fun j => direction (hx j) (A *ᵥ x j)
  have he : tensor r A *ᵥ productVec x = (gain A x : ℂ) • productVec y := by
    rw [tensor_act, funext e]
    funext a
    simp only [productVec, Pi.smul_apply, smul_eq_mul, prod_mul_distrib, gain, Complex.ofReal_prod]
  rw [dotProduct_mulVec, ← (tensor_herm r hp).eq, ← star_mulVec, he, star_smul, smul_dotProduct,
    smul_eq_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hgain]
  exact mul_le_mul_of_nonneg_left (hmax y hy) hgain

private noncomputable def average (r : ℕ) {m : ℕ} {ι : Type}
    (w : Fin m → ℝ) (A : Fin m → Matrix ι ι ℂ) :=
  ∑ i, (w i : ℂ) • tensor r (A i)

-- Cancel the positive maximum overlap before estimating the norm average.
private theorem compare {r m : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι] [Nonempty (Fin r → ι)]
    {A : Fin m → Matrix ι ι ℂ}
    (hp : ∀ i, (A i).IsHermitian) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {ψ : (Fin r → ι) → ℂ} (hψ : IsStateOn ψ) :
    ∃ x : Fin r → ι → ℂ, (∀ j, IsStateOn (x j)) ∧
      energyOn (average r w A) ψ ≤ ∑ i, w i * gain (A i) x := by
  have hb : (average r w A).IsHermitian := by
    simp [IsHermitian, average, conjTranspose_sum, fun i => (tensor_herm r (hp i)).eq]
  obtain ⟨c, z, hz, he, htop⟩ := top hb hψ
  obtain ⟨x, hx, hpos, hmax⟩ := max_overlap hz
  refine ⟨x, hx, htop.trans (le_of_mul_le_mul_right ?_ hpos)⟩
  calc
    _ ≤ |c| * ‖star (productVec x) ⬝ᵥ z‖ := mul_le_mul_of_nonneg_right (le_abs_self c) hpos.le
    _ = ‖star (productVec x) ⬝ᵥ (average r w A *ᵥ z)‖ := by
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

-- AM–GM on the r-th powers turns a product into an average of
-- one-copy functions, so a single copy can be selected for every row.
private theorem product_le_mean {r : ℕ} (hr : 0 < r) (v : Fin r → ℝ) (hv : ∀ j, 0 ≤ v j) :
    (r : ℝ) * ∏ j, v j ≤ ∑ j, v j ^ r := by
  have h := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin r => (r : ℝ)⁻¹)
    (fun j => v j ^ r) (fun _ _ => by positivity)
    (by simp [hr.ne']) (fun j _ => pow_nonneg (hv j) _)
  simp only [fun j => Real.pow_rpow_inv_natCast (hv j) hr.ne', ← Finset.mul_sum] at h
  rwa [le_inv_mul_iff₀ (by positivity)] at h

-- With q ≥ 1, the chord up to 1/a and the constant beyond it give
-- a lower bound on rejection. No strict inequality at a = 1 is needed.
private theorem chord {q a y : ℝ} (hq : 1 ≤ q) (ha : 1 ≤ a)
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    (1 - (1 - 1 / a) ^ q) * min 1 (a * y) ≤ 1 - (1 - y) ^ q := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have h0 : 0 ≤ 1 - 1 / a := sub_nonneg.mpr ((div_le_iff₀ ha0).mpr (by simpa))
  rcases le_total 1 (a * y) with h | h
  · rw [min_eq_left h, mul_one]
    have e : 1 / a ≤ y := (div_le_iff₀ ha0).mpr (by rwa [mul_comm])
    exact sub_le_sub_left (Real.rpow_le_rpow (sub_nonneg.mpr hy')
      (sub_le_sub_left e 1) (zero_le_one.trans hq)) 1
  · rw [min_eq_right h]
    have e := (convexOn_rpow hq).2 (show 1 - 1 / a ∈ Set.Ici (0 : ℝ) from h0)
      (Set.mem_Ici.mpr zero_le_one)
      (mul_nonneg ha0.le hy) (sub_nonneg.mpr h) (by ring)
    simp only [smul_eq_mul, mul_one, Real.one_rpow] at e
    rw [show a * y * (1 - 1 / a) + (1 - a * y) = 1 - y by field_simp; ring] at e
    linear_combination e

private theorem choose_copy {ι : Type} [Fintype ι] [DecidableEq ι] {r m : ℕ}
    (hr : 0 < r) {A : Fin m → Matrix ι ι ℂ} (hp : ∀ i, (A i).IsHermitian)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {ψ : (Fin r → ι) → ℂ} (hψ : IsStateOn ψ) :
    ∃ φ : ι → ℂ, IsStateOn φ ∧
      energyOn (average r w A) ψ ≤ ∑ i, w i * len (A i *ᵥ φ) ^ r := by
  have hne : ψ ≠ 0 := by
    intro h
    simp [IsStateOn, h] at hψ
  obtain ⟨y, _⟩ := Function.ne_iff.mp hne
  let : Nonempty (Fin r → ι) := ⟨y⟩
  obtain ⟨x, hx, he⟩ := compare hp hw hψ
  let f := fun j => ∑ i, w i * len (A i *ᵥ x j) ^ r
  obtain ⟨j, _, hj⟩ := exists_max_image univ f ⟨⟨0, hr⟩, mem_univ _⟩
  refine ⟨x j, hx j, he.trans (le_of_mul_le_mul_left ?_ (by exact_mod_cast hr : (0 : ℝ) < r))⟩
  calc
    _ ≤ ∑ i, w i * ∑ l, len (A i *ᵥ x l) ^ r := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (product_le_mean hr _
        (fun _ => Real.sqrt_nonneg _)) (hw i).le
    _ = ∑ l, f l := by simp only [Finset.mul_sum, f]; rw [sum_comm]
    _ ≤ ∑ _ : Fin r, f j := sum_le_sum hj
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem complement {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) {φ : ι → ℂ} (hu : IsStateOn φ) :
    energyOn (1 - H) φ = 1 - energyOn H φ := by
  rw [energyOn, sub_mulVec, one_mulVec, dotProduct_sub, show star φ ⬝ᵥ φ = 1 from hu,
    Complex.sub_re, Complex.one_re]
  rfl

private theorem row_lower {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hp : H.PosSemidef) (hc : (1 - H).PosSemidef)
    {r : ℕ} (hr : 2 ≤ r) {a : ℝ} (ha : 1 ≤ a) {φ : ι → ℂ} (hu : IsStateOn φ) :
    (1 - (1 - 1 / a) ^ ((r : ℝ) / 2)) * min 1 (a * energyOn H φ) ≤
      1 - len ((1 - H) *ᵥ φ) ^ r := by
  have hq : 1 ≤ (r : ℝ) / 2 := by
    have h : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith only [h]
  have h0 : 0 ≤ energyOn H φ := hp.re_dotProduct_nonneg φ
  have h2 := len_sq hc (by rwa [sub_sub_cancel]) φ
  rw [complement H hu] at h2
  refine (chord hq ha h0 (sub_nonneg.mp ((sq_nonneg _).trans h2))).trans ?_
  apply sub_le_sub_left
  refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (sq_nonneg _) h2 (by positivity))
  have hn : 0 ≤ len ((1 - H) *ᵥ φ) := Real.sqrt_nonneg _
  rw [← Real.rpow_natCast_mul hn, Nat.cast_ofNat,
    show (2 : ℝ) * ((r : ℝ) / 2) = r by ring, Real.rpow_natCast]

private theorem priced {ι : Type} [Fintype ι] {m : ℕ}
    (p : Fin m → ℝ) (H : Fin m → Matrix ι ι ℂ) (φ : ι → ℂ) (S : Finset (Fin m)) :
    energyOn (∑ i ∈ S, (p i : ℂ) • H i) φ = ∑ i ∈ S, p i * energyOn (H i) φ := by
  simp only [energyOn, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul,
    smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul]

-- Express the price of a deletion set and the residual energy row by row.
private theorem charge {ι : Type} [Fintype ι] {m : ℕ}
    (p : Fin m → ℝ) (h : Fin m → Matrix ι ι ℂ) (φ : ι → ℂ)
    (F : Finset (Fin m)) (a : ℝ) :
    ∑ i ∈ F, p i + a * energyOn (∑ i ∈ univ.filter (fun i => i ∉ F), (p i : ℂ) • h i) φ =
      ∑ i, p i * (if i ∈ F then 1 else a * energyOn (h i) φ) := by
  rw [priced, Finset.mul_sum]
  simp only [mul_ite, mul_one, sum_ite, filter_mem_eq_inter, univ_inter]
  exact congrArg (_ + ·) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

private theorem one_minus {ι : Type} [Fintype ι] [DecidableEq ι] {r m : ℕ}
    (A : Fin m → Matrix ι ι ℂ) {p : Fin m → ℝ} (hw1 : ∑ i, p i = 1)
    {ψ : (Fin r → ι) → ℂ} (hu : IsStateOn ψ) :
    energyOn (∑ i, (p i : ℂ) • (1 - tensor r (A i))) ψ = 1 - energyOn (average r p A) ψ := by
  simp only [average, priced, complement _ hu, mul_sub, mul_one, sum_sub_distrib, hw1]

-- On identical product inputs, one row has rejection 1 - (1 - y)^r.
private theorem row_upper {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hc : (1 - H).PosSemidef) (r : ℕ)
    {φ : ι → ℂ} (hu : IsStateOn φ) :
    energyOn (1 - tensor r (1 - H)) (productVec (fun _ => φ)) ≤
      min 1 (r * energyOn H φ) := by
  have real : star φ ⬝ᵥ ((1 - H) *ᵥ φ) = (energyOn (1 - H) φ : ℂ) := by
    apply Complex.ext
    · rfl
    · exact (Complex.le_def.mp (hc.dotProduct_mulVec_nonneg φ)).2.symm
  rw [complement _ (productVec_unit fun _ => hu), energyOn, tensor_act, productVec_dot,
    prod_const, card_univ, Fintype.card_fin, real, ← Complex.ofReal_pow, Complex.ofReal_re,
    complement _ hu]
  have hy : 0 ≤ 1 - energyOn H φ := (complement H hu) ▸ hc.re_dotProduct_nonneg φ
  refine le_min (sub_le_self _ (pow_nonneg hy _)) ?_
  have he := one_add_mul_le_pow (by linarith only [hy] : -2 ≤ -energyOn H φ) r
  rw [← sub_eq_add_neg] at he
  linarith only [he]

end S166Aux

open S166Aux

theorem S166 : QPCP.Statement.S166 := by
  intro ι _ _ m r h p a hp hc hw hw1 hr ha Hr Res
  let A := fun i => 1 - h i
  have defH : Hr = ∑ i, (p i : ℂ) • (1 - tensor r (A i)) := rfl
  rw [defH]
  constructor
  · intro ψ hψ
    obtain ⟨φ, hu, hpass⟩ := choose_copy (by omega : 0 < r)
      (A := A) (fun i => (hc i).isHermitian) hw hψ
    -- Delete exactly the rows where paying the full price is no more expensive.
    let F := univ.filter fun i => 1 ≤ a * energyOn (h i) φ
    refine ⟨F, φ, hu, ?_⟩
    unfold Res
    rw [charge, one_minus A hw1 hψ]
    refine le_trans ?_ (sub_le_sub_left hpass 1)
    have e : 1 - ∑ i, p i * len (A i *ᵥ φ) ^ r =
        ∑ i, p i * (1 - len (A i *ᵥ φ) ^ r) := by
      simp only [mul_sub, mul_one, sum_sub_distrib, hw1]
    rw [e, Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    have clip : (if i ∈ F then 1 else a * energyOn (h i) φ) =
        min 1 (a * energyOn (h i) φ) := by simp [F, min_def]
    rw [clip, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (row_lower (hp i) (hc i) hr ha hu) (hw i).le
  · intro F φ hu
    refine ⟨productVec (fun _ => φ), productVec_unit (fun _ => hu), ?_⟩
    unfold Res
    rw [priced, charge]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i).le
    refine (row_upper (hc i) r hu).trans ?_
    split
    · exact min_le_left _ _
    · exact min_le_right _ _

end QPCP.Proof
