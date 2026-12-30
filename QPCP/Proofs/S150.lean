import QPCP.Statements

namespace QPCP.Proof

open Matrix MeasureTheory Real Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

-- Continuation 51, E15. Use the scalar mixture on page 102. For the
-- resolvents, pair the two normal equations directly in the original space.
namespace S150Aux

private noncomputable def density (a t : ℝ) := (1 + t ^ 2 + (a / t) ^ 2)⁻¹

private theorem density_int (a : ℝ) : IntegrableOn (density a) (Ioi 0) := by
  refine integrable_inv_one_add_sq.integrableOn.mono' ?_ ?_
  · exact (by unfold density; fun_prop : Measurable (density a)).aestronglyMeasurable
  · filter_upwards with t
    unfold density
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (le_add_of_nonneg_right (sq_nonneg _))

-- The involution t ↦ a/t preserves the density. Its Jacobian supplies
-- exactly the second term of the derivative of t - a/t.
private theorem reciprocal {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), (a / t ^ 2) * density a t) =
      ∫ t in Ioi (0 : ℝ), density a t := by
  let f := fun t : ℝ => a / t
  have hi : InjOn f (Ioi 0) := by
    intro x hx y hy e
    have h := congrArg (fun t => a / t) e
    simpa only [f, div_div_cancel₀ ha.ne'] using h
  have hr : f '' Ioi 0 = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact div_pos ha hs
    · intro ht
      exact ⟨a / t, div_pos ha ht, div_div_cancel₀ ha.ne'⟩
  have hd (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt f (-(a / t ^ 2)) (Ioi 0) t := by
    have h : 0 < t := ht
    apply HasDerivAt.hasDerivWithinAt
    simpa [f, neg_div] using! (hasDerivAt_const t a).div (hasDerivAt_id' t) h.ne'
  have e := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi (density a)
  rw [hr] at e
  rw [e]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have h : 0 < t := ht
  rw [abs_neg, abs_of_pos (by positivity), smul_eq_mul]
  unfold density f
  rw [div_div_cancel₀ ha.ne']
  ring

private theorem quadratic {b : ℝ} (hb : 0 < b) :
    (∫ z : ℝ, (b + z ^ 2)⁻¹) = π / √b := by
  have hs := Real.sqrt_pos.mpr hb
  have he : (fun z : ℝ => (b + z ^ 2)⁻¹) =
      fun z => b⁻¹ * (1 + ((√b)⁻¹ * z) ^ 2)⁻¹ := by
    funext z
    rw [mul_pow, inv_pow, Real.sq_sqrt hb.le, ← mul_inv]
    congr 1
    field_simp
  rw [he, integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos (by positivity)]
  field_simp
  exact Real.sq_sqrt hb.le

private theorem range_sub {a : ℝ} (ha : 0 < a) :
    (fun t => t - a / t) '' Ioi (0 : ℝ) = univ := by
  apply eq_univ_of_forall
  intro z
  let d := √(z ^ 2 + 4 * a)
  have hd : d ^ 2 = z ^ 2 + 4 * a := Real.sq_sqrt (by positivity)
  have hz : |z| < d := by
    apply lt_of_not_ge
    intro he
    have he' := pow_le_pow_left₀ (show 0 ≤ d from Real.sqrt_nonneg _) he 2
    rw [sq_abs, hd] at he'
    linarith only [ha, he']
  have hp : 0 < (z + d) / 2 := by linarith only [hz, neg_le_abs z]
  refine ⟨(z + d) / 2, hp, ?_⟩
  dsimp only
  rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', eq_div_iff hp.ne']
  nlinarith only [hd]

-- For a > 0, the substitution z = t - a/t covers the full real line.
-- The two terms of the transformed integral are equal by reciprocity.
private theorem density_value {a : ℝ} (ha : 0 ≤ a) :
    (∫ t in Ioi (0 : ℝ), density a t) = π / 2 * (√(1 + 2 * a))⁻¹ := by
  rcases ha.eq_or_lt with e | h
  · subst a
    simp [density, integral_Ioi_inv_one_add_sq]
  let f := fun t => t - a / t
  let g := fun z => (1 + 2 * a + z ^ 2)⁻¹
  have hi : InjOn f (Ioi 0) := by
    apply StrictMonoOn.injOn
    intro x hx y hy hxy
    exact sub_lt_sub hxy (div_lt_div_of_pos_left h hx hxy)
  have hd (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt f (1 + a / t ^ 2) (Ioi 0) t := by
    have ht' : 0 < t := ht
    apply HasDerivAt.hasDerivWithinAt
    simpa [f, neg_div] using!
      (hasDerivAt_id' t).sub ((hasDerivAt_const t a).div (hasDerivAt_id' t) ht'.ne')
  have hv : (∫ z, g z) = ∫ t in Ioi (0 : ℝ), (1 + a / t ^ 2) * density a t := by
    have he := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi g
    rw [show f '' Ioi 0 = univ from range_sub h, setIntegral_univ] at he
    rw [he]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : 0 < t := ht
    rw [abs_of_pos (by positivity), smul_eq_mul]
    unfold g f density
    congr 2
    field_simp
    ring
  unfold g at hv
  rw [quadratic (by positivity)] at hv
  simp only [add_mul, one_mul] at hv
  have hi' : Integrable (fun t => density a t + a / t ^ 2 * density a t)
      (volume.restrict (Ioi 0)) := by
    by_contra hbad
    rw [integral_undef hbad] at hv
    exact (ne_of_gt (by positivity)) hv
  have ha' : IntegrableOn (fun t => a / t ^ 2 * density a t) (Ioi 0) := by
    simpa only [Pi.sub_def, add_sub_cancel_left] using! hi'.sub (density_int a)
  rw [integral_add (density_int a) ha', reciprocal h] at hv
  rw [show π / 2 * (√(1 + 2 * a))⁻¹ = π / √(1 + 2 * a) / 2 by ring, hv]
  ring

private noncomputable def weight (t : ℝ) := (1 + t ^ 2)⁻¹

private noncomputable def scale (n t : ℝ) := n / (2 * t * √(1 + t ^ 2))

private noncomputable def resol (c x : ℝ) := (1 + (c * x) ^ 2)⁻¹

private noncomputable def filt (n x : ℝ) := (√(1 + n * x))⁻¹

private theorem mix {n x : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x) :
    IntegrableOn (fun t => weight t * resol (scale n t) x) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), weight t * resol (scale n t) x) = π / 2 * filt n x := by
  have he : (fun t => weight t * resol (scale n t) x) = density (n * x / 2) := by
    funext t
    rw [weight, resol, scale, density, ← mul_inv, mul_pow, div_pow, mul_pow,
      Real.sq_sqrt (by positivity), div_pow, div_pow]
    by_cases ht : t = 0
    · simp [ht]
    congr 1
    field_simp
  rw [he, density_value (by positivity), show 2 * (n * x / 2) = n * x by ring]
  exact ⟨density_int _, rfl⟩

private noncomputable def diagR {I : Type} [DecidableEq I] (a : I → ℝ) :=
  diagonal (fun i => (a i : ℂ))

private noncomputable def spectral {I : Type} [Fintype I] [DecidableEq I]
    (V : Matrix.unitaryGroup I ℂ) (a : I → ℝ) (g : ℝ → ℝ) :=
  Unitary.conjStarAlgAut ℂ _ V (diagR (g ∘ a))

private theorem spectral_psd {I : Type} [Fintype I] [DecidableEq I]
    (V : Matrix.unitaryGroup I ℂ) {a : I → ℝ} (ha : ∀ i, 0 ≤ a i)
    {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ x → 0 ≤ g x) :
    (spectral V a g).PosSemidef := by
  have h : (diagR (g ∘ a)).PosSemidef := by
    rw [diagR, posSemidef_diagonal_iff]
    exact fun i => Complex.zero_le_real.mpr (hg _ (ha i))
  exact h.mul_mul_conjTranspose_same (V : Matrix I I ℂ)

private theorem normal_eq {I : Type} [Fintype I] [DecidableEq I]
    {X M : Matrix I I ℂ} (V : Matrix.unitaryGroup I ℂ) (a : I → ℝ)
    (ex : X = Unitary.conjStarAlgAut ℂ _ V (diagR a)) (he : X * X = Mᴴ * M) (c : ℝ) :
    (1 + (c : ℂ) ^ 2 • (Mᴴ * M)) * spectral V a (resol c) = 1 := by
  let φ := Unitary.conjStarAlgAut ℂ _ V
  have h : (1 + (c : ℂ) ^ 2 • (diagR a * diagR a)) * diagR (resol c ∘ a) = 1 := by
    ext i j
    by_cases hi : i = j
    · subst j
      simp [diagR, resol, mul_pow]
      have hn : (1 + (c : ℂ) ^ 2 * (a i : ℂ) ^ 2) ≠ 0 := by
        exact_mod_cast (by positivity : 1 + c ^ 2 * a i ^ 2 ≠ 0)
      field_simp
    · simp [diagR, hi]
  have ht := congrArg (fun Z => φ Z) h
  rw [map_mul, map_add, map_one, map_smul, map_mul, ← ex, he] at ht
  exact ht

private theorem spectral_filt {I : Type} [Fintype I] [DecidableEq I]
    {X F : Matrix I I ℂ} (V : Matrix.unitaryGroup I ℂ) {a : I → ℝ} (ha : ∀ i, 0 ≤ a i)
    (ex : X = Unitary.conjStarAlgAut ℂ _ V (diagR a)) {n : ℝ} (hn : 0 ≤ n)
    (hf : F.PosSemidef) (he : F * F * (1 + (n : ℂ) • X) = 1) :
    spectral V a (filt n) = F := by
  let φ := Unitary.conjStarAlgAut ℂ _ V
  let D := diagR (filt n ∘ a)
  let G := spectral V a (filt n)
  have hg : G.PosSemidef := spectral_psd V ha (fun x _ => inv_nonneg.mpr (Real.sqrt_nonneg _))
  have h : (1 + (n : ℂ) • diagR a) * (D * D) = 1 := by
    ext i j
    by_cases hi : i = j
    · subst j
      have hi' : 0 ≤ a i := ha i
      have hs : (1 + n * a i) * ((√(1 + n * a i))⁻¹ * (√(1 + n * a i))⁻¹) = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt (by positivity), mul_inv_cancel₀ (by positivity)]
      simpa [D, diagR, filt, mul_assoc] using congrArg Complex.ofReal hs
    · simp [D, diagR, hi]
  have hi : (1 + (n : ℂ) • X) * (G * G) = 1 := by
    have ht := congrArg (fun Z => φ Z) h
    rw [map_mul, map_add, map_one, map_smul, map_mul, ← ex] at ht
    exact ht
  have heq : G * G = F * F := by
    calc
      _ = (F * F * (1 + (n : ℂ) • X)) * (G * G) := by rw [he, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, hi, Matrix.mul_one]
  exact (CFC.sqrt_unique heq hg.nonneg).symm.trans (CFC.sqrt_unique rfl hf.nonneg)

private noncomputable def form {I : Type} [Fintype I] (D : Matrix I I ℂ)
    (v w : I → ℂ) := (star v ⬝ᵥ (D *ᵥ w)).re

private noncomputable def mass {I : Type} [Fintype I] (v : I → ℂ) := (star v ⬝ᵥ v).re

private theorem spectral_form {I : Type} [Fintype I] [DecidableEq I]
    (V : Matrix.unitaryGroup I ℂ) (a : I → ℝ) (g : ℝ → ℝ) (v : I → ℂ) :
    let w := (V : Matrix I I ℂ)ᴴ *ᵥ v
    form (spectral V a g) v v = ∑ i, g (a i) * (star (w i) * w i).re := by
  let U : Matrix I I ℂ := V
  let w := Uᴴ *ᵥ v
  have e : star w = star v ᵥ* U := by
    rw [show w = Uᴴ *ᵥ v from rfl, star_mulVec, conjTranspose_conjTranspose]
  change (star v ⬝ᵥ ((U * diagR (g ∘ a) * Uᴴ) *ᵥ v)).re = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← e]
  change (star w ⬝ᵥ (diagR (g ∘ a) *ᵥ w)).re = _
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, diagR, mulVec_diagonal, mul_left_comm, Complex.re_ofReal_mul]
  rfl

private theorem integrate {I : Type} [Fintype I] [DecidableEq I]
    (V : Matrix.unitaryGroup I ℂ) {a : I → ℝ} (ha : ∀ i, 0 ≤ a i)
    {n : ℝ} (hn : 0 ≤ n) (v : I → ℂ) :
    let R := fun t => spectral V a (resol (scale n t))
    IntegrableOn (fun t => weight t * form (R t) v v) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), weight t * form (R t) v v) =
      π / 2 * form (spectral V a (filt n)) v v := by
  let w := (V : Matrix I I ℂ)ᴴ *ᵥ v
  let f := fun i (t : ℝ) => weight t * resol (scale n t) (a i) * (star (w i) * w i).re
  have hi (i) (_ : i ∈ Finset.univ) : IntegrableOn (f i) (Ioi 0) :=
    (mix hn (ha i)).1.mul_const _
  have he : (fun t => weight t * form (spectral V a (resol (scale n t))) v v) =
      (fun t => ∑ i, f i t) := by
    funext t
    simp only [spectral_form, Finset.mul_sum, f, w, mul_assoc]
  dsimp only
  rw [he, integral_finsetSum _ hi, spectral_form, Finset.mul_sum]
  refine ⟨integrable_finsetSum _ hi, Finset.sum_congr rfl fun i _ => ?_⟩
  rw [show f i = fun t => weight t * resol (scale n t) (a i) * (star (w i) * w i).re from rfl,
    integral_mul_const, (mix hn (ha i)).2, mul_assoc]

private noncomputable def pair {I : Type} [Fintype I] (u v : I → ℂ) :=
  (star u ⬝ᵥ v).re

private theorem symm_pair {I : Type} [Fintype I] (u v : I → ℂ) : pair u v = pair v u := by
  have h : star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
    rw [star_dotProduct, star_star, dotProduct_comm]
  rw [pair, pair, ← h, Complex.star_def, Complex.conj_re]

private theorem adj_pair {I : Type} [Fintype I] (M : Matrix I I ℂ) (u v : I → ℂ) :
    pair (M *ᵥ u) v = pair u (Mᴴ *ᵥ v) := by
  rw [pair, star_mulVec, ← dotProduct_mulVec]
  rfl

private theorem mass_nonneg {I : Type} [Fintype I] (v : I → ℂ) : 0 ≤ mass v :=
  (Complex.le_def.mp (dotProduct_star_self_nonneg v)).1

private theorem pair_le {I : Type} [Fintype I] (u v : I → ℂ) :
    2 * pair u v ≤ mass u + mass v := by
  have h := mass_nonneg (u - v)
  rw [mass, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    Complex.sub_re, Complex.sub_re, Complex.sub_re] at h
  change 0 ≤ pair u u - pair u v - (pair v u - pair v v) at h
  rw [symm_pair v u] at h
  change 2 * pair u v ≤ pair u u + pair v v
  linarith only [h]

private theorem symm_form {I : Type} [Fintype I] {M : Matrix I I ℂ} (hm : M.IsHermitian)
    (u v : I → ℂ) : form M u v = form M v u := by
  change pair u (M *ᵥ v) = pair v (M *ᵥ u)
  rw [symm_pair, adj_pair, hm.eq]

-- Polarize the two order bounds with opposite signs on u + v and u - v.
private theorem polar {I : Type} [Fintype I] {A B : Matrix I I ℂ} {β : ℝ}
    (hb : B.IsHermitian) (e : ∀ w, |form B w w| ≤ β * form A w w) (u v : I → ℂ) :
    2 * |form B u v| ≤ β * (form A u u + form A v v) := by
  have ep := abs_le.mp (e (u + v))
  have em := abs_le.mp (e (u - v))
  simp only [form, star_add, star_sub, mulVec_add, mulVec_sub, add_dotProduct,
    sub_dotProduct, dotProduct_add, dotProduct_sub, Complex.sub_re, Complex.add_re] at ep em
  have he := symm_form hb u v
  unfold form at he ⊢
  rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← abs_mul, abs_le]
  constructor <;> linarith only [ep.1, ep.2, em.1, em.2, he]

private theorem perturb {I : Type} [Fintype I] {A B K : Matrix I I ℂ} {β : ℝ}
    (hb : B.IsHermitian) (hp : ((β : ℂ) • A - B).PosSemidef)
    (hm : (B + (β : ℂ) • A).PosSemidef) (hk : K = A + Complex.I • B)
    (u v : I → ℂ) :
    2 * |form K u v - form A u v| ≤ β * (form A u u + form A v v) := by
  have e (w : I → ℂ) : |form B w w| ≤ β * form A w w := by
    have h := hp.re_dotProduct_nonneg w
    have k := hm.re_dotProduct_nonneg w
    simp only [RCLike.re_to_complex, sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub,
      dotProduct_add, dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.add_re,
      Complex.re_ofReal_mul] at h k
    unfold form
    exact abs_le.mpr ⟨by linarith only [k], sub_nonneg.mp h⟩
  have h := polar hb e u (Complex.I • v)
  have hi : form A (Complex.I • v) (Complex.I • v) = form A v v := by
    rw [form, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul,
      Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    rfl
  rw [hi] at h
  have he : form K u v - form A u v = form B u (Complex.I • v) := by
    rw [hk, form, form, form, add_mulVec, smul_mulVec, dotProduct_add, Complex.add_re,
      add_sub_cancel_left, mulVec_smul]
  rwa [he]

private theorem real_part {I : Type} [Fintype I] {A K : Matrix I I ℂ}
    (ha : A = (1 / 2 : ℂ) • (K + Kᴴ)) (v : I → ℂ) :
    form K v v = form A v v := by
  have he : form Kᴴ v v = form K v v := by
    change pair v (Kᴴ *ᵥ v) = pair v (K *ᵥ v)
    rw [← adj_pair, symm_pair]
  rw [ha]
  have h : form ((1 / 2 : ℂ) • (K + Kᴴ)) v v =
      1 / 2 * (form K v v + form Kᴴ v v) := by
    rw [form, smul_mulVec, add_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_add,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.re_ofReal_mul, Complex.add_re]
    rfl
  rw [h, he]
  ring

private theorem pair_add {I : Type} [Fintype I] (u v w : I → ℂ) :
    pair u (v + w) = pair u v + pair u w := by
  simp only [pair, dotProduct_add, Complex.add_re]

private theorem pair_scale {I : Type} [Fintype I] (u v : I → ℂ) (c : ℝ) :
    pair u ((c : ℂ) • v) = c * pair u v := by
  rw [pair, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rfl

-- For u = (1 + c²MᴴM)⁻¹v and y = cMu, we have v = u + cMᴴy.
private theorem normal_pair {I : Type} [Fintype I] [DecidableEq I]
    {M R : Matrix I I ℂ} {c : ℝ}
    (he : (1 + (c : ℂ) ^ 2 • (Mᴴ * M)) * R = 1) (v : I → ℂ) :
    let u := R *ᵥ v
    let y := (c : ℂ) • (M *ᵥ u)
    v = u + (c : ℂ) • (Mᴴ *ᵥ y) := by
  have h := congrArg (fun Z : Matrix I I ℂ => Z *ᵥ v) he
  simp only [one_mulVec, ← mulVec_mulVec, add_mulVec, smul_mulVec, sq, mul_smul] at h
  dsimp only
  rw [mulVec_smul]
  exact h.symm

private theorem adj_scale {I : Type} [Fintype I] (M : Matrix I I ℂ)
    (c : ℝ) (u v : I → ℂ) :
    pair u ((c : ℂ) • (Mᴴ *ᵥ v)) = pair v ((c : ℂ) • (M *ᵥ u)) := by
  rw [pair_scale, ← adj_pair, symm_pair, pair_scale]

-- The mass of v splits into four terms, two for each application of 2ab ≤ a² + b².
private theorem energy_bound {I : Type} [Fintype I] {A M : Matrix I I ℂ} {c : ℝ}
    (hr : ∀ w, form M w w = form A w w)
    {v u y : I → ℂ} (hy : y = (c : ℂ) • (M *ᵥ u))
    (hv : v = u + (c : ℂ) • (Mᴴ *ᵥ y)) :
    2 * c * (form A u u + form A y y) ≤ mass v := by
  let d := (c : ℂ) • (Mᴴ *ᵥ y)
  have e : pair u d = mass y := by
    unfold d
    rw [adj_scale, ← hy]
    rfl
  have hv' : mass v = mass u + mass y + (mass y + mass d) := by
    change pair v v = _
    rw [show v = u + d from hv, pair_add, symm_pair (u + d) u, pair_add, symm_pair (u + d) d,
      pair_add, symm_pair d u, e]
    rfl
  have hu : pair u y = c * form A u u := by
    rw [hy, pair_scale, ← hr]
    rfl
  have hd : pair y d = c * form A y y := by
    unfold d
    rw [adj_scale, pair_scale, ← hr]
    rfl
  rw [hv']
  linarith only [pair_le u y, pair_le y d, hu, hd]

-- Pair the two identities for v against the opposite solution.
-- The mixed terms cancel, leaving only forms involving K - A.
private theorem resolvent_difference {I : Type} [Fintype I] {K A : Matrix I I ℂ} {c : ℝ}
    {v w y u z : I → ℂ} (hy : y = (c : ℂ) • (K *ᵥ w))
    (hz : z = (c : ℂ) • (A *ᵥ u))
    (hw : v = w + (c : ℂ) • (Kᴴ *ᵥ y)) (hu : v = u + (c : ℂ) • (Aᴴ *ᵥ z)) :
    pair v w - pair v u = c * ((form A z w - form K z w) + (form A y u - form K y u)) := by
  have h₁ : pair v w = pair w u + c * form A z w := by
    rw [symm_pair, hu, pair_add, adj_scale, pair_scale]
    rfl
  have h₂ : pair v u = pair w u + c * form K y u := by
    rw [symm_pair, hw, pair_add, adj_scale, pair_scale, symm_pair u w]
    rfl
  have h₃ : c * form K z w = c * form A y u := by
    change c * pair z (K *ᵥ w) = c * pair y (A *ᵥ u)
    rw [← pair_scale, ← pair_scale, ← hy, ← hz, symm_pair]
  rw [h₁, h₂]
  linarith only [h₃]

private theorem normal_bound {I : Type} [Fintype I] [DecidableEq I]
    {K A R S : Matrix I I ℂ} {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β)
    (hr : ∀ w, form K w w = form A w w)
    (hp : ∀ u v, 2 * |form K u v - form A u v| ≤ β * (form A u u + form A v v))
    (hR : (1 + (c : ℂ) ^ 2 • (Kᴴ * K)) * R = 1)
    (hS : (1 + (c : ℂ) ^ 2 • (Aᴴ * A)) * S = 1) (v : I → ℂ) :
    |form R v v - form S v v| ≤ β / 2 * mass v := by
  let w := R *ᵥ v
  let u := S *ᵥ v
  let y := (c : ℂ) • (K *ᵥ w)
  let z := (c : ℂ) • (A *ᵥ u)
  have hw : v = w + (c : ℂ) • (Kᴴ *ᵥ y) := normal_pair hR v
  have hu : v = u + (c : ℂ) • (Aᴴ *ᵥ z) := normal_pair hS v
  have hk := energy_bound hr rfl hw
  have ha := energy_bound (A := A) (fun _ => rfl) rfl hu
  change |pair v w - pair v u| ≤ _
  rw [resolvent_difference rfl rfl hw hu, abs_mul, abs_of_nonneg hc]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hc).trans ?_
  rw [abs_sub_comm (form A z w), abs_sub_comm (form A y u)]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (hp z w) (hp y u)) hc,
    mul_le_mul_of_nonneg_left (add_le_add hk ha) hβ]

-- One diagonalization supplies both the resolvent family and its integral.
private theorem mixture {I : Type} [Fintype I] [DecidableEq I]
    {X F M : Matrix I I ℂ} (hx : X.PosSemidef) (hX : X * X = Mᴴ * M)
    {n : ℝ} (hn : 0 ≤ n) (hf : F.PosSemidef) (he : F * F * (1 + (n : ℂ) • X) = 1) :
    ∃ R : ℝ → Matrix I I ℂ, (∀ c : ℝ, (1 + (c : ℂ) ^ 2 • (Mᴴ * M)) * R c = 1) ∧
      ∀ v : I → ℂ, IntegrableOn (fun t => weight t * form (R (scale n t)) v v) (Ioi 0) ∧
        (∫ t in Ioi (0 : ℝ), weight t * form (R (scale n t)) v v) = π / 2 * form F v v := by
  let V := hx.1.eigenvectorUnitary
  let a := hx.1.eigenvalues
  have ex : X = Unitary.conjStarAlgAut ℂ _ V (diagR a) := hx.1.spectral_theorem
  have ha : ∀ i, 0 ≤ a i := hx.eigenvalues_nonneg
  refine ⟨fun c => spectral V a (resol c), normal_eq V a ex hX, fun v => ?_⟩
  have h := integrate V ha hn v
  rw [spectral_filt V ha ex hn hf he] at h
  exact h

private theorem average {f g : ℝ → ℝ} {u v b : ℝ}
    (hf : IntegrableOn (fun t => weight t * f t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), weight t * f t) = π / 2 * u)
    (hg : IntegrableOn (fun t => weight t * g t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), weight t * g t) = π / 2 * v)
    (h : ∀ t, 0 < t → |f t - g t| ≤ b) : |u - v| ≤ b := by
  have hw : IntegrableOn weight (Ioi 0) := integrable_inv_one_add_sq.integrableOn
  have e : (∫ t in Ioi (0 : ℝ), |weight t * f t - weight t * g t|) ≤
      ∫ t in Ioi (0 : ℝ), weight t * b := by
    refine integral_mono_ae (hf.1.sub hg.1).abs (hw.mul_const b) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : 0 ≤ weight t := by unfold weight; positivity
    rw [← mul_sub, abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (h t ht) hp
  have he : |∫ t in Ioi (0 : ℝ), weight t * f t - weight t * g t| ≤
      ∫ t in Ioi (0 : ℝ), weight t * b := (abs_integral_le_integral_abs).trans e
  have hi : (∫ t in Ioi (0 : ℝ), weight t) = π / 2 := by
    simp [weight, integral_Ioi_inv_one_add_sq]
  rw [integral_sub hf.1 hg.1, hf.2, hg.2, integral_mul_const, hi, ← mul_sub,
    abs_mul, abs_of_pos (by positivity)] at he
  exact le_of_mul_le_mul_left he (by positivity)

private theorem filter_bound {I : Type} [Fintype I] [DecidableEq I]
    {K A X F G : Matrix I I ℂ} {β n : ℝ} (hβ : 0 ≤ β) (hn : 0 ≤ n)
    (ha : A.PosSemidef) (hx : X.PosSemidef) (hX : X * X = Kᴴ * K)
    (hr : ∀ w, form K w w = form A w w)
    (hp : ∀ u v, 2 * |form K u v - form A u v| ≤ β * (form A u u + form A v v))
    (hf : F.PosSemidef) (he : F * F * (1 + (n : ℂ) • X) = 1)
    (hg : G.PosSemidef) (hk : G * G * (1 + (n : ℂ) • A) = 1) (v : I → ℂ) :
    |form (F - G) v v| ≤ β / 2 * mass v := by
  obtain ⟨R, hR, hr'⟩ := mixture hx hX hn hf he
  obtain ⟨S, hS, hs'⟩ := mixture ha (show A * A = Aᴴ * A by rw [ha.1.eq]) hn hg hk
  rw [form, sub_mulVec, dotProduct_sub, Complex.sub_re]
  refine average (f := fun t => form (R (scale n t)) v v)
    (g := fun t => form (S (scale n t)) v v) (hr' v) (hs' v) fun t ht => ?_
  exact normal_bound (by unfold scale; positivity) hβ hr hp (hR _) (hS _) v

-- Apply polarization a second time, now to the difference of the filters.
private theorem square_bound {I : Type} [Fintype I] [DecidableEq I] {D : Matrix I I ℂ}
    {b : ℝ} (hb : 0 ≤ b) (hd : D.IsHermitian) (h : ∀ v, |form D v v| ≤ b * mass v)
    (v : I → ℂ) : mass (D *ᵥ v) ≤ b ^ 2 * mass v := by
  let w := D *ᵥ v
  have bound (u : I → ℂ) : 2 * |form D w u| ≤ b * (mass w + mass u) := by
    have he (t : I → ℂ) : |form D t t| ≤ b * form (1 : Matrix I I ℂ) t t := by
      simpa only [form, mass, one_mulVec] using h t
    simpa only [form, mass, one_mulVec] using polar hd he w u
  rcases hb.eq_or_lt with he | hpos
  · have e := bound v
    rw [← he, zero_mul] at e
    change 2 * |mass w| ≤ 0 at e
    rw [← he, zero_pow (by norm_num : 2 ≠ 0), zero_mul]
    exact le_trans (le_abs_self _) (by linarith only [e])
  have e := bound ((b : ℂ) • v)
  have hv : mass ((b : ℂ) • v) = b ^ 2 * mass v := by
    rw [mass, star_smul, smul_dotProduct, dotProduct_smul, smul_smul, Complex.star_def,
      Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow, smul_eq_mul, Complex.re_ofReal_mul]
    rfl
  rw [hv, form, mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at e
  change 2 * |b * mass w| ≤ b * (mass w + b ^ 2 * mass v) at e
  rw [abs_of_nonneg (mul_nonneg hb (mass_nonneg w)), mul_left_comm] at e
  have em := le_of_mul_le_mul_left e hpos
  change mass w ≤ _
  linarith only [em]

private theorem ker_subset {I : Type} [Fintype I] {A B : Matrix I I ℂ} {β : ℝ}
    (hp : ((β : ℂ) • A - B).PosSemidef)
    (hm : (B + (β : ℂ) • A).PosSemidef) {v : I → ℂ} (h : A *ᵥ v = 0) :
    B *ᵥ v = 0 := by
  have e := hp.dotProduct_mulVec_nonneg v
  rw [sub_mulVec, smul_mulVec, h, smul_zero, zero_sub, dotProduct_neg,
    neg_nonneg] at e
  have f : (B + (β : ℂ) • A) *ᵥ v = 0 := by
    apply hm.dotProduct_mulVec_zero_iff.mp
    refine le_antisymm ?_ (hm.dotProduct_mulVec_nonneg v)
    rwa [add_mulVec, smul_mulVec, h, smul_zero, add_zero]
  rwa [add_mulVec, smul_mulVec, h, smul_zero, add_zero] at f

private theorem real_kernel {I : Type} [Fintype I] {A K : Matrix I I ℂ}
    (ha : A.PosSemidef) (he : A = (1 / 2 : ℂ) • (K + Kᴴ))
    {v : I → ℂ} (h : K *ᵥ v = 0) : A *ᵥ v = 0 := by
  apply ha.dotProduct_mulVec_zero_iff.mp
  rw [he, smul_mulVec, add_mulVec, h, zero_add, dotProduct_smul,
    dotProduct_mulVec, ← star_mulVec, h, star_zero, zero_dotProduct, smul_zero]

private theorem parts {I : Type} [Fintype I] (K : Matrix I I ℂ) :
    let A := (1 / 2 : ℂ) • (K + Kᴴ)
    let B := (1 / (2 * Complex.I)) • (K - Kᴴ)
    K = A + Complex.I • B := by
  dsimp only
  rw [smul_smul, show Complex.I * (1 / (2 * Complex.I)) = 1 / 2 by
    field_simp [Complex.I_ne_zero], ← smul_add]
  module

end S150Aux

open S150Aux

theorem S150 : QPCP.Statement.S150 := by
  intro N C U X F₁ F₂ β n hC _ K A B ha hp hm hβ hsmall _ hx hx₂ hf₁ he₁ hf₂ he₂
  have ha' : A = (1 / 2 : ℂ) • (K + Kᴴ) := rfl
  have hb : B.IsHermitian := by
    have h : ((β : ℂ) • A).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, ha.1.eq, Complex.star_def, Complex.conj_ofReal]
    simpa only [add_sub_cancel_right] using hm.1.sub h
  have hk : K = A + Complex.I • B := parts K
  constructor
  · have hX : X * X = Kᴴ * K := by
      have ec : Cᴴ * C = 1 := hC.1
      rw [hx₂, show K = C * (U - 1) from rfl, conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc Cᴴ, ec, Matrix.one_mul]
    have hle : β / 2 ≤ β / (2 * (1 - β)) := by
      apply div_le_div_of_nonneg_left hβ <;> linarith only [hsmall, hβ]
    have h : ∀ v, |form (F₁ - F₂) v v| ≤ β / 2 * mass v :=
      filter_bound (n := n) hβ (by positivity) ha hx hX (real_part ha')
        (perturb hb hp hm hk) hf₁ (by simpa using he₁) hf₂ (by simpa using he₂)
    have hb' : 0 ≤ β / 2 := by positivity
    have hs := square_bound hb' (hf₁.1.sub hf₂.1) h
    exact fun v => (hs v).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb' hle 2) (mass_nonneg v))
  · intro v
    have hab : A *ᵥ v = 0 → B *ᵥ v = 0 := ker_subset hp hm
    have h₁ : K *ᵥ v = 0 ↔ A *ᵥ v = 0 := by
      refine ⟨real_kernel ha ha', fun h => ?_⟩
      rw [hk, add_mulVec, h, smul_mulVec, hab h, smul_zero, add_zero]
    have h₂ : Kᴴ *ᵥ v = 0 ↔ A *ᵥ v = 0 := by
      refine ⟨real_kernel ha (by rw [conjTranspose_conjTranspose, add_comm]),
        fun h => ?_⟩
      rw [hk, conjTranspose_add, ha.1.eq, conjTranspose_smul, hb.eq,
        add_mulVec, h, smul_mulVec, hab h, smul_zero, add_zero]
    exact ⟨h₁.trans h₂.symm, h₁, hab⟩

end QPCP.Proof
