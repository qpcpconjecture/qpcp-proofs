import QPCP.Statements

namespace QPCP.Proof

open Finset Matrix MeasureTheory Classical
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

-- Continuation 35, Theorem 36.1, converse. The derivative of the
-- cutoff is a tent. Its Schur estimate follows by averaging pairs of
-- coordinate restrictions over translated unit intervals.
namespace S200Aux

private noncomputable def tent (x : ℝ) := max (1 - |x|) 0

private theorem cont : Continuous tent := by unfold tent; fun_prop

private noncomputable def ramp (x : ℝ) := ∫ t in (-1 : ℝ)..x, tent t

private noncomputable def slopeAt (x y : ℝ) :=
  ∫ t in (0 : ℝ)..1, tent (t * x - (t - 1) * y)

private theorem slope_eq (x y : ℝ) : ramp x - ramp y = (x - y) * slopeAt x y := by
  have he (t : ℝ) : t * x - (t - 1) * y = (x - y) * t + y := by ring
  simp only [ramp, slopeAt, he]
  rw [intervalIntegral.integral_interval_sub_left (cont.intervalIntegrable _ _)
    (cont.intervalIntegrable _ _), ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_add]
  simp

private theorem below {x : ℝ} (h : x ≤ -1) : ramp x = 0 := by
  rw [ramp, intervalIntegral.integral_symm]
  have he : ∫ t in x..(-1 : ℝ), tent t = ∫ _t in x..(-1 : ℝ), (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le h] at ht
    exact max_eq_right (by linarith [ht.2, neg_le_abs t] : 1 - |t| ≤ 0)
  rw [he]
  simp

private theorem above {x : ℝ} (h : 1 ≤ x) : ramp x = 1 := by
  have hi (a b : ℝ) : IntervalIntegrable tent volume a b := cont.intervalIntegrable _ _
  have l : ∫ t in (-1 : ℝ)..0, tent t = ∫ t in (-1 : ℝ)..0, (1 + t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at ht
    rw [tent, abs_of_nonpos ht.2, sub_neg_eq_add, max_eq_left (by linarith [ht.1])]
  have r : ∫ t in (0 : ℝ)..1, tent t = ∫ t in (0 : ℝ)..1, (1 - t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [tent, abs_of_nonneg ht.1, max_eq_left (sub_nonneg.mpr ht.2)]
  have z : ∫ t in (1 : ℝ)..x, tent t = ∫ _t in (1 : ℝ)..x, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le h] at ht
    exact max_eq_right (by linarith [ht.1, le_abs_self t] : 1 - |t| ≤ 0)
  have hid (a b : ℝ) : IntervalIntegrable (fun t => t) volume a b :=
    (show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _
  rw [ramp, ← intervalIntegral.integral_add_adjacent_intervals (hi _ 1) (hi _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi _ 0) (hi _ _), l, r, z,
    intervalIntegral.integral_add intervalIntegrable_const (hid _ _),
    intervalIntegral.integral_sub intervalIntegrable_const (hid _ _)]
  norm_num [integral_id]

private noncomputable def win (a : ℝ) := Set.Icc a (a + 1)

private theorem overlap (a b : ℝ) :
    volume.real (win a ∩ win b) = tent (a - b) := by
  rw [win, win, Set.Icc_inter_Icc, Real.volume_real_Icc, tent]
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left (by linarith : a + 1 ≤ b + 1),
      abs_of_nonpos (sub_nonpos.mpr h)]
    congr 1
    ring
  · rw [max_eq_left h, min_eq_right (by linarith : b + 1 ≤ a + 1),
      abs_of_nonneg (sub_nonneg.mpr h)]
    congr 1
    ring

private noncomputable def mass {I : Type} [Fintype I] (v : I → ℂ) := (star v ⬝ᵥ v).re

private noncomputable def form {I : Type} [Fintype I] (D : Matrix I I ℂ) (v w : I → ℂ) :=
  (star v ⬝ᵥ (D *ᵥ w)).re

private def bounded {I : Type} [Fintype I] (D : Matrix I I ℂ) (K : ℝ) : Prop :=
  ∀ v w, 2 * form D v w ≤ K * (mass v + mass w)

private noncomputable def mask {I : Type} (p : I → ℝ) (v : I → ℂ) (t : ℝ) (i : I) :=
  if t ∈ win (p i) then v i else 0

private noncomputable def entry {I : Type} (D : Matrix I I ℂ) (v w : I → ℂ) (ij : I × I) :=
  (star (v ij.1) * (D ij.1 ij.2 * w ij.2)).re

private theorem expand {I : Type} [Fintype I] (D : Matrix I I ℂ) (v w : I → ℂ) :
    form D v w = ∑ ij : I × I, entry D v w ij := by
  simp only [form, dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, Complex.re_sum,
    Fintype.sum_prod_type, entry]

private theorem box (a b r : ℝ) :
    Integrable ((win a ∩ win b).indicator (fun _ => r)) volume ∧
    (∫ t, (win a ∩ win b).indicator (fun _ => r) t) = tent (a - b) * r := by
  have hm : MeasurableSet (win a ∩ win b) := measurableSet_Icc.inter measurableSet_Icc
  constructor
  · have hi : IntegrableOn (fun _ => r) (win a) volume := continuous_const.integrableOn_Icc
    exact (hi.mono_set Set.inter_subset_left).integrable_indicator hm
  · rw [integral_indicator_const r hm, overlap, smul_eq_mul]

private theorem avg_mass {I : Type} [Fintype I] (p : I → ℝ) (v : I → ℂ) :
    Integrable (fun t => mass (mask p v t)) volume ∧
      (∫ t, mass (mask p v t)) = mass v := by
  let f := fun i => (win (p i) ∩ win (p i)).indicator (fun _ => (star (v i) * v i).re)
  have eq : (fun t => mass (mask p v t)) = fun t => ∑ i, f i t := by
    funext t
    rw [mass, dotProduct, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : t ∈ win (p i) <;> simp [mask, f, h]
  have hi : ∀ i ∈ univ, Integrable (f i) volume := fun i _ => (box _ _ _).1
  change Integrable (fun t => mass (mask p v t)) volume ∧
    (∫ t, (fun t => mass (mask p v t)) t) = mass v
  rw [eq, integral_finsetSum _ hi, mass, dotProduct, Complex.re_sum]
  refine ⟨integrable_finsetSum _ hi, sum_congr rfl fun i _ => ?_⟩
  simp only [f, (box _ _ _).2, Pi.star_apply]
  simp [tent]

private noncomputable def mult {I : Type} (k : I → I → ℝ) (D : Matrix I I ℂ) :=
  Matrix.of fun i j => (k i j : ℂ) * D i j

private theorem expand_mult {I : Type} [Fintype I] (k : I → I → ℝ) (D : Matrix I I ℂ)
    (v w : I → ℂ) :
    form (mult k D) v w = ∑ ij : I × I, k ij.1 ij.2 * entry D v w ij := by
  rw [expand]
  refine sum_congr rfl fun ij _ => ?_
  rw [entry, entry, mult, of_apply, mul_assoc, mul_left_comm, Complex.re_ofReal_mul]

private theorem avg_pair {I : Type} [Fintype I] (D : Matrix I I ℂ) (p q : I → ℝ)
    (v w : I → ℂ) :
    Integrable (fun t => form D (mask p v t) (mask q w t)) volume ∧
      (∫ t, form D (mask p v t) (mask q w t)) =
        form (mult (fun i j => tent (p i - q j)) D) v w := by
  let f := fun ij : I × I =>
    (win (p ij.1) ∩ win (q ij.2)).indicator (fun _ => entry D v w ij)
  have eq : (fun t => form D (mask p v t) (mask q w t)) = fun t => ∑ ij, f ij t := by
    funext t
    rw [expand]
    refine sum_congr rfl fun ij _ => ?_
    by_cases a : t ∈ win (p ij.1) <;> by_cases b : t ∈ win (q ij.2) <;>
      simp [f, entry, mask, a, b]
  have hi : ∀ ij ∈ univ, Integrable (f ij) volume := fun _ _ => (box _ _ _).1
  rw [eq, integral_finsetSum _ hi, expand_mult]
  exact ⟨integrable_finsetSum _ hi, sum_congr rfl fun ij _ => (box _ _ _).2⟩

private theorem tent_bound {I : Type} [Fintype I] {D : Matrix I I ℂ} {K : ℝ}
    (h : bounded D K) (p q : I → ℝ) :
    bounded (mult (fun i j => tent (p i - q j)) D) K := by
  intro v w
  have hl := avg_mass p v
  have hr := avg_mass q w
  have hf := avg_pair D p q v w
  have e := integral_mono (hf.1.const_mul 2) ((hl.1.add hr.1).const_mul K)
    (fun t => h (mask p v t) (mask q w t))
  simp only [Pi.add_apply] at e
  rw [integral_const_mul, integral_const_mul, integral_add hl.1 hr.1, hf.2, hl.2, hr.2] at e
  exact e

private theorem slope_bound {I : Type} [Fintype I] {D : Matrix I I ℂ} {K : ℝ}
    (h : bounded D K) (a : I → ℝ) :
    bounded (mult (fun i j => slopeAt (a i) (a j)) D) K := by
  intro v w
  let f := fun ij : I × I => fun t : ℝ =>
    tent (t * a ij.1 - (t - 1) * a ij.2) * entry D v w ij
  have hc (ij) : Continuous (f ij) :=
    (cont.comp (show Continuous fun t : ℝ => t * a ij.1 - (t - 1) * a ij.2 by fun_prop)).mul
      continuous_const
  have hi : IntervalIntegrable (fun t => 2 * ∑ ij, f ij t) volume 0 1 :=
    (continuous_const.mul (continuous_finsetSum _ fun ij _ => hc ij)).intervalIntegrable _ _
  have he : (∫ t in (0 : ℝ)..1, 2 * ∑ ij, f ij t) ≤
      ∫ _t in (0 : ℝ)..1, K * (mass v + mass w) := by
    refine intervalIntegral.integral_mono_on zero_le_one hi intervalIntegrable_const fun t _ => ?_
    have ht := tent_bound h (fun i => t * a i) (fun j => (t - 1) * a j) v w
    rw [expand_mult] at ht
    exact ht
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    (fun ij _ => (hc ij).intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero,
    one_smul] at he
  rw [expand_mult]
  simpa only [f, slopeAt, intervalIntegral.integral_mul_const] using he

private noncomputable def dc {I : Type} [Fintype I] (A B : Matrix I I ℂ) :=
  A * (A * B - B * A) - (A * B - B * A) * A

private theorem dc_herm {I : Type} [Fintype I] {A B : Matrix I I ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) : (dc A B).IsHermitian := by
  have h : (A * B - B * A)ᴴ = -(A * B - B * A) := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, ha.eq, hb.eq, neg_sub]
  rw [IsHermitian, dc, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, h, ha.eq,
    Matrix.neg_mul, Matrix.mul_neg, neg_sub_neg]

private theorem from_norm {I : Type} [Fintype I] {D : Matrix I I ℂ} {K : ℝ}
    (hk : 0 ≤ K) (h : ∀ v, mass (D *ᵥ v) ≤ K ^ 2 * mass v) : bounded D K := by
  let V := fun v : I → ℂ => (WithLp.toLp 2 v : EuclideanSpace ℂ I)
  have mv (v) : mass v = ‖V v‖ ^ 2 := by
    unfold V
    rw [mass, @norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    rfl
  intro v w
  have hl : ‖V (D *ᵥ w)‖ ≤ K * ‖V w‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, ← mv, ← mv]
    exact h w
  have hf : form D v w ≤ ‖V v‖ * ‖V (D *ᵥ w)‖ := by
    have hu := norm_inner_le_norm (𝕜 := ℂ) (V v) (V (D *ᵥ w))
    unfold V at hu
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at hu
    exact (Complex.re_le_norm _).trans hu
  rw [mv, mv]
  linear_combination 2 * hf + 2 * ‖V v‖ * hl + K * sq_nonneg (‖V v‖ - ‖V w‖)

private theorem of_form {I : Type} [Fintype I] {H : Matrix I I ℂ}
    (hh : H.IsHermitian) (h : ∀ v, 0 ≤ form H v v) : H.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hh fun v => Complex.le_def.mpr ⟨h v, ?_⟩
  rw [Complex.zero_im, eq_comm, Complex.im_eq_zero_iff_isSelfAdjoint]
  exact hh.star_dotProduct_mulVec_comm v v

private theorem rotate {I : Type} [Fintype I] [DecidableEq I] {D : Matrix I I ℂ} {K : ℝ}
    (h : bounded D K) (U : Matrix.unitaryGroup I ℂ) :
    bounded (Unitary.conjStarAlgAut ℂ _ U D) K := by
  have eq (v) : mass (star (U : Matrix I I ℂ) *ᵥ v) = mass v := by
    rw [mass, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
      ← star_eq_conjTranspose, star_star,
      show (U : Matrix I I ℂ) * star (U : Matrix I I ℂ) = 1 from U.property.2, one_mulVec]
    rfl
  intro v w
  have he := h (star (U : Matrix I I ℂ) *ᵥ v) (star (U : Matrix I I ℂ) *ᵥ w)
  rw [eq, eq, form, star_mulVec, ← dotProduct_mulVec, ← star_eq_conjTranspose,
    star_star, mulVec_mulVec, mulVec_mulVec] at he
  exact he

private theorem lower_dc {I : Type} [Fintype I] [DecidableEq I]
    {D : Matrix I I ℂ} {K : ℝ} (hd : D.IsHermitian) (h : bounded D K) :
    0 ≤ D + K • 1 := by
  apply nonneg_iff_posSemidef.mpr
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  refine of_form (hd.add ?_) fun v => ?_
  · simp [IsHermitian]
  · have hv := h v (-v)
    simp only [form, mass, mulVec_neg, dotProduct_neg, star_neg, neg_dotProduct,
      neg_neg, Complex.neg_re] at hv
    simp only [form, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, Complex.add_re, RCLike.ofReal_eq_complex_ofReal,
      Complex.re_ofReal_mul]
    linarith only [hv]

private noncomputable def diagR {I : Type} [DecidableEq I] (a : I → ℝ) :=
  diagonal (fun i => (a i : ℂ))

private theorem diag_herm {I : Type} [DecidableEq I] (a : I → ℝ) :
    (diagR a).IsHermitian := by
  rw [diagR, isHermitian_diagonal_iff]
  intro i
  simp [IsSelfAdjoint]

private theorem dc_apply {I : Type} [Fintype I] [DecidableEq I] (a : I → ℝ)
    (B : Matrix I I ℂ) (i j : I) :
    dc (diagR a) B i j = ((a i : ℂ) - a j) ^ 2 * B i j := by
  simp only [dc, diagR, Matrix.sub_apply, diagonal_mul, mul_diagonal]
  ring

private noncomputable def arg (x h a : ℝ) := 1 - 4 / h * (a - x)

private theorem dc_bound {I : Type} [Fintype I] [DecidableEq I] (a : I → ℝ)
    (B : Matrix I I ℂ) (x h : ℝ) {K : ℝ} (hd : bounded (dc (diagR a) B) K) :
    bounded (dc (diagR (fun i => ramp (arg x h (a i)))) B) ((4 / h) ^ 2 * K) := by
  let b := fun i => arg x h (a i)
  let k := fun i j => slopeAt (b i) (b j)
  have e : dc (diagR (fun i => ramp (arg x h (a i)))) B =
      (((4 / h) ^ 2 : ℝ) : ℂ) • mult k (mult k (dc (diagR a) B)) := by
    ext i j
    rw [dc_apply, Matrix.smul_apply, smul_eq_mul, mult, of_apply, mult, of_apply, dc_apply,
      ← Complex.ofReal_sub, slope_eq]
    simp only [b, k, arg, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  rw [e]
  intro v w
  have he := slope_bound (slope_bound hd b) b v w
  rw [form, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
    mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

private theorem proj_psd {I : Type} [Fintype I] [DecidableEq I] {P : Matrix I I ℂ}
    (hp : IsStarProjection P) : P.PosSemidef := by
  have e := posSemidef_conjTranspose_mul_self P
  rwa [show Pᴴ = P from hp.isSelfAdjoint, show P * P = P from hp.isIdempotentElem] at e

private theorem pin {I : Type} [Fintype I] [DecidableEq I]
    {P : Matrix I I ℂ} (a : I → ℝ) {x h : ℝ} (hh : 0 < h) (hp : P.PosSemidef)
    (hx : ((x : ℂ) • P - diagR a * P).PosSemidef) :
    diagR (fun i => ramp (arg x h (a i))) * P = P := by
  ext i j
  rw [diagR, diagonal_mul]
  by_cases hi : a i ≤ x
  · have hl : 1 ≤ arg x h (a i) := by
      rw [arg, le_sub_iff_add_le, add_le_iff_nonpos_right]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hi)
    rw [above hl, Complex.ofReal_one, one_mul]
  have h₁ := Complex.le_def.mp (show 0 ≤ P i i from hp.diag_nonneg)
  have h₂ := (Complex.le_def.mp (show 0 ≤ ((x : ℂ) • P - diagR a * P) i i from hx.diag_nonneg)).1
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, diagR, diagonal_mul, Complex.sub_re,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h₂
  have h₀ : P i i = 0 := by
    refine Complex.ext (le_antisymm ?_ h₁.1) h₁.2.symm
    exact le_of_not_gt fun hpos => (not_lt_of_ge h₂) (sub_neg.mpr (mul_lt_mul_of_pos_right
      (lt_of_not_ge hi) hpos))
  have hv : P *ᵥ Pi.single i 1 = 0 := by
    apply hp.dotProduct_mulVec_zero_iff.mp
    simp [Matrix.col, h₀]
  have hij : P i j = 0 := by
    have hji : P j i = 0 := by simpa [mulVec_single_one, Matrix.col] using congrFun hv j
    rw [← hp.1.eq, conjTranspose_apply, hji, star_zero]
  rw [hij, mul_zero]

private theorem cap {I : Type} [Fintype I] [DecidableEq I] (a : I → ℝ) (x : ℝ)
    {h : ℝ} (hh : 0 < h) :
    let F := diagR (fun i => ramp (arg x h (a i)))
    (((x + h / 2 : ℝ) : ℂ) • (F * F) - F * diagR a * F).PosSemidef := by
  let f := fun i => ramp (arg x h (a i))
  have e : ((↑(x + h / 2 : ℝ) : ℂ) • (diagR f * diagR f) - diagR f * diagR a * diagR f) =
      diagR (fun i => (x + h / 2 - a i) * (f i) ^ 2) := by
    ext i j
    by_cases he : i = j
    · subst j
      simp [diagR]
      ring
    · simp [diagR, he]
  change (((↑(x + h / 2 : ℝ) : ℂ) • (diagR f * diagR f) - diagR f * diagR a * diagR f)).PosSemidef
  rw [e, diagR, posSemidef_diagonal_iff]
  intro i
  apply Complex.zero_le_real.mpr
  by_cases hi : a i ≤ x + h / 2
  · exact mul_nonneg (sub_nonneg.mpr hi) (sq_nonneg _)
  have hl : arg x h (a i) ≤ -1 := by
    rw [arg, div_mul_eq_mul_div, sub_le_iff_le_add', ← sub_le_iff_le_add, le_div_iff₀ hh]
    linarith only [hi]
  simp [f, below hl]

private theorem rot_psd {I : Type} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℂ} (hm : M.PosSemidef) (U : Matrix.unitaryGroup I ℂ) :
    (Unitary.conjStarAlgAut ℂ _ U M).PosSemidef :=
  hm.mul_mul_conjTranspose_same (U : Matrix I I ℂ)

private theorem cutoff {I : Type} [Fintype I] [DecidableEq I] {A B P : Matrix I I ℂ}
    {x h K : ℝ} (ha : A.IsHermitian) (hp : P.PosSemidef)
    (hx : ((x : ℂ) • P - A * P).PosSemidef)
    (hh : 0 < h) (hd : bounded (dc A B) K) :
    ∃ F : Matrix I I ℂ, F.IsHermitian ∧ F * P = P ∧
      0 ≤ (x + h / 2) • (F * F) - F * A * F ∧ bounded (dc F B) ((4 / h) ^ 2 * K) := by
  let U := ha.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℂ _ (star U)
  let a := ha.eigenvalues
  let f := fun i => ramp (arg x h (a i))
  have ea : φ A = diagR a := ha.conjStarAlgAut_star_eigenvectorUnitary
  have ex : ((x : ℂ) • φ P - diagR a * φ P).PosSemidef := by
    rw [← ea, ← map_mul, ← map_smul, ← map_sub]
    exact rot_psd hx _
  have ed : bounded (dc (diagR a) (φ B)) K := by
    rw [← ea]
    simpa only [dc, map_mul, map_sub] using rotate hd (star U)
  refine ⟨φ.symm (diagR f), ?_, ?_, ?_, ?_⟩
  · rw [IsHermitian, ← star_eq_conjTranspose, ← map_star, star_eq_conjTranspose,
      (diag_herm f).eq]
  · apply φ.injective
    change φ (φ.symm (diagR f) * P) = φ P
    rw [map_mul, φ.apply_symm_apply]
    exact pin a hh (rot_psd hp _) ex
  · rw [RCLike.real_smul_eq_coe_smul (K := ℂ), nonneg_iff_posSemidef]
    have hc : (φ.symm ((↑(x + h / 2 : ℝ) : ℂ) • (diagR f * diagR f) -
        diagR f * diagR a * diagR f)).PosSemidef := by
      unfold φ
      rw [Unitary.conjStarAlgAut_symm]
      exact rot_psd (cap a x hh) _
    rwa [map_sub, map_smul, map_mul, map_mul, map_mul, ← ea, φ.symm_apply_apply] at hc
  · have hc : bounded (φ.symm (dc (diagR f) (φ B))) ((4 / h) ^ 2 * K) := by
      unfold φ
      rw [Unitary.conjStarAlgAut_symm]
      exact rotate (dc_bound a _ x h ed) _
    simpa only [dc, map_sub, map_mul, φ.symm_apply_apply] using hc

-- Evaluate the anticommutator on each eigenvector of T.
private theorem upper {I : Type} [Fintype I] [DecidableEq I] {T C : Matrix I I ℂ}
    {h k : ℝ} (hh : 0 < h) (ht : T.PosSemidef) (hc : C.PosSemidef)
    (hle : 0 ≤ k • (1 : Matrix I I ℂ) - (h • T + (C * T + T * C))) :
    T ≤ (k / h) • 1 := by
  rw [← Algebra.algebraMap_eq_smul_one]
  apply le_algebraMap_of_spectrum_le _ ht.1.isSelfAdjoint
  rw [ht.1.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  let u := ht.1.eigenvectorBasis i
  let v := u.ofLp
  let r := ht.1.eigenvalues i
  have hr : 0 ≤ r := ht.eigenvalues_nonneg i
  have he : T *ᵥ v = (r : ℂ) • v :=
    (ht.1.mulVec_eigenvectorBasis i).trans (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _)
  have hn : star v ⬝ᵥ v = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct u u]
    exact inner_self_eq_one_of_norm_eq_one (ht.1.eigenvectorBasis.norm_eq_one i)
  have hl : (star v) ᵥ* T = (r : ℂ) • star v := by
    conv => lhs; rw [← ht.1.eq, ← star_mulVec, he, star_smul, Complex.star_def, Complex.conj_ofReal]
  have e := (nonneg_iff_posSemidef.mp hle).re_dotProduct_nonneg v
  rw [sub_mulVec, smul_mulVec, one_mulVec, add_mulVec, smul_mulVec, add_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec, he, mulVec_smul, dotProduct_sub, dotProduct_add,
    dotProduct_add, dotProduct_mulVec (star v) T, hl, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, hn] at e
  simp only [RCLike.re_to_complex, Complex.real_smul, smul_eq_mul, mul_one, Complex.sub_re,
    Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul] at e
  apply (le_div_iff₀ hh).mpr
  change r * h ≤ k
  linarith only [e, mul_nonneg hr (show 0 ≤ (star v ⬝ᵥ (C *ᵥ v)).re from hc.re_dotProduct_nonneg v)]

private theorem sandwich {I : Type} [Fintype I] [DecidableEq I] {A F : Matrix I I ℂ}
    (hf : F.IsHermitian) (ha : 0 ≤ A) : 0 ≤ F * A * F := by
  simpa only [hf.eq] using ((nonneg_iff_posSemidef.mp ha).conjTranspose_mul_mul_same F).nonneg

private theorem scale {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}
    {c : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ A) : 0 ≤ c • A :=
  ((nonneg_iff_posSemidef.mp ha).smul hc).nonneg

-- Localize the energy inequality with F. The error is a single double commutator.
private theorem localized {I : Type} [Fintype I] [DecidableEq I]
    {A B F : Matrix I I ℂ} {x z E k h : ℝ} (hf : F.IsHermitian) (hb : B.IsHermitian)
    (he : 0 ≤ A + B - E • 1) (hx : 0 ≤ (x + h / 2) • (F * F) - F * A * F)
    (hz : x + z ≤ E - h) (hd : bounded (dc F B) k) :
    0 ≤ k • (1 : Matrix I I ℂ) + (F * F * B + B * (F * F)) - (h + 2 * z) • (F * F) := by
  have hf₂ : 0 ≤ F * F := by
    simpa only [hf.eq] using (posSemidef_conjTranspose_mul_self F).nonneg
  have e := add_nonneg (lower_dc (dc_herm hf hb) hd) (add_nonneg
    (scale (by norm_num : (0 : ℝ) ≤ 2) (add_nonneg (sandwich hf he) hx))
    (scale (show 0 ≤ 2 * (E - h - x - z) by linarith only [hz]) hf₂))
  convert e using 1
  simp only [dc, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
  module

-- Compression to Q leaves the anticommutator with the positive slack zQ - BQ.
private theorem compress {I : Type} [Fintype I] [DecidableEq I]
    {W B Q : Matrix I I ℂ} {k h z : ℝ}
    (hk : 0 ≤ k) (hq : IsStarProjection Q) (hbq : B * Q = Q * B)
    (hl : 0 ≤ k • (1 : Matrix I I ℂ) + (W * B + B * W) - (h + 2 * z) • W) :
    let T := Q * W * Q
    let C := z • Q - B * Q
    0 ≤ k • (1 : Matrix I I ℂ) - (h • T + (C * T + T * C)) := by
  have eq : Q * Q = Q := hq.isIdempotentElem
  have e := add_nonneg (sandwich (proj_psd hq).1 hl) (scale hk (proj_psd hq.one_sub).nonneg)
  dsimp only
  convert e using 1
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc,
    show ∀ M : Matrix I I ℂ, Q * (Q * M) = Q * M from fun M => by rw [← Matrix.mul_assoc, eq],
    eq, show ∀ M : Matrix I I ℂ, Q * (B * M) = B * (Q * M) from
      fun M => by rw [← Matrix.mul_assoc, ← hbq, Matrix.mul_assoc], smul_sub]
  module

private theorem gram_le {I : Type} [Fintype I] [DecidableEq I] {P F : Matrix I I ℂ}
    (hp : IsStarProjection P) (hf : F.IsHermitian) (hfp : F * P = P) :
    0 ≤ F * F - P := by
  have e := congrArg Matrix.conjTranspose hfp
  have hP := (proj_psd hp).1.eq
  rw [conjTranspose_mul, hf.eq, hP] at e
  have t := (posSemidef_conjTranspose_mul_self (F - P)).nonneg
  rwa [conjTranspose_sub, hf.eq, hP, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    hfp, e, show P * P = P from hp.isIdempotentElem, sub_self, sub_zero] at t

end S200Aux

open S200Aux

theorem S200 : QPCP.Statement.S200 := by
  intro ι _ _ A B P Q E K x z h ha hb hE hk hA _ hp hq _ hbq hxp hzq hh hxz v
  have he : 0 ≤ A + B - E • 1 := by
    rw [nonneg_iff_posSemidef, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    refine of_form ((ha.add hb).sub ?_) fun w => ?_
    · simp [IsHermitian]
    · rw [form, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, Complex.sub_re, RCLike.ofReal_eq_complex_ofReal, Complex.re_ofReal_mul]
      exact sub_nonneg.mpr (hE w)
  obtain ⟨F, hf, hfp, hx, hd⟩ := cutoff ha (proj_psd hp) hxp hh
    (from_norm (D := dc A B) hk hA)
  let k := (4 / h) ^ 2 * K
  have hq' := (proj_psd hq).1
  have hc : (z • Q - B * Q).PosSemidef := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact hzq
  have hf₂ : 0 ≤ F * F := by
    simpa only [hf.eq] using (posSemidef_conjTranspose_mul_self F).nonneg
  have hu : Q * (F * F) * Q ≤ (k / h) • 1 :=
    upper hh (nonneg_iff_posSemidef.mp (sandwich hq' hf₂)) hc
      (compress (by unfold k; positivity) hq hbq (localized hf hb he hx hxz hd))
  have hpq : Q * P * Q ≤ Q * (F * F) * Q := by
    have e := sandwich hq' (gram_le hp hf hfp)
    rwa [Matrix.mul_sub, Matrix.sub_mul, sub_nonneg] at e
  have hv := (nonneg_iff_posSemidef.mp (sub_nonneg.mpr (hpq.trans hu))).re_dotProduct_nonneg v
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, Complex.real_smul,
    RCLike.re_to_complex, Complex.sub_re, Complex.re_ofReal_mul, sub_nonneg] at hv
  have g : (P * Q)ᴴ * (P * Q) = Q * P * Q := by
    rw [conjTranspose_mul, hq'.eq, (proj_psd hp).1.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc P, show P * P = P from hp.isIdempotentElem, Matrix.mul_assoc]
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, g,
    show 16 * K / h ^ 3 = k / h by unfold k; field_simp; ring]
  exact hv

end QPCP.Proof
