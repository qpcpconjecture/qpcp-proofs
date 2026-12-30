import QPCP.Statements

namespace QPCP.Proof

open Matrix
open scoped ComplexOrder MatrixOrder InnerProductSpace

-- Consolidated report after Continuation 49, P 57. Realize the minimum
-- over the common subspace and compare a phased sum and difference.
namespace S148Aux

private noncomputable def mass {ι : Type} [Fintype ι] (x : ι → ℂ) := (star x ⬝ᵥ x).re

private theorem projection_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hp : IsStarProjection P) (x : ι → ℂ) :
    mass (P *ᵥ x) ≤ mass x := by
  have h := (Complex.le_def.mp (hp.one_sub.nonneg.posSemidef.dotProduct_mulVec_nonneg x)).1
  rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re, Complex.zero_re, sub_nonneg] at h
  rw [mass, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    show Pᴴ = P from hp.isSelfAdjoint, show P * P = P from hp.isIdempotentElem]
  exact h

private theorem realize {ι : Type} [Fintype ι] [DecidableEq ι]
    {B P : Matrix ι ι ℂ} (hp : IsStarProjection P)
    (hk : ∀ v, Bᴴ *ᵥ v = 0 → P *ᵥ v = v) (y : ι → ℂ) :
    ∃ z, B *ᵥ z = P *ᵥ y - y := by
  have mem : (WithLp.toLp 2 (P *ᵥ y - y) : EuclideanSpace ℂ ι) ∈
      (LinearMap.ker (Bᴴ).toEuclideanLin)ᗮ := by
    intro u hu
    have eq := hk u.ofLp (congrArg WithLp.ofLp (LinearMap.mem_ker.mp hu))
    have h : star (P *ᵥ u.ofLp) ⬝ᵥ y = star u.ofLp ⬝ᵥ y := by rw [eq]
    rw [star_mulVec, ← dotProduct_mulVec, show Pᴴ = P from hp.isSelfAdjoint] at h
    change ⟪WithLp.toLp 2 u.ofLp, WithLp.toLp 2 (P *ᵥ y - y)⟫_ℂ = 0
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, dotProduct_sub, h, sub_self]
  rw [LinearMap.orthogonal_ker, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_adjoint] at mem
  obtain ⟨z, hz⟩ := mem
  exact ⟨z.ofLp, congrArg WithLp.ofLp hz⟩

private theorem phase (z : ℂ) : ∃ a : ℂ, ‖a‖ = 1 ∧ star a * z = (‖z‖ : ℂ) := by
  by_cases h : z = 0
  · exact ⟨1, norm_one, by simp [h]⟩
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  refine ⟨z / ‖z‖, ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h)]
  rw [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul',
    sq, mul_div_cancel_right₀ _ hn]

private theorem mass_add {ι : Type} [Fintype ι] (x y : ι → ℂ) :
    mass (x + y) = mass x + mass y + 2 * (star x ⬝ᵥ y).re := by
  rw [mass, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
    star_dotProduct y x, Complex.star_def, Complex.add_re, Complex.add_re, Complex.add_re,
    Complex.conj_re, mass, mass]
  ring

private theorem mass_sub {ι : Type} [Fintype ι] (x y : ι → ℂ) :
    mass (x - y) = mass x + mass y - 2 * (star x ⬝ᵥ y).re := by
  rw [sub_eq_add_neg, mass_add, dotProduct_neg, Complex.neg_re, mul_neg, ← sub_eq_add_neg,
    mass, mass, star_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  rfl

private theorem mass_phase {ι : Type} [Fintype ι] {a : ℂ} (ha : ‖a‖ = 1) (x : ι → ℂ) :
    mass (a • x) = mass x := by
  rw [mass, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, Complex.star_def, Complex.conj_mul', ha, Complex.ofReal_one, one_pow, one_mul]
  rfl

-- Clear the positive denominators. The difference factors as
-- (1 - x y)(1 - x)(1 - y), so no hyperbolic functions are needed.
private theorem power_step {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hx' : x ≤ 1) (hy' : y ≤ 1) :
    (1 - x * y) / (1 + x * y) ≤ (1 - x) / (1 + x) + (1 - y) / (1 + y) := by
  have h : 0 ≤ (1 - x * y) * ((1 - x) * (1 - y)) :=
    mul_nonneg (sub_nonneg.mpr ((mul_le_of_le_one_right hx.le hy').trans hx'))
      (mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy'))
  rw [div_add_div _ _ (by positivity : 1 + x ≠ 0) (by positivity : 1 + y ≠ 0),
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]

private theorem powers (δ : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1) (s : ℕ) :
    (1 - δ ^ (2 * s)) / (1 + δ ^ (2 * s)) ≤ s * ((1 - δ ^ 2) / (1 + δ ^ 2)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ, pow_add, Nat.cast_succ, add_mul, one_mul]
    exact (power_step (by positivity) (by positivity) (pow_le_one₀ hd.le hd')
      (pow_le_one₀ hd.le hd')).trans (add_le_add_left ih _)

private theorem image_angle {ι : Type} [Fintype ι] {M T : Matrix ι ι ℂ} {t : ℝ}
    (bounds : ∀ x, M *ᵥ x = 0 → t ^ 2 * mass x ≤ mass (T *ᵥ x) ∧ mass (T *ᵥ x) ≤ mass x)
    {x y : ι → ℂ} (hx : M *ᵥ x = 0) (hy : M *ᵥ y = 0) (hxy : star x ⬝ᵥ y = 0)
    (hu : mass (T *ᵥ x) = 1) (hv : mass (T *ᵥ y) = 1) :
    ‖star (T *ᵥ x) ⬝ᵥ (T *ᵥ y)‖ ≤ (1 - t ^ 2) / (1 + t ^ 2) := by
  obtain ⟨a, ha, align⟩ := phase (star (T *ᵥ x) ⬝ᵥ (T *ᵥ y))
  have orth : star (a • x) ⬝ᵥ y = 0 := by
    rw [star_smul, smul_dotProduct, hxy, smul_zero]
  have same : mass (a • x + y) = mass (a • x - y) := by
    rw [mass_add, mass_sub, orth, Complex.zero_re, mul_zero, add_zero, sub_zero]
  have hx' : M *ᵥ (a • x) = 0 := by rw [mulVec_smul, hx, smul_zero]
  have upper := (bounds (a • x + y) (by rw [mulVec_add, hx', hy, add_zero])).2
  have lower := (bounds (a • x - y) (by rw [mulVec_sub, hx', hy, sub_zero])).1
  rw [same] at upper
  have cmp := (mul_le_mul_of_nonneg_left upper (sq_nonneg t)).trans lower
  rw [mulVec_add, mulVec_sub, mulVec_smul, mass_add, mass_sub, mass_phase ha, hu, hv,
    star_smul, smul_dotProduct, smul_eq_mul, align, Complex.ofReal_re] at cmp
  rw [le_div_iff₀ (by positivity : 0 < 1 + t ^ 2)]
  linarith only [cmp]

end S148Aux

open S148Aux

theorem S148 : QPCP.Statement.S148 := by
  intro ι _ _ E F A P t hE hF hcomm _ _ M ns ha hl hp _ hk T
  have idem : M * M = M := by
    unfold M
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc F E, ← hcomm, Matrix.mul_assoc E F F,
      show F * F = F from hF.isIdempotentElem, ← Matrix.mul_assoc,
      show E * E = E from hE.isIdempotentElem]
  have bounds (x : ι → ℂ) (hx : M *ᵥ x = 0) :
      t ^ 2 * ns x ≤ ns (T *ᵥ x) ∧ ns (T *ᵥ x) ≤ ns x := by
    obtain ⟨z, hz⟩ := realize hp hk (A *ᵥ x)
    have fixed : M *ᵥ (M *ᵥ z) = M *ᵥ z := by rw [mulVec_mulVec, idem]
    have low := hl x _ hx fixed
    rw [mulVec_add, mulVec_mulVec, hz, add_sub_cancel] at low
    unfold T
    rw [← mulVec_mulVec]
    exact ⟨low, (projection_le hp _).trans (ha x)⟩
  refine ⟨bounds, ?_, powers⟩
  intro x y hx hy hmx hmy hu hv
  have hxy : star x ⬝ᵥ y = 0 := by
    have ey : E *ᵥ y = 0 := by
      have h : E *ᵥ (F *ᵥ y) = 0 := by rw [mulVec_mulVec]; exact hmy
      rwa [hy] at h
    rw [← hx, star_mulVec, ← dotProduct_mulVec, show Eᴴ = E from hE.isSelfAdjoint, ey,
      dotProduct_zero]
  exact image_angle bounds hmx hmy hxy hu hv

end QPCP.Proof
