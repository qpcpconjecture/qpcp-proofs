import QPCP.Statements

namespace QPCP.Proof

open Matrix
open scoped ComplexOrder

-- Volume XVI, Lemma 29.1. Keep the kernel vector Q P₀ b unnormalized,
-- so its overlap and both orthogonal residuals can be compared by squares.
namespace S213Aux

private noncomputable def mass {n : ℕ} (x : Fin n → ℂ) := (star x ⬝ᵥ x).re

private theorem len_sq {n : ℕ} (x : Fin n → ℂ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin n))‖ ^ 2 = mass x := by
  rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rfl

private theorem proj {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ} (hp : IsStarProjection P)
    (x : Fin n → ℂ) : mass (P *ᵥ x) = energyOn P x := by
  rw [mass, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    show Pᴴ = P from hp.isSelfAdjoint, show P * P = P from hp.isIdempotentElem]
  rfl

private theorem orth {n : ℕ} {b x : Fin n → ℂ} {p : ℝ} (hb : IsStateOn b)
    (hx : star b ⬝ᵥ x = (p : ℂ)) :
    star b ⬝ᵥ (x - (p : ℂ) • b) = 0 ∧ mass (x - (p : ℂ) • b) = mass x - p ^ 2 := by
  have hz : star b ⬝ᵥ (x - (p : ℂ) • b) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, hx, show star b ⬝ᵥ b = 1 from hb,
      smul_eq_mul, mul_one, sub_self]
  have he : star x ⬝ᵥ b = (p : ℂ) := by
    rw [star_dotProduct, hx, Complex.star_def, Complex.conj_ofReal]
  refine ⟨hz, ?_⟩
  rw [mass, star_sub, star_smul, sub_dotProduct, smul_dotProduct, hz, smul_zero, sub_zero,
    dotProduct_sub, dotProduct_smul, he, smul_eq_mul, Complex.sub_re,
    Complex.re_ofReal_mul, Complex.ofReal_re, sq]
  rfl

private theorem cs {n : ℕ} (x y : Fin n → ℂ) :
    (star x ⬝ᵥ y).re ^ 2 ≤ mass x * mass y := by
  rw [← len_sq, ← len_sq, ← mul_pow, ← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp]
  exact norm_inner_le_norm _ _

private theorem overlap {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ} (hp : IsStarProjection P)
    {b w : Fin n → ℂ} (hb : IsStateOn b) (hw : P *ᵥ w = 0) :
    0 ≤ 1 - energyOn P b ∧ (star b ⬝ᵥ w).re ^ 2 ≤ (1 - energyOn P b) * mass w := by
  have e : star ((1 - P) *ᵥ b) ⬝ᵥ w = star b ⬝ᵥ w := by
    rw [star_mulVec, ← dotProduct_mulVec, show (1 - P)ᴴ = 1 - P from hp.one_sub.isSelfAdjoint,
      sub_mulVec, one_mulVec, hw, sub_zero]
  have comp : mass ((1 - P) *ᵥ b) = 1 - energyOn P b := by
    rw [proj hp.one_sub, energyOn, sub_mulVec, one_mulVec, dotProduct_sub,
      show star b ⬝ᵥ b = 1 from hb, Complex.sub_re, Complex.one_re]
    rfl
  rw [← comp, ← e]
  exact ⟨by rw [← len_sq]; exact sq_nonneg _, cs _ _⟩

-- After factoring p², cancellation only uses p > 0.
private theorem ratio {p δ q t : ℝ} (hp : 0 < p) (h₀ : 0 ≤ p - p ^ 2)
    (h₁ : q - p ^ 2 ≤ δ ^ 2 * (p - p ^ 2))
    (h₂ : p ^ 2 ≤ (1 - t) * q) (ht : 0 ≤ 1 - t) :
    let a := (p⁻¹ - 1) * δ ^ 2
    t ≤ a / (1 + a) ∧ a / (1 + a) ≤ a := by
  intro a
  have h : p ^ 2 * a = δ ^ 2 * (p - p ^ 2) := by
    unfold a
    rw [← mul_assoc, mul_sub, mul_one, sq, mul_assoc p p p⁻¹, mul_inv_cancel₀ hp.ne',
      mul_one, mul_comm]
  have ha : 0 ≤ a := nonneg_of_mul_nonneg_right
    (h.symm ▸ mul_nonneg (sq_nonneg δ) h₀) (sq_pos_of_pos hp)
  have upper : q ≤ p ^ 2 * (1 + a) := by
    rw [mul_add, mul_one, h, add_comm]
    exact sub_le_iff_le_add.mp h₁
  have bound : 1 ≤ (1 - t) * (1 + a) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    rw [mul_one, mul_left_comm]
    exact h₂.trans (mul_le_mul_of_nonneg_left upper ht)
  refine ⟨(le_div_iff₀ (by positivity : 0 < 1 + a)).mpr ?_,
    div_le_self ha (le_add_of_nonneg_right ha)⟩
  rw [sub_mul, one_mul, le_sub_iff_add_le, add_le_add_iff_left] at bound
  exact bound

end S213Aux

open S213Aux

theorem S213 : QPCP.Statement.S213 := by
  intro n b Q P R δ hb hQ he _ hf hp hpos hr hk p
  let u := P *ᵥ b
  let w := Q *ᵥ u
  have hu : star b ⬝ᵥ u = (p : ℂ) := by
    have hi := (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr
      ((show P.IsHermitian from hp.isSelfAdjoint).star_dotProduct_mulVec_comm b b)
    exact Complex.ext rfl hi
  have hw : star b ⬝ᵥ w = (p : ℂ) := by
    have eq : star (Q *ᵥ b) ⬝ᵥ u = star b ⬝ᵥ w := by
      rw [star_mulVec, ← dotProduct_mulVec, hQ.isHermitian.eq]
    rwa [← eq, he]
  obtain ⟨hz, hu'⟩ := orth hb hu
  rw [show mass u = p from proj hp b] at hu'
  have h₀ : 0 ≤ p - p ^ 2 := by rw [← hu', ← len_sq]; exact sq_nonneg _
  have h₁ : mass (w - (p : ℂ) • b) ≤ δ ^ 2 * mass (u - (p : ℂ) • b) := by
    have h := hf _ hz
    rw [mulVec_sub, mulVec_smul, he] at h
    exact h
  rw [(orth hb hw).2, hu'] at h₁
  obtain ⟨ht, h₂⟩ := overlap hr hb (show R *ᵥ w = 0 from hk)
  rw [hw, Complex.ofReal_re] at h₂
  exact ratio hpos h₀ h₁ h₂ ht

end QPCP.Proof
