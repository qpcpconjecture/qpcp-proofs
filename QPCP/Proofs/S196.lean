import QPCP.Statements

namespace QPCP.Proof

open Finset Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

-- Continuation 20, Theorem 8.1. Use the first and second moments
-- of the failure count, as in the pairwise sampler. For a repeated
-- label, comparisons between different sites cost 1/wmin.
namespace S196Aux

private noncomputable def tensor {ι : Type} {r : ℕ} (A : Fin r → Matrix ι ι ℂ) :
    Matrix (Fin r → ι) (Fin r → ι) ℂ :=
  Matrix.of fun x y => ∏ a, A a (x a) (y a)

private theorem tensor_mul {ι : Type} [Fintype ι] {r : ℕ} (A B : Fin r → Matrix ι ι ℂ) :
    tensor A * tensor B = tensor (fun a => A a * B a) := by
  ext x y
  simp only [tensor, Matrix.mul_apply, of_apply, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => A i (x i) j * B i j (y i))).symm

private theorem tensor_psd {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
    {A : Fin r → Matrix ι ι ℂ} (ha : ∀ i, (A i).PosSemidef) : (tensor A).PosSemidef := by
  choose B hb using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (ha i).nonneg
  have adj : (tensor B)ᴴ = tensor (fun a => (B a)ᴴ) := by
    ext x y
    simp [tensor, conjTranspose_apply]
  have h := posSemidef_conjTranspose_mul_self (tensor B)
  rw [adj, tensor_mul] at h
  exact (show A = fun i => (B i)ᴴ * B i from funext hb) ▸ h

private theorem tensor_one {ι : Type} [DecidableEq ι] (r : ℕ) :
    tensor (fun _ : Fin r => (1 : Matrix ι ι ℂ)) = 1 := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [tensor]
  rw [one_apply_ne h]
  obtain ⟨a, ha⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ a) (one_apply_ne ha)

private noncomputable def site {ι : Type} [DecidableEq ι] {r : ℕ}
    (a : Fin r) (M : Matrix ι ι ℂ) : Matrix (Fin r → ι) (Fin r → ι) ℂ :=
  tensor (fun i => if i = a then M else 1)

private theorem site_apply {ι : Type} [DecidableEq ι] {r : ℕ}
    (a : Fin r) (M : Matrix ι ι ℂ) (x y : Fin r → ι) :
    site a M x y = if (∀ b, b ≠ a → x b = y b) then M (x a) (y a) else 0 := by
  simp only [site, tensor, of_apply]
  by_cases h : ∀ b, b ≠ a → x b = y b
  · rw [ite_eq_left h, prod_eq_single_of_mem a (mem_univ _)]
    · rw [ite_eq_left rfl]
    · intro b _ hb
      rw [ite_eq_right hb, h b hb, one_apply_eq]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨b, hb, hxy⟩ := h
    exact prod_eq_zero (mem_univ b) (by rw [ite_eq_right hb, one_apply_ne hxy])

private theorem site_psd {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (a : Fin r) {A : Matrix ι ι ℂ} (h : A.PosSemidef) : (site a A).PosSemidef := by
  refine tensor_psd fun i => ?_
  split
  · exact h
  · exact PosSemidef.one

-- Product tests for one fixed tuple of labels.
private noncomputable def outcome {ι : Type} [DecidableEq ι] {r : ℕ}
    (A : Fin r → Matrix ι ι ℂ) (s : Fin r → Bool) :=
  tensor (fun i => if s i then A i else 1 - A i)

private theorem weighted {ι : Type} [DecidableEq ι] {r : ℕ}
    (A : Fin r → Matrix ι ι ℂ) (g : Fin r → Bool → ℂ) :
    ∑ s, (∏ i, g i (s i)) • outcome A s =
      tensor (fun i => g i true • A i + g i false • (1 - A i)) := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, outcome, tensor, of_apply, smul_eq_mul,
    ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => g i b *
    (if b then A i else 1 - A i) (x i) (y i))]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]

private theorem total_outcome {ι : Type} [DecidableEq ι] {r : ℕ}
    (A : Fin r → Matrix ι ι ℂ) : ∑ s, outcome A s = 1 := by
  simpa [tensor_one] using weighted A (fun _ _ => 1)

private noncomputable def tag {r : ℕ} (a i : Fin r) (b : Bool) : ℂ :=
  if i = a then (if b then 1 else 0) else 1

private noncomputable def bit {r : ℕ} (a : Fin r) (s : Fin r → Bool) : ℂ :=
  if s a then 1 else 0

private theorem tag_prod {r : ℕ} (a : Fin r) (s : Fin r → Bool) :
    ∏ i, tag a i (s i) = bit a s := by simp [tag, bit]

private theorem first {ι : Type} [DecidableEq ι] {r : ℕ}
    (A : Fin r → Matrix ι ι ℂ) (a : Fin r) :
    ∑ s, bit a s • outcome A s = site a (A a) := by
  have t := weighted A (tag a)
  simp only [tag_prod] at t
  rw [t]
  unfold site
  refine congrArg tensor (funext fun i => ?_)
  by_cases h : i = a
  · subst i
    simp [tag]
  · simp [tag, h]

private theorem second {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (A : Fin r → Matrix ι ι ℂ) (a b : Fin r) :
    ∑ s, (bit a s * bit b s) • outcome A s =
      if a = b then site a (A a) else site a (A a) * site b (A b) := by
  by_cases h : a = b
  · subst b
    rw [ite_eq_left rfl, ← first]
    exact sum_congr rfl fun s _ => by cases e : s a <;> simp [bit, e]
  rw [ite_eq_right h]
  have t := weighted A (fun i c => tag a i c * tag b i c)
  simp only [prod_mul_distrib, tag_prod] at t
  rw [t, site, site, tensor_mul]
  refine congrArg tensor (funext fun i => ?_)
  by_cases hi : i = a
  · subst i
    simp [tag, h]
  by_cases hj : i = b
  · subst i
    simp [tag, hi]
  simp [tag, hi, hj]

private noncomputable def count {r : ℕ} (s : Fin r → Bool) : ℂ :=
  ∑ a, bit a s

private noncomputable def mean {ι : Type} [DecidableEq ι] {r : ℕ}
    (A : Fin r → Matrix ι ι ℂ) := ∑ a, site a (A a)

private noncomputable def moment {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (A : Fin r → Matrix ι ι ℂ) :=
  ∑ a, ∑ b, if a = b then site a (A a) else site a (A a) * site b (A b)

private theorem moment_one {ι : Type} [DecidableEq ι] {r : ℕ}
    (A : Fin r → Matrix ι ι ℂ) :
    ∑ s, count s • outcome A s = mean A := by
  simp only [count, Finset.sum_smul]
  rw [sum_comm]
  simp only [first, mean]

private theorem moment_two {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (A : Fin r → Matrix ι ι ℂ) :
    ∑ s, (count s * count s) • outcome A s = moment A := by
  simp only [count, Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  simp only [second]

private theorem count_star {r : ℕ} (s : Fin r → Bool) : star (count s) = count s := by
  simp [count, bit]

private theorem outcome_pos {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
    {A : Fin r → Matrix ι ι ℂ} (ha : ∀ i, (A i).PosSemidef)
    (hb : ∀ i, (1 - A i).PosSemidef) (s : Fin r → Bool) : (outcome A s).PosSemidef := by
  refine tensor_psd fun i => ?_
  split
  · exact ha i
  · exact hb i

private theorem square {J : Type} [Fintype J] [DecidableEq J]
    (E W : Matrix J J ℂ) (n : ℂ) (hn : star n = n) :
    (1 - n • W)ᴴ * E * (1 - n • W) =
      E - Wᴴ * (n • E) - (n • E) * W + Wᴴ * ((n * n) • E) * W := by
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hn]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub]
  abel

private noncomputable def reject {ι : Type} [DecidableEq ι] {r : ℕ}
    (A : Fin r → Matrix ι ι ℂ) := 1 - tensor (fun i => 1 - A i)

-- Test the second-moment matrix on (v, -Wv). The zero-failure outcome
-- accounts for exactly the tensor product subtracted in reject.
private theorem tuple_lower {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
    {A : Fin r → Matrix ι ι ℂ} (ha : ∀ i, (A i).PosSemidef)
    (hb : ∀ i, (1 - A i).PosSemidef) (W : Matrix (Fin r → ι) (Fin r → ι) ℂ) :
    (reject A - Wᴴ * mean A - mean A * W + Wᴴ * moment A * W).PosSemidef := by
  let z : Fin r → Bool := fun _ => false
  let F (s : Fin r → Bool) := (1 - count s • W)ᴴ * outcome A s * (1 - count s • W)
  have h : (∑ s ∈ univ.erase z, F s).PosSemidef :=
    posSemidef_sum _ fun s _ => (outcome_pos ha hb s).conjTranspose_mul_mul_same _
  have all : ∑ s, F s = 1 - Wᴴ * mean A - mean A * W + Wᴴ * moment A * W := by
    simp only [F, square _ _ _ (count_star _), sum_add_distrib, sum_sub_distrib,
      ← Matrix.sum_mul, ← Matrix.mul_sum, total_outcome, moment_one, moment_two]
  have at_zero : F z = tensor (fun i => 1 - A i) := by
    simp [F, count, bit, z, outcome]
  rw [← sum_erase_add _ _ (mem_univ z), at_zero] at all
  have erased := eq_sub_of_add_eq all
  unfold reject
  convert h using 1
  rw [erased]
  abel

private theorem site_sum {ι J : Type} [DecidableEq ι] [Fintype J] {r : ℕ}
    (a : Fin r) (p : J → ℝ) (B : J → Matrix ι ι ℂ) :
    site a (∑ i, (p i : ℂ) • B i) = ∑ i, (p i : ℂ) • site a (B i) := by
  ext x y
  by_cases h : ∀ b, b ≠ a → x b = y b
  · simp only [site_apply, Matrix.sum_apply, Matrix.smul_apply, ite_eq_left h]
  · simp only [site_apply, Matrix.sum_apply, Matrix.smul_apply, ite_eq_right h,
      smul_zero, sum_const_zero]

private theorem inv_right {J : Type} [Fintype J] [DecidableEq J]
    {S : Matrix J J ℂ} (hs : S.PosSemidef) : (1 + S) * (1 + S)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (PosDef.one.add_posSemidef hs).isUnit)

private theorem shift_psd {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (h : H.IsHermitian) {e : ℝ}
    (lo : ∀ v : ι → ℂ, e * (star v ⬝ᵥ v).re ≤ energyOn H v) :
    (H - (e : ℂ) • 1).PosSemidef := by
  have hh : (H - (e : ℂ) • 1).IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, h.eq]
    simp
  refine PosSemidef.of_dotProduct_mulVec_nonneg hh fun v => ?_
  apply Complex.le_def.mpr
  constructor
  · rw [Complex.zero_re, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul]
    exact sub_nonneg.mpr (lo v)
  · rw [Complex.zero_im, eq_comm, Complex.im_eq_zero_iff_isSelfAdjoint]
    show star _ = _
    rw [← star_dotProduct, star_mulVec, ← dotProduct_mulVec, hh.eq]

private theorem sum_floor {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ)
    {H : Matrix ι ι ℂ} {e : ℝ} (lo : (H - (e : ℂ) • 1).PosSemidef) :
    (mean (fun _ : Fin r => H) - (((r : ℝ) * e : ℝ) : ℂ) • 1).PosSemidef := by
  have point (a : Fin r) : (site a H - (e : ℂ) • 1).PosSemidef := by
    have one : site a (1 : Matrix ι ι ℂ) = 1 := by simp [site, tensor_one]
    rw [← one]
    convert site_psd a lo using 1
    ext x y
    simp only [Matrix.sub_apply, Matrix.smul_apply, site_apply]
    by_cases h : ∀ b, b ≠ a → x b = y b
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h, smul_zero, sub_zero]
  have p := posSemidef_sum univ fun a _ => point a
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul] at p
  simpa only [mean, Complex.ofReal_mul, Complex.ofReal_natCast] using p

private theorem energy_mono {J : Type} [Fintype J] [DecidableEq J]
    {A B : Matrix J J ℂ} (h : A ≤ B) (x : J → ℂ) : energyOn A x ≤ energyOn B x := by
  have p := (Complex.le_def.mp ((Matrix.le_iff.mp h).dotProduct_mulVec_nonneg x)).1
  rwa [Complex.zero_re, sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg] at p


private theorem scale_le {J : Type} [Fintype J] [DecidableEq J] {A B : Matrix J J ℂ}
    (h : A ≤ B) {c : ℝ} (hc : 0 ≤ c) : (c : ℂ) • A ≤ (c : ℂ) • B := by
  rw [Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.mp h).smul (show (0 : ℂ) ≤ (c : ℂ) by exact_mod_cast hc)

-- Products on different sites are positive even for noncommuting inputs.
private theorem joint {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
    {P Q : Matrix ι ι ℂ} (hp : P.PosSemidef) (hq : Q.PosSemidef)
    {a b : Fin r} (h : a ≠ b) : (site a P * site b Q).PosSemidef := by
  rw [site, site, tensor_mul]
  apply tensor_psd
  intro i
  by_cases hi : i = a
  · subst i
    simpa [h] using hp
  by_cases hj : i = b
  · simpa [hi, hj, h.symm] using hq
  simp only [ite_eq_right hi, ite_eq_right hj, Matrix.one_mul]
  exact PosSemidef.one

-- Expand the two weighted means, keep the diagonal terms, and use
-- u * wᵢ ≤ wᵢ² there. No products on the same site enter this step.
private theorem diagonal_terms {J : Type} [Fintype J] [DecidableEq J] {m : ℕ}
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) {u : ℝ} (hu : 0 < u) (lb : ∀ i, u ≤ w i)
    (P Q : Fin m → Matrix J J ℂ) (h : ∀ i j, (P i * Q j).PosSemidef) :
    ∑ i, (w i : ℂ) • (P i * Q i) ≤
      ((1 / u : ℝ) : ℂ) • ((∑ i, (w i : ℂ) • P i) * ∑ j, (w j : ℂ) • Q j) := by
  rw [Matrix.sum_mul, Finset.smul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Matrix.mul_sum, Finset.smul_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have pos (j) : (0 : ℂ) ≤ (↑(1 / u : ℝ) : ℂ) * (↑(w j) * ↑(w i)) := by
    exact_mod_cast mul_nonneg (by positivity : 0 ≤ 1 / u)
      (mul_nonneg (hw j).le (hw i).le)
  refine le_trans ?_ (single_le_sum (fun j _ => ((h i j).smul (pos j)).nonneg)
    (mem_univ i))
  have le : w i ≤ 1 / u * (w i * w i) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hu]
    exact mul_le_mul_of_nonneg_left (lb i) (hw i).le
  rw [Matrix.le_iff, ← sub_smul]
  exact (h i i).smul (sub_nonneg.mpr (by exact_mod_cast le))

-- Sum the positive squares (Xᵢ − Xⱼ)ᴴ(Xᵢ − Xⱼ).
private theorem sum_squares {J : Type} [Fintype J] [DecidableEq J] {r : ℕ}
    (X : Fin r → Matrix J J ℂ) (hx : ∀ i, (X i).IsHermitian) :
    (∑ i, X i) * (∑ i, X i) ≤ (r : ℂ) • ∑ i, X i * X i := by
  have pair (i j) : X i * X j + X j * X i ≤ X i * X i + X j * X j := by
    have h := posSemidef_conjTranspose_mul_self (X i - X j)
    rw [conjTranspose_sub, (hx i).eq, (hx j).eq, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub] at h
    rw [Matrix.le_iff]
    convert h using 1
    abel
  have h := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => pair i j
  simp only [sum_add_distrib, ← Matrix.mul_sum, ← Matrix.sum_mul, sum_const, card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, ← Finset.smul_sum] at h
  rw [← two_smul ℂ, ← two_smul ℂ] at h
  have t := scale_le h (by norm_num : 0 ≤ (1 / 2 : ℝ))
  simpa only [smul_smul, ← mul_assoc, show (↑(1 / 2 : ℝ) : ℂ) * 2 = 1 by norm_num,
    one_mul, one_smul] using t

private theorem variance_bound {J : Type} [Fintype J] [DecidableEq J] {r : ℕ}
    (hr : 1 ≤ r) {u : ℝ} (hu : 0 < u) (X : Fin r → Matrix J J ℂ)
    (hx : ∀ i, (X i).IsHermitian) :
    let T := (∑ i, X i) * ∑ i, X i
    ((1 / u : ℝ) : ℂ) • (T - ∑ i, X i * X i) ≤
      (((r - 1) / (r * u) : ℝ) : ℂ) • T := by
  intro T
  have hn : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r from hr)
  have c : (r : ℂ) • (T - ∑ i, X i * X i) ≤ ((r : ℂ) - 1) • T := by
    rw [smul_sub, sub_smul, one_smul]
    exact sub_le_sub_left (sum_squares X hx) _
  have d := scale_le c (by positivity : 0 ≤ 1 / ((r : ℝ) * u))
  rw [smul_smul, smul_smul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
    show 1 / ((r : ℝ) * u) * r = 1 / u by field_simp, one_div_mul_eq_div] at d
  exact d

-- Separate the linear diagonal from the off-diagonal products before
-- comparing the averaged second moment with the square of the mean.
private theorem compare_moment {J : Type} [Fintype J] [DecidableEq J] {r m : ℕ}
    (Y : Fin m → Fin r → Matrix J J ℂ) (X : Fin r → Matrix J J ℂ)
    (w : Fin m → ℝ) (k : ℂ)
    (one : ∀ a, ∑ i, (w i : ℂ) • Y i a = X a)
    (two : ∀ a b, a ≠ b → ∑ i, (w i : ℂ) • (Y i a * Y i b) ≤ k • (X a * X b)) :
    (∑ i, (w i : ℂ) • ∑ a, ∑ b, if a = b then Y i a else Y i a * Y i b) ≤
      (∑ a, X a) + k • ((∑ a, X a) * (∑ a, X a) - ∑ a, X a * X a) := by
  simp only [Finset.smul_sum]
  rw [sum_comm, Matrix.sum_mul, ← sum_sub_distrib, Finset.smul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [sum_comm, ← sum_erase_add _ _ (mem_univ a), Matrix.mul_sum,
    ← sum_erase_add _ (fun b => X a * X b) (mem_univ a), add_sub_cancel_right,
    Finset.smul_sum, add_comm (X a)]
  apply add_le_add
  · refine sum_le_sum fun b hb => ?_
    have h := (mem_erase.mp hb).1.symm
    simp only [ite_eq_right h]
    exact two a b h
  · simpa only [ite_true] using (one a).le
private theorem finish_lower {J : Type} [Fintype J] [DecidableEq J]
    {K S M W : Matrix J J ℂ} {c : ℂ} (inv : (1 + c • S) * W = 1)
    (q : (K - Wᴴ * S - S * W + Wᴴ * M * W).PosSemidef)
    (m : M ≤ S + c • (S * S)) : (K - S * W).PosSemidef := by
  have inc := (Matrix.le_iff.mp m).conjTranspose_mul_mul_same W
  have collapse : Wᴴ * (S + c • (S * S)) * W = Wᴴ * S := by
    rw [show S + c • (S * S) = S * (1 + c • S) by
        rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul],
      Matrix.mul_assoc, Matrix.mul_assoc, inv, Matrix.mul_one]
  rw [Matrix.mul_sub, Matrix.sub_mul, collapse] at inc
  convert q.add inc using 1
  abel


-- A scaled version of t ↦ t/(1+t). No inverse of S is needed.
private theorem scaled_floor {J : Type} [Fintype J] [DecidableEq J]
    {S : Matrix J J ℂ} {x t : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x)
    (hs : ((t : ℂ) • S).PosSemidef) (lo : (S - (x : ℂ) • 1).PosSemidef) :
    ((x / (1 + t * x) : ℝ) : ℂ) • (1 : Matrix J J ℂ) ≤ S * (1 + (t : ℂ) • S)⁻¹ := by
  let Z := 1 + (t : ℂ) • S
  let W := Z⁻¹
  have wr : Z * W = 1 := inv_right hs
  have wl : W * Z = 1 := Matrix.nonsing_inv_mul Z ((Matrix.isUnit_iff_isUnit_det _).mp
    (PosDef.one.add_posSemidef hs).isUnit)
  have zs : Z * S = S * Z := by
    rw [show Z = 1 + (t : ℂ) • S from rfl, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have sw : S * W = W * S := calc
    _ = W * Z * S * W := by rw [wl, Matrix.one_mul]
    _ = _ := by
      rw [Matrix.mul_assoc W Z S, zs, Matrix.mul_assoc, Matrix.mul_assoc, wr, Matrix.mul_one]
  have comm : Commute (S - (x : ℂ) • 1) W := by
    change (S - (x : ℂ) • 1) * W = W * (S - (x : ℂ) • 1)
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, sw]
  have hw : W.PosSemidef := (PosSemidef.one.add hs).inv
  have h := (comm.mul_nonneg lo.nonneg hw.nonneg).posSemidef
  have sub : (t : ℂ) • (S * W) - 1 = -W := by
    unfold Z at wr
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul] at wr
    rw [← wr]
    abel
  have eq : (S - (x : ℂ) • 1) * W =
      ((1 + t * x : ℝ) : ℂ) • (S * W) - (x : ℂ) • 1 := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_mul, mul_comm (t : ℂ), add_smul, one_smul,
      mul_smul, add_sub_assoc, ← smul_sub, sub, smul_neg, sub_eq_add_neg]
  have scale : (0 : ℂ) ≤ ((1 / (1 + t * x) : ℝ) : ℂ) := by
    exact_mod_cast (show 0 ≤ 1 / (1 + t * x) by positivity)
  have p := h.smul scale
  have n : 1 + t * x ≠ 0 := by positivity
  rw [eq, smul_sub, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    one_div_mul_cancel n, Complex.ofReal_one, one_smul, one_div_mul_eq_div] at p
  exact Matrix.le_iff.mpr p

private theorem averaged {ι : Type} [Fintype ι] [DecidableEq ι] {m r : ℕ}
    (A : Fin m → Fin r → Matrix ι ι ℂ) (w : Fin m → ℝ)
    (ha : ∀ i a, (A i a).PosSemidef) (hb : ∀ i a, (1 - A i a).PosSemidef)
    (hw : ∀ i, 0 < w i) (W : Matrix (Fin r → ι) (Fin r → ι) ℂ) :
    let K := ∑ i, (w i : ℂ) • reject (A i)
    let T := ∑ i, (w i : ℂ) • mean (A i)
    let M := ∑ i, (w i : ℂ) • moment (A i)
    (K - Wᴴ * T - T * W + Wᴴ * M * W).PosSemidef := by
  have point (i : Fin m) :
      ((w i : ℂ) • reject (A i) - Wᴴ * ((w i : ℂ) • mean (A i)) -
        ((w i : ℂ) • mean (A i)) * W + Wᴴ * ((w i : ℂ) • moment (A i)) * W).PosSemidef := by
    have pos : (0 : ℂ) ≤ (w i : ℂ) := by exact_mod_cast (hw i).le
    simpa only [smul_add, smul_sub, Matrix.smul_mul, Matrix.mul_smul] using
      (tuple_lower (ha i) (hb i) W).smul pos
  simpa only [sum_add_distrib, sum_sub_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum] using
    posSemidef_sum univ fun i _ => point i

end S196Aux

open S196Aux

theorem S196 : QPCP.Statement.S196 := by
  intro ι _ _ m r P w ε u hp hc hw _ hr he hu lb low Hr ψ hψ
  let A (i : Fin m) (_ : Fin r) := P i
  let H := ∑ i, (w i : ℂ) • P i
  let X (a : Fin r) := site a H
  let T := ∑ a, X a
  let t : ℝ := (r - 1) / (r * u)
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have rp : 0 < (r : ℝ) := one_pos.trans_le r1
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr r1) (mul_pos rp hu).le
  have hH : H.PosSemidef := posSemidef_sum _ fun i _ =>
    (hp i).smul (show (0 : ℂ) ≤ (w i : ℂ) by exact_mod_cast (hw i).le)
  have hX (a) : (X a).PosSemidef := site_psd a hH
  have hT : T.PosSemidef := posSemidef_sum _ fun i _ => hX i
  have hZ := hT.smul (show (0 : ℂ) ≤ (t : ℂ) by exact_mod_cast ht)
  have one (a : Fin r) : ∑ i, (w i : ℂ) • site a (P i) = X a := (site_sum a w P).symm
  have first_moment : ∑ i, (w i : ℂ) • mean (A i) = T := by
    simp only [mean, Finset.smul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => one a
  have two (a b : Fin r) (hne : a ≠ b) :
      ∑ i, (w i : ℂ) • (site a (P i) * site b (P i)) ≤
        ((1 / u : ℝ) : ℂ) • (X a * X b) := by
    rw [← one a, ← one b]
    exact diagonal_terms w hw hu lb _ _ fun i j => joint (hp i) (hp j) hne
  -- The two moment bounds combine without dividing by ε or by r − 1.
  have second_moment : ∑ i, (w i : ℂ) • moment (A i) ≤ T + (t : ℂ) • (T * T) := by
    refine (compare_moment (fun i a => site a (P i)) X w _ one two).trans ?_
    exact add_le_add le_rfl (variance_bound hr hu X fun a => (hX a).isHermitian)
  -- Substituting W at the operator level keeps the bound valid for
  -- every input, including states entangled across the copies.
  have q := averaged A w (fun i _ => hp i) (fun i _ => hc i) hw (1 + (t : ℂ) • T)⁻¹
  dsimp only at q
  rw [first_moment] at q
  have h := finish_lower (inv_right hZ) q second_moment
  have floor := sum_floor r (shift_psd hH.isHermitian low)
  have bound := (scaled_floor ht (mul_nonneg rp.le he) hZ floor).trans (Matrix.le_iff.mpr h)
  have result := energy_mono bound ψ
  rw [energyOn, smul_mulVec, one_mulVec, dotProduct_smul,
    show star ψ ⬝ᵥ ψ = 1 from hψ, smul_eq_mul, mul_one, Complex.ofReal_re,
    show t * ((r : ℝ) * ε) = (r - 1) * ε / u by unfold t; field_simp] at result
  exact result

end QPCP.Proof
