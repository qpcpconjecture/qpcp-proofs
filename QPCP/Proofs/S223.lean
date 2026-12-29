import QPCP.Statements

namespace QPCP.Proof

open Finset Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

-- Continuation 40-1, Lemma 2.2. The joint effects of the binary tests
-- supply a matrix-valued first and second moment. Only terms from
-- different copies ever require the pairwise marginal assumption.
namespace S223Aux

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

private theorem count_ge {r : ℕ} {s : Fin r → Bool} (hs : s ≠ fun _ => false) :
    (1 : ℂ) ≤ count s := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hs
  have h : bit a s = 1 := by simp [bit, Bool.eq_true_of_not_eq_false ha]
  rw [← h]
  exact single_le_sum (f := fun i => bit i s)
    (fun i _ => by unfold bit; split <;> simp) (mem_univ a)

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

private theorem tuple_upper {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
    {A : Fin r → Matrix ι ι ℂ} (ha : ∀ i, (A i).PosSemidef)
    (hb : ∀ i, (1 - A i).PosSemidef) : reject A ≤ mean A := by
  let z : Fin r → Bool := fun _ => false
  rw [reject, ← total_outcome A, ← moment_one]
  have zero : outcome A z = tensor (fun i => 1 - A i) := rfl
  have cnt : count z = 0 := by simp [count, bit, z]
  rw [← sum_erase_add _ (outcome A) (mem_univ z), zero, add_sub_cancel_right,
    ← sum_erase_add _ (fun s => count s • outcome A s) (mem_univ z), cnt, zero_smul, add_zero]
  apply sum_le_sum
  intro s hs
  rw [Matrix.le_iff]
  simpa only [sub_smul, one_smul] using
    (outcome_pos ha hb s).smul (sub_nonneg.mpr (count_ge (mem_erase.mp hs).1))

-- Push an average through a marginal map. For two coordinates we use
-- the same statement with the product index type.
private theorem marginal {Ω J d : Type} [Fintype Ω] [Fintype J] [DecidableEq J]
    (μ : Ω → ℝ) (f : Ω → J) (p : J → ℝ)
    (hm : ∀ i, ∑ x ∈ univ.filter (fun x => f x = i), μ x = p i)
    (B : J → Matrix d d ℂ) :
    ∑ x, (μ x : ℂ) • B (f x) = ∑ j, (p j : ℂ) • B j := by
  rw [← Finset.sum_fiberwise univ f]
  refine sum_congr rfl fun j _ => ?_
  rw [← hm j, Complex.ofReal_sum, Finset.sum_smul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

private theorem site_sum {ι J : Type} [DecidableEq ι] [Fintype J] {r : ℕ}
    (a : Fin r) (p : J → ℝ) (B : J → Matrix ι ι ℂ) :
    site a (∑ i, (p i : ℂ) • B i) = ∑ i, (p i : ℂ) • site a (B i) := by
  ext x y
  by_cases h : ∀ b, b ≠ a → x b = y b
  · simp only [site_apply, Matrix.sum_apply, Matrix.smul_apply, ite_eq_left h]
  · simp only [site_apply, Matrix.sum_apply, Matrix.smul_apply, ite_eq_right h,
      smul_zero, sum_const_zero]

private theorem pair_average {ι : Type} [Fintype ι] [DecidableEq ι] {m r : ℕ}
    (P : Fin m → Matrix ι ι ℂ) (p : Fin m → ℝ) (μ : (Fin r → Fin m) → ℝ)
    (a b : Fin r) (hh : ∀ i j, ∑ τ ∈ univ.filter (fun τ => τ a = i ∧ τ b = j),
      μ τ = p i * p j) :
    ∑ τ, (μ τ : ℂ) • (site a (P (τ a)) * site b (P (τ b))) =
      site a (∑ i, (p i : ℂ) • P i) * site b (∑ i, (p i : ℂ) • P i) := by
  have law (ij : Fin m × Fin m) :
      ∑ τ ∈ univ.filter (fun τ : Fin r → Fin m => (τ a, τ b) = ij), μ τ =
        p ij.1 * p ij.2 := by
    obtain ⟨i, j⟩ := ij
    simpa only [Prod.mk.injEq] using hh i j
  have h := marginal μ (fun τ => (τ a, τ b)) (fun ij => p ij.1 * p ij.2) law
    (fun ij => site a (P ij.1) * site b (P ij.2))
  refine h.trans ?_
  rw [Fintype.sum_prod_type, site_sum, site_sum, Matrix.sum_mul]
  simp only [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm]

private theorem pool {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] {r : ℕ}
    (μ : Ω → ℝ) (A : Ω → Fin r → Matrix ι ι ℂ) (B : Fin r → Matrix ι ι ℂ)
    (one : ∀ i, ∑ x, (μ x : ℂ) • site i (A x i) = site i (B i))
    (two : ∀ i j, i ≠ j → ∑ x, (μ x : ℂ) • (site i (A x i) * site j (A x j)) =
      site i (B i) * site j (B j)) :
    (∑ x, (μ x : ℂ) • mean (A x)) = mean B ∧
    (∑ x, (μ x : ℂ) • moment (A x)) = moment B := by
  constructor
  · simp only [mean, Finset.smul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => one i
  · simp only [moment, Finset.smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · simp only [ite_eq_left h]
      exact one i
    · simp only [ite_eq_right h]
      exact two i j h

-- The difference consists of the squares on the diagonal.
private theorem moment_bound {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (B : Fin r → Matrix ι ι ℂ) (h : ∀ i, (site i (B i)).PosSemidef) :
    moment B ≤ mean B + mean B * mean B := by
  unfold mean moment
  rw [Matrix.sum_mul, ← Finset.sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Matrix.mul_sum, ← sum_erase_add _ _ (mem_univ i),
    ← sum_erase_add _ (fun j => site i (B i) * site j (B j)) (mem_univ i), ite_eq_left rfl]
  have sq := posSemidef_conjTranspose_mul_self (site i (B i))
  rw [(h i).isHermitian.eq] at sq
  rw [add_comm (site i (B i)), add_assoc, add_comm (_ * _)]
  apply add_le_add
  · exact sum_le_sum fun j hj => le_of_eq (ite_eq_right (mem_erase.mp hj).1.symm)
  · exact le_add_of_nonneg_right sq.nonneg

private theorem inv_right {J : Type} [Fintype J] [DecidableEq J]
    {S : Matrix J J ℂ} (hs : S.PosSemidef) : (1 + S) * (1 + S)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (PosDef.one.add_posSemidef hs).isUnit)

private theorem finish_lower {J : Type} [Fintype J] [DecidableEq J]
    {K S M W : Matrix J J ℂ} (inv : (1 + S) * W = 1)
    (q : (K - Wᴴ * S - S * W + Wᴴ * M * W).PosSemidef)
    (m : M ≤ S + S * S) : (K - S * W).PosSemidef := by
  have inc := (Matrix.le_iff.mp m).conjTranspose_mul_mul_same W
  have collapse : Wᴴ * (S + S * S) * W = Wᴴ * S := by
    rw [show S + S * S = S * (1 + S) by rw [Matrix.mul_add, Matrix.mul_one],
      Matrix.mul_assoc, Matrix.mul_assoc, inv, Matrix.mul_one]
  rw [Matrix.mul_sub, Matrix.sub_mul, collapse] at inc
  convert q.add inc using 1
  abel

private theorem sandwich {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] {r : ℕ}
    (μ : Ω → ℝ) (hm : ∀ x, 0 ≤ μ x) (A : Ω → Fin r → Matrix ι ι ℂ)
    (B : Fin r → Matrix ι ι ℂ) (ha : ∀ x i, (A x i).PosSemidef)
    (hb : ∀ x i, (1 - A x i).PosSemidef)
    (one : ∀ i, ∑ x, (μ x : ℂ) • site i (A x i) = site i (B i))
    (two : ∀ i j, i ≠ j → ∑ x, (μ x : ℂ) • (site i (A x i) * site j (A x j)) =
      site i (B i) * site j (B j)) :
    let K := ∑ x, (μ x : ℂ) • reject (A x)
    let S := mean B
    S.PosSemidef ∧ (K - S * (1 + S)⁻¹).PosSemidef ∧ K ≤ S := by
  intro K S
  have pos (x) : (0 : ℂ) ≤ (μ x : ℂ) := by exact_mod_cast hm x
  have sites (i) : (site i (B i)).PosSemidef := by
    rw [← one i]
    exact posSemidef_sum _ fun x _ => (site_psd i (ha x i)).smul (pos x)
  have hs : S.PosSemidef := posSemidef_sum _ fun i _ => sites i
  obtain ⟨m₁, m₂⟩ := pool μ A B one two
  refine ⟨hs, ?_, ?_⟩
  · let W := (1 + S)⁻¹
    have point (x : Ω) :
        ((μ x : ℂ) • reject (A x) - Wᴴ * ((μ x : ℂ) • mean (A x)) -
          ((μ x : ℂ) • mean (A x)) * W + Wᴴ * ((μ x : ℂ) • moment (A x)) * W).PosSemidef := by
      simpa only [smul_add, smul_sub, Matrix.smul_mul, Matrix.mul_smul] using
        (tuple_lower (ha x) (hb x) W).smul (pos x)
    have q := posSemidef_sum univ fun x _ => point x
    simp only [sum_add_distrib, sum_sub_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum, m₁, m₂] at q
    exact finish_lower (inv_right hs) q (moment_bound B sites)
  · change K ≤ mean B
    rw [← m₁]
    refine sum_le_sum fun x _ => Matrix.le_iff.mpr ?_
    rw [← smul_sub]
    exact (Matrix.le_iff.mp (tuple_upper (ha x) (hb x))).smul (pos x)

-- For xI ≤ S, the excess of S/(1+S) over x/(1+x) factors as
-- (S - xI)(1+S)⁻¹/(1+x), a product of commuting positive matrices.
private theorem fraction {J : Type} [Fintype J] [DecidableEq J]
    {S : Matrix J J ℂ} (hs : S.PosSemidef) {x : ℝ} (hx : 0 ≤ x)
    (lo : (S - (x : ℂ) • 1).PosSemidef) :
    ((x / (1 + x) : ℝ) : ℂ) • (1 : Matrix J J ℂ) ≤ S * (1 + S)⁻¹ := by
  let W := (1 + S)⁻¹
  have wr : W + S * W = 1 := by
    simpa only [Matrix.add_mul, Matrix.one_mul] using inv_right hs
  have wl : W + W * S = 1 := by
    have h := Matrix.nonsing_inv_mul (1 + S) ((Matrix.isUnit_iff_isUnit_det _).mp
      (PosDef.one.add_posSemidef hs).isUnit)
    simpa only [Matrix.mul_add, Matrix.mul_one] using h
  have c : Commute (S - (x : ℂ) • 1) W := by
    change (S - (x : ℂ) • 1) * W = W * (S - (x : ℂ) • 1)
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, add_left_cancel (wr.trans wl.symm)]
  have hw : W.PosSemidef := (PosSemidef.one.add hs).inv
  have h := (c.mul_nonneg lo.nonneg hw.nonneg).posSemidef
  have eq : (S - (x : ℂ) • 1) * W = ((1 + x : ℝ) : ℂ) • (S * W) - (x : ℂ) • 1 := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Complex.ofReal_add,
      Complex.ofReal_one, add_smul, one_smul, add_sub_assoc, ← smul_sub,
      show S * W - 1 = -W by rw [← wr]; abel, smul_neg, sub_eq_add_neg]
  have scale : (0 : ℂ) ≤ ((1 / (1 + x) : ℝ) : ℂ) := by
    exact_mod_cast (show 0 ≤ 1 / (1 + x) by positivity)
  have p := h.smul scale
  have n : 1 + x ≠ 0 := by positivity
  rw [eq, smul_sub, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    one_div_mul_cancel n, Complex.ofReal_one, one_smul, one_div_mul_eq_div] at p
  exact Matrix.le_iff.mpr p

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

private noncomputable def copies {ι : Type} (r : ℕ) (v : ι → ℂ) (x : Fin r → ι) :=
  ∏ a, v (x a)

private theorem copies_form {ι : Type} [Fintype ι] {r : ℕ}
    (A : Fin r → Matrix ι ι ℂ) (v : ι → ℂ) :
    star (copies r v) ⬝ᵥ (tensor A *ᵥ copies r v) = ∏ a, star v ⬝ᵥ (A a *ᵥ v) := by
  have act (x : Fin r → ι) :
      (tensor A *ᵥ copies r v) x = ∏ a, (A a *ᵥ v) (x a) := by
    simp only [mulVec, dotProduct, tensor, of_apply, copies, ← prod_mul_distrib]
    exact (Fintype.prod_sum (fun i j => A i (x i) j * v j)).symm
  simp only [dotProduct, Pi.star_apply, act, copies, star_prod, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => star (v j) * (A i *ᵥ v) j)).symm

-- Taking the tensor power of a minimizing unit vector gives equality
-- for the sum of the single-site means, even for the empty product.
private theorem product_witness {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ)
    (H : Matrix ι ι ℂ) {v : ι → ℂ} (hv : IsStateOn v) :
    IsStateOn (copies r v) ∧
    energyOn (mean (fun _ : Fin r => H)) (copies r v) = r * energyOn H v := by
  change star v ⬝ᵥ v = 1 at hv
  constructor
  · have p := copies_form (fun _ : Fin r => (1 : Matrix ι ι ℂ)) v
    simpa only [IsStateOn, tensor_one, one_mulVec, hv, prod_const_one] using p
  · have point (a : Fin r) :
        star (copies r v) ⬝ᵥ (site a H *ᵥ copies r v) = star v ⬝ᵥ (H *ᵥ v) := by
      unfold site
      rw [copies_form, prod_eq_single_of_mem a (mem_univ _)]
      · rw [ite_eq_left rfl]
      · intro b _ hb
        rw [ite_eq_right hb, one_mulVec, hv]
    simp only [energyOn, mean, sum_mulVec, dotProduct_sum, Complex.re_sum]
    simp only [point, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem energy_mono {J : Type} [Fintype J] [DecidableEq J]
    {A B : Matrix J J ℂ} (h : A ≤ B) (x : J → ℂ) : energyOn A x ≤ energyOn B x := by
  have p := (Complex.le_def.mp ((Matrix.le_iff.mp h).dotProduct_mulVec_nonneg x)).1
  rwa [Complex.zero_re, sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg] at p

end S223Aux

open S223Aux

theorem S223 : QPCP.Statement.S223 := by
  intro ι _ _ m r P p μ e hp hc hμ _ marg pair H low att K S
  let A (τ : Fin r → Fin m) (a : Fin r) := P (τ a)
  let B (_ : Fin r) := H
  have one (a : Fin r) : ∑ τ, (μ τ : ℂ) • site a (A τ a) = site a (B a) := by
    unfold B H
    rw [site_sum]
    exact marginal μ (fun τ => τ a) p (marg a) (fun i => site a (P i))
  have two (a b : Fin r) (hne : a ≠ b) :
      ∑ τ, (μ τ : ℂ) • (site a (A τ a) * site b (A τ b)) =
        site a (B a) * site b (B b) :=
    pair_average P p μ a b (pair a b hne)
  have repr : S = mean B := by
    refine sum_congr rfl fun a _ => ?_
    ext x y
    exact (site_apply a H x y).symm
  rw [repr]
  obtain ⟨hs, lower, upper⟩ := sandwich μ hμ A B (fun τ i => hp (τ i))
    (fun τ i => hc (τ i)) one two
  -- This also gives nonnegativity of r e when r = 0, without asking
  -- for positivity of p in the absence of any marginal equations.
  obtain ⟨v, hv, ev⟩ := att
  obtain ⟨unit, cost⟩ := product_witness r H hv
  rw [ev] at cost
  refine ⟨lower, ?_, copies r v, unit, (energy_mono upper _).trans_eq cost⟩
  have herm : H.IsHermitian := by
    rw [IsHermitian]
    simp [H, conjTranspose_sum, fun i => (hp i).isHermitian.eq]
  have nonneg : 0 ≤ (r : ℝ) * e := by
    rw [← cost]
    exact (Complex.le_def.mp (hs.dotProduct_mulVec_nonneg _)).1
  have floor := sum_floor r (shift_psd herm low)
  have bound := (fraction hs nonneg floor).trans (Matrix.le_iff.mpr lower)
  intro ψ hψ
  have result := energy_mono bound ψ
  rw [energyOn, smul_mulVec, one_mulVec, dotProduct_smul,
    show star ψ ⬝ᵥ ψ = 1 from hψ, smul_eq_mul, mul_one, Complex.ofReal_re] at result
  exact result

end QPCP.Proof
