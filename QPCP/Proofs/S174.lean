import QPCP.Statements

namespace QPCP.Proof

open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

-- Consolidated report, S 08. Averaging over one site's Pauli group
-- deletes precisely the words that are nontrivial there.
namespace S174Aux

private noncomputable def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

-- Multiplication factors over the sites by distributivity of finite sums.
private noncomputable def tensor {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : Op n :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

private theorem tensor_mul {n : ℕ} (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tensor A * tensor B = tensor (fun i => A i * B i) := by
  ext x y
  simp only [tensor, Matrix.mul_apply, of_apply, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i (t : Fin 2) => A i (x i) t * B i t (y i))).symm

private noncomputable def word {n : ℕ} (w : Fin n → Fin 4) : Op n :=
  tensor fun i => pauli (w i)

private theorem letter_adj (a : Fin 4) : (pauli a)ᴴ = pauli a := by
  fin_cases a <;> simp [pauli]
  all_goals
    apply Matrix.ext
    simp only [Fin.forall_fin_two]
    simp

private theorem letter_sum (b : Fin 4) :
    ∑ a : Fin 4, pauli a * pauli b * pauli a =
      if b = 0 then (4 : ℂ) • pauli b else 0 := by
  fin_cases b <;> simp [pauli, Fin.sum_univ_succ]
  all_goals
    apply Matrix.ext
    simp only [Fin.forall_fin_two]
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]

private theorem word_adj {s : ℕ} (w : Fin s → Fin 4) : (word w)ᴴ = word w := by
  have adj : (word w)ᴴ = tensor (fun i => (pauli (w i))ᴴ) := by
    ext x y
    simp [word, tensor]
  rw [adj]
  simp only [letter_adj, word]

private noncomputable def site {s : ℕ} (i : Fin s) (a : Fin 4) :=
  word (Function.update 0 i a)

private theorem site_zero {s : ℕ} (i : Fin s) : site i 0 = 1 := by
  ext x y
  simp [site, word, tensor, Function.update, pauli, Matrix.one_apply,
    Fintype.prod_boole, funext_iff]

private noncomputable def reset {s : ℕ} (i : Fin s) (D : Op s) : Op s :=
  (1 / 4 : ℂ) • ∑ a : Fin 4, site i a * D * site i a

private theorem local_entry {s : ℕ} (w : Fin s → Fin 4) (i : Fin s) (a : Fin 4)
    (x y : Fin s → Fin 2) :
    (site i a * word w * site i a) x y =
      (pauli a * pauli (w i) * pauli a) (x i) (y i) *
        ∏ j ∈ univ.erase i, pauli (w j) (x j) (y j) := by
  unfold site word
  rw [tensor_mul, tensor_mul, tensor, of_apply, ← mul_prod_erase _ _ (mem_univ i)]
  simp only [Function.update_self]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (mem_erase.mp hj).1, Pi.zero_apply,
    show pauli 0 = 1 from rfl, Matrix.one_mul, Matrix.mul_one]

private theorem reset_word {s : ℕ} (w : Fin s → Fin 4) (i : Fin s) :
    reset i (word w) = if w i = 0 then word w else 0 := by
  ext x y
  rw [reset, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  simp_rw [local_entry]
  rw [← sum_mul, ← Matrix.sum_apply, letter_sum]
  by_cases h : w i = 0
  · rw [ite_eq_left h, ite_eq_left h, Matrix.smul_apply, smul_eq_mul, word, tensor, of_apply,
      ← mul_prod_erase _ _ (mem_univ i)]
    ring
  rw [ite_eq_right h, ite_eq_right h, Matrix.zero_apply, zero_mul, mul_zero, Matrix.zero_apply]

private theorem positive {s : ℕ} (i : Fin s) {D : Op s} (hd : 0 ≤ D) :
    0 ≤ reset i D := by
  have h (a : Fin 4) : 0 ≤ site i a * D * site i a := by
    have he := (nonneg_iff_posSemidef.mp hd).conjTranspose_mul_mul_same (site i a)
    rwa [site, word_adj, ← nonneg_iff_posSemidef] at he
  have hs := sum_nonneg (s := univ) (fun a _ => h a)
  have hp := (nonneg_iff_posSemidef.mp hs).smul (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hp
  simpa only [reset, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] using hp.nonneg

private theorem reset_sub {s : ℕ} (i : Fin s) (A B : Op s) :
    reset i (A - B) = reset i A - reset i B := by
  simp only [reset, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib, smul_sub]

private theorem reset_one {s : ℕ} (i : Fin s) : reset i 1 = 1 := by
  have h : word (0 : Fin s → Fin 4) = 1 := by
    ext x y
    simp [word, tensor, pauli, Matrix.one_apply, Fintype.prod_boole, funext_iff]
  simpa only [Pi.zero_apply, ite_true, h] using reset_word (0 : Fin s → Fin 4) i

private theorem reset_sum {s : ℕ} (i : Fin s) (c : (Fin s → Fin 4) → ℂ) :
    reset i (∑ w, c w • word w) = ∑ w, c w • reset i (word w) := by
  rw [reset]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [← Finset.smul_sum, reset, smul_comm]

private def effect {s : ℕ} (A : Op s) : Prop := 0 ≤ A ∧ 0 ≤ 1 - A

private theorem effect_reset {s : ℕ} (i : Fin s) {A : Op s} (ha : effect A) :
    effect (reset i A) := by
  refine ⟨positive i ha.1, ?_⟩
  rw [← reset_one i, ← reset_sub]
  exact positive i ha.2

private theorem mix {s : ℕ} {A B : Op s} (ha : effect A) (hb : effect B)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    effect ((t : ℂ) • A + ((1 - t : ℝ) : ℂ) • B) := by
  have hs (r : ℝ) (hr : 0 ≤ r) (C : Op s) (hc : 0 ≤ C) : 0 ≤ (r : ℂ) • C := by
    rw [← RCLike.ofReal_eq_complex_ofReal, ← RCLike.real_smul_eq_coe_smul]
    exact ((nonneg_iff_posSemidef.mp hc).smul hr).nonneg
  refine ⟨add_nonneg (hs t ht.1 A ha.1) (hs _ (sub_nonneg.mpr ht.2) B hb.1), ?_⟩
  convert add_nonneg (hs t ht.1 _ ha.2) (hs _ (sub_nonneg.mpr ht.2) _ hb.2) using 1
  push_cast
  module

private noncomputable def countAt {s : ℕ} (S : Finset (Fin s)) (w : Fin s → Fin 4) :=
  (S.filter fun i => w i ≠ 0).card

private noncomputable def noise {s : ℕ} (c : (Fin s → Fin 4) → ℂ) (S : Finset (Fin s))
    (t : ℝ) : Op s := ∑ w, ((t : ℂ) ^ countAt S w * c w) • word w

private theorem noise_step {s : ℕ} (c : (Fin s → Fin 4) → ℂ) (S : Finset (Fin s))
    (i : Fin s) (hi : i ∉ S) (t : ℝ) : noise c (insert i S) t =
      (t : ℂ) • noise c S t + ((1 - t : ℝ) : ℂ) • reset i (noise c S t) := by
  unfold noise
  rw [reset_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  rw [reset_word, countAt, filter_insert]
  have h : i ∉ S.filter (fun j => w j ≠ 0) := fun h => hi (mem_filter.mp h).1
  by_cases e : w i = 0
  · simp only [e, ne_eq, not_true_eq_false, ite_false, ite_true, countAt]
    rw [Complex.ofReal_sub, Complex.ofReal_one, ← add_smul, add_sub_cancel, one_smul]
  · simp only [e, ne_eq, not_false_eq_true, ite_true, ite_false, card_insert_of_notMem h,
      smul_zero, add_zero, pow_succ', mul_assoc, mul_smul, countAt]

private theorem noise_effect {s : ℕ} {c : (Fin s → Fin 4) → ℂ}
    (h : effect (∑ w, c w • word w)) (S : Finset (Fin s))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : effect (noise c S t) := by
  induction S using Finset.induction_on with
  | empty => simpa [noise, countAt] using h
  | @insert i S hi ih =>
    rw [noise_step c S i hi]
    exact mix ih (effect_reset i ih) ht

private noncomputable def gen {s : ℕ} (A : Op s) := ∑ i, (A - reset i A)

private theorem gen_eq {s : ℕ} (A : Op s) :
    ((1 / 4 : ℝ) : ℂ) • ∑ i : Fin s, ∑ a : Fin 3,
      (A - site i a.succ * A * site i a.succ) = gen A := by
  rw [gen, Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [reset, Fin.sum_univ_succ (n := 3), site_zero, Matrix.one_mul, Matrix.mul_one,
    Finset.sum_sub_distrib, sum_const, card_univ, Fintype.card_fin]
  push_cast
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  push_cast
  module

private theorem gen_herm {s : ℕ} {A : Op s} (ha : effect A) : (gen A).IsHermitian := by
  rw [IsHermitian, gen, conjTranspose_sum]
  refine sum_congr rfl fun i _ => ?_
  exact ((nonneg_iff_posSemidef.mp ha.1).1.sub
    (nonneg_iff_posSemidef.mp (positive i ha.1)).1).eq

private theorem gen_sum {s : ℕ} (c : (Fin s → Fin 4) → ℂ) :
    gen (∑ w, c w • word w) = ∑ w, (countAt univ w : ℂ) • (c w • word w) := by
  unfold gen
  simp_rw [reset_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [countAt, Nat.cast_smul_eq_nsmul, ← sum_const, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [reset_word]
  by_cases h : w i = 0 <;> simp [h]

open Polynomial

-- Rescale both intervals. The factor two in the range cancels the
-- half in the change of variable, giving k² exactly.
private theorem endpoint {k : ℕ} {P : ℝ[X]} (hd : P.natDegree ≤ k)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, P.eval x ∈ Set.Icc (0 : ℝ) 1) :
    |(derivative P).eval 1| ≤ (k : ℝ) ^ 2 := by
  let u : ℝ[X] := C (1 / 2) * (X + 1)
  let T := C 2 * P.comp u - 1
  have hu : u.natDegree ≤ 1 := by
    unfold u
    apply le_trans (natDegree_C_mul_le _ _)
    simp
  have ht : T.natDegree ≤ k := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_comp]
    exact (Nat.mul_le_mul hd hu).trans (by simp)
  have hv (x) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |T.eval x| ≤ 1 := by
    have g := h (1 / 2 * (x + 1)) (by constructor <;> linarith only [hx.1, hx.2])
    simp only [T, u, eval_sub, eval_mul, eval_C, eval_one, eval_comp, eval_add, eval_X]
    exact abs_le.mpr ⟨by linarith only [g.1], by linarith only [g.2]⟩
  have e : (derivative T).eval 1 = (derivative P).eval 1 := by
    norm_num [T, u, derivative_comp, derivative_C_mul, eval_comp]
    ring
  have upper (Q : ℝ[X]) (hd' : Q.natDegree ≤ k) (hQ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Q.eval x| ≤ 1) :
      (derivative Q).eval 1 ≤ (k : ℝ) ^ 2 := by
    have z := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 1)
      (le_refl (1 : ℝ)) (degree_le_of_natDegree_le hd') hQ
    simpa only [Function.iterate_one, Chebyshev.derivative_T_eval_one, Int.cast_natCast] using z
  rw [← e]
  refine abs_le.mpr ⟨?_, upper T ht hv⟩
  have z := upper (-T) (by simpa using ht) (by simpa using hv)
  rw [map_neg, eval_neg] at z
  exact neg_le.mp z

private noncomputable def form {I : Type} [Fintype I] (A : Matrix I I ℂ) (v : I → ℂ) :=
  (star v ⬝ᵥ (A *ᵥ v)).re

private theorem form_effect {s : ℕ} {A : Op s} (ha : effect A) (v : Config s → ℂ)
    (hv : star v ⬝ᵥ v = 1) : form A v ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(nonneg_iff_posSemidef.mp ha.1).re_dotProduct_nonneg v, ?_⟩
  have h := (nonneg_iff_posSemidef.mp ha.2).re_dotProduct_nonneg v
  rw [sub_mulVec, one_mulVec, dotProduct_sub, hv, RCLike.re_to_complex, Complex.sub_re,
    Complex.one_re] at h
  exact sub_nonneg.mp h

private theorem form_bound {s k : ℕ} {A : Op s} {c : (Fin s → Fin 4) → ℂ}
    (ha : effect A) (hc : ∀ w, k < countAt univ w → c w = 0) (he : A = ∑ w, c w • word w)
    (v : Config s → ℂ) (hv : star v ⬝ᵥ v = 1) :
    |form (gen A) v| ≤ (k : ℝ) ^ 2 := by
  subst A
  let a := fun w => form (c w • word w) v
  let P : ℝ[X] := ∑ w, C (a w) * X ^ countAt univ w
  have hd : P.natDegree ≤ k := by
    apply natDegree_sum_le_of_forall_le
    intro w _
    by_cases h : k < countAt univ w
    · simp [a, form, hc w h]
    · exact (natDegree_C_mul_le _ _).trans (by simpa using le_of_not_gt h)
  have ev (t : ℝ) : P.eval t = form (noise c univ t) v := by
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, noise, form,
      Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [mul_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, ← Complex.ofReal_pow,
      Complex.re_ofReal_mul, mul_comm]
    rfl
  have ed : (derivative P).eval 1 = form (gen (∑ w, c w • word w)) v := by
    rw [gen_sum]
    simp only [P, derivative_sum, derivative_C_mul_X_pow, eval_finsetSum,
      eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, form,
      Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul,
      ← Complex.ofReal_natCast, Complex.re_ofReal_mul, mul_comm]
    rfl
  rw [← ed]
  exact endpoint hd fun t ht => (ev t).symm ▸ form_effect (noise_effect ha univ ht) v hv

private theorem upper {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}
    {b : ℝ} (ha : A.IsHermitian) (h : ∀ v, star v ⬝ᵥ v = 1 → form A v ≤ b) :
    A ≤ (b : ℂ) • (1 : Matrix I I ℂ) := by
  rw [← RCLike.ofReal_eq_complex_ofReal, ← RCLike.real_smul_eq_coe_smul,
    ← Algebra.algebraMap_eq_smul_one]
  apply le_algebraMap_of_spectrum_le _ ha.isSelfAdjoint
  rw [ha.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  let u := ha.eigenvectorBasis i
  let v := u.ofLp
  have hv : star v ⬝ᵥ v = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct u u]
    exact inner_self_eq_one_of_norm_eq_one (ha.eigenvectorBasis.norm_eq_one i)
  have he : A *ᵥ v = (ha.eigenvalues i : ℂ) • v :=
    (ha.mulVec_eigenvectorBasis i).trans (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _)
  have h' := h v hv
  rwa [form, he, dotProduct_smul, smul_eq_mul, hv, mul_one, Complex.ofReal_re] at h'

private theorem norm_bound {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}
    {b : ℝ} (ha : A.IsHermitian) (h : ∀ v, star v ⬝ᵥ v = 1 → |form A v| ≤ b)
    (v : I → ℂ) : (star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)).re ≤ b ^ 2 * (star v ⬝ᵥ v).re := by
  let D := (b : ℂ) • (1 : Matrix I I ℂ)
  have hp : 0 ≤ D - A := sub_nonneg.mpr (upper ha fun u hu => (abs_le.mp (h u hu)).2)
  have hm : 0 ≤ D + A := by
    rw [← sub_neg_eq_add, sub_nonneg]
    apply upper ha.neg
    intro u hu
    have he : form (-A) u = -form A u := by
      simp only [form, neg_mulVec, dotProduct_neg, Complex.neg_re]
    rw [he]
    exact neg_le.mp (abs_le.mp (h u hu)).1
  have ec : Commute D A := by simp [Commute, SemiconjBy, D]
  have hc : Commute (D - A) (D + A) :=
    ((Commute.refl D).sub_left ec.symm).add_right (ec.sub_left (Commute.refl A))
  have p := hc.mul_nonneg hp hm
  rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, ec.eq, add_comm (D * D),
    add_sub_add_left_eq_sub] at p
  unfold D at p
  rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, ← sq, ← Complex.ofReal_pow] at p
  have hv := (nonneg_iff_posSemidef.mp p).re_dotProduct_nonneg v
  rw [RCLike.re_to_complex, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, sub_nonneg] at hv
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ha.eq]
  exact hv

end S174Aux

open S174Aux

theorem S174 : QPCP.Statement.S174 := by
  intro s k A _ σ W wt ha ha' hrep L
  obtain ⟨c, hc, he⟩ := hrep
  have heff : effect A := ⟨ha.nonneg, ha'.nonneg⟩
  have hL : L = gen A := gen_eq A
  rw [hL]
  exact norm_bound (gen_herm heff) (form_bound (k := k) (c := c) heff hc he)

end QPCP.Proof
