import QPCP.Statements

namespace QPCP.Proof

open Finset Matrix
open scoped ComplexOrder MatrixOrder
open Classical

-- Continuation 20, Theorem 16.1. A joint outcome is good for k if
-- each flag where it is true commutes with k.
namespace S197Aux

private theorem joint_list {R : Type} [Ring R] [StarRing R] (l : List R)
    (p : ∀ x ∈ l, IsStarProjection x) (c : ∀ x ∈ l, ∀ y ∈ l, Commute x y) :
    IsStarProjection l.prod ∧ ∀ x ∈ l, x * l.prod = l.prod := by
  induction l with
  | nil => simp [IsStarProjection.one]
  | cons a l ih =>
    have ha := p a List.mem_cons_self
    have inl {x} (hx : x ∈ l) : x ∈ a :: l := List.mem_cons_of_mem _ hx
    obtain ⟨pl, fixed⟩ := ih (fun x hx => p x (inl hx))
      (fun x hx y hy => c x (inl hx) y (inl hy))
    have ac := Commute.list_prod_right l a (fun y hy => c a List.mem_cons_self y (inl hy))
    rw [List.prod_cons]
    refine ⟨ha.mul pl ac, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [← mul_assoc, ha.isIdempotentElem.eq]
    · rw [← mul_assoc, (c x (inl hx) a List.mem_cons_self).eq, mul_assoc, fixed x hx]

private noncomputable def pick {ι : Type} [DecidableEq ι] (H : Matrix ι ι ℂ) (s : Bool) :=
  if s then H else 1 - H

private noncomputable def pin {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (h : Fin n → Matrix ι ι ℂ) (s : Fin n → Bool) :=
  (List.ofFn fun a => pick (h a) (s a)).prod

private theorem pick_commute {ι : Type} [Fintype ι] [DecidableEq ι] {H K : Matrix ι ι ℂ}
    (c : Commute H K) (s t : Bool) : Commute (pick H s) (pick K t) := by
  have hs : Commute (pick H s) K := by
    cases s
    · exact (Commute.one_left K).sub_left c
    · exact c
  cases t
  · exact (Commute.one_right _).sub_right hs
  · exact hs

private theorem joint {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {h : Fin n → Matrix ι ι ℂ} (hp : ∀ i, IsStarProjection (h i))
    (c : ∀ i j, h i * h j = h j * h i) (s : Fin n → Bool) :
    IsStarProjection (pin h s) ∧ ∀ a, pick (h a) (s a) * pin h s = pin h s := by
  let l := List.ofFn fun a => pick (h a) (s a)
  have p (x) (hx : x ∈ l) : IsStarProjection x := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    unfold pick
    split
    · exact hp i
    · exact (hp i).one_sub
  have comm (x) (hx : x ∈ l) (y) (hy : y ∈ l) : Commute x y := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    exact pick_commute (c i j) _ _
  obtain ⟨pl, fixed⟩ := joint_list l p comm
  exact ⟨pl, fun a => fixed _ (List.mem_ofFn.mpr ⟨a, rfl⟩)⟩

private theorem complete {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (h : Fin n → Matrix ι ι ℂ) : ∑ s, pin h s = 1 := by
  induction n with
  | zero => simp [pin]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
    have factor (b : Bool) (s : Fin n → Bool) :
        pin h (e (b, s)) = pick (h 0) b * pin (fun i => h i.succ) s := by
      simp [pin, e, List.ofFn_succ]
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [factor, ← Matrix.mul_sum, ih, Matrix.mul_one]
    simp [pick]

private theorem flag {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {h : Fin n → Matrix ι ι ℂ} (hp : ∀ i, IsStarProjection (h i))
    (c : ∀ i j, h i * h j = h j * h i) (s : Fin n → Bool) (i : Fin n) :
    h i * pin h s = if s i then pin h s else 0 := by
  have a := (joint hp c s).2 i
  cases e : s i <;> simpa [pick, e, Matrix.sub_mul] using a

private theorem separate {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {h : Fin n → Matrix ι ι ℂ} (hp : ∀ i, IsStarProjection (h i))
    (c : ∀ i j, h i * h j = h j * h i) {s t : Fin n → Bool} (st : s ≠ t)
    (K : Matrix ι ι ℂ) (agree : ∀ a, s a ≠ t a → h a * K = K * h a) :
    pin h s * K * pin h t = 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp st
  have right := congrArg Matrix.conjTranspose (flag hp c s a)
  rw [conjTranspose_mul, show (h a)ᴴ = h a from (hp a).isSelfAdjoint,
    show (pin h s)ᴴ = pin h s from (joint hp c s).1.isSelfAdjoint] at right
  have e : pin h s * h a * K * pin h t = pin h s * K * (h a * pin h t) := by
    rw [Matrix.mul_assoc (pin h s) (h a), agree a ha, ← Matrix.mul_assoc, Matrix.mul_assoc]
  rw [right, flag hp c t] at e
  have adj : (pin h s)ᴴ = pin h s := (joint hp c s).1.isSelfAdjoint
  cases es : s a <;> cases et : t a <;> simp [es, et, adj] at ha e
  · exact e.symm
  · exact e

private theorem subtotal {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {h : Fin n → Matrix ι ι ℂ} (hp : ∀ i, IsStarProjection (h i))
    (c : ∀ i j, h i * h j = h j * h i) (S : Finset (Fin n → Bool)) :
    IsStarProjection (∑ s ∈ S, pin h s) := by
  refine IsStarProjection.sum (fun s _ => (joint hp c s).1) ?_
  intro s _ t _ hst
  apply ((joint hp c s).1.isSelfAdjoint.isStarOrtho_iff_mul_eq_zero
    (joint hp c t).1.isSelfAdjoint).mpr
  simpa only [Matrix.mul_one] using separate hp c hst 1 (fun a _ => by simp)

private noncomputable def good {ι : Type} [Fintype ι] {n : ℕ}
    (h : Fin n → Matrix ι ι ℂ) (K : Matrix ι ι ℂ) :=
  univ.filter (fun s : Fin n → Bool => ∀ a, s a = true → h a * K = K * h a)

private noncomputable def cut {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (h : Fin n → Matrix ι ι ℂ) (K : Matrix ι ι ℂ) :=
  ∑ s ∈ good h K, pin h s

private theorem good_sum {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {h : Fin n → Matrix ι ι ℂ} (hp : ∀ i, IsStarProjection (h i))
    (c : ∀ i j, h i * h j = h j * h i) (K : Matrix ι ι ℂ) :
    cut h K * K * cut h K = ∑ s ∈ good h K, pin h s * K * pin h s := by
  unfold cut
  rw [Matrix.sum_mul, Matrix.sum_mul]
  refine sum_congr rfl fun s hs => ?_
  rw [Matrix.mul_sum]
  refine sum_eq_single_of_mem s hs fun t ht hts => separate hp c hts.symm K ?_
  intro a hst
  by_cases b : s a = true
  · exact (mem_filter.mp hs).2 a b
  · have z := Bool.eq_false_of_not_eq_true b
    rw [z, ne_comm] at hst
    exact (mem_filter.mp ht).2 a (Bool.eq_true_of_not_eq_false hst)

private noncomputable def loss {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (h : Fin n → Matrix ι ι ℂ) (K : Matrix ι ι ℂ) := 1 - cut h K

private noncomputable def pinch {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (h : Fin n → Matrix ι ι ℂ) (K : Matrix ι ι ℂ) := ∑ s, pin h s * K * pin h s

private theorem loss_eq {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (h : Fin n → Matrix ι ι ℂ) (K : Matrix ι ι ℂ) :
    loss h K = ∑ s ∈ (good h K)ᶜ, pin h s := by
  have hsum := sum_add_sum_compl (good h K) (pin h)
  rw [complete] at hsum
  exact (eq_sub_of_add_eq' hsum).symm

-- Every omitted outcome has some true flag not commuting with K.
private theorem charge {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {h : Fin n → Matrix ι ι ℂ} (hp : ∀ i, IsStarProjection (h i))
    (c : ∀ i j, h i * h j = h j * h i) (K : Matrix ι ι ℂ) :
    loss h K ≤ ∑ a ∈ univ.filter (fun a => h a * K ≠ K * h a), h a := by
  let N := univ.filter (fun a => h a * K ≠ K * h a)
  let F (s : Fin n → Bool) (a : Fin n) := if s a then pin h s else 0
  have pos (s a) : 0 ≤ F s a := by
    unfold F
    split
    · exact (joint hp c _).1.nonneg
    · exact le_rfl
  have total (a) : ∑ s, F s a = h a := by
    simp only [F, ← flag hp c, ← Matrix.mul_sum, complete, Matrix.mul_one]
  calc
    _ = ∑ s ∈ (good h K)ᶜ, pin h s := loss_eq h K
    _ ≤ ∑ s ∈ (good h K)ᶜ, ∑ a ∈ N, F s a := by
      refine sum_le_sum fun s hs => ?_
      have bad : ∃ a, s a = true ∧ h a * K ≠ K * h a := by simpa [good] using hs
      obtain ⟨a, ha, hk⟩ := bad
      have ha' : a ∈ N := mem_filter.mpr ⟨mem_univ _, hk⟩
      exact (show pin h s = F s a by simp [F, ha]).le.trans
        (single_le_sum (fun i _ => pos s i) ha')
    _ ≤ ∑ s, ∑ a ∈ N, F s a := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun s _ _ => sum_nonneg fun a _ => pos s a)
    _ = _ := by rw [sum_comm]; simp only [total, N]

private theorem compress {ι : Type} [Fintype ι] [DecidableEq ι]
    {P K : Matrix ι ι ℂ} (hp : IsStarProjection P) (hk : IsStarProjection K) :
    0 ≤ P * K * P ∧ P * K * P ≤ P := by
  have lo := hk.nonneg.posSemidef.conjTranspose_mul_mul_same P
  have hi := hk.one_sub_nonneg.posSemidef.conjTranspose_mul_mul_same P
  rw [show Pᴴ = P from hp.isSelfAdjoint] at lo hi
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hp.isIdempotentElem.eq] at hi
  exact ⟨lo.nonneg, Matrix.le_iff.mpr hi⟩

private theorem interval {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {h : Fin n → Matrix ι ι ℂ} (hp : ∀ i, IsStarProjection (h i))
    (c : ∀ i j, h i * h j = h j * h i) {K : Matrix ι ι ℂ} (hk : IsStarProjection K) :
    cut h K * K * cut h K ≤ pinch h K ∧
    pinch h K ≤ cut h K * K * cut h K + loss h K := by
  rw [good_sum hp c, loss_eq, pinch,
    ← sum_add_sum_compl (good h K) (fun s => pin h s * K * pin h s)]
  exact ⟨le_add_of_nonneg_right (sum_nonneg fun s _ => (compress (joint hp c s).1 hk).1),
    add_le_add le_rfl (sum_le_sum fun s _ => (compress (joint hp c s).1 hk).2)⟩

private theorem scale_le {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (h : A ≤ B) {c : ℝ} (hc : 0 ≤ c) : (c : ℂ) • A ≤ (c : ℂ) • B := by
  rw [Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.mp h).smul (show (0 : ℂ) ≤ (c : ℂ) by exact_mod_cast hc)

-- Weighted Cauchy–Schwarz, from the square of t X - Y.
private theorem young {ι : Type} [Fintype ι] [DecidableEq ι]
    (X Y : Matrix ι ι ℂ) {t : ℝ} (ht : 0 < t) :
    (X + Y)ᴴ * (X + Y) ≤ ((1 + t : ℝ) : ℂ) • (Xᴴ * X) +
      ((1 + 1 / t : ℝ) : ℂ) • (Yᴴ * Y) := by
  have h := (posSemidef_conjTranspose_mul_self ((t : ℂ) • X - Y)).smul
    (show (0 : ℂ) ≤ ↑(1 / t : ℝ) by exact_mod_cast (show 0 ≤ 1 / t by positivity))
  have eq : (↑(1 / t : ℝ) : ℂ) * t = 1 := by
    rw [← Complex.ofReal_mul, one_div_mul_cancel ht.ne', Complex.ofReal_one]
  rw [conjTranspose_sub, conjTranspose_smul, show star (t : ℂ) = (t : ℂ) by simp] at h
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    smul_sub, smul_smul, ← mul_assoc, eq, one_mul, one_smul] at h
  rw [Matrix.le_iff, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
  convert h using 1
  abel

private theorem gram {ι : Type} [Fintype ι] [DecidableEq ι] {K P : Matrix ι ι ℂ}
    (hk : IsStarProjection K) (hp : IsStarProjection P) :
    (K * P)ᴴ * (K * P) = P * K * P := by
  rw [conjTranspose_mul, show Kᴴ = K from hk.isSelfAdjoint, show Pᴴ = P from hp.isSelfAdjoint,
    ← Matrix.mul_assoc, Matrix.mul_assoc P K, hk.isIdempotentElem.eq]

private theorem split_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    {P K : Matrix ι ι ℂ} (hp : IsStarProjection P) (hk : IsStarProjection K)
    {t : ℝ} (ht : 0 < t) :
    K ≤ ((1 + t : ℝ) : ℂ) • (P * K * P) + ((1 + 1 / t : ℝ) : ℂ) • (1 - P) ∧
    P * K * P ≤ ((1 + t : ℝ) : ℂ) • K + ((1 + 1 / t : ℝ) : ℂ) • (1 - P) := by
  have lo := young (K * P) (K * (1 - P)) ht
  have hi := young K (-(K * (1 - P))) ht
  rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one, gram hk hp, gram hk hp.one_sub,
    show Kᴴ = K from hk.isSelfAdjoint, hk.isIdempotentElem.eq] at lo
  rw [show K + -(K * (1 - P)) = K * P by rw [Matrix.mul_sub, Matrix.mul_one]; abel,
    conjTranspose_neg, neg_mul_neg, gram hk hp, gram hk hp.one_sub,
    show Kᴴ = K from hk.isSelfAdjoint, hk.isIdempotentElem.eq] at hi
  have p := scale_le (compress hp.one_sub hk).2 (by positivity : 0 ≤ 1 + 1 / t)
  exact ⟨lo.trans (add_le_add le_rfl p), hi.trans (add_le_add le_rfl p)⟩

private theorem local_bounds {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {h : Fin n → Matrix ι ι ℂ} (hp : ∀ i, IsStarProjection (h i))
    (c : ∀ i j, h i * h j = h j * h i) {K : Matrix ι ι ℂ} (hk : IsStarProjection K)
    {t : ℝ} (ht : 0 < t) :
    K ≤ ((1 + t : ℝ) : ℂ) • pinch h K + ((1 + 1 / t : ℝ) : ℂ) • loss h K ∧
    pinch h K ≤ ((1 + t : ℝ) : ℂ) • K + ((2 + 1 / t : ℝ) : ℂ) • loss h K := by
  obtain ⟨lo, hi⟩ := interval hp c hk
  have p : IsStarProjection (cut h K) := subtotal hp c _
  obtain ⟨a, b⟩ := split_bound p hk ht
  refine ⟨a.trans (add_le_add (scale_le lo (by positivity)) le_rfl), ?_⟩
  refine hi.trans ((add_le_add b le_rfl).trans_eq ?_)
  unfold loss
  rw [add_assoc, show 2 + 1 / t = 1 + 1 / t + 1 by ring, Complex.ofReal_add (1 + 1 / t) 1,
    Complex.ofReal_one, add_smul, one_smul]

-- Swap the sums. Each A-projector is charged at most ν times.
private theorem incidence {ι : Type} [Fintype ι] [DecidableEq ι] {n m : ℕ}
    {h : Fin n → Matrix ι ι ℂ} (hp : ∀ i, IsStarProjection (h i))
    (c : ∀ i j, h i * h j = h j * h i) (k : Fin m → Matrix ι ι ℂ) (v : ℝ)
    (deg : ∀ a, ((univ.filter fun b => h a * k b ≠ k b * h a).card : ℝ) ≤ v) :
    ∑ b, loss h (k b) ≤ (v : ℂ) • ∑ a, h a := by
  calc
    _ ≤ ∑ b, ∑ a ∈ univ.filter (fun a => h a * k b ≠ k b * h a), h a :=
      sum_le_sum fun b _ => charge hp c (k b)
    _ = ∑ a, ∑ _b ∈ univ.filter (fun b => h a * k b ≠ k b * h a), h a := by
      simp only [sum_filter]
      rw [sum_comm]
    _ ≤ _ := by
      rw [Finset.smul_sum]
      refine sum_le_sum fun a _ => ?_
      rw [sum_const, ← Nat.cast_smul_eq_nsmul ℂ, Matrix.le_iff, ← sub_smul]
      exact (hp a).nonneg.posSemidef.smul (sub_nonneg.mpr (by exact_mod_cast deg a))

-- No division is needed when the incidence is zero.
private theorem commute_case {ι : Type} [Fintype ι] [DecidableEq ι] {n m : ℕ}
    {h : Fin n → Matrix ι ι ℂ} (hp : ∀ i, IsStarProjection (h i))
    (c : ∀ i j, h i * h j = h j * h i) (k : Fin m → Matrix ι ι ℂ)
    (hk : ∀ b, IsStarProjection (k b)) (z : ∑ b, loss h (k b) ≤ 0) :
    ∑ b, pinch h (k b) = ∑ b, k b := by
  have nn (b) : 0 ≤ loss h (k b) := (subtotal hp c (good h (k b))).one_sub_nonneg
  refine sum_congr rfl fun b _ => ?_
  have hz := le_antisymm ((single_le_sum (fun i _ => nn i) (mem_univ b)).trans z) (nn b)
  have full : cut h (k b) = 1 := (sub_eq_zero.mp hz).symm
  have hi := interval hp c (hk b)
  rw [hz, full, Matrix.one_mul, Matrix.mul_one, add_zero] at hi
  exact le_antisymm hi.2 hi.1

-- Both comparisons use the same coefficient matching:
-- 1 + (β + 1/t) ν = 1 + t.
private theorem balance {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (A : Matrix ι ι ℂ) (X Y R : Fin m → Matrix ι ι ℂ)
    {v t β : ℝ} (ht : 0 < t) (hb : 0 ≤ β) (root : t ^ 2 = (β * t + 1) * v)
    (price : ∑ b, R b ≤ (v : ℂ) • A)
    (point : ∀ b, X b ≤ ((1 + t : ℝ) : ℂ) • Y b + ((β + 1 / t : ℝ) : ℂ) • R b) :
    A + ∑ b, X b ≤ ((1 + t : ℝ) : ℂ) • (A + ∑ b, Y b) := by
  have coeff : (β + 1 / t) * v = t := by
    field_simp
    linear_combination -root
  have p := scale_le price (by positivity : 0 ≤ β + 1 / t)
  rw [smul_smul, ← Complex.ofReal_mul, coeff] at p
  have h := sum_le_sum (s := univ) fun b _ => point b
  rw [sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum] at h
  refine (add_le_add le_rfl (h.trans (add_le_add le_rfl p))).trans_eq ?_
  simp only [smul_add, Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
  abel

end S197Aux

open S197Aux

theorem S197 : QPCP.Statement.S197 := by
  intro ι _ _ n m h k hp kp comm _ Pin MA HA HB H Ht ν Cm Cp
  have deg (a) : ((univ.filter fun b => h a * k b ≠ k b * h a).card : ℝ) ≤ ν := by
    unfold ν
    exact_mod_cast (Finset.le_sup (f := fun i =>
      (univ.filter fun b => h i * k b ≠ k b * h i).card) (mem_univ a))
  have price := incidence hp comm k ν deg
  have expand : MA HB = ∑ b, pinch h (k b) := by
    unfold HB MA
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    rw [sum_comm]
    rfl
  unfold H Ht
  rw [expand]
  have vn : 0 ≤ ν := Nat.cast_nonneg _
  rcases vn.eq_or_lt with zero | pos
  · rw [← zero, Complex.ofReal_zero, zero_smul] at price
    rw [commute_case hp comm k kp price]
    simp [Cm, Cp, HB, ← zero, PosSemidef.zero]
  -- The positive roots equalize the coefficients of the two colours.
  let a := (ν + Real.sqrt (ν ^ 2 + 4 * ν)) / 2
  let b := ν + Real.sqrt (ν ^ 2 + ν)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have ra : a ^ 2 = (1 * a + 1) * ν := by
    unfold a
    linear_combination (1 / 4) * Real.sq_sqrt (by positivity : 0 ≤ ν ^ 2 + 4 * ν)
  have rb : b ^ 2 = (2 * b + 1) * ν := by
    unfold b
    linear_combination Real.sq_sqrt (by positivity : 0 ≤ ν ^ 2 + ν)
  constructor
  · exact Matrix.le_iff.mp (balance HA k (fun i => pinch h (k i)) _ ha zero_le_one
      ra price fun i => (local_bounds hp comm (kp i) ha).1)
  · have cp : Cp = 1 + b := add_assoc _ _ _
    rw [cp]
    exact Matrix.le_iff.mp (balance HA (fun i => pinch h (k i)) k _ hb zero_le_two
      rb price fun i => (local_bounds hp comm (kp i) hb).2)

end QPCP.Proof
