import QPCP.Statements

namespace QPCP.Proof

open Finset Matrix
open scoped ComplexOrder

-- Volume I, Proposition 3.2. Split off the first test on the right.
-- Keep the expected squared norm, so the induction also applies to
-- unnormalized inputs produced by earlier tests.
namespace S183Aux

private noncomputable def mass {ι : Type} [Fintype ι] (x : ι → ℂ) := (star x ⬝ᵥ x).re

private theorem nn {ι : Type} [Fintype ι] (x : ι → ℂ) : 0 ≤ mass x :=
  (Complex.le_def.mp (dotProduct_star_self_nonneg x)).1

private theorem gram {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    energyOn (Aᴴ * A) x = mass (A *ᵥ x) := by
  rw [mass, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  rfl

private theorem proj {ι : Type} [Fintype ι] {A : Matrix ι ι ℂ} (ha : IsStarProjection A)
    (x : ι → ℂ) : energyOn A x = mass (A *ᵥ x) := by
  rw [← gram, show Aᴴ = A from ha.isSelfAdjoint, show A * A = A from ha.isIdempotentElem]

private theorem complement {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    energyOn (1 - A) x = mass x - energyOn A x := by
  simp only [energyOn, mass, sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re]

private theorem average {ι J : Type} [Fintype ι] [Fintype J] (A : J → Matrix ι ι ℂ)
    (c : ℝ) (x : ι → ℂ) :
    energyOn ((c : ℂ) • ∑ j, A j) x = c * ∑ j, energyOn (A j) x := by
  simp only [energyOn, smul_mulVec, sum_mulVec, dotProduct_smul, dotProduct_sum, smul_eq_mul,
    Complex.re_ofReal_mul, Complex.re_sum]

private noncomputable def seq {ι : Type} [Fintype ι] [DecidableEq ι] {m t : ℕ}
    (h : Fin m → Matrix ι ι ℂ) (i : Fin t → Fin m) :=
  (List.ofFn fun j : Fin t => 1 - h (i (Fin.rev j))).prod

private noncomputable def survive {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (h : Fin m → Matrix ι ι ℂ) (t : ℕ) (x : ι → ℂ) :=
  1 / (m : ℝ) ^ t * ∑ i : Fin t → Fin m, mass (seq h i *ᵥ x)

private theorem initial {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (h : Fin m → Matrix ι ι ℂ) (x : ι → ℂ) : survive h 0 x = mass x := by
  simp [survive, seq]

private theorem recur {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (h : Fin m → Matrix ι ι ℂ) (t : ℕ) (x : ι → ℂ) :
    survive h (t + 1) x = 1 / (m : ℝ) * ∑ j, survive h t ((1 - h j) *ᵥ x) := by
  let e := Fin.consEquiv (fun _ : Fin (t + 1) => Fin m)
  have step (j : Fin m) (i : Fin t → Fin m) :
      seq h (e (j, i)) = seq h i * (1 - h j) := by
    simp only [seq, e, Fin.consEquiv_apply, List.ofFn_succ', Fin.rev_castSucc, Fin.rev_last,
      Fin.cons_succ, Fin.cons_zero, List.concat_eq_append, List.prod_append,
      List.prod_singleton]
  unfold survive
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [step, ← mulVec_mulVec, ← Finset.mul_sum]
  rw [pow_succ', one_div, mul_inv, ← mul_assoc, one_div, one_div]

private theorem rejection {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (hm : 0 < (m : ℝ)) (h : Fin m → Matrix ι ι ℂ) (t : ℕ) (x : ι → ℂ) :
    energyOn (((1 / (m : ℝ) ^ t : ℝ) : ℂ) •
      ∑ i : Fin t → Fin m, (1 - (seq h i)ᴴ * seq h i)) x = mass x - survive h t x := by
  rw [average]
  simp only [complement, gram, sum_sub_distrib, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_sub, survive]
  rw [← mul_assoc, one_div, inv_mul_cancel₀ (pow_ne_zero _ hm.ne'), one_mul]

private theorem two_terms {ι : Type} [Fintype ι] (u v : ι → ℂ) :
    mass (u + v) ≤ 2 * mass u + 2 * mass v := by
  have h : mass (u + v) + mass (u - v) = 2 * mass u + 2 * mass v := by
    simp only [mass, star_add, star_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
      dotProduct_sub, Complex.add_re, Complex.sub_re]
    ring
  exact (le_add_of_nonneg_right (nn _)).trans_eq h

-- For a fixed reference y, carry twice the squared distance to y as
-- a potential. The increase in loss plus potential costs at most 4⟨y,h y⟩.
private theorem step {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (ha : IsStarProjection A) (x y : ι → ℂ) :
    mass x + 2 * mass ((1 - A) *ᵥ x - y) ≤
      mass ((1 - A) *ᵥ x) + 2 * mass (x - y) + 4 * energyOn A y := by
  let P := 1 - A
  have split (v : ι → ℂ) : mass (P *ᵥ v) = mass v - mass (A *ᵥ v) := by
    rw [← proj ha.one_sub, complement, proj ha]
  have same : P *ᵥ (P *ᵥ x - y) = P *ᵥ (x - y) := by
    rw [mulVec_sub, mulVec_mulVec, show P * P = P from ha.one_sub.isIdempotentElem, mulVec_sub]
  have off : A *ᵥ (P *ᵥ x - y) = -(A *ᵥ y) := by
    rw [mulVec_sub, mulVec_mulVec, show A * P = 0 from ha.mul_one_sub_self, zero_mulVec, zero_sub]
  have eq := split (P *ᵥ x - y)
  rw [same, split, off, show mass (-(A *ᵥ y)) = mass (A *ᵥ y) by
    simp only [mass, star_neg, neg_dotProduct, dotProduct_neg, neg_neg]] at eq
  have b := two_terms (A *ᵥ (x - y)) (A *ᵥ y)
  rw [← mulVec_add, sub_add_cancel] at b
  change mass x + 2 * mass (P *ᵥ x - y) ≤ _
  rw [proj ha, split x]
  linear_combination b - 2 * eq

private theorem mean_const {m : ℕ} (hm : 0 < (m : ℝ)) (r : ℝ) :
    1 / (m : ℝ) * ∑ _ : Fin m, r = r := by
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, one_div,
    inv_mul_cancel₀ hm.ne', one_mul]

private theorem accept {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {h : Fin m → Matrix ι ι ℂ} (hp : ∀ i, IsStarProjection (h i)) (hm : 0 < (m : ℝ))
    (x : ι → ℂ) :
    1 / (m : ℝ) * ∑ j, mass ((1 - h j) *ᵥ x) =
      mass x - 1 / (m : ℝ) * ∑ j, energyOn (h j) x := by
  have he (j) : mass ((1 - h j) *ᵥ x) = mass x - energyOn (h j) x :=
    (proj (hp j).one_sub x).symm.trans (complement _ x)
  simp only [he, sum_sub_distrib, mul_sub, mean_const hm]

private theorem attenuate {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {h : Fin m → Matrix ι ι ℂ} (hp : ∀ i, IsStarProjection (h i)) (hm : 0 < (m : ℝ))
    {e : ℝ} (he : 0 ≤ 1 - e)
    (lo : ∀ x, e * mass x ≤ 1 / (m : ℝ) * ∑ j, energyOn (h j) x)
    (t : ℕ) (x : ι → ℂ) :
    survive h t x ≤ (1 - e) ^ t * mass x := by
  induction t generalizing x with
  | zero => simp [initial]
  | succ t ih =>
    rw [recur]
    refine (mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => ih ((1 - h j) *ᵥ x)) (by positivity)).trans ?_
    rw [← Finset.mul_sum, mul_left_comm (1 / (m : ℝ)), accept hp hm, pow_succ, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg he _)
    rw [sub_mul, one_mul]
    exact sub_le_sub_left (lo x) _

private theorem loss {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {h : Fin m → Matrix ι ι ℂ} (hp : ∀ i, IsStarProjection (h i)) (hm : 0 < (m : ℝ))
    (t : ℕ) (x y : ι → ℂ) :
    mass x ≤ survive h t x + 2 * mass (x - y) +
      4 * (t : ℝ) * (1 / (m : ℝ) * ∑ j, energyOn (h j) y) := by
  induction t generalizing x with
  | zero =>
    simp only [initial, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (nn _))
  | succ t ih =>
    let E := 1 / (m : ℝ) * ∑ j, energyOn (h j) y
    have point (j : Fin m) : mass x ≤ survive h t ((1 - h j) *ᵥ x) +
        (2 * mass (x - y) + 4 * (t : ℝ) * E) + 4 * energyOn (h j) y := by
      unfold E
      linear_combination ih ((1 - h j) *ᵥ x) + step (hp j) x y
    have a := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun j _ => point j)
      (by positivity : 0 ≤ 1 / (m : ℝ))
    rw [mean_const hm, sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, mul_add,
      mul_add, mean_const hm, ← recur] at a
    refine a.trans_eq ?_
    unfold E
    rw [Nat.cast_succ]
    ring

end S183Aux

open S183Aux

theorem S183 : QPCP.Statement.S183 := by
  intro ι _ _ m t h e hm _ hp H low att Q B
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  have unit (v : ι → ℂ) (hv : IsStateOn v) : mass v = 1 :=
    congrArg Complex.re (show star v ⬝ᵥ v = 1 from hv)
  have hB (v : ι → ℂ) : energyOn B v = mass v - survive h t v := rejection hm' h t v
  have hH (v : ι → ℂ) : energyOn H v = 1 / (m : ℝ) * ∑ j, energyOn (h j) v :=
    average h _ v
  obtain ⟨y, hy, hyE⟩ := att
  rw [hH] at hyE
  have he : 0 ≤ 1 - e := by
    have a := accept hp hm' y
    rw [hyE, unit y hy] at a
    rw [← a]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => nn _)
  constructor
  · intro x hx
    have a := attenuate hp hm' he (fun v => (low v).trans_eq (hH v)) t x
    rw [unit x hx, mul_one] at a
    rw [hB, unit x hx]
    exact sub_le_sub_left a _
  · refine ⟨y, hy, ?_⟩
    rw [hB, unit y hy, le_min_iff]
    constructor
    · unfold survive
      exact sub_le_self _ (mul_nonneg (by positivity) (sum_nonneg fun _ _ => nn _))
    · have a := loss hp hm' t y y
      rw [unit y hy, sub_self, show mass (0 : ι → ℂ) = 0 by simp [mass],
        mul_zero, add_zero, hyE] at a
      exact sub_le_iff_le_add'.mpr a

end QPCP.Proof
