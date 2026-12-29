import QPCP.Statements

namespace QPCP.Proof

open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator StarRing

-- Consolidated report, R 13. Bisect the ordered cells. Each split costs
-- at most one cutoff commutator, and the two diagonal errors combine by
-- a maximum. Use interval width (number of gaps) to handle odd lengths.
namespace S158Aux

private noncomputable def harm (n : ℕ) := ∑ i ∈ range n, (1 : ℝ) / (i + 1 : ℝ)

private theorem mono {m n : ℕ} (h : m ≤ n) : harm m ≤ harm n :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => by positivity

-- Dropping the first floor(n/2) reciprocals leaves at least half a unit.
private theorem half (n : ℕ) (hn : 0 < n) : 1 ≤ 2 * (harm n - harm (n / 2)) := by
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  have le : n / 2 ≤ n := Nat.div_le_self _ _
  unfold harm
  rw [← sum_Ico_eq_sub _ le]
  calc
    _ ≤ 2 * ∑ _i ∈ Ico (n / 2) n, (1 : ℝ) / n := by
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul, ← mul_div_assoc, ← mul_div_assoc,
        mul_one, one_le_div pos]
      exact_mod_cast (show n ≤ 2 * (n - n / 2) by omega)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ zero_le_two
      refine sum_le_sum fun i hi => one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast (show i + 1 ≤ n from (mem_Ico.mp hi).2)

private theorem apart {ι : Type} [Fintype ι] [DecidableEq ι]
    {P R : Matrix ι ι ℂ} (hp : IsStarProjection P) (hr : 0 ≤ R) (h : P + R ≤ 1) :
    P * R = 0 := by
  have e := (hp.one_sub.mul_right_and_mul_left_of_nonneg_of_le hr
    (le_sub_iff_add_le'.mpr h)).2
  rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_self] at e

private theorem projection {ι : Type} [Fintype ι] [DecidableEq ι] {b : ℕ}
    {E : Fin b → Matrix ι ι ℂ} (hp : ∀ i, IsStarProjection (E i)) (one : ∑ i, E i = 1)
    (s : Finset (Fin b)) : IsStarProjection (∑ i ∈ s, E i) := by
  apply IsStarProjection.sum (fun i _ => hp i)
  intro i _ j _ ne
  apply ((hp i).isSelfAdjoint.isStarOrtho_iff_mul_eq_zero (hp j).isSelfAdjoint).mpr
  apply apart (hp i) (hp j).nonneg
  have le := sum_le_sum_of_subset_of_nonneg (subset_univ ({i, j} : Finset (Fin b)))
    (fun k _ _ => (hp k).nonneg)
  rwa [sum_pair ne, one] at le

private theorem ortho {ι : Type} [Fintype ι] [DecidableEq ι] {b : ℕ}
    {E : Fin b → Matrix ι ι ℂ} (hp : ∀ i, IsStarProjection (E i)) (one : ∑ i, E i = 1)
    {s t : Finset (Fin b)} (h : Disjoint s t) :
    (∑ i ∈ s, E i) * (∑ i ∈ t, E i) = 0 := by
  apply apart (projection hp one s) (projection hp one t).nonneg
  rw [← sum_union h, ← one]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => (hp i).nonneg

private noncomputable def err {ι : Type} [Fintype ι] {b : ℕ}
    (E : Fin b → Matrix ι ι ℂ) (A : Matrix ι ι ℂ) (s : Finset (Fin b)) :=
  (∑ i ∈ s, E i) * A * (∑ i ∈ s, E i) - ∑ i ∈ s, E i * A * E i

private theorem adj {ι : Type} [Fintype ι] [DecidableEq ι] {b : ℕ}
    {E : Fin b → Matrix ι ι ℂ} (hp : ∀ i, IsStarProjection (E i)) (one : ∑ i, E i = 1)
    {A : Matrix ι ι ℂ} (ha : A.IsHermitian) (s : Finset (Fin b)) :
    IsSelfAdjoint (err E A s) := by
  have h (P : Matrix ι ι ℂ) (he : IsStarProjection P) : IsSelfAdjoint (P * A * P) := by
    change (P * A * P)ᴴ = P * A * P
    rw [conjTranspose_mul, conjTranspose_mul, ha.eq, show Pᴴ = P from he.isSelfAdjoint,
      Matrix.mul_assoc]
  exact (h _ (projection hp one s)).sub (isSelfAdjoint_sum s fun i _ => h _ (hp i))

private theorem support {ι : Type} [Fintype ι] [DecidableEq ι] {b : ℕ}
    {E : Fin b → Matrix ι ι ℂ} (hp : ∀ i, IsStarProjection (E i)) (one : ∑ i, E i = 1)
    (A : Matrix ι ι ℂ) (s : Finset (Fin b)) :
    (∑ i ∈ s, E i) * err E A s = err E A s := by
  let P := ∑ i ∈ s, E i
  have he (i : Fin b) (hi : i ∈ s) : P * E i = E i :=
    ((projection hp one s).mul_right_and_mul_left_of_nonneg_of_le (hp i).nonneg
      (single_le_sum (fun j _ => (hp j).nonneg) hi)).2
  have h : P * P = P := (projection hp one s).isIdempotentElem
  unfold err
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h]
  congr 1
  rw [Matrix.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he i hi]

-- Across a cut the two off-diagonal blocks occur with opposite signs
-- in the commutator. Left multiplication by P - R corrects the signs.
private theorem across {ι : Type} [Fintype ι] [DecidableEq ι]
    {P R A Q : Matrix ι ι ℂ} (hp : IsStarProjection P) (hr : IsStarProjection R)
    (hpr : P * R = 0) (hpq : P * Q = 0) (hqp : Q * P = 0)
    (hrq : R * Q = R) (hqr : Q * R = R) :
    ‖P * A * R + R * A * P‖ ≤ ‖A * Q - Q * A‖ := by
  have off : (P - R) * (A * Q - Q * A) * (P + R) = P * A * R + R * A * P := by
    have q : Q * (P + R) = R := by rw [Matrix.mul_add, hqp, hqr, zero_add]
    have p : (P - R) * Q = -R := by rw [Matrix.sub_mul, hpq, hrq, zero_sub]
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc (P - R) Q A,
      Matrix.mul_assoc (P - R) (A * Q), Matrix.mul_assoc A Q, q, p]
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  have h := (hp.isSelfAdjoint.isStarOrtho_iff_mul_eq_zero hr.isSelfAdjoint).mpr hpr
  have aux : max ‖P‖ ‖R‖ ≤ 1 := max_le (hp.norm_le P) (hr.norm_le R)
  rw [← off]
  refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (h.norm_add.trans_le aux)).trans ?_)
  exact (l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (h.norm_sub.trans_le aux))

private theorem split_err {ι : Type} [Fintype ι] [DecidableEq ι] {b : ℕ}
    {E : Fin b → Matrix ι ι ℂ} (hp : ∀ i, IsStarProjection (E i)) (one : ∑ i, E i = 1)
    {A : Matrix ι ι ℂ} (ha : A.IsHermitian)
    {s t u : Finset (Fin b)} (hs : Disjoint s u) (ht : t ⊆ u) :
    let Q := ∑ i ∈ u, E i
    ‖err E A (s ∪ t)‖ ≤ max ‖err E A s‖ ‖err E A t‖ + ‖A * Q - Q * A‖ := by
  intro Q
  let P := ∑ i ∈ s, E i
  let R := ∑ i ∈ t, E i
  have hst : Disjoint s t := hs.mono_right ht
  have hpr : P * R = 0 := ortho hp one hst
  have he : err E A s * P = err E A s := by
    have e := congrArg star (support hp one A s)
    rwa [star_mul, (adj hp one ha s).star_eq, (projection hp one s).isSelfAdjoint.star_eq] at e
  have zero : err E A s * err E A t = 0 := by
    rw [← he, ← support hp one A t, Matrix.mul_assoc, ← Matrix.mul_assoc P, hpr,
      Matrix.zero_mul, Matrix.mul_zero]
  have diag := ((adj hp one ha s).isStarOrtho_iff_mul_eq_zero (adj hp one ha t)).mpr zero
  have sub : R ≤ Q := sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => (hp i).nonneg)
  have inc := (projection hp one u).mul_right_and_mul_left_of_nonneg_of_le
    (projection hp one t).nonneg sub
  have cross : ‖P * A * R + R * A * P‖ ≤ ‖A * Q - Q * A‖ :=
    across (projection hp one s) (projection hp one t) hpr (ortho hp one hs)
      (ortho hp one hs.symm) inc.1 inc.2
  have eq : err E A (s ∪ t) = err E A s + err E A t + (P * A * R + R * A * P) := by
    unfold err P R
    simp only [sum_union hst, Matrix.add_mul, Matrix.mul_add]
    abel
  rw [eq, ← diag.norm_add]
  exact (norm_add_le _ _).trans (add_le_add_right cross _)

private def cells (b a n : ℕ) := univ.filter fun i : Fin b => a ≤ i.val ∧ i.val ≤ a + n

private theorem radius_mono {m n : ℕ} {c : ℝ} (h : m ≤ n) (hc : 0 ≤ c) :
    2 * harm m * c ≤ 2 * harm n * c :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mono h) zero_le_two) hc

-- A block of width n covers n + 1 cells. Both child widths are at most n/2.
private theorem interval {ι : Type} [Fintype ι] [DecidableEq ι] {b : ℕ}
    {E : Fin b → Matrix ι ι ℂ} (hp : ∀ i, IsStarProjection (E i)) (one : ∑ i, E i = 1)
    {A : Matrix ι ι ℂ} (ha : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ l : Fin b, 1 ≤ l.val → let Q := ∑ t ∈ univ.filter (fun t => l ≤ t), E t
      ‖A * Q - Q * A‖ ≤ c)
    (n a : ℕ) (hi : a + n < b) : ‖err E A (cells b a n)‖ ≤ 2 * harm n * c := by
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases hz : n = 0
    · subst n
      let i : Fin b := ⟨a, by simpa using hi⟩
      have single : cells b a 0 = {i} := by
        ext t
        simp only [cells, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff,
          Nat.add_zero, i]
        exact ⟨fun h => le_antisymm h.2 h.1, fun e => ⟨e.ge, e.le⟩⟩
      simp [single, err, harm]
    let l := a + n / 2 + 1
    let r := n - (n / 2 + 1)
    have smaller : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide)
    have width : r ≤ n / 2 := by unfold r; omega
    have endpoint : l + r = a + n := by unfold l r; omega
    have inside : l + r < b := endpoint.trans_lt hi
    let cut : Fin b := ⟨l, (Nat.le_add_right l r).trans_lt inside⟩
    let u := univ.filter fun i : Fin b => cut ≤ i
    have parts : cells b a n = cells b a (n / 2) ∪ cells b l r := by
      ext i
      simp only [cells, mem_union, mem_filter, mem_univ, true_and, l, r]
      omega
    have disj : Disjoint (cells b a (n / 2)) u := by
      rw [Finset.disjoint_left]
      intro i left right
      have h₁ := (mem_filter.mp left).2.2
      have h₂ : a + n / 2 + 1 ≤ i.val := (mem_filter.mp right).2
      exact (not_lt_of_ge h₁) h₂
    have sub : cells b l r ⊆ u := fun i hi =>
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩
    have left := ih (n / 2) smaller a ((Nat.add_le_add_left smaller.le a).trans_lt hi)
    have right := (ih r (width.trans_lt smaller) l inside).trans (radius_mono width hc)
    rw [parts]
    refine (split_err hp one ha disj sub).trans ?_
    refine (add_le_add (max_le left right) (hb cut (Nat.succ_pos _))).trans ?_
    rw [← add_one_mul]
    apply mul_le_mul_of_nonneg_right _ hc
    have charge := half n (Nat.pos_of_ne_zero hz)
    rwa [mul_sub, le_sub_iff_add_le'] at charge

private theorem len_sq {ι : Type} [Fintype ι] (x : ι → ℂ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ ^ 2 = (star x ⬝ᵥ x).re := by
  rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rfl

private theorem bound {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    {d : ℝ} (hd : 0 ≤ d) :
    ‖A‖ ≤ d ↔ ∀ x : ι → ℂ,
      (star (A *ᵥ x) ⬝ᵥ (A *ᵥ x)).re ≤ d ^ 2 * (star x ⬝ᵥ x).re := by
  have point (x : ι → ℂ) :
      ‖(WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℂ ι)‖ ≤
        d * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ ↔
      (star (A *ᵥ x) ⬝ᵥ (A *ᵥ x)).re ≤ d ^ 2 * (star x ⬝ᵥ x).re := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg _)), mul_pow, len_sq, len_sq]
  rw [l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff hd]
  exact ⟨fun h x => (point x).mp (h (WithLp.toLp 2 x)), fun h x => (point x.ofLp).mpr (h _)⟩

end S158Aux

open S158Aux

theorem S158 : QPCP.Statement.S158 := by
  intro ι _ _ b E A c hp one ha hc Q hb H X x
  have hH : 0 ≤ H := sum_nonneg fun _ _ => by positivity
  apply (bound X (by positivity : 0 ≤ 2 * H * c)).mp _ x
  have eq : X = err E A univ := by
    unfold X err
    rw [one, Matrix.one_mul, Matrix.mul_one]
  rw [eq]
  by_cases h : b = 0
  · subst b
    simpa [err] using (show 0 ≤ 2 * H * c by positivity)
  have full : cells b 0 (b - 1) = univ := by
    ext i
    simp only [cells, mem_filter, mem_univ, true_and, zero_add, iff_true]
    exact ⟨Nat.zero_le _, by omega⟩
  have cut (l : Fin b) (hl : 1 ≤ l.val) : ‖A * Q l - Q l * A‖ ≤ c :=
    (bound _ hc).mpr (hb l hl)
  rw [← full]
  exact (interval hp one ha hc cut (b - 1) 0 (by omega)).trans
    (radius_mono (Nat.sub_le _ _) hc)

end QPCP.Proof
