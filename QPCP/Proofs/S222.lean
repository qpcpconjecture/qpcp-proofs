import QPCP.Statements

namespace QPCP.Proof

open Finset Function
open scoped Classical

-- Continuation 35, Lemma 25.2. Use the deletion estimate in the
-- manuscript, then a separating linear functional to obtain the exact
-- marginals. This works on the closed simplex, including zero entries.
namespace S222Aux

private noncomputable def push {X Y : Type} [Fintype X] [DecidableEq Y]
    (f : X → Y) (D : X → ℝ) (y : Y) := ∑ x, if f x = y then D x else 0

private theorem push_nonneg {X Y : Type} [Fintype X] [DecidableEq Y]
    (f : X → Y) {D : X → ℝ} (h : ∀ x, 0 ≤ D x) (y : Y) : 0 ≤ push f D y :=
  sum_nonneg fun x _ => by split <;> simp [h]

private theorem push_sum {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (D : X → ℝ) : ∑ y, push f D y = ∑ x, D x := by
  unfold push
  rw [sum_comm]
  simp

private theorem push_ne {X Y : Type} [Fintype X] [DecidableEq Y]
    {f : X → Y} {D : X → ℝ} {y : Y} (h : push f D y ≠ 0) :
    ∃ x, D x ≠ 0 ∧ f x = y := by
  by_contra! hn
  apply h
  refine sum_eq_zero fun x _ => ?_
  by_cases hx : D x = 0
  · simp [hx]
  exact ite_eq_right (hn x hx)

private noncomputable def marg {I E : Type} [Fintype I] [DecidableEq I]
    [Fintype E] [DecidableEq E] (D : (I → E) → ℝ) (i : I) :=
  push (fun x => x i) D

private def stochastic {I E : Type} [Fintype E] (q : I → E → ℝ) :=
  (∀ i a, 0 ≤ q i a) ∧ ∀ i, ∑ a, q i a = 1

private noncomputable def mass {I E : Type} [Fintype I] (q : I → E → ℝ) (x : I → E) :=
  ∏ i, q i (x i)

private theorem mass_nonneg {I E : Type} [Fintype I] [Fintype E] {q : I → E → ℝ}
    (hq : stochastic q) (x : I → E) : 0 ≤ mass q x :=
  prod_nonneg fun i _ => hq.1 i _

-- Exchange coordinate i with an independent draw from its own law.
private def exchange {I E : Type} [DecidableEq I] (i : I) :
    Equiv.Perm ((I → E) × E) :=
  ⟨fun p => (update p.1 i p.2, p.1 i), fun p => (update p.1 i p.2, p.1 i),
    fun p => by simp, fun p => by simp⟩

private theorem exchange_weight {I E : Type} [Fintype I] [DecidableEq I]
    (q : I → E → ℝ) (x : I → E) (i : I) (b : E) :
    mass q (update x i b) * q i (x i) = mass q x * q i b := by
  have he : ∏ j ∈ univ.erase i, q j (update x i b j) =
      ∏ j ∈ univ.erase i, q j (x j) :=
    prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  unfold mass
  rw [← mul_prod_erase _ _ (mem_univ i), update_self, he,
    ← mul_prod_erase _ (fun j => q j (x j)) (mem_univ i)]
  ring

private theorem pin {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    {q : I → E → ℝ} (hq : stochastic q) (F : (I → E) → ℝ) (i : I) (a : E) :
    marg (fun x => mass q x * F x) i a = q i a * ∑ x, mass q x * F (update x i a) := by
  let f (p : (I → E) × E) :=
    if p.1 i = a then mass q p.1 * q i p.2 * F p.1 else 0
  have e := Equiv.sum_comp (exchange (E := E) i) f
  have e₁ (x : I → E) (b : E) :
      f (exchange i (x,b)) = if b = a then mass q x * q i b * F (update x i b) else 0 := by
    change (if update x i b i = a then
      mass q (update x i b) * q i (x i) * F (update x i b) else 0) = _
    rw [update_self, exchange_weight]
  have e₂ (x : I → E) : ∑ b, f (x,b) = if x i = a then mass q x * F x else 0 := by
    by_cases h : x i = a
    · simp only [f, h, ite_true, ← Finset.sum_mul, ← Finset.mul_sum, hq.2, mul_one]
    simp [f, h]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  simp_rw [e₁, e₂, sum_ite_eq', mem_univ, ite_true] at e
  unfold marg push
  rw [← e, Finset.mul_sum]
  exact sum_congr rfl fun x _ => by ring

private def valid {I E : Type} (R : E → E → Prop) (S : Finset I) (x : I → E) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ R (x i) (x j)

private def free {I E : Type} (R : E → E → Prop) (S : Finset I) (x : I → E) (a : E) :=
  ∀ j ∈ S, ¬ R a (x j)

private theorem insert_valid {I E : Type} [DecidableEq I] {R : E → E → Prop}
    (hs : ∀ a b, R a b → R b a) {S : Finset I} {i : I} (hi : i ∉ S) (x : I → E) (a : E) :
    valid R (insert i S) (update x i a) ↔ valid R S x ∧ free R S x a := by
  have h (j) (hj : j ∈ S) : j ≠ i := fun e => hi (e ▸ hj)
  constructor
  · intro v
    constructor
    · intro j hj k hk hjk
      have e := v j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) hjk
      rwa [update_of_ne (h _ hj), update_of_ne (h _ hk)] at e
    intro j hj
    have e := v i (mem_insert_self _ _) j (mem_insert_of_mem hj) (h j hj).symm
    rwa [update_self, update_of_ne (h _ hj)] at e
  rintro ⟨v, f⟩ j hj k hk hjk
  rcases mem_insert.mp hj with rfl | hjS
  · rw [update_self, update_of_ne hjk.symm]
    exact f _ ((mem_insert.mp hk).resolve_left hjk.symm)
  rw [update_of_ne (h _ hjS)]
  rcases mem_insert.mp hk with rfl | hk
  · rw [update_self]
    exact fun e => f _ hjS (hs _ _ e)
  rw [update_of_ne (h _ hk)]
  exact v _ hjS _ hk hjk

private noncomputable def W {I E : Type} [Fintype I] (q : I → E → ℝ)
    (R : E → E → Prop) (S : Finset I) (x : I → E) :=
  if valid R S x then mass q x else 0

private noncomputable def survive {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    (D : (I → E) → ℝ) (R : E → E → Prop) (S : Finset I) (a : E) :=
  ∑ x, if free R S x a then D x else 0

private theorem W_nonneg {I E : Type} [Fintype I] [Fintype E]
    {q : I → E → ℝ} (hq : stochastic q) (R : E → E → Prop) (S : Finset I) (x : I → E) :
    0 ≤ W q R S x := by
  unfold W
  split
  · exact mass_nonneg hq x
  exact le_rfl

private theorem reinsert {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    {q : I → E → ℝ} (hq : stochastic q) {R : E → E → Prop} (hs : ∀ a b, R a b → R b a)
    {S : Finset I} {i : I} (hi : i ∉ S) (a : E) :
    marg (W q R (insert i S)) i a = q i a * survive (W q R S) R S a := by
  let F (x : I → E) : ℝ := if valid R (insert i S) x then 1 else 0
  have e : W q R (insert i S) = fun x => mass q x * F x := by
    ext x; simp [W, F]
  rw [e, pin hq]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  simp only [F, insert_valid hs hi, W]
  by_cases h : valid R S x <;> by_cases f : free R S x a <;> simp [h, f]

private theorem union_bound {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    {D : (I → E) → ℝ} (hd : ∀ x, 0 ≤ D x) (R : E → E → Prop) [DecidableRel R]
    (S : Finset I) (a : E) :
    (∑ x, D x) - survive D R S a ≤
      ∑ j ∈ S, ∑ b ∈ univ.filter (R a), marg D j b := by
  have e (j : I) : ∑ b ∈ univ.filter (R a), marg D j b =
      ∑ x, if R a (x j) then D x else 0 := by
    unfold marg push
    rw [sum_comm]
    exact sum_congr rfl fun x _ => by simp [sum_ite_eq]
  simp_rw [e]
  rw [sum_comm, survive, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  have hn (j : I) (_ : j ∈ S) : 0 ≤ if R a (x j) then D x else 0 := by
    split <;> simp [hd]
  by_cases h : free R S x a
  · rw [ite_eq_left h, sub_self]
    exact sum_nonneg hn
  rw [ite_eq_right h, sub_zero]
  unfold free at h
  push Not at h
  obtain ⟨j, hj, h⟩ := h
  have e := single_le_sum hn hj
  rwa [ite_eq_left h] at e

private def sparse {I E : Type} [Fintype I] [Fintype E]
    (R : E → E → Prop) [DecidableRel R] (P : I → E → ℝ) :=
  ∀ a, ∑ i, ∑ b ∈ univ.filter (R a), P i b ≤ 1 / 10

private noncomputable def Z {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    (q : I → E → ℝ) (R : E → E → Prop) (S : Finset I) :=
  ∑ x, W q R S x

private theorem survival {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    {R : E → E → Prop} [DecidableRel R] {P q : I → E → ℝ}
    (hp : stochastic P) (hq : stochastic q) (hs : sparse R P)
    (hc : ∀ i a, q i a ≤ 2 * P i a) {S : Finset I} (hz : 0 < Z q R S)
    (hu : ∀ i ∈ S, ∀ a, marg (W q R S) i a ≤ 2 * q i a * Z q R S) (a : E) :
    Z q R S / 2 ≤ survive (W q R S) R S a ∧ survive (W q R S) R S a ≤ Z q R S := by
  have hn := W_nonneg hq R S
  constructor
  · have h₁ : (∑ j ∈ S, ∑ b ∈ univ.filter (R a), P j b) ≤ 1 / 10 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun j _ _ =>
        sum_nonneg fun b _ => hp.1 j b)).trans (hs a)
    have h₂ : Z q R S - survive (W q R S) R S a ≤ (4 * Z q R S) * (1 / 10) := by
      refine (union_bound hn R S a).trans (le_trans ?_
        (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4 * Z q R S)))
      simp only [Finset.mul_sum]
      refine sum_le_sum fun j hj => sum_le_sum fun b _ => (hu j hj b).trans ?_
      linarith only [mul_le_mul_of_nonneg_right (hc j b) hz.le]
    linarith only [h₂, hz]
  refine sum_le_sum fun x _ => ?_
  split
  · exact le_rfl
  exact hn x

-- Delete one bin. The bounds on the smaller set, summed over all
-- conflicting options, leave at least half of the mass available.
private theorem control {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    {R : E → E → Prop} [DecidableRel R] {P q : I → E → ℝ}
    (sym : ∀ a b, R a b → R b a) (hp : stochastic P) (hq : stochastic q)
    (hs : sparse R P) (hc : ∀ i a, q i a ≤ 2 * P i a) (S : Finset I) :
    0 < Z q R S ∧ ∀ i ∈ S, ∀ a,
      q i a * Z q R S / 2 ≤ marg (W q R S) i a ∧
      marg (W q R S) i a ≤ 2 * q i a * Z q R S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · have h : Z q R ∅ = 1 := by
        simp only [Z, W, valid, notMem_empty, false_implies, implies_true, ite_true, mass]
        rw [← Fintype.prod_sum q]
        simp [hq.2]
      simp [h]
    have step (i : I) (hi : i ∈ S) :
        0 < Z q R S ∧ ∀ a, q i a * Z q R S / 2 ≤ marg (W q R S) i a ∧
          marg (W q R S) i a ≤ 2 * q i a * Z q R S := by
      let T := S.erase i
      obtain ⟨hz, hu⟩ := ih T (erase_ssubset hi)
      have hw := survival hp hq hs hc hz (fun j hj b => (hu j hj b).2)
      have e (a : E) : marg (W q R S) i a = q i a * survive (W q R T) R T a := by
        have h := reinsert hq sym (notMem_erase i S) a
        rwa [insert_erase hi] at h
      have l (a : E) := mul_le_mul_of_nonneg_left (hw a).1 (hq.1 i a)
      have u (a : E) := mul_le_mul_of_nonneg_left (hw a).2 (hq.1 i a)
      have ez : ∑ a, q i a * survive (W q R T) R T a = Z q R S := by
        simp_rw [← e]
        exact push_sum _ _
      have hl := sum_le_sum (s := univ) fun a _ => l a
      have hh := sum_le_sum (s := univ) fun a _ => u a
      rw [← Finset.sum_mul, hq.2, one_mul, ez] at hl
      rw [← Finset.sum_mul, hq.2, one_mul, ez] at hh
      refine ⟨lt_of_lt_of_le (half_pos hz) hl, fun a => ?_⟩
      rw [e]
      constructor
      · rw [mul_div_assoc]
        exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh (by norm_num))
          (hq.1 i a)).trans (l a)
      exact (u a).trans (by linarith only [mul_le_mul_of_nonneg_left hl (hq.1 i a)])
    obtain ⟨i, hi⟩ := hne
    exact ⟨(step i hi).1, fun j hj => (step j hj).2⟩

private def law {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    (R : E → E → Prop) (D : (I → E) → ℝ) :=
  (∀ x, 0 ≤ D x) ∧ ∑ x, D x = 1 ∧ ∀ x, D x ≠ 0 → valid R univ x

private def box {I E : Type} [Fintype E] (P q : I → E → ℝ) :=
  stochastic q ∧ ∀ i a, q i a ≤ 2 * P i a

private theorem condition {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    {R : E → E → Prop} [DecidableRel R] {P q : I → E → ℝ}
    (sym : ∀ a b, R a b → R b a) (hp : stochastic P) (hs : sparse R P) (hq : box P q) :
    ∃ D, law R D ∧ ∀ i a, q i a / 2 ≤ marg D i a ∧ marg D i a ≤ 2 * q i a := by
  obtain ⟨hz, h⟩ := control sym hp hq.1 hs hq.2 univ
  let D (x : I → E) := W q R univ x / Z q R univ
  refine ⟨D, ⟨fun x => div_nonneg (W_nonneg hq.1 R univ x) hz.le, ?_, ?_⟩, ?_⟩
  · unfold D
    rw [← sum_div]
    exact div_self hz.ne'
  · intro x hx
    by_contra hn
    exact hx (by simp [D, W, hn])
  intro i a
  have e : marg D i a = marg (W q R univ) i a / Z q R univ := by
    unfold marg push D
    rw [sum_div]
    exact sum_congr rfl fun x _ => by split <;> simp
  rw [e, le_div_iff₀ hz, div_le_iff₀ hz, div_mul_eq_mul_div]
  exact h i (mem_univ _) a

private theorem compact_box {I E : Type} [Fintype I] [Fintype E] (P : I → E → ℝ) :
    IsCompact {q | box P q} := by
  refine (isCompact_Icc (a := (0 : I → E → ℝ)) (b := (2 : ℝ) • P)).of_isClosed_subset ?_
    (fun _ h => ⟨h.1.1, h.2⟩)
  simp only [box, stochastic, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · refine isClosed_iInter fun i => isClosed_iInter fun a => ?_
    exact isClosed_le continuous_const (by fun_prop)
  · refine isClosed_iInter fun i => ?_
    exact isClosed_eq (by fun_prop) continuous_const
  refine isClosed_iInter fun i => isClosed_iInter fun a => ?_
  exact isClosed_le (by fun_prop) continuous_const

private theorem compact_law {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    (R : E → E → Prop) : IsCompact {D : (I → E) → ℝ | law R D} := by
  refine (isCompact_Icc (a := (0 : (I → E) → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · have e : {D : (I → E) → ℝ | law R D} =
        {D | (∀ x, 0 ≤ D x) ∧ (∑ x, D x) = 1 ∧ ∀ x, ¬valid R univ x → D x = 0} := by
      ext D
      simp only [Set.mem_ofPred_eq, law, not_imp_comm]
    rw [e]
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun x => ?_) (IsClosed.inter ?_ ?_)
    · exact isClosed_le continuous_const (continuous_apply _)
    · exact isClosed_eq (by fun_prop) continuous_const
    refine isClosed_iInter fun x => isClosed_iInter fun _ => ?_
    exact isClosed_eq (continuous_apply _) continuous_const
  intro D h
  exact ⟨h.1, fun x => (single_le_sum (fun y _ => h.1 y) (mem_univ x)).trans_eq h.2.1⟩

private theorem convex_marg {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    (R : E → E → Prop) : Convex ℝ (marg '' {D : (I → E) → ℝ | law R D}) := by
  rintro _ ⟨D, hD, rfl⟩ _ ⟨F, hF, rfl⟩ a b ha hb hab
  refine ⟨a • D + b • F, ⟨fun x => add_nonneg (mul_nonneg ha (hD.1 x))
    (mul_nonneg hb (hF.1 x)), ?_, ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← Finset.mul_sum,
      hD.2.1, hF.2.1, mul_one, hab]
  · intro x hx
    by_contra h
    have h₁ : D x = 0 := Classical.byContradiction fun hn => h (hD.2.2 x hn)
    have h₂ : F x = 0 := Classical.byContradiction fun hn => h (hF.2.2 x hn)
    exact hx (by simp [h₁, h₂])
  funext i v
  simp only [marg, push, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by split <;> simp

private theorem cont_marg {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E] :
    Continuous (marg : ((I → E) → ℝ) → I → E → ℝ) := by
  refine continuous_pi fun i => continuous_pi fun a => ?_
  unfold marg push
  refine continuous_finsetSum _ fun x _ => ?_
  by_cases h : x i = a
  · simp only [ite_eq_left h]
    exact continuous_apply _
  simp only [ite_eq_right h]
  exact continuous_const

-- A half step toward the desired marginals, using the discrepancy
-- after conditioning, stays within the original caps.
private theorem correct {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    {P q : I → E → ℝ} (hp : stochastic P) (hq : box P q)
    {D : (I → E) → ℝ} (hd : ∑ x, D x = 1)
    (h : ∀ i a, q i a / 2 ≤ marg D i a ∧ marg D i a ≤ 2 * q i a) :
    box P (q + (1 / 2 : ℝ) • (P - marg D)) := by
  refine ⟨⟨fun i a => ?_, fun i => ?_⟩, fun i a => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linarith only [hp.1 i a, (h i a).2]
  · have e : ∑ a, marg D i a = 1 := (push_sum _ _).trans hd
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sum_add_distrib,
      ← Finset.mul_sum, sum_sub_distrib, hq.1.2, hp.2, e]
    ring
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  linarith only [hq.2 i a, (h i a).1]

-- If P were outside the image of the admissible laws, maximize the
-- separating functional on the capped product of simplices. Correcting
-- the maximizer would strictly increase the same functional.
private theorem exact_law {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    {R : E → E → Prop} [DecidableRel R] {P : I → E → ℝ}
    (sym : ∀ a b, R a b → R b a) (hp : stochastic P) (hs : sparse R P) :
    ∃ D, law R D ∧ marg D = P := by
  change P ∈ marg '' {D : (I → E) → ℝ | law R D}
  by_contra h
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point (convex_marg R)
    ((compact_law R).image cont_marg).isClosed h
  have hb : box P P := ⟨hp, fun i a => by linarith only [hp.1 i a]⟩
  obtain ⟨q, hq, hm⟩ := (compact_box P).exists_isMaxOn ⟨P, hb⟩ f.continuous.continuousOn
  obtain ⟨D, hD, hd⟩ := condition sym hp hs hq
  have hl := hf (marg D) ⟨D, hD, rfl⟩
  have e : f (q + (1 / 2 : ℝ) • (P - marg D)) ≤ f q := hm (correct hp hq hD.2.1 hd)
  rw [map_add, map_smul, map_sub, smul_eq_mul] at e
  linarith only [hl, hu, e]

-- Cumulative length covered in the k-th unit bin.
private noncomputable def fill (k : ℕ) (x : ℝ) := min x ((k : ℝ) + 1) - min x (k : ℝ)

private theorem fill_le (k : ℕ) (x : ℝ) : fill k x ≤ 1 := by
  unfold fill
  rcases le_total x (k : ℝ) with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]
    linarith
  rw [min_eq_right h]
  linarith only [min_le_right x ((k : ℝ) + 1)]

private theorem fill_mono (k : ℕ) : Monotone (fill k) := by
  intro x y h
  unfold fill
  rcases le_total x (k : ℝ) with e | e
  · rw [min_eq_left e, min_eq_left (by linarith), sub_self]
    exact sub_nonneg.mpr (min_le_min_left _ (by linarith))
  rw [min_eq_right e, min_eq_right (e.trans h)]
  exact sub_le_sub (min_le_min_right _ h) le_rfl

private theorem fill_sum {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ n) :
    ∑ k : Fin n, fill k x = x := by
  have h := Finset.sum_range_sub (fun i : ℕ => min x (i : ℝ)) n
  simp only [Nat.cast_succ, Nat.cast_zero, min_eq_right hx, min_eq_left hu, sub_zero] at h
  rw [← Fin.sum_univ_eq_sum_range] at h
  exact h

private noncomputable def start {n : ℕ} (p : Fin n → ℝ) (C : Finset (Fin n)) (e : Fin n) :=
  ∑ i ∈ C.filter (fun i => i < e), p i

private noncomputable def piece {n : ℕ} (p : Fin n → ℝ) (C : Finset (Fin n)) (k : ℕ) (e : Fin n) :=
  fill k (start p C e + p e) - fill k (start p C e)

private theorem telescope {n : ℕ} (p : Fin n → ℝ) (C : Finset (Fin n)) (k : ℕ) :
    ∑ e ∈ C, piece p C k e = fill k (∑ e ∈ C, p e) := by
  induction C using Finset.induction_on_max with
  | empty => simp [fill]; positivity
  | insert a S ha ih =>
    have h : a ∉ S := fun h => (lt_irrefl a) (ha a h)
    have e : start p (insert a S) a = ∑ i ∈ S, p i := by
      simp only [start, filter_insert, lt_self_iff_false, ite_false, filter_true_of_mem ha]
    have f (i) (hi : i ∈ S) : piece p (insert a S) k i = piece p S k i := by
      have he : start p (insert a S) i = start p S i := by
        rw [start, filter_insert, ite_eq_right (ha i hi).not_gt]
        rfl
      rw [piece, he]; rfl
    rw [sum_insert h, sum_insert h, sum_congr rfl f, ih, piece, e, sub_add_cancel, add_comm]

private noncomputable def price {n : ℕ} (w : Fin n → ℝ) (c : ℝ) :=
  univ.filter fun e => w e = c

private noncomputable def bins {n : ℕ} (p w : Fin n → ℝ)
    (b : ↥(univ.image w) × Fin n) : Option (Fin n) → ℝ
  | none => 1 - fill b.2 (∑ i ∈ price w b.1, p i)
  | some e => if w e = b.1.val then piece p (price w b.1) b.2 e else 0

private theorem bins_law {n : ℕ} {p : Fin n → ℝ} (hp : ∀ e, 0 ≤ p e) (w : Fin n → ℝ) :
    stochastic (bins p w) := by
  constructor
  · rintro b (_ | e)
    · exact sub_nonneg.mpr (fill_le _ _)
    rw [bins]
    split
    · exact sub_nonneg.mpr (fill_mono _ (le_add_of_nonneg_right (hp e)))
    exact le_rfl
  intro b
  rw [Fintype.sum_option]
  simp only [bins, ← sum_filter]
  change 1 - fill b.2 (∑ i ∈ price w b.1, p i) +
    ∑ e ∈ price w b.1, piece p (price w b.1) b.2 e = 1
  rw [telescope, sub_add_cancel]

private theorem total_le {n : ℕ} {p : Fin n → ℝ} (hp : ∀ e, p e ≤ 1) (C : Finset (Fin n)) :
    ∑ e ∈ C, p e ≤ (n : ℝ) := by
  refine (sum_le_sum (s := C) (fun e _ => hp e)).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (card_le_univ C).trans_eq (Fintype.card_fin n)

private theorem pieces {n : ℕ} {p : Fin n → ℝ} (hp : ∀ e, 0 ≤ p e) (hu : ∀ e, p e ≤ 1)
    (C : Finset (Fin n)) (e : Fin n) :
    ∑ k : Fin n, piece p C k e = p e := by
  have hn : 0 ≤ start p C e := sum_nonneg fun i _ => hp i
  have he : start p C e + p e ≤ n := by
    have h := total_le hu (insert e (C.filter fun i => i < e))
    rw [sum_insert (by simp), add_comm] at h
    exact h
  unfold piece
  rw [sum_sub_distrib, fill_sum (add_nonneg hn (hp e)) he,
    fill_sum hn (le_trans (le_add_of_nonneg_right (hp e)) he), add_sub_cancel_left]

private theorem bins_marg {n : ℕ} {p : Fin n → ℝ} (hp : ∀ e, 0 ≤ p e) (hu : ∀ e, p e ≤ 1)
    (w : Fin n → ℝ) (e : Fin n) : ∑ b, bins p w b (some e) = p e := by
  let c : ↥(univ.image w) := ⟨w e, mem_image_of_mem _ (mem_univ e)⟩
  have eq (d : ↥(univ.image w)) : w e = d.val ↔ c = d :=
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [bins, eq, sum_ite_eq, mem_univ, ite_true]
  exact pieces hp hu _ e

-- Duplicate pieces of an event cannot be selected in two bins.
private def clash {n : ℕ} (G : SimpleGraph (Fin n)) : Option (Fin n) → Option (Fin n) → Prop
  | some e, some f => e = f ∨ G.Adj e f
  | _, _ => False

private theorem clash_symm {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Option (Fin n)) :
    clash G a b → clash G b a := by
  cases a <;> cases b <;> simp only [clash, imp_self]
  exact Or.imp Eq.symm SimpleGraph.Adj.symm

private theorem bins_sparse {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {p : Fin n → ℝ} (hp : ∀ e, 0 ≤ p e) (hu : ∀ e, p e ≤ 1)
    (hb : ∀ e, p e + ∑ f ∈ univ.filter (G.Adj e), p f ≤ 1 / 10)
    (w : Fin n → ℝ) : sparse (clash G) (bins p w) := by
  intro a
  rw [sum_comm, sum_filter, Fintype.sum_option]
  cases a with
  | none => simp [clash]
  | some e =>
    have he (f : Fin n) : (if clash G (some e) (some f) then
        ∑ b, bins p w b (some f) else 0) =
        (if e = f then p f else 0) + (if G.Adj e f then p f else 0) := by
      rw [bins_marg hp hu, clash]
      by_cases h : e = f
      · subst f; simp
      simp [h]
    simp_rw [he]
    simpa [clash, sum_add_distrib, ← sum_filter] using hb e

-- An occupied bin contributes one item, a blank contributes zero.
private noncomputable def bit {n : ℕ} : Option (Fin n) → ℝ
  | none => 0
  | some _ => 1

-- At most one of the unit bins can be partially filled. This gives
-- a strict error below one, including the integral-total case.
private theorem no_cut {k : ℕ} {x : ℝ} (hd : 0 < fill k x) (hu : fill k x < 1) :
    (k : ℝ) < x ∧ x < k + 1 := by
  unfold fill at *
  constructor
  · by_contra! h
    rw [min_eq_left h, min_eq_left (by linarith)] at hd
    linarith
  by_contra! h
  rw [min_eq_right h, min_eq_right (by linarith)] at hu
  linarith

private theorem near {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ n)
    (v : Fin n → ℝ) (h : ∀ k, (v k = 0 ∧ fill k x < 1) ∨ (v k = 1 ∧ 0 < fill k x)) :
    |(∑ k, v k) - x| < 1 := by
  have part (i : Fin n) (hi : v i ≠ fill i x) : 0 < fill i x ∧ fill i x < 1 := by
    rcases h i with ⟨e, h'⟩ | ⟨e, h'⟩
    · rw [e] at hi
      exact ⟨lt_of_le_of_ne (sub_nonneg.mpr (min_le_min_left _ (by linarith))) hi, h'⟩
    rw [e] at hi
    exact ⟨h', lt_of_le_of_ne (fill_le _ _) hi.symm⟩
  have uniq (i j : Fin n) (hi : v i ≠ fill i x) (hj : v j ≠ fill j x) : i = j := by
    obtain ⟨li, ui⟩ := no_cut (part i hi).1 (part i hi).2
    obtain ⟨lj, uj⟩ := no_cut (part j hj).1 (part j hj).2
    have h₁ : i.val < j.val + 1 := by exact_mod_cast li.trans uj
    have h₂ : j.val < i.val + 1 := by exact_mod_cast lj.trans ui
    omega
  have he : (∑ k, v k) - x = ∑ k, (v k - fill k x) := by rw [sum_sub_distrib, fill_sum hx hu]
  rw [he]
  by_cases he : ∀ i, v i = fill i x
  · simp [he]
  push Not at he
  obtain ⟨i, hi⟩ := he
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hji =>
    sub_eq_zero.mpr (Classical.byContradiction fun hj => hji (uniq j i hj hi)))]
  obtain ⟨hl, hu'⟩ := part i hi
  rw [abs_lt]
  rcases h i with ⟨e, _⟩ | ⟨e, _⟩ <;> constructor <;> linarith only [hl, hu', e]

private theorem round_integer {k : ℤ} {x : ℝ} (h : |(k : ℝ) - x| < 1) :
    k = ⌊x⌋ ∨ k = ⌈x⌉ := by
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  rcases le_total (k : ℝ) x with he | he
  · exact Or.inl (Int.floor_eq_iff.mpr ⟨he, by linarith⟩).symm
  exact Or.inr (Int.ceil_eq_iff.mpr ⟨by linarith, he⟩).symm

private noncomputable def selected {n : ℕ} {I : Type} (x : I → Option (Fin n)) :=
  univ.filter fun e => ∃ i, x i = some e

private theorem selected_iff {n : ℕ} {I : Type} (x : I → Option (Fin n)) (e : Fin n) :
    e ∈ selected x ↔ ∃ i, x i = some e := by simp [selected]

private theorem independent {n : ℕ} {I : Type} [Fintype I] {G : SimpleGraph (Fin n)}
    {x : I → Option (Fin n)} (hv : valid (clash G) univ x)
    (e : Fin n) (he : e ∈ selected x) (f : Fin n) (hf : f ∈ selected x) :
    ¬ G.Adj e f := by
  obtain ⟨i, hi⟩ := (selected_iff x e).mp he
  obtain ⟨j, hj⟩ := (selected_iff x f).mp hf
  by_cases h : i = j
  · subst j
    rw [Option.some.inj (hi.symm.trans hj)]
    simp
  have h' := hv i (mem_univ _) j (mem_univ _) h
  rw [hi, hj, clash] at h'
  exact fun hadj => h' (Or.inr hadj)

private theorem selected_count {n : ℕ} {I : Type} [Fintype I] {G : SimpleGraph (Fin n)}
    {x : I → Option (Fin n)} (hv : valid (clash G) univ x) (e : Fin n) :
    (if e ∈ selected x then (1 : ℝ) else 0) = ∑ i, if x i = some e then 1 else 0 := by
  by_cases h : e ∈ selected x
  · obtain ⟨i, hi⟩ := (selected_iff x e).mp h
    rw [ite_eq_left h, sum_eq_single_of_mem i (mem_univ i), ite_eq_left hi]
    intro j _ hji
    apply ite_eq_right
    intro hj
    have h' := hv j (mem_univ _) i (mem_univ _) hji
    rw [hi, hj, clash] at h'
    exact h' (Or.inl rfl)
  rw [ite_eq_right h]
  exact (sum_eq_zero fun i _ => ite_eq_right (fun hi => h ((selected_iff x e).mpr ⟨i, hi⟩))).symm

private theorem support {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    {D : (I → E) → ℝ} (hd : ∀ x, 0 ≤ D x) {x : I → E} (hx : D x ≠ 0) (i : I) :
    0 < marg D i (x i) := by
  unfold marg push
  have h (y : I → E) (_ : y ∈ univ) : 0 ≤ if y i = x i then D y else 0 := by
    split <;> simp [hd]
  have e := single_le_sum h (mem_univ x)
  rw [ite_eq_left rfl] at e
  exact lt_of_lt_of_le (lt_of_le_of_ne (hd x) hx.symm) e

private theorem assigned {n : ℕ} {p w : Fin n → ℝ} {b : ↥(univ.image w) × Fin n} {e : Fin n}
    (h : 0 < bins p w b (some e)) : w e = b.1.val := by
  by_contra hn
  simp [bins, hn] at h

private theorem bit_bounds {n : ℕ} {p w : Fin n → ℝ}
    (hp : ∀ e, 0 ≤ p e) (c : ↥(univ.image w)) (k : Fin n) (a : Option (Fin n))
    (ha : 0 < bins p w (c,k) a) :
    (bit a = 0 ∧ fill k (∑ i ∈ price w c, p i) < 1) ∨
      (bit a = 1 ∧ 0 < fill k (∑ i ∈ price w c, p i)) := by
  cases a with
  | none => exact Or.inl ⟨rfl, sub_pos.mp ha⟩
  | some e =>
    have h := (bins_law hp w).2 (c,k)
    rw [Fintype.sum_option, bins] at h
    have he : 0 < ∑ f, bins p w (c,k) (some f) :=
      lt_of_lt_of_le ha (single_le_sum (f := fun f => bins p w (c,k) (some f))
        (fun f _ => (bins_law hp w).1 _ _) (mem_univ e))
    exact Or.inr ⟨rfl, by dsimp at h; linarith only [h, he]⟩

private theorem selected_marg {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {G : SimpleGraph (Fin n)} {D : (I → Option (Fin n)) → ℝ} (hd : law (clash G) D)
    (e : Fin n) :
    ∑ s ∈ univ.filter (fun s => e ∈ s), push selected D s = ∑ i, marg D i (some e) := by
  unfold marg push
  rw [sum_comm, sum_comm (f := fun i x => if x i = some e then D x else 0)]
  refine sum_congr rfl fun x _ => ?_
  simp only [sum_ite_eq, mem_filter, mem_univ, true_and]
  by_cases h : D x = 0
  · simp [h]
  have he := congrArg (fun r : ℝ => r * D x) (selected_count (hd.2.2 x h) e)
  simpa only [Finset.sum_mul, ite_mul, one_mul, zero_mul] using he

private theorem price_count {n : ℕ} {G : SimpleGraph (Fin n)} {p w : Fin n → ℝ}
    {x : ↥(univ.image w) × Fin n → Option (Fin n)}
    (hv : valid (clash G) univ x) (hx : ∀ b, 0 < bins p w b (x b)) (c : ↥(univ.image w)) :
    ((selected x).filter (fun e => w e = c.val)).card =
      ∑ k : Fin n, bit (x (c,k)) := by
  have h₁ : ((selected x).filter (fun e => w e = c.val)).card =
      ∑ e ∈ price w c, if e ∈ selected x then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext e
    simp [price, and_comm]
  have h₂ (b : ↥(univ.image w) × Fin n) :
      (∑ e ∈ price w c, if x b = some e then (1 : ℝ) else 0) =
      if c = b.1 then bit (x b) else 0 := by
    cases e : x b with
    | none => simp [bit]
    | some j =>
      have h := hx b
      rw [e] at h
      have hj := assigned h
      have he : w j = c.val ↔ c = b.1 :=
        ⟨fun h => Subtype.ext (h.symm.trans hj), fun h => hj.trans (congrArg Subtype.val h.symm)⟩
      simp [price, bit, he]
  rw [h₁]
  simp_rw [selected_count hv]
  rw [sum_comm]
  simp_rw [h₂]
  rw [Fintype.sum_prod_type, sum_comm]
  simp

private theorem rounded {n : ℕ} {G : SimpleGraph (Fin n)} {p w : Fin n → ℝ}
    (hp : ∀ e, 0 ≤ p e) (hu : ∀ e, p e ≤ 1)
    {x : ↥(univ.image w) × Fin n → Option (Fin n)}
    (hv : valid (clash G) univ x) (hx : ∀ b, 0 < bins p w b (x b)) (c : ℝ) :
    (((selected x).filter (fun e => w e = c)).card : ℤ) = ⌊∑ e ∈ price w c, p e⌋ ∨
    (((selected x).filter (fun e => w e = c)).card : ℤ) = ⌈∑ e ∈ price w c, p e⌉ := by
  apply round_integer
  rw [Int.cast_natCast]
  by_cases hc : c ∈ univ.image w
  · let d : ↥(univ.image w) := ⟨c, hc⟩
    rw [price_count hv hx d]
    exact near (sum_nonneg fun e _ => hp e) (total_le hu _) _
      (fun k => bit_bounds hp d k _ (hx (d,k)))
  have h (e : Fin n) : w e ≠ c := fun h => hc (mem_image.mpr ⟨e, mem_univ _, h⟩)
  simp [price, h]

end S222Aux

open S222Aux

theorem S222 : QPCP.Statement.S222 := by
  intro n G _ p w hp _ hb
  have hu (e : Fin n) : p e ≤ 1 := by
    have hs : 0 ≤ ∑ f ∈ univ.filter (G.Adj e), p f := sum_nonneg fun f _ => hp f
    linarith only [hs, hb e]
  obtain ⟨D, hd, hm⟩ := exact_law (clash_symm G) (bins_law hp w) (bins_sparse G hp hu hb w)
  refine ⟨push selected D, push_nonneg _ hd.1, (push_sum _ _).trans hd.2.1, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨x, hx, rfl⟩ := push_ne hs
    exact independent (hd.2.2 x hx)
  · intro e
    rw [selected_marg hd, hm, bins_marg hp hu]
  intro s hs c
  obtain ⟨x, hx, rfl⟩ := push_ne hs
  apply rounded hp hu (hd.2.2 x hx) _ c
  intro b
  rw [← hm]
  exact support hd.1 hx b

end QPCP.Proof
