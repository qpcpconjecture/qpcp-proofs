import QPCP.Statements

namespace QPCP.Proof

open Finset

-- Consolidated report, Q 26. While inserting edges, use the fixed
-- neighborhoods in the final graph as the exclusion regions.
namespace S163Aux

private def family {n : ℕ} (E : Finset (Sym2 (Fin n))) :=
  univ.filter fun I : Finset (Fin n) => ∀ a ∈ I, ∀ b ∈ I, s(a, b) ∉ E

private theorem mem_family {n : ℕ} {E : Finset (Sym2 (Fin n))} {I} :
    I ∈ family E ↔ ∀ a ∈ I, ∀ b ∈ I, s(a, b) ∉ E := by
  simp [family]

private theorem include_vertex {n : ℕ} {E : Finset (Sym2 (Fin n))} {I}
    (hi : I ∈ family E) {a : Fin n} (ha : s(a, a) ∉ E)
    (h : ∀ b ∈ I, s(a, b) ∉ E) : insert a I ∈ family E := by
  rw [mem_family]
  simp only [mem_insert]
  rintro p (rfl | hp) q (rfl | hq)
  · exact ha
  · exact h _ hq
  · rw [Sym2.eq_swap]
    exact h _ hp
  · exact mem_family.mp hi _ hp _ hq

private noncomputable def mass {n : ℕ} (x : ℝ) (S : Finset (Finset (Fin n))) :=
  ∑ I ∈ S, x ^ I.card

private theorem all_subsets {n : ℕ} (x : ℝ) (C : Finset (Fin n)) :
    mass x C.powerset = (1 + x) ^ C.card := by
  simpa only [mass, prod_const] using (prod_one_add (f := fun _ => x) C).symm

-- Encode I by the excluded set obtained by replacing its part inside
-- C with {u,v}, together with its original part inside C.
private theorem charge {n : ℕ} {x : ℝ} (hx : 0 < x) {u v : Fin n} (hne : u ≠ v)
    {C : Finset (Fin n)} (hu : u ∈ C) (hv : v ∈ C) {S T : Finset (Finset (Fin n))}
    (hT : ∀ I ∈ S, insert u (insert v (I \ C)) ∈ T) :
    x ^ 2 * mass x S ≤ mass x T * (1 + x) ^ C.card := by
  let f := fun I : Finset (Fin n) => (insert u (insert v (I \ C)), I ∩ C)
  have inv (I) : (f I).1 \ C ∪ (f I).2 = I := by
    dsimp only [f]
    rw [insert_sdiff_of_mem _ hu, insert_sdiff_of_mem _ hv,
      sdiff_eq_self_of_disjoint sdiff_disjoint, sdiff_union_inter]
  have inj : Function.Injective f := Function.LeftInverse.injective
    (g := fun p : Finset (Fin n) × Finset (Fin n) => p.1 \ C ∪ p.2) inv
  have sub : S.image f ⊆ T ×ˢ C.powerset := by
    intro p hp
    obtain ⟨I, hi, rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨hT I hi, mem_powerset.mpr inter_subset_right⟩
  rw [← all_subsets]
  unfold mass
  rw [Finset.mul_sum, sum_mul_sum, ← sum_product']
  refine sum_le_sum_of_injOn f inj.injOn sub ?_ (fun _ _ _ => by positivity)
  intro I _
  dsimp only [f]
  have hv' : v ∉ I \ C := fun h => (mem_sdiff.mp h).2 hv
  have hu' : u ∉ insert v (I \ C) := by simp [hne, hu]
  rw [card_insert_of_notMem hu', card_insert_of_notMem hv', ← pow_add, ← pow_add]
  exact le_of_eq (congrArg (x ^ ·) (by
    have := card_sdiff_add_card_inter I C
    omega))

private theorem mass_nn {n : ℕ} {x : ℝ} (hx : 0 < x) (S : Finset (Finset (Fin n))) :
    0 ≤ mass x S := sum_nonneg fun _ _ => by positivity

private theorem add_edge {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u v : Fin n} (huv : G.Adj u v)
    (hC : (univ.filter (fun w => w = u ∨ w = v ∨ G.Adj u w ∨ G.Adj v w)).card ≤ 38)
    {E : Finset (Sym2 (Fin n))} (hE : E ⊆ G.edgeFinset) (he : s(u, v) ∉ E)
    {x : ℝ} (hx : 0 < x) :
    mass x (family (insert s(u, v) E)) ≤
      mass x (family E) * Real.exp (-(x ^ 2 / (1 + x) ^ 38)) := by
  let C := univ.filter (fun w => w = u ∨ w = v ∨ G.Adj u w ∨ G.Adj v w)
  have hu : u ∈ C := by simp [C]
  have hv : v ∈ C := by simp [C]
  have adj {a b} (h : s(a, b) ∈ E) : G.Adj a b := SimpleGraph.mem_edgeFinset.mp (hE h)
  have loop (a) : s(a, a) ∉ E := fun h => (adj h).ne rfl
  let R := family (insert s(u, v) E)
  have sub : R ⊆ family E := by
    intro I hi
    exact mem_family.mpr fun a ha b hb h =>
      mem_family.mp hi a ha b hb (mem_insert_of_mem h)
  -- Adding both endpoints is allowed before insertion but forbidden afterwards.
  have removed (I) (hi : I ∈ family E) :
      insert u (insert v (I \ C)) ∈ family E \ R := by
    have outside : I \ C ∈ family E :=
      mem_family.mpr fun a ha b hb => mem_family.mp hi a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1
    have plus : insert v (I \ C) ∈ family E := by
      refine include_vertex outside (loop v) fun b hb h => (mem_sdiff.mp hb).2 ?_
      exact mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr (Or.inr (adj h)))⟩
    refine mem_sdiff.mpr ⟨include_vertex plus (loop u) ?_, ?_⟩
    · intro b hb h
      rcases mem_insert.mp hb with rfl | hb
      · exact he h
      exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr (Or.inl (adj h)))⟩)
    · intro h
      exact mem_family.mp h u (by simp) v (by simp) (mem_insert_self _ _)
  -- The total weight of all possible local records is at most (1 + x)^38.
  have cost := charge hx huv.ne hu hv removed
  have loss : mass x (family E) * (x ^ 2 / (1 + x) ^ 38) ≤
      mass x (family E) - mass x R := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm _ (x ^ 2)]
    have eq : mass x (family E) - mass x R = mass x (family E \ R) := by
      unfold mass
      rw [sum_sdiff_eq_sub sub]
    rw [eq]
    exact cost.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_add_of_nonneg_right hx.le : 1 ≤ 1 + x) hC) (mass_nn hx _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (mass_nn hx _))
  change mass x R ≤ _
  linear_combination loss

end S163Aux

open S163Aux

theorem S163 : QPCP.Statement.S163 := by
  intro n G _ x hx _ hC Z
  let g := x ^ 2 / (1 + x) ^ 38
  have bound (E : Finset (Sym2 (Fin n))) (hE : E ⊆ G.edgeFinset) :
      mass x (family E) ≤ (1 + x) ^ n * Real.exp (-(E.card : ℝ) * g) := by
    induction E using Finset.induction_on with
    | empty =>
      have he : family (∅ : Finset (Sym2 (Fin n))) = (univ : Finset (Fin n)).powerset := by
        simp [family]
      rw [he, all_subsets]
      simp
    | @insert e E he ih =>
      induction e using Sym2.inductionOn
      rename_i u v
      obtain ⟨hm, ht⟩ := insert_subset_iff.mp hE
      have ha : G.Adj u v := SimpleGraph.mem_edgeFinset.mp hm
      have step := add_edge ha (hC u v ha) ht he hx
      refine step.trans ?_
      rw [card_insert_of_notMem he, Nat.cast_add, Nat.cast_one, neg_add, add_mul, neg_one_mul,
        Real.exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ih ht) (Real.exp_pos _).le
  have h := bound G.edgeFinset (Subset.refl _)
  simpa only [mass, family, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Z, g] using! h

end QPCP.Proof
