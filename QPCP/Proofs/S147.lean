import QPCP.Statements

namespace QPCP.Proof

open Finset Matrix

-- Continuation 47, §3.6, (6). Count classes by their first times.
namespace S147Aux

private theorem class_count {L : ℕ} (S : Finset (Fin L))
    (c : Fin (L + 1) → Finset (Fin (L + 1)))
    (first : ∀ i ∉ S, ∀ t, c i.succ = c t → i.succ ≤ t) :
    L + 1 ≤ S.card + (univ.image c).card := by
  let f (i : Fin L) := c i.succ
  have inj : Set.InjOn f (↑Sᶜ : Set (Fin L)) := by
    intro i hi j hj he
    have e := le_antisymm (first i (mem_compl.mp hi) j.succ he)
      (first j (mem_compl.mp hj) i.succ he.symm)
    exact Fin.succ_injective _ e
  have zero : c 0 ∉ Sᶜ.image f := by
    rintro h
    obtain ⟨i, hi, he⟩ := mem_image.mp h
    exact (Fin.succ_pos i).not_ge (first i (mem_compl.mp hi) 0 he)
  have sub : insert (c 0) (Sᶜ.image f) ⊆ univ.image c := by
    intro C hC
    rcases mem_insert.mp hC with rfl | hC
    · exact mem_image_of_mem _ (mem_univ _)
    obtain ⟨i, _, rfl⟩ := mem_image.mp hC
    exact mem_image_of_mem c (mem_univ i.succ)
  have h := card_le_card sub
  rw [card_insert_of_notMem zero, card_image_iff.mpr inj, card_compl, Fintype.card_fin] at h
  omega

-- Each class contributes one endpoint and card C - 1 internal edges.
private theorem spans {L : ℕ} (S : Finset (Fin L))
    (c : Fin (L + 1) → Finset (Fin (L + 1)))
    (mem : ∀ s t, t ∈ c s ↔ c t = c s)
    (count : L + 1 ≤ S.card + (univ.image c).card) :
    ∑ C ∈ univ.image c, (C.card - 1) ^ 2 ≤ S.card ^ 2 := by
  let parts := univ.image c
  have total : (∑ C ∈ parts, C.card) = L + 1 := by
    have h := card_eq_sum_card_image c univ
    rw [card_univ, Fintype.card_fin] at h
    refine Eq.trans ?_ h.symm
    refine sum_congr rfl fun C hC => ?_
    obtain ⟨s, _, rfl⟩ := mem_image.mp hC
    congr 1
    ext t
    simp only [mem_filter, mem_univ, true_and, mem]
  have edges : (∑ C ∈ parts, (C.card - 1)) + parts.card = L + 1 := by
    have size : (∑ _C ∈ parts, 1) = parts.card := by simp
    rw [← size, ← sum_add_distrib]
    refine Eq.trans ?_ total
    refine sum_congr rfl fun C hC => Nat.sub_add_cancel ?_
    obtain ⟨s, _, rfl⟩ := mem_image.mp hC
    exact card_pos.mpr ⟨s, (mem s s).mpr rfl⟩
  have le : (∑ C ∈ parts, (C.card - 1)) ≤ S.card :=
    Nat.le_of_add_le_add_right (edges.trans_le count)
  exact (sum_sq_le_sq_sum_of_nonneg (fun _ _ => Nat.zero_le _)).trans (Nat.pow_le_pow_left le 2)

end S147Aux

open S147Aux

theorem S147 : QPCP.Statement.S147 := by
  classical
  intro L S Y D _ _ _ _ g K u rel cls h W
  have different (s t : Fin (L + 1)) (i : Fin L) :
      u s i ≠ u t i ↔ min s.val t.val ≤ i.val ∧ i.val < max s.val t.val := by
    unfold u
    split <;> split <;> simp <;> omega
  have criterion (s t) : rel s t ↔
      ∀ i : Fin L, min s.val t.val ≤ i.val → i.val < max s.val t.val → i ∈ S := by
    constructor
    · intro r i lo hi
      by_contra hn
      exact (different s t i).mpr ⟨lo, hi⟩ (r i hn)
    intro r i hn
    by_contra ne
    obtain ⟨lo, hi⟩ := (different s t i).mp ne
    exact hn (r i lo hi)
  have mem (s t) : t ∈ cls s ↔ rel s t := by simp only [cls, mem_filter, mem_univ, true_and]
  have eq (s t) : cls s = cls t ↔ rel s t := by
    constructor
    · intro he
      apply (mem s t).mp
      rw [he]
      exact (mem t t).mpr (fun _ _ => rfl)
    intro r
    ext j
    rw [mem, mem]
    exact ⟨fun h i hi => (r i hi).symm.trans (h i hi), fun h i hi => (r i hi).trans (h i hi)⟩
  have first (i : Fin L) (hi : i ∉ S) (t) (he : cls i.succ = cls t) : i.succ ≤ t := by
    by_contra! lt
    apply hi
    apply (criterion _ _).mp ((eq _ _).mp he) i
    · exact (min_le_right _ _).trans (Nat.le_of_lt_succ lt)
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have count := class_count S cls first
  refine ⟨criterion, ?_, count, spans S cls (fun s t => (mem s t).trans
    ((eq s t).symm.trans eq_comm)) count, ?_⟩
  · intro s r t hsr hrt hst
    have ab : s.val ≤ r.val := hsr
    have bc : r.val ≤ t.val := hrt
    rw [criterion, min_eq_left (ab.trans bc), max_eq_right (ab.trans bc)] at hst
    rw [criterion, criterion, min_eq_left ab, max_eq_right ab, min_eq_left bc, max_eq_right bc]
    exact ⟨fun i lo hi => hst i lo (hi.trans_le bc), fun i lo hi => hst i (ab.trans lo) hi⟩
  -- The two copies of W force the outside bits of every surviving summand.
  intro s t z z' hn
  by_contra bad
  apply hn
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun y _ => ?_
  by_cases ey : y.1 = u t
  · apply mul_eq_zero_of_left
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun x _ => ?_
    by_cases ex : x.1 = u s
    · have diff : ¬ ∀ i, i ∉ S → x.1 i = y.1 i := by rw [ex, ey]; exact bad
      simp only [h, of_apply, ite_eq_right diff, mul_zero]
    simp [conjTranspose_apply, W, ex]
  simp [W, ey]

end QPCP.Proof
