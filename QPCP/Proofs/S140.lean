import QPCP.Statements

namespace QPCP.Proof

open Finset Function

-- Continuation 51, E26. Telescope one coordinate at a time, keeping
-- the coordinates not in the list fixed at their upper endpoint.
namespace S140Aux

private theorem line (g : ℤ → ℝ) {a b : ℤ} (h : a ≤ b) :
    ∑ k ∈ Icc a b, (g k - g (k - 1)) = g b - g (a - 1) := by
  induction b, h using Int.leInduction with
  | base => simp
  | succ b hb ih =>
    have eq : Icc a (b + 1) = insert (b + 1) (Icc a b) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    rw [eq, sum_insert (by simp), ih, add_sub_cancel_right]
    abel

private def activeBox {d : ℕ} (l r : Fin d → ℤ) (I : List (Fin d)) :=
  Fintype.piFinset fun j => if j ∈ I then Icc (l j) (r j) else {r j}

private theorem fixed {d : ℕ} {l r z : Fin d → ℤ} {I : List (Fin d)}
    (hz : z ∈ activeBox l r I) {i : Fin d} (hi : i ∉ I) : z i = r i := by
  simpa [hi] using (Fintype.mem_piFinset.mp hz i)

private theorem slice {d : ℕ} (l r : Fin d → ℤ) {I : List (Fin d)}
    {i : Fin d} (hi : i ∉ I) (g : (Fin d → ℤ) → ℝ) :
    ∑ z ∈ activeBox l r (i :: I), g z =
      ∑ z ∈ activeBox l r I, ∑ k ∈ Icc (l i) (r i), g (update z i k) := by
  rw [← sum_product']
  symm
  refine sum_nbij' (fun p => update p.1 i p.2) (fun z => (update z i (r i), z i))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨z, k⟩ h
    obtain ⟨hz, hk⟩ := mem_product.mp h
    refine Fintype.mem_piFinset.mpr fun j => ?_
    by_cases hj : j = i
    · subst j
      simpa using hk
    · simpa [hj] using Fintype.mem_piFinset.mp hz j
  · intro z hz
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, ?_⟩
    · by_cases hj : j = i
      · subst j
        simp [hi]
      · simpa [hj] using Fintype.mem_piFinset.mp hz j
    · simpa using Fintype.mem_piFinset.mp hz i
  · rintro ⟨z, k⟩ h
    have hz := fixed (mem_product.mp h).1 hi
    simp [← hz]
  · intro z _
    simp

private def nab {d : ℕ} (i : Fin d) (g : (Fin d → ℤ) → ℝ) (z : Fin d → ℤ) :=
  g z - g (update z i (z i - 1))

-- A backward difference preserves vanishing below every lower face.
private theorem boundary {d : ℕ} {l : Fin d → ℤ} {f : (Fin d → ℤ) → ℝ}
    (zero : ∀ z : Fin d → ℤ, (∃ i, z i < l i) → f z = 0) (I : List (Fin d))
    (z : Fin d → ℤ) (hz : ∃ i, z i < l i) : I.foldr nab f z = 0 := by
  induction I generalizing z with
  | nil => exact zero z hz
  | cons i I ih =>
    have h : ∃ j, update z i (z i - 1) j < l j := by
      obtain ⟨j, hj⟩ := hz
      refine ⟨j, ?_⟩
      by_cases hji : j = i
      · subst j
        rw [update_self]
        omega
      · rwa [update_of_ne hji]
    rw [List.foldr_cons, nab, ih z hz, ih _ h, sub_zero]

private theorem telescope {d : ℕ} (l r : Fin d → ℤ) (f : (Fin d → ℤ) → ℝ)
    (zero : ∀ z : Fin d → ℤ, (∃ i, z i < l i) → f z = 0)
    (hr : ∀ i, l i ≤ r i) (I : List (Fin d)) (nd : I.Nodup) :
    ∑ z ∈ activeBox l r I, I.foldr nab f z = f r := by
  induction I with
  | nil => simp [activeBox, Fintype.piFinset_singleton]
  | cons i I ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp nd
    rw [slice l r hi, ← ih ht]
    refine sum_congr rfl fun z hz => ?_
    simp only [List.foldr_cons, nab, update_self, update_idem]
    have b := boundary zero I (update z i (l i - 1))
      ⟨i, by rw [update_self]; omega⟩
    rw [line (fun k => I.foldr nab f (update z i k)) (hr i), b, sub_zero,
      ← fixed hz hi, update_eq_self]

end S140Aux

open S140Aux

theorem S140 : QPCP.Statement.S140 := by
  intro d f l u r zero hr diff Df
  have full : activeBox l r (List.finRange d) =
      (Fintype.piFinset fun i => Icc (l i) (u i)).filter (fun z => ∀ i, z i ≤ r i) := by
    ext z
    unfold S140Aux.activeBox
    simp only [mem_filter, Fintype.mem_piFinset, List.mem_finRange, ite_true, mem_Icc]
    exact ⟨fun h => ⟨fun i => ⟨(h i).1, (h i).2.trans (hr i).2⟩, fun i => (h i).2⟩,
      fun h i => ⟨(h.1 i).1, h.2 i⟩⟩
  calc
    f r = ∑ z ∈ activeBox l r (List.finRange d), Df z :=
      (telescope l r f zero (fun i => (hr i).1) _ (List.nodup_finRange d)).symm
    _ = _ := by
      rw [full, sum_filter]
      refine sum_congr rfl fun z _ => ?_
      by_cases h : ∀ i, z i ≤ r i
      · have all (i) : z i ≤ r i ∧ r i ≤ u i := ⟨h i, (hr i).2⟩
        simp [h, all]
      · rw [ite_eq_right h]
        push Not at h
        obtain ⟨i, hi⟩ := h
        rw [prod_eq_zero (mem_univ i) (by simp [not_le.mpr hi]), mul_zero]

end QPCP.Proof
