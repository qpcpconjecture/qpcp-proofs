import QPCP.Statements

namespace QPCP.Proof

open Finset

-- Volume VIII, Lemma 3.1. A single edge acts by an involution on
-- short parity labels. Choose an anchor by the set of vertices with
-- a unique such label, which is unchanged across the edge.
namespace S207Aux

private def wt {m : ℕ} (x : Fin m → ZMod 2) :=
  (univ.filter fun i => x i ≠ 0).card

private def imageOf {m n : ℕ} (Q : Fin m → Fin n → ZMod 2) (t : Fin m → ZMod 2) :=
  ∑ e, t e • Q e

private def flip {m : ℕ} (e : Fin m) (t : Fin m → ZMod 2) := t + Pi.single e 1

private theorem twice {m : ℕ} (e : Fin m) (t : Fin m → ZMod 2) :
    flip e (flip e t) = t := by rw [flip, flip, add_assoc, ZModModule.add_self, add_zero]

private theorem image_flip {m n : ℕ} (Q : Fin m → Fin n → ZMod 2)
    (e : Fin m) (t : Fin m → ZMod 2) :
    imageOf Q (flip e t) = imageOf Q t + Q e := by
  simp [imageOf, flip, add_smul, sum_add_distrib, Pi.single_apply, ite_smul]

private theorem wt_add {m : ℕ} (x y : Fin m → ZMod 2) : wt (x + y) ≤ wt x + wt y := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  have h := (mem_filter.mp hi).2
  by_cases hx : x i = 0
  · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, by simpa [hx] using h⟩))
  exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _, hx⟩))

private theorem wt_flip {m : ℕ} (e : Fin m) (t : Fin m → ZMod 2) :
    wt (flip e t) ≤ wt t + 1 := by
  have h : wt (Pi.single e 1 : Fin m → ZMod 2) = 1 := by
    simp [wt, Pi.single_apply, filter_eq']
  exact (wt_add t _).trans_eq (congrArg (wt t + ·) h)

private def short {m n : ℕ} (Q : Fin m → Fin n → ZMod 2) (h : ℕ)
    (x z : Fin n → ZMod 2) (t : Fin m → ZMod 2) :=
  wt t < h ∧ imageOf Q t = x + z

private def phase {m : ℕ} (s t : Fin m → ZMod 2) : ℤ := (-1) ^ (s ⬝ᵥ t).val

private theorem phase_flip {m : ℕ} (s t : Fin m → ZMod 2) (e : Fin m) :
    phase s (flip e t) = (-1) ^ (s e).val * phase s t := by
  rw [phase, phase, flip, dotProduct_add, dotProduct_single_one, ZMod.val_add,
    ← neg_one_pow_eq_pow_mod_two, pow_add, mul_comm]

private theorem unique_flip {m : ℕ} {P R : (Fin m → ZMod 2) → Prop} {e : Fin m}
    (f : ∀ t, P t → R (flip e t)) (g : ∀ t, R t → P (flip e t)) :
    (∃! t, P t) → ∃! t, R t := by
  rintro ⟨t, ht, hu⟩
  refine ⟨flip e t, f t ht, fun s hs => ?_⟩
  exact (twice e s).symm.trans (congrArg (flip e) (hu _ (g s hs)))

-- A flip increases weight by at most one. The boundary value h is
-- impossible because the two endpoints have combined weight at most 2w.
private theorem extend {m n w h : ℕ} {Q : Fin m → Fin n → ZMod 2}
    (block : ∀ t, wt t = h → 2 * w < wt (imageOf Q t))
    {x z : Fin n → ZMod 2} {e : Fin m} (hx : wt (x + Q e) ≤ w) (hz : wt z ≤ w)
    (t : Fin m → ZMod 2) (ht : short Q h x z t) :
    short Q h (x + Q e) z (flip e t) := by
  have eq : imageOf Q (flip e t) = x + Q e + z := by
    rw [image_flip, ht.2, add_right_comm]
  refine ⟨?_, eq⟩
  have hle : wt (flip e t) ≤ h := (wt_flip e t).trans ht.1
  refine lt_of_le_of_ne hle fun hh => ?_
  have ht' := block _ hh
  rw [eq] at ht'
  exact (not_lt_of_ge ((wt_add _ _).trans ((Nat.add_le_add hx hz).trans_eq
    (two_mul w).symm))) ht'

private theorem balanced {m n w h : ℕ} {Q : Fin m → Fin n → ZMod 2}
    (block : ∀ t, wt t = h → 2 * w < wt (imageOf Q t))
    (self : ∀ x, ∃! t, short Q h x x t) (s : Fin m → ZMod 2) :
    ∃ f : (Fin n → ZMod 2) → ℤ, (∀ x, wt x ≤ w → f x = 1 ∨ f x = -1) ∧
      ∀ (e : Fin m) x, wt x ≤ w → wt (x + Q e) ≤ w →
        f (x + Q e) = (-1) ^ (s e).val * f x := by
  classical
  let good := fun x z => wt z ≤ w ∧ ∃! t, short Q h x z t
  -- The choice depends only on the predicate, which is identical at both endpoints.
  let root := fun x => Classical.epsilon (good x)
  let label := fun x => Classical.epsilon (short Q h x (root x))
  have ok (x) (hx : wt x ≤ w) : good x (root x) :=
    Classical.epsilon_spec ⟨x, hx, self x⟩
  have spec (x) (hx : wt x ≤ w) : short Q h x (root x) (label x) :=
    Classical.epsilon_spec (ok x hx).2.exists
  refine ⟨fun x => phase s (label x), fun _ _ => neg_one_pow_eq_or ℤ _, ?_⟩
  intro e x hx hy
  have back : x + Q e + Q e = x := by rw [add_assoc, ZModModule.add_self, add_zero]
  have same : good x = good (x + Q e) := by
    funext z
    apply propext
    refine and_congr_right fun hz => ?_
    have f := extend (x := x) (e := e) block hy hz
    have g := extend (x := x + Q e) (e := e) block (by rwa [back]) hz
    rw [back] at g
    exact ⟨unique_flip f g, unique_flip g f⟩
  have hr : root x = root (x + Q e) := congrArg Classical.epsilon same
  have he := extend (e := e) block hy (ok x hx).1 _ (spec x hx)
  rw [hr] at he
  have hl := (ok _ hy).2.unique (spec _ hy) he
  exact (congrArg (phase s) hl).trans (phase_flip s (label x) e)

end S207Aux

open S207Aux

theorem S207 : QPCP.Statement.S207 := by
  intro m n Q a L w wtn wtm _ hex hL hgap s
  let h := ⌊L⌋.toNat
  have hn : 0 < h := by unfold h; omega
  have hc : (h : ℝ) = (⌊L⌋ : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ ⌊L⌋))
  rw [← hc] at hgap
  have ha := pos_of_mul_pos_left (lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ 2 * w) hgap)
    (Nat.cast_nonneg _)
  have he (t : Fin m → ZMod 2) (hp : 0 < wt t) (ht : wt t ≤ h) :
      a * (wt t : ℝ) ≤ wt (imageOf Q t) := by
    have hl : (wt t : ℝ) ≤ h := by exact_mod_cast ht
    exact hex t hp (hl.trans (hc.trans_le (Int.floor_le L)))
  refine balanced (Q := Q) (h := h) (w := w) ?_ ?_ s
  · intro t ht
    have hbig := he t (ht.symm ▸ hn) ht.le
    rw [ht] at hbig
    exact_mod_cast hgap.trans_le hbig
  · -- Each point serves as its own anchor because the only short kernel label is zero.
    intro x
    refine ⟨0, ⟨by simpa [wt] using hn, by simp [imageOf, ZModModule.add_self]⟩, ?_⟩
    intro t ht
    by_contra hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have hp : 0 < wt t := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    have hbig := he t hp ht.1.le
    rw [ht.2, ZModModule.add_self, show wt (0 : Fin n → ZMod 2) = 0 by simp [wt],
      Nat.cast_zero] at hbig
    exact (not_lt_of_ge hbig) (mul_pos ha (by exact_mod_cast hp))

end QPCP.Proof
