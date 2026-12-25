import QPCP.Statements

namespace QPCP.Proof

-- Adapted from Note380. Identify the columns first, then reindex the dot product.
open Matrix

private def unitBit {n : ℕ} (j : Fin n) : Fin n → ZMod 2 := fun i => if i = j then 1 else 0

private theorem weight_one {n : ℕ} (j : Fin n) : hammingNorm (unitBit j) = 1 := by
  simp [hammingNorm, unitBit, Finset.filter_eq' ]

private theorem preimages {n : ℕ} (C : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (∃ x, x ≠ 0 ∧ C *ᵥ x = 0) ∨
    ∀ j : Fin n, ∃ x, x ≠ 0 ∧ C *ᵥ x = unitBit j ∧ hammingNorm (C *ᵥ x) ≤ hammingNorm x := by
  by_cases hk : ∃ x, x ≠ 0 ∧ C *ᵥ x = 0
  · exact Or.inl hk
  right
  have hi : Function.Injective C.mulVecLin := by
    intro x y h
    by_contra he
    exact hk ⟨x-y, sub_ne_zero.mpr he, show C.mulVecLin (x-y) = 0 by rw [map_sub, h, sub_self]⟩
  intro j
  obtain ⟨x, he⟩ := (Finite.injective_iff_surjective.mp hi) (unitBit j)
  change C *ᵥ x = unitBit j at he
  have hx : x ≠ 0 := by
    intro e
    have hh := congrArg hammingNorm he
    rw [e, mulVec_zero, hammingNorm_zero, weight_one] at hh
    contradiction
  exact ⟨x,hx,he,by rw [he,weight_one]; exact hammingNorm_pos_iff.mpr hx⟩

/-- If there is no weight loss, the inverse sends unit vectors to distinct unit vectors. -/
private theorem permutation {n : ℕ} (C : Matrix (Fin n) (Fin n) (ZMod 2))
    (lossless : ∀ x, hammingNorm x ≤ hammingNorm (C *ᵥ x)) :
    ∃ p : Equiv.Perm (Fin n), ∀ j, C *ᵥ unitBit (p j) = unitBit j := by
  rcases preimages C with ⟨x,hx,h⟩ | h
  · have := lossless x
    rw [h, hammingNorm_zero] at this
    exact (hx (hammingNorm_eq_zero.mp (Nat.eq_zero_of_le_zero this))).elim
  have he : ∀ j, ∃ i, C *ᵥ unitBit i = unitBit j := by
    intro j
    obtain ⟨x,_,eq,hx⟩ := h j
    have hw := (lossless x).antisymm hx
    rw [eq, weight_one] at hw
    obtain ⟨i,hs⟩ := Finset.card_eq_one.mp hw
    have ex : x = unitBit i := by
      funext k
      have hk : x k ≠ 0 ↔ k = i := by
        simpa using Finset.ext_iff.mp hs k
      by_cases hki : k = i
      · have h1 : x k = 1 := by
          have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
          exact this _ (hk.mpr hki)
        rw [unitBit, ite_eq_left hki, h1]
      · simp [unitBit, hki, not_ne_iff.mp (mt hk.mp hki)]
    exact ⟨i,ex ▸ eq⟩
  choose f hf using he
  have hinj : Function.Injective f := by
    intro i j e
    have hunit : unitBit i = unitBit j := by rw [← hf i,e,hf j]
    by_contra ne
    have := congrFun hunit i
    simp [unitBit,ne] at this
  exact ⟨Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩, hf⟩

theorem S126 : QPCP.Statement.S126 := by
  intro n C
  by_cases h : ∀ x, hammingNorm x ≤ hammingNorm (C *ᵥ x)
  · obtain ⟨p,hp⟩ := permutation C h
    left
    refine ⟨p, fun x => ?_⟩
    funext i
    have col (j : Fin n) : C i (p j) = if i = j then 1 else 0 := by
      simpa [mulVec,dotProduct,unitBit] using congrFun (hp j) i
    change ∑ j, C i j * x j = x (p i)
    rw [← Equiv.sum_comp p (fun j => C i j * x j)]
    simp [col]
  · push Not at h
    obtain ⟨x,hx⟩ := h
    exact Or.inr ⟨x,fun he => by simp [he] at hx,hx⟩

end QPCP.Proof
