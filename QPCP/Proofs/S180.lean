import QPCP.Statements

namespace QPCP.Proof

open Finset

-- Put all occupied block indices into j slots. Unused slots may repeat a
-- block because the decoder will always see the same bits for that index.
private theorem s180_labels {r j : ℕ} (B : Finset ℕ) (hc : B.card ≤ j)
    (hr : ∀ n ∈ B, n ≤ r) :
    ∃ label : Fin j → Fin (r + 1), ∀ n ∈ B, ∃ i, (label i).val = n := by
  obtain ⟨e⟩ : Nonempty (B ↪ Fin j) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hc)
  let name (n : B) : Fin (r + 1) := ⟨n.val, Nat.lt_succ_of_le (hr _ n.property)⟩
  refine ⟨Function.extend e name (fun _ => 0), fun n hn => ⟨e ⟨n, hn⟩, ?_⟩⟩
  rw [e.injective.extend_apply]

theorem S180 : QPCP.Statement.S180 := by
  intro r f Q j hr _ hQ hQr _ hj b
  have hf : 0 < f := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.div_zero] at hQr
    exact Nat.not_succ_le_zero _ (hQ.trans hQr)
  have hfj : f * j ≤ r := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hf).mp (hj.trans hQr)
  let words := univ.filter fun x : Fin r → Bool => b x ≤ j
  constructor
  · -- Inject arbitrary fj-bit prefixes by filling the remainder with zeros.
    let pad (x : Fin (f * j) → Bool) (p : Fin r) :=
      if h : p.val < f * j then x ⟨p.val, h⟩ else false
    have hinj : Function.Injective pad := by
      intro x y h
      funext p
      simpa [pad, p.isLt] using congrFun h (Fin.castLE hfj p)
    have hmem (x : Fin (f * j) → Bool) : pad x ∈ words := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      unfold b
      refine (card_le_card ?_).trans (card_range j).le
      intro n hn
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
      have h := (mem_filter.mp hp).2
      have hlt : p.val < f * j := by
        by_contra hge
        simp [pad, hge] at h
      rw [mem_range, Nat.div_lt_iff_lt_mul hf, mul_comm]
      exact hlt
    calc
      _ = (univ : Finset (Fin (f * j) → Bool)).card := by simp
      _ ≤ words.card := card_le_card_of_injOn pad (fun x _ => hmem x) hinj.injOn
  · -- Decode a slot by matching the block number and testing its offset.
    let Slot := Fin (r + 1) × (Fin f → Bool)
    let offset (p : Fin r) : Fin f := ⟨p.val % f, Nat.mod_lt _ hf⟩
    let decode (z : Fin j → Slot) (p : Fin r) :=
      decide (∃ i, (z i).1.val = p.val / f ∧ (z i).2 (offset p) = true)
    have cover : Set.SurjOn decode ↑(univ : Finset (Fin j → Slot)) ↑words := by
      intro x hx
      let B := (univ.filter fun p : Fin r => x p = true).image fun p => p.val / f
      have hc : B.card ≤ j := (mem_filter.mp hx).2
      have hrB (n : ℕ) (hn : n ∈ B) : n ≤ r := by
        obtain ⟨p, _, rfl⟩ := mem_image.mp hn
        exact (Nat.div_le_self _ _).trans p.isLt.le
      obtain ⟨label, hl⟩ := s180_labels B hc hrB
      let readBit (n : ℕ) := if h : n < r then x ⟨n, h⟩ else false
      let code (i : Fin j) : Slot :=
        (label i, fun o => readBit (o.val + f * (label i).val))
      refine ⟨code, mem_univ _, ?_⟩
      funext p
      have read (i : Fin j) (hi : (label i).val = p.val / f) :
          (code i).2 (offset p) = x p := by
        change readBit (p.val % f + f * (label i).val) = _
        rw [hi, Nat.mod_add_div]
        simp [readBit]
      rw [Bool.eq_iff_iff]
      simp only [decode, decide_eq_true_eq]
      constructor
      · rintro ⟨i, hi, hbit⟩
        exact (read i hi).symm.trans hbit
      · intro hp
        obtain ⟨i, hi⟩ := hl _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ p, hp⟩))
        exact ⟨i, hi, (read i hi).trans hp⟩
    calc
      words.card ≤ (univ : Finset (Fin j → Slot)).card := card_le_card_of_surjOn decode cover
      _ = ((r + 1) * 2 ^ f) ^ j := by simp [Slot]
      _ ≤ (2 ^ f * 2 ^ f) ^ j := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hr) _
      _ = _ := by rw [← pow_add, ← pow_mul, two_mul]

end QPCP.Proof
