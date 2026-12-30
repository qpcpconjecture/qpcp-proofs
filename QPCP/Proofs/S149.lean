import QPCP.Statements

namespace QPCP.Proof

open Finset Matrix

-- Consolidated report, 06. Codewords remember both the slot choice
-- and the data. Reading a prescribed slot selects just one summand.
namespace S149Aux

private def label (z : Fin 2) : Fin 4 := if z = 0 then 1 else 2

private def marker {m : ℕ} (a : Fin m) (z : Fin 2) (j : Fin m) : Fin 4 :=
  if j < a then 0 else if j = a then label z else 3

private theorem hit {m : ℕ} (a j : Fin m) (z u : Fin 2) :
    marker a z j = label u ↔ a = j ∧ z = u := by
  by_cases h : j = a
  · subst j
    simp only [marker, lt_self_iff_false, ite_false, ite_true, true_and]
    unfold label
    split_ifs <;> omega
  · rw [marker, ite_eq_right h]
    simp only [Ne.symm h, false_and, iff_false]
    unfold label
    split_ifs <;> omega

private def slotWord {n : ℕ} (d : Fin n → ℕ) (a : ∀ v, Fin (d v)) (z : Fin n → Fin 2) :=
  fun v => marker (a v) (z v)

private theorem read {n : ℕ} (d : Fin n → ℕ) (a s : ∀ v, Fin (d v))
    (z u : Fin n → Fin 2) :
    (∀ v, slotWord d a z v (s v) = label (u v)) ↔ a = s ∧ z = u := by
  simp only [slotWord, hit, forall_and, funext_iff]

private theorem unique_code {n : ℕ} (d : Fin n → ℕ) (a b : ∀ v, Fin (d v))
    (z u : Fin n → Fin 2) : slotWord d a z = slotWord d b u ↔ a = b ∧ z = u := by
  refine ⟨fun h => (read d a b z u).mp ?_, ?_⟩
  · rw [h]
    exact (read d b b u u).mpr ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

-- A matrix whose columns are weighted sums of basis vectors.
private theorem compress {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype γ]
    (U : Matrix α β ℂ) (G : γ → β → α) (c : ℂ)
    (hu : ∀ x z, U x z = ∑ a, if x = G a z then c else 0)
    (M : Matrix α α ℂ) (z w : β) :
    (Uᴴ * M * U) z w = (star c * c) * ∑ a, ∑ b, M (G a z) (G b w) := by
  have step (x : α) : (M * U) x w = c * ∑ b, M x (G b w) := by
    simp only [Matrix.mul_apply, hu, Finset.mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    simp [mul_comm c]
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [conjTranspose_apply, hu, star_sum, apply_ite star, star_zero,
    Finset.sum_mul, ite_mul, zero_mul, step]
  rw [sum_comm]
  simp [Finset.mul_sum, mul_assoc]

private theorem weight {n : ℕ} (d : Fin n → ℕ) (s : ∀ i, Fin (d i)) :
    let c := ∏ i, ((Real.sqrt (d i))⁻¹ : ℂ)
    star c * c = ∏ i, (d i : ℂ)⁻¹ ∧
      star c * c * (Fintype.card (∀ i, Fin (d i)) : ℂ) = 1 := by
  intro c
  have sq : star c * c = ∏ i, (d i : ℂ)⁻¹ := by
    rw [show c = ∏ i, ((Real.sqrt (d i))⁻¹ : ℂ) from rfl, star_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have e := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (d i))
    simp [← mul_inv, ← Complex.ofReal_mul, e]
  refine ⟨sq, ?_⟩
  rw [sq, Fintype.card_pi, Nat.cast_prod, ← prod_mul_distrib]
  refine prod_eq_one fun i _ => ?_
  rw [Fintype.card_fin]
  exact inv_mul_cancel₀ (by exact_mod_cast (Fin.pos (s i)).ne')

end S149Aux

open S149Aux

theorem S149 : QPCP.Statement.S149 := by
  intro n d s h sym word V R
  let c := ∏ i, ((Real.sqrt (d i))⁻¹ : ℂ)
  have cols (x z) : V x z = ∑ a, if x = slotWord d a z then c else 0 := by
    rw [show V x z = ∏ v, ∑ i, if x v = marker i (z v) then
        ((Real.sqrt (d v))⁻¹ : ℂ) else 0 from rfl, Fintype.prod_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases hx : x = slotWord d a z
    · subst x
      simp [slotWord, c]
    · rw [ite_eq_right hx]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  -- If a selected slot is not a marker the reader vanishes. Otherwise
  -- the two selected labels determine both indices of h.
  have entry (a b : ∀ i, Fin (d i)) (z w : Fin n → Fin 2) :
      R (slotWord d a z) (slotWord d b w) = if a = s then (if b = s then h z w else 0) else 0 := by
    have test (u v : Fin n → Fin 2) :
        (∀ i, slotWord d a z i (s i) = label (u i) ∧ slotWord d b w i (s i) = label (v i)) ↔
          a = s ∧ b = s ∧ z = u ∧ w = v := by
      rw [forall_and, S149Aux.read, S149Aux.read, and_and_and_comm, and_assoc]
    change (if ∀ i j, j ≠ s i → slotWord d a z i j = slotWord d b w i j then
      ∑ u, ∑ v, if ∀ i, slotWord d a z i (s i) = label (u i) ∧
        slotWord d b w i (s i) = label (v i) then h u v else 0 else 0) = _
    simp only [test]
    by_cases ha : a = s
    · by_cases hb : b = s
      · subst a b
        have off (i) (j) (ne : j ≠ s i) : slotWord d s z i j = slotWord d s w i j := by
          simp [slotWord, marker, ne]
        rw [ite_eq_left off]
        simp [ite_and]
      · simp [hb]
    · simp [ha]
  obtain ⟨sq, norm⟩ := weight d s
  constructor
  · ext z w
    have eq := compress V (slotWord d) c cols 1 z w
    rw [Matrix.mul_one] at eq
    rw [eq, Matrix.one_apply]
    by_cases hz : z = w
    · subst w
      simpa [Matrix.one_apply, unique_code, c] using norm
    · simp [unique_code, hz]
  · ext z w
    rw [compress V (slotWord d) c cols, Matrix.smul_apply, smul_eq_mul]
    simp only [entry, c, ← sq, sum_ite_irrel, sum_ite_eq', mem_univ, ite_true, sum_const_zero]

end QPCP.Proof
