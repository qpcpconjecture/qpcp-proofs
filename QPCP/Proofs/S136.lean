import QPCP.Statements

namespace QPCP.Proof

open Finset

-- Continuation 51, E23. A used edge confines the first coordinate to
-- one interval of length t and the second to one residue class modulo t.
namespace S136Aux

-- Cross-multiplied adjacent ratios are monotone throughout the support.
private theorem adjacent {b : ℤ → ℝ} (hn : ∀ j, 0 ≤ b j)
    (hc : ∀ j, b (j - 1) * b (j + 1) ≤ b j ^ 2)
    (hs : ∀ x y z, x < y → y < z → 0 < b x → 0 < b z → 0 < b y)
    {x y : ℤ} (hxy : x ≤ y) : b x * b (y + 1) ≤ b (x + 1) * b y := by
  induction y, hxy using Int.leInduction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ y h ih =>
    rcases le_or_gt (b x * b (y + 1 + 1)) 0 with h0 | h0
    · exact h0.trans (mul_nonneg (hn _) (hn _))
    have hy := hs x (y + 1) (y + 1 + 1) (by omega) (by omega)
      (pos_of_mul_pos_left h0 (hn _)) (pos_of_mul_pos_right h0 (hn _))
    have hmid := hc (y + 1)
    rw [add_sub_cancel_right] at hmid
    apply le_of_mul_le_mul_left _ hy
    have hz := hn (y + 1 + 1)
    have hx := hn (x + 1)
    linear_combination (b (y + 1 + 1)) * ih + b (x + 1) * hmid

private theorem inward {b : ℤ → ℝ} (hn : ∀ j, 0 ≤ b j)
    (hc : ∀ j, b (j - 1) * b (j + 1) ≤ b j ^ 2)
    (hs : ∀ x y z, x < y → y < z → 0 < b x → 0 < b z → 0 < b y)
    {x z y : ℤ} (hx : x ≤ z) (hy : z ≤ y) : b x * b y ≤ b z * b (x + y - z) := by
  induction y, hy using Int.leInduction generalizing x with
  | base => rw [add_sub_cancel_right, mul_comm]
  | succ y h ih =>
    rcases hx.eq_or_lt with rfl | hl
    · rw [add_sub_cancel_left]
    refine (adjacent hn hc hs (hx.trans h)).trans ?_
    rw [add_comm y 1, ← add_assoc]
    exact ih (Int.add_one_le_of_lt hl)

private theorem edge {x y u : ℤ} {i : ℕ} (hxy : x < y)
    (hb : (y - x).toNat.testBit i = true) (he : x + (y - x) % 2 ^ i = u) :
    u - 2 ^ i < x ∧ x ≤ u ∧ u + 2 ^ i ≤ y ∧ (2 : ℤ) ^ i ∣ y - u := by
  have hp : (0 : ℤ) < 2 ^ i := by positivity
  have ht : (2 : ℤ) ^ i ≤ y - x := by
    have h := Nat.ge_two_pow_of_testBit hb
    have h' : ((2 : ℕ) ^ i : ℤ) ≤ ((y - x).toNat : ℤ) := by exact_mod_cast h
    simpa [Int.toNat_of_nonneg (sub_nonneg.mpr hxy.le)] using h'
  have d : (2 : ℤ) ^ i ∣ y - u := by
    rw [← he, ← sub_sub]
    exact Int.dvd_self_sub_emod
  have l := Int.emod_nonneg (y - x) hp.ne'
  have r := Int.emod_lt_of_pos (y - x) hp
  have hgap := Int.le_of_dvd (by omega) d
  exact ⟨by omega, by omega, le_sub_iff_add_le'.mp hgap, d⟩

-- Two distinct possible endpoints differ by at least t. Their starting
-- points differ by less than t, so the residual index recovers the pair.
private theorem recover {S : Finset (ℤ × ℤ)} {u t : ℤ}
    (he : ∀ p ∈ S, u - t < p.1 ∧ p.1 ≤ u ∧ u + t ≤ p.2 ∧ t ∣ p.2 - u)
    (z : ℤ) : Set.InjOn (fun p : ℤ × ℤ => p.1 + p.2 - z) S := by
  have le (p) (hp : p ∈ S) (q) (hq : q ∈ S)
      (e : p.1 + p.2 - z = q.1 + q.2 - z) : p.2 ≤ q.2 := by
    obtain ⟨l, _, _, d⟩ := he p hp
    obtain ⟨_, r, _, d'⟩ := he q hq
    by_contra! h
    have ht := Int.le_of_dvd (sub_pos.mpr h) (show t ∣ p.2 - q.2 by
      simpa using dvd_sub d d')
    omega
  intro p hp q hq e
  have h := le_antisymm (le p hp q hq e) (le q hq p hp e.symm)
  change p.1 + p.2 - z = q.1 + q.2 - z at e
  exact Prod.ext (by omega) h

end S136Aux

open S136Aux

theorem S136 : QPCP.Statement.S136 := by
  intro b u i S hn ht hc hs he
  have edges (p) (hp : p ∈ S) := edge (he p hp).1 (he p hp).2.1 (he p hp).2.2
  have bound (z) (l : u ≤ z) (r : z ≤ u + 2 ^ i) : ∑ p ∈ S, b p.1 * b p.2 ≤ b z := by
    let f := fun p : ℤ × ℤ => p.1 + p.2 - z
    calc
      _ ≤ ∑ p ∈ S, b z * b (f p) := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨_, hx, hy, _⟩ := edges p hp
        exact inward hn hc hs (hx.trans l) (r.trans hy)
      _ = b z * ∑ v ∈ S.image f, b v := by
        rw [← Finset.mul_sum, sum_image (recover edges z)]
      _ ≤ b z := mul_le_of_le_one_right (hn _) (ht _)
  have hu : u ≤ u + 2 ^ i := le_add_of_nonneg_right (by positivity)
  exact le_min (bound u le_rfl hu) (bound _ hu le_rfl)

end QPCP.Proof
