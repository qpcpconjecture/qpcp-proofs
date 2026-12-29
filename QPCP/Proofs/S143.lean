import QPCP.Statements
import QPCP.Proofs.S036

namespace QPCP.Proof

open Matrix Finset
open scoped ComplexOrder MatrixOrder
open Classical

-- Continuation 47, §3.7. Use a common pair of history vectors for all
-- rows. Center each angle increment on the fiber it crosses. Each row
-- involves at most k such steps. The weighted direct sum keeps all cross
-- terms between the imperfect histories and the residual vectors.
namespace S143Aux

private noncomputable def window {L : ℕ} (k : ℕ) (p : Fin (L + 1) → ℝ) (j : Fin L) : ℝ :=
  ∑ t, if j.val + 1 - k ≤ t.val ∧ t.val ≤ j.val + k then p t else 0

private noncomputable def angle {L : ℕ} (b : Fin L → ℝ) (t : Fin (L + 1)) : ℝ :=
  ∑ j, if j.val < t.val then b j else 0

private def Same {L : ℕ} (S : Finset (Fin L)) (s t : Fin (L + 1)) : Prop :=
  ∀ i ∉ S, i.val < s.val ↔ i.val < t.val

private theorem Same.trans {L : ℕ} {S : Finset (Fin L)} {s t u : Fin (L + 1)}
    (h : Same S s t) (h' : Same S t u) : Same S s u :=
  fun i hi => (h i hi).trans (h' i hi)

private theorem gap {L k : ℕ} {S : Finset (Fin L)} {s t : Fin (L + 1)}
    (hs : S.card ≤ k) (h : Same S s t) : s.val ≤ t.val + k := by
  have sub : Ico t.val s.val ⊆ S.image Fin.val := by
    intro j hj
    obtain ⟨lo, hi⟩ := mem_Ico.mp hj
    let i : Fin L := ⟨j, hi.trans_le (Nat.le_of_lt_succ s.isLt)⟩
    have mem : i ∈ S := by
      by_contra hn
      exact (not_lt.mpr lo) ((h i hn).mp hi)
    exact mem_image.mpr ⟨i, mem, rfl⟩
  have card := (card_le_card sub).trans (card_image_le.trans hs)
  rw [Nat.card_Ico, Nat.sub_le_iff_le_add, add_comm k] at card
  exact card

-- Replace a supported step by half its height on the fiber it crosses.
-- Elsewhere that step is already constant on each fiber.
private noncomputable def piece {L : ℕ} (S : Finset (Fin L)) (b : Fin L → ℝ)
    (j : Fin L) (t : Fin (L + 1)) : ℝ :=
  if j ∈ S ∧ Same S t j.castSucc then b j / 2 else if j.val < t.val then b j else 0

private noncomputable def center {L : ℕ} (S : Finset (Fin L)) (b : Fin L → ℝ)
    (t : Fin (L + 1)) := ∑ j, piece S b j t

private theorem center_eq {L : ℕ} {S : Finset (Fin L)} {s t : Fin (L + 1)}
    (b : Fin L → ℝ) (h : Same S s t) : center S b s = center S b t := by
  refine sum_congr rfl fun j _ => ?_
  have same : Same S s j.castSucc ↔ Same S t j.castSucc :=
    ⟨fun e i hi => (h i hi).symm.trans (e i hi), h.trans⟩
  unfold piece
  rw [same]
  split
  · rfl
  next neg =>
    have eq : j.val < s.val ↔ j.val < t.val := by
      by_cases hj : j ∈ S
      · by_contra hn
        apply neg
        refine ⟨hj, fun i hi => ?_⟩
        have := h i hi
        rw [Fin.val_castSucc]
        omega
      exact h j hj
    simp only [eq]

private theorem piece_error {L k : ℕ} {S : Finset (Fin L)}
    (hs : S.card ≤ k) (b : Fin L → ℝ) (j : Fin L) (t : Fin (L + 1)) :
    ((if j.val < t.val then b j else 0) - piece S b j t) ^ 2 ≤
      if j.val + 1 - k ≤ t.val ∧ t.val ≤ j.val + k then (b j) ^ 2 / 4 else 0 := by
  unfold piece
  by_cases h : j ∈ S ∧ Same S t j.castSucc
  · rw [ite_eq_left h]
    obtain ⟨hj, ht⟩ := h
    have nextEdge : Same S j.succ j.castSucc := by
      intro i hi
      have ne : i ≠ j := fun he => hi (he.symm ▸ hj)
      rw [Fin.val_succ, Fin.val_castSucc]
      omega
    have rev : Same S j.castSucc t := fun i hi => (ht i hi).symm
    have lo := gap hs (nextEdge.trans rev)
    have up := gap hs ht
    rw [Fin.val_succ] at lo
    rw [Fin.val_castSucc] at up
    rw [ite_eq_left (And.intro (Nat.sub_le_iff_le_add.mpr lo) up)]
    split <;> apply le_of_eq <;> ring
  · rw [ite_eq_right h, sub_self, zero_pow (by decide : 2 ≠ 0)]
    exact ite_nonneg (by positivity) le_rfl

private theorem cost_one {L k : ℕ} {S : Finset (Fin L)} {p : Fin (L + 1) → ℝ}
    (hp : ∀ t, 0 ≤ p t) (hs : S.card ≤ k) (b : Fin L → ℝ) (j : Fin L) :
    ∑ t, p t * ((if j.val < t.val then b j else 0) - piece S b j t) ^ 2 ≤
      b j ^ 2 * window k p j / 4 := by
  refine (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (piece_error hs b j t) (hp t)).trans_eq ?_
  rw [window, Finset.mul_sum, Finset.sum_div]
  refine sum_congr rfl fun t _ => ?_
  split
  · rw [← mul_div_assoc, mul_comm (p t)]
  rw [mul_zero, mul_zero, zero_div]

-- The sum of squared angular errors is at most k times the sum of
-- the squared step errors. Each step error is supported in its window.
private theorem cost {L k : ℕ} {S : Finset (Fin L)} {p : Fin (L + 1) → ℝ}
    (hp : ∀ t, 0 ≤ p t) (hs : S.card ≤ k) (b : Fin L → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ j, b j ^ 2 * window k p j ≤ B) :
    ∑ t, p t * (angle b t - center S b t) ^ 2 ≤ (k : ℝ) ^ 2 * B / 4 := by
  let d (j : Fin L) (t : Fin (L + 1)) :=
    (if j.val < t.val then b j else 0) - piece S b j t
  have diff (t : Fin (L + 1)) : angle b t - center S b t = ∑ j ∈ S, d j t := by
    rw [angle, center, ← sum_sub_distrib]
    exact (sum_subset (subset_univ S) (fun j _ hj => by simp [piece, hj])).symm
  have cs (t : Fin (L + 1)) :
      (angle b t - center S b t) ^ 2 ≤ (k : ℝ) * ∑ j ∈ S, d j t ^ 2 := by
    rw [diff]
    have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun j => d j t)
    simp only [one_pow, one_mul, sum_const, nsmul_eq_mul, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs)
      (sum_nonneg fun _ _ => sq_nonneg _))
  calc
    _ ≤ (k : ℝ) * ∑ t, ∑ j ∈ S, p t * d j t ^ 2 := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun t _ => ?_
      rw [← Finset.mul_sum, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (cs t) (hp t)
    _ ≤ (k : ℝ) * ∑ _j ∈ S, B / 4 := by
      rw [sum_comm]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact sum_le_sum fun j _ => (cost_one hp hs b j).trans (div_le_div_of_nonneg_right
        (hb j) (by norm_num))
    _ ≤ (k : ℝ) * ((k : ℝ) * (B / 4)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hs)
        (by positivity)) (by positivity)
    _ = _ := by rw [← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, sq]

private theorem window_total {L k : ℕ} {p : Fin (L + 1) → ℝ}
    (hp : ∀ t, 0 ≤ p t) (total : ∑ t, p t = 1) :
    ∑ j, window k p j ≤ 2 * (k : ℝ) := by
  unfold window
  rw [sum_comm]
  have bound (t : Fin (L + 1)) :
      (∑ j : Fin L, if j.val + 1 - k ≤ t.val ∧ t.val ≤ j.val + k then p t else 0) ≤
        2 * (k : ℝ) * p t := by
    let s := univ.filter fun j : Fin L => j.val + 1 - k ≤ t.val ∧ t.val ≤ j.val + k
    have sub : s.image Fin.val ⊆ Ico (t.val - k) (t.val + k) := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      obtain ⟨_, lo, up⟩ := mem_filter.mp hj
      exact mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr up, Nat.sub_le_iff_le_add.mp lo⟩
    have card := card_le_card sub
    rw [card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at card
    have size : s.card ≤ 2 * k := by omega
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (hp t)
  refine (sum_le_sum fun t _ => bound t).trans_eq ?_
  rw [← Finset.mul_sum, total, mul_one]

-- Two applications of Cauchy-Schwarz avoid differentiating x ↦ x^(-1/2).
private theorem cubic {L : ℕ} (hL : 1 ≤ L) (a : Fin L → ℝ)
    (ha : ∀ j, 0 < a j) :
    (L : ℝ) ^ 3 / (∑ j, a j) ≤ (∑ j, (Real.sqrt (a j))⁻¹) ^ 2 := by
  let s : Finset (Fin L) := univ
  let b (j : Fin L) := Real.sqrt (a j)
  let S := ∑ j ∈ s, (b j)⁻¹
  let T := ∑ j ∈ s, b j
  have len : (∑ _j ∈ s, (1 : ℝ)) = L := by simp [s]
  have hb (j) : 0 < b j := Real.sqrt_pos.mpr (ha j)
  -- L² ≤ S T and T² ≤ L ∑ aⱼ give the bound after canceling L.
  have lo : (L : ℝ) ^ 2 ≤ S * T := by
    rw [← len]
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun j _ => (inv_pos.mpr (hb j)).le)
      (fun j _ => (hb j).le)
    intro j _
    rw [one_pow, inv_mul_cancel₀ (hb j).ne']
  have hi : T ^ 2 ≤ (L : ℝ) * ∑ j ∈ s, a j := by
    rw [← len]
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun _ _ => zero_le_one)
      (fun j _ => (ha j).le)
    intro j _
    rw [one_mul, show b j ^ 2 = a j from Real.sq_sqrt (ha j).le]
  have hp : 0 < ∑ j ∈ s, a j := sum_pos (fun j _ => ha j) ⟨⟨0, hL⟩, mem_univ _⟩
  apply (div_le_iff₀ hp).mpr
  have h : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L from hL)
  apply le_of_mul_le_mul_left _ h
  calc
    (L : ℝ) * L ^ 3 = ((L : ℝ) ^ 2) ^ 2 := by rw [← pow_succ', ← pow_mul]
    _ ≤ (S * T) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) lo 2
    _ ≤ S ^ 2 * ((L : ℝ) * ∑ j ∈ s, a j) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)
    _ = _ := mul_left_comm _ _ _

-- Use inverse square-root increments to equalize the quantities bⱼ² aⱼ.
-- The final factor k²/4 is the one in the row estimate above.
private theorem profile {L k : ℕ} {p : Fin (L + 1) → ℝ}
    (hp : ∀ t, 0 ≤ p t) (total : ∑ t, p t = 1)
    (hk : 1 ≤ k) (hkl : k ≤ L) (ha : ∀ j, 0 < window k p j) :
    ∃ (b : Fin L → ℝ) (B : ℝ), 0 ≤ B ∧ (∑ j, b j) = Real.pi / 2 ∧
      (∀ j, b j ^ 2 * window k p j ≤ B) ∧
      (k : ℝ) ^ 2 * B / 4 ≤ Real.pi ^ 2 * (k : ℝ) ^ 3 / (8 * (L : ℝ) ^ 3) := by
  let a := window k p
  let s := ∑ j, (Real.sqrt (a j))⁻¹
  have hl := hk.trans hkl
  have ne : (univ : Finset (Fin L)).Nonempty := ⟨⟨0, hl⟩, mem_univ _⟩
  have sa : 0 < ∑ j, a j := sum_pos (fun j _ => ha j) ne
  have hs : 0 < s := sum_pos (fun j _ => inv_pos.mpr (Real.sqrt_pos.mpr (ha j))) ne
  have low : (L : ℝ) ^ 3 ≤ s ^ 2 * (2 * (k : ℝ)) :=
    ((div_le_iff₀ sa).mp (cubic hl a ha)).trans
      (mul_le_mul_of_nonneg_left (window_total hp total) (sq_nonneg _))
  let c := Real.pi / 2 / s
  refine ⟨fun j => c * (Real.sqrt (a j))⁻¹, c ^ 2, sq_nonneg _, ?_, ?_, ?_⟩
  · rw [← Finset.mul_sum]
    exact div_mul_cancel₀ _ hs.ne'
  · intro j
    change (c * (Real.sqrt (a j))⁻¹) ^ 2 * a j ≤ _
    rw [mul_pow, inv_pow, Real.sq_sqrt (ha j).le, mul_assoc,
      inv_mul_cancel₀ (ha j).ne', mul_one]
  have hpL : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L from hl)
  have eq : (k : ℝ) ^ 2 * c ^ 2 / 4 =
      Real.pi ^ 2 * (k : ℝ) ^ 2 / (16 * s ^ 2) := by
    unfold c
    field_simp
    ring
  rw [eq, div_le_div_iff₀ (by positivity) (by positivity)]
  linear_combination 8 * Real.pi ^ 2 * (k : ℝ) ^ 2 * low

-- Elementary form identities, all on the original complex vectors.
private noncomputable def mass {X : Type} [Fintype X] (v : X → ℂ) :=
  (star v ⬝ᵥ v).re

private theorem energy_add {X : Type} [Fintype X] (A B : Matrix X X ℂ) (x : X → ℂ) :
    energyOn (A + B) x = energyOn A x + energyOn B x := by
  simp only [energyOn, add_mulVec, dotProduct_add, Complex.add_re]

private theorem energy_scale {X : Type} [Fintype X] (A : Matrix X X ℂ) (r : ℝ)
    (x : X → ℂ) : energyOn ((r : ℂ) • A) x = r * energyOn A x := by
  simp only [energyOn, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

private theorem energy_smul {X : Type} [Fintype X] (A : Matrix X X ℂ) (z : ℂ)
    (v : X → ℂ) : energyOn A (z • v) = ‖z‖ ^ 2 * energyOn A v := by
  rw [energyOn, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.re_ofReal_mul]
  rfl

private theorem energy_pos {X : Type} [Fintype X] {A : Matrix X X ℂ} (ha : A.PosSemidef)
    (v : X → ℂ) : 0 ≤ energyOn A v :=
  (Complex.le_def.mp (ha.dotProduct_mulVec_nonneg v)).1

private theorem energy_le {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℂ}
    (ha : (1 - A).PosSemidef) (v : X → ℂ) : energyOn A v ≤ mass v := by
  have b := energy_pos ha v
  rwa [energyOn, sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg] at b

private theorem weighted {X : Type} [Fintype X] {m : ℕ} (q : Fin m → ℝ)
    (A : Fin m → Matrix X X ℂ) (x y : X → ℂ) :
    energyOn (∑ i, (q i : ℂ) • A i) x + energyOn (∑ i, (q i : ℂ) • A i) y =
      ∑ i, q i * (energyOn (A i) x + energyOn (A i) y) := by
  simp only [energyOn, sum_mulVec, smul_mulVec, dotProduct_smul, dotProduct_sum, smul_eq_mul,
    Complex.re_sum, Complex.re_ofReal_mul, mul_add, sum_add_distrib]

private theorem ground {X : Type} [Fintype X] (H : Matrix X X ℂ) (x : X → ℂ) :
    groundEnergyOn H * mass x ≤ energyOn H x := by
  by_cases hx : x = 0
  · simp [hx, mass, energyOn]
  have hp : 0 < mass x := (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hx)).1
  let r := Real.sqrt (mass x)
  have sqr : r ^ 2 = mass x := Real.sq_sqrt hp.le
  have unit : IsStateOn (((r⁻¹ : ℝ) : ℂ) • x) := by
    have eq : star x ⬝ᵥ x = (mass x : ℂ) :=
      Complex.ext rfl ((Complex.im_eq_zero_iff_isSelfAdjoint _).mpr (star_dotProduct x x).symm)
    rw [IsStateOn, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, Complex.star_def, Complex.conj_ofReal, eq, ← mul_assoc, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← sq, inv_pow, sqr, inv_mul_cancel₀ hp.ne', Complex.ofReal_one]
  have h := S036 X H _ unit
  rw [energy_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    sqr, ← div_eq_inv_mul, le_div_iff₀ hp] at h
  exact h

-- Put both trial vectors, for every row, into one Hilbert space.
private noncomputable def component {X : Type} [Fintype X] [DecidableEq X]
    (q : ℝ) (A : Matrix X X ℂ) (u : X → ℂ) : EuclideanSpace ℂ X :=
  Real.sqrt q • WithLp.toLp 2 (CFC.sqrt A *ᵥ u)

private theorem component_sq {X : Type} [Fintype X] [DecidableEq X]
    {q : ℝ} {A : Matrix X X ℂ} (hq : 0 ≤ q) (ha : A.PosSemidef) (u : X → ℂ) :
    ‖component q A u‖ ^ 2 = q * energyOn A u := by
  unfold component
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hq,
    @norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm,
    star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self A ha.nonneg]
  rfl

private noncomputable def stack {X : Type} [Fintype X] [DecidableEq X] {m : ℕ}
    (q : Fin m → ℝ) (A : Fin m → Matrix X X ℂ) (f g : Fin m → X → ℂ) :
    PiLp 2 (fun _ : Fin m × Bool => EuclideanSpace ℂ X) :=
  WithLp.toLp 2 fun i => component (q i.1) (A i.1) (if i.2 then f i.1 else g i.1)

private theorem stack_sq {X : Type} [Fintype X] [DecidableEq X] {m : ℕ}
    {q : Fin m → ℝ} {A : Fin m → Matrix X X ℂ}
    (hq : ∀ i, 0 ≤ q i) (ha : ∀ i, (A i).PosSemidef) (f g : Fin m → X → ℂ) :
    ‖stack q A f g‖ ^ 2 = ∑ i, q i * (energyOn (A i) (f i) + energyOn (A i) (g i)) := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp [stack, component_sq (hq i) (ha i), mul_add]

private theorem triangle {X : Type} [Fintype X] [DecidableEq X] {m : ℕ}
    {q : Fin m → ℝ} {A : Fin m → Matrix X X ℂ}
    (hq : ∀ i, 0 ≤ q i) (ha : ∀ i, (A i).PosSemidef)
    (x y u v : X → ℂ) (f g : Fin m → X → ℂ) {C : ℝ}
    (base : ∀ i, energyOn (A i) (f i) + energyOn (A i) (g i) ≤
      energyOn (A i) u + energyOn (A i) v)
    (err : ∀ i, energyOn (A i) (x - f i) + energyOn (A i) (y - g i) ≤ C) :
    let H := ∑ i, (q i : ℂ) • A i
    energyOn H x + energyOn H y ≤ (Real.sqrt ((∑ i, q i) * C) +
      Real.sqrt (energyOn H u + energyOn H v)) ^ 2 := by
  intro H
  let U := stack q A (fun _ => x) (fun _ => y)
  let V := stack q A f g
  have eq : U - V = stack q A (fun i => x - f i) (fun i => y - g i) := by
    ext ⟨i, b⟩ : 1
    cases b <;> simp [U, V, stack, component, mulVec_sub, smul_sub]
  have hV : ‖V‖ ≤ Real.sqrt (energyOn H u + energyOn H v) := by
    apply Real.le_sqrt_of_sq_le
    unfold V H
    rw [weighted, stack_sq hq ha]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (base i) (hq i)
  have hR : ‖U - V‖ ≤ Real.sqrt ((∑ i, q i) * C) := by
    apply Real.le_sqrt_of_sq_le
    rw [eq, stack_sq hq ha, Finset.sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (err i) (hq i)
  have he : energyOn H x + energyOn H y = ‖U‖ ^ 2 := by
    unfold H U
    rw [weighted, stack_sq hq ha]
  rw [he]
  have h := norm_add_le (U - V) V
  rw [sub_add_cancel] at h
  exact pow_le_pow_left₀ (norm_nonneg _) (h.trans (add_le_add hR hV)) 2

-- A diagonal multiplier constant on each fiber commutes with the row.
-- The two centered multipliers therefore preserve total energy together.
private noncomputable def weight {X : Type} (f : X → ℝ) (v : X → ℂ) (x : X) : ℂ :=
  (f x : ℂ) * v x

private theorem weight_comm {X : Type} [Fintype X] {A : Matrix X X ℂ}
    {c : X → ℝ} (hc : ∀ i j, A i j ≠ 0 → c i = c j) (f : ℝ → ℝ) (x : X → ℂ) :
    A *ᵥ weight (f ∘ c) x = weight (f ∘ c) (A *ᵥ x) := by
  funext i
  simp only [weight, Function.comp_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : A i j = 0
  · rw [hij, zero_mul, zero_mul, mul_zero]
  rw [hc i j hij, mul_left_comm]

private theorem split_energy {X : Type} [Fintype X] {A : Matrix X X ℂ}
    {c : X → ℝ} (hc : ∀ i j, A i j ≠ 0 → c i = c j) (x : X → ℂ) :
    energyOn A (weight (Real.cos ∘ c) x) + energyOn A (weight (Real.sin ∘ c) x) =
      energyOn A x := by
  rw [energyOn, energyOn, energyOn, weight_comm hc, weight_comm hc, ← Complex.add_re]
  apply congrArg Complex.re
  unfold dotProduct
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have eq (f : ℝ → ℝ) :
      star (weight (f ∘ c) x) i * weight (f ∘ c) (A *ᵥ x) i =
      ((f (c i) ^ 2 : ℝ) : ℂ) * (star x i * (A *ᵥ x) i) := by
    simp only [Pi.star_apply, weight, Function.comp_apply, star_mul, Complex.star_def,
      Complex.conj_ofReal, Complex.ofReal_mul, sq]
    ac_rfl
  rw [eq, eq, ← add_mul, ← Complex.ofReal_add, Real.cos_sq_add_sin_sq,
    Complex.ofReal_one, one_mul]

private noncomputable def hist {L : ℕ} {ι : Type} (α : Fin (L + 1) → ℂ)
    (u : ι → ℂ) (x : Fin (L + 1) × ι) := α x.1 * u x.2

private noncomputable def trial {L : ℕ} {ι : Type} (α : Fin (L + 1) → ℂ)
    (u : ι → ℂ) (f : ℝ → ℝ) (θ : Fin (L + 1) → ℝ) :=
  weight (fun x : Fin (L + 1) × ι => f (θ x.1)) (hist α u)

private theorem base_cost {L : ℕ} {ι : Type} [Fintype ι]
    {A : Matrix (Fin (L + 1) × ι) (Fin (L + 1) × ι) ℂ}
    (ha : A.PosSemidef) {S : Finset (Fin L)}
    (hz : ∀ x y : Fin (L + 1) × ι, (∃ j : Fin L, min x.1.val y.1.val ≤ j.val ∧
      j.val < max x.1.val y.1.val ∧ j ∉ S) → A x y = 0)
    (α : Fin (L + 1) → ℂ) (φ χ : ι → ℂ) (b : Fin L → ℝ) :
    energyOn A (trial α φ Real.cos (center S b)) +
      energyOn A (trial α χ Real.sin (center S b)) ≤
      energyOn A (hist α φ) + energyOn A (hist α χ) := by
  let c (x : Fin (L + 1) × ι) := center S b x.1
  have hc (x y) (ne : A x y ≠ 0) : c x = c y := by
    apply center_eq
    intro i hi
    by_contra diff
    exact ne (hz x y ⟨i, by omega, by omega, hi⟩)
  have eq (u : ι → ℂ) :
      energyOn A (trial α u Real.cos (center S b)) +
      energyOn A (trial α u Real.sin (center S b)) = energyOn A (hist α u) :=
    split_energy hc (hist α u)
  exact add_le_add ((le_add_of_nonneg_right (energy_pos ha _)).trans_eq (eq φ))
    ((le_add_of_nonneg_left (energy_pos ha _)).trans_eq (eq χ))

private theorem tensor_mass {ι : Type} [Fintype ι] {n : ℕ}
    (z : Fin n → ℂ) {u : ι → ℂ} (hu : IsStateOn u) :
    let v := fun x : Fin n × ι => z x.1 * u x.2
    (star v ⬝ᵥ v).re = ∑ t, ‖z t‖ ^ 2 := by
  intro v
  have h : star v ⬝ᵥ v = ∑ t, star (z t) * z t * (star u ⬝ᵥ u) := by
    simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, v, Finset.mul_sum]
    refine sum_congr rfl fun t _ => sum_congr rfl fun i _ => ?_
    rw [star_mul]
    ac_rfl
  rw [h, Complex.re_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [show star u ⬝ᵥ u = 1 from hu, mul_one, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem chord (x m : ℝ) :
    (Real.cos x - Real.cos m) ^ 2 + (Real.sin x - Real.sin m) ^ 2 ≤ (x - m) ^ 2 := by
  have h : 1 - (x - m) ^ 2 / 2 ≤ Real.cos (x - m) := by apply Real.one_sub_sq_div_two_le_cos
  rw [Real.cos_sub] at h
  linear_combination 2 * h + Real.sin_sq_add_cos_sq x + Real.sin_sq_add_cos_sq m

private theorem weighted_mass {L : ℕ} {ι : Type} [Fintype ι]
    (α : Fin (L + 1) → ℂ) {u : ι → ℂ} (hu : IsStateOn u) (f : Fin (L + 1) → ℝ) :
    mass (weight (fun x : Fin (L + 1) × ι => f x.1) (hist α u)) =
      ∑ t, ‖α t‖ ^ 2 * (f t) ^ 2 := by
  let z (t : Fin (L + 1)) := α t * (f t : ℂ)
  have e : weight (fun x : Fin (L + 1) × ι => f x.1) (hist α u) =
      (fun x => z x.1 * u x.2) := by
    funext x
    unfold weight hist z
    rw [mul_left_comm, mul_assoc]
  rw [e]
  refine (tensor_mass z hu).trans (sum_congr rfl fun t _ => ?_)
  unfold z
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

private theorem pair_mass {L : ℕ} {ι : Type} [Fintype ι]
    {α : Fin (L + 1) → ℂ} (hα : ∑ t, ‖α t‖ ^ 2 = 1)
    {φ χ : ι → ℂ} (hφ : IsStateOn φ) (hχ : IsStateOn χ) (θ : Fin (L + 1) → ℝ) :
    mass (trial α φ Real.cos θ) + mass (trial α χ Real.sin θ) = 1 := by
  unfold trial
  rw [weighted_mass α hφ (fun t => Real.cos (θ t)), weighted_mass α hχ (fun t => Real.sin (θ t)),
    ← sum_add_distrib]
  refine Eq.trans (sum_congr rfl fun t _ => ?_) hα
  rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one]

private theorem residual_mass {L : ℕ} {ι : Type} [Fintype ι]
    (α : Fin (L + 1) → ℂ) {u : ι → ℂ} (hu : IsStateOn u) (f : ℝ → ℝ)
    (θ c : Fin (L + 1) → ℝ) :
    mass (trial α u f θ - trial α u f c) = ∑ t, ‖α t‖ ^ 2 * (f (θ t) - f (c t)) ^ 2 := by
  have eq : trial α u f θ - trial α u f c =
      weight (fun x : Fin (L + 1) × ι => f (θ x.1) - f (c x.1)) (hist α u) := by
    funext x
    simp only [trial, weight, Pi.sub_apply, Complex.ofReal_sub, sub_mul]
  rw [eq]
  exact weighted_mass α hu (fun t => f (θ t) - f (c t))

private theorem err_cost {L k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix (Fin (L + 1) × ι) (Fin (L + 1) × ι) ℂ}
    (hle : (1 - A).PosSemidef) {S : Finset (Fin L)} (hs : S.card ≤ k)
    (α : Fin (L + 1) → ℂ) {φ χ : ι → ℂ} (hφ : IsStateOn φ) (hχ : IsStateOn χ)
    (b : Fin L → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ j, b j ^ 2 * window k (fun t => ‖α t‖ ^ 2) j ≤ B) :
    energyOn A (trial α φ Real.cos (angle b) - trial α φ Real.cos (center S b)) +
      energyOn A (trial α χ Real.sin (angle b) - trial α χ Real.sin (center S b)) ≤
      (k : ℝ) ^ 2 * B / 4 := by
  refine (add_le_add (energy_le hle _) (energy_le hle _)).trans ?_
  rw [residual_mass α hφ, residual_mass α hχ, ← sum_add_distrib]
  refine le_trans ?_ (cost (fun t => sq_nonneg ‖α t‖) hs b hB hb)
  refine sum_le_sum fun t _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (chord _ _) (sq_nonneg _)

private noncomputable def pin {L : ℕ} {ι : Type} (t : Fin (L + 1)) (B : Matrix ι ι ℂ) :
    Matrix (Fin (L + 1) × ι) (Fin (L + 1) × ι) ℂ :=
  Matrix.of fun x y => if x.1 = t ∧ y.1 = t then B x.2 y.2 else 0

private theorem pin_energy {L : ℕ} {ι : Type} [Fintype ι]
    (t : Fin (L + 1)) (B : Matrix ι ι ℂ) (v : Fin (L + 1) × ι → ℂ) :
    energyOn (pin t B) v = energyOn B (fun i => v (t, i)) := by
  have apply_pin (s : Fin (L + 1)) (i : ι) :
      (pin t B *ᵥ v) (s, i) = if s = t then (B *ᵥ fun j => v (t, j)) i else 0 := by
    by_cases he : s = t <;>
      simp [pin, he, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]
  unfold energyOn
  rw [dotProduct, Fintype.sum_prod_type, sum_eq_single_of_mem t (mem_univ _)]
  · simp [apply_pin, dotProduct]
  intro s _ hs
  simp [apply_pin, hs]

private theorem pin_trial {L : ℕ} {ι : Type} [Fintype ι]
    (t : Fin (L + 1)) (B : Matrix ι ι ℂ) (α : Fin (L + 1) → ℂ) (u : ι → ℂ)
    (f : ℝ → ℝ) (θ : Fin (L + 1) → ℝ) :
    energyOn (pin t B) (trial α u f θ) =
      ‖α t‖ ^ 2 * (f (θ t)) ^ 2 * energyOn B u := by
  rw [pin_energy]
  have eq : (fun i => trial α u f θ (t, i)) = (α t * (f (θ t) : ℂ)) • u := by
    funext i
    simp only [trial, weight, hist, Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm, mul_assoc]
  rw [eq, energy_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

-- A normalized pair of trials gives a variational bound even when one
-- vector vanishes. Only the two endpoint angles enter the pin energy.
private theorem endpoints {L : ℕ} {ι : Type} [Fintype ι]
    (Hc : Matrix (Fin (L + 1) × ι) (Fin (L + 1) × ι) ℂ)
    (I O : Matrix ι ι ℂ) (r s : ℝ) {α : Fin (L + 1) → ℂ} (hα : ∑ t, ‖α t‖ ^ 2 = 1)
    {φ χ : ι → ℂ} (hφ : IsStateOn φ) (hχ : IsStateOn χ) (b : Fin L → ℝ)
    (hb : ∑ j, b j = Real.pi / 2) :
    groundEnergyOn (Hc + (r : ℂ) • pin 0 I + (s : ℂ) • pin (Fin.last L) O) ≤
      (‖α 0‖ ^ 2 * (r * energyOn I φ) + ‖α (Fin.last L)‖ ^ 2 * (s * energyOn O χ)) +
      (energyOn Hc (trial α φ Real.cos (angle b)) +
        energyOn Hc (trial α χ Real.sin (angle b))) := by
  let H := Hc + (r : ℂ) • pin (0 : Fin (L + 1)) I + (s : ℂ) • pin (Fin.last L) O
  have first : angle b 0 = 0 := by simp [angle]
  have last : angle b (Fin.last L) = Real.pi / 2 := by
    simpa only [angle, Fin.val_last, ite_eq_left (Fin.isLt _)] using hb
  have h := add_le_add (ground H (trial α φ Real.cos (angle b)))
    (ground H (trial α χ Real.sin (angle b)))
  rw [← mul_add, pair_mass hα hφ hχ, mul_one] at h
  refine h.trans_eq ?_
  simp only [H, energy_add, energy_scale, pin_trial, first, last, Real.cos_zero, Real.sin_zero,
    Real.cos_pi_div_two, Real.sin_pi_div_two, one_pow, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_mul, mul_one, add_zero]
  ac_rfl

private theorem trial_bound {L k m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Fin m → Matrix (Fin (L + 1) × ι) (Fin (L + 1) × ι) ℂ}
    {S : Fin m → Finset (Fin L)} {q : Fin m → ℝ}
    (ha : ∀ a, (A a).PosSemidef) (hle : ∀ a, (1 - A a).PosSemidef)
    (hs : ∀ a, (S a).card ≤ k)
    (hz : ∀ a (x y : Fin (L + 1) × ι), (∃ j : Fin L, min x.1.val y.1.val ≤ j.val ∧
      j.val < max x.1.val y.1.val ∧ j ∉ S a) → A a x y = 0)
    (hq : ∀ a, 0 ≤ q a) (α : Fin (L + 1) → ℂ)
    {φ χ : ι → ℂ} (hφ : IsStateOn φ) (hχ : IsStateOn χ)
    (b : Fin L → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ j, b j ^ 2 * window k (fun t => ‖α t‖ ^ 2) j ≤ B) :
    let Hc := ∑ a, (q a : ℂ) • A a
    energyOn Hc (trial α φ Real.cos (angle b)) + energyOn Hc (trial α χ Real.sin (angle b)) ≤
      (Real.sqrt ((∑ i, q i) * ((k : ℝ) ^ 2 * B / 4)) +
        Real.sqrt (energyOn Hc (hist α φ) + energyOn Hc (hist α χ))) ^ 2 :=
  triangle hq ha _ _ (hist α φ) (hist α χ)
    (fun i => trial α φ Real.cos (center (S i) b))
    (fun i => trial α χ Real.sin (center (S i) b))
    (fun i => base_cost (ha i) (hz i) α φ χ b)
    (fun i => err_cost (hle i) (hs i) α hφ hχ b hB hb)

private theorem sqrt_mono {a b c d : ℝ} (h : a ≤ b) (h' : c ≤ d) :
    (Real.sqrt a + Real.sqrt c) ^ 2 ≤ (Real.sqrt b + Real.sqrt d) ^ 2 :=
  pow_le_pow_left₀ (by positivity) (add_le_add (Real.sqrt_le_sqrt h)
    (Real.sqrt_le_sqrt h')) 2

end S143Aux

open S143Aux

theorem S143 : QPCP.Statement.S143 := by
  intro L k m ι _ _ α A S q Bin Bout rin rout δ φ χ hk hkl hα hA hle hS hz
    _ _ _ _ hq _ _ _ J Hc hδ hφ hχ H w C eend d win
  let p (t : Fin (L + 1)) := ‖α t‖ ^ 2
  have hp (t) : 0 ≤ p t := sq_nonneg _
  have hw : 0 ≤ w := sum_nonneg fun i _ => hq i
  have hd : 0 ≤ d := by
    unfold d Hc
    rw [weighted]
    exact sum_nonneg fun i _ => mul_nonneg (hq i)
      (add_nonneg (energy_pos (hA i) _) (energy_pos (hA i) _))
  have hd' : d ≤ 2 * δ := by
    have h := add_le_add (hδ φ) (hδ χ)
    rw [show star φ ⬝ᵥ φ = 1 from hφ, show star χ ⬝ᵥ χ = 1 from hχ,
      Complex.one_re, mul_one, ← two_mul] at h
    exact h
  have window_eq (j : Fin L) : win (j.val + 1) = window k p j := by
    simp only [win, window, p, Nat.add_right_comm j.val 1 k, Nat.add_sub_cancel]
  have estimate (b : Fin L → ℝ) {B : ℝ} (hB : 0 ≤ B) (sum : ∑ j, b j = Real.pi / 2)
      (hb : ∀ j, b j ^ 2 * window k p j ≤ B) :
      groundEnergyOn H ≤ eend + (Real.sqrt (w * ((k : ℝ) ^ 2 * B / 4)) + Real.sqrt d) ^ 2 :=
    (endpoints Hc Bin Bout rin rout hα hφ hχ b sum).trans
      (add_le_add_right (trial_bound hA hle hS hz hq α hφ hχ b hB hb) _)
  -- A single jump at an empty window costs zero, even with imperfect kernels.
  have cut (h : ∃ j, 1 ≤ j ∧ j ≤ L ∧ win j = 0) : groundEnergyOn H ≤ eend + d := by
    obtain ⟨i, hi, hi', zero⟩ := h
    let j : Fin L := ⟨i - 1, lt_of_lt_of_le (Nat.sub_lt hi zero_lt_one) hi'⟩
    have empty : window k p j = 0 := by
      rw [← window_eq, show j.val + 1 = i from Nat.sub_add_cancel hi, zero]
    let b (l : Fin L) := if l = j then Real.pi / 2 else 0
    have hb (l) : b l ^ 2 * window k p l ≤ 0 := by
      by_cases e : l = j <;> simp [b, e, empty]
    have h := estimate b le_rfl (by simp [b]) hb
    simpa only [mul_zero, zero_div, Real.sqrt_zero, zero_add, Real.sq_sqrt hd] using h
  have sharp : groundEnergyOn H ≤ eend + (Real.sqrt (w * C) + Real.sqrt d) ^ 2 := by
    by_cases h : ∃ j, 1 ≤ j ∧ j ≤ L ∧ win j = 0
    · refine (cut h).trans (add_le_add_right ?_ _)
      have h' := sqrt_mono (show 0 ≤ w * C by unfold C; positivity) (le_refl d)
      simpa only [Real.sqrt_zero, zero_add, Real.sq_sqrt hd] using h'
    have pos (j : Fin L) : 0 < window k p j := by
      have hn : window k p j ≠ 0 := fun e => h ⟨j.val + 1, Nat.succ_pos _, j.isLt,
        (window_eq j).trans e⟩
      exact lt_of_le_of_ne (sum_nonneg fun t _ => ite_nonneg (hp t) le_rfl) hn.symm
    obtain ⟨b, B, hB, sum, hb, le⟩ := profile hp hα hk hkl pos
    exact (estimate b hB sum hb).trans (add_le_add_right
      (sqrt_mono (mul_le_mul_of_nonneg_left le hw) le_rfl) _)
  exact ⟨sharp.trans (add_le_add_right (sqrt_mono le_rfl hd') _), sharp, cut⟩

end QPCP.Proof
