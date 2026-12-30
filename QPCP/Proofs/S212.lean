import QPCP.Statements

namespace QPCP.Proof

open Finset

-- Volume IX, Lemma C.1. Finite AM–GM gives the same averaging step
-- for the nonnegative transforms and for the squared transforms.
namespace S212Aux

private theorem product_bound {J S : Type} [Fintype J] [Fintype S] [Nonempty S]
    (g : J → S → ℝ) (m : J → ℝ) {t : ℝ} (ht : 0 ≤ t) (hg : ∀ j s, 0 ≤ g j s)
    (lb : ∀ s, t ≤ ∏ j, g j s) (ub : ∀ j, ∑ s, g j s ≤ Fintype.card S * m j) :
    t ≤ ∏ j, m j := by
  let w := fun _ : S => (Fintype.card S : ℝ)⁻¹
  have hn : (0 : ℝ) < Fintype.card S := by positivity
  have hw : ∑ s, w s = 1 := by simp [w, hn.ne']
  have hw0 : ∀ s ∈ univ, 0 ≤ w s := fun _ _ => (inv_pos.mpr hn).le
  calc
    t = ∏ s, t ^ w s := by rw [← Real.rpow_sum_of_nonneg ht hw0, hw, Real.rpow_one]
    _ ≤ ∏ s, (∏ j, g j s) ^ w s :=
      prod_le_prod₀ (fun _ _ => Real.rpow_nonneg ht _) fun s hs =>
        Real.rpow_le_rpow ht (lb s) (hw0 s hs)
    _ = ∏ j, ∏ s, g j s ^ w s := by
      conv_rhs => rw [prod_comm]
      exact prod_congr rfl fun s _ => (Real.finsetProd_rpow _ _ (fun j _ => hg j s) _).symm
    _ ≤ _ := by
      refine prod_le_prod₀ (fun j _ => prod_nonneg fun s _ => Real.rpow_nonneg (hg j s) _)
        fun j _ => ?_
      refine (Real.geom_mean_le_arith_mean_weighted univ w (g j) hw0 hw
        (fun s _ => hg j s)).trans ?_
      unfold w
      rw [← Finset.mul_sum, inv_mul_le_iff₀ hn]
      exact ub j

private noncomputable def ch {k : ℕ} (s : Fin k → ZMod 2) :
    AddChar (Fin k → ZMod 2) ℝ where
  toFun x := (-1 : ℝ) ^ (s ⬝ᵥ x).val
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    rw [dotProduct_add, ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

private theorem symmetry {k : ℕ} (s x : Fin k → ZMod 2) : ch s x = ch x s := by
  change (-1 : ℝ) ^ (s ⬝ᵥ x).val = (-1 : ℝ) ^ (x ⬝ᵥ s).val
  rw [dotProduct_comm]

private theorem abs_ch {k : ℕ} (s x : Fin k → ZMod 2) : |ch s x| = 1 := by
  change |(-1 : ℝ) ^ (s ⬝ᵥ x).val| = 1
  simp

private theorem orthogonal {k : ℕ} (x : Fin k → ZMod 2) :
    ∑ s, ch s x = if x = 0 then (Fintype.card (Fin k → ZMod 2) : ℝ) else 0 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [ite_eq_right hx]
  simp_rw [fun s => symmetry s x]
  apply AddChar.sum_eq_zero_iff_ne_zero.mpr
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hval : (x i).val = 1 := by
    have hn := (ZMod.val_ne_zero (x i)).mpr (show x i ≠ 0 from hi)
    have hl := (x i).val_lt
    omega
  intro h
  have e : ch x (Pi.single i 1) = 1 := by rw [h]; rfl
  change (-1 : ℝ) ^ (x ⬝ᵥ Pi.single i 1).val = 1 at e
  norm_num [hval] at e

private noncomputable def coeff {k : ℕ} (p : (Fin k → ZMod 2) → ℝ)
    (s : Fin k → ZMod 2) := ∑ x, p x * ch s x

private theorem inversion {k : ℕ} (p : (Fin k → ZMod 2) → ℝ) (a : Fin k → ZMod 2) :
    ∑ s, coeff p s * ch s a = Fintype.card (Fin k → ZMod 2) * p a := by
  have add (x : Fin k → ZMod 2) : x + a = 0 ↔ x = a := by
    rw [← ZModModule.sub_eq_add, sub_eq_zero]
  simp only [coeff, Finset.sum_mul, mul_assoc, ← AddChar.map_add_eq_mul]
  rw [sum_comm]
  simp_rw [← Finset.mul_sum, orthogonal, add]
  simp [mul_ite, mul_comm]

-- Invert one factor in the square to obtain the collision probability.
private theorem second_moment {k : ℕ} (p : (Fin k → ZMod 2) → ℝ) :
    ∑ s, coeff p s ^ 2 = Fintype.card (Fin k → ZMod 2) * ∑ x, p x ^ 2 := by
  calc
    _ = ∑ s, ∑ x, p x * (coeff p s * ch s x) := by
      refine sum_congr rfl fun s _ => ?_
      rw [sq]
      conv_lhs => rhs; unfold coeff
      rw [Finset.mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = _ := by
      rw [sum_comm]
      simp_rw [← Finset.mul_sum, inversion]
      rw [Finset.mul_sum]
      exact sum_congr rfl fun x _ => by rw [sq, mul_left_comm]

private theorem ch_sum {k J : ℕ} (s : Fin k → ZMod 2) (y : Fin J → Fin k → ZMod 2)
    (t : Finset (Fin J)) : ch s (∑ j ∈ t, y j) = ∏ j ∈ t, ch s (y j) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]

private noncomputable def law {k J : ℕ} (μ : Fin J → (Fin k → ZMod 2) → ℝ)
    (y : Fin J → Fin k → ZMod 2) := ∏ j, μ j (y j)

private theorem total {k J : ℕ} {μ : Fin J → (Fin k → ZMod 2) → ℝ}
    (hm : ∀ j, ∑ x, μ j x = 1) : ∑ y, law μ y = 1 := by
  unfold law
  rw [← Fintype.prod_sum μ]
  simp [hm]

-- Multiply by the sign of the target. The integrand is then +1
-- on the event and at least -1 elsewhere.
private theorem signed {k J : ℕ} {μ : Fin J → (Fin k → ZMod 2) → ℝ}
    (hp : ∀ j y, 0 ≤ μ j y) (hm : ∀ j, ∑ y, μ j y = 1)
    (s a : Fin k → ZMod 2) :
    2 * (∑ y ∈ univ.filter (fun y : Fin J → Fin k → ZMod 2 => ∑ j, y j = a), law μ y) - 1 ≤
      (∏ j, coeff (μ j) s) * ch s a := by
  have e : ∏ j, coeff (μ j) s =
      ∑ y : Fin J → Fin k → ZMod 2, law μ y * ch s (∑ j, y j) := by
    unfold coeff
    rw [Fintype.prod_sum (fun j x => μ j x * ch s x)]
    simp only [prod_mul_distrib, law, ch_sum]
  rw [e, Finset.sum_mul, sum_filter, Finset.mul_sum, ← total hm, ← sum_sub_distrib]
  refine sum_le_sum fun y _ => ?_
  have h : 0 ≤ law μ y := prod_nonneg fun j _ => hp j _
  by_cases hy : ∑ j, y j = a
  · rw [ite_eq_left hy, hy, mul_assoc, ← AddChar.map_add_eq_mul,
      ZModModule.add_self, AddChar.map_zero_eq_one, mul_one, two_mul, add_sub_cancel_right]
  · rw [ite_eq_right hy, mul_zero, zero_sub]
    simpa only [abs_mul, abs_ch, abs_of_nonneg h, mul_one] using
      neg_abs_le (law μ y * ch s (∑ j, y j) * ch s a)

-- Squaring the signed estimate avoids introducing a second independent copy.
private theorem signed_sq {u ε : ℝ} (h : 1 - 2 * ε ≤ u) : 1 - 4 * ε ≤ u ^ 2 := by
  linear_combination 2 * h + sq_nonneg (u - 1)

private theorem collision_le {k : ℕ} {p : (Fin k → ZMod 2) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hm : ∑ x, p x = 1) {a} (ha : ∀ x, p x ≤ p a) :
    ∑ s, coeff p s ^ 2 ≤ Fintype.card (Fin k → ZMod 2) * p a := by
  rw [second_moment]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ x, p x * p a := sum_le_sum fun x _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (ha x) (hp x)
    _ = p a := by rw [← Finset.sum_mul, hm, one_mul]

end S212Aux

open S212Aux

theorem S212 : QPCP.Statement.S212 := by
  intro k J μ hp hm prSum f
  have lower (s a) (ε : ℝ) (ha : 1 - ε ≤ prSum a) :
      1 - 2 * ε ≤ (∏ j, coeff (μ j) s) * ch s a := by
    have h : 2 * prSum a - 1 ≤ (∏ j, coeff (μ j) s) * ch s a := signed hp hm s a
    linear_combination 2 * ha + h
  constructor
  · intro a ε _ hε ha
    choose α _ hα using fun j => exists_max_image univ (μ j) univ_nonempty
    have modes (j y) := hα j y (mem_univ _)
    have high : 1 - 4 * ε ≤ law μ α := by
      refine product_bound (fun j s => coeff (μ j) s ^ 2) (fun j => μ j (α j))
        (by linarith only [hε])
        (fun _ _ => sq_nonneg _) ?_ fun j => collision_le (hp j) (hm j) (modes j)
      intro s
      have h := signed_sq (lower s a ε ha)
      rw [mul_pow, ← sq_abs (ch s a), abs_ch, one_pow, mul_one, ← prod_pow] at h
      exact h
    refine ⟨α, modes, ?_, high⟩
    -- A modal tuple outside the target fiber would cost more than ε.
    by_contra h
    let S := univ.filter fun y : Fin J → Fin k → ZMod 2 => ∑ j, y j = a
    have hu : law μ α ≤ ∑ y ∈ Sᶜ, law μ y :=
      single_le_sum (fun y _ => prod_nonneg fun j _ => hp j (y j)) (by simp [S, h])
    have ht : prSum a + ∑ y ∈ Sᶜ, law μ y = 1 := (sum_add_sum_compl S (law μ)).trans (total hm)
    linarith only [ha, ht, hu, high, hε]
  · intro η hf _ hη ha
    refine product_bound (fun j => coeff (μ j)) (fun j => μ j 0)
      (by linarith only [hη]) hf ?_ ?_
    · intro s
      simpa only [AddChar.map_zero_eq_one, mul_one] using lower s 0 η ha
    · intro j
      exact le_of_eq (by simpa only [AddChar.map_zero_eq_one, mul_one] using inversion (μ j) 0)

end QPCP.Proof
