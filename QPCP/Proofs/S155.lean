import QPCP.Statements

namespace QPCP.Proof

open Matrix Finset Equiv

-- Consolidated report, spin chains 33. Bound a subadditive displacement
-- by successively fixing the largest position still allowed to move.
namespace S155Aux

private theorem swap_bound {r : ℕ} {D : Perm (Fin r) → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (h₀ : D 1 = 0) (hm : ∀ σ τ, D (σ * τ) ≤ D σ + D τ)
    (he : ∀ i j : Fin r, i.val + 1 = j.val → D (swap i j) ≤ b)
    (i j : Fin r) (hij : i ≤ j) :
    D (swap i j) ≤ 2 * ((j.val : ℝ) - i.val) * b := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rcases hij.eq_or_lt with e | h
    · subst j
      rw [swap_eq_one_iff.mpr rfl, h₀]
      simp
    by_cases ha : i.val + 1 = j.val
    · have e : (j.val : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast ha.symm
      rw [e, add_sub_cancel_left]
      linarith only [hb, he i j ha]
    let k : Fin r := ⟨j.val - 1, by omega⟩
    have h₁ : i < k := by change i.val < j.val - 1; omega
    have h₂ : k < j := by change j.val - 1 < j.val; omega
    have h₃ : k.val + 1 = j.val := by unfold k; simp; omega
    have e : (j.val : ℝ) = (k.val : ℝ) + 1 := by exact_mod_cast h₃.symm
    rw [Equiv.swap_comm, ← swap_mul_swap_mul_swap h₁.ne h.ne]
    refine (hm _ _).trans ((add_le_add (hm _ _) le_rfl).trans ?_)
    rw [e]
    linarith only [he k j h₃, ih k h₂ h₁.le]

private theorem perm_bound {r : ℕ} {D : Perm (Fin r) → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (h₀ : D 1 = 0) (hm : ∀ σ τ, D (σ * τ) ≤ D σ + D τ)
    (he : ∀ i j : Fin r, i.val + 1 = j.val → D (swap i j) ≤ b)
    (σ : Perm (Fin r)) : D σ ≤ (r : ℝ) ^ 2 * b := by
  suffices ∀ m : ℕ, m ≤ r → ∀ τ : Perm (Fin r), (∀ i : Fin r, m ≤ i.val → τ i = i) →
      D τ ≤ (m : ℝ) ^ 2 * b from this r le_rfl σ (fun i h => (not_le_of_gt i.isLt h).elim)
  intro m
  induction m with
  | zero =>
    intro _ τ h
    have e : τ = 1 := Equiv.ext fun i => h i (Nat.zero_le _)
    simp [e, h₀]
  | succ m ih =>
    intro hr τ h
    let j : Fin r := ⟨m, hr⟩
    have hi : τ j ≤ j := by
      by_contra! h'
      have heq := τ.injective (h (τ j) (show m < (τ j).val from h'))
      exact h'.ne heq.symm
    let ρ := swap (τ j) j * τ
    have hρ : ∀ i : Fin r, m ≤ i.val → ρ i = i := by
      intro i hmi
      rcases hmi.eq_or_lt with e | hlt
      · have e' : i = j := Fin.ext e.symm
        subst i
        exact swap_apply_left _ _
      have hj : j < i := hlt
      unfold ρ
      rw [Perm.mul_apply, h i hlt,
        swap_apply_of_ne_of_ne (hi.trans_lt hj).ne' hj.ne']
    have heq : swap (τ j) j * ρ = τ := swap_mul_self_mul _ _ _
    have ht := hm (swap (τ j) j) ρ
    rw [heq] at ht
    refine ht.trans ((add_le_add (swap_bound hb h₀ hm he _ _ hi) (ih (by omega) ρ hρ)).trans ?_)
    rw [show j.val = m from rfl, Nat.cast_succ]
    linarith only [hb, mul_nonneg (Nat.cast_nonneg (α := ℝ) (τ j).val) hb]

private noncomputable def act {r : ℕ} (σ : Perm (Fin r)) (v : Config r → ℂ) :=
  fun x : Config r => v (x ∘ σ)

private noncomputable def len {I : Type} [Fintype I] (v : I → ℂ) :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℂ I)‖

private theorem len_sq {I : Type} [Fintype I] (v : I → ℂ) :
    len v ^ 2 = (star v ⬝ᵥ v).re := by
  rw [len, @norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rfl

private theorem len_act {r : ℕ} (σ : Perm (Fin r)) (v : Config r → ℂ) :
    len (act σ v) = len v := by
  have e : len (act σ v) ^ 2 = len v ^ 2 := by
    rw [len_sq, len_sq, dotProduct, dotProduct]
    congr 1
    exact Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin 2))) _ _
      fun _ => rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

private noncomputable def disp {r : ℕ} (v : Config r → ℂ) (σ : Perm (Fin r)) :=
  len (act σ v - v)

private theorem disp_one {r : ℕ} (v : Config r → ℂ) : disp v 1 = 0 := by
  rw [disp, show act 1 v = v by rfl, sub_self]
  simp [len]

private theorem disp_mul {r : ℕ} (v : Config r → ℂ) (σ τ : Perm (Fin r)) :
    disp v (σ * τ) ≤ disp v σ + disp v τ := by
  have he : act (σ * τ) v - v = act σ (act τ v - v) + (act σ v - v) := by
    change act (σ * τ) v - v = (act (σ * τ) v - act σ v) + (act σ v - v)
    abel
  rw [disp, he, add_comm (disp v σ), disp, disp, ← len_act σ (act τ v - v)]
  unfold len
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

private noncomputable def exchange {r : ℕ} (i j : Fin r) : Op r :=
  Matrix.of fun x y => if y = x ∘ Equiv.swap i j then 1 else 0

private theorem exchange_apply {r : ℕ} (i j : Fin r) (v : Config r → ℂ) :
    exchange i j *ᵥ v = act (swap i j) v := by
  ext x
  simp [exchange, mulVec, dotProduct, ite_mul, act]

private noncomputable def edge {r : ℕ} (i j : Fin r) : Op r :=
  if i.val + 1 = j.val then (1 / 2 : ℂ) • (1 - exchange i j) else 0

private theorem dist_sq {r : ℕ} (v : Config r → ℂ) (σ : Perm (Fin r)) :
    disp v σ ^ 2 = 2 * ((star v ⬝ᵥ v).re - (star v ⬝ᵥ act σ v).re) := by
  have he : (star (act σ v) ⬝ᵥ v).re = (star v ⬝ᵥ act σ v).re := by
    rw [show star (act σ v) ⬝ᵥ v = star (star v ⬝ᵥ act σ v) by rw [star_dotProduct],
      Complex.star_def, Complex.conj_re]
  rw [disp, len_sq, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    Complex.sub_re, Complex.sub_re, Complex.sub_re, he, ← len_sq, len_act, len_sq]
  ring

private theorem edge_eq {r : ℕ} (v : Config r → ℂ) (i j : Fin r)
    (h : i.val + 1 = j.val) : 4 * energyOn (edge i j) v = disp v (swap i j) ^ 2 := by
  rw [edge, ite_eq_left h, energyOn, smul_mulVec, sub_mulVec, one_mulVec, exchange_apply,
    dotProduct_smul, smul_eq_mul, dotProduct_sub, dist_sq,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.sub_re]
  ring

private theorem edge_nn {r : ℕ} (v : Config r → ℂ) (i j : Fin r) :
    0 ≤ energyOn (edge i j) v := by
  by_cases h : i.val + 1 = j.val
  · linarith only [edge_eq v i j h, sq_nonneg (disp v (swap i j))]
  simp [edge, h, energyOn]

private noncomputable def pathOp (r : ℕ) : Op r := ∑ i, ∑ j, edge i j

private theorem energy_sum {r : ℕ} (v : Config r → ℂ) :
    energyOn (pathOp r) v = ∑ i, ∑ j, energyOn (edge i j) v := by
  simp only [energyOn, pathOp, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]

private theorem control {r : ℕ} (v : Config r → ℂ) (σ : Perm (Fin r)) :
    disp v σ ^ 2 ≤ 4 * (r : ℝ) ^ 4 * energyOn (pathOp r) v := by
  have hp (i : Fin r) : 0 ≤ ∑ j, energyOn (edge i j) v :=
    sum_nonneg fun j _ => edge_nn v i j
  have hH : 0 ≤ energyOn (pathOp r) v := by
    rw [energy_sum]
    exact sum_nonneg fun i _ => hp i
  let b := Real.sqrt (4 * energyOn (pathOp r) v)
  have h (i j : Fin r) (hij : i.val + 1 = j.val) : disp v (swap i j) ≤ b := by
    have h₁ : energyOn (edge i j) v ≤ ∑ l, energyOn (edge i l) v :=
      single_le_sum (fun l _ => edge_nn v i l) (mem_univ j)
    have h₂ : ∑ l, energyOn (edge i l) v ≤ energyOn (pathOp r) v := by
      rw [energy_sum]
      exact single_le_sum (fun l _ => hp l) (mem_univ i)
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [← edge_eq v i j hij, Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_left (h₁.trans h₂) (by norm_num)
  have he := perm_bound (Real.sqrt_nonneg _) (disp_one v) (disp_mul v) h σ
  refine (pow_le_pow_left₀ (show 0 ≤ disp v σ from norm_nonneg _) he 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

end S155Aux

open S155Aux

theorem S155 : QPCP.Statement.S155 := by
  intro r hr H
  change (∀ v, pathOp r *ᵥ v = 0 ↔ ∀ σ, act σ v = v) ∧
    ∀ v, (∑ σ, act σ v) = 0 →
      1 / (4 * (r : ℝ) ^ 4) * (star v ⬝ᵥ v).re ≤ energyOn (pathOp r) v
  constructor
  · intro v
    constructor
    · intro h σ
      have e := control v σ
      rw [energyOn, h, dotProduct_zero, Complex.zero_re, mul_zero] at e
      have hz := sq_eq_zero_iff.mp (le_antisymm e (sq_nonneg _))
      simpa only [disp, len, norm_eq_zero, WithLp.toLp_eq_zero, sub_eq_zero] using hz
    · intro h
      rw [pathOp, Matrix.sum_mulVec]
      refine sum_eq_zero fun i _ => ?_
      rw [Matrix.sum_mulVec]
      refine sum_eq_zero fun j _ => ?_
      by_cases hij : i.val + 1 = j.val <;>
        simp [edge, hij, smul_mulVec, sub_mulVec, exchange_apply, h]
  intro v h
  -- Vanishing symmetrization gives at least one nonpositive overlap.
  have ex : ∃ σ, (star v ⬝ᵥ act σ v).re ≤ 0 := by
    by_contra! hp
    have hs := sum_pos (s := univ) (fun σ _ => hp σ) univ_nonempty
    rw [← Complex.re_sum, ← dotProduct_sum, h, dotProduct_zero, Complex.zero_re] at hs
    exact lt_irrefl _ hs
  obtain ⟨σ, hσ⟩ := ex
  have he := control v σ
  rw [dist_sq] at he
  have hn : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  linarith only [he, hσ, show 0 ≤ (star v ⬝ᵥ v).re by rw [← len_sq]; exact sq_nonneg _]

end QPCP.Proof
