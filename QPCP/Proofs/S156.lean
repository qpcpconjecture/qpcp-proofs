import QPCP.Statements

namespace QPCP.Proof

open Finset Matrix
open scoped ComplexOrder

-- Consolidated report, section 46. Prove the star bound by weighted
-- diagonal dominance in the bit-string basis.
namespace S156Aux

private noncomputable def swapOp {n : ℕ} (u w : Fin n) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun x y => if y = x ∘ Equiv.swap u w then 1 else 0

private noncomputable def K {n : ℕ} (u : Fin n) (N : Finset (Fin n)) :=
  1 + ∑ w ∈ N, swapOp u w

private theorem hermitian {n : ℕ} (u : Fin n) (N : Finset (Fin n)) :
    (K u N).IsHermitian := by
  have h (w) : (swapOp u w)ᴴ = swapOp u w := by
    have inv (x : Fin n → Fin 2) : (x ∘ Equiv.swap u w) ∘ Equiv.swap u w = x := by
      funext i
      simp
    ext x y
    have e : x = y ∘ Equiv.swap u w ↔ y = x ∘ Equiv.swap u w := by
      constructor <;> rintro rfl <;> exact (inv _).symm
    simp [swapOp, conjTranspose_apply, e]
  simp [K, IsHermitian, conjTranspose_sum, h]

private def stay {n : ℕ} (u : Fin n) (N : Finset (Fin n)) (x : Fin n → Fin 2) :=
  N.filter fun i => x u = x i

private def move {n : ℕ} (u : Fin n) (N : Finset (Fin n)) (x : Fin n → Fin 2) :=
  N.filter fun i => x u ≠ x i

private noncomputable def weight {n : ℕ} (u : Fin n) (N : Finset (Fin n))
    (x : Fin n → Fin 2) : ℝ := (stay u N x).card + 1

-- A moving swap flips the center bit. Exactly the previously opposite
-- neighbors other than the chosen one now agree with the center.
private theorem flipped {n : ℕ} {u w : Fin n} {N : Finset (Fin n)} (hu : u ∉ N)
    {x : Fin n → Fin 2} (hw : w ∈ move u N x) :
    weight u N (x ∘ Equiv.swap u w) = (move u N x).card := by
  obtain ⟨hn, hd⟩ := mem_filter.mp hw
  have e : move u N x = insert w (stay u N (x ∘ Equiv.swap u w)) := by
    ext i
    by_cases hi : i = w
    · subst i
      simp [hw]
    by_cases hm : i ∈ N
    · have hne : i ≠ u := by rintro rfl; exact hu hm
      have bit : x u ≠ x i ↔ x w = x i := by
        simp only [Ne, Fin.ext_iff] at hd ⊢
        omega
      simp [move, stay, hi, hm, Equiv.swap_apply_of_ne_of_ne hne hi, bit]
    · simp [move, stay, hi, hm]
  have hnot : w ∉ stay u N (x ∘ Equiv.swap u w) := by simp [stay, hd.symm]
  rw [weight, e, card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]

private theorem action {n : ℕ} (u : Fin n) (N : Finset (Fin n))
    (ψ : (Fin n → Fin 2) → ℂ) (x : Fin n → Fin 2) :
    (K u N *ᵥ ψ) x = (weight u N x : ℂ) * ψ x +
      ∑ w ∈ move u N x, ψ (x ∘ Equiv.swap u w) := by
  have act (w) : (swapOp u w *ᵥ ψ) x = ψ (x ∘ Equiv.swap u w) := by
    simp [swapOp, mulVec, dotProduct]
  have same : ∑ w ∈ stay u N x, ψ (x ∘ Equiv.swap u w) = ((stay u N x).card : ℂ) * ψ x := by
    rw [sum_eq_card_nsmul (b := ψ x), nsmul_eq_mul]
    exact fun w hw => congrArg ψ (funext (Equiv.apply_swap_eq_self (mem_filter.mp hw).2))
  simp only [K, add_mulVec, one_mulVec, sum_mulVec, Pi.add_apply, Finset.sum_apply, act]
  rw [← sum_filter_add_sum_filter_not N (fun i => x u = x i), ← add_assoc]
  change ψ x + (∑ w ∈ stay u N x, ψ (x ∘ Equiv.swap u w)) + _ = _
  rw [same, weight, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast,
    add_mul, one_mul, add_comm (ψ x)]
  rfl

private theorem at_maximum {n : ℕ} {u : Fin n} {N : Finset (Fin n)} (hu : u ∉ N)
    (ψ : (Fin n → Fin 2) → ℂ) (x : Fin n → Fin 2)
    (hm : ∀ y, weight u N y * ‖ψ y‖ ≤ weight u N x * ‖ψ x‖) :
    ‖∑ w ∈ move u N x, ψ (x ∘ Equiv.swap u w)‖ ≤ weight u N x * ‖ψ x‖ := by
  refine (norm_sum_le _ _).trans ?_
  by_cases h : (move u N x).card = 0
  · rw [card_eq_zero.mp h, sum_empty]
    unfold weight
    positivity
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < (move u N x).card)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _ ∈ move u N x, weight u N x * ‖ψ x‖ := by
      refine sum_le_sum fun w hw => ?_
      rw [← flipped hu hw]
      exact hm _
    _ = _ := by rw [sum_const, nsmul_eq_mul]

-- At an entry maximizing weight times modulus, the off-diagonal
-- contribution has norm at most that of the diagonal contribution.
private theorem psd {n : ℕ} {u : Fin n} {N : Finset (Fin n)}
    (hu : u ∉ N) : (K u N).PosSemidef := by
  let h := hermitian u N
  apply h.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  let ψ := (h.eigenvectorBasis i).ofLp
  have hn : ψ ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.mpr (h.eigenvectorBasis.orthonormal.ne_zero i)
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hn
  obtain ⟨x, _, hm⟩ := exists_max_image univ (fun x => weight u N x * ‖ψ x‖) univ_nonempty
  have hpos : 0 < weight u N x * ‖ψ x‖ :=
    lt_of_lt_of_le (mul_pos (by unfold weight; positivity) (norm_pos_iff.mpr hy)) (hm y (mem_univ _))
  have hx : 0 < ‖ψ x‖ := pos_of_mul_pos_right hpos (by unfold weight; positivity)
  have he : K u N *ᵥ ψ = (h.eigenvalues i : ℂ) • ψ :=
    (h.mulVec_eigenvectorBasis i).trans (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _)
  have e : ((h.eigenvalues i - weight u N x : ℝ) : ℂ) * ψ x =
      ∑ w ∈ move u N x, ψ (x ∘ Equiv.swap u w) := by
    rw [Complex.ofReal_sub, sub_mul, sub_eq_iff_eq_add', ← action]
    exact (congrFun he x).symm
  have hbound := at_maximum hu ψ x (fun y => hm y (mem_univ _))
  rw [← e, norm_mul, Complex.norm_real, Real.norm_eq_abs] at hbound
  change 0 ≤ h.eigenvalues i
  linarith only [(abs_le.mp (le_of_mul_le_mul_right hbound hx)).1]

private theorem star_bound {n : ℕ} {u : Fin n} {N : Finset (Fin n)}
    (hu : u ∉ N) (ψ : (Fin n → Fin 2) → ℂ) :
    -(star ψ ⬝ᵥ ψ).re ≤ energyOn (∑ w ∈ N, swapOp u w) ψ := by
  have h := (psd hu).re_dotProduct_nonneg ψ
  rw [K, add_mulVec, one_mulVec, dotProduct_add] at h
  exact neg_le_iff_add_nonneg'.mpr h

end S156Aux

open S156Aux

theorem S156 : QPCP.Statement.S156 := by
  constructor
  · exact fun _ _ _ hu ψ => star_bound hu ψ
  · intro n D G _ _ hD T ψ
    let A := fun u => ∑ w, if G.Adj u w then swapOp u w else 0
    have row (u) : -(star ψ ⬝ᵥ ψ).re ≤ energyOn (A u) ψ := by
      unfold A
      rw [← sum_filter]
      exact star_bound (by simp) ψ
    have ht : energyOn T ψ =
        1 / ((n : ℝ) * D) * ∑ u, energyOn (A u) ψ := by
      change energyOn (((1 / ((n : ℝ) * D) : ℝ) : ℂ) • ∑ u, A u) ψ = _
      simp only [energyOn, smul_mulVec, sum_mulVec, dotProduct_smul, dotProduct_sum,
        smul_eq_mul, Complex.re_ofReal_mul, Complex.re_sum]
    rw [ht]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum (fun u _ => row u)) (by positivity))
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- Regularity is vacuous when the vertex type is empty.
    by_cases hn : n = 0
    · have h0 : 0 ≤ (star ψ ⬝ᵥ ψ).re := (Complex.le_def.mp (dotProduct_star_self_nonneg _)).1
      simp only [show (n : ℝ) = 0 by exact_mod_cast hn, zero_mul, mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) h0
    · have hd : 0 < (D : ℝ) := by exact_mod_cast hD
      exact le_of_eq (by field_simp)

end QPCP.Proof
