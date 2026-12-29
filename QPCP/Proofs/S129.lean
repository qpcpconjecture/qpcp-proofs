import QPCP.Statements

namespace QPCP.Proof

open Matrix Finset Module

-- Discussion #374, comment 20650378: the reduced matrix splits into
-- equal fibers of the transpose of the crossing matrix.
namespace S129Aux

private noncomputable def phase (a : ZMod 2) := (-1 : ℂ) ^ a.val

private theorem two_pow_ne (k : ℕ) : (2 : ℂ) ^ k ≠ 0 :=
  pow_ne_zero _ (by norm_num)

private theorem phase_add (a b : ZMod 2) : phase (a + b) = phase a * phase b := by
  unfold phase
  rw [ZMod.val_add, ← pow_add]
  have even (k : ℕ) : (-1 : ℂ) ^ (k % 2) = (-1 : ℂ) ^ k := by
    calc
      _ = (-1 : ℂ) ^ (k % 2 + 2 * (k / 2)) := by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  exact even _

private theorem phase_sub (a b : ZMod 2) : phase (a - b) = phase a * phase b := by
  rw [sub_eq_add_neg, ZMod.neg_eq_self_mod_two, phase_add]

-- Translation by a single bit negates any nontrivial character.
private theorem character_sum {n : ℕ} (y : Fin n → ZMod 2) :
    ∑ z : Fin n → ZMod 2, phase (y ⬝ᵥ z) = if y = 0 then (2 : ℂ) ^ n else 0 := by
  by_cases h : y = 0
  · simp [h, phase, ZMod.card]
  rw [ite_eq_right h]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have hv : (y i).val = 1 := by
    have hn : (y i).val ≠ 0 := by simpa using hi
    exact Nat.le_antisymm (Nat.le_of_lt_succ (y i).val_lt) (Nat.one_le_iff_ne_zero.mpr hn)
  let e : Fin n → ZMod 2 := Pi.single i 1
  have he : phase (y ⬝ᵥ e) = -1 := by
    rw [show y ⬝ᵥ e = y i by simp [e], phase, hv, pow_one]
  have shift := Equiv.sum_comp (Equiv.addRight e) (fun z => phase (y ⬝ᵥ z))
  simp only [Equiv.coe_addRight, dotProduct_add, phase_add, he, mul_neg_one,
    sum_neg_distrib] at shift
  exact CharZero.neg_eq_self_iff.mp shift

-- Shift a fiber to the kernel and apply rank-nullity over the two-element field.
private theorem fiber_size {m n : ℕ} (F : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (x : Fin m → ZMod 2) :
    ((univ.filter (fun z => F z = F x)).card : ℂ) / (2 : ℂ) ^ m =
      ((2 : ℂ) ^ finrank (ZMod 2) (LinearMap.range F))⁻¹ := by
  let e : {z // F z = F x} ≃ LinearMap.ker F := {
    toFun := fun z => ⟨z.val - x, by rw [LinearMap.mem_ker, map_sub, z.property, sub_self]⟩
    invFun := fun z => ⟨z.val + x, by rw [map_add, LinearMap.mem_ker.mp z.property, zero_add]⟩
    left_inv := fun z => Subtype.ext (sub_add_cancel _ _)
    right_inv := fun z => Subtype.ext (add_sub_cancel_right _ _) }
  have count : (univ.filter fun z => F z = F x).card *
      2 ^ finrank (ZMod 2) (LinearMap.range F) = 2 ^ m := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e,
      Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card,
      ZMod.card, ← pow_add, add_comm, F.finrank_range_add_finrank_ker,
      Module.finrank_pi, Fintype.card_fin]
  rw [← one_div, div_eq_div_iff (two_pow_ne _) (two_pow_ne _), one_mul]
  exact_mod_cast count

-- Scaling the reduced state to a projection recovers its rank from the trace.
private theorem rank_of_scaled {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (r : ℕ) (ht : A.trace = 1) (hs : A * A = ((2 : ℂ) ^ r)⁻¹ • A) :
    A.rank = 2 ^ r := by
  let E := (2 : ℂ) ^ r • A
  have hn := two_pow_ne r
  have he : E * E = E := by
    unfold E
    rw [Matrix.smul_mul, Matrix.mul_smul, hs, smul_inv_smul₀ hn]
  have hi : IsIdempotentElem E.toLin' := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, he]
  have h : E.trace = (E.rank : ℂ) := by
    rw [← Matrix.trace_toLin'_eq]
    exact ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hi).trace
  unfold E at h
  rw [trace_smul, ht, smul_eq_mul, mul_one,
    rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hn)] at h
  exact_mod_cast h.symm

end S129Aux

open S129Aux

theorem S129 : QPCP.Statement.S129 := by
  intro m n EL ER C qL qR M ρ
  let F := Cᵀ.mulVecLin
  have cross (x : Fin m → ZMod 2) (z : Fin n → ZMod 2) :
      x ⬝ᵥ (C *ᵥ z) = F x ⬝ᵥ z := by
    rw [dotProduct_mulVec]
    simp only [F, mulVecLin_apply, mulVec_transpose]
  have denom : ((Real.sqrt (2 ^ (m + n)) : ℝ) : ℂ) ^ 2 = 2 ^ (m + n) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    norm_cast
  -- Right-side phases cancel and left-side phases survive only as differences.
  have entry (x y : Fin m → ZMod 2) :
      ρ x y = if F x = F y then phase (qL x - qL y) / 2 ^ m else 0 := by
    have term (z : Fin n → ZMod 2) : M x z * star (M y z) =
        phase (qL x - qL y) * phase ((F x - F y) ⬝ᵥ z) / 2 ^ (m + n) := by
      simp only [M, of_apply, Complex.star_def, map_div₀, map_pow, map_neg, map_one,
        Complex.conj_ofReal, cross, div_mul_div_comm, ← sq, denom]
      rw [← phase_add, sub_dotProduct]
      have e : qL x - qL y + (F x ⬝ᵥ z - F y ⬝ᵥ z) =
          (qL x + qR z + F x ⬝ᵥ z) - (qL y + qR z + F y ⬝ᵥ z) := by abel
      rw [e, phase_sub]
      rfl
    unfold ρ
    rw [Matrix.mul_apply]
    simp only [conjTranspose_apply, term, ← sum_div, ← Finset.mul_sum, character_sum,
      sub_eq_zero]
    split
    · rw [pow_add, mul_div_mul_right _ _ (two_pow_ne _)]
    · rw [mul_zero, zero_div]
  have ht : ρ.trace = 1 := by
    simp [Matrix.trace, diag_apply, entry, phase, ZMod.card]
  -- In the product only points in x's fiber contribute. The intermediate
  -- left phase cancels, leaving one copy of the same entry per point.
  have hs : ρ * ρ = ((2 : ℂ) ^ C.rank)⁻¹ • ρ := by
    ext x y
    have factor (z : Fin m → ZMod 2) :
        ρ x z * ρ z y = if F z = F x then ρ x y / 2 ^ m else 0 := by
      by_cases hz : F z = F x
      · rw [ite_eq_left hz, entry, entry, entry, hz]
        by_cases hxy : F x = F y
        · simp only [hxy, ite_true, div_mul_div_comm, ← phase_add, sub_add_sub_cancel, div_div]
        · simp [hxy]
      · simp [entry, hz, Ne.symm hz]
    have count : ((univ.filter fun z => F z = F x).card : ℂ) / 2 ^ m =
        ((2 : ℂ) ^ C.rank)⁻¹ := by
      rw [← Matrix.rank_transpose C]
      exact fiber_size F x
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [factor, ← sum_filter, sum_const, nsmul_eq_mul]
    rw [← count, ← mul_div_assoc, div_mul_eq_mul_div]
  exact ⟨hs, rank_of_scaled ρ C.rank ht hs⟩

end QPCP.Proof
