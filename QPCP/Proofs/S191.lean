import QPCP.Statements

namespace QPCP.Proof

open Finset

-- Volume XIII, Proposition 64.5. Factor the second moment one bit
-- at a time. Two distinct flipped positions have mixed moment one.
namespace S191Aux

private noncomputable def bit (ε : ℝ) (a b : Bool) := if b = a then 1 - ε else ε

private noncomputable def law {t : ℕ} (ε : ℝ) (s z : Fin t → Bool) :=
  ∏ j, bit ε (s j) (z j)

private def mark {t : ℕ} (i j : Fin t) := decide (j = i)

private theorem total {t : ℕ} (ε : ℝ) (s : Fin t → Bool) : ∑ z, law ε s z = 1 := by
  have mass (b) : ∑ a, bit ε b a = 1 := by cases b <;> simp [bit]
  unfold law
  rw [← Fintype.prod_sum (fun j b => bit ε (s j) b)]
  simp only [mass, prod_const_one]

private theorem single {ε : ℝ} (he : 0 < ε) (he' : ε < 1) (a b : Bool) :
    ∑ z, bit ε a z * bit ε b z / bit ε false z =
      1 + if a = true ∧ b = true then (1 - 2 * ε) ^ 2 / (ε * (1 - ε)) else 0 := by
  have h := sub_pos.mpr he'
  cases a <;> cases b <;> simp [bit] <;> field_simp <;> ring

private theorem mixed {t : ℕ} {ε : ℝ} (he : 0 < ε) (he' : ε < 1) (i j : Fin t) :
    ∑ z, law ε (mark i) z * law ε (mark j) z / law ε (fun _ => false) z =
      1 + if i = j then (1 - 2 * ε) ^ 2 / (ε * (1 - ε)) else 0 := by
  unfold law
  simp only [← prod_mul_distrib, ← prod_div_distrib]
  rw [← Fintype.prod_sum (fun k z =>
    bit ε (mark i k) z * bit ε (mark j k) z / bit ε false z)]
  simp only [single he he']
  rw [prod_eq_single_of_mem i (mem_univ _)]
  · simp [mark]
  · intro k _ hk
    simp [mark, hk]

private theorem chi {Ω : Type} [Fintype Ω] {P Q : Ω → ℝ}
    (hp : ∀ z, 0 < P z) (p : ∑ z, P z = 1) (q : ∑ z, Q z = 1) :
    ∑ z, (Q z - P z) ^ 2 / P z = (∑ z, Q z ^ 2 / P z) - 1 := by
  have eq (z) : (Q z - P z) ^ 2 / P z = Q z ^ 2 / P z - 2 * Q z + P z := by
    have := hp z
    field_simp
    ring
  simp only [eq, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, p, q]
  ring

-- Centering G at 1/2 loses nothing for a signed mass of total zero.
private theorem tests {Ω : Type} [Fintype Ω] (D : Ω → ℝ) (zero : ∑ z, D z = 0)
    (G : Ω → ℝ) (lo : ∀ z, 0 ≤ G z) (hi : ∀ z, G z ≤ 1) :
    |∑ z, G z * D z| ≤ 1 / 2 * ∑ z, |D z| := by
  have eq : ∑ z, (G z - 1 / 2) * D z = ∑ z, G z * D z := by
    simp only [sub_mul, sum_sub_distrib, ← Finset.mul_sum, zero, mul_zero, sub_zero]
  rw [← eq, Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith only [lo z], by linarith only [hi z]⟩

private theorem averaged {t : ℕ} {ε : ℝ} (ht : 0 < (t : ℝ)) (he : 0 < ε)
    (he' : ε < 1) :
    ∑ z, ((1 / (t : ℝ)) * ∑ i : Fin t, law ε (mark i) z) ^ 2 /
      law ε (fun _ => false) z =
      1 + (1 - 2 * ε) ^ 2 / (t * ε * (1 - ε)) := by
  let L (i : Fin t) := law ε (mark i)
  let P := law ε (fun _ : Fin t => false)
  have point (z : Fin t → Bool) :
      ((1 / (t : ℝ)) * ∑ i, L i z) ^ 2 / P z =
        (1 / (t : ℝ)) ^ 2 * ∑ i, ∑ j, L i z * L j z / P z := by
    rw [mul_pow, mul_div_assoc, sq (∑ i, L i z)]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum, Finset.sum_div]
  -- Each row has t copies of the baseline and one diagonal correction.
  have row (i : Fin t) : ∑ z, ∑ j, L i z * L j z / P z =
      t + (1 - 2 * ε) ^ 2 / (ε * (1 - ε)) := by
    rw [sum_comm]
    simp [L, P, mixed he he', sum_add_distrib]
  change ∑ z, ((1 / (t : ℝ)) * ∑ i, L i z) ^ 2 / P z = _
  simp only [point, ← Finset.mul_sum]
  rw [sum_comm]
  simp only [row, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := sub_pos.mpr he'
  field_simp

end S191Aux

open S191Aux

theorem S191 : QPCP.Statement.S191 := by
  intro t ε ht he he' P₀ P₁ bound
  have tp : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t from ht)
  have e1 : ε < 1 := by linarith only [he']
  have pos (z : Fin t → Bool) : 0 < P₀ z := by
    refine prod_pos fun i _ => ?_
    split
    · exact he
    · exact sub_pos.mpr e1
  have base : P₀ = law ε (fun _ => false) := by
    funext z
    refine prod_congr rfl fun i _ => ?_
    cases z i <;> simp [bit]
  have p : ∑ z, P₀ z = 1 := by rw [base, total]
  have q : ∑ z, P₁ z = 1 := by
    change ∑ z, (1 / (t : ℝ)) * ∑ i : Fin t, law ε (mark i) z = 1
    rw [← Finset.mul_sum, sum_comm]
    simp only [total, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      one_div_mul_cancel tp.ne']
  have exact_chi : ∑ z, (P₁ z - P₀ z) ^ 2 / P₀ z =
      (1 - 2 * ε) ^ 2 / (t * ε * (1 - ε)) := by
    rw [chi pos p q, base]
    exact sub_eq_iff_eq_add'.mpr (averaged tp he e1)
  have tv : 1 / 2 * ∑ z, |P₁ z - P₀ z| ≤ bound := by
    have cs := sq_sum_div_le_sum_sq_div univ (fun z => |P₁ z - P₀ z|)
      (fun z _ => pos z)
    simp only [p, div_one, sq_abs, exact_chi] at cs
    have h := Real.le_sqrt_of_sq_le cs
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs] at h
    refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
    unfold bound
    ring
  refine ⟨exact_chi, tv, fun G lo hi => ?_⟩
  have zero : ∑ z, (P₁ z - P₀ z) = 0 := by rw [sum_sub_distrib, q, p, sub_self]
  exact (tests _ zero G lo hi).trans tv

end QPCP.Proof
