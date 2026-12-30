import QPCP.Statements

namespace QPCP.Proof

open Finset

-- Continuation 17, Lemma 48.2. Center an indicator after scaling by N,
-- so both the singleton and the whole support class use the same estimate.
namespace S214Aux

private theorem centered {N : ℕ} (x : Fin N → ℝ) (a : ℝ) (hx : ∑ i, x i = a) :
    ∑ i, ((N : ℝ) * x i - a) ^ 2 =
      (N : ℝ) * ((N : ℝ) * ∑ i, x i ^ 2 - a ^ 2) := by
  have pt (i : Fin N) : ((N : ℝ) * x i - a) ^ 2 =
      (N : ℝ) ^ 2 * x i ^ 2 - 2 * N * a * x i + a ^ 2 := by ring
  simp only [pt, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, hx, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem mixing {N : ℕ} (hN : 0 < (N : ℝ)) (P : Fin N → Fin N → ℝ)
    (row : ∀ i, ∑ j, P i j = 1)
    (L : ℝ) (gap : ∀ v : Fin N → ℝ, ∑ i, v i = 0 →
      ∑ i, (∑ j, P i j * v j) ^ 2 ≤ L * ∑ i, v i ^ 2)
    (x : Fin N → ℝ) (a : ℝ) (hx : ∑ i, x i = a) (hs : ∑ i, x i ^ 2 = a)
    (hy : ∑ i, ∑ j, P i j * x j = a) :
    (N : ℝ) * ∑ i, (∑ j, P i j * x j) ^ 2 ≤ a * (a + L * (N - a)) := by
  let y (i) := ∑ j, P i j * x j
  have hz : ∑ i, ((N : ℝ) * x i - a) = 0 := by
    rw [sum_sub_distrib, ← Finset.mul_sum, hx, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_self]
  have py (i) : ∑ j, P i j * ((N : ℝ) * x j - a) = N * y i - a := by
    unfold y
    simp only [mul_sub, sum_sub_distrib, mul_left_comm (P i _) (N : ℝ),
      ← Finset.mul_sum, ← Finset.sum_mul, row, one_mul]
  have h := gap _ hz
  simp only [py, centered y a hy, centered x a hx, hs, mul_left_comm L (N : ℝ)] at h
  have b := (mul_le_mul_iff_right₀ hN).mp h
  change (N : ℝ) * ∑ i, y i ^ 2 ≤ _
  linear_combination b

-- For a nonempty set B of columns whose union of supports lies in T,
-- combine the centered estimate with Cauchy–Schwarz on T.
private theorem expand {N : ℕ} (hN : 0 < (N : ℝ)) (P : Fin N → Fin N → ℝ)
    (row : ∀ i, ∑ j, P i j = 1) (col : ∀ j, ∑ i, P i j = 1)
    (L : ℝ) (gap : ∀ v : Fin N → ℝ, ∑ i, v i = 0 →
      ∑ i, (∑ j, P i j * v j) ^ 2 ≤ L * ∑ i, v i ^ 2)
    (B T : Finset (Fin N)) (hb : B.Nonempty) (hz : ∀ i ∉ T, ∀ j ∈ B, P i j = 0) :
    (N : ℝ) * B.card ≤ (T.card : ℝ) * (B.card + L * ((N : ℝ) - B.card)) := by
  let x (j) : ℝ := if j ∈ B then 1 else 0
  let y (i) := ∑ j, P i j * x j
  have hx : ∑ j, x j = (B.card : ℝ) := by simp [x]
  have hs : ∑ j, x j ^ 2 = (B.card : ℝ) := by simp [x, ite_pow]
  have hy : ∑ i, y i = (B.card : ℝ) := by
    unfold y
    rw [sum_comm]
    simp only [← Finset.sum_mul, col, one_mul, hx]
  have outside (i : Fin N) (hi : i ∉ T) : y i = 0 := by
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ B
    · rw [hz i hi j hj, zero_mul]
    · simp [x, hj]
  have cs := sq_sum_le_card_mul_sum_sq (s := T) (f := y)
  rw [sum_subset (subset_univ T) (fun i _ hi => outside i hi), hy,
    sum_subset (subset_univ T) (fun i _ hi => by rw [outside i hi, sq, zero_mul])] at cs
  have hm := mixing hN P row L gap x _ hx hs hy
  have ha : 0 < (B.card : ℝ) := by exact_mod_cast card_pos.mpr hb
  apply (mul_le_mul_iff_right₀ ha).mp
  linear_combination (N : ℝ) * cs + (T.card : ℝ) * hm

-- Count distinct values by bounding each fiber, even when the domain
-- of the count is restricted to a single row.
private theorem count_image {ι β : Type} [Fintype ι] [DecidableEq β] (f : ι → β)
    (S : Finset ι) (u : ℝ) (hu : ∀ j, ((univ.filter fun k => f k = f j).card : ℝ) ≤ u) :
    (S.card : ℝ) ≤ ((S.image f).card : ℝ) * u := by
  calc
    _ = ∑ b ∈ S.image f, ((S.filter fun k => f k = b).card : ℝ) := by
      rw [card_eq_sum_card_image f S, Nat.cast_sum]
    _ ≤ ∑ _ ∈ S.image f, u := by
      refine sum_le_sum fun b hb => ?_
      obtain ⟨j, _, rfl⟩ := mem_image.mp hb
      exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (subset_univ S)))) (hu j)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end S214Aux

open S214Aux

theorem S214 : QPCP.Statement.S214 := by
  intro N D A lam sym rs cs hd hdn hlam gap L supp atom row
  have d : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D from hd)
  have dn : (D : ℝ) < N := by exact_mod_cast hdn
  have n := d.trans dn
  have l : 0 < L := sq_pos_of_pos hlam
  have den : 0 < (N : ℝ) - D + L * D := add_pos (sub_pos.mpr dn) (mul_pos l d)
  have one : (1 : ℝ) ≤ N := by exact_mod_cast (hd.trans hdn.le)
  have den' : 0 < 1 + ((N : ℝ) - 1) * L :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sub_nonneg.mpr one) l.le)
  let P (i j) := (A i j : ℝ) / D
  have pr (i) : ∑ j, P i j = 1 := by
    unfold P
    rw [← Finset.sum_div, ← Nat.cast_sum, rs, div_self d.ne']
  have pc (j) : ∑ i, P i j = 1 := by
    unfold P
    rw [← Finset.sum_div, ← Nat.cast_sum, cs, div_self d.ne']
  have bound := expand n P pr pc L gap
  -- All columns of an atom land in the support of its representative.
  have atoms (j) : ((atom j).card : ℝ) ≤ L * D * N / ((N : ℝ) - D + L * D) := by
    have size : (supp j).card ≤ D := calc
      _ = ∑ _ ∈ supp j, 1 := by simp
      _ ≤ ∑ i ∈ supp j, A i j := sum_le_sum fun i hi =>
        Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hi).2
      _ ≤ ∑ i, A i j := sum_le_sum_of_subset (subset_univ _)
      _ = D := cs j
    have off (i) (hi : i ∉ supp j) (k) (hk : k ∈ atom j) : P i k = 0 := by
      rw [← (show supp k = supp j from (mem_filter.mp hk).2)] at hi
      have h0 : A i k = 0 := by simpa [supp] using hi
      simp [P, h0]
    have h := bound (atom j) (supp j) ⟨j, by simp [atom]⟩ off
    have s : ((atom j).card : ℝ) ≤ N := by exact_mod_cast card_finset_fin_le (atom j)
    have t := h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size)
      (add_nonneg (Nat.cast_nonneg _) (mul_nonneg l.le (sub_nonneg.mpr s))))
    apply (le_div_iff₀ den).mpr
    linear_combination t
  -- Symmetry turns the singleton estimate into the row bound.
  have rows (v) : (N : ℝ) / (1 + ((N : ℝ) - 1) * L) ≤ ((row v).card : ℝ) := by
    have off (i) (hi : i ∉ row v) (j) (hj : j ∈ ({v} : Finset (Fin N))) : P i j = 0 := by
      obtain rfl := mem_singleton.mp hj
      have h0 : A j i = 0 := by simpa [row] using hi
      have eq : A j i = A i j := congrArg (fun M => M i j) sym
      simp [P, ← eq, h0]
    have h := bound {v} (row v) (singleton_nonempty _) off
    rw [card_singleton, Nat.cast_one, mul_one, mul_comm L] at h
    exact (div_le_iff₀ den').mpr h
  refine ⟨atoms, rows, fun v => ?_⟩
  have h := (rows v).trans (count_image supp (row v) _ atoms)
  have hpos : 0 < L * D * N / ((N : ℝ) - D + L * D) := by positivity
  refine le_trans (le_of_eq ?_) ((div_le_iff₀ hpos).mpr h)
  field_simp

end QPCP.Proof
