import QPCP.Statements

namespace QPCP.Proof

open Matrix Finset Real

-- Consolidated report, R 15. The reciprocal kernel vanishes on the
-- diagonal by the convention 1/0 = 0. This keeps the sums uniform.
namespace S164Aux

private noncomputable def H (n : ℕ) := ∑ i ∈ range n, 1 / ((i : ℝ) + 1)

private theorem H_pos {n : ℕ} (hn : 1 ≤ n) : 0 < H n := by
  exact sum_pos (fun i _ => by positivity) ⟨0, mem_range.mpr hn⟩

private noncomputable def K {n : ℕ} (s t : Fin n) := 1 / |(t : ℝ) - (s : ℝ)|

private theorem K_comm {n : ℕ} (s t : Fin n) : K s t = K t s := by
  rw [K, K, abs_sub_comm]

private theorem K_nn {n : ℕ} (s t : Fin n) : 0 ≤ K s t := by unfold K; positivity

private noncomputable def clock (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun s t =>
  if s = t then (((4 / H n) * ∑ r ∈ univ.erase s, K s r : ℝ) : ℂ)
  else ((-(4 / H n) / |(t : ℝ) - (s : ℝ)| : ℝ) : ℂ)

private theorem apply_clock {n : ℕ} (x : Fin n → ℂ) (s : Fin n) :
    (clock n *ᵥ x) s =
      ((4 / H n : ℝ) : ℂ) * ∑ t, (K s t : ℂ) * (x s - x t) := by
  have hk : ∑ t ∈ univ.erase s, K s t = ∑ t, K s t := by
    rw [← add_sum_erase _ (K s) (mem_univ s), show K s s = 0 by simp [K], zero_add]
  have e (t : Fin n) : clock n s t =
      (if s = t then ((4 / H n : ℝ) : ℂ) * ∑ u, (K s u : ℂ) else 0) -
      ((4 / H n : ℝ) : ℂ) * (K s t : ℂ) := by
    by_cases h : s = t
    · subst t
      rw [clock, of_apply, ite_eq_left rfl, ite_eq_left rfl, hk]
      simp [K]
    rw [clock, of_apply, ite_eq_right h, ite_eq_right h, K]
    push_cast
    ring
  rw [mulVec, dotProduct]
  simp_rw [e, sub_mul, ite_mul, zero_mul, sum_sub_distrib]
  rw [sum_ite_eq, ite_eq_left (mem_univ _), mul_assoc, Finset.sum_mul]
  simp only [mul_sub, sum_sub_distrib, mul_assoc, Finset.mul_sum]

private noncomputable def row {n : ℕ} (x : Fin n → ℂ) (s : Fin n) :=
  ∑ t, K s t * ‖x s - x t‖ ^ 2

private noncomputable def term {n : ℕ} (x : Fin n → ℂ) (s t : Fin n) :=
  K s t * (star (x s) * (x s - x t)).re

private theorem symmetrize {n : ℕ} (x : Fin n → ℂ) (s t : Fin n) :
    term x s t + term x t s = K s t * ‖x s - x t‖ ^ 2 := by
  rw [term, term, K_comm t s, ← mul_add, ← Complex.add_re, ← neg_sub (x s) (x t),
    mul_neg, ← sub_eq_add_neg, ← sub_mul, ← star_sub, Complex.star_def, mul_comm _ (x s - x t),
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem energy {n : ℕ} (x : Fin n → ℂ) :
    energyOn (clock n) x = 2 / H n * ∑ s, row x s := by
  have h : energyOn (clock n) x = 4 / H n * ∑ s, ∑ t, term x s t := by
    rw [energyOn, dotProduct, Complex.re_sum, Finset.mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [Pi.star_apply, apply_clock, mul_left_comm, Complex.re_ofReal_mul, Finset.mul_sum,
      Complex.re_sum]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [mul_left_comm, Complex.re_ofReal_mul]
    rfl
  have e : ∑ s, row x s = (∑ s, ∑ t, term x s t) + ∑ s, ∑ t, term x t s := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun s _ => by
      rw [row, ← sum_add_distrib]
      exact sum_congr rfl fun t _ => (symmetrize x s t).symm
  rw [h, e, Finset.sum_comm (f := fun s t => term x t s)]
  ring

private theorem upper {n : ℕ} (x : Fin n → ℂ) :
    energyOn (clock n) x =
      4 / H n * ∑ s, ∑ t, if s < t then ‖x s - x t‖ ^ 2 / ((t : ℝ) - (s : ℝ)) else 0 := by
  let g (s t : Fin n) := if s < t then ‖x s - x t‖ ^ 2 / ((t : ℝ) - (s : ℝ)) else 0
  have he (s t : Fin n) : K s t * ‖x s - x t‖ ^ 2 = g s t + g t s := by
    unfold g K
    rcases lt_trichotomy s t with h | rfl | h
    · rw [ite_eq_left h, ite_eq_right h.not_gt, add_zero,
        abs_of_pos (sub_pos.mpr (by exact_mod_cast h : (s : ℝ) < t)), div_mul_eq_mul_div,
        one_mul]
    · simp
    · rw [ite_eq_left h, ite_eq_right h.not_gt, zero_add, abs_sub_comm,
        abs_of_pos (sub_pos.mpr (by exact_mod_cast h : (t : ℝ) < s)), div_mul_eq_mul_div,
        one_mul, norm_sub_rev]
  rw [energy]
  change 2 / H n * (∑ s, row x s) = 4 / H n * ∑ s, ∑ t, g s t
  simp only [row, he, sum_add_distrib]
  rw [Finset.sum_comm (f := fun s t => g t s)]
  ring

-- Enumerating the points to the left in reverse and then those to the
-- right gives weights with total H n on every adjacent edge.
private def reflAt {n : ℕ} (s k : Fin n) : Fin n :=
  if k ≤ s then ⟨s.val - k.val, by omega⟩ else k

private theorem refl_inv {n : ℕ} (s : Fin n) : Function.Involutive (reflAt s) := by
  intro k
  by_cases h : k ≤ s
  · apply Fin.ext
    rw [reflAt, reflAt, ite_eq_left h,
      ite_eq_left (show (⟨s.val - k.val, by omega⟩ : Fin n) ≤ s from Nat.sub_le _ _)]
    change s.val - (s.val - k.val) = k.val
    omega
  simp [reflAt, h]

private theorem compare {n : ℕ} (x : Fin n → ℂ) (s t : Fin n)
    (h : t.val = s.val + 1) :
    H n * ‖x s - x t‖ ^ 2 ≤ 2 * (row x s + row x t) := by
  let w (r : Fin n) := 1 / ((reflAt s r : ℝ) + 1)
  have hw : H n = ∑ r, w r := by
    let e : Equiv.Perm (Fin n) := ⟨reflAt s, reflAt s, refl_inv s, refl_inv s⟩
    unfold H
    rw [← Fin.sum_univ_eq_sum_range]
    exact (Equiv.sum_comp e (fun r => 1 / ((r : ℝ) + 1))).symm
  have one (i : Fin n) (hi : i.val = s.val ∨ i.val = s.val + 1) (r : Fin n) :
      w r * ‖x i - x r‖ ^ 2 ≤ K i r * ‖x i - x r‖ ^ 2 := by
    by_cases e : i = r
    · simp [e]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    unfold w K
    have hne : (r : ℝ) ≠ (i : ℝ) := by
      exact_mod_cast (show r.val ≠ i.val from fun he => e (Fin.ext he.symm))
    apply one_div_le_one_div_of_le (abs_pos.mpr (sub_ne_zero.mpr hne))
    · rw [abs_le]
      have h₁ : r.val ≤ i.val + (reflAt s r).val + 1 := by
        unfold reflAt
        split
        · simp only; omega
        · omega
      have h₂ : i.val ≤ r.val + (reflAt s r).val + 1 := by
        unfold reflAt
        split
        · simp only; omega
        · omega
      have l : (r : ℝ) ≤ i + (reflAt s r : ℝ) + 1 := by exact_mod_cast h₁
      have u : (i : ℝ) ≤ r + (reflAt s r : ℝ) + 1 := by exact_mod_cast h₂
      constructor <;> linarith only [l, u]
  rw [hw, Finset.sum_mul, row, row, ← sum_add_distrib, Finset.mul_sum]
  refine sum_le_sum fun r _ => ?_
  have hd : ‖x s - x t‖ ^ 2 ≤ 2 * (‖x s - x r‖ ^ 2 + ‖x t - x r‖ ^ 2) := by
    have he := norm_sub_le_norm_sub_add_norm_sub (x s) (x r) (x t)
    rw [norm_sub_rev (x r)] at he
    linarith only [pow_le_pow_left₀ (norm_nonneg _) he 2,
      sq_nonneg (‖x s - x r‖ - ‖x t - x r‖)]
  refine (mul_le_mul_of_nonneg_left hd (show 0 ≤ w r by unfold w; positivity)).trans ?_
  rw [mul_left_comm, mul_add (w r)]
  exact mul_le_mul_of_nonneg_left (add_le_add (one s (.inl rfl) r) (one t (.inr h) r))
    (by norm_num)

private theorem at_most_one {n : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (p : Fin n → Prop) [DecidablePred p] (hp : ∀ i j, p i → p j → i = j) :
    (∑ i, if p i then a else 0) ≤ a := by
  by_cases h : ∃ i, p i
  · obtain ⟨i, hi⟩ := h
    rw [sum_eq_single_of_mem i (mem_univ i) (fun j _ hj =>
      ite_eq_right fun h => hj (hp j i h hi)), ite_eq_left hi]
  · push Not at h
    simpa [h] using ha

private theorem dominates {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℂ) :
    1 / 2 * (∑ s : Fin n, ∑ t : Fin n,
        if t.val = s.val + 1 then ‖x s - x t‖ ^ 2 else 0) ≤ energyOn (clock n) x := by
  have hr (s) : 0 ≤ row x s := sum_nonneg fun t _ => mul_nonneg (K_nn _ _) (sq_nonneg _)
  have hs : (∑ s : Fin n, ∑ t : Fin n, if t.val = s.val + 1 then row x s else 0) ≤ ∑ s, row x s :=
    sum_le_sum fun s _ => at_most_one (hr s) (fun t => t.val = s.val + 1)
      (by intro i j hi hj; omega)
  have ht : (∑ s : Fin n, ∑ t : Fin n, if t.val = s.val + 1 then row x t else 0) ≤
      ∑ t, row x t := by
    rw [Finset.sum_comm]
    exact sum_le_sum fun t _ => at_most_one (hr t) (fun s => t.val = s.val + 1)
      (by intro i j hi hj; omega)
  have he (s t : Fin n) :
      H n * (if t.val = s.val + 1 then ‖x s - x t‖ ^ 2 else 0) ≤
      2 * ((if t.val = s.val + 1 then row x s else 0) +
        (if t.val = s.val + 1 then row x t else 0)) := by
    by_cases h : t.val = s.val + 1
    · simp only [ite_eq_left h]
      exact compare x s t h
    simp [h]
  have h := sum_le_sum (s := univ) fun s _ => sum_le_sum (s := univ) fun t _ => he s t
  simp only [← Finset.mul_sum, sum_add_distrib] at h
  rw [energy, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (H_pos hn)]
  linarith only [h, hs, ht]

-- Use the first differences of √k as Schur weights. Splitting a row
-- at its diagonal gives two telescoping bounds, for √k and 1/√k.
private noncomputable def z (k : ℕ) := √((k : ℝ) + 1) - √(k : ℝ)

private theorem zp (k : ℕ) : 0 < z k :=
  sub_pos.mpr (Real.sqrt_lt_sqrt (by positivity) (by linarith))

private theorem zlb (k : ℕ) : 1 / √((k : ℝ) + 1) ≤ 2 * z k := by
  have h : z k * (√((k : ℝ) + 1) + √(k : ℝ)) = 1 := by
    rw [z, sub_mul, mul_add, mul_add, Real.mul_self_sqrt (by positivity),
      Real.mul_self_sqrt (by positivity)]
    ring
  rw [div_le_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (show (k : ℝ) ≤ k + 1 by linarith)) (zp k).le
  linarith only [h, he]

private noncomputable def hilb (r k : ℕ) := z k / ((r : ℝ) + k + 1)

private theorem head_sum (r m : ℕ) :
    ∑ k ∈ range m, hilb r k ≤ √(m : ℝ) / (r + 1) := by
  calc
    _ ≤ ∑ k ∈ range m, z k / ((r : ℝ) + 1) := by
      refine sum_le_sum fun k _ => ?_
      exact div_le_div_of_nonneg_left (zp k).le (by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) k])
    _ = _ := by
      have h : ∑ k ∈ range m, z k = √(m : ℝ) := by
        simpa only [z, Nat.cast_succ, Nat.cast_zero, Real.sqrt_zero, sub_zero] using
          sum_range_sub (fun k : ℕ => √(k : ℝ)) m
      rw [← Finset.sum_div, h]

private theorem tail (r k : ℕ) (hk : 0 < k) :
    hilb r k ≤ 1 / √(k : ℝ) - 1 / √((k : ℝ) + 1) := by
  have hs : √(k : ℝ) * √((k : ℝ) + 1) ≤ (r : ℝ) + k + 1 := by
    calc
      _ ≤ √((k : ℝ) + 1) * √((k : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (by positivity)
      _ ≤ _ := by rw [Real.mul_self_sqrt (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) r]
  rw [div_sub_div _ _ (by positivity) (by positivity), one_mul, mul_one]
  exact div_le_div_of_nonneg_left (zp k).le (by positivity) hs

private theorem hilb_sum (r m : ℕ) : ∑ k ∈ range m, hilb r k ≤ 4 * z r := by
  have h₀ : ∑ k ∈ range (r + 1), hilb r k ≤ 1 / √((r : ℝ) + 1) := by
    refine (head_sum r _).trans_eq ?_
    rw [Nat.cast_succ, div_eq_div_iff (by positivity) (by positivity),
      Real.mul_self_sqrt (by positivity), one_mul]
  rcases le_total m (r + 1) with h | h
  · have he : ∑ k ∈ range m, hilb r k ≤ ∑ k ∈ range (r + 1), hilb r k :=
      sum_le_sum_of_subset_of_nonneg (range_mono h) fun k _ _ =>
        div_nonneg (zp k).le (by positivity)
    linarith only [he, h₀, zlb r, zp r]
  have he : ∑ k ∈ range m, hilb r k + 1 / √(m : ℝ) ≤ 2 * (1 / √((r : ℝ) + 1)) := by
    induction m, h using Nat.le_induction with
    | base => rw [Nat.cast_succ]; linarith only [h₀]
    | succ m hm ih =>
      rw [sum_range_succ, Nat.cast_succ]
      linarith only [ih, tail r m (by omega)]
  linarith only [he, zlb r, show 0 ≤ 1 / √(m : ℝ) by positivity]

private theorem schur {I : Type} [Fintype I] (M : Matrix I I ℂ)
    (hs : ∀ i j, ‖M i j‖ = ‖M j i‖) (w : I → ℝ) (hw : ∀ i, 0 < w i)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, ∑ j, ‖M i j‖ * w j ≤ b * w i) (v : I → ℂ) :
    ∑ i, ‖(M *ᵥ v) i‖ ^ 2 ≤ b ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
  let f := fun i j => ‖M i j‖ * ‖v j‖ ^ 2 / w j
  have hp (i j) : 0 ≤ f i j := div_nonneg (by positivity) (hw j).le
  have hi (i : I) : ‖(M *ᵥ v) i‖ ^ 2 ≤ b * w i * ∑ j, f i j := by
    have ht (j : I) : ‖M i j * v j‖ ^ 2 ≤ (‖M i j‖ * w j) * f i j := by
      unfold f
      rw [norm_mul]
      have := hw j
      field_simp
      exact le_of_eq (by ring)
    have he := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun j _ => mul_nonneg (norm_nonneg (M i j)) (hw j).le)
      (fun j _ => hp i j) (fun j _ => ht j)
    rw [mulVec, dotProduct]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans
      (he.trans (mul_le_mul_of_nonneg_right (h i) (sum_nonneg fun j _ => hp i j)))
  refine (sum_le_sum (fun i _ => hi i)).trans ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_le_sum fun j _ => ?_
  have he : (∑ i, b * w i * f i j) =
      (b * ‖v j‖ ^ 2 / w j) * ∑ i, ‖M j i‖ * w i := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold f
    rw [hs i j]
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (h j) (div_nonneg (by positivity) (hw j).le)).trans_eq ?_
  have := hw j
  field_simp

private noncomputable def cut {n : ℕ} (i : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun t => if i ≤ t then 1 else 0

private noncomputable def comm {n : ℕ} (i : Fin n) :=
  clock n * cut i - cut i * clock n

private def index {n : ℕ} (i t : Fin n) : ℕ :=
  if i ≤ t then t.val - i.val else i.val - 1 - t.val

private def cross {n : ℕ} (i s t : Fin n) := ¬ (i ≤ s ↔ i ≤ t)

private theorem cross_dist {n : ℕ} (i s t : Fin n) (h : cross i s t) :
    |(t : ℝ) - (s : ℝ)| = (index i s : ℝ) + index i t + 1 := by
  unfold cross at h
  by_cases hs : i ≤ s
  · have ht : ¬ i ≤ t := fun ht => h (iff_of_true hs ht)
    have e : t < s := (lt_of_not_ge ht).trans_le hs
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (by exact_mod_cast e : (t : ℝ) < s)),
      sub_eq_iff_eq_add, index, index, ite_eq_left hs, ite_eq_right ht]
    exact_mod_cast (show s.val = (s.val - i.val) + (i.val - 1 - t.val) + 1 + t.val by omega)
  have ht : i ≤ t := of_not_not fun ht => h (iff_of_false hs ht)
  have e : s < t := (lt_of_not_ge hs).trans_le ht
  rw [abs_of_pos (sub_pos.mpr (by exact_mod_cast e : (s : ℝ) < t)),
    sub_eq_iff_eq_add, index, index, ite_eq_right hs, ite_eq_left ht]
  exact_mod_cast (show t.val = (i.val - 1 - s.val) + (t.val - i.val) + 1 + s.val by omega)

open Classical

private theorem comm_entry {n : ℕ} (hn : 1 ≤ n) (i s t : Fin n) :
    ‖comm i s t‖ = if cross i s t then (4 / H n) / ((index i s : ℝ) + index i t + 1)
      else 0 := by
  by_cases h : cross i s t
  · have hst : s ≠ t := by intro e; subst t; exact h Iff.rfl
    have hp := H_pos hn
    rw [ite_eq_left h, ← cross_dist i s t h, comm, cut, Matrix.sub_apply,
      mul_diagonal, diagonal_mul, clock, of_apply, ite_eq_right hst]
    unfold cross at h
    by_cases hs : i ≤ s <;> by_cases ht : i ≤ t
    · exact (h (iff_of_true hs ht)).elim
    · simp [ht, hs, abs_of_pos hp]
    · simp [ht, hs, abs_of_pos hp]
    · exact (h (iff_of_false hs ht)).elim
  have e : i ≤ s ↔ i ≤ t := not_not.mp h
  simp [comm, cut, e, h, mul_comm]

private theorem comm_row {n : ℕ} (hn : 1 ≤ n) (i s : Fin n) :
    ∑ t, ‖comm i s t‖ * z (index i t) ≤ 8 * π / H n * z (index i s) := by
  let S := univ.filter (cross i s)
  have hinj : Set.InjOn (index i) (S : Set (Fin n)) := by
    intro x hx y hy he
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    unfold cross at hx' hy'
    unfold index at he
    split_ifs at he <;> omega
  have hsub : S.image (index i) ⊆ range n := by
    intro k hk
    obtain ⟨t, _, rfl⟩ := mem_image.mp hk
    rw [mem_range, index]
    split <;> omega
  have hz : ∑ t ∈ S, hilb (index i s) (index i t) ≤ 4 * z (index i s) := by
    refine le_trans ?_ (hilb_sum (index i s) n)
    exact sum_le_sum_of_injOn (index i) hinj hsub (fun _ _ => le_rfl)
      fun k _ _ => div_nonneg (zp k).le (by positivity)
  have e : ∑ t, ‖comm i s t‖ * z (index i t) =
      4 / H n * ∑ t ∈ S, hilb (index i s) (index i t) := by
    unfold S
    rw [sum_filter, Finset.mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [comm_entry hn]
    by_cases h : cross i s t
    · rw [ite_eq_left h, ite_eq_left h, hilb]
      ring
    simp [h]
  have hp := H_pos hn
  rw [e]
  refine (mul_le_mul_of_nonneg_left hz (by positivity)).trans ?_
  rw [← mul_assoc, div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by linarith only [Real.pi_gt_three]) hp.le) (zp _).le

private theorem cut_bound {n : ℕ} (hn : 1 ≤ n) (i : Fin n) (v : Fin n → ℂ) :
    (star (comm i *ᵥ v) ⬝ᵥ (comm i *ᵥ v)).re ≤ (8 * π / H n) ^ 2 * (star v ⬝ᵥ v).re := by
  have e (u : Fin n → ℂ) : (star u ⬝ᵥ u).re = ∑ j, ‖u j‖ ^ 2 := by
    rw [dotProduct, Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hs (s t : Fin n) : ‖comm i s t‖ = ‖comm i t s‖ := by
    rw [comm_entry hn, comm_entry hn, add_comm (index i s : ℝ)]
    rw [show cross i s t = cross i t s from propext (not_congr iff_comm)]
  have hp := H_pos hn
  rw [e, e]
  exact schur _ hs (fun t => z (index i t)) (fun _ => zp _) (by positivity) (comm_row hn i) v

end S164Aux

open S164Aux

theorem S164 : QPCP.Statement.S164 := by
  intro n hn h C
  exact ⟨upper, dominates hn, fun i _ => cut_bound hn i⟩

end QPCP.Proof
