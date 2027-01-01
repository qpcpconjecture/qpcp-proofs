import QPCP.Statements

namespace QPCP.Proof

open Matrix Finset Real

-- Consolidated report, verifier analysis 12 and R 08. Use an equal
-- ghost value for a free end and its negative for a pinned end.
namespace S165Aux

private noncomputable def L (l : ℕ) : Matrix (Fin l) (Fin l) ℝ := Matrix.of fun a c =>
  if a = c then (if a.val = 0 then 0 else 1 / 2) + (if a.val + 1 = l then 0 else 1 / 2)
  else if a.val + 1 = c.val ∨ c.val + 1 = a.val then -1 / 2 else 0

private noncomputable def pinL (l : ℕ) : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.diagonal fun a => if a.val = 0 then 1 else 0

private noncomputable def pinR (l : ℕ) : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.diagonal fun a => if a.val + 1 = l then 1 else 0

private theorem prev {l : ℕ} (a : Fin l) (f : ℝ → ℝ) :
    (∑ c : Fin l, if c.val + 1 = a.val then f c else 0) =
      if a.val = 0 then 0 else f ((a : ℝ) - 1) := by
  by_cases h : a.val = 0
  · simp [h]
  let b : Fin l := ⟨a.val - 1, by omega⟩
  have e : b.val + 1 = a.val := by unfold b; simp; omega
  rw [ite_eq_right h, sum_eq_single_of_mem b (mem_univ b) (fun c _ hc =>
    ite_eq_right (by omega)), ite_eq_left e]
  have hb : (b : ℝ) + 1 = a := by exact_mod_cast e
  rw [eq_sub_of_add_eq hb]

private theorem following {l : ℕ} (a : Fin l) (f : ℝ → ℝ) :
    (∑ c : Fin l, if a.val + 1 = c.val then f c else 0) =
      if a.val + 1 = l then 0 else f ((a : ℝ) + 1) := by
  by_cases h : a.val + 1 = l
  · have hn (c : Fin l) : a.val + 1 ≠ c.val := by omega
    rw [ite_eq_left h]
    exact sum_eq_zero fun c _ => ite_eq_right (hn c)
  let b : Fin l := ⟨a.val + 1, by omega⟩
  have e : a.val + 1 = b.val := rfl
  rw [ite_eq_right h, sum_eq_single_of_mem b (mem_univ b) (fun c _ hc =>
    ite_eq_right (by omega)), ite_eq_left e]
  rw [show (b : ℝ) = a + 1 by exact_mod_cast e.symm]

private theorem row {l : ℕ} (v : Fin l → ℝ) (a : Fin l) :
    (L l *ᵥ v) a = ((if a.val = 0 then 0 else 1 / 2) +
      (if a.val + 1 = l then 0 else 1 / 2)) * v a -
      1 / 2 * (∑ c : Fin l, if c.val + 1 = a.val then v c else 0) -
      1 / 2 * (∑ c : Fin l, if a.val + 1 = c.val then v c else 0) := by
  let d : ℝ := (if a.val = 0 then 0 else 1 / 2) + (if a.val + 1 = l then 0 else 1 / 2)
  have he (c : Fin l) : L l a c * v c =
      (if a = c then d * v c else 0) -
      1 / 2 * (if c.val + 1 = a.val then v c else 0) -
      1 / 2 * (if a.val + 1 = c.val then v c else 0) := by
    rw [L, of_apply]
    by_cases h : a = c
    · subst c
      simp [d]
    rw [ite_eq_right h, ite_eq_right h]
    by_cases p : c.val + 1 = a.val
    · have q : a.val + 1 ≠ c.val := by omega
      simp [p, q]; ring
    by_cases q : a.val + 1 = c.val <;> simp [p, q]
    ring
  rw [mulVec, dotProduct]
  simp_rw [he, sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_ite_eq, ite_eq_left (mem_univ _)]

private theorem wave {l : ℕ} (b c θ : ℝ) (f : ℝ → ℝ)
    (hrec : ∀ x : ℝ, f (x - 1) + f (x + 1) = 2 * cos θ * f x)
    (hl : f (-1) = (1 - 2 * b) * f 0)
    (hr : f l = (1 - 2 * c) * f ((l : ℝ) - 1)) :
    (L l + b • pinL l + c • pinR l) *ᵥ (fun a : Fin l => f a) =
      (1 - cos θ) • (fun a : Fin l => f a) := by
  funext a
  rw [add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, Pi.add_apply, Pi.add_apply, row,
    prev a f, following a f, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, pinL, pinR,
    mulVec_diagonal, mulVec_diagonal, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have h₁ : (if a.val = 0 then 0 else 1 / 2) * f a -
      1 / 2 * (if a.val = 0 then 0 else f ((a : ℝ) - 1)) +
      b * ((if a.val = 0 then 1 else 0) * f a) =
      (f a - f ((a : ℝ) - 1)) / 2 := by
    by_cases h : a.val = 0
    · simp [h, hl]; ring
    simp [h]; ring
  have h₂ : (if a.val + 1 = l then 0 else 1 / 2) * f a -
      1 / 2 * (if a.val + 1 = l then 0 else f ((a : ℝ) + 1)) +
      c * ((if a.val + 1 = l then 1 else 0) * f a) =
      (f a - f ((a : ℝ) + 1)) / 2 := by
    by_cases h : a.val + 1 = l
    · have e : (a : ℝ) + 1 = l := by exact_mod_cast h
      rw [← e, add_sub_cancel_right] at hr
      simp [h, hr]; ring
    simp [h]; ring
  linear_combination h₁ + h₂ - hrec a / 2

private theorem nonzero {l : ℕ} (hl : 1 ≤ l) (f : ℝ → ℝ) (h : f 0 ≠ 0) :
    (fun a : Fin l => f a) ≠ 0 := by
  intro e
  exact h (by simpa using congrFun e ⟨0, hl⟩)

private theorem cos_mode {l : ℕ} (hl : 1 ≤ l) {θ : ℝ} (h₀ : 0 ≤ θ) (hπ : θ < π)
    (hz : sin (l * θ) = 0) :
    let w := fun a : Fin l => cos (((a : ℝ) + 1 / 2) * θ)
    w ≠ 0 ∧ L l *ᵥ w = (1 - cos θ) • w := by
  let f := fun x : ℝ => cos ((x + 1 / 2) * θ)
  have h : f 0 ≠ 0 := by
    unfold f
    exact (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩).ne'
  refine ⟨nonzero hl f h, ?_⟩
  suffices (L l + (0 : ℝ) • pinL l + (0 : ℝ) • pinR l) *ᵥ (fun a : Fin l => f a) =
      (1 - cos θ) • (fun a : Fin l => f a) by simpa only [zero_smul, add_zero] using this
  apply wave
  · intro x
    unfold f
    rw [Real.cos_add_cos, show ((x - 1 + 1 / 2) * θ + (x + 1 + 1 / 2) * θ) / 2 =
      (x + 1 / 2) * θ by ring, show ((x - 1 + 1 / 2) * θ - (x + 1 + 1 / 2) * θ) / 2 =
        -θ by ring, cos_neg]
    ring
  · unfold f
    rw [show (-1 + 1 / 2) * θ = -((0 + 1 / 2) * θ) by ring, cos_neg]
    ring
  · unfold f
    rw [show ((l : ℝ) + 1 / 2) * θ = l * θ + θ / 2 by ring,
      show ((l : ℝ) - 1 + 1 / 2) * θ = l * θ - θ / 2 by ring, cos_add, cos_sub, hz]
    ring

private theorem sin_mode {l : ℕ} (hl : 1 ≤ l) {θ : ℝ} (h₀ : 0 < θ) (hπ : θ ≤ π)
    (c : ℝ) (hz : (c = 0 ∧ cos (l * θ) = 0) ∨ (c = 1 ∧ sin (l * θ) = 0)) :
    let w := fun a : Fin l => sin (((a : ℝ) + 1 / 2) * θ)
    w ≠ 0 ∧ (L l + pinL l + c • pinR l) *ᵥ w = (1 - cos θ) • w := by
  let f := fun x : ℝ => sin ((x + 1 / 2) * θ)
  have h : f 0 ≠ 0 := by
    unfold f
    exact (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])).ne'
  refine ⟨nonzero hl f h, ?_⟩
  suffices (L l + (1 : ℝ) • pinL l + c • pinR l) *ᵥ (fun a : Fin l => f a) =
      (1 - cos θ) • (fun a : Fin l => f a) by simpa only [one_smul] using this
  apply wave
  · intro x
    unfold f
    rw [Real.sin_add_sin, show ((x - 1 + 1 / 2) * θ + (x + 1 + 1 / 2) * θ) / 2 =
      (x + 1 / 2) * θ by ring, show ((x - 1 + 1 / 2) * θ - (x + 1 + 1 / 2) * θ) / 2 =
        -θ by ring, cos_neg]
    ring
  · unfold f
    rw [show (-1 + 1 / 2) * θ = -((0 + 1 / 2) * θ) by ring, sin_neg]
    ring
  · unfold f
    rw [show ((l : ℝ) + 1 / 2) * θ = l * θ + θ / 2 by ring,
      show ((l : ℝ) - 1 + 1 / 2) * θ = l * θ - θ / 2 by ring, sin_add, sin_sub]
    rcases hz with ⟨rfl, hc⟩ | ⟨rfl, hs⟩
    · rw [hc]; ring
    · rw [hs]; ring

private noncomputable def edge {l : ℕ} (v : Fin l → ℝ) (i j : Fin l) :=
  if i.val + 1 = j.val then v i - v j else 0

private theorem flux {l : ℕ} (v : Fin l → ℝ) (a : Fin l) :
    (L l *ᵥ v) a = 1 / 2 * ((∑ i, edge v a i) - ∑ i, edge v i a) := by
  have hp := prev a (fun _ => v a)
  have hn := following a (fun _ => v a)
  have hr (i j : Fin l) : edge v i j =
      (if i.val + 1 = j.val then v i else 0) -
      (if i.val + 1 = j.val then v j else 0) := by
    unfold edge
    split <;> simp
  rw [row]
  simp only [hr, sum_sub_distrib, hp, hn]
  split_ifs <;> ring

private noncomputable def dir {l : ℕ} (v : Fin l → ℝ) :=
  ∑ a, ∑ c, edge v a c ^ 2

private theorem dir_eq {l : ℕ} (v : Fin l → ℝ) : dir v = 2 * (v ⬝ᵥ (L l *ᵥ v)) := by
  rw [dotProduct, Finset.mul_sum]
  have h (a : Fin l) : 2 * (v a * (L l *ᵥ v) a) =
      (∑ c, v a * edge v a c) - ∑ c, v a * edge v c a := by
    rw [flux, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  simp_rw [h, sum_sub_distrib]
  rw [sum_comm (f := fun a c => v a * edge v c a), ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  unfold edge
  split <;> ring

private theorem ceiling {l : ℕ} (v : Fin l → ℝ) : v ⬝ᵥ (L l *ᵥ v) ≤ 2 * (v ⬝ᵥ v) := by
  have h (a b : Fin l) : edge v a b ^ 2 ≤
      2 * ((if a.val + 1 = b.val then v a ^ 2 else 0) +
        (if a.val + 1 = b.val then v b ^ 2 else 0)) := by
    unfold edge
    split
    · linarith only [sq_nonneg (v a + v b)]
    · norm_num
  have hl : ∑ a : Fin l, ∑ b : Fin l, (if a.val + 1 = b.val then v a ^ 2 else 0) ≤ v ⬝ᵥ v := by
    refine sum_le_sum fun a _ => ?_
    rw [following a (fun _ => v a ^ 2), ← sq]
    split <;> simp [sq_nonneg]
  have hr : ∑ a : Fin l, ∑ b : Fin l, (if a.val + 1 = b.val then v b ^ 2 else 0) ≤ v ⬝ᵥ v := by
    rw [sum_comm]
    refine sum_le_sum fun b _ => ?_
    rw [prev b (fun _ => v b ^ 2), ← sq]
    split <;> simp [sq_nonneg]
  have he := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun b _ => h a b
  simp only [← Finset.mul_sum, sum_add_distrib] at he
  linarith only [he, hl, hr, show (∑ a, ∑ b, edge v a b ^ 2) = 2 * (v ⬝ᵥ (L l *ᵥ v))
    from dir_eq v]

-- Cauchy–Schwarz on the segment from a to b. Every edge appears
-- at most once, independently of where the endpoints lie.
private theorem segment {l : ℕ} (v : Fin l → ℝ) (a b : Fin l) (hab : a ≤ b) :
    (v b - v a) ^ 2 ≤ l * dir v := by
  let u := fun i : ℕ => if h : i < l then v ⟨i, h⟩ else 0
  let g := fun i : ℕ => u (i + 1) - u i
  let S := Ico a.val b.val
  have he : ∑ i ∈ S, g i = v b - v a := by
    rw [show (∑ i ∈ S, g i) = u b.val - u a.val from sum_Ico_sub u (Fin.le_def.mp hab)]
    simp [u]
  have hd : ∑ i ∈ S, g i ^ 2 ≤ dir v := by
    let r := fun i : ℕ => if h : i < l then (⟨i, h⟩ : Fin l) else a
    have hr (i) (hi : i ∈ S) : (r i).val = i := by
      have h := (mem_Ico.mp hi).2.trans b.isLt
      simp [r, h]
    have hinj : Set.InjOn r (S : Set ℕ) := by
      intro x hx y hy e
      exact (hr x hx).symm.trans ((congrArg Fin.val e).trans (hr y hy))
    refine sum_le_sum_of_injOn r hinj (subset_univ _) ?_ (fun _ _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _)
    intro i hi
    have hv : i + 1 < l := lt_of_le_of_lt (mem_Ico.mp hi).2 b.isLt
    let j : Fin l := ⟨i + 1, hv⟩
    refine le_trans ?_ (single_le_sum (fun b _ => sq_nonneg (edge v (r i) b)) (mem_univ j))
    have hi' : i < l := by omega
    rw [edge, ite_eq_left (show (r i).val + 1 = j.val by rw [hr i hi])]
    simp [g, u, r, j, hv, hi', sub_sq_comm]
  have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (f := fun _ => (1 : ℝ)) (g := fun i => g i ^ 2) (r := g)
    (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by simp)
  rw [he, sum_const, nsmul_eq_mul, mul_one] at hc
  have hb : (S.card : ℝ) ≤ l := by
    unfold S
    rw [Nat.card_Ico]
    exact_mod_cast (show b.val - a.val ≤ l by omega)
  exact hc.trans (mul_le_mul hb hd (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

private theorem lower {l : ℕ} (hl : 1 ≤ l) (v : Fin l → ℝ) :
    1 / (l : ℝ) ^ 2 * (v ⬝ᵥ v - (∑ a, v a) ^ 2 / l) ≤ v ⬝ᵥ (L l *ᵥ v) := by
  have h (a b : Fin l) : (v b - v a) ^ 2 ≤ l * dir v := by
    rcases le_total a b with h | h
    · exact segment v a b h
    rw [sub_sq_comm]
    exact segment v b a h
  have he : (∑ a, ∑ b, (v b - v a) ^ 2) =
      2 * l * (v ⬝ᵥ v) - 2 * (∑ a, v a) ^ 2 := by
    simp only [sub_sq, sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [show ∑ a, v a ^ 2 = v ⬝ᵥ v by simp [dotProduct, sq]]
    ring
  have hs := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun b _ => h a b
  rw [he, sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
    dir_eq] at hs
  have hl' : 0 < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  field_simp
  linarith only [hs]

end S165Aux

open S165Aux

theorem S165 : QPCP.Statement.S165 := by
  intro l hl lap pL pR
  have hp : 0 < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hz (j : ℕ) : sin ((l : ℝ) * (π * j / l)) = 0 := by
    rw [mul_div_cancel₀ _ hp.ne', mul_comm, sin_nat_mul_pi]
  refine ⟨?_, ?_, ?_, fun v => ⟨lower hl v, ceiling v⟩⟩
  · intro j hj
    refine cos_mode hl (by positivity) ?_ (hz j)
    exact (div_lt_iff₀ hp).mpr
      (mul_lt_mul_of_pos_left (by exact_mod_cast hj) pi_pos)
  · intro j hj hj'
    have h₁ : 1 ≤ (j : ℝ) := by exact_mod_cast hj
    have h₂ : (j : ℝ) ≤ l := by exact_mod_cast hj'
    let θ := π * ((j : ℝ) - 1 / 2) / l
    have h₀ : 0 < θ := div_pos (mul_pos pi_pos (by linarith only [h₁])) hp
    have hπ : θ ≤ π := (div_le_iff₀ hp).mpr
      (mul_le_mul_of_nonneg_left (by linarith only [h₂]) pi_pos.le)
    have hcos : cos (l * θ) = 0 := by
      rw [show (l : ℝ) * θ = j * π - π / 2 by unfold θ; field_simp,
        cos_sub, sin_nat_mul_pi, cos_pi_div_two]
      ring
    simpa only [zero_smul, add_zero] using! sin_mode hl h₀ hπ 0 (.inl ⟨rfl, hcos⟩)
  · intro j hj hj'
    have hj₀ : 0 < (j : ℝ) := by exact_mod_cast hj
    have hπ : π * j / l ≤ π := (div_le_iff₀ hp).mpr
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hj') pi_pos.le)
    simpa only [one_smul] using! sin_mode hl (by positivity) hπ 1 (.inr ⟨rfl, hz j⟩)

end QPCP.Proof
