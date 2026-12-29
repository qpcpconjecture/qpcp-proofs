import QPCP.Statements

namespace QPCP.Proof

open Matrix Finset Submodule
open scoped InnerProductSpace

-- Continuation 51, B20. The induction keeps the same real Hilbert space and
-- index type throughout. At pivot i it replaces Vⱼ by Vᵢ ∩ Vⱼ for all j ≠ i.
-- The angle calculation preserves Γ, the spanning argument reduces d by pᵢ,
-- and the square expansion combines the resulting estimates for all pivots.
namespace S169Aux

private theorem nested {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {A B : Submodule ℝ E} (h : A ≤ B) (x : E) :
    A.starProjection (B.starProjection x) = A.starProjection x :=
  DFunLike.congr_fun (starProjection_comp_starProjection_of_le h) x

private theorem project_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {A : Submodule ℝ E} {x y : E} (hy : y ∈ A) :
    ⟪A.starProjection x, y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [inner_starProjection_left_eq_right, starProjection_eq_self_iff.mpr hy]

private theorem project_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : Submodule ℝ E) (x : E) :
    ⟪x, A.starProjection x⟫_ℝ = ‖A.starProjection x‖ ^ 2 := by
  rw [← project_inner (A.starProjection_apply_mem x), real_inner_self_eq_norm_sq]

-- Subtracting the common part gives the Friedrichs angle estimate.
private def Angle {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (A B : Submodule ℝ E) (c : ℝ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B,
    |⟪x, y⟫_ℝ - ⟪(A ⊓ B).starProjection x, y⟫_ℝ| ≤ c * ‖x‖ * ‖y‖

private theorem of_orth {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {A B : Submodule ℝ E} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ A, x ∈ (A ⊓ B)ᗮ → ∀ y ∈ B, y ∈ (A ⊓ B)ᗮ →
      |⟪x, y⟫_ℝ| ≤ c * ‖x‖ * ‖y‖) : Angle A B c := by
  intro x hx y hy
  let D := A ⊓ B
  have ux : x - D.starProjection x ∈ A :=
    A.sub_mem hx (D.starProjection_apply_mem x).1
  have uy : y - D.starProjection y ∈ B :=
    B.sub_mem hy (D.starProjection_apply_mem y).2
  have b := h _ ux (sub_starProjection_mem_orthogonal x) _ uy
    (sub_starProjection_mem_orthogonal y)
  rw [inner_sub_right, starProjection_inner_eq_zero _ _ (D.starProjection_apply_mem y),
    sub_zero, inner_sub_left] at b
  refine b.trans ?_
  rw [← starProjection_orthogonal_val, ← starProjection_orthogonal_val]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_starProjection_apply_le _ _) hc)
    (norm_starProjection_apply_le _ _) (norm_nonneg _) (by positivity)

private theorem Angle.symm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {A B : Submodule ℝ E} {c : ℝ} (h : Angle A B c) : Angle B A c := by
  intro x hx y hy
  have he := congrArg (fun D : Submodule ℝ E => D.starProjection) (inf_comm B A)
  rw [show (B ⊓ A).starProjection = (A ⊓ B).starProjection from he,
    real_inner_comm y x, inner_starProjection_left_eq_right, real_inner_comm _ x,
    mul_right_comm c]
  exact h y hy x hx

private theorem proj_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {A B : Submodule ℝ E} {c : ℝ} (hc : 0 ≤ c) (h : Angle B A c)
    {u : E} (hu : u ∈ B) (hu' : u ∈ (A ⊓ B)ᗮ) : ‖A.starProjection u‖ ≤ c * ‖u‖ := by
  rw [inf_comm] at hu'
  have b := h u hu _ (A.starProjection_apply_mem u)
  rw [(starProjection_apply_eq_zero_iff _).mpr hu', inner_zero_left, sub_zero, project_sq,
    abs_of_nonneg (sq_nonneg _), sq] at b
  rcases (norm_nonneg (A.starProjection u)).eq_or_lt with he | hp
  · rw [← he]
    positivity
  exact le_of_mul_le_mul_right b hp

-- Lift a vector in the sum, choosing the representative perpendicular
-- to the common part. Its component along A is controlled by the angle.
private theorem lift_vector {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {A B : Submodule ℝ E} {x : E} (hx : x ∈ A ⊔ B) (hx' : x ∈ Aᗮ) :
    ∃ u ∈ B, u ∈ (A ⊓ B)ᗮ ∧ u - A.starProjection u = x := by
  obtain ⟨a, ha, b, hb, he⟩ := mem_sup.mp hx
  let D := A ⊓ B
  let u := b - D.starProjection b
  have hu : u - x ∈ A := by
    rw [← he, show u - (a + b) = -D.starProjection b - a by unfold u; abel]
    exact A.sub_mem (A.neg_mem (D.starProjection_apply_mem b).1) ha
  have e := starProjection_eq_self_iff.mpr hu
  rw [map_sub, (starProjection_apply_eq_zero_iff _).mpr hx', sub_zero] at e
  exact ⟨u, B.sub_mem hb (D.starProjection_apply_mem b).2, sub_starProjection_mem_orthogonal b,
    by rw [e, sub_sub_cancel]⟩

private theorem residual_bound {u x p q t c : ℝ}
    (hu : 0 < u) (hx : 0 ≤ x) (hp : 0 ≤ p) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (h1 : u ^ 2 = p ^ 2 + x ^ 2) (h2 : x ^ 2 = q ^ 2 + t ^ 2)
    (h3 : x ^ 2 ≤ q * u) (h4 : p ≤ c * u) : t ≤ c * x := by
  apply (sq_le_sq₀ ht (mul_nonneg hc hx)).mp
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hu)
  calc
    t ^ 2 * u ^ 2 = x ^ 2 * u ^ 2 - (q * u) ^ 2 := by
      rw [h2, add_mul, mul_pow, add_sub_cancel_left]
    _ ≤ x ^ 2 * u ^ 2 - (x ^ 2) ^ 2 :=
      sub_le_sub_left (pow_le_pow_left₀ (sq_nonneg _) h3 2) _
    _ = x ^ 2 * p ^ 2 := by rw [h1, mul_add, sq (x ^ 2), add_sub_cancel_right]
    _ ≤ x ^ 2 * (c * u) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp h4 2)
      (sq_nonneg _)
    _ = (c * x) ^ 2 * u ^ 2 := by rw [mul_pow, mul_pow, mul_left_comm, mul_assoc]

private theorem Angle.dual {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {A B : Submodule ℝ E} {c : ℝ} (h : Angle A B c) (hc : 0 ≤ c) :
    Angle Aᗮ Bᗮ c := by
  apply of_orth hc
  intro x hx hx' y hy _
  rw [inf_orthogonal, orthogonal_orthogonal] at hx'
  obtain ⟨u, hu, hu', ex⟩ := lift_vector hx' hx
  by_cases hz : u = 0
  · simp [hz] at ex
    simp [← ex]
  have he : ‖x‖ ^ 2 ≤ ‖B.starProjection x‖ * ‖u‖ := by
    refine le_trans (le_of_eq ?_) (real_inner_le_norm (B.starProjection x) u)
    rw [project_inner hu]
    have e := congrArg (fun z => ⟪x, z⟫_ℝ) ex
    simpa only [inner_sub_right, inner_left_of_mem_orthogonal (A.starProjection_apply_mem u) hx,
      sub_zero, real_inner_self_eq_norm_sq] using e.symm
  have pyth := A.norm_sq_eq_add_norm_sq_starProjection u
  rw [starProjection_orthogonal_val, ex] at pyth
  have bound := residual_bound (norm_pos_iff.mpr hz) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) hc pyth (B.norm_sq_eq_add_norm_sq_starProjection x) he
    (proj_bound hc h.symm hu hu')
  rw [← project_inner hy]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _))

private noncomputable def scale (a : ℝ) := (Real.sqrt (1 - a ^ 2))⁻¹

private theorem radicand_pos {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) : 0 < 1 - a ^ 2 :=
  sub_pos.mpr (((sq_lt_sq₀ ha zero_le_one).mpr ha').trans_eq (one_pow 2))

private theorem scale_sq {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (y : ℝ) :
    (scale a * y) ^ 2 - (a * (scale a * y)) ^ 2 = y ^ 2 := by
  have hp := radicand_pos ha ha'
  rw [mul_pow a, ← one_sub_mul, mul_pow, scale, inv_pow, Real.sq_sqrt hp.le,
    ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]

private theorem scale_le {a p x u : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hp : 0 ≤ p)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (he : u ^ 2 = p ^ 2 + x ^ 2) (hb : p ≤ a * u) :
    u ≤ scale a * x := by
  have h := radicand_pos ha ha'
  rw [scale, le_inv_mul_iff₀ (Real.sqrt_pos.mpr h)]
  rw [← sq_le_sq₀ (by positivity) hx, mul_pow, Real.sq_sqrt h.le, sub_mul, one_mul,
    ← mul_pow, sub_le_iff_le_add', he]
  exact add_le_add_left (pow_le_pow_left₀ hp hb 2) _

-- In a sum over a common subspace A, subtract the A-components r,s.
-- The B ∩ C correction survives as a projection of r in the error term.
private theorem lift_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {A D : Submodule ℝ E} {x y u v : E} (hx : x ∈ Aᗮ)
    (hxd : x ∈ Dᗮ) (hyd : y ∈ Dᗮ)
    (ex : u - A.starProjection u = x) (ey : v - A.starProjection v = y) :
    ⟪x, y⟫_ℝ = (⟪u, v⟫_ℝ - ⟪D.starProjection u, v⟫_ℝ) -
      ⟪A.starProjection u - D.starProjection (A.starProjection u), A.starProjection v⟫_ℝ := by
  have eD : D.starProjection u = D.starProjection (A.starProjection u) := by
    rw [← sub_eq_zero, ← map_sub, ex, (starProjection_apply_eq_zero_iff D).mpr hxd]
  have ev : ⟪D.starProjection u, v⟫_ℝ =
      ⟪D.starProjection (A.starProjection u), A.starProjection v⟫_ℝ := by
    rw [eD, ← sub_eq_zero, ← inner_sub_right, ey]
    exact inner_right_of_mem_orthogonal (D.starProjection_apply_mem _) hyd
  have exy : ⟪x, y⟫_ℝ = ⟪u, v⟫_ℝ - ⟪A.starProjection u, A.starProjection v⟫_ℝ := by
    have e := inner_left_of_mem_orthogonal (A.starProjection_apply_mem v) hx
    rw [← ey, inner_sub_right, e, sub_zero, ← ex, inner_sub_left,
      inner_starProjection_left_eq_right, ← project_inner (A.starProjection_apply_mem v)]
  rw [exy, ev, inner_sub_left, sub_sub_sub_cancel_right]

private theorem angle_sum {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {A B C : Submodule ℝ E} {a b e : ℝ}
    (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 ≤ b) (hb' : b < 1) (he : 0 ≤ e)
    (ba : Angle B A a) (ca : Angle C A b) (bc : Angle B C e) :
    Angle (A ⊔ B) (A ⊔ C) ((e + a * b) * scale a * scale b) := by
  have sa : 0 ≤ scale a := by unfold scale; positivity
  have sb : 0 ≤ scale b := by unfold scale; positivity
  apply of_orth (by positivity)
  intro x hx hx' y hy hy'
  have a_le : A ≤ (A ⊔ B) ⊓ (A ⊔ C) := le_inf le_sup_left le_sup_left
  have d_le : B ⊓ C ≤ (A ⊔ B) ⊓ (A ⊔ C) :=
    inf_le_inf le_sup_right le_sup_right
  have xa := orthogonal_le a_le hx'
  have ya := orthogonal_le a_le hy'
  obtain ⟨u, hu, hu', ex⟩ := lift_vector hx xa
  obtain ⟨v, hv, hv', ey⟩ := lift_vector hy ya
  have ra := proj_bound ha ba hu hu'
  have rb := proj_bound hb ca hv hv'
  have pu := A.norm_sq_eq_add_norm_sq_starProjection u
  have pv := A.norm_sq_eq_add_norm_sq_starProjection v
  rw [starProjection_orthogonal_val, ex] at pu
  rw [starProjection_orthogonal_val, ey] at pv
  have su := scale_le ha ha' (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) pu ra
  have sv := scale_le hb hb' (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) pv rb
  rw [lift_inner xa (orthogonal_le d_le hx') (orthogonal_le d_le hy') ex ey]
  refine (abs_sub _ _).trans ((add_le_add (bc u hu v hv) (abs_real_inner_le_norm _ _)).trans ?_)
  rw [← starProjection_orthogonal_val]
  calc
    _ ≤ e * ‖u‖ * ‖v‖ + (a * ‖u‖) * (b * ‖v‖) := by
      exact add_le_add_right (mul_le_mul ((norm_starProjection_apply_le _ _).trans ra)
        rb (norm_nonneg _) (by positivity)) _
    _ = (e + a * b) * (‖u‖ * ‖v‖) := by ring
    _ ≤ (e + a * b) * (scale a * ‖x‖ * (scale b * ‖y‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul su sv (norm_nonneg _) (by positivity)) (by positivity)
    _ = _ := by ring

private theorem angle_inf {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {A B C : Submodule ℝ E} {a b e : ℝ}
    (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 ≤ b) (hb' : b < 1) (he : 0 ≤ e)
    (ab : Angle A B a) (ac : Angle A C b) (bc : Angle B C e) :
    Angle (A ⊓ B) (A ⊓ C) ((e + a * b) * scale a * scale b) := by
  have h := angle_sum ha ha' hb hb' he (ab.symm.dual ha) (ac.symm.dual hb) (bc.dual he)
  have hc : 0 ≤ (e + a * b) * scale a * scale b := by unfold scale; positivity
  simpa only [← inf_orthogonal, orthogonal_orthogonal] using h.dual hc

-- The scalar comparison is only needed on nonnegative vectors (lengths).
-- Separating the pivot row is a Schur complement calculation.
private def Cap {m : ℕ} (s : Finset (Fin m)) (c : Fin m → Fin m → ℝ) (Γ : ℝ) : Prop :=
  ∀ x : Fin m → ℝ, (∀ j, 0 ≤ x j) →
    ∑ j ∈ s, ∑ k ∈ s, x j * c j k * x k ≤ Γ * ∑ j ∈ s, x j ^ 2

private def Control {m : ℕ} (s : Finset (Fin m)) (c : Fin m → Fin m → ℝ) (Γ : ℝ) : Prop :=
  (∀ j k, 0 ≤ c j k) ∧ (∀ j k, c j k = c k j) ∧ (∀ j, c j j = 0) ∧ Cap s c Γ

private theorem split_cap {m : ℕ} {s : Finset (Fin m)} {c : Fin m → Fin m → ℝ}
    {Γ : ℝ} (h : Control s c Γ) {i : Fin m} (hi : i ∈ s)
    (x : Fin m → ℝ) (hx : ∀ j, 0 ≤ x j) (u : ℝ) (hu : 0 ≤ u) :
    (∑ j ∈ s.erase i, ∑ k ∈ s.erase i, x j * c j k * x k) +
      2 * u * (∑ j ∈ s.erase i, c i j * x j) ≤
      Γ * (u ^ 2 + ∑ j ∈ s.erase i, x j ^ 2) := by
  obtain ⟨_, sym, diag, cap⟩ := h
  let t := s.erase i
  let z (j : Fin m) := if j = i then u else x j
  have zi : z i = u := ite_eq_left rfl
  have zt (j : Fin m) (hj : j ∈ t) : z j = x j := ite_eq_right (mem_erase.mp hj).1
  have row (j : Fin m) :
      (∑ k ∈ s, z j * c j k * z k) = z j * c j i * u + ∑ k ∈ t, z j * c j k * x k := by
    rw [← add_sum_erase _ _ hi, zi]
    exact congrArg (_ + ·) (sum_congr rfl fun k hk => by rw [zt k hk])
  have rz : (∑ j ∈ t, z j * c j i * u) = u * ∑ j ∈ t, c i j * x j := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun j hj => by rw [zt j hj, sym j i, mul_comm (x j), mul_comm u]
  have rr : (∑ j ∈ t, ∑ k ∈ t, z j * c j k * x k) =
      ∑ j ∈ t, ∑ k ∈ t, x j * c j k * x k :=
    sum_congr rfl fun j hj => by rw [zt j hj]
  have zz : (∑ j ∈ t, z j ^ 2) = ∑ j ∈ t, x j ^ 2 :=
    sum_congr rfl fun j hj => by rw [zt j hj]
  have b := cap z (fun j => by unfold z; split; exact hu; exact hx j)
  simp only [row] at b
  rw [← add_sum_erase _ _ hi, ← add_sum_erase s (fun j => z j ^ 2) hi, zi, diag,
    mul_zero, zero_mul, zero_add, sum_add_distrib, rz, rr, zz] at b
  have r : (∑ k ∈ t, u * c i k * x k) = u * ∑ k ∈ t, c i k * x k := by
    simp only [mul_assoc, Finset.mul_sum]
  rw [r] at b
  rw [two_mul, add_mul, add_comm, add_assoc]
  exact b

private theorem entry_lt {m : ℕ} {s : Finset (Fin m)} {c : Fin m → Fin m → ℝ}
    {Γ : ℝ} (h : Control s c Γ) (hΓ : Γ < 1) {i : Fin m} (hi : i ∈ s)
    {j : Fin m} (hj : j ∈ s.erase i) : c i j < 1 := by
  have b := split_cap h hi (fun k => if k = j then 1 else 0)
    (fun k => by split <;> simp) 1 zero_le_one
  simp [ite_mul, mul_ite, hj, h.2.2.1, ite_pow] at b
  exact lt_of_le_of_lt (by linarith only [b]) hΓ

private noncomputable def reduced {m : ℕ} (c : Fin m → Fin m → ℝ) (i j k : Fin m) : ℝ :=
  if j = k then 0 else (c j k + c i j * c i k) * scale (c i j) * scale (c i k)

private theorem reduced_sum {m : ℕ} {c : Fin m → Fin m → ℝ} (diag : ∀ j, c j j = 0)
    (i : Fin m) (t : Finset (Fin m)) (y : Fin m → ℝ) :
    let x (j : Fin m) := scale (c i j) * y j
    (∑ j ∈ t, ∑ k ∈ t, y j * reduced c i j k * y k) =
      (∑ j ∈ t, ∑ k ∈ t, x j * c j k * x k) +
      (∑ j ∈ t, c i j * x j) ^ 2 - ∑ j ∈ t, (c i j * x j) ^ 2 := by
  intro x
  rw [sq, Finset.sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have dh : (c i j * x j) ^ 2 = ∑ k ∈ t, if k = j then (c i k * x k) ^ 2 else 0 := by
    simp [hj]
  rw [Finset.mul_sum, ← sum_add_distrib, dh, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases he : k = j
  · subst k
    simp [reduced, diag, sq]
  simp only [reduced, ite_eq_right (Ne.symm he), ite_eq_right he, sub_zero, x]
  ring

private theorem schur {w u r z Γ : ℝ} (hg : Γ < 1) (hz : 0 ≤ z)
    (h : w + 2 * u * u ≤ Γ * (u ^ 2 + r)) :
    w + u ^ 2 - z ≤ Γ * (r - z) := by
  linarith only [h, mul_nonneg (sub_nonneg.mpr hg.le) (add_nonneg (sq_nonneg u) hz)]

private theorem control_reduced {m : ℕ} {s : Finset (Fin m)} {c : Fin m → Fin m → ℝ}
    {Γ : ℝ} (h : Control s c Γ) (hΓ : Γ < 1) {i : Fin m} (hi : i ∈ s) :
    Control (s.erase i) (reduced c i) Γ := by
  have nn := h.1
  refine ⟨?_, ?_, fun j => ite_eq_left rfl, ?_⟩
  · intro j k
    unfold reduced scale
    split
    · exact le_rfl
    exact mul_nonneg (mul_nonneg (add_nonneg (nn j k) (mul_nonneg (nn i j) (nn i k)))
      (inv_nonneg.mpr (Real.sqrt_nonneg _))) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  · intro j k
    by_cases e : j = k
    · rw [e]
    rw [reduced, reduced, ite_eq_right e, ite_eq_right (Ne.symm e),
      h.2.1 j k, mul_comm (c i j), mul_right_comm]
  intro y hy
  let x (j : Fin m) := scale (c i j) * y j
  have hx (j) : 0 ≤ x j := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hy _)
  let u := ∑ j ∈ s.erase i, c i j * x j
  have hu : 0 ≤ u := sum_nonneg fun j _ => mul_nonneg (nn _ _) (hx j)
  have b := split_cap h hi x hx u hu
  have he : (∑ j ∈ s.erase i, y j ^ 2) =
      (∑ j ∈ s.erase i, x j ^ 2) - ∑ j ∈ s.erase i, (c i j * x j) ^ 2 := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j hj => (scale_sq (nn i j) (entry_lt h hΓ hi hj) (y j)).symm
  rw [reduced_sum h.2.2.1, he]
  exact schur hΓ (sum_nonneg fun _ _ => sq_nonneg _) b

private def Angles {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    (s : Finset (Fin m)) (V : Fin m → Submodule ℝ E) (c : Fin m → Fin m → ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Angle (V i) (V j) (c i j)

private theorem angles_reduced {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    {s : Finset (Fin m)} {V : Fin m → Submodule ℝ E} {c : Fin m → Fin m → ℝ} {Γ : ℝ}
    (h : Control s c Γ) (hΓ : Γ < 1) (ha : Angles s V c) {i : Fin m} (hi : i ∈ s) :
    Angles (s.erase i) (fun j => V i ⊓ V j) (reduced c i) := by
  intro j hj k hk hjk
  rw [reduced, ite_eq_right hjk]
  obtain ⟨hji, hjs⟩ := mem_erase.mp hj
  obtain ⟨hki, hks⟩ := mem_erase.mp hk
  exact angle_inf (h.1 i j) (entry_lt h hΓ hi hj) (h.1 i k) (entry_lt h hΓ hi hk) (h.1 j k)
    (ha i hi j hjs hji.symm) (ha i hi k hks hki.symm) (ha j hjs k hks hjk)

private theorem pair_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {A B : Submodule ℝ E} {c : ℝ} (h : Angle A B c) (x y : E) :
    ⟪(A ⊓ B).starProjection x, (A ⊓ B).starProjection y⟫_ℝ ≤
      ⟪A.starProjection x, B.starProjection y⟫_ℝ +
      ‖A.starProjection x‖ * c * ‖B.starProjection y‖ := by
  let D := A ⊓ B
  have hD : ⟪D.starProjection (A.starProjection x), B.starProjection y⟫_ℝ =
      ⟪D.starProjection x, D.starProjection y⟫_ℝ := by
    rw [nested (show D ≤ A from inf_le_left), real_inner_comm,
      project_inner (show D.starProjection x ∈ B from (D.starProjection_apply_mem x).2),
      real_inner_comm (D.starProjection y), project_inner (D.starProjection_apply_mem x)]
  have b := (abs_le.mp (h _ (A.starProjection_apply_mem x) _ (B.starProjection_apply_mem y))).1
  rw [hD, mul_comm c] at b
  rw [le_sub_iff_add_le, neg_add_eq_sub, sub_le_iff_le_add] at b
  exact b

-- Use the same square expansion twice, first for an arbitrary tuple of
-- preimages, then for scalar multiples of a single preimage.
private theorem square_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    {s : Finset (Fin m)} {V : Fin m → Submodule ℝ E} {c : Fin m → Fin m → ℝ} {Γ : ℝ}
    (h : Control s c Γ) (ha : Angles s V c) (w : Fin m → E) :
    let v (j : Fin m) := (V j).starProjection (w j)
    (1 - Γ) * (∑ j ∈ s, ‖v j‖ ^ 2) +
      (∑ j ∈ s, ∑ k ∈ s.erase j, ⟪(V j ⊓ V k).starProjection (w j),
        (V j ⊓ V k).starProjection (w k)⟫_ℝ) ≤ ‖∑ j ∈ s, v j‖ ^ 2 := by
  intro v
  let f (j k : Fin m) := ⟪v j, v k⟫_ℝ + ‖v j‖ * c j k * ‖v k‖
  have row (j : Fin m) (hj : j ∈ s) :
      ‖v j‖ ^ 2 + (∑ k ∈ s.erase j, ⟪(V j ⊓ V k).starProjection (w j),
        (V j ⊓ V k).starProjection (w k)⟫_ℝ) ≤ ∑ k ∈ s, f j k := by
    rw [← add_sum_erase _ _ hj, show f j j = ‖v j‖ ^ 2 by
      simp only [f, h.2.2.1, mul_zero, zero_mul, add_zero, real_inner_self_eq_norm_sq]]
    exact add_le_add_right (sum_le_sum fun k hk =>
      pair_bound (ha j hj k (mem_erase.mp hk).2 (mem_erase.mp hk).1.symm) _ _) _
  have rows := sum_le_sum row
  simp only [f, sum_add_distrib] at rows
  have cap := h.2.2.2 (fun j => ‖v j‖) (fun j => norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum]
  rw [sub_mul, one_mul, sub_add_eq_add_sub, sub_le_iff_le_add]
  exact rows.trans (add_le_add_right cap _)

private noncomputable def action {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    (s : Finset (Fin m)) (V : Fin m → Submodule ℝ E) (p : Fin m → ℝ) : E →ₗ[ℝ] E :=
  ∑ j ∈ s, p j • (V j).starProjection.toLinearMap

private theorem action_apply {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    (s : Finset (Fin m)) (V : Fin m → Submodule ℝ E) (p : Fin m → ℝ) (u : E) :
    action s V p u = ∑ j ∈ s, p j • (V j).starProjection u := by
  simp only [action, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe]

private theorem action_form {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    (s : Finset (Fin m)) (V : Fin m → Submodule ℝ E) (p : Fin m → ℝ) (u : E) :
    ⟪u, action s V p u⟫_ℝ = ∑ j ∈ s, p j * ‖(V j).starProjection u‖ ^ 2 := by
  simp only [action_apply, inner_sum, real_inner_smul_right, project_sq]

private theorem action_nn {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    (s : Finset (Fin m)) (V : Fin m → Submodule ℝ E) {p : Fin m → ℝ}
    (hp : ∀ j, 0 < p j) (u : E) : 0 ≤ ⟪u, action s V p u⟫_ℝ := by
  rw [action_form]
  exact sum_nonneg fun j _ => mul_nonneg (hp j).le (sq_nonneg _)

private theorem onto {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    {s : Finset (Fin m)} {V : Fin m → Submodule ℝ E} {K : Submodule ℝ E}
    (sub : ∀ j ∈ s, V j ≤ K) {p : Fin m → ℝ} (hp : ∀ j, 0 < p j)
    (hk : ∀ x ∈ K, (∀ j ∈ s, (V j).starProjection x = 0) → x = 0)
    {x : E} (hx : x ∈ K) : ∃ u : E, action s V p u = x := by
  let H := action s V p
  have stable (u : E) (_ : u ∈ K) : H u ∈ K := by
    unfold H
    rw [action_apply]
    exact K.sum_mem fun j hj => K.smul_mem _ (sub j hj ((V j).starProjection_apply_mem u))
  have ker (u : E) (hu : u ∈ K) (hz : H u = 0) : u = 0 := by
    have he : ⟪u, action s V p u⟫_ℝ = 0 := by rw [hz, inner_zero_right]
    rw [action_form] at he
    apply hk _ hu
    intro j hj
    have e := (sum_eq_zero_iff_of_nonneg (fun k _ =>
      mul_nonneg (hp k).le (sq_nonneg _))).mp he j hj
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left (hp j).ne'))
  have inj : Function.Injective (H.restrict stable) := by
    intro a b hab
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply ker _ (K.sub_mem a.property b.property)
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val hab
  obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective inj ⟨x, hx⟩
  exact ⟨u, congrArg Subtype.val hu⟩

-- At a preimage H u = x, positivity on x - α u turns H² ≥ α H into H ≥ α.
private theorem transfer {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (H : E →ₗ[ℝ] E) (hs : ∀ x y, ⟪x, H y⟫_ℝ = ⟪H x, y⟫_ℝ)
    (hn : ∀ x, 0 ≤ ⟪x, H x⟫_ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hb : ∀ u, α * ⟪u, H u⟫_ℝ ≤ ‖H u‖ ^ 2)
    {x : E} (hx : ∃ u, H u = x) : α * ‖x‖ ^ 2 ≤ ⟪x, H x⟫_ℝ := by
  obtain ⟨u, rfl⟩ := hx
  have h := hn (H u - α • u)
  rw [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right, hs u (H u),
    real_inner_self_eq_norm_sq] at h
  linarith only [h, mul_le_mul_of_nonneg_left (hb u) hα]

private def Covers {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    (s : Finset (Fin m)) (V : Fin m → Submodule ℝ E) (p : Fin m → ℝ)
    (K : Submodule ℝ E) (d : ℝ) : Prop :=
  ∀ J ⊆ s, (∑ i ∈ s \ J, p i) < d →
    ∀ x ∈ K, (∀ j ∈ J, (V j).starProjection x = 0) → x = 0

-- If the surviving ranges span K, their intersections with Vᵢ span Vᵢ.
-- Represent x as a sum of their projections of one u. Subtract x in slot i.
-- All common terms in the resulting zero sum are squares or zero.
private theorem restrict_zero {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    {s J : Finset (Fin m)} {V : Fin m → Submodule ℝ E} {c : Fin m → Fin m → ℝ} {Γ : ℝ}
    (h : Control s c Γ) (hΓ : Γ < 1) (ha : Angles s V c)
    {i : Fin m} (hi : i ∈ s) (hJ : J ⊆ s.erase i)
    {x : E} (hx : x ∈ V i) (hz : ∀ j ∈ J, (V i ⊓ V j).starProjection x = 0)
    {u : E} (hu : ∑ j ∈ J, (V j).starProjection u = x) : x = 0 := by
  let w (j : Fin m) := if j = i then -x else if j ∈ J then u else 0
  let v (j : Fin m) := (V j).starProjection (w j)
  have vi : v i = -x := by simp [v, w, starProjection_eq_self_iff.mpr hx]
  have total : ∑ j ∈ s, v j = 0 := by
    have rest : ∑ j ∈ s.erase i, v j = ∑ j ∈ J, (V j).starProjection u := by
      have filt : (s.erase i).filter (· ∈ J) = J := by
        ext j
        exact mem_filter.trans (and_iff_right_of_imp fun hj => hJ hj)
      rw [← filt, sum_filter]
      refine sum_congr rfl fun j hj => ?_
      by_cases hm : j ∈ J <;> simp [v, w, (mem_erase.mp hj).1, hm]
    rw [← add_sum_erase _ _ hi, vi, rest, hu, neg_add_cancel]
  have pair (j k : Fin m) (hne : k ≠ j) :
      0 ≤ ⟪(V j ⊓ V k).starProjection (w j), (V j ⊓ V k).starProjection (w k)⟫_ℝ := by
    by_cases hj : j = i
    · subst j
      by_cases hk : k ∈ J <;> simp [w, hne, hk, hz k]
    by_cases hk : k = i
    · subst k
      by_cases hmem : j ∈ J
      · have h0 : (V j ⊓ V i).starProjection x = 0 := by
          rw [starProjection_apply_eq_zero_iff, inf_comm, ← starProjection_apply_eq_zero_iff]
          exact hz j hmem
        simp [w, h0]
      simp [w, hj, hmem]
    by_cases hj' : j ∈ J <;> by_cases hk' : k ∈ J <;>
      simp [w, hj, hk, hj', hk']
  have b := square_bound h ha w
  dsimp only at b
  unfold v at total
  rw [total, norm_zero, zero_pow (by decide : 2 ≠ 0)] at b
  have bn := (le_add_of_nonneg_right (sum_nonneg (fun j _ =>
    sum_nonneg fun k hk => pair j k (mem_erase.mp hk).1))).trans b
  have le : (∑ j ∈ s, ‖v j‖ ^ 2) ≤ 0 :=
    nonpos_of_mul_nonpos_right bn (sub_pos.mpr hΓ)
  have e := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
    (le.antisymm (sum_nonneg fun _ _ => sq_nonneg _)) i hi
  rw [vi, norm_neg] at e
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp e)

private theorem covers_reduced {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    {s : Finset (Fin m)} {V : Fin m → Submodule ℝ E} {c : Fin m → Fin m → ℝ}
    {K : Submodule ℝ E} {p : Fin m → ℝ} {Γ d : ℝ} (h : Control s c Γ) (hΓ : Γ < 1)
    (ha : Angles s V c) (sub : ∀ j ∈ s, V j ≤ K) (hc : Covers s V p K d)
    {i : Fin m} (hi : i ∈ s) :
    Covers (s.erase i) (fun j => V i ⊓ V j) p (V i) (d - p i) := by
  intro J hJ cost x hx hz
  have hJs : J ⊆ s := hJ.trans (erase_subset _ _)
  have hn : i ∉ J := fun hmem => notMem_erase i s (hJ hmem)
  have low : (∑ j ∈ s \ J, p j) < d := by
    have eq : (s \ J).erase i = s.erase i \ J := by
      ext k
      simp only [mem_erase, mem_sdiff, and_assoc]
    rw [← add_sum_erase _ _ (mem_sdiff.mpr ⟨hi, hn⟩), eq, add_comm]
    exact lt_sub_iff_add_lt.mp cost
  obtain ⟨u, hu⟩ := onto (fun j hj => sub j (hJs hj)) (p := fun _ => 1)
    (fun _ => zero_lt_one) (hc J hJs low) (sub i hi hx)
  simp only [action_apply, one_smul] at hu
  exact restrict_zero h hΓ ha hi hJ hx hz hu

private theorem layer {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    {s : Finset (Fin m)} {V : Fin m → Submodule ℝ E} {c : Fin m → Fin m → ℝ}
    {p : Fin m → ℝ} {Γ d : ℝ} (h : Control s c Γ) (ha : Angles s V c)
    (hp : ∀ i, 0 < p i)
    (ih : ∀ i ∈ s, ∀ x ∈ V i, (1 - Γ) * (d - p i) * ‖x‖ ^ 2 ≤
      ⟪x, action (s.erase i) (fun j => V i ⊓ V j) p x⟫_ℝ)
    (u : E) : (1 - Γ) * d * ⟪u, action s V p u⟫_ℝ ≤ ‖action s V p u‖ ^ 2 := by
  have b := square_bound h ha (fun i => p i • u)
  simp only [map_smul, real_inner_smul_left] at b
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at b
  rw [action_form, action_apply]
  refine le_trans ?_ b
  rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have r := ih i hi _ ((V i).starProjection_apply_mem u)
  rw [action_form] at r
  have ne (j : Fin m) := nested (show V i ⊓ V j ≤ V i from inf_le_left) u
  simp only [ne] at r
  rw [← Finset.mul_sum]
  calc
    _ = (1 - Γ) * (p i ^ 2 * ‖(V i).starProjection u‖ ^ 2) +
        p i * ((1 - Γ) * (d - p i) * ‖(V i).starProjection u‖ ^ 2) := by ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left r (hp i).le) _

-- Induct on the active set. The threshold on Vᵢ drops by exactly pᵢ,
-- while the same scalar cap Γ works for all remaining intersections.
private theorem lower {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    {s : Finset (Fin m)} {V : Fin m → Submodule ℝ E} {c : Fin m → Fin m → ℝ}
    {K : Submodule ℝ E} {p : Fin m → ℝ} {Γ d : ℝ} (hΓ : Γ < 1) (hp : ∀ i, 0 < p i)
    (h : Control s c Γ) (ha : Angles s V c) (sub : ∀ j ∈ s, V j ≤ K)
    (hc : Covers s V p K d) (x : E) (hx : x ∈ K) :
    (1 - Γ) * d * ‖x‖ ^ 2 ≤ ⟪x, action s V p x⟫_ℝ := by
  induction s using Finset.strongInductionOn generalizing V c K d x with
  | _ s ih =>
    rcases le_or_gt d 0 with hd | hd
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hΓ).le hd) (sq_nonneg _))
        (action_nn s V hp x)
    have sym (u v : E) : ⟪u, action s V p v⟫_ℝ = ⟪action s V p u, v⟫_ℝ := by
      simp only [action_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
        inner_starProjection_left_eq_right]
    apply transfer _ sym (action_nn s V hp) (mul_nonneg (sub_pos.mpr hΓ).le hd.le) _
      (onto sub hp (hc s (Subset.refl _) (by simpa using hd)) hx)
    apply layer h ha hp
    intro i hi y hy
    exact ih _ (erase_ssubset hi) (control_reduced h hΓ hi) (angles_reduced h hΓ ha hi)
      (fun _ _ => inf_le_left) (covers_reduced h hΓ ha sub hc hi) y hy

-- The input may be asymmetric and its diagonal need not vanish. On lengths
-- we may decrease entries, so each pair uses the better of its two bounds.
private theorem initial {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    {V : Fin m → Submodule ℝ E} {p : Fin m → ℝ} {c : Fin m → Fin m → ℝ} {Γ d : ℝ}
    (hp : ∀ j, 0 < p j) (hn : ∀ i j, 0 ≤ c i j)
    (ha : Angles univ V c) (hf : Cap univ c Γ) (hd : Covers univ V p ⊤ d) (x : E) :
    max (1 - Γ) 0 * d * ‖x‖ ^ 2 ≤ ⟪x, action univ V p x⟫_ℝ := by
  rcases lt_or_ge Γ 1 with hg | hg
  · rw [max_eq_left (sub_nonneg.mpr hg.le)]
    let b (i j : Fin m) := if i = j then 0 else min (c i j) (c j i)
    have h : Control univ b Γ := by
      refine ⟨fun i j => ?_, fun i j => ?_, fun _ => ite_eq_left rfl, ?_⟩
      · unfold b
        split
        · exact le_rfl
        exact le_min (hn _ _) (hn _ _)
      · simp only [b, @eq_comm _ i j, min_comm (c i j)]
      intro y hy
      refine le_trans ?_ (hf y hy)
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      apply mul_le_mul_of_nonneg_right _ (hy j)
      apply mul_le_mul_of_nonneg_left _ (hy i)
      unfold b
      split
      · exact hn _ _
      exact min_le_left _ _
    have ab : Angles univ V b := by
      intro i hi j hj ne
      rw [show b i j = min (c i j) (c j i) from ite_eq_right ne]
      rcases le_total (c i j) (c j i) with hle | hle
      · rw [min_eq_left hle]
        exact ha i hi j hj ne
      rw [min_eq_right hle]
      exact (ha j hj i hi ne.symm).symm
    exact lower hg hp h ab (fun _ _ => le_top) hd x trivial
  rw [max_eq_right (sub_nonpos.mpr hg), zero_mul, zero_mul]
  exact action_nn _ _ hp _

-- Regard a complex projector as a real orthogonal projection. Use the real
-- part of the inner product so the form agrees with energyOn.
private noncomputable def space {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) : Submodule ℝ (EuclideanSpace ℂ ι) :=
  LinearMap.range (P.toEuclideanLin.restrictScalars ℝ)

private theorem real_part {ι : Type} [Fintype ι] (x y : EuclideanSpace ℂ ι) :
    ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
  exact sum_congr rfl fun _ _ => rfl

private theorem as_proj {ι : Type} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hp : IsStarProjection P) (x : EuclideanSpace ℂ ι) :
    (space P).starProjection x = Matrix.toEuclideanCLM (𝕜 := ℂ) P x := by
  let T := P.toEuclideanLin.restrictScalars ℝ
  have ht : P.toEuclideanLin.IsSymmetricProjection := by
    exact ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection.mp
      (hp.map (Matrix.toEuclideanCLM (𝕜 := ℂ)))
  have hT : T.IsSymmetricProjection := by
    refine ⟨LinearMap.ext fun y => DFunLike.congr_fun ht.isIdempotentElem.eq y, ?_⟩
    intro x y
    rw [real_part, real_part]
    exact congrArg Complex.re (ht.isSymmetric x y)
  obtain ⟨_, he⟩ := LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hT
  exact (DFunLike.congr_fun he x).symm

private theorem len_sq {ι : Type} [Fintype ι] (v : ι → ℂ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 = (star v ⬝ᵥ v).re := by
  rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rfl

private theorem gram {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    energyOn (Aᴴ * A) v = ‖(WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℂ ι)‖ ^ 2 := by
  rw [len_sq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  rfl

-- Only the two range inclusions for Q are needed. On the perpendicular
-- of the common part its contribution to the inner product is zero.
private theorem matrix_angle {ι : Type} [Fintype ι] [DecidableEq ι]
    {P R Q : Matrix ι ι ℂ} (hp : IsStarProjection P) (hr : IsStarProjection R)
    (hpq : P * Q = Q) (hrq : R * Q = Q) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ v, energyOn ((P * R - Q)ᴴ * (P * R - Q)) v ≤ c ^ 2 * (star v ⬝ᵥ v).re) :
    Angle (space P) (space R) c := by
  apply of_orth hc
  intro x hx hx' y hy _
  let A := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
  let D := P * R - Q
  have bound : ‖A D y‖ ≤ c * ‖y‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)), mul_pow]
    have b := hb y.ofLp
    rw [gram, ← len_sq] at b
    exact b
  have mem (M : Matrix ι ι ℂ) (hm : IsStarProjection M) (he : M * Q = Q) :
      A Q y ∈ space M := by
    rw [← starProjection_eq_self_iff, as_proj hm]
    change (A M * A Q) y = A Q y
    rw [← map_mul, he]
  have hq : A Q y ∈ space P ⊓ space R := ⟨mem P hp hpq, mem R hr hrq⟩
  have id : ⟪x, A D y⟫_ℝ = ⟪x, y⟫_ℝ := by
    unfold D
    rw [map_sub, map_mul]
    change ⟪x, A P (A R y) - A Q y⟫_ℝ = ⟪x, y⟫_ℝ
    rw [inner_sub_right, inner_left_of_mem_orthogonal hq hx', sub_zero]
    rw [← as_proj hp, ← as_proj hr, starProjection_eq_self_iff.mpr hy,
      ← inner_starProjection_left_eq_right, starProjection_eq_self_iff.mpr hx]
  rw [← id, mul_comm c, mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left bound (norm_nonneg _))

private theorem matrix_form {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {P : Fin m → Matrix ι ι ℂ} (hp : ∀ j, IsStarProjection (P j)) (p : Fin m → ℝ)
    (v : ι → ℂ) :
    energyOn (∑ j, (p j : ℂ) • P j) v =
    ⟪WithLp.toLp 2 v, action univ (fun j => space (P j)) p (WithLp.toLp 2 v)⟫_ℝ := by
  have proj (j : Fin m) : energyOn (P j) v =
      ‖(space (P j)).starProjection (WithLp.toLp 2 v)‖ ^ 2 := by
    rw [as_proj (hp j), toEuclideanCLM_toLp, ← gram,
      show (P j)ᴴ = P j from (hp j).isSelfAdjoint,
      show P j * P j = P j from (hp j).isIdempotentElem]
  rw [action_form]
  simp only [energyOn, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul,
    Complex.re_sum, Complex.re_ofReal_mul]
  exact sum_congr rfl fun j _ => congrArg (p j * ·) (proj j)

private theorem upper {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    {V : Fin m → Submodule ℝ E} {p : Fin m → ℝ} (hp : ∀ j, 0 < p j)
    (F : Finset (Fin m)) {x : E} (hx : x ≠ 0) (hz : ∀ j ∉ F, (V j).starProjection x = 0) :
    ∃ y : E, ‖y‖ = 1 ∧ ⟪y, action univ V p y⟫_ℝ ≤ ∑ j ∈ F, p j := by
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hx
  refine ⟨y, hy, ?_⟩
  rw [action_form]
  have rest (j : Fin m) (_ : j ∈ univ) (hj : j ∉ F) :
      p j * ‖(V j).starProjection y‖ ^ 2 = 0 := by simp [y, hz j hj]
  rw [← sum_subset (subset_univ F) rest]
  refine sum_le_sum fun j _ => mul_le_of_le_one_right (hp j).le ?_
  have h := pow_le_pow_left₀ (norm_nonneg _) ((V j).norm_starProjection_apply_le y) 2
  rwa [hy, one_pow] at h

private theorem state {ι : Type} [Fintype ι] {y : EuclideanSpace ℂ ι}
    (hy : ‖y‖ = 1) : IsStateOn y.ofLp := by
  change star y.ofLp ⬝ᵥ y.ofLp = 1
  rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp, WithLp.toLp_ofLp,
    inner_self_eq_norm_sq_to_K, hy, RCLike.ofReal_one, one_pow]

end S169Aux

open S169Aux

theorem S169 : QPCP.Statement.S169 := by
  intro ι _ _ m P Q p c Γ d hp _ hpq hrq _ hpos hc hb hform hmin hwin
  let V (j : Fin m) := space (P j)
  have ha : Angles univ V c := fun i _ j _ hij =>
    matrix_angle (hp i) (hp j) (hpq i j) (hrq i j) (hc i j) (hb i j hij)
  have hd : Covers univ V p ⊤ d := by
    intro J _ cost x _ hx
    by_contra hn
    have hne : x.ofLp ≠ 0 := fun h => hn (congrArg (WithLp.toLp 2) h)
    apply (not_le.mpr cost) (hmin _ x.ofLp hne ?_)
    intro j hj
    have hz := hx j (by simpa using hj)
    unfold V at hz
    rw [as_proj (hp j)] at hz
    exact congrArg WithLp.ofLp hz
  dsimp only
  constructor
  · intro v
    rw [← len_sq, matrix_form hp]
    exact initial hpos hc ha (fun a _ => hform a) hd (WithLp.toLp 2 v)
  obtain ⟨F, he, v, hv, hz⟩ := hwin
  have hv' : (WithLp.toLp 2 v : EuclideanSpace ℂ ι) ≠ 0 :=
    fun h => hv (congrArg WithLp.ofLp h)
  have hz' (j : Fin m) (hj : j ∉ F) : (V j).starProjection (WithLp.toLp 2 v) = 0 := by
    unfold V
    rw [as_proj (hp j), toEuclideanCLM_toLp, hz j hj]
    rfl
  obtain ⟨y, hy, hy'⟩ := upper hpos F hv' hz'
  refine ⟨y.ofLp, state hy, ?_⟩
  rw [matrix_form hp, ← he]
  exact hy'

end QPCP.Proof
