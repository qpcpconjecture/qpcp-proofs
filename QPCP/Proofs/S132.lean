import QPCP.Statements

namespace QPCP.Proof

open Matrix Finset
open scoped MatrixOrder ComplexOrder

-- Discussion #366, comment 20657496, checked in #395. Keep the commuting
-- products in the square, and only charge the remaining terms to the angles.
namespace S132Aux

private noncomputable def len {ι : Type} [Fintype ι] (v : ι → ℂ) :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖

private theorem len_sq {ι : Type} [Fintype ι] (v : ι → ℂ) :
    len v ^ 2 = (star v ⬝ᵥ v).re := by
  unfold len
  rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rfl

private theorem gram {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    energyOn (Aᴴ * A) v = len (A *ᵥ v) ^ 2 := by
  rw [len_sq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  rfl

private theorem proj {ι : Type} [Fintype ι] {P : Matrix ι ι ℂ} (hp : IsStarProjection P)
    (v : ι → ℂ) : energyOn P v = len (P *ᵥ v) ^ 2 := by
  rw [← gram, show Pᴴ = P from hp.isSelfAdjoint, show P * P = P from hp.isIdempotentElem]

private theorem sand {ι : Type} [Fintype ι] (A H : Matrix ι ι ℂ) (v : ι → ℂ) :
    energyOn H (A *ᵥ v) = energyOn (Aᴴ * H * A) v := by
  unfold energyOn
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

private theorem form_sum {ι : Type} [Fintype ι] {J : Type} (s : Finset J)
    (P : J → Matrix ι ι ℂ) (v : ι → ℂ) :
    energyOn (∑ i ∈ s, P i) v = ∑ i ∈ s, energyOn (P i) v := by
  simp only [energyOn, sum_mulVec, dotProduct_sum, Complex.re_sum]

-- A positive operator with trivial kernel has a surjective square root.
-- Applying the square bound at a preimage avoids choosing a ground vector.
private theorem unsquare {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : 0 ≤ H) (hk : ∀ u : ι → ℂ, H *ᵥ u = 0 → u = 0)
    {a : ℝ} (hs : ∀ u, a * energyOn H u ≤ energyOn (H * H) u) (v : ι → ℂ) :
    a * (star v ⬝ᵥ v).re ≤ energyOn H v := by
  let R := CFC.sqrt H
  have hr : R * R = H := CFC.sqrt_mul_sqrt_self H hH
  have ha : Rᴴ = R := (CFC.sqrt_nonneg H).posSemidef.isHermitian.eq
  have inj : Function.Injective R.mulVecLin := by
    intro x y he
    apply sub_eq_zero.mp
    apply hk
    rw [← hr, ← mulVec_mulVec, mulVec_sub, show R *ᵥ x = R *ᵥ y from he, sub_self, mulVec_zero]
  obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective inj v
  have hconj : Rᴴ * H * R = H * H := by
    rw [ha, ← hr]
    simp only [Matrix.mul_assoc]
  rw [← show R *ᵥ u = v from hu, ← len_sq, ← gram, sand, hconj, ha, hr]
  exact hs u

-- Q is the common part. What remains is sandwiched between P and R,
-- so Cauchy-Schwarz costs the lengths of the two projected vectors.
private theorem angle {ι : Type} [Fintype ι] {P R Q : Matrix ι ι ℂ}
    (hp : IsStarProjection P) (hr : IsStarProjection R) (hq : IsStarProjection Q)
    (hpq : P * Q = Q) (hrq : R * Q = Q) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ w, energyOn ((P * R - Q)ᴴ * (P * R - Q)) w ≤ c ^ 2 * (star w ⬝ᵥ w).re)
    (v : ι → ℂ) : 0 ≤ energyOn (P * R) v + len (P *ᵥ v) * c * len (R *ᵥ v) := by
  let D := P * R - Q
  have hqr : Q * R = Q := by
    have e := congrArg Matrix.conjTranspose hrq
    rwa [conjTranspose_mul, show Qᴴ = Q from hq.isSelfAdjoint,
      show Rᴴ = R from hr.isSelfAdjoint] at e
  have hD : P * D * R = D := by
    unfold D
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, show P * P = P from hp.isIdempotentElem, hpq,
      Matrix.sub_mul, Matrix.mul_assoc, show R * R = R from hr.isIdempotentElem, hqr]
  have bound (w : ι → ℂ) : len (D *ᵥ w) ≤ c * len w := by
    rw [← sq_le_sq₀ (show 0 ≤ len (D *ᵥ w) from norm_nonneg _)
      (mul_nonneg hc (show 0 ≤ len w from norm_nonneg _)), mul_pow, ← gram, len_sq]
    exact hb w
  have hform : (star (P *ᵥ v) ⬝ᵥ (D *ᵥ (R *ᵥ v))).re = energyOn D v := by
    rw [star_mulVec, show Pᴴ = P from hp.isSelfAdjoint, ← dotProduct_mulVec,
      mulVec_mulVec, mulVec_mulVec, hD]
    rfl
  have hcs (x y : ι → ℂ) : |(star x ⬝ᵥ y).re| ≤ len x * len y := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp]
    exact norm_inner_le_norm _ _
  have h := (hcs (P *ᵥ v) (D *ᵥ (R *ᵥ v))).trans
    (mul_le_mul_of_nonneg_left (bound _) (show 0 ≤ len (P *ᵥ v) from norm_nonneg _))
  rw [hform, ← mul_assoc] at h
  have hsub : energyOn D v = energyOn (P * R) v - energyOn Q v := by
    simp only [D, energyOn, sub_mulVec, dotProduct_sub, Complex.sub_re]
  have hq0 : 0 ≤ energyOn Q v := (sq_nonneg _).trans_eq (proj hq v).symm
  exact neg_le_iff_add_nonneg.mp
    (((abs_le.mp h).1.trans_eq hsub).trans (sub_le_self _ hq0))

-- Restrict the quadratic form by extending the lengths by zero.
private theorem restricted {m : ℕ} {c : Fin m → Fin m → ℝ} {Γ : ℝ}
    (hc : ∀ x : Fin m → ℝ, ∑ i, ∑ j, x i * c i j * x j ≤ Γ * ∑ i, x i ^ 2)
    (s : Finset (Fin m)) (a : Fin m → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, a i * c i j * a j ≤ Γ * ∑ i ∈ s, a i ^ 2 := by
  let x (i : Fin m) := if i ∈ s then a i else 0
  have row (i : Fin m) : ∑ j, x i * c i j * x j =
      if i ∈ s then ∑ j ∈ s, a i * c i j * a j else 0 := by
    by_cases hi : i ∈ s <;> simp [x, hi, mul_ite]
  have sqx (i : Fin m) : x i ^ 2 = if i ∈ s then a i ^ 2 else 0 := by
    by_cases h : i ∈ s <;> simp [x, h]
  simpa only [row, sqx, sum_ite_mem_eq] using hc x

-- Sum one row of the square. The diagonal contributes Pᵢ and every
-- commuting projector outside Bᵢ contributes Pᵢ Pⱼ Pᵢ in full.
private theorem row_bound {ι : Type} [Fintype ι] {m : ℕ}
    (P : Fin m → Matrix ι ι ℂ) (hp : ∀ i, IsStarProjection (P i))
    (i : Fin m) (B D : Finset (Fin m)) (hi : i ∈ Dᶜ) (hB : i ∈ B)
    (hcomm : ∀ j ∉ B, P i * P j = P j * P i)
    (cost : Fin m → ℝ) (hc : ∀ j, 0 ≤ cost j) (v : ι → ℂ)
    (hb : ∀ j, i ≠ j → 0 ≤ energyOn (P i * P j) v + cost j) :
    energyOn (P i) v + energyOn (∑ j ∈ (D ∪ B)ᶜ, P j) (P i *ᵥ v) ≤
      (∑ j ∈ Dᶜ, energyOn (P i * P j) v) + ∑ j ∈ Dᶜ, cost j := by
  have hi2 : P i * P i = P i := (hp i).isIdempotentElem
  have point (j : Fin m) :
      (if j = i then energyOn (P i) v else 0) +
        (if j ∉ B then energyOn (P j) (P i *ᵥ v) else 0) ≤
      energyOn (P i * P j) v + cost j := by
    by_cases he : j = i
    · subst j
      simpa [hB, hi2] using le_add_of_nonneg_right (a := energyOn (P i) v) (hc i)
    rw [ite_eq_right he, zero_add]
    by_cases hj : j ∈ B
    · rw [ite_eq_right (not_not.mpr hj)]
      exact hb j (Ne.symm he)
    rw [ite_eq_left hj, sand, show (P i)ᴴ = P i from (hp i).isSelfAdjoint, Matrix.mul_assoc,
      ← hcomm j hj, ← Matrix.mul_assoc, hi2]
    exact le_add_of_nonneg_right (hc j)
  have result := sum_le_sum (s := Dᶜ) fun j _ => point j
  have keep : (Dᶜ.filter fun j => j ∉ B) = (D ∪ B)ᶜ := by ext; simp
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter] at result
  simpa only [filter_eq' _ i, ite_eq_left hi, sum_singleton, keep, form_sum] using result

-- Induct on the number of remaining deletion rounds. Keeping the original
-- ambient indices avoids reindexing either c or the intersection projectors.
private theorem rounds {ι : Type} [Fintype ι] [DecidableEq ι] {m d t : ℕ}
    (P : Fin m → Matrix ι ι ℂ) (hp : ∀ i, IsStarProjection (P i))
    (B : Fin m → Finset (Fin m)) (size : ∀ i, (B i).card ≤ d + 1)
    (hdel : ∀ D : Finset (Fin m), D.card < t → ∀ v : ι → ℂ,
      (∀ i ∉ D, P i *ᵥ v = 0) → v = 0)
    (γ : ℝ) (H : Finset (Fin m) → Matrix ι ι ℂ) (hH : ∀ D, H D = ∑ i ∈ Dᶜ, P i)
    (step : ∀ D v, γ * energyOn (H D) v +
      (∑ i ∈ Dᶜ, energyOn (H (D ∪ B i)) (P i *ᵥ v)) ≤ energyOn (H D * H D) v)
    (r : ℕ) (D : Finset (Fin m)) (cap : ∀ j < r, D.card + j * (d + 1) < t) (v : ι → ℂ) :
    γ * r * (star v ⬝ᵥ v).re ≤ energyOn (H D) v := by
  have total (S : Finset (Fin m)) (u : ι → ℂ) :
      energyOn (H S) u = ∑ i ∈ Sᶜ, len (P i *ᵥ u) ^ 2 := by
    rw [hH, form_sum]
    exact sum_congr rfl fun i _ => proj (hp i) _
  induction r generalizing D v with
  | zero =>
    rw [Nat.cast_zero, mul_zero, zero_mul, total]
    exact sum_nonneg fun _ _ => sq_nonneg _
  | succ r ih =>
    have hD : D.card < t := by simpa using cap 0 (Nat.succ_pos r)
    have hn : 0 ≤ H D := by
      rw [hH]
      exact sum_nonneg fun i _ => (hp i).nonneg
    have hk (u : ι → ℂ) (hu : H D *ᵥ u = 0) : u = 0 := by
      have h0 : energyOn (H D) u = 0 := by simp [energyOn, hu]
      rw [total] at h0
      apply hdel D hD u
      intro i hi
      have h := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0 i (mem_compl.mpr hi)
      have hz := norm_eq_zero.mp (sq_eq_zero_iff.mp h)
      exact congrArg WithLp.ofLp hz
    apply unsquare hn hk _ v
    intro u
    have nextStep (i : Fin m) (j : ℕ) (hj : j < r) :
        (D ∪ B i).card + j * (d + 1) < t := by
      have h := cap (j + 1) (Nat.succ_lt_succ hj)
      rw [Nat.succ_mul, add_comm (j * (d + 1)), ← add_assoc] at h
      exact lt_of_le_of_lt (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_left (size i) _)) _) h
    have rest := sum_le_sum (s := Dᶜ) fun i _ =>
      ih (D ∪ B i) (nextStep i) (P i *ᵥ u)
    simp only [← len_sq, ← Finset.mul_sum, ← total] at rest
    refine le_trans ?_ (step D u)
    rw [Nat.cast_succ, mul_add, mul_one, add_comm, add_mul]
    exact add_le_add_right rest _

end S132Aux

open S132Aux

theorem S132 : QPCP.Statement.S132 := by
  intro ι _ _ m d t P Q c Γ hp hq hpq hrq _ hdeg hc hb hform _ hdel v
  classical
  let B (i : Fin m) := insert i (univ.filter fun j => j ≠ i ∧ P i * P j ≠ P j * P i)
  have size (i : Fin m) : (B i).card ≤ d + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (hdeg i) 1)
  let H (D : Finset (Fin m)) := ∑ i ∈ Dᶜ, P i
  have step (D : Finset (Fin m)) (u : ι → ℂ) :
      (1 - Γ) * energyOn (H D) u +
      (∑ i ∈ Dᶜ, energyOn (H (D ∪ B i)) (P i *ᵥ u)) ≤ energyOn (H D * H D) u := by
    let a (i : Fin m) := len (P i *ᵥ u)
    have ha (i : Fin m) : 0 ≤ a i := norm_nonneg _
    have cost (i j : Fin m) : 0 ≤ a i * c i j * a j :=
      mul_nonneg (mul_nonneg (ha i) (hc i j)) (ha j)
    have comm (i j : Fin m) (hj : j ∉ B i) : P i * P j = P j * P i := by
      by_contra hne
      have ne : j ≠ i := by rintro rfl; exact hne rfl
      exact hj (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, ne, hne⟩))
    have rows := sum_le_sum (s := Dᶜ) fun i hi =>
      row_bound P hp i (B i) D hi (mem_insert_self _ _) (comm i)
        (fun j => a i * c i j * a j) (cost i) u fun j hij =>
          angle (hp i) (hp j) (hq i j) (hpq i j) (hrq i j) (hc i j) (hb i j hij) u
    rw [sum_add_distrib, sum_add_distrib] at rows
    have qbound := restricted hform Dᶜ a
    have total : ∑ i ∈ Dᶜ, energyOn (P i) u = ∑ i ∈ Dᶜ, a i ^ 2 :=
      sum_congr rfl fun i _ => proj (hp i) u
    rw [← total] at qbound
    unfold H
    rw [Matrix.sum_mul]
    simp only [Matrix.mul_sum, form_sum]
    simp only [form_sum] at rows
    rw [sub_mul, one_mul, sub_add_eq_add_sub, sub_le_iff_le_add]
    exact rows.trans (add_le_add_right qbound _)
  -- Below the ceiling, even deleting d+1 terms per round leaves fewer than t deleted.
  let r := ⌈(t : ℝ) / ((d : ℝ) + 1)⌉₊
  have cap (j : ℕ) (hj : j < r) : (∅ : Finset (Fin m)).card + j * (d + 1) < t := by
    rw [card_empty, zero_add]
    exact_mod_cast (lt_div_iff₀ (by positivity : (0 : ℝ) < d + 1)).mp (Nat.lt_ceil.mp hj)
  simpa only [H, compl_empty] using rounds P hp B size hdel (1 - Γ) H (fun _ => rfl)
    step r ∅ cap v

end QPCP.Proof
