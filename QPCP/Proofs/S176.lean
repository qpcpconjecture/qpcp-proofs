import QPCP.Statements

namespace QPCP.Proof

open Matrix Finset
open scoped ComplexOrder MatrixOrder

-- Consolidated report, verifier analysis 25. The only exceptional
-- fibre of the triple average is the middle coordinate y = 0.
namespace S176Aux

private def proj {I : Type} [Fintype I] (P : Matrix I I ℂ) :=
  Pᴴ = P ∧ P * P = P

private noncomputable def avg {K I : Type} [Fintype K] (V : K → Matrix I I ℂ) :=
  ((Fintype.card K : ℂ)⁻¹) • ∑ a, V a

private theorem avg_fix {K I : Type} [Fintype K] [Nonempty K] [Fintype I]
    (V : K → Matrix I I ℂ) {P : Matrix I I ℂ} (h : ∀ a, V a * P = P) : avg V * P = P := by
  rw [avg, Matrix.smul_mul, Matrix.sum_mul]
  simp only [h, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  exact inv_smul_smul₀ (by exact_mod_cast Fintype.card_ne_zero (α := K)) _

private theorem avg_proj {K I : Type} [Fintype K] [Nonempty K] [Fintype I] [DecidableEq I]
    (V : K → Matrix I I ℂ) (hu : ∀ a, V a ∈ unitaryGroup I ℂ)
    (h : ∀ a, V a * avg V = avg V) : proj (avg V) := by
  have he : (avg V)ᴴ * avg V = avg V := by
    have e : (avg V)ᴴ = avg (fun a => (V a)ᴴ) := by
      simp [avg, conjTranspose_sum]
    rw [e]
    refine avg_fix _ fun a => ?_
    calc
      _ = (V a)ᴴ * (V a * avg V) := by rw [h]
      _ = _ := by rw [← Matrix.mul_assoc, show (V a)ᴴ * V a = 1 from (hu a).1, Matrix.one_mul]
  refine ⟨?_, avg_fix V h⟩
  have he' := congrArg Matrix.conjTranspose he
  rwa [conjTranspose_mul, conjTranspose_conjTranspose, he, eq_comm] at he'

private theorem subgroup {K I : Type} [Fintype K] [AddGroup K] [Fintype I] [DecidableEq I]
    (V : K → Matrix I I ℂ) (hu : ∀ a, V a ∈ unitaryGroup I ℂ)
    (hm : ∀ a b, V (a + b) = V a * V b) : proj (avg V) := by
  refine avg_proj V hu fun a => ?_
  unfold avg
  rw [Matrix.mul_smul, Matrix.mul_sum]
  exact congrArg (_ • ·) (Fintype.sum_equiv (Equiv.addLeft a) _ V (fun b => (hm a b).symm))

private def left {F : Type} [Field F] (g : F × F × F) : Equiv.Perm (F × F × F) where
  toFun h := (g.1 + h.1, g.2.1 + h.2.1, g.2.2 + h.2.2 + g.1 * h.2.1)
  invFun h := (h.1 - g.1, h.2.1 - g.2.1, h.2.2 - g.2.2 - g.1 * (h.2.1 - g.2.1))
  left_inv h := by ext <;> simp; ring
  right_inv h := by ext <;> simp; ring

private def rep {F I : Type} [Field F] [Fintype I] (U : F × F × F → Matrix I I ℂ) :=
  ∀ g h, U (left g h) = U g * U h

private theorem invariant {F I : Type} [Field F] [Fintype F] [Fintype I]
    {U : F × F × F → Matrix I I ℂ} (hm : rep U) (g : F × F × F) :
    U g * avg U = avg U := by
  unfold avg
  rw [Matrix.mul_smul, Matrix.mul_sum]
  exact congrArg (_ • ·) (Fintype.sum_equiv (left g) _ U (fun h => (hm g h).symm))

private noncomputable def A {F I : Type} [Zero F] (U : F × F × F → Matrix I I ℂ) :=
  fun a => U (a, 0, 0)

private noncomputable def B {F I : Type} [Zero F] (U : F × F × F → Matrix I I ℂ) :=
  fun a => U (0, a, 0)

private noncomputable def Z {F I : Type} [Zero F] (U : F × F × F → Matrix I I ℂ) :=
  fun a => U (0, 0, a)

private theorem central {F I : Type} [Field F] [Fintype F] [Fintype I]
    {U : F × F × F → Matrix I I ℂ} (hm : rep U) :
    avg (A U) * avg (Z U) = avg (Z U) * avg (A U) := by
  have he (x z : F) : A U x * Z U z = Z U z * A U x := by
    unfold A Z
    rw [← hm, ← hm]
    simp [left]
  simp only [avg, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sum, Matrix.sum_mul]
  simp only [he, ← Finset.smul_sum]
  rw [sum_comm]

private theorem fibre {F I : Type} [Field F] [Fintype F] [Fintype I]
    {U : F × F × F → Matrix I I ℂ} (hm : rep U) (b : F) :
    (∑ a, A U a) * B U b * (∑ c, A U c) = ∑ a : F, ∑ x : F, U (x, b, a * b) := by
  rw [Matrix.sum_mul, Matrix.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun c => ?_
  unfold A B
  rw [← hm, ← hm]
  simp [left]

private theorem raw {F I : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype I]
    {U : F × F × F → Matrix I I ℂ} (hm : rep U) :
    (∑ a, A U a) * (∑ b, B U b) * (∑ a, A U a) - (∑ g, U g) =
      (Fintype.card F : ℂ) • (∑ a, A U a) - (∑ a, A U a) * (∑ z, Z U z) := by
  let c := (∑ a, A U a)
  have he : (∑ g, U g) = ∑ y : F, ∑ z : F, ∑ x : F, U (x, y, z) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_comm
  have hc : c * (∑ b, B U b) = ∑ b, c * B U b := by rw [Matrix.mul_sum]
  unfold c at hc
  rw [he, hc, Matrix.sum_mul, ← sum_sub_distrib]
  rw [sum_eq_single_of_mem 0 (mem_univ _)]
  · rw [fibre hm]
    simp only [mul_zero, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
    have hz : ∑ z, ∑ x, U (x, 0, z) = (∑ a, A U a) * (∑ z, Z U z) := by
      rw [Matrix.mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [Matrix.sum_mul]
      refine sum_congr rfl fun x _ => ?_
      unfold A Z
      rw [← hm]
      simp [left]
    rw [hz]
    rfl
  intro y _ hy
  rw [fibre hm, sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.mulRight₀ y hy) _ _ fun a => rfl

private theorem triple {F I : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype I]
    {U : F × F × F → Matrix I I ℂ} (hm : rep U) :
    avg (A U) * avg (B U) * avg (A U) - avg U =
      (Fintype.card F : ℂ)⁻¹ • (avg (A U) - avg (A U) * avg (Z U)) := by
  have hn : (Fintype.card F : ℂ) ≠ 0 := by positivity
  have e := congrArg (fun M : Matrix I I ℂ => ((Fintype.card F : ℂ)⁻¹ ^ 3) • M) (raw hm)
  simp only [smul_sub, smul_smul] at e
  rw [show (Fintype.card F : ℂ)⁻¹ ^ 3 * ↑(Fintype.card F) = (Fintype.card F : ℂ)⁻¹ ^ 2 by
    field_simp] at e
  simp only [avg, Fintype.card_prod, Nat.cast_mul, mul_inv, Matrix.smul_mul, Matrix.mul_smul]
  convert e using 1 <;> module

private theorem reverse {I : Type} [Fintype I] {A P : Matrix I I ℂ}
    (ha : proj A) (hp : proj P) (h : A * P = P) : P * A = P := by
  have he := congrArg Matrix.conjTranspose h
  rwa [conjTranspose_mul, ha.1, hp.1] at he

private theorem complement {I : Type} [Fintype I] {A P : Matrix I I ℂ}
    (ha : proj A) (hp : proj P) (h : A * P = P) : proj (A - P) := by
  refine ⟨by rw [conjTranspose_sub, ha.1, hp.1], ?_⟩
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, ha.2, reverse ha hp h, h, hp.2,
    sub_self, sub_zero]

private theorem pos {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}
    (ha : proj A) : 0 ≤ A := by
  have h := (posSemidef_conjTranspose_mul_self A).nonneg
  rwa [ha.1, ha.2] at h

private theorem scale {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}
    {c : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ A) : 0 ≤ c • A :=
  ((nonneg_iff_posSemidef.mp ha).smul hc).nonneg

private theorem cancel {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}
    {c : ℝ} (hc : 0 < c) (ha : 0 ≤ c • A) : 0 ≤ A := by
  simpa only [inv_smul_smul₀ hc.ne'] using scale (inv_nonneg.mpr hc.le) ha

-- If F is supported on Q and F² ≤ c F, expand (cQ - F)².
private theorem from_sq {I : Type} [Fintype I] [DecidableEq I] {Q F : Matrix I I ℂ}
    (hq : proj Q) (hf : Fᴴ = F) (hl : Q * F = F) (hr : F * Q = F)
    {c : ℝ} (hc : 0 < c) (he : 0 ≤ c • F - F * F) : 0 ≤ c • Q - F := by
  have h := (posSemidef_conjTranspose_mul_self (c • Q - F)).nonneg
  rw [conjTranspose_sub, conjTranspose_smul, star_trivial, hq.1, hf,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, hq.2, hl, hr] at h
  apply cancel hc
  convert add_nonneg h he using 1
  module

private theorem contract {I : Type} [Fintype I] [DecidableEq I]
    {X Y : Matrix I I ℂ} (hx : proj X) (hy : proj Y)
    {c : ℝ} (hc : 0 < c) (h : 0 ≤ c ^ 2 • X - X * Y * X) (v : I → ℂ) :
    (star ((X * Y) *ᵥ v) ⬝ᵥ ((X * Y) *ᵥ v)).re ≤ c ^ 2 * (star v ⬝ᵥ v).re := by
  have h₁ := ((nonneg_iff_posSemidef.mp h).conjTranspose_mul_mul_same Y).nonneg
  rw [hy.1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] at h₁
  have h₂ : Y * (X * Y * X) * Y = Y * X * Y * (Y * X * Y) := by
    simp only [Matrix.mul_assoc, show Y * (Y * (X * Y)) = Y * (X * Y) by
      rw [← Matrix.mul_assoc, hy.2]]
  rw [h₂] at h₁
  have he : (Y * X * Y)ᴴ = Y * X * Y := by
    rw [conjTranspose_mul, conjTranspose_mul, hx.1, hy.1, Matrix.mul_assoc]
  have h₃ := from_sq (Q := 1) ⟨conjTranspose_one, Matrix.one_mul _⟩ he
    (Matrix.one_mul _) (Matrix.mul_one _) (sq_pos_of_pos hc) h₁
  have hv := (nonneg_iff_posSemidef.mp h₃).re_dotProduct_nonneg v
  rw [RCLike.re_to_complex, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, Complex.real_smul, Complex.sub_re, Complex.re_ofReal_mul, sub_nonneg] at hv
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_mul, hx.1, hy.1,
    Matrix.mul_assoc, ← Matrix.mul_assoc X, hx.2, ← Matrix.mul_assoc]
  exact hv

private theorem angle {I : Type} [Fintype I] [DecidableEq I] {X Y : Matrix I I ℂ}
    (hx : proj X) (hy : proj Y) {c : ℝ} (hc : 0 < c)
    (h : 0 ≤ c ^ 2 • X - X * Y * X) :
    0 ≤ (1 + c) • (X + Y) - (X + Y) * (X + Y) := by
  have h₁ := (posSemidef_conjTranspose_mul_self (Y * X - c • Y)).nonneg
  simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_smul, star_trivial,
    hx.1, hy.1, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc, hy.2, show Y * (Y * X) = Y * X by rw [← Matrix.mul_assoc, hy.2]] at h₁
  rw [← Matrix.mul_assoc X Y X] at h₁
  apply cancel hc
  convert add_nonneg h₁ h using 1
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hx.2, hy.2]
  module

private theorem comparison {I : Type} [Fintype I] [DecidableEq I]
    {L R Z P : Matrix I I ℂ} (hl : proj L) (hr : proj R) (hz : proj Z) (hp : proj P)
    (hlp : L * P = P) (hrp : R * P = P) (hzp : Z * P = P) (hlz : L * Z = Z * L)
    {c : ℝ} (hc : 0 < c) (ht : L * R * L - P = c ^ 2 • (L - L * Z)) :
    (∀ v : I → ℂ, (star ((L * R - P) *ᵥ v) ⬝ᵥ ((L * R - P) *ᵥ v)).re ≤
      c ^ 2 * (star v ⬝ᵥ v).re) ∧
    (((1 / 8 : ℝ) : ℂ) • ((1 - L) + (1 - R)) -
      (((1 - c) / 8 : ℝ) : ℂ) • (1 - P)).PosSemidef := by
  have hx := complement hl hp hlp
  have hy := complement hr hp hrp
  have hq := complement (show proj (1 : Matrix I I ℂ) from
    ⟨conjTranspose_one, Matrix.one_mul _⟩) hp (Matrix.one_mul _)
  have hxy : (L - P) * (R - P) = L * R - P := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hlp, reverse hr hp hrp,
      hp.2, sub_self, sub_zero]
  have h₀ : proj (L * Z) := by
    refine ⟨by rw [conjTranspose_mul, hz.1, hl.1, hlz], ?_⟩
    rw [← Matrix.mul_assoc, Matrix.mul_assoc L Z L, ← hlz, ← Matrix.mul_assoc L,
      hl.2, Matrix.mul_assoc, hz.2]
  have hn := pos (complement h₀ hp (by rw [Matrix.mul_assoc, hzp, hlp]))
  have hs : 0 ≤ c ^ 2 • (L - P) - (L - P) * (R - P) * (L - P) := by
    rw [hxy, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc L R P, hrp,
      hlp, hp.2, sub_self, sub_zero, reverse hl hp hlp, ht, ← smul_sub,
      sub_sub_sub_cancel_left]
    exact scale (sq_nonneg _) hn
  refine ⟨by rw [← hxy]; exact contract hx hy hc hs, ?_⟩
  have h₁ : (1 - P) * (L - P + (R - P)) = L - P + (R - P) := by
    simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      reverse hl hp hlp, reverse hr hp hrp, hp.2, sub_self, sub_zero]
  have h₂ : (L - P + (R - P)) * (1 - P) = L - P + (R - P) := by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      hlp, hrp, hp.2, sub_self, add_zero, sub_zero]
  have he := from_sq (F := L - P + (R - P)) hq (by rw [conjTranspose_add, hx.1, hy.1]) h₁ h₂
    (show 0 < 1 + c by positivity) (angle hx hy hc hs)
  apply nonneg_iff_posSemidef.mp
  rw [← RCLike.ofReal_eq_complex_ofReal, ← RCLike.real_smul_eq_coe_smul,
    ← RCLike.real_smul_eq_coe_smul]
  convert scale (by norm_num : (0 : ℝ) ≤ 1 / 8) he using 1
  module

end S176Aux

open S176Aux

theorem S176 : QPCP.Statement.S176 := by
  intro F _ _ _ d N U _ _ hu _ hm b PA PB PZ P γ
  have hrep : rep U := hm
  have hA : proj (avg (A U)) := by
    refine subgroup _ (fun a => hu (a, 0, 0)) fun a b => ?_
    unfold A
    rw [← hrep]
    simp [left]
  have hB : proj (avg (B U)) := by
    refine subgroup _ (fun a => hu (0, a, 0)) fun a b => ?_
    unfold B
    rw [← hrep]
    simp [left]
  have hZ : proj (avg (Z U)) := by
    refine subgroup _ (fun a => hu (0, 0, a)) fun a b => ?_
    unfold Z
    rw [← hrep]
    simp [left]
  have hP := avg_proj U hu (invariant hrep)
  have he : ((1 / b : ℝ) : ℂ) = (Fintype.card F : ℂ)⁻¹ := by simp [b, one_div]
  have ea : PA = avg (A U) := by unfold PA; rw [he]; rfl
  have eb : PB = avg (B U) := by unfold PB; rw [he]; rfl
  have ez : PZ = avg (Z U) := by unfold PZ; rw [he]; rfl
  have ep : P = avg U := by
    simp only [P, b, avg, Fintype.card_prod, Nat.cast_mul]
    push_cast
    rw [one_div, pow_succ, sq, mul_assoc]
  rw [ea, eb, ez, ep]
  have hb : 2 ≤ b := by
    unfold b
    exact_mod_cast (show 2 ≤ Fintype.card F from Fintype.one_lt_card)
  have hsq : (1 / Real.sqrt b) ^ 2 = 1 / b := by
    rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
  have hs : 4 / 3 ≤ Real.sqrt b := Real.le_sqrt_of_sq_le (by linarith)
  have hpos : 0 < Real.sqrt b := by linarith only [hs]
  have htr := triple hrep
  rw [← he, ← RCLike.ofReal_eq_complex_ofReal, ← RCLike.real_smul_eq_coe_smul, ← hsq] at htr
  have h := comparison hA hB hZ hP
    (avg_fix _ fun a => invariant hrep (a, 0, 0))
    (avg_fix _ fun a => invariant hrep (0, a, 0))
    (avg_fix _ fun a => invariant hrep (0, 0, a)) (central hrep)
    (by positivity : 0 < 1 / Real.sqrt b) htr
  rw [hsq] at h
  refine ⟨by rw [he]; exact triple hrep, h.1, h.2, ?_⟩
  have hc : 1 / Real.sqrt b ≤ 3 / 4 := (div_le_iff₀ hpos).mpr (by linarith only [hs])
  unfold γ
  linarith only [hc]

end QPCP.Proof
