import QPCP.Statements

namespace QPCP.Proof

open Matrix Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

-- Continuation 18, Lemma 34.3. Put R = I - Q. Centering F controls RP,
-- and the trace condition lets us transfer this bound to I - (P + R).
namespace S194Aux

private theorem len_sq {n : ℕ} (x : Fin n → ℂ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin n))‖ ^ 2 = (star x ⬝ᵥ x).re := by
  rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rfl

private theorem bound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {r : ℝ}
    (h : ‖A‖ ≤ r) (x : Fin n → ℂ) :
    (star (A *ᵥ x) ⬝ᵥ (A *ᵥ x)).re ≤ r ^ 2 * (star x ⬝ᵥ x).re := by
  have b : ‖(WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℂ (Fin n))‖ ≤
      r * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin n))‖ :=
    (l2_opNorm_mulVec A (WithLp.toLp 2 x)).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [← len_sq, ← len_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) b 2

private theorem center {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} {a : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hn : 0 ≤ a) (he : A + B = a • (1 : Matrix (Fin n) (Fin n) ℂ)) :
    ‖A - B‖ ≤ a := by
  have sum : A + B = algebraMap ℝ _ a := by rw [Algebra.algebraMap_eq_smul_one]; exact he
  refine (CStarAlgebra.norm_sub_le_max_of_nonneg ha hb).trans (max_le ?_ ?_)
  · rw [CStarAlgebra.norm_le_iff_le_algebraMap A hn ha, ← sum]
    exact le_add_of_nonneg_right hb
  rw [CStarAlgebra.norm_le_iff_le_algebraMap B hn hb, ← sum]
  exact le_add_of_nonneg_left ha

private theorem short {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ} (hp : IsStarProjection P) :
    ‖P‖ ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg P hp.nonneg).mpr (sub_nonneg.mp hp.one_sub.nonneg)

private theorem product {n : ℕ} {F P R : Matrix (Fin n) (Fin n) ℂ} {m M : ℝ}
    (hm : 0 < m) (hle : m ≤ M) (hl : 0 ≤ F - m • (1 : Matrix (Fin n) (Fin n) ℂ))
    (hu : 0 ≤ M • (1 : Matrix (Fin n) (Fin n) ℂ) - F)
    (hp : IsStarProjection P) (hr : IsStarProjection R) (hz : R * (F * P) = 0) :
    ‖R * P‖ ≤ (M - m) / (M + m) := by
  let A := F - m • (1 : Matrix (Fin n) (Fin n) ℂ)
  let B := M • (1 : Matrix (Fin n) (Fin n) ℂ) - F
  have sum : A + B = (M - m) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    unfold A B
    rw [sub_smul]
    abel
  have c := center hl hu (sub_nonneg.mpr hle) sum
  have sandwich : R * ((A - B) * P) = -((M + m) • (R * P)) := by
    simp only [A, B, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, hz, add_smul]
    abel
  have pos := add_pos (hm.trans_le hle) hm
  rw [le_div_iff₀ pos, mul_comm, ← Real.norm_of_nonneg pos.le, ← norm_smul,
    ← norm_neg, ← sandwich]
  refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (short hr)).trans ?_)
  exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (short hp)).trans c)

private theorem trace_rank {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ} (hp : IsStarProjection P) :
    P.trace = (P.rank : ℂ) := by
  have hi : IsIdempotentElem P.toLin' := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, show P * P = P from hp.isIdempotentElem]
  rw [← Matrix.trace_toLin'_eq]
  exact ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hi).trace

private theorem fixed {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (ha : IsStarProjection A)
    {x : Fin n → ℂ} (hx : x ∈ LinearMap.range A.mulVecLin) : A *ᵥ x = x := by
  obtain ⟨u, rfl⟩ := hx
  change A *ᵥ (A *ᵥ u) = A *ᵥ u
  rw [mulVec_mulVec, show A * A = A from ha.isIdempotentElem]

private theorem disjoint_ranges {n : ℕ} {P R : Matrix (Fin n) (Fin n) ℂ}
    (hp : IsStarProjection P) (hr : IsStarProjection R) (h : ‖R * P‖ < 1) :
    Disjoint (LinearMap.range P.mulVecLin) (LinearMap.range R.mulVecLin) := by
  rw [Submodule.disjoint_def]
  intro x hx hy
  have he : (R * P) *ᵥ x = x := by rw [← mulVec_mulVec, fixed hp hx, fixed hr hy]
  have b := bound (A := R * P) le_rfl x
  rw [he, ← len_sq] at b
  by_contra hn
  have hz : (WithLp.toLp 2 x : EuclideanSpace ℂ (Fin n)) ≠ 0 :=
    fun e => hn (congrArg WithLp.ofLp e)
  have lt := ((sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr h).trans_eq (one_pow 2)
  exact (mul_lt_of_lt_one_left (sq_pos_of_pos (norm_pos_iff.mpr hz)) lt).not_ge b

-- A strict product bound gives disjoint ranges. The trace count makes
-- their sum the full space, hence C = P + R has no kernel.
private theorem trivial_kernel {n : ℕ} {P R : Matrix (Fin n) (Fin n) ℂ}
    (hp : IsStarProjection P) (hr : IsStarProjection R)
    (h : ‖R * P‖ < 1) (ht : P.trace + R.trace = (n : ℂ)) {x : Fin n → ℂ}
    (hx : (P + R) *ᵥ x = 0) : x = 0 := by
  let U := LinearMap.range P.mulVecLin
  let V := LinearMap.range R.mulVecLin
  have disj : Disjoint U V := disjoint_ranges hp hr h
  have span : U ⊔ V = ⊤ := by
    rw [trace_rank hp, trace_rank hr] at ht
    have dim : finrank ℂ U + finrank ℂ V = n := by
      change P.rank + R.rank = n
      exact_mod_cast ht
    apply Submodule.eq_top_of_finrank_eq
    have e := Submodule.finrank_sup_add_finrank_inf_eq U V
    rw [disjoint_iff.mp disj, finrank_bot, add_zero, dim] at e
    simpa only [finrank_pi, Fintype.card_fin] using e
  rw [add_mulVec] at hx
  have px : P *ᵥ x = 0 := by
    apply (Submodule.disjoint_def.mp disj) _ (show P *ᵥ x ∈ U from ⟨x, rfl⟩)
    rw [eq_neg_of_add_eq_zero_left hx]
    exact V.neg_mem ⟨x, rfl⟩
  have rx : R *ᵥ x = 0 := by rwa [px, zero_add] at hx
  have all : x ∈ U ⊔ V := by rw [span]; trivial
  obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, e⟩ := Submodule.mem_sup.mp all
  change P *ᵥ u + R *ᵥ v = x at e
  apply dotProduct_star_self_eq_zero.mp
  have hz : star (P *ᵥ u + R *ᵥ v) ⬝ᵥ x = 0 := by
    rw [star_add, add_dotProduct, star_mulVec, star_mulVec, ← dotProduct_mulVec,
      ← dotProduct_mulVec, show Pᴴ = P from hp.isSelfAdjoint, show Rᴴ = R from hr.isSelfAdjoint,
      px, rx, dotProduct_zero, dotProduct_zero, add_zero]
  rwa [e] at hz

private noncomputable def mass {n : ℕ} (x : Fin n → ℂ) := (star x ⬝ᵥ x).re

private theorem comp {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} {r : ℝ}
    (ha : IsStarProjection A) (hb : IsStarProjection B)
    (h : ‖A * B‖ ≤ r) (u : Fin n → ℂ) :
    mass (A *ᵥ ((1 - (A + B)) *ᵥ u)) ≤ r ^ 2 * mass (B *ᵥ u) := by
  have prod : A * (1 - (A + B)) = -(A * B) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_add, show A * A = A from ha.isIdempotentElem,
      sub_add_cancel_left]
  have step := bound h (B *ᵥ u)
  rw [mulVec_mulVec, Matrix.mul_assoc, show B * B = B from hb.isIdempotentElem] at step
  rw [mulVec_mulVec, prod, neg_mulVec, mass, star_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  exact step

private theorem mass_proj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (ha : IsStarProjection A) (u : Fin n → ℂ) : mass (A *ᵥ u) = energyOn A u := by
  rw [mass, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    show Aᴴ = A from ha.isSelfAdjoint, show A * A = A from ha.isIdempotentElem]
  rfl

-- Write x = S u where S² = P + R. Since I - S² commutes with S,
-- its norm on x reduces to the two product bounds on R u and P u.
private theorem transfer {n : ℕ} {P R : Matrix (Fin n) (Fin n) ℂ}
    (hp : IsStarProjection P) (hr : IsStarProjection R) (ht : P.trace + R.trace = (n : ℂ))
    {r : ℝ} (h1 : r < 1) (h : ‖R * P‖ ≤ r) (x : Fin n → ℂ) :
    mass ((1 - (P + R)) *ᵥ x) ≤ r ^ 2 * mass x := by
  have adj : ‖P * R‖ ≤ r := by
    rw [← l2_opNorm_conjTranspose, conjTranspose_mul, show Pᴴ = P from hp.isSelfAdjoint,
      show Rᴴ = R from hr.isSelfAdjoint]
    exact h
  let S := CFC.sqrt (P + R)
  have hs : S * S = P + R := CFC.sqrt_mul_sqrt_self _ (add_nonneg hp.nonneg hr.nonneg)
  have inj : Function.Injective S.mulVecLin := by
    intro a b hab
    apply sub_eq_zero.mp
    apply trivial_kernel hp hr (h.trans_lt h1) ht
    rw [← hs, ← mulVec_mulVec, mulVec_sub, show S *ᵥ a = S *ᵥ b from hab, sub_self, mulVec_zero]
  obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective inj x
  have decomp (v : Fin n → ℂ) : mass (S *ᵥ v) = mass (P *ᵥ v) + mass (R *ᵥ v) := by
    rw [mass_proj hp, mass_proj hr, mass, star_mulVec, ← dotProduct_mulVec,
      mulVec_mulVec, show Sᴴ = S from (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,
      hs, add_mulVec, dotProduct_add, Complex.add_re]
    rfl
  have commute : (1 - (P + R)) * S = S * (1 - (P + R)) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, ← hs, Matrix.mul_assoc]
  rw [← show S *ᵥ u = x from hu, mulVec_mulVec, commute, ← mulVec_mulVec,
    decomp, decomp, mul_add, add_comm (r ^ 2 * _)]
  have b := comp hr hp h u
  rw [add_comm R P] at b
  exact add_le_add (comp hp hr adj u) b

end S194Aux

open S194Aux

theorem S194 : QPCP.Statement.S194 := by
  intro n F P Q m M hm hle hl hu hp hq he htr x
  let R := 1 - Q
  have hr : IsStarProjection R := hq.one_sub
  have hz : R * (F * P) = 0 := by
    unfold R
    rw [Matrix.sub_mul, Matrix.one_mul, he, sub_self]
  rw [Complex.coe_smul] at hl hu
  have prod := product hm hle hl.nonneg hu.nonneg hp hr hz
  have tr : P.trace + R.trace = (n : ℂ) := by
    unfold R
    rw [trace_sub, htr, add_sub_cancel, trace_one, Fintype.card_fin]
  have pos := add_pos (hm.trans_le hle) hm
  have h1 : (M - m) / (M + m) < 1 :=
    (div_lt_one pos).mpr ((sub_lt_self M hm).trans (lt_add_of_pos_right M hm))
  have result := transfer hp hr tr h1 prod x
  rw [show 1 - (P + R) = Q - P by unfold R; abel] at result
  exact result

end QPCP.Proof
