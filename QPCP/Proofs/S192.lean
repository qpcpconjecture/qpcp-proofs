import QPCP.Statements

namespace QPCP.Proof

open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

-- Continuation 17, Lemma 7.1. Split off the first factor and charge the
-- displacement of its input to the same norm loss as its rejection.
namespace S192Aux

private noncomputable def len {n : ℕ} (x : Fin n → ℂ) :=
  ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin n))‖

private theorem len_sq {n : ℕ} (x : Fin n → ℂ) :
    len x ^ 2 = (star x ⬝ᵥ x).re := by
  unfold len
  rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rfl

private theorem gram {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    energyOn (Aᴴ * A) x = len (A *ᵥ x) ^ 2 := by
  rw [len_sq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  rfl

private theorem mono {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (h : A ≤ B) (x : Fin n → ℂ) :
    energyOn A x ≤ energyOn B x := by
  have b : 0 ≤ energyOn (B - A) x :=
    (Complex.le_def.mp ((Matrix.le_iff.mp h).dotProduct_mulVec_nonneg x)).1
  simpa only [energyOn, sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg] using b

private theorem contract {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (ha : 0 ≤ A) (ha' : A ≤ 1) (x : Fin n → ℂ) :
    len (A *ᵥ x) ^ 2 ≤ energyOn A x := by
  rw [← gram, ha.posSemidef.isHermitian.eq]
  exact mono (CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one ha
    ((CStarAlgebra.norm_le_one_iff_of_nonneg A ha).mpr ha')) x

private noncomputable def loss {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :=
  len x ^ 2 - len (A *ᵥ x) ^ 2

private theorem one_step {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (ha : 0 ≤ A) (ha' : A ≤ 1) (x : Fin n → ℂ) :
    len (x - A *ᵥ x) ^ 2 ≤ energyOn (1 - A) x ∧ energyOn (1 - A) x ≤ loss A x := by
  constructor
  · simpa only [sub_mulVec, one_mulVec] using
      contract (sub_nonneg.mpr ha') (sub_le_self 1 ha) x
  have he : energyOn (1 - A) x = len x ^ 2 - energyOn A x := by
    rw [len_sq, energyOn, sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re]
    rfl
  rw [he]
  exact sub_le_sub_left (contract ha ha' x) _

-- Two-term Cauchy-Schwarz, with k remaining steps.
private theorem combine {k a b r s : ℝ} (hk : 0 < k)
    (hr : r ^ 2 ≤ k * a) (hs : s ^ 2 ≤ b) :
    (r + s) ^ 2 ≤ (k + 1) * (a + b) := by
  apply le_of_mul_le_mul_left _ hk
  calc
    k * (r + s) ^ 2 ≤ k * (r + s) ^ 2 + (r - k * s) ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    _ = (k + 1) * (r ^ 2 + k * s ^ 2) := by ring
    _ ≤ (k + 1) * (k * a + k * b) := mul_le_mul_of_nonneg_left
      (add_le_add hr (mul_le_mul_of_nonneg_left hs hk.le)) (by positivity)
    _ = _ := by rw [← mul_add, mul_left_comm]

private theorem transport {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (ha : 0 ≤ A) (ha' : A ≤ 1) (x y : Fin n → ℂ)
    {k a b : ℝ} (hk : 0 < k) (hy : energyOn A y ≤ k * a)
    (hd : len (x - y) ^ 2 ≤ b) : energyOn A x ≤ (k + 1) * (a + b) := by
  let R := CFC.sqrt A
  have form (u : Fin n → ℂ) : energyOn A u = len (R *ᵥ u) ^ 2 := by
    rw [← gram, show Rᴴ = R from (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq,
      show R * R = A from CFC.sqrt_mul_sqrt_self A ha]
  have diff : energyOn A (x - y) ≤ b := by
    refine (mono ha' _).trans ?_
    rw [energyOn, one_mulVec, ← len_sq]
    exact hd
  have tri : len (R *ᵥ x) ≤ len (R *ᵥ y) + len (R *ᵥ (x - y)) := by
    have e : R *ᵥ y + R *ᵥ (x - y) = R *ᵥ x := by rw [← mulVec_add, add_sub_cancel]
    unfold len
    rw [← e, WithLp.toLp_add]
    exact norm_add_le _ _
  rw [form] at hy diff ⊢
  exact (pow_le_pow_left₀ (norm_nonneg _) tri 2).trans (combine hk hy diff)

-- Keep the accumulated loss nonnegative and bound each original test by
-- the length of the list times that loss. Reversal makes F 0 act first.
private theorem tests {n g : ℕ} (F : Fin g → Matrix (Fin n) (Fin n) ℂ)
    (hp : ∀ i, 0 ≤ F i) (hq : ∀ i, F i ≤ 1) (x : Fin n → ℂ) :
    let P := (List.ofFn F).reverse.prod
    0 ≤ loss P x ∧ ∀ i, energyOn (1 - F i) x ≤ g * loss P x := by
  induction g generalizing x with
  | zero =>
    simp [loss]
  | succ g ih =>
    let G (i : Fin g) := F i.succ
    let T := (List.ofFn G).reverse.prod
    let y := F 0 *ᵥ x
    obtain ⟨hd, he⟩ := one_step (hp 0) (hq 0) x
    have h0 := hd.trans he
    have hb : 0 ≤ loss (F 0) x := (sq_nonneg _).trans h0
    obtain ⟨ht, hm⟩ := ih G (fun i => hp i.succ) (fun i => hq i.succ) y
    have add : loss ((List.ofFn F).reverse.prod) x = loss T y + loss (F 0) x := by
      rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]
      change loss (T * F 0) x = _
      unfold loss
      unfold y
      rw [← mulVec_mulVec, add_comm (_ - _), sub_add_sub_cancel]
    dsimp only
    rw [add, Nat.cast_succ]
    refine ⟨add_nonneg ht hb, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero =>
      exact (he.trans (le_add_of_nonneg_left ht)).trans
        (le_mul_of_one_le_left (add_nonneg ht hb) (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    | succ i =>
      have hk : (0 : ℝ) < g := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
      exact transport (sub_nonneg.mpr (hq i.succ)) (sub_le_self _ (hp i.succ))
        x y hk (hm i) h0

end S192Aux

open S192Aux

theorem S192 : QPCP.Statement.S192 := by
  intro n g F v hg hp hq _ _ hb P x
  -- Sum the g test bounds and cancel the positive factor g.
  have lo : g * v * len x ^ 2 ≤ ∑ i, energyOn (1 - F i) x := by
    have e := mono (Matrix.le_iff.mpr hb) x
    simpa only [energyOn, smul_mulVec, one_mulVec, sum_mulVec, dotProduct_smul, dotProduct_sum,
      smul_eq_mul, Complex.re_ofReal_mul, Complex.re_sum, len_sq] using e
  have ht := (tests F (fun i => (hp i).nonneg) (fun i => Matrix.le_iff.mpr (hq i)) x).2
  have le : g * v * len x ^ 2 ≤ g * (g * loss P x) := by
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
      lo.trans (sum_le_sum fun i _ => ht i)
  have hpos : (0 : ℝ) < g := by exact_mod_cast (show 0 < g from hg)
  rw [mul_assoc] at le
  have d : v / g * len x ^ 2 ≤ loss P x := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos, mul_comm (loss P x)]
    exact le_of_mul_le_mul_left le hpos
  rw [← len_sq, ← len_sq, sub_mul, one_mul]
  exact le_sub_comm.mp d

end QPCP.Proof
