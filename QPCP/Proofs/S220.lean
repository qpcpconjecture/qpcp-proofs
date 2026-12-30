import QPCP.Statements

namespace QPCP.Proof

open Matrix Finset

-- Continuation 24, (97). Stack the projected vectors at one fixed input.
-- Normalizing each weight inside the sum also handles an empty list.
namespace S220Aux

private noncomputable def stack {ι : Type} [Fintype ι] {m : ℕ}
    (w : Fin m → ℝ) (P : Fin m → Matrix ι ι ℂ) (v : ι → ℂ) :
    PiLp 2 (fun _ : Fin m => EuclideanSpace ℂ ι) :=
  WithLp.toLp 2 fun i => Real.sqrt (w i / ∑ j, w j) • WithLp.toLp 2 (P i *ᵥ v)

private theorem gram {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    energyOn (Aᴴ * A) v = (star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)).re := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  rfl

private theorem stack_sq {ι : Type} [Fintype ι] {m : ℕ}
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) (P : Fin m → Matrix ι ι ℂ) (v : ι → ℂ) :
    ‖stack w P v‖ ^ 2 = (∑ i, w i * energyOn ((P i)ᴴ * P i) v) / ∑ i, w i := by
  have hW : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => (hw i).le
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [stack, PiLp.toLp_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt (div_nonneg (hw i).le hW), gram, div_mul_eq_mul_div]
  rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rfl

private theorem stack_energy {ι : Type} [Fintype ι] {m : ℕ} {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) {P : Fin m → Matrix ι ι ℂ} (hp : ∀ i, IsStarProjection (P i))
    (v : ι → ℂ) :
    Real.sqrt (energyOn (∑ i, (w i : ℂ) • P i) v / ∑ i, w i) = ‖stack w P v‖ := by
  have he (i : Fin m) : (P i)ᴴ * P i = P i := by
    rw [show (P i)ᴴ = P i from (hp i).isSelfAdjoint]
    exact (hp i).isIdempotentElem
  rw [← Real.sqrt_sq (norm_nonneg (stack w P v)), stack_sq hw]
  simp only [he, energyOn, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul,
    smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul]

private theorem displacement {ι : Type} [Fintype ι] {m : ℕ} {w σ : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) {P Q : Fin m → Matrix ι ι ℂ} {v : ι → ℂ} (hv : IsStateOn v)
    (hb : ∀ i, (star ((Q i - P i) *ᵥ v) ⬝ᵥ ((Q i - P i) *ᵥ v)).re ≤
      σ i ^ 2 * (star v ⬝ᵥ v).re) :
    |‖stack w Q v‖ - ‖stack w P v‖| ≤ Real.sqrt ((∑ i, w i * σ i ^ 2) / ∑ i, w i) := by
  have sub : stack w Q v - stack w P v = stack w (fun i => Q i - P i) v := by
    ext i : 1
    simp only [stack, PiLp.sub_apply, PiLp.toLp_apply, ← smul_sub, sub_mulVec]
    rfl
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [sub, ← Real.sqrt_sq (norm_nonneg _), stack_sq hw]
  apply Real.sqrt_le_sqrt
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_)
    (sum_nonneg fun i _ => (hw i).le)
  apply mul_le_mul_of_nonneg_left _ (hw i).le
  rw [gram]
  simpa only [show star v ⬝ᵥ v = 1 from hv, Complex.one_re, mul_one] using hb i

end S220Aux

open S220Aux

theorem S220 : QPCP.Statement.S220 := by
  intro ι _ _ m P Q w σ hp hq hw _ hb
  dsimp only
  constructor
  · intro v hv
    refine ⟨v, hv, ?_⟩
    rw [stack_energy hw hp, stack_energy hw hq, ← sub_le_iff_le_add']
    exact (abs_sub_le_iff.mp (displacement hw hv (fun i => hb i v))).2
  intro v hv
  refine ⟨v, hv, ?_⟩
  rw [stack_energy hw hq, stack_energy hw hp, ← sub_le_iff_le_add']
  exact (abs_sub_le_iff.mp (displacement hw hv (fun i => hb i v))).1

end QPCP.Proof
