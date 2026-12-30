import QPCP.Statements

namespace QPCP.Proof

open Finset Matrix Real InnerProductGeometry
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

-- Continuation 20, Lemma 7.1. Apply AM–GM to the cosines and Jensen
-- to cosine itself. This includes right angles without taking logarithms.
namespace S195Aux

private theorem cosines {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc (-(π / 2)) (π / 2)) (hs : π ≤ ∑ i, a i) :
    ∏ i, cos (a i) ≤ cos (π / n) ^ n := by
  let w := fun _ : Fin n => (n : ℝ)⁻¹
  have hw : ∀ i ∈ univ, 0 ≤ w i := by intro i _; unfold w; positivity
  have h1 : ∑ i, w i = 1 := by simp [w, hn.ne']
  have hnn (i) : 0 ≤ cos (a i) := cos_nonneg_of_mem_Icc (ha i)
  have am := geom_mean_le_arith_mean_weighted univ w (fun i => cos (a i)) hw h1
    (fun i _ => hnn i)
  have je := strictConcaveOn_cos_Icc.concaveOn.le_map_sum hw h1 (fun i _ => ha i)
  simp only [smul_eq_mul] at je
  have low : π / n ≤ ∑ i, w i * a i := by
    unfold w
    rw [← Finset.mul_sum, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  have high : ∑ i, w i * a i ≤ π := by
    calc
      _ ≤ ∑ i, w i * π := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        ((ha i).2.trans (half_le_self pi_pos.le)) (hw i hi)
      _ = π := by rw [← Finset.sum_mul, h1, one_mul]
  have h := am.trans (je.trans (cos_le_cos_of_nonneg_of_le_pi (by positivity) high low))
  have hp := pow_le_pow_left₀ (prod_nonneg fun i _ => rpow_nonneg (hnn i) (w i)) h n
  rw [← prod_pow] at hp
  simpa only [w, fun i => Real.rpow_inv_natCast_pow (hnn i) hn.ne'] using hp

private noncomputable def vecR {ι : Type} [Fintype ι] (x : ι → ℂ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 x

private theorem dot {ι : Type} [Fintype ι] (x y : ι → ℂ) :
    inner ℝ (vecR x) (vecR y) = (star x ⬝ᵥ y).re := by
  rw [PiLp.inner_apply, dotProduct_comm, dotProduct, Complex.re_sum]
  exact sum_congr rfl fun _ _ => rfl

private theorem mass {ι : Type} [Fintype ι] (x : ι → ℂ) :
    (star x ⬝ᵥ x).re = ‖vecR x‖ ^ 2 := by rw [← dot, real_inner_self_eq_norm_sq]

private theorem local_bound {ι : Type} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ}
    (hp : B.PosSemidef) (hc : (1 - B).PosSemidef) (x : ι → ℂ) :
    ‖vecR (B *ᵥ x)‖ ^ 2 ≤ inner ℝ (vecR x) (vecR (B *ᵥ x)) := by
  have h : 0 ≤ B * (1 - B) :=
    Commute.mul_nonneg hp.nonneg hc.nonneg ((Commute.one_right B).sub_right (Commute.refl B))
  rw [Matrix.mul_sub, Matrix.mul_one] at h
  have e := (nonneg_iff_posSemidef.mp h).re_dotProduct_nonneg x
  rw [sub_mulVec, dotProduct_sub] at e
  rw [← mass, dot, star_mulVec, ← dotProduct_mulVec, hp.isHermitian.eq, mulVec_mulVec]
  exact sub_nonneg.mp e

-- Induct from the rightmost factor. A nonzero final output rules out
-- every zero intermediate vector and permits cancellation of each norm.
private theorem path {ι : Type} [Fintype ι] [DecidableEq ι]
    (l : List (Matrix ι ι ℂ)) (hl : ∀ B ∈ l, B.PosSemidef ∧ (1 - B).PosSemidef)
    (v : ι → ℂ) (h : l.prod *ᵥ v ≠ 0) :
    ∃ a : Fin l.length → ℝ, (∀ i, a i ∈ Set.Icc (-(π / 2)) (π / 2)) ∧
      angle (vecR v) (vecR (l.prod *ᵥ v)) ≤ ∑ i, a i ∧
      ‖vecR (l.prod *ᵥ v)‖ ≤ ‖vecR v‖ * ∏ i, cos (a i) := by
  induction l with
  | nil =>
    simp only [List.prod_nil, one_mulVec] at h ⊢
    have hv : vecR v ≠ 0 := by simpa [vecR] using h
    refine ⟨fun _ => 0, fun i => Fin.elim0 i, ?_, ?_⟩ <;> simp [angle_self hv]
  | cons B l ih =>
    rw [List.prod_cons, ← mulVec_mulVec] at h ⊢
    let x := l.prod *ᵥ v
    let y := B *ᵥ x
    have hx : x ≠ 0 := by
      intro he
      exact h (by change B *ᵥ x = 0; rw [he, mulVec_zero])
    have hy : 0 < ‖vecR y‖ := norm_pos_iff.mpr (by simpa [vecR, y, x] using h)
    obtain ⟨a, ha, hs, hn⟩ := ih (fun _ hb => hl _ (List.mem_cons_of_mem _ hb)) hx
    obtain ⟨hp, hc⟩ := hl B List.mem_cons_self
    have he : ‖vecR y‖ ^ 2 ≤ inner ℝ (vecR x) (vecR y) := local_bound hp hc x
    let θ := angle (vecR x) (vecR y)
    have ht : θ ∈ Set.Icc (-(π / 2)) (π / 2) := by
      refine ⟨(neg_nonpos.mpr (by positivity)).trans (angle_nonneg _ _), ?_⟩
      exact Real.arccos_le_pi_div_two.mpr
        (div_nonneg ((sq_nonneg _).trans he) (by positivity))
    have hstep : ‖vecR y‖ ≤ cos θ * ‖vecR x‖ := by
      rw [← cos_angle_mul_norm_mul_norm, ← mul_assoc, sq] at he
      exact le_of_mul_le_mul_right he hy
    rw [List.length_cons]
    refine ⟨Fin.cons θ a, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ht
      | succ i => simpa using ha i
    · rw [Fin.sum_univ_succ, Fin.cons_zero, add_comm]
      simp only [Fin.cons_succ]
      exact (angle_le_angle_add_angle _ (vecR x) _).trans (add_le_add hs le_rfl)
    · rw [Fin.prod_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      exact hstep.trans ((mul_le_mul_of_nonneg_left hn (cos_nonneg_of_mem_Icc ht)).trans_eq
        (mul_left_comm _ _ _))

-- A negative final inner product gives one extra acute angle,
-- between the initial vector and the negative of the final vector.
private theorem last_angle {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℕ} (x y : E) (a : Fin r → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc (-(π / 2)) (π / 2))
    (hs : angle x y ≤ ∑ i, a i) (hn : ‖y‖ ≤ ‖x‖ * ∏ i, cos (a i))
    (hneg : inner ℝ x y < 0) :
    -cos (π / (r + 1)) ^ (r + 1) * ‖x‖ ^ 2 ≤ inner ℝ x y := by
  let θ := angle x (-y)
  have ht : θ ∈ Set.Icc (-(π / 2)) (π / 2) := by
    refine ⟨(neg_nonpos.mpr (by positivity)).trans (angle_nonneg _ _), ?_⟩
    apply arccos_le_pi_div_two.mpr
    rw [inner_neg_right]
    exact div_nonneg (neg_nonneg.mpr hneg.le) (by positivity)
  let b : Fin (r + 1) → ℝ := Fin.cons θ a
  have hmem : ∀ i : Fin (r + 1), b i ∈ Set.Icc (-(π / 2)) (π / 2) := by
    intro i
    cases i using Fin.cases with
    | zero => exact ht
    | succ i => simpa [b] using ha i
  have total : π ≤ ∑ i, b i := by
    unfold b
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, θ, angle_neg_right]
    linarith only [hs]
  have hprod := cosines (Nat.succ_pos r) b hmem total
  unfold b at hprod
  rw [Fin.prod_univ_succ, Fin.cons_zero, Nat.cast_succ] at hprod
  simp only [Fin.cons_succ] at hprod
  have hc := cos_nonneg_of_mem_Icc ht
  rw [neg_mul, neg_le]
  calc
    _ = cos θ * (‖x‖ * ‖y‖) := by
      rw [← inner_neg_right, ← cos_angle_mul_norm_mul_norm, norm_neg]
    _ ≤ cos θ * (‖x‖ * (‖x‖ * ∏ i, cos (a i))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (norm_nonneg _)) hc
    _ = (cos θ * ∏ i, cos (a i)) * ‖x‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hprod (sq_nonneg _)

end S195Aux

open S195Aux

theorem S195 : QPCP.Statement.S195 := by
  intro ι _ _ r B hr hp hc Pr v
  let l := List.ofFn fun j : Fin r => B (Fin.rev j)
  have hl : ∀ A ∈ l, A.PosSemidef ∧ (1 - A).PosSemidef := by
    intro A ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact ⟨hp _, hc _⟩
  have c : 0 ≤ cos (π / (r + 1)) := by
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    exact cos_nonneg_of_mem_Icc ⟨le_trans (by linarith [pi_pos] : -(π / 2) ≤ 0)
      (by positivity), div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by linarith)⟩
  have lo : -cos (π / (r + 1)) ^ (r + 1) * ‖vecR v‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pow_nonneg c _)) (sq_nonneg _)
  rw [mass, energyOn, ← dot]
  by_cases hz : Pr *ᵥ v = 0
  · rw [hz, show vecR (0 : ι → ℂ) = 0 from rfl, inner_zero_right]
    exact ⟨lo, sq_nonneg _⟩
  obtain ⟨a, ha, hs, hn⟩ := path l hl v hz
  constructor
  · rcases lt_or_ge (inner ℝ (vecR v) (vecR (Pr *ᵥ v))) 0 with h | h
    · have e := last_angle _ _ a ha hs hn h
      rw [show l.length = r by simp [l]] at e
      exact e
    · exact lo.trans h
  · have hle : ∏ i, cos (a i) ≤ 1 :=
      prod_le_one₀ (fun i _ => cos_nonneg_of_mem_Icc (ha i)) (fun i _ => cos_le_one _)
    rw [sq, ← cos_angle_mul_norm_mul_norm]
    exact (mul_le_of_le_one_left (by positivity) (cos_le_one _)).trans
      (mul_le_mul_of_nonneg_left (hn.trans (mul_le_of_le_one_right (norm_nonneg _) hle))
        (norm_nonneg _))

end QPCP.Proof
