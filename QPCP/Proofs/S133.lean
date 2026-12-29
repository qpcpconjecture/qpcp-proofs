import QPCP.Statements

namespace QPCP.Proof

open Matrix Finset MeasureTheory ProbabilityTheory Real

-- Discussion #389, comment 20652850, and the slice argument in #400,
-- comment 20691369. All single-block estimates are homogeneous in the input.
namespace S133Aux

-- Hoeffding's lemma at width 1/2, in the finite-sum convention of S133.
private theorem hoeffding {Z : Type} [Fintype Z] (p f : Z → ℝ) (d t : ℝ)
    (hp : ∀ z, 0 ≤ p z) (h1 : ∑ z, p z = 1) (hf : ∀ z, |f z - d| ≤ 1 / 4) :
    ∑ z, p z * exp (t * f z) ≤ exp (t ^ 2 / 32 + t * ∑ z, p z * f z) := by
  let : MeasurableSpace Z := ⊤
  let : MeasurableSingletonClass Z := ⟨fun _ => trivial⟩
  let μ := PMF.ofFintype (fun z => ENNReal.ofReal (p z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => hp z), h1, ENNReal.ofReal_one])
  have avg (u : Z → ℝ) : ∫ z, u z ∂μ.toMeasure = ∑ z, p z * u z := by
    rw [PMF.integral_eq_sum]
    simp only [μ, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp _), smul_eq_mul]
  have hI : ∀ᵐ z ∂μ.toMeasure, f z ∈ Set.Icc (d - 1 / 4) (d + 1 / 4) := by
    refine Filter.Eventually.of_forall fun z => ?_
    have h := abs_sub_le_iff.mp (hf z)
    exact ⟨sub_le_comm.mp h.2, sub_le_iff_le_add'.mp h.1⟩
  have h := (hasSubgaussianMGF_of_mem_Icc (measurable_of_finite f).aemeasurable hI).mgf_le t
  let a := ∫ z, f z ∂μ.toMeasure
  have hc : mgf (fun z => f z - a) μ.toMeasure t ≤ exp (t ^ 2 / 32) := by
    refine h.trans_eq ?_
    congr 1
    rw [show d + 1 / 4 - (d - 1 / 4) = 1 / 2 by ring]
    push_cast
    rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring
  calc
    _ = mgf f μ.toMeasure t := (avg _).symm
    _ = mgf (fun z => f z - a) μ.toMeasure t * exp (t * a) := by
      rw [← mgf_add_const]
      simp only [sub_add_cancel]
    _ ≤ exp (t ^ 2 / 32) * exp (t * a) := mul_le_mul_of_nonneg_right hc (exp_pos _).le
    _ = _ := by rw [← exp_add, show a = _ from avg f]

-- Normalize only a positive mass. Zero slices contribute zero.
private theorem block {Z : Type} [Fintype Z] (p f : Z → ℝ) (d g : ℝ)
    (hp : ∀ z, 0 ≤ p z) (hg : 0 < g) (hf : ∀ z, |f z - d| ≤ 1 / 4)
    (hm : ∑ z, p z * f z ≤ -(g / 3) * ∑ z, p z) :
    ∑ z, p z * exp (16 * g / 3 * f z) ≤ exp (-(8 * g ^ 2 / 9)) * ∑ z, p z := by
  let M := ∑ z, p z
  have hM : 0 ≤ M := sum_nonneg fun z _ => hp z
  rcases hM.eq_or_lt with h | h
  · have hz (z) := (sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp h.symm z (mem_univ z)
    simp [hz]
  have hunit : ∑ z, p z / M = 1 := by rw [← sum_div, div_self h.ne']
  have hbound := hoeffding (fun z => p z / M) f d (16 * g / 3)
    (fun z => div_nonneg (hp z) h.le) hunit hf
  have scaled (u : Z → ℝ) :
      ∑ z, p z / M * u z = (∑ z, p z * u z) / M := by
    rw [sum_div]
    exact sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
  rw [scaled (fun z => exp (16 * g / 3 * f z)), scaled f] at hbound
  apply (div_le_iff₀ h).mp
  refine hbound.trans (exp_le_exp.mpr ?_)
  have hmean : (∑ z, p z * f z) / M ≤ -(g / 3) := (div_le_iff₀ h).mpr hm
  calc
    _ ≤ (16 * g / 3) ^ 2 / 32 + 16 * g / 3 * (-(g / 3)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hmean (by positivity)) _
    _ = _ := by ring

private theorem mass {K : Type} [Fintype K] (v : K → ℂ) :
    ∑ k, ‖v k‖ ^ 2 = (star v ⬝ᵥ v).re := by
  have h := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 v : EuclideanSpace ℂ K)
  rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
  exact h.symm

private theorem iso_mass {Z K : Type} [Fintype Z] [Fintype K] [DecidableEq K]
    (J : Matrix Z K ℂ) (hJ : Jᴴ * J = 1) (v : K → ℂ) :
    ∑ z, ‖(J *ᵥ v) z‖ ^ 2 = (star v ⬝ᵥ v).re := by
  rw [mass, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hJ, one_mulVec]

private theorem sum_cons {A B : Type} [Fintype A] [AddCommMonoid B] {r : ℕ}
    (f : (Fin (r + 1) → A) → B) :
    ∑ x, f x = ∑ a, ∑ y : Fin r → A, f (Fin.cons a y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (r + 1) => A)).sum_comp f, Fintype.sum_prod_type]
  rfl

private noncomputable def encode {Z K : Type} [Fintype K] {r : ℕ} (J : Matrix Z K ℂ)
    (ψ : (Fin r → K) → ℂ) (z : Fin r → Z) :=
  ∑ k : Fin r → K, (∏ i, J (z i) (k i)) * ψ k

private theorem encode_cons {Z K : Type} [Fintype K] {r : ℕ} (J : Matrix Z K ℂ)
    (ψ : (Fin (r + 1) → K) → ℂ) (z : Z) (zs : Fin r → Z) :
    encode J ψ (Fin.cons z zs) =
      (J *ᵥ fun k => encode J (fun ks => ψ (Fin.cons k ks)) zs) z := by
  unfold encode
  rw [sum_cons]
  simp only [Matrix.mulVec, dotProduct, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    mul_assoc, Finset.mul_sum]

-- After fixing the last r outcomes, the first block is J applied to an
-- unnormalized vector. This is the only point where a block estimate is
-- needed. The input ψ on all r+1 blocks is arbitrary.
private theorem tensor_bound {Z K : Type} [Fintype Z] [Fintype K]
    (J : Matrix Z K ℂ) (w : Z → ℝ) (C : ℝ) (hw : ∀ z, 0 ≤ w z) (hC : 0 ≤ C)
    (one : ∀ v : K → ℂ, ∑ z, ‖(J *ᵥ v) z‖ ^ 2 * w z ≤ C * ∑ k, ‖v k‖ ^ 2)
    (r : ℕ) (ψ : (Fin r → K) → ℂ) :
    ∑ zs, ‖encode J ψ zs‖ ^ 2 * ∏ i, w (zs i) ≤ C ^ r * ∑ ks, ‖ψ ks‖ ^ 2 := by
  induction r with
  | zero => simp [encode]
  | succ r ih =>
    let slice (k : K) (ks : Fin r → K) := ψ (Fin.cons k ks)
    let v (zs : Fin r → Z) (k : K) := encode J (slice k) zs
    calc
      _ = ∑ zs : Fin r → Z, (∑ z, ‖(J *ᵥ v zs) z‖ ^ 2 * w z) * ∏ i, w (zs i) := by
        rw [sum_cons, sum_comm]
        simp only [encode_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
          Finset.sum_mul, mul_assoc, v, slice]
      _ ≤ ∑ zs : Fin r → Z, (C * ∑ k, ‖v zs k‖ ^ 2) * ∏ i, w (zs i) := by
        exact sum_le_sum fun zs _ =>
          mul_le_mul_of_nonneg_right (one (v zs)) (prod_nonneg fun i _ => hw _)
      _ = C * ∑ k, ∑ zs : Fin r → Z, ‖encode J (slice k) zs‖ ^ 2 * ∏ i, w (zs i) := by
        simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_mul, v]
        rw [sum_comm]
      _ ≤ C * ∑ k, C ^ r * ∑ ks, ‖slice k ks‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ih (slice k)) hC
      _ = _ := by
        rw [← Finset.mul_sum, ← mul_assoc, pow_succ', sum_cons (f := fun ks => ‖ψ ks‖ ^ 2)]

-- On the bad event the exponential weight is at least one.
private theorem tail {Z : Type} [Fintype Z] {r : ℕ} {g : ℝ} (hg : 0 < g)
    (p : (Fin r → Z) → ℝ) (hp : ∀ z, 0 ≤ p z) (f : Z → ℝ)
    (s : Finset (Fin r → Z)) (hs : ∀ z ∈ s, 0 ≤ ∑ i, f (z i))
    (h : ∑ z, p z * ∏ i, exp (16 * g / 3 * f (z i)) ≤ exp (-(8 * g ^ 2 / 9)) ^ r) :
    ∑ z ∈ s, p z ≤ exp (-(8 * r * g ^ 2 / 9)) := by
  calc
    _ ≤ ∑ z ∈ s, p z * ∏ i, exp (16 * g / 3 * f (z i)) := by
      refine sum_le_sum fun z hz => le_mul_of_one_le_right (hp z) ?_
      rw [← Real.exp_sum, ← Finset.mul_sum]
      exact Real.one_le_exp (mul_nonneg (by positivity) (hs z hz))
    _ ≤ exp (-(8 * g ^ 2 / 9)) ^ r :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ =>
        mul_nonneg (hp z) (prod_nonneg fun _ _ => (exp_pos _).le)).trans h
    _ = _ := by
      rw [← exp_nat_mul]
      congr 1
      ring

end S133Aux

open S133Aux

theorem S133 : QPCP.Statement.S133 := by
  intro Z K _ _ _ _ J b c g R hJ hb hg mean W S
  let t := 16 * g / 3
  let C := exp (-(8 * g ^ 2 / 9))
  let p (v : K → ℂ) (z : Z) := ‖(J *ᵥ v) z‖ ^ 2
  have total (v : K → ℂ) : ∑ z, p v z = (star v ⬝ᵥ v).re := iso_mass J hJ v
  constructor
  · -- NO: apply the homogeneous bound before summing over the other blocks.
    intro hno ψ hψ
    let f (z : Z) := 1 / 2 + g / 6 - b z
    have one (v : K → ℂ) : ∑ z, p v z * exp (t * f z) ≤ C * ∑ k, ‖v k‖ ^ 2 := by
      rw [mass, ← total]
      apply block (p v) f (1 / 2 + g / 6 - c) g (fun z => sq_nonneg _) hg
      · intro z
        unfold f
        rw [sub_sub_sub_cancel_left, abs_sub_comm]
        exact hb z
      · simp only [f, mul_sub, sum_sub_distrib, ← Finset.sum_mul, total]
        change _ - mean v ≤ _
        linarith only [hno v]
    refine tail hg (fun zs => ‖W ψ zs‖ ^ 2) (fun _ => sq_nonneg _) f _ ?_ ?_
    · intro zs hz
      unfold f
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact sub_nonneg.mpr (mem_filter.mp hz).2
    · have h := tensor_bound J (fun z => exp (t * f z)) C (fun _ => (exp_pos _).le)
        (exp_pos _).le one R ψ
      rw [mass, show star ψ ⬝ᵥ ψ = 1 from hψ, Complex.one_re, mul_one] at h
      exact h
  · -- YES: the specified product witness gives a product of scalar moments.
    intro v hv hyes
    let f (z : Z) := b z - (1 / 2 - g / 6)
    have unit : ∑ z, p v z = 1 := by rw [total, show star v ⬝ᵥ v = 1 from hv, Complex.one_re]
    have one : ∑ z, p v z * exp (t * f z) ≤ C := by
      have h := block (p v) f (c - (1 / 2 - g / 6)) g (fun z => sq_nonneg _) hg
      rw [unit, mul_one, mul_one] at h
      apply h
      · intro z
        unfold f
        rw [sub_sub_sub_cancel_right]
        exact hb z
      · simp only [f, mul_sub, sum_sub_distrib, ← Finset.sum_mul, unit, one_mul]
        change mean v - _ ≤ _
        linarith only [hyes]
    refine tail hg (fun zs => ∏ i, p v (zs i)) (fun _ => prod_nonneg fun _ _ => sq_nonneg _)
      f _ ?_ ?_
    · intro zs hz
      unfold f
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact sub_nonneg.mpr (mem_filter.mp hz).2
    · simp only [← prod_mul_distrib]
      rw [← Fintype.prod_sum (fun (_ : Fin R) z => p v z * exp (16 * g / 3 * f z)),
        prod_const, card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (sum_nonneg fun _ _ =>
        mul_nonneg (sq_nonneg _) (exp_pos _).le) one R

end QPCP.Proof
