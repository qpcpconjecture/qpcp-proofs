import QPCP.Statements

namespace QPCP.Proof

open Finset Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

-- Volume VI, Lemma 9.2. Combine the centered identity coordinate
-- with the nonidentity coefficients in a single Cauchy–Schwarz bound.
namespace S187Aux

private noncomputable def tensor {s : ℕ} (A : Fin s → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin s → Fin 2) (Fin s → Fin 2) ℂ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

private theorem tensor_trace {s : ℕ} (A : Fin s → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensor A).trace = ∏ i, (A i).trace :=
  (Fintype.prod_sum (fun i j => A i j j)).symm

private theorem tensor_mul {s : ℕ} (A B : Fin s → Matrix (Fin 2) (Fin 2) ℂ) :
    tensor A * tensor B = tensor (fun i => A i * B i) := by
  ext x y
  simp only [tensor, Matrix.mul_apply, of_apply, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => A i (x i) j * B i j (y i))).symm

private noncomputable def axis : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

-- Compute each coordinate on one arbitrary linear combination.
private theorem read_axis (c : Fin 4 → ℂ) (i : Fin 4) :
    (axis i * (∑ j, c j • (axis j)ᴴ)).trace = 2 * c i := by
  fin_cases i <;>
    simp [axis, trace_fin_two, Fin.sum_univ_succ, vecMul, dotProduct,
      conjTranspose_apply, Matrix.one_apply] <;>
    ring_nf
  rw [Complex.I_sq]
  ring

private theorem pair_axis (i j : Fin 4) :
    (axis i * (axis j)ᴴ).trace = if i = j then 2 else 0 := by
  simpa [Pi.single_apply, ite_smul] using read_axis (Pi.single j 1) i

private noncomputable def word {k : ℕ} (s : Fin k → Fin 4) := tensor (axis ∘ s)

private theorem word_zero (k : ℕ) : word (0 : Fin k → Fin 4) = 1 := by
  change tensor (fun _ : Fin k => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1
  ext x y
  by_cases h : x = y
  · subst y
    simp [tensor]
  rw [one_apply_ne h]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (one_apply_ne hi)

private theorem pair_word {k : ℕ} (s t : Fin k → Fin 4) :
    (word s * (word t)ᴴ).trace = if s = t then (2 : ℂ) ^ k else 0 := by
  have adj : (word t)ᴴ = tensor (fun i => (axis (t i))ᴴ) := by
    ext x y
    simp [word, tensor, conjTranspose_apply]
  rw [adj, word, tensor_mul, tensor_trace]
  simp only [Function.comp_apply, pair_axis]
  by_cases h : s = t
  · simp [h]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  rw [ite_eq_right h]
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

private noncomputable def coeff {k : ℕ} (h : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ)
    (s : Fin k → Fin 4) := (word s * h).trace / (2 : ℂ) ^ k

-- Trace orthogonality gives a left inverse. Equal dimensions give surjectivity.
private theorem expansion {k : ℕ} (h : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ) :
    h = ∑ s, coeff h s • (word s)ᴴ := by
  let L := Fintype.linearCombination ℂ (fun s : Fin k → Fin 4 => (word s)ᴴ)
  have inv : Function.LeftInverse coeff L := by
    intro v
    funext s
    simp [coeff, L, Fintype.linearCombination_apply, Matrix.mul_sum,
      trace_sum, pair_word, pow_ne_zero k (by norm_num : (2 : ℂ) ≠ 0)]
  have eq : Module.finrank ℂ ((Fin k → Fin 4) → ℂ) =
      Module.finrank ℂ (Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ) := by
    simp [Module.finrank_matrix, ← mul_pow]
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inv.injective
  obtain ⟨v, rfl⟩ := surj h
  change L v = L (coeff (L v))
  rw [inv v]

private theorem scale {k : ℕ} (h : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ)
    (s : Fin k → Fin 4) :
    (word s * h).trace = coeff h s * ((2 ^ k : ℝ) : ℂ) := by
  rw [coeff, Complex.ofReal_pow, Complex.ofReal_ofNat,
    div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num))]

-- Expand only the adjoint factor in the trace.
private theorem parseval {k : ℕ} (h : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ) :
    (hᴴ * h).trace.re = (∑ s, ‖coeff h s‖ ^ 2) * 2 ^ k := by
  have e : hᴴ = (∑ s, coeff h s • (word s)ᴴ)ᴴ :=
    congrArg Matrix.conjTranspose (expansion h)
  rw [e]
  simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_conjTranspose,
    Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul,
    scale, ← mul_assoc, Complex.star_def, Complex.conj_mul', ← Finset.sum_mul,
    ← Complex.ofReal_pow, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem variance {k : ℕ} {h : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ}
    (hp : h.PosSemidef) (hc : (1 - h).PosSemidef) :
    ∑ s, ‖coeff h s‖ ^ 2 ≤ (coeff h 0).re := by
  have he : 0 ≤ h * (1 - h) :=
    Commute.mul_nonneg hp.nonneg hc.nonneg ((Commute.one_right h).sub_right (Commute.refl h))
  rw [Matrix.mul_sub, Matrix.mul_one] at he
  have ht := (Complex.le_def.mp (nonneg_iff_posSemidef.mp he).trace_nonneg).1
  rw [Complex.zero_re, trace_sub, Complex.sub_re] at ht
  have hz := scale h 0
  rw [word_zero, Matrix.one_mul, mul_comm] at hz
  rw [hz, Complex.re_ofReal_mul, mul_comm (2 ^ k : ℝ)] at ht
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < 2 ^ k)
  rw [← parseval, hp.isHermitian.eq]
  exact sub_nonneg.mp ht

-- With 1/2 - a in the identity coordinate, the sum of squares is at
-- most 1/4. This also covers the case of zero qubits.
private theorem centered {k : ℕ} (f : (Fin k → Fin 4) → ℂ)
    (he : ∑ s, ‖f s‖ ^ 2 ≤ (f 0).re) :
    (∑ s ∈ univ.filter (fun s : Fin k → Fin 4 => s ≠ 0), ‖f s‖) - (f 0).re ≤
      ((2 : ℝ) ^ k - 1) / 2 := by
  let r := fun s => if s = 0 then 1 / 2 - (f 0).re else ‖f s‖
  have hsum : ∑ s, r s = (1 / 2 - (f 0).re) + ∑ s ∈ univ.filter (fun s => s ≠ 0), ‖f s‖ := by
    simp [r, sum_ite, filter_eq']
  have hs : ∑ s, r s ^ 2 ≤ 1 / 4 := by
    have e (s) : r s ^ 2 = ‖f s‖ ^ 2 +
        if s = 0 then (1 / 2 - (f 0).re) ^ 2 - ‖f 0‖ ^ 2 else 0 := by
      by_cases h : s = 0 <;> simp [r, h]
    simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    have h0 : (f 0).re ^ 2 ≤ ‖f 0‖ ^ 2 :=
      sub_nonneg.mp (by rw [Complex.sq_norm_sub_sq_re]; exact sq_nonneg _)
    linear_combination he + h0
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) r
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] at hcs
  have h : ∑ s, r s ≤ (2 : ℝ) ^ k / 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    refine hcs.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_)
    rw [div_pow, ← pow_mul, mul_comm k, pow_mul]
    norm_num
    ring
  rw [hsum] at h
  linarith only [h]

end S187Aux

open S187Aux

theorem S187 : QPCP.Statement.S187 := by
  intro k h hp hc X Y Z σ pauli coef a L
  exact max_le (div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by norm_num))
    (centered (coeff h) (variance hp hc))

end QPCP.Proof
