import QPCP.Statements

namespace QPCP.Proof

open Finset Matrix
open scoped ComplexConjugate

-- Continuation 51, A03. The tensor families stay trace-dual.
-- Their common size is the full matrix dimension, so synthesis is onto.
namespace S138Aux

private theorem reconstruct {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (F D : J → Matrix I I ℂ) (dim : Fintype.card J = Fintype.card I * Fintype.card I)
    (pair : ∀ j l, (F j * D l).trace = if j = l then 1 else 0)
    (h : Matrix I I ℂ) : h = ∑ j, (h * D j).trace • F j := by
  let L := Fintype.linearCombination ℂ F
  let C := fun (A : Matrix I I ℂ) (l : J) => (A * D l).trace
  have inv : Function.LeftInverse C L := by
    intro v
    funext l
    simp [C, L, Fintype.linearCombination_apply, Matrix.sum_mul, Matrix.smul_mul,
      trace_sum, pair]
  have eq : Module.finrank ℂ (J → ℂ) = Module.finrank ℂ (Matrix I I ℂ) := by
    simp [Module.finrank_matrix, dim]
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inv.injective
  obtain ⟨v, rfl⟩ := surj h
  change L v = L (C (L v))
  rw [inv v]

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

private theorem tensor_reconstruct (F D : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (pair : ∀ j l, (F j * D l).trace = if j = l then 1 else 0)
    (s : ℕ) (h : Matrix (Fin s → Fin 2) (Fin s → Fin 2) ℂ) :
    h = ∑ z : Fin s → Fin 4, (h * tensor (D ∘ z)).trace • tensor (F ∘ z) := by
  refine reconstruct (fun z => tensor (F ∘ z)) (fun z => tensor (D ∘ z)) ?_ ?_ h
  · simp [← mul_pow]
  · intro j l
    rw [tensor_mul, tensor_trace]
    simp only [Function.comp_apply, pair]
    by_cases he : j = l
    · simp [he]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    rw [ite_eq_right he]
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

private noncomputable def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

private noncomputable def unitaryAt : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, pauli 0, pauli 1, pauli 2]

private noncomputable def signs : Fin 3 → Fin 4 → ℝ :=
  ![![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]]

private noncomputable def radius : Fin 3 → ℝ := ![2 / 3, 2 / 3, -1 / 3]

private noncomputable def spin (a : ℂ) (x : Fin 3 → ℂ) :=
  a • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ∑ i, x i • pauli i

private theorem eq_two {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  rw [eta_fin_two A, h00, h01, h10, h11, ← eta_fin_two B]

private theorem form (a : ℂ) (x : Fin 3 → ℂ) :
    spin a x = !![a + x 2, x 0 - x 1 * Complex.I; x 0 + x 1 * Complex.I, a - x 2] := by
  apply eq_two <;> simp [spin, pauli, Fin.sum_univ_succ, sub_eq_add_neg]

private theorem spin_trace (a : ℂ) (x : Fin 3 → ℂ) : (spin a x).trace = 2 * a := by
  rw [form, trace_fin_two_of]
  ring

private theorem spin_pair (x y : Fin 3 → ℂ) :
    (spin 1 x * spin 1 y).trace = 2 * (1 + ∑ i, x i * y i) := by
  rw [form, form, Matrix.mul_fin_two, trace_fin_two_of]
  rw [Fin.sum_univ_three]
  linear_combination -2 * x 1 * y 1 * Complex.I_sq

private theorem selfadjoint (j : Fin 4) : (unitaryAt j)ᴴ = unitaryAt j := by
  fin_cases j <;> apply eq_two <;> simp [unitaryAt, pauli, conjTranspose_apply]

-- Verify each conjugation once on arbitrary Pauli coordinates.
private theorem conjugate (j : Fin 4) (a : ℂ) (x : Fin 3 → ℂ) :
    unitaryAt j * spin a x * unitaryAt j =
      spin a (fun i => (signs i j : ℂ) * x i) := by
  rw [form, form]
  have hI (z : ℂ) : Complex.I * z * Complex.I = -z := by
    rw [mul_comm Complex.I, mul_assoc, Complex.I_mul_I, mul_neg_one]
  fin_cases j <;> simp [unitaryAt, pauli, signs, hI, sub_eq_add_neg] <;>
    constructor <;> ring

private theorem axis (i : Fin 3) (c : ℂ) : spin 0 (Pi.single i c) = c • pauli i := by
  simp [spin, Pi.single_apply, ite_smul]

private theorem sign_table (j : Fin 4) (i : Fin 3) :
    unitaryAt j * pauli i * unitaryAt j = (signs i j : ℂ) • pauli i := by
  have h := conjugate j 0 (Pi.single i 1)
  have e : (fun k => (signs k j : ℂ) * (Pi.single i 1 : Fin 3 → ℂ) k) =
      Pi.single i (signs i j : ℂ) := by
    funext k
    by_cases hk : k = i <;> simp [hk]
  rwa [axis, one_smul, e, axis] at h

private noncomputable def seed : Fin 2 → ℂ :=
  ![1 / (Real.sqrt 3 : ℂ), (1 + Complex.I) / (Real.sqrt 3 : ℂ)]

private noncomputable def rows : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of fun j k => (star seed ᵥ* unitaryAt j) k / (Real.sqrt 2 : ℂ)

private noncomputable def effect (j : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 4 : ℝ) : ℂ) • (1 + ∑ i, ((signs i j * radius i : ℝ) : ℂ) • pauli i)

private noncomputable def dual (j : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 + ∑ i, ((signs i j / radius i : ℝ) : ℂ) • pauli i)

private theorem seed_eq : vecMulVec seed (star seed) =
    (1 / 2 : ℂ) • spin 1 (fun i => (radius i : ℂ)) := by
  have h : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [form]
  apply eq_two <;> norm_num [vecMulVec, seed, radius, -one_div, div_mul_div_comm, h] <;> ring_nf
  simp [Complex.I_sq]
  ring

private theorem slice (V : Matrix (Fin 4) (Fin 2) ℂ) (j : Fin 4) :
    Vᴴ * Matrix.single j j (1 : ℂ) * V = vecMulVec (star (V j)) (V j) := by
  rw [single_eq_single_vecMulVec_single, mul_vecMulVec, vecMulVec_mul,
    mulVec_single_one, single_one_vecMul]
  rfl

private theorem compression (j : Fin 4) :
    rowsᴴ * Matrix.single j j (1 : ℂ) * rows = effect j := by
  have r : rows j = (Real.sqrt 2 : ℂ)⁻¹ • (star seed ᵥ* unitaryAt j) := by
    funext i
    rw [rows, of_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have c : star (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [slice, r, star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul, c, star_vecMul,
    star_star, selfadjoint, ← mul_vecMulVec, ← vecMulVec_mul, ← Matrix.mul_assoc, seed_eq,
    Matrix.mul_smul, Matrix.smul_mul, conjugate, smul_smul]
  norm_num [spin, effect]

-- The third sign is the product of the first two, which determine the label.
-- Thus the four-term pairing factors into two binary orthogonality identities.
private theorem hadamard (j l : Fin 4) :
    1 + ∑ i, signs i j * signs i l = if j = l then 4 else 0 := by
  have bits (k : Fin 4) : signs 2 k = signs 0 k * signs 1 k ∧
      signs 0 k ^ 2 = 1 ∧ signs 1 k ^ 2 = 1 ∧
      2 * (k.val : ℝ) = 3 - 2 * signs 0 k - signs 1 k := by
    fin_cases k <;> norm_num [signs]
  have ortho {a b : ℝ} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (h : a ≠ b) :
      1 + a * b = 0 := by
    apply (mul_eq_zero.mp (show (a - b) * (1 + a * b) = 0 by
      linear_combination b * ha - a * hb)).resolve_left (sub_ne_zero.mpr h)
  obtain ⟨tj, aj, bj, nj⟩ := bits j
  obtain ⟨tl, al, bl, nl⟩ := bits l
  rw [Fin.sum_univ_three, tj, tl, show
    1 + (signs 0 j * signs 0 l + signs 1 j * signs 1 l +
      signs 0 j * signs 1 j * (signs 0 l * signs 1 l)) =
    (1 + signs 0 j * signs 0 l) * (1 + signs 1 j * signs 1 l) by ring]
  split
  · subst l
    rw [← sq, ← sq, aj, bj]
    norm_num
  · next h =>
    by_cases ha : signs 0 j = signs 0 l
    · have hb : signs 1 j ≠ signs 1 l := by
        intro hb
        apply h
        apply Fin.ext
        exact_mod_cast (show (j.val : ℝ) = (l.val : ℝ) by linarith only [ha, hb, nj, nl])
      rw [ortho bj bl hb, mul_zero]
    · rw [ortho aj al ha, zero_mul]

private theorem dual_trace (j : Fin 4) : (dual j).trace = 1 := by
  have h := spin_trace 1 (fun i => ((signs i j / radius i : ℝ) : ℂ))
  rw [spin, one_smul] at h
  rw [dual, trace_smul, h, smul_eq_mul]
  norm_num

private theorem pairing (j l : Fin 4) :
    (effect j * dual l).trace = if j = l then 1 else 0 := by
  have h := spin_pair (fun i => ((signs i j * radius i : ℝ) : ℂ))
    (fun i => ((signs i l / radius i : ℝ) : ℂ))
  simp only [spin, one_smul] at h
  have cancel (i) : (signs i j * radius i) * (signs i l / radius i) = signs i j * signs i l := by
    have hr : radius i ≠ 0 := by fin_cases i <;> norm_num [radius]
    rw [mul_assoc, mul_div_cancel₀ _ hr]
  rw [effect, dual, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, h]
  simp only [← Complex.ofReal_mul, cancel, ← Complex.ofReal_sum, smul_eq_mul]
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, hadamard]
  split <;> norm_num

private theorem effect_sum : ∑ j, effect j = 1 := by
  simpa only [Matrix.one_mul, dual_trace, one_smul] using
    (reconstruct effect dual (by simp) pairing 1).symm

end S138Aux

open S138Aux

theorem S138 : QPCP.Statement.S138 := by
  unfold QPCP.Statement.S138
  intro X Y Z Us σ r sg u V F D proj FZ DZ
  have ep (j) : proj j = Matrix.single j j (1 : ℂ) := by
    ext a b
    simp [proj, Matrix.single_apply, eq_comm]
  have ef (j) : Vᴴ * proj j * V = F j := by
    rw [ep]
    exact compression j
  have total : ∑ j, F j = 1 := effect_sum
  refine ⟨sign_table, ef, total, pairing, ?_, ?_, tensor_reconstruct effect dual pairing⟩
  · have ht : ∑ j, proj j = 1 := by simp only [ep, Matrix.sum_single_one]
    calc
      Vᴴ * V = Vᴴ * (∑ j, proj j) * V := by rw [ht, Matrix.mul_one]
      _ = 1 := by simp only [Matrix.mul_sum, Matrix.sum_mul, ef, total]
  · intro s z
    change (tensor (dual ∘ z)).trace = 1
    simp only [tensor_trace, Function.comp_apply, dual_trace, prod_const_one]

end QPCP.Proof
