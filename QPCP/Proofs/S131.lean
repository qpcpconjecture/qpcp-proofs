import QPCP.Statements

namespace QPCP.Proof

open Matrix Finset

-- The minimum-distance subcube argument of Discussion #377, comment 20650365.
namespace S131Aux

private noncomputable def letters (g s : ℝ) : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![1, !![(1 - g) / 2, s / 2; s / 2, (1 + g) / 2],
       !![(1 - g) / 2, -s / 2; -s / 2, (1 + g) / 2]]

private noncomputable def word {q : ℕ} (g s : ℝ) (w : Fin q → Fin 3) :
    Matrix (Config q) (Config q) ℝ :=
  Matrix.of fun x y => ∏ i, letters g s (w i) (x i) (y i)

private noncomputable def space {q : ℕ} (g s : ℝ) (V : Matrix (Config q) (Fin 2) ℝ) :
    Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
  Submodule.span ℝ (Set.range fun w : Fin q → Fin 3 => Vᵀ * word g s w * V)

private theorem symmetric {q : ℕ} (g s : ℝ) (V : Matrix (Config q) (Fin 2) ℝ)
    (w : Fin q → Fin 3) : (Vᵀ * word g s w * V)ᵀ = Vᵀ * word g s w * V := by
  have hl : ∀ i, (letters g s i)ᵀ = letters g s i := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    refine ⟨transpose_one, ?_, ?_⟩ <;> apply Matrix.ext <;>
      simp [Fin.forall_fin_two, letters]
  have ht : (word g s w)ᵀ = word g s w := by
    ext x y
    simp only [transpose_apply, word, of_apply]
    refine prod_congr rfl fun i _ => congrFun (congrFun (hl (w i)) (x i)) (y i)
  rw [transpose_mul, transpose_mul, ht, transpose_transpose, Matrix.mul_assoc]

-- The difference of the diagonal entries and the off-diagonal entry
-- determine the sum and difference of the two nonidentity coefficients.
private theorem one_site {g s : ℝ} (hg : g ≠ 0) (hs : s ≠ 0) (u : Fin 2 → ℝ) :
    ∃ c : Fin 3 → ℝ, ∀ a b, u a * u b = ∑ i, c i * letters g s i a b := by
  let d := (u 1 * u 1 - u 0 * u 0) / g
  let e := (u 0 * u 1) / s
  have hd : d * g = u 1 * u 1 - u 0 * u 0 := div_mul_cancel₀ _ hg
  have he : e * s = u 0 * u 1 := div_mul_cancel₀ _ hs
  refine ⟨![u 0 * u 0 - d * ((1 - g) / 2), d / 2 + e, d / 2 - e], ?_⟩
  simp only [Fin.forall_fin_two]
  simp [Fin.sum_univ_succ, letters]
  exact ⟨⟨by ring, by linear_combination -he⟩,
    by linear_combination -he, by linear_combination -hd⟩

private def subcube {q : ℕ} (x y : Config q) : Finset (Config q) :=
  univ.filter fun z => ∀ i, z i = x i ∨ z i = y i

private def row {q : ℕ} (V : Matrix (Config q) (Fin 2) ℝ) (z : Config q) : Fin 2 → ℝ :=
  V z

private noncomputable def outer (a : Fin 2 → ℝ) := vecMulVec a a

-- The unnormalized subcube indicator is a product vector. Expand its
-- outer product site by site, then compress the resulting linear combination.
private theorem subcube_mem {q : ℕ} {g s : ℝ} (hg : g ≠ 0) (hs : s ≠ 0)
    (V : Matrix (Config q) (Fin 2) ℝ) (x y : Config q) :
    outer (∑ z ∈ subcube x y, row V z) ∈ space g s V := by
  let f (i : Fin q) (a : Fin 2) : ℝ := if a = x i ∨ a = y i then 1 else 0
  let v (z : Config q) := ∏ i, f i (z i)
  choose c hc using fun i => one_site hg hs (f i)
  have hv : v ᵥ* V = ∑ z ∈ subcube x y, row V z := by
    unfold subcube
    rw [vecMul_eq_sum, Finset.sum_filter]
    simp [v, f, Fintype.prod_boole, ite_smul, row]
  have expansion : vecMulVec v v =
      ∑ w : Fin q → Fin 3, (∏ i, c i (w i)) • word g s w := by
    ext z z'
    simp only [vecMulVec_apply, v, Matrix.sum_apply, Matrix.smul_apply, word, of_apply,
      smul_eq_mul, ← prod_mul_distrib, hc]
    exact Fintype.prod_sum (fun i j => c i j * letters g s j (z i) (z' i))
  have hcomp : Vᵀ * vecMulVec v v * V = outer (∑ z ∈ subcube x y, row V z) := by
    rw [mul_vecMulVec, vecMulVec_mul, mulVec_transpose, hv]
    rfl
  rw [← hcomp, expansion, Matrix.mul_sum, Matrix.sum_mul]
  refine Submodule.sum_mem _ fun w _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)

private def minor2 (a b : Fin 2 → ℝ) := a 0 * b 1 - a 1 * b 0

-- Orthonormal columns force a nonzero two-row minor.
private theorem minor_exists {q : ℕ} (V : Matrix (Config q) (Fin 2) ℝ) (hV : Vᵀ * V = 1) :
    ∃ x y, minor2 (V x) (V y) ≠ 0 := by
  have gram (i j : Fin 2) : ∑ x, V x i * V x j = if i = j then 1 else 0 := by
    simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply] using
      congrFun (congrFun hV i) j
  have h00 := gram 0 0
  have h11 := gram 1 1
  have h01 := gram 0 1
  simp at h00 h11 h01
  by_contra! all_zero
  have first (x : Config q) : V x 0 = 0 := by
    calc
      _ = V x 0 * (∑ y, V y 1 * V y 1) := by rw [h11, mul_one]
      _ = V x 1 * (∑ y, V y 0 * V y 1) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [← mul_assoc, ← mul_assoc, sub_eq_zero.mp (all_zero x y)]
      _ = 0 := by rw [h01, mul_zero]
  simp [first] at h00

private def distBits {q : ℕ} (x y : Config q) :=
  (univ.filter fun i => x i ≠ y i).card

private theorem closer {q : ℕ} {x y z : Config q}
    (hz : ∀ i, z i = x i ∨ z i = y i) (hne : z ≠ y) :
    distBits x z < distBits x y := by
  apply card_lt_card
  constructor
  · intro i hi
    have hxz := (mem_filter.mp hi).2
    have hy := (hz i).resolve_left (Ne.symm hxz)
    exact mem_filter.mpr ⟨mem_univ _, fun h => hxz (h.trans hy.symm)⟩
  · intro h
    apply hne
    funext i
    rcases hz i with e | e
    · by_contra ne
      have hxy : x i ≠ y i := fun he => ne (e.trans he)
      exact (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ i, hxy⟩))).2 e.symm
    · exact e

private theorem zero_row {a b z : Fin 2 → ℝ} (hab : minor2 a b ≠ 0)
    (haz : minor2 a z = 0) (hbz : minor2 b z = 0) : z = 0 := by
  have h : ∀ i, minor2 a b * z i = b i * minor2 a z - a i * minor2 b z := by
    rw [Fin.forall_fin_two]
    unfold minor2
    constructor <;> ring
  funext i
  refine (mul_eq_zero.mp (show minor2 a b * z i = 0 from ?_)).resolve_left hab
  rw [h, haz, hbz, mul_zero, mul_zero, sub_zero]

-- At minimum distance any other corner is closer to both endpoints.
private theorem endpoints {q : ℕ} (V : Matrix (Config q) (Fin 2) ℝ) (hV : Vᵀ * V = 1) :
    ∃ x y, minor2 (V x) (V y) ≠ 0 ∧ ∑ z ∈ subcube x y, row V z = V x + V y := by
  let pairs := univ.filter fun p : Config q × Config q => minor2 (V p.1) (V p.2) ≠ 0
  have hne : pairs.Nonempty := by
    obtain ⟨x, y, h⟩ := minor_exists V hV
    exact ⟨(x, y), mem_filter.mpr ⟨mem_univ _, h⟩⟩
  obtain ⟨⟨x, y⟩, hxy, hmin⟩ := exists_min_image pairs (fun p => distBits p.1 p.2) hne
  have hdet : minor2 (V x) (V y) ≠ 0 := (mem_filter.mp hxy).2
  have ne : x ≠ y := by
    rintro rfl
    exact hdet (by simp [minor2, mul_comm])
  have smaller (u v : Config q) (hlt : distBits u v < distBits x y) :
      minor2 (V u) (V v) = 0 := by
    by_contra h
    exact hlt.not_ge (hmin (u, v) (mem_filter.mpr ⟨mem_univ _, h⟩))
  have hsub : ({x, y} : Finset (Config q)) ⊆ subcube x y := by
    simp [insert_subset_iff, subcube]
  refine ⟨x, y, hdet, ?_⟩
  calc
    _ = ∑ z ∈ ({x, y} : Finset (Config q)), row V z := by
      symm
      refine sum_subset hsub fun z hz hout => ?_
      have hz' := (mem_filter.mp hz).2
      simp only [mem_insert, mem_singleton, not_or] at hout
      refine zero_row hdet (smaller x z (closer hz' hout.2)) (smaller y z ?_)
      have hsym : distBits x y = distBits y x := by simp [distBits, ne_comm]
      rw [hsym]
      exact closer (fun i => (hz' i).symm) hout.1
    _ = _ := sum_pair ne

-- Change basis to the two endpoint rows. The third outer product
-- supplies the symmetric cross term.
private theorem span_three (W : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ))
    {x y : Fin 2 → ℝ} (hxy : minor2 x y ≠ 0)
    (hx : outer x ∈ W) (hy : outer y ∈ W) (hs : outer (x + y) ∈ W)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : Aᵀ = A) : A ∈ W := by
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![x, y]
  have hu : IsUnit R.det := isUnit_iff_ne_zero.mpr (by rw [det_fin_two]; exact hxy)
  let B := (R⁻¹)ᵀ * A * R⁻¹
  have hB : Bᵀ = B := by
    unfold B
    rw [transpose_mul, transpose_mul, hA, transpose_transpose, Matrix.mul_assoc]
  have inv : R⁻¹ * R = 1 := nonsing_inv_mul R hu
  have congruence : Rᵀ * B * R = A := by
    unfold B
    rw [Matrix.mul_assoc, Matrix.mul_assoc, inv, Matrix.mul_one, ← Matrix.mul_assoc,
      ← transpose_mul, inv, transpose_one, Matrix.one_mul]
  have h10 : B 1 0 = B 0 1 := congrFun (congrFun hB 0) 1
  have decomp : A = (B 0 0 - B 0 1) • outer x + (B 1 1 - B 0 1) • outer y +
      B 0 1 • outer (x + y) := by
    rw [← congruence]
    ext i j
    simp [R, outer, vecMulVec, Matrix.mul_apply, Fin.sum_univ_two, h10]
    ring
  rw [decomp]
  exact W.add_mem (W.add_mem (W.smul_mem _ hx) (W.smul_mem _ hy)) (W.smul_mem _ hs)

end S131Aux

open S131Aux

theorem S131 : QPCP.Statement.S131 := by
  intro q g V hg hg1 hV s letter T
  have hs : s ≠ 0 :=
    (Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_one₀ hg.le hg1 two_ne_zero))).ne'
  refine ⟨symmetric g s V, ?_⟩
  intro A hA
  change A ∈ space g s V
  have mem (x y : Config q) := subcube_mem hg.ne' hs V x y
  have single (x : Config q) : outer (V x) ∈ space g s V := by
    have hcube : subcube x x = {x} := by
      ext z
      simp [subcube, funext_iff]
    have h := mem x x
    rw [hcube, sum_singleton] at h
    exact h
  obtain ⟨x, y, hxy, hsum⟩ := endpoints V hV
  exact span_three _ hxy (single x) (single y) (hsum ▸ mem x y) A hA

end QPCP.Proof
