import QPCP.Statements

namespace QPCP.Proof

open Matrix Finset
open scoped MatrixOrder

-- Consolidated report, L 42. Work over the reals and combine the real
-- and imaginary parts at the end. Global bit complement pairs the two
-- weight sectors t and n-t of each eigenspace.
namespace S175Aux

private noncomputable def perm {n : ℕ} (i j : Fin n) : Equiv.Perm (Config n) :=
  (Equiv.swap i j).symm.arrowCongr (Equiv.refl (Fin 2))

private theorem perm_apply {n : ℕ} (i j : Fin n) (x : Config n) :
    perm i j x = x ∘ Equiv.swap i j := rfl

private theorem perm_inv {n : ℕ} (i j : Fin n) : (perm i j)⁻¹ = perm i j := by
  ext x k
  simp [perm, Equiv.Perm.inv_def, Equiv.arrowCongr]

private def bit {n : ℕ} (i : Fin n) (x : Config n) : ℕ := if x i = 1 then 1 else 0

private def wt {n : ℕ} (x : Config n) := ∑ i, bit i x

private def flip {n : ℕ} (x : Config n) : Config n := fun i => (x i).rev

private def toggle {n : ℕ} (i : Fin n) (x : Config n) :=
  Function.update x i (x i).rev

private theorem wt_perm {n : ℕ} (i j : Fin n) (x : Config n) :
    wt (perm i j x) = wt x := Equiv.sum_comp (Equiv.swap i j) (fun k => bit k x)

private theorem wt_flip {n : ℕ} (x : Config n) : wt (flip x) + wt x = n := by
  rw [wt, wt, ← sum_add_distrib]
  have h (i : Fin n) : bit i (flip x) + bit i x = 1 := by
    unfold bit flip
    generalize x i = a
    fin_cases a <;> rfl
  simp [h]

private theorem toggle_sq {n : ℕ} (i : Fin n) (x : Config n) :
    toggle i (toggle i x) = x := by
  simp [toggle]

private theorem toggle_perm {n : ℕ} (i j k : Fin n) (x : Config n) :
    toggle k (perm i j x) = perm i j (toggle (Equiv.swap i j k) x) := by
  funext a
  simp [toggle, perm_apply, Function.update]

private theorem wt_toggle {n : ℕ} {i : Fin n} {x : Config n} (hx : x i = 0) :
    wt (toggle i x) = wt x + 1 := by
  have h : ∑ j ∈ univ.erase i, bit j (toggle i x) = ∑ j ∈ univ.erase i, bit j x := by
    refine sum_congr rfl fun j hj => ?_
    simp [bit, toggle, (mem_erase.mp hj).1]
  rw [wt, wt, ← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase univ (fun j => bit j x) (mem_univ i), h]
  simp [bit, toggle, hx, add_comm]

private noncomputable def proj {n : ℕ} (f : Config n → ℝ) (i : Fin n) (x : Config n) :=
  if x i = 1 then f x else 0

private noncomputable def low {n : ℕ} (f : Config n → ℝ) (i : Fin n) (x : Config n) :=
  if x i = 0 then f (toggle i x) else 0

private noncomputable def lower {n : ℕ} (f : Config n → ℝ) := ∑ i, low f i

private noncomputable def select {n : ℕ} (t : ℕ) (f : Config n → ℝ) :=
  fun x => if wt x = t then f x else 0

private noncomputable def X {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Config n) (Config n) ℝ :=
  (1 / (n : ℝ)) • ∑ i, ∑ j, N i j • (1 - (perm i j).permMatrix ℝ)

private theorem herm {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) : (X N).IsHermitian := by
  simp only [IsHermitian, X, conjTranspose_smul, conjTranspose_sum, conjTranspose_sub,
    star_trivial, conjTranspose_one, conjTranspose_permMatrix, perm_inv]

private noncomputable def lowerL {n : ℕ} : (Config n → ℝ) →ₗ[ℝ] (Config n → ℝ) where
  toFun := lower
  map_add' f g := by
    funext x
    simp only [lower, Finset.sum_apply, Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : x i = 0 <;> simp [low, h]
  map_smul' c f := by
    funext x
    simp only [lower, Finset.sum_apply, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : x i = 0 <;> simp [low, h]

private noncomputable def selectL {n : ℕ} (t : ℕ) :
    (Config n → ℝ) →ₗ[ℝ] (Config n → ℝ) where
  toFun := select t
  map_add' f g := by funext x; by_cases h : wt x = t <;> simp [select, h]
  map_smul' c f := by funext x; by_cases h : wt x = t <;> simp [select, h]

private noncomputable def flipL {n : ℕ} : (Config n → ℝ) →ₗ[ℝ] (Config n → ℝ) where
  toFun f := f ∘ flip
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem perm_lower {n : ℕ} (i j : Fin n) (f : Config n → ℝ) :
    lower (f ∘ perm i j) = lower f ∘ perm i j := by
  funext x
  rw [Function.comp_apply, lower, lower, Finset.sum_apply, Finset.sum_apply]
  refine Fintype.sum_equiv (Equiv.swap i j) _ _ fun k => ?_
  simp only [low, Function.comp_apply, toggle_perm, Equiv.swap_apply_self]
  simp only [perm_apply, Function.comp_apply, Equiv.swap_apply_self]

private theorem transport {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}
    {f : Config n → ℝ} (he : X N *ᵥ f = r • f)
    (T : (Config n → ℝ) →ₗ[ℝ] (Config n → ℝ))
    (h : ∀ i j, T (f ∘ perm i j) = T f ∘ perm i j) :
    X N *ᵥ T f = r • T f := by
  rw [← map_smul, ← he]
  simp only [X, smul_mulVec, Matrix.sum_mulVec, sub_mulVec, one_mulVec,
    permMatrix_mulVec, map_smul, map_sum, map_sub, h]

private def sector {n : ℕ} (t : ℕ) (f : Config n → ℝ) :=
  ∀ x, f x ≠ 0 → wt x = t

-- Pick the least occupied weight among eigenvectors for the given
-- eigenvalue. Sector projection, complement and lowering all commute
-- with every exchange, hence preserve the eigenvalue equation.
private theorem lowest {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}
    {v : Config n → ℝ} (hv : v ≠ 0) (he : X N *ᵥ v = r • v) :
    ∃ (t : ℕ) (f : Config n → ℝ), f ≠ 0 ∧ X N *ᵥ f = r • f ∧
      sector t f ∧ lower f = 0 ∧ 2 * t ≤ n := by
  classical
  let P := fun k : ℕ => ∃ (w : Config n → ℝ) (x : Config n),
    X N *ᵥ w = r • w ∧ w x ≠ 0 ∧ wt x = k
  have hp : ∃ k, P k := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hv
    exact ⟨wt x, v, x, he, hx, rfl⟩
  let t := Nat.find hp
  obtain ⟨w, x, hw, hx, ht⟩ := Nat.find_spec hp
  let f := select t w
  have hf : X N *ᵥ f = r • f := by
    apply transport hw (selectL t)
    intro i j
    funext y
    change select t (w ∘ perm i j) y = select t w (perm i j y)
    simp only [select, wt_perm, Function.comp_apply]
  have hsec : sector t f := by
    intro y hy
    by_contra h
    exact hy (ite_eq_right h)
  refine ⟨t, f, ?_, hf, hsec, ?_, ?_⟩
  · intro h
    exact hx (by simpa [f, select, show wt x = t from ht] using congrFun h x)
  · funext y
    change lower f y = 0
    by_contra h
    have hmin : t ≤ wt y := Nat.find_min' hp
      ⟨lower f, y, transport hf lowerL (fun i j => perm_lower i j f), h, rfl⟩
    apply h
    rw [lower, Finset.sum_apply]
    refine sum_eq_zero fun i _ => ?_
    by_cases hy : y i = 0
    · rw [low, ite_eq_left hy]
      by_contra hne
      have e := hsec _ hne
      rw [wt_toggle hy] at e
      omega
    simp [low, hy]
  · have hflip : flip (flip x) = x := by funext i; simp [flip]
    have hmin : t ≤ wt (flip x) := Nat.find_min' hp
      ⟨w ∘ flip, flip x, transport hw flipL (fun _ _ => rfl),
        by simpa only [Function.comp_apply, hflip] using hx, rfl⟩
    have e := wt_flip x
    change wt x = t at ht
    omega

private theorem lift_bound {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ t (f : Config n → ℝ), sector t f → lower f = 0 → 2 * t ≤ n →
      0 ≤ f ⬝ᵥ (X N *ᵥ f)) (f : Config n → ℝ) : 0 ≤ f ⬝ᵥ (X N *ᵥ f) := by
  have hp : (X N).PosSemidef := by
    rw [(herm N).posSemidef_iff_eigenvalues_nonneg]
    intro i
    let u := (herm N).eigenvectorBasis i
    let v := u.ofLp
    have hv : v ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.mpr ((herm N).eigenvectorBasis.orthonormal.ne_zero i)
    have he : X N *ᵥ v = (herm N).eigenvalues i • v := (herm N).mulVec_eigenvectorBasis i
    obtain ⟨t, w, hw, he', ht, hl, htn⟩ := lowest hv he
    have hn : 0 < w ⬝ᵥ w := by
      simpa only [star_trivial] using dotProduct_star_self_pos_iff.mpr hw
    have he'' := h t w ht hl htn
    rw [he', dotProduct_smul, smul_eq_mul] at he''
    exact nonneg_of_mul_nonneg_left he'' hn
  simpa only [star_trivial] using hp.dotProduct_mulVec_nonneg f

private theorem proj_sum {n t : ℕ} {f : Config n → ℝ} (h : sector t f) :
    ∑ i, proj f i = (t : ℝ) • f := by
  funext x
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hx : f x = 0
  · simp [proj, hx]
  rw [← h x hx, wt, Nat.cast_sum, Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : x i = 1 <;> simp [proj, bit, hi]

private theorem proj_sq {n : ℕ} (f : Config n → ℝ) (i : Fin n) :
    proj f i ⬝ᵥ proj f i = f ⬝ᵥ proj f i := by
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x i = 1 <;> simp [proj, h]

private theorem proj_mass {n t : ℕ} {f : Config n → ℝ} (h : sector t f) :
    ∑ i, proj f i ⬝ᵥ proj f i = t * (f ⬝ᵥ f) := by
  simp_rw [proj_sq]
  rw [← dotProduct_sum, proj_sum h, dotProduct_smul, smul_eq_mul]

private theorem low_mass {n : ℕ} (f : Config n → ℝ) (i : Fin n) :
    low f i ⬝ᵥ low f i = proj f i ⬝ᵥ proj f i := by
  let e : Equiv.Perm (Config n) := ⟨toggle i, toggle i, toggle_sq i, toggle_sq i⟩
  symm
  refine Fintype.sum_equiv e _ _ fun x => ?_
  change _ = low f i (toggle i x) * low f i (toggle i x)
  simp only [low, toggle_sq, proj, show toggle i x i = (x i).rev by simp [toggle]]
  generalize x i = b
  fin_cases b <;> rfl

private theorem toggle_two {n : ℕ} {i j : Fin n} (h : i ≠ j) {x : Config n}
    (hi : x i = 1) (hj : x j = 0) : toggle j (toggle i x) = perm i j x := by
  funext k
  by_cases e : k = i
  · subst k
    simp [toggle, perm_apply, h, hi, hj]
  by_cases e' : k = j
  · subst k
    simp [toggle, perm_apply, h.symm, hi, hj]
  simp [toggle, perm_apply, e, e', Equiv.swap_apply_of_ne_of_ne e e']

private theorem low_cross {n : ℕ} (f : Config n → ℝ) {i j : Fin n} (h : i ≠ j) :
    low f i ⬝ᵥ low f j =
      ∑ x, if x i = 1 ∧ x j = 0 then f x * f (perm i j x) else 0 := by
  let e : Equiv.Perm (Config n) := ⟨toggle i, toggle i, toggle_sq i, toggle_sq i⟩
  symm
  refine Fintype.sum_equiv e _ _ fun x => ?_
  have hi : toggle i x i = 0 ↔ x i = 1 := by
    simp only [toggle, Function.update_self]
    generalize x i = a
    fin_cases a <;> decide
  have hj : toggle i x j = x j := Function.update_of_ne h.symm _ _
  change _ = low f i (toggle i x) * low f j (toggle i x)
  simp only [low, toggle_sq, hi, hj]
  by_cases h₁ : x i = 1
  · by_cases h₂ : x j = 0
    · simp [h₁, h₂, toggle_two h h₁ h₂]
    simp [h₂]
  simp [h₁]

private theorem equal_bits {n : ℕ} {i j : Fin n} {x : Config n} (h : x i = x j) :
    perm i j x = x := by
  funext k
  by_cases e : k = i
  · simp [e, perm_apply, h]
  by_cases e' : k = j
  · simp [e', perm_apply, h]
  simp [perm_apply, Equiv.swap_apply_of_ne_of_ne e e']

-- At unequal sites only opposite bits move. The diagonal correction
-- is needed when i = j, for which the swap is the identity.
private theorem swap_form {n : ℕ} (f : Config n → ℝ) (i j : Fin n) :
    f ⬝ᵥ ((1 - (perm i j).permMatrix ℝ) *ᵥ f) =
      (proj f i ⬝ᵥ proj f i + proj f j ⬝ᵥ proj f j) -
      2 * (low f i ⬝ᵥ low f j + proj f i ⬝ᵥ proj f j) +
      (if i = j then 2 * (proj f i ⬝ᵥ proj f i) else 0) := by
  rw [sub_mulVec, one_mulVec, permMatrix_mulVec]
  by_cases h : i = j
  · subst j
    have e : f ∘ perm i i = f := by funext x; rw [Function.comp_apply, equal_bits rfl]
    rw [e, sub_self, dotProduct_zero, low_mass, ite_eq_left rfl]
    ring
  have et : perm j i = perm i j := by unfold perm; rw [Equiv.swap_comm]
  have ed : 2 * (low f i ⬝ᵥ low f j) = low f i ⬝ᵥ low f j + low f j ⬝ᵥ low f i := by
    rw [dotProduct_comm (low f j), two_mul]
  rw [ite_eq_right h, add_zero, mul_add, ed, low_cross f h, low_cross f (Ne.symm h), et]
  simp only [dotProduct, Pi.sub_apply, Function.comp_apply, Finset.mul_sum,
    ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases (show x i = 0 ∨ x i = 1 by omega) with hi | hi <;>
    rcases (show x j = 0 ∨ x j = 1 by omega) with hj | hj
  · simp [proj, hi, hj, equal_bits (hi.trans hj.symm)]
  · simp [proj, hi, hj]; ring
  · simp [proj, hi, hj]; ring
  · simp [proj, hi, hj, equal_bits (hi.trans hj.symm)]; ring

private noncomputable def corr {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → Config n → ℝ) := ∑ i, ∑ j, N i j * (u i ⬝ᵥ u j)

private noncomputable def diagTerm {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → Config n → ℝ) := ∑ i, N i i * (u i ⬝ᵥ u i)

private theorem row_sum {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} {q : ℝ}
    (hs : Nᵀ = N) (hr : ∀ i, ∑ j, N i j = q) (p : Fin n → ℝ) :
    (∑ i, ∑ j, N i j * (p i + p j)) = 2 * q * ∑ i, p i := by
  have hN (i j) : N i j = N j i := (congrArg (fun T => T j i) hs)
  have e : ∑ i, ∑ j, N i j * p i = q * ∑ i, p i := by
    simp only [← Finset.sum_mul, hr, ← Finset.mul_sum]
  simp only [mul_add, sum_add_distrib]
  rw [e, sum_comm (f := fun i j => N i j * p j)]
  have e' : (∑ j, ∑ i, N i j * p j) = q * ∑ i, p i := by
    refine Eq.trans ?_ e
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [hN i j]
  rw [e']
  ring

private theorem exchange_form {n t : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} {q : ℝ}
    (hs : Nᵀ = N) (hr : ∀ i, ∑ j, N i j = q) {f : Config n → ℝ} (hf : sector t f) :
    f ⬝ᵥ (X N *ᵥ f) =
      2 / n * (q * (t * (f ⬝ᵥ f)) - corr N (low f) - corr N (proj f) + diagTerm N (proj f)) := by
  have h (i j : Fin n) : N i j * (f ⬝ᵥ ((1 - (perm i j).permMatrix ℝ) *ᵥ f)) =
      N i j * (proj f i ⬝ᵥ proj f i + proj f j ⬝ᵥ proj f j) -
      2 * (N i j * (low f i ⬝ᵥ low f j)) - 2 * (N i j * (proj f i ⬝ᵥ proj f j)) +
      (if i = j then 2 * (N i j * (proj f i ⬝ᵥ proj f i)) else 0) := by
    rw [swap_form]
    split <;> ring
  simp only [X, smul_mulVec, Matrix.sum_mulVec, dotProduct_smul, dotProduct_sum,
    smul_eq_mul, h, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, sum_ite_eq,
    mem_univ, ite_true]
  rw [row_sum hs hr (fun i => proj f i ⬝ᵥ proj f i), proj_mass hf]
  unfold corr diagTerm
  ring

private noncomputable def uniform (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ _ => 1 / (n : ℝ)

private theorem uniform_symm (n : ℕ) : (uniform n)ᵀ = uniform n := rfl

private theorem uniform_row {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    ∑ j, uniform n i j = 1 := by
  simp only [uniform, of_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_one_div_cancel (by positivity : (n : ℝ) ≠ 0)

private theorem const_mul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i, ∑ j, M i j = 1) (a : ℝ) : M *ᵥ (fun _ => a) = fun _ => a := by
  funext i
  rw [mulVec, dotProduct, ← Finset.sum_mul, h, one_mul]

private theorem bilinear {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hs : Aᵀ = A)
    (u v : Fin n → ℝ) : u ⬝ᵥ (A *ᵥ v) = (A *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hs]

private theorem ray {I : Type} [Fintype I] (D : Matrix I I ℝ)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ v, (D *ᵥ v) ⬝ᵥ (D *ᵥ v) ≤ r ^ 2 * (v ⬝ᵥ v)) (v : I → ℝ) :
    |v ⬝ᵥ (D *ᵥ v)| ≤ r * (v ⬝ᵥ v) := by
  have hp : 0 ≤ v ⬝ᵥ v := by simpa using dotProduct_star_self_nonneg v
  apply le_of_sq_le_sq _ (mul_nonneg hr hp)
  rw [sq_abs]
  have hC := sum_mul_sq_le_sq_mul_sq univ v (D *ᵥ v)
  have hC' : (v ⬝ᵥ (D *ᵥ v)) ^ 2 ≤ (v ⬝ᵥ v) * ((D *ᵥ v) ⬝ᵥ (D *ᵥ v)) := by
    simpa only [sq, dotProduct] using hC
  exact hC'.trans ((mul_le_mul_of_nonneg_left (h v) hp).trans_eq (by ring))

private theorem center {n : ℕ} (hn : 1 ≤ n) {M : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}
    (hs : Mᵀ = M) (hrow : ∀ i, ∑ j, M i j = 1) (hr : 0 ≤ r)
    (h : ∀ v, ((M - uniform n) *ᵥ v) ⬝ᵥ ((M - uniform n) *ᵥ v) ≤ r ^ 2 * (v ⬝ᵥ v))
    (v : Fin n → ℝ) :
    let D := M - uniform n
    |v ⬝ᵥ (D *ᵥ v)| ≤ r * (v ⬝ᵥ v - v ⬝ᵥ (uniform n *ᵥ v)) ∧
      (M.PosSemidef → 0 ≤ v ⬝ᵥ (D *ᵥ v)) := by
  intro D
  let w := uniform n *ᵥ v
  have ew : w = fun _ => ∑ i, (1 / (n : ℝ)) * v i := by rfl
  have hw : uniform n *ᵥ w = w := by rw [ew, const_mul (uniform_row hn)]
  have hm : M *ᵥ w = w := by rw [ew, const_mul hrow]
  have hd : D *ᵥ w = 0 := by unfold D; rw [sub_mulVec, hw, hm, sub_self]
  have hD : Dᵀ = D := by rw [show D = M - uniform n from rfl, transpose_sub, hs, uniform_symm]
  have em : D *ᵥ (v - w) = D *ᵥ v := by rw [mulVec_sub, hd, sub_zero]
  have eu : M *ᵥ (v - w) = D *ᵥ v := by
    rw [mulVec_sub, hm]
    exact (sub_mulVec M (uniform n) v).symm
  have ec : (v - w) ⬝ᵥ (D *ᵥ v) = v ⬝ᵥ (D *ᵥ v) := by
    rw [sub_dotProduct, bilinear D hD w, hd, zero_dotProduct, sub_zero]
  have et : (v - w) ⬝ᵥ (v - w) = v ⬝ᵥ v - v ⬝ᵥ w := by
    have hw' : w ⬝ᵥ w = w ⬝ᵥ v := by
      calc
        _ = w ⬝ᵥ (uniform n *ᵥ v) := rfl
        _ = _ := by rw [bilinear _ (uniform_symm n), hw]
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hw', sub_self, sub_zero]
  constructor
  · have hb := ray D hr h (v - w)
    rwa [em, ec, et] at hb
  intro hp
  have he := hp.dotProduct_mulVec_nonneg (v - w)
  rwa [star_trivial, eu, ec] at he

private theorem corr_col {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → Config n → ℝ) :
    corr N u = ∑ x, (fun i => u i x) ⬝ᵥ (N *ᵥ (fun i => u i x)) := by
  simp only [corr, dotProduct, mulVec, Finset.mul_sum]
  rw [sum_comm (f := fun x i => ∑ j, u i x * (N i j * u j x))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun j _ => by ring

private theorem corr_J {n : ℕ} (u : Fin n → Config n → ℝ) :
    corr (uniform n) u = 1 / n * ((∑ i, u i) ⬝ᵥ (∑ i, u i)) := by
  simp only [corr, uniform, of_apply, sum_dotProduct, dotProduct_sum, Finset.mul_sum]
  rw [sum_comm]

private theorem diag_J {n : ℕ} (u : Fin n → Config n → ℝ) :
    diagTerm (uniform n) u = 1 / n * ∑ i, (u i ⬝ᵥ u i) := by
  simp only [diagTerm, uniform, of_apply, Finset.mul_sum]

private theorem corr_bound {n : ℕ} (hn : 1 ≤ n) {M : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}
    (hs : Mᵀ = M) (hrow : ∀ i, ∑ j, M i j = 1) (hr : 0 ≤ r)
    (h : ∀ v, ((M - uniform n) *ᵥ v) ⬝ᵥ ((M - uniform n) *ᵥ v) ≤ r ^ 2 * (v ⬝ᵥ v))
    (u : Fin n → Config n → ℝ) :
    let D := M - uniform n
    |corr D u| ≤ r * ((∑ i, u i ⬝ᵥ u i) - corr (uniform n) u) ∧
      (M.PosSemidef → 0 ≤ corr D u) := by
  intro D
  let v := fun x i => u i x
  have he : ∑ i, u i ⬝ᵥ u i = ∑ x, v x ⬝ᵥ v x := by
    simp only [dotProduct, v]; rw [sum_comm]
  rw [corr_col, he, corr_col]
  constructor
  · rw [← sum_sub_distrib, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun x _ => (center hn hs hrow hr h (v x)).1)
  intro hp
  exact sum_nonneg fun x _ => (center hn hs hrow hr h (v x)).2 hp

private theorem diag_bound {n : ℕ} (hn : 1 ≤ n) {M : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}
    (hs : Mᵀ = M) (hrow : ∀ i, ∑ j, M i j = 1) (hr : 0 ≤ r)
    (h : ∀ v, ((M - uniform n) *ᵥ v) ⬝ᵥ ((M - uniform n) *ᵥ v) ≤ r ^ 2 * (v ⬝ᵥ v))
    (u : Fin n → Config n → ℝ) :
    let D := M - uniform n
    |diagTerm D u| ≤ r * (∑ i, u i ⬝ᵥ u i) ∧ (M.PosSemidef → 0 ≤ diagTerm D u) := by
  intro D
  have h₀ (i) : 0 ≤ u i ⬝ᵥ u i := by simpa using dotProduct_star_self_nonneg (u i)
  have h₁ (i) : |D i i| ≤ r ∧ (M.PosSemidef → 0 ≤ D i i) := by
    let v : Fin n → ℝ := Pi.single i 1
    have h₂ := ray D hr h v
    have h₃ := (center hn hs hrow hr h v).2
    simpa [v, D, mulVec_single_one, Matrix.col] using And.intro h₂ h₃
  unfold diagTerm
  constructor
  · rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (h₀ i)]
    exact mul_le_mul_of_nonneg_right (h₁ i).1 (h₀ i)
  exact fun hp => sum_nonneg fun i _ => mul_nonneg ((h₁ i).2 hp) (h₀ i)

-- Write a = t‖f‖², b = (t/n)a, d = a/n. The sector bound is exactly
-- 2b ≤ a. For positive M the first two contributions have the same
-- sign, and the diagonal term has the opposite sign.
private theorem numeric {a b d r u v w : ℝ} (hr : 0 ≤ r) (h : 2 * b ≤ a)
    (hd : 0 ≤ d) (hu : |u| ≤ r * a) (hv : |v| ≤ r * (a - b)) (hw : |w| ≤ r * a) :
    (-(5 * r) * (a - b + d) ≤ -u - v + w ∧ -u - v + w ≤ 5 * r * (a - b + d)) ∧
      (0 ≤ u → 0 ≤ v → 0 ≤ w → -(3 * r) * (a - b + d) ≤ -u - v + w ∧
        -u - v + w ≤ 2 * r * (a - b + d)) := by
  have h₁ := mul_le_mul_of_nonneg_left h hr
  have h₂ := mul_nonneg hr hd
  obtain ⟨u₁, u₂⟩ := abs_le.mp hu
  obtain ⟨v₁, v₂⟩ := abs_le.mp hv
  obtain ⟨w₁, w₂⟩ := abs_le.mp hw
  refine ⟨⟨?_, ?_⟩, fun pu pv pw => ⟨?_, ?_⟩⟩
  · linarith only [h₁, h₂, u₂, v₂, w₁]
  · linarith only [h₁, h₂, u₁, v₁, w₂]
  · linarith only [h₁, h₂, u₂, v₂, pw]
  · linarith only [h₁, h₂, pu, pv, w₂]

private theorem scale_bounds {a b x y r : ℝ} (hr : 0 ≤ r)
    (h : a * x ≤ y ∧ y ≤ b * x) : a * (r * x) ≤ r * y ∧ r * y ≤ b * (r * x) := by
  rw [mul_left_comm a, mul_left_comm b]
  exact ⟨mul_le_mul_of_nonneg_left h.1 hr, mul_le_mul_of_nonneg_left h.2 hr⟩

private theorem on_sector {n t : ℕ} (hn : 1 ≤ n) {M : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}
    (hs : Mᵀ = M) (hrow : ∀ i, ∑ j, M i j = 1) (hr : 0 ≤ r)
    (h : ∀ v, ((M - uniform n) *ᵥ v) ⬝ᵥ ((M - uniform n) *ᵥ v) ≤ r ^ 2 * (v ⬝ᵥ v))
    {f : Config n → ℝ} (ht : sector t f) (hl : lower f = 0) (htn : 2 * t ≤ n) :
    let x := f ⬝ᵥ (X (uniform n) *ᵥ f)
    let y := f ⬝ᵥ (X (M - uniform n) *ᵥ f)
    (-(5 * r) * x ≤ y ∧ y ≤ 5 * r * x) ∧
      (M.PosSemidef → -(3 * r) * x ≤ y ∧ y ≤ 2 * r * x) := by
  let D := M - uniform n
  let a := (t : ℝ) * (f ⬝ᵥ f)
  let b := 1 / (n : ℝ) * (t * a)
  let d := 1 / (n : ℝ) * a
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) (by simpa using dotProduct_star_self_nonneg f)
  have hab : 2 * b ≤ a := by
    have h' : 2 * (t : ℝ) ≤ n := by exact_mod_cast htn
    unfold b
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right h' ha]
  have hl₀ : corr (uniform n) (low f) = 0 := by
    rw [corr_J, show ∑ i, low f i = 0 from hl, zero_dotProduct, mul_zero]
  have hpb : corr (uniform n) (proj f) = b := by
    rw [corr_J, proj_sum ht, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hD : ∀ i, ∑ j, D i j = 0 := by
    intro i
    simp only [D, Matrix.sub_apply, sum_sub_distrib, hrow, uniform_row hn, sub_self]
  have hds : Dᵀ = D := by unfold D; rw [transpose_sub, hs, uniform_symm]
  have hu := corr_bound hn hs hrow hr h (low f)
  have hv := corr_bound hn hs hrow hr h (proj f)
  have hw := diag_bound hn hs hrow hr h (proj f)
  dsimp only at hu hv hw
  simp only [low_mass, proj_mass ht, hl₀, sub_zero] at hu
  rw [proj_mass ht, hpb] at hv
  rw [proj_mass ht] at hw
  have he := numeric hr hab (show 0 ≤ d by unfold d; positivity) hu.1 hv.1 hw.1
  dsimp only
  rw [exchange_form (uniform_symm n) (uniform_row hn) ht, exchange_form hds hD ht,
    hl₀, hpb, diag_J, proj_mass ht, one_mul, sub_zero, zero_mul, zero_sub]
  exact ⟨scale_bounds (by positivity) he.1, fun hp =>
    scale_bounds (by positivity) (he.2 (hu.2 hp) (hv.2 hp) (hw.2 hp))⟩

private theorem X_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    X (A - B) = X A - X B := by
  simp only [X, Matrix.sub_apply, sub_smul, sum_sub_distrib]
  rw [smul_sub]

private theorem X_scale {n : ℕ} (a : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    X (a • A) = a • X A := by
  simp only [X, Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
  exact smul_comm _ _ _

private noncomputable def Q {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (f : Config n → ℝ) :=
  f ⬝ᵥ (X A *ᵥ f)

private theorem Q_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (f : Config n → ℝ) :
    Q (A - B) f = Q A f - Q B f := by rw [Q, X_sub, sub_mulVec, dotProduct_sub]; rfl

private theorem Q_scale {n : ℕ} (a : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (f : Config n → ℝ) :
    Q (a • A) f = a * Q A f := by
  rw [Q, X_scale, smul_mulVec, dotProduct_smul, smul_eq_mul]
  rfl

private theorem lift_pair {n : ℕ} {D J : Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    (h : ∀ t (f : Config n → ℝ), sector t f → lower f = 0 → 2 * t ≤ n →
      a * Q J f ≤ Q D f ∧ Q D f ≤ b * Q J f) (f : Config n → ℝ) :
    a * Q J f ≤ Q D f ∧ Q D f ≤ b * Q J f := by
  constructor
  · have lo : 0 ≤ Q (D - a • J) f := by
      apply lift_bound
      intro t u hu hl htn
      change 0 ≤ Q (D - a • J) u
      rw [Q_sub, Q_scale]
      exact sub_nonneg.mpr (h t u hu hl htn).1
    rwa [Q_sub, Q_scale, sub_nonneg] at lo
  · have hi : 0 ≤ Q (b • J - D) f := by
      apply lift_bound
      intro t u hu hl htn
      change 0 ≤ Q (b • J - D) u
      rw [Q_sub, Q_scale]
      exact sub_nonneg.mpr (h t u hu hl htn).2
    rwa [Q_sub, Q_scale, sub_nonneg] at hi

private noncomputable def exchange {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) : Op n :=
  ((1 / (n : ℝ) : ℝ) : ℂ) • ∑ i, ∑ j, (N i j : ℂ) •
    (1 - Matrix.of fun x y : Config n => if y = x ∘ Equiv.swap i j then (1 : ℂ) else 0)

private theorem exchange_eq {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) :
    exchange N = (X N).map Complex.ofReal := by
  ext x y
  have he (i j : Fin n) :
      (((perm i j).permMatrix ℝ x y : ℝ) : ℂ) =
        if y = x ∘ Equiv.swap i j then 1 else 0 := by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, perm_apply, eq_comm]
    split <;> simp
  simp only [exchange, X, Matrix.map_apply, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul, Matrix.sub_apply, of_apply, Matrix.one_apply, Complex.ofReal_mul,
    Complex.ofReal_sum, Complex.ofReal_sub, he, apply_ite Complex.ofReal,
    Complex.ofReal_zero, Complex.ofReal_one]

private theorem split_form {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) (v : Config n → ℂ) :
    energyOn (exchange N) v =
      Q N (fun x => (v x).re) + Q N (fun x => (v x).im) := by
  rw [energyOn, exchange_eq]
  simp only [Q, dotProduct, mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
    Finset.mul_sum, Complex.re_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  ring

private theorem combine {n : ℕ} {M J : Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    (h : ∀ t (f : Config n → ℝ), sector t f → lower f = 0 → 2 * t ≤ n →
      a * Q J f ≤ Q (M - J) f ∧ Q (M - J) f ≤ b * Q J f)
    (v : Config n → ℂ) :
    a * energyOn (exchange J) v ≤ energyOn (exchange M - exchange J) v ∧
      energyOn (exchange M - exchange J) v ≤ b * energyOn (exchange J) v := by
  have e : energyOn (exchange M - exchange J) v =
      energyOn (exchange M) v - energyOn (exchange J) v := by
    simp only [energyOn, sub_mulVec, dotProduct_sub, Complex.sub_re]
  have h₁ := lift_pair h (fun x => (v x).re)
  have h₂ := lift_pair h (fun x => (v x).im)
  rw [Q_sub] at h₁ h₂
  rw [e, split_form, split_form]
  constructor
  · linarith only [h₁.1, h₂.1]
  · linarith only [h₁.2, h₂.2]

end S175Aux

open S175Aux

theorem S175 : QPCP.Statement.S175 := by
  intro n M lam hn hM _ hrow hl J hlam S op
  constructor
  · exact combine (M := M) (J := uniform n) (a := -(5 * lam)) (b := 5 * lam)
      (fun _ _ ht hlw htn => (on_sector hn hM hrow hl hlam ht hlw htn).1)
  · intro hp
    exact combine (M := M) (J := uniform n) (a := -(3 * lam)) (b := 2 * lam)
      (fun _ _ ht hlw htn => (on_sector hn hM hrow hl hlam ht hlw htn).2 hp)

end QPCP.Proof
