import QPCP.Statements

namespace QPCP.Proof

open Finset Matrix
open scoped ComplexOrder

-- Volume VIII, Lemma 41.1. Compare the endpoint norms across one
-- adjacent swap, then iterate the comparison down the path.
namespace S211Aux

private noncomputable def placed {n d : ℕ} (h : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (u w : Fin n) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  Matrix.of fun x y =>
    if ∀ s, s ≠ u → s ≠ w → x s = y s then h (x u, x w) (y u, y w) else 0

private def fill {n d : ℕ} (u w : Fin n) (x : Fin n → Fin d) (p : Fin d × Fin d)
    (s : Fin n) := if s = u then p.1 else if s = w then p.2 else x s

private theorem read_fill {n d : ℕ} {u w : Fin n} (hne : u ≠ w)
    (x : Fin n → Fin d) (p : Fin d × Fin d) : (fill u w x p u, fill u w x p w) = p := by
  simp [fill, hne.symm]

private theorem fill_eq {n d : ℕ} {u w : Fin n} {x y : Fin n → Fin d}
    (h : ∀ s, s ≠ u → s ≠ w → x s = y s) : fill u w x (y u, y w) = y := by
  funext s
  by_cases hu : s = u
  · simp [fill, hu]
  by_cases hw : s = w
  · rw [fill, ite_eq_right hu, ite_eq_left hw, hw]
  simpa [fill, hu, hw] using h s hu hw

-- A row sum is supported on the fiber obtained by varying just these two sites.
private theorem act {n d : ℕ} {u w : Fin n} (hne : u ≠ w)
    (h : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (ψ : (Fin n → Fin d) → ℂ) (x : Fin n → Fin d) :
    (placed h u w *ᵥ ψ) x = (h *ᵥ (ψ ∘ fill u w x)) (x u, x w) := by
  have hi : Function.Injective (fill u w x) :=
    Function.LeftInverse.injective (g := fun y : Fin n → Fin d => (y u, y w)) (read_fill hne x)
  symm
  refine Fintype.sum_of_injective (fill u w x) hi _ _ ?_ ?_
  · intro y hy
    have off : ¬ ∀ s, s ≠ u → s ≠ w → x s = y s :=
      fun he => hy ⟨_, fill_eq he⟩
    simp [placed, off]
  · intro p
    have onPair : ∀ s, s ≠ u → s ≠ w → x s = fill u w x p s := by
      intro s hu hw
      simp [fill, hu, hw]
    simp only [placed, of_apply, ite_eq_left onPair, read_fill hne, Function.comp_apply]

private theorem fiber {n d : ℕ} {u w : Fin n} (hne : u ≠ w)
    (h : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (ψ : (Fin n → Fin d) → ℂ) (x : Fin n → Fin d) :
    (placed h u w *ᵥ ψ) ∘ fill u w x = h *ᵥ (ψ ∘ fill u w x) := by
  funext p
  have e : fill u w (fill u w x p) = fill u w x := by
    funext q s
    simp only [fill]
    split_ifs <;> rfl
  rw [Function.comp_apply, act hne, e, read_fill hne]

private theorem projection {n d : ℕ} {u w : Fin n} (hne : u ≠ w)
    {h : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hp : IsStarProjection h) :
    IsStarProjection (placed h u w) := by
  constructor
  · apply Matrix.mulVec_injective
    funext ψ x
    rw [← mulVec_mulVec, act hne, fiber hne, mulVec_mulVec,
      show h * h = h from hp.isIdempotentElem, act hne]
  · change (placed h u w)ᴴ = placed h u w
    ext x y
    have iff : (∀ s, s ≠ u → s ≠ w → y s = x s) ↔ (∀ s, s ≠ u → s ≠ w → x s = y s) :=
      forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => eq_comm
    simp only [placed, conjTranspose_apply, of_apply, iff]
    split
    · exact congrArg (fun H => H (x u, x w) (y u, y w)) (show hᴴ = h from hp.isSelfAdjoint)
    · exact star_zero _

private noncomputable def size {I : Type} [Fintype I] (x : I → ℂ) :=
  ‖(WithLp.toLp 2 x : EuclideanSpace ℂ I)‖

private theorem size_sq {I : Type} [Fintype I] (x : I → ℂ) :
    size x ^ 2 = (star x ⬝ᵥ x).re := by
  rw [size, @norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rfl

private theorem perm_size {I : Type} [Fintype I] (x : I → ℂ) (e : Equiv.Perm I) :
    size (x ∘ e) = size x := by
  rw [size, size, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [PiLp.norm_sq_eq_of_L2, Function.comp_apply]
  exact Equiv.sum_comp e (fun i => ‖x i‖ ^ 2)

private theorem triangle {I : Type} [Fintype I] (x y : I → ℂ) :
    size x ≤ size (x - y) + size y := by
  rw [size, size, size, WithLp.toLp_sub]
  exact norm_le_norm_sub_add _ _

private theorem energy_eq_size_sq {I : Type} [Fintype I] {A : Matrix I I ℂ}
    (hp : IsStarProjection A) (x : I → ℂ) : energyOn A x = size (A *ᵥ x) ^ 2 := by
  rw [size_sq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    show Aᴴ = A from hp.isSelfAdjoint, show A * A = A from hp.isIdempotentElem]
  rfl

private theorem contraction {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}
    (hp : IsStarProjection A) (x : I → ℂ) : size (A *ᵥ x) ≤ size x := by
  have he := sq_nonneg (size ((1 - A) *ᵥ x))
  rw [← energy_eq_size_sq hp.one_sub, energyOn, sub_mulVec, one_mulVec, dotProduct_sub,
    Complex.sub_re, ← size_sq] at he
  rw [← sq_le_sq₀ (show 0 ≤ size (A *ᵥ x) from norm_nonneg _)
    (show 0 ≤ size x from norm_nonneg _), ← energy_eq_size_sq hp]
  exact sub_nonneg.mp he

private def relabel {n d : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n → Fin d) :=
  σ.symm.arrowCongr (Equiv.refl _)

private theorem transport {n d : ℕ} (h : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (u w : Fin n) (σ : Equiv.Perm (Fin n)) (ψ : (Fin n → Fin d) → ℂ) :
    placed h (σ u) (σ w) *ᵥ (ψ ∘ relabel σ) = (placed h u w *ᵥ ψ) ∘ relabel σ := by
  have entries (x y : Fin n → Fin d) :
      placed h (σ u) (σ w) x y = placed h u w (relabel σ x) (relabel σ y) := by
    have e : (∀ s, s ≠ σ u → s ≠ σ w → x s = y s) ↔
        (∀ s, s ≠ u → s ≠ w → relabel σ x s = relabel σ y s) := by
      rw [σ.surjective.forall]
      simp only [Ne, σ.injective.eq_iff]
      rfl
    simp only [placed, of_apply, e]
    rfl
  funext x
  simp only [mulVec, dotProduct, Function.comp_apply, entries]
  exact Equiv.sum_comp (relabel σ) (fun y => placed h u w (relabel σ x) y * ψ y)

-- The kernel condition on each fiber lifts to invariance under the site swap.
private theorem fixed {n d : ℕ} {h : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hs : ∀ φ : Fin d × Fin d → ℂ, h *ᵥ φ = 0 → ∀ a b, φ (a, b) = φ (b, a))
    {u w : Fin n} (hne : u ≠ w) {ψ : (Fin n → Fin d) → ℂ}
    (hk : placed h u w *ᵥ ψ = 0) :
    ψ ∘ relabel (Equiv.swap u w) = ψ := by
  funext x
  have e := fiber hne h ψ x
  rw [hk] at e
  have f : fill u w x (x w, x u) = relabel (Equiv.swap u w) x := by
    funext s
    change fill u w x (x w, x u) s = x (Equiv.swap u w s)
    simp only [Equiv.swap_apply_def, fill, apply_ite x]
  have g : fill u w x (x u, x w) = x := fill_eq fun _ _ _ => rfl
  simpa only [Function.comp_apply, f, g] using hs _ e.symm (x w) (x u)

-- Only the projected component contributes to the displacement.
private theorem displacement {I : Type} [Fintype I] {A : Matrix I I ℂ}
    (e : Equiv.Perm I) (ψ : I → ℂ) (hk : (ψ - A *ᵥ ψ) ∘ e = ψ - A *ᵥ ψ) :
    size (ψ ∘ e - ψ) ≤ 2 * size (A *ᵥ ψ) := by
  let y := A *ᵥ ψ
  have he : ψ ∘ e - ψ = y ∘ e - y := by
    funext i
    exact sub_eq_sub_iff_sub_eq_sub.mp (congrFun hk i)
  rw [he, two_mul]
  calc
    size (y ∘ e - y) ≤ size (y ∘ e) + size y := by
      rw [size, size, size, WithLp.toLp_sub]
      exact norm_sub_le _ _
    _ = _ := by rw [perm_size]

-- Swap a and b while fixing the final site c.
private theorem step {n d : ℕ} {h : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hp : IsStarProjection h)
    (hs : ∀ φ : Fin d × Fin d → ℂ, h *ᵥ φ = 0 → ∀ a b, φ (a, b) = φ (b, a))
    (ψ : (Fin n → Fin d) → ℂ) {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    size (placed h a c *ᵥ ψ) ≤
      2 * size (placed h a b *ᵥ ψ) + size (placed h b c *ᵥ ψ) := by
  let e := relabel (d := d) (Equiv.swap a b)
  let A := placed h a b
  let B := placed h b c
  have hk : A *ᵥ (ψ - A *ᵥ ψ) = 0 := by
    rw [mulVec_sub, mulVec_mulVec, show A * A = A from (projection hab hp).isIdempotentElem,
      sub_self]
  have hmove := transport h a c (Equiv.swap a b) ψ
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm] at hmove
  rw [← perm_size _ e, ← hmove]
  refine (triangle _ (B *ᵥ ψ)).trans (add_le_add ?_ le_rfl)
  rw [← mulVec_sub]
  exact (contraction (projection hbc hp) _).trans (displacement e ψ (fixed hs hab hk))

-- One more swap increases the squared coefficient norm by exactly four.
private theorem combine {x y z t s : ℝ} (ht : 0 < t) (hx : 0 ≤ x)
    (h : x ≤ 2 * y + z) (hz : z ^ 2 ≤ t * s) :
    x ^ 2 ≤ (t + 4) * (y ^ 2 + s) := by
  refine (pow_le_pow_left₀ hx h 2).trans ?_
  apply le_of_mul_le_mul_left _ ht
  linear_combination sq_nonneg (t * y - 2 * z) + (t + 4) * hz

private theorem path {I : Type} (D : I → I → ℝ) (hn : ∀ a b, 0 ≤ D a b)
    (hs : ∀ {a b c}, a ≠ b → a ≠ c → b ≠ c → D a c ≤ 2 * D a b + D b c)
    (k : ℕ) (v : Fin (k + 2) → I) (hv : Function.Injective v) :
    D (v 0) (v (Fin.last (k + 1))) ^ 2 ≤
      (4 * (k : ℝ) + 1) * ∑ j : Fin (k + 1), D (v j.castSucc) (v j.succ) ^ 2 := by
  induction k with
  | zero =>
    rw [Fin.sum_univ_one, Nat.cast_zero, mul_zero, zero_add (1 : ℝ), one_mul]
    exact le_rfl
  | succ k ih =>
    let w := fun i : Fin (k + 2) => v i.succ
    have tail := ih w (hv.comp (Fin.succ_injective _))
    have h : D (v 0) (v (Fin.last (k + 2))) ≤
        2 * D (v 0) (w 0) + D (w 0) (v (Fin.last (k + 2))) := by
      apply hs
      · exact hv.ne (Fin.succ_ne_zero _).symm
      · exact hv.ne (by simp [Fin.ext_iff])
      · exact hv.ne (by simp [Fin.ext_iff])
    rw [Fin.sum_univ_succ, Nat.cast_succ,
      show 4 * ((k : ℝ) + 1) + 1 = 4 * k + 1 + 4 by ring]
    exact combine (by positivity) (hn _ _) h tail

end S211Aux

open S211Aux

theorem S211 : QPCP.Statement.S211 := by
  intro n d ℓ h v hp hs hℓ hv place ψ
  cases ℓ with
  | zero => exact (Nat.not_succ_le_zero _ hℓ).elim
  | succ k =>
    let D := fun a b => size (place a b *ᵥ ψ)
    have he (a b) (hab : a ≠ b) : energyOn (place a b) ψ = D a b ^ 2 :=
      energy_eq_size_sq (projection hab hp) ψ
    rw [he _ _ (hv.ne (by simp [Fin.ext_iff])), Nat.cast_succ,
      show 4 * ((k : ℝ) + 1) - 3 = 4 * k + 1 by ring]
    have edge (j : Fin (k + 1)) := he (v j.castSucc) (v j.succ)
      (hv.ne (by simp [Fin.ext_iff]))
    simp only [edge]
    exact path D (fun _ _ => norm_nonneg _) (step hp hs ψ) k v hv

end QPCP.Proof
