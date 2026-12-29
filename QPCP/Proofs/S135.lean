import QPCP.Statements

namespace QPCP.Proof

open Matrix Finset Function
open scoped ComplexOrder Kronecker

-- Continuation 51, E17. The expectation and positivity arguments
-- work for arbitrary lowering maps. Only the last part uses their entries.
namespace S135Aux

private theorem form {α : Type} [Fintype α] [DecidableEq α] {L d : ℕ}
    (a : Fin L → Matrix α α ℂ) (K : Fin L → Fin L → Matrix (Fin d) (Fin d) ℂ)
    (ψ : α × Fin d → ℂ) :
    star ψ ⬝ᵥ ((∑ i, ∑ j, ((a i)ᴴ * a j) ⊗ₖ K i j) *ᵥ ψ) =
      ∑ i, ∑ j, star ((a i ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ) ⬝ᵥ
        (((1 : Matrix α α ℂ) ⊗ₖ K i j) *ᵥ ((a j ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ)) := by
  simp only [sum_mulVec, dotProduct_sum, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]

private theorem positive {α : Type} [Fintype α] {L d : ℕ}
    (a : Fin L → Matrix α α ℂ) (K : Fin L → Fin L → Matrix (Fin d) (Fin d) ℂ)
    (M : Matrix (Fin L × Fin d) (Fin L × Fin d) ℂ)
    (entry : ∀ i j p q, M (i, p) (j, q) = K i j p q) (h : M.PosSemidef) :
    (∑ i, ∑ j, ((a i)ᴴ * a j) ⊗ₖ K i j).PosSemidef := by
  -- Keep z as a reference index. Each slice contributes T zᴴ M T z.
  let T (z : α) : Matrix (Fin L × Fin d) (α × Fin d) ℂ :=
    Matrix.of fun p q => if p.2 = q.2 then a p.1 z q.1 else 0
  have gram (z x y : α) (p q : Fin d) :
      ((T z)ᴴ * M * T z) (x, p) (y, q) =
        ∑ i, ∑ j, star (a i z x) * (K i j p q * a j z y) := by
    rw [Matrix.mul_assoc]
    simp [T, Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply,
      mul_ite, apply_ite (starRingEnd ℂ), ite_mul, entry, Finset.mul_sum]
  have eq : (∑ i, ∑ j, ((a i)ᴴ * a j) ⊗ₖ K i j) = ∑ z, (T z)ᴴ * M * T z := by
    ext ⟨x, p⟩ ⟨y, q⟩
    simp only [Matrix.sum_apply, gram, kronecker_apply, Matrix.mul_apply,
      conjTranspose_apply, Finset.sum_mul]
    rw [sum_comm (f := fun z i => ∑ j, star (a i z x) * (K i j p q * a j z y))]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun z _ => by ring
  rw [eq]
  exact posSemidef_sum _ fun z _ => h.conjTranspose_mul_mul_same _

private theorem on_column {α : Type} [Fintype α] [DecidableEq α] {d : ℕ}
    (A : Matrix α α ℂ) (M : Matrix (Fin d) (Fin d) ℂ) (e x : α) (v : Fin d → ℂ) (p : Fin d) :
    ((A ⊗ₖ M) *ᵥ (fun q => if q.1 = e then v q.2 else 0)) (x, p) =
      A x e * (M *ᵥ v) p := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_assoc,
    Finset.mul_sum]

end S135Aux

open S135Aux

theorem S135 : QPCP.Statement.S135 := by
  intro L d K a M H e
  refine ⟨form a K, positive a K M (fun _ _ _ _ => rfl), ?_⟩
  intro j v
  -- A lowering map sends the matching one-particle state to the
  -- vacuum, and kills every other one-particle state.
  have lower (k : Fin L) (y : Fin L → Fin 2) :
      a k y (e j) = if k = j ∧ y = 0 then 1 else 0 := by
    have eq : y k = 0 ∧ e j = update y k 1 ↔ k = j ∧ y = 0 := by
      constructor
      · rintro ⟨hy, h⟩
        have kj : k = j := by
          by_contra ne
          have b := congrFun h k
          simp [e, ne] at b
        refine ⟨kj, ?_⟩
        funext l
        by_cases hl : l = k
        · subst l
          exact hy
        · have b := congrFun h l
          rw [← kj] at b
          simpa [e, hl] using b.symm
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
    simp only [a, of_apply, eq]
  have step (i k : Fin L) (x : Fin L → Fin 2) :
      ((a i)ᴴ * a k) x (e j) = if k = j then (if x = e i then 1 else 0) else 0 := by
    rw [Matrix.mul_apply]
    by_cases h : k = j
    · simp [lower, h, mul_ite, conjTranspose_apply]
      simp [a, e, apply_ite (starRingEnd ℂ)]
    · simp [lower, h]
  funext ⟨x, p⟩
  simp only [H, sum_mulVec, Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  have col (k : Fin L) := on_column ((a i)ᴴ * a k) (K i k) (e j) x v p
  refine (sum_congr rfl fun k _ => col k).trans ?_
  simp [step, ite_mul]

end QPCP.Proof
