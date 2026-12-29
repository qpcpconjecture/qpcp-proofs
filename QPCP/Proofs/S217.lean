import QPCP.Statements

namespace QPCP.Proof

open Matrix Finset
open scoped ComplexOrder

-- Continuation 19, Proposition 15.7. Sum the change in the diagonal
-- when just one bit is flipped. The common scalar shift cancels.
namespace S217Aux

private noncomputable def oneBit {r : ℕ} (i : Fin r) : Config r := Pi.single i 1

private theorem norm_sum {ι : Type} [Fintype ι] (v : ι → ℂ) :
    (star v ⬝ᵥ v).re = ∑ x, Complex.normSq (v x) := by
  simp [dotProduct, Complex.re_sum, Complex.normSq_apply]

private theorem test {n : ℕ} (D : Op n) {c : ℝ} (hc : 0 ≤ c)
    (small : ∀ v : Config n → ℂ,
      (star (D *ᵥ v) ⬝ᵥ (D *ᵥ v)).re ≤ c ^ 2 * (star v ⬝ᵥ v).re)
    (x : Config n) : |(D x x).re| ≤ c := by
  have h := small (Pi.single x 1)
  rw [norm_sum, norm_sum, mulVec_single_one] at h
  have unit : ∑ y, Complex.normSq ((Pi.single x 1 : Config n → ℂ) y) = 1 := by
    rw [sum_eq_single_of_mem x (mem_univ _)]
    · simp
    · intro y _ hy
      simp [hy]
  rw [unit, mul_one] at h
  apply (sq_le_sq₀ (abs_nonneg _) hc).mp
  rw [sq_abs]
  have b : (D x x).re ^ 2 ≤ Complex.normSq (D x x) := by
    rw [Complex.normSq_apply, sq]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  exact b.trans ((single_le_sum (f := fun y => Complex.normSq (D y x))
    (fun _ _ => Complex.normSq_nonneg _) (mem_univ x)).trans h)

-- The probability of exactly one failure is at most one, including
-- when some of the success probabilities vanish.
private theorem one_failure {r : ℕ} (p : Fin r → ℝ)
    (lo : ∀ i, 0 ≤ p i) (hi : ∀ i, p i ≤ 1) (S : Finset (Fin r)) :
    ∑ i ∈ S, (1 - p i) * ∏ j ∈ S.erase i, p j ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S h ih =>
    have e (j) (hj : j ∈ S) : (insert i S).erase j = insert i (S.erase j) :=
      erase_insert_of_ne (ne_of_mem_of_not_mem hj h).symm
    rw [sum_insert h, erase_insert h]
    have rest : ∑ j ∈ S, (1 - p j) * ∏ a ∈ (insert i S).erase j, p a =
        p i * ∑ j ∈ S, (1 - p j) * ∏ a ∈ S.erase j, p a := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [e j hj, prod_insert (fun hx => h (mem_of_mem_erase hx)), mul_left_comm]
    rw [rest]
    have le := prod_le_one₀ (s := S) (fun j _ => lo j) (fun j _ => hi j)
    exact (add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr (hi i)) le)
      (mul_le_of_le_one_right (lo i) ih)).trans_eq (sub_add_cancel _ _)

private noncomputable def value {r : ℕ} (E : Fin r → Matrix (Fin 2) (Fin 2) ℂ)
    (x : Config r) := ∏ i, (E i (x i) (x i)).re

private theorem contrast {r : ℕ} (E : Fin r → Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ i, (E i).PosSemidef) (hc : ∀ i, (1 - E i).PosSemidef) :
    ∑ i, (value E (oneBit i) - value E 0) ≤ 1 := by
  let p (i) := (E i 0 0).re
  have lo (i) : 0 ≤ p i := (Complex.le_def.mp ((h i).diag_nonneg (i := 0))).1
  have hi (i) (a : Fin 2) : (E i a a).re ≤ 1 := by
    have z := (Complex.le_def.mp ((hc i).diag_nonneg (i := a))).1
    simpa using z
  refine le_trans (sum_le_sum fun i _ => ?_) (one_failure p lo (fun j => hi j 0) univ)
  have val : value E (oneBit i) =
      (E i 1 1).re * ∏ j ∈ univ.erase i, p j := by
    unfold value
    rw [← mul_prod_erase _ _ (mem_univ i)]
    simp only [oneBit, Pi.single_eq_same]
    congr 1
    exact prod_congr rfl fun j hj' => by simp [p, (mem_erase.mp hj').1]
  rw [val, show value E 0 = p i * ∏ j ∈ univ.erase i, p j from
    (mul_prod_erase _ _ (mem_univ i)).symm, ← sub_mul]
  exact mul_le_mul_of_nonneg_right (sub_le_sub (hi i 1) le_rfl)
    (prod_nonneg fun j _ => lo j)

end S217Aux

open S217Aux

theorem S217 : QPCP.Statement.S217 := by
  intro r N E w β δ hp hc hw hd _ G Q D bound
  have diag (x : Config r) : (G x x).re = ∑ α, w α * value (E α) x := by
    simp only [G, Matrix.sum_apply, Matrix.smul_apply, of_apply, smul_eq_mul,
      Complex.re_sum, Complex.re_ofReal_mul]
    refine sum_congr rfl fun α _ => ?_
    have real (i) : E α i (x i) (x i) = ((E α i (x i) (x i)).re : ℂ) := by
      have eq := (Complex.le_def.mp ((hp α i).diag_nonneg (i := x i))).2
      exact Complex.ext rfl eq.symm
    have eq : ∏ i, E α i (x i) (x i) = (value (E α) x : ℂ) := by
      rw [value, Complex.ofReal_prod]
      exact prod_congr rfl fun i _ => real i
    rw [eq, Complex.ofReal_re]
  have q0 : Q 0 0 = 0 := by simp [Q]
  have q1 (i : Fin r) : Q (oneBit i) (oneBit i) = 1 := by
    unfold Q
    rw [Matrix.sub_apply, one_apply_eq, of_apply]
    rw [prod_eq_zero (mem_univ i) (by simp [oneBit]), sub_zero]
  have err (x : Config r) : |(G x x).re - (β + (Q x x).re)| ≤ δ := by
    simpa [D] using test D hd bound x
  have low (i : Fin r) : 1 - 2 * δ ≤ (G (oneBit i) (oneBit i)).re - (G 0 0).re := by
    have h := (abs_le.mp (err (oneBit i))).1
    have a := (abs_le.mp (err 0)).2
    rw [q1, Complex.one_re] at h
    rw [q0, Complex.zero_re] at a
    linarith only [a, h]
  calc
    _ = ∑ _ : Fin r, (1 - 2 * δ) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ i, ((G (oneBit i) (oneBit i)).re - (G 0 0).re) := sum_le_sum fun i _ => low i
    _ = ∑ α, w α * ∑ i, (value (E α) (oneBit i) - value (E α) 0) := by
      simp only [diag, ← sum_sub_distrib, Finset.mul_sum, mul_sub]
      rw [sum_comm]
    _ ≤ _ := sum_le_sum fun α _ =>
      mul_le_of_le_one_right (hw α) (contrast (E α) (hp α) (hc α))

end QPCP.Proof
