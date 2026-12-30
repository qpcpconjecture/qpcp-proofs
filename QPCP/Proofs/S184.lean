import QPCP.Statements

namespace QPCP.Proof

open Finset Matrix
open scoped ComplexOrder

-- Volume I, Proposition 3.3. First separate the sequence average
-- from the two-dimensional calculation.
namespace S184Aux

private noncomputable def seq (h : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    {t : ℕ} (i : Fin t → Fin 2) :=
  (List.ofFn fun j => 1 - h (i j)).reverse.prod

private noncomputable def survive (h : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (t : ℕ) :=
  (1 / 2 : ℂ) ^ t • ∑ i : Fin t → Fin 2, (seq h i)ᴴ * seq h i

private theorem reject (h : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (t : ℕ) :
    (1 / 2 : ℂ) ^ t • ∑ i : Fin t → Fin 2, (1 - (seq h i)ᴴ * seq h i) =
      1 - survive h t := by
  unfold survive
  rw [sum_sub_distrib, smul_sub, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow,
    one_div, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_pow, one_smul]

private theorem recur (h : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (t : ℕ) :
    survive h (t + 1) =
      (1 / 2 : ℂ) • ∑ j, (1 - h j)ᴴ * survive h t * (1 - h j) := by
  let f := Fin.consEquiv (fun _ : Fin (t + 1) => Fin 2)
  have step (j : Fin 2) (i : Fin t → Fin 2) :
      seq h (f (j, i)) = seq h i * (1 - h j) := by
    simp [seq, f, List.ofFn_succ]
  unfold survive
  rw [← f.sum_comp, Fintype.sum_prod_type, pow_succ', mul_smul]
  simp only [step, conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum, Matrix.mul_assoc]

private noncomputable def sym (a z b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a, z; z, b]

-- A rank-one matrix turns a diagonal input into a scalar multiple of itself.
private theorem sandwich {a z b : ℂ} (ha : star a = a) (hz : star z = z) (hb : star b = b)
    (hs : z ^ 2 = a * b) (x y : ℂ) :
    (sym a z b)ᴴ * sym x 0 y * sym a z b = (a * x + b * y) • sym a z b := by
  have self : (sym a z b)ᴴ = sym a z b := by
    rw [← Matrix.ext_iff]
    simp [sym, Fin.forall_fin_two, conjTranspose_apply]
    exact ⟨⟨ha, hz⟩, hz, hb⟩
  rw [self]
  simp [sym]
  exact ⟨⟨by linear_combination y * hs, by ring⟩, by ring, by linear_combination x * hs⟩

private theorem avg (a z b : ℂ) :
    (1 / 2 : ℂ) • (sym a (-z) b + sym a z b) = sym a 0 b := by
  simp [sym]
  exact ⟨by ring, by ring⟩

-- The two signs give the same scalar. Their off-diagonal entries cancel.
private theorem diagonal_step (h : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    {a z b : ℂ} (ha : star a = a) (hz : star z = z) (hb : star b = b)
    (hs : z ^ 2 = a * b) (p : 1 - h 0 = sym a (-z) b) (q : 1 - h 1 = sym a z b)
    (t : ℕ) {x y : ℂ} (ht : survive h t = sym x 0 y) :
    survive h (t + 1) = (a * x + b * y) • sym a 0 b := by
  rw [recur, Fin.sum_univ_two, p, q, ht, sandwich ha hz hb hs,
    sandwich ha (by rw [star_neg, hz]) hb (by rw [neg_sq, hs]),
    ← smul_add, smul_comm, avg]

private theorem diagonal_min (a b : ℝ) (hab : a ≤ b) :
    (∀ v : Fin 2 → ℂ, a * (star v ⬝ᵥ v).re ≤ energyOn (sym a 0 b) v) ∧
      ∃ v : Fin 2 → ℂ, IsStateOn v ∧ energyOn (sym a 0 b) v = a := by
  constructor
  · intro v
    have nonneg : 0 ≤ (star (v 1) * v 1).re :=
      (Complex.le_def.mp (star_mul_self_nonneg _)).1
    have term (r : ℝ) (w : ℂ) :
        (star w * ((r : ℂ) * w)).re = r * (star w * w).re := by
      rw [mul_left_comm, Complex.re_ofReal_mul]
    simp only [energyOn, dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, sym, of_apply,
      cons_val_zero, cons_val_one, zero_mul, add_zero, zero_add, Complex.add_re, term]
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hab nonneg)
  · refine ⟨![1, 0], ?_, ?_⟩ <;>
      simp [IsStateOn, energyOn, sym, mulVec, dotProduct, Fin.sum_univ_two]

-- After the first test the diagonal is proportional to (a,b).
-- Every later test therefore multiplies it by a² + b².
private theorem power (h : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    {a z b : ℂ} (ha : star a = a) (hz : star z = z) (hb : star b = b)
    (hs : z ^ 2 = a * b) (p : 1 - h 0 = sym a (-z) b) (q : 1 - h 1 = sym a z b)
    (hu : a + b = 1) (t : ℕ) :
    survive h (t + 1) = (a ^ 2 + b ^ 2) ^ t • sym a 0 b := by
  have step := diagonal_step h ha hz hb hs p q
  induction t with
  | zero =>
    have init : survive h 0 = sym 1 0 1 := by
      simp [survive, seq]
      exact one_fin_two
    rw [step 0 init, mul_one, mul_one, hu, pow_zero]
  | succ t ih =>
    have scale (k : ℂ) : k • sym a 0 b = sym (k * a) 0 (k * b) := by
      simp [sym]
    rw [scale] at ih
    rw [step (t + 1) ih, pow_succ]
    congr 1
    ring

private theorem outer (u v : ℂ) (hu : star u = u) (hv : star v = v) :
    vecMulVec ![u, v] (star ![u, v]) = sym (u ^ 2) (u * v) (v ^ 2) := by
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, sym, vecMulVec_apply, Pi.star_apply, of_apply, cons_val_zero,
    cons_val_one, hu, hv, sq, mul_comm, and_self]

private theorem flip (a z b : ℂ) (hab : a + b = 1) :
    1 - sym b z a = sym a (-z) b := by
  rw [one_fin_two]
  simp [sym, ← hab]

end S184Aux

open S184Aux

theorem S184 : QPCP.Statement.S184 := by
  intro e t he he' ht
  obtain _ | t := t
  · exact (Nat.not_succ_le_zero _ ht).elim
  intro s c up um h H Qm B lamB
  have ss : s ^ 2 = (e : ℂ) := by
    unfold s
    rw [← Complex.ofReal_pow, Real.sq_sqrt he.le]
  have cc : c ^ 2 = ((1 - e : ℝ) : ℂ) := by
    unfold c
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith only [he'])]
  have hs : star s = s := by simp [s]
  have hc : star c = c := by simp [c]
  have pos : h 0 = sym e (s * c) (1 - e : ℝ) := by
    rw [← ss, ← cc]
    exact outer s c hs hc
  have neg : h 1 = sym e (-(s * c)) (1 - e : ℝ) := by
    have a := outer (-s) c (by rw [star_neg, hs]) hc
    rw [neg_sq, ss, cc, neg_mul] at a
    exact a
  have le : e ≤ 1 - e := by linarith only [he']
  constructor
  · unfold H
    rw [pos, neg, add_comm, avg]
    exact diagonal_min _ _ le
  let r := (1 - e) ^ 2 + e ^ 2
  have hu : ((1 - e : ℝ) : ℂ) + e = 1 := by simp
  have p := (congrArg (fun A => 1 - A) pos).trans (flip _ _ _ hu)
  have q := (congrArg (fun A => 1 - A) neg).trans (flip _ _ _ hu)
  rw [neg_neg] at q
  have dx : (s * c) ^ 2 = ((1 - e : ℝ) : ℂ) * e := by rw [mul_pow, ss, cc, mul_comm]
  have dz : star (s * c) = s * c := by rw [star_mul, hs, hc, mul_comm]
  have survival := power h (by simp) dz (by simp) dx p q hu t
  -- Both minima occur at the first basis vector, including at t + 1 = 1.
  have bform : B = sym (↑(1 - (1 - e) * r ^ t) : ℂ) 0 (↑(1 - e * r ^ t) : ℂ) := by
    rw [show B = 1 - survive h (t + 1) from reject h _, survival, ← Matrix.ext_iff]
    simp [Fin.forall_fin_two, sym, r, mul_comm]
  have lform : lamB = 1 - (1 - e) * r ^ t := by
    unfold lamB
    rw [Nat.add_sub_cancel, show 1 - 2 * e + 2 * e ^ 2 = r by unfold r; ring]
  rw [lform, bform]
  exact diagonal_min _ _ (sub_le_sub_left (mul_le_mul_of_nonneg_right le
    (pow_nonneg (show 0 ≤ r by unfold r; positivity) _)) _)

end QPCP.Proof
