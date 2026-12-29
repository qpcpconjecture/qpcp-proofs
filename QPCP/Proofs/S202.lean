import QPCP.Statements

namespace QPCP.Proof

open Matrix Finset
open scoped ComplexOrder Kronecker

-- Continuation 49, Proposition 18.1. Use the vector of slice lengths for
-- the lower bound and a parity-twisted product vector for the upper bound.
namespace S202Aux

private noncomputable def shift {n : ℕ} (b : Config n) : Op n :=
  Matrix.of fun z z' => if z' = z + b then 1 else 0

private theorem shift_apply {n : ℕ} (b : Config n) (x : Config n → ℂ) (z : Config n) :
    (shift b *ᵥ x) z = x (z + b) := by
  simp [shift, Matrix.mulVec, dotProduct, ite_mul]

private theorem energy_add {ι : Type} [Fintype ι] (A B : Matrix ι ι ℂ) (x : ι → ℂ) :
    energyOn (A + B) x = energyOn A x + energyOn B x := by
  rw [energyOn, add_mulVec, dotProduct_add, Complex.add_re]
  rfl

private theorem tests {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (w : Fin k → ℝ) (U : Fin k → Matrix ι ι ℂ) {v : ι → ℂ} (hv : IsStateOn v) :
    energyOn (∑ i, ((w i / 2 : ℝ) : ℂ) • (1 - U i)) v =
      ∑ i, w i / 2 * (1 - energyOn (U i) v) := by
  simp only [energyOn, sum_mulVec, smul_mulVec, sub_mulVec, one_mulVec, dotProduct_sum,
    dotProduct_smul, dotProduct_sub, show star v ⬝ᵥ v = 1 from hv, smul_eq_mul,
    Complex.re_sum, Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re]

private noncomputable def len {ι : Type} [Fintype ι] (v : ι → ℂ) :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖

private theorem len_sq {ι : Type} [Fintype ι] (v : ι → ℂ) :
    len v ^ 2 = (star v ⬝ᵥ v).re := by
  unfold len
  rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rfl

private theorem cs {ι : Type} [Fintype ι] (u v : ι → ℂ) :
    (star u ⬝ᵥ v).re ≤ len u * len v := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp]
  exact re_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u : EuclideanSpace ℂ ι) (WithLp.toLp 2 v)

private theorem shift_le {n : ℕ} (b : Config n) {x : Config n → ℂ} (hx : IsStateOn x) :
    energyOn (shift b) x ≤ 1 := by
  have hu : star (shift b *ᵥ x) ⬝ᵥ (shift b *ᵥ x) = 1 := by
    simp only [dotProduct, Pi.star_apply, shift_apply]
    exact (Equiv.sum_comp (Equiv.addRight b) (fun z => star (x z) * x z)).trans hx
  have unit {y : Config n → ℂ} (h : star y ⬝ᵥ y = 1) : len y = 1 := by
    rw [← sq_eq_sq₀ (show 0 ≤ len y from norm_nonneg _) zero_le_one,
      len_sq, h, Complex.one_re, one_pow]
  refine (cs x (shift b *ᵥ x)).trans ?_
  rw [unit hx, unit hu, one_mul]

-- The classical vector records the norm of every proof-register slice.
private noncomputable def collapse {α β : Type} [Fintype β] (v : α × β → ℂ) (z : α) : ℂ :=
  len (fun j => v (z, j))

private theorem slice_norm {α β : Type} [Fintype β] (v : α × β → ℂ) (z : α) :
    star (collapse v z) * collapse v z = ∑ j, star (v (z, j)) * v (z, j) := by
  let u (j : β) := v (z, j)
  have h : star u ⬝ᵥ u = ((len u ^ 2 : ℝ) : ℂ) :=
    Complex.ext (len_sq u).symm (Complex.le_def.mp (dotProduct_star_self_nonneg u)).2.symm
  change star (len u : ℂ) * (len u : ℂ) = star u ⬝ᵥ u
  rw [h, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow, sq]

private theorem collapse_state {α β : Type} [Fintype α] [Fintype β]
    {v : α × β → ℂ} (hv : IsStateOn v) : IsStateOn (collapse v) := by
  unfold IsStateOn dotProduct at *
  rw [Fintype.sum_prod_type] at hv
  simpa only [Pi.star_apply, slice_norm] using hv

private theorem collapse_diag {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (d : α → ℂ) (v : α × β → ℂ) :
    energyOn (diagonal d ⊗ₖ (1 : Matrix β β ℂ)) v = energyOn (diagonal d) (collapse v) := by
  have act (z : α) (j : β) :
      ((diagonal d ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ v) (z, j) = d z * v (z, j) := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, diagonal_apply,
      Matrix.one_apply, ite_mul, mul_ite]
  unfold energyOn dotProduct
  rw [Fintype.sum_prod_type]
  apply congrArg Complex.re
  refine sum_congr rfl fun z _ => ?_
  simp only [Pi.star_apply, act, mulVec_diagonal]
  rw [mul_left_comm _ (d z), slice_norm, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem collapse_shift {n : ℕ} {β : Type} [Fintype β]
    (b : Config n) (U : Matrix β β ℂ)
    (hu : ∀ y : β → ℂ, (star (U *ᵥ y) ⬝ᵥ (U *ᵥ y)).re ≤ (star y ⬝ᵥ y).re)
    (v : Config n × β → ℂ) :
    energyOn (shift b ⊗ₖ U) v ≤ energyOn (shift b) (collapse v) := by
  let r (z : Config n) (j : β) := v (z, j)
  have act (z : Config n) (j : β) : ((shift b ⊗ₖ U) *ᵥ v) (z, j) = (U *ᵥ r (z + b)) j := by
    simp [shift, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul, r]
  have bound (y : β → ℂ) : len (U *ᵥ y) ≤ len y := by
    rw [← sq_le_sq₀ (show 0 ≤ len (U *ᵥ y) from norm_nonneg _)
      (show 0 ≤ len y from norm_nonneg _), len_sq, len_sq]
    exact hu y
  unfold energyOn dotProduct
  rw [Fintype.sum_prod_type, Complex.re_sum, Complex.re_sum]
  refine sum_le_sum fun z _ => ?_
  simp only [Pi.star_apply, act, shift_apply]
  change (star (r z) ⬝ᵥ (U *ᵥ r (z + b))).re ≤
    (star (len (r z) : ℂ) * (len (r (z + b)) : ℂ)).re
  rw [Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.ofReal_re]
  exact (cs _ _).trans (mul_le_mul_of_nonneg_left (bound _) (norm_nonneg _))

-- Expectations on product inputs factor when the proof-side matrix
-- is Hermitian, since its expectation is real.
private def pair {α β : Type} (x : α → ℂ) (y : β → ℂ) (z : α × β) := x z.1 * y z.2

private theorem pair_dot {α β : Type} [Fintype α] [Fintype β]
    (x u : α → ℂ) (y v : β → ℂ) :
    star (pair x y) ⬝ᵥ pair u v = (star x ⬝ᵥ u) * (star y ⬝ᵥ v) := by
  unfold dotProduct
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Pi.star_apply, pair, star_mul]
  ac_rfl

private theorem pair_state {α β : Type} [Fintype α] [Fintype β]
    {x : α → ℂ} {y : β → ℂ} (hx : IsStateOn x) (hy : IsStateOn y) :
    IsStateOn (pair x y) := by
  unfold IsStateOn at *
  rw [pair_dot, hx, hy, one_mul]

private theorem pair_energy {α β : Type} [Fintype α] [Fintype β]
    (A : Matrix α α ℂ) {B : Matrix β β ℂ} (hb : B.IsHermitian)
    (x : α → ℂ) (y : β → ℂ) :
    energyOn (A ⊗ₖ B) (pair x y) = energyOn A x * energyOn B y := by
  have he : (A ⊗ₖ B) *ᵥ pair x y = pair (A *ᵥ x) (B *ᵥ y) := by
    funext ⟨i, j⟩
    simp only [pair, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply]
    rw [Finset.sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  have hr : (star y ⬝ᵥ (B *ᵥ y)).im = 0 :=
    (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr (hb.star_dotProduct_mulVec_comm y y)
  unfold energyOn
  rw [he, pair_dot, Complex.mul_re, hr, mul_zero, sub_zero]

private theorem id_energy {α : Type} [Fintype α] [DecidableEq α]
    {x : α → ℂ} (hx : IsStateOn x) : energyOn (1 : Matrix α α ℂ) x = 1 := by
  rw [energyOn, one_mulVec, show star x ⬝ᵥ x = 1 from hx, Complex.one_re]

private noncomputable def parity {n : ℕ} (x z : Config n) : ℝ :=
  (-1 : ℝ) ^ (∑ l, (x l).val * (z l).val)

-- Each mask shift multiplies a parity character by a fixed sign.
private theorem parity_add {n : ℕ} (x z b : Config n) :
    parity x (z + b) = parity x z * parity x b := by
  have bit (j : ℕ) : (-1 : ℝ) ^ (j % 2) = (-1 : ℝ) ^ j := by
    calc
      _ = (-1 : ℝ) ^ (j % 2 + 2 * (j / 2)) := by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  unfold parity
  rw [← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Fin.val_add, Nat.mul_comm (x i).val, pow_mul, bit, pow_add, mul_pow]

private noncomputable def twist {n : ℕ} (x : Config n) (v : Config n → ℂ) (z : Config n) :=
  (parity x z : ℂ) * v z

private theorem twist_dot {n : ℕ} (x : Config n) (v w : Config n → ℂ) :
    star (twist x v) ⬝ᵥ twist x w = star v ⬝ᵥ w := by
  unfold dotProduct
  refine sum_congr rfl fun z _ => ?_
  have hs : (parity x z : ℂ) * (parity x z : ℂ) = 1 := by
    unfold parity
    push_cast
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  simp only [twist, Pi.star_apply, star_mul, Complex.star_def, Complex.conj_ofReal]
  rw [mul_assoc, ← mul_assoc (parity x z : ℂ), hs, one_mul]

private theorem twist_diag {n : ℕ} (x : Config n) (d v : Config n → ℂ) :
    energyOn (diagonal d) (twist x v) = energyOn (diagonal d) v := by
  have he : diagonal d *ᵥ twist x v = twist x (diagonal d *ᵥ v) := by
    funext z
    simp only [twist, mulVec_diagonal, mul_left_comm]
  rw [energyOn, he, twist_dot]
  rfl

private theorem twist_shift {n : ℕ} (x b : Config n) (v : Config n → ℂ) :
    energyOn (shift b) (twist x v) = parity x b * energyOn (shift b) v := by
  have he : shift b *ᵥ twist x v = (parity x b : ℂ) • twist x (shift b *ᵥ v) := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, twist, shift_apply, parity_add, Complex.ofReal_mul]
    rw [mul_comm _ (parity x b : ℂ), mul_assoc]
  rw [energyOn, he, dotProduct_smul, twist_dot, smul_eq_mul, Complex.re_ofReal_mul]
  rfl

private noncomputable def flat (n : ℕ) (_ : Config n) : ℂ := 1 / (Real.sqrt (2 ^ n) : ℂ)

private theorem flat_state (n : ℕ) : IsStateOn (flat n) := by
  have hd : ((Real.sqrt (2 ^ n) : ℝ) : ℂ) ^ 2 = 2 ^ n := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    norm_cast
  unfold IsStateOn dotProduct
  simp only [Pi.star_apply, flat, Complex.star_def, map_div₀, map_one, Complex.conj_ofReal,
    ← sq, div_pow, hd, one_pow, sum_const, card_univ, nsmul_eq_mul]
  simp [Config]

private theorem flat_shift {n : ℕ} (b : Config n) : energyOn (shift b) (flat n) = 1 := by
  have h : shift b *ᵥ flat n = flat n := funext fun z => shift_apply b (flat n) z
  rw [energyOn, h, show star (flat n) ⬝ᵥ flat n = 1 from flat_state n, Complex.one_re]

end S202Aux

open S202Aux

theorem S202 : QPCP.Statement.S202 := by
  intro n p k a B U mask w hB hU hc hw X A K H L xs
  have formH (v : Config n × Fin p → ℂ) :
      energyOn H v = energyOn (A ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) v + energyOn K v :=
    energy_add _ _ _
  have testK {v : Config n × Fin p → ℂ} (hv : IsStateOn v) :
      energyOn K v = (∑ i, w i / 2 * (1 - energyOn (shift (mask i) ⊗ₖ U i) v)) +
        energyOn (1 ⊗ₖ B) v := by
    unfold K
    rw [energy_add, tests w _ hv]
    rfl
  have testL {v : Config n → ℂ} (hv : IsStateOn v) :
      energyOn L v = energyOn A v + ∑ i, w i / 2 * (1 - energyOn (shift (mask i)) v) := by
    unfold L
    rw [energy_add, tests w _ hv]
    rfl
  constructor
  · intro v hv
    have h := collapse_state hv
    refine ⟨collapse v, h, ?_⟩
    have hpos : (0 : ℝ) ≤ energyOn ((1 : Op n) ⊗ₖ B) v :=
      (Complex.le_def.mp
        (((PosSemidef.one : (1 : Op n).PosSemidef).kronecker hB).dotProduct_mulVec_nonneg v)).1
    rw [testL h, formH, testK hv]
    unfold A
    rw [collapse_diag]
    refine add_le_add_right (le_trans (sum_le_sum fun i _ => ?_) (le_add_of_nonneg_right hpos)) _
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (collapse_shift _ _ (hc i) v) _)
      (half_pos (hw i)).le
  · intro ψ x φ hψ hφ
    let v := pair (twist x ψ) φ
    let u := pair (twist x (flat n)) φ
    have ht (z : Config n → ℂ) (hz : IsStateOn z) : IsStateOn (twist x z) :=
      (twist_dot x z z).trans hz
    have hv : IsStateOn v := pair_state (ht ψ hψ) hφ
    have hu : IsStateOn u := pair_state (ht _ (flat_state n)) hφ
    have xu : xs x φ = u := by
      funext z
      simp [xs, u, pair, twist, parity, flat, div_eq_mul_inv]
    let Y (i : Fin k) := shift (mask i) ⊗ₖ U i
    have compare (i : Fin k) : 1 - energyOn (Y i) v ≤
        (1 - energyOn (shift (mask i)) ψ) + (1 - energyOn (Y i) u) := by
      have hx := shift_le (mask i) hψ
      have hy : energyOn (Y i) u ≤ 1 :=
        (collapse_shift _ _ (hc i) u).trans (shift_le _ (collapse_state hu))
      have fact : energyOn (Y i) v = energyOn (shift (mask i)) ψ * energyOn (Y i) u := by
        unfold Y v u
        rw [pair_energy _ (hU i), pair_energy _ (hU i), twist_shift, twist_shift, flat_shift,
          mul_one]
        ac_rfl
      rw [fact]
      -- For x,y ≤ 1, write 1 - xy as (1 - x) + x(1 - y).
      refine le_trans ?_ (add_le_add_right (mul_le_of_le_one_left (sub_nonneg.mpr hy) hx) _)
      rw [mul_sub, mul_one, sub_add_sub_cancel]
    have weighted := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (compare i) (half_pos (hw i)).le
    simp only [mul_add, sum_add_distrib, Y] at weighted
    have data : energyOn (A ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) v = energyOn A ψ := by
      unfold v A
      rw [pair_energy _ isHermitian_one, id_energy hφ, mul_one, twist_diag]
    have proofSide : energyOn ((1 : Op n) ⊗ₖ B) v = energyOn ((1 : Op n) ⊗ₖ B) u := by
      unfold v u
      rw [pair_energy _ hB.isHermitian, pair_energy _ hB.isHermitian,
        id_energy (ht ψ hψ), id_energy (ht _ (flat_state n))]
    refine ⟨v, hv, ?_⟩
    rw [formH, data, testK hv, testL hψ, xu, testK hu, proofSide,
      add_assoc (energyOn A ψ)]
    refine add_le_add_right ?_ _
    rw [← add_assoc]
    exact add_le_add_left weighted _

end QPCP.Proof
