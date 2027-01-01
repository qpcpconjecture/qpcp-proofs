import QPCP.Statements

namespace QPCP.Proof

open Finset AddChar
open scoped ComplexConjugate

-- Continuation 51, C13. Work with the unnormalized transform throughout,
-- so Plancherel contributes the same factor n² to every energy.
namespace S153Aux

private noncomputable def mass {I : Type} [Fintype I] (f : I → ℂ) :=
  ∑ v, ‖f v‖ ^ 2

private noncomputable def cost {I : Type} [Fintype I] (f : I → ℂ) (g : I → I) :=
  mass (fun v => f (g v) - f v)

private noncomputable def chi {n : ℕ} [NeZero n] (p v : ZMod n × ZMod n) :=
  ZMod.stdAddChar (p.1 * v.1 + p.2 * v.2)

private noncomputable def ft {n : ℕ} [NeZero n] (f : ZMod n × ZMod n → ℂ)
    (p : ZMod n × ZMod n) := ∑ v, chi p v * f v

private theorem freq_zero {n : ℕ} [NeZero n] (f : ZMod n × ZMod n → ℂ) :
    ft f (0, 0) = ∑ v, f v := by simp [ft, chi]

private theorem orthogonal {n : ℕ} [NeZero n] (v w : ZMod n × ZMod n) :
    ∑ p, conj (chi p v) * chi p w = if v = w then (n : ℂ) ^ 2 else 0 := by
  have neg (x : ZMod n) : conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
    rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, map_neg_eq_inv, Circle.coe_inv_eq_conj]
  have sumχ (a b : ZMod n) :
      ∑ k, ZMod.stdAddChar ((b - a) * k) = if a = b then (n : ℂ) else 0 := by
    by_cases h : a = b
    · simp [h, ZMod.card]
    rw [ite_eq_right h]
    exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n (sub_ne_zero.mpr (Ne.symm h)))
  have e (p : ZMod n × ZMod n) :
      conj (chi p v) * chi p w = ZMod.stdAddChar ((w.1 - v.1) * p.1) *
        ZMod.stdAddChar ((w.2 - v.2) * p.2) := by
    unfold chi
    rw [neg, ← map_add_eq_mul, ← map_add_eq_mul]
    congr 1
    ring
  simp_rw [e, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sumχ]
  by_cases h : v.1 = w.1 <;> by_cases g : v.2 = w.2 <;>
    simp [Prod.ext_iff, h, g, sq]

private theorem massC {I : Type} [Fintype I] (f : I → ℂ) :
    (mass f : ℂ) = ∑ v, conj (f v) * f v := by
  rw [mass, Complex.ofReal_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [← Complex.normSq_eq_norm_sq, mul_comm, Complex.mul_conj]

private theorem plancherel {n : ℕ} [NeZero n] (f : ZMod n × ZMod n → ℂ) :
    mass (ft f) = (n : ℝ) ^ 2 * mass f := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, massC, massC]
  simp only [ft, map_sum, map_mul, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  have e (w : ZMod n × ZMod n) :
      ∑ p, conj (chi p v) * conj (f v) * (chi p w * f w) =
        (if v = w then (n : ℂ) ^ 2 else 0) * (conj (f v) * f w) := by
    rw [← orthogonal, Finset.sum_mul]
    exact sum_congr rfl fun p _ => by ring
  simp_rw [e, ite_mul, zero_mul]
  simp

private theorem cost_inv {I : Type} [Fintype I] (f : I → ℂ) (e : Equiv.Perm I) :
    cost f e.symm = cost f e := by
  symm
  refine Fintype.sum_equiv e _ _ fun i => ?_
  change ‖f (e i) - f i‖ ^ 2 = ‖f (e.symm (e i)) - f (e i)‖ ^ 2
  rw [e.symm_apply_apply, norm_sub_rev]

private theorem scaled {n : ℕ} [NeZero n] (f : ZMod n × ZMod n → ℂ)
    (e : Equiv.Perm (ZMod n × ZMod n)) :
    (n : ℝ) ^ 2 * cost f e =
      mass (fun p => (∑ v, chi p (e v) * f v) - ft f p) := by
  rw [← cost_inv f e, cost, ← plancherel]
  apply congrArg mass
  funext p
  simp only [ft, mul_sub, Finset.sum_sub_distrib]
  apply congrArg (· - ft f p)
  symm
  refine Fintype.sum_equiv e _ _ fun i => ?_
  simp only [e.symm_apply_apply]

private noncomputable def shift {n : ℕ} (d : ZMod n × ZMod n) :
    Equiv.Perm (ZMod n × ZMod n) := Equiv.addRight d

private theorem shift_cost {n : ℕ} [NeZero n] (f : ZMod n × ZMod n → ℂ)
    (d : ZMod n × ZMod n) :
    (n : ℝ) ^ 2 * cost f (shift d) =
      ∑ p, ‖chi p d - 1‖ ^ 2 * ‖ft f p‖ ^ 2 := by
  rw [scaled, mass]
  refine sum_congr rfl fun p _ => ?_
  have e (v : ZMod n × ZMod n) : chi p (shift d v) = chi p d * chi p v := by
    rw [chi, chi, chi, ← map_add_eq_mul]
    change ZMod.stdAddChar (p.1 * (v.1 + d.1) + p.2 * (v.2 + d.2)) = _
    congr 1
    ring
  simp_rw [e, mul_assoc, ← Finset.mul_sum]
  change ‖chi p d * ft f p - ft f p‖ ^ 2 = _
  rw [← sub_one_mul, norm_mul, mul_pow]

private def shearX {n : ℕ} (a : ZMod n) : Equiv.Perm (ZMod n × ZMod n) where
  toFun p := (p.1 + a * p.2, p.2)
  invFun p := (p.1 - a * p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp

private def shearY {n : ℕ} (a : ZMod n) : Equiv.Perm (ZMod n × ZMod n) where
  toFun p := (p.1, p.2 + a * p.1)
  invFun p := (p.1, p.2 - a * p.1)
  left_inv p := by simp
  right_inv p := by simp

private theorem shear_cost {n : ℕ} [NeZero n] (f : ZMod n × ZMod n → ℂ)
    (a : ZMod n) :
    (n : ℝ) ^ 2 * cost f (shearX a) = cost (ft f) (shearY a) ∧
    (n : ℝ) ^ 2 * cost f (shearY a) = cost (ft f) (shearX a) := by
  constructor <;> rw [scaled, cost] <;> apply congrArg mass <;> funext p
  all_goals
    apply congrArg (· - ft f p)
    unfold ft
    refine sum_congr rfl fun v _ => ?_
    simp only [chi, shearX, shearY, Equiv.coe_fn_mk]
    ring_nf

-- Jordan's inequality controls frequencies outside the central box.
private theorem phase_lb {n : ℕ} [NeZero n] (a : ZMod n) :
    4 * |(a.valMinAbs : ℝ)| / n ≤ ‖ZMod.stdAddChar a - 1‖ := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  let x : ℝ := a.valMinAbs
  have h : 2 * |x| ≤ (n : ℝ) := by
    obtain ⟨hl, hu⟩ := ZMod.valMinAbs_mem_Ioc a
    have lo : -(n : ℝ) ≤ x * 2 := by unfold x; exact_mod_cast hl.le
    have hi : x * 2 ≤ (n : ℝ) := by unfold x; exact_mod_cast hu
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]; linarith only [hi]
    · rw [abs_of_nonpos h]; linarith only [lo]
  have e : ZMod.stdAddChar a =
      Complex.exp (Complex.I * ((2 * Real.pi * x / n : ℝ) : ℂ)) := by
    have e' := ZMod.stdAddChar_coe (N := n) a.valMinAbs
    rw [ZMod.coe_valMinAbs] at e'
    rw [e']
    unfold x
    push_cast
    ring_nf
  rw [e, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos
    (show 0 < (2 : ℝ) by norm_num)]
  have hs := Real.le_sin_mul (show 0 ≤ 2 * |x| / n by positivity) ((div_le_one hn).mpr h)
  rw [show Real.pi / 2 * (2 * |x| / n) = |2 * Real.pi * x / n / 2| by
    rw [abs_div, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
      abs_of_pos hn, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring] at hs
  have hs' (y : ℝ) : Real.sin |y| ≤ |Real.sin y| := by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]; exact le_abs_self _
    · rw [abs_of_nonpos h, Real.sin_neg]; exact neg_le_abs _
  change 4 * |x| / (n : ℝ) ≤ _
  rw [show 4 * |x| / (n : ℝ) = 2 * (2 * |x| / n) by ring]
  exact mul_le_mul_of_nonneg_left (hs.trans (hs' _)) (by norm_num)

private def small {n : ℕ} (a : ZMod n) := 12 * |a.valMinAbs| ≤ (n : ℤ)

private theorem far {n : ℕ} [NeZero n] {a : ZMod n} (h : ¬ small a) :
    (1 : ℝ) ≤ 9 * ‖ZMod.stdAddChar a - 1‖ ^ 2 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have he : (n : ℝ) < 12 * |(a.valMinAbs : ℝ)| := by
    exact_mod_cast (lt_of_not_ge h)
  have h1 : 1 / 3 ≤ ‖ZMod.stdAddChar a - 1‖ := by
    refine le_trans ?_ (phase_lb a)
    rw [le_div_iff₀ hn]
    linarith only [he]
  linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 3) h1 2]

private noncomputable def box {n : ℕ} [NeZero n] : Finset (ZMod n × ZMod n) :=
  by classical exact univ.filter fun p => small p.1 ∧ small p.2 ∧ p ≠ (0, 0)

private theorem inside {n : ℕ} [NeZero n] (p : ZMod n × ZMod n) :
    p ∈ box ↔ small p.1 ∧ small p.2 ∧ p ≠ (0, 0) := by
  classical
  simp [box]

private theorem box_bound {n : ℕ} [NeZero n] (f : ZMod n × ZMod n → ℂ) (hf : ∑ v, f v = 0) :
    mass (ft f) ≤ (∑ p ∈ box, ‖ft f p‖ ^ 2) +
      9 * ((n : ℝ) ^ 2 * cost f (shift (1, 0)) + (n : ℝ) ^ 2 * cost f (shift (0, 1))) := by
  classical
  rw [shift_cost, shift_cost, box, sum_filter, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  simp only [chi, mul_one, mul_zero, add_zero, zero_add]
  by_cases hz : p = (0, 0)
  · simp [hz, freq_zero, hf]
  have hp : 0 ≤ ‖ft f p‖ ^ 2 := sq_nonneg _
  by_cases hx : small p.1
  · by_cases hy : small p.2
    · rw [ite_eq_left ⟨hx, hy, hz⟩]
      exact le_add_of_nonneg_right (by positivity)
    · rw [ite_eq_right (fun h => hy h.2.1)]
      linarith only [mul_le_mul_of_nonneg_right (far hy) hp,
        mul_nonneg (sq_nonneg ‖ZMod.stdAddChar p.1 - 1‖) hp]
  · rw [ite_eq_right (fun h => hx h.1)]
    linarith only [mul_le_mul_of_nonneg_right (far hx) hp,
      mul_nonneg (sq_nonneg ‖ZMod.stdAddChar p.2 - 1‖) hp]

-- For a dominant coordinate x, the two shears y ↦ y ± ax have no
-- wraparound, and the new coordinate strictly dominates x.
private def offset (a : ℕ) (b : Bool) (x : ℤ) : ℤ := if b then a * x else -(a * x)

private theorem off_abs {a : ℕ} (ha : 3 ≤ a) (hu : a ≤ 4) (b : Bool) (x : ℤ) :
    3 * |x| ≤ |offset a b x| ∧ |offset a b x| ≤ 4 * |x| := by
  have h : |offset a b x| = (a : ℤ) * |x| := by
    cases b <;> simp [offset, abs_mul]
  rw [h]
  exact ⟨mul_le_mul_of_nonneg_right (by omega) (abs_nonneg _),
    mul_le_mul_of_nonneg_right (by omega) (abs_nonneg _)⟩

private def bump {n : ℕ} (a : ℕ) (b : Bool) (x y : ZMod n) :=
  if b then y + a * x else y - a * x

private theorem bump_val {n a : ℕ} [NeZero n] (ha : 3 ≤ a) (hu : a ≤ 4)
    {x y : ZMod n} (hx : small x) (hy : |y.valMinAbs| ≤ |x.valMinAbs|)
    (b : Bool) : (bump a b x y).valMinAbs = y.valMinAbs + offset a b x.valMinAbs := by
  apply (ZMod.valMinAbs_spec _ _).mpr
  constructor
  · cases b <;> simp [bump, offset, sub_eq_add_neg]
  have he := (abs_add_le y.valMinAbs (offset a b x.valMinAbs)).trans
    (add_le_add hy (off_abs ha hu b x.valMinAbs).2)
  obtain ⟨hl, hr⟩ := abs_le.mp he
  have hn := NeZero.pos n
  unfold small at hx
  exact ⟨by omega, by omega⟩

private theorem dominates {n a : ℕ} [NeZero n] (ha : 3 ≤ a) (hu : a ≤ 4)
    {x y : ZMod n} (hx : small x) (hy : |y.valMinAbs| ≤ |x.valMinAbs|)
    (h : x ≠ 0 ∨ y ≠ 0) (b : Bool) :
    |x.valMinAbs| < |(bump a b x y).valMinAbs| := by
  have h0 : 0 < |x.valMinAbs| := by
    apply abs_pos.mpr
    intro hz
    rw [hz, abs_zero] at hy
    have he := (ZMod.valMinAbs_eq_zero y).mp (abs_nonpos_iff.mp hy)
    exact h.elim (fun h => h ((ZMod.valMinAbs_eq_zero x).mp hz)) (fun h => h he)
  rw [bump_val ha hu hx hy]
  have h₁ := (off_abs ha hu b x.valMinAbs).1
  have h₂ := abs_sub_le (y.valMinAbs + offset a b x.valMinAbs) 0 y.valMinAbs
  rw [add_sub_cancel_left, sub_zero, zero_sub, abs_neg] at h₂
  omega

private theorem decode {n a : ℕ} [NeZero n] (ha : 3 ≤ a) (hu : a ≤ 4)
    {x y z : ZMod n} {b c : Bool} (hx : small x)
    (hy : |y.valMinAbs| ≤ |x.valMinAbs|) (hz : |z.valMinAbs| ≤ |x.valMinAbs|)
    (h : x ≠ 0 ∨ y ≠ 0) (he : bump a b x y = bump a c x z) : b = c ∧ y = z := by
  have e := congrArg ZMod.valMinAbs he
  rw [bump_val ha hu hx hy, bump_val ha hu hx hz] at e
  by_cases hbc : b = c
  · subst c
    exact ⟨rfl, ZMod.valMinAbs_inj.mp (add_right_cancel e)⟩
  have hn : offset a c x.valMinAbs = -offset a b x.valMinAbs := by
    cases b <;> cases c <;> first | rfl | exact (hbc rfl).elim | simp [offset]
  have h₁ := dominates ha hu hx hy h b
  rw [bump_val ha hu hx hy] at h₁
  rw [hn] at e
  have h₂ := abs_add_le y.valMinAbs z.valMinAbs
  rw [show y.valMinAbs + z.valMinAbs = 2 * (y.valMinAbs + offset a b x.valMinAbs) by
    omega, abs_mul, abs_of_pos (show (0 : ℤ) < 2 by norm_num)] at h₂
  omega

private def jump {n : ℕ} (a : ℕ) (b : Bool) (p : ZMod n × ZMod n) :=
  if |p.2.valMinAbs| ≤ |p.1.valMinAbs| then (p.1, bump a b p.1 p.2)
  else (bump a b p.2 p.1, p.2)

private theorem inject {n a : ℕ} [NeZero n] (ha : 3 ≤ a) (hu : a ≤ 4)
    {p q : ZMod n × ZMod n} (hp : p ∈ box) (hq : q ∈ box) {b c : Bool}
    (he : jump a b p = jump a c q) : b = c ∧ p = q := by
  obtain ⟨x,y⟩ := p
  obtain ⟨z,w⟩ := q
  simp only [inside, ne_eq, Prod.mk.injEq, not_and_or] at hp hq
  obtain ⟨hx, hy, hxy⟩ := hp
  obtain ⟨hz, hw, hzw⟩ := hq
  simp only [jump] at he
  split_ifs at he with h k k
  · obtain ⟨rfl, e⟩ := Prod.mk.inj he
    obtain ⟨rfl, rfl⟩ := decode ha hu hx h k hxy e
    exact ⟨rfl, rfl⟩
  · obtain ⟨e, e'⟩ := Prod.mk.inj he
    have h₁ := dominates ha hu hx h hxy b
    have h₂ := dominates ha hu hw (le_of_not_ge k) hzw.symm c
    rw [e', e] at h₁
    exact (not_lt_of_ge h₁.le h₂).elim
  · obtain ⟨e, e'⟩ := Prod.mk.inj he
    have h₁ := dominates ha hu hy (le_of_not_ge h) hxy.symm b
    have h₂ := dominates ha hu hz k hzw c
    rw [e, e'] at h₁
    exact (not_lt_of_ge h₁.le h₂).elim
  · obtain ⟨e, rfl⟩ := Prod.mk.inj he
    obtain ⟨rfl, rfl⟩ := decode ha hu hy (le_of_not_ge h) (le_of_not_ge k) hxy.symm e
    exact ⟨rfl, rfl⟩

private theorem image_mass {n a : ℕ} [NeZero n] (ha : 3 ≤ a) (hu : a ≤ 4)
    (F : ZMod n × ZMod n → ℂ) :
    ∑ p ∈ box, (‖F (jump a true p)‖ ^ 2 + ‖F (jump a false p)‖ ^ 2) ≤ mass F := by
  classical
  let S := (box (n := n)) ×ˢ (univ : Finset Bool)
  let g := fun x : (ZMod n × ZMod n) × Bool => jump a x.2 x.1
  have hi : Set.InjOn g (S : Set ((ZMod n × ZMod n) × Bool)) := by
    intro x hx y hy h
    have he := inject ha hu (mem_product.mp hx).1 (mem_product.mp hy).1 h
    exact Prod.ext he.2 he.1
  have he : ∑ x ∈ S, ‖F (g x)‖ ^ 2 ≤ mass F := by
    rw [← sum_image (f := fun p => ‖F p‖ ^ 2) hi]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  simpa only [S, g, Finset.sum_product, Fintype.sum_bool] using he

private theorem image_cost {n a : ℕ} [NeZero n] (F : ZMod n × ZMod n → ℂ) :
    ∑ p ∈ box, (‖F (jump a true p) - F p‖ ^ 2 + ‖F (jump a false p) - F p‖ ^ 2) ≤
      2 * (cost F (shearX a) + cost F (shearY a)) := by
  let X := shearX (a : ZMod n)
  let Y := shearY (a : ZMod n)
  have h (p : ZMod n × ZMod n) :
      ‖F (jump a true p) - F p‖ ^ 2 + ‖F (jump a false p) - F p‖ ^ 2 ≤
        (‖F (X p) - F p‖ ^ 2 + ‖F (X.symm p) - F p‖ ^ 2) +
        (‖F (Y p) - F p‖ ^ 2 + ‖F (Y.symm p) - F p‖ ^ 2) := by
    by_cases hp : |p.2.valMinAbs| ≤ |p.1.valMinAbs|
    · simp only [jump, ite_eq_left hp]
      exact le_add_of_nonneg_left (by positivity)
    · simp only [jump, ite_eq_right hp]
      exact le_add_of_nonneg_right (by positivity)
  refine (sum_le_sum (fun p _ => h p)).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity).trans ?_
  simp only [sum_add_distrib]
  change cost F X + cost F X.symm + (cost F Y + cost F Y.symm) ≤ _
  rw [cost_inv, cost_inv, two_mul]
  exact le_of_eq (add_add_add_comm _ _ _ _)

-- This weighted square inequality keeps translation and shear costs
-- separate. No normalization or square root of a partial mass is needed.
private theorem square (z w : ℂ) :
    3 * ‖z‖ ^ 2 ≤ 4 * ‖w‖ ^ 2 + 12 * ‖w - z‖ ^ 2 := by
  have h : ‖z‖ ≤ ‖w‖ + ‖w - z‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le w (w - z)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖w‖ - 3 * ‖w - z‖)]

private theorem spread {n a : ℕ} [NeZero n] (ha : 3 ≤ a) (hu : a ≤ 4)
    (F : ZMod n × ZMod n → ℂ) :
    3 * (∑ p ∈ box, ‖F p‖ ^ 2) ≤
      2 * mass F + 12 * (cost F (shearX a) + cost F (shearY a)) := by
  have h (p : ZMod n × ZMod n) :
      6 * ‖F p‖ ^ 2 ≤ 4 * (‖F (jump a true p)‖ ^ 2 + ‖F (jump a false p)‖ ^ 2) +
        12 * (‖F (jump a true p) - F p‖ ^ 2 + ‖F (jump a false p) - F p‖ ^ 2) := by
    linarith only [square (F p) (F (jump a true p)), square (F p) (F (jump a false p))]
  have he := sum_le_sum (s := box) fun p _ => h p
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at he
  linarith only [he, image_mass ha hu F, image_cost (a := a) F]

private theorem poincare {n a : ℕ} [NeZero n] (ha : 3 ≤ a) (hu : a ≤ 4)
    (f : ZMod n × ZMod n → ℂ) (hf : ∑ v, f v = 0) :
    mass f ≤ 27 * (cost f (shift (1, 0)) + cost f (shift (0, 1))) +
      12 * (cost f (shearX a) + cost f (shearY a)) := by
  have hp := spread ha hu (ft f)
  have hb := box_bound f hf
  obtain ⟨hx, hy⟩ := shear_cost f a
  rw [plancherel, ← hx, ← hy] at hp
  rw [plancherel] at hb
  have hn : 0 < n := NeZero.pos n
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n : ℝ) ^ 2)
  linarith only [hp, hb]

end S153Aux

open S153Aux

theorem S153 : QPCP.Statement.S153 := by
  intro k f hf hm σ
  have h := poincare (a := 3) le_rfl (by norm_num) f hf
  have hm' : mass f = 1 := hm
  rw [hm', Nat.cast_ofNat] at h
  have hs : 0 ≤ cost f (shearX 3) + cost f (shearY 3) :=
    add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have he : ∑ i, ∑ v, ‖f (σ i v) - f v‖ ^ 2 =
      (cost f (shift (1, 0)) + cost f (shift (0, 1))) +
      (cost f (shearX 3) + cost f (shearY 3)) := by
    have ex : ⇑(shift ((1, 0) : ZMod (k + 2) × ZMod (k + 2))) =
        fun p => (p.1 + 1, p.2) := by
      funext p
      exact Prod.ext rfl (add_zero _)
    have ey : ⇑(shift ((0, 1) : ZMod (k + 2) × ZMod (k + 2))) =
        fun p => (p.1, p.2 + 1) := by
      funext p
      exact Prod.ext (add_zero _) rfl
    rw [ex, ey]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero, cost, mass,
      shearX, shearY, Equiv.coe_fn_mk, σ, Matrix.cons_val_zero, Matrix.cons_val_succ, add_assoc]
  rw [he]
  linarith only [h, hs]

end QPCP.Proof
