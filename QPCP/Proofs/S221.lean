import QPCP.Statements

namespace QPCP.Proof

open Matrix Finset
open scoped MatrixOrder

-- Continuation 34, Lemma 5.5. A finite-dimensional proof. For T = -A
-- we use two positivity properties, one in the spin basis and one in
-- the common eigenbasis of the flips. A double commutator gives the
-- decay estimate and the order on the cube transfers it to every mode.
namespace S221Aux

private def turn {n : ℕ} (i : Fin n) (x : Config n) : Config n :=
  Function.update x i (x i).rev

private theorem twice {n : ℕ} (i : Fin n) (x : Config n) : turn i (turn i x) = x := by
  simp [turn]

private theorem other {n : ℕ} {i j : Fin n} (h : j ≠ i) (x : Config n) :
    turn i x j = x j := Function.update_of_ne h _ _

private theorem commute {n : ℕ} (i j : Fin n) (x : Config n) :
    turn i (turn j x) = turn j (turn i x) := by
  by_cases h : i = j
  · rw [h]
  simp only [turn, Function.update_of_ne h, Function.update_of_ne (Ne.symm h)]
  exact (Function.update_comm h _ _ _).symm

private noncomputable def sign (b : Fin 2) : ℝ := if b = 0 then 1 else -1

private theorem neg_sign (b : Fin 2) : sign b.rev = -sign b := by
  fin_cases b <;> norm_num [sign, Fin.rev]

private theorem sq_sign (b : Fin 2) : sign b * sign b = 1 := by
  unfold sign
  split <;> simp

private theorem changed {n : ℕ} (i : Fin n) (x : Config n) :
    sign (turn i x i) = -sign (x i) := by rw [turn, Function.update_self, neg_sign]

private noncomputable def X {n : ℕ} (i : Fin n) : Matrix (Config n) (Config n) ℝ :=
  Matrix.of fun x y => if turn i x = y then 1 else 0

private noncomputable def Z {n : ℕ} (i : Fin n) : Matrix (Config n) (Config n) ℝ :=
  diagonal fun x => sign (x i)

private theorem Xv {n : ℕ} (i : Fin n) (v : Config n → ℝ) (x : Config n) :
    (X i *ᵥ v) x = v (turn i x) := by simp [X, mulVec, dotProduct]

private theorem Zv {n : ℕ} (i : Fin n) (v : Config n → ℝ) (x : Config n) :
    (Z i *ᵥ v) x = sign (x i) * v x := by rw [Z, mulVec_diagonal]

private theorem Xt {n : ℕ} (i : Fin n) : (X i)ᵀ = X i := by
  ext x y
  have e : turn i y = x ↔ turn i x = y := by
    constructor <;> intro h <;> rw [← h, twice]
  simp [X, e]

private theorem Zt {n : ℕ} (i : Fin n) : (Z i)ᵀ = Z i := diagonal_transpose _

private theorem move {I : Type} [Fintype I] (A : Matrix I I ℝ) (f g : I → ℝ) :
    (A *ᵥ f) ⬝ᵥ g = f ⬝ᵥ (Aᵀ *ᵥ g) := by
  rw [mulVec_transpose, dotProduct_comm f, ← dotProduct_mulVec, dotProduct_comm]

private theorem XX {n : ℕ} (i j : Fin n) : X i * X j = X j * X i := by
  apply Matrix.mulVec_injective
  funext v x
  rw [← mulVec_mulVec, ← mulVec_mulVec, Xv, Xv, Xv, Xv, commute]

private theorem ZZ {n : ℕ} (i j : Fin n) : Z i * Z j = Z j * Z i := by
  apply Matrix.mulVec_injective
  funext v x
  rw [← mulVec_mulVec, ← mulVec_mulVec, Zv, Zv, Zv, Zv, mul_left_comm]

private theorem XZ {n : ℕ} {i j : Fin n} (h : i ≠ j) : X i * Z j = Z j * X i := by
  apply Matrix.mulVec_injective
  funext v x
  rw [← mulVec_mulVec, ← mulVec_mulVec, Xv, Zv, Zv, Xv, other h.symm]

private theorem anti {n : ℕ} (i : Fin n) : X i * Z i = -(Z i * X i) := by
  apply Matrix.mulVec_injective
  funext v x
  rw [neg_mulVec, Pi.neg_apply, ← mulVec_mulVec, ← mulVec_mulVec, Xv, Zv, Zv, Xv,
    changed, neg_mul]

private theorem X2 {n : ℕ} (i : Fin n) : X i * X i = 1 := by
  apply Matrix.mulVec_injective
  funext v x
  rw [← mulVec_mulVec, Xv, Xv, twice, one_mulVec]

private theorem spread {n : ℕ} {P : Config n → Prop} {x : Config n}
    (hx : P x) (step : ∀ y i, P y → P (turn i y)) (y : Config n) : P y := by
  have upd (z : Config n) (i : Fin n) (hz : P z) : P (Function.update z i (y i)) := by
    rcases (show y i = z i ∨ y i = (z i).rev from by
      generalize y i = a; generalize z i = b
      fin_cases a <;> fin_cases b <;> decide) with e | e
    · rwa [e, Function.update_eq_self]
    rw [e]
    exact step z i hz
  have he (S : Finset (Fin n)) : P (fun i => if i ∈ S then y i else x i) := by
    induction S using Finset.induction_on with
    | empty => simpa using hx
    | insert j S _ ih =>
      convert upd _ j ih using 1
      ext i
      by_cases h : i = j
      · subst i; simp
      simp [h, Function.update_of_ne]
  simpa using he univ

-- Walsh positivity tested against simultaneous flip eigenvectors.
-- No normalization or enumeration of characters is needed.
private def character {n : ℕ} (w : Config n → ℝ) :=
  0 ≤ w 0 ∧ ∀ i : Fin n, X i *ᵥ w = w ∨ X i *ᵥ w = -w

private def walsh {n : ℕ} (f : Config n → ℝ) :=
  ∀ w, character w → 0 ≤ w ⬝ᵥ f

private theorem walsh_one (n : ℕ) : walsh (1 : Config n → ℝ) := by
  intro w hw
  by_cases h : ∀ i : Fin n, X i *ᵥ w = w
  · have e (x : Config n) : w x = w 0 :=
      spread (P := fun y => w y = w 0) (x := 0) rfl
        (fun y i hy => by rw [← Xv i w y, h, hy]) x
    exact sum_nonneg fun x _ => by rw [e, Pi.one_apply, mul_one]; exact hw.1
  push Not at h
  obtain ⟨i, hi⟩ := h
  have he := move (X i) w 1
  have ho : X i *ᵥ (1 : Config n → ℝ) = 1 := funext fun x => Xv i 1 x
  rw [(hw.2 i).resolve_left hi, neg_dotProduct, Xt, ho] at he
  linarith only [he]

private theorem walsh_add {n : ℕ} {f g : Config n → ℝ} (hf : walsh f) (hg : walsh g) :
    walsh (f + g) := fun w hw => by rw [dotProduct_add]; exact add_nonneg (hf w hw) (hg w hw)

private theorem walsh_scale {n : ℕ} {f : Config n → ℝ} {t : ℝ} (ht : 0 ≤ t) (hf : walsh f) :
    walsh (t • f) := fun w hw => by
  rw [dotProduct_smul, smul_eq_mul]
  exact mul_nonneg ht (hf w hw)

private theorem walsh_flip {n : ℕ} {f : Config n → ℝ} {t : ℝ} (hf : walsh f)
    (ht : -1 ≤ t) (ht' : t ≤ 1) (i : Fin n) : walsh (f + t • (X i *ᵥ f)) := by
  intro w hw
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, ← Xt i, ← move]
  rcases hw.2 i with he | he
  · rw [he, ← one_add_mul]
    exact mul_nonneg (by linarith) (hf w hw)
  rw [he, neg_dotProduct, mul_neg, ← sub_eq_add_neg, ← one_sub_mul]
  exact mul_nonneg (by linarith) (hf w hw)

private theorem walsh_spin {n : ℕ} {f : Config n → ℝ} (hf : walsh f) (i : Fin n) :
    walsh (Z i *ᵥ f) := by
  intro w hw
  rw [← Zt i, ← move]
  apply hf
  constructor
  · simpa [Zv, sign] using hw.1
  intro j
  by_cases h : j = i
  · subst j
    rw [mulVec_mulVec, anti, neg_mulVec, ← mulVec_mulVec]
    rcases hw.2 i with he | he
    · exact Or.inr (by rw [he])
    exact Or.inl (by rw [he, mulVec_neg, neg_neg])
  rw [mulVec_mulVec, XZ h, ← mulVec_mulVec]
  rcases hw.2 j with he | he
  · exact Or.inl (by rw [he])
  exact Or.inr (by rw [he, mulVec_neg])

-- Resolve one missing flip eigenvalue at a time by f + Xᵢ f and f - Xᵢ f.
private theorem walsh_pair {n : ℕ} {f g : Config n → ℝ} (hf : walsh f) (hg : walsh g) :
    0 ≤ f ⬝ᵥ g := by
  suffices ∀ S : Finset (Fin n), (∀ i ∉ S, X i *ᵥ f = f ∨ X i *ᵥ f = -f) → 0 ≤ f ⬝ᵥ g from
    this univ (by simp)
  intro S
  induction S using Finset.induction_on generalizing f with
  | empty =>
    intro he
    have h (i) := he i (notMem_empty _)
    by_cases hp : 0 ≤ f 0
    · exact hg f ⟨hp, h⟩
    have hneg : character (-f) := by
      refine ⟨neg_nonneg.mpr (le_of_not_ge hp), fun i => ?_⟩
      rw [mulVec_neg]
      exact (h i).imp (congrArg Neg.neg) (congrArg Neg.neg)
    have hn := hf _ hneg
    rw [neg_dotProduct, neg_nonneg] at hn
    have hn' : 0 < f ⬝ᵥ f := by
      have hne : f ≠ 0 := fun e => hp (by rw [e]; exact le_rfl)
      simpa only [star_trivial] using dotProduct_star_self_pos_iff.mpr hne
    exact (hn'.not_ge hn).elim
  | insert i S _ ih =>
    intro he
    have part (t : ℝ) (ht : t = 1 ∨ t = -1) : 0 ≤ (f + t • (X i *ᵥ f)) ⬝ᵥ g := by
      refine ih (walsh_flip hf (by rcases ht with rfl | rfl <;> norm_num)
        (by rcases ht with rfl | rfl <;> norm_num) i) ?_
      intro j hj
      rw [mulVec_add, mulVec_smul, mulVec_mulVec]
      by_cases h : j = i
      · subst j
        rw [X2, one_mulVec]
        rcases ht with rfl | rfl
        · left; simp [add_comm]
        right; simp
      rw [XX j i, ← mulVec_mulVec]
      rcases he j (by simp [h, hj]) with e | e
      · left; rw [e]
      right
      rw [e, mulVec_neg, smul_neg, neg_add]
    have h₁ := part 1 (Or.inl rfl)
    have h₂ := part (-1) (Or.inr rfl)
    rw [one_smul, add_dotProduct] at h₁
    rw [neg_one_smul, add_dotProduct, neg_dotProduct] at h₂
    linarith only [h₁, h₂]

private def lattice {n : ℕ} (p : Config n → ℝ) :=
  ∀ x y, p x * p y ≤ p (x ⊓ y) * p (x ⊔ y)

private def cone {n : ℕ} (p : Config n → ℝ) := (∀ x, 0 ≤ p x) ∧ lattice p ∧ walsh p

private theorem sign_anti {a b : Fin 2} (hab : a ≤ b) : sign b ≤ sign a := by
  unfold sign
  split
  · rename_i hb
    rw [hb] at hab
    have : a = 0 := by omega
    simp [this]
  split <;> norm_num

private theorem spin_factor {a b c d : Fin 2} {t : ℝ} (ht : 0 ≤ t) :
    (1 + t * (sign a * sign c)) * (1 + t * (sign b * sign d)) ≤
      (1 + t * (sign (a ⊓ b) * sign (c ⊓ d))) *
      (1 + t * (sign (a ⊔ b) * sign (c ⊔ d))) := by
  rcases le_total a b with h | h <;> rcases le_total c d with k | k
  · rw [inf_eq_left.mpr h, sup_eq_right.mpr h, inf_eq_left.mpr k, sup_eq_right.mpr k]
  · rw [inf_eq_left.mpr h, sup_eq_right.mpr h, inf_eq_right.mpr k, sup_eq_left.mpr k]
    linarith only [mul_nonneg ht (mul_nonneg (sub_nonneg.mpr (sign_anti h))
      (sub_nonneg.mpr (sign_anti k)))]
  · rw [inf_eq_right.mpr h, sup_eq_left.mpr h, inf_eq_left.mpr k, sup_eq_right.mpr k]
    linarith only [mul_nonneg ht (mul_nonneg (sub_nonneg.mpr (sign_anti h))
      (sub_nonneg.mpr (sign_anti k)))]
  rw [inf_eq_right.mpr h, sup_eq_left.mpr h, inf_eq_right.mpr k, sup_eq_left.mpr k, mul_comm]

private theorem bond_closed {n : ℕ} {p : Config n → ℝ} (hp : cone p)
    (i j : Fin n) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    cone (p + t • ((Z i * Z j) *ᵥ p)) := by
  let b := fun x : Config n => 1 + t * (sign (x i) * sign (x j))
  have hb (x) : 0 ≤ b x := by
    unfold b sign
    split <;> split <;> simp <;> linarith only [ht, ht']
  rw [← mulVec_mulVec]
  have e (x) : (p + t • (Z i *ᵥ Z j *ᵥ p)) x = b x * p x := by
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Zv, Zv]
    unfold b
    ring
  refine ⟨fun x => by rw [e]; exact mul_nonneg (hb x) (hp.1 x), ?_,
    walsh_add hp.2.2 (walsh_scale ht (walsh_spin (walsh_spin hp.2.2 _) _))⟩
  intro x y
  simp only [e]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (b (x ⊓ y))]
  exact mul_le_mul (spin_factor ht) (hp.2.1 x y) (mul_nonneg (hp.1 _) (hp.1 _))
    (mul_nonneg (hb _) (hb _))

private theorem cross {a b c d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hac : a ≤ c) (hbc : b ≤ c) (h : a * b ≤ c * d) : a + b ≤ c + d := by
  rcases (ha.trans hac).eq_or_lt with e | hc
  · linarith
  apply le_of_mul_le_mul_left _ hc
  linarith only [h, mul_nonneg (sub_nonneg.mpr hac) (sub_nonneg.mpr hbc)]

-- Two-point convolution preserves the lattice condition.
private theorem mix (x y u v : Fin 2 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (h : ∀ a b, x a * y b ≤ u (a ⊓ b) * v (a ⊔ b))
    (a b : Fin 2) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (x a + t * x a.rev) * (y b + t * y b.rev) ≤
    (u (a ⊓ b) + t * u (a ⊓ b).rev) * (v (a ⊔ b) + t * v (a ⊔ b).rev) := by
  have h₀ : x 0 * y 0 ≤ u 0 * v 0 := h 0 0
  have h₁ : x 1 * y 1 ≤ u 1 * v 1 := h 1 1
  have ha : x 0 * y 1 ≤ u 0 * v 1 := h 0 1
  have hb : x 1 * y 0 ≤ u 0 * v 1 := h 1 0
  have he : x 0 * y 1 + x 1 * y 0 ≤ u 0 * v 1 + u 1 * v 0 := by
    refine cross (mul_nonneg (hx _) (hy _)) (mul_nonneg (hu _) (hv _)) ha hb ?_
    calc
      _ = x 0 * y 0 * (x 1 * y 1) := by ring
      _ ≤ u 0 * v 0 * (u 1 * v 1) :=
        mul_le_mul h₀ h₁ (mul_nonneg (hx _) (hy _)) (mul_nonneg (hu _) (hv _))
      _ = _ := by ring
  have hsq : 0 ≤ 1 - t ^ 2 := sub_nonneg.mpr (pow_le_one₀ ht ht')
  have ht2 := sq_nonneg t
  fin_cases a <;> fin_cases b
  · change (x 0 + t * x 1) * (y 0 + t * y 1) ≤ (u 0 + t * u 1) * (v 0 + t * v 1)
    linarith only [h₀, mul_le_mul_of_nonneg_left h₁ ht2, mul_le_mul_of_nonneg_left he ht]
  · change (x 0 + t * x 1) * (y 1 + t * y 0) ≤ (u 0 + t * u 1) * (v 1 + t * v 0)
    linarith only [mul_le_mul_of_nonneg_left ha hsq, mul_le_mul_of_nonneg_left he ht2,
      mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) ht]
  · change (x 1 + t * x 0) * (y 0 + t * y 1) ≤ (u 0 + t * u 1) * (v 1 + t * v 0)
    linarith only [mul_le_mul_of_nonneg_left hb hsq, mul_le_mul_of_nonneg_left he ht2,
      mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) ht]
  change (x 1 + t * x 0) * (y 1 + t * y 0) ≤ (u 1 + t * u 0) * (v 1 + t * v 0)
  linarith only [h₁, mul_le_mul_of_nonneg_left h₀ ht2, mul_le_mul_of_nonneg_left he ht]

private theorem flip_closed {n : ℕ} {p : Config n → ℝ} (hp : cone p)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    cone (p + t • (X i *ᵥ p)) := by
  refine ⟨fun x => ?_, ?_, walsh_flip hp.2.2 (by linarith) ht' i⟩
  · rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Xv]
    exact add_nonneg (hp.1 _) (mul_nonneg ht (hp.1 _))
  intro x y
  let f (x : Config n) (a : Fin 2) := p (Function.update x i a)
  have h (a b : Fin 2) :
      f x a * f y b ≤ f (x ⊓ y) (a ⊓ b) * f (x ⊔ y) (a ⊔ b) := by
    have h₁ : Function.update x i a ⊓ Function.update y i b =
        Function.update (x ⊓ y) i (a ⊓ b) := by
      ext j
      by_cases h : j = i
      · subst j; simp
      simp [Function.update_of_ne h]
    have h₂ : Function.update x i a ⊔ Function.update y i b =
        Function.update (x ⊔ y) i (a ⊔ b) := by
      ext j
      by_cases h : j = i
      · subst j; simp
      simp [Function.update_of_ne h]
    unfold f
    exact (hp.2.1 _ _).trans_eq (by rw [h₁, h₂])
  have e := mix (f x) (f y) (f (x ⊓ y)) (f (x ⊔ y))
    (fun _ => hp.1 _) (fun _ => hp.1 _) (fun _ => hp.1 _) (fun _ => hp.1 _) h (x i) (y i) ht ht'
  simpa only [f, Function.update_eq_self, ← Pi.inf_apply, ← Pi.sup_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Xv, turn] using e

private theorem cone_scale {n : ℕ} {p : Config n → ℝ} (hp : cone p) {t : ℝ} (ht : 0 ≤ t) :
    cone (t • p) := by
  refine ⟨fun x => mul_nonneg ht (hp.1 x), ?_, walsh_scale ht hp.2.2⟩
  intro x y
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_mul_mul_comm, mul_mul_mul_comm t (p (x ⊓ y))]
  exact mul_le_mul_of_nonneg_left (hp.2.1 _ _) (mul_nonneg ht ht)

private theorem closed (n : ℕ) : IsClosed {p : Config n → ℝ | cone p} := by
  simp only [cone, lattice, walsh, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun x => ?_) (IsClosed.inter ?_ ?_)
  · exact isClosed_le continuous_const (continuous_apply _)
  · refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
    exact isClosed_le (by fun_prop) (by fun_prop)
  refine isClosed_iInter fun w => isClosed_iInter fun _ => ?_
  exact isClosed_le continuous_const (by unfold dotProduct; fun_prop)

private theorem dot_pos {I : Type} [Fintype I] {p : I → ℝ} (hp : p ≠ 0) :
    0 < p ⬝ᵥ p := by simpa only [star_trivial] using dotProduct_star_self_pos_iff.mpr hp

private theorem scale_unit {I : Type} [Fintype I] {p : I → ℝ} (hp : p ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ (t • p) ⬝ᵥ (t • p) = 1 := by
  have h := dot_pos hp
  refine ⟨(Real.sqrt (p ⬝ᵥ p))⁻¹, by positivity, ?_⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

private theorem maximize {n : ℕ} (T : Matrix (Config n) (Config n) ℝ) :
    ∃ (p : Config n → ℝ) (r : ℝ), cone p ∧ p ⬝ᵥ p = 1 ∧ p ⬝ᵥ T *ᵥ p = r ∧
      ∀ q, cone q → q ⬝ᵥ T *ᵥ q ≤ r * (q ⬝ᵥ q) := by
  let S := {p : Config n → ℝ | cone p ∧ p ⬝ᵥ p = 1}
  have hc : IsCompact S := by
    refine (isCompact_Icc (a := (0 : Config n → ℝ)) (b := 1)).of_isClosed_subset
      ((closed n).inter (isClosed_eq (by unfold dotProduct; fun_prop) continuous_const)) ?_
    intro p hp
    refine ⟨hp.1.1, fun x => ?_⟩
    have h : p x * p x ≤ p ⬝ᵥ p :=
      single_le_sum (f := fun y => p y * p y) (fun _ _ => mul_self_nonneg _) (mem_univ x)
    rw [hp.2] at h
    change p x ≤ 1
    nlinarith only [h]
  have hs : S.Nonempty := by
    have h : cone (1 : Config n → ℝ) := ⟨fun _ => zero_le_one, fun _ _ => le_rfl, walsh_one n⟩
    obtain ⟨t, ht, he⟩ := scale_unit (one_ne_zero : (1 : Config n → ℝ) ≠ 0)
    exact ⟨_, cone_scale h ht.le, he⟩
  have hcont : Continuous (fun q => q ⬝ᵥ T *ᵥ q) := by unfold mulVec dotProduct; fun_prop
  obtain ⟨p, hp, hm⟩ := hc.exists_isMaxOn hs hcont.continuousOn
  refine ⟨p, _, hp.1, hp.2, rfl, fun q hq => ?_⟩
  by_cases h : q = 0
  · simp [h]
  obtain ⟨t, ht, he⟩ := scale_unit h
  have hle : (t • q) ⬝ᵥ T *ᵥ (t • q) ≤ p ⬝ᵥ T *ᵥ p := hm ⟨cone_scale hq ht.le, he⟩
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hle
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at he
  apply le_of_mul_le_mul_left _ (mul_pos ht ht)
  rw [mul_assoc t t, mul_left_comm (t * t), mul_assoc t t, he, mul_one]
  exact hle

private theorem slope {a b : ℝ} (h : ∀ t : ℝ, 0 < t → t ≤ 1 → a + t * b ≤ 0) :
    a ≤ 0 := by
  by_contra! ha
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min zero_lt_one
    (div_pos ha (show 0 < |b| + 1 by positivity)))
  have he := (lt_div_iff₀ (by positivity : 0 < |b| + 1)).mp (lt_min_iff.mp ht').2
  linarith only [he, h t ht (lt_min_iff.mp ht').1.le, ht,
    mul_le_mul_of_nonneg_left (neg_le_abs b) ht.le]

private theorem variation {n : ℕ} {T : Matrix (Config n) (Config n) ℝ} (hs : Tᵀ = T)
    {p : Config n → ℝ} {r : ℝ} (hn : p ⬝ᵥ p = 1) (he : p ⬝ᵥ T *ᵥ p = r)
    (hm : ∀ q, cone q → q ⬝ᵥ T *ᵥ q ≤ r * (q ⬝ᵥ q))
    (u : Config n → ℝ) (hu : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → cone (p + t • u)) :
    u ⬝ᵥ T *ᵥ p ≤ r * (u ⬝ᵥ p) := by
  have e := move T p u
  rw [hs, dotProduct_comm (T *ᵥ p)] at e
  have h : 2 * (u ⬝ᵥ T *ᵥ p - r * (u ⬝ᵥ p)) ≤ 0 := by
    apply slope (b := u ⬝ᵥ T *ᵥ u - r * (u ⬝ᵥ u))
    intro t ht ht'
    have v := hm _ (hu t ht.le ht')
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, he, hn, ← e, dotProduct_comm p u] at v
    apply le_of_mul_le_mul_left _ ht
    linarith only [v]
  linarith only [h]

private noncomputable def gen {n : ℕ} (h : Fin n → ℝ) (J : Fin n → Fin n → ℝ) :=
  (∑ i, h i • X i) + ∑ i, ∑ j ∈ univ.filter (fun j => i < j), J i j • (Z i * Z j)

private noncomputable def pot {n : ℕ} (J : Fin n → Fin n → ℝ) (x : Config n) :=
  ∑ i, ∑ j ∈ univ.filter (fun j => i < j), J i j * (sign (x i) * sign (x j))

private theorem gen_symm {n : ℕ} (h : Fin n → ℝ) (J : Fin n → Fin n → ℝ) :
    (gen h J)ᵀ = gen h J := by
  simp only [gen, transpose_add, transpose_sum, transpose_smul, transpose_mul, Xt, Zt]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [ZZ]

private theorem gen_apply {n : ℕ} (h : Fin n → ℝ) (J : Fin n → Fin n → ℝ)
    (p : Config n → ℝ) (x : Config n) :
    (gen h J *ᵥ p) x = ∑ i, h i * p (turn i x) + pot J x * p x := by
  simp only [gen, add_mulVec, Matrix.sum_mulVec, smul_mulVec, ← mulVec_mulVec,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Xv, Zv, pot, Finset.sum_mul,
    mul_assoc]

private theorem gen_dot {n : ℕ} (h : Fin n → ℝ) (J : Fin n → Fin n → ℝ)
    (p q : Config n → ℝ) :
    (gen h J *ᵥ p) ⬝ᵥ q = (∑ i, h i * ((X i *ᵥ p) ⬝ᵥ q)) +
      ∑ i, ∑ j ∈ univ.filter (fun j => i < j), J i j * (((Z i * Z j) *ᵥ p) ⬝ᵥ q) := by
  simp only [gen, add_mulVec, Matrix.sum_mulVec, smul_mulVec, add_dotProduct, sum_dotProduct,
    smul_dotProduct, smul_eq_mul]

private theorem strict_pos {n : ℕ} {h : Fin n → ℝ} {J : Fin n → Fin n → ℝ}
    (hh : ∀ i, 0 < h i) {p : Config n → ℝ} {r : ℝ} (hp : cone p) (hn : p ⬝ᵥ p = 1)
    (he : gen h J *ᵥ p = r • p) (x : Config n) : 0 < p x := by
  by_contra! hx
  have hz := le_antisymm hx (hp.1 x)
  have zero (y : Config n) (i : Fin n) (hy : p y = 0) : p (turn i y) = 0 := by
    have h₁ := congrFun he y
    rw [gen_apply, Pi.smul_apply, smul_eq_mul, hy, mul_zero, mul_zero, add_zero] at h₁
    have h₂ := (sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (hh k).le
      (hp.1 (turn k y)))).mp h₁ i (mem_univ _)
    exact (mul_eq_zero.mp h₂).resolve_left (hh i).ne'
  have e : p = 0 := funext (spread (P := fun z => p z = 0) hz zero)
  simp [e] at hn

-- At the cone maximum the inequalities for all local directions sum
-- to a nonpositive squared residual, so the maximizer is an eigenvector.
private theorem ground {n : ℕ} {h : Fin n → ℝ} {J : Fin n → Fin n → ℝ}
    (hh : ∀ i, 0 < h i) (hj : ∀ i j, 0 ≤ J i j) :
    ∃ (p : Config n → ℝ) (r : ℝ), cone p ∧ p ⬝ᵥ p = 1 ∧
      gen h J *ᵥ p = r • p ∧ ∀ x, 0 < p x := by
  obtain ⟨p, r, hp, hn, he, hm⟩ := maximize (gen h J)
  have hv := variation (gen_symm h J) hn he hm
  let q := gen h J *ᵥ p
  have hq : q ⬝ᵥ q ≤ r * (q ⬝ᵥ p) := by
    change (gen h J *ᵥ p) ⬝ᵥ q ≤ r * ((gen h J *ᵥ p) ⬝ᵥ p)
    rw [gen_dot, gen_dot h J p p, mul_add]
    simp only [Finset.mul_sum]
    refine add_le_add (sum_le_sum fun i _ => ?_) (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_)
    · rw [mul_left_comm r]
      exact mul_le_mul_of_nonneg_left (hv _ (fun _ => flip_closed hp i)) (hh i).le
    rw [mul_left_comm r]
    exact mul_le_mul_of_nonneg_left (hv _ (fun _ => bond_closed hp i j)) (hj i j)
  have eq : q = r • p := by
    by_contra hne
    have hq' := dot_pos (sub_ne_zero.mpr hne)
    have e : q ⬝ᵥ p = r := (dotProduct_comm q p).trans he
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hn, dotProduct_comm p q, e] at hq'
    rw [e] at hq
    linarith only [hq, hq']
  exact ⟨p, r, hp, hn, eq, strict_pos hh hp hn eq⟩

private theorem pot_diff {n : ℕ} {J : Fin n → Fin n → ℝ}
    (hs : ∀ i j, J i j = J j i) (hd : ∀ i, J i i = 0) (i : Fin n) (x : Config n) :
    pot J x - pot J (turn i x) = 2 * sign (x i) * ∑ j, J i j * sign (x j) := by
  let a (j) := 2 * sign (x i) * (J i j * sign (x j))
  have e (k l : Fin n) (hkl : k < l) :
      J k l * (sign (x k) * sign (x l)) -
      J k l * (sign (turn i x k) * sign (turn i x l)) =
      (if i = k then a l else 0) + (if i = l then a k else 0) := by
    unfold a
    by_cases h : i = k
    · subst k
      rw [ite_eq_left rfl, ite_eq_right hkl.ne, changed, other hkl.ne']
      ring
    rw [ite_eq_right h, other (Ne.symm h)]
    by_cases h' : i = l
    · subst l
      rw [ite_eq_left rfl, changed, hs k i]
      ring
    rw [ite_eq_right h', other (Ne.symm h'), sub_self, add_zero]
  have f (k) :
      ∑ l ∈ univ.filter (fun l => k < l),
        ((if i = k then a l else 0) + (if i = l then a k else 0)) =
      (if i = k then ∑ l ∈ univ.filter (fun l => i < l), a l else 0) +
      (if k < i then a k else 0) := by
    rw [sum_add_distrib, sum_ite_eq]
    by_cases h : i = k
    · subst k; simp
    simp [h]
  unfold pot
  rw [← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  have g (k : Fin n) := sum_congr (rfl : univ.filter (fun l => k < l) = _)
    (fun l hl => e k l (mem_filter.mp hl).2)
  simp_rw [g, f]
  rw [sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ i), sum_filter, Finset.mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  change (if i < j then a j else 0) + (if j < i then a j else 0) = a j
  rcases lt_trichotomy i j with h | h | h
  · rw [ite_eq_left h, ite_eq_right h.not_gt, add_zero]
  · subst j; simp [a, hd]
  rw [ite_eq_left h, ite_eq_right h.not_gt, zero_add]

private theorem spin_comm {n : ℕ} (h : Fin n → ℝ) (J : Fin n → Fin n → ℝ)
    (i : Fin n) (f : Config n → ℝ) :
    gen h J *ᵥ (Z i *ᵥ f) = Z i *ᵥ (gen h J *ᵥ f) - (2 * h i) • (Z i *ᵥ X i *ᵥ f) := by
  funext x
  rw [gen_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Zv, Zv, Zv, Xv, gen_apply]
  have e : ∑ k, h k * (Z i *ᵥ f) (turn k x) =
      sign (x i) * ∑ k, h k * f (turn k x) - 2 * h i * (sign (x i) * f (turn i x)) := by
    have d : ∑ k, (if i = k then 2 * h k * (sign (x k) * f (turn k x)) else 0) =
        2 * h i * (sign (x i) * f (turn i x)) := by simp
    rw [Finset.mul_sum, ← d, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [Zv]
    by_cases hk : i = k
    · subst k; rw [changed, ite_eq_left rfl]; ring
    rw [other hk, ite_eq_right hk]
    ring
  rw [e]
  ring

private noncomputable def loss {I : Type} [Fintype I] [DecidableEq I]
    (T : Matrix I I ℝ) (r : ℝ) := r • (1 : Matrix I I ℝ) - T

private theorem loss_apply {I : Type} [Fintype I] [DecidableEq I] (T : Matrix I I ℝ)
    (r : ℝ) (f : I → ℝ) : loss T r *ᵥ f = r • f - T *ᵥ f := by
  rw [loss, sub_mulVec, smul_mulVec, one_mulVec]

private theorem loss_Z {n : ℕ} {h : Fin n → ℝ} {J : Fin n → Fin n → ℝ}
    {p : Config n → ℝ} {r : ℝ} (he : gen h J *ᵥ p = r • p) (i : Fin n) :
    loss (gen h J) r *ᵥ (Z i *ᵥ p) = (2 * h i) • (Z i *ᵥ X i *ᵥ p) := by
  rw [loss_apply, spin_comm, he, mulVec_smul, sub_sub_cancel]

private theorem loss_X {n : ℕ} {h : Fin n → ℝ} {J : Fin n → Fin n → ℝ}
    (hs : ∀ i j, J i j = J j i) (hd : ∀ i, J i i = 0)
    {p : Config n → ℝ} {r : ℝ} (he : gen h J *ᵥ p = r • p) (i : Fin n) (x : Config n) :
    (loss (gen h J) r *ᵥ (X i *ᵥ p)) x =
      -(2 * sign (x i) * ∑ j, J i j * sign (x j)) * p (turn i x) := by
  have h₁ := congrFun he (turn i x)
  rw [gen_apply, Pi.smul_apply, smul_eq_mul] at h₁
  rw [loss_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Xv, gen_apply, ← h₁,
    ← pot_diff hs hd]
  simp_rw [Xv, commute i _ x]
  ring

-- Double commutator on the ground vector. Each undirected bond
-- contributes once at each endpoint.
private theorem loss_two {n : ℕ} {h : Fin n → ℝ} {J : Fin n → Fin n → ℝ}
    (hs : ∀ i j, J i j = J j i) (hd : ∀ i, J i i = 0)
    {p : Config n → ℝ} {r : ℝ} (he : gen h J *ᵥ p = r • p) (i : Fin n) :
    loss (gen h J) r *ᵥ (loss (gen h J) r *ᵥ (Z i *ᵥ p)) =
      (4 * h i) • (h i • (Z i *ᵥ p) - ∑ j, J i j • (X i *ᵥ Z j *ᵥ p)) := by
  have e : loss (gen h J) r *ᵥ (Z i *ᵥ X i *ᵥ p) =
      Z i *ᵥ (loss (gen h J) r *ᵥ (X i *ᵥ p)) + (2 * h i) • (Z i *ᵥ p) := by
    have xx : X i *ᵥ X i *ᵥ p = p := by rw [mulVec_mulVec, X2, one_mulVec]
    rw [loss_apply, spin_comm, loss_apply, mulVec_sub, mulVec_smul, xx]
    abel
  have ex : ∑ j, J i j • (X i *ᵥ Z j *ᵥ p) = ∑ j, J i j • (Z j *ᵥ X i *ᵥ p) := by
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst j; rw [hd, zero_smul, zero_smul]
    rw [mulVec_mulVec, XZ h, ← mulVec_mulVec]
  rw [loss_Z he, mulVec_smul, e, ex]
  funext x
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, Zv, loss_X hs hd he,
    Finset.sum_apply, Xv, ← mul_assoc, ← Finset.sum_mul]
  linear_combination (-4 * h i * (∑ j, J i j * sign (x j)) * p (turn i x)) * sq_sign (x i)

-- Put L = r - T. The test vector for flux is the sum of (L + 3) Zᵢ p / hᵢ.
-- Acting by L - 3 brings in the double commutator minus 9 Zᵢ p.
-- The 1/hᵢ factors let the remaining differences cancel by symmetry of J.
private noncomputable def obs {n : ℕ} (p g : Config n → ℝ) (i : Fin n) :=
  (Z i *ᵥ p) ⬝ᵥ g

private noncomputable def flux {n : ℕ} (h : Fin n → ℝ) (L : Matrix (Config n) (Config n) ℝ)
    (p g : Config n → ℝ) :=
  ∑ i, (((L *ᵥ (Z i *ᵥ p)) ⬝ᵥ g) + 3 * obs p g i) / h i

private theorem obs_nonneg {n : ℕ} {p g : Config n → ℝ} (hp : walsh p) (hg : walsh g)
    (i : Fin n) : 0 ≤ obs p g i := walsh_pair (walsh_spin hp i) hg

private theorem obs_le {n : ℕ} {p g : Config n → ℝ} (hp : walsh p) (hg : walsh g)
    (i j : Fin n) : (X i *ᵥ (Z j *ᵥ p)) ⬝ᵥ g ≤ obs p g j := by
  have h := walsh_pair (walsh_flip (walsh_spin hp j) (le_refl (-1)) (by norm_num) i) hg
  rwa [neg_one_smul, ← sub_eq_add_neg, sub_dotProduct, sub_nonneg] at h

private theorem numeric {h r : ℝ}
    (hb : (4 ≤ h ∧ r ≤ 3) ∨ (29 / 10 ≤ h ∧ r ≤ 21 / 10)) :
    0 < h ∧ 9 ≤ 4 * h * (h - r) := by
  rcases hb with ⟨a, b⟩ | ⟨a, b⟩
  · have h₁ : 0 ≤ h - r := by linarith
    exact ⟨by linarith, by linarith only [a, b, mul_nonneg (sub_nonneg.mpr a) h₁]⟩
  have h₁ : 0 ≤ h - r := by linarith
  exact ⟨by linarith, by linarith only [a, b, mul_nonneg (sub_nonneg.mpr a) h₁]⟩

private theorem local_bound {n : ℕ} {h : Fin n → ℝ} {J : Fin n → Fin n → ℝ}
    (hj : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i) (hd : ∀ i, J i i = 0)
    {p g : Config n → ℝ} {r : ℝ} (he : gen h J *ᵥ p = r • p)
    (hp : walsh p) (hg : walsh g) (i : Fin n) (hh : 0 < h i)
    (hb : 9 ≤ 4 * h i * (h i - ∑ j, J i j)) :
    4 * ∑ j, J i j * (obs p g i - obs p g j) ≤
      (((loss (gen h J) r *ᵥ loss (gen h J) r *ᵥ Z i *ᵥ p) ⬝ᵥ g) - 9 * obs p g i) / h i := by
  have h₁ := sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_left (obs_le hp hg i j) (hj i j)
  have h₂ := mul_le_mul_of_nonneg_right hb (obs_nonneg hp hg i)
  rw [le_div_iff₀ hh, loss_two hs hd he, smul_dotProduct, smul_eq_mul, sub_dotProduct,
    smul_dotProduct, smul_eq_mul, sum_dotProduct]
  simp only [smul_dotProduct, smul_eq_mul, mul_sub, sum_sub_distrib,
    ← Finset.sum_mul]
  unfold obs at h₁ h₂ ⊢
  linarith only [h₂, mul_le_mul_of_nonneg_left h₁ hh.le]

private noncomputable def shift {I : Type} [Fintype I] [DecidableEq I]
    (T : Matrix I I ℝ) (c : ℝ) := c • (1 : Matrix I I ℝ) + T

private theorem shift_apply {I : Type} [Fintype I] [DecidableEq I] (T : Matrix I I ℝ)
    (c : ℝ) (f : I → ℝ) : shift T c *ᵥ f = c • f + T *ᵥ f := by
  rw [shift, add_mulVec, smul_mulVec, one_mulVec]

private theorem summation {n : ℕ} {J : Fin n → Fin n → ℝ} (hs : ∀ i j, J i j = J j i)
    (f : Fin n → ℝ) :
    ∑ i, 4 * ∑ j, J i j * (f i - f j) = 0 := by
  rw [← Finset.mul_sum]
  simp only [mul_sub, sum_sub_distrib]
  rw [sum_comm (f := fun i j => J i j * f i)]
  have e : ∑ j, ∑ i, J i j * f i = ∑ i, ∑ j, J i j * f j :=
    sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [hs]
  rw [e, sub_self]

private theorem flux_step {n : ℕ} {h : Fin n → ℝ} {J : Fin n → Fin n → ℝ}
    (hj : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i) (hd : ∀ i, J i i = 0)
    (hh : ∀ i, 0 < h i) (hb : ∀ i, 9 ≤ 4 * h i * (h i - ∑ j, J i j))
    {p g : Config n → ℝ} {r : ℝ} (he : gen h J *ᵥ p = r • p)
    (hp : walsh p) (hg : walsh g) (c : ℝ) :
    flux h (loss (gen h J) r) p (shift (gen h J) c *ᵥ g) ≤
      (c + r - 3) * flux h (loss (gen h J) r) p g := by
  let L := loss (gen h J) r
  have e (f : Config n → ℝ) : f ⬝ᵥ shift (gen h J) c *ᵥ g =
      (c + r) * (f ⬝ᵥ g) - (L *ᵥ f) ⬝ᵥ g := by
    unfold L
    rw [shift_apply, dotProduct_add, dotProduct_smul, smul_eq_mul, loss_apply, sub_dotProduct,
      smul_dotProduct, smul_eq_mul, move, gen_symm]
    ring
  rw [← sub_nonneg, flux, flux, Finset.mul_sum, ← sum_sub_distrib,
    ← summation hs (obs p g)]
  refine sum_le_sum fun i _ => (local_bound hj hs hd he hp hg i (hh i) (hb i)).trans_eq ?_
  unfold obs
  rw [e, e]
  unfold L
  ring

private theorem walsh_sum {n : ℕ} {I : Type} {s : Finset I} {f : I → Config n → ℝ}
    (h : ∀ i ∈ s, walsh (f i)) : walsh (∑ i ∈ s, f i) := by
  intro w hw
  rw [dotProduct_sum]
  exact sum_nonneg fun i hi => h i hi w hw

private theorem shift_walsh {n : ℕ} {h : Fin n → ℝ} {J : Fin n → Fin n → ℝ}
    (hh : ∀ i, 0 < h i) (hj : ∀ i j, 0 ≤ J i j)
    {c : ℝ} (hc : ∑ i, h i ≤ c) {g : Config n → ℝ} (hg : walsh g) :
    walsh (shift (gen h J) c *ᵥ g) := by
  have hn (i : Fin n) : walsh (g + X i *ᵥ g) := by
    simpa only [one_smul] using walsh_flip hg (by norm_num : (-1 : ℝ) ≤ 1) le_rfl i
  have e : shift (gen h J) c *ᵥ g =
      ((c - ∑ i, h i) • g + ∑ i, h i • (g + X i *ᵥ g)) +
        ∑ i, ∑ j ∈ univ.filter (fun j => i < j), J i j • (Z i *ᵥ Z j *ᵥ g) := by
    simp only [shift_apply, gen, add_mulVec, Matrix.sum_mulVec, smul_mulVec,
      ← mulVec_mulVec, smul_add, sum_add_distrib, ← Finset.sum_smul, sub_smul]
    abel
  rw [e]
  exact walsh_add (walsh_add (walsh_scale (sub_nonneg.mpr hc) hg)
    (walsh_sum fun i _ => walsh_scale (hh i).le (hn i)))
    (walsh_sum fun i _ => walsh_sum fun j _ =>
      walsh_scale (hj i j) (walsh_spin (walsh_spin hg j) i))

-- Gradients of the ratio g / p, with the denominators cleared.
private noncomputable def diff {n : ℕ} (p g : Config n → ℝ) (x y : Config n) :=
  g x * p y - g y * p x

private def ordered {n : ℕ} (p g : Config n → ℝ) :=
  ∀ x y : Config n, x ≤ y → 0 ≤ diff p g x y

private theorem uncross {n : ℕ} {p g : Config n → ℝ} (hp : ∀ x, 0 < p x)
    (hl : lattice p) (hg : ordered p g) (a b : Config n) :
    0 ≤ diff p g a b + diff p g (a ⊓ b) (a ⊔ b) := by
  let d := a ⊓ b
  let e := a ⊔ b
  change 0 ≤ diff p g a b + diff p g d e
  apply nonneg_of_mul_nonneg_left _ (mul_pos (hp d) (hp e))
  have hd : d ≤ b := inf_le_right
  have he : a ≤ e := le_sup_left
  have h₁ := mul_nonneg (mul_pos (hp d) (hp b)).le (hg a e he)
  have h₂ := mul_nonneg (mul_pos (hp e) (hp a)).le (hg d b hd)
  have h₃ := mul_nonneg (show 0 ≤ p d * p e - p a * p b from sub_nonneg.mpr (hl a b))
    (hg d e (inf_le_left.trans le_sup_left))
  unfold diff at *
  linarith only [h₁, h₂, h₃]

private theorem mixed {n : ℕ} {p g : Config n → ℝ} (hp : ∀ x, 0 < p x)
    (hl : lattice p) (hg : ordered p g) {x y : Config n} (h : x ≤ y) (i : Fin n) :
    0 ≤ diff p g (turn i x) y + diff p g x (turn i y) := by
  rcases (h i).eq_or_lt with e | e
  · rcases le_total (x i) (x i).rev with hi | hi
    · have h₁ : turn i x ⊓ y = x := by
        ext j
        by_cases hj : j = i
        · subst j
          rw [Pi.inf_apply, turn, Function.update_self, ← e, inf_eq_right.mpr hi]
        rw [Pi.inf_apply, other hj, inf_eq_left.mpr (h j)]
      have h₂ : turn i x ⊔ y = turn i y := by
        ext j
        by_cases hj : j = i
        · subst j
          rw [Pi.sup_apply, turn, turn, Function.update_self, Function.update_self, ← e,
            sup_eq_left.mpr hi]
        rw [Pi.sup_apply, other hj, other hj, sup_eq_right.mpr (h j)]
      simpa only [h₁, h₂] using uncross hp hl hg (turn i x) y
    have h₁ : x ⊓ turn i y = turn i x := by
      ext j
      by_cases hj : j = i
      · subst j
        rw [Pi.inf_apply, turn, turn, Function.update_self, Function.update_self, ← e,
          inf_eq_right.mpr hi]
      rw [Pi.inf_apply, other hj, other hj, inf_eq_left.mpr (h j)]
    have h₂ : x ⊔ turn i y = y := by
      ext j
      by_cases hj : j = i
      · subst j
        rw [Pi.sup_apply, turn, Function.update_self, ← e, sup_eq_left.mpr hi]
      rw [Pi.sup_apply, other hj, sup_eq_right.mpr (h j)]
    rw [add_comm]
    simpa only [h₁, h₂] using uncross hp hl hg x (turn i y)
  have h₀ : (x i).val < (y i).val := e
  refine add_nonneg (hg _ _ ?_) (hg _ _ ?_) <;> intro j
  · by_cases hj : j = i
    · subst j; unfold turn; rw [Function.update_self]; exact Fin.le_iff_val_le_val.mpr (by omega)
    rw [other hj]
    exact h j
  by_cases hj : j = i
  · subst j; unfold turn; rw [Function.update_self]; exact Fin.le_iff_val_le_val.mpr (by omega)
  rw [other hj]
  exact h j

private theorem shift_ordered {n : ℕ} {h : Fin n → ℝ} {J : Fin n → Fin n → ℝ}
    {p g : Config n → ℝ} {r c : ℝ} (hh : ∀ i, 0 < h i) (hp : ∀ x, 0 < p x)
    (hl : lattice p) (he : gen h J *ᵥ p = r • p)
    (hc : ∀ x y, 0 ≤ c + pot J x + pot J y - r) (hg : ordered p g) :
    ordered p (shift (gen h J) c *ᵥ g) := by
  intro x y hxy
  have e (z) : ∑ i, h i * p (turn i z) = r * p z - pot J z * p z := by
    have a := congrFun he z
    rw [gen_apply, Pi.smul_apply, smul_eq_mul] at a
    exact eq_sub_of_add_eq a
  have a (i) : h i * (diff p g (turn i x) y + diff p g x (turn i y)) =
      h i * g (turn i x) * p y - h i * p (turn i x) * g y +
        (h i * p (turn i y) * g x - h i * g (turn i y) * p x) := by
    unfold diff
    ring
  refine (add_nonneg (mul_nonneg (hc x y) (hg x y hxy))
    (sum_nonneg (s := univ) (fun i _ => mul_nonneg (hh i).le (mixed hp hl hg hxy i)))).trans_eq ?_
  simp_rw [a]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.sum_mul, ← Finset.sum_mul, e, e]
  simp only [diff, shift_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, gen_apply]
  ring

private noncomputable def edge {n : ℕ} (p g : Config n → ℝ) (i : Fin n) (x : Config n) :=
  sign (x i) * diff p g x (turn i x)

private theorem edge_nonneg {n : ℕ} {p g : Config n → ℝ} (hg : ordered p g)
    (i : Fin n) (x : Config n) : 0 ≤ edge p g i x := by
  rw [edge, sign]
  by_cases hi : x i = 0
  · rw [ite_eq_left hi, one_mul]
    apply hg
    intro j
    by_cases hj : j = i
    · subst j; rw [hi]; exact Fin.zero_le _
    rw [other hj]
  rw [ite_eq_right hi, neg_one_mul, diff, neg_sub]
  apply hg (turn i x) x
  intro j
  by_cases hj : j = i
  · subst j; exact Fin.le_iff_val_le_val.mpr (by omega)
  rw [other hj]

-- Summing one signed gradient gives the L Zᵢ p term of the flux.
-- Its other term is nonnegative on the Walsh cone.
private theorem edge_sum {n : ℕ} (p g : Config n → ℝ) (i : Fin n) :
    ∑ x, edge p g i x = 2 * ((Z i *ᵥ X i *ᵥ p) ⬝ᵥ g) := by
  have e : ∑ x, edge p g i x =
      (Z i *ᵥ X i *ᵥ p) ⬝ᵥ g - (Z i *ᵥ p) ⬝ᵥ X i *ᵥ g := by
    rw [dotProduct, dotProduct, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by rw [edge, diff, Zv, Zv, Xv, Xv]; ring
  have he := move (X i) (Z i *ᵥ p) g
  rw [Xt, mulVec_mulVec, anti, neg_mulVec, ← mulVec_mulVec, neg_dotProduct] at he
  rw [e, ← he, sub_neg_eq_add, two_mul]

private theorem edge_le {n : ℕ} {h : Fin n → ℝ} {J : Fin n → Fin n → ℝ}
    {p g : Config n → ℝ} {r : ℝ} (hh : ∀ i, 0 < h i)
    (he : gen h J *ᵥ p = r • p) (hp : walsh p) (hg : walsh g) (ho : ordered p g)
    (i : Fin n) (x : Config n) : edge p g i x ≤ flux h (loss (gen h J) r) p g := by
  have e : edge p g i x ≤ ∑ j, ∑ y, edge p g j y := by
    apply le_trans (single_le_sum (fun y _ => edge_nonneg ho i y) (mem_univ x))
    exact single_le_sum (f := fun j => ∑ y, edge p g j y)
      (fun j _ => sum_nonneg fun y _ => edge_nonneg ho j y) (mem_univ i)
  refine e.trans (sum_le_sum fun j _ => ?_)
  rw [edge_sum, loss_Z he, smul_dotProduct, smul_eq_mul, le_div_iff₀ (hh j)]
  linarith only [obs_nonneg hp hg j]

-- A positive multiple of the total spin dominates any ratio on the
-- finite cube. Both order and Walsh positivity hold for the dominator.
private theorem dominate {n : ℕ} {p : Config n → ℝ} (hp : ∀ x, 0 < p x) (hw : walsh p)
    (w : Config n → ℝ) : ∃ g, walsh g ∧ ordered p g ∧ ordered p (g - w) := by
  let z := ∑ i, Z i *ᵥ p
  have hwz : walsh z := walsh_sum fun i _ => walsh_spin hw i
  have strict (x y : Config n) (hlt : x < y) : 0 < diff p z x y := by
    have hc : ∃ i, x i < y i := by
      by_contra! h
      exact hlt.not_ge h
    obtain ⟨i, hi⟩ := hc
    have he : sign (y i) < sign (x i) := by
      have h₁ : (x i).val < (y i).val := hi
      rw [sign, sign, ite_eq_left (by omega : x i = 0), ite_eq_right (by omega : y i ≠ 0)]
      norm_num
    have hsum := sum_lt_sum (fun j _ => sign_anti (hlt.le j)) ⟨i, mem_univ i, he⟩
    unfold diff z
    simp only [Finset.sum_apply, Zv, ← Finset.sum_mul]
    rw [mul_assoc, mul_assoc, mul_comm (p y), ← sub_mul]
    exact mul_pos (sub_pos.mpr hsum) (mul_pos (hp _) (hp _))
  obtain ⟨c, hc⟩ := (Set.finite_range fun a : Config n × Config n =>
    diff p w a.1 a.2 / diff p z a.1 a.2).bddAbove
  let b := max c 0
  have hb : 0 ≤ b := le_max_right _ _
  have scale (x y) : diff p (b • z) x y = b * diff p z x y := by
    simp only [diff, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨b • z, walsh_scale hb hwz, fun x y h => ?_, fun x y h => ?_⟩
  · rw [scale]
    rcases h.eq_or_lt with rfl | h'
    · simp [diff]
    exact mul_nonneg hb (strict x y h').le
  rcases h.eq_or_lt with rfl | h'
  · simp [diff]
  have hh : diff p w x y / diff p z x y ≤ b :=
    (hc (Set.mem_range_self (x, y))).trans (le_max_left _ _)
  have he := (div_le_iff₀ (strict _ _ h')).mp hh
  rw [← scale] at he
  simp only [diff, Pi.sub_apply] at he ⊢
  linarith only [he]

private theorem choose_shift {n : ℕ} (h : Fin n → ℝ) (J : Fin n → Fin n → ℝ) (r : ℝ) :
    ∃ c : ℝ, (∑ i, h i) ≤ c ∧ 0 < c + r - 3 ∧
      ∀ x y, 0 ≤ c + pot J x + pot J y - r := by
  obtain ⟨a, ha⟩ := (Set.finite_range (pot J)).bddBelow
  refine ⟨max (∑ i, h i) (max (4 - r) (r - 2 * a)), le_max_left _ _, ?_, fun x y => ?_⟩
  · have h₁ := le_max_right (∑ i, h i) (max (4 - r) (r - 2 * a))
    linarith only [h₁, le_max_left (4 - r) (r - 2 * a)]
  have h₁ := le_max_right (∑ i, h i) (max (4 - r) (r - 2 * a))
  linarith only [h₁, le_max_right (4 - r) (r - 2 * a), ha (Set.mem_range_self x),
    ha (Set.mem_range_self y)]

private theorem compare_powers {a b d e : ℝ} (ha : 0 < a) (hb : a < b)
    (h : ∀ k : ℕ, b ^ k * d ≤ a ^ k * e) : d ≤ 0 := by
  by_contra! hd
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (e / d) ((one_lt_div ha).mpr hb)
  rw [div_pow, div_lt_div_iff₀ hd (pow_pos ha k), mul_comm e] at hk
  exact hk.not_ge (h k)

-- An eigenmode growing faster than the flux must have zero gradient.
-- Only the upper comparison vector needs Walsh positivity.
private theorem compare_edge {n : ℕ} {p w : Config n → ℝ}
    {M : Matrix (Config n) (Config n) ℝ} {a b : ℝ}
    (hp : ∀ x, 0 < p x) (hw : walsh p) (ha : 0 < a) (hb : a < b)
    (F : (Config n → ℝ) → ℝ)
    (hm : ∀ g, walsh g → walsh (M *ᵥ g)) (ho : ∀ g, ordered p g → ordered p (M *ᵥ g))
    (hf : ∀ g, walsh g → F (M *ᵥ g) ≤ a * F g)
    (hi : ∀ g, walsh g → ordered p g → ∀ i x, edge p g i x ≤ F g)
    (he : M *ᵥ w = b • w) (i : Fin n) (x : Config n) : edge p w i x ≤ 0 := by
  obtain ⟨z, hz, hz', hd⟩ := dominate hp hw w
  have iter (k : ℕ) : ∃ g, walsh g ∧ ordered p g ∧ ordered p (g - b ^ k • w) ∧
      F g ≤ a ^ k * F z := by
    induction k with
    | zero => exact ⟨z, hz, hz', by simpa, by simp⟩
    | succ k ih =>
      obtain ⟨g, hg, hg', hd', h⟩ := ih
      refine ⟨M *ᵥ g, hm _ hg, ho _ hg', ?_, ?_⟩
      · have h' := ho _ hd'
        rwa [mulVec_sub, mulVec_smul, he, smul_smul, ← pow_succ] at h'
      rw [pow_succ', mul_assoc]
      exact (hf g hg).trans (mul_le_mul_of_nonneg_left h ha.le)
  refine compare_powers (e := F z) ha hb fun k => ?_
  obtain ⟨g, hg, hg', hd', h⟩ := iter k
  refine le_trans ?_ ((hi g hg hg' i x).trans h)
  have z' := edge_nonneg hd' i x
  simp only [edge, diff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at z' ⊢
  linarith only [z']

private theorem proportional {n : ℕ} {p w : Config n → ℝ} (hp : ∀ x, 0 < p x)
    (he : ∀ i x, edge p w i x = 0) : ∃ c : ℝ, w = c • p := by
  let c := w 0 / p 0
  have h : w 0 = c * p 0 := (div_mul_cancel₀ _ (hp _).ne').symm
  refine ⟨c, funext (spread (P := fun x => w x = c * p x) h ?_)⟩
  intro x i hx
  have e := he i x
  rw [edge, mul_eq_zero] at e
  have hn : sign (x i) ≠ 0 := by unfold sign; split <;> norm_num
  have eq := e.resolve_left hn
  rw [diff, hx, sub_eq_zero] at eq
  exact mul_right_cancel₀ (hp x).ne' (eq.symm.trans (by ring))

private theorem fast {n : ℕ} {h : Fin n → ℝ} {J : Fin n → Fin n → ℝ}
    (hj : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i) (hd : ∀ i, J i i = 0)
    (hh : ∀ i, 0 < h i) (hb : ∀ i, 9 ≤ 4 * h i * (h i - ∑ j, J i j))
    {p : Config n → ℝ} {r : ℝ} (he : gen h J *ᵥ p = r • p)
    (hp : cone p) (hpp : ∀ x, 0 < p x)
    {w : Config n → ℝ} {μ : ℝ} (hw : gen h J *ᵥ w = μ • w) (hμ : r - 3 < μ) :
    ∃ t : ℝ, w = t • p := by
  obtain ⟨c, hc, hc', hc''⟩ := choose_shift h J r
  have e : shift (gen h J) c *ᵥ w = (c + μ) • w := by
    rw [shift_apply, hw, add_smul]
  have cmp := fun {v} (hv : shift (gen h J) c *ᵥ v = (c + μ) • v) =>
    compare_edge hpp hp.2.2 hc' (by linarith only [hμ] : c + r - 3 < c + μ)
      (flux h (loss (gen h J) r) p)
      (fun _ => shift_walsh hh hj hc) (fun _ => shift_ordered hh hpp hp.2.1 he hc'')
      (fun _ hg => flux_step hj hs hd hh hb he hp.2.2 hg c)
      (fun _ => edge_le hh he hp.2.2) hv
  apply proportional hpp
  intro i x
  refine le_antisymm (cmp e i x) ?_
  have hl := cmp (v := -w) (by rw [mulVec_neg, e, smul_neg]) i x
  simp only [edge, diff, Pi.neg_apply] at hl ⊢
  linarith only [hl]

-- Lift the exclusion of fast eigenmodes to a quadratic form by
-- correcting the ground direction with its rank-one projector.
private theorem real_gap {I : Type} [Fintype I] [DecidableEq I]
    {T : Matrix I I ℝ} {p : I → ℝ} {r : ℝ} (hs : Tᵀ = T) (hn : p ⬝ᵥ p = 1)
    (he : T *ᵥ p = r • p)
    (hf : ∀ {w : I → ℝ} {μ : ℝ}, T *ᵥ w = μ • w → r - 3 < μ → ∃ t : ℝ, w = t • p)
    (v : I → ℝ) (hv : p ⬝ᵥ v = 0) : v ⬝ᵥ T *ᵥ v ≤ (r - 3) * (v ⬝ᵥ v) := by
  let D := loss T (r - 3) + (3 : ℝ) • vecMulVec p p
  have hd : Dᵀ = D := by
    simp only [D, loss, transpose_add, transpose_sub, transpose_smul, transpose_one, hs,
      transpose_vecMulVec]
  have herm : D.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hd]
  have dp : D *ᵥ p = 0 := by
    unfold D
    rw [add_mulVec, loss_apply, he, smul_mulVec, vecMulVec_mulVec, hn]
    simp only [MulOpposite.op_one, one_smul]
    module
  have act (w : I → ℝ) (hw : p ⬝ᵥ w = 0) :
      D *ᵥ w = (r - 3) • w - T *ᵥ w := by
    unfold D
    rw [add_mulVec, loss_apply, smul_mulVec, vecMulVec_mulVec, hw]
    simp
  have psd : D.PosSemidef := by
    rw [herm.posSemidef_iff_eigenvalues_nonneg]
    intro i
    let w := (herm.eigenvectorBasis i).ofLp
    let a := herm.eigenvalues i
    have hw : w ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.mpr (herm.eigenvectorBasis.orthonormal.ne_zero i)
    have h₁ : D *ᵥ w = a • w := herm.mulVec_eigenvectorBasis i
    change 0 ≤ a
    by_contra! ha
    have e := move D p w
    rw [hd, dp, zero_dotProduct, h₁, dotProduct_smul, smul_eq_mul] at e
    have ho := (mul_eq_zero.mp e.symm).resolve_left ha.ne
    rw [act w ho] at h₁
    have eq : T *ᵥ w = (r - 3 - a) • w := by
      rw [sub_smul, ← h₁, sub_sub_cancel]
    obtain ⟨t, ht⟩ := hf eq (by linarith)
    rw [ht, dotProduct_smul, smul_eq_mul, hn, mul_one] at ho
    exact hw (by rw [ht, ho, zero_smul])
  have h : 0 ≤ v ⬝ᵥ D *ᵥ v := by simpa only [star_trivial] using psd.dotProduct_mulVec_nonneg v
  rwa [act v hv, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at h

private noncomputable def localOp {n : ℕ} (i : Fin n) (P : Matrix (Fin 2) (Fin 2) ℂ) : Op n :=
  Matrix.of fun x y => ∏ k, (if k = i then P else 1) (x k) (y k)

private theorem local_X {n : ℕ} (i : Fin n) :
    localOp i !![0, 1; 1, 0] = (X i).map Complex.ofReal := by
  ext x y
  have pauli (a b : Fin 2) : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) a b =
      if a.rev = b then 1 else 0 := by fin_cases a <;> fin_cases b <;> rfl
  have e (k : Fin n) :
      (if k = i then (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) else 1) (x k) (y k) =
      if turn i x k = y k then 1 else 0 := by
    by_cases h : k = i
    · subst k; rw [ite_eq_left rfl, pauli, turn, Function.update_self]
    rw [ite_eq_right h, other h, Matrix.one_apply]
  rw [localOp, of_apply, Matrix.map_apply, X, of_apply]
  simp_rw [e]
  by_cases h : turn i x = y
  · simp [h]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h
  rw [ite_eq_right h, Complex.ofReal_zero]
  exact prod_eq_zero (mem_univ k) (ite_eq_right hk)

private theorem local_Z {n : ℕ} (i : Fin n) :
    localOp i !![1, 0; 0, -1] = (Z i).map Complex.ofReal := by
  ext x y
  have pauli (a b : Fin 2) : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) a b =
      if a = b then (sign a : ℂ) else 0 := by
    fin_cases a <;> fin_cases b <;> simp [sign]
  rw [localOp, of_apply, Matrix.map_apply, Z, diagonal_apply]
  by_cases h : x = y
  · subst y
    rw [ite_eq_left rfl, prod_eq_single_of_mem i (mem_univ _), ite_eq_left rfl, pauli,
      ite_eq_left rfl]
    exact fun j _ hj => by rw [ite_eq_right hj, Matrix.one_apply_eq]
  rw [ite_eq_right h, Complex.ofReal_zero]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h
  refine prod_eq_zero (mem_univ k) ?_
  by_cases hki : k = i
  · rw [ite_eq_left hki, pauli, ite_eq_right hk]
  rw [ite_eq_right hki, Matrix.one_apply, ite_eq_right hk]

private theorem complex_op {n : ℕ} (h : Fin n → ℝ) (J : Fin n → Fin n → ℝ) :
    -(∑ i, (h i : ℂ) • localOp i !![0, 1; 1, 0]) -
      (∑ i, ∑ j ∈ univ.filter (fun j => i < j),
        (J i j : ℂ) • (localOp i !![1, 0; 0, -1] * localOp j !![1, 0; 0, -1])) =
        -(gen h J).map Complex.ofReal := by
  ext x y
  simp only [local_X, local_Z, gen, Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.map_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum]
  ring

private theorem complex_gap {I : Type} [Fintype I] (T : Matrix I I ℝ)
    (p : I → ℝ) (r : ℝ) (h : ∀ v : I → ℝ, p ⬝ᵥ v = 0 → v ⬝ᵥ T *ᵥ v ≤ (r - 3) * (v ⬝ᵥ v))
    (v : I → ℂ) (hv : star (fun i => (p i : ℂ)) ⬝ᵥ v = 0) :
    (-r + 3) * (star v ⬝ᵥ v).re ≤ energyOn (-(T.map Complex.ofReal)) v := by
  let a := fun i => (v i).re
  let b := fun i => (v i).im
  have ha : p ⬝ᵥ a = 0 := by
    simpa only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
      Complex.re_sum, Complex.re_ofReal_mul, Complex.zero_re] using congrArg Complex.re hv
  have hb : p ⬝ᵥ b = 0 := by
    simpa only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
      Complex.im_sum, Complex.im_ofReal_mul, Complex.zero_im] using congrArg Complex.im hv
  have hn : (star v ⬝ᵥ v).re = a ⬝ᵥ a + b ⬝ᵥ b := by
    simp only [a, b, dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add, sum_add_distrib]
  have e : (star v ⬝ᵥ (T.map Complex.ofReal) *ᵥ v).re =
      a ⬝ᵥ T *ᵥ a + b ⬝ᵥ T *ᵥ b := by
    simp only [a, b, dotProduct, mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
      Finset.mul_sum, Complex.re_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, neg_mul, sub_neg_eq_add]
  rw [hn, energyOn, neg_mulVec, dotProduct_neg, Complex.neg_re, e]
  linarith only [h a ha, h b hb]

end S221Aux

open S221Aux

theorem S221 : QPCP.Statement.S221 := by
  intro n h J hJ hsym hdiag bounds site A
  have hh (i) := (numeric (bounds i)).1
  have hb (i) := (numeric (bounds i)).2
  obtain ⟨p, r, hp, hn, he, hpp⟩ := ground hh hJ
  have eq : A = -(gen h J).map Complex.ofReal := complex_op h J
  rw [eq]
  refine ⟨fun x => (p x : ℂ), -r, ?_, ?_, ?_⟩
  · simpa only [IsStateOn, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_one] using congrArg Complex.ofReal hn
  · funext x
    rw [neg_mulVec, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_neg, neg_mul]
    congr 1
    simp only [mulVec, dotProduct, Matrix.map_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    exact congrArg Complex.ofReal (congrFun he x)
  exact complex_gap _ p r (real_gap (gen_symm h J) hn he
    (fast hJ hsym hdiag hh hb he hp hpp))

end QPCP.Proof
