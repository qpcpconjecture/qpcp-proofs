import QPCP.Statements

namespace QPCP.Proof

open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

-- Volume VI, Lemmas 7.5 and 7.7. Construct the Majorana operators
-- in the given representation. Positive Fourier modes of the
-- sine-weighted operators anticommute, including with themselves.
namespace S181Aux

private def path {ι : Type} [Fintype ι] [DecidableEq ι] (t : ℕ)
    (P : ℕ → Matrix ι ι ℂ) : Prop :=
  (∀ j, j < 2 * t → (P j)ᴴ = P j ∧ P j * P j = 1) ∧
  (∀ j, j + 1 < 2 * t → P j * P (j + 1) = -(P (j + 1) * P j)) ∧
  ∀ i j, i + 2 ≤ j → j < 2 * t → P i * P j = P j * P i

-- The product at odd zero-based indices anticommutes only with P 0.
-- Insert one factor at a time, shifting the exceptional index left.
private theorem initial {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {P : ℕ → Matrix ι ι ℂ} (hp : path t P) (s : ℕ) (hs : s ≤ t) :
    ∃ D : Matrix ι ι ℂ, Dᴴ = D ∧ D * D = 1 ∧
      ∀ j, j < 2 * t → D * P j = if j = 2 * s then -(P j * D) else P j * D := by
  induction hs using Nat.decreasingInduction with
  | self =>
    refine ⟨1, conjTranspose_one, Matrix.one_mul _, fun j hj => ?_⟩
    rw [ite_eq_right hj.ne, Matrix.one_mul, Matrix.mul_one]
  | of_succ s hs ih =>
    obtain ⟨D, hd, hsq, he⟩ := ih
    let k := 2 * s + 1
    have hk : k < 2 * t := by unfold k; omega
    have ek : D * P k = P k * D := by rw [he k hk, ite_eq_right (by unfold k; omega)]
    obtain ⟨ha, hb⟩ := hp.1 k hk
    refine ⟨P k * D, ?_, ?_, ?_⟩
    · rw [conjTranspose_mul, hd, ha, ek]
    · rw [← Matrix.mul_assoc, Matrix.mul_assoc (P k), ek, ← Matrix.mul_assoc,
        hb, Matrix.one_mul, hsq]
    intro j hj
    have e := he j hj
    rw [Matrix.mul_assoc, e]
    by_cases h : j = 2 * s
    · subst j
      have ea : P k * P (2 * s) = -(P (2 * s) * P k) :=
        (neg_eq_iff_eq_neg.mp (hp.2.1 (2 * s) hk).symm)
      rw [ite_eq_right (by omega : 2 * s ≠ 2 * (s + 1)), ite_eq_left rfl,
        ← Matrix.mul_assoc, ea, Matrix.neg_mul, Matrix.mul_assoc]
    rw [ite_eq_right h]
    by_cases h' : j = 2 * (s + 1)
    · have ea : P k * P j = -(P j * P k) := by
        have e : j = k + 1 := by unfold k; omega
        subst j
        exact hp.2.1 k hj
      rw [ite_eq_left h', Matrix.mul_neg, ← Matrix.mul_assoc, ea, Matrix.neg_mul,
        neg_neg, Matrix.mul_assoc]
    have ec : P k * P j = P j * P k := by
      rcases (show k = j ∨ k + 2 ≤ j ∨ j + 2 ≤ k by unfold k; omega) with rfl | h₁ | h₁
      · rfl
      · exact hp.2.2 k j h₁ hj
      · exact (hp.2.2 j k h₁ hk).symm
    rw [ite_eq_right h', ← Matrix.mul_assoc, ec, Matrix.mul_assoc]

private noncomputable def chain {ι : Type} [Fintype ι]
    (P : ℕ → Matrix ι ι ℂ) (D : Matrix ι ι ℂ) : ℕ → Matrix ι ι ℂ
  | 0 => D
  | j + 1 => (-Complex.I) • (chain P D j * P j)

private def majorana {ι : Type} [Fintype ι] [DecidableEq ι] (t : ℕ)
    (G : ℕ → Matrix ι ι ℂ) : Prop :=
  (∀ j, j ≤ 2 * t → (G j)ᴴ = G j ∧ G j * G j = 1) ∧
  ∀ i j, i ≤ 2 * t → j ≤ 2 * t → i ≠ j → G i * G j = -(G j * G i)

private theorem realize {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {P : ℕ → Matrix ι ι ℂ} (hp : path t P) :
    ∃ G, majorana t G ∧ ∀ j, j < 2 * t → G j * G (j + 1) = (-Complex.I) • P j := by
  obtain ⟨D, hd, hsq, he⟩ := initial hp 0 (Nat.zero_le _)
  let G := chain P D
  have step (j : ℕ) : G (j + 1) = (-Complex.I) • (G j * P j) := by unfold G; rw [chain]
  have move (j k) (hjk : j ≤ k) (hk : k < 2 * t) :
      G j * P k = if k = j then -(P k * G j) else P k * G j := by
    induction j with
    | zero => exact he k hk
    | succ j ih =>
      have e := ih (by omega)
      rw [ite_eq_right (by omega : k ≠ j)] at e
      rw [step, Matrix.smul_mul, Matrix.mul_assoc]
      by_cases h : k = j + 1
      · subst k
        rw [ite_eq_left rfl, hp.2.1 j hk, Matrix.mul_neg, ← Matrix.mul_assoc,
          e, Matrix.mul_assoc, Matrix.mul_smul, smul_neg]
      rw [ite_eq_right h, hp.2.2 j k (by omega) hk, ← Matrix.mul_assoc, e,
        Matrix.mul_assoc, Matrix.mul_smul]
  have anti (j) (hj : j < 2 * t) : G j * P j = -(P j * G j) := by
    rw [move j j le_rfl hj, ite_eq_left rfl]
  have sq (j) (hj : j ≤ 2 * t) : (G j)ᴴ = G j ∧ G j * G j = 1 := by
    induction j with
    | zero => exact ⟨hd, hsq⟩
    | succ j ih =>
      obtain ⟨h₁, h₂⟩ := ih (by omega)
      obtain ⟨h₃, h₄⟩ := hp.1 j hj
      have e := anti j hj
      have e' : P j * G j = -(G j * P j) := neg_eq_iff_eq_neg.mp e.symm
      rw [step]
      constructor
      · rw [conjTranspose_smul, conjTranspose_mul, h₁, h₃, e', star_neg,
          Complex.star_def, Complex.conj_I, neg_neg, smul_neg, neg_smul]
      · rw [smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul_neg, Complex.I_mul_I,
          ← Matrix.mul_assoc, Matrix.mul_assoc (G j), e', Matrix.mul_neg, ← Matrix.mul_assoc,
          h₂, Matrix.one_mul, Matrix.neg_mul, h₄, neg_one_smul, neg_neg]
  have adj (j) (hj : j < 2 * t) : G j * G (j + 1) = (-Complex.I) • P j := by
    rw [step, Matrix.mul_smul, ← Matrix.mul_assoc, (sq j hj.le).2, Matrix.one_mul]
  have ac (i j) (hij : i < j) (hj : j ≤ 2 * t) : G i * G j = -(G j * G i) := by
    induction j with
    | zero => omega
    | succ j ih =>
      rcases (show i ≤ j by omega).eq_or_lt with rfl | hlt
      · rw [adj _ hj, step, Matrix.smul_mul, Matrix.mul_assoc,
          neg_eq_iff_eq_neg.mp (anti _ hj).symm, Matrix.mul_neg, ← Matrix.mul_assoc,
          (sq _ (by omega)).2, Matrix.one_mul, smul_neg, neg_neg]
      have e := move i j hlt.le hj
      rw [ite_eq_right hlt.ne'] at e
      rw [step, Matrix.mul_smul, ← Matrix.mul_assoc, ih hlt (by omega), Matrix.neg_mul,
        Matrix.mul_assoc, e, ← Matrix.mul_assoc, Matrix.smul_mul, smul_neg]
  refine ⟨G, ⟨sq, fun i j hi hj h => ?_⟩, adj⟩
  exact h.lt_or_gt.elim (fun e => ac i j e hj)
    (fun e => neg_eq_iff_eq_neg.mp (ac j i e hi).symm)

-- A cycle of length N = 2t+2 with a zero weight at the missing vertex.
private def N (t : ℕ) := 2 * t + 2
private noncomputable def angle (t : ℕ) := Real.pi / (2 * (t : ℝ) + 2)
private noncomputable def s (t j : ℕ) := Real.sin (((j : ℝ) + 1) * angle t)
private noncomputable def edge (t j : ℕ) := s t j * s t (j + 1)
private noncomputable def coeff (t k : ℕ) := Real.sin (2 * (k : ℝ) * angle t)
private noncomputable def cot (t : ℕ) := Real.cos (angle t) / Real.sin (angle t)
private noncomputable def root (t : ℕ) :=
  Complex.exp (((2 * angle t : ℝ) : ℂ) * Complex.I)

private theorem size (t : ℕ) : (N t : ℝ) = 2 * t + 2 := by simp [N]

private theorem period (t : ℕ) : (N t : ℝ) * angle t = Real.pi := by
  rw [size, angle, mul_div_cancel₀ _ (by positivity)]

private theorem root_pow (t k : ℕ) :
    root t ^ k = Complex.exp (2 * Real.pi * Complex.I * k / ((N t : ℕ) : ℂ)) := by
  rw [root, ← Complex.exp_nat_mul]
  congr 1
  unfold angle N
  push_cast
  ring

private theorem root_full (t : ℕ) : root t ^ N t = 1 := by
  rw [root_pow, Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (by unfold N; omega)]

private theorem root_ne {t k : ℕ} (hk : 0 < k) (hlt : k < N t) :
    root t ^ k ≠ 1 := by
  rw [root_pow, Ne, Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (by omega)]
  exact Nat.not_dvd_of_pos_of_lt hk hlt

private theorem root_unit (t j : ℕ) :
    star (root t ^ j) * root t ^ j = 1 := by
  rw [star_pow, ← mul_pow, root, Complex.star_def, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  simp

private theorem root_geom {t k : ℕ} (hk : 0 < k) (hlt : k < N t) :
    ∑ j ∈ range (N t), (root t ^ (j + 1)) ^ k = 0 := by
  have e : ∑ j ∈ range (N t), (root t ^ k) ^ j = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr (root_ne hk hlt))
    rw [geom_sum_mul, ← pow_mul, mul_comm k, pow_mul, root_full, one_pow, sub_self]
  simp_rw [← pow_mul, mul_comm _ k, pow_mul, pow_succ, ← Finset.sum_mul, e, zero_mul]

private theorem root_trig (t j : ℕ) :
    root t ^ j =
      (Real.cos (2 * (j : ℝ) * angle t) : ℂ) + (coeff t j : ℂ) * Complex.I := by
  rw [root, ← Complex.exp_nat_mul, coeff, ← Complex.exp_ofReal_mul_I]
  congr 1
  push_cast
  ring

private theorem sine (t j : ℕ) :
    (coeff t j : ℂ) = Complex.I / 2 * (star (root t ^ j) - root t ^ j) := by
  rw [root_trig, Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I]
  linear_combination (coeff t j : ℂ) * Complex.I_sq

private theorem square (t j : ℕ) :
    ((s t j : ℂ) ^ 2) =
      (2 - (root t ^ (j + 1) + star (root t ^ (j + 1)))) / 4 := by
  rw [root_trig, Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I, s, ← Complex.ofReal_pow, Real.sin_sq_eq_half_sub,
    Nat.cast_succ, mul_assoc (2 : ℝ)]
  push_cast
  ring

private theorem root_inj {t i j : ℕ} (hi : i < N t) (hj : j < N t)
    (e : root t ^ (i + 1) = root t ^ (j + 1)) : i = j := by
  have h (a b : ℕ) (hab : a < b) (hb : b < N t)
      (h' : root t ^ (a + 1) = root t ^ (b + 1)) : False := by
    have hn : root t ^ (a + 1) ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    have eq : root t ^ (b - a) = 1 := by
      apply mul_left_cancel₀ hn
      rw [← pow_add, show a + 1 + (b - a) = b + 1 by omega, mul_one, h']
    exact root_ne (by omega) (by omega : b - a < N t) eq
  exact le_antisymm (not_lt.mp fun hl => h j i hl hi e.symm)
    (not_lt.mp fun hl => h i j hl hj e)

private theorem orthogonal {t i j : ℕ} (hi : i < N t) (hj : j < N t) :
    ∑ k ∈ range (N t), star ((root t ^ (i + 1)) ^ k) * (root t ^ (j + 1)) ^ k =
      if i = j then (N t : ℂ) else 0 := by
  let z := star (root t ^ (i + 1)) * root t ^ (j + 1)
  have eq (k : ℕ) : star ((root t ^ (i + 1)) ^ k) * (root t ^ (j + 1)) ^ k = z ^ k := by
    rw [star_pow, ← mul_pow]
  simp_rw [eq]
  by_cases h : i = j
  · subst j
    unfold z
    simp only [root_unit, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, ite_true]
  rw [ite_eq_right h]
  have hn : z ≠ 1 := by
    intro e
    apply h
    apply root_inj hi hj
    apply mul_left_cancel₀ (show star (root t ^ (i + 1)) ≠ 0 by
      rw [star_ne_zero]; exact pow_ne_zero _ (Complex.exp_ne_zero _))
    exact (root_unit _ _).trans e.symm
  refine (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hn)
  have hz (a : ℕ) : (root t ^ a) ^ N t = 1 := by
    rw [← pow_mul, mul_comm a, pow_mul, root_full, one_pow]
  rw [geom_sum_mul]
  unfold z
  rw [mul_pow, ← star_pow, hz, hz, star_one, one_mul, sub_self]

private theorem half_period (t : ℕ) : ((t : ℝ) + 1) * angle t = Real.pi / 2 := by
  have h := period t
  rw [size] at h
  linarith only [h]

private theorem last (t : ℕ) : s t (2 * t + 1) = 0 := by
  rw [s, show ((↑(2 * t + 1 : ℕ) : ℝ) + 1) = ↑(N t) by unfold N; push_cast; ring,
    period, Real.sin_pi]

private theorem theta_range (t : ℕ) : 0 < angle t ∧ angle t < Real.pi := by
  unfold angle
  exact ⟨by positivity, div_lt_self Real.pi_pos (by linarith [Nat.cast_nonneg (α := ℝ) t])⟩

private theorem pos {t k : ℕ} (h : k ∈ range t) : 0 < coeff t (k + 1) := by
  have h₁ := (theta_range t).1
  have h₂ : (k : ℝ) + 1 ≤ t := by exact_mod_cast (mem_range.mp h : k + 1 ≤ t)
  rw [coeff, Nat.cast_succ]
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [← period t, size]
  exact mul_lt_mul_of_pos_right (by linarith only [h₂]) h₁

private theorem sum_cos (t : ℕ) (b : ℝ) :
    ∑ j ∈ range (N t), Real.cos (2 * angle t * j + b) = 0 := by
  have h := Real.sin_mul_sum_cos (N t) (2 * angle t) b
  rw [show (N t : ℝ) * (2 * angle t) / 2 = Real.pi by
    rw [← period t]; ring, Real.sin_pi, zero_mul, show 2 * angle t / 2 = angle t by ring] at h
  exact (mul_eq_zero.mp h).resolve_left (Real.sin_pos_of_pos_of_lt_pi
    (theta_range t).1 (theta_range t).2).ne'

private theorem sum_coeff (t : ℕ) : ∑ k ∈ range t, coeff t (k + 1) = cot t := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (theta_range t).1 (theta_range t).2
  have h := Real.sin_mul_sum_sin t (2 * angle t) (2 * angle t)
  have hf : (t : ℝ) * (2 * angle t) / 2 = Real.pi / 2 - angle t := by
    linarith only [half_period t]
  have hg : ((t : ℝ) - 1) * (2 * angle t) / 2 + 2 * angle t = Real.pi / 2 := by
    linarith only [half_period t]
  rw [show 2 * angle t / 2 = angle t by ring, hf, hg, Real.sin_pi_div_two,
    Real.sin_pi_div_two_sub, mul_one] at h
  rw [cot, eq_div_iff hs.ne', mul_comm]
  simp_rw [coeff, Nat.cast_succ,
    show ∀ k : ℝ, 2 * (k + 1) * angle t = 2 * angle t * k + 2 * angle t from fun k => by ring]
  exact h

private theorem sum_sq (t : ℕ) :
    ∑ j ∈ range (2 * t + 1), (s t j : ℂ) ^ 2 = (N t : ℂ) / 2 := by
  have h : ∑ j ∈ range (N t), s t j ^ 2 = (N t : ℝ) / 2 := by
    have e (j : ℕ) : s t j ^ 2 =
        1 / 2 - Real.cos (2 * angle t * j + 2 * angle t) / 2 := by
      rw [s, Real.sin_sq_eq_half_sub]
      ring_nf
    simp_rw [e]
    rw [sum_sub_distrib, ← sum_div, ← sum_div, sum_cos, sum_const, card_range, nsmul_eq_mul]
    ring
  rw [N, sum_range_succ, last, zero_pow (by norm_num : 2 ≠ 0), add_zero] at h
  simpa only [N, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_ofNat] using congrArg Complex.ofReal h

private theorem sum_edges (t : ℕ) : ∑ j ∈ range (2 * t), edge t j =
    ((t : ℝ) + 1) * Real.cos (angle t) := by
  have h : 2 * ∑ j ∈ range (N t), edge t j = (N t : ℝ) * Real.cos (angle t) := by
    have e (j : ℕ) : 2 * edge t j =
        Real.cos (angle t) - Real.cos (2 * angle t * j + 3 * angle t) := by
      rw [edge, s, s, ← mul_assoc, Real.two_mul_sin_mul_sin, Nat.cast_succ,
        show ((j : ℝ) + 1) * angle t - (j + 1 + 1) * angle t = -angle t by ring,
        Real.cos_neg]
      ring_nf
    rw [Finset.mul_sum]
    simp_rw [e]
    rw [sum_sub_distrib, sum_cos, sub_zero, sum_const, card_range, nsmul_eq_mul]
  have h₁ : edge t (2 * t) = 0 := by rw [edge, last, mul_zero]
  have h₂ : edge t (2 * t + 1) = 0 := by rw [edge, last, zero_mul]
  rw [size, N, sum_range_succ, sum_range_succ, h₁, h₂] at h
  linarith only [h]

private theorem vanish {t k : ℕ} (hk : 2 ≤ k) (hu : k ≤ 2 * t) :
    ∑ j ∈ range (2 * t + 1), (root t ^ (j + 1)) ^ k * (s t j : ℂ) ^ 2 = 0 := by
  suffices ∑ j ∈ range (N t), (root t ^ (j + 1)) ^ k * (s t j : ℂ) ^ 2 = 0 by
    simpa only [N, sum_range_succ _ (2 * t + 1), last, Complex.ofReal_zero,
      zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] using this
  have e (j : ℕ) : (root t ^ (j + 1)) ^ k * (s t j : ℂ) ^ 2 =
      ((2 : ℂ) * (root t ^ (j + 1)) ^ k - (root t ^ (j + 1)) ^ (k + 1) -
        (root t ^ (j + 1)) ^ (k - 1)) / 4 := by
    let z := root t ^ (j + 1)
    have he : z ^ k * star z = z ^ (k - 1) := by
      calc
        _ = z ^ (k - 1) * (star z * z) := by
          rw [mul_comm (star z), ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
        _ = _ := by rw [show star z * z = 1 from root_unit _ _, mul_one]
    unfold z at he
    rw [square, pow_succ _ k, ← he]
    ring
  simp_rw [e]
  rw [← sum_div, sum_sub_distrib, sum_sub_distrib, ← Finset.mul_sum,
    root_geom (by omega : 0 < k) (by unfold N; omega),
    root_geom (by omega : 0 < k + 1) (by unfold N; omega),
    root_geom (by omega : 0 < k - 1) (by unfold N; omega)]
  simp

private noncomputable def phase (t k j : ℕ) : ℂ := (root t ^ (j + 1)) ^ k

private noncomputable def comb {ι : Type} (t : ℕ) (G : ℕ → Matrix ι ι ℂ)
    (u : ℕ → ℂ) := ∑ j ∈ range (2 * t + 1), (u j * (s t j : ℂ)) • G j

private noncomputable def mode {ι : Type} (t : ℕ) (G : ℕ → Matrix ι ι ℂ) (k : ℕ) :=
  comb t G (phase t k)

private noncomputable def block {ι : Type} [Fintype ι] (t : ℕ)
    (G : ℕ → Matrix ι ι ℂ) (i j : ℕ) :=
  ((s t i : ℂ) * (s t j : ℂ)) • (G i * G j)

private theorem adj_comb {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {G : ℕ → Matrix ι ι ℂ} (hg : majorana t G) (u : ℕ → ℂ) :
    (comb t G u)ᴴ = comb t G (fun j => star (u j)) := by
  rw [comb, conjTranspose_sum, comb]
  refine sum_congr rfl fun j hj => ?_
  rw [conjTranspose_smul, (hg.1 j (Nat.le_of_lt_succ (mem_range.mp hj))).1,
    star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]

private theorem comb_mul {ι : Type} [Fintype ι] (t : ℕ) (G : ℕ → Matrix ι ι ℂ)
    (u v : ℕ → ℂ) :
    comb t G u * comb t G v =
      ∑ i ∈ range (2 * t + 1), ∑ j ∈ range (2 * t + 1),
        (u i * v j) • block t G i j := by
  rw [comb, comb, Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, block, smul_smul, mul_mul_mul_comm]

private theorem comb_anti {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {G : ℕ → Matrix ι ι ℂ} (hg : majorana t G) (u v : ℕ → ℂ) :
    comb t G u * comb t G v + comb t G v * comb t G u =
      (2 * ∑ i ∈ range (2 * t + 1), u i * v i * (s t i : ℂ) ^ 2) • (1 : Matrix ι ι ℂ) := by
  have e := comb_mul t G v u
  rw [sum_comm] at e
  rw [comb_mul, e, ← sum_add_distrib, Finset.mul_sum, Finset.sum_smul]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [← sum_add_distrib, sum_eq_single_of_mem i hi]
  · rw [mul_comm (v i), ← add_smul, block, (hg.1 i hi').2, smul_smul, ← two_mul, sq,
      mul_assoc 2]
  intro j hj hji
  rw [mul_comm (v j), ← smul_add, block, block, mul_comm (s t j : ℂ), ← smul_add,
    hg.2 i j hi' (Nat.le_of_lt_succ (mem_range.mp hj)) hji.symm, neg_add_cancel,
    smul_zero, smul_zero]

private theorem modes_anti {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {G : ℕ → Matrix ι ι ℂ} (hg : majorana t G) (k l : ℕ)
    (hk : k ∈ range t) (hl : l ∈ range t) :
    mode t G (k + 1) * mode t G (l + 1) + mode t G (l + 1) * mode t G (k + 1) = 0 := by
  rw [mode, mode, comb_anti hg]
  simp only [phase, ← pow_add]
  rw [vanish (by omega : 2 ≤ k + 1 + (l + 1)) (by
    have := mem_range.mp hk
    have := mem_range.mp hl
    omega), mul_zero, zero_smul]

private theorem adj_anti {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {G : ℕ → Matrix ι ι ℂ} (hg : majorana t G) (k : ℕ) :
    (mode t G k)ᴴ * mode t G k + mode t G k * (mode t G k)ᴴ =
      (N t : ℂ) • (1 : Matrix ι ι ℂ) := by
  rw [mode, adj_comb hg, comb_anti hg]
  have h (i : ℕ) : star (phase t k i) * phase t k i = 1 := by
    rw [phase, ← pow_mul, root_unit]
  simp_rw [h, one_mul, sum_sq, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)]

-- Sine multiplication in frequency becomes a nearest-neighbor difference.
private theorem kernel {t i j : ℕ} (hi : i ≤ 2 * t) (hj : j ≤ 2 * t) :
    ∑ k ∈ range (N t), (coeff t k : ℂ) * (star (phase t k i) * phase t k j) =
      Complex.I / 2 * ((if i + 1 = j then (N t : ℂ) else 0) -
        (if j + 1 = i then (N t : ℂ) else 0)) := by
  have shift (a k : ℕ) : phase t k (a + 1) = phase t k a * root t ^ k := by
    rw [phase, phase, pow_succ _ (a + 1), mul_pow]
  have e (k : ℕ) : (coeff t k : ℂ) * (star (phase t k i) * phase t k j) =
      Complex.I / 2 * (star (phase t k (i + 1)) * phase t k j -
        star (phase t k i) * phase t k (j + 1)) := by
    rw [sine, shift, shift, star_mul]
    ring
  simp_rw [e]
  rw [← Finset.mul_sum, sum_sub_distrib]
  unfold phase
  rw [orthogonal (by unfold N; omega : i + 1 < N t) (by unfold N; omega),
    orthogonal (by unfold N; omega : i < N t) (by unfold N; omega)]
  simp only [eq_comm (a := i) (b := j + 1)]

private noncomputable def ham {ι : Type} (t : ℕ) (P : ℕ → Matrix ι ι ℂ) :=
  ∑ i ∈ range (2 * t), (edge t i : ℂ) • P i

private noncomputable def energy {ι : Type} [Fintype ι]
    (t : ℕ) (G : ℕ → Matrix ι ι ℂ) (k : ℕ) :=
  (coeff t k : ℂ) • ((mode t G k)ᴴ * mode t G k)

private theorem convolution {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {G : ℕ → Matrix ι ι ℂ} (hg : majorana t G) :
    ∑ k ∈ range (N t), energy t G k =
      ∑ i ∈ range (2 * t + 1), ∑ j ∈ range (2 * t + 1),
        ((if i + 1 = j then (Complex.I / 2 * N t) • block t G i j else 0) -
        (if j + 1 = i then (Complex.I / 2 * N t) • block t G i j else 0)) := by
  simp only [energy, mode, adj_comb hg, comb_mul, Finset.smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← Finset.sum_smul, kernel (Nat.le_of_lt_succ (mem_range.mp hi))
    (Nat.le_of_lt_succ (mem_range.mp hj)), mul_sub, sub_smul]
  simp only [mul_ite, mul_zero, ite_smul, zero_smul]

private theorem localize {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {G P : ℕ → Matrix ι ι ℂ} (hg : majorana t G)
    (adj : ∀ i, i < 2 * t → G i * G (i + 1) = (-Complex.I) • P i) :
    ∑ k ∈ range (N t), energy t G k = (N t : ℂ) • ham t P := by
  let B := fun i j => (Complex.I / 2 * N t) • block t G i j
  have e (i : ℕ) (hi : i < 2 * t) :
      B i (i + 1) - B (i + 1) i = (N t : ℂ) • ((edge t i : ℂ) • P i) := by
    have h := hg.2 (i + 1) i hi hi.le (by omega)
    unfold B block edge
    rw [h, adj i hi, Complex.ofReal_mul, smul_neg, smul_neg, sub_neg_eq_add]
    simp only [smul_smul, ← add_smul]
    congr 1
    linear_combination -((N t : ℂ) * s t i * s t (i + 1)) * Complex.I_sq
  rw [convolution hg]
  simp only [sum_sub_distrib]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_sub_distrib, sum_range_succ, ham, Finset.smul_sum]
  have endpt : (2 * t + 1) ∉ range (2 * t + 1) := by simp
  simp only [sum_ite_eq, ite_eq_right endpt, sub_self, add_zero]
  refine sum_congr rfl fun i hi => ?_
  rw [ite_eq_left (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hi))),
    ite_eq_left (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hi)))]
  exact e i (mem_range.mp hi)

private noncomputable def dualEnergy {ι : Type} [Fintype ι]
    (t : ℕ) (G : ℕ → Matrix ι ι ℂ) (k : ℕ) :=
  (coeff t k : ℂ) • (mode t G k * (mode t G k)ᴴ)

private theorem reflected {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {G : ℕ → Matrix ι ι ℂ} (hg : majorana t G) {k : ℕ} (hk : k ≤ N t) :
    energy t G (N t - k) = -dualEnergy t G k := by
  have h (j : ℕ) : phase t (N t - k) j = star (phase t k j) := by
    have hn : phase t k j ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (Complex.exp_ne_zero _))
    apply mul_right_cancel₀ hn
    rw [phase, phase, ← pow_add, Nat.sub_add_cancel hk,
      ← pow_mul, mul_comm (j + 1), pow_mul, root_full, one_pow, ← pow_mul, root_unit]
  have em : mode t G (N t - k) = (mode t G k)ᴴ := by
    rw [mode, mode, adj_comb hg, funext h]
  have ec : coeff t (N t - k) = -coeff t k := by
    rw [coeff, coeff, Nat.cast_sub hk, mul_sub, sub_mul, mul_assoc, period, Real.sin_two_pi_sub]
  rw [energy, dualEnergy, em, ec, conjTranspose_conjTranspose, Complex.ofReal_neg, neg_smul]

private noncomputable def plus {ι : Type} [Fintype ι] (t : ℕ)
    (G : ℕ → Matrix ι ι ℂ) := ∑ k ∈ range t, energy t G (k + 1)

private noncomputable def minus {ι : Type} [Fintype ι] (t : ℕ)
    (G : ℕ → Matrix ι ι ℂ) := ∑ k ∈ range t, dualEnergy t G (k + 1)

private theorem pair_sum {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {G : ℕ → Matrix ι ι ℂ} (hg : majorana t G) :
    plus t G + minus t G = (N t : ℂ) • ((cot t : ℂ) • (1 : Matrix ι ι ℂ)) := by
  rw [plus, minus, ← sum_add_distrib, ← sum_coeff, Complex.ofReal_sum,
    Finset.sum_smul, Finset.smul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [energy, dualEnergy, ← smul_add, adj_anti hg, smul_comm]

private theorem pair_diff {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {G P : ℕ → Matrix ι ι ℂ} (hg : majorana t G)
    (adj : ∀ i, i < 2 * t → G i * G (i + 1) = (-Complex.I) • P i) :
    plus t G - minus t G = (N t : ℂ) • ham t P := by
  have h₀ : energy t G 0 = 0 := by simp [energy, coeff]
  have h₁ : energy t G (t + 1) = 0 := by
    rw [energy, coeff, Nat.cast_succ, mul_assoc, half_period, mul_div_cancel₀ _ (by norm_num),
      Real.sin_pi, Complex.ofReal_zero, zero_smul]
  rw [← localize hg adj, show N t = t + 1 + (t + 1) by unfold N; omega,
    sum_range_add, sum_range_succ', sum_range_succ' _ t, h₀, add_zero, Nat.add_zero, h₁,
    add_zero, plus, minus, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  rw [← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  have h := mem_range.mp hk
  rw [show t + 1 + (k + 1) = N t - (t - 1 - k + 1) by unfold N; omega,
    reflected hg (by unfold N; omega)]

private theorem scale {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    {c : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ A) : 0 ≤ (c : ℂ) • A := by
  rw [← RCLike.ofReal_eq_complex_ofReal, ← RCLike.real_smul_eq_coe_smul]
  exact ((nonneg_iff_posSemidef.mp ha).smul hc).nonneg

private theorem cancel {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    {t : ℕ} (ha : 0 ≤ (N t : ℂ) • A) : 0 ≤ A := by
  have hn : (N t : ℂ) ≠ 0 := by unfold N; positivity
  simpa only [Complex.ofReal_inv, Complex.ofReal_natCast, inv_smul_smul₀ hn] using
    scale (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (N t))) ha

private theorem upper {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {G P : ℕ → Matrix ι ι ℂ} (hg : majorana t G)
    (adj : ∀ i, i < 2 * t → G i * G (i + 1) = (-Complex.I) • P i) :
    0 ≤ (cot t : ℂ) • (1 : Matrix ι ι ℂ) - ham t P ∧
    0 ≤ (cot t : ℂ) • (1 : Matrix ι ι ℂ) + ham t P := by
  have hp : 0 ≤ plus t G := sum_nonneg fun k hk =>
    scale (pos hk).le (posSemidef_conjTranspose_mul_self _).nonneg
  have hm : 0 ≤ minus t G := sum_nonneg fun k hk =>
    scale (pos hk).le (posSemidef_self_mul_conjTranspose _).nonneg
  constructor
  · apply cancel (t := t)
    rw [smul_sub, ← pair_sum hg, ← pair_diff hg adj,
      show plus t G + minus t G - (plus t G - minus t G) = minus t G + minus t G by abel]
    exact add_nonneg hm hm
  apply cancel (t := t)
  rw [smul_add, ← pair_sum hg, ← pair_diff hg adj,
    show plus t G + minus t G + (plus t G - minus t G) = plus t G + plus t G by abel]
  exact add_nonneg hp hp

private theorem bound {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    {b : ℝ} (ha : A.IsHermitian)
    (hp : 0 ≤ (b : ℂ) • (1 : Matrix ι ι ℂ) - A)
    (hm : 0 ≤ (b : ℂ) • (1 : Matrix ι ι ℂ) + A)
    (v : ι → ℂ) : (star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)).re ≤ b ^ 2 * (star v ⬝ᵥ v).re := by
  let D := (b : ℂ) • (1 : Matrix ι ι ℂ)
  have ec : Commute D A := by simp [Commute, SemiconjBy, D]
  have hc : Commute (D - A) (D + A) :=
    ((Commute.refl D).sub_left ec.symm).add_right (ec.sub_left (Commute.refl A))
  have p := hc.mul_nonneg hp hm
  rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, ec.eq, add_comm (D * D),
    add_sub_add_left_eq_sub] at p
  unfold D at p
  rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, ← sq, ← Complex.ofReal_pow] at p
  have hv := (nonneg_iff_posSemidef.mp p).re_dotProduct_nonneg v
  rw [RCLike.re_to_complex, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, sub_nonneg] at hv
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ha.eq]
  exact hv

-- A common null vector exists in the original representation. At an
-- insertion, either the old vector works or its nonzero image does.
private theorem common_kernel {ι : Type} [Fintype ι] [Nonempty ι]
    (M : ℕ → Matrix ι ι ℂ) (F : Finset ℕ)
    (h : ∀ i j, i ∈ F → j ∈ F → M i * M j + M j * M i = 0) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ ∀ i ∈ F, M i *ᵥ v = 0 := by
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | @insert i F _ ih =>
    obtain ⟨v, hv, he⟩ := ih (fun j k hj hk =>
      h j k (mem_insert_of_mem hj) (mem_insert_of_mem hk))
    by_cases ho : M i *ᵥ v = 0
    · exact ⟨v, hv, fun j hj => (mem_insert.mp hj).elim (fun e => e.symm ▸ ho) (he j)⟩
    refine ⟨M i *ᵥ v, ho, fun j hj => ?_⟩
    rw [mulVec_mulVec]
    have e := h j i hj (mem_insert_self _ _)
    rcases mem_insert.mp hj with hji | hj'
    · subst j
      have hsq : M i * M i = 0 := by
        rw [← two_smul ℂ] at e
        exact (smul_eq_zero.mp e).resolve_left (by norm_num)
      rw [hsq, zero_mulVec]
    rw [eq_neg_of_add_eq_zero_left e, neg_mulVec, ← mulVec_mulVec, he j hj', mulVec_zero,
      neg_zero]

private theorem attained {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {t : ℕ}
    {G P : ℕ → Matrix ι ι ℂ} (hg : majorana t G)
    (adj : ∀ i, i < 2 * t → G i * G (i + 1) = (-Complex.I) • P i) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ (star (ham t P *ᵥ v) ⬝ᵥ (ham t P *ᵥ v)).re =
      cot t ^ 2 * (star v ⬝ᵥ v).re := by
  obtain ⟨v, hv, he⟩ := common_kernel (fun k => mode t G (k + 1)) (range t) (modes_anti hg)
  have hz : plus t G *ᵥ v = 0 := by
    rw [plus, Matrix.sum_mulVec]
    refine sum_eq_zero fun k hk => ?_
    rw [energy, smul_mulVec, ← mulVec_mulVec, he k hk, mulVec_zero, smul_zero]
  have h : (N t : ℂ) • ((cot t : ℂ) • v + ham t P *ᵥ v) = 0 := by
    have e := congrArg (fun A => A *ᵥ v) (pair_sum hg).symm
    have f := congrArg (fun A => A *ᵥ v) (pair_diff hg adj).symm
    rw [smul_mulVec, smul_mulVec, one_mulVec, add_mulVec, hz, zero_add] at e
    rw [smul_mulVec, sub_mulVec, hz, zero_sub] at f
    rw [smul_add, e, f, add_neg_cancel]
  have hn : (N t : ℂ) ≠ 0 := by unfold N; positivity
  have ha := eq_neg_of_add_eq_zero_right ((smul_eq_zero.mp h).resolve_left hn)
  refine ⟨v, hv, ?_⟩
  rw [ha, star_neg, neg_dotProduct, dotProduct_neg, neg_neg, star_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal,
    ← mul_assoc, ← sq, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

end S181Aux

open S181Aux

theorem S181 : QPCP.Statement.S181 := by
  intro ι _ _ _ t P _ hh hs ha hc θ w H c
  let Q : ℕ → Matrix ι ι ℂ := fun j => if h : j < 2 * t then P ⟨j, h⟩ else 0
  have e (j : ℕ) (hj : j < 2 * t) : Q j = P ⟨j, hj⟩ := dite_eq_left hj
  have hp : path t Q := by
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun i j hij hj => ?_⟩
    · rw [e j hj]
      exact ⟨(hh _).eq, hs _⟩
    · rw [e _ hj, e j (by omega)]
      exact ha _ _ rfl
    rw [e j hj, e i (by omega)]
    exact hc _ _ hij
  have ew (j : Fin (2 * t)) : w j = edge t j.val := by
    unfold w edge s
    rw [Nat.cast_succ, add_assoc, one_add_one_eq_two]
    rfl
  have eH : H = ham t Q := by
    rw [ham, ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun j _ => by rw [e _ j.isLt, ← ew]
  have hsH : (ham t Q).IsHermitian := by
    rw [← eH]
    unfold IsHermitian H
    rw [conjTranspose_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hh _).eq]
  obtain ⟨G, hg, adj⟩ := realize hp
  obtain ⟨hp', hm'⟩ := upper hg adj
  rw [eH]
  refine ⟨bound hsH hp' hm', attained hg adj, ?_⟩
  change ∑ j, w j = ((t : ℝ) + 1) * Real.cos (angle t)
  rw [← sum_edges, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun j _ => ew j

end QPCP.Proof
