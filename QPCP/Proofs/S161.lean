import QPCP.Statements

namespace QPCP.Proof

open Finset Real Matrix Polynomial.Chebyshev
open scoped ComplexOrder

-- Consolidated report, R 18. With w/m = sin² θ the profile is an average
-- of sin²(jθ). Retaining the endpoint term in the telescoping sum makes
-- the large-angle estimate work for every k ≥ 1, including k = 1.
namespace S161Aux

private theorem last_term (f : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ Icc 1 (k + 1), f j = (∑ j ∈ Icc 1 k, f j) + f (k + 1) := by
  have eq : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
    ext j
    simp only [mem_Icc, mem_insert]
    omega
  rw [eq, sum_insert (by simp), add_comm]

private theorem sine_mul (θ : ℝ) (j : ℕ) : |sin (j * θ)| ≤ j * |sin θ| := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul, sin_add, add_mul, one_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

private theorem squares (k : ℕ) :
    (k : ℝ) ^ 3 ≤ 3 * ∑ j ∈ Icc 1 k, (j : ℝ) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [last_term, Nat.cast_succ]
    linarith only [ih, Nat.cast_nonneg (α := ℝ) k]

private theorem small_sine {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π / 2) :
    3 / 8 * x ^ 2 ≤ sin x ^ 2 := by
  have coef : (3 : ℝ) / 8 ≤ (2 / π) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 2]
  refine (mul_le_mul_of_nonneg_right coef (sq_nonneg x)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (mul_le_sin hx hx') 2

private theorem small (k : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (h : k * θ ≤ π / 2) :
    (k : ℝ) ^ 3 / 8 * sin θ ^ 2 ≤ ∑ j ∈ Icc 1 k, sin (j * θ) ^ 2 := by
  calc
    _ ≤ (3 / 8 * ∑ j ∈ Icc 1 k, (j : ℝ) ^ 2) * θ ^ 2 := by
      apply mul_le_mul _ sin_sq_le_sq (sq_nonneg _) (by positivity)
      linear_combination squares k / 8
    _ = ∑ j ∈ Icc 1 k, 3 / 8 * ((j : ℝ) * θ) ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact sum_congr rfl fun j _ => by rw [mul_pow, mul_assoc]
    _ ≤ _ := by
      refine sum_le_sum fun j hj => small_sine (by positivity) ?_
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Icc.mp hj).2) hθ).trans h

-- The adjacent sine differences telescope without dividing by sin θ.
private theorem telescope (k : ℕ) (θ : ℝ) :
    4 * sin θ * (∑ j ∈ Icc 1 k, sin (j * θ) ^ 2) =
      (2 * k + 1) * sin θ - sin ((2 * k + 1) * θ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : sin ((2 * ((k : ℝ) + 1) + 1) * θ) - sin ((2 * k + 1) * θ) =
        2 * sin θ * (1 - 2 * sin (((k : ℝ) + 1) * θ) ^ 2) := by
      rw [sin_sub_sin, show ((2 * ((k : ℝ) + 1) + 1) * θ - (2 * k + 1) * θ) / 2 = θ by ring,
        show ((2 * ((k : ℝ) + 1) + 1) * θ + (2 * k + 1) * θ) / 2 =
          2 * (((k : ℝ) + 1) * θ) by ring, cos_two_mul_eq_one_sub]
    rw [last_term, Nat.cast_succ]
    linear_combination ih + step

private theorem large (k : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ π / 2)
    (h : π / 2 ≤ k * θ) : (k : ℝ) / 8 ≤ ∑ j ∈ Icc 1 k, sin (j * θ) ^ 2 := by
  have ks : 1 ≤ k * sin θ := by
    calc
      (1 : ℝ) = 2 / π * (π / 2) := by field_simp
      _ ≤ 2 / π * (k * θ) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = k * (2 / π * θ) := mul_left_comm _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_sin hθ hθ') (by positivity)
  have hs : 0 < sin θ := pos_of_mul_pos_right (zero_lt_one.trans_le ks) (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_left _ hs
  linarith only [telescope k θ, ks, hs, sin_le_one ((2 * k + 1) * θ)]

private theorem upper (k : ℕ) (θ : ℝ) :
    (∑ j ∈ Icc 1 k, sin (j * θ) ^ 2) ≤ k * min 1 ((k : ℝ) ^ 2 * sin θ ^ 2) := by
  have term (j : ℕ) (hj : j ∈ Icc 1 k) :
      sin (j * θ) ^ 2 ≤ min 1 ((k : ℝ) ^ 2 * sin θ ^ 2) := by
    rw [← sq_abs]
    apply le_min (pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _))
    have h := (sine_mul θ j).trans (mul_le_mul_of_nonneg_right
      (show (j : ℝ) ≤ k by exact_mod_cast (mem_Icc.mp hj).2) (abs_nonneg _))
    simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  simpa only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] using sum_le_sum term

private noncomputable def avg (k : ℕ) (m w : ℝ) : ℝ :=
  1 / (2 * (k : ℝ)) * ∑ j ∈ Icc 1 k, (1 - (T ℝ (j : ℤ)).eval (1 - 2 * w / m))

private theorem profile (k : ℕ) (m w : ℝ) (hk : 1 ≤ k) (mp : 0 < m)
    (hw : 0 ≤ w) (hw' : w ≤ m) :
    1 / 8 * min 1 ((k : ℝ) ^ 2 * w / m) ≤ avg k m w ∧
      avg k m w ≤ min 1 ((k : ℝ) ^ 2 * w / m) := by
  have kp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k from hk)
  let θ := arccos (1 - 2 * w / m) / 2
  have hθ : 0 ≤ θ := div_nonneg (arccos_nonneg _) zero_le_two
  have hθ' : θ ≤ π / 2 := div_le_div_of_nonneg_right (arccos_le_pi _) (by norm_num)
  have ha : cos (2 * θ) = 1 - 2 * w / m := by
    unfold θ
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    apply cos_arccos _ (sub_le_self _ (by positivity))
    have h : 2 * w / m ≤ 2 :=
      (div_le_iff₀ mp).mpr (mul_le_mul_of_nonneg_left hw' zero_le_two)
    linear_combination h
  have hsq : sin θ ^ 2 = w / m := by
    rw [cos_two_mul_eq_one_sub, mul_div_assoc] at ha
    linear_combination -ha / 2
  have term (j : ℕ) : 1 - (T ℝ (j : ℤ)).eval (1 - 2 * w / m) = 2 * sin (j * θ) ^ 2 := by
    rw [← ha, T_real_cos, Int.cast_natCast, mul_left_comm, cos_two_mul_eq_one_sub, sub_sub_cancel]
  have eq : k * avg k m w = ∑ j ∈ Icc 1 k, sin (j * θ) ^ 2 := by
    unfold avg
    simp only [term, ← Finset.mul_sum]
    rw [one_div, mul_left_comm (k : ℝ) (_⁻¹), ← mul_assoc (k : ℝ) 2, mul_comm (k : ℝ) 2,
      inv_mul_cancel_left₀ (by positivity)]
  rw [mul_div_assoc, ← hsq]
  constructor
  · apply le_of_mul_le_mul_left _ kp
    rw [eq]
    rcases le_total (k * θ) (π / 2) with h | h
    · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _)
        (by norm_num : (0 : ℝ) ≤ 1 / 8)) kp.le).trans ?_
      exact (by ring : (k : ℝ) * (1 / 8 * ((k : ℝ) ^ 2 * sin θ ^ 2)) =
        (k : ℝ) ^ 3 / 8 * sin θ ^ 2).trans_le (small k hθ h)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _)
      (by norm_num : (0 : ℝ) ≤ 1 / 8)) kp.le).trans ?_
    rw [mul_one, ← mul_div_assoc, mul_one]
    exact large k hθ hθ' h
  exact le_of_mul_le_mul_left (eq.trans_le (upper k θ)) kp

private noncomputable def clip (b x : ℝ) := 1 - (1 + x / b)⁻¹

-- The ceiling changes the quadratic scale by at most a factor four.
private theorem scale {N b x : ℝ} (hb : 0 < b) (hbN : b ≤ N) (hx : 0 ≤ x) :
    let h := ⌈Real.sqrt (N / b)⌉₊
    1 ≤ h ∧ x / b ≤ (h : ℝ) ^ 2 * x / N ∧ (h : ℝ) ^ 2 * x / N ≤ 4 * (x / b) := by
  intro h
  have hN := hb.trans_le hbN
  have lo : 1 ≤ N / b := (one_le_div hb).mpr hbN
  have hs : 1 ≤ Real.sqrt (N / b) :=
    (Real.le_sqrt zero_le_one (by positivity)).mpr (by simpa using lo)
  have he : Real.sqrt (N / b) ≤ h := Nat.le_ceil _
  have hu : (h : ℝ) ≤ 2 * Real.sqrt (N / b) :=
    (Nat.ceil_lt_add_one (Real.sqrt_nonneg (N / b))).le.trans (by
      rw [two_mul]
      exact add_le_add_right hs _)
  have l := pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2
  have u := pow_le_pow_left₀ (Nat.cast_nonneg h) hu 2
  rw [Real.sq_sqrt (div_nonneg hN.le hb.le)] at l
  rw [mul_pow, Real.sq_sqrt (div_nonneg hN.le hb.le)] at u
  have cancel : N / b * x / N = x / b := by
    rw [div_mul_eq_mul_div, div_right_comm, mul_div_cancel_left₀ _ hN.ne']
  refine ⟨by exact_mod_cast hs.trans he, ?_, ?_⟩
  · calc
      _ = N / b * x / N := cancel.symm
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right l hx) hN.le
  calc
    _ ≤ 2 ^ 2 * (N / b) * x / N :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right u hx) hN.le
    _ = _ := by rw [mul_assoc, mul_div_assoc, cancel, show (2 : ℝ) ^ 2 = 4 by norm_num]

-- Compare min(1,h² x/N) with (x/b)/(1 + x/b) before lifting the
-- result to matrices. The upper factor five comes from 4(x/b) + x/b.
private theorem scalar {N b x : ℝ} (hb : 0 < b) (hbN : b ≤ N) (hx : 0 ≤ x) (hx' : x ≤ N) :
    let h := ⌈Real.sqrt (N / b)⌉₊
    0 ≤ avg h N x ∧ avg h N x ≤ 1 ∧ 1 / 8 * clip b x ≤ avg h N x ∧
      avg h N x ≤ 5 * clip b x := by
  intro h
  obtain ⟨hh, hl, hu⟩ := scale hb hbN hx
  obtain ⟨lo, up⟩ := profile h N x hh (hb.trans_le hbN) hx hx'
  have hN := hb.trans_le hbN
  have pos := div_nonneg hx hb.le
  have h1 : 0 < 1 + x / b := by positivity
  have he : clip b x = x / b / (1 + x / b) := by
    rw [clip, eq_div_iff h1.ne', sub_mul, one_mul, inv_mul_cancel₀ h1.ne', add_sub_cancel_left]
  rw [he]
  refine ⟨le_trans (by positivity) lo, up.trans (min_le_left _ _), ?_, ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_left (le_min ?_ ?_) (by norm_num : (0 : ℝ) ≤ 1 / 8)) lo
    · exact (div_le_one h1).mpr (le_add_of_nonneg_left zero_le_one)
    exact (div_le_self pos (le_add_of_nonneg_right pos)).trans hl
  rw [← mul_div_assoc, le_div_iff₀ h1, mul_add, mul_one]
  have u := up.trans (min_le_left _ _)
  have l := (up.trans (min_le_right _ _)).trans hu
  exact (add_le_add l (mul_le_of_le_one_left pos u)).trans_eq (by ring)

-- Evaluate scalar functions in one fixed eigenbasis.
private noncomputable def diagMap {ι : Type} [Fintype ι] [DecidableEq ι]
    (V : unitary (Matrix ι ι ℂ)) : (ι → ℂ) →ₐ[ℂ] Matrix ι ι ℂ :=
  (Unitary.conjStarAlgAut ℂ _ V).toAlgEquiv.toAlgHom.comp (Matrix.diagonalAlgHom ℂ)

private theorem diag_pos {ι : Type} [Fintype ι] [DecidableEq ι]
    (V : unitary (Matrix ι ι ℂ)) (f : ι → ℂ) :
    (diagMap V f).PosSemidef ↔ ∀ i, 0 ≤ f i := by
  change ((V : Matrix ι ι ℂ) * diagonal f * star (V : Matrix ι ι ℂ)).PosSemidef ↔ _
  rw [(Unitary.isUnit_coe (U := V)).posSemidef_star_right_conjugate_iff, posSemidef_diagonal_iff]

private theorem ofReal_T (x : ℝ) (j : ℤ) :
    (T ℂ j).eval (x : ℂ) = (((T ℝ j).eval x : ℝ) : ℂ) := by
  change (T ℂ j).eval (Complex.ofRealHom x) = Complex.ofRealHom ((T ℝ j).eval x)
  rw [← map_T Complex.ofRealHom, Polynomial.eval_map_apply]

private theorem poly_map {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : (ι → ℂ) →ₐ[ℂ] Matrix ι ι ℂ) (x : ι → ℝ) (N : ℝ) (k : ℕ) :
    ((1 / (2 * (k : ℝ)) : ℝ) : ℂ) • ∑ j ∈ Icc 1 k,
      (1 - Polynomial.aeval (1 - ((2 / N : ℝ) : ℂ) • D (fun i => (x i : ℂ))) (T ℂ (j : ℤ))) =
      D (fun i => (avg k N (x i) : ℂ)) := by
  let z (i : ι) := ((1 - 2 * x i / N : ℝ) : ℂ)
  have eq : D z = 1 - ((2 / N : ℝ) : ℂ) • D (fun i => (x i : ℂ)) := by
    rw [← map_smul, ← map_one D, ← map_sub]
    congr 1
    funext i
    simp only [z, Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_div]
  have eval (j : ℕ) (i : ι) : Polynomial.aeval z (T ℂ (j : ℤ)) i =
      (((T ℝ (j : ℤ)).eval (1 - 2 * x i / N) : ℝ) : ℂ) := by
    rw [Polynomial.aeval_fn_apply]
    exact ofReal_T _ _
  have avg_eq : (fun i => (avg k N (x i) : ℂ)) = ((1 / (2 * (k : ℝ)) : ℝ) : ℂ) •
      ∑ j ∈ Icc 1 k, (1 - Polynomial.aeval z (T ℂ (j : ℤ))) := by
    funext i
    simp only [avg, Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, Pi.one_apply, eval,
      Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_one, smul_eq_mul]
  rw [avg_eq, map_smul, map_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [map_sub, map_one, ← Polynomial.aeval_algHom_apply, eq]

private theorem clip_map {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : (ι → ℂ) →ₐ[ℂ] Matrix ι ι ℂ) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) {b : ℝ}
    (hb : 0 < b) :
    1 - (1 + ((1 / b : ℝ) : ℂ) • D (fun i => (x i : ℂ)))⁻¹ =
      D (fun i => (clip b (x i) : ℂ)) := by
  let z (i : ι) := ((1 + x i / b : ℝ) : ℂ)
  have hz : ∀ i, z i ≠ 0 := by
    intro i
    unfold z
    exact_mod_cast (show 0 < 1 + x i / b from
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (hx i) hb.le)).ne'
  have eq : D z = 1 + ((1 / b : ℝ) : ℂ) • D (fun i => (x i : ℂ)) := by
    rw [← map_smul, ← map_one D, ← map_add]
    congr 1
    funext i
    simp only [z, Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, div_eq_inv_mul, mul_one]
  have inv : (D z)⁻¹ = D (fun i => (z i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [← map_mul, ← map_one D]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hz i)
  rw [← eq, inv, ← map_one D, ← map_sub]
  congr 1
  funext i
  simp only [Pi.sub_apply, Pi.one_apply, clip, z, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_inv]

-- A diagonal function that vanishes at zero factors through U, without
-- any invertibility requirement on U.
private theorem vanishes {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : (ι → ℂ) →ₐ[ℂ] Matrix ι ι ℂ) (x f : ι → ℝ) (hf : ∀ i, x i = 0 → f i = 0)
    {v : ι → ℂ} (hv : D (fun i => (x i : ℂ)) *ᵥ v = 0) :
    D (fun i => (f i : ℂ)) *ᵥ v = 0 := by
  have eq : (fun i => (f i : ℂ)) =
      (fun i => (f i : ℂ) / x i) * (fun i => (x i : ℂ)) := by
    funext i
    by_cases hi : x i = 0
    · simp [hi, hf i hi]
    exact (div_mul_cancel₀ _ (by exact_mod_cast hi : (x i : ℂ) ≠ 0)).symm
  rw [eq, map_mul, ← mulVec_mulVec, hv, mulVec_zero]

end S161Aux

open S161Aux

theorem S161 : QPCP.Statement.S161 := by
  intro ι _ _ U N b hu hn hb hbN h P F
  let V := hu.isHermitian.eigenvectorUnitary
  let D := diagMap V
  let x := hu.isHermitian.eigenvalues
  have eu : U = D (fun i => (x i : ℂ)) := hu.isHermitian.spectral_theorem
  have hx (i : ι) : 0 ≤ x i := hu.eigenvalues_nonneg i
  have hX (i : ι) : x i ≤ N := by
    rw [eu, ← map_one D, ← map_smul, ← map_sub] at hn
    have bnd := (diag_pos V _).mp hn i
    simpa only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, sub_nonneg,
      Complex.real_le_real] using bnd
  have hp : P = D (fun i => (avg h N (x i) : ℂ)) := by
    unfold P
    rw [eu]
    exact poly_map D x N h
  have hf : F (((1 / b : ℝ) : ℂ) • U) = D (fun i => (clip b (x i) : ℂ)) := by
    unfold F
    rw [eu]
    exact clip_map D x hx hb
  have bounds (i : ι) := scalar hb hbN (hx i) (hX i)
  rw [hp, hf]
  refine ⟨(diag_pos V _).mpr ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simpa only [Complex.ofReal_zero] using Complex.real_le_real.mpr (bounds i).1
  · rw [← map_one D, ← map_sub]
    apply (diag_pos V _).mpr
    intro i
    simpa only [Pi.sub_apply, Pi.one_apply, sub_nonneg, Complex.ofReal_one] using
      Complex.real_le_real.mpr (bounds i).2.1
  · intro v hv
    rw [eu] at hv
    have zero (i : ι) (hi : x i = 0) : avg h N (x i) = 0 := by
      simp [avg, hi, T_eval_one]
    exact vanishes D x (fun i => avg h N (x i)) zero hv
  · rw [← map_smul, ← map_sub]
    apply (diag_pos V _).mpr
    intro i
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_nonneg, ← Complex.ofReal_mul,
      Complex.real_le_real] using (bounds i).2.2.1
  rw [← map_smul, ← map_sub]
  apply (diag_pos V _).mpr
  intro i
  have h := Complex.real_le_real.mpr (bounds i).2.2.2
  simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_nonneg,
    Complex.ofReal_mul, Complex.ofReal_ofNat] using h

end QPCP.Proof
