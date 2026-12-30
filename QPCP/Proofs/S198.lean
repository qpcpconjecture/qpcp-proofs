import QPCP.Statements

namespace QPCP.Proof

open Matrix Finset
open scoped ComplexOrder MatrixOrder Kronecker

-- Continuation 34, Lemma 10.1. Work in the Loewner order and
-- complete squares without taking inverse square roots.
namespace S198Aux

private theorem cancel {I : Type} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℂ} {c : ℝ} (hc : 0 < c) (h : 0 ≤ c • M) : 0 ≤ M := by
  have h' := (nonneg_iff_posSemidef.mp h).smul (inv_pos.mpr hc).le
  rw [inv_smul_smul₀ hc.ne'] at h'
  exact h'.nonneg

private theorem scale {I : Type} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℂ} {c : ℝ} (hc : 0 ≤ c) (h : 0 ≤ M) : 0 ≤ c • M :=
  ((nonneg_iff_posSemidef.mp h).smul hc).nonneg

private theorem sandwich {I : Type} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℂ} (h : 0 ≤ M) (W : Matrix I I ℂ) : 0 ≤ Wᴴ * M * W :=
  ((nonneg_iff_posSemidef.mp h).conjTranspose_mul_mul_same W).nonneg

private theorem young {I : Type} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (W : Matrix I I ℂ) (a b : ℝ) :
    0 ≤ (a * a) • (A + B) + (b * b) • (Wᴴ * (A + B) * W) -
      (a * b) • (Wᴴ * (A - B) + (A - B) * W) := by
  have h := add_nonneg (sandwich ha (a • 1 - b • W)) (sandwich hb (a • 1 + b • W))
  convert h using 1
  simp only [conjTranspose_sub, conjTranspose_add, conjTranspose_smul, star_trivial,
    conjTranspose_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  module

-- R W = T with T = A - B. The complementary pair bounds the
-- Schur term Q = T W from above by R.
private theorem schur_le_complement {I : Type} [Fintype I] [DecidableEq I]
    {A B W : Matrix I I ℂ} (ha : A ≤ 1) (hb : B ≤ 1)
    (hw : (1 + 1 - (A + B)) * W = A - B)
    (hw' : Wᴴ * (1 + 1 - (A + B)) = A - B) :
    0 ≤ (1 + 1 - (A + B)) - (A - B) * W := by
  have hq : Wᴴ * (A - B) = (A - B) * W := by
    rw [← hw, ← Matrix.mul_assoc, hw', hw]
  have h := young (sub_nonneg.mpr hb) (sub_nonneg.mpr ha) W 1 1
  rw [show (1 - B) + (1 - A) = 1 + 1 - (A + B) by abel,
    show (1 - B) - (1 - A) = A - B by abel,
    hw', hq] at h
  simp only [one_mul, one_smul] at h
  convert h using 1
  abel

-- The second estimate has no division by 1 - c. Apply the same
-- quadratic inequality to A and B with weights 1 + c and 1 - c.
private theorem schur_le_sum {I : Type} [Fintype I] [DecidableEq I]
    {A B W : Matrix I I ℂ} {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hs : A + B ≤ (1 + c) • 1)
    (hw' : Wᴴ * (1 + 1 - (A + B)) = A - B)
    (hq : Wᴴ * (A - B) = (A - B) * W) :
    0 ≤ (1 + c) • (A + B) - (1 - c) • ((A - B) * W) := by
  have h := young ha hb W (1 + c) (1 - c)
  rw [hq] at h
  have gap : 0 ≤ (1 + c) • (1 + 1 - (A + B)) - (1 - c) • (A + B) := by
    convert scale (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr hs) using 1
    module
  have h' := sandwich gap W
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, hw'] at h'
  apply cancel (show 0 < 1 + c by positivity)
  convert add_nonneg h (scale (sub_nonneg.mpr hc') h') using 1
  module

private theorem prepare {I : Type} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (ha : 0 ≤ A) (ha' : A ≤ 1) (hb : 0 ≤ B) (hb' : B ≤ 1)
    (hs : A + B ≤ (1 + c) • 1) :
    let R := 1 + 1 - (A + B)
    let T := A - B
    let V := (1 - c) • (1 : Matrix I I ℂ) - (A + B)
    ∃ W, R * W = T ∧ Wᴴ * R = T ∧
      0 ≤ R - T * W ∧ 0 ≤ R - T * W - (V + V) := by
  intro R T V
  have pd : R.PosDef := by
    have h := (PosDef.one.smul (sub_pos.mpr hc')).add_posSemidef (Matrix.le_iff.mp hs)
    convert h using 1
    unfold R
    module
  let W := R⁻¹ * T
  have hw : R * W = T := by
    rw [show W = R⁻¹ * T from rfl, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv R
      ((Matrix.isUnit_iff_isUnit_det _).mp pd.isUnit), Matrix.one_mul]
  have hw' : Wᴴ * R = T := by
    have h := congrArg Matrix.conjTranspose hw
    have ht : Tᴴ = T := ((nonneg_iff_posSemidef.mp ha).isHermitian.sub
      (nonneg_iff_posSemidef.mp hb).isHermitian).eq
    rwa [conjTranspose_mul, pd.isHermitian.eq, ht] at h
  have hq : Wᴴ * T = T * W := by rw [← hw, ← Matrix.mul_assoc, hw', hw]
  have he := schur_le_complement ha' hb' hw hw'
  refine ⟨W, hw, hw', he, ?_⟩
  have hbnd := schur_le_sum hc hc'.le ha hb hs hw' hq
  convert add_nonneg hbnd (scale hc he) using 1
  unfold R T V
  module

private theorem kl {I J : Type} (A B : Matrix I I ℂ) (C : Matrix J J ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext
  simp [sub_mul]

private theorem kr {I J : Type} (A : Matrix I I ℂ) (B C : Matrix J J ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext
  simp [mul_sub]

private theorem kpos {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Matrix I I ℂ} {B : Matrix J J ℂ} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    0 ≤ A ⊗ₖ B :=
  ((nonneg_iff_posSemidef.mp ha).kronecker (nonneg_iff_posSemidef.mp hb)).nonneg

-- Congruence by W ⊗ I - I ⊗ Z controls the mixed term.
private theorem cross {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {R T W : Matrix I I ℂ} {S U Z : Matrix J J ℂ}
    (hr : 0 ≤ R) (hs : 0 ≤ S) (hw : R * W = T) (hw' : Wᴴ * R = T)
    (hz : S * Z = U) (hz' : Zᴴ * S = U) :
    0 ≤ (T * W) ⊗ₖ S + R ⊗ₖ (U * Z) - (T ⊗ₖ U + T ⊗ₖ U) := by
  have h := sandwich (kpos hr hs) (W ⊗ₖ 1 - 1 ⊗ₖ Z)
  simp only [conjTranspose_sub, conjTranspose_kronecker, conjTranspose_one,
    Matrix.sub_mul, Matrix.mul_sub, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    hw, hw', hz, hz'] at h
  convert h using 1
  abel

-- Keep the slack E = R - T W only where it is needed. This avoids
-- multiplying order inequalities by a possibly indefinite V.
private theorem pay_left {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {R U : Matrix I I ℂ} {E V : Matrix J J ℂ}
    (hu : 0 ≤ U) (hr : U ≤ R) (he : 0 ≤ E) (hv : 0 ≤ E - (V + V)) :
    0 ≤ R ⊗ₖ E - (U ⊗ₖ V + U ⊗ₖ V) := by
  have h := add_nonneg (kpos (sub_nonneg.mpr hr) he) (kpos hu hv)
  rw [kl, kr, kronecker_add] at h
  convert h using 1
  abel

private theorem pay_right {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {R U : Matrix I I ℂ} {E V : Matrix J J ℂ}
    (hu : 0 ≤ U) (hr : U ≤ R) (he : 0 ≤ E) (hv : 0 ≤ E - (V + V)) :
    0 ≤ E ⊗ₖ R - (V ⊗ₖ U + V ⊗ₖ U) := by
  have h := add_nonneg (kpos he (sub_nonneg.mpr hr)) (kpos hv hu)
  rw [kr, kl, add_kronecker] at h
  convert h using 1
  abel

private theorem gap_le {I : Type} [Fintype I] [DecidableEq I] {c : ℝ}
    (hc : c ≤ 1) (M : Matrix I I ℂ) : (1 + c) • 1 - M ≤ 1 + 1 - M := by
  rw [← sub_nonneg]
  convert scale (sub_nonneg.mpr hc) (show 0 ≤ (1 : Matrix I I ℂ) from PosSemidef.one.nonneg)
    using 1
  module

private theorem gap_identity {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : Matrix I I ℂ) (N : Matrix J J ℂ) (c d : ℝ) :
    (1 + 1 - M) ⊗ₖ (1 + 1 - N) -
      (((1 + c) • 1 - M) ⊗ₖ ((1 - d) • 1 - N) +
       ((1 - c) • 1 - M) ⊗ₖ ((1 + d) • 1 - N)) =
      (2 * (1 + c * d)) • 1 - M ⊗ₖ N := by
  simp only [kl, kr, add_kronecker, kronecker_add, smul_kronecker, kronecker_smul,
    one_kronecker_one]
  module

private theorem combine {I : Type} [Fintype I] [DecidableEq I]
    {M N P Q U V : Matrix I I ℂ}
    (h1 : 0 ≤ M - P - (U + U)) (h2 : 0 ≤ M - Q - (V + V))
    (h3 : 0 ≤ Q + P - (N + N)) : 0 ≤ M - (U + V) - N := by
  apply cancel (show (0 : ℝ) < 2 by norm_num)
  rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
  convert add_nonneg (add_nonneg h1 h2) h3 using 1
  abel

private theorem interior {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B : Matrix I I ℂ} {C D : Matrix J J ℂ} {c d : ℝ}
    (ha : 0 ≤ A) (ha' : A ≤ 1) (hb : 0 ≤ B) (hb' : B ≤ 1)
    (hc : 0 ≤ C) (hc' : C ≤ 1) (hd : 0 ≤ D) (hd' : D ≤ 1)
    (h1 : 0 ≤ c) (h1' : c < 1) (h2 : 0 ≤ d) (h2' : d < 1)
    (hl : A + B ≤ (1 + c) • 1) (hr : C + D ≤ (1 + d) • 1) :
    A ⊗ₖ C + B ⊗ₖ D ≤ (1 + c * d) • 1 := by
  obtain ⟨W, hw, hw', he, hv⟩ := prepare h1 h1' ha ha' hb hb' hl
  obtain ⟨Z, hz, hz', hf, hu⟩ := prepare h2 h2' hc hc' hd hd' hr
  have l := pay_left (sub_nonneg.mpr hl) (gap_le h1'.le _) hf hu
  have r := pay_right (sub_nonneg.mpr hr) (gap_le h2'.le _) he hv
  rw [kr] at l
  rw [kl] at r
  have sq := cross (sub_nonneg.mpr (add_le_add ha' hb')) (sub_nonneg.mpr (add_le_add hc' hd'))
    hw hw' hz hz'
  have h := combine l r sq
  rw [gap_identity] at h
  rw [← sub_nonneg]
  apply cancel (show (0 : ℝ) < 2 by norm_num)
  convert h using 1
  simp only [kl, kr, add_kronecker, kronecker_add]
  module

-- Track both the individual bound p and the excess c. At every
-- prefix either p is one or c vanishes.
private def good {I : Type} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) (p c : ℝ) : Prop :=
  0 ≤ A ∧ 0 ≤ B ∧ A ≤ p • 1 ∧ B ≤ p • 1 ∧ A + B ≤ (p + c) • 1 ∧
    0 ≤ p ∧ 0 ≤ c ∧ (p = 1 ∨ c = 0)

private theorem mono {I : Type} [Fintype I] [DecidableEq I] {p q : ℝ} (h : p ≤ q) :
    p • (1 : Matrix I I ℂ) ≤ q • 1 := by
  rw [← sub_nonneg, ← sub_smul]
  exact scale (sub_nonneg.mpr h) PosSemidef.one.nonneg

private theorem kleft {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B : Matrix I I ℂ} {C : Matrix J J ℂ} (h : A ≤ B) (hc : 0 ≤ C) :
    A ⊗ₖ C ≤ B ⊗ₖ C := by
  rw [← sub_nonneg, ← kl]
  exact kpos (sub_nonneg.mpr h) hc

private theorem kright {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Matrix I I ℂ} {C D : Matrix J J ℂ} (ha : 0 ≤ A) (h : C ≤ D) :
    A ⊗ₖ C ≤ A ⊗ₖ D := by
  rw [← sub_nonneg, ← kr]
  exact kpos ha (sub_nonneg.mpr h)

private theorem kbound {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Matrix I I ℂ} {C : Matrix J J ℂ} {p q : ℝ}
    (ha : A ≤ p • 1) (hc : C ≤ q • 1) (hp : 0 ≤ p) (hc0 : 0 ≤ C) :
    A ⊗ₖ C ≤ (p * q) • 1 := by
  refine (kleft ha hc0).trans ((kright (scale hp PosSemidef.one.nonneg) hc).trans_eq ?_)
  rw [smul_kronecker, kronecker_smul, one_kronecker_one, smul_smul]

private theorem pair {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B : Matrix I I ℂ} {C D : Matrix J J ℂ} {p q c d : ℝ}
    (l : good A B p c) (r : good C D q d) :
    good (A ⊗ₖ C) (B ⊗ₖ D) (p * q) (c * d) := by
  obtain ⟨ha, hb, ha', hb', hl, hp, hc, hpc⟩ := l
  obtain ⟨hu, hv, hu', hv', hr, hq, hd, hqd⟩ := r
  refine ⟨kpos ha hu, kpos hb hv, kbound ha' hu' hp hu, kbound hb' hv' hp hv,
    ?_, mul_nonneg hp hq, mul_nonneg hc hd, ?_⟩
  · have left : A ⊗ₖ C + B ⊗ₖ D ≤ (p * (q + d)) • 1 := by
      refine (add_le_add (kleft ha' hu) (kleft hb' hv)).trans ?_
      rw [← kronecker_add]
      exact kbound le_rfl hr hp (add_nonneg hu hv)
    have right : A ⊗ₖ C + B ⊗ₖ D ≤ ((p + c) * q) • 1 := by
      refine (add_le_add (kright ha hu') (kright hb hv')).trans ?_
      rw [← add_kronecker]
      exact kbound hl le_rfl (add_nonneg hp hc) (scale hq PosSemidef.one.nonneg)
    -- The elementary bounds handle every endpoint and all loose bounds above two.
    by_cases e : p * d ≤ c * d
    · exact left.trans (mono (by rw [mul_add]; exact add_le_add le_rfl e))
    by_cases f : c * q ≤ c * d
    · exact right.trans (mono (by rw [add_mul]; exact add_le_add le_rfl f))
    have cp : c < p := lt_of_mul_lt_mul_right (lt_of_not_ge e) hd
    have dq : d < q := lt_of_mul_lt_mul_left (lt_of_not_ge f) hc
    have ep := hpc.resolve_right (by intro h; simp [h] at f)
    have eq := hqd.resolve_right (by intro h; simp [h] at e)
    subst p q
    simp only [one_smul, one_mul] at ha' hb' hu' hv' ⊢
    exact interior ha ha' hb hb' hu hu' hv hv' hc cp hd dq hl hr
  · rcases hpc with h | h
    · rcases hqd with k | k
      · exact Or.inl (by rw [h, k, one_mul])
      · exact Or.inr (by rw [k, mul_zero])
    · exact Or.inr (by rw [h, zero_mul])

private theorem initial {I : Type} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} {r : ℝ} (ha : 0 ≤ A) (ha' : A ≤ 1) (hb : 0 ≤ B) (hb' : B ≤ 1)
    (hr : 0 ≤ r) (hs : A + B ≤ r • 1) : good A B (min 1 r) (max (r - 1) 0) := by
  rcases le_total 1 r with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
    refine ⟨ha, hb, by simpa, by simpa, ?_, zero_le_one,
      sub_nonneg.mpr h, Or.inl rfl⟩
    rwa [add_sub_cancel]
  · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]
    exact ⟨ha, hb, (le_add_of_nonneg_right hb).trans hs, (le_add_of_nonneg_left ha).trans hs,
      by simpa, hr, le_rfl, Or.inr rfl⟩

private theorem relabel {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : J ≃ I) {A B : Matrix I I ℂ} {p c : ℝ} (h : good A B p c) :
    good (A.submatrix e e) (B.submatrix e e) p c := by
  have lift {M : Matrix I I ℂ} {a : ℝ} (hm : M ≤ a • 1) :
      M.submatrix e e ≤ a • 1 := by
    rw [Matrix.le_iff]
    have hx : (a • (1 : Matrix I I ℂ).submatrix e e - M.submatrix e e).PosSemidef :=
      (Matrix.le_iff.mp hm).submatrix e
    rwa [submatrix_one_equiv] at hx
  obtain ⟨ha, hb, hu, hv, hs, rest⟩ := h
  exact ⟨((nonneg_iff_posSemidef.mp ha).submatrix e).nonneg,
    ((nonneg_iff_posSemidef.mp hb).submatrix e).nonneg, lift hu, lift hv,
    lift (M := A + B) hs, rest⟩

private noncomputable def tensor {ι : Type} {b : ℕ} (A : Fin b → Matrix ι ι ℂ) :
    Matrix (Fin b → ι) (Fin b → ι) ℂ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

private theorem all_factors {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : ℕ) (X Y : Fin b → Matrix ι ι ℂ) (p c : Fin b → ℝ)
    (h : ∀ i, good (X i) (Y i) (p i) (c i)) :
    good (tensor X) (tensor Y) (∏ i, p i) (∏ i, c i) := by
  induction b with
  | zero =>
    have ht (A : Fin 0 → Matrix ι ι ℂ) : tensor A = 1 := by
      ext x y
      rw [Subsingleton.elim x y]
      simp [tensor]
    rw [ht, ht]
    simp only [Fin.prod_univ_zero]
    have hi : 0 ≤ (1 : Matrix (Fin 0 → ι) (Fin 0 → ι) ℂ) := PosSemidef.one.nonneg
    exact ⟨hi, hi, by simp, by simp, by simp [add_smul], zero_le_one, zero_le_one, Or.inl rfl⟩
  | succ b ih =>
    let e : (Fin (b + 1) → ι) ≃ ι × (Fin b → ι) := (Fin.consEquiv (fun _ => ι)).symm
    have ht (A : Fin (b + 1) → Matrix ι ι ℂ) :
        tensor A = (A 0 ⊗ₖ tensor (A ∘ Fin.succ)).submatrix e e := by
      ext x y
      rw [tensor, of_apply, Fin.prod_univ_succ]
      rfl
    rw [ht, ht, Fin.prod_univ_succ, Fin.prod_univ_succ c]
    exact relabel e (pair (h 0) (ih (X ∘ Fin.succ) (Y ∘ Fin.succ)
      (p ∘ Fin.succ) (c ∘ Fin.succ) (fun i => h i.succ)))

end S198Aux

open S198Aux

theorem S198 : QPCP.Statement.S198 := by
  intro ι _ _ b X Y r hx hx1 hy hy1 hr hs TX TY R
  have h (i) : good (X i) (Y i) (min 1 (r i)) (max (r i - 1) 0) := by
    refine initial (hx i).nonneg (Matrix.le_iff.mpr (hx1 i)) (hy i).nonneg
      (Matrix.le_iff.mpr (hy1 i)) (hr i) ?_
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact Matrix.le_iff.mpr (hs i)
  obtain ⟨_, _, _, _, hu, _⟩ := all_factors b X Y _ _ h
  change TX + TY ≤ R • 1 at hu
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hu
  exact Matrix.le_iff.mp hu

end QPCP.Proof
