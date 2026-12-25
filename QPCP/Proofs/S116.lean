import QPCP.Statements

namespace QPCP.Proof

open Matrix Finset
open scoped ComplexOrder

private noncomputable def ip {ι : Type} [Fintype ι] (x y : ι → ℂ) := (star x ⬝ᵥ y).re
private noncomputable def ns {ι : Type} [Fintype ι] (x : ι → ℂ) := ip x x

private theorem ip_sym {ι : Type} [Fintype ι] (x y : ι → ℂ) : ip x y = ip y x := by
  unfold ip
  rw [Matrix.star_dotProduct x y,Complex.star_def,Complex.conj_re]

private theorem nn {ι : Type} [Fintype ι] (x : ι → ℂ) : 0 ≤ ns x :=
  (Complex.le_def.mp (dotProduct_star_self_nonneg x)).1

private theorem ip_sub {ι : Type} [Fintype ι] (x y z : ι → ℂ) :
    ip (x-y) z = ip x z - ip y z := by simp [ip,star_sub,sub_dotProduct]
private theorem ip_mul {ι : Type} [Fintype ι] (a : ℝ) (x y : ι → ℂ) :
    ip ((a : ℂ) • x) y = a * ip x y := by
  unfold ip
  rw [star_smul,Complex.star_def,Complex.conj_ofReal,smul_dotProduct,smul_eq_mul,Complex.re_ofReal_mul]
private theorem ip_mul' {ι : Type} [Fintype ι] (a : ℝ) (x y : ι → ℂ) :
    ip x ((a : ℂ) • y) = a * ip x y := by rw [ip_sym,ip_mul,ip_sym]

private theorem ns_sub {ι : Type} [Fintype ι] (x y : ι → ℂ) :
    ns (x-y) = ns x + ns y - 2*ip x y := by
  unfold ns
  rw [ip_sub,ip_sym x (x-y),ip_sym y (x-y),ip_sub,ip_sub,ip_sym y x]
  ring
private theorem ns_mul {ι : Type} [Fintype ι] (a : ℝ) (x : ι → ℂ) :
    ns ((a : ℂ) • x) = a^2 * ns x := by unfold ns; rw [ip_mul,ip_mul']; ring

private theorem gram {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) (x : ι → ℂ) :
    energyOn (Mᴴ * M) x = ns (M *ᵥ x) := by
  unfold energyOn ns ip
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec]


private theorem psdBound {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (d : ℝ) : ((d : ℂ) • (1 : Matrix ι ι ℂ) - Mᴴ * M).PosSemidef ↔
    ∀ x, ns (M *ᵥ x) ≤ d * ns x := by
  have he (x : ι → ℂ) : star x ⬝ᵥ (((d : ℂ) • (1 : Matrix ι ι ℂ) - Mᴴ * M) *ᵥ x) =
      (d : ℂ) * (star x ⬝ᵥ x) - (star (M *ᵥ x) ⬝ᵥ M *ᵥ x) := by
    rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
      star_mulVec,← dotProduct_mulVec,mulVec_mulVec]
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h x
    have hn := (Complex.le_def.mp (h.2 x)).1
    rwa [he,Complex.sub_re,Complex.re_ofReal_mul,Complex.zero_re,sub_nonneg] at hn
  · intro h
    refine ⟨(isHermitian_one.smul (by simp [IsSelfAdjoint] : IsSelfAdjoint (d : ℂ))).sub
      (isHermitian_conjTranspose_mul_self M),fun x => ?_⟩
    rw [he,Complex.le_def,Complex.sub_re,Complex.re_ofReal_mul,Complex.zero_re,sub_nonneg]
    refine ⟨h x,?_⟩
    have hi (v : ι → ℂ) : (star v ⬝ᵥ v).im = 0 := (Complex.le_def.mp (dotProduct_star_self_nonneg v)).2.symm
    simp [Complex.sub_im,hi]
-- First split real scalar functions into their constant and centered parts.
private theorem dotNN {m : ℕ} (x : Fin m → ℝ) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem centered {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (l : ℝ)
    (hl : 0 ≤ l) (hR : ((l^2) • (1 : Matrix (Fin m) (Fin m) ℝ) - Rᵀ * R).PosSemidef)
    (y x : Fin m → ℝ) :
    2*(y ⬝ᵥ (R *ᵥ x)) ≤ l*(y ⬝ᵥ y + x ⬝ᵥ x) := by
  have h := hR.dotProduct_mulVec_nonneg x
  rw [show star x = x by simp,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,
    dotProduct_smul,smul_eq_mul,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,sub_nonneg] at h
  rcases hl.eq_or_lt with e|e
  · subst l
    have he := dotProduct_self_eq_zero.mp (le_antisymm (by simpa using h) (dotNN _))
    simp [he]
  have hp := dotNN (l • y - R *ᵥ x)
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,smul_dotProduct,smul_dotProduct,
    dotProduct_smul,dotProduct_smul,dotProduct_comm (R *ᵥ x) y] at hp
  simp only [smul_eq_mul] at hp
  apply le_of_mul_le_mul_left _ e
  linarith only [h,hp]

private noncomputable def avgMat (m : ℕ) : Matrix (Fin m) (Fin m) ℝ := fun _ _ => 1 / (m:ℝ)
private noncomputable def avgV {m : ℕ} (x : Fin m → ℝ) (_ : Fin m) := (∑ j, x j) / (m:ℝ)

private theorem variance {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) :
    (x-avgV x) ⬝ᵥ (x-avgV x) = x ⬝ᵥ x - (∑ i, x i)^2 / (m:ℝ) := by
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm (avgV x) x]
  have h1 : x ⬝ᵥ avgV x = (∑ i, x i)*((∑ i, x i)/(m:ℝ)) := (sum_mul _ _ _).symm
  have h2 : avgV x ⬝ᵥ avgV x = (m:ℝ)*(((∑ i, x i)/(m:ℝ))*((∑ i, x i)/(m:ℝ))) := by
    simp [dotProduct,avgV]
  rw [h1,h2]
  field_simp
  ring

private theorem mixReal {m : ℕ} (hm : 0 < m) (T : Matrix (Fin m) (Fin m) ℝ)
    (sym : T.IsSymm) (row : ∀ i, ∑ j, T i j = 1) (l : ℝ) (hl : 0 ≤ l)
    (hR : ((l^2) • (1 : Matrix (Fin m) (Fin m) ℝ) -
      (T-avgMat m)ᵀ * (T-avgMat m)).PosSemidef) (y x : Fin m → ℝ) :
    2*(y ⬝ᵥ (T *ᵥ x)) ≤
      l*(y ⬝ᵥ y + x ⬝ᵥ x) + (1-l)*((∑ i, y i)^2 + (∑ i, x i)^2)/(m:ℝ) := by
  let R := T-avgMat m
  have hsym : Rᵀ = R := by
    unfold R
    rw [transpose_sub,sym.eq]
    rfl
  have hz (v : Fin m → ℝ) : R *ᵥ avgV v = 0 := by
    funext i
    have er : ∑ j, R i j = 0 := by
      simp only [R,Matrix.sub_apply,sum_sub_distrib,row,avgMat,sum_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      field_simp
      ring
    change (∑ j, R i j * ((∑ k, v k)/(m:ℝ))) = 0
    rw [← sum_mul,er,zero_mul]
  have e : avgV y ⬝ᵥ (R *ᵥ x) = 0 := by
    rw [dotProduct_mulVec,← mulVec_transpose,hsym,hz,zero_dotProduct]
  have hj : y ⬝ᵥ (avgMat m *ᵥ x) = (∑ i, y i)*(∑ i, x i)/(m:ℝ) := by
    simp only [dotProduct,mulVec,avgMat,← mul_sum,← sum_mul]
    ring
  have h := centered R l hl hR (y-avgV y) (x-avgV x)
  rw [mulVec_sub,hz,sub_zero,sub_dotProduct,e,sub_zero,variance hm,variance hm] at h
  unfold R at h
  rw [sub_mulVec,dotProduct_sub,hj] at h
  have hs := div_nonneg (sq_nonneg ((∑ i, y i)-(∑ i, x i))) (Nat.cast_nonneg (α:=ℝ) m)
  simp only [div_eq_mul_inv] at h hs ⊢
  linarith only [h,hs]

-- Lift the scalar estimate one real coordinate at a time.
private noncomputable def transV {ι : Type} {m : ℕ} (T : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin m → ι → ℂ) (i : Fin m) : ι → ℂ := ∑ j, (T i j : ℂ) • x j

private noncomputable def pairV {ι : Type} [Fintype ι] {m : ℕ}
    (y x : Fin m → ι → ℂ) := ∑ i, ip (y i) (x i)

private noncomputable def sizeV {ι : Type} [Fintype ι] {m : ℕ}
    (x : Fin m → ι → ℂ) := ∑ i, ns (x i)

private noncomputable def wt {ι : Type} [Fintype ι] {m : ℕ} (l : ℝ)
    (x : Fin m → ι → ℂ) := l*sizeV x + (1-l)/(m:ℝ)*ns (∑ i, x i)

private noncomputable def rcoord {ι : Type} {m : ℕ} (x : Fin m → ι → ℂ)
    (a : ι) (i : Fin m) := (x i a).re

private noncomputable def icoord {ι : Type} {m : ℕ} (x : Fin m → ι → ℂ)
    (a : ι) (i : Fin m) := (x i a).im

private theorem coords {ι : Type} [Fintype ι] {m : ℕ} (y x : Fin m → ι → ℂ) :
    pairV y x = ∑ a, (rcoord y a ⬝ᵥ rcoord x a + icoord y a ⬝ᵥ icoord x a) := by
  unfold pairV ip
  simp only [dotProduct,Complex.re_sum,Pi.star_apply,Complex.star_def,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add,rcoord,icoord]
  rw [sum_comm]
  simp only [sum_add_distrib]

private theorem coordsWt {ι : Type} [Fintype ι] {m : ℕ} (l : ℝ) (x : Fin m → ι → ℂ) :
    wt l x = ∑ a, (l*(rcoord x a ⬝ᵥ rcoord x a + icoord x a ⬝ᵥ icoord x a) +
      (1-l)/(m:ℝ)*((∑ i, rcoord x a i)^2 + (∑ i, icoord x a i)^2)) := by
  have h : ns (∑ i, x i) = ∑ a, ((∑ i, rcoord x a i)^2 + (∑ i, icoord x a i)^2) := by
    simp only [ns,ip,dotProduct,Complex.re_sum,Pi.star_apply,Complex.star_def,Complex.mul_re,
      Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add,rcoord,icoord,Finset.sum_apply,
      Complex.im_sum,sq]
  change l*pairV x x + _ = _
  rw [coords,h]
  rw [mul_sum,mul_sum,← sum_add_distrib]

private theorem mix {ι : Type} [Fintype ι] {m : ℕ} (hm : 0 < m)
    (T : Matrix (Fin m) (Fin m) ℝ) (sym : T.IsSymm) (row : ∀ i, ∑ j, T i j = 1)
    (l : ℝ) (hl : 0 ≤ l)
    (hR : ((l^2) • (1 : Matrix (Fin m) (Fin m) ℝ) -
      (T-avgMat m)ᵀ * (T-avgMat m)).PosSemidef) (y x : Fin m → ι → ℂ) :
    2*pairV y (transV T x) ≤ wt l y + wt l x := by
  have hr (a : ι) : rcoord (transV T x) a = T *ᵥ rcoord x a := by
    funext i
    simp [rcoord,transV,Finset.sum_apply,Complex.re_sum,mulVec,dotProduct]
  have hi (a : ι) : icoord (transV T x) a = T *ᵥ icoord x a := by
    funext i
    simp [icoord,transV,Finset.sum_apply,Complex.im_sum,mulVec,dotProduct]
  rw [coords,mul_sum,coordsWt,coordsWt,← sum_add_distrib]
  apply sum_le_sum
  intro a _
  rw [hr,hi]
  have h1 := mixReal hm T sym row l hl hR (rcoord y a) (rcoord x a)
  have h2 := mixReal hm T sym row l hl hR (icoord y a) (icoord x a)
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith only [h1,h2]

-- Factor the positive effects. The norm on constant inputs and its dual
-- determine the two endpoint factors. The weighted norm controls each join.
open scoped MatrixOrder

private noncomputable def act {ι : Type} [Fintype ι] {m : ℕ}
    (F : Fin m → Matrix ι ι ℂ) (x : Fin m → ι → ℂ) (i : Fin m) := F i *ᵥ x i

private def good {ι : Type} [Fintype ι] {m : ℕ}
    (F : Fin m → Matrix ι ι ℂ) (b : ℝ) : Prop :=
  (∀ i, (F i)ᴴ = F i) ∧
  (∀ x, sizeV (act F x) ≤ sizeV x) ∧
  (∀ v, sizeV (act F (fun _ => v)) ≤ (m:ℝ)*(1-b)*ns v)

private theorem getGood {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (hm : 0 < m)
    (A : Fin m → Matrix ι ι ℂ) (b : ℝ)
    (hA : ∀ i, (A i).PosSemidef ∧ (1-A i).PosSemidef)
    (hb : (((1-b : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - (((m:ℝ)⁻¹ : ℝ) : ℂ) • ∑ i, A i).PosSemidef) :
    ∃ F, good F b ∧ ∀ i, F i * F i = A i := by
  let F := fun i => CFC.sqrt (A i)
  have hf (i : Fin m) : (F i)ᴴ = F i :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (A i))).isHermitian.eq
  have he (i : Fin m) : F i * F i = A i := CFC.sqrt_mul_sqrt_self _ (hA i).1.nonneg
  have hg (i : Fin m) (x : ι → ℂ) : ns (F i *ᵥ x) = energyOn (A i) x := by
    rw [← gram,hf,he]
  refine ⟨F,⟨hf,?_,?_⟩,he⟩
  · intro x
    apply sum_le_sum
    intro i _
    have h := (Complex.le_def.mp ((hA i).2.dotProduct_mulVec_nonneg (x i))).1
    unfold act
    rw [hg]
    rwa [sub_mulVec,one_mulVec,dotProduct_sub,Complex.sub_re,Complex.zero_re,sub_nonneg] at h
  · intro v
    have h := (Complex.le_def.mp (hb.dotProduct_mulVec_nonneg v)).1
    rw [sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,
        dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,Complex.sub_re,
        Complex.re_ofReal_mul,Complex.re_ofReal_mul,sum_mulVec,dotProduct_sum,Complex.re_sum,
        Complex.zero_re,sub_nonneg,inv_mul_le_iff₀ (by positivity)] at h
    unfold sizeV act
    simp_rw [hg]
    rw [mul_assoc]
    exact h

private theorem quad {a b z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z)
    (h : ∀ t : ℝ, 2*t*z ≤ t^2*(a*z) + b) : z ≤ a*b := by
  have hd := discrim_le_zero (a:=a*z) (b:= -2*z) (c:=b)
    (fun t => by linarith only [h t])
  unfold discrim at hd
  rcases hz.eq_or_lt with e|e
  · subst z
    have hb := h 0
    simp at hb
    exact mul_nonneg ha hb
  apply le_of_mul_le_mul_left _ e
  linarith only [hd]

private theorem sizeNN {ι : Type} [Fintype ι] {m : ℕ} (x : Fin m → ι → ℂ) :
    0 ≤ sizeV x := sum_nonneg fun _ _ => nn _

private theorem sizeScale {ι : Type} [Fintype ι] {m : ℕ} (x : Fin m → ι → ℂ) (t : ℝ) :
    sizeV (fun i => (t : ℂ) • x i) = t^2 * sizeV x := by
  simp only [sizeV,ns_mul,mul_sum]

private theorem dualBound {ι : Type} [Fintype ι] {m : ℕ}
    {F : Fin m → Matrix ι ι ℂ} {b : ℝ} (hf : good F b) (hb : b ≤ 1)
    (x : Fin m → ι → ℂ) :
    ns (∑ i, act F x i) ≤ (m:ℝ)*(1-b)*sizeV x := by
  let z := ∑ i, act F x i
  apply quad (mul_nonneg (by positivity) (sub_nonneg.mpr hb)) (nn z)
  intro t
  let y := act F (fun _ => (t : ℂ) • z)
  have he : pairV y x = t * ns z := by
    have eq (i : Fin m) : ip (y i) (x i) = t * ip z (act F x i) := by
      unfold y act ip
      rw [star_mulVec,hf.1,← dotProduct_mulVec,star_smul,Complex.star_def,Complex.conj_ofReal,
        smul_dotProduct,smul_eq_mul,Complex.re_ofReal_mul]
    unfold pairV
    simp_rw [eq]
    rw [← mul_sum]
    have hh : ∑ i, ip z (act F x i) = ip z z := by
      unfold ip
      rw [← Complex.re_sum,← dotProduct_sum]
    rw [hh]
    rfl
  have h : 2*pairV y x ≤ sizeV y + sizeV x := by
    rw [pairV,sizeV,sizeV,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h0 := nn (y i - x i)
    rw [ns_sub] at h0
    linarith only [h0]
  have ht : sizeV y ≤ (m:ℝ)*(1-b)*ns ((t : ℂ) • z) := hf.2.2 _
  rw [ns_mul] at ht
  rw [he] at h
  change 2*t*ns z ≤ t^2*(_*ns z) + _
  linarith only [ht,h]

private theorem weightBound {ι : Type} [Fintype ι] {m : ℕ}
    (hm : 0 < m) {F : Fin m → Matrix ι ι ℂ} {b : ℝ} (hf : good F b) (hb : b ≤ 1)
    (l : ℝ) (hl : 0 ≤ l) (hl' : l < 1) (x : Fin m → ι → ℂ) :
    wt l (act F x) ≤ (1-(1-l)*b)*sizeV x := by
  unfold wt
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (hf.2.1 x) hl)
    (mul_le_mul_of_nonneg_left (dualBound hf hb x)
      (div_nonneg (sub_nonneg.mpr hl'.le) (by positivity)))) ?_
  apply le_of_eq
  field_simp
  ring

private theorem scoreNN {l b : ℝ} (hl : 0 ≤ l) (hl' : l < 1) (hb : b ≤ 1) :
    0 ≤ 1-(1-l)*b := by nlinarith

private theorem stepBound {ι : Type} [Fintype ι] {m : ℕ} (hm : 0 < m)
    (T : Matrix (Fin m) (Fin m) ℝ) (sym : T.IsSymm) (row : ∀ i, ∑ j, T i j = 1)
    (l : ℝ) (hl : 0 ≤ l) (hl' : l < 1)
    (hR : ((l^2) • (1 : Matrix (Fin m) (Fin m) ℝ) -
      (T-avgMat m)ᵀ * (T-avgMat m)).PosSemidef)
    {F G : Fin m → Matrix ι ι ℂ} {a b : ℝ} (hf : good F a) (hg : good G b)
    (ha : a ≤ 1) (hb : b ≤ 1) (x : Fin m → ι → ℂ) :
    sizeV (act G (transV T (act F x))) ≤ (1-(1-l)*a)*(1-(1-l)*b)*sizeV x := by
  let u := transV T (act F x)
  let z := act G u
  rw [mul_comm (1-(1-l)*a),mul_assoc]
  apply quad (scoreNN hl hl' hb) (sizeNN z)
  intro t
  let y := fun i => (t : ℂ) • z i
  have he : pairV (act G y) u = t*sizeV z := by
    rw [pairV,sizeV,mul_sum]
    apply sum_congr rfl
    intro i _
    change ip (G i *ᵥ ((t : ℂ) • z i)) (u i) = t*ns (z i)
    unfold ip
    rw [star_mulVec,hg.1,← dotProduct_mulVec]
    exact ip_mul t (z i) (z i)
  have h := (mix hm T sym row l hl hR (act G y) (act F x)).trans
    (add_le_add (weightBound hm hg hb l hl hl' y) (weightBound hm hf ha l hl hl' x))
  have ey : sizeV y = t^2*sizeV z := sizeScale z t
  rw [show pairV (act G y) (transV T (act F x)) = t*sizeV z from he,ey] at h
  change 2*t*sizeV z ≤ t^2*(_*sizeV z) + _
  linarith only [h]

-- Peel off the first vertex. The matrix at time zero is the rightmost
-- factor of the noncommutative product, so it acts on the input first.
private noncomputable def pathOp {ι : Type} [Fintype ι] [DecidableEq ι] {m n : ℕ}
    (A : Fin (n+1) → Fin m → Matrix ι ι ℂ) (w : Fin (n+1) → Fin m) :=
  (List.ofFn fun k : Fin (n+1) => A k.rev (w k.rev)).prod

private noncomputable def pathWt {m n : ℕ} (T : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin (n+1) → Fin m) := ∏ k : Fin n, T (w k.castSucc) (w k.succ)

private noncomputable def walk {ι : Type} [Fintype ι] [DecidableEq ι] {m n : ℕ}
    (T : Matrix (Fin m) (Fin m) ℝ) (A : Fin (n+1) → Fin m → Matrix ι ι ℂ)
    (u : Fin m → ι → ℂ) :=
  ∑ w : Fin (n+1) → Fin m, (pathWt T w : ℂ) • (pathOp A w *ᵥ u (w 0))

private theorem walkZero {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (T : Matrix (Fin m) (Fin m) ℝ) (A : Fin 1 → Fin m → Matrix ι ι ℂ)
    (u : Fin m → ι → ℂ) :
    walk T A u = ∑ i, A 0 i *ᵥ u i := by
  unfold walk
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 1 => Fin m)),Fintype.sum_prod_type]
  simp [Fin.consEquiv_apply,pathWt,pathOp,List.ofFn_succ]

private theorem walkSucc {ι : Type} [Fintype ι] [DecidableEq ι] {m n : ℕ}
    (T : Matrix (Fin m) (Fin m) ℝ) (sym : T.IsSymm)
    (A : Fin (n+2) → Fin m → Matrix ι ι ℂ) (u : Fin m → ι → ℂ) :
    walk T A u = walk T (fun j : Fin (n+1) => A j.succ) (transV T (act (A 0) u)) := by
  let e := Fin.consEquiv (fun _ : Fin (n+2) => Fin m)
  have wtEq (i : Fin m) (w : Fin (n+1) → Fin m) :
      pathWt T (e (i,w)) = T (w 0) i * pathWt T w := by
    unfold pathWt
    rw [Fin.prod_univ_succ]
    simp only [e,Fin.consEquiv_apply,Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,Fin.castSucc_succ]
    rw [sym.apply (w 0) i]
  have opEq (i : Fin m) (w : Fin (n+1) → Fin m) :
      pathOp A (e (i,w)) = pathOp (fun j : Fin (n+1) => A j.succ) w * A 0 i := by
    unfold pathOp
    rw [List.ofFn_succ',List.prod_concat]
    simp only [Fin.rev_last,Fin.rev_castSucc,e,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
  unfold walk
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro w _
  unfold transV act
  rw [mulVec_sum,smul_sum]
  apply sum_congr rfl
  intro i _
  have hz : e (i,w) 0 = i := by simp [e,Fin.consEquiv_apply]
  rw [opEq,wtEq,hz,Complex.ofReal_mul,← mulVec_mulVec,mulVec_smul,smul_smul,mul_comm]

private theorem walkBound {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (hm : 0 < m)
    (T : Matrix (Fin m) (Fin m) ℝ) (sym : T.IsSymm) (row : ∀ i, ∑ j, T i j = 1)
    (l : ℝ) (hl : 0 ≤ l) (hl' : l < 1)
    (hR : ((l^2) • (1 : Matrix (Fin m) (Fin m) ℝ) -
      (T-avgMat m)ᵀ * (T-avgMat m)).PosSemidef)
    (n : ℕ) (A F : Fin (n+1) → Fin m → Matrix ι ι ℂ) (b : Fin (n+1) → ℝ)
    (hb : ∀ j, b j ≤ 1) (hf : ∀ j, good (F j) (b j))
    (he : ∀ j i, F j i * F j i = A j i) (u : Fin m → ι → ℂ) :
    let s := fun j => 1-(1-l)*b j
    ns (walk T A u) ≤ (m:ℝ)*(1-b (Fin.last n)) *
      (∏ k : Fin n, s k.castSucc * s k.succ) * sizeV (act (F 0) u) := by
  induction n generalizing u with
  | zero =>
    dsimp only
    rw [walkZero,Fin.prod_univ_zero,mul_one,Fin.last_zero]
    have eq : (∑ i, A 0 i *ᵥ u i) = ∑ i, act (F 0) (act (F 0) u) i := by
      simp only [act,mulVec_mulVec,he]
    rw [eq]
    exact dualBound (hf 0) (hb 0) _
  | succ n ih =>
    intro s
    have e : act (A 0) u = act (F 0) (act (F 0) u) := by
      funext i
      simp only [act,mulVec_mulVec,he]
    rw [walkSucc T sym,e]
    specialize ih (fun j => A j.succ) (fun j => F j.succ) (fun j => b j.succ)
      (fun j => hb j.succ) (fun j => hf j.succ) (fun j => he j.succ)
      (transV T (act (F 0) (act (F 0) u)))
    let p := ∏ k : Fin n, s k.castSucc.succ * s k.succ.succ
    have hs (j) : 0 ≤ s j := scoreNN hl hl' (hb j)
    have hp : 0 ≤ p := prod_nonneg fun _ _ => mul_nonneg (hs _) (hs _)
    have hn : 0 ≤ (m:ℝ)*(1-b (Fin.last (n+1))) * p :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (hb _))) hp
    have step := stepBound hm T sym row l hl hl' hR (hf 0) (hf (Fin.succ (0 : Fin (n+1))))
      (hb _) (hb _) (act (F 0) u)
    refine le_trans ih (le_trans (mul_le_mul_of_nonneg_left step hn) ?_)
    rw [Fin.prod_univ_succ,Fin.castSucc_zero]
    simp only [s,Fin.castSucc_succ,Fin.succ_last]
    exact le_of_eq (by ac_rfl)

private theorem edgeProduct {n : ℕ} (s : Fin (n+2) → ℝ) :
    (∏ k : Fin (n+1), s k.castSucc * s k.succ) =
      (s 0 * s (Fin.last (n+1))) * (∏ j : Fin n, s j.succ.castSucc)^2 := by
  rw [prod_mul_distrib,Fin.prod_univ_succ (fun k : Fin (n+1) => s k.castSucc),
    Fin.prod_univ_castSucc (fun k : Fin (n+1) => s k.succ)]
  simp only [Fin.castSucc_zero,Fin.succ_castSucc,Fin.succ_last,sq]
  ac_rfl

private theorem normalizedWalk {ι : Type} [Fintype ι] [DecidableEq ι] {m n : ℕ}
    (T : Matrix (Fin m) (Fin m) ℝ) (A : Fin (n+1) → Fin m → Matrix ι ι ℂ) (v : ι → ℂ) :
    (∑ w : Fin (n+1) → Fin m,
      (((m:ℝ)⁻¹ * pathWt T w : ℝ) : ℂ) • pathOp A w) *ᵥ v =
    (((m:ℝ)⁻¹ : ℝ) : ℂ) • walk T A (fun _ => v) := by
  rw [sum_mulVec,walk,smul_sum]
  apply sum_congr rfl
  intro w _
  rw [smul_mulVec,smul_smul,Complex.ofReal_mul]

theorem S116 : QPCP.Statement.S116 := by
  intro ι _ _ m n D N l A b hm hd hsym hdeg T J hl hl' hR hA hb s X c
  have sym : T.IsSymm := by
    apply Matrix.ext
    intro i j
    exact congrArg (fun z : ℕ => (z : ℝ)/D) (hsym.apply i j)
  have row (i : Fin m) : ∑ j, T i j = 1 := by
    unfold T
    rw [← sum_div,← Nat.cast_sum,hdeg,div_self (by positivity)]
  choose F hf using fun j => getGood hm (A j) (b j) (hA j) (hb j).2.2
  have he (j) := (hf j).2
  have hg (j) := (hf j).1
  have hu (j) := (hb j).2.1
  have hs (j) : 0 ≤ s j := scoreNN hl hl' (hu j)
  have hc : c^2 = ((1-b 0)*(1-b (Fin.last (n+1)))) * (s 0 * s (Fin.last (n+1))) *
      (∏ j : Fin n, s j.succ.castSucc)^2 := by
    unfold c
    rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr (hu _)) (sub_nonneg.mpr (hu _))),
      Real.sq_sqrt (mul_nonneg (hs _) (hs _))]
  apply (psdBound X (c^2)).mpr
  intro v
  have walkLe := walkBound hm T sym row l hl hl' hR (n+1) A F b hu hg he (fun _ => v)
  let p := ∏ k : Fin (n+1), s k.castSucc * s k.succ
  have hp : 0 ≤ p := prod_nonneg fun _ _ => mul_nonneg (hs _) (hs _)
  have ht : 0 ≤ (m:ℝ)*(1-b (Fin.last (n+1)))*p :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (hu _))) hp
  have h := walkLe.trans (mul_le_mul_of_nonneg_left ((hg 0).2.2 v) ht)
  rw [show X *ᵥ v = _ from normalizedWalk T A v,ns_mul,hc]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
  rw [edgeProduct s]
  apply le_of_eq
  field_simp

end QPCP.Proof
