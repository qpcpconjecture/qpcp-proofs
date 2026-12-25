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

private theorem ns_zero {ι : Type} [Fintype ι] {x : ι → ℂ} : ns x = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply dotProduct_star_self_eq_zero.mp
    exact Complex.ext h (Complex.le_def.mp (dotProduct_star_self_nonneg x)).2.symm
  · rintro rfl
    simp [ns,ip]

private theorem ip_add {ι : Type} [Fintype ι] (x y z : ι → ℂ) :
    ip (x+y) z = ip x z + ip y z := by simp [ip,star_add,add_dotProduct]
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
private theorem ns_add {ι : Type} [Fintype ι] (x y : ι → ℂ) :
    ns (x+y) = ns x + ns y + 2*ip x y := by
  unfold ns
  rw [ip_add,ip_sym x (x+y),ip_sym y (x+y),ip_add,ip_add,ip_sym y x]
  ring
private theorem ns_mul {ι : Type} [Fintype ι] (a : ℝ) (x : ι → ℂ) :
    ns ((a : ℂ) • x) = a^2 * ns x := by unfold ns; rw [ip_mul,ip_mul']; ring

private theorem gram {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) (x : ι → ℂ) :
    energyOn (Mᴴ * M) x = ns (M *ᵥ x) := by
  unfold energyOn ns ip
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec]

private theorem idem {ι : Type} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (h : IsStarProjection P) (x : ι → ℂ) : P *ᵥ (P *ᵥ x) = P *ᵥ x := by
  rw [mulVec_mulVec,show P * P = P from h.isIdempotentElem]

private theorem move {ι : Type} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (h : IsStarProjection P) (x y : ι → ℂ) : ip (P *ᵥ x) y = ip x (P *ᵥ y) := by
  unfold ip
  rw [star_mulVec,show Pᴴ = P from h.isSelfAdjoint,← dotProduct_mulVec]

private theorem proj {ι : Type} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (h : IsStarProjection P) (x : ι → ℂ) : ip x (P *ᵥ x) = ns (P *ᵥ x) := by
  unfold ns
  rw [move h,idem h]

private theorem near {ι : Type} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (h : IsStarProjection P) (x a : ι → ℂ) (ha : P *ᵥ a = a) :
    2 * ip x a ≤ ns (P *ᵥ x) + ns a := by
  have h0 := nn (P *ᵥ x - a)
  rw [ns_sub,move h,ha] at h0
  linarith

private theorem contract {ι : Type} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (h : IsStarProjection P) (x : ι → ℂ) : ns (P *ᵥ x) ≤ ns x := by
  have h0 := nn (x - P *ᵥ x)
  rw [ns_sub,proj h] at h0
  linarith

-- The angle constraint and its equality case, including zero overlap.
private theorem pairBound {ι : Type} [Fintype ι] [DecidableEq ι] {P Q : Matrix ι ι ℂ}
    (hq : IsStarProjection Q) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ns ((Q * P) *ᵥ x) ≤ c^2 * ns x)
    {a b : ι → ℂ} (ha : P *ᵥ a = a) (hb : Q *ᵥ b = b) :
    2 * ip a b ≤ c * (ns a + ns b) := by
  have hm := h a
  rw [← mulVec_mulVec,ha] at hm
  rcases hc.eq_or_lt with e|e
  · subst c
    have hz := ns_zero.mp (le_antisymm (by simpa using hm) (nn _))
    rw [← hb,← move hq,hz]
    simp [ip]
  have hs := nn (Q *ᵥ a - (c : ℂ) • b)
  rw [ns_sub,ns_mul,ip_mul',move hq,hb] at hs
  apply le_of_mul_le_mul_left _ e
  linarith only [hm,hs]

private theorem nonzeroImage {ι : Type} [Fintype ι] {P : Matrix ι ι ℂ} (hp : P ≠ 0) :
    ∃ x, P *ᵥ x ≠ 0 := by
  by_contra! he
  apply hp
  exact Matrix.mulVec_injective (funext fun x => by rw [he,zero_mulVec])

private theorem pairExact {ι : Type} [Fintype ι] [DecidableEq ι] {P Q : Matrix ι ι ℂ}
    (hp : IsStarProjection P) (hq : IsStarProjection Q) (hne : P ≠ 0 ∨ Q ≠ 0)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, ns ((Q * P) *ᵥ x) ≤ c^2 * ns x)
    (he : ∃ x, IsStateOn x ∧ ns ((Q * P) *ᵥ x) = c^2) :
    ∃ a b, P *ᵥ a = a ∧ Q *ᵥ b = b ∧ 0 < ns a + ns b ∧ 2*ip a b = c*(ns a + ns b) := by
  rcases hc.eq_or_lt with e|e
  · subst c
    rcases hne with hn | hn
    · obtain ⟨x,hx⟩ := nonzeroImage hn
      refine ⟨_,0,idem hp x,mulVec_zero _,?_,by simp [ip]⟩
      exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (nn _) (Ne.symm (mt ns_zero.mp hx))) (nn _)
    · obtain ⟨x,hx⟩ := nonzeroImage hn
      refine ⟨0,_,mulVec_zero _,idem hq x,?_,by simp [ip]⟩
      exact add_pos_of_nonneg_of_pos (nn _) (lt_of_le_of_ne (nn _) (Ne.symm (mt ns_zero.mp hx)))
  obtain ⟨x,hx,hc2⟩ := he
  have hx1 : ns x = 1 := by unfold ns ip; rw [show star x ⬝ᵥ x = 1 from hx,Complex.one_re]
  rw [← mulVec_mulVec] at hc2
  have he1 : ns (P *ᵥ x) = 1 := by
    have hh := h (P *ᵥ x)
    rw [← mulVec_mulVec,idem hp,hc2] at hh
    exact le_antisymm ((contract hp x).trans_eq hx1)
      (le_of_mul_le_mul_left (by simpa using hh : c^2*1 ≤ c^2 * ns (P *ᵥ x)) (by positivity))
  refine ⟨(c : ℂ) • (P *ᵥ x),Q *ᵥ (P *ᵥ x),by rw [mulVec_smul,idem hp],idem hq _,?_,?_⟩
  · rw [ns_mul,he1,hc2]
    positivity
  · rw [ip_mul,proj hq,ns_mul,he1,hc2]
    ring
private theorem normalizeVec {ι : Type} [Fintype ι] (v : ι → ℂ) (hv : v ≠ 0) :
    ∃ w : ι → ℂ, IsStateOn w ∧ 0 < (star v ⬝ᵥ v).re ∧
    ∀ M : Matrix ι ι ℂ, energyOn M v = (star v ⬝ᵥ v).re * energyOn M w := by
  let z := (star v ⬝ᵥ v).re
  have hp := Complex.le_def.mp (dotProduct_star_self_nonneg v)
  have he : star v ⬝ᵥ v = (z : ℂ) := Complex.ext rfl hp.2.symm
  have hz : 0 < z := lt_of_le_of_ne hp.1 (by
    intro e
    apply hv
    apply dotProduct_star_self_eq_zero.mp
    rw [he,show z = 0 from e.symm,Complex.ofReal_zero])
  let r := (Real.sqrt z)⁻¹
  have hr : r * r * z = 1 := by
    unfold r
    rw [← sq,inv_pow,Real.sq_sqrt hz.le,inv_mul_cancel₀ hz.ne']
  refine ⟨(r : ℂ) • v,?_,hz,?_⟩
  · unfold IsStateOn
    rw [star_smul,Complex.star_def,Complex.conj_ofReal,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,smul_eq_mul,he,← mul_assoc]
    exact_mod_cast hr
  · intro M
    unfold energyOn
    rw [star_smul,Complex.star_def,Complex.conj_ofReal,mulVec_smul,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,smul_eq_mul,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    change _ = z * _
    conv_lhs => rw [← one_mul (star v ⬝ᵥ M *ᵥ v).re,← hr]
    ring

private theorem energyForm {ι : Type} [Fintype ι] [DecidableEq ι] {P Q : Matrix ι ι ℂ}
    (hp : IsStarProjection P) (hq : IsStarProjection Q) (x : ι → ℂ) :
    energyOn (1 - ((1/2 : ℝ) : ℂ) • (Q + P)) x =
    ns x - (1/2)*(ns (Q *ᵥ x) + ns (P *ᵥ x)) := by
  unfold energyOn
  rw [sub_mulVec,one_mulVec,smul_mulVec,add_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,dotProduct_add,Complex.sub_re,Complex.re_ofReal_mul,Complex.add_re]
  rw [← proj hp,← proj hq]
  rfl

-- Variational argument in the spirit of Note375, with an explicit maximizing pair.
private theorem least {ι : Type} [Fintype ι] [DecidableEq ι] {P Q : Matrix ι ι ℂ}
    (hp : IsStarProjection P) (hq : IsStarProjection Q) (hne : P ≠ 0 ∨ Q ≠ 0)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, ns ((Q * P) *ᵥ x) ≤ c^2 * ns x)
    (he : ∃ x, IsStateOn x ∧ ns ((Q * P) *ᵥ x) = c^2) :
    groundEnergyOn (1 - ((1/2 : ℝ) : ℂ) • (Q + P)) = (1-c)/2 := by
  let H := 1 - ((1/2 : ℝ) : ℂ) • (Q + P)
  have lo (x : ι → ℂ) : (1-c)/2 * ns x ≤ energyOn H x := by
    have hb := pairBound hq hc h (idem hp x) (idem hq x)
    have h0 := nn (((1+c : ℝ) : ℂ) • x - (P *ᵥ x + Q *ᵥ x))
    rw [ns_sub,ns_add,ns_mul,ip_mul,ip_sym x (_ + _),ip_add,ip_sym _ x,ip_sym (Q *ᵥ x) x,
      proj hp,proj hq] at h0
    unfold H
    rw [energyForm hp hq]
    apply le_of_mul_le_mul_left _ (show 0 < 1+c by positivity)
    linarith only [h0,hb]
  obtain ⟨a,b,ha,hb,hn,heq⟩ := pairExact hp hq hne hc h he
  let x := a+b
  have hx : ns x = (1+c)*(ns a+ns b) := by unfold x; rw [ns_add,heq]; ring
  have hn' : 0 < ns x := by rw [hx]; positivity
  have hi : energyOn H x ≤ (1-c)/2 * ns x := by
    have u := near hp x (((1+c : ℝ) : ℂ) • a) (by rw [mulVec_smul,ha])
    have v := near hq x (((1+c : ℝ) : ℂ) • b) (by rw [mulVec_smul,hb])
    rw [ip_mul',ns_mul] at u v
    have e : ip x a + ip x b = ns x := by
      rw [ip_sym x a,ip_sym x b,← ip_add]; rfl
    unfold H
    rw [energyForm hp hq]
    linarith only [u,v,congrArg (fun z => (1+c)*z) e,congrArg (fun z => (1+c)*z) hx]
  obtain ⟨y,hy,hz,ey⟩ := normalizeVec x (mt ns_zero.mpr hn'.ne')
  have hy' : energyOn H y = (1-c)/2 := by
    have e := le_antisymm hi (lo x)
    rw [ey] at e
    exact mul_left_cancel₀ hz.ne' (e.trans (mul_comm _ _))
  apply IsLeast.csInf_eq
  refine ⟨⟨y,hy,hy'⟩,?_⟩
  rintro _ ⟨z,hz',rfl⟩
  have e : ns z = 1 := by unfold ns ip; rw [show star z ⬝ᵥ z = 1 from hz',Complex.one_re]
  simpa only [e,mul_one] using lo z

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
open scoped MatrixOrder

-- The tensor product over the actual index type of strings in the statement.
private noncomputable def tp {ι : Type} {r : ℕ} (A : Fin r → Matrix ι ι ℂ) :
    Matrix (Fin r → ι) (Fin r → ι) ℂ := Matrix.of fun x y => ∏ j, A j (x j) (y j)

private theorem tpMul {ι : Type} [Fintype ι] {r : ℕ} (A B : Fin r → Matrix ι ι ℂ) :
    tp A * tp B = tp (fun j => A j * B j) := by
  ext x y
  simp only [tp,Matrix.mul_apply,of_apply,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun j (i : ι) => A j (x j) i * B j i (y j))).symm

private theorem tpStar {ι : Type} {r : ℕ} (A : Fin r → Matrix ι ι ℂ) :
    (tp A)ᴴ = tp (fun j => (A j)ᴴ) := by
  ext x y
  simp [tp]

private theorem tpPos {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (A : Fin r → Matrix ι ι ℂ) (h : ∀ j, (A j).PosSemidef) :
    (tp A).PosSemidef := by
  let B := fun j => CFC.sqrt (A j)
  have e (j : Fin r) : (B j)ᴴ * B j = A j := by
    unfold B
    rw [(nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq,
        CFC.sqrt_mul_sqrt_self _ (h j).nonneg]
  have hp := posSemidef_conjTranspose_mul_self (tp B)
  simp only [tpStar,tpMul,e] at hp
  exact hp

private theorem tpMono {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (A B : Matrix ι ι ℂ) (ha : A.PosSemidef) (hd : (B-A).PosSemidef) :
    (tp (fun _ : Fin r => B) - tp (fun _ : Fin r => A)).PosSemidef := by
  let F (s : Finset (Fin r)) := fun i => if i ∈ s then B else A
  have hb : B.PosSemidef := by simpa using hd.add ha
  have step (s : Finset (Fin r)) : (tp (F s) - tp (fun _ : Fin r => A)).PosSemidef := by
    induction s using Finset.induction_on with
    | empty => simp [F,PosSemidef.zero]
    | @insert i s hi ih =>
      let G := fun j => if j = i then B-A else F s j
      have hg : (tp G).PosSemidef := by
        apply tpPos
        intro j
        unfold G F
        split_ifs <;> assumption
      have eq : tp (F (insert i s)) - tp (F s) = tp G := by
        ext x y
        simp only [tp,Matrix.sub_apply,of_apply]
        rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase univ (fun j => F s j (x j) (y j)) (mem_univ i),
            ← mul_prod_erase univ (fun j => G j (x j) (y j)) (mem_univ i)]
        have eq1 : ∀ j ∈ univ.erase i, F (insert i s) j = F s j :=
          fun j hj => by simp [F,(mem_erase.mp hj).1]
        have eq2 : ∀ j ∈ univ.erase i, G j = F s j :=
          fun j hj => by simp [G,(mem_erase.mp hj).1]
        rw [prod_congr rfl (fun j hj => congrArg (fun M : Matrix ι ι ℂ => M (x j) (y j)) (eq1 j hj)),
          prod_congr rfl (fun j hj => congrArg (fun M : Matrix ι ι ℂ => M (x j) (y j)) (eq2 j hj))]
        simp [G,F,hi,sub_mul]
      rw [← eq] at hg
      simpa using hg.add ih
  simpa [F] using step univ

private theorem tpId {ι : Type} [DecidableEq ι] (r : ℕ) (d : ℝ) :
    tp (fun _ : Fin r => (d : ℂ) • (1 : Matrix ι ι ℂ)) =
      ((d ^ r : ℝ) : ℂ) • (1 : Matrix (Fin r → ι) (Fin r → ι) ℂ) := by
  ext x y
  simp only [tp,of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,mul_ite,mul_one,mul_zero]
  rw [Fintype.prod_ite_zero]
  simp [funext_iff]

private theorem tpProject {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ)
    {P : Matrix ι ι ℂ} (hp : IsStarProjection P) :
    IsStarProjection (tp (fun _ : Fin r => P)) := by
  constructor
  · show _ * _ = _
    rw [tpMul,show P*P = P from hp.isIdempotentElem]
  · show star _ = _
    rw [Matrix.star_eq_conjTranspose,tpStar,show Pᴴ = P from hp.isSelfAdjoint]

private theorem tpNe {ι : Type} (r : ℕ) {P : Matrix ι ι ℂ} (hp : P ≠ 0) :
    tp (fun _ : Fin r => P) ≠ 0 := by
  obtain ⟨i,j,h⟩ : ∃ i j, P i j ≠ 0 := by
    by_contra! he
    exact hp (Matrix.ext he)
  intro e
  have hh := congrArg (fun M : Matrix (Fin r → ι) (Fin r → ι) ℂ => M (fun _ => i) (fun _ => j)) e
  simp [tp,h] at hh

private theorem tpBound {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ)
    (M : Matrix ι ι ℂ) (c : ℝ) (h : ∀ x, ns (M *ᵥ x) ≤ c^2 * ns x) :
    ∀ x, ns (tp (fun _ : Fin r => M) *ᵥ x) ≤ (c^r)^2 * ns x := by
  have ht := tpMono (r:=r) _ _ (posSemidef_conjTranspose_mul_self M) ((psdBound M _).mpr h)
  rw [tpId,← pow_mul,mul_comm 2 r,pow_mul] at ht
  apply (psdBound _ _).mp
  rw [tpStar,tpMul]
  exact ht

private noncomputable def tv {ι : Type} (r : ℕ) (v : ι → ℂ) (x : Fin r → ι) := ∏ j, v (x j)
private theorem tvDot {ι : Type} [Fintype ι] (r : ℕ) (v : ι → ℂ) :
    star (tv r v) ⬝ᵥ tv r v = (star v ⬝ᵥ v)^r := by
  simp only [tv,dotProduct,Pi.star_apply,star_prod,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin r) (i : ι) => star (v i) * v i)]
  simp

private theorem tpExact {ι : Type} [Fintype ι] (r : ℕ)
    (M : Matrix ι ι ℂ) (c : ℝ) (h : ∃ x, IsStateOn x ∧ ns (M *ᵥ x) = c^2) :
    ∃ x, IsStateOn x ∧ ns (tp (fun _ : Fin r => M) *ᵥ x) = (c^r)^2 := by
  obtain ⟨v,hv,he⟩ := h
  refine ⟨tv r v,by rw [IsStateOn,tvDot,show star v ⬝ᵥ v = 1 from hv,one_pow],?_⟩
  have eq : tp (fun _ : Fin r => M) *ᵥ tv r v = tv r (M *ᵥ v) := by
    funext x
    simp only [tp,tv,mulVec,dotProduct,of_apply,← prod_mul_distrib]
    exact (Fintype.prod_sum (fun j (i : ι) => M (x j) i * v i)).symm
  have e : (star (M *ᵥ v) ⬝ᵥ (M *ᵥ v)) = ((c^2 : ℝ) : ℂ) :=
    Complex.ext he (Complex.le_def.mp (dotProduct_star_self_nonneg _)).2.symm
  rw [eq,ns,ip,tvDot,e,← Complex.ofReal_pow,Complex.ofReal_re,← pow_mul,mul_comm 2 r,pow_mul]

theorem S123 : QPCP.Statement.S123 := by
  intro ι _ _ A B c ha hb hA _ hc h he e
  simp_rw [gram] at h he
  refine ⟨least hb ha (Or.inr hA) hc h he,?_⟩
  have rule (r : ℕ) : e r = (1-c^r)/2 := by
    apply least (tpProject r hb) (tpProject r ha) (Or.inr (tpNe r hA)) (pow_nonneg hc r)
    · rw [tpMul]
      exact tpBound r (A*B) c h
    · rw [tpMul]
      exact tpExact r (A*B) c he
  intro r _
  refine ⟨rule r,?_⟩
  rw [rule,rule,mul_comm 2 r,pow_mul]
  ring

end QPCP.Proof
