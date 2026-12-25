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

open Real

-- With fixed boundary vectors the optimal cost of a chain is a two-point form.
-- The auxiliary vector at a join is the midpoint of its two adjacent sites.
private noncomputable def kernelCost {ι : Type} [Fintype ι]
    (w t : ℝ) (a b : ι → ℂ) :=
  sin w / ((1+cos w)*sin t) * (cos t * (ns a+ns b) - 2*ip a b)

private theorem ip_add' {ι : Type} [Fintype ι] (x y z : ι → ℂ) :
    ip x (y+z) = ip x y + ip x z := by rw [ip_sym,ip_add,ip_sym y,ip_sym z]

private theorem balance {ι : Type} [Fintype ι] (x a b : ι → ℂ) (d : ℝ)
    (hd : 0 < d) :
    ns (x-a) + ns (x-b) - (2-d)*ns x =
    ns a + ns b - ns (a+b)/d + d*ns (x-((d⁻¹ : ℝ) : ℂ) • (a+b)) := by
  rw [ns_sub,ns_sub,ns_sub,ns_mul,ip_mul',ip_add']
  field_simp
  ring

private theorem midBound {ι : Type} [Fintype ι] (x y d : ι → ℂ) :
    (1/2)*ns (y-x) ≤ ns (x-d)+ns (y-d) := by
  have h := nn (d - ((2⁻¹ : ℝ) : ℂ) • (x+y))
  rw [ns_sub,ns_mul,ns_add,ip_mul',ip_add',ip_sym d x,ip_sym d y] at h
  rw [ns_sub,ip_sym y x,ns_sub,ns_sub]
  linarith only [h]

private theorem midEq {ι : Type} [Fintype ι] (x y : ι → ℂ) :
    ∃ d, (1/2)*ns (y-x) = ns (x-d)+ns (y-d) := by
  refine ⟨((2⁻¹ : ℝ) : ℂ) • (x+y),?_⟩
  rw [ns_sub,ns_sub,ns_sub,ns_mul,ns_add,ip_mul',ip_mul',ip_add',ip_add',ip_sym y x]
  unfold ns
  ring

private theorem baseCost {ι : Type} [Fintype ι] (a b x : ι → ℂ)
    {w : ℝ} (hs : 0 < sin w) (hc : 0 ≤ cos w) :
    ns (x-a) + ns (x-b) - (1-cos w)*ns x =
      kernelCost w w a b + (1+cos w)*ns (x-(((1+cos w)⁻¹ : ℝ) : ℂ) • (a+b)) := by
  have hd : 0 < 1+cos w := by positivity
  rw [show 1-cos w = 2-(1+cos w) by ring,balance _ _ _ _ hd,ns_add,kernelCost]
  field_simp
  ring

private theorem joinCost {ι : Type} [Fintype ι] (a b d : ι → ℂ)
    {w s : ℝ} (hw : 0 < sin w) (hs : 0 < sin s) (ht : 0 < sin (s+w)) (hc : 0 ≤ cos w) :
    let v := (sin w : ℂ) • a + (sin s : ℂ) • b
    kernelCost w s a d + kernelCost w w d b =
      kernelCost w (s+w) a b + sin (s+w)/((1+cos w)*sin s) *
        ns (d-(((sin (s+w))⁻¹ : ℝ) : ℂ) • v) := by
  intro v
  have h1 : cos s * sin (s+w) - sin w = cos (s+w)*sin s := by
    have h := sin_sub (s+w) s
    rw [show s+w-s = w by ring] at h
    linarith only [h]
  have h2 : cos w * sin (s+w) - sin s = cos (s+w)*sin w := by
    have h := sin_sub (s+w) w
    rw [add_sub_cancel_right] at h
    linarith only [h]
  have h3 : sin s*cos w + cos s*sin w = sin (s+w) := (sin_add s w).symm
  unfold kernelCost v
  rw [ns_sub,ns_mul,ns_add,ns_mul,ns_mul,ip_mul,ip_mul',ip_mul',ip_add',ip_mul',ip_mul',ip_sym d a]
  have hd : 0 < 1+cos w := by positivity
  field_simp
  linear_combination (ns a * sin w) * h1 + (ns b * sin s) * h2 +
    (ns d * sin (s+w)) * h3

private noncomputable def chain {ι : Type} [Fintype ι] (w : ℝ) (n : ℕ)
    (a b : ι → ℂ) (x : ℕ → ι → ℂ) :=
  ns (x 0-a) + (1/2)*∑ i ∈ range (n-1), ns (x (i+1)-x i) + ns (x (n-1)-b) -
    (1-cos w)*∑ i ∈ range n, ns (x i)

private theorem chainSplit {ι : Type} [Fintype ι] (w : ℝ) (n : ℕ)
    (a b d : ι → ℂ) (x : ℕ → ι → ℂ) :
    chain w (n+2) a b x = chain w (n+1) a d x +
      (ns (x (n+1)-d) + ns (x (n+1)-b) - (1-cos w)*ns (x (n+1))) +
      ((1/2)*ns (x (n+1)-x n) - (ns (x n-d)+ns (x (n+1)-d))) := by
  unfold chain
  simp only [show n+2-1 = n+1 by omega,Nat.add_sub_cancel]
  rw [sum_range_succ _ (n+1),sum_range_succ _ n]
  ring

private theorem chainUpdate {ι : Type} [Fintype ι] (w : ℝ) (n : ℕ)
    (a b z : ι → ℂ) (x : ℕ → ι → ℂ) :
    chain w (n+1) a b (Function.update x (n+1) z) = chain w (n+1) a b x := by
  let y := Function.update x (n+1) z
  have e (i : ℕ) (hi : i ≤ n) : y i = x i := Function.update_of_ne (by omega) _ _
  have e1 : (∑ i ∈ range n, ns (y (i+1)-y i)) = ∑ i ∈ range n, ns (x (i+1)-x i) := by
    apply sum_congr rfl
    intro i hi
    rw [e _ (mem_range.mp hi),e _ (mem_range.mp hi).le]
  have e2 : (∑ i ∈ range (n+1), ns (y i)) = ∑ i ∈ range (n+1), ns (x i) := by
    apply sum_congr rfl
    intro i hi
    rw [e _ (Nat.le_of_lt_succ (mem_range.mp hi))]
  change chain w (n+1) a b y = _
  unfold chain
  simp only [Nat.add_sub_cancel,e1,e2,e 0 (Nat.zero_le _),e n le_rfl]

private theorem chainOpt {ι : Type} [Fintype ι] (w : ℝ) (hw : 0 < w) (hc : 0 ≤ cos w)
    (n : ℕ) (hn : 1 ≤ n) (ht : n*w < π) (a b : ι → ℂ) :
    (∀ x, kernelCost w (n*w) a b ≤ chain w n a b x) ∧
    ∃ x, chain w n a b x ≤ kernelCost w (n*w) a b := by
  have sw : 0 < sin w := sin_pos_of_pos_of_lt_pi hw (by
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith)
  induction n,hn using Nat.le_induction generalizing a b with
  | base =>
    simp only [Nat.cast_one,one_mul,chain,Nat.sub_self,range_zero,sum_empty,mul_zero,add_zero,
      sum_range_one]
    constructor
    · intro x
      rw [baseCost a b _ sw hc]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (nn _))
    · refine ⟨fun _ => (((1+cos w)⁻¹ : ℝ) : ℂ) • (a+b),?_⟩
      rw [baseCost a b _ sw hc,sub_self,ns_zero.mpr rfl,mul_zero,add_zero]
  | succ n hn ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at ht ⊢
    have hs := sin_pos_of_pos_of_lt_pi (show 0 < n*w by positivity) (by linarith)
    have ht' := sin_pos_of_pos_of_lt_pi (show 0 < n*w+w by positivity) ht
    have recost (d : ι → ℂ) := joinCost a b d sw hs ht' hc
    dsimp only at recost
    obtain _ | n := n
    · omega
    constructor
    · intro x
      obtain ⟨d,hd⟩ := midEq (x n) (x (n+1))
      have h1 := (ih (by linarith) a d).1 x
      have h2 := baseCost d b (x (n+1)) sw hc
      have h3 := recost d
      rw [chainSplit w n a b d,hd,sub_self,add_zero,h2]
      refine le_trans ?_ (add_le_add h1 (le_add_of_nonneg_right (mul_nonneg (by positivity) (nn _))))
      rw [h3]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (nn _))
    · let d := (((sin ((↑(n+1 : ℕ) : ℝ)*w+w))⁻¹ : ℝ) : ℂ) •
        ((sin w : ℂ) • a + (sin ((↑(n+1 : ℕ) : ℝ)*w) : ℂ) • b)
      let z := (((1+cos w)⁻¹ : ℝ) : ℂ) • (d+b)
      obtain ⟨x,hx⟩ := (ih (by linarith) a d).2
      refine ⟨Function.update x (n+1) z,?_⟩
      rw [chainSplit w n a b d,chainUpdate,Function.update_self,
        baseCost d b z sw hc,show z-z = 0 from sub_self _,ns_zero.mpr rfl,mul_zero,add_zero]
      have h3 := recost d
      rw [show d-d = 0 from sub_self _,ns_zero.mpr rfl,mul_zero,add_zero] at h3
      rw [← h3]
      exact (add_le_of_nonpos_right (sub_nonpos.mpr (midBound _ _ _))).trans (add_le_add hx le_rfl)

private theorem endPenalty {ι : Type} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hp : IsStarProjection P) (x a : ι → ℂ) (ha : P *ᵥ a = a) :
    ns ((1-P) *ᵥ x) ≤ ns (x-a) := by
  rw [sub_mulVec,one_mulVec,ns_sub,proj hp,ns_sub]
  linarith only [near hp x a ha]

private theorem massNe {ι : Type} [Fintype ι] {n : ℕ} (hn : 1 ≤ n)
    (a b : ι → ℂ) (hnz : 0 < ns a + ns b) (w : ℝ) (x : ℕ → ι → ℂ)
    (he : chain w n a b x ≤ 0) : (∑ i ∈ range n, ns (x i)) ≠ 0 := by
  intro hz
  have h := (sum_eq_zero_iff_of_nonneg (fun i _ => nn (x i))).mp hz
  have h0 := ns_zero.mp (h 0 (mem_range.mpr hn))
  have h1 := ns_zero.mp (h (n-1) (mem_range.mpr (by omega)))
  unfold chain at he
  rw [hz,mul_zero,sub_zero,h0,h1,ns_sub,ns_sub,ns_zero.mpr rfl] at he
  have ez (v : ι → ℂ) : ip 0 v = 0 := by simp [ip]
  rw [ez,ez] at he
  linarith only [he, hnz, sum_nonneg (s:=range (n-1)) (fun i _ => nn (x (i+1)-x i))]

private theorem fullOverlap {ι : Type} [Fintype ι] [DecidableEq ι] {P Q : Matrix ι ι ℂ}
    (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (x : ι → ℂ) (hx : IsStateOn x) (he : ns ((Q*P) *ᵥ x) = 1) :
    P *ᵥ x = x ∧ Q *ᵥ x = x := by
  rw [← mulVec_mulVec] at he
  have h1 : ns x = 1 := by unfold ns ip; rw [show star x ⬝ᵥ x = 1 from hx,Complex.one_re]
  have ep : P *ᵥ x = x := by
    apply Eq.symm
    apply sub_eq_zero.mp
    apply ns_zero.mp
    rw [ns_sub,proj hp]
    linarith [contract hp x,contract hq (P *ᵥ x)]
  rw [ep] at he
  refine ⟨ep,Eq.symm (sub_eq_zero.mp (ns_zero.mp ?_))⟩
  rw [ns_sub,proj hq,he,h1]
  norm_num

theorem S121 : QPCP.Statement.S121 := by
  intro ι _ _ P Q c n hp hq hne hn hc h he nsq E mass μ
  simp_rw [gram] at h he
  obtain ⟨v,hv,hev⟩ := he
  have hv1 : ns v = 1 := by unfold ns ip; rw [show star v ⬝ᵥ v = 1 from hv,Complex.one_re]
  have hc1 : c ≤ 1 := by
    have hi := (contract hq (P *ᵥ v)).trans (contract hp v)
    rw [← mulVec_mulVec] at hev
    nlinarith
  rcases hc1.eq_or_lt with h1|h1
  · subst c
    rw [one_pow] at hev
    obtain ⟨ep,eq⟩ := fullOverlap hp hq v hv hev
    have hμ : μ = 0 := by simp [μ]
    rw [hμ]
    constructor
    · intro x
      rw [zero_mul]
      exact add_nonneg (add_nonneg (nn _) (mul_nonneg (by norm_num)
        (sum_nonneg fun _ _ => nn _))) (nn _)
    · refine ⟨fun _ => v,?_,?_⟩
      · change (∑ _i ∈ range n, ns v) ≠ 0
        simp [hv1,show n ≠ 0 by omega]
      · simp [E,nsq,sub_mulVec,ep,eq]
  let w := arccos c / n
  have hw : 0 < w := div_pos (arccos_pos.mpr h1) (by positivity)
  have hw' : n*w = arccos c := by unfold w; field_simp
  have ht : n*w < π := hw' ▸ arccos_lt_pi.mpr (by linarith : -1 < c)
  have hcos : cos (n*w) = c := by rw [hw',cos_arccos (by linarith) hc1]
  have hwc : 0 ≤ cos w := by
    have hi : (1:ℝ) ≤ n := by exact_mod_cast hn
    apply cos_nonneg_of_mem_Icc
    exact ⟨by linarith [pi_pos],by nlinarith [arccos_le_pi_div_two.mpr hc]⟩
  have low (x : ℕ → ι → ℂ) : μ * mass x ≤ E x := by
    let a := P *ᵥ x 0
    let b := Q *ᵥ x (n-1)
    have hh := (chainOpt w hw hwc n hn ht a b).1 x
    have hk : 0 ≤ kernelCost w (n*w) a b := by
      have hwπ : w < π := by nlinarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
      have sw := sin_pos_of_pos_of_lt_pi hw hwπ
      have st := sin_pos_of_pos_of_lt_pi (by positivity) ht
      rw [kernelCost,hcos]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (pairBound hq hc h (idem hp _) (idem hq _)))
    have he' := sub_nonneg.mp (hk.trans hh)
    unfold E
    rw [sub_mulVec,one_mulVec,sub_mulVec,one_mulVec]
    exact he'
  refine ⟨low,?_⟩
  obtain ⟨a,b,ha,hb,hnz,hab⟩ := pairExact hp hq hne hc h ⟨v,hv,hev⟩
  obtain ⟨x,hx⟩ := (chainOpt w hw hwc n hn ht a b).2
  rw [kernelCost,hcos,hab,sub_self,mul_zero] at hx
  refine ⟨x,massNe hn a b hnz w x hx,le_antisymm ?_ (low x)⟩
  exact le_trans (add_le_add (add_le_add (endPenalty hp _ a ha) le_rfl)
    (endPenalty hq _ b hb)) (sub_nonpos.mp hx)

end QPCP.Proof
