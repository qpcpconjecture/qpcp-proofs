import QPCP.Statements

namespace QPCP.Proof

open Matrix Real Finset
open scoped ComplexOrder

-- Scalar estimate from Note372, with z the norm squared after the A filter.
private theorem one_block (g k z a b T : ℝ) (hg : 0 < g) (hsmall : g ≤ 1/8)
    (hk : 0 < k) (hz : 0 < z) (ha : 0 ≤ a) (loss : k*a*z ≤ 1-z)
    (repair : 1/2+g/2-√(k*a/2) ≤ b)
    (chord : T ≤ z*(1-(1-exp (-(g/4)))*b)) :
    T ≤ exp (-(g/4)*(1/2+g/2)+3*(g/4)^2/4) := by
  let x := g/4
  let l := 1-exp (-x)
  let t := 1/2+g/2
  have hx : 0 < x := by unfold x; positivity
  have hxs : x ≤ 1/32 := by unfold x; linarith
  have ht : 0 < t := by unfold t; positivity
  have hts : t ≤ 9/16 := by unfold t; linarith
  have hl : 0 ≤ l := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have hlx : l ≤ x := by unfold l; linarith [one_sub_le_exp_neg x]
  have hxl : x-x^2 ≤ l := by
    unfold l
    rw [exp_neg, le_sub_comm, inv_le_iff_one_le_mul₀ (exp_pos x)]
    have hn : 0 ≤ 1-(x-x^2) := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left (add_one_le_exp x) hn, pow_pos hx 3]
  have hzu : z ≤ 1 := by linarith [show 0 ≤ k*a*z by positivity]
  have hC : 3/4 ≤ 1-l*t := by nlinarith
  have hq : (z*√(k*a/2))^2 ≤ (1-z)/2 := by
    rw [mul_pow,sq_sqrt (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left loss hz.le,sq_nonneg (1-z)]
  have ht1 : T ≤ (1-l*t)*z + l*(z*√(k*a/2)) := by
    change T ≤ z*(1-l*b) at chord
    change t-√(k*a/2) ≤ b at repair
    linarith only [chord,mul_le_mul_of_nonneg_left repair (mul_nonneg hz.le hl)]
  have ht2 : T ≤ 1-l*t+l^2/6 := by
    linarith only [ht1, hq, sq_nonneg (l-3*(z*√(k*a/2))),
      mul_le_mul_of_nonneg_right hC (sub_nonneg.mpr hzu)]
  refine le_trans ?_ (add_one_le_exp _)
  change T ≤ -x*t+3*x^2/4+1
  linarith only [ht2, mul_le_mul_of_nonneg_right hxl ht.le,
    mul_le_mul_of_nonneg_right hts (sq_nonneg x), pow_le_pow_left₀ hl hlx 2, sq_nonneg x]


private theorem spectralEnergy {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) (lam : ι → ℝ)
    (v : ι → ℂ) :
    energyOn (U * diagonal (fun i => (lam i : ℂ)) * Uᴴ) v =
    ∑ i, lam i * ‖(Uᴴ *ᵥ v) i‖^2 := by
  unfold energyOn
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  have h : star v ᵥ* U = star (Uᴴ *ᵥ v) := by rw [star_mulVec,conjTranspose_conjTranspose]
  rw [h, dotProduct, Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [Pi.star_apply,mulVec_diagonal,mul_left_comm,Complex.re_ofReal_mul,Complex.sq_norm]
  rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]


private theorem gram {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) (v : ι → ℂ) :
    energyOn (Mᴴ * M) v = (star (M *ᵥ v) ⬝ᵥ (M *ᵥ v)).re := by
  unfold energyOn
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec]

private theorem expGram {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (ha : A.IsHermitian) (t : ℝ) :
    let F := NormedSpace.exp ((t : ℂ) • A)
    Fᴴ * F = NormedSpace.exp (((2*t : ℝ) : ℂ) • A) := by
  intro F
  have h : Fᴴ = F := by
    unfold F
    rw [← Matrix.exp_conjTranspose,conjTranspose_smul,ha.eq,Complex.star_def,Complex.conj_ofReal]
  rw [h]
  unfold F
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _),← add_smul]
  congr 2
  push_cast
  ring

private theorem spec {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (ha : A.PosSemidef) (t : ℝ) (v : ι → ℂ) :
    ∃ p f : ι → ℝ, (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ f i) ∧
      ((1 - A).PosSemidef → ∀ i, f i ≤ 1) ∧
      (star v ⬝ᵥ v).re = ∑ i, p i ∧ energyOn A v = ∑ i, f i * p i ∧
      energyOn (NormedSpace.exp ((t : ℂ) • A)) v = ∑ i, exp (t*f i) * p i := by
  let U : Matrix ι ι ℂ := ha.isHermitian.eigenvectorUnitary
  let f := ha.isHermitian.eigenvalues
  let D := diagonal (fun i => (f i : ℂ))
  have hu : Uᴴ * U = 1 := ha.isHermitian.eigenvectorUnitary.property.1
  have hu' : U * Uᴴ = 1 := ha.isHermitian.eigenvectorUnitary.property.2
  have hA : A = U * D * Uᴴ := ha.isHermitian.spectral_theorem
  refine ⟨fun i => ‖(Uᴴ *ᵥ v) i‖^2, f, fun _ => sq_nonneg _,ha.eigenvalues_nonneg,?_,?_,?_,?_⟩
  · intro hb i
    have hd := hb.conjTranspose_mul_mul_same U
    rw [hA,mul_sub,mul_one,sub_mul,hu,← mul_assoc,← mul_assoc,hu,one_mul,mul_assoc,hu,mul_one] at hd
    unfold D at hd
    rw [← diagonal_one,diagonal_sub,posSemidef_diagonal_iff] at hd
    simpa using (Complex.le_def.mp (hd i)).1
  · have e := spectralEnergy U (fun _ => 1) v
    simp only [Complex.ofReal_one,diagonal_one,mul_one,hu',one_mul] at e
    simpa [energyOn] using e
  · rw [hA]
    exact spectralEnergy U f v
  · have huU : IsUnit U := ⟨⟨U,Uᴴ,hu',hu⟩,rfl⟩
    have eq : NormedSpace.exp ((t : ℂ) • A) =
        U * diagonal (fun i => (exp (t*f i) : ℂ)) * Uᴴ := by
      rw [hA,← smul_mul_assoc, ← mul_smul_comm,← inv_eq_left_inv hu,
        Matrix.exp_conj _ _ huU, inv_eq_left_inv hu]
      unfold D
      rw [← diagonal_smul, Matrix.exp_diagonal]
      congr 3
      funext i
      simp [Pi.coe_exp,Complex.ofReal_exp,Complex.exp_eq_exp_ℂ]
    rw [eq]
    exact spectralEnergy U _ v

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
private theorem loss {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (ha : A.PosSemidef) (k : ℝ) (v : ι → ℂ) (hv : IsStateOn v) :
    let u := NormedSpace.exp (((-(k/2) : ℝ) : ℂ) • A) *ᵥ v
    k * energyOn A u ≤ 1 - (star u ⬝ᵥ u).re := by
  intro u
  let M := ((k/2 : ℝ) : ℂ) • A
  have he : NormedSpace.exp M *ᵥ u = v := by
    have hu : u = NormedSpace.exp (-M) *ᵥ v := by unfold u M; rw [Complex.ofReal_neg,neg_smul]
    rw [hu,mulVec_mulVec,← Matrix.exp_add_of_commute _ _ (Commute.refl M).neg_right,
      add_neg_cancel,NormedSpace.exp_zero,one_mulVec]
  have he' := gram (NormedSpace.exp M) u
  rw [he,show star v ⬝ᵥ v = 1 from hv,Complex.one_re] at he'
  unfold M at he'
  rw [expGram A ha.isHermitian (k/2),show 2*(k/2) = k by ring] at he'
  obtain ⟨p,f,hp,_,_,h0,h1,h2⟩ := spec A ha k u
  rw [h2] at he'
  rw [h0,h1,← he',mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  linarith only [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (k*f i)) (hp i)]

private theorem chord {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ)
    (hb : B.PosSemidef) (hc : (1-B).PosSemidef) (g : ℝ) (u : ι → ℂ) :
    let y := NormedSpace.exp (((-(g/8) : ℝ) : ℂ) • B) *ᵥ u
    (star y ⬝ᵥ y).re ≤ (star u ⬝ᵥ u).re - (1-exp (-(g/4))) * energyOn B u := by
  dsimp only
  rw [← gram,expGram B hb.isHermitian (-(g/8)),show 2 * -(g/8) = -(g/4) by ring]
  obtain ⟨p,f,hp,hf,hg,h0,h1,h2⟩ := spec B hb (-(g/4)) u
  rw [h2,h0,h1,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  have he := convexOn_exp.2 (Set.mem_univ (-(g/4))) (Set.mem_univ 0)
      (hf i) (sub_nonneg.mpr (hg hc i)) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at he
  rw [mul_comm (-(g/4))]
  linarith only [mul_le_mul_of_nonneg_right he (hp i)]

theorem S122 : QPCP.Statement.S122 := by
  intro ι _ _ A B g k ha hb hc hg hsmall hk h L v hv
  let u := NormedSpace.exp (((-(k/2) : ℝ) : ℂ) • A) *ᵥ v
  rw [gram]
  unfold L
  rw [← mulVec_mulVec]
  have hl : k * energyOn A u ≤ 1 - (star u ⬝ᵥ u).re := loss A ha k v hv
  have ht := chord B hb hc g u
  by_cases hu : u = 0
  · apply le_trans ht
    simp [hu,energyOn,(Real.exp_pos _).le]
  obtain ⟨w,hw,hz,he⟩ := normalizeVec u hu
  have hn : 0 ≤ energyOn A w := (Complex.le_def.mp (ha.dotProduct_mulVec_nonneg w)).1
  apply one_block g k _ _ _ _ hg hsmall hk hz hn _ (h w hw)
  · rw [he] at ht
    apply le_trans ht
    exact le_of_eq (by ring)
  · rw [he] at hl
    linarith only [hl]

end QPCP.Proof
