import QPCP.Statements

namespace QPCP.Proof

-- Adapted from Note379. Work in the coordinates Uᴴv to apply Bessel directly.
open Matrix Finset

/-- Fill the cheapest d slots first. This also works with repeated eigenvalues. -/
private theorem fill {N d : ℕ} (hd : d ≤ N) (eig p : ℕ → ℝ)
    (mono : Monotone eig) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (mass : ∑ i ∈ range N, p i = d) :
    ∑ i ∈ range d, eig i ≤ ∑ i ∈ range N, eig i*p i := by
  have low : ∑ i ∈ range d, (eig i - eig i*p i) ≤
      ∑ i ∈ range d, (eig d - eig d*p i) := by
    apply sum_le_sum
    intro i hi
    nlinarith only [mul_nonneg (sub_nonneg.mpr (mono (mem_range.mp hi).le))
      (sub_nonneg.mpr (hp i).2)]
  have high : ∑ i ∈ Ico d N, eig d*p i ≤ ∑ i ∈ Ico d N, eig i*p i :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (mono (mem_Ico.mp hi).1) (hp i).1
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at low
  rw [← mul_sum] at high
  rw [← sum_range_add_sum_Ico _ hd] at mass ⊢
  linarith only [low,high,congrArg (fun x => eig d * x) mass]

/-- Eigenbasis coordinates, indexed from zero. Extend the sorted spectrum
constantly beyond N. The trial assumption is its spectral energy formula. -/
private theorem trials {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : OrthonormalBasis (Fin N) ℂ E) (v : Fin d → E) (hv : Orthonormal ℂ v)
    (eig : ℕ → ℝ) (mono : Monotone eig) (hd : d ≤ N) (ε : ℝ)
    (htrial : ∀ j, ∑ i : Fin N, eig i.val * ‖inner ℂ (v j) (b i)‖^2 ≤ eig 0 + ε) :
    ∑ i ∈ range d, (eig i - eig 0) ≤ d * ε := by
  let p (i : ℕ) := if h : i < N then ∑ j, ‖inner ℂ (v j) (b ⟨i,h⟩)‖^2 else 0
  have pe (i : Fin N) : p i.val = ∑ j, ‖inner ℂ (v j) (b i)‖^2 := by simp [p]
  have hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := by
    intro i
    unfold p
    split
    next h =>
      refine ⟨by positivity, ?_⟩
      simpa only [b.orthonormal.1, one_pow] using
        (hv.sum_inner_products_le (s:=univ) (b ⟨i,h⟩))
    next => exact ⟨le_rfl, zero_le_one⟩
  have mass : ∑ i ∈ range N, p i = d := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [pe]
    rw [sum_comm]
    simp [b.sum_sq_norm_inner_left, hv.1]
  have high : ∑ i ∈ range N, eig i*p i ≤ d*(eig 0 + ε) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [pe,mul_sum]
    rw [sum_comm]
    simpa only [card_univ, Fintype.card_fin, nsmul_eq_mul] using sum_le_card_nsmul univ _ (eig 0 + ε) (fun j _ => htrial j)
  rw [sum_sub_distrib, sum_const, card_range,nsmul_eq_mul]
  linarith only [fill hd eig p mono hp mass, high]

private theorem each {d j : ℕ} (eig : ℕ → ℝ) (mono : Monotone eig) (ε : ℝ)
    (h : ∑ i ∈ range d, (eig i - eig 0) ≤ d*ε) (hj : j < d) :
    eig j ≤ eig 0 + d*ε/(d-j : ℕ) := by
  have low : 0 ≤ ∑ i ∈ range j, (eig i - eig 0) :=
    sum_nonneg fun i _ => sub_nonneg.mpr (mono (Nat.zero_le i))
  have tail : ∑ _i ∈ Ico j d, (eig j - eig 0) ≤ ∑ i ∈ Ico j d, (eig i - eig 0) :=
    sum_le_sum fun i hi => by linarith only [mono (mem_Ico.mp hi).1]
  rw [sum_const, Nat.card_Ico,nsmul_eq_mul] at tail
  rw [← sum_range_add_sum_Ico _ hj.le] at h
  rw [← sub_le_iff_le_add', le_div_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt hj : (0:ℝ) < (↑(d-j : ℕ):ℝ))]
  linarith

private theorem median {d : ℕ} (hd : 0 < d) (eig : ℕ → ℝ) (mono : Monotone eig) (ε : ℝ) (he : 0 ≤ ε)
    (h : ∑ i ∈ range d, (eig i - eig 0) ≤ d*ε) :
    eig ((d-1)/2) ≤ eig 0 + 2*ε := by
  refine (each eig mono ε h (by omega : (d-1)/2 < d)).trans (add_le_add le_rfl ?_)
  have pos : 0 < d-(d-1)/2 := by omega
  have bound : (d:ℝ) ≤ 2*↑(d-(d-1)/2 : ℕ) := by exact_mod_cast (by omega : d ≤ 2*(d-(d-1)/2))
  rw [div_le_iff₀ (by exact_mod_cast pos : (0:ℝ) < ↑(d-(d-1)/2 : ℕ))]
  nlinarith only [mul_le_mul_of_nonneg_right bound he]


private theorem trial_energy {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℝ)
    (v : Fin N → ℂ) :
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

theorem S125 : QPCP.Statement.S125 := by
  intro N d U lam E ε v hU hm hlo hmin hv H hen
  let w (j : Fin d) : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (Uᴴ *ᵥ v j)
  have hw : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro i j
    have hu : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    change star (Uᴴ *ᵥ v i) ⬝ᵥ (Uᴴ *ᵥ v j) = _
    rw [star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec,
      mulVec_mulVec,hu,one_mulVec,hv]
  have hd : d ≤ N := by simpa using hw.linearIndependent.fintype_card_le_finrank
  obtain ⟨k,hk⟩ := hmin
  let f (i : ℕ) : Fin N := ⟨min i (N-1),by have := k.isLt; omega⟩
  let e := fun i => lam (f i)
  have he : Monotone e := fun _ _ h => hm (show f _ ≤ f _ from min_le_min_right _ h)
  have e0 : e 0 = E := le_antisymm ((hm (show f 0 ≤ k by simp [f,Fin.le_def])).trans_eq hk) (hlo _)
  have ef (i : Fin N) : e i.val = lam i := by simp [e,f,min_eq_left (by omega : i.val ≤ N-1)]
  have low : ∑ i ∈ range d, (e i - e 0) ≤ d * ε := by
    apply trials (EuclideanSpace.basisFun (Fin N) ℂ) w hw e he hd ε
    intro j
    rw [e0]
    have hy := hen j
    unfold H at hy
    rw [trial_energy] at hy
    simpa [ef,w,EuclideanSpace.inner_single_right] using hy
  refine ⟨?_,?_,?_⟩
  · rw [sum_filter]
    have eq : (∑ i : Fin N, if i.val < d then lam i - E else 0) =
        ∑ i ∈ range N, if i < d then e i - e 0 else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp only [ef,e0]
    rw [eq,← sum_filter,show (range N).filter (· < d) = range d by
      ext i; simp; omega]
    exact low
  · intro j hj
    simpa only [ef,e0] using each e he ε low hj
  · intro j hpos hj
    have heps : 0 ≤ ε := nonneg_of_mul_nonneg_right
      ((sum_nonneg fun i _ => sub_nonneg.mpr (he (Nat.zero_le i))).trans low)
      (by exact_mod_cast hpos : (0:ℝ) < d)
    have h := median hpos e he ε heps low
    rwa [← hj,ef,e0] at h

end QPCP.Proof
