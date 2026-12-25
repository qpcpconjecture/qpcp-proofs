import QPCP.Statements

namespace QPCP.Proof

open scoped Classical ComplexOrder MatrixOrder
open Finset Module Submodule Matrix

-- Trial-span estimates adapted from Note381.
/-- Triangular pivots, indexed by distinct supports ordered by size. -/
private theorem independent {E : Type*} [AddCommGroup E] [Module ℂ E] {J : Type*} [Fintype J]
    (v : J → E) (coord : J → E →ₗ[ℂ] ℂ) (size : J → ℕ)
    (pivot : ∀ j, coord j (v j) ≠ 0)
    (tri : ∀ j k, j ≠ k → size j ≤ size k → coord j (v k) = 0) :
    LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hi
  obtain ⟨j,hj,least⟩ := exists_min_image (univ.filter (fun k => g k ≠ 0)) size
    ⟨i,by simp [hi]⟩
  have h := congrArg (coord j) hg
  rw [map_sum,map_zero,sum_eq_single j] at h
  · rw [map_smul, smul_eq_mul] at h
    exact mul_ne_zero (mem_filter.mp hj).2 (pivot j) h
  · intro k _ hk
    by_cases h0 : g k = 0
    · simp [h0]
    · simp [tri j k hk.symm (least k (by simp [h0]))]
  · simp

/-- Bessel limits the total price paid by orthonormal trials against
a row which vanishes on K and is contractive on its complement. -/
private theorem row_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : Submodule ℂ E) (A : E →ₗ[ℂ] H)
    (kill : ∀ x ∈ K, A x = 0) (contract : ∀ x, ‖A x‖ ≤ ‖x‖)
    {L : Type*} [Fintype L] (v : L → E) (hv : Orthonormal ℂ v) :
    ∑ j, ‖A (v j)‖^2 ≤ (finrank ℂ Kᗮ : ℝ) := by
  let W := Kᗮ
  let b := stdOrthonormalBasis ℂ W
  have point (x : E) : ‖A x‖^2 ≤
      ∑ i, ‖inner ℂ x ((b i : W) : E)‖^2 := by
    have ht := contract (W.starProjection x)
    have he : A (W.starProjection x) = A x := by
      unfold W
      rw [starProjection_orthogonal_val,map_sub,kill _ (K.starProjection_apply_mem x),sub_zero]
    rw [he] at ht
    have eq := b.sum_sq_norm_inner_left (W.orthogonalProjectionOnto x)
    simp_rw [inner_orthogonalProjectionOnto_eq_of_mem_right] at eq
    rw [eq]
    exact pow_le_pow_left₀ (norm_nonneg _) ht 2
  refine (sum_le_sum (fun j _ => point (v j))).trans ?_
  rw [sum_comm]
  have hh (i : Fin (finrank ℂ W)) : (∑ j, ‖inner ℂ (v j) (b i : E)‖^2) ≤ 1 := by
    have hb : ‖(b i : E)‖ = 1 := b.orthonormal.1 i
    simpa only [hb,one_pow] using hv.sum_inner_products_le (s:=univ) (b i : E)
  simpa using (sum_le_sum (s:=univ) (fun i _ => hh i))

/-- Work on the trial span E. A_i is a square root of the good effect
restricted to E, with output still in the ambient space. Q is the map
from E to the protected space, of dimension D. -/
private theorem dimension {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {I J : Type*} [Fintype I] [Fintype J] {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (v : J → E) (ind : LinearIndependent ℂ v) (dim : finrank ℂ E = Fintype.card J)
    (Q : E →ₗ[ℂ] F) (A : I → E →ₗ[ℂ] H) (w : I → ℝ) (touch : I → J → Prop)
    (pos : ∀ i, 0 ≤ w i) (contract : ∀ i x, ‖A i x‖ ≤ ‖x‖)
    (kill : ∀ i j, ¬touch i j → A i (v j) = 0)
    (h d : ℝ) (hd : d < h)
    (lower : ∀ x, Q x = 0 → (h-d)*‖x‖^2 ≤ ∑ i, w i*‖A i x‖^2) :
    (Fintype.card J : ℝ) - (∑ j, ∑ i, if touch i j then w i else 0)/(h-d) ≤
    finrank ℂ F := by
  let b := stdOrthonormalBasis ℂ Q.ker
  let u := Q.ker.subtypeₗᵢ ∘ b
  have hu : Orthonormal ℂ u := b.orthonormal.comp_linearIsometry _
  have single (i : I) : w i*(∑ j, ‖A i (u j)‖^2) ≤
      ∑ j, if touch i j then w i else 0 := by
    let K := (A i).ker
    let miss := {j : J // ¬touch i j}
    have hm : Fintype.card miss ≤ finrank ℂ K := by
      let f : miss → J := Subtype.val
      rw [← finrank_span_eq_card (ind.comp f Subtype.val_injective)]
      apply Submodule.finrank_mono
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      exact kill i k.val k.property
    have bound : finrank ℂ Kᗮ ≤ Fintype.card {j : J // touch i j} := by
      have he := K.finrank_add_finrank_orthogonal
      have e : Fintype.card miss = Fintype.card J - Fintype.card {j : J // touch i j} :=
        Fintype.card_subtype_compl (touch i)
      omega
    have hrow := row_bound K (A i) (fun _ hx => hx) (contract i) u hu
    rw [← sum_filter,sum_const,nsmul_eq_mul,← Fintype.card_subtype,mul_comm _ (w i)]
    exact mul_le_mul_of_nonneg_left (hrow.trans (by exact_mod_cast bound)) (pos i)
  have lowerSum (j : Fin (finrank ℂ Q.ker)) : h-d ≤ ∑ i, w i*‖A i (u j)‖^2 := by
    have h0 : Q (u j) = 0 := (b j).property
    simpa only [hu.1, one_pow,mul_one] using lower (u j) h0
  have hsum := sum_le_sum (s:=univ) (fun j _ => lowerSum j)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm] at hsum
  simp_rw [← mul_sum] at hsum
  have top := hsum.trans (sum_le_sum fun i _ => single i)
  rw [sum_comm] at top
  have dk : (Fintype.card J : ℝ) ≤ (finrank ℂ F:ℝ) + finrank ℂ Q.ker := by
    have e := Q.finrank_range_add_finrank_ker
    have er := Q.range.finrank_le
    exact_mod_cast (by omega : Fintype.card J ≤ finrank ℂ F + finrank ℂ Q.ker)
  rw [sub_le_comm,le_div_iff₀ (sub_pos.mpr hd)]
  linarith only [top,mul_le_mul_of_nonneg_right dk (sub_pos.mpr hd).le]


private def toggle {n : ℕ} (S : Finset (Fin n)) (x : Config n) : Config n :=
  fun i => if i ∈ S then (x i).rev else x i

private theorem toggle_twice {n : ℕ} (S : Finset (Fin n)) (x : Config n) :
    toggle S (toggle S x) = x := by
  funext i
  by_cases hi : i ∈ S <;> simp [toggle,hi]

private noncomputable def raise {n : ℕ} (z : Config n) (ψ : Config n → ℂ)
    (S : Finset (Fin n)) (x : Config n) : ℂ :=
  if ∀ i ∈ S, x i ≠ z i then ψ (toggle S x) else 0

private theorem trials {n : ℕ} (z : Config n) (ψ : Config n → ℂ) (hz : ψ z ≠ 0)
    (fam : Finset (Finset (Fin n))) :
    LinearIndependent ℂ (fun S : ↥fam => raise z ψ S.val) := by
  apply independent _ (fun S => LinearMap.proj (toggle S.val z)) (fun S => S.val.card)
  · intro S
    have h : ∀ i ∈ S.val, toggle S.val z i ≠ z i := by
      intro i hi
      simp only [toggle,ite_eq_left hi]
      generalize z i = a
      fin_cases a <;> decide
    change raise z ψ S.val (toggle S.val z) ≠ 0
    rw [raise,ite_eq_left h,toggle_twice]
    exact hz
  · intro S T ne le
    change raise z ψ T.val (toggle S.val z) = 0
    apply ite_eq_right
    intro h
    have sub : T.val ⊆ S.val := by
      intro i hi
      by_contra hn
      exact h i hi (by simp [toggle,hn])
    exact ne (Subtype.ext (eq_of_subset_of_card_le sub le).symm)

-- A row disjoint from S commutes with raising the bits of S relative to z.
private theorem commuteRaise {n : ℕ} {T S : Finset (Fin n)} {M : Op n}
    (hm : ActsOn T M) (hs : ¬ (T ∩ S).Nonempty) (z : Config n)
    (ψ : Config n → ℂ) (hk : M *ᵥ ψ = 0) : M *ᵥ raise z ψ S = 0 := by
  obtain ⟨a,ha⟩ := hm
  have dis (i : Fin n) (ht : i ∈ T) (hi : i ∈ S) := hs ⟨i,mem_inter.mpr ⟨ht,hi⟩⟩
  have restrictEq (x : Config n) : restrict T (toggle S x) = restrict T x := by
    funext i
    exact ite_eq_right (dis i.val i.property)
  let e : Equiv.Perm (Config n) := ⟨toggle S,toggle S,toggle_twice S,toggle_twice S⟩
  funext x
  let p := ∀ i ∈ S, x i ≠ z i
  have eq (y : Config n) :
      M x y * raise z ψ S y = if p then M (toggle S x) (toggle S y) * ψ (toggle S y) else 0 := by
    have off : AgreeOff T (toggle S x) (toggle S y) ↔ AgreeOff T x y := by
      constructor
      · intro h i hi
        have he := h i hi
        by_cases hS : i ∈ S
        · simpa [toggle,hS] using congrArg Fin.rev he
        · simpa [toggle,hS] using he
      · intro h i hi
        simp [toggle,h i hi]
    by_cases h : AgreeOff T x y
    · have hxy (i : Fin n) (hi : i ∈ S) := h i (fun ht => dis i ht hi)
      have hy : (∀ i ∈ S, y i ≠ z i) ↔ p := by
        unfold p
        exact ⟨fun H i hi => by rw [hxy i hi]; exact H i hi,
               fun H i hi => by rw [← hxy i hi]; exact H i hi⟩
      rw [raise, (ha x y).1 h, (ha _ _).1 (off.mpr h), restrictEq, restrictEq]
      by_cases hp : p
      · rw [ite_eq_left hp,ite_eq_left (hy.mpr hp)]
      · rw [ite_eq_right hp,ite_eq_right (mt hy.mp hp),mul_zero]
    · rw [(ha x y).2 h,(ha _ _).2 (mt off.mp h),zero_mul,zero_mul,ite_self]
  change ∑ y, M x y * raise z ψ S y = 0
  simp_rw [eq]
  rw [← ite_sum_zero]
  have hh := Equiv.sum_comp e (fun y => M (toggle S x) y * ψ y)
  change (∑ y, M (toggle S x) (toggle S y) * ψ (toggle S y)) = (M *ᵥ ψ) (toggle S x) at hh
  rw [hh,hk]
  simp

private theorem massSq {ι : Type} [Fintype ι] (x : ι → ℂ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖^2 = (star x ⬝ᵥ x).re := by
  rw [EuclideanSpace.norm_sq_eq,dotProduct,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  simp only [Pi.star_apply,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

private theorem factor {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hm : M.PosSemidef) : ∃ R : Matrix ι ι ℂ, Rᴴ * R = M := by
  refine ⟨CFC.sqrt M,?_⟩
  rw [(nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq,
    CFC.sqrt_mul_sqrt_self M (nonneg_iff_posSemidef.mpr hm)]

private theorem gramEq {ι : Type} [Fintype ι] (R : Matrix ι ι ℂ) (x : ι → ℂ) :
    ‖(WithLp.toLp 2 (R *ᵥ x) : EuclideanSpace ℂ ι)‖^2 = energyOn (Rᴴ * R) x := by
  rw [massSq,star_mulVec,← dotProduct_mulVec,mulVec_mulVec]
  rfl

private theorem lowerEnergy {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (hs : Fin m → Matrix ι ι ℂ) (w : Fin m → ℝ)
    (Q : Matrix ι ι ℂ) (η : ℝ) (hQ : IsStarProjection Q)
    (h : ((1-Q) * (∑ i, (w i : ℂ) • hs i) * (1-Q) - (η : ℂ) • (1-Q)).PosSemidef)
    (x : ι → ℂ) (hx : Q *ᵥ x = 0) :
    η * (star x ⬝ᵥ x).re ≤ ∑ i, w i * energyOn (hs i) x := by
  have ex : (1-Q) *ᵥ x = x := by rw [sub_mulVec,one_mulVec,hx,sub_zero]
  have ex' : star x ᵥ* (1-Q) = star x := by
    have hq : Qᴴ = Q := hQ.isSelfAdjoint
    have e := congrArg star ex
    rwa [star_mulVec,conjTranspose_sub,conjTranspose_one,hq] at e
  have hp := (Complex.le_def.mp (h.dotProduct_mulVec_nonneg x)).1
  rw [sub_mulVec,← mulVec_mulVec,ex,← mulVec_mulVec,smul_mulVec,ex,dotProduct_sub,
    dotProduct_mulVec,ex',dotProduct_smul,smul_eq_mul,Complex.sub_re,Complex.re_ofReal_mul,
    sum_mulVec,dotProduct_sum,Complex.re_sum,Complex.zero_re,sub_nonneg] at hp
  simpa only [smul_mulVec,dotProduct_smul,smul_eq_mul,Complex.re_ofReal_mul,energyOn] using hp

private theorem spanBound {E H F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    {I J : Type} [Fintype I] [Fintype J]
    (t : J → E) (ht : LinearIndependent ℂ t)
    (q : E →ₗ[ℂ] F) (A : I → E →ₗ[ℂ] H) (w : I → ℝ) (touch : I → J → Prop)
    (hw : ∀ i, 0 ≤ w i) (contr : ∀ i x, ‖A i x‖ ≤ ‖x‖)
    (kill : ∀ i j, ¬touch i j → A i (t j) = 0)
    (η : ℝ) (hp : 0 < η)
    (lower : ∀ x, q x = 0 → (η-0)*‖x‖^2 ≤ ∑ i, w i*‖A i x‖^2) :
    (Fintype.card J : ℝ) - (∑ j, ∑ i, if touch i j then w i else 0) / η ≤ (finrank ℂ F : ℝ) := by
  let K := Submodule.span ℂ (Set.range t)
  let u (j : J) : K := ⟨t j,subset_span (Set.mem_range_self j)⟩
  have hu : LinearIndependent ℂ u := LinearIndependent.of_comp K.subtype ht
  have dim : finrank ℂ K = Fintype.card J := finrank_span_eq_card ht
  simpa only [sub_zero] using dimension u hu dim (q.comp K.subtype) (fun i => (A i).comp K.subtype)
    w touch hw (fun i x => contr i x.val) kill η 0 hp (fun x hx => lower x.val hx)

private theorem matrixBound {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {J : Type} [Fintype J]
    (hs : Fin m → Matrix ι ι ℂ) (w : Fin m → ℝ) (Q : Matrix ι ι ℂ) (η : ℝ)
    (pos : ∀ i, (hs i).PosSemidef) (upper : ∀ i, (1-hs i).PosSemidef)
    (hw : ∀ i, 0 ≤ w i) (hQ : IsStarProjection Q)
    (hfloor : ((1-Q) * (∑ i, (w i : ℂ) • hs i) * (1-Q) - (η : ℂ) • (1-Q)).PosSemidef)
    (hp : 0 < η) (touch : Fin m → J → Prop)
    (X : J → ι → ℂ) (hX : LinearIndependent ℂ X)
    (hk : ∀ i j, ¬touch i j → hs i *ᵥ X j = 0) :
    (Fintype.card J : ℝ) - (∑ j, ∑ i, if touch i j then w i else 0) / η ≤ (Q.rank : ℝ) := by
  let t (j : J) : EuclideanSpace ℂ (ι) := WithLp.toLp 2 (X j)
  let L := (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toLinearMap
  have ht : LinearIndependent ℂ t := LinearIndependent.of_comp L hX
  let q := Q.mulVecLin.rangeRestrict.comp L
  choose R hR using fun i => factor (pos i)
  let A (i : Fin m) : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ (ι) :=
    (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap.comp ((R i).mulVecLin.comp L)
  have energyEq (i : Fin m) (x : EuclideanSpace ℂ ι) : ‖A i x‖^2 = energyOn (hs i) (L x) := by
    have h := gramEq (R i) (L x)
    rw [hR] at h
    exact h
  have normEq (x : EuclideanSpace ℂ ι) : ‖x‖^2 = (star (L x) ⬝ᵥ L x).re := massSq (L x)
  have contr (i : Fin m) (x : EuclideanSpace ℂ ι) : ‖A i x‖ ≤ ‖x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [energyEq,normEq]
    have h := (Complex.le_def.mp ((upper i).dotProduct_mulVec_nonneg (L x))).1
    rwa [sub_mulVec,one_mulVec,dotProduct_sub,Complex.sub_re,Complex.zero_re,sub_nonneg] at h
  have kill (i : Fin m) (j : J) (h : ¬touch i j) : A i (t j) = 0 := by
    have e : hs i *ᵥ (L (t j)) = 0 := hk i j h
    have h0 := energyEq i (t j)
    rw [energyOn,e,dotProduct_zero,Complex.zero_re] at h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have lower (x : EuclideanSpace ℂ ι) (hx : q x = 0) : (η-0)*‖x‖^2 ≤ ∑ i, w i*‖A i x‖^2 := by
    have e : Q *ᵥ (L x) = 0 := congrArg Subtype.val hx
    simp_rw [energyEq,sub_zero,normEq]
    exact lowerEnergy hs w Q η hQ hfloor (L x) e
  exact spanBound t ht q A w touch hw contr kill η hp lower

theorem S124 : QPCP.Statement.S124 := by
  intro n m hs supp w bad ψ Q η v fam act pos upper hw _ hψ hk d B cost hQ hfloor hv hη hc
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hψ
  let touch (i : Fin m) (j : ↥fam) := i ∈ bad ∨ (supp i ∩ j.val).Nonempty
  have hd : 0 ≤ d := sum_nonneg (fun i _ => hw i)
  have hp : 0 < η := by linarith
  have h := matrixBound hs w Q η pos upper hw hQ hfloor hp touch _ (trials z ψ hz fam)
    (fun i j h => commuteRaise (act i) (not_or.mp h).2 z ψ (hk i (not_or.mp h).1))
  have price (j : ↥fam) : (∑ i, @ite ℝ (touch i j) (Classical.propDecidable _) (w i) 0) ≤ d + v := by
    refine le_trans (b := d + cost j.val) ?_ (add_le_add le_rfl (hc _ j.property))
    unfold d cost
    have eq : (∑ i, @ite ℝ (touch i j) (Classical.propDecidable _) (w i) 0) =
        ∑ i, if touch i j then w i else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases h : touch i j <;> simp [h]
    rw [eq,← sum_filter,← sum_union (by
      exact disjoint_left.mpr (fun i hi hj => (mem_filter.mp hj).2.1 hi))]
    apply le_of_eq
    congr 1
    ext i
    simp [touch]
    tauto
  have hsum := sum_le_card_nsmul univ _ (d+v) (fun j _ => price j)
  rw [card_univ,nsmul_eq_mul] at hsum
  rw [← Fintype.card_coe]
  exact le_trans (by
    rw [sub_mul,one_mul,div_mul_eq_mul_div,mul_comm (d+v)]
    exact sub_le_sub_left (div_le_div_of_nonneg_right hsum hp.le) _) h

end QPCP.Proof
