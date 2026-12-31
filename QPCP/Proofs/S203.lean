import QPCP.Statements

namespace QPCP.Proof

open Matrix Finset Equiv Function

-- Continuation 49, (12.4). Use ordered tuples for exterior coordinates.
-- Repetitions contribute zero, so the change-of-basis formula needs no
-- sorting or choices of orientation.
namespace S203Aux

private noncomputable def minor {H K : Type} {a : ℕ} (M : Matrix H K ℝ)
    (u : Fin a → H) (v : Fin a → K) := (M.submatrix u v).det

private noncomputable def weight {H K : Type} {a : ℕ} (B : Matrix H K ℝ)
    (I : Fin a → K) (u : Fin a → H) := ∏ i, B (u i) (I i)

private theorem transpose_minor {H K : Type} {a : ℕ} (M : Matrix H K ℝ)
    (I : Fin a → H) (J : Fin a → K) :
    minor Mᵀ J I = minor M I J := det_transpose (M.submatrix I J)

private theorem expand {H K : Type} {a : ℕ} (M : Matrix H K ℝ)
    (u : Fin a → H) (v : Fin a → K) :
    minor M u v = ∑ τ : Perm (Fin a), (Perm.sign τ : ℝ) * weight M (v ∘ τ) u := by
  rw [minor, ← det_transpose, det_apply']
  rfl

private theorem contract {H K L : Type} [Fintype H] {a : ℕ} (B : Matrix H K ℝ)
    (M : Matrix H L ℝ) (I : Fin a → K) (J : Fin a → L) :
    ∑ u : Fin a → H, weight B I u * minor M u J = minor (Bᵀ * M) I J := by
  simp_rw [expand, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  simp only [weight, Matrix.mul_apply, transpose_apply, Fintype.prod_sum, prod_mul_distrib]
  rw [Finset.mul_sum]
  exact sum_congr rfl fun u _ => mul_left_comm _ _ _

private theorem row_perm {H K : Type} {a : ℕ} (M : Matrix H K ℝ)
    (u : Fin a → H) (v : Fin a → K) (τ : Perm (Fin a)) :
    minor M (u ∘ τ) v = (Perm.sign τ : ℝ) * minor M u v :=
  det_permute τ (M.submatrix u v)

private theorem col_perm {H K : Type} {a : ℕ} (M : Matrix H K ℝ)
    (u : Fin a → H) (v : Fin a → K) (τ : Perm (Fin a)) :
    minor M u (v ∘ τ) = (Perm.sign τ : ℝ) * minor M u v :=
  det_permute' τ (M.submatrix u v)

private theorem repeated {H K : Type} {a : ℕ} (M : Matrix H K ℝ)
    (u : Fin a → H) (v : Fin a → K) (hu : ¬ Injective u) :
    minor M u v = 0 := by
  obtain ⟨i, j, he, hn⟩ := not_injective_iff.mp hu
  exact det_zero_of_row_eq hn (show M.submatrix u v i = M.submatrix u v j by
    ext k; simp [he])

private theorem centered {H K : Type} [Fintype H] {a : ℕ} (M : Matrix H K ℝ)
    (hz : ∀ k, ∑ h, M h k = 0) (u : Fin a → H) (v : Fin a → K) (i : Fin a) :
    ∑ z, minor M (update u i z) v = 0 := by
  have e (c : Fin a → K) (z : H) :
      weight M c (update u i z) = M z (c i) * ∏ j ∈ univ.erase i, M (u j) (c j) := by
    rw [weight, ← mul_prod_erase _ _ (mem_univ i), update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  simp_rw [expand, e]
  rw [sum_comm]
  exact sum_eq_zero fun τ _ => by rw [← Finset.mul_sum, ← Finset.sum_mul, hz, zero_mul, mul_zero]

-- Cauchy-Binet on ordered tuples, each orientation counted a! times.
private theorem trace_identity {H K : Type} [Fintype H] {a : ℕ} (B : Matrix H K ℝ)
    (J L : Fin a → K) :
    ∑ u : Fin a → H, minor B u J * minor B u L =
      (a.factorial : ℝ) * minor (Bᵀ * B) J L := by
  have e (τ : Perm (Fin a)) :
      (Perm.sign τ : ℝ) * (Perm.sign τ : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Perm.sign τ) with h | h <;> simp [h]
  simp_rw [expand B _ J, Finset.sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← Finset.mul_sum, contract, row_perm, ← mul_assoc, e, one_mul]
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private theorem delta {K : Type} [LinearOrder K] {a : ℕ}
    {I J : Fin a → K} (hi : StrictMono I) (hj : StrictMono J) :
    minor (1 : Matrix K K ℝ) I J = if I = J then 1 else 0 := by
  classical
  by_cases he : I = J
  · subst J
    rw [ite_eq_left rfl, minor, show (1 : Matrix K K ℝ).submatrix I I = 1 by
      ext i j; simp [Matrix.one_apply, hi.injective.eq_iff], det_one]
  rw [ite_eq_right he]
  have hn := mt (hi.range_inj_of_wellFoundedLT hj).mp he
  by_cases h : Set.range I ⊆ Set.range J
  · obtain ⟨_, ⟨j, rfl⟩, hx⟩ := Set.not_subset.mp (show ¬Set.range J ⊆ Set.range I from
      fun h' => hn (Set.Subset.antisymm h h'))
    exact det_eq_zero_of_column_eq_zero j fun i => by
      simp [show I i ≠ J j from fun e => hx ⟨i, e⟩]
  obtain ⟨_, ⟨i, rfl⟩, hx⟩ := Set.not_subset.mp h
  exact det_eq_zero_of_row_eq_zero i fun j => by
    simp [show I i ≠ J j from fun e => hx ⟨j, e.symm⟩]

-- The simultaneous permutation action is transitive on injections.
private theorem transitive {H : Type} [Fintype H] {a : ℕ} {u v : Fin a → H}
    (hu : Injective u) (hv : Injective v) : ∃ σ : Perm H, σ ∘ u = v := by
  classical
  let f := Function.extend u v id
  have hf (i) : f (u i) = v i := hu.extend_apply _ _ _
  have inj : Set.InjOn f (Set.range u) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [hf, hf] at h
    exact congrArg u (hv h)
  have m : Set.MapsTo f (Set.range u) (univ : Finset H) := fun _ _ => mem_univ _
  obtain ⟨g, hg⟩ := m.exists_equiv_extend_of_card_eq card_univ.symm inj
  let e : (univ : Finset H) ≃ H := Equiv.ofBijective Subtype.val
    ⟨Subtype.val_injective, fun x => ⟨⟨x, mem_univ x⟩, rfl⟩⟩
  exact ⟨g.trans e, funext fun i => (hg (u i) ⟨i, rfl⟩).trans (hf i)⟩

private theorem count {H : Type} [Fintype H] [DecidableEq H] {a : ℕ}
    (f : (Fin a → H) → ℝ) (c : ℝ)
    (h : ∀ u, Injective u → f u = c) (hz : ∀ u, ¬Injective u → f u = 0) :
    ∑ u, f u = ((Fintype.card H).descFactorial a : ℝ) * c := by
  classical
  have e : ∑ u, f u = ∑ u : Fin a ↪ H, c := by
    symm
    refine Fintype.sum_of_injective (fun u : Fin a ↪ H => ⇑u) (fun _ _ e => Embedding.ext (congrFun e))
      (fun _ => c) f ?_ (fun u => (h u u.injective).symm)
    exact fun u hu => hz u fun hi => hu ⟨⟨u, hi⟩, rfl⟩
  rw [e, sum_const, card_univ, Fintype.card_embedding_eq, Fintype.card_fin, nsmul_eq_mul]

-- A centered alternating array invariant under permutations fixing u
-- is determined by its values on tuples using only entries of u.
private theorem determined {H : Type} [Fintype H] [DecidableEq H] {a b : ℕ}
    (u : Fin a → H) (F : (Fin b → H) → ℝ)
    (inv : ∀ (σ : Perm H), σ ∘ u = u → ∀ v, F (σ ∘ v) = F v)
    (rep : ∀ v, ¬Injective v → F v = 0)
    (cen : ∀ v i, ∑ z, F (update v i z) = 0)
    (base : ∀ v, Injective v → Set.range v ⊆ Set.range u → F v = 0)
    (w : Fin b → H) : F w = 0 := by
  classical
  by_contra hn
  let bad (v : Fin b → H) := univ.filter fun i => v i ∉ Set.range u
  let S := univ.filter fun v => F v ≠ 0
  obtain ⟨v, hv, hm⟩ := S.exists_min_image (fun v => (bad v).card)
    ⟨w, mem_filter.mpr ⟨mem_univ _, hn⟩⟩
  have hne := (mem_filter.mp hv).2
  have hin : Injective v := Classical.byContradiction fun h => hne (rep v h)
  have ex : ∃ i, v i ∉ Set.range u := by
    by_contra! h
    refine hne (base v hin ?_)
    rintro _ ⟨i, rfl⟩
    exact h i
  obtain ⟨i, hi⟩ := ex
  have val (z : H) (h : F (update v i z) ≠ 0) : F (update v i z) = F v := by
    have hz : z ∉ Set.range u := by
      intro hz
      have sub : bad (update v i z) ⊂ bad v := by
        constructor
        · intro j hj
          obtain ⟨h₁, h₂⟩ := mem_filter.mp hj
          by_cases e : j = i
          · subst j; rw [update_self] at h₂; exact (h₂ hz).elim
          rw [update_of_ne e] at h₂
          exact mem_filter.mpr ⟨h₁, h₂⟩
        intro h'
        have ho := (mem_filter.mp (h' (mem_filter.mpr ⟨mem_univ i, hi⟩))).2
        rw [update_self] at ho
        exact ho hz
      exact (not_lt.mpr (hm _ (mem_filter.mpr ⟨mem_univ _, h⟩))) (card_lt_card sub)
    have inj : Injective (update v i z) := Classical.byContradiction fun e => h (rep _ e)
    have hu : swap (v i) z ∘ u = u := funext fun j =>
      swap_apply_of_ne_of_ne (fun e => hi ⟨j, e⟩) (fun e => hz ⟨j, e⟩)
    have he : swap (v i) z ∘ v = update v i z := by
      ext j
      by_cases hji : j = i
      · subst j; simp
      have e : v j ≠ z := fun e => hji (inj (by rw [update_of_ne hji, update_self, e]))
      rw [Function.comp_apply, update_of_ne hji, swap_apply_of_ne_of_ne (hin.ne hji) e]
    rw [← he, inv _ hu]
  let T := univ.filter fun z => F (update v i z) ≠ 0
  have ht : T.Nonempty := ⟨v i, mem_filter.mpr ⟨mem_univ _, by rwa [update_eq_self]⟩⟩
  have hsum : ∑ z ∈ T, F (update v i z) = 0 := by
    rw [sum_subset (filter_subset _ _) fun z hz hn' => by
      by_contra h; exact hn' (mem_filter.mpr ⟨hz, h⟩), cen]
  rw [sum_congr rfl (fun z hz => val z (mem_filter.mp hz).2), sum_const, nsmul_eq_mul] at hsum
  exact mul_ne_zero (Nat.cast_ne_zero.mpr ht.card_pos.ne') hne hsum

-- Centering is a rank-one correction. On an injective tuple of
-- length a, its principal minor is 1 - a/h.
private noncomputable def proj (H : Type) [Fintype H] [DecidableEq H] : Matrix H H ℝ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - (Fintype.card H : ℝ)⁻¹

private theorem proj_center {H : Type} [Fintype H] [DecidableEq H] [Nonempty H] (i : H) :
    ∑ j, proj H i j = 0 := by
  simp only [proj, of_apply, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_const,
    card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by positivity : (Fintype.card H : ℝ) ≠ 0),
    sub_self]

private theorem proj_mul {H K : Type} [Fintype H] [DecidableEq H] (B : Matrix H K ℝ)
    (hz : ∀ k, ∑ h, B h k = 0) : proj H * B = B := by
  ext i j
  simp [Matrix.mul_apply, proj, sub_mul, sum_sub_distrib, ← Finset.mul_sum, hz]

private theorem proj_diag {H : Type} [Fintype H] [DecidableEq H] {a : ℕ}
    {u : Fin a → H} (hu : Injective u) :
    minor (proj H) u u = 1 - (a : ℝ) * (Fintype.card H : ℝ)⁻¹ := by
  let A : Matrix (Fin a) Unit ℝ := Matrix.of fun _ _ => 1
  let D : Matrix Unit (Fin a) ℝ := Matrix.of fun _ _ => (Fintype.card H : ℝ)⁻¹
  have e : (proj H).submatrix u u = 1 - A * D := by
    ext i j
    simp [proj, hu.eq_iff, Matrix.one_apply, A, D, Matrix.mul_apply]
  rw [minor, e, det_one_sub_mul_comm, det_unique]
  simp [D, A, Matrix.mul_apply]

private theorem proj_trace {s a : ℕ} (ha : a ≤ s) :
    ∑ u : Fin a → Fin (s + 1), minor (proj _) u u =
      (a.factorial : ℝ) * (s.choose a : ℝ) := by
  rw [count _ _ (fun _ hu => proj_diag hu) (fun u h => repeated _ u _ h),
    Fintype.card_fin, ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]
  have e := congrArg ((↑) : ℕ → ℝ) (Nat.succ_descFactorial s a)
  rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_mul] at e
  have hn : (↑(s + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  linarith only [e]

private noncomputable def act {H K : Type} (B : Matrix H K ℝ) (σ : Perm H) :=
  Matrix.of fun i j => B (σ i) j

private noncomputable def kernel {H K : Type} [Fintype H] [DecidableEq H]
    {a b : ℕ} (B : Matrix H K ℝ) (J : Fin a → K) (L : Fin b → K)
    (u : Fin a → H) (v : Fin b → H) :=
  ∑ σ : Perm H, minor (act B σ) u J * minor (act B σ) v L

private theorem invariant {H K : Type} [Fintype H] [DecidableEq H] {a b : ℕ}
    (B : Matrix H K ℝ) (J : Fin a → K) (L : Fin b → K)
    (u : Fin a → H) (v : Fin b → H) (τ : Perm H) :
    kernel B J L (τ ∘ u) (τ ∘ v) = kernel B J L u v := by
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun _ => rfl

private theorem kernel_zero {H K : Type} [Fintype H] [DecidableEq H] {a b : ℕ}
    (B : Matrix H K ℝ) (J : Fin a → K) (L : Fin b → K)
    (u : Fin a → H) (v : Fin b → H) (hv : ¬Injective v) : kernel B J L u v = 0 := by
  simp only [kernel, repeated _ v _ hv, mul_zero, sum_const_zero]

private theorem kernel_center {H K : Type} [Fintype H] [DecidableEq H] {a b : ℕ}
    (B : Matrix H K ℝ) (hz : ∀ k, ∑ h, B h k = 0)
    (J : Fin a → K) (L : Fin b → K) (u : Fin a → H) (v : Fin b → H) (i : Fin b) :
    ∑ z, kernel B J L u (update v i z) = 0 := by
  unfold kernel
  rw [sum_comm]
  refine sum_eq_zero fun σ _ => ?_
  have hz' (k : K) : ∑ h, act B σ h k = 0 :=
    (Equiv.sum_comp σ (fun h => B h k)).trans (hz k)
  rw [← Finset.mul_sum, centered _ hz', mul_zero]

private theorem cover {H : Type} {a b : ℕ} {u : Fin a → H} {v : Fin b → H}
    (hv : Injective v) (h : Set.range v ⊆ Set.range u) :
    ∃ f : Fin b → Fin a, Injective f ∧ u ∘ f = v := by
  choose f hf using fun i => h (Set.mem_range_self i)
  have e : u ∘ f = v := funext hf
  exact ⟨f, Injective.of_comp (f := u) (e.symm ▸ hv), e⟩

private theorem different {H K : Type} [Fintype H] [DecidableEq H] {a b : ℕ}
    (B : Matrix H K ℝ) (hz : ∀ k, ∑ h, B h k = 0)
    (J : Fin a → K) (L : Fin b → K) (hab : a < b)
    (u : Fin a → H) (v : Fin b → H) : kernel B J L u v = 0 := by
  refine determined u (kernel B J L u) ?_ (kernel_zero B J L u)
    (kernel_center B hz J L u) ?_ v
  · intro σ h w
    simpa only [h] using invariant B J L u w σ
  intro w hw hs
  obtain ⟨f, hf, _⟩ := cover hw hs
  have := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin, Fintype.card_fin] at this
  exact (hab.not_ge this).elim

private theorem kernel_trace {H K : Type} [Fintype H] [DecidableEq H] {a : ℕ}
    (B : Matrix H K ℝ) (J L : Fin a → K) :
    ∑ u, kernel B J L u u =
      ((Fintype.card H).factorial : ℝ) * (a.factorial * minor (Bᵀ * B) J L) := by
  have h (σ : Perm H) : (act B σ)ᵀ * act B σ = Bᵀ * B := by
    ext i j
    exact Equiv.sum_comp σ (fun k => B k i * B k j)
  unfold kernel
  rw [sum_comm]
  simp_rw [trace_identity, h]
  rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]

private theorem diagonal {s a : ℕ} (B : Matrix (Fin (s + 1)) (Fin s) ℝ)
    (J L : Fin a → Fin s) (ha : a ≤ s) (u : Fin a → Fin (s + 1)) :
    kernel B J L u u =
      (((s + 1).factorial : ℝ) * minor (Bᵀ * B) J L / s.choose a) * minor (proj _) u u := by
  by_cases hu : Injective u
  swap
  · rw [kernel_zero _ _ _ _ u hu, repeated _ u _ hu, mul_zero]
  let c := ((s + 1).factorial : ℝ) * minor (Bᵀ * B) J L / s.choose a
  let f (v : Fin a → Fin (s + 1)) := kernel B J L v v - c * minor (proj _) v v
  have hc (v : Fin a → Fin (s + 1)) (hv : Injective v) : f v = f u := by
    obtain ⟨σ, e⟩ := transitive hu hv
    have h := invariant B J L u u σ
    rw [e] at h
    unfold f
    rw [h, proj_diag hv, proj_diag hu]
  have hs := count f (f u) hc (fun v hv => by
    unfold f
    rw [kernel_zero _ _ _ _ _ hv, repeated _ v _ hv, mul_zero, sub_zero])
  unfold f at hs
  rw [sum_sub_distrib, ← Finset.mul_sum, kernel_trace, proj_trace ha, Fintype.card_fin] at hs
  have z : ((s + 1).factorial : ℝ) * (a.factorial * minor (Bᵀ * B) J L) -
      c * (a.factorial * (s.choose a : ℝ)) = 0 := by
    have ht : (s.choose a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos ha).ne'
    unfold c
    field_simp
    ring
  rw [z] at hs
  have hn : ((s + 1).descFactorial a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (mt Nat.descFactorial_eq_zero_iff_lt.mp (by omega))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hs.symm).resolve_left hn)

-- Compare with the exterior power of the centering projection.
private theorem same {s a : ℕ} (B : Matrix (Fin (s + 1)) (Fin s) ℝ)
    (hz : ∀ k, ∑ h, B h k = 0) (J L : Fin a → Fin s) (ha : a ≤ s)
    (u v : Fin a → Fin (s + 1)) :
    kernel B J L u v =
      (((s + 1).factorial : ℝ) * minor (Bᵀ * B) J L / s.choose a) * minor (proj _) u v := by
  let c := ((s + 1).factorial : ℝ) * minor (Bᵀ * B) J L / s.choose a
  let P := proj (Fin (s + 1))
  have e (w : Fin a → Fin (s + 1)) : minor P u w = minor Pᵀ w u := (transpose_minor _ _ _).symm
  apply sub_eq_zero.mp
  refine determined u (fun w => kernel B J L u w - c * minor P u w) ?_ ?_ ?_ ?_ v
  · intro σ hu w
    have he := invariant B J L u w σ
    rw [hu] at he
    have hp : P.submatrix (σ ∘ u) (σ ∘ w) = P.submatrix u w := by
      ext i j
      simp [P, proj]
    rw [hu] at hp
    rw [he, minor, hp]
    rfl
  · intro w hw
    rw [kernel_zero _ _ _ _ _ hw, e, repeated _ _ _ hw, mul_zero, sub_zero]
  · intro w i
    have hp : ∀ k, ∑ h, Pᵀ h k = 0 := fun k => proj_center k
    simp_rw [e]
    rw [sum_sub_distrib, kernel_center _ hz, ← Finset.mul_sum, centered _ hp, mul_zero, sub_zero]
  intro w hw hs
  obtain ⟨f, hf, rfl⟩ := cover hw hs
  let σ : Perm (Fin a) := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  have hp : kernel B J L u (u ∘ σ) = (Perm.sign σ : ℝ) * kernel B J L u u := by
    rw [kernel, kernel, Finset.mul_sum]
    exact sum_congr rfl fun τ _ => by rw [row_perm, mul_left_comm]
  change kernel B J L u (u ∘ σ) - c * minor P u (u ∘ σ) = 0
  rw [hp, col_perm, diagonal B J L ha, mul_left_comm]
  exact sub_self _

private noncomputable def lift {H K : Type} [Fintype H] {a b : ℕ} (B : Matrix H K ℝ)
    (I : Fin a → K) (K' : Fin b → K) (F : (Fin a → H) → (Fin b → H) → ℝ) :=
  ∑ u, weight B I u * ∑ v, weight B K' v * F u v

private theorem lift_minor {H K : Type} [Fintype H] {a : ℕ}
    (B : Matrix H K ℝ) (I K' : Fin a → K) (P : Matrix H H ℝ) (c : ℝ) :
    lift B I K' (fun u v => c * minor P u v) = c * minor (Bᵀ * (P * B)) I K' := by
  have e (u : Fin a → H) :
      ∑ v, weight B K' v * (c * minor P u v) = c * minor (P * B) u K' := by
    rw [← transpose_minor (P * B), transpose_mul, ← contract, Finset.mul_sum]
    exact sum_congr rfl fun v _ => by rw [transpose_minor, mul_left_comm]
  unfold lift
  simp_rw [e]
  rw [← contract, Finset.mul_sum]
  exact sum_congr rfl fun u _ => mul_left_comm _ _ _

private theorem lift_kernel {H K : Type} [Fintype H] [DecidableEq H] {a b : ℕ}
    (B : Matrix H K ℝ) (I J : Fin a → K) (K' L : Fin b → K)
    (O : Perm H → Matrix K K ℝ)
    (ho : ∀ σ, O σ = Bᵀ * act B σ.symm) :
    ∑ σ, minor (O σ) I J * minor (O σ) K' L = lift B I K' (kernel B J L) := by
  symm
  unfold lift kernel
  simp only [Finset.mul_sum]
  conv_lhs =>
    enter [2, u]
    rw [sum_comm]
  rw [sum_comm]
  refine Fintype.sum_equiv (Equiv.inv (Perm H)) _ _ fun σ => ?_
  change _ = minor (O σ.symm) I J * minor (O σ.symm) K' L
  rw [ho, Equiv.symm_symm, ← contract, ← contract, Finset.sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun v _ => by ring

private theorem action {H K : Type} [Fintype H] [DecidableEq H] (B : Matrix H K ℝ)
    (σ : Perm H) :
    Bᵀ * (Matrix.of fun k k' => if σ k' = k then (1 : ℝ) else 0) * B = Bᵀ * act B σ.symm := by
  rw [Matrix.mul_assoc]
  congr 1
  ext i j
  simp [Matrix.mul_apply, ← σ.eq_symm_apply, act]

end S203Aux

open S203Aux

theorem S203 : QPCP.Statement.S203 := by
  intro s B hB hz O avg
  have ho : ∀ σ : Perm (Fin (s + 1)), O σ = Bᵀ * act B σ.symm := action B
  constructor
  · intro a I J K L hI hJ hK hL
    have ha : a ≤ s := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective I hI.injective
    have e := funext fun u => funext fun v => same B hz J L ha u v
    change (∑ σ, minor (O σ) I J * minor (O σ) K L) / ((s + 1).factorial : ℝ) = _
    rw [lift_kernel B I J K L O ho, e, lift_minor, proj_mul B hz, hB, delta hI hK, delta hJ hL]
    have hf : ((s + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    by_cases hi : I = K
    · by_cases hj : J = L
      · rw [ite_eq_left hi, ite_eq_left hj, ite_eq_left ⟨hi, hj⟩, mul_one, mul_one]
        rw [div_right_comm, div_self hf]
      simp [hj]
    simp [hi]
  intro a b I J K L _ _ _ _ hab
  have zero (u) (v) : kernel B J L u v = 0 := by
    rcases hab.lt_or_gt with h | h
    · exact different B hz J L h u v
    rw [show kernel B J L u v = kernel B L J v u from
      sum_congr rfl fun _ _ => mul_comm _ _]
    exact different B hz L J h v u
  change (∑ σ, minor (O σ) I J * minor (O σ) K L) / ((s + 1).factorial : ℝ) = 0
  rw [lift_kernel B I J K L O ho]
  simp only [lift, zero, mul_zero, sum_const_zero, zero_div]

end QPCP.Proof
