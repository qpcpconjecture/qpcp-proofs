import QPCP.Statements

namespace QPCP.Proof

open Finset Module
open scoped Pointwise

-- Continuation 34, Lemma 12.6. Work in the algebra of functions on a
-- minimal block. A factor acts by pointwise multiplication. If the rank
-- does not grow, interpolation splits the original relation on its fibers.
namespace S199Aux

private def kills {I : Type} (b : I → ℂ) (U : Submodule ℂ (I → ℂ)) (C : Finset I) :=
  ∀ y ∈ U, ∑ i ∈ C, b i * y i = 0

private theorem fiber {I : Type} [Fintype I] {U : Submodule ℂ (I → ℂ)}
    {b x : I → ℂ} (h : kills b U univ) (hs : ∀ y ∈ U, x * y ∈ U) (a : ℂ) :
    kills b U (univ.filter fun i => x i = a) := by
  classical
  let F := (univ.image x).erase a
  let p (z : ℂ) := ∏ c ∈ F, (z - c)
  have hp : p a ≠ 0 := prod_ne_zero_iff.mpr fun c hc =>
    sub_ne_zero.mpr (mem_erase.mp hc).1.symm
  have hz (i : I) (hi : x i ≠ a) : p (x i) = 0 :=
    prod_eq_zero (mem_erase.mpr ⟨hi, mem_image_of_mem x (mem_univ i)⟩) (sub_self _)
  intro y hy
  have hm (S : Finset ℂ) : (fun i => (∏ c ∈ S, (x i - c)) * y i) ∈ U := by
    induction S using Finset.induction_on with
    | empty => simpa using hy
    | insert c S hc ih =>
      have e := U.sub_mem (hs _ ih) (U.smul_mem c ih)
      simp only [prod_insert hc, sub_mul, mul_assoc]
      exact e
  have e := h _ (hm F)
  apply (mul_eq_zero.mp ?_).resolve_left hp
  rw [← e, sum_filter, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change p a * (if x i = a then b i * y i else 0) = b i * (p (x i) * y i)
  by_cases hi : x i = a
  · rw [ite_eq_left hi, hi, mul_left_comm]
  rw [ite_eq_right hi, hz i hi, zero_mul, mul_zero, mul_zero]

private theorem full_one {I J : Type} (V : J → Submodule ℂ (I → ℂ))
    (ho : ∀ j, (1 : I → ℂ) ∈ V j) (S : Finset J) :
    (1 : I → ℂ) ∈ ∏ j ∈ S, V j := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [prod_empty]; exact Submodule.one_le.mp le_rfl
  | insert j S hj ih =>
    rw [prod_insert hj]
    simpa only [one_mul] using Submodule.mul_mem_mul (ho j) ih

-- A nonscalar factor preserving a prefix also preserves the whole
-- product space. The fiber lemma would then give a smaller zero subsum.
private theorem growth {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    (V : J → Submodule ℂ (I → ℂ)) (ho : ∀ j, (1 : I → ℂ) ∈ V j)
    (T : Finset J) (b : I → ℂ) (hb : ∀ i, b i ≠ 0)
    (h : kills b (∏ j, V j) univ)
    (hmin : ∀ C : Finset I, C.Nonempty → kills b (∏ j, V j) C → C = univ)
    (ht : ∀ j ∈ T, ∃ x ∈ V j, ∃ i k, x i ≠ x k) :
    T.card + 2 ≤ Fintype.card I := by
  classical
  let U (S : Finset J) := ∏ j ∈ S, V j
  have inc (S : Finset J) (j : J) (hj : j ∉ S)
      (hn : ∃ x ∈ V j, ∃ i k, x i ≠ x k) : U S < U (insert j S) := by
    have e : U (insert j S) = V j * U S := prod_insert hj
    rw [e]
    refine lt_of_le_of_ne (fun y hy => ?_) fun he => ?_
    · simpa only [one_mul] using Submodule.mul_mem_mul (ho j) hy
    obtain ⟨x, hx, i, k, hik⟩ := hn
    have eq : V j * U univ = U univ := by
      have e' : U (univ \ S) * U S = U univ := prod_sdiff (subset_univ S)
      rw [← e', mul_left_comm, ← he]
    have hs (y : I → ℂ) (hy : y ∈ U univ) : x * y ∈ U univ :=
      eq ▸ Submodule.mul_mem_mul hx hy
    have same := hmin (univ.filter fun k => x k = x i)
      ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩ (fiber h hs (x i))
    exact hik (mem_filter.mp (same.symm ▸ mem_univ k)).2.symm
  have lower : T.card + 1 ≤ finrank ℂ (U T) := by
    induction T using Finset.induction_on with
    | empty =>
      rw [card_empty, zero_add]
      exact Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨1, full_one V ho _⟩, fun e => one_ne_zero (congrArg Subtype.val e)⟩
    | insert j S hj ih =>
      have hl := ih (fun k hk => ht k (mem_insert_of_mem hk))
      have he := Submodule.finrank_lt_finrank_of_lt (inc S j hj (ht j (mem_insert_self _ _)))
      rw [card_insert_of_notMem hj]
      omega
  have sub : U T ≤ U univ := by
    intro y hy
    have e : U (univ \ T) * U T = U univ := prod_sdiff (subset_univ T)
    rw [← e]
    simpa only [one_mul] using Submodule.mul_mem_mul (full_one V ho (univ \ T)) hy
  have proper : U univ ≠ ⊤ := by
    intro he
    obtain ⟨i⟩ := ‹Nonempty I›
    have hz := h (Pi.single i 1) (show Pi.single i 1 ∈ U univ by rw [he]; exact Submodule.mem_top)
    simp [Pi.single_apply, hb i] at hz
  have upper := Submodule.finrank_lt proper
  rw [Module.finrank_pi] at upper
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (lower.trans (Submodule.finrank_mono sub)) upper)

-- Normalize columns so their span contains 1. The common denominator
-- avoids the finitely many evaluation hyperplanes.
private theorem normalize {I D : Type} [Fintype I] (v : I → D → ℂ)
    (hv : ∀ i, v i ≠ 0) :
    ∃ f : I → ℂ, (∀ i, f i ≠ 0) ∧
      (1 : I → ℂ) ∈ Submodule.span ℂ (Set.range fun d i => (f i)⁻¹ * v i d) := by
  let W := Submodule.span ℂ (Set.range fun d i => v i d)
  have h (i : I) : ∃ y ∈ W, (LinearMap.proj i : (I → ℂ) →ₗ[ℂ] ℂ) y ≠ 0 := by
    obtain ⟨d, hd⟩ := Function.ne_iff.mp (hv i)
    exact ⟨_, Submodule.subset_span ⟨d, rfl⟩, hd⟩
  obtain ⟨f, hf, hn⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists W _ h
  change ∀ i, f i ≠ 0 at hn
  refine ⟨f, hn, ?_⟩
  let L := LinearMap.mul ℂ (I → ℂ) (f⁻¹)
  let V := Submodule.span ℂ (Set.range fun d i => (f i)⁻¹ * v i d)
  have he : W ≤ V.comap L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨d, rfl⟩
    exact Submodule.subset_span (s := Set.range fun d i => (f i)⁻¹ * v i d) ⟨d, rfl⟩
  have h1 : L f = 1 := funext fun i => inv_mul_cancel₀ (hn i)
  exact h1 ▸ (show L f ∈ V from he hf)

private theorem kills_iff {I J : Type} [Fintype J] {D : J → Type}
    (g : (j : J) → D j → I → ℂ) (b : I → ℂ) (C : Finset I) :
    kills b (∏ j, Submodule.span ℂ (Set.range (g j))) C ↔
      ∀ x : (j : J) → D j, ∑ i ∈ C, b i * ∏ j, g j (x j) i = 0 := by
  rw [Submodule.prod_span]
  constructor
  · intro h x
    have he : (∏ j, g j (x j)) ∈ ∏ j, Set.range (g j) :=
      (Set.mem_fintype_prod _ _).mpr ⟨fun j => g j (x j), fun j => ⟨x j, rfl⟩, rfl⟩
    simpa only [Finset.prod_apply] using h _ (Submodule.subset_span he)
  intro h y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, hz, rfl⟩ := (Set.mem_fintype_prod _ _).mp hy
    choose x hx using hz
    rw [← funext hx]
    simpa only [Finset.prod_apply] using h x
  | zero => simp
  | add x y _ _ hx hy => simp only [Pi.add_apply, mul_add, sum_add_distrib, hx, hy, add_zero]
  | smul a x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (b _) a, ← Finset.mul_sum, hx, mul_zero]

-- Scale the coefficients by the denominators. The equivalence below
-- holds on every subset, so splitting never changes the original weights.
private theorem minimal {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {D : J → Type} (v : I → (j : J) → D j → ℂ) (a : I → ℂ)
    (hv : ∀ i j, v i j ≠ 0) (ha : ∀ i, a i ≠ 0)
    (R : Finset I → Prop)
    (hr : ∀ C, R C ↔ ∀ x : (j : J) → D j, ∑ i ∈ C, a i * ∏ j, v i j (x j) = 0)
    (hu : R univ) (hm : ∀ C : Finset I, C.Nonempty → R C → C = univ)
    (T : Finset J) (ht : ∀ j ∈ T, ∃ i k, ¬ ∃ c : ℂ, v k j = c • v i j) :
    T.card + 2 ≤ Fintype.card I := by
  choose f hn ho using fun j => normalize (fun i => v i j) (fun i => hv i j)
  let g (j : J) (x : D j) (i : I) := (f j i)⁻¹ * v i j x
  let V (j : J) := Submodule.span ℂ (Set.range (g j))
  let b (i : I) := a i * ∏ j, f j i
  have hb (i : I) : b i ≠ 0 := mul_ne_zero (ha i) (prod_ne_zero_iff.mpr fun j _ => hn j i)
  have eq (C : Finset I) : kills b (∏ j, V j) C ↔ R C := by
    rw [kills_iff g b C, hr]
    have e (x : (j : J) → D j) (i : I) :
        b i * ∏ j, g j (x j) i = a i * ∏ j, v i j (x j) := by
      unfold b
      rw [mul_assoc, ← prod_mul_distrib]
      congr 1
      refine prod_congr rfl fun j _ => ?_
      unfold g
      rw [mul_inv_cancel_left₀ (hn j i)]
    simp_rw [e]
  refine growth V ho T b hb ((eq _).mpr hu) (fun C hc hr => hm C hc ((eq C).mp hr)) ?_
  intro j hj
  obtain ⟨i, k, hik⟩ := ht j hj
  by_contra! h
  apply hik
  refine ⟨f j k * (f j i)⁻¹, funext fun x => ?_⟩
  have e := h (g j x) (Submodule.subset_span ⟨x, rfl⟩) i k
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  change _ = f j k * g j x i
  rw [e]
  unfold g
  rw [mul_inv_cancel_left₀ (hn j k)]

-- Peel off a smallest zero subsum. Its representative cannot be used
-- as a label by the recursively constructed classes in the complement.
private theorem partition {I B : Type} [DecidableEq I] [AddCommGroup B]
    (p : I → B) (good : Finset I → Prop)
    (step : ∀ C : Finset I, C.Nonempty → ∑ i ∈ C, p i = 0 →
      (∀ E ⊆ C, E.Nonempty → ∑ i ∈ E, p i = 0 → E = C) → good C)
    (D : Finset I) (hz : ∑ i ∈ D, p i = 0) :
    ∃ κ : I → I, ∀ i ∈ D, κ i ∈ D ∧ good (D.filter fun k => κ k = κ i) := by
  classical
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl | hd
    · exact ⟨id, by simp⟩
    let F := D.powerset.filter fun C => C.Nonempty ∧ ∑ i ∈ C, p i = 0
    obtain ⟨C, hc, hmin⟩ := F.exists_min_image card
      ⟨D, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hd, hz⟩⟩
    obtain ⟨hcd, hne, h0⟩ := mem_filter.mp hc
    have sub : C ⊆ D := mem_powerset.mp hcd
    have gc := step C hne h0 fun E he hne' h0' =>
      eq_of_subset_of_card_le he (hmin E (mem_filter.mpr
        ⟨mem_powerset.mpr (he.trans sub), hne', h0'⟩))
    obtain ⟨r, hr⟩ := hne
    have lt : D \ C ⊂ D := ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (sub hr))).2 hr⟩
    have hs := sum_sdiff sub (f := p)
    rw [h0, add_zero, hz] at hs
    obtain ⟨κ, hk⟩ := ih (D \ C) lt hs
    have ne (i) (hi : i ∈ D) (hn : i ∉ C) : κ i ≠ r := fun e =>
      (mem_sdiff.mp (hk i (mem_sdiff.mpr ⟨hi, hn⟩)).1).2 (e.symm ▸ hr)
    refine ⟨fun i => if i ∈ C then r else κ i, fun i hi => ?_⟩
    by_cases hi' : i ∈ C
    · simp only [ite_eq_left hi']
      refine ⟨sub hr, ?_⟩
      suffices D.filter (fun k => (if k ∈ C then r else κ k) = r) = C by rwa [this]
      ext k
      by_cases h : k ∈ C
      · simp [h, sub h]
      rw [mem_filter, ite_eq_right h, iff_false_intro h, iff_false]
      exact fun ⟨hk, e⟩ => ne k hk h e
    simp only [ite_eq_right hi']
    obtain ⟨hki, hgi⟩ := hk i (mem_sdiff.mpr ⟨hi, hi'⟩)
    refine ⟨(mem_sdiff.mp hki).1, ?_⟩
    suffices D.filter (fun k => (if k ∈ C then r else κ k) = κ i) =
        (D \ C).filter fun k => κ k = κ i by rwa [this]
    ext k
    by_cases h : k ∈ C
    · simp [h, (ne i hi hi').symm]
    simp [h]

end S199Aux

open S199Aux

theorem S199 : QPCP.Statement.S199 := by
  classical
  intro n m d v a hv ha w hw
  let p (i : Fin n) := a i • w i
  let T (C : Finset (Fin n)) := univ.filter fun j : Fin m =>
    ∃ i ∈ C, ∃ k ∈ C, ¬ ∃ c : ℂ, v k j = c • v i j
  let good (C : Finset (Fin n)) := (∑ i ∈ C, p i) = 0 ∧ (T C).card + 2 ≤ C.card
  have step (C : Finset (Fin n)) (hc : C.Nonempty) (hz : ∑ i ∈ C, p i = 0)
      (hm : ∀ E ⊆ C, E.Nonempty → ∑ i ∈ E, p i = 0 → E = C) : good C := by
    let _ : Nonempty C := ⟨⟨hc.choose, hc.choose_spec⟩⟩
    let e : C ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
    let R (E : Finset C) := ∑ i ∈ E.map e, p i = 0
    have hr (E : Finset C) : R E ↔
        ∀ x : (j : Fin m) → Fin (d j), ∑ i ∈ E, a i * ∏ j, v i j (x j) = 0 := by
      unfold R
      rw [sum_map, funext_iff]
      simp only [Finset.sum_apply, p, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rfl
    have he : (univ : Finset C).map e = C := by
      ext i
      rw [mem_map]
      exact ⟨fun ⟨j, _, hj⟩ => hj ▸ j.property, fun hi => ⟨⟨i, hi⟩, mem_univ _, rfl⟩⟩
    have hu : R univ := by unfold R; rwa [he]
    have min' (E : Finset C) (hne : E.Nonempty) (h : R E) : E = univ := by
      have hs : E.map e ⊆ C := (map_subset_map.mpr (subset_univ E)).trans he.subset
      have heq := hm (E.map e) hs hne.map h
      exact map_injective e (heq.trans he.symm)
    refine ⟨hz, ?_⟩
    rw [← Fintype.card_coe C]
    refine minimal (fun i : C => v i) (fun i : C => a i) (fun i => hv i) (fun i => ha i)
      R hr hu min' (T C) ?_
    intro j hj
    obtain ⟨i, hi, k, hk, h⟩ := (mem_filter.mp hj).2
    exact ⟨⟨i, hi⟩, ⟨k, hk⟩, h⟩
  obtain ⟨κ, hk⟩ := partition p good step univ hw
  exact ⟨κ, fun i => (hk i (mem_univ i)).2⟩

end QPCP.Proof
