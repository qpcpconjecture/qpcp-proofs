import QPCP.Statements

namespace QPCP.Proof

open Finset

-- On a null fiber the quotient is zero, and multiplying it by the mass
-- still recovers every coordinate.
private theorem s208_coord {X : Type} {s : Finset X} {p : X → ℝ} {P : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hP : ∑ x ∈ s, p x = P) (x : X) (hx : x ∈ s) :
    0 ≤ p x / P ∧ p x / P ≤ 1 ∧ P * (p x / P) = p x := by
  have hxP : p x ≤ P := (single_le_sum (fun y _ => hp y) hx).trans_eq hP
  have hP0 := (hp x).trans hxP
  refine ⟨div_nonneg (hp x) hP0, div_le_one_of_le₀ hxP hP0, ?_⟩
  rcases hP0.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    exact (hp x).antisymm (hxP.trans_eq h0.symm)
  exact mul_div_cancel₀ _ hpos.ne'

private theorem s208_overlap {X : Type} {s : Finset X} {p q : X → ℝ} {P Q : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hP : ∑ x ∈ s, p x = P) (hQ : ∑ x ∈ s, q x = Q) :
    ∑ x ∈ s, (p x / P) * (q x / Q) ∈ Set.Icc (0 : ℝ) 1 := by
  have ha := s208_coord hp hP
  have hb := s208_coord hq hQ
  refine ⟨sum_nonneg fun x hx => mul_nonneg (ha x hx).1 (hb x hx).1, ?_⟩
  calc
    _ ≤ ∑ x ∈ s, p x / P :=
      sum_le_sum fun x hx => mul_le_of_le_one_right (ha x hx).1 (hb x hx).2.1
    _ ≤ 1 := by
      rw [← sum_div, hP]
      exact div_le_one_of_le₀ le_rfl ((sum_nonneg fun x _ => hp x).trans_eq hP)

-- Center a + b at γ + ⟨a,b⟩, where a and b are the two conditional laws.
-- Both quantities lie in [0,2]. This absorbs the change in the fiber mass.
private theorem s208_fiber {X : Type} (s : Finset X) {p q : X → ℝ} {P Q γ : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hP : ∑ x ∈ s, p x = P)
    (hQ : ∑ x ∈ s, q x = Q) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hcol : 0 < Q → ∑ x ∈ s, (q x / Q) ^ 2 = γ) :
    P * |∑ x ∈ s, (p x / P) ^ 2 - γ| ≤ 2 * ∑ x ∈ s, |p x - q x| := by
  let a := fun x => p x / P
  let b := fun x => q x / Q
  let c := γ + ∑ x ∈ s, a x * b x
  have ha := s208_coord hp hP
  have hb := s208_coord hq hQ
  have hov := s208_overlap hp hq hP hQ
  have hc : c ∈ Set.Icc (0 : ℝ) 2 :=
    ⟨add_nonneg hγ.1 hov.1, (add_le_add hγ.2 hov.2).trans_eq one_add_one_eq_two⟩
  -- Multiplying by Q makes the collision identity valid even when Q = 0.
  have hqcol : Q * ∑ x ∈ s, b x ^ 2 = Q * γ := by
    rcases ((sum_nonneg fun x _ => hq x).trans_eq hQ).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    rw [show ∑ x ∈ s, b x ^ 2 = γ from hcol h]
  have center : ∑ x ∈ s, (p x - q x) * (a x + b x - c) =
      P * ((∑ x ∈ s, a x ^ 2) - γ) := by
    calc
      _ = (∑ x ∈ s, (p x - q x) * (a x + b x)) - (P - Q) * c := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, hP, hQ]
      _ = (P * ∑ x ∈ s, a x ^ 2 - Q * ∑ x ∈ s, b x ^ 2 +
          (P - Q) * ∑ x ∈ s, a x * b x) - (P - Q) * c := by
        congr 1
        simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun x hx => ?_
        rw [← show P * a x = p x from (ha x hx).2.2,
          ← show Q * b x = q x from (hb x hx).2.2]
        ring
      _ = _ := by
        rw [hqcol]
        unfold c
        ring
  calc
    _ = |∑ x ∈ s, (p x - q x) * (a x + b x - c)| := by
      rw [center, abs_mul, abs_of_nonneg ((sum_nonneg fun x _ => hp x).trans_eq hP)]
    _ ≤ ∑ x ∈ s, |(p x - q x) * (a x + b x - c)| := abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun x hx => ?_
      have hy : a x + b x ∈ Set.Icc (0 : ℝ) 2 :=
        ⟨add_nonneg (ha x hx).1 (hb x hx).1,
          (add_le_add (ha x hx).2.1 (hb x hx).2.1).trans_eq one_add_one_eq_two⟩
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_sub_le_iff.2
        ⟨(sub_le_self _ hc.1).trans hy.2, (sub_le_self _ hy.1).trans hc.2⟩) (abs_nonneg _)

theorem S208 : QPCP.Statement.S208 := by
  intro X Z _ _ _ proj p q γ hp _ hq hsum pz qz hcol
  -- At least one q-fiber has positive mass, so its collision bounds γ.
  have hγ : γ ∈ Set.Icc (0 : ℝ) 1 := by
    have htotal : ∑ z, qz z = 1 := (sum_fiberwise univ proj q).trans hsum
    obtain ⟨z, hz⟩ : ∃ z, 0 < qz z := by
      by_contra! h
      exact zero_lt_one.not_ge (htotal ▸ sum_nonpos fun z _ => h z)
    rw [← hcol z hz]
    simp only [sq]
    exact s208_overlap hq hq (s := univ.filter fun x => proj x = z) rfl rfl
  let D z := ∑ x ∈ univ.filter (fun x => proj x = z), |p x - q x|
  calc
    _ ≤ ∑ z ∈ univ.filter (fun z => 0 < pz z), 2 * D z :=
      sum_le_sum fun z _ => s208_fiber _ hp hq rfl rfl hγ (hcol z)
    _ ≤ ∑ z, 2 * D z :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun z _ _ =>
        mul_nonneg zero_le_two (sum_nonneg fun _ _ => abs_nonneg _)
    _ = _ := by
      rw [← mul_sum, show ∑ z, D z = ∑ x, |p x - q x| from sum_fiberwise univ proj _]
      rw [← mul_assoc]
      norm_num

end QPCP.Proof
