import QPCP.Statements

namespace QPCP.Proof

-- Adapted from Note378.midpoint in the discussion companions.
/-- The identity and sharp constant, including the zero lower threshold. -/
private theorem midpoint (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    let z := Real.sqrt ((a+b)/2)
    let R := (Real.sqrt b-z)/(Real.sqrt b-Real.sqrt a)
    R = (Real.sqrt b+Real.sqrt a)/(2*(Real.sqrt b+z)) ∧
    1-1/Real.sqrt 2 ≤ R ∧ 1/4 < R := by
  let x := Real.sqrt a
  let y := Real.sqrt b
  let z := Real.sqrt ((a+b)/2)
  let t := Real.sqrt 2
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : x < y := Real.sqrt_lt_sqrt ha hab
  have hyy := lt_of_le_of_lt hx hy
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hx2 : x^2 = a := Real.sq_sqrt ha
  have hy2 : y^2 = b := Real.sq_sqrt (by linarith)
  have hz2 : z^2 = (a+b)/2 := Real.sq_sqrt (by linarith)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = 2 := Real.sq_sqrt (by norm_num)
  have ht1 : 4/3 < t := by nlinarith
  have ht0 : 0 < t := by linarith
  have hxy : 0 < y-x := by linarith
  change (y-z)/(y-x) = (y+x)/(2*(y+z)) ∧ 1-1/t ≤ (y-z)/(y-x) ∧ 1/4 < (y-z)/(y-x)
  have chord : t*z ≤ y + (t-1)*x := by
    have h : (y + (t-1)*x)^2 - (t*z)^2 = 2*(t-1)*x*(y-x) := by
      linear_combination (x^2-z^2)*ht2 + hx2 + hy2 - 2*hz2
    have hpos : 0 ≤ 2*(t-1)*x*(y-x) := by
      have : 0 ≤ t-1 := by linarith
      positivity
    have hn : 0 ≤ y + (t-1)*x := by
      have : 0 ≤ t-1 := by linarith
      positivity
    nlinarith
  have sharp : 1-1/t ≤ (y-z)/(y-x) := by
    rw [le_div_iff₀ hxy]
    field_simp
    nlinarith
  refine ⟨(div_eq_div_iff hxy.ne' (by positivity)).2 ?_, sharp, lt_of_lt_of_le ?_ sharp⟩
  · nlinarith
  · field_simp
    linarith

theorem S128 : QPCP.Statement.S128 := by
  intro a b ha hab _
  have h := midpoint a b ha hab
  exact ⟨h.1, h.2.1⟩

end QPCP.Proof
