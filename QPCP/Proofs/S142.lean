import QPCP.Statements

namespace QPCP.Proof

open scoped ComplexOrder

/-- The energy is linear in the operator, for real coefficients. -/
private theorem energyOn_smul_add {τ : Type} [Fintype τ] (M N : Matrix τ τ ℂ) (c d : ℝ)
    (u : τ → ℂ) :
    energyOn (((c : ℝ) : ℂ) • (M + ((d : ℝ) : ℂ) • N)) u =
      c * (energyOn M u + d * energyOn N u) := by
  unfold energyOn
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_smul,
    dotProduct_add, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.add_re, Complex.re_ofReal_mul]

theorem S142 : QPCP.Statement.S142 := by
  intro ι κ _ _ _ _ A B A' B' k g w hk hg hA _ _ _ hNO _ hA'w hB'w t K K' v hv
  have hK : energyOn K v = (1 / (1 + t)) * (energyOn A v + t * energyOn B v) :=
    energyOn_smul_add A B (1 / (1 + t)) t v
  have hK' : energyOn K' w = (1 / (1 + t)) * (energyOn A' w + t * energyOn B' w) :=
    energyOn_smul_add A' B' (1 / (1 + t)) t w
  rw [hK, hK', hA'w]
  have ha : 0 ≤ energyOn A v := (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg v)).1
  have hb := hNO v hv
  set a := energyOn A v
  set b := energyOn B v
  set b' := energyOn B' w
  have hx0 : 0 ≤ k * a / 2 := by positivity
  set x := Real.sqrt (k * a / 2) with hx
  have hxx : x ^ 2 = k * a / 2 := Real.sq_sqrt hx0
  have ht : t * k = 4 * g := by
    show 4 * g / k * k = 4 * g
    field_simp
  have ht0 : 0 < t := by
    show 0 < 4 * g / k
    positivity
  -- the bracket is at least 2 g² / k
  have hmain : 2 * g ^ 2 ≤ k * (a + t * b - t * b') := by
    have hbb : g - x ≤ b - b' := by linarith
    have h1 : k * (t * (g - x)) ≤ k * (t * (b - b')) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbb ht0.le) hk.le
    have h2 : k * (t * (g - x)) = 4 * g * (g - x) := by
      rw [← mul_assoc, mul_comm k t, ht]
    nlinarith [sq_nonneg (x - g)]
  have hD : 0 < 1 + t := by linarith
  have hkey : 2 * g ^ 2 / (k + 4 * g) = (1 / (1 + t)) * (2 * g ^ 2 / k) := by
    have : k + 4 * g = k * (1 + t) := by linarith
    rw [this]
    field_simp
  rw [hkey, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_iff₀ hk]
  nlinarith

end QPCP.Proof
