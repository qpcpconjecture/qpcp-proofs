import QPCP.Statements

namespace QPCP.Proof

theorem S141 : QPCP.Statement.S141 := by
  intro m w e hm hw0 hw1 hup hlo
  dsimp only
  have hs : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos (by norm_num) e
  have h2 : (2 : ℝ) ^ (e - 1) = (2 : ℝ) ^ e / 2 := by
    rw [zpow_sub_one₀ (by norm_num)]
    ring
  rw [h2] at hlo
  generalize (2 : ℝ) ^ e = s at hs hup hlo ⊢
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  generalize (m : ℝ) = M at hm1 hup hlo ⊢
  obtain ⟨r, hr0, rfl⟩ : ∃ r : ℝ, 0 < r ∧ w = r ^ 2 :=
    ⟨Real.sqrt w, Real.sqrt_pos.2 hw0, (Real.sq_sqrt hw0.le).symm⟩
  rw [Real.sqrt_sq hr0.le]
  have hr1 : r ≤ 1 := by nlinarith
  have hM0 : 0 < M := by linarith
  have hMr0 : 0 < M * r := mul_pos hM0 hr0
  have hs2 : 0 < s ^ 2 := by positivity
  -- s⁴ < 16 M² r²
  have h4 : s ^ 4 < 16 * (M ^ 2 * r ^ 2) := by nlinarith
  -- M r ≤ s²
  have hmr : M * r ≤ s ^ 2 := by
    by_contra h
    rw [not_le] at h
    nlinarith [mul_lt_mul'' h h hs2.le hs2.le]
  -- s² < 4 M r
  have hsq : s ^ 2 < 4 * M * r := by
    by_contra h
    rw [not_lt] at h
    have hh : (4 * M * r) * (4 * M * r) ≤ s ^ 2 * s ^ 2 :=
      mul_le_mul h h (by positivity) hs2.le
    nlinarith
  -- s³ < 8 M² r
  have hs3 : s ^ 3 < 8 * M ^ 2 * r := by
    by_contra h
    rw [not_lt] at h
    have hh : (8 * M ^ 2 * r) * (8 * M ^ 2 * r) ≤ s ^ 3 * s ^ 3 :=
      mul_le_mul h h (by positivity) (by positivity)
    have h6 : s ^ 3 * s ^ 3 < 4 * M * r * (16 * (M ^ 2 * r ^ 2)) := by
      have : s ^ 3 * s ^ 3 = s ^ 2 * s ^ 4 := by ring
      rw [this]
      exact mul_lt_mul'' hsq h4 hs2.le (by positivity)
    have hrM : r ≤ M := by linarith
    have h7 : 4 * M * r * (16 * (M ^ 2 * r ^ 2)) ≤ 64 * M ^ 4 * r ^ 2 := by
      have : 4 * M * r * (16 * (M ^ 2 * r ^ 2)) = 64 * (M ^ 3 * r ^ 2) * r := by ring
      rw [this]
      have : 64 * M ^ 4 * r ^ 2 = 64 * (M ^ 3 * r ^ 2) * M := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hrM (by positivity)
    nlinarith
  -- r ≤ s, so r² / s ≤ r
  have hrs : r ≤ s := by
    by_contra h
    rw [not_le] at h
    have : s * s < r * r := mul_lt_mul'' h h hs.le hs.le
    nlinarith
  have hw : r ^ 2 / s ≤ r := by
    rw [div_le_iff₀ hs]
    nlinarith
  have hA : 16 * M * s ^ 2 ≤ 64 * M ^ 2 * r := by nlinarith
  have hB : M ^ 2 * r ^ 2 ≤ M ^ 2 * r := by
    have : r ^ 2 ≤ r := by nlinarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hC : r ≤ M ^ 2 * r := by nlinarith
  nlinarith

end QPCP.Proof
