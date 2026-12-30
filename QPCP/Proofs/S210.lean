import QPCP.Statements

namespace QPCP.Proof

open Matrix
open scoped ComplexOrder

theorem S210 : QPCP.Statement.S210 := by
  intro t η R ht _ hR hη hlt a b u₁ u₂ P G Rt hlo hhi
  -- Start at a constant word with the smaller diagonal on the first qubit.
  -- Changing just that bit can only raise the product diagonal.
  have him (k : Fin 2) : (R 0 k k).im = 0 :=
    (Complex.le_def.mp ((hR 0).diag_pos (i := k)).le).2.symm
  obtain ⟨i, j, hne, hij⟩ : ∃ i j : Fin 2, i ≠ j ∧ R 0 i i ≤ R 0 j j := by
    rcases le_total (R 0 0 0).re (R 0 1 1).re with h | h
    · exact ⟨0, 1, zero_ne_one, Complex.le_def.mpr ⟨h, (him 0).trans (him 1).symm⟩⟩
    · exact ⟨1, 0, one_ne_zero, Complex.le_def.mpr ⟨h, (him 1).trans (him 0).symm⟩⟩
  let x := ![i, i, i, i]
  let y := ![j, i, i, i]
  have hprod : Rt x x ≤ Rt y y := by
    change ∏ k, R k (x k) (x k) ≤ ∏ k, R k (y k) (y k)
    refine Finset.prod_le_prod₀ (fun k _ => (hR k).diag_pos.le) ?_
    intro k _
    exact Fin.cases (motive := fun l => R l (x l) (x l) ≤ R l (y l) (y l))
      hij (fun _ => le_rfl) k
  -- The projector has diagonal 1/2 at x and 0 at y.
  have hx : u₁ x = 1 ∧ u₂ x = 0 := by
    suffices ∀ k : Fin 2, u₁ ![k, k, k, k] = 1 ∧ u₂ ![k, k, k, k] = 0 from this i
    simp [Fin.forall_fin_two, u₁, u₂, Matrix.vecCons_inj]
  have hmiss (r s : Fin 2) : y ≠ ![r, r, s, s] := by
    intro h
    exact hne ((show i = r from congrFun h 1).trans (show j = r from congrFun h 0).symm)
  have hy : u₁ y = 0 ∧ u₂ y = 0 := by
    simp [u₁, u₂, hmiss]
  have gx : (G x x).re = (a + b) / 2 := by
    simp [G, P, vecMulVec, hx.1, hx.2]
    ring
  have gy : (G y y).re = b := by
    simp [G, P, vecMulVec, hy.1, hy.2]
  have upper := (Complex.le_def.mp (hhi.diag_nonneg (i := x))).1
  have lower := (Complex.le_def.mp (hlo.diag_nonneg (i := y))).1
  rw [Complex.zero_re, Matrix.sub_apply, Complex.sub_re, sub_nonneg,
    Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, gx] at upper
  rw [Complex.zero_re, Matrix.sub_apply, Complex.sub_re, sub_nonneg,
    Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, gy] at lower
  have hminus := sub_nonneg.mpr hlt.le
  have bound := (mul_le_mul_of_nonneg_left (Complex.le_def.mp hprod).1 hminus).trans lower
  apply (div_le_iff₀ (show 0 < a + 3 * b by unfold a b; positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left upper hminus,
    mul_le_mul_of_nonneg_left bound (add_nonneg zero_le_one hη)]

end QPCP.Proof
