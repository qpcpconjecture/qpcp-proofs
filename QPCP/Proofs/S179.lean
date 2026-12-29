import QPCP.Statements

namespace QPCP.Proof

-- Sampling without replacement only decreases the chance of missing
-- every marked bit. Here n is the number of unmarked bits.
private theorem s179_miss {n m : ℕ} (hn : n ≤ m) (k : ℕ) :
    (n.choose k : ℝ) / m.choose k ≤ ((n : ℝ) / m) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases lt_or_ge n (k + 1) with h | h
    · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_div]
      positivity
    have hkn : (k : ℝ) < n := by exact_mod_cast (show k < n from h)
    have hnm : (n : ℝ) ≤ m := by exact_mod_cast hn
    have hkm := hkn.trans_le hnm
    have hm : (0 : ℝ) < m := (Nat.cast_nonneg k).trans_lt hkm
    have step (r : ℕ) (hr : k ≤ r) :
        (r.choose (k + 1) : ℝ) * (k + 1 : ℝ) = r.choose k * ((r : ℝ) - k) := by
      have hstep := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq r k)
      push_cast [Nat.cast_sub hr] at hstep
      exact hstep
    have hratio : ((n : ℝ) - k) / (m - (k : ℝ)) ≤ (n : ℝ) / m := by
      rw [div_le_div_iff₀ (sub_pos.mpr hkm) hm, sub_mul, mul_sub, mul_comm (k : ℝ)]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right hnm (Nat.cast_nonneg k)) _
    calc
      _ = (n.choose k : ℝ) / m.choose k * (((n : ℝ) - k) / (m - (k : ℝ))) := by
        rw [div_mul_div_comm, ← step n (Nat.le_of_lt h), ← step m ((Nat.le_of_lt h).trans hn),
          mul_div_mul_right _ _ (by positivity : (k : ℝ) + 1 ≠ 0)]
      _ ≤ _ := by
        rw [pow_succ]
        exact mul_le_mul ih hratio (div_nonneg (sub_nonneg.mpr hkn.le)
          (sub_nonneg.mpr hkm.le)) (by positivity)

-- Removing one more marked bit loses at most C(m-1,k-1) subsets.
private theorem s179_union {k m w : ℕ} (hk : 0 < k) (hw : w ≤ m) :
    m.choose k ≤ (m - w).choose k + w * (m - 1).choose (k - 1) := by
  induction w with
  | zero => simp
  | succ w ih =>
    have hstep : m - w = m - (w + 1) + 1 := by
      rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt hw)]
    have hmono := Nat.choose_le_choose (k - 1) (Nat.sub_le_sub_left (Nat.succ_pos w) m)
    refine (ih (Nat.le_of_succ_le hw)).trans ?_
    rw [hstep, Nat.choose_succ_left _ _ hk, Nat.succ_mul, add_comm _ ((m - (w + 1)).choose k),
      add_assoc, add_comm ((m - (w + 1)).choose (k - 1))]
    exact Nat.add_le_add_left (Nat.add_le_add_left hmono _) _

-- Use the chord of exp from -1 to 0 at min(1,x).
private theorem s179_chord (x : ℝ) (hx : 0 ≤ x) :
    (1 - 1 / Real.exp 1) * min 1 x ≤ 1 - Real.exp (-x) := by
  let y := min 1 x
  have h := convexOn_exp.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ 0)
    (show 0 ≤ y from le_min zero_le_one hx) (sub_nonneg.mpr (min_le_left 1 x))
    (add_sub_cancel _ _)
  simp only [smul_eq_mul, mul_neg, mul_one, mul_zero, add_zero, Real.exp_zero] at h
  have hxy := Real.exp_le_exp.mpr (neg_le_neg (show y ≤ x from min_le_right _ _))
  rw [one_div, ← Real.exp_neg]
  change (1 - Real.exp (-1)) * y ≤ _
  linarith only [hxy, h]

theorem S179 : QPCP.Statement.S179 := by
  intro K m w hK hm hw k ρ
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hC : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos (min_le_right K m)
  have hk : 0 < k := lt_min hK hm
  -- Once K reaches m, either w is zero or both capped rates equal one.
  have hkm : min 1 ((K : ℝ) * w / m) ≤ (k : ℝ) * w / m := by
    rcases le_total K m with h | h
    · unfold k
      rw [min_eq_left h]
      exact min_le_right _ _
    · unfold k
      rw [min_eq_right h, mul_div_cancel_left₀ _ hm'.ne']
      by_cases hw0 : w = 0
      · simp [hw0]
      exact (min_le_left _ _).trans (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hw0)
  constructor
  · have miss := s179_miss (Nat.sub_le m w) k
    rw [Nat.cast_sub hw, sub_div, div_self hm'.ne'] at miss
    have hpow := pow_le_pow_left₀
      (sub_nonneg.mpr ((div_le_one hm').mpr (by exact_mod_cast hw)))
      (Real.one_sub_le_exp_neg ((w : ℝ) / m)) k
    rw [← Real.exp_nat_mul, mul_neg, ← mul_div_assoc] at hpow
    have hmin := le_min (min_le_left 1 ((K : ℝ) * w / m)) hkm
    exact (mul_le_mul_of_nonneg_left hmin
      (sub_nonneg.mpr ((div_le_one (Real.exp_pos _)).mpr (Real.one_le_exp zero_le_one)))).trans
        ((s179_chord _ (by positivity)).trans (sub_le_sub_left (miss.trans hpow) _))
  · refine le_min (sub_le_self _ (by positivity)) ?_
    have loss : (m.choose k : ℝ) ≤ (m - w).choose k + (w : ℝ) * (m - 1).choose (k - 1) := by
      exact_mod_cast s179_union hk hw
    have count : (m : ℝ) * (m - 1).choose (k - 1) = (m.choose k : ℝ) * k := by
      have h := Nat.add_one_mul_choose_eq (m - 1) (k - 1)
      rw [Nat.sub_add_cancel hm, Nat.sub_add_cancel hk] at h
      exact_mod_cast h
    unfold ρ
    rw [← div_self hC.ne', ← sub_div, div_le_div_iff₀ hC hm']
    calc
      _ ≤ ((w : ℝ) * (m - 1).choose (k - 1)) * m :=
        mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr loss) hm'.le
      _ = (k : ℝ) * w * m.choose k := by
        rw [mul_assoc, mul_comm _ (m : ℝ), count]
        ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show k ≤ K from min_le_left _ _)) (Nat.cast_nonneg w)) hC.le

end QPCP.Proof
