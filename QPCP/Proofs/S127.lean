import QPCP.Statements

namespace QPCP.Proof

open Matrix Finset

-- The Walsh character sum factors into three one-bit sums.
private noncomputable def had : Op 3 := Matrix.of fun x y =>
  (-1 : ℂ) ^ (∑ i, (x i).val * (y i).val) / ((Real.sqrt 8 : ℝ) : ℂ)

private noncomputable def signFlip : Op 3 :=
  1 - (2 : ℂ) • Matrix.of fun x y => if x = 0 ∧ y = 0 then (1 : ℂ) else 0

private noncomputable def col (a b : ℂ) (i : Config 3) := if i = 0 then a else b

private theorem charSum (x : Config 3) :
    (∑ y, had x y) = (if x = 0 then 8 else 0) / (Real.sqrt 8 : ℂ) := by
  simp only [had,of_apply,← sum_div,← Finset.prod_pow_eq_pow_sum]
  rw [← Fintype.prod_sum (fun i (j : Fin 2) => (-1 : ℂ) ^ ((x i).val * j.val))]
  by_cases h : x = 0
  · subst x
    norm_num [Fin.sum_univ_two,Fin.prod_univ_succ]
  rw [ite_eq_right h]
  congr 1
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  apply prod_eq_zero (mem_univ i)
  have hx : (x i).val = 1 := by
    change x i ≠ 0 at hi
    omega
  norm_num [Fin.sum_univ_two,hx]

private theorem had_col (a b : ℂ) :
    had *ᵥ col a b = col ((a+7*b)/(Real.sqrt 8 : ℂ)) ((a-b)/(Real.sqrt 8 : ℂ)) := by
  funext x
  have eq (y : Config 3) : had x y * col a b y =
      had x y * b + if y = 0 then had x 0 * (a-b) else 0 := by
    by_cases h : y = 0 <;> simp [col,h]; ring
  have hz : had x 0 = 1 / (Real.sqrt 8 : ℂ) := by simp [had]
  simp only [mulVec,dotProduct,eq,sum_add_distrib,← sum_mul,charSum,hz]
  by_cases h : x = 0 <;> simp [col,h] <;> ring

private theorem flip_col (a b : ℂ) : signFlip *ᵥ col a b = col (-a) b := by
  rw [signFlip,sub_mulVec,one_mulVec,smul_mulVec]
  funext x
  by_cases h : x = 0
  · subst x
    simp [mulVec,dotProduct,ite_mul]
    simp [col]
    ring
  · simp [mulVec,dotProduct,col,h]

private noncomputable def turn := had * signFlip * had * signFlip
private noncomputable def rot := turn ^ 2

private theorem turn_col (a b : ℂ) :
    turn *ᵥ col a b = col ((-3*a-7*b)/4) ((a-3*b)/4) := by
  rw [turn,← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec,flip_col,had_col,flip_col,had_col]
  have hr : (Real.sqrt 8 : ℂ)^2 = 8 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)
  have hn : (Real.sqrt 8 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 8 ≠ 0)
  congr 1 <;> field_simp <;> rw [hr] <;> ring

private theorem rot_col (a b : ℂ) :
    rot *ᵥ col a b = col ((a+21*b)/8) ((-3*a+b)/8) := by
  rw [rot,sq,← mulVec_mulVec,turn_col,turn_col]
  congr 1 <;> ring

-- Adapt the two-step amplitude and parity argument from Note370 to complex matrices.
private noncomputable def amp (n : ℕ) := (rot ^ n *ᵥ col 1 0) 0

private theorem recurrence (n : ℕ) : 4 * (amp (n+2)+amp n) = amp (n+1) := by
  have shape (k : ℕ) : ∃ a b, rot ^ k *ᵥ col 1 0 = col a b := by
    induction k with
    | zero => exact ⟨1,0,by simp⟩
    | succ k ih =>
      obtain ⟨a,b,h⟩ := ih
      rw [pow_succ',← mulVec_mulVec,h,rot_col]
      exact ⟨_,_,rfl⟩
  obtain ⟨a,b,h⟩ := shape n
  unfold amp
  rw [pow_succ',pow_succ',← mulVec_mulVec,← mulVec_mulVec,h,rot_col,rot_col]
  simp [col]
  ring

private def scaled : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | n+2 => scaled (n+1) - 16*scaled n

private theorem scale_eq (n : ℕ) : (scaled n : ℂ) = 2*4^n*amp n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [scaled,amp,col]
  | one => norm_num [scaled,amp,rot_col,col]
  | more n hn hn1 =>
    rw [scaled,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,hn1,hn,pow_add,pow_succ]
    linear_combination -2 * 4^(n+1) * recurrence n

private theorem parity (n : ℕ) : scaled (n+1) % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [scaled]; omega


theorem S127 : QPCP.Statement.S127 := by
  change rot 0 0 = 1/8 ∧ ∀ m : ℕ, 0 < m → rot ^ m ≠ 1
  have entry : (rot *ᵥ col 1 0) 0 = rot 0 0 := by simp [mulVec,dotProduct,col]
  constructor
  · rw [← entry,rot_col]
    norm_num [col]
  rintro (_|n) hn h
  · omega
  have hh : amp (n+1) = 1 := by unfold amp; rw [h]; simp [col]
  have he := scale_eq (n+1)
  rw [hh,mul_one] at he
  have hi : scaled (n+1) = 2*4^(n+1) := by exact_mod_cast he
  have hodd := parity n
  rw [hi] at hodd
  omega

end QPCP.Proof
