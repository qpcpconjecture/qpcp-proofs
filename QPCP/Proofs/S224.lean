import QPCP.Statements

namespace QPCP.Proof

open Matrix Finset
open scoped ComplexOrder

-- Continuation 41, Proposition 3.1. The lower bound only needs
-- the zero word and its n neighbours, even for nondiagonal terms.
namespace S224Aux

private noncomputable def target (n : ℕ) : Op n :=
  diagonal fun x => if (∀ i j, x i = x j) then 1 else 0

private noncomputable def flip {n : ℕ} (i : Fin n) : Config n := Pi.single i 1

private theorem nonconstant {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ¬ ∀ j k, flip i j = flip i k := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨j, hj⟩ := exists_ne i
  intro h
  simpa [flip, hj] using h i j

private theorem norm_sum {ι : Type} [Fintype ι] (v : ι → ℂ) :
    (star v ⬝ᵥ v).re = ∑ x, Complex.normSq (v x) := by
  simp [dotProduct, Complex.re_sum, Complex.normSq_apply]

private theorem test {n : ℕ} (D : Op n) {c : ℝ} (hc : 0 ≤ c)
    (small : ∀ v : Config n → ℂ, v ≠ 0 →
      (star (D *ᵥ v) ⬝ᵥ (D *ᵥ v)).re < c ^ 2 * (star v ⬝ᵥ v).re)
    (x : Config n) : |(D x x).re| < c := by
  have v : (Pi.single x 1 : Config n → ℂ) ≠ 0 := by
    intro h
    simpa using congrFun h x
  have h := small _ v
  rw [norm_sum, norm_sum, mulVec_single_one] at h
  have unit : ∑ y, Complex.normSq ((Pi.single x 1 : Config n → ℂ) y) = 1 := by
    rw [sum_eq_single_of_mem x (mem_univ _)]
    · simp
    · intro y _ hy
      simp [hy]
  rw [unit, mul_one] at h
  apply (sq_lt_sq₀ (abs_nonneg _) hc).mp
  rw [sq_abs]
  have b : (D x x).re ^ 2 ≤ Complex.normSq (D x x) := by
    rw [Complex.normSq_apply, sq]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  exact b.trans_lt ((single_le_sum (f := fun y => Complex.normSq (D y x))
    (fun _ _ => Complex.normSq_nonneg _) (mem_univ x)).trans_lt h)

private theorem neighbours {n k : ℕ} {S : Finset (Fin n)} {A : Op n}
    (size : S.card ≤ k) (locality : ActsOn S A) (ha : A.PosSemidef) :
    ((n : ℝ) - k) * (A 0 0).re ≤ ∑ i, (A (flip i) (flip i)).re := by
  have pos (x) : 0 ≤ (A x x).re := (Complex.le_def.mp (ha.diag_nonneg (i := x))).1
  obtain ⟨B, hB⟩ := locality
  have diag (x) := (hB x x).1 (fun _ _ => rfl)
  have same (i) (hi : i ∈ Sᶜ) : A (flip i) (flip i) = A 0 0 := by
    have eq : restrict S (flip i) = restrict S 0 := by
      funext j
      have ne : j.val ≠ i := fun he => (mem_compl.mp hi) (he ▸ j.property)
      simp [restrict, flip, ne]
    rw [diag, eq, ← diag]
  have lower : (n : ℝ) - k ≤ (Sᶜ.card : ℝ) := by
    rw [card_compl, Fintype.card_fin, Nat.cast_sub (card_finset_fin_le S)]
    exact sub_le_sub_left (Nat.cast_le.mpr size) _
  calc
    _ ≤ Sᶜ.card * (A 0 0).re := mul_le_mul_of_nonneg_right lower (pos _)
    _ = ∑ i ∈ Sᶜ, (A (flip i) (flip i)).re := by
      rw [sum_congr rfl (fun i hi => congrArg Complex.re (same i hi)), sum_const,
        nsmul_eq_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => pos _

private theorem lower {n k : ℕ} (hn : 3 ≤ n) (hkn : k < n)
    {c : ℝ} (hc : 0 ≤ c) (balance : ((n : ℝ) - k) * (1 - c) = n * c)
    {m : ℕ} (S : Fin m → Finset (Fin n)) (T : Fin m → Op n)
    (sz : ∀ t, (S t).card ≤ k) (act : ∀ t, ActsOn (S t) (T t))
    (ps : ∀ t, (T t).PosSemidef) :
    ∃ v : Config n → ℂ, v ≠ 0 ∧
      c ^ 2 * (star v ⬝ᵥ v).re ≤
        (star ((target n - ∑ t, T t) *ᵥ v) ⬝ᵥ ((target n - ∑ t, T t) *ᵥ v)).re := by
  let A := ∑ t, T t
  by_contra! small
  have d := test (target n - A) hc small
  have zero : 1 - c < (A 0 0).re := by
    have t := (abs_lt.mp (d 0)).2
    simp [target] at t
    exact sub_lt_comm.mp t
  have other (i : Fin n) : (A (flip i) (flip i)).re < c := by
    have t := (abs_lt.mp (d (flip i))).1
    simpa [target, nonconstant hn i] using t
  have h : ((n : ℝ) - k) * (A 0 0).re ≤ ∑ i, (A (flip i) (flip i)).re := by
    simp only [A, Matrix.sum_apply, Complex.re_sum, Finset.mul_sum]
    rw [sum_comm (f := fun i t => (T t (flip i) (flip i)).re)]
    exact sum_le_sum fun t _ => neighbours (sz t) (act t) (ps t)
  have kn : (k : ℝ) < n := by exact_mod_cast hkn
  have : NeZero n := ⟨by omega⟩
  apply lt_irrefl ((n : ℝ) * c)
  calc
    _ = ((n : ℝ) - k) * (1 - c) := balance.symm
    _ < ((n : ℝ) - k) * (A 0 0).re := mul_lt_mul_of_pos_left zero (sub_pos.mpr kn)
    _ ≤ _ := h
    _ < ∑ _ : Fin n, c := sum_lt_sum_of_nonempty univ_nonempty fun i _ => other i
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

-- Pascal's identity and monotonicity suffice for the two colour classes.
private theorem combine (a b d : ℕ) :
    (a + 1).choose (d + 2) + (b + 1).choose (d + 2) ≤ (a + b + 1).choose (d + 2) := by
  induction a with
  | zero => simp [Nat.choose_eq_zero_of_lt (show 1 < d + 2 by omega)]
  | succ a ih =>
    rw [Nat.choose_succ_succ' (a + 1) (d + 1),
      show a.succ + b + 1 = a + b + 1 + 1 by omega,
      Nat.choose_succ_succ' (a + b + 1) (d + 1), add_assoc]
    exact Nat.add_le_add (Nat.choose_le_choose _ (by omega)) ih

private theorem counts {a b n k : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : 2 ≤ k)
    (h : a + b = n) : a.choose k + b.choose k ≤ (n - 1).choose k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show n - 1 = i + j + 1 by omega]
  exact combine i j d

private def uniform {n : ℕ} (x : Config n) (S : Finset (Fin n)) :=
  ∀ i j : S, restrict S x i = restrict S x j

open Classical

private theorem count_good {n k : ℕ} (hk : 2 ≤ k) {x : Config n}
    (hx : ¬ ∀ i j, x i = x j) :
    (((univ : Finset (Fin n)).powersetCard k).filter (uniform x)).card ≤
      (n - 1).choose k := by
  push Not at hx
  obtain ⟨i, j, hij⟩ := hx
  let Z := univ.filter fun l => x l = x i
  have hi : i ∈ Z := by simp [Z]
  have hj : j ∈ Zᶜ := by simp [Z, hij.symm]
  have sub : ((univ : Finset (Fin n)).powersetCard k).filter (uniform x) ⊆
      Z.powersetCard k ∪ Zᶜ.powersetCard k := by
    intro S hs
    obtain ⟨mem, u⟩ := mem_filter.mp hs
    have card := (mem_powersetCard.mp mem).2
    by_cases hy : ∃ l ∈ S, x l = x i
    · obtain ⟨l, hl, eq⟩ := hy
      refine mem_union_left _ (mem_powersetCard.mpr ⟨?_, card⟩)
      intro a ha
      exact mem_filter.mpr ⟨mem_univ _, (show x a = x l from u ⟨a, ha⟩ ⟨l, hl⟩).trans eq⟩
    · refine mem_union_right _ (mem_powersetCard.mpr ⟨?_, card⟩)
      intro a ha
      exact mem_compl.mpr fun h => hy ⟨a, ha, (mem_filter.mp h).2⟩
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  rw [card_powersetCard, card_powersetCard]
  exact counts (card_pos.mpr ⟨i, hi⟩) (card_pos.mpr ⟨j, hj⟩) hk
    (by rw [card_add_card_compl, Fintype.card_fin])

-- One diagonal test for each k-set.
private noncomputable def sample {n : ℕ} (w : ℝ) (S : Finset (Fin n)) : Op n :=
  diagonal fun x => if uniform x S then (w : ℂ) else 0

private theorem sample_local {n : ℕ} (w : ℝ) (S : Finset (Fin n)) :
    ActsOn S (sample w S) := by
  refine ⟨diagonal (fun z : SubConfig S => if ∀ i j, z i = z j then (w : ℂ) else 0), ?_⟩
  intro x y
  constructor
  · intro off
    by_cases h : x = y
    · subst y
      simp [sample, uniform]
    have ne : restrict S x ≠ restrict S y := by
      intro eq
      apply h
      funext i
      by_cases hi : i ∈ S
      · exact congrFun eq ⟨i, hi⟩
      · exact off i hi
    simp [sample, h, ne]
  · intro off
    have ne : x ≠ y := fun eq => off (fun i _ => congrFun eq i)
    exact diagonal_apply_ne _ ne

private theorem sample_pos {n : ℕ} {w : ℝ} (hw : 0 ≤ w) (S : Finset (Fin n)) :
    (sample w S).PosSemidef := by
  refine PosSemidef.diagonal fun x => ?_
  simp only [Pi.zero_apply]
  split
  · exact_mod_cast hw
  · exact le_rfl

private theorem sample_action {n : ℕ} (w : ℝ) (F : Finset (Finset (Fin n)))
    (v : Config n → ℂ) (x : Config n) :
    ((∑ S ∈ F, sample w S) *ᵥ v) x =
      (↑(((F.filter (uniform x)).card : ℝ) * w) : ℂ) * v x := by
  simp only [sum_mulVec, Finset.sum_apply, sample, mulVec_diagonal, ite_mul, zero_mul,
    ← sum_filter, sum_const, nsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]

private theorem weight {n k : ℕ} (hn : 0 < n) (hkn : k < n) {c w : ℝ}
    (balance : ((n : ℝ) - k) * (1 - c) = n * c)
    (total : (n.choose k : ℝ) * w = 1 - c) :
    ((n - 1).choose k : ℝ) * w = c := by
  have ch : (n - 1).choose k * n = n.choose k * (n - k) := by
    simpa only [Nat.sub_add_cancel hn] using Nat.choose_mul_succ_eq (n - 1) k
  have h : ((n - 1).choose k : ℝ) * n = (n.choose k : ℝ) * (n - (k : ℝ)) := by
    rw [← Nat.cast_sub hkn.le]
    exact_mod_cast ch
  apply mul_left_cancel₀ (show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne')
  rw [← mul_assoc, mul_comm (n : ℝ), h, mul_right_comm, total, mul_comm, balance]

private theorem approximate {n k : ℕ} (hk : 2 ≤ k) {c w : ℝ} (hw : 0 ≤ w)
    (total : (n.choose k : ℝ) * w = 1 - c)
    (edge : ((n - 1).choose k : ℝ) * w = c)
    (v : Config n → ℂ) :
    let F := (univ : Finset (Fin n)).powersetCard k
    let D := target n - ∑ S ∈ F, sample w S
    (star (D *ᵥ v) ⬝ᵥ (D *ᵥ v)).re ≤ c ^ 2 * (star v ⬝ᵥ v).re := by
  intro F D
  rw [norm_sum, norm_sum, Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  let u := ((F.filter (uniform x)).card : ℝ) * w
  have eq : (D *ᵥ v) x = ((if ∀ i j, x i = x j then 1 else 0) - (u : ℂ)) * v x := by
    rw [sub_mul]
    simp only [D, sub_mulVec, target, Pi.sub_apply, mulVec_diagonal, sample_action, u]
  rw [eq, Complex.normSq_mul]
  apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
  by_cases h : ∀ i j, x i = x j
  · have all : F.filter (uniform x) = F := filter_true_of_mem fun S _ i j => h i j
    have val : u = 1 - c := by
      unfold u
      rw [all, card_powersetCard, card_univ, Fintype.card_fin, total]
    rw [ite_eq_left h, val, Complex.ofReal_sub, Complex.ofReal_one, sub_sub_cancel,
      Complex.normSq_ofReal, sq]
  · have hu : u ≤ c := by
      rw [← edge]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count_good hk h)) hw
    rw [ite_eq_right h, zero_sub, Complex.normSq_neg, Complex.normSq_ofReal, ← sq]
    exact pow_le_pow_left₀ (by unfold u; positivity) hu _

end S224Aux

open S224Aux

theorem S224 : QPCP.Statement.S224 := by
  intro n k hn hk hkn Pn c
  have kn : (k : ℝ) < n := by exact_mod_cast hkn
  have np : 0 < n := by omega
  have den : 0 < 2 * (n : ℝ) - k := by linarith only [kn, Nat.cast_nonneg (α := ℝ) n]
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr kn.le) den.le
  have balance : ((n : ℝ) - k) * (1 - c) = n * c := by
    have eq := (eq_div_iff den.ne').mp (show c = ((n : ℝ) - k) / (2 * n - (k : ℝ)) from rfl)
    linear_combination -eq
  constructor
  · exact fun _ S T sz act ps => lower hn hkn hc balance S T sz act ps
  let F := (univ : Finset (Fin n)).powersetCard k
  -- The constant words see total weight 1 - c. A one-bit neighbour
  -- sees c, the largest possible value on any nonconstant word.
  let w := (1 - c) / (n.choose k : ℝ)
  have hcount : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
  have hw : 0 ≤ w := by
    have le : c ≤ 1 := (div_le_iff₀ den).mpr
      (by linarith only [Nat.cast_nonneg (α := ℝ) n])
    exact div_nonneg (sub_nonneg.mpr le) hcount.le
  have total : (n.choose k : ℝ) * w = 1 - c := mul_div_cancel₀ _ hcount.ne'
  have edge := weight np hkn balance total
  let e := (Fintype.equivFin ↥F).symm
  refine ⟨Fintype.card ↥F, fun i => (e i).val, fun i => sample w (e i).val,
    fun i => (mem_powersetCard.mp (e i).property).2.le,
    fun _ => sample_local _ _, fun _ => sample_pos hw _, ?_⟩
  have reindex : (∑ i, sample w (e i).val) = ∑ S ∈ F, sample w S := by
    rw [e.sum_comp (fun a => sample w a.val)]
    exact sum_attach F (sample w)
  intro v
  rw [reindex]
  exact approximate hk hw total edge v

end QPCP.Proof
