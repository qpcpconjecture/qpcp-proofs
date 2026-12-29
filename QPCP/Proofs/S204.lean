import QPCP.Statements

namespace QPCP.Proof

open Matrix

-- Volume II, Lemma 2.2. Clear the normalization over the Gaussian
-- integers. Modulo five, track just the image of the vector (1,1).
namespace S204Aux

private def sign (b : Bool) : ℤ := if b then -2 else 2

private def numerator (a : Fin 2 × Bool) : Matrix (Fin 2) (Fin 2) GaussianInt :=
  let s := sign a.2
  if a.1 = 0 then !![⟨1, s⟩, 0; 0, ⟨1, -s⟩] else !![1, s; -s, 1]

private def reduce : GaussianInt →+* ZMod 5 :=
  Zsqrtd.lift ⟨2, by decide⟩

private def column (a : Fin 2 × Bool) : Fin 2 → ZMod 5 :=
  if a.1 = 0 then (if a.2 then ![1, 0] else ![0, 1]) else ![1, -(sign a.2 : ZMod 5)]

private def row (a : Fin 2 × Bool) : Fin 2 → ZMod 5 :=
  if a.1 = 0 then (if a.2 then ![2, 0] else ![0, 2]) else ![1, sign a.2]

-- These are the four rank-one factors and their possible overlaps.
private theorem factors : ∀ a : Fin 2 × Bool,
    reduce.mapMatrix (numerator a) = vecMulVec (column a) (row a) := by
  decide

private theorem link : ∀ a b : Fin 2 × Bool,
    ¬ (a.1 = b.1 ∧ a.2 ≠ b.2) → row a ⬝ᵥ column b ≠ 0 := by
  decide

private theorem start : ∀ a : Fin 2 × Bool, row a ⬝ᵥ (fun _ => 1) ≠ 0 := by
  decide

private theorem separate : ∀ a : Fin 2 × Bool, column a 0 ≠ column a 1 := by
  decide

private theorem action (a : Fin 2 × Bool) (v : Fin 2 → ZMod 5) :
    reduce.mapMatrix (numerator a) *ᵥ v = (row a ⬝ᵥ v) • column a := by
  rw [factors, vecMulVec_mulVec]
  funext i
  exact mul_comm _ _

-- The rightmost letter starts the orbit. Each new letter acts on
-- the direction of its neighbor by a nonzero transition coefficient.
private theorem orbit (a : Fin 2 × Bool) (w : List (Fin 2 × Bool))
    (hc : (a :: w).IsChain (fun l l' => ¬ (l.1 = l'.1 ∧ l.2 ≠ l'.2))) :
    ∃ r : ZMod 5, r ≠ 0 ∧
      reduce.mapMatrix ((a :: w).map numerator).prod *ᵥ (fun _ => 1) = r • column a := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  induction w generalizing a with
  | nil =>
    refine ⟨_, start a, ?_⟩
    rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one, action]
  | cons b w ih =>
    obtain ⟨r, hr, er⟩ := ih b hc.tail
    have hab := link a b (hc.rel_head? (by simp))
    refine ⟨_, mul_ne_zero hr hab, ?_⟩
    rw [List.map_cons, List.prod_cons, map_mul, ← mulVec_mulVec, er, mulVec_smul, action, smul_smul]

private theorem realize (a : Fin 2 × Bool) :
    GaussianInt.toComplex.mapMatrix (numerator a) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((if a.2 then -2 else 2) * Complex.I) •
        (if a.1 = 0 then !![1, 0; 0, -1] else !![0, -Complex.I; Complex.I, 0]) := by
  have es : (sign a.2 : ℂ) = if a.2 then -2 else 2 := by simp [sign, apply_ite Int.cast]
  have eg (x y : ℤ) : GaussianInt.toComplex ⟨x, y⟩ = x + y * Complex.I := rfl
  rw [← es, RingHom.mapMatrix_apply]
  ext i j
  by_cases h : a.1 = 0 <;> fin_cases i <;> fin_cases j <;>
    simp [numerator, h, eg, mul_assoc]

private theorem normalized (w : List (Fin 2 × Bool)) (c : ℂ) :
    (w.map (fun a => c • GaussianInt.toComplex.mapMatrix (numerator a))).prod =
      c ^ w.length • GaussianInt.toComplex.mapMatrix (w.map numerator).prod := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, map_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, List.length_cons, pow_succ']

-- Equal complex row sums would give equal row sums after reduction.
private theorem transfer (M : Matrix (Fin 2) (Fin 2) GaussianInt)
    (z c : ℂ) (hz : z ≠ 0) (hs : z • GaussianInt.toComplex.mapMatrix M = c • 1) :
    (reduce.mapMatrix M *ᵥ (fun _ => 1)) 0 = (reduce.mapMatrix M *ᵥ (fun _ => 1)) 1 := by
  have e := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A *ᵥ (fun _ => 1)) hs
  rw [smul_mulVec, smul_mulVec, one_mulVec] at e
  have h : (GaussianInt.toComplex.mapMatrix M *ᵥ (fun _ => 1)) 0 =
      (GaussianInt.toComplex.mapMatrix M *ᵥ (fun _ => 1)) 1 :=
    mul_left_cancel₀ hz ((congrFun e 0).trans (congrFun e 1).symm)
  simp only [RingHom.mapMatrix_apply, mulVec, dotProduct, map_apply, mul_one,
    ← map_sum] at h ⊢
  exact congrArg reduce (GaussianInt.toComplex_injective h)

end S204Aux

open S204Aux

theorem S204 : QPCP.Statement.S204 := by
  intro w Z Y U hw hc
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  rintro ⟨c, h⟩
  cases w with
  | nil => exact hw rfl
  | cons a w =>
    let z := ((1 / Real.sqrt 5 : ℝ) : ℂ)
    have hu : U = fun b => z • GaussianInt.toComplex.mapMatrix (numerator b) := by
      funext b
      rw [realize]
    rw [hu, normalized] at h
    have hz : z ≠ 0 := by
      unfold z
      exact_mod_cast (by positivity : (1 / Real.sqrt 5 : ℝ) ≠ 0)
    have e := transfer _ _ _ (pow_ne_zero _ hz) h
    obtain ⟨r, hr, er⟩ := orbit a w hc
    rw [er, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at e
    exact separate a (mul_left_cancel₀ hr e)

end QPCP.Proof
