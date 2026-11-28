module

public import LinePackings.Certificates.Terminal.TwelveGramData
public import LinePackings.Geometry.Peeling.BoundedCatalogueFaces
import Init.Grind.Ring.CommSolver
import Lean.Data.RArray
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The square midpoint identities determine the twelve-line Gram matrix

The difference of two candidate Gram matrices is zero on the diagonal and
on the contacts. Dotting each square's midpoint identity with a vertex gives
a homogeneous equation in the other entries. For each entry we verify a
sparse integer combination of these equations equal to twice that entry.
The generator finds the combinations by first clearing the eighteen square
diagonals. Each of the remaining twenty-four entries is then related to
its own negative by six signed equalities.
-/

@[expose] public section
namespace LinePackings.Certificates.Terminal.Twelve

open Lean.Grind.CommRing (Expr)
open Census (decodeRotationVertex)

private def fixed (i j : Fin 12) : Bool := i == j || (rotation.pattern i j).isSome

private def pairKey (i j : Fin 12) : Fin (12*12) := finProdFinEquiv (min i j, max i j)

private def gramVariable (i j : Fin 12) : Expr :=
  if fixed i j then .intCast 0 else .var (pairKey i j).val

private def signedVariable (w : Fin 24) (k : Fin 12) : Expr :=
  let v := decodeRotationVertex w
  if v.2 then .neg (gramVariable v.1 k) else gramVariable v.1 k

private def squareEquation (q : Fin 9) (v : Fin 12) : Expr :=
  let term := fun k => signedVariable (quadWord q k) v
  .sub (.add (term 0) (term 2)) (.add (term 1) (term 3))

private def combination : List (ℤ × Fin 9 × Fin 12) → Expr
  | [] => .intCast 0
  | (a,q,v) :: rest => .add (.mul (.intCast a) (squareEquation q v)) (combination rest)

private def weights (i j : Fin 12) : List (ℤ × Fin 9 × Fin 12) :=
  let hi := (max i j).val
  (gramRows[hi*(hi+1)/2+(min i j).val]?).getD []

private theorem certificates : ∀ i j,
    (combination (weights i j)).toPoly == (Expr.mul (.intCast 2) (gramVariable i j)).toPoly := by
  decide +kernel

private def context (G : Fin 12 → Fin 12 → ℝ) : Lean.RArray ℝ :=
  Lean.RArray.ofFn (fun k : Fin (12*12) =>
    let v := finProdFinEquiv.symm k
    G v.1 v.2) (by decide)

private theorem eval_variable (G : Fin 12 → Fin 12 → ℝ) (symm : ∀ i j, G i j = G j i)
    (hb : ∀ i j, fixed i j = true → G i j = 0) (i j : Fin 12) :
    (gramVariable i j).denote (context G) = G i j := by
  unfold gramVariable
  split
  · change ((0 : ℤ) : ℝ) = G i j
    simpa only [Int.cast_zero] using (hb i j ‹_›).symm
  · change (context G).get (pairKey i j).val = _
    unfold context
    rw [Lean.RArray.get_ofFn]
    simp only [pairKey, Equiv.symm_apply_apply]
    rcases le_total i j with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, symm j i]

private theorem eval_combination (ctx : Lean.RArray ℝ)
    (h : ∀ q v, (squareEquation q v).denote ctx = 0) (ws : List (ℤ × Fin 9 × Fin 12)) :
    (combination ws).denote ctx = 0 := by
  induction ws with
  | nil =>
    change ((0 : ℤ) : ℝ) = 0
    exact Int.cast_zero
  | cons w ws ih =>
    rcases w with ⟨a,q,v⟩
    change (a : ℝ) * (squareEquation q v).denote ctx + (combination ws).denote ctx = 0
    rw [h, ih, mul_zero, add_zero]

/-- Configurations with the same diagonal and signed edge inner products and
the nine square midpoint identities have identical complete Gram matrices. -/
theorem gram_eq_of_square_midpoints (X Y : Configuration 3 12)
    (hd : ∀ i, inner ℝ (X i) (X i) = inner ℝ (Y i) (Y i))
    (he : ∀ i j, (rotation.pattern i j).isSome → inner ℝ (X i) (X j) = inner ℝ (Y i) (Y j))
    (hx : ∀ j, let p := fun k => liftedPoint X (decodeRotationVertex (quadWord j k))
      p 0 + p 2 = p 1 + p 3)
    (hy : ∀ j, let p := fun k => liftedPoint Y (decodeRotationVertex (quadWord j k))
      p 0 + p 2 = p 1 + p 3) :
    ∀ i j, inner ℝ (X i) (X j) = inner ℝ (Y i) (Y j) := by
  let G i j := inner ℝ (X i) (X j) - inner ℝ (Y i) (Y j)
  have hs i j : G i j = G j i := by
    dsimp only [G]
    rw [real_inner_comm (X i), real_inner_comm (Y i)]
  have hb i j (h : fixed i j = true) : G i j = 0 := by
    rcases Bool.or_eq_true_iff.mp h with hij | hcontact
    · obtain rfl : i = j := beq_iff_eq.mp hij
      exact sub_eq_zero.mpr (hd i)
    · exact sub_eq_zero.mpr (he i j hcontact)
  have hv (w : Fin 24) (k : Fin 12) :
      (signedVariable w k).denote (context G) =
        inner ℝ (liftedPoint X (decodeRotationVertex w)) (X k) -
        inner ℝ (liftedPoint Y (decodeRotationVertex w)) (Y k) := by
    cases hbit : (decodeRotationVertex (N := 12) w).2 <;>
      simp only [signedVariable, liftedPoint, hbit, Bool.false_eq_true, ite_false, ite_true,
        inner_neg_left]
    · exact eval_variable G hs hb _ k
    · change - (gramVariable _ k).denote (context G) = _
      rw [eval_variable G hs hb]
      dsimp only [G]
      ring
  have eqZero (q : Fin 9) (k : Fin 12) : (squareEquation q k).denote (context G) = 0 := by
    let e := fun i => (signedVariable (quadWord q i) k).denote (context G)
    change e 0 + e 2 - (e 1 + e 3) = 0
    dsimp only [e]
    simp_rw [hv]
    have ex := congrArg (fun z => inner ℝ z (X k)) (hx q)
    have ey := congrArg (fun z => inner ℝ z (Y k)) (hy q)
    simp only [inner_add_left] at ex ey
    linarith only [ex, ey]
  intro i j
  have poly := Expr.eq_of_toPoly_eq (context G) _ _ (certificates i j)
  change (combination (weights i j)).denote (context G) =
    ((2 : ℤ) : ℝ) * (gramVariable i j).denote (context G) at poly
  rw [eval_combination _ eqZero, eval_variable G hs hb, Int.cast_ofNat] at poly
  dsimp only [G] at poly
  linarith only [poly]

end LinePackings.Certificates.Terminal.Twelve
