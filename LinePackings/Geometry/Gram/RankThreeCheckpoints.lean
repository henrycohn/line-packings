module

public import LinePackings.Geometry.Gram.RankThreeAngleSplitChecks
public import Lean.ToExpr

/-! # Checked intermediate states for rank-three Gram arithmetic

The generator proposes a concrete grid after a short block of contractions.
Each equality with the computed grid is checked in the kernel. The final
proof composes those equalities and the original tree checks.
-/

@[expose] public section
namespace LinePackings.RankThreeGram

variable {N : ℕ}

def Grid.toRows (g : Grid N) : Array (Array ScaledIntervals.Bounds) :=
  g.toArray.map (·.toArray)

def Grid.ofRows (rows : Array (Array ScaledIntervals.Bounds)) : Grid N :=
  Vector.ofFn fun i => Vector.ofFn fun j => (rows[i.val]?.getD #[])[j.val]?.getD (0, 0)

private theorem run_add (s : Signs N) (n m w : ℕ) (g : Grid N) :
    run s (n + m) w g = (run s n w g).bind (run s m (w >>> (16 * n))) := by
  induction n generalizing w g with
  | zero => simp [run]
  | succ n ih =>
    simp only [Nat.succ_add, run, Option.bind_assoc]
    congr 1
    funext h
    rw [ih, ← Nat.shiftRight_add, Nat.mul_succ, Nat.add_comm (16 * n)]

theorem run_from_zero (s : Signs N) (w : ℕ) (g : Option (Grid N)) :
    g.bind (run s 0 w) = g := by
  cases g <;> rfl

/-- Compose two verified blocks without reducing the combined program. -/
theorem run_from_eq (s : Signs N) (n m w : ℕ)
    {g a b : Option (Grid N)} (h₁ : g.bind (run s n w) = a)
    (h₂ : a.bind (run s m (w >>> (16 * n))) = b) :
    g.bind (run s (n + m) w) = b := by
  have happ : g.bind (run s (n + m) w) =
      (g.bind (run s n w)).bind (run s m (w >>> (16 * n))) := by
    cases g with
    | none => rfl
    | some g => exact run_add s n m w g
  exact happ.trans ((congrArg (·.bind (run s m (w >>> (16 * n)))) h₁).trans h₂)

theorem Tree.checkToFrom_congr {t : Tree N} {s : Signs N} {f : Grid N → Bool}
    {g a : Option (Grid N)} (hg : g = a) (h : t.checkToFrom s f a = true) :
    t.checkToFrom s f g = true :=
  (congrArg (t.checkToFrom s f) hg).trans h

theorem Tree.checkToFrom_close_eq {s : Signs N} {f : Grid N → Bool} {n w : ℕ}
    {g a : Option (Grid N)} (h : g.bind (run s n w) = a) (hf : a.elim true f = true) :
    (Tree.close n w).checkToFrom s f g = true := by
  cases g
  · rfl
  · exact (congrArg (·.elim true f) h).trans hf

theorem Tree.checkToFrom_split_eq {s : Signs N} {f : Grid N → Bool}
    {n w : ℕ} {i j : Fin N} {m : ℤ} {l r : Tree N} {g a gl gr : Option (Grid N)}
    (hrun : g.bind (run s n w) = a)
    (hgl : splitChild? s a 0 0 i j m false = gl)
    (hgr : splitChild? s a 0 0 i j m true = gr)
    (hl : l.checkToFrom s f gl = true) (hr : r.checkToFrom s f gr = true) :
    (Tree.split n w i j m l r).checkToFrom s f g = true := by
  have hchild (side : Bool) : splitChild? s g n w i j m side = splitChild? s a 0 0 i j m side := by
    simp only [splitChild?, hrun, run_from_zero]
  exact Tree.checkToFrom_split_of
    (Tree.checkToFrom_congr ((hchild false).trans hgl) hl)
    (Tree.checkToFrom_congr ((hchild true).trans hgr) hr)

theorem CoherenceTree.withAngles_box_of_eq {p : ScaledGramReplay.Pattern N} {s : Signs N}
    {cuts : List (AngleCut N)} {finish : ScaledIntervals.Bounds → Grid N → Bool}
    {b : ScaledIntervals.Bounds} {t : Tree N} {g : Option (Grid N)}
    (hg : some (angleStart p cuts b) = g) (proof : t.checkToFrom s (finish b) g = true) :
    (CoherenceTree.box t).withAngles p s cuts finish b = true :=
  Tree.checkToFrom_congr hg proof

end LinePackings.RankThreeGram
