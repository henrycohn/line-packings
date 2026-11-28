module

public import LinePackings.Geometry.Gram.RankThreeAngleReplay

/-! # Composing checks on subtrees of a rank-three Gram certificate -/

@[expose] public section
namespace LinePackings.RankThreeGram
variable {N : ℕ}

/-- An absent grid records that a contraction earlier in the path already
excluded the branch. -/
def Tree.checkToFrom (s : Signs N) (finish : Grid N → Bool) (t : Tree N)
    (g : Option (Grid N)) : Bool :=
  g.elim true (t.checkTo s finish)

def splitChild? (s : Signs N) (g : Option (Grid N)) (n w : ℕ) (i j : Fin N)
    (m : ℤ) (right : Bool) : Option (Grid N) :=
  (g.bind (run s n w)).map fun a =>
    assign a i j (if right then (m, a[i.val][j.val].2) else (a[i.val][j.val].1, m))

theorem Tree.checkToFrom_split_of {s : Signs N} {finish : Grid N → Bool}
    {g : Option (Grid N)} {n w : ℕ} {i j : Fin N} {m : ℤ} {l r : Tree N}
    (hl : l.checkToFrom s finish (splitChild? s g n w i j m false) = true)
    (hr : r.checkToFrom s finish (splitChild? s g n w i j m true) = true) :
    (Tree.split n w i j m l r).checkToFrom s finish g = true := by
  cases g with
  | none => rfl
  | some g =>
    cases h : run s n w g with
    | none => simp only [checkToFrom, Option.elim_some, checkTo, h]
    | some a =>
      simp only [checkToFrom, splitChild?, Option.bind_some, h, Option.map_some,
        Bool.false_eq_true, ite_false, ite_true, Option.elim_some] at hl hr
      simp only [checkToFrom, Option.elim_some, checkTo, h, hl, hr, Bool.and_self]

end LinePackings.RankThreeGram
