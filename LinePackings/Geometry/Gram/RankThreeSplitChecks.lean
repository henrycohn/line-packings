module

public import LinePackings.Geometry.Gram.RankThreeChecker

/-! # Separately checking subtrees after a shared prefix of rank-three contractions -/

@[expose] public section
namespace LinePackings.RankThreeGram
variable {N : ℕ}

def splitChild (s : Signs N) (g : Grid N) (n w : ℕ) (i j : Fin N) (m : ℤ) (right : Bool) : Grid N :=
  let a := (run s n w g).getD g
  let b := a[i.val][j.val]
  assign a i j (if right then (m,b.2) else (b.1,m))

theorem Tree.check_split_of {s : Signs N} {g : Grid N} {n w : ℕ} {i j : Fin N} {m : ℤ}
    {left right : Tree N}
    (hl : left.check s (splitChild s g n w i j m false) = true)
    (hr : right.check s (splitChild s g n w i j m true) = true) :
    (Tree.split n w i j m left right).check s g = true := by
  cases h : run s n w g with
  | none => simp only [Tree.check,h]
  | some a =>
    simpa only [Tree.check,h,Bool.and_eq_true_iff] using (show
        left.check s (assign a i j (a[i.val][j.val].1,m)) = true ∧
        right.check s (assign a i j (m,a[i.val][j.val].2)) = true from by
      simpa only [splitChild,h,Option.getD_some,Bool.false_eq_true,ite_false,ite_true] using And.intro hl hr)

end LinePackings.RankThreeGram
