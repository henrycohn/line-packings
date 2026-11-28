module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

/-! # Gram checks for row 19941 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_28_gram329_run : box19941_28_gram273_right.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram273_right :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram273_right

private def box19941_28_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram273_right 0 0 4 11 (51324154950001) false).map Grid.toRows)
private def box19941_28_gram329_left : Option (Grid 12) := box19941_28_gram329_leftRows.map Grid.ofRows
private theorem box19941_28_gram329_left_eq : splitChild? row19941Orientation.signs box19941_28_gram273_right 0 0 4 11 (51324154950001) false = box19941_28_gram329_left := by decide +kernel

private def box19941_28_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram273_right 0 0 4 11 (51324154950001) true).map Grid.toRows)
private def box19941_28_gram329_right : Option (Grid 12) := box19941_28_gram329_rightRows.map Grid.ofRows
private theorem box19941_28_gram329_right_eq : splitChild? row19941Orientation.signs box19941_28_gram273_right 0 0 4 11 (51324154950001) true = box19941_28_gram329_right := by decide +kernel

private def box19941_28_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram329_left.bind (run row19941Orientation.signs 7 0xb15454b3b45343b1543143ba54b1))).map Grid.toRows)
private def box19941_28_gram330_run0 : Option (Grid 12) := box19941_28_gram330_run0Rows.map Grid.ofRows
private theorem box19941_28_gram330_run0_eq : (box19941_28_gram329_left.bind (run row19941Orientation.signs 7 0xb15454b3b45343b1543143ba54b1)) = box19941_28_gram330_run0 := by decide +kernel

private theorem box19941_28_gram330_run : box19941_28_gram329_left.bind (run row19941Orientation.signs 7 0xb15454b3b45343b1543143ba54b1) = box19941_28_gram330_run0 :=
  box19941_28_gram330_run0_eq

def box19941_28_gram330 : Tree 12 := .close 7 0xb15454b3b45343b1543143ba54b1
private theorem box19941_28_gram330_checked : box19941_28_gram330.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram329_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram330_run (by decide +kernel)

private def box19941_28_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram329_right.bind (run row19941Orientation.signs 7 0x543154b343b143bab34143b554b1))).map Grid.toRows)
private def box19941_28_gram331_run0 : Option (Grid 12) := box19941_28_gram331_run0Rows.map Grid.ofRows
private theorem box19941_28_gram331_run0_eq : (box19941_28_gram329_right.bind (run row19941Orientation.signs 7 0x543154b343b143bab34143b554b1)) = box19941_28_gram331_run0 := by decide +kernel

private theorem box19941_28_gram331_run : box19941_28_gram329_right.bind (run row19941Orientation.signs 7 0x543154b343b143bab34143b554b1) = box19941_28_gram331_run0 :=
  box19941_28_gram331_run0_eq

def box19941_28_gram331 : Tree 12 := .close 7 0x543154b343b143bab34143b554b1
private theorem box19941_28_gram331_checked : box19941_28_gram331.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram329_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram331_run (by decide +kernel)

def box19941_28_gram329 : Tree 12 := .split 0 0x0 4 11 (51324154950001) box19941_28_gram330 box19941_28_gram331
theorem box19941_28_gram329_checked : box19941_28_gram329.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram273_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram329_run box19941_28_gram329_left_eq box19941_28_gram329_right_eq box19941_28_gram330_checked box19941_28_gram331_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
