module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

/-! # Gram checks for row 19941 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_29_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram311_right.bind (run row19941Orientation.signs 1 0x43ba))).map Grid.toRows)
private def box19941_29_gram333_run0 : Option (Grid 12) := box19941_29_gram333_run0Rows.map Grid.ofRows
private theorem box19941_29_gram333_run0_eq : (box19941_29_gram311_right.bind (run row19941Orientation.signs 1 0x43ba)) = box19941_29_gram333_run0 := by decide +kernel

private theorem box19941_29_gram333_run : box19941_29_gram311_right.bind (run row19941Orientation.signs 1 0x43ba) = box19941_29_gram333_run0 :=
  box19941_29_gram333_run0_eq

private def box19941_29_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram333_run0 0 0 4 11 (63077555366089) false).map Grid.toRows)
private def box19941_29_gram333_left : Option (Grid 12) := box19941_29_gram333_leftRows.map Grid.ofRows
private theorem box19941_29_gram333_left_eq : splitChild? row19941Orientation.signs box19941_29_gram333_run0 0 0 4 11 (63077555366089) false = box19941_29_gram333_left := by decide +kernel

private def box19941_29_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram333_run0 0 0 4 11 (63077555366089) true).map Grid.toRows)
private def box19941_29_gram333_right : Option (Grid 12) := box19941_29_gram333_rightRows.map Grid.ofRows
private theorem box19941_29_gram333_right_eq : splitChild? row19941Orientation.signs box19941_29_gram333_run0 0 0 4 11 (63077555366089) true = box19941_29_gram333_right := by decide +kernel

private def box19941_29_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram333_left.bind (run row19941Orientation.signs 6 0x51b3b153534154b354b143b1))).map Grid.toRows)
private def box19941_29_gram334_run0 : Option (Grid 12) := box19941_29_gram334_run0Rows.map Grid.ofRows
private theorem box19941_29_gram334_run0_eq : (box19941_29_gram333_left.bind (run row19941Orientation.signs 6 0x51b3b153534154b354b143b1)) = box19941_29_gram334_run0 := by decide +kernel

private theorem box19941_29_gram334_run : box19941_29_gram333_left.bind (run row19941Orientation.signs 6 0x51b3b153534154b354b143b1) = box19941_29_gram334_run0 :=
  box19941_29_gram334_run0_eq

def box19941_29_gram334 : Tree 12 := .close 6 0x51b3b153534154b354b143b1
private theorem box19941_29_gram334_checked : box19941_29_gram334.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram333_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram334_run (by decide +kernel)

private def box19941_29_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram333_right.bind (run row19941Orientation.signs 7 0x51b3b153534154b343b143ba54b1))).map Grid.toRows)
private def box19941_29_gram335_run0 : Option (Grid 12) := box19941_29_gram335_run0Rows.map Grid.ofRows
private theorem box19941_29_gram335_run0_eq : (box19941_29_gram333_right.bind (run row19941Orientation.signs 7 0x51b3b153534154b343b143ba54b1)) = box19941_29_gram335_run0 := by decide +kernel

private theorem box19941_29_gram335_run : box19941_29_gram333_right.bind (run row19941Orientation.signs 7 0x51b3b153534154b343b143ba54b1) = box19941_29_gram335_run0 :=
  box19941_29_gram335_run0_eq

def box19941_29_gram335 : Tree 12 := .close 7 0x51b3b153534154b343b143ba54b1
private theorem box19941_29_gram335_checked : box19941_29_gram335.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram333_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram335_run (by decide +kernel)

def box19941_29_gram333 : Tree 12 := .split 1 0x43ba 4 11 (63077555366089) box19941_29_gram334 box19941_29_gram335
theorem box19941_29_gram333_checked : box19941_29_gram333.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram311_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram333_run box19941_29_gram333_left_eq box19941_29_gram333_right_eq box19941_29_gram334_checked box19941_29_gram335_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
