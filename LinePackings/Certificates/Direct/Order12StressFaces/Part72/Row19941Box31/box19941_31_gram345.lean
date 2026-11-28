module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

/-! # Gram checks for row 19941 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_31_gram345_run : box19941_31_gram313_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram313_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram313_right

private def box19941_31_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram313_right 0 0 4 11 (64039745413261) false).map Grid.toRows)
private def box19941_31_gram345_left : Option (Grid 12) := box19941_31_gram345_leftRows.map Grid.ofRows
private theorem box19941_31_gram345_left_eq : splitChild? row19941Orientation.signs box19941_31_gram313_right 0 0 4 11 (64039745413261) false = box19941_31_gram345_left := by decide +kernel

private def box19941_31_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram313_right 0 0 4 11 (64039745413261) true).map Grid.toRows)
private def box19941_31_gram345_right : Option (Grid 12) := box19941_31_gram345_rightRows.map Grid.ofRows
private theorem box19941_31_gram345_right_eq : splitChild? row19941Orientation.signs box19941_31_gram313_right 0 0 4 11 (64039745413261) true = box19941_31_gram345_right := by decide +kernel

private def box19941_31_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram345_left.bind (run row19941Orientation.signs 13 0x51b3b1535362653263203210215353b1534154b343b143ba54b1))).map Grid.toRows)
private def box19941_31_gram346_run0 : Option (Grid 12) := box19941_31_gram346_run0Rows.map Grid.ofRows
private theorem box19941_31_gram346_run0_eq : (box19941_31_gram345_left.bind (run row19941Orientation.signs 13 0x51b3b1535362653263203210215353b1534154b343b143ba54b1)) = box19941_31_gram346_run0 := by decide +kernel

private theorem box19941_31_gram346_run : box19941_31_gram345_left.bind (run row19941Orientation.signs 13 0x51b3b1535362653263203210215353b1534154b343b143ba54b1) = box19941_31_gram346_run0 :=
  box19941_31_gram346_run0_eq

def box19941_31_gram346 : Tree 12 := .close 13 0x51b3b1535362653263203210215353b1534154b343b143ba54b1
private theorem box19941_31_gram346_checked : box19941_31_gram346.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram345_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram346_run (by decide +kernel)

private def box19941_31_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram345_right.bind (run row19941Orientation.signs 15 0x51b3b1535362653263203210215353b1534154b343b143baa3b1a1b454b1))).map Grid.toRows)
private def box19941_31_gram347_run0 : Option (Grid 12) := box19941_31_gram347_run0Rows.map Grid.ofRows
private theorem box19941_31_gram347_run0_eq : (box19941_31_gram345_right.bind (run row19941Orientation.signs 15 0x51b3b1535362653263203210215353b1534154b343b143baa3b1a1b454b1)) = box19941_31_gram347_run0 := by decide +kernel

private theorem box19941_31_gram347_run : box19941_31_gram345_right.bind (run row19941Orientation.signs 15 0x51b3b1535362653263203210215353b1534154b343b143baa3b1a1b454b1) = box19941_31_gram347_run0 :=
  box19941_31_gram347_run0_eq

def box19941_31_gram347 : Tree 12 := .close 15 0x51b3b1535362653263203210215353b1534154b343b143baa3b1a1b454b1
private theorem box19941_31_gram347_checked : box19941_31_gram347.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram345_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram347_run (by decide +kernel)

def box19941_31_gram345 : Tree 12 := .split 0 0x0 4 11 (64039745413261) box19941_31_gram346 box19941_31_gram347
theorem box19941_31_gram345_checked : box19941_31_gram345.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram313_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram345_run box19941_31_gram345_left_eq box19941_31_gram345_right_eq box19941_31_gram346_checked box19941_31_gram347_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
