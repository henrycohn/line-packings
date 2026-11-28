module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

/-! # Gram checks for row 19941 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_27_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram249_right.bind (run row19941Orientation.signs 1 0x43ba))).map Grid.toRows)
private def box19941_27_gram303_run0 : Option (Grid 12) := box19941_27_gram303_run0Rows.map Grid.ofRows
private theorem box19941_27_gram303_run0_eq : (box19941_27_gram249_right.bind (run row19941Orientation.signs 1 0x43ba)) = box19941_27_gram303_run0 := by decide +kernel

private theorem box19941_27_gram303_run : box19941_27_gram249_right.bind (run row19941Orientation.signs 1 0x43ba) = box19941_27_gram303_run0 :=
  box19941_27_gram303_run0_eq

private def box19941_27_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram303_run0 0 0 4 11 (50821322375375) false).map Grid.toRows)
private def box19941_27_gram303_left : Option (Grid 12) := box19941_27_gram303_leftRows.map Grid.ofRows
private theorem box19941_27_gram303_left_eq : splitChild? row19941Orientation.signs box19941_27_gram303_run0 0 0 4 11 (50821322375375) false = box19941_27_gram303_left := by decide +kernel

private def box19941_27_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram303_run0 0 0 4 11 (50821322375375) true).map Grid.toRows)
private def box19941_27_gram303_right : Option (Grid 12) := box19941_27_gram303_rightRows.map Grid.ofRows
private theorem box19941_27_gram303_right_eq : splitChild? row19941Orientation.signs box19941_27_gram303_run0 0 0 4 11 (50821322375375) true = box19941_27_gram303_right := by decide +kernel

private def box19941_27_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram303_left.bind (run row19941Orientation.signs 3 0x10b3b04343b1))).map Grid.toRows)
private def box19941_27_gram304_run0 : Option (Grid 12) := box19941_27_gram304_run0Rows.map Grid.ofRows
private theorem box19941_27_gram304_run0_eq : (box19941_27_gram303_left.bind (run row19941Orientation.signs 3 0x10b3b04343b1)) = box19941_27_gram304_run0 := by decide +kernel

private theorem box19941_27_gram304_run : box19941_27_gram303_left.bind (run row19941Orientation.signs 3 0x10b3b04343b1) = box19941_27_gram304_run0 :=
  box19941_27_gram304_run0_eq

def box19941_27_gram304 : Tree 12 := .close 3 0x10b3b04343b1
private theorem box19941_27_gram304_checked : box19941_27_gram304.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram303_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram304_run (by decide +kernel)

private def box19941_27_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram303_right.bind (run row19941Orientation.signs 4 0x10b3b04343b143ba))).map Grid.toRows)
private def box19941_27_gram305_run0 : Option (Grid 12) := box19941_27_gram305_run0Rows.map Grid.ofRows
private theorem box19941_27_gram305_run0_eq : (box19941_27_gram303_right.bind (run row19941Orientation.signs 4 0x10b3b04343b143ba)) = box19941_27_gram305_run0 := by decide +kernel

private theorem box19941_27_gram305_run : box19941_27_gram303_right.bind (run row19941Orientation.signs 4 0x10b3b04343b143ba) = box19941_27_gram305_run0 :=
  box19941_27_gram305_run0_eq

def box19941_27_gram305 : Tree 12 := .close 4 0x10b3b04343b143ba
private theorem box19941_27_gram305_checked : box19941_27_gram305.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram303_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram305_run (by decide +kernel)

def box19941_27_gram303 : Tree 12 := .split 1 0x43ba 4 11 (50821322375375) box19941_27_gram304 box19941_27_gram305
theorem box19941_27_gram303_checked : box19941_27_gram303.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram249_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram303_run box19941_27_gram303_left_eq box19941_27_gram303_right_eq box19941_27_gram304_checked box19941_27_gram305_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
