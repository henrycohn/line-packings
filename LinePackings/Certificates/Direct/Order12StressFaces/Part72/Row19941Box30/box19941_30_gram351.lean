module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

/-! # Gram checks for row 19941 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_30_gram351_run : box19941_30_gram321_right.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram321_right :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram321_right

private def box19941_30_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram321_right 0 0 4 11 (63558453405296) false).map Grid.toRows)
private def box19941_30_gram351_left : Option (Grid 12) := box19941_30_gram351_leftRows.map Grid.ofRows
private theorem box19941_30_gram351_left_eq : splitChild? row19941Orientation.signs box19941_30_gram321_right 0 0 4 11 (63558453405296) false = box19941_30_gram351_left := by decide +kernel

private def box19941_30_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram321_right 0 0 4 11 (63558453405296) true).map Grid.toRows)
private def box19941_30_gram351_right : Option (Grid 12) := box19941_30_gram351_rightRows.map Grid.ofRows
private theorem box19941_30_gram351_right_eq : splitChild? row19941Orientation.signs box19941_30_gram321_right 0 0 4 11 (63558453405296) true = box19941_30_gram351_right := by decide +kernel

private def box19941_30_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram351_left.bind (run row19941Orientation.signs 10 0x5362653263203210215353b1534143b143ba54b1))).map Grid.toRows)
private def box19941_30_gram352_run0 : Option (Grid 12) := box19941_30_gram352_run0Rows.map Grid.ofRows
private theorem box19941_30_gram352_run0_eq : (box19941_30_gram351_left.bind (run row19941Orientation.signs 10 0x5362653263203210215353b1534143b143ba54b1)) = box19941_30_gram352_run0 := by decide +kernel

private theorem box19941_30_gram352_run : box19941_30_gram351_left.bind (run row19941Orientation.signs 10 0x5362653263203210215353b1534143b143ba54b1) = box19941_30_gram352_run0 :=
  box19941_30_gram352_run0_eq

def box19941_30_gram352 : Tree 12 := .close 10 0x5362653263203210215353b1534143b143ba54b1
private theorem box19941_30_gram352_checked : box19941_30_gram352.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram351_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram352_run (by decide +kernel)

private def box19941_30_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram351_right.bind (run row19941Orientation.signs 12 0x5362653263203210215353b1534143b143baa3b1a1b454b1))).map Grid.toRows)
private def box19941_30_gram353_run0 : Option (Grid 12) := box19941_30_gram353_run0Rows.map Grid.ofRows
private theorem box19941_30_gram353_run0_eq : (box19941_30_gram351_right.bind (run row19941Orientation.signs 12 0x5362653263203210215353b1534143b143baa3b1a1b454b1)) = box19941_30_gram353_run0 := by decide +kernel

private theorem box19941_30_gram353_run : box19941_30_gram351_right.bind (run row19941Orientation.signs 12 0x5362653263203210215353b1534143b143baa3b1a1b454b1) = box19941_30_gram353_run0 :=
  box19941_30_gram353_run0_eq

def box19941_30_gram353 : Tree 12 := .close 12 0x5362653263203210215353b1534143b143baa3b1a1b454b1
private theorem box19941_30_gram353_checked : box19941_30_gram353.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram351_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram353_run (by decide +kernel)

def box19941_30_gram351 : Tree 12 := .split 0 0x0 4 11 (63558453405296) box19941_30_gram352 box19941_30_gram353
theorem box19941_30_gram351_checked : box19941_30_gram351.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram321_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram351_run box19941_30_gram351_left_eq box19941_30_gram351_right_eq box19941_30_gram352_checked box19941_30_gram353_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
