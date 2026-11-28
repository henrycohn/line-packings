module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.Bounds

/-! # Gram checks for row 19941 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_23_gram344_run : box19941_23_gram216_right.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram216_right :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram216_right

private def box19941_23_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram216_right 0 0 1 11 (71586646132273) false).map Grid.toRows)
private def box19941_23_gram344_left : Option (Grid 12) := box19941_23_gram344_leftRows.map Grid.ofRows
private theorem box19941_23_gram344_left_eq : splitChild? row19941Orientation.signs box19941_23_gram216_right 0 0 1 11 (71586646132273) false = box19941_23_gram344_left := by decide +kernel

private def box19941_23_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram216_right 0 0 1 11 (71586646132273) true).map Grid.toRows)
private def box19941_23_gram344_right : Option (Grid 12) := box19941_23_gram344_rightRows.map Grid.ofRows
private theorem box19941_23_gram344_right_eq : splitChild? row19941Orientation.signs box19941_23_gram216_right 0 0 1 11 (71586646132273) true = box19941_23_gram344_right := by decide +kernel

private def box19941_23_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram344_left.bind (run row19941Orientation.signs 3 0xb253b352b231))).map Grid.toRows)
private def box19941_23_gram345_run0 : Option (Grid 12) := box19941_23_gram345_run0Rows.map Grid.ofRows
private theorem box19941_23_gram345_run0_eq : (box19941_23_gram344_left.bind (run row19941Orientation.signs 3 0xb253b352b231)) = box19941_23_gram345_run0 := by decide +kernel

private theorem box19941_23_gram345_run : box19941_23_gram344_left.bind (run row19941Orientation.signs 3 0xb253b352b231) = box19941_23_gram345_run0 :=
  box19941_23_gram345_run0_eq

def box19941_23_gram345 : Tree 12 := .close 3 0xb253b352b231
private theorem box19941_23_gram345_checked : box19941_23_gram345.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram344_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram345_run (by decide +kernel)

private def box19941_23_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram344_right.bind (run row19941Orientation.signs 7 0xb152b2312130321021b5b253b251))).map Grid.toRows)
private def box19941_23_gram346_run0 : Option (Grid 12) := box19941_23_gram346_run0Rows.map Grid.ofRows
private theorem box19941_23_gram346_run0_eq : (box19941_23_gram344_right.bind (run row19941Orientation.signs 7 0xb152b2312130321021b5b253b251)) = box19941_23_gram346_run0 := by decide +kernel

private theorem box19941_23_gram346_run : box19941_23_gram344_right.bind (run row19941Orientation.signs 7 0xb152b2312130321021b5b253b251) = box19941_23_gram346_run0 :=
  box19941_23_gram346_run0_eq

def box19941_23_gram346 : Tree 12 := .close 7 0xb152b2312130321021b5b253b251
private theorem box19941_23_gram346_checked : box19941_23_gram346.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram344_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram346_run (by decide +kernel)

def box19941_23_gram344 : Tree 12 := .split 0 0x0 1 11 (71586646132273) box19941_23_gram345 box19941_23_gram346
theorem box19941_23_gram344_checked : box19941_23_gram344.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram216_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram344_run box19941_23_gram344_left_eq box19941_23_gram344_right_eq box19941_23_gram345_checked box19941_23_gram346_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
