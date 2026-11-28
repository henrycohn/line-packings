module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

/-! # Gram checks for row 19941 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_24_gram346_run : box19941_24_gram222_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram222_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram222_right

private def box19941_24_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram222_right 0 0 1 11 (72042579107136) false).map Grid.toRows)
private def box19941_24_gram346_left : Option (Grid 12) := box19941_24_gram346_leftRows.map Grid.ofRows
private theorem box19941_24_gram346_left_eq : splitChild? row19941Orientation.signs box19941_24_gram222_right 0 0 1 11 (72042579107136) false = box19941_24_gram346_left := by decide +kernel

private def box19941_24_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram222_right 0 0 1 11 (72042579107136) true).map Grid.toRows)
private def box19941_24_gram346_right : Option (Grid 12) := box19941_24_gram346_rightRows.map Grid.ofRows
private theorem box19941_24_gram346_right_eq : splitChild? row19941Orientation.signs box19941_24_gram222_right 0 0 1 11 (72042579107136) true = box19941_24_gram346_right := by decide +kernel

private def box19941_24_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram346_left.bind (run row19941Orientation.signs 3 0xb253b352b231))).map Grid.toRows)
private def box19941_24_gram347_run0 : Option (Grid 12) := box19941_24_gram347_run0Rows.map Grid.ofRows
private theorem box19941_24_gram347_run0_eq : (box19941_24_gram346_left.bind (run row19941Orientation.signs 3 0xb253b352b231)) = box19941_24_gram347_run0 := by decide +kernel

private theorem box19941_24_gram347_run : box19941_24_gram346_left.bind (run row19941Orientation.signs 3 0xb253b352b231) = box19941_24_gram347_run0 :=
  box19941_24_gram347_run0_eq

def box19941_24_gram347 : Tree 12 := .close 3 0xb253b352b231
private theorem box19941_24_gram347_checked : box19941_24_gram347.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram346_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram347_run (by decide +kernel)

private def box19941_24_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram346_right.bind (run row19941Orientation.signs 7 0xb152b2312130321021b5b253b251))).map Grid.toRows)
private def box19941_24_gram348_run0 : Option (Grid 12) := box19941_24_gram348_run0Rows.map Grid.ofRows
private theorem box19941_24_gram348_run0_eq : (box19941_24_gram346_right.bind (run row19941Orientation.signs 7 0xb152b2312130321021b5b253b251)) = box19941_24_gram348_run0 := by decide +kernel

private theorem box19941_24_gram348_run : box19941_24_gram346_right.bind (run row19941Orientation.signs 7 0xb152b2312130321021b5b253b251) = box19941_24_gram348_run0 :=
  box19941_24_gram348_run0_eq

def box19941_24_gram348 : Tree 12 := .close 7 0xb152b2312130321021b5b253b251
private theorem box19941_24_gram348_checked : box19941_24_gram348.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram346_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram348_run (by decide +kernel)

def box19941_24_gram346 : Tree 12 := .split 0 0x0 1 11 (72042579107136) box19941_24_gram347 box19941_24_gram348
theorem box19941_24_gram346_checked : box19941_24_gram346.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram222_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram346_run box19941_24_gram346_left_eq box19941_24_gram346_right_eq box19941_24_gram347_checked box19941_24_gram348_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
