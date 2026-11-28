module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Box15.Bounds

/-! # Gram checks for row 26356 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26356_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram0_left.bind (run row26356Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26356_15_gram1_run0 : Option (Grid 12) := box26356_15_gram1_run0Rows.map Grid.ofRows
private theorem box26356_15_gram1_run0_eq : (box26356_15_gram0_left.bind (run row26356Orientation.signs 1 0x7340)) = box26356_15_gram1_run0 := by decide +kernel

private theorem box26356_15_gram1_run : box26356_15_gram0_left.bind (run row26356Orientation.signs 1 0x7340) = box26356_15_gram1_run0 :=
  box26356_15_gram1_run0_eq

private def box26356_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram1_run0 0 0 4 7 (-121726370613166) false).map Grid.toRows)
private def box26356_15_gram1_left : Option (Grid 12) := box26356_15_gram1_leftRows.map Grid.ofRows
private theorem box26356_15_gram1_left_eq : splitChild? row26356Orientation.signs box26356_15_gram1_run0 0 0 4 7 (-121726370613166) false = box26356_15_gram1_left := by decide +kernel

private def box26356_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram1_run0 0 0 4 7 (-121726370613166) true).map Grid.toRows)
private def box26356_15_gram1_right : Option (Grid 12) := box26356_15_gram1_rightRows.map Grid.ofRows
private theorem box26356_15_gram1_right_eq : splitChild? row26356Orientation.signs box26356_15_gram1_run0 0 0 4 7 (-121726370613166) true = box26356_15_gram1_right := by decide +kernel

private def box26356_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram1_left.bind (run row26356Orientation.signs 26 0x70949074905450735341749054907340743054107094905450415410507373407430543070945073734074307094905350737340))).map Grid.toRows)
private def box26356_15_gram2_run0 : Option (Grid 12) := box26356_15_gram2_run0Rows.map Grid.ofRows
private theorem box26356_15_gram2_run0_eq : (box26356_15_gram1_left.bind (run row26356Orientation.signs 26 0x70949074905450735341749054907340743054107094905450415410507373407430543070945073734074307094905350737340)) = box26356_15_gram2_run0 := by decide +kernel

private theorem box26356_15_gram2_run : box26356_15_gram1_left.bind (run row26356Orientation.signs 26 0x70949074905450735341749054907340743054107094905450415410507373407430543070945073734074307094905350737340) = box26356_15_gram2_run0 :=
  box26356_15_gram2_run0_eq

def box26356_15_gram2 : Tree 12 := .close 26 0x70949074905450735341749054907340743054107094905450415410507373407430543070945073734074307094905350737340
private theorem box26356_15_gram2_checked : box26356_15_gram2.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box26356_15_gram2_run (by decide +kernel)

private def box26356_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram1_right.bind (run row26356Orientation.signs 1 0x5074))).map Grid.toRows)
private def box26356_15_gram3_run0 : Option (Grid 12) := box26356_15_gram3_run0Rows.map Grid.ofRows
private theorem box26356_15_gram3_run0_eq : (box26356_15_gram1_right.bind (run row26356Orientation.signs 1 0x5074)) = box26356_15_gram3_run0 := by decide +kernel

private theorem box26356_15_gram3_run : box26356_15_gram1_right.bind (run row26356Orientation.signs 1 0x5074) = box26356_15_gram3_run0 :=
  box26356_15_gram3_run0_eq

private def box26356_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram3_run0 0 0 0 7 (74831993377561) false).map Grid.toRows)
private def box26356_15_gram3_left : Option (Grid 12) := box26356_15_gram3_leftRows.map Grid.ofRows
private theorem box26356_15_gram3_left_eq : splitChild? row26356Orientation.signs box26356_15_gram3_run0 0 0 0 7 (74831993377561) false = box26356_15_gram3_left := by decide +kernel

private def box26356_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram3_run0 0 0 0 7 (74831993377561) true).map Grid.toRows)
private def box26356_15_gram3_right : Option (Grid 12) := box26356_15_gram3_rightRows.map Grid.ofRows
private theorem box26356_15_gram3_right_eq : splitChild? row26356Orientation.signs box26356_15_gram3_run0 0 0 0 7 (74831993377561) true = box26356_15_gram3_right := by decide +kernel

private def box26356_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram3_left.bind (run row26356Orientation.signs 2 0x50415470))).map Grid.toRows)
private def box26356_15_gram4_run0 : Option (Grid 12) := box26356_15_gram4_run0Rows.map Grid.ofRows
private theorem box26356_15_gram4_run0_eq : (box26356_15_gram3_left.bind (run row26356Orientation.signs 2 0x50415470)) = box26356_15_gram4_run0 := by decide +kernel

private theorem box26356_15_gram4_run : box26356_15_gram3_left.bind (run row26356Orientation.signs 2 0x50415470) = box26356_15_gram4_run0 :=
  box26356_15_gram4_run0_eq

def box26356_15_gram4 : Tree 12 := .close 2 0x50415470
private theorem box26356_15_gram4_checked : box26356_15_gram4.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box26356_15_gram4_run (by decide +kernel)

private def box26356_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram3_right.bind (run row26356Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26356_15_gram5_run0 : Option (Grid 12) := box26356_15_gram5_run0Rows.map Grid.ofRows
private theorem box26356_15_gram5_run0_eq : (box26356_15_gram3_right.bind (run row26356Orientation.signs 1 0x7130)) = box26356_15_gram5_run0 := by decide +kernel

private theorem box26356_15_gram5_run : box26356_15_gram3_right.bind (run row26356Orientation.signs 1 0x7130) = box26356_15_gram5_run0 :=
  box26356_15_gram5_run0_eq

private def box26356_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram5_run0 0 0 4 7 (-77740127095029) false).map Grid.toRows)
private def box26356_15_gram5_left : Option (Grid 12) := box26356_15_gram5_leftRows.map Grid.ofRows
private theorem box26356_15_gram5_left_eq : splitChild? row26356Orientation.signs box26356_15_gram5_run0 0 0 4 7 (-77740127095029) false = box26356_15_gram5_left := by decide +kernel

private def box26356_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram5_run0 0 0 4 7 (-77740127095029) true).map Grid.toRows)
private def box26356_15_gram5_right : Option (Grid 12) := box26356_15_gram5_rightRows.map Grid.ofRows
private theorem box26356_15_gram5_right_eq : splitChild? row26356Orientation.signs box26356_15_gram5_run0 0 0 4 7 (-77740127095029) true = box26356_15_gram5_right := by decide +kernel

private def box26356_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram5_left.bind (run row26356Orientation.signs 5 0x70949074905454717140))).map Grid.toRows)
private def box26356_15_gram6_run0 : Option (Grid 12) := box26356_15_gram6_run0Rows.map Grid.ofRows
private theorem box26356_15_gram6_run0_eq : (box26356_15_gram5_left.bind (run row26356Orientation.signs 5 0x70949074905454717140)) = box26356_15_gram6_run0 := by decide +kernel

private theorem box26356_15_gram6_run : box26356_15_gram5_left.bind (run row26356Orientation.signs 5 0x70949074905454717140) = box26356_15_gram6_run0 :=
  box26356_15_gram6_run0_eq

def box26356_15_gram6 : Tree 12 := .close 5 0x70949074905454717140
private theorem box26356_15_gram6_checked : box26356_15_gram6.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box26356_15_gram6_run (by decide +kernel)

private def box26356_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram5_right.bind (run row26356Orientation.signs 4 0x9754547174517140))).map Grid.toRows)
private def box26356_15_gram7_run0 : Option (Grid 12) := box26356_15_gram7_run0Rows.map Grid.ofRows
private theorem box26356_15_gram7_run0_eq : (box26356_15_gram5_right.bind (run row26356Orientation.signs 4 0x9754547174517140)) = box26356_15_gram7_run0 := by decide +kernel

private theorem box26356_15_gram7_run : box26356_15_gram5_right.bind (run row26356Orientation.signs 4 0x9754547174517140) = box26356_15_gram7_run0 :=
  box26356_15_gram7_run0_eq

def box26356_15_gram7 : Tree 12 := .close 4 0x9754547174517140
private theorem box26356_15_gram7_checked : box26356_15_gram7.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box26356_15_gram7_run (by decide +kernel)

def box26356_15_gram5 : Tree 12 := .split 1 0x7130 4 7 (-77740127095029) box26356_15_gram6 box26356_15_gram7
private theorem box26356_15_gram5_checked : box26356_15_gram5.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box26356_15_gram5_run box26356_15_gram5_left_eq box26356_15_gram5_right_eq box26356_15_gram6_checked box26356_15_gram7_checked

def box26356_15_gram3 : Tree 12 := .split 1 0x5074 0 7 (74831993377561) box26356_15_gram4 box26356_15_gram5
private theorem box26356_15_gram3_checked : box26356_15_gram3.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box26356_15_gram3_run box26356_15_gram3_left_eq box26356_15_gram3_right_eq box26356_15_gram4_checked box26356_15_gram5_checked

def box26356_15_gram1 : Tree 12 := .split 1 0x7340 4 7 (-121726370613166) box26356_15_gram2 box26356_15_gram3
theorem box26356_15_gram1_checked : box26356_15_gram1.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box26356_15_gram1_run box26356_15_gram1_left_eq box26356_15_gram1_right_eq box26356_15_gram2_checked box26356_15_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
