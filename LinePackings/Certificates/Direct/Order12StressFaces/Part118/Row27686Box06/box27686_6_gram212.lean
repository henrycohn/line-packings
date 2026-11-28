module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_6_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram211_left.bind (run row27686Orientation.signs 2 0x71a3a371))).map Grid.toRows)
private def box27686_6_gram212_run0 : Option (Grid 12) := box27686_6_gram212_run0Rows.map Grid.ofRows
private theorem box27686_6_gram212_run0_eq : (box27686_6_gram211_left.bind (run row27686Orientation.signs 2 0x71a3a371)) = box27686_6_gram212_run0 := by decide +kernel

private theorem box27686_6_gram212_run : box27686_6_gram211_left.bind (run row27686Orientation.signs 2 0x71a3a371) = box27686_6_gram212_run0 :=
  box27686_6_gram212_run0_eq

private def box27686_6_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram212_run0 0 0 1 10 (158017747898744) false).map Grid.toRows)
private def box27686_6_gram212_left : Option (Grid 12) := box27686_6_gram212_leftRows.map Grid.ofRows
private theorem box27686_6_gram212_left_eq : splitChild? row27686Orientation.signs box27686_6_gram212_run0 0 0 1 10 (158017747898744) false = box27686_6_gram212_left := by decide +kernel

private def box27686_6_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram212_run0 0 0 1 10 (158017747898744) true).map Grid.toRows)
private def box27686_6_gram212_right : Option (Grid 12) := box27686_6_gram212_rightRows.map Grid.ofRows
private theorem box27686_6_gram212_right_eq : splitChild? row27686Orientation.signs box27686_6_gram212_run0 0 0 1 10 (158017747898744) true = box27686_6_gram212_right := by decide +kernel

private theorem box27686_6_gram213_run : box27686_6_gram212_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram212_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram212_left

private def box27686_6_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram212_left 0 0 1 7 (-64353840651182) false).map Grid.toRows)
private def box27686_6_gram213_left : Option (Grid 12) := box27686_6_gram213_leftRows.map Grid.ofRows
private theorem box27686_6_gram213_left_eq : splitChild? row27686Orientation.signs box27686_6_gram212_left 0 0 1 7 (-64353840651182) false = box27686_6_gram213_left := by decide +kernel

private def box27686_6_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram212_left 0 0 1 7 (-64353840651182) true).map Grid.toRows)
private def box27686_6_gram213_right : Option (Grid 12) := box27686_6_gram213_rightRows.map Grid.ofRows
private theorem box27686_6_gram213_right_eq : splitChild? row27686Orientation.signs box27686_6_gram212_left 0 0 1 7 (-64353840651182) true = box27686_6_gram213_right := by decide +kernel

private def box27686_6_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram213_left.bind (run row27686Orientation.signs 10 0x317471434371437554717341437575a154a1a471))).map Grid.toRows)
private def box27686_6_gram214_run0 : Option (Grid 12) := box27686_6_gram214_run0Rows.map Grid.ofRows
private theorem box27686_6_gram214_run0_eq : (box27686_6_gram213_left.bind (run row27686Orientation.signs 10 0x317471434371437554717341437575a154a1a471)) = box27686_6_gram214_run0 := by decide +kernel

private theorem box27686_6_gram214_run : box27686_6_gram213_left.bind (run row27686Orientation.signs 10 0x317471434371437554717341437575a154a1a471) = box27686_6_gram214_run0 :=
  box27686_6_gram214_run0_eq

def box27686_6_gram214 : Tree 12 := .close 10 0x317471434371437554717341437575a154a1a471
private theorem box27686_6_gram214_checked : box27686_6_gram214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram213_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram214_run (by decide +kernel)

private def box27686_6_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram213_right.bind (run row27686Orientation.signs 23 0x7321213073203210217370313270213073207032703132707320703270313270732070327031732071a3a3717031))).map Grid.toRows)
private def box27686_6_gram215_run0 : Option (Grid 12) := box27686_6_gram215_run0Rows.map Grid.ofRows
private theorem box27686_6_gram215_run0_eq : (box27686_6_gram213_right.bind (run row27686Orientation.signs 23 0x7321213073203210217370313270213073207032703132707320703270313270732070327031732071a3a3717031)) = box27686_6_gram215_run0 := by decide +kernel

private theorem box27686_6_gram215_run : box27686_6_gram213_right.bind (run row27686Orientation.signs 23 0x7321213073203210217370313270213073207032703132707320703270313270732070327031732071a3a3717031) = box27686_6_gram215_run0 :=
  box27686_6_gram215_run0_eq

def box27686_6_gram215 : Tree 12 := .close 23 0x7321213073203210217370313270213073207032703132707320703270313270732070327031732071a3a3717031
private theorem box27686_6_gram215_checked : box27686_6_gram215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram213_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram215_run (by decide +kernel)

def box27686_6_gram213 : Tree 12 := .split 0 0x0 1 7 (-64353840651182) box27686_6_gram214 box27686_6_gram215
private theorem box27686_6_gram213_checked : box27686_6_gram213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram212_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram213_run box27686_6_gram213_left_eq box27686_6_gram213_right_eq box27686_6_gram214_checked box27686_6_gram215_checked

private def box27686_6_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram212_right.bind (run row27686Orientation.signs 7 0x7341437575a371a354a1a471a371))).map Grid.toRows)
private def box27686_6_gram216_run0 : Option (Grid 12) := box27686_6_gram216_run0Rows.map Grid.ofRows
private theorem box27686_6_gram216_run0_eq : (box27686_6_gram212_right.bind (run row27686Orientation.signs 7 0x7341437575a371a354a1a471a371)) = box27686_6_gram216_run0 := by decide +kernel

private theorem box27686_6_gram216_run : box27686_6_gram212_right.bind (run row27686Orientation.signs 7 0x7341437575a371a354a1a471a371) = box27686_6_gram216_run0 :=
  box27686_6_gram216_run0_eq

def box27686_6_gram216 : Tree 12 := .close 7 0x7341437575a371a354a1a471a371
private theorem box27686_6_gram216_checked : box27686_6_gram216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram212_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram216_run (by decide +kernel)

def box27686_6_gram212 : Tree 12 := .split 2 0x71a3a371 1 10 (158017747898744) box27686_6_gram213 box27686_6_gram216
theorem box27686_6_gram212_checked : box27686_6_gram212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram211_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram212_run box27686_6_gram212_left_eq box27686_6_gram212_right_eq box27686_6_gram213_checked box27686_6_gram216_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
