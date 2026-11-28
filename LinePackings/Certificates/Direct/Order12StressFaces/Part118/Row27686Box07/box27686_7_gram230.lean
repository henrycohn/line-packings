module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram229_left.bind (run row27686Orientation.signs 3 0x75a371a3a371))).map Grid.toRows)
private def box27686_7_gram230_run0 : Option (Grid 12) := box27686_7_gram230_run0Rows.map Grid.ofRows
private theorem box27686_7_gram230_run0_eq : (box27686_7_gram229_left.bind (run row27686Orientation.signs 3 0x75a371a3a371)) = box27686_7_gram230_run0 := by decide +kernel

private theorem box27686_7_gram230_run : box27686_7_gram229_left.bind (run row27686Orientation.signs 3 0x75a371a3a371) = box27686_7_gram230_run0 :=
  box27686_7_gram230_run0_eq

private def box27686_7_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram230_run0 0 0 1 10 (158290810099673) false).map Grid.toRows)
private def box27686_7_gram230_left : Option (Grid 12) := box27686_7_gram230_leftRows.map Grid.ofRows
private theorem box27686_7_gram230_left_eq : splitChild? row27686Orientation.signs box27686_7_gram230_run0 0 0 1 10 (158290810099673) false = box27686_7_gram230_left := by decide +kernel

private def box27686_7_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram230_run0 0 0 1 10 (158290810099673) true).map Grid.toRows)
private def box27686_7_gram230_right : Option (Grid 12) := box27686_7_gram230_rightRows.map Grid.ofRows
private theorem box27686_7_gram230_right_eq : splitChild? row27686Orientation.signs box27686_7_gram230_run0 0 0 1 10 (158290810099673) true = box27686_7_gram230_right := by decide +kernel

private theorem box27686_7_gram231_run : box27686_7_gram230_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram230_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram230_left

private def box27686_7_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram230_left 0 0 1 7 (-65197593256587) false).map Grid.toRows)
private def box27686_7_gram231_left : Option (Grid 12) := box27686_7_gram231_leftRows.map Grid.ofRows
private theorem box27686_7_gram231_left_eq : splitChild? row27686Orientation.signs box27686_7_gram230_left 0 0 1 7 (-65197593256587) false = box27686_7_gram231_left := by decide +kernel

private def box27686_7_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram230_left 0 0 1 7 (-65197593256587) true).map Grid.toRows)
private def box27686_7_gram231_right : Option (Grid 12) := box27686_7_gram231_rightRows.map Grid.ofRows
private theorem box27686_7_gram231_right_eq : splitChild? row27686Orientation.signs box27686_7_gram230_left 0 0 1 7 (-65197593256587) true = box27686_7_gram231_right := by decide +kernel

private def box27686_7_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram231_left.bind (run row27686Orientation.signs 10 0x317471434371437554717341437575a154a1a471))).map Grid.toRows)
private def box27686_7_gram232_run0 : Option (Grid 12) := box27686_7_gram232_run0Rows.map Grid.ofRows
private theorem box27686_7_gram232_run0_eq : (box27686_7_gram231_left.bind (run row27686Orientation.signs 10 0x317471434371437554717341437575a154a1a471)) = box27686_7_gram232_run0 := by decide +kernel

private theorem box27686_7_gram232_run : box27686_7_gram231_left.bind (run row27686Orientation.signs 10 0x317471434371437554717341437575a154a1a471) = box27686_7_gram232_run0 :=
  box27686_7_gram232_run0_eq

def box27686_7_gram232 : Tree 12 := .close 10 0x317471434371437554717341437575a154a1a471
private theorem box27686_7_gram232_checked : box27686_7_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram231_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram232_run (by decide +kernel)

private def box27686_7_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram231_right.bind (run row27686Orientation.signs 27 0x217021307132703232712130321021733270213073207032703132707320703270313270732070327031732071a370317320a3717031))).map Grid.toRows)
private def box27686_7_gram233_run0 : Option (Grid 12) := box27686_7_gram233_run0Rows.map Grid.ofRows
private theorem box27686_7_gram233_run0_eq : (box27686_7_gram231_right.bind (run row27686Orientation.signs 27 0x217021307132703232712130321021733270213073207032703132707320703270313270732070327031732071a370317320a3717031)) = box27686_7_gram233_run0 := by decide +kernel

private theorem box27686_7_gram233_run : box27686_7_gram231_right.bind (run row27686Orientation.signs 27 0x217021307132703232712130321021733270213073207032703132707320703270313270732070327031732071a370317320a3717031) = box27686_7_gram233_run0 :=
  box27686_7_gram233_run0_eq

def box27686_7_gram233 : Tree 12 := .close 27 0x217021307132703232712130321021733270213073207032703132707320703270313270732070327031732071a370317320a3717031
private theorem box27686_7_gram233_checked : box27686_7_gram233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram231_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram233_run (by decide +kernel)

def box27686_7_gram231 : Tree 12 := .split 0 0x0 1 7 (-65197593256587) box27686_7_gram232 box27686_7_gram233
private theorem box27686_7_gram231_checked : box27686_7_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram230_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram231_run box27686_7_gram231_left_eq box27686_7_gram231_right_eq box27686_7_gram232_checked box27686_7_gram233_checked

private def box27686_7_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram230_right.bind (run row27686Orientation.signs 7 0x7341437575a371a354a1a471a371))).map Grid.toRows)
private def box27686_7_gram234_run0 : Option (Grid 12) := box27686_7_gram234_run0Rows.map Grid.ofRows
private theorem box27686_7_gram234_run0_eq : (box27686_7_gram230_right.bind (run row27686Orientation.signs 7 0x7341437575a371a354a1a471a371)) = box27686_7_gram234_run0 := by decide +kernel

private theorem box27686_7_gram234_run : box27686_7_gram230_right.bind (run row27686Orientation.signs 7 0x7341437575a371a354a1a471a371) = box27686_7_gram234_run0 :=
  box27686_7_gram234_run0_eq

def box27686_7_gram234 : Tree 12 := .close 7 0x7341437575a371a354a1a471a371
private theorem box27686_7_gram234_checked : box27686_7_gram234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram230_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram234_run (by decide +kernel)

def box27686_7_gram230 : Tree 12 := .split 3 0x75a371a3a371 1 10 (158290810099673) box27686_7_gram231 box27686_7_gram234
theorem box27686_7_gram230_checked : box27686_7_gram230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram229_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram230_run box27686_7_gram230_left_eq box27686_7_gram230_right_eq box27686_7_gram231_checked box27686_7_gram234_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
