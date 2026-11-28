module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram235_left.bind (run row27686Orientation.signs 2 0x71a3a371))).map Grid.toRows)
private def box27686_8_gram236_run0 : Option (Grid 12) := box27686_8_gram236_run0Rows.map Grid.ofRows
private theorem box27686_8_gram236_run0_eq : (box27686_8_gram235_left.bind (run row27686Orientation.signs 2 0x71a3a371)) = box27686_8_gram236_run0 := by decide +kernel

private theorem box27686_8_gram236_run : box27686_8_gram235_left.bind (run row27686Orientation.signs 2 0x71a3a371) = box27686_8_gram236_run0 :=
  box27686_8_gram236_run0_eq

private def box27686_8_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram236_run0 0 0 1 10 (158382596576337) false).map Grid.toRows)
private def box27686_8_gram236_left : Option (Grid 12) := box27686_8_gram236_leftRows.map Grid.ofRows
private theorem box27686_8_gram236_left_eq : splitChild? row27686Orientation.signs box27686_8_gram236_run0 0 0 1 10 (158382596576337) false = box27686_8_gram236_left := by decide +kernel

private def box27686_8_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram236_run0 0 0 1 10 (158382596576337) true).map Grid.toRows)
private def box27686_8_gram236_right : Option (Grid 12) := box27686_8_gram236_rightRows.map Grid.ofRows
private theorem box27686_8_gram236_right_eq : splitChild? row27686Orientation.signs box27686_8_gram236_run0 0 0 1 10 (158382596576337) true = box27686_8_gram236_right := by decide +kernel

private theorem box27686_8_gram237_run : box27686_8_gram236_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram236_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram236_left

private def box27686_8_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram236_left 0 0 1 7 (-66046149698516) false).map Grid.toRows)
private def box27686_8_gram237_left : Option (Grid 12) := box27686_8_gram237_leftRows.map Grid.ofRows
private theorem box27686_8_gram237_left_eq : splitChild? row27686Orientation.signs box27686_8_gram236_left 0 0 1 7 (-66046149698516) false = box27686_8_gram237_left := by decide +kernel

private def box27686_8_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram236_left 0 0 1 7 (-66046149698516) true).map Grid.toRows)
private def box27686_8_gram237_right : Option (Grid 12) := box27686_8_gram237_rightRows.map Grid.ofRows
private theorem box27686_8_gram237_right_eq : splitChild? row27686Orientation.signs box27686_8_gram236_left 0 0 1 7 (-66046149698516) true = box27686_8_gram237_right := by decide +kernel

private def box27686_8_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram237_left.bind (run row27686Orientation.signs 11 0x3174437171434371437554717341437575a154a1a471))).map Grid.toRows)
private def box27686_8_gram238_run0 : Option (Grid 12) := box27686_8_gram238_run0Rows.map Grid.ofRows
private theorem box27686_8_gram238_run0_eq : (box27686_8_gram237_left.bind (run row27686Orientation.signs 11 0x3174437171434371437554717341437575a154a1a471)) = box27686_8_gram238_run0 := by decide +kernel

private theorem box27686_8_gram238_run : box27686_8_gram237_left.bind (run row27686Orientation.signs 11 0x3174437171434371437554717341437575a154a1a471) = box27686_8_gram238_run0 :=
  box27686_8_gram238_run0_eq

def box27686_8_gram238 : Tree 12 := .close 11 0x3174437171434371437554717341437575a154a1a471
private theorem box27686_8_gram238_checked : box27686_8_gram238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram237_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram238_run (by decide +kernel)

private def box27686_8_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram237_right.bind (run row27686Orientation.signs 32 0x21702130709421737032327197312130732032102173703132702130732070327031327073207032703132707320703270317320703132707320703270317320703132707320703173207031732071a3a3717031))).map Grid.toRows)
private def box27686_8_gram239_run0 : Option (Grid 12) := box27686_8_gram239_run0Rows.map Grid.ofRows
private theorem box27686_8_gram239_run0_eq : (box27686_8_gram237_right.bind (run row27686Orientation.signs 32 0x21702130709421737032327197312130732032102173703132702130732070327031327073207032703132707320703270317320703132707320703270317320703132707320703173207031732071a3a3717031)) = box27686_8_gram239_run0 := by decide +kernel

private def box27686_8_gram239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram239_run0.bind (run row27686Orientation.signs 10 0x2170213070942173703232719731213073203210))).map Grid.toRows)
private def box27686_8_gram239_run32 : Option (Grid 12) := box27686_8_gram239_run32Rows.map Grid.ofRows
private theorem box27686_8_gram239_run32_eq : (box27686_8_gram239_run0.bind (run row27686Orientation.signs 10 0x2170213070942173703232719731213073203210)) = box27686_8_gram239_run32 := by decide +kernel

private theorem box27686_8_gram239_run : box27686_8_gram237_right.bind (run row27686Orientation.signs 42 0x21702130709421737032327197312130732032102173703132702130732070327031327073207032703132707320703270317320703132707320703270317320703132707320703173207031732071a3a3717031) = box27686_8_gram239_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x21702130709421737032327197312130732032102173703132702130732070327031327073207032703132707320703270317320703132707320703270317320703132707320703173207031732071a3a3717031 box27686_8_gram239_run0_eq (box27686_8_gram239_run32_eq)

def box27686_8_gram239 : Tree 12 := .close 42 0x21702130709421737032327197312130732032102173703132702130732070327031327073207032703132707320703270317320703132707320703270317320703132707320703173207031732071a3a3717031
private theorem box27686_8_gram239_checked : box27686_8_gram239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram237_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram239_run (by decide +kernel)

def box27686_8_gram237 : Tree 12 := .split 0 0x0 1 7 (-66046149698516) box27686_8_gram238 box27686_8_gram239
private theorem box27686_8_gram237_checked : box27686_8_gram237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram236_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram237_run box27686_8_gram237_left_eq box27686_8_gram237_right_eq box27686_8_gram238_checked box27686_8_gram239_checked

private def box27686_8_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram236_right.bind (run row27686Orientation.signs 7 0x7341437575a371a354a1a471a371))).map Grid.toRows)
private def box27686_8_gram240_run0 : Option (Grid 12) := box27686_8_gram240_run0Rows.map Grid.ofRows
private theorem box27686_8_gram240_run0_eq : (box27686_8_gram236_right.bind (run row27686Orientation.signs 7 0x7341437575a371a354a1a471a371)) = box27686_8_gram240_run0 := by decide +kernel

private theorem box27686_8_gram240_run : box27686_8_gram236_right.bind (run row27686Orientation.signs 7 0x7341437575a371a354a1a471a371) = box27686_8_gram240_run0 :=
  box27686_8_gram240_run0_eq

def box27686_8_gram240 : Tree 12 := .close 7 0x7341437575a371a354a1a471a371
private theorem box27686_8_gram240_checked : box27686_8_gram240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram236_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram240_run (by decide +kernel)

def box27686_8_gram236 : Tree 12 := .split 2 0x71a3a371 1 10 (158382596576337) box27686_8_gram237 box27686_8_gram240
theorem box27686_8_gram236_checked : box27686_8_gram236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram235_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram236_run box27686_8_gram236_left_eq box27686_8_gram236_right_eq box27686_8_gram237_checked box27686_8_gram240_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
