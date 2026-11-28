module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box15.Bounds

/-! # Gram checks for row 27923 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27923_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_15_gram10_right.bind (run row27923Orientation.signs 14 0x32104251213032105473957291722130321092732130321097833271))).map Grid.toRows)
private def box27923_15_gram26_run0 : Option (Grid 12) := box27923_15_gram26_run0Rows.map Grid.ofRows
private theorem box27923_15_gram26_run0_eq : (box27923_15_gram10_right.bind (run row27923Orientation.signs 14 0x32104251213032105473957291722130321092732130321097833271)) = box27923_15_gram26_run0 := by decide +kernel

private theorem box27923_15_gram26_run : box27923_15_gram10_right.bind (run row27923Orientation.signs 14 0x32104251213032105473957291722130321092732130321097833271) = box27923_15_gram26_run0 :=
  box27923_15_gram26_run0_eq

private def box27923_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_15_gram26_run0 0 0 1 7 (-84500494166445) false).map Grid.toRows)
private def box27923_15_gram26_left : Option (Grid 12) := box27923_15_gram26_leftRows.map Grid.ofRows
private theorem box27923_15_gram26_left_eq : splitChild? row27923Orientation.signs box27923_15_gram26_run0 0 0 1 7 (-84500494166445) false = box27923_15_gram26_left := by decide +kernel

private def box27923_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_15_gram26_run0 0 0 1 7 (-84500494166445) true).map Grid.toRows)
private def box27923_15_gram26_right : Option (Grid 12) := box27923_15_gram26_rightRows.map Grid.ofRows
private theorem box27923_15_gram26_right_eq : splitChild? row27923Orientation.signs box27923_15_gram26_run0 0 0 1 7 (-84500494166445) true = box27923_15_gram26_right := by decide +kernel

private def box27923_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_15_gram26_left.bind (run row27923Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27923_15_gram27_run0 : Option (Grid 12) := box27923_15_gram27_run0Rows.map Grid.ofRows
private theorem box27923_15_gram27_run0_eq : (box27923_15_gram26_left.bind (run row27923Orientation.signs 1 0x3271)) = box27923_15_gram27_run0 := by decide +kernel

private theorem box27923_15_gram27_run : box27923_15_gram26_left.bind (run row27923Orientation.signs 1 0x3271) = box27923_15_gram27_run0 :=
  box27923_15_gram27_run0_eq

def box27923_15_gram27 : Tree 12 := .close 1 0x3271
private theorem box27923_15_gram27_checked : box27923_15_gram27.checkToFrom row27923Orientation.signs (fun _ => false) box27923_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box27923_15_gram27_run (by decide +kernel)

private def box27923_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_15_gram26_right.bind (run row27923Orientation.signs 1 0x4350))).map Grid.toRows)
private def box27923_15_gram28_run0 : Option (Grid 12) := box27923_15_gram28_run0Rows.map Grid.ofRows
private theorem box27923_15_gram28_run0_eq : (box27923_15_gram26_right.bind (run row27923Orientation.signs 1 0x4350)) = box27923_15_gram28_run0 := by decide +kernel

private theorem box27923_15_gram28_run : box27923_15_gram26_right.bind (run row27923Orientation.signs 1 0x4350) = box27923_15_gram28_run0 :=
  box27923_15_gram28_run0_eq

private def box27923_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_15_gram28_run0 0 0 3 7 (109053980976880) false).map Grid.toRows)
private def box27923_15_gram28_left : Option (Grid 12) := box27923_15_gram28_leftRows.map Grid.ofRows
private theorem box27923_15_gram28_left_eq : splitChild? row27923Orientation.signs box27923_15_gram28_run0 0 0 3 7 (109053980976880) false = box27923_15_gram28_left := by decide +kernel

private def box27923_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_15_gram28_run0 0 0 3 7 (109053980976880) true).map Grid.toRows)
private def box27923_15_gram28_right : Option (Grid 12) := box27923_15_gram28_rightRows.map Grid.ofRows
private theorem box27923_15_gram28_right_eq : splitChild? row27923Orientation.signs box27923_15_gram28_run0 0 0 3 7 (109053980976880) true = box27923_15_gram28_right := by decide +kernel

private def box27923_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_15_gram28_left.bind (run row27923Orientation.signs 4 0x8193927391739783))).map Grid.toRows)
private def box27923_15_gram29_run0 : Option (Grid 12) := box27923_15_gram29_run0Rows.map Grid.ofRows
private theorem box27923_15_gram29_run0_eq : (box27923_15_gram28_left.bind (run row27923Orientation.signs 4 0x8193927391739783)) = box27923_15_gram29_run0 := by decide +kernel

private theorem box27923_15_gram29_run : box27923_15_gram28_left.bind (run row27923Orientation.signs 4 0x8193927391739783) = box27923_15_gram29_run0 :=
  box27923_15_gram29_run0_eq

private def box27923_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_15_gram29_run0 0 0 1 7 (-77802727723216) false).map Grid.toRows)
private def box27923_15_gram29_left : Option (Grid 12) := box27923_15_gram29_leftRows.map Grid.ofRows
private theorem box27923_15_gram29_left_eq : splitChild? row27923Orientation.signs box27923_15_gram29_run0 0 0 1 7 (-77802727723216) false = box27923_15_gram29_left := by decide +kernel

private def box27923_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_15_gram29_run0 0 0 1 7 (-77802727723216) true).map Grid.toRows)
private def box27923_15_gram29_right : Option (Grid 12) := box27923_15_gram29_rightRows.map Grid.ofRows
private theorem box27923_15_gram29_right_eq : splitChild? row27923Orientation.signs box27923_15_gram29_run0 0 0 1 7 (-77802727723216) true = box27923_15_gram29_right := by decide +kernel

private def box27923_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_15_gram29_left.bind (run row27923Orientation.signs 32 0x42a9a2b6a295a574928395738273b253ba434372a742a791a2913210b475a394a194a184b7539471847152714271532194702130917390739172703254714371927182715271327140717031))).map Grid.toRows)
private def box27923_15_gram30_run0 : Option (Grid 12) := box27923_15_gram30_run0Rows.map Grid.ofRows
private theorem box27923_15_gram30_run0_eq : (box27923_15_gram29_left.bind (run row27923Orientation.signs 32 0x42a9a2b6a295a574928395738273b253ba434372a742a791a2913210b475a394a194a184b7539471847152714271532194702130917390739172703254714371927182715271327140717031)) = box27923_15_gram30_run0 := by decide +kernel

private def box27923_15_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_15_gram30_run0.bind (run row27923Orientation.signs 6 0x42a9a2b6a295a57492839573))).map Grid.toRows)
private def box27923_15_gram30_run32 : Option (Grid 12) := box27923_15_gram30_run32Rows.map Grid.ofRows
private theorem box27923_15_gram30_run32_eq : (box27923_15_gram30_run0.bind (run row27923Orientation.signs 6 0x42a9a2b6a295a57492839573)) = box27923_15_gram30_run32 := by decide +kernel

private theorem box27923_15_gram30_run : box27923_15_gram29_left.bind (run row27923Orientation.signs 38 0x42a9a2b6a295a574928395738273b253ba434372a742a791a2913210b475a394a194a184b7539471847152714271532194702130917390739172703254714371927182715271327140717031) = box27923_15_gram30_run32 :=
  run_from_eq row27923Orientation.signs 32 6 0x42a9a2b6a295a574928395738273b253ba434372a742a791a2913210b475a394a194a184b7539471847152714271532194702130917390739172703254714371927182715271327140717031 box27923_15_gram30_run0_eq (box27923_15_gram30_run32_eq)

def box27923_15_gram30 : Tree 12 := .close 38 0x42a9a2b6a295a574928395738273b253ba434372a742a791a2913210b475a394a194a184b7539471847152714271532194702130917390739172703254714371927182715271327140717031
private theorem box27923_15_gram30_checked : box27923_15_gram30.checkToFrom row27923Orientation.signs (fun _ => false) box27923_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box27923_15_gram30_run (by decide +kernel)

private def box27923_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_15_gram29_right.bind (run row27923Orientation.signs 32 0x412042a9a2b692a5a295a574ba43a543a352a791b398a395a295b4759475a194a574b973b753a79195719471b3989475a194a784a184b97395739173b753b25394718471547153714371927152714271))).map Grid.toRows)
private def box27923_15_gram31_run0 : Option (Grid 12) := box27923_15_gram31_run0Rows.map Grid.ofRows
private theorem box27923_15_gram31_run0_eq : (box27923_15_gram29_right.bind (run row27923Orientation.signs 32 0x412042a9a2b692a5a295a574ba43a543a352a791b398a395a295b4759475a194a574b973b753a79195719471b3989475a194a784a184b97395739173b753b25394718471547153714371927152714271)) = box27923_15_gram31_run0 := by decide +kernel

private def box27923_15_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_15_gram31_run0.bind (run row27923Orientation.signs 8 0x412042a9a2b692a5a295a574ba43a543))).map Grid.toRows)
private def box27923_15_gram31_run32 : Option (Grid 12) := box27923_15_gram31_run32Rows.map Grid.ofRows
private theorem box27923_15_gram31_run32_eq : (box27923_15_gram31_run0.bind (run row27923Orientation.signs 8 0x412042a9a2b692a5a295a574ba43a543)) = box27923_15_gram31_run32 := by decide +kernel

private theorem box27923_15_gram31_run : box27923_15_gram29_right.bind (run row27923Orientation.signs 40 0x412042a9a2b692a5a295a574ba43a543a352a791b398a395a295b4759475a194a574b973b753a79195719471b3989475a194a784a184b97395739173b753b25394718471547153714371927152714271) = box27923_15_gram31_run32 :=
  run_from_eq row27923Orientation.signs 32 8 0x412042a9a2b692a5a295a574ba43a543a352a791b398a395a295b4759475a194a574b973b753a79195719471b3989475a194a784a184b97395739173b753b25394718471547153714371927152714271 box27923_15_gram31_run0_eq (box27923_15_gram31_run32_eq)

def box27923_15_gram31 : Tree 12 := .close 40 0x412042a9a2b692a5a295a574ba43a543a352a791b398a395a295b4759475a194a574b973b753a79195719471b3989475a194a784a184b97395739173b753b25394718471547153714371927152714271
private theorem box27923_15_gram31_checked : box27923_15_gram31.checkToFrom row27923Orientation.signs (fun _ => false) box27923_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box27923_15_gram31_run (by decide +kernel)

def box27923_15_gram29 : Tree 12 := .split 4 0x8193927391739783 1 7 (-77802727723216) box27923_15_gram30 box27923_15_gram31
private theorem box27923_15_gram29_checked : box27923_15_gram29.checkToFrom row27923Orientation.signs (fun _ => false) box27923_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box27923_15_gram29_run box27923_15_gram29_left_eq box27923_15_gram29_right_eq box27923_15_gram30_checked box27923_15_gram31_checked

private def box27923_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_15_gram28_right.bind (run row27923Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27923_15_gram32_run0 : Option (Grid 12) := box27923_15_gram32_run0Rows.map Grid.ofRows
private theorem box27923_15_gram32_run0_eq : (box27923_15_gram28_right.bind (run row27923Orientation.signs 2 0x31203271)) = box27923_15_gram32_run0 := by decide +kernel

private theorem box27923_15_gram32_run : box27923_15_gram28_right.bind (run row27923Orientation.signs 2 0x31203271) = box27923_15_gram32_run0 :=
  box27923_15_gram32_run0_eq

def box27923_15_gram32 : Tree 12 := .close 2 0x31203271
private theorem box27923_15_gram32_checked : box27923_15_gram32.checkToFrom row27923Orientation.signs (fun _ => false) box27923_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box27923_15_gram32_run (by decide +kernel)

def box27923_15_gram28 : Tree 12 := .split 1 0x4350 3 7 (109053980976880) box27923_15_gram29 box27923_15_gram32
private theorem box27923_15_gram28_checked : box27923_15_gram28.checkToFrom row27923Orientation.signs (fun _ => false) box27923_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box27923_15_gram28_run box27923_15_gram28_left_eq box27923_15_gram28_right_eq box27923_15_gram29_checked box27923_15_gram32_checked

def box27923_15_gram26 : Tree 12 := .split 14 0x32104251213032105473957291722130321092732130321097833271 1 7 (-84500494166445) box27923_15_gram27 box27923_15_gram28
theorem box27923_15_gram26_checked : box27923_15_gram26.checkToFrom row27923Orientation.signs (fun _ => false) box27923_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box27923_15_gram26_run box27923_15_gram26_left_eq box27923_15_gram26_right_eq box27923_15_gram27_checked box27923_15_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
