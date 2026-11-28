module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box08.Bounds

/-! # Gram checks for row 5674 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram1_right.bind (run row5674Orientation.signs 8 0x329693212130321032969162932121303210329693212130321032969162932121303210329693212130329691629321))).map Grid.toRows)
private def box5674_8_gram65_run0 : Option (Grid 12) := box5674_8_gram65_run0Rows.map Grid.ofRows
private theorem box5674_8_gram65_run0_eq : (box5674_8_gram1_right.bind (run row5674Orientation.signs 8 0x329693212130321032969162932121303210329693212130321032969162932121303210329693212130329691629321)) = box5674_8_gram65_run0 := by decide +kernel

private def box5674_8_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram65_run0.bind (run row5674Orientation.signs 8 0x3296932121303210329691629321213032103296932121303210329691629321))).map Grid.toRows)
private def box5674_8_gram65_run8 : Option (Grid 12) := box5674_8_gram65_run8Rows.map Grid.ofRows
private theorem box5674_8_gram65_run8_eq : (box5674_8_gram65_run0.bind (run row5674Orientation.signs 8 0x3296932121303210329691629321213032103296932121303210329691629321)) = box5674_8_gram65_run8 := by decide +kernel

private def box5674_8_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram65_run8.bind (run row5674Orientation.signs 8 0x32969321213032103296916293212130))).map Grid.toRows)
private def box5674_8_gram65_run16 : Option (Grid 12) := box5674_8_gram65_run16Rows.map Grid.ofRows
private theorem box5674_8_gram65_run16_eq : (box5674_8_gram65_run8.bind (run row5674Orientation.signs 8 0x32969321213032103296916293212130)) = box5674_8_gram65_run16 := by decide +kernel

private theorem box5674_8_gram65_run : box5674_8_gram1_right.bind (run row5674Orientation.signs 24 0x329693212130321032969162932121303210329693212130321032969162932121303210329693212130329691629321) = box5674_8_gram65_run16 :=
  run_from_eq row5674Orientation.signs 8 16 0x329693212130321032969162932121303210329693212130321032969162932121303210329693212130329691629321 box5674_8_gram65_run0_eq (run_from_eq row5674Orientation.signs 8 8 0x3296932121303210329691629321213032103296932121303210329691629321 box5674_8_gram65_run8_eq (box5674_8_gram65_run16_eq))

private def box5674_8_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram65_run16 0 0 7 9 (-160892363325204) false).map Grid.toRows)
private def box5674_8_gram65_left : Option (Grid 12) := box5674_8_gram65_leftRows.map Grid.ofRows
private theorem box5674_8_gram65_left_eq : splitChild? row5674Orientation.signs box5674_8_gram65_run16 0 0 7 9 (-160892363325204) false = box5674_8_gram65_left := by decide +kernel

private def box5674_8_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram65_run16 0 0 7 9 (-160892363325204) true).map Grid.toRows)
private def box5674_8_gram65_right : Option (Grid 12) := box5674_8_gram65_rightRows.map Grid.ofRows
private theorem box5674_8_gram65_right_eq : splitChild? row5674Orientation.signs box5674_8_gram65_run16 0 0 7 9 (-160892363325204) true = box5674_8_gram65_right := by decide +kernel

private def box5674_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram65_left.bind (run row5674Orientation.signs 8 0xb4973296b29393629162b932932121303210329693212130321032969162932121303210329693212130321032969321213032103296932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321074a93296932121303210))).map Grid.toRows)
private def box5674_8_gram66_run0 : Option (Grid 12) := box5674_8_gram66_run0Rows.map Grid.ofRows
private theorem box5674_8_gram66_run0_eq : (box5674_8_gram65_left.bind (run row5674Orientation.signs 8 0xb4973296b29393629162b932932121303210329693212130321032969162932121303210329693212130321032969321213032103296932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321074a93296932121303210)) = box5674_8_gram66_run0 := by decide +kernel

private def box5674_8_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram66_run0.bind (run row5674Orientation.signs 8 0xb4973296b29393629162b9329321213032103296932121303210329691629321213032103296932121303210329693212130321032969321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162))).map Grid.toRows)
private def box5674_8_gram66_run8 : Option (Grid 12) := box5674_8_gram66_run8Rows.map Grid.ofRows
private theorem box5674_8_gram66_run8_eq : (box5674_8_gram66_run0.bind (run row5674Orientation.signs 8 0xb4973296b29393629162b9329321213032103296932121303210329691629321213032103296932121303210329693212130321032969321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162)) = box5674_8_gram66_run8 := by decide +kernel

private def box5674_8_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram66_run8.bind (run row5674Orientation.signs 8 0xb4973296b29393629162b93293212130321032969321213032103296916293212130321032969321213032103296932121303210329693212130321032969162932121303210329691629321213032103296916293212130))).map Grid.toRows)
private def box5674_8_gram66_run16 : Option (Grid 12) := box5674_8_gram66_run16Rows.map Grid.ofRows
private theorem box5674_8_gram66_run16_eq : (box5674_8_gram66_run8.bind (run row5674Orientation.signs 8 0xb4973296b29393629162b93293212130321032969321213032103296916293212130321032969321213032103296932121303210329693212130321032969162932121303210329691629321213032103296916293212130)) = box5674_8_gram66_run16 := by decide +kernel

private def box5674_8_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram66_run16.bind (run row5674Orientation.signs 8 0xb4973296b29393629162b932932121303210329693212130321032969162932121303210329693212130321032969321213032103296932121303210329691629321213032103296))).map Grid.toRows)
private def box5674_8_gram66_run24 : Option (Grid 12) := box5674_8_gram66_run24Rows.map Grid.ofRows
private theorem box5674_8_gram66_run24_eq : (box5674_8_gram66_run16.bind (run row5674Orientation.signs 8 0xb4973296b29393629162b932932121303210329693212130321032969162932121303210329693212130321032969321213032103296932121303210329691629321213032103296)) = box5674_8_gram66_run24 := by decide +kernel

private def box5674_8_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram66_run24.bind (run row5674Orientation.signs 8 0xb4973296b29393629162b9329321213032103296932121303210329691629321213032103296932121303210329693212130321032969321))).map Grid.toRows)
private def box5674_8_gram66_run32 : Option (Grid 12) := box5674_8_gram66_run32Rows.map Grid.ofRows
private theorem box5674_8_gram66_run32_eq : (box5674_8_gram66_run24.bind (run row5674Orientation.signs 8 0xb4973296b29393629162b9329321213032103296932121303210329691629321213032103296932121303210329693212130321032969321)) = box5674_8_gram66_run32 := by decide +kernel

private def box5674_8_gram66_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram66_run32.bind (run row5674Orientation.signs 8 0xb4973296b29393629162b93293212130321032969321213032103296916293212130321032969321))).map Grid.toRows)
private def box5674_8_gram66_run40 : Option (Grid 12) := box5674_8_gram66_run40Rows.map Grid.ofRows
private theorem box5674_8_gram66_run40_eq : (box5674_8_gram66_run32.bind (run row5674Orientation.signs 8 0xb4973296b29393629162b93293212130321032969321213032103296916293212130321032969321)) = box5674_8_gram66_run40 := by decide +kernel

private def box5674_8_gram66_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram66_run40.bind (run row5674Orientation.signs 8 0xb4973296b29393629162b932932121303210329693212130))).map Grid.toRows)
private def box5674_8_gram66_run48 : Option (Grid 12) := box5674_8_gram66_run48Rows.map Grid.ofRows
private theorem box5674_8_gram66_run48_eq : (box5674_8_gram66_run40.bind (run row5674Orientation.signs 8 0xb4973296b29393629162b932932121303210329693212130)) = box5674_8_gram66_run48 := by decide +kernel

private def box5674_8_gram66_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram66_run48.bind (run row5674Orientation.signs 4 0xb4973296b2939362))).map Grid.toRows)
private def box5674_8_gram66_run56 : Option (Grid 12) := box5674_8_gram66_run56Rows.map Grid.ofRows
private theorem box5674_8_gram66_run56_eq : (box5674_8_gram66_run48.bind (run row5674Orientation.signs 4 0xb4973296b2939362)) = box5674_8_gram66_run56 := by decide +kernel

private theorem box5674_8_gram66_run : box5674_8_gram65_left.bind (run row5674Orientation.signs 60 0xb4973296b29393629162b932932121303210329693212130321032969162932121303210329693212130321032969321213032103296932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321074a93296932121303210) = box5674_8_gram66_run56 :=
  run_from_eq row5674Orientation.signs 8 52 0xb4973296b29393629162b932932121303210329693212130321032969162932121303210329693212130321032969321213032103296932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321074a93296932121303210 box5674_8_gram66_run0_eq (run_from_eq row5674Orientation.signs 8 44 0xb4973296b29393629162b9329321213032103296932121303210329691629321213032103296932121303210329693212130321032969321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162 box5674_8_gram66_run8_eq (run_from_eq row5674Orientation.signs 8 36 0xb4973296b29393629162b93293212130321032969321213032103296916293212130321032969321213032103296932121303210329693212130321032969162932121303210329691629321213032103296916293212130 box5674_8_gram66_run16_eq (run_from_eq row5674Orientation.signs 8 28 0xb4973296b29393629162b932932121303210329693212130321032969162932121303210329693212130321032969321213032103296932121303210329691629321213032103296 box5674_8_gram66_run24_eq (run_from_eq row5674Orientation.signs 8 20 0xb4973296b29393629162b9329321213032103296932121303210329691629321213032103296932121303210329693212130321032969321 box5674_8_gram66_run32_eq (run_from_eq row5674Orientation.signs 8 12 0xb4973296b29393629162b93293212130321032969321213032103296916293212130321032969321 box5674_8_gram66_run40_eq (run_from_eq row5674Orientation.signs 8 4 0xb4973296b29393629162b932932121303210329693212130 box5674_8_gram66_run48_eq (box5674_8_gram66_run56_eq)))))))

private def box5674_8_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram66_run56 0 0 3 9 (-97670412270562) false).map Grid.toRows)
private def box5674_8_gram66_left : Option (Grid 12) := box5674_8_gram66_leftRows.map Grid.ofRows
private theorem box5674_8_gram66_left_eq : splitChild? row5674Orientation.signs box5674_8_gram66_run56 0 0 3 9 (-97670412270562) false = box5674_8_gram66_left := by decide +kernel

private def box5674_8_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram66_run56 0 0 3 9 (-97670412270562) true).map Grid.toRows)
private def box5674_8_gram66_right : Option (Grid 12) := box5674_8_gram66_rightRows.map Grid.ofRows
private theorem box5674_8_gram66_right_eq : splitChild? row5674Orientation.signs box5674_8_gram66_run56 0 0 3 9 (-97670412270562) true = box5674_8_gram66_right := by decide +kernel

private def box5674_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram66_left.bind (run row5674Orientation.signs 8 0x21b6b194b973b932b4719261b741b731932121303210b3963296b19471b3b2937193b162b9329132932121303210))).map Grid.toRows)
private def box5674_8_gram67_run0 : Option (Grid 12) := box5674_8_gram67_run0Rows.map Grid.ofRows
private theorem box5674_8_gram67_run0_eq : (box5674_8_gram66_left.bind (run row5674Orientation.signs 8 0x21b6b194b973b932b4719261b741b731932121303210b3963296b19471b3b2937193b162b9329132932121303210)) = box5674_8_gram67_run0 := by decide +kernel

private def box5674_8_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram67_run0.bind (run row5674Orientation.signs 8 0x21b6b194b973b932b4719261b741b731932121303210b3963296b19471b3))).map Grid.toRows)
private def box5674_8_gram67_run8 : Option (Grid 12) := box5674_8_gram67_run8Rows.map Grid.ofRows
private theorem box5674_8_gram67_run8_eq : (box5674_8_gram67_run0.bind (run row5674Orientation.signs 8 0x21b6b194b973b932b4719261b741b731932121303210b3963296b19471b3)) = box5674_8_gram67_run8 := by decide +kernel

private def box5674_8_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram67_run8.bind (run row5674Orientation.signs 7 0x21b6b194b973b932b4719261b741))).map Grid.toRows)
private def box5674_8_gram67_run16 : Option (Grid 12) := box5674_8_gram67_run16Rows.map Grid.ofRows
private theorem box5674_8_gram67_run16_eq : (box5674_8_gram67_run8.bind (run row5674Orientation.signs 7 0x21b6b194b973b932b4719261b741)) = box5674_8_gram67_run16 := by decide +kernel

private theorem box5674_8_gram67_run : box5674_8_gram66_left.bind (run row5674Orientation.signs 23 0x21b6b194b973b932b4719261b741b731932121303210b3963296b19471b3b2937193b162b9329132932121303210) = box5674_8_gram67_run16 :=
  run_from_eq row5674Orientation.signs 8 15 0x21b6b194b973b932b4719261b741b731932121303210b3963296b19471b3b2937193b162b9329132932121303210 box5674_8_gram67_run0_eq (run_from_eq row5674Orientation.signs 8 7 0x21b6b194b973b932b4719261b741b731932121303210b3963296b19471b3 box5674_8_gram67_run8_eq (box5674_8_gram67_run16_eq))

def box5674_8_gram67 : Tree 12 := .close 23 0x21b6b194b973b932b4719261b741b731932121303210b3963296b19471b3b2937193b162b9329132932121303210
private theorem box5674_8_gram67_checked : box5674_8_gram67.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram66_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram67_run (by decide +kernel)

private def box5674_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram66_right.bind (run row5674Orientation.signs 6 0x321021b63296b194b293b932))).map Grid.toRows)
private def box5674_8_gram68_run0 : Option (Grid 12) := box5674_8_gram68_run0Rows.map Grid.ofRows
private theorem box5674_8_gram68_run0_eq : (box5674_8_gram66_right.bind (run row5674Orientation.signs 6 0x321021b63296b194b293b932)) = box5674_8_gram68_run0 := by decide +kernel

private theorem box5674_8_gram68_run : box5674_8_gram66_right.bind (run row5674Orientation.signs 6 0x321021b63296b194b293b932) = box5674_8_gram68_run0 :=
  box5674_8_gram68_run0_eq

def box5674_8_gram68 : Tree 12 := .close 6 0x321021b63296b194b293b932
private theorem box5674_8_gram68_checked : box5674_8_gram68.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram66_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram68_run (by decide +kernel)

def box5674_8_gram66 : Tree 12 := .split 60 0xb4973296b29393629162b932932121303210329693212130321032969162932121303210329693212130321032969321213032103296932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321074a93296932121303210 3 9 (-97670412270562) box5674_8_gram67 box5674_8_gram68
private theorem box5674_8_gram66_checked : box5674_8_gram66.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram65_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram66_run box5674_8_gram66_left_eq box5674_8_gram66_right_eq box5674_8_gram67_checked box5674_8_gram68_checked

private def box5674_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram65_right.bind (run row5674Orientation.signs 8 0xa3973296b29393629162932121303210329691629321213032103296932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210))).map Grid.toRows)
private def box5674_8_gram69_run0 : Option (Grid 12) := box5674_8_gram69_run0Rows.map Grid.ofRows
private theorem box5674_8_gram69_run0_eq : (box5674_8_gram65_right.bind (run row5674Orientation.signs 8 0xa3973296b29393629162932121303210329691629321213032103296932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210)) = box5674_8_gram69_run0 := by decide +kernel

private def box5674_8_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram69_run0.bind (run row5674Orientation.signs 8 0xa3973296b293936291629321213032103296916293212130321032969321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162))).map Grid.toRows)
private def box5674_8_gram69_run8 : Option (Grid 12) := box5674_8_gram69_run8Rows.map Grid.ofRows
private theorem box5674_8_gram69_run8_eq : (box5674_8_gram69_run0.bind (run row5674Orientation.signs 8 0xa3973296b293936291629321213032103296916293212130321032969321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162)) = box5674_8_gram69_run8 := by decide +kernel

private def box5674_8_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram69_run8.bind (run row5674Orientation.signs 8 0xa3973296b2939362916293212130321032969162932121303210329693212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130))).map Grid.toRows)
private def box5674_8_gram69_run16 : Option (Grid 12) := box5674_8_gram69_run16Rows.map Grid.ofRows
private theorem box5674_8_gram69_run16_eq : (box5674_8_gram69_run8.bind (run row5674Orientation.signs 8 0xa3973296b2939362916293212130321032969162932121303210329693212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130)) = box5674_8_gram69_run16 := by decide +kernel

private def box5674_8_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram69_run16.bind (run row5674Orientation.signs 8 0xa3973296b29393629162932121303210329691629321213032103296932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296))).map Grid.toRows)
private def box5674_8_gram69_run24 : Option (Grid 12) := box5674_8_gram69_run24Rows.map Grid.ofRows
private theorem box5674_8_gram69_run24_eq : (box5674_8_gram69_run16.bind (run row5674Orientation.signs 8 0xa3973296b29393629162932121303210329691629321213032103296932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296)) = box5674_8_gram69_run24 := by decide +kernel

private def box5674_8_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram69_run24.bind (run row5674Orientation.signs 8 0xa3973296b293936291629321213032103296916293212130321032969321213032103296916293212130321032969162932121303210329691629321))).map Grid.toRows)
private def box5674_8_gram69_run32 : Option (Grid 12) := box5674_8_gram69_run32Rows.map Grid.ofRows
private theorem box5674_8_gram69_run32_eq : (box5674_8_gram69_run24.bind (run row5674Orientation.signs 8 0xa3973296b293936291629321213032103296916293212130321032969321213032103296916293212130321032969162932121303210329691629321)) = box5674_8_gram69_run32 := by decide +kernel

private def box5674_8_gram69_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram69_run32.bind (run row5674Orientation.signs 8 0xa3973296b2939362916293212130321032969162932121303210329693212130321032969162932121303210))).map Grid.toRows)
private def box5674_8_gram69_run40 : Option (Grid 12) := box5674_8_gram69_run40Rows.map Grid.ofRows
private theorem box5674_8_gram69_run40_eq : (box5674_8_gram69_run32.bind (run row5674Orientation.signs 8 0xa3973296b2939362916293212130321032969162932121303210329693212130321032969162932121303210)) = box5674_8_gram69_run40 := by decide +kernel

private def box5674_8_gram69_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram69_run40.bind (run row5674Orientation.signs 8 0xa3973296b29393629162932121303210329691629321213032103296))).map Grid.toRows)
private def box5674_8_gram69_run48 : Option (Grid 12) := box5674_8_gram69_run48Rows.map Grid.ofRows
private theorem box5674_8_gram69_run48_eq : (box5674_8_gram69_run40.bind (run row5674Orientation.signs 8 0xa3973296b29393629162932121303210329691629321213032103296)) = box5674_8_gram69_run48 := by decide +kernel

private def box5674_8_gram69_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram69_run48.bind (run row5674Orientation.signs 6 0xa3973296b293936291629321))).map Grid.toRows)
private def box5674_8_gram69_run56 : Option (Grid 12) := box5674_8_gram69_run56Rows.map Grid.ofRows
private theorem box5674_8_gram69_run56_eq : (box5674_8_gram69_run48.bind (run row5674Orientation.signs 6 0xa3973296b293936291629321)) = box5674_8_gram69_run56 := by decide +kernel

private theorem box5674_8_gram69_run : box5674_8_gram65_right.bind (run row5674Orientation.signs 62 0xa3973296b29393629162932121303210329691629321213032103296932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210) = box5674_8_gram69_run56 :=
  run_from_eq row5674Orientation.signs 8 54 0xa3973296b29393629162932121303210329691629321213032103296932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210 box5674_8_gram69_run0_eq (run_from_eq row5674Orientation.signs 8 46 0xa3973296b293936291629321213032103296916293212130321032969321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162 box5674_8_gram69_run8_eq (run_from_eq row5674Orientation.signs 8 38 0xa3973296b2939362916293212130321032969162932121303210329693212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130 box5674_8_gram69_run16_eq (run_from_eq row5674Orientation.signs 8 30 0xa3973296b29393629162932121303210329691629321213032103296932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296 box5674_8_gram69_run24_eq (run_from_eq row5674Orientation.signs 8 22 0xa3973296b293936291629321213032103296916293212130321032969321213032103296916293212130321032969162932121303210329691629321 box5674_8_gram69_run32_eq (run_from_eq row5674Orientation.signs 8 14 0xa3973296b2939362916293212130321032969162932121303210329693212130321032969162932121303210 box5674_8_gram69_run40_eq (run_from_eq row5674Orientation.signs 8 6 0xa3973296b29393629162932121303210329691629321213032103296 box5674_8_gram69_run48_eq (box5674_8_gram69_run56_eq)))))))

private def box5674_8_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram69_run56 0 0 3 9 (-97670412270562) false).map Grid.toRows)
private def box5674_8_gram69_left : Option (Grid 12) := box5674_8_gram69_leftRows.map Grid.ofRows
private theorem box5674_8_gram69_left_eq : splitChild? row5674Orientation.signs box5674_8_gram69_run56 0 0 3 9 (-97670412270562) false = box5674_8_gram69_left := by decide +kernel

private def box5674_8_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram69_run56 0 0 3 9 (-97670412270562) true).map Grid.toRows)
private def box5674_8_gram69_right : Option (Grid 12) := box5674_8_gram69_rightRows.map Grid.ofRows
private theorem box5674_8_gram69_right_eq : splitChild? row5674Orientation.signs box5674_8_gram69_run56 0 0 3 9 (-97670412270562) true = box5674_8_gram69_right := by decide +kernel

private def box5674_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram69_left.bind (run row5674Orientation.signs 8 0x21b6b194b941b430b396b194b162b062b932913243914091926190319321b43021303210b3963296b293b062b93291326032439140919031932121303210))).map Grid.toRows)
private def box5674_8_gram70_run0 : Option (Grid 12) := box5674_8_gram70_run0Rows.map Grid.ofRows
private theorem box5674_8_gram70_run0_eq : (box5674_8_gram69_left.bind (run row5674Orientation.signs 8 0x21b6b194b941b430b396b194b162b062b932913243914091926190319321b43021303210b3963296b293b062b93291326032439140919031932121303210)) = box5674_8_gram70_run0 := by decide +kernel

private def box5674_8_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram70_run0.bind (run row5674Orientation.signs 8 0x21b6b194b941b430b396b194b162b062b932913243914091926190319321b43021303210b3963296b293b062b932))).map Grid.toRows)
private def box5674_8_gram70_run8 : Option (Grid 12) := box5674_8_gram70_run8Rows.map Grid.ofRows
private theorem box5674_8_gram70_run8_eq : (box5674_8_gram70_run0.bind (run row5674Orientation.signs 8 0x21b6b194b941b430b396b194b162b062b932913243914091926190319321b43021303210b3963296b293b062b932)) = box5674_8_gram70_run8 := by decide +kernel

private def box5674_8_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram70_run8.bind (run row5674Orientation.signs 8 0x21b6b194b941b430b396b194b162b062b932913243914091926190319321))).map Grid.toRows)
private def box5674_8_gram70_run16 : Option (Grid 12) := box5674_8_gram70_run16Rows.map Grid.ofRows
private theorem box5674_8_gram70_run16_eq : (box5674_8_gram70_run8.bind (run row5674Orientation.signs 8 0x21b6b194b941b430b396b194b162b062b932913243914091926190319321)) = box5674_8_gram70_run16 := by decide +kernel

private def box5674_8_gram70_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram70_run16.bind (run row5674Orientation.signs 7 0x21b6b194b941b430b396b194b162))).map Grid.toRows)
private def box5674_8_gram70_run24 : Option (Grid 12) := box5674_8_gram70_run24Rows.map Grid.ofRows
private theorem box5674_8_gram70_run24_eq : (box5674_8_gram70_run16.bind (run row5674Orientation.signs 7 0x21b6b194b941b430b396b194b162)) = box5674_8_gram70_run24 := by decide +kernel

private theorem box5674_8_gram70_run : box5674_8_gram69_left.bind (run row5674Orientation.signs 31 0x21b6b194b941b430b396b194b162b062b932913243914091926190319321b43021303210b3963296b293b062b93291326032439140919031932121303210) = box5674_8_gram70_run24 :=
  run_from_eq row5674Orientation.signs 8 23 0x21b6b194b941b430b396b194b162b062b932913243914091926190319321b43021303210b3963296b293b062b93291326032439140919031932121303210 box5674_8_gram70_run0_eq (run_from_eq row5674Orientation.signs 8 15 0x21b6b194b941b430b396b194b162b062b932913243914091926190319321b43021303210b3963296b293b062b932 box5674_8_gram70_run8_eq (run_from_eq row5674Orientation.signs 8 7 0x21b6b194b941b430b396b194b162b062b932913243914091926190319321 box5674_8_gram70_run16_eq (box5674_8_gram70_run24_eq)))

def box5674_8_gram70 : Tree 12 := .close 31 0x21b6b194b941b430b396b194b162b062b932913243914091926190319321b43021303210b3963296b293b062b93291326032439140919031932121303210
private theorem box5674_8_gram70_checked : box5674_8_gram70.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram69_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram70_run (by decide +kernel)

private def box5674_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram69_right.bind (run row5674Orientation.signs 8 0xa29595b3a2b3b2a39263a3b253b2b3a29362ba32b932926121305320321053a7a3973296a29595b3a2b3ba93b2939263b9322130))).map Grid.toRows)
private def box5674_8_gram71_run0 : Option (Grid 12) := box5674_8_gram71_run0Rows.map Grid.ofRows
private theorem box5674_8_gram71_run0_eq : (box5674_8_gram69_right.bind (run row5674Orientation.signs 8 0xa29595b3a2b3b2a39263a3b253b2b3a29362ba32b932926121305320321053a7a3973296a29595b3a2b3ba93b2939263b9322130)) = box5674_8_gram71_run0 := by decide +kernel

private def box5674_8_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram71_run0.bind (run row5674Orientation.signs 8 0xa29595b3a2b3b2a39263a3b253b2b3a29362ba32b932926121305320321053a7a3973296))).map Grid.toRows)
private def box5674_8_gram71_run8 : Option (Grid 12) := box5674_8_gram71_run8Rows.map Grid.ofRows
private theorem box5674_8_gram71_run8_eq : (box5674_8_gram71_run0.bind (run row5674Orientation.signs 8 0xa29595b3a2b3b2a39263a3b253b2b3a29362ba32b932926121305320321053a7a3973296)) = box5674_8_gram71_run8 := by decide +kernel

private def box5674_8_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram71_run8.bind (run row5674Orientation.signs 8 0xa29595b3a2b3b2a39263a3b253b2b3a29362ba32))).map Grid.toRows)
private def box5674_8_gram71_run16 : Option (Grid 12) := box5674_8_gram71_run16Rows.map Grid.ofRows
private theorem box5674_8_gram71_run16_eq : (box5674_8_gram71_run8.bind (run row5674Orientation.signs 8 0xa29595b3a2b3b2a39263a3b253b2b3a29362ba32)) = box5674_8_gram71_run16 := by decide +kernel

private def box5674_8_gram71_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram71_run16.bind (run row5674Orientation.signs 2 0xa29595b3))).map Grid.toRows)
private def box5674_8_gram71_run24 : Option (Grid 12) := box5674_8_gram71_run24Rows.map Grid.ofRows
private theorem box5674_8_gram71_run24_eq : (box5674_8_gram71_run16.bind (run row5674Orientation.signs 2 0xa29595b3)) = box5674_8_gram71_run24 := by decide +kernel

private theorem box5674_8_gram71_run : box5674_8_gram69_right.bind (run row5674Orientation.signs 26 0xa29595b3a2b3b2a39263a3b253b2b3a29362ba32b932926121305320321053a7a3973296a29595b3a2b3ba93b2939263b9322130) = box5674_8_gram71_run24 :=
  run_from_eq row5674Orientation.signs 8 18 0xa29595b3a2b3b2a39263a3b253b2b3a29362ba32b932926121305320321053a7a3973296a29595b3a2b3ba93b2939263b9322130 box5674_8_gram71_run0_eq (run_from_eq row5674Orientation.signs 8 10 0xa29595b3a2b3b2a39263a3b253b2b3a29362ba32b932926121305320321053a7a3973296 box5674_8_gram71_run8_eq (run_from_eq row5674Orientation.signs 8 2 0xa29595b3a2b3b2a39263a3b253b2b3a29362ba32 box5674_8_gram71_run16_eq (box5674_8_gram71_run24_eq)))

def box5674_8_gram71 : Tree 12 := .close 26 0xa29595b3a2b3b2a39263a3b253b2b3a29362ba32b932926121305320321053a7a3973296a29595b3a2b3ba93b2939263b9322130
private theorem box5674_8_gram71_checked : box5674_8_gram71.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram69_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram71_run (by decide +kernel)

def box5674_8_gram69 : Tree 12 := .split 62 0xa3973296b29393629162932121303210329691629321213032103296932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210 3 9 (-97670412270562) box5674_8_gram70 box5674_8_gram71
private theorem box5674_8_gram69_checked : box5674_8_gram69.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram65_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram69_run box5674_8_gram69_left_eq box5674_8_gram69_right_eq box5674_8_gram70_checked box5674_8_gram71_checked

def box5674_8_gram65 : Tree 12 := .split 24 0x329693212130321032969162932121303210329693212130321032969162932121303210329693212130329691629321 7 9 (-160892363325204) box5674_8_gram66 box5674_8_gram69
theorem box5674_8_gram65_checked : box5674_8_gram65.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram65_run box5674_8_gram65_left_eq box5674_8_gram65_right_eq box5674_8_gram66_checked box5674_8_gram69_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
