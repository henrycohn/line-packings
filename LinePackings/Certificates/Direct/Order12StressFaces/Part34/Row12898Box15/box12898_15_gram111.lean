module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box15.Bounds

/-! # Gram checks for row 12898 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12898_15_gram111_run : box12898_15_gram43_right.bind (run row12898Orientation.signs 0 0x0) = box12898_15_gram43_right :=
  run_from_zero row12898Orientation.signs 0 box12898_15_gram43_right

private def box12898_15_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram43_right 0 0 7 8 (141797155003965) false).map Grid.toRows)
private def box12898_15_gram111_left : Option (Grid 12) := box12898_15_gram111_leftRows.map Grid.ofRows
private theorem box12898_15_gram111_left_eq : splitChild? row12898Orientation.signs box12898_15_gram43_right 0 0 7 8 (141797155003965) false = box12898_15_gram111_left := by decide +kernel

private def box12898_15_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram43_right 0 0 7 8 (141797155003965) true).map Grid.toRows)
private def box12898_15_gram111_right : Option (Grid 12) := box12898_15_gram111_rightRows.map Grid.ofRows
private theorem box12898_15_gram111_right_eq : splitChild? row12898Orientation.signs box12898_15_gram43_right 0 0 7 8 (141797155003965) true = box12898_15_gram111_right := by decide +kernel

private theorem box12898_15_gram112_run : box12898_15_gram111_left.bind (run row12898Orientation.signs 0 0x0) = box12898_15_gram111_left :=
  run_from_zero row12898Orientation.signs 0 box12898_15_gram111_left

private def box12898_15_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram111_left 0 0 6 7 (97309804089540) false).map Grid.toRows)
private def box12898_15_gram112_left : Option (Grid 12) := box12898_15_gram112_leftRows.map Grid.ofRows
private theorem box12898_15_gram112_left_eq : splitChild? row12898Orientation.signs box12898_15_gram111_left 0 0 6 7 (97309804089540) false = box12898_15_gram112_left := by decide +kernel

private def box12898_15_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram111_left 0 0 6 7 (97309804089540) true).map Grid.toRows)
private def box12898_15_gram112_right : Option (Grid 12) := box12898_15_gram112_rightRows.map Grid.ofRows
private theorem box12898_15_gram112_right_eq : splitChild? row12898Orientation.signs box12898_15_gram111_left 0 0 6 7 (97309804089540) true = box12898_15_gram112_right := by decide +kernel

private theorem box12898_15_gram113_run : box12898_15_gram112_left.bind (run row12898Orientation.signs 0 0x0) = box12898_15_gram112_left :=
  run_from_zero row12898Orientation.signs 0 box12898_15_gram112_left

private def box12898_15_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram112_left 0 0 7 8 (129540026201091) false).map Grid.toRows)
private def box12898_15_gram113_left : Option (Grid 12) := box12898_15_gram113_leftRows.map Grid.ofRows
private theorem box12898_15_gram113_left_eq : splitChild? row12898Orientation.signs box12898_15_gram112_left 0 0 7 8 (129540026201091) false = box12898_15_gram113_left := by decide +kernel

private def box12898_15_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram112_left 0 0 7 8 (129540026201091) true).map Grid.toRows)
private def box12898_15_gram113_right : Option (Grid 12) := box12898_15_gram113_rightRows.map Grid.ofRows
private theorem box12898_15_gram113_right_eq : splitChild? row12898Orientation.signs box12898_15_gram112_left 0 0 7 8 (129540026201091) true = box12898_15_gram113_right := by decide +kernel

private def box12898_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram113_left.bind (run row12898Orientation.signs 2 0xb3878173))).map Grid.toRows)
private def box12898_15_gram114_run0 : Option (Grid 12) := box12898_15_gram114_run0Rows.map Grid.ofRows
private theorem box12898_15_gram114_run0_eq : (box12898_15_gram113_left.bind (run row12898Orientation.signs 2 0xb3878173)) = box12898_15_gram114_run0 := by decide +kernel

private theorem box12898_15_gram114_run : box12898_15_gram113_left.bind (run row12898Orientation.signs 2 0xb3878173) = box12898_15_gram114_run0 :=
  box12898_15_gram114_run0_eq

private def box12898_15_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram114_run0 0 0 6 7 (86070898733550) false).map Grid.toRows)
private def box12898_15_gram114_left : Option (Grid 12) := box12898_15_gram114_leftRows.map Grid.ofRows
private theorem box12898_15_gram114_left_eq : splitChild? row12898Orientation.signs box12898_15_gram114_run0 0 0 6 7 (86070898733550) false = box12898_15_gram114_left := by decide +kernel

private def box12898_15_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram114_run0 0 0 6 7 (86070898733550) true).map Grid.toRows)
private def box12898_15_gram114_right : Option (Grid 12) := box12898_15_gram114_rightRows.map Grid.ofRows
private theorem box12898_15_gram114_right_eq : splitChild? row12898Orientation.signs box12898_15_gram114_run0 0 0 6 7 (86070898733550) true = box12898_15_gram114_right := by decide +kernel

private def box12898_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram114_left.bind (run row12898Orientation.signs 8 0x6198918393b6729581a3b6879786a376))).map Grid.toRows)
private def box12898_15_gram115_run0 : Option (Grid 12) := box12898_15_gram115_run0Rows.map Grid.ofRows
private theorem box12898_15_gram115_run0_eq : (box12898_15_gram114_left.bind (run row12898Orientation.signs 8 0x6198918393b6729581a3b6879786a376)) = box12898_15_gram115_run0 := by decide +kernel

private theorem box12898_15_gram115_run : box12898_15_gram114_left.bind (run row12898Orientation.signs 8 0x6198918393b6729581a3b6879786a376) = box12898_15_gram115_run0 :=
  box12898_15_gram115_run0_eq

private def box12898_15_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram115_run0 0 0 7 8 (123411461799654) false).map Grid.toRows)
private def box12898_15_gram115_left : Option (Grid 12) := box12898_15_gram115_leftRows.map Grid.ofRows
private theorem box12898_15_gram115_left_eq : splitChild? row12898Orientation.signs box12898_15_gram115_run0 0 0 7 8 (123411461799654) false = box12898_15_gram115_left := by decide +kernel

private def box12898_15_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram115_run0 0 0 7 8 (123411461799654) true).map Grid.toRows)
private def box12898_15_gram115_right : Option (Grid 12) := box12898_15_gram115_rightRows.map Grid.ofRows
private theorem box12898_15_gram115_right_eq : splitChild? row12898Orientation.signs box12898_15_gram115_run0 0 0 7 8 (123411461799654) true = box12898_15_gram115_right := by decide +kernel

private def box12898_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram115_left.bind (run row12898Orientation.signs 12 0x21303210217661a7726363b86198b687b387918761879783))).map Grid.toRows)
private def box12898_15_gram116_run0 : Option (Grid 12) := box12898_15_gram116_run0Rows.map Grid.ofRows
private theorem box12898_15_gram116_run0_eq : (box12898_15_gram115_left.bind (run row12898Orientation.signs 12 0x21303210217661a7726363b86198b687b387918761879783)) = box12898_15_gram116_run0 := by decide +kernel

private theorem box12898_15_gram116_run : box12898_15_gram115_left.bind (run row12898Orientation.signs 12 0x21303210217661a7726363b86198b687b387918761879783) = box12898_15_gram116_run0 :=
  box12898_15_gram116_run0_eq

private def box12898_15_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram116_run0 0 0 6 7 (80451446055555) false).map Grid.toRows)
private def box12898_15_gram116_left : Option (Grid 12) := box12898_15_gram116_leftRows.map Grid.ofRows
private theorem box12898_15_gram116_left_eq : splitChild? row12898Orientation.signs box12898_15_gram116_run0 0 0 6 7 (80451446055555) false = box12898_15_gram116_left := by decide +kernel

private def box12898_15_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram116_run0 0 0 6 7 (80451446055555) true).map Grid.toRows)
private def box12898_15_gram116_right : Option (Grid 12) := box12898_15_gram116_rightRows.map Grid.ofRows
private theorem box12898_15_gram116_right_eq : splitChild? row12898Orientation.signs box12898_15_gram116_run0 0 0 6 7 (80451446055555) true = box12898_15_gram116_right := by decide +kernel

private def box12898_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram116_left.bind (run row12898Orientation.signs 20 0xa1766172713272612130321072a621767263a23121303210a376217672632130321063b8b6872176))).map Grid.toRows)
private def box12898_15_gram117_run0 : Option (Grid 12) := box12898_15_gram117_run0Rows.map Grid.ofRows
private theorem box12898_15_gram117_run0_eq : (box12898_15_gram116_left.bind (run row12898Orientation.signs 20 0xa1766172713272612130321072a621767263a23121303210a376217672632130321063b8b6872176)) = box12898_15_gram117_run0 := by decide +kernel

private theorem box12898_15_gram117_run : box12898_15_gram116_left.bind (run row12898Orientation.signs 20 0xa1766172713272612130321072a621767263a23121303210a376217672632130321063b8b6872176) = box12898_15_gram117_run0 :=
  box12898_15_gram117_run0_eq

def box12898_15_gram117 : Tree 12 := .close 20 0xa1766172713272612130321072a621767263a23121303210a376217672632130321063b8b6872176
private theorem box12898_15_gram117_checked : box12898_15_gram117.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram116_left = true :=
  Tree.checkToFrom_close_eq box12898_15_gram117_run (by decide +kernel)

private def box12898_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram116_right.bind (run row12898Orientation.signs 21 0x32a1a261326121306120321061a7a376a276217672637163603260312130321061a76387618721767263))).map Grid.toRows)
private def box12898_15_gram118_run0 : Option (Grid 12) := box12898_15_gram118_run0Rows.map Grid.ofRows
private theorem box12898_15_gram118_run0_eq : (box12898_15_gram116_right.bind (run row12898Orientation.signs 21 0x32a1a261326121306120321061a7a376a276217672637163603260312130321061a76387618721767263)) = box12898_15_gram118_run0 := by decide +kernel

private theorem box12898_15_gram118_run : box12898_15_gram116_right.bind (run row12898Orientation.signs 21 0x32a1a261326121306120321061a7a376a276217672637163603260312130321061a76387618721767263) = box12898_15_gram118_run0 :=
  box12898_15_gram118_run0_eq

def box12898_15_gram118 : Tree 12 := .close 21 0x32a1a261326121306120321061a7a376a276217672637163603260312130321061a76387618721767263
private theorem box12898_15_gram118_checked : box12898_15_gram118.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram116_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram118_run (by decide +kernel)

def box12898_15_gram116 : Tree 12 := .split 12 0x21303210217661a7726363b86198b687b387918761879783 6 7 (80451446055555) box12898_15_gram117 box12898_15_gram118
private theorem box12898_15_gram116_checked : box12898_15_gram116.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram115_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram116_run box12898_15_gram116_left_eq box12898_15_gram116_right_eq box12898_15_gram117_checked box12898_15_gram118_checked

private def box12898_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram115_right.bind (run row12898Orientation.signs 30 0x603232616031632121306120321061a7217671837263603260312130321081972176729581a3726363b861a76197b687b387918761879786a8769783))).map Grid.toRows)
private def box12898_15_gram119_run0 : Option (Grid 12) := box12898_15_gram119_run0Rows.map Grid.ofRows
private theorem box12898_15_gram119_run0_eq : (box12898_15_gram115_right.bind (run row12898Orientation.signs 30 0x603232616031632121306120321061a7217671837263603260312130321081972176729581a3726363b861a76197b687b387918761879786a8769783)) = box12898_15_gram119_run0 := by decide +kernel

private theorem box12898_15_gram119_run : box12898_15_gram115_right.bind (run row12898Orientation.signs 30 0x603232616031632121306120321061a7217671837263603260312130321081972176729581a3726363b861a76197b687b387918761879786a8769783) = box12898_15_gram119_run0 :=
  box12898_15_gram119_run0_eq

def box12898_15_gram119 : Tree 12 := .close 30 0x603232616031632121306120321061a7217671837263603260312130321081972176729581a3726363b861a76197b687b387918761879786a8769783
private theorem box12898_15_gram119_checked : box12898_15_gram119.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram115_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram119_run (by decide +kernel)

def box12898_15_gram115 : Tree 12 := .split 8 0x6198918393b6729581a3b6879786a376 7 8 (123411461799654) box12898_15_gram116 box12898_15_gram119
private theorem box12898_15_gram115_checked : box12898_15_gram115.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram114_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram115_run box12898_15_gram115_left_eq box12898_15_gram115_right_eq box12898_15_gram116_checked box12898_15_gram119_checked

private def box12898_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram114_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_15_gram120_run0 : Option (Grid 12) := box12898_15_gram120_run0Rows.map Grid.ofRows
private theorem box12898_15_gram120_run0_eq : (box12898_15_gram114_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_15_gram120_run0 := by decide +kernel

private theorem box12898_15_gram120_run : box12898_15_gram114_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_15_gram120_run0 :=
  box12898_15_gram120_run0_eq

def box12898_15_gram120 : Tree 12 := .close 1 0x8076
private theorem box12898_15_gram120_checked : box12898_15_gram120.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram114_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram120_run (by decide +kernel)

def box12898_15_gram114 : Tree 12 := .split 2 0xb3878173 6 7 (86070898733550) box12898_15_gram115 box12898_15_gram120
private theorem box12898_15_gram114_checked : box12898_15_gram114.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram113_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram114_run box12898_15_gram114_left_eq box12898_15_gram114_right_eq box12898_15_gram115_checked box12898_15_gram120_checked

private def box12898_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram113_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_15_gram121_run0 : Option (Grid 12) := box12898_15_gram121_run0Rows.map Grid.ofRows
private theorem box12898_15_gram121_run0_eq : (box12898_15_gram113_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_15_gram121_run0 := by decide +kernel

private theorem box12898_15_gram121_run : box12898_15_gram113_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_15_gram121_run0 :=
  box12898_15_gram121_run0_eq

def box12898_15_gram121 : Tree 12 := .close 1 0x8076
private theorem box12898_15_gram121_checked : box12898_15_gram121.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram113_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram121_run (by decide +kernel)

def box12898_15_gram113 : Tree 12 := .split 0 0x0 7 8 (129540026201091) box12898_15_gram114 box12898_15_gram121
private theorem box12898_15_gram113_checked : box12898_15_gram113.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram112_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram113_run box12898_15_gram113_left_eq box12898_15_gram113_right_eq box12898_15_gram114_checked box12898_15_gram121_checked

private def box12898_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram112_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_15_gram122_run0 : Option (Grid 12) := box12898_15_gram122_run0Rows.map Grid.ofRows
private theorem box12898_15_gram122_run0_eq : (box12898_15_gram112_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_15_gram122_run0 := by decide +kernel

private theorem box12898_15_gram122_run : box12898_15_gram112_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_15_gram122_run0 :=
  box12898_15_gram122_run0_eq

def box12898_15_gram122 : Tree 12 := .close 1 0x8076
private theorem box12898_15_gram122_checked : box12898_15_gram122.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram112_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram122_run (by decide +kernel)

def box12898_15_gram112 : Tree 12 := .split 0 0x0 6 7 (97309804089540) box12898_15_gram113 box12898_15_gram122
private theorem box12898_15_gram112_checked : box12898_15_gram112.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram111_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram112_run box12898_15_gram112_left_eq box12898_15_gram112_right_eq box12898_15_gram113_checked box12898_15_gram122_checked

private def box12898_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram111_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_15_gram123_run0 : Option (Grid 12) := box12898_15_gram123_run0Rows.map Grid.ofRows
private theorem box12898_15_gram123_run0_eq : (box12898_15_gram111_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_15_gram123_run0 := by decide +kernel

private theorem box12898_15_gram123_run : box12898_15_gram111_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_15_gram123_run0 :=
  box12898_15_gram123_run0_eq

def box12898_15_gram123 : Tree 12 := .close 1 0x8076
private theorem box12898_15_gram123_checked : box12898_15_gram123.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram111_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram123_run (by decide +kernel)

def box12898_15_gram111 : Tree 12 := .split 0 0x0 7 8 (141797155003965) box12898_15_gram112 box12898_15_gram123
theorem box12898_15_gram111_checked : box12898_15_gram111.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram43_right = true :=
  Tree.checkToFrom_split_eq box12898_15_gram111_run box12898_15_gram111_left_eq box12898_15_gram111_right_eq box12898_15_gram112_checked box12898_15_gram123_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
