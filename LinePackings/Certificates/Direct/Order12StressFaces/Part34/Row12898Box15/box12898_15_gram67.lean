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
private theorem box12898_15_gram67_run : box12898_15_gram45_right.bind (run row12898Orientation.signs 0 0x0) = box12898_15_gram45_right :=
  run_from_zero row12898Orientation.signs 0 box12898_15_gram45_right

private def box12898_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram45_right 0 0 7 8 (138165150853548) false).map Grid.toRows)
private def box12898_15_gram67_left : Option (Grid 12) := box12898_15_gram67_leftRows.map Grid.ofRows
private theorem box12898_15_gram67_left_eq : splitChild? row12898Orientation.signs box12898_15_gram45_right 0 0 7 8 (138165150853548) false = box12898_15_gram67_left := by decide +kernel

private def box12898_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram45_right 0 0 7 8 (138165150853548) true).map Grid.toRows)
private def box12898_15_gram67_right : Option (Grid 12) := box12898_15_gram67_rightRows.map Grid.ofRows
private theorem box12898_15_gram67_right_eq : splitChild? row12898Orientation.signs box12898_15_gram45_right 0 0 7 8 (138165150853548) true = box12898_15_gram67_right := by decide +kernel

private def box12898_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram67_left.bind (run row12898Orientation.signs 1 0x8173))).map Grid.toRows)
private def box12898_15_gram68_run0 : Option (Grid 12) := box12898_15_gram68_run0Rows.map Grid.ofRows
private theorem box12898_15_gram68_run0_eq : (box12898_15_gram67_left.bind (run row12898Orientation.signs 1 0x8173)) = box12898_15_gram68_run0 := by decide +kernel

private theorem box12898_15_gram68_run : box12898_15_gram67_left.bind (run row12898Orientation.signs 1 0x8173) = box12898_15_gram68_run0 :=
  box12898_15_gram68_run0_eq

private def box12898_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram68_run0 0 0 6 7 (63593088021571) false).map Grid.toRows)
private def box12898_15_gram68_left : Option (Grid 12) := box12898_15_gram68_leftRows.map Grid.ofRows
private theorem box12898_15_gram68_left_eq : splitChild? row12898Orientation.signs box12898_15_gram68_run0 0 0 6 7 (63593088021571) false = box12898_15_gram68_left := by decide +kernel

private def box12898_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram68_run0 0 0 6 7 (63593088021571) true).map Grid.toRows)
private def box12898_15_gram68_right : Option (Grid 12) := box12898_15_gram68_rightRows.map Grid.ofRows
private theorem box12898_15_gram68_right_eq : splitChild? row12898Orientation.signs box12898_15_gram68_run0 0 0 6 7 (63593088021571) true = box12898_15_gram68_right := by decide +kernel

private theorem box12898_15_gram69_run : box12898_15_gram68_left.bind (run row12898Orientation.signs 0 0x0) = box12898_15_gram68_left :=
  run_from_zero row12898Orientation.signs 0 box12898_15_gram68_left

private def box12898_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram68_left 0 0 7 8 (127724024125882) false).map Grid.toRows)
private def box12898_15_gram69_left : Option (Grid 12) := box12898_15_gram69_leftRows.map Grid.ofRows
private theorem box12898_15_gram69_left_eq : splitChild? row12898Orientation.signs box12898_15_gram68_left 0 0 7 8 (127724024125882) false = box12898_15_gram69_left := by decide +kernel

private def box12898_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram68_left 0 0 7 8 (127724024125882) true).map Grid.toRows)
private def box12898_15_gram69_right : Option (Grid 12) := box12898_15_gram69_rightRows.map Grid.ofRows
private theorem box12898_15_gram69_right_eq : splitChild? row12898Orientation.signs box12898_15_gram68_left 0 0 7 8 (127724024125882) true = box12898_15_gram69_right := by decide +kernel

private def box12898_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram69_left.bind (run row12898Orientation.signs 9 0x9786978363b8b68793b6b673b687b3876387))).map Grid.toRows)
private def box12898_15_gram70_run0 : Option (Grid 12) := box12898_15_gram70_run0Rows.map Grid.ofRows
private theorem box12898_15_gram70_run0_eq : (box12898_15_gram69_left.bind (run row12898Orientation.signs 9 0x9786978363b8b68793b6b673b687b3876387)) = box12898_15_gram70_run0 := by decide +kernel

private theorem box12898_15_gram70_run : box12898_15_gram69_left.bind (run row12898Orientation.signs 9 0x9786978363b8b68793b6b673b687b3876387) = box12898_15_gram70_run0 :=
  box12898_15_gram70_run0_eq

private def box12898_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram70_run0 0 0 6 7 (57973635343576) false).map Grid.toRows)
private def box12898_15_gram70_left : Option (Grid 12) := box12898_15_gram70_leftRows.map Grid.ofRows
private theorem box12898_15_gram70_left_eq : splitChild? row12898Orientation.signs box12898_15_gram70_run0 0 0 6 7 (57973635343576) false = box12898_15_gram70_left := by decide +kernel

private def box12898_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram70_run0 0 0 6 7 (57973635343576) true).map Grid.toRows)
private def box12898_15_gram70_right : Option (Grid 12) := box12898_15_gram70_rightRows.map Grid.ofRows
private theorem box12898_15_gram70_right_eq : splitChild? row12898Orientation.signs box12898_15_gram70_run0 0 0 6 7 (57973635343576) true = box12898_15_gram70_right := by decide +kernel

private def box12898_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram70_left.bind (run row12898Orientation.signs 25 0x3210219792763276729572632130321075b9219797a6b98692767295a983726375b963b893b7b68797a69786a976a3769376))).map Grid.toRows)
private def box12898_15_gram71_run0 : Option (Grid 12) := box12898_15_gram71_run0Rows.map Grid.ofRows
private theorem box12898_15_gram71_run0_eq : (box12898_15_gram70_left.bind (run row12898Orientation.signs 25 0x3210219792763276729572632130321075b9219797a6b98692767295a983726375b963b893b7b68797a69786a976a3769376)) = box12898_15_gram71_run0 := by decide +kernel

private theorem box12898_15_gram71_run : box12898_15_gram70_left.bind (run row12898Orientation.signs 25 0x3210219792763276729572632130321075b9219797a6b98692767295a983726375b963b893b7b68797a69786a976a3769376) = box12898_15_gram71_run0 :=
  box12898_15_gram71_run0_eq

def box12898_15_gram71 : Tree 12 := .close 25 0x3210219792763276729572632130321075b9219797a6b98692767295a983726375b963b893b7b68797a69786a976a3769376
private theorem box12898_15_gram71_checked : box12898_15_gram71.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram70_left = true :=
  Tree.checkToFrom_close_eq box12898_15_gram71_run (by decide +kernel)

private def box12898_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram70_right.bind (run row12898Orientation.signs 28 0x31202197927672957263321075b9219797a692767295a9837263321075b993b7219797a6b986a376a983726363b893b7b6879786a3769376))).map Grid.toRows)
private def box12898_15_gram72_run0 : Option (Grid 12) := box12898_15_gram72_run0Rows.map Grid.ofRows
private theorem box12898_15_gram72_run0_eq : (box12898_15_gram70_right.bind (run row12898Orientation.signs 28 0x31202197927672957263321075b9219797a692767295a9837263321075b993b7219797a6b986a376a983726363b893b7b6879786a3769376)) = box12898_15_gram72_run0 := by decide +kernel

private theorem box12898_15_gram72_run : box12898_15_gram70_right.bind (run row12898Orientation.signs 28 0x31202197927672957263321075b9219797a692767295a9837263321075b993b7219797a6b986a376a983726363b893b7b6879786a3769376) = box12898_15_gram72_run0 :=
  box12898_15_gram72_run0_eq

def box12898_15_gram72 : Tree 12 := .close 28 0x31202197927672957263321075b9219797a692767295a9837263321075b993b7219797a6b986a376a983726363b893b7b6879786a3769376
private theorem box12898_15_gram72_checked : box12898_15_gram72.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram70_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram72_run (by decide +kernel)

def box12898_15_gram70 : Tree 12 := .split 9 0x9786978363b8b68793b6b673b687b3876387 6 7 (57973635343576) box12898_15_gram71 box12898_15_gram72
private theorem box12898_15_gram70_checked : box12898_15_gram70.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram69_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram70_run box12898_15_gram70_left_eq box12898_15_gram70_right_eq box12898_15_gram71_checked box12898_15_gram72_checked

private def box12898_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram69_right.bind (run row12898Orientation.signs 5 0x9783726393b7b3879786))).map Grid.toRows)
private def box12898_15_gram73_run0 : Option (Grid 12) := box12898_15_gram73_run0Rows.map Grid.ofRows
private theorem box12898_15_gram73_run0_eq : (box12898_15_gram69_right.bind (run row12898Orientation.signs 5 0x9783726393b7b3879786)) = box12898_15_gram73_run0 := by decide +kernel

private theorem box12898_15_gram73_run : box12898_15_gram69_right.bind (run row12898Orientation.signs 5 0x9783726393b7b3879786) = box12898_15_gram73_run0 :=
  box12898_15_gram73_run0_eq

private def box12898_15_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram73_run0 0 0 6 7 (57973635343576) false).map Grid.toRows)
private def box12898_15_gram73_left : Option (Grid 12) := box12898_15_gram73_leftRows.map Grid.ofRows
private theorem box12898_15_gram73_left_eq : splitChild? row12898Orientation.signs box12898_15_gram73_run0 0 0 6 7 (57973635343576) false = box12898_15_gram73_left := by decide +kernel

private def box12898_15_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram73_run0 0 0 6 7 (57973635343576) true).map Grid.toRows)
private def box12898_15_gram73_right : Option (Grid 12) := box12898_15_gram73_rightRows.map Grid.ofRows
private theorem box12898_15_gram73_right_eq : splitChild? row12898Orientation.signs box12898_15_gram73_run0 0 0 6 7 (57973635343576) true = box12898_15_gram73_right := by decide +kernel

private def box12898_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram73_left.bind (run row12898Orientation.signs 3 0xb6979786a376))).map Grid.toRows)
private def box12898_15_gram74_run0 : Option (Grid 12) := box12898_15_gram74_run0Rows.map Grid.ofRows
private theorem box12898_15_gram74_run0_eq : (box12898_15_gram73_left.bind (run row12898Orientation.signs 3 0xb6979786a376)) = box12898_15_gram74_run0 := by decide +kernel

private theorem box12898_15_gram74_run : box12898_15_gram73_left.bind (run row12898Orientation.signs 3 0xb6979786a376) = box12898_15_gram74_run0 :=
  box12898_15_gram74_run0_eq

private def box12898_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram74_run0 0 0 7 8 (132944587489715) false).map Grid.toRows)
private def box12898_15_gram74_left : Option (Grid 12) := box12898_15_gram74_leftRows.map Grid.ofRows
private theorem box12898_15_gram74_left_eq : splitChild? row12898Orientation.signs box12898_15_gram74_run0 0 0 7 8 (132944587489715) false = box12898_15_gram74_left := by decide +kernel

private def box12898_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram74_run0 0 0 7 8 (132944587489715) true).map Grid.toRows)
private def box12898_15_gram74_right : Option (Grid 12) := box12898_15_gram74_rightRows.map Grid.ofRows
private theorem box12898_15_gram74_right_eq : splitChild? row12898Orientation.signs box12898_15_gram74_run0 0 0 7 8 (132944587489715) true = box12898_15_gram74_right := by decide +kernel

private def box12898_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram74_left.bind (run row12898Orientation.signs 25 0x976565b3b65353626532321075b953b96597219753b6b986927672957263326075b963b853b76597b987b687b38793879786))).map Grid.toRows)
private def box12898_15_gram75_run0 : Option (Grid 12) := box12898_15_gram75_run0Rows.map Grid.ofRows
private theorem box12898_15_gram75_run0_eq : (box12898_15_gram74_left.bind (run row12898Orientation.signs 25 0x976565b3b65353626532321075b953b96597219753b6b986927672957263326075b963b853b76597b987b687b38793879786)) = box12898_15_gram75_run0 := by decide +kernel

private theorem box12898_15_gram75_run : box12898_15_gram74_left.bind (run row12898Orientation.signs 25 0x976565b3b65353626532321075b953b96597219753b6b986927672957263326075b963b853b76597b987b687b38793879786) = box12898_15_gram75_run0 :=
  box12898_15_gram75_run0_eq

def box12898_15_gram75 : Tree 12 := .close 25 0x976565b3b65353626532321075b953b96597219753b6b986927672957263326075b963b853b76597b987b687b38793879786
private theorem box12898_15_gram75_checked : box12898_15_gram75.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram74_left = true :=
  Tree.checkToFrom_close_eq box12898_15_gram75_run (by decide +kernel)

private def box12898_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram74_right.bind (run row12898Orientation.signs 32 0x21979276729572637163613261302130321075b961972197b9869276726360322130321061982197b687729581a3918375b963b8639893b7b697b987b687b38793879786a876))).map Grid.toRows)
private def box12898_15_gram76_run0 : Option (Grid 12) := box12898_15_gram76_run0Rows.map Grid.ofRows
private theorem box12898_15_gram76_run0_eq : (box12898_15_gram74_right.bind (run row12898Orientation.signs 32 0x21979276729572637163613261302130321075b961972197b9869276726360322130321061982197b687729581a3918375b963b8639893b7b697b987b687b38793879786a876)) = box12898_15_gram76_run0 := by decide +kernel

private def box12898_15_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram76_run0.bind (run row12898Orientation.signs 3 0x219792767295))).map Grid.toRows)
private def box12898_15_gram76_run32 : Option (Grid 12) := box12898_15_gram76_run32Rows.map Grid.ofRows
private theorem box12898_15_gram76_run32_eq : (box12898_15_gram76_run0.bind (run row12898Orientation.signs 3 0x219792767295)) = box12898_15_gram76_run32 := by decide +kernel

private theorem box12898_15_gram76_run : box12898_15_gram74_right.bind (run row12898Orientation.signs 35 0x21979276729572637163613261302130321075b961972197b9869276726360322130321061982197b687729581a3918375b963b8639893b7b697b987b687b38793879786a876) = box12898_15_gram76_run32 :=
  run_from_eq row12898Orientation.signs 32 3 0x21979276729572637163613261302130321075b961972197b9869276726360322130321061982197b687729581a3918375b963b8639893b7b697b987b687b38793879786a876 box12898_15_gram76_run0_eq (box12898_15_gram76_run32_eq)

def box12898_15_gram76 : Tree 12 := .close 35 0x21979276729572637163613261302130321075b961972197b9869276726360322130321061982197b687729581a3918375b963b8639893b7b697b987b687b38793879786a876
private theorem box12898_15_gram76_checked : box12898_15_gram76.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram74_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram76_run (by decide +kernel)

def box12898_15_gram74 : Tree 12 := .split 3 0xb6979786a376 7 8 (132944587489715) box12898_15_gram75 box12898_15_gram76
private theorem box12898_15_gram74_checked : box12898_15_gram74.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram73_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram74_run box12898_15_gram74_left_eq box12898_15_gram74_right_eq box12898_15_gram75_checked box12898_15_gram76_checked

private def box12898_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram73_right.bind (run row12898Orientation.signs 23 0x6198917661989176619891766198917661989176619881a397839183a376937672956173726363b8b6879786a876))).map Grid.toRows)
private def box12898_15_gram77_run0 : Option (Grid 12) := box12898_15_gram77_run0Rows.map Grid.ofRows
private theorem box12898_15_gram77_run0_eq : (box12898_15_gram73_right.bind (run row12898Orientation.signs 23 0x6198917661989176619891766198917661989176619881a397839183a376937672956173726363b8b6879786a876)) = box12898_15_gram77_run0 := by decide +kernel

private theorem box12898_15_gram77_run : box12898_15_gram73_right.bind (run row12898Orientation.signs 23 0x6198917661989176619891766198917661989176619881a397839183a376937672956173726363b8b6879786a876) = box12898_15_gram77_run0 :=
  box12898_15_gram77_run0_eq

private def box12898_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram77_run0 0 0 7 8 (132944587489715) false).map Grid.toRows)
private def box12898_15_gram77_left : Option (Grid 12) := box12898_15_gram77_leftRows.map Grid.ofRows
private theorem box12898_15_gram77_left_eq : splitChild? row12898Orientation.signs box12898_15_gram77_run0 0 0 7 8 (132944587489715) false = box12898_15_gram77_left := by decide +kernel

private def box12898_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram77_run0 0 0 7 8 (132944587489715) true).map Grid.toRows)
private def box12898_15_gram77_right : Option (Grid 12) := box12898_15_gram77_rightRows.map Grid.ofRows
private theorem box12898_15_gram77_right_eq : splitChild? row12898Orientation.signs box12898_15_gram77_run0 0 0 7 8 (132944587489715) true = box12898_15_gram77_right := by decide +kernel

private def box12898_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram77_left.bind (run row12898Orientation.signs 28 0x923193212130321092769176217672632130321093762176729572632130321075b993b761972197b9876387918761879786917697838173))).map Grid.toRows)
private def box12898_15_gram78_run0 : Option (Grid 12) := box12898_15_gram78_run0Rows.map Grid.ofRows
private theorem box12898_15_gram78_run0_eq : (box12898_15_gram77_left.bind (run row12898Orientation.signs 28 0x923193212130321092769176217672632130321093762176729572632130321075b993b761972197b9876387918761879786917697838173)) = box12898_15_gram78_run0 := by decide +kernel

private theorem box12898_15_gram78_run : box12898_15_gram77_left.bind (run row12898Orientation.signs 28 0x923193212130321092769176217672632130321093762176729572632130321075b993b761972197b9876387918761879786917697838173) = box12898_15_gram78_run0 :=
  box12898_15_gram78_run0_eq

def box12898_15_gram78 : Tree 12 := .close 28 0x923193212130321092769176217672632130321093762176729572632130321075b993b761972197b9876387918761879786917697838173
private theorem box12898_15_gram78_checked : box12898_15_gram78.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram77_left = true :=
  Tree.checkToFrom_close_eq box12898_15_gram78_run (by decide +kernel)

private def box12898_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram77_right.bind (run row12898Orientation.signs 31 0x93212130321021979286917682737263613221303210217672636172213032102176726321303210938621767295726363b86197b687b387918797869783))).map Grid.toRows)
private def box12898_15_gram79_run0 : Option (Grid 12) := box12898_15_gram79_run0Rows.map Grid.ofRows
private theorem box12898_15_gram79_run0_eq : (box12898_15_gram77_right.bind (run row12898Orientation.signs 31 0x93212130321021979286917682737263613221303210217672636172213032102176726321303210938621767295726363b86197b687b387918797869783)) = box12898_15_gram79_run0 := by decide +kernel

private theorem box12898_15_gram79_run : box12898_15_gram77_right.bind (run row12898Orientation.signs 31 0x93212130321021979286917682737263613221303210217672636172213032102176726321303210938621767295726363b86197b687b387918797869783) = box12898_15_gram79_run0 :=
  box12898_15_gram79_run0_eq

def box12898_15_gram79 : Tree 12 := .close 31 0x93212130321021979286917682737263613221303210217672636172213032102176726321303210938621767295726363b86197b687b387918797869783
private theorem box12898_15_gram79_checked : box12898_15_gram79.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram77_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram79_run (by decide +kernel)

def box12898_15_gram77 : Tree 12 := .split 23 0x6198917661989176619891766198917661989176619881a397839183a376937672956173726363b8b6879786a876 7 8 (132944587489715) box12898_15_gram78 box12898_15_gram79
private theorem box12898_15_gram77_checked : box12898_15_gram77.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram73_right = true :=
  Tree.checkToFrom_split_eq box12898_15_gram77_run box12898_15_gram77_left_eq box12898_15_gram77_right_eq box12898_15_gram78_checked box12898_15_gram79_checked

def box12898_15_gram73 : Tree 12 := .split 5 0x9783726393b7b3879786 6 7 (57973635343576) box12898_15_gram74 box12898_15_gram77
private theorem box12898_15_gram73_checked : box12898_15_gram73.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram69_right = true :=
  Tree.checkToFrom_split_eq box12898_15_gram73_run box12898_15_gram73_left_eq box12898_15_gram73_right_eq box12898_15_gram74_checked box12898_15_gram77_checked

def box12898_15_gram69 : Tree 12 := .split 0 0x0 7 8 (127724024125882) box12898_15_gram70 box12898_15_gram73
private theorem box12898_15_gram69_checked : box12898_15_gram69.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram68_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram69_run box12898_15_gram69_left_eq box12898_15_gram69_right_eq box12898_15_gram70_checked box12898_15_gram73_checked

private theorem box12898_15_gram80_run : box12898_15_gram68_right.bind (run row12898Orientation.signs 0 0x0) = box12898_15_gram68_right :=
  run_from_zero row12898Orientation.signs 0 box12898_15_gram68_right

private def box12898_15_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram68_right 0 0 7 8 (127724024125882) false).map Grid.toRows)
private def box12898_15_gram80_left : Option (Grid 12) := box12898_15_gram80_leftRows.map Grid.ofRows
private theorem box12898_15_gram80_left_eq : splitChild? row12898Orientation.signs box12898_15_gram68_right 0 0 7 8 (127724024125882) false = box12898_15_gram80_left := by decide +kernel

private def box12898_15_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram68_right 0 0 7 8 (127724024125882) true).map Grid.toRows)
private def box12898_15_gram80_right : Option (Grid 12) := box12898_15_gram80_rightRows.map Grid.ofRows
private theorem box12898_15_gram80_right_eq : splitChild? row12898Orientation.signs box12898_15_gram68_right 0 0 7 8 (127724024125882) true = box12898_15_gram80_right := by decide +kernel

private def box12898_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram80_left.bind (run row12898Orientation.signs 5 0x978393b6b687b3878173))).map Grid.toRows)
private def box12898_15_gram81_run0 : Option (Grid 12) := box12898_15_gram81_run0Rows.map Grid.ofRows
private theorem box12898_15_gram81_run0_eq : (box12898_15_gram80_left.bind (run row12898Orientation.signs 5 0x978393b6b687b3878173)) = box12898_15_gram81_run0 := by decide +kernel

private theorem box12898_15_gram81_run : box12898_15_gram80_left.bind (run row12898Orientation.signs 5 0x978393b6b687b3878173) = box12898_15_gram81_run0 :=
  box12898_15_gram81_run0_eq

private def box12898_15_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram81_run0 0 0 6 7 (69212540699566) false).map Grid.toRows)
private def box12898_15_gram81_left : Option (Grid 12) := box12898_15_gram81_leftRows.map Grid.ofRows
private theorem box12898_15_gram81_left_eq : splitChild? row12898Orientation.signs box12898_15_gram81_run0 0 0 6 7 (69212540699566) false = box12898_15_gram81_left := by decide +kernel

private def box12898_15_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram81_run0 0 0 6 7 (69212540699566) true).map Grid.toRows)
private def box12898_15_gram81_right : Option (Grid 12) := box12898_15_gram81_rightRows.map Grid.ofRows
private theorem box12898_15_gram81_right_eq : splitChild? row12898Orientation.signs box12898_15_gram81_run0 0 0 6 7 (69212540699566) true = box12898_15_gram81_right := by decide +kernel

private def box12898_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram81_left.bind (run row12898Orientation.signs 18 0x937697a6a9839376619893b7b69797a681a3a9839183a3769376726375b993b763879786))).map Grid.toRows)
private def box12898_15_gram82_run0 : Option (Grid 12) := box12898_15_gram82_run0Rows.map Grid.ofRows
private theorem box12898_15_gram82_run0_eq : (box12898_15_gram81_left.bind (run row12898Orientation.signs 18 0x937697a6a9839376619893b7b69797a681a3a9839183a3769376726375b993b763879786)) = box12898_15_gram82_run0 := by decide +kernel

private theorem box12898_15_gram82_run : box12898_15_gram81_left.bind (run row12898Orientation.signs 18 0x937697a6a9839376619893b7b69797a681a3a9839183a3769376726375b993b763879786) = box12898_15_gram82_run0 :=
  box12898_15_gram82_run0_eq

private def box12898_15_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram82_run0 0 0 7 8 (122503460762049) false).map Grid.toRows)
private def box12898_15_gram82_left : Option (Grid 12) := box12898_15_gram82_leftRows.map Grid.ofRows
private theorem box12898_15_gram82_left_eq : splitChild? row12898Orientation.signs box12898_15_gram82_run0 0 0 7 8 (122503460762049) false = box12898_15_gram82_left := by decide +kernel

private def box12898_15_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram82_run0 0 0 7 8 (122503460762049) true).map Grid.toRows)
private def box12898_15_gram82_right : Option (Grid 12) := box12898_15_gram82_rightRows.map Grid.ofRows
private theorem box12898_15_gram82_right_eq : splitChild? row12898Orientation.signs box12898_15_gram82_run0 0 0 7 8 (122503460762049) true = box12898_15_gram82_right := by decide +kernel

private def box12898_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram82_left.bind (run row12898Orientation.signs 32 0xb0959075976565b3b073507375637063705353627062506265326032903160316130321075b953b972b921b950b965976197938797a6b986927691769076b2957295b073a9637263b1637063a97190316031613075b963b893b753b76197b987b687b38797a69786a9837183))).map Grid.toRows)
private def box12898_15_gram83_run0 : Option (Grid 12) := box12898_15_gram83_run0Rows.map Grid.ofRows
private theorem box12898_15_gram83_run0_eq : (box12898_15_gram82_left.bind (run row12898Orientation.signs 32 0xb0959075976565b3b073507375637063705353627062506265326032903160316130321075b953b972b921b950b965976197938797a6b986927691769076b2957295b073a9637263b1637063a97190316031613075b963b893b753b76197b987b687b38797a69786a9837183)) = box12898_15_gram83_run0 := by decide +kernel

private def box12898_15_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram83_run0.bind (run row12898Orientation.signs 22 0xb0959075976565b3b073507375637063705353627062506265326032903160316130321075b953b972b921b9))).map Grid.toRows)
private def box12898_15_gram83_run32 : Option (Grid 12) := box12898_15_gram83_run32Rows.map Grid.ofRows
private theorem box12898_15_gram83_run32_eq : (box12898_15_gram83_run0.bind (run row12898Orientation.signs 22 0xb0959075976565b3b073507375637063705353627062506265326032903160316130321075b953b972b921b9)) = box12898_15_gram83_run32 := by decide +kernel

private theorem box12898_15_gram83_run : box12898_15_gram82_left.bind (run row12898Orientation.signs 54 0xb0959075976565b3b073507375637063705353627062506265326032903160316130321075b953b972b921b950b965976197938797a6b986927691769076b2957295b073a9637263b1637063a97190316031613075b963b893b753b76197b987b687b38797a69786a9837183) = box12898_15_gram83_run32 :=
  run_from_eq row12898Orientation.signs 32 22 0xb0959075976565b3b073507375637063705353627062506265326032903160316130321075b953b972b921b950b965976197938797a6b986927691769076b2957295b073a9637263b1637063a97190316031613075b963b893b753b76197b987b687b38797a69786a9837183 box12898_15_gram83_run0_eq (box12898_15_gram83_run32_eq)

def box12898_15_gram83 : Tree 12 := .close 54 0xb0959075976565b3b073507375637063705353627062506265326032903160316130321075b953b972b921b950b965976197938797a6b986927691769076b2957295b073a9637263b1637063a97190316031613075b963b893b753b76197b987b687b38797a69786a9837183
private theorem box12898_15_gram83_checked : box12898_15_gram83.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram82_left = true :=
  Tree.checkToFrom_close_eq box12898_15_gram83_run (by decide +kernel)

private def box12898_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram82_right.bind (run row12898Orientation.signs 30 0x91729752713272917261213032109276917621767263213032102176729572632130321075b9639893b761972197b987b38793876187978672957183))).map Grid.toRows)
private def box12898_15_gram84_run0 : Option (Grid 12) := box12898_15_gram84_run0Rows.map Grid.ofRows
private theorem box12898_15_gram84_run0_eq : (box12898_15_gram82_right.bind (run row12898Orientation.signs 30 0x91729752713272917261213032109276917621767263213032102176729572632130321075b9639893b761972197b987b38793876187978672957183)) = box12898_15_gram84_run0 := by decide +kernel

private theorem box12898_15_gram84_run : box12898_15_gram82_right.bind (run row12898Orientation.signs 30 0x91729752713272917261213032109276917621767263213032102176729572632130321075b9639893b761972197b987b38793876187978672957183) = box12898_15_gram84_run0 :=
  box12898_15_gram84_run0_eq

def box12898_15_gram84 : Tree 12 := .close 30 0x91729752713272917261213032109276917621767263213032102176729572632130321075b9639893b761972197b987b38793876187978672957183
private theorem box12898_15_gram84_checked : box12898_15_gram84.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram82_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram84_run (by decide +kernel)

def box12898_15_gram82 : Tree 12 := .split 18 0x937697a6a9839376619893b7b69797a681a3a9839183a3769376726375b993b763879786 7 8 (122503460762049) box12898_15_gram83 box12898_15_gram84
private theorem box12898_15_gram82_checked : box12898_15_gram82.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram81_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram82_run box12898_15_gram82_left_eq box12898_15_gram82_right_eq box12898_15_gram83_checked box12898_15_gram84_checked

private def box12898_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram81_right.bind (run row12898Orientation.signs 9 0x61989176619881a3918393b79786a3766173))).map Grid.toRows)
private def box12898_15_gram85_run0 : Option (Grid 12) := box12898_15_gram85_run0Rows.map Grid.ofRows
private theorem box12898_15_gram85_run0_eq : (box12898_15_gram81_right.bind (run row12898Orientation.signs 9 0x61989176619881a3918393b79786a3766173)) = box12898_15_gram85_run0 := by decide +kernel

private theorem box12898_15_gram85_run : box12898_15_gram81_right.bind (run row12898Orientation.signs 9 0x61989176619881a3918393b79786a3766173) = box12898_15_gram85_run0 :=
  box12898_15_gram85_run0_eq

private def box12898_15_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram85_run0 0 0 7 8 (122503460762049) false).map Grid.toRows)
private def box12898_15_gram85_left : Option (Grid 12) := box12898_15_gram85_leftRows.map Grid.ofRows
private theorem box12898_15_gram85_left_eq : splitChild? row12898Orientation.signs box12898_15_gram85_run0 0 0 7 8 (122503460762049) false = box12898_15_gram85_left := by decide +kernel

private def box12898_15_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram85_run0 0 0 7 8 (122503460762049) true).map Grid.toRows)
private def box12898_15_gram85_right : Option (Grid 12) := box12898_15_gram85_rightRows.map Grid.ofRows
private theorem box12898_15_gram85_right_eq : splitChild? row12898Orientation.signs box12898_15_gram85_run0 0 0 7 8 (122503460762049) true = box12898_15_gram85_right := by decide +kernel

private def box12898_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram85_left.bind (run row12898Orientation.signs 32 0x932121303210219772a692767295718372639132a2312130321075b9639893b7b987938797a6a37692762176729581a3a98372632130321075b963b8b6976197b98797a6a37621767295a983726375b993b76197b987b687b387938763879187978697837183))).map Grid.toRows)
private def box12898_15_gram86_run0 : Option (Grid 12) := box12898_15_gram86_run0Rows.map Grid.ofRows
private theorem box12898_15_gram86_run0_eq : (box12898_15_gram85_left.bind (run row12898Orientation.signs 32 0x932121303210219772a692767295718372639132a2312130321075b9639893b7b987938797a6a37692762176729581a3a98372632130321075b963b8b6976197b98797a6a37621767295a983726375b993b76197b987b687b387938763879187978697837183)) = box12898_15_gram86_run0 := by decide +kernel

private def box12898_15_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram86_run0.bind (run row12898Orientation.signs 19 0x932121303210219772a692767295718372639132a2312130321075b9639893b7b987938797a6))).map Grid.toRows)
private def box12898_15_gram86_run32 : Option (Grid 12) := box12898_15_gram86_run32Rows.map Grid.ofRows
private theorem box12898_15_gram86_run32_eq : (box12898_15_gram86_run0.bind (run row12898Orientation.signs 19 0x932121303210219772a692767295718372639132a2312130321075b9639893b7b987938797a6)) = box12898_15_gram86_run32 := by decide +kernel

private theorem box12898_15_gram86_run : box12898_15_gram85_left.bind (run row12898Orientation.signs 51 0x932121303210219772a692767295718372639132a2312130321075b9639893b7b987938797a6a37692762176729581a3a98372632130321075b963b8b6976197b98797a6a37621767295a983726375b993b76197b987b687b387938763879187978697837183) = box12898_15_gram86_run32 :=
  run_from_eq row12898Orientation.signs 32 19 0x932121303210219772a692767295718372639132a2312130321075b9639893b7b987938797a6a37692762176729581a3a98372632130321075b963b8b6976197b98797a6a37621767295a983726375b993b76197b987b687b387938763879187978697837183 box12898_15_gram86_run0_eq (box12898_15_gram86_run32_eq)

def box12898_15_gram86 : Tree 12 := .close 51 0x932121303210219772a692767295718372639132a2312130321075b9639893b7b987938797a6a37692762176729581a3a98372632130321075b963b8b6976197b98797a6a37621767295a983726375b993b76197b987b687b387938763879187978697837183
private theorem box12898_15_gram86_checked : box12898_15_gram86.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram85_left = true :=
  Tree.checkToFrom_close_eq box12898_15_gram86_run (by decide +kernel)

private def box12898_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram85_right.bind (run row12898Orientation.signs 14 0x21303210217661a7718381a3a3767295726363b8b687b3879786a876))).map Grid.toRows)
private def box12898_15_gram87_run0 : Option (Grid 12) := box12898_15_gram87_run0Rows.map Grid.ofRows
private theorem box12898_15_gram87_run0_eq : (box12898_15_gram85_right.bind (run row12898Orientation.signs 14 0x21303210217661a7718381a3a3767295726363b8b687b3879786a876)) = box12898_15_gram87_run0 := by decide +kernel

private theorem box12898_15_gram87_run : box12898_15_gram85_right.bind (run row12898Orientation.signs 14 0x21303210217661a7718381a3a3767295726363b8b687b3879786a876) = box12898_15_gram87_run0 :=
  box12898_15_gram87_run0_eq

private def box12898_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram87_run0 0 0 6 7 (72022267038563) false).map Grid.toRows)
private def box12898_15_gram87_left : Option (Grid 12) := box12898_15_gram87_leftRows.map Grid.ofRows
private theorem box12898_15_gram87_left_eq : splitChild? row12898Orientation.signs box12898_15_gram87_run0 0 0 6 7 (72022267038563) false = box12898_15_gram87_left := by decide +kernel

private def box12898_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram87_run0 0 0 6 7 (72022267038563) true).map Grid.toRows)
private def box12898_15_gram87_right : Option (Grid 12) := box12898_15_gram87_rightRows.map Grid.ofRows
private theorem box12898_15_gram87_right_eq : splitChild? row12898Orientation.signs box12898_15_gram87_run0 0 0 6 7 (72022267038563) true = box12898_15_gram87_right := by decide +kernel

private def box12898_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram87_left.bind (run row12898Orientation.signs 32 0x97629271726197212130321072a671a69286a17691762176827372636132a231213032102176726321303210217672632130321063b8b6876187217621303210))).map Grid.toRows)
private def box12898_15_gram88_run0 : Option (Grid 12) := box12898_15_gram88_run0Rows.map Grid.ofRows
private theorem box12898_15_gram88_run0_eq : (box12898_15_gram87_left.bind (run row12898Orientation.signs 32 0x97629271726197212130321072a671a69286a17691762176827372636132a231213032102176726321303210217672632130321063b8b6876187217621303210)) = box12898_15_gram88_run0 := by decide +kernel

private theorem box12898_15_gram88_run : box12898_15_gram87_left.bind (run row12898Orientation.signs 32 0x97629271726197212130321072a671a69286a17691762176827372636132a231213032102176726321303210217672632130321063b8b6876187217621303210) = box12898_15_gram88_run0 :=
  box12898_15_gram88_run0_eq

def box12898_15_gram88 : Tree 12 := .close 32 0x97629271726197212130321072a671a69286a17691762176827372636132a231213032102176726321303210217672632130321063b8b6876187217621303210
private theorem box12898_15_gram88_checked : box12898_15_gram88.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram87_left = true :=
  Tree.checkToFrom_close_eq box12898_15_gram88_run (by decide +kernel)

private def box12898_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram87_right.bind (run row12898Orientation.signs 32 0x632121306120321061a72176a1947263603260312130321061a7a9762176a983718372632130321063b861a78197b68791876187a9869786a8762176726321303210))).map Grid.toRows)
private def box12898_15_gram89_run0 : Option (Grid 12) := box12898_15_gram89_run0Rows.map Grid.ofRows
private theorem box12898_15_gram89_run0_eq : (box12898_15_gram87_right.bind (run row12898Orientation.signs 32 0x632121306120321061a72176a1947263603260312130321061a7a9762176a983718372632130321063b861a78197b68791876187a9869786a8762176726321303210)) = box12898_15_gram89_run0 := by decide +kernel

private def box12898_15_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram89_run0.bind (run row12898Orientation.signs 1 0x6321))).map Grid.toRows)
private def box12898_15_gram89_run32 : Option (Grid 12) := box12898_15_gram89_run32Rows.map Grid.ofRows
private theorem box12898_15_gram89_run32_eq : (box12898_15_gram89_run0.bind (run row12898Orientation.signs 1 0x6321)) = box12898_15_gram89_run32 := by decide +kernel

private theorem box12898_15_gram89_run : box12898_15_gram87_right.bind (run row12898Orientation.signs 33 0x632121306120321061a72176a1947263603260312130321061a7a9762176a983718372632130321063b861a78197b68791876187a9869786a8762176726321303210) = box12898_15_gram89_run32 :=
  run_from_eq row12898Orientation.signs 32 1 0x632121306120321061a72176a1947263603260312130321061a7a9762176a983718372632130321063b861a78197b68791876187a9869786a8762176726321303210 box12898_15_gram89_run0_eq (box12898_15_gram89_run32_eq)

def box12898_15_gram89 : Tree 12 := .close 33 0x632121306120321061a72176a1947263603260312130321061a7a9762176a983718372632130321063b861a78197b68791876187a9869786a8762176726321303210
private theorem box12898_15_gram89_checked : box12898_15_gram89.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram87_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram89_run (by decide +kernel)

def box12898_15_gram87 : Tree 12 := .split 14 0x21303210217661a7718381a3a3767295726363b8b687b3879786a876 6 7 (72022267038563) box12898_15_gram88 box12898_15_gram89
private theorem box12898_15_gram87_checked : box12898_15_gram87.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram85_right = true :=
  Tree.checkToFrom_split_eq box12898_15_gram87_run box12898_15_gram87_left_eq box12898_15_gram87_right_eq box12898_15_gram88_checked box12898_15_gram89_checked

def box12898_15_gram85 : Tree 12 := .split 9 0x61989176619881a3918393b79786a3766173 7 8 (122503460762049) box12898_15_gram86 box12898_15_gram87
private theorem box12898_15_gram85_checked : box12898_15_gram85.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram81_right = true :=
  Tree.checkToFrom_split_eq box12898_15_gram85_run box12898_15_gram85_left_eq box12898_15_gram85_right_eq box12898_15_gram86_checked box12898_15_gram87_checked

def box12898_15_gram81 : Tree 12 := .split 5 0x978393b6b687b3878173 6 7 (69212540699566) box12898_15_gram82 box12898_15_gram85
private theorem box12898_15_gram81_checked : box12898_15_gram81.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram80_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram81_run box12898_15_gram81_left_eq box12898_15_gram81_right_eq box12898_15_gram82_checked box12898_15_gram85_checked

private def box12898_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram80_right.bind (run row12898Orientation.signs 16 0x619891762130619881a3a37697839183326063b893b7b687b38761879786a876))).map Grid.toRows)
private def box12898_15_gram90_run0 : Option (Grid 12) := box12898_15_gram90_run0Rows.map Grid.ofRows
private theorem box12898_15_gram90_run0_eq : (box12898_15_gram80_right.bind (run row12898Orientation.signs 16 0x619891762130619881a3a37697839183326063b893b7b687b38761879786a876)) = box12898_15_gram90_run0 := by decide +kernel

private theorem box12898_15_gram90_run : box12898_15_gram80_right.bind (run row12898Orientation.signs 16 0x619891762130619881a3a37697839183326063b893b7b687b38761879786a876) = box12898_15_gram90_run0 :=
  box12898_15_gram90_run0_eq

private def box12898_15_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram90_run0 0 0 6 7 (69212540699566) false).map Grid.toRows)
private def box12898_15_gram90_left : Option (Grid 12) := box12898_15_gram90_leftRows.map Grid.ofRows
private theorem box12898_15_gram90_left_eq : splitChild? row12898Orientation.signs box12898_15_gram90_run0 0 0 6 7 (69212540699566) false = box12898_15_gram90_left := by decide +kernel

private def box12898_15_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram90_run0 0 0 6 7 (69212540699566) true).map Grid.toRows)
private def box12898_15_gram90_right : Option (Grid 12) := box12898_15_gram90_rightRows.map Grid.ofRows
private theorem box12898_15_gram90_right_eq : splitChild? row12898Orientation.signs box12898_15_gram90_run0 0 0 6 7 (69212540699566) true = box12898_15_gram90_right := by decide +kernel

private def box12898_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram90_left.bind (run row12898Orientation.signs 2 0x72959786))).map Grid.toRows)
private def box12898_15_gram91_run0 : Option (Grid 12) := box12898_15_gram91_run0Rows.map Grid.ofRows
private theorem box12898_15_gram91_run0_eq : (box12898_15_gram90_left.bind (run row12898Orientation.signs 2 0x72959786)) = box12898_15_gram91_run0 := by decide +kernel

private theorem box12898_15_gram91_run : box12898_15_gram90_left.bind (run row12898Orientation.signs 2 0x72959786) = box12898_15_gram91_run0 :=
  box12898_15_gram91_run0_eq

private def box12898_15_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram91_run0 0 0 7 8 (132944587489715) false).map Grid.toRows)
private def box12898_15_gram91_left : Option (Grid 12) := box12898_15_gram91_leftRows.map Grid.ofRows
private theorem box12898_15_gram91_left_eq : splitChild? row12898Orientation.signs box12898_15_gram91_run0 0 0 7 8 (132944587489715) false = box12898_15_gram91_left := by decide +kernel

private def box12898_15_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram91_run0 0 0 7 8 (132944587489715) true).map Grid.toRows)
private def box12898_15_gram91_right : Option (Grid 12) := box12898_15_gram91_rightRows.map Grid.ofRows
private theorem box12898_15_gram91_right_eq : splitChild? row12898Orientation.signs box12898_15_gram91_run0 0 0 7 8 (132944587489715) true = box12898_15_gram91_right := by decide +kernel

private def box12898_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram91_left.bind (run row12898Orientation.signs 16 0x2130321021303210217661977183918781a3a376726363b8b687b38797838173))).map Grid.toRows)
private def box12898_15_gram92_run0 : Option (Grid 12) := box12898_15_gram92_run0Rows.map Grid.ofRows
private theorem box12898_15_gram92_run0_eq : (box12898_15_gram91_left.bind (run row12898Orientation.signs 16 0x2130321021303210217661977183918781a3a376726363b8b687b38797838173)) = box12898_15_gram92_run0 := by decide +kernel

private theorem box12898_15_gram92_run : box12898_15_gram91_left.bind (run row12898Orientation.signs 16 0x2130321021303210217661977183918781a3a376726363b8b687b38797838173) = box12898_15_gram92_run0 :=
  box12898_15_gram92_run0_eq

private def box12898_15_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram92_run0 0 0 6 7 (66402814360568) false).map Grid.toRows)
private def box12898_15_gram92_left : Option (Grid 12) := box12898_15_gram92_leftRows.map Grid.ofRows
private theorem box12898_15_gram92_left_eq : splitChild? row12898Orientation.signs box12898_15_gram92_run0 0 0 6 7 (66402814360568) false = box12898_15_gram92_left := by decide +kernel

private def box12898_15_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram92_run0 0 0 6 7 (66402814360568) true).map Grid.toRows)
private def box12898_15_gram92_right : Option (Grid 12) := box12898_15_gram92_rightRows.map Grid.ofRows
private theorem box12898_15_gram92_right_eq : splitChild? row12898Orientation.signs box12898_15_gram92_run0 0 0 6 7 (66402814360568) true = box12898_15_gram92_right := by decide +kernel

private def box12898_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram92_left.bind (run row12898Orientation.signs 29 0x6321213032106197219772a671a69286a176827372636132a231213032102176726321303210a376217672632130321063b86197b68797862176))).map Grid.toRows)
private def box12898_15_gram93_run0 : Option (Grid 12) := box12898_15_gram93_run0Rows.map Grid.ofRows
private theorem box12898_15_gram93_run0_eq : (box12898_15_gram92_left.bind (run row12898Orientation.signs 29 0x6321213032106197219772a671a69286a176827372636132a231213032102176726321303210a376217672632130321063b86197b68797862176)) = box12898_15_gram93_run0 := by decide +kernel

private theorem box12898_15_gram93_run : box12898_15_gram92_left.bind (run row12898Orientation.signs 29 0x6321213032106197219772a671a69286a176827372636132a231213032102176726321303210a376217672632130321063b86197b68797862176) = box12898_15_gram93_run0 :=
  box12898_15_gram93_run0_eq

def box12898_15_gram93 : Tree 12 := .close 29 0x6321213032106197219772a671a69286a176827372636132a231213032102176726321303210a376217672632130321063b86197b68797862176
private theorem box12898_15_gram93_checked : box12898_15_gram93.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram92_left = true :=
  Tree.checkToFrom_close_eq box12898_15_gram93_run (by decide +kernel)

private def box12898_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram92_right.bind (run row12898Orientation.signs 31 0x632121306120321061a72176a194726360326031213032106197a9762176a983718372632130321063b881976197b68791876187a9869786a87621767263))).map Grid.toRows)
private def box12898_15_gram94_run0 : Option (Grid 12) := box12898_15_gram94_run0Rows.map Grid.ofRows
private theorem box12898_15_gram94_run0_eq : (box12898_15_gram92_right.bind (run row12898Orientation.signs 31 0x632121306120321061a72176a194726360326031213032106197a9762176a983718372632130321063b881976197b68791876187a9869786a87621767263)) = box12898_15_gram94_run0 := by decide +kernel

private theorem box12898_15_gram94_run : box12898_15_gram92_right.bind (run row12898Orientation.signs 31 0x632121306120321061a72176a194726360326031213032106197a9762176a983718372632130321063b881976197b68791876187a9869786a87621767263) = box12898_15_gram94_run0 :=
  box12898_15_gram94_run0_eq

def box12898_15_gram94 : Tree 12 := .close 31 0x632121306120321061a72176a194726360326031213032106197a9762176a983718372632130321063b881976197b68791876187a9869786a87621767263
private theorem box12898_15_gram94_checked : box12898_15_gram94.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram92_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram94_run (by decide +kernel)

def box12898_15_gram92 : Tree 12 := .split 16 0x2130321021303210217661977183918781a3a376726363b8b687b38797838173 6 7 (66402814360568) box12898_15_gram93 box12898_15_gram94
private theorem box12898_15_gram92_checked : box12898_15_gram92.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram91_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram92_run box12898_15_gram92_left_eq box12898_15_gram92_right_eq box12898_15_gram93_checked box12898_15_gram94_checked

private def box12898_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram91_right.bind (run row12898Orientation.signs 27 0x632121306120321061a72176a1947263603260312130321072b9a9762176b2957295a98372636197b987638791876187a9869786a876))).map Grid.toRows)
private def box12898_15_gram95_run0 : Option (Grid 12) := box12898_15_gram95_run0Rows.map Grid.ofRows
private theorem box12898_15_gram95_run0_eq : (box12898_15_gram91_right.bind (run row12898Orientation.signs 27 0x632121306120321061a72176a1947263603260312130321072b9a9762176b2957295a98372636197b987638791876187a9869786a876)) = box12898_15_gram95_run0 := by decide +kernel

private theorem box12898_15_gram95_run : box12898_15_gram91_right.bind (run row12898Orientation.signs 27 0x632121306120321061a72176a1947263603260312130321072b9a9762176b2957295a98372636197b987638791876187a9869786a876) = box12898_15_gram95_run0 :=
  box12898_15_gram95_run0_eq

def box12898_15_gram95 : Tree 12 := .close 27 0x632121306120321061a72176a1947263603260312130321072b9a9762176b2957295a98372636197b987638791876187a9869786a876
private theorem box12898_15_gram95_checked : box12898_15_gram95.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram91_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram95_run (by decide +kernel)

def box12898_15_gram91 : Tree 12 := .split 2 0x72959786 7 8 (132944587489715) box12898_15_gram92 box12898_15_gram95
private theorem box12898_15_gram91_checked : box12898_15_gram91.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram90_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram91_run box12898_15_gram91_left_eq box12898_15_gram91_right_eq box12898_15_gram92_checked box12898_15_gram95_checked

private def box12898_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram90_right.bind (run row12898Orientation.signs 32 0x613232a1a2613261632121306120321061a7a2762176a194718372636032213032108197a976a3762176729581a3a9837263603163b86197b68791876187a9869786a876a376))).map Grid.toRows)
private def box12898_15_gram96_run0 : Option (Grid 12) := box12898_15_gram96_run0Rows.map Grid.ofRows
private theorem box12898_15_gram96_run0_eq : (box12898_15_gram90_right.bind (run row12898Orientation.signs 32 0x613232a1a2613261632121306120321061a7a2762176a194718372636032213032108197a976a3762176729581a3a9837263603163b86197b68791876187a9869786a876a376)) = box12898_15_gram96_run0 := by decide +kernel

private def box12898_15_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram96_run0.bind (run row12898Orientation.signs 3 0x613232a1a261))).map Grid.toRows)
private def box12898_15_gram96_run32 : Option (Grid 12) := box12898_15_gram96_run32Rows.map Grid.ofRows
private theorem box12898_15_gram96_run32_eq : (box12898_15_gram96_run0.bind (run row12898Orientation.signs 3 0x613232a1a261)) = box12898_15_gram96_run32 := by decide +kernel

private theorem box12898_15_gram96_run : box12898_15_gram90_right.bind (run row12898Orientation.signs 35 0x613232a1a2613261632121306120321061a7a2762176a194718372636032213032108197a976a3762176729581a3a9837263603163b86197b68791876187a9869786a876a376) = box12898_15_gram96_run32 :=
  run_from_eq row12898Orientation.signs 32 3 0x613232a1a2613261632121306120321061a7a2762176a194718372636032213032108197a976a3762176729581a3a9837263603163b86197b68791876187a9869786a876a376 box12898_15_gram96_run0_eq (box12898_15_gram96_run32_eq)

def box12898_15_gram96 : Tree 12 := .close 35 0x613232a1a2613261632121306120321061a7a2762176a194718372636032213032108197a976a3762176729581a3a9837263603163b86197b68791876187a9869786a876a376
private theorem box12898_15_gram96_checked : box12898_15_gram96.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram90_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram96_run (by decide +kernel)

def box12898_15_gram90 : Tree 12 := .split 16 0x619891762130619881a3a37697839183326063b893b7b687b38761879786a876 6 7 (69212540699566) box12898_15_gram91 box12898_15_gram96
private theorem box12898_15_gram90_checked : box12898_15_gram90.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram80_right = true :=
  Tree.checkToFrom_split_eq box12898_15_gram90_run box12898_15_gram90_left_eq box12898_15_gram90_right_eq box12898_15_gram91_checked box12898_15_gram96_checked

def box12898_15_gram80 : Tree 12 := .split 0 0x0 7 8 (127724024125882) box12898_15_gram81 box12898_15_gram90
private theorem box12898_15_gram80_checked : box12898_15_gram80.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram68_right = true :=
  Tree.checkToFrom_split_eq box12898_15_gram80_run box12898_15_gram80_left_eq box12898_15_gram80_right_eq box12898_15_gram81_checked box12898_15_gram90_checked

def box12898_15_gram68 : Tree 12 := .split 1 0x8173 6 7 (63593088021571) box12898_15_gram69 box12898_15_gram80
private theorem box12898_15_gram68_checked : box12898_15_gram68.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram67_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram68_run box12898_15_gram68_left_eq box12898_15_gram68_right_eq box12898_15_gram69_checked box12898_15_gram80_checked

private def box12898_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram67_right.bind (run row12898Orientation.signs 4 0x93b67263b687b387))).map Grid.toRows)
private def box12898_15_gram97_run0 : Option (Grid 12) := box12898_15_gram97_run0Rows.map Grid.ofRows
private theorem box12898_15_gram97_run0_eq : (box12898_15_gram67_right.bind (run row12898Orientation.signs 4 0x93b67263b687b387)) = box12898_15_gram97_run0 := by decide +kernel

private theorem box12898_15_gram97_run : box12898_15_gram67_right.bind (run row12898Orientation.signs 4 0x93b67263b687b387) = box12898_15_gram97_run0 :=
  box12898_15_gram97_run0_eq

private def box12898_15_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram97_run0 0 0 6 7 (63593088021571) false).map Grid.toRows)
private def box12898_15_gram97_left : Option (Grid 12) := box12898_15_gram97_leftRows.map Grid.ofRows
private theorem box12898_15_gram97_left_eq : splitChild? row12898Orientation.signs box12898_15_gram97_run0 0 0 6 7 (63593088021571) false = box12898_15_gram97_left := by decide +kernel

private def box12898_15_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram97_run0 0 0 6 7 (63593088021571) true).map Grid.toRows)
private def box12898_15_gram97_right : Option (Grid 12) := box12898_15_gram97_rightRows.map Grid.ofRows
private theorem box12898_15_gram97_right_eq : splitChild? row12898Orientation.signs box12898_15_gram97_run0 0 0 6 7 (63593088021571) true = box12898_15_gram97_right := by decide +kernel

private def box12898_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram97_left.bind (run row12898Orientation.signs 4 0x937697839786a876))).map Grid.toRows)
private def box12898_15_gram98_run0 : Option (Grid 12) := box12898_15_gram98_run0Rows.map Grid.ofRows
private theorem box12898_15_gram98_run0_eq : (box12898_15_gram97_left.bind (run row12898Orientation.signs 4 0x937697839786a876)) = box12898_15_gram98_run0 := by decide +kernel

private theorem box12898_15_gram98_run : box12898_15_gram97_left.bind (run row12898Orientation.signs 4 0x937697839786a876) = box12898_15_gram98_run0 :=
  box12898_15_gram98_run0_eq

private def box12898_15_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram98_run0 0 0 7 8 (148606277581213) false).map Grid.toRows)
private def box12898_15_gram98_left : Option (Grid 12) := box12898_15_gram98_leftRows.map Grid.ofRows
private theorem box12898_15_gram98_left_eq : splitChild? row12898Orientation.signs box12898_15_gram98_run0 0 0 7 8 (148606277581213) false = box12898_15_gram98_left := by decide +kernel

private def box12898_15_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram98_run0 0 0 7 8 (148606277581213) true).map Grid.toRows)
private def box12898_15_gram98_right : Option (Grid 12) := box12898_15_gram98_rightRows.map Grid.ofRows
private theorem box12898_15_gram98_right_eq : splitChild? row12898Orientation.signs box12898_15_gram98_run0 0 0 7 8 (148606277581213) true = box12898_15_gram98_right := by decide +kernel

private def box12898_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram98_left.bind (run row12898Orientation.signs 10 0x619881a391839386a37663b8b687b38797838173))).map Grid.toRows)
private def box12898_15_gram99_run0 : Option (Grid 12) := box12898_15_gram99_run0Rows.map Grid.ofRows
private theorem box12898_15_gram99_run0_eq : (box12898_15_gram98_left.bind (run row12898Orientation.signs 10 0x619881a391839386a37663b8b687b38797838173)) = box12898_15_gram99_run0 := by decide +kernel

private theorem box12898_15_gram99_run : box12898_15_gram98_left.bind (run row12898Orientation.signs 10 0x619881a391839386a37663b8b687b38797838173) = box12898_15_gram99_run0 :=
  box12898_15_gram99_run0_eq

private def box12898_15_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram99_run0 0 0 6 7 (57973635343576) false).map Grid.toRows)
private def box12898_15_gram99_left : Option (Grid 12) := box12898_15_gram99_leftRows.map Grid.ofRows
private theorem box12898_15_gram99_left_eq : splitChild? row12898Orientation.signs box12898_15_gram99_run0 0 0 6 7 (57973635343576) false = box12898_15_gram99_left := by decide +kernel

private def box12898_15_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram99_run0 0 0 6 7 (57973635343576) true).map Grid.toRows)
private def box12898_15_gram99_right : Option (Grid 12) := box12898_15_gram99_rightRows.map Grid.ofRows
private theorem box12898_15_gram99_right_eq : splitChild? row12898Orientation.signs box12898_15_gram99_run0 0 0 6 7 (57973635343576) true = box12898_15_gram99_right := by decide +kernel

private def box12898_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram99_left.bind (run row12898Orientation.signs 28 0x97327291972193212130321092869176217682737263617221303210217672632130321021766197917661a36198729581a372b99786a376))).map Grid.toRows)
private def box12898_15_gram100_run0 : Option (Grid 12) := box12898_15_gram100_run0Rows.map Grid.ofRows
private theorem box12898_15_gram100_run0_eq : (box12898_15_gram99_left.bind (run row12898Orientation.signs 28 0x97327291972193212130321092869176217682737263617221303210217672632130321021766197917661a36198729581a372b99786a376)) = box12898_15_gram100_run0 := by decide +kernel

private theorem box12898_15_gram100_run : box12898_15_gram99_left.bind (run row12898Orientation.signs 28 0x97327291972193212130321092869176217682737263617221303210217672632130321021766197917661a36198729581a372b99786a376) = box12898_15_gram100_run0 :=
  box12898_15_gram100_run0_eq

def box12898_15_gram100 : Tree 12 := .close 28 0x97327291972193212130321092869176217682737263617221303210217672632130321021766197917661a36198729581a372b99786a376
private theorem box12898_15_gram100_checked : box12898_15_gram100.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram99_left = true :=
  Tree.checkToFrom_close_eq box12898_15_gram100_run (by decide +kernel)

private def box12898_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram99_right.bind (run row12898Orientation.signs 17 0x63212130612032102176726360322130321021767295603175b96197918761879786))).map Grid.toRows)
private def box12898_15_gram101_run0 : Option (Grid 12) := box12898_15_gram101_run0Rows.map Grid.ofRows
private theorem box12898_15_gram101_run0_eq : (box12898_15_gram99_right.bind (run row12898Orientation.signs 17 0x63212130612032102176726360322130321021767295603175b96197918761879786)) = box12898_15_gram101_run0 := by decide +kernel

private theorem box12898_15_gram101_run : box12898_15_gram99_right.bind (run row12898Orientation.signs 17 0x63212130612032102176726360322130321021767295603175b96197918761879786) = box12898_15_gram101_run0 :=
  box12898_15_gram101_run0_eq

def box12898_15_gram101 : Tree 12 := .close 17 0x63212130612032102176726360322130321021767295603175b96197918761879786
private theorem box12898_15_gram101_checked : box12898_15_gram101.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram99_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram101_run (by decide +kernel)

def box12898_15_gram99 : Tree 12 := .split 10 0x619881a391839386a37663b8b687b38797838173 6 7 (57973635343576) box12898_15_gram100 box12898_15_gram101
private theorem box12898_15_gram99_checked : box12898_15_gram99.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram98_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram99_run box12898_15_gram99_left_eq box12898_15_gram99_right_eq box12898_15_gram100_checked box12898_15_gram101_checked

private def box12898_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram98_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_15_gram102_run0 : Option (Grid 12) := box12898_15_gram102_run0Rows.map Grid.ofRows
private theorem box12898_15_gram102_run0_eq : (box12898_15_gram98_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_15_gram102_run0 := by decide +kernel

private theorem box12898_15_gram102_run : box12898_15_gram98_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_15_gram102_run0 :=
  box12898_15_gram102_run0_eq

def box12898_15_gram102 : Tree 12 := .close 1 0x8076
private theorem box12898_15_gram102_checked : box12898_15_gram102.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram98_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram102_run (by decide +kernel)

def box12898_15_gram98 : Tree 12 := .split 4 0x937697839786a876 7 8 (148606277581213) box12898_15_gram99 box12898_15_gram102
private theorem box12898_15_gram98_checked : box12898_15_gram98.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram97_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram98_run box12898_15_gram98_left_eq box12898_15_gram98_right_eq box12898_15_gram99_checked box12898_15_gram102_checked

private def box12898_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram97_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_15_gram103_run0 : Option (Grid 12) := box12898_15_gram103_run0Rows.map Grid.ofRows
private theorem box12898_15_gram103_run0_eq : (box12898_15_gram97_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_15_gram103_run0 := by decide +kernel

private theorem box12898_15_gram103_run : box12898_15_gram97_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_15_gram103_run0 :=
  box12898_15_gram103_run0_eq

def box12898_15_gram103 : Tree 12 := .close 1 0x8076
private theorem box12898_15_gram103_checked : box12898_15_gram103.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram97_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram103_run (by decide +kernel)

def box12898_15_gram97 : Tree 12 := .split 4 0x93b67263b687b387 6 7 (63593088021571) box12898_15_gram98 box12898_15_gram103
private theorem box12898_15_gram97_checked : box12898_15_gram97.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram67_right = true :=
  Tree.checkToFrom_split_eq box12898_15_gram97_run box12898_15_gram97_left_eq box12898_15_gram97_right_eq box12898_15_gram98_checked box12898_15_gram103_checked

def box12898_15_gram67 : Tree 12 := .split 0 0x0 7 8 (138165150853548) box12898_15_gram68 box12898_15_gram97
theorem box12898_15_gram67_checked : box12898_15_gram67.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram45_right = true :=
  Tree.checkToFrom_split_eq box12898_15_gram67_run box12898_15_gram67_left_eq box12898_15_gram67_right_eq box12898_15_gram68_checked box12898_15_gram97_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
