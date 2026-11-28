module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box15.Bounds

/-! # Gram checks for row 12263 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12263_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram22_right.bind (run row12263Orientation.signs 1 0xb085))).map Grid.toRows)
private def box12263_15_gram94_run0 : Option (Grid 12) := box12263_15_gram94_run0Rows.map Grid.ofRows
private theorem box12263_15_gram94_run0_eq : (box12263_15_gram22_right.bind (run row12263Orientation.signs 1 0xb085)) = box12263_15_gram94_run0 := by decide +kernel

private theorem box12263_15_gram94_run : box12263_15_gram22_right.bind (run row12263Orientation.signs 1 0xb085) = box12263_15_gram94_run0 :=
  box12263_15_gram94_run0_eq

private def box12263_15_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram94_run0 0 0 6 8 (-74831993377562) false).map Grid.toRows)
private def box12263_15_gram94_left : Option (Grid 12) := box12263_15_gram94_leftRows.map Grid.ofRows
private theorem box12263_15_gram94_left_eq : splitChild? row12263Orientation.signs box12263_15_gram94_run0 0 0 6 8 (-74831993377562) false = box12263_15_gram94_left := by decide +kernel

private def box12263_15_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram94_run0 0 0 6 8 (-74831993377562) true).map Grid.toRows)
private def box12263_15_gram94_right : Option (Grid 12) := box12263_15_gram94_rightRows.map Grid.ofRows
private theorem box12263_15_gram94_right_eq : splitChild? row12263Orientation.signs box12263_15_gram94_run0 0 0 6 8 (-74831993377562) true = box12263_15_gram94_right := by decide +kernel

private def box12263_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram94_left.bind (run row12263Orientation.signs 2 0xa8b787b6))).map Grid.toRows)
private def box12263_15_gram95_run0 : Option (Grid 12) := box12263_15_gram95_run0Rows.map Grid.ofRows
private theorem box12263_15_gram95_run0_eq : (box12263_15_gram94_left.bind (run row12263Orientation.signs 2 0xa8b787b6)) = box12263_15_gram95_run0 := by decide +kernel

private theorem box12263_15_gram95_run : box12263_15_gram94_left.bind (run row12263Orientation.signs 2 0xa8b787b6) = box12263_15_gram95_run0 :=
  box12263_15_gram95_run0_eq

private def box12263_15_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram95_run0 0 0 8 11 (-74831993377562) false).map Grid.toRows)
private def box12263_15_gram95_left : Option (Grid 12) := box12263_15_gram95_leftRows.map Grid.ofRows
private theorem box12263_15_gram95_left_eq : splitChild? row12263Orientation.signs box12263_15_gram95_run0 0 0 8 11 (-74831993377562) false = box12263_15_gram95_left := by decide +kernel

private def box12263_15_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram95_run0 0 0 8 11 (-74831993377562) true).map Grid.toRows)
private def box12263_15_gram95_right : Option (Grid 12) := box12263_15_gram95_rightRows.map Grid.ofRows
private theorem box12263_15_gram95_right_eq : splitChild? row12263Orientation.signs box12263_15_gram95_run0 0 0 8 11 (-74831993377562) true = box12263_15_gram95_right := by decide +kernel

private def box12263_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram95_left.bind (run row12263Orientation.signs 1 0xa8b6))).map Grid.toRows)
private def box12263_15_gram96_run0 : Option (Grid 12) := box12263_15_gram96_run0Rows.map Grid.ofRows
private theorem box12263_15_gram96_run0_eq : (box12263_15_gram95_left.bind (run row12263Orientation.signs 1 0xa8b6)) = box12263_15_gram96_run0 := by decide +kernel

private theorem box12263_15_gram96_run : box12263_15_gram95_left.bind (run row12263Orientation.signs 1 0xa8b6) = box12263_15_gram96_run0 :=
  box12263_15_gram96_run0_eq

private def box12263_15_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram96_run0 0 0 6 8 (-97309804089542) false).map Grid.toRows)
private def box12263_15_gram96_left : Option (Grid 12) := box12263_15_gram96_leftRows.map Grid.ofRows
private theorem box12263_15_gram96_left_eq : splitChild? row12263Orientation.signs box12263_15_gram96_run0 0 0 6 8 (-97309804089542) false = box12263_15_gram96_left := by decide +kernel

private def box12263_15_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram96_run0 0 0 6 8 (-97309804089542) true).map Grid.toRows)
private def box12263_15_gram96_right : Option (Grid 12) := box12263_15_gram96_rightRows.map Grid.ofRows
private theorem box12263_15_gram96_right_eq : splitChild? row12263Orientation.signs box12263_15_gram96_run0 0 0 6 8 (-97309804089542) true = box12263_15_gram96_right := by decide +kernel

private def box12263_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram96_left.bind (run row12263Orientation.signs 10 0x64a9649884b7b497a9b687b6b8a687a6a896b986))).map Grid.toRows)
private def box12263_15_gram97_run0 : Option (Grid 12) := box12263_15_gram97_run0Rows.map Grid.ofRows
private theorem box12263_15_gram97_run0_eq : (box12263_15_gram96_left.bind (run row12263Orientation.signs 10 0x64a9649884b7b497a9b687b6b8a687a6a896b986)) = box12263_15_gram97_run0 := by decide +kernel

private theorem box12263_15_gram97_run : box12263_15_gram96_left.bind (run row12263Orientation.signs 10 0x64a9649884b7b497a9b687b6b8a687a6a896b986) = box12263_15_gram97_run0 :=
  box12263_15_gram97_run0_eq

def box12263_15_gram97 : Tree 12 := .close 10 0x64a9649884b7b497a9b687b6b8a687a6a896b986
private theorem box12263_15_gram97_checked : box12263_15_gram97.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram96_left = true :=
  Tree.checkToFrom_close_eq box12263_15_gram97_run (by decide +kernel)

private def box12263_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram96_right.bind (run row12263Orientation.signs 8 0x958665b86498b8a684a665a8a8b6a896))).map Grid.toRows)
private def box12263_15_gram98_run0 : Option (Grid 12) := box12263_15_gram98_run0Rows.map Grid.ofRows
private theorem box12263_15_gram98_run0_eq : (box12263_15_gram96_right.bind (run row12263Orientation.signs 8 0x958665b86498b8a684a665a8a8b6a896)) = box12263_15_gram98_run0 := by decide +kernel

private theorem box12263_15_gram98_run : box12263_15_gram96_right.bind (run row12263Orientation.signs 8 0x958665b86498b8a684a665a8a8b6a896) = box12263_15_gram98_run0 :=
  box12263_15_gram98_run0_eq

private def box12263_15_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram98_run0 0 0 8 11 (-98223935016826) false).map Grid.toRows)
private def box12263_15_gram98_left : Option (Grid 12) := box12263_15_gram98_leftRows.map Grid.ofRows
private theorem box12263_15_gram98_left_eq : splitChild? row12263Orientation.signs box12263_15_gram98_run0 0 0 8 11 (-98223935016826) false = box12263_15_gram98_left := by decide +kernel

private def box12263_15_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram98_run0 0 0 8 11 (-98223935016826) true).map Grid.toRows)
private def box12263_15_gram98_right : Option (Grid 12) := box12263_15_gram98_rightRows.map Grid.ofRows
private theorem box12263_15_gram98_right_eq : splitChild? row12263Orientation.signs box12263_15_gram98_run0 0 0 8 11 (-98223935016826) true = box12263_15_gram98_right := by decide +kernel

private def box12263_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram98_left.bind (run row12263Orientation.signs 5 0xb896b986b985958665b8))).map Grid.toRows)
private def box12263_15_gram99_run0 : Option (Grid 12) := box12263_15_gram99_run0Rows.map Grid.ofRows
private theorem box12263_15_gram99_run0_eq : (box12263_15_gram98_left.bind (run row12263Orientation.signs 5 0xb896b986b985958665b8)) = box12263_15_gram99_run0 := by decide +kernel

private theorem box12263_15_gram99_run : box12263_15_gram98_left.bind (run row12263Orientation.signs 5 0xb896b986b985958665b8) = box12263_15_gram99_run0 :=
  box12263_15_gram99_run0_eq

def box12263_15_gram99 : Tree 12 := .close 5 0xb896b986b985958665b8
private theorem box12263_15_gram99_checked : box12263_15_gram99.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram98_left = true :=
  Tree.checkToFrom_close_eq box12263_15_gram99_run (by decide +kernel)

private def box12263_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram98_right.bind (run row12263Orientation.signs 9 0x64988497649797b687b684b6b496b986b985))).map Grid.toRows)
private def box12263_15_gram100_run0 : Option (Grid 12) := box12263_15_gram100_run0Rows.map Grid.ofRows
private theorem box12263_15_gram100_run0_eq : (box12263_15_gram98_right.bind (run row12263Orientation.signs 9 0x64988497649797b687b684b6b496b986b985)) = box12263_15_gram100_run0 := by decide +kernel

private theorem box12263_15_gram100_run : box12263_15_gram98_right.bind (run row12263Orientation.signs 9 0x64988497649797b687b684b6b496b986b985) = box12263_15_gram100_run0 :=
  box12263_15_gram100_run0_eq

def box12263_15_gram100 : Tree 12 := .close 9 0x64988497649797b687b684b6b496b986b985
private theorem box12263_15_gram100_checked : box12263_15_gram100.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram98_right = true :=
  Tree.checkToFrom_close_eq box12263_15_gram100_run (by decide +kernel)

def box12263_15_gram98 : Tree 12 := .split 8 0x958665b86498b8a684a665a8a8b6a896 8 11 (-98223935016826) box12263_15_gram99 box12263_15_gram100
private theorem box12263_15_gram98_checked : box12263_15_gram98.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram96_right = true :=
  Tree.checkToFrom_split_eq box12263_15_gram98_run box12263_15_gram98_left_eq box12263_15_gram98_right_eq box12263_15_gram99_checked box12263_15_gram100_checked

def box12263_15_gram96 : Tree 12 := .split 1 0xa8b6 6 8 (-97309804089542) box12263_15_gram97 box12263_15_gram98
private theorem box12263_15_gram96_checked : box12263_15_gram96.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram95_left = true :=
  Tree.checkToFrom_split_eq box12263_15_gram96_run box12263_15_gram96_left_eq box12263_15_gram96_right_eq box12263_15_gram97_checked box12263_15_gram98_checked

private def box12263_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram95_right.bind (run row12263Orientation.signs 4 0xa896a9b6a8b6b986))).map Grid.toRows)
private def box12263_15_gram101_run0 : Option (Grid 12) := box12263_15_gram101_run0Rows.map Grid.ofRows
private theorem box12263_15_gram101_run0_eq : (box12263_15_gram95_right.bind (run row12263Orientation.signs 4 0xa896a9b6a8b6b986)) = box12263_15_gram101_run0 := by decide +kernel

private theorem box12263_15_gram101_run : box12263_15_gram95_right.bind (run row12263Orientation.signs 4 0xa896a9b6a8b6b986) = box12263_15_gram101_run0 :=
  box12263_15_gram101_run0_eq

def box12263_15_gram101 : Tree 12 := .close 4 0xa896a9b6a8b6b986
private theorem box12263_15_gram101_checked : box12263_15_gram101.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram95_right = true :=
  Tree.checkToFrom_close_eq box12263_15_gram101_run (by decide +kernel)

def box12263_15_gram95 : Tree 12 := .split 2 0xa8b787b6 8 11 (-74831993377562) box12263_15_gram96 box12263_15_gram101
private theorem box12263_15_gram95_checked : box12263_15_gram95.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram94_left = true :=
  Tree.checkToFrom_split_eq box12263_15_gram95_run box12263_15_gram95_left_eq box12263_15_gram95_right_eq box12263_15_gram96_checked box12263_15_gram101_checked

private def box12263_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram94_right.bind (run row12263Orientation.signs 2 0xa8b787b6))).map Grid.toRows)
private def box12263_15_gram102_run0 : Option (Grid 12) := box12263_15_gram102_run0Rows.map Grid.ofRows
private theorem box12263_15_gram102_run0_eq : (box12263_15_gram94_right.bind (run row12263Orientation.signs 2 0xa8b787b6)) = box12263_15_gram102_run0 := by decide +kernel

private theorem box12263_15_gram102_run : box12263_15_gram94_right.bind (run row12263Orientation.signs 2 0xa8b787b6) = box12263_15_gram102_run0 :=
  box12263_15_gram102_run0_eq

private def box12263_15_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram102_run0 0 0 8 11 (-74831993377562) false).map Grid.toRows)
private def box12263_15_gram102_left : Option (Grid 12) := box12263_15_gram102_leftRows.map Grid.ofRows
private theorem box12263_15_gram102_left_eq : splitChild? row12263Orientation.signs box12263_15_gram102_run0 0 0 8 11 (-74831993377562) false = box12263_15_gram102_left := by decide +kernel

private def box12263_15_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram102_run0 0 0 8 11 (-74831993377562) true).map Grid.toRows)
private def box12263_15_gram102_right : Option (Grid 12) := box12263_15_gram102_rightRows.map Grid.ofRows
private theorem box12263_15_gram102_right_eq : splitChild? row12263Orientation.signs box12263_15_gram102_run0 0 0 8 11 (-74831993377562) true = box12263_15_gram102_right := by decide +kernel

private theorem box12263_15_gram103_run : box12263_15_gram102_left.bind (run row12263Orientation.signs 0 0x0) = box12263_15_gram102_left :=
  run_from_zero row12263Orientation.signs 0 box12263_15_gram102_left

private def box12263_15_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram102_left 0 0 6 8 (-52354182665582) false).map Grid.toRows)
private def box12263_15_gram103_left : Option (Grid 12) := box12263_15_gram103_leftRows.map Grid.ofRows
private theorem box12263_15_gram103_left_eq : splitChild? row12263Orientation.signs box12263_15_gram102_left 0 0 6 8 (-52354182665582) false = box12263_15_gram103_left := by decide +kernel

private def box12263_15_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram102_left 0 0 6 8 (-52354182665582) true).map Grid.toRows)
private def box12263_15_gram103_right : Option (Grid 12) := box12263_15_gram103_rightRows.map Grid.ofRows
private theorem box12263_15_gram103_right_eq : splitChild? row12263Orientation.signs box12263_15_gram102_left 0 0 6 8 (-52354182665582) true = box12263_15_gram103_right := by decide +kernel

private def box12263_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram103_left.bind (run row12263Orientation.signs 1 0xa8b6))).map Grid.toRows)
private def box12263_15_gram104_run0 : Option (Grid 12) := box12263_15_gram104_run0Rows.map Grid.ofRows
private theorem box12263_15_gram104_run0_eq : (box12263_15_gram103_left.bind (run row12263Orientation.signs 1 0xa8b6)) = box12263_15_gram104_run0 := by decide +kernel

private theorem box12263_15_gram104_run : box12263_15_gram103_left.bind (run row12263Orientation.signs 1 0xa8b6) = box12263_15_gram104_run0 :=
  box12263_15_gram104_run0_eq

private def box12263_15_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram104_run0 0 0 8 11 (-97309804089542) false).map Grid.toRows)
private def box12263_15_gram104_left : Option (Grid 12) := box12263_15_gram104_leftRows.map Grid.ofRows
private theorem box12263_15_gram104_left_eq : splitChild? row12263Orientation.signs box12263_15_gram104_run0 0 0 8 11 (-97309804089542) false = box12263_15_gram104_left := by decide +kernel

private def box12263_15_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram104_run0 0 0 8 11 (-97309804089542) true).map Grid.toRows)
private def box12263_15_gram104_right : Option (Grid 12) := box12263_15_gram104_rightRows.map Grid.ofRows
private theorem box12263_15_gram104_right_eq : splitChild? row12263Orientation.signs box12263_15_gram104_run0 0 0 8 11 (-97309804089542) true = box12263_15_gram104_right := by decide +kernel

private def box12263_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram104_left.bind (run row12263Orientation.signs 22 0x3120219797b672b6b296b986928682b58265917474ba86b965b8b49797b6b896b986b2a5b985a586958665b8))).map Grid.toRows)
private def box12263_15_gram105_run0 : Option (Grid 12) := box12263_15_gram105_run0Rows.map Grid.ofRows
private theorem box12263_15_gram105_run0_eq : (box12263_15_gram104_left.bind (run row12263Orientation.signs 22 0x3120219797b672b6b296b986928682b58265917474ba86b965b8b49797b6b896b986b2a5b985a586958665b8)) = box12263_15_gram105_run0 := by decide +kernel

private theorem box12263_15_gram105_run : box12263_15_gram104_left.bind (run row12263Orientation.signs 22 0x3120219797b672b6b296b986928682b58265917474ba86b965b8b49797b6b896b986b2a5b985a586958665b8) = box12263_15_gram105_run0 :=
  box12263_15_gram105_run0_eq

def box12263_15_gram105 : Tree 12 := .close 22 0x3120219797b672b6b296b986928682b58265917474ba86b965b8b49797b6b896b986b2a5b985a586958665b8
private theorem box12263_15_gram105_checked : box12263_15_gram105.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram104_left = true :=
  Tree.checkToFrom_close_eq box12263_15_gram105_run (by decide +kernel)

private def box12263_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram104_right.bind (run row12263Orientation.signs 5 0xb896b986b985958665b8))).map Grid.toRows)
private def box12263_15_gram106_run0 : Option (Grid 12) := box12263_15_gram106_run0Rows.map Grid.ofRows
private theorem box12263_15_gram106_run0_eq : (box12263_15_gram104_right.bind (run row12263Orientation.signs 5 0xb896b986b985958665b8)) = box12263_15_gram106_run0 := by decide +kernel

private theorem box12263_15_gram106_run : box12263_15_gram104_right.bind (run row12263Orientation.signs 5 0xb896b986b985958665b8) = box12263_15_gram106_run0 :=
  box12263_15_gram106_run0_eq

def box12263_15_gram106 : Tree 12 := .close 5 0xb896b986b985958665b8
private theorem box12263_15_gram106_checked : box12263_15_gram106.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram104_right = true :=
  Tree.checkToFrom_close_eq box12263_15_gram106_run (by decide +kernel)

def box12263_15_gram104 : Tree 12 := .split 1 0xa8b6 8 11 (-97309804089542) box12263_15_gram105 box12263_15_gram106
private theorem box12263_15_gram104_checked : box12263_15_gram104.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram103_left = true :=
  Tree.checkToFrom_split_eq box12263_15_gram104_run box12263_15_gram104_left_eq box12263_15_gram104_right_eq box12263_15_gram105_checked box12263_15_gram106_checked

private def box12263_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram103_right.bind (run row12263Orientation.signs 10 0xa986958682b5b2a5b18365a8b387a8b687b6a586))).map Grid.toRows)
private def box12263_15_gram107_run0 : Option (Grid 12) := box12263_15_gram107_run0Rows.map Grid.ofRows
private theorem box12263_15_gram107_run0_eq : (box12263_15_gram103_right.bind (run row12263Orientation.signs 10 0xa986958682b5b2a5b18365a8b387a8b687b6a586)) = box12263_15_gram107_run0 := by decide +kernel

private theorem box12263_15_gram107_run : box12263_15_gram103_right.bind (run row12263Orientation.signs 10 0xa986958682b5b2a5b18365a8b387a8b687b6a586) = box12263_15_gram107_run0 :=
  box12263_15_gram107_run0_eq

private def box12263_15_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram107_run0 0 0 8 11 (-97309804089542) false).map Grid.toRows)
private def box12263_15_gram107_left : Option (Grid 12) := box12263_15_gram107_leftRows.map Grid.ofRows
private theorem box12263_15_gram107_left_eq : splitChild? row12263Orientation.signs box12263_15_gram107_run0 0 0 8 11 (-97309804089542) false = box12263_15_gram107_left := by decide +kernel

private def box12263_15_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram107_run0 0 0 8 11 (-97309804089542) true).map Grid.toRows)
private def box12263_15_gram107_right : Option (Grid 12) := box12263_15_gram107_rightRows.map Grid.ofRows
private theorem box12263_15_gram107_right_eq : splitChild? row12263Orientation.signs box12263_15_gram107_run0 0 0 8 11 (-97309804089542) true = box12263_15_gram107_right := by decide +kernel

private def box12263_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram107_left.bind (run row12263Orientation.signs 32 0x321032b8219782b672b6b28682b5b28591a47183827381a2a1322130321032b8219772b6b286a28682b58273927121303210219772b6b28682b59174927121303210219772b697a6b28682b5a194213032102197a9b672b6b286928682b5b2a5b985917497a6a5869586b286826591a465b865a8b387a9b6a8b687b6b985))).map Grid.toRows)
private def box12263_15_gram108_run0 : Option (Grid 12) := box12263_15_gram108_run0Rows.map Grid.ofRows
private theorem box12263_15_gram108_run0_eq : (box12263_15_gram107_left.bind (run row12263Orientation.signs 32 0x321032b8219782b672b6b28682b5b28591a47183827381a2a1322130321032b8219772b6b286a28682b58273927121303210219772b6b28682b59174927121303210219772b697a6b28682b5a194213032102197a9b672b6b286928682b5b2a5b985917497a6a5869586b286826591a465b865a8b387a9b6a8b687b6b985)) = box12263_15_gram108_run0 := by decide +kernel

private def box12263_15_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram108_run0.bind (run row12263Orientation.signs 31 0x321032b8219782b672b6b28682b5b28591a47183827381a2a1322130321032b8219772b6b286a28682b58273927121303210219772b6b28682b591749271))).map Grid.toRows)
private def box12263_15_gram108_run32 : Option (Grid 12) := box12263_15_gram108_run32Rows.map Grid.ofRows
private theorem box12263_15_gram108_run32_eq : (box12263_15_gram108_run0.bind (run row12263Orientation.signs 31 0x321032b8219782b672b6b28682b5b28591a47183827381a2a1322130321032b8219772b6b286a28682b58273927121303210219772b6b28682b591749271)) = box12263_15_gram108_run32 := by decide +kernel

private theorem box12263_15_gram108_run : box12263_15_gram107_left.bind (run row12263Orientation.signs 63 0x321032b8219782b672b6b28682b5b28591a47183827381a2a1322130321032b8219772b6b286a28682b58273927121303210219772b6b28682b59174927121303210219772b697a6b28682b5a194213032102197a9b672b6b286928682b5b2a5b985917497a6a5869586b286826591a465b865a8b387a9b6a8b687b6b985) = box12263_15_gram108_run32 :=
  run_from_eq row12263Orientation.signs 32 31 0x321032b8219782b672b6b28682b5b28591a47183827381a2a1322130321032b8219772b6b286a28682b58273927121303210219772b6b28682b59174927121303210219772b697a6b28682b5a194213032102197a9b672b6b286928682b5b2a5b985917497a6a5869586b286826591a465b865a8b387a9b6a8b687b6b985 box12263_15_gram108_run0_eq (box12263_15_gram108_run32_eq)

def box12263_15_gram108 : Tree 12 := .close 63 0x321032b8219782b672b6b28682b5b28591a47183827381a2a1322130321032b8219772b6b286a28682b58273927121303210219772b6b28682b59174927121303210219772b697a6b28682b5a194213032102197a9b672b6b286928682b5b2a5b985917497a6a5869586b286826591a465b865a8b387a9b6a8b687b6b985
private theorem box12263_15_gram108_checked : box12263_15_gram108.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram107_left = true :=
  Tree.checkToFrom_close_eq box12263_15_gram108_run (by decide +kernel)

private def box12263_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram107_right.bind (run row12263Orientation.signs 12 0x917497a6a9b682b5b985b9a6958691a465b8a9b6a8b6b985))).map Grid.toRows)
private def box12263_15_gram109_run0 : Option (Grid 12) := box12263_15_gram109_run0Rows.map Grid.ofRows
private theorem box12263_15_gram109_run0_eq : (box12263_15_gram107_right.bind (run row12263Orientation.signs 12 0x917497a6a9b682b5b985b9a6958691a465b8a9b6a8b6b985)) = box12263_15_gram109_run0 := by decide +kernel

private theorem box12263_15_gram109_run : box12263_15_gram107_right.bind (run row12263Orientation.signs 12 0x917497a6a9b682b5b985b9a6958691a465b8a9b6a8b6b985) = box12263_15_gram109_run0 :=
  box12263_15_gram109_run0_eq

private def box12263_15_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram109_run0 0 0 6 8 (-41115277309592) false).map Grid.toRows)
private def box12263_15_gram109_left : Option (Grid 12) := box12263_15_gram109_leftRows.map Grid.ofRows
private theorem box12263_15_gram109_left_eq : splitChild? row12263Orientation.signs box12263_15_gram109_run0 0 0 6 8 (-41115277309592) false = box12263_15_gram109_left := by decide +kernel

private def box12263_15_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram109_run0 0 0 6 8 (-41115277309592) true).map Grid.toRows)
private def box12263_15_gram109_right : Option (Grid 12) := box12263_15_gram109_rightRows.map Grid.ofRows
private theorem box12263_15_gram109_right_eq : splitChild? row12263Orientation.signs box12263_15_gram109_run0 0 0 6 8 (-41115277309592) true = box12263_15_gram109_right := by decide +kernel

private def box12263_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram109_left.bind (run row12263Orientation.signs 32 0x7461612074ba64ba64b961b960b9b497b1972197b08797b687b672b687a6b896b296b986928682b5b2a5b985826570839031613065b893b863b865a8b387a8b687b687a6a896a5869586b086))).map Grid.toRows)
private def box12263_15_gram110_run0 : Option (Grid 12) := box12263_15_gram110_run0Rows.map Grid.ofRows
private theorem box12263_15_gram110_run0_eq : (box12263_15_gram109_left.bind (run row12263Orientation.signs 32 0x7461612074ba64ba64b961b960b9b497b1972197b08797b687b672b687a6b896b296b986928682b5b2a5b985826570839031613065b893b863b865a8b387a8b687b687a6a896a5869586b086)) = box12263_15_gram110_run0 := by decide +kernel

private def box12263_15_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram110_run0.bind (run row12263Orientation.signs 6 0x7461612074ba64ba64b961b9))).map Grid.toRows)
private def box12263_15_gram110_run32 : Option (Grid 12) := box12263_15_gram110_run32Rows.map Grid.ofRows
private theorem box12263_15_gram110_run32_eq : (box12263_15_gram110_run0.bind (run row12263Orientation.signs 6 0x7461612074ba64ba64b961b9)) = box12263_15_gram110_run32 := by decide +kernel

private theorem box12263_15_gram110_run : box12263_15_gram109_left.bind (run row12263Orientation.signs 38 0x7461612074ba64ba64b961b960b9b497b1972197b08797b687b672b687a6b896b296b986928682b5b2a5b985826570839031613065b893b863b865a8b387a8b687b687a6a896a5869586b086) = box12263_15_gram110_run32 :=
  run_from_eq row12263Orientation.signs 32 6 0x7461612074ba64ba64b961b960b9b497b1972197b08797b687b672b687a6b896b296b986928682b5b2a5b985826570839031613065b893b863b865a8b387a8b687b687a6a896a5869586b086 box12263_15_gram110_run0_eq (box12263_15_gram110_run32_eq)

def box12263_15_gram110 : Tree 12 := .close 38 0x7461612074ba64ba64b961b960b9b497b1972197b08797b687b672b687a6b896b296b986928682b5b2a5b985826570839031613065b893b863b865a8b387a8b687b687a6a896a5869586b086
private theorem box12263_15_gram110_checked : box12263_15_gram110.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram109_left = true :=
  Tree.checkToFrom_close_eq box12263_15_gram110_run (by decide +kernel)

private def box12263_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram109_right.bind (run row12263Orientation.signs 32 0x7094708374a280a29062a042427192314031432191302130321032b84297219782b672a6b286a286928682b5b285827343a290624271923190312130321060a842972197b2867286a08682b5b2a591742130321060a8a5b7219772b697a6b286a286928682b5b2a52130321075ba2197a9b6a5b672b6b286a286928682b5b2a5b9858265a08321303210a5b875b865b893b8a0b865a82197b387a8b687b672b64296a5869586b286a2869286b0868265))).map Grid.toRows)
private def box12263_15_gram111_run0 : Option (Grid 12) := box12263_15_gram111_run0Rows.map Grid.ofRows
private theorem box12263_15_gram111_run0_eq : (box12263_15_gram109_right.bind (run row12263Orientation.signs 32 0x7094708374a280a29062a042427192314031432191302130321032b84297219782b672a6b286a286928682b5b285827343a290624271923190312130321060a842972197b2867286a08682b5b2a591742130321060a8a5b7219772b697a6b286a286928682b5b2a52130321075ba2197a9b6a5b672b6b286a286928682b5b2a5b9858265a08321303210a5b875b865b893b8a0b865a82197b387a8b687b672b64296a5869586b286a2869286b0868265)) = box12263_15_gram111_run0 := by decide +kernel

private def box12263_15_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram111_run0.bind (run row12263Orientation.signs 32 0x7094708374a280a29062a042427192314031432191302130321032b84297219782b672a6b286a286928682b5b285827343a290624271923190312130321060a842972197b2867286a08682b5b2a591742130321060a8a5b7219772b697a6b286a286928682b5b2a52130321075ba2197))).map Grid.toRows)
private def box12263_15_gram111_run32 : Option (Grid 12) := box12263_15_gram111_run32Rows.map Grid.ofRows
private theorem box12263_15_gram111_run32_eq : (box12263_15_gram111_run0.bind (run row12263Orientation.signs 32 0x7094708374a280a29062a042427192314031432191302130321032b84297219782b672a6b286a286928682b5b285827343a290624271923190312130321060a842972197b2867286a08682b5b2a591742130321060a8a5b7219772b697a6b286a286928682b5b2a52130321075ba2197)) = box12263_15_gram111_run32 := by decide +kernel

private def box12263_15_gram111_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram111_run32.bind (run row12263Orientation.signs 24 0x7094708374a280a29062a042427192314031432191302130321032b84297219782b672a6b286a286928682b5b2858273))).map Grid.toRows)
private def box12263_15_gram111_run64 : Option (Grid 12) := box12263_15_gram111_run64Rows.map Grid.ofRows
private theorem box12263_15_gram111_run64_eq : (box12263_15_gram111_run32.bind (run row12263Orientation.signs 24 0x7094708374a280a29062a042427192314031432191302130321032b84297219782b672a6b286a286928682b5b2858273)) = box12263_15_gram111_run64 := by decide +kernel

private theorem box12263_15_gram111_run : box12263_15_gram109_right.bind (run row12263Orientation.signs 88 0x7094708374a280a29062a042427192314031432191302130321032b84297219782b672a6b286a286928682b5b285827343a290624271923190312130321060a842972197b2867286a08682b5b2a591742130321060a8a5b7219772b697a6b286a286928682b5b2a52130321075ba2197a9b6a5b672b6b286a286928682b5b2a5b9858265a08321303210a5b875b865b893b8a0b865a82197b387a8b687b672b64296a5869586b286a2869286b0868265) = box12263_15_gram111_run64 :=
  run_from_eq row12263Orientation.signs 32 56 0x7094708374a280a29062a042427192314031432191302130321032b84297219782b672a6b286a286928682b5b285827343a290624271923190312130321060a842972197b2867286a08682b5b2a591742130321060a8a5b7219772b697a6b286a286928682b5b2a52130321075ba2197a9b6a5b672b6b286a286928682b5b2a5b9858265a08321303210a5b875b865b893b8a0b865a82197b387a8b687b672b64296a5869586b286a2869286b0868265 box12263_15_gram111_run0_eq (run_from_eq row12263Orientation.signs 32 24 0x7094708374a280a29062a042427192314031432191302130321032b84297219782b672a6b286a286928682b5b285827343a290624271923190312130321060a842972197b2867286a08682b5b2a591742130321060a8a5b7219772b697a6b286a286928682b5b2a52130321075ba2197 box12263_15_gram111_run32_eq (box12263_15_gram111_run64_eq))

def box12263_15_gram111 : Tree 12 := .close 88 0x7094708374a280a29062a042427192314031432191302130321032b84297219782b672a6b286a286928682b5b285827343a290624271923190312130321060a842972197b2867286a08682b5b2a591742130321060a8a5b7219772b697a6b286a286928682b5b2a52130321075ba2197a9b6a5b672b6b286a286928682b5b2a5b9858265a08321303210a5b875b865b893b8a0b865a82197b387a8b687b672b64296a5869586b286a2869286b0868265
private theorem box12263_15_gram111_checked : box12263_15_gram111.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram109_right = true :=
  Tree.checkToFrom_close_eq box12263_15_gram111_run (by decide +kernel)

def box12263_15_gram109 : Tree 12 := .split 12 0x917497a6a9b682b5b985b9a6958691a465b8a9b6a8b6b985 6 8 (-41115277309592) box12263_15_gram110 box12263_15_gram111
private theorem box12263_15_gram109_checked : box12263_15_gram109.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram107_right = true :=
  Tree.checkToFrom_split_eq box12263_15_gram109_run box12263_15_gram109_left_eq box12263_15_gram109_right_eq box12263_15_gram110_checked box12263_15_gram111_checked

def box12263_15_gram107 : Tree 12 := .split 10 0xa986958682b5b2a5b18365a8b387a8b687b6a586 8 11 (-97309804089542) box12263_15_gram108 box12263_15_gram109
private theorem box12263_15_gram107_checked : box12263_15_gram107.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram103_right = true :=
  Tree.checkToFrom_split_eq box12263_15_gram107_run box12263_15_gram107_left_eq box12263_15_gram107_right_eq box12263_15_gram108_checked box12263_15_gram109_checked

def box12263_15_gram103 : Tree 12 := .split 0 0x0 6 8 (-52354182665582) box12263_15_gram104 box12263_15_gram107
private theorem box12263_15_gram103_checked : box12263_15_gram103.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram102_left = true :=
  Tree.checkToFrom_split_eq box12263_15_gram103_run box12263_15_gram103_left_eq box12263_15_gram103_right_eq box12263_15_gram104_checked box12263_15_gram107_checked

private def box12263_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram102_right.bind (run row12263Orientation.signs 1 0xa8b6))).map Grid.toRows)
private def box12263_15_gram112_run0 : Option (Grid 12) := box12263_15_gram112_run0Rows.map Grid.ofRows
private theorem box12263_15_gram112_run0_eq : (box12263_15_gram102_right.bind (run row12263Orientation.signs 1 0xa8b6)) = box12263_15_gram112_run0 := by decide +kernel

private theorem box12263_15_gram112_run : box12263_15_gram102_right.bind (run row12263Orientation.signs 1 0xa8b6) = box12263_15_gram112_run0 :=
  box12263_15_gram112_run0_eq

private def box12263_15_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram112_run0 0 0 6 8 (-52354182665582) false).map Grid.toRows)
private def box12263_15_gram112_left : Option (Grid 12) := box12263_15_gram112_leftRows.map Grid.ofRows
private theorem box12263_15_gram112_left_eq : splitChild? row12263Orientation.signs box12263_15_gram112_run0 0 0 6 8 (-52354182665582) false = box12263_15_gram112_left := by decide +kernel

private def box12263_15_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram112_run0 0 0 6 8 (-52354182665582) true).map Grid.toRows)
private def box12263_15_gram112_right : Option (Grid 12) := box12263_15_gram112_rightRows.map Grid.ofRows
private theorem box12263_15_gram112_right_eq : splitChild? row12263Orientation.signs box12263_15_gram112_run0 0 0 6 8 (-52354182665582) true = box12263_15_gram112_right := by decide +kernel

private def box12263_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram112_left.bind (run row12263Orientation.signs 4 0xb6a8b8a6a896a986))).map Grid.toRows)
private def box12263_15_gram113_run0 : Option (Grid 12) := box12263_15_gram113_run0Rows.map Grid.ofRows
private theorem box12263_15_gram113_run0_eq : (box12263_15_gram112_left.bind (run row12263Orientation.signs 4 0xb6a8b8a6a896a986)) = box12263_15_gram113_run0 := by decide +kernel

private theorem box12263_15_gram113_run : box12263_15_gram112_left.bind (run row12263Orientation.signs 4 0xb6a8b8a6a896a986) = box12263_15_gram113_run0 :=
  box12263_15_gram113_run0_eq

def box12263_15_gram113 : Tree 12 := .close 4 0xb6a8b8a6a896a986
private theorem box12263_15_gram113_checked : box12263_15_gram113.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram112_left = true :=
  Tree.checkToFrom_close_eq box12263_15_gram113_run (by decide +kernel)

private def box12263_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram112_right.bind (run row12263Orientation.signs 32 0x75baa5b765b775b675baa5b765b775baa5b775b6958675baa5b765b775baa5b775baa5b775baa5b775baa5b775baa5b775baa5b79174a0b275baa5b7b2a591a475ba75b865b8a8b687b6b9a6a986a586b086))).map Grid.toRows)
private def box12263_15_gram114_run0 : Option (Grid 12) := box12263_15_gram114_run0Rows.map Grid.ofRows
private theorem box12263_15_gram114_run0_eq : (box12263_15_gram112_right.bind (run row12263Orientation.signs 32 0x75baa5b765b775b675baa5b765b775baa5b775b6958675baa5b765b775baa5b775baa5b775baa5b775baa5b775baa5b775baa5b79174a0b275baa5b7b2a591a475ba75b865b8a8b687b6b9a6a986a586b086)) = box12263_15_gram114_run0 := by decide +kernel

private def box12263_15_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram114_run0.bind (run row12263Orientation.signs 9 0x75baa5b765b775b675baa5b765b775baa5b7))).map Grid.toRows)
private def box12263_15_gram114_run32 : Option (Grid 12) := box12263_15_gram114_run32Rows.map Grid.ofRows
private theorem box12263_15_gram114_run32_eq : (box12263_15_gram114_run0.bind (run row12263Orientation.signs 9 0x75baa5b765b775b675baa5b765b775baa5b7)) = box12263_15_gram114_run32 := by decide +kernel

private theorem box12263_15_gram114_run : box12263_15_gram112_right.bind (run row12263Orientation.signs 41 0x75baa5b765b775b675baa5b765b775baa5b775b6958675baa5b765b775baa5b775baa5b775baa5b775baa5b775baa5b775baa5b79174a0b275baa5b7b2a591a475ba75b865b8a8b687b6b9a6a986a586b086) = box12263_15_gram114_run32 :=
  run_from_eq row12263Orientation.signs 32 9 0x75baa5b765b775b675baa5b765b775baa5b775b6958675baa5b765b775baa5b775baa5b775baa5b775baa5b775baa5b775baa5b79174a0b275baa5b7b2a591a475ba75b865b8a8b687b6b9a6a986a586b086 box12263_15_gram114_run0_eq (box12263_15_gram114_run32_eq)

private def box12263_15_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram114_run32 0 0 8 11 (-52354182665582) false).map Grid.toRows)
private def box12263_15_gram114_left : Option (Grid 12) := box12263_15_gram114_leftRows.map Grid.ofRows
private theorem box12263_15_gram114_left_eq : splitChild? row12263Orientation.signs box12263_15_gram114_run32 0 0 8 11 (-52354182665582) false = box12263_15_gram114_left := by decide +kernel

private def box12263_15_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram114_run32 0 0 8 11 (-52354182665582) true).map Grid.toRows)
private def box12263_15_gram114_right : Option (Grid 12) := box12263_15_gram114_rightRows.map Grid.ofRows
private theorem box12263_15_gram114_right_eq : splitChild? row12263Orientation.signs box12263_15_gram114_run32 0 0 8 11 (-52354182665582) true = box12263_15_gram114_right := by decide +kernel

private def box12263_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram114_left.bind (run row12263Orientation.signs 32 0xa21021a7a2867286a8b587b582b5a0b5b2a572858265a194a984719384a250a2a04242714031913021304310321075ba75b893b8a8b7a5b765b7439742972197b38797a6a2867286a08687b582b5b2a582659174906290314031913021304210321075ba75b893b892b860b8a5b765b743972197b387b087a9b672b697a6b286a28687b582b5b2a5b9858265906243919031213075ba75b865b893b832b860b8a5b765b7b387b087a9b6a8b687b675b69586a286928687b582b5b2a5b9857083))).map Grid.toRows)
private def box12263_15_gram115_run0 : Option (Grid 12) := box12263_15_gram115_run0Rows.map Grid.ofRows
private theorem box12263_15_gram115_run0_eq : (box12263_15_gram114_left.bind (run row12263Orientation.signs 32 0xa21021a7a2867286a8b587b582b5a0b5b2a572858265a194a984719384a250a2a04242714031913021304310321075ba75b893b8a8b7a5b765b7439742972197b38797a6a2867286a08687b582b5b2a582659174906290314031913021304210321075ba75b893b892b860b8a5b765b743972197b387b087a9b672b697a6b286a28687b582b5b2a5b9858265906243919031213075ba75b865b893b832b860b8a5b765b7b387b087a9b6a8b687b675b69586a286928687b582b5b2a5b9857083)) = box12263_15_gram115_run0 := by decide +kernel

private def box12263_15_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram115_run0.bind (run row12263Orientation.signs 32 0xa21021a7a2867286a8b587b582b5a0b5b2a572858265a194a984719384a250a2a04242714031913021304310321075ba75b893b8a8b7a5b765b7439742972197b38797a6a2867286a08687b582b5b2a582659174906290314031913021304210321075ba75b893b892b860b8a5b765b743972197b387b087a9b672b697a6b286))).map Grid.toRows)
private def box12263_15_gram115_run32 : Option (Grid 12) := box12263_15_gram115_run32Rows.map Grid.ofRows
private theorem box12263_15_gram115_run32_eq : (box12263_15_gram115_run0.bind (run row12263Orientation.signs 32 0xa21021a7a2867286a8b587b582b5a0b5b2a572858265a194a984719384a250a2a04242714031913021304310321075ba75b893b8a8b7a5b765b7439742972197b38797a6a2867286a08687b582b5b2a582659174906290314031913021304210321075ba75b893b892b860b8a5b765b743972197b387b087a9b672b697a6b286)) = box12263_15_gram115_run32 := by decide +kernel

private def box12263_15_gram115_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram115_run32.bind (run row12263Orientation.signs 32 0xa21021a7a2867286a8b587b582b5a0b5b2a572858265a194a984719384a250a2a04242714031913021304310321075ba75b893b8a8b7a5b765b7439742972197))).map Grid.toRows)
private def box12263_15_gram115_run64 : Option (Grid 12) := box12263_15_gram115_run64Rows.map Grid.ofRows
private theorem box12263_15_gram115_run64_eq : (box12263_15_gram115_run32.bind (run row12263Orientation.signs 32 0xa21021a7a2867286a8b587b582b5a0b5b2a572858265a194a984719384a250a2a04242714031913021304310321075ba75b893b8a8b7a5b765b7439742972197)) = box12263_15_gram115_run64 := by decide +kernel

private theorem box12263_15_gram115_run : box12263_15_gram114_left.bind (run row12263Orientation.signs 96 0xa21021a7a2867286a8b587b582b5a0b5b2a572858265a194a984719384a250a2a04242714031913021304310321075ba75b893b8a8b7a5b765b7439742972197b38797a6a2867286a08687b582b5b2a582659174906290314031913021304210321075ba75b893b892b860b8a5b765b743972197b387b087a9b672b697a6b286a28687b582b5b2a5b9858265906243919031213075ba75b865b893b832b860b8a5b765b7b387b087a9b6a8b687b675b69586a286928687b582b5b2a5b9857083) = box12263_15_gram115_run64 :=
  run_from_eq row12263Orientation.signs 32 64 0xa21021a7a2867286a8b587b582b5a0b5b2a572858265a194a984719384a250a2a04242714031913021304310321075ba75b893b8a8b7a5b765b7439742972197b38797a6a2867286a08687b582b5b2a582659174906290314031913021304210321075ba75b893b892b860b8a5b765b743972197b387b087a9b672b697a6b286a28687b582b5b2a5b9858265906243919031213075ba75b865b893b832b860b8a5b765b7b387b087a9b6a8b687b675b69586a286928687b582b5b2a5b9857083 box12263_15_gram115_run0_eq (run_from_eq row12263Orientation.signs 32 32 0xa21021a7a2867286a8b587b582b5a0b5b2a572858265a194a984719384a250a2a04242714031913021304310321075ba75b893b8a8b7a5b765b7439742972197b38797a6a2867286a08687b582b5b2a582659174906290314031913021304210321075ba75b893b892b860b8a5b765b743972197b387b087a9b672b697a6b286 box12263_15_gram115_run32_eq (box12263_15_gram115_run64_eq))

def box12263_15_gram115 : Tree 12 := .close 96 0xa21021a7a2867286a8b587b582b5a0b5b2a572858265a194a984719384a250a2a04242714031913021304310321075ba75b893b8a8b7a5b765b7439742972197b38797a6a2867286a08687b582b5b2a582659174906290314031913021304210321075ba75b893b892b860b8a5b765b743972197b387b087a9b672b697a6b286a28687b582b5b2a5b9858265906243919031213075ba75b865b893b832b860b8a5b765b7b387b087a9b6a8b687b675b69586a286928687b582b5b2a5b9857083
private theorem box12263_15_gram115_checked : box12263_15_gram115.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram114_left = true :=
  Tree.checkToFrom_close_eq box12263_15_gram115_run (by decide +kernel)

private def box12263_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram114_right.bind (run row12263Orientation.signs 3 0xb586b87687b5))).map Grid.toRows)
private def box12263_15_gram116_run0 : Option (Grid 12) := box12263_15_gram116_run0Rows.map Grid.ofRows
private theorem box12263_15_gram116_run0_eq : (box12263_15_gram114_right.bind (run row12263Orientation.signs 3 0xb586b87687b5)) = box12263_15_gram116_run0 := by decide +kernel

private theorem box12263_15_gram116_run : box12263_15_gram114_right.bind (run row12263Orientation.signs 3 0xb586b87687b5) = box12263_15_gram116_run0 :=
  box12263_15_gram116_run0_eq

def box12263_15_gram116 : Tree 12 := .close 3 0xb586b87687b5
private theorem box12263_15_gram116_checked : box12263_15_gram116.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram114_right = true :=
  Tree.checkToFrom_close_eq box12263_15_gram116_run (by decide +kernel)

def box12263_15_gram114 : Tree 12 := .split 41 0x75baa5b765b775b675baa5b765b775baa5b775b6958675baa5b765b775baa5b775baa5b775baa5b775baa5b775baa5b775baa5b79174a0b275baa5b7b2a591a475ba75b865b8a8b687b6b9a6a986a586b086 8 11 (-52354182665582) box12263_15_gram115 box12263_15_gram116
private theorem box12263_15_gram114_checked : box12263_15_gram114.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram112_right = true :=
  Tree.checkToFrom_split_eq box12263_15_gram114_run box12263_15_gram114_left_eq box12263_15_gram114_right_eq box12263_15_gram115_checked box12263_15_gram116_checked

def box12263_15_gram112 : Tree 12 := .split 1 0xa8b6 6 8 (-52354182665582) box12263_15_gram113 box12263_15_gram114
private theorem box12263_15_gram112_checked : box12263_15_gram112.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram102_right = true :=
  Tree.checkToFrom_split_eq box12263_15_gram112_run box12263_15_gram112_left_eq box12263_15_gram112_right_eq box12263_15_gram113_checked box12263_15_gram114_checked

def box12263_15_gram102 : Tree 12 := .split 2 0xa8b787b6 8 11 (-74831993377562) box12263_15_gram103 box12263_15_gram112
private theorem box12263_15_gram102_checked : box12263_15_gram102.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram94_right = true :=
  Tree.checkToFrom_split_eq box12263_15_gram102_run box12263_15_gram102_left_eq box12263_15_gram102_right_eq box12263_15_gram103_checked box12263_15_gram112_checked

def box12263_15_gram94 : Tree 12 := .split 1 0xb085 6 8 (-74831993377562) box12263_15_gram95 box12263_15_gram102
theorem box12263_15_gram94_checked : box12263_15_gram94.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram22_right = true :=
  Tree.checkToFrom_split_eq box12263_15_gram94_run box12263_15_gram94_left_eq box12263_15_gram94_right_eq box12263_15_gram95_checked box12263_15_gram102_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
