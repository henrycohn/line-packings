module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box07.Bounds

/-! # Gram checks for row 30129 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_7_gram118_run : box30129_7_gram0_right.bind (run row30129Orientation.signs 0 0x0) = box30129_7_gram0_right :=
  run_from_zero row30129Orientation.signs 0 box30129_7_gram0_right

private def box30129_7_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram0_right 0 0 4 5 (116139792878994) false).map Grid.toRows)
private def box30129_7_gram118_left : Option (Grid 12) := box30129_7_gram118_leftRows.map Grid.ofRows
private theorem box30129_7_gram118_left_eq : splitChild? row30129Orientation.signs box30129_7_gram0_right 0 0 4 5 (116139792878994) false = box30129_7_gram118_left := by decide +kernel

private def box30129_7_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram0_right 0 0 4 5 (116139792878994) true).map Grid.toRows)
private def box30129_7_gram118_right : Option (Grid 12) := box30129_7_gram118_rightRows.map Grid.ofRows
private theorem box30129_7_gram118_right_eq : splitChild? row30129Orientation.signs box30129_7_gram0_right 0 0 4 5 (116139792878994) true = box30129_7_gram118_right := by decide +kernel

private def box30129_7_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram118_left.bind (run row30129Orientation.signs 3 0xb49542959154))).map Grid.toRows)
private def box30129_7_gram119_run0 : Option (Grid 12) := box30129_7_gram119_run0Rows.map Grid.ofRows
private theorem box30129_7_gram119_run0_eq : (box30129_7_gram118_left.bind (run row30129Orientation.signs 3 0xb49542959154)) = box30129_7_gram119_run0 := by decide +kernel

private theorem box30129_7_gram119_run : box30129_7_gram118_left.bind (run row30129Orientation.signs 3 0xb49542959154) = box30129_7_gram119_run0 :=
  box30129_7_gram119_run0_eq

private def box30129_7_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram119_run0 0 0 2 8 (14508053941137) false).map Grid.toRows)
private def box30129_7_gram119_left : Option (Grid 12) := box30129_7_gram119_leftRows.map Grid.ofRows
private theorem box30129_7_gram119_left_eq : splitChild? row30129Orientation.signs box30129_7_gram119_run0 0 0 2 8 (14508053941137) false = box30129_7_gram119_left := by decide +kernel

private def box30129_7_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram119_run0 0 0 2 8 (14508053941137) true).map Grid.toRows)
private def box30129_7_gram119_right : Option (Grid 12) := box30129_7_gram119_rightRows.map Grid.ofRows
private theorem box30129_7_gram119_right_eq : splitChild? row30129Orientation.signs box30129_7_gram119_run0 0 0 2 8 (14508053941137) true = box30129_7_gram119_right := by decide +kernel

private def box30129_7_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram119_left.bind (run row30129Orientation.signs 1 0x9852))).map Grid.toRows)
private def box30129_7_gram120_run0 : Option (Grid 12) := box30129_7_gram120_run0Rows.map Grid.ofRows
private theorem box30129_7_gram120_run0_eq : (box30129_7_gram119_left.bind (run row30129Orientation.signs 1 0x9852)) = box30129_7_gram120_run0 := by decide +kernel

private theorem box30129_7_gram120_run : box30129_7_gram119_left.bind (run row30129Orientation.signs 1 0x9852) = box30129_7_gram120_run0 :=
  box30129_7_gram120_run0_eq

private def box30129_7_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram120_run0 0 0 5 8 (-82930053760888) false).map Grid.toRows)
private def box30129_7_gram120_left : Option (Grid 12) := box30129_7_gram120_leftRows.map Grid.ofRows
private theorem box30129_7_gram120_left_eq : splitChild? row30129Orientation.signs box30129_7_gram120_run0 0 0 5 8 (-82930053760888) false = box30129_7_gram120_left := by decide +kernel

private def box30129_7_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram120_run0 0 0 5 8 (-82930053760888) true).map Grid.toRows)
private def box30129_7_gram120_right : Option (Grid 12) := box30129_7_gram120_rightRows.map Grid.ofRows
private theorem box30129_7_gram120_right_eq : splitChild? row30129Orientation.signs box30129_7_gram120_run0 0 0 5 8 (-82930053760888) true = box30129_7_gram120_right := by decide +kernel

private def box30129_7_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram120_left.bind (run row30129Orientation.signs 18 0x82b5b284425142b882b5b2845492425142b8b2852194549285ba42b8b498ba85b2859852))).map Grid.toRows)
private def box30129_7_gram121_run0 : Option (Grid 12) := box30129_7_gram121_run0Rows.map Grid.ofRows
private theorem box30129_7_gram121_run0_eq : (box30129_7_gram120_left.bind (run row30129Orientation.signs 18 0x82b5b284425142b882b5b2845492425142b8b2852194549285ba42b8b498ba85b2859852)) = box30129_7_gram121_run0 := by decide +kernel

private theorem box30129_7_gram121_run : box30129_7_gram120_left.bind (run row30129Orientation.signs 18 0x82b5b284425142b882b5b2845492425142b8b2852194549285ba42b8b498ba85b2859852) = box30129_7_gram121_run0 :=
  box30129_7_gram121_run0_eq

def box30129_7_gram121 : Tree 12 := .close 18 0x82b5b284425142b882b5b2845492425142b8b2852194549285ba42b8b498ba85b2859852
private theorem box30129_7_gram121_checked : box30129_7_gram121.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram120_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram121_run (by decide +kernel)

private def box30129_7_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram120_right.bind (run row30129Orientation.signs 4 0x219442b8ba85b285))).map Grid.toRows)
private def box30129_7_gram122_run0 : Option (Grid 12) := box30129_7_gram122_run0Rows.map Grid.ofRows
private theorem box30129_7_gram122_run0_eq : (box30129_7_gram120_right.bind (run row30129Orientation.signs 4 0x219442b8ba85b285)) = box30129_7_gram122_run0 := by decide +kernel

private theorem box30129_7_gram122_run : box30129_7_gram120_right.bind (run row30129Orientation.signs 4 0x219442b8ba85b285) = box30129_7_gram122_run0 :=
  box30129_7_gram122_run0_eq

private def box30129_7_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram122_run0 0 0 4 5 (70838004121503) false).map Grid.toRows)
private def box30129_7_gram122_left : Option (Grid 12) := box30129_7_gram122_leftRows.map Grid.ofRows
private theorem box30129_7_gram122_left_eq : splitChild? row30129Orientation.signs box30129_7_gram122_run0 0 0 4 5 (70838004121503) false = box30129_7_gram122_left := by decide +kernel

private def box30129_7_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram122_run0 0 0 4 5 (70838004121503) true).map Grid.toRows)
private def box30129_7_gram122_right : Option (Grid 12) := box30129_7_gram122_rightRows.map Grid.ofRows
private theorem box30129_7_gram122_right_eq : splitChild? row30129Orientation.signs box30129_7_gram122_run0 0 0 4 5 (70838004121503) true = box30129_7_gram122_right := by decide +kernel

private def box30129_7_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram122_left.bind (run row30129Orientation.signs 4 0xb98498424295b485))).map Grid.toRows)
private def box30129_7_gram123_run0 : Option (Grid 12) := box30129_7_gram123_run0Rows.map Grid.ofRows
private theorem box30129_7_gram123_run0_eq : (box30129_7_gram122_left.bind (run row30129Orientation.signs 4 0xb98498424295b485)) = box30129_7_gram123_run0 := by decide +kernel

private theorem box30129_7_gram123_run : box30129_7_gram122_left.bind (run row30129Orientation.signs 4 0xb98498424295b485) = box30129_7_gram123_run0 :=
  box30129_7_gram123_run0_eq

def box30129_7_gram123 : Tree 12 := .close 4 0xb98498424295b485
private theorem box30129_7_gram123_checked : box30129_7_gram123.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram122_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram123_run (by decide +kernel)

private def box30129_7_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram122_right.bind (run row30129Orientation.signs 16 0xb284b49898424251a4b8b49821949842425142b8b498219881a4915498424251))).map Grid.toRows)
private def box30129_7_gram124_run0 : Option (Grid 12) := box30129_7_gram124_run0Rows.map Grid.ofRows
private theorem box30129_7_gram124_run0_eq : (box30129_7_gram122_right.bind (run row30129Orientation.signs 16 0xb284b49898424251a4b8b49821949842425142b8b498219881a4915498424251)) = box30129_7_gram124_run0 := by decide +kernel

private theorem box30129_7_gram124_run : box30129_7_gram122_right.bind (run row30129Orientation.signs 16 0xb284b49898424251a4b8b49821949842425142b8b498219881a4915498424251) = box30129_7_gram124_run0 :=
  box30129_7_gram124_run0_eq

private def box30129_7_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram124_run0 0 0 2 8 (-22367183448049) false).map Grid.toRows)
private def box30129_7_gram124_left : Option (Grid 12) := box30129_7_gram124_leftRows.map Grid.ofRows
private theorem box30129_7_gram124_left_eq : splitChild? row30129Orientation.signs box30129_7_gram124_run0 0 0 2 8 (-22367183448049) false = box30129_7_gram124_left := by decide +kernel

private def box30129_7_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram124_run0 0 0 2 8 (-22367183448049) true).map Grid.toRows)
private def box30129_7_gram124_right : Option (Grid 12) := box30129_7_gram124_rightRows.map Grid.ofRows
private theorem box30129_7_gram124_right_eq : splitChild? row30129Orientation.signs box30129_7_gram124_run0 0 0 2 8 (-22367183448049) true = box30129_7_gram124_right := by decide +kernel

private def box30129_7_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram124_left.bind (run row30129Orientation.signs 3 0xb984984242b8))).map Grid.toRows)
private def box30129_7_gram125_run0 : Option (Grid 12) := box30129_7_gram125_run0Rows.map Grid.ofRows
private theorem box30129_7_gram125_run0_eq : (box30129_7_gram124_left.bind (run row30129Orientation.signs 3 0xb984984242b8)) = box30129_7_gram125_run0 := by decide +kernel

private theorem box30129_7_gram125_run : box30129_7_gram124_left.bind (run row30129Orientation.signs 3 0xb984984242b8) = box30129_7_gram125_run0 :=
  box30129_7_gram125_run0_eq

def box30129_7_gram125 : Tree 12 := .close 3 0xb984984242b8
private theorem box30129_7_gram125_checked : box30129_7_gram125.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram124_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram125_run (by decide +kernel)

private def box30129_7_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram124_right.bind (run row30129Orientation.signs 7 0x42a8429882b58594b28498b29842))).map Grid.toRows)
private def box30129_7_gram126_run0 : Option (Grid 12) := box30129_7_gram126_run0Rows.map Grid.ofRows
private theorem box30129_7_gram126_run0_eq : (box30129_7_gram124_right.bind (run row30129Orientation.signs 7 0x42a8429882b58594b28498b29842)) = box30129_7_gram126_run0 := by decide +kernel

private theorem box30129_7_gram126_run : box30129_7_gram124_right.bind (run row30129Orientation.signs 7 0x42a8429882b58594b28498b29842) = box30129_7_gram126_run0 :=
  box30129_7_gram126_run0_eq

def box30129_7_gram126 : Tree 12 := .close 7 0x42a8429882b58594b28498b29842
private theorem box30129_7_gram126_checked : box30129_7_gram126.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram124_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram126_run (by decide +kernel)

def box30129_7_gram124 : Tree 12 := .split 16 0xb284b49898424251a4b8b49821949842425142b8b498219881a4915498424251 2 8 (-22367183448049) box30129_7_gram125 box30129_7_gram126
private theorem box30129_7_gram124_checked : box30129_7_gram124.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram122_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram124_run box30129_7_gram124_left_eq box30129_7_gram124_right_eq box30129_7_gram125_checked box30129_7_gram126_checked

def box30129_7_gram122 : Tree 12 := .split 4 0x219442b8ba85b285 4 5 (70838004121503) box30129_7_gram123 box30129_7_gram124
private theorem box30129_7_gram122_checked : box30129_7_gram122.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram120_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram122_run box30129_7_gram122_left_eq box30129_7_gram122_right_eq box30129_7_gram123_checked box30129_7_gram124_checked

def box30129_7_gram120 : Tree 12 := .split 1 0x9852 5 8 (-82930053760888) box30129_7_gram121 box30129_7_gram122
private theorem box30129_7_gram120_checked : box30129_7_gram120.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram119_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram120_run box30129_7_gram120_left_eq box30129_7_gram120_right_eq box30129_7_gram121_checked box30129_7_gram122_checked

private def box30129_7_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram119_right.bind (run row30129Orientation.signs 32 0x5241542154b842b8b49882b521b54295b285b294b19485b29842b251542142b9b49821b5b285b19421948592b152984242b8b4982198b285819498b285929852))).map Grid.toRows)
private def box30129_7_gram127_run0 : Option (Grid 12) := box30129_7_gram127_run0Rows.map Grid.ofRows
private theorem box30129_7_gram127_run0_eq : (box30129_7_gram119_right.bind (run row30129Orientation.signs 32 0x5241542154b842b8b49882b521b54295b285b294b19485b29842b251542142b9b49821b5b285b19421948592b152984242b8b4982198b285819498b285929852)) = box30129_7_gram127_run0 := by decide +kernel

private theorem box30129_7_gram127_run : box30129_7_gram119_right.bind (run row30129Orientation.signs 32 0x5241542154b842b8b49882b521b54295b285b294b19485b29842b251542142b9b49821b5b285b19421948592b152984242b8b4982198b285819498b285929852) = box30129_7_gram127_run0 :=
  box30129_7_gram127_run0_eq

def box30129_7_gram127 : Tree 12 := .close 32 0x5241542154b842b8b49882b521b54295b285b294b19485b29842b251542142b9b49821b5b285b19421948592b152984242b8b4982198b285819498b285929852
private theorem box30129_7_gram127_checked : box30129_7_gram127.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram119_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram127_run (by decide +kernel)

def box30129_7_gram119 : Tree 12 := .split 3 0xb49542959154 2 8 (14508053941137) box30129_7_gram120 box30129_7_gram127
private theorem box30129_7_gram119_checked : box30129_7_gram119.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram118_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram119_run box30129_7_gram119_left_eq box30129_7_gram119_right_eq box30129_7_gram120_checked box30129_7_gram127_checked

private def box30129_7_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram118_right.bind (run row30129Orientation.signs 3 0xb48581a4a451))).map Grid.toRows)
private def box30129_7_gram128_run0 : Option (Grid 12) := box30129_7_gram128_run0Rows.map Grid.ofRows
private theorem box30129_7_gram128_run0_eq : (box30129_7_gram118_right.bind (run row30129Orientation.signs 3 0xb48581a4a451)) = box30129_7_gram128_run0 := by decide +kernel

private theorem box30129_7_gram128_run : box30129_7_gram118_right.bind (run row30129Orientation.signs 3 0xb48581a4a451) = box30129_7_gram128_run0 :=
  box30129_7_gram128_run0_eq

private def box30129_7_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram128_run0 0 0 2 8 (14508053941137) false).map Grid.toRows)
private def box30129_7_gram128_left : Option (Grid 12) := box30129_7_gram128_leftRows.map Grid.ofRows
private theorem box30129_7_gram128_left_eq : splitChild? row30129Orientation.signs box30129_7_gram128_run0 0 0 2 8 (14508053941137) false = box30129_7_gram128_left := by decide +kernel

private def box30129_7_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram128_run0 0 0 2 8 (14508053941137) true).map Grid.toRows)
private def box30129_7_gram128_right : Option (Grid 12) := box30129_7_gram128_rightRows.map Grid.ofRows
private theorem box30129_7_gram128_right_eq : splitChild? row30129Orientation.signs box30129_7_gram128_run0 0 0 2 8 (14508053941137) true = box30129_7_gram128_right := by decide +kernel

private theorem box30129_7_gram129_run : box30129_7_gram128_left.bind (run row30129Orientation.signs 0 0x0) = box30129_7_gram128_left :=
  run_from_zero row30129Orientation.signs 0 box30129_7_gram128_left

private def box30129_7_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram128_left 0 0 5 8 (-82930053760888) false).map Grid.toRows)
private def box30129_7_gram129_left : Option (Grid 12) := box30129_7_gram129_leftRows.map Grid.ofRows
private theorem box30129_7_gram129_left_eq : splitChild? row30129Orientation.signs box30129_7_gram128_left 0 0 5 8 (-82930053760888) false = box30129_7_gram129_left := by decide +kernel

private def box30129_7_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram128_left 0 0 5 8 (-82930053760888) true).map Grid.toRows)
private def box30129_7_gram129_right : Option (Grid 12) := box30129_7_gram129_rightRows.map Grid.ofRows
private theorem box30129_7_gram129_right_eq : splitChild? row30129Orientation.signs box30129_7_gram128_left 0 0 5 8 (-82930053760888) true = box30129_7_gram129_right := by decide +kernel

private def box30129_7_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram129_left.bind (run row30129Orientation.signs 16 0x542142b882b5b2852194b2848254915454828542425154b821a5b485a2854285))).map Grid.toRows)
private def box30129_7_gram130_run0 : Option (Grid 12) := box30129_7_gram130_run0Rows.map Grid.ofRows
private theorem box30129_7_gram130_run0_eq : (box30129_7_gram129_left.bind (run row30129Orientation.signs 16 0x542142b882b5b2852194b2848254915454828542425154b821a5b485a2854285)) = box30129_7_gram130_run0 := by decide +kernel

private theorem box30129_7_gram130_run : box30129_7_gram129_left.bind (run row30129Orientation.signs 16 0x542142b882b5b2852194b2848254915454828542425154b821a5b485a2854285) = box30129_7_gram130_run0 :=
  box30129_7_gram130_run0_eq

def box30129_7_gram130 : Tree 12 := .close 16 0x542142b882b5b2852194b2848254915454828542425154b821a5b485a2854285
private theorem box30129_7_gram130_checked : box30129_7_gram130.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram129_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram130_run (by decide +kernel)

private def box30129_7_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram129_right.bind (run row30129Orientation.signs 1 0xb285))).map Grid.toRows)
private def box30129_7_gram131_run0 : Option (Grid 12) := box30129_7_gram131_run0Rows.map Grid.ofRows
private theorem box30129_7_gram131_run0_eq : (box30129_7_gram129_right.bind (run row30129Orientation.signs 1 0xb285)) = box30129_7_gram131_run0 := by decide +kernel

private theorem box30129_7_gram131_run : box30129_7_gram129_right.bind (run row30129Orientation.signs 1 0xb285) = box30129_7_gram131_run0 :=
  box30129_7_gram131_run0_eq

private def box30129_7_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram131_run0 0 0 4 5 (161441581636485) false).map Grid.toRows)
private def box30129_7_gram131_left : Option (Grid 12) := box30129_7_gram131_leftRows.map Grid.ofRows
private theorem box30129_7_gram131_left_eq : splitChild? row30129Orientation.signs box30129_7_gram131_run0 0 0 4 5 (161441581636485) false = box30129_7_gram131_left := by decide +kernel

private def box30129_7_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram131_run0 0 0 4 5 (161441581636485) true).map Grid.toRows)
private def box30129_7_gram131_right : Option (Grid 12) := box30129_7_gram131_rightRows.map Grid.ofRows
private theorem box30129_7_gram131_right_eq : splitChild? row30129Orientation.signs box30129_7_gram131_run0 0 0 4 5 (161441581636485) true = box30129_7_gram131_right := by decide +kernel

private def box30129_7_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram131_left.bind (run row30129Orientation.signs 1 0x9154))).map Grid.toRows)
private def box30129_7_gram132_run0 : Option (Grid 12) := box30129_7_gram132_run0Rows.map Grid.ofRows
private theorem box30129_7_gram132_run0_eq : (box30129_7_gram131_left.bind (run row30129Orientation.signs 1 0x9154)) = box30129_7_gram132_run0 := by decide +kernel

private theorem box30129_7_gram132_run : box30129_7_gram131_left.bind (run row30129Orientation.signs 1 0x9154) = box30129_7_gram132_run0 :=
  box30129_7_gram132_run0_eq

private def box30129_7_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram132_run0 0 0 2 8 (-22367183448049) false).map Grid.toRows)
private def box30129_7_gram132_left : Option (Grid 12) := box30129_7_gram132_leftRows.map Grid.ofRows
private theorem box30129_7_gram132_left_eq : splitChild? row30129Orientation.signs box30129_7_gram132_run0 0 0 2 8 (-22367183448049) false = box30129_7_gram132_left := by decide +kernel

private def box30129_7_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram132_run0 0 0 2 8 (-22367183448049) true).map Grid.toRows)
private def box30129_7_gram132_right : Option (Grid 12) := box30129_7_gram132_rightRows.map Grid.ofRows
private theorem box30129_7_gram132_right_eq : splitChild? row30129Orientation.signs box30129_7_gram132_run0 0 0 2 8 (-22367183448049) true = box30129_7_gram132_right := by decide +kernel

private def box30129_7_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram132_left.bind (run row30129Orientation.signs 12 0xb98498424251b4982198984242512194425142b821989852))).map Grid.toRows)
private def box30129_7_gram133_run0 : Option (Grid 12) := box30129_7_gram133_run0Rows.map Grid.ofRows
private theorem box30129_7_gram133_run0_eq : (box30129_7_gram132_left.bind (run row30129Orientation.signs 12 0xb98498424251b4982198984242512194425142b821989852)) = box30129_7_gram133_run0 := by decide +kernel

private theorem box30129_7_gram133_run : box30129_7_gram132_left.bind (run row30129Orientation.signs 12 0xb98498424251b4982198984242512194425142b821989852) = box30129_7_gram133_run0 :=
  box30129_7_gram133_run0_eq

def box30129_7_gram133 : Tree 12 := .close 12 0xb98498424251b4982198984242512194425142b821989852
private theorem box30129_7_gram133_checked : box30129_7_gram133.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram132_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram133_run (by decide +kernel)

private def box30129_7_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram132_right.bind (run row30129Orientation.signs 6 0xb9849842425142b821989852))).map Grid.toRows)
private def box30129_7_gram134_run0 : Option (Grid 12) := box30129_7_gram134_run0Rows.map Grid.ofRows
private theorem box30129_7_gram134_run0_eq : (box30129_7_gram132_right.bind (run row30129Orientation.signs 6 0xb9849842425142b821989852)) = box30129_7_gram134_run0 := by decide +kernel

private theorem box30129_7_gram134_run : box30129_7_gram132_right.bind (run row30129Orientation.signs 6 0xb9849842425142b821989852) = box30129_7_gram134_run0 :=
  box30129_7_gram134_run0_eq

def box30129_7_gram134 : Tree 12 := .close 6 0xb9849842425142b821989852
private theorem box30129_7_gram134_checked : box30129_7_gram134.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram132_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram134_run (by decide +kernel)

def box30129_7_gram132 : Tree 12 := .split 1 0x9154 2 8 (-22367183448049) box30129_7_gram133 box30129_7_gram134
private theorem box30129_7_gram132_checked : box30129_7_gram132.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram131_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram132_run box30129_7_gram132_left_eq box30129_7_gram132_right_eq box30129_7_gram133_checked box30129_7_gram134_checked

private def box30129_7_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram131_right.bind (run row30129Orientation.signs 5 0x21505041915440515041))).map Grid.toRows)
private def box30129_7_gram135_run0 : Option (Grid 12) := box30129_7_gram135_run0Rows.map Grid.ofRows
private theorem box30129_7_gram135_run0_eq : (box30129_7_gram131_right.bind (run row30129Orientation.signs 5 0x21505041915440515041)) = box30129_7_gram135_run0 := by decide +kernel

private theorem box30129_7_gram135_run : box30129_7_gram131_right.bind (run row30129Orientation.signs 5 0x21505041915440515041) = box30129_7_gram135_run0 :=
  box30129_7_gram135_run0_eq

private def box30129_7_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram135_run0 0 0 2 8 (-22367183448049) false).map Grid.toRows)
private def box30129_7_gram135_left : Option (Grid 12) := box30129_7_gram135_leftRows.map Grid.ofRows
private theorem box30129_7_gram135_left_eq : splitChild? row30129Orientation.signs box30129_7_gram135_run0 0 0 2 8 (-22367183448049) false = box30129_7_gram135_left := by decide +kernel

private def box30129_7_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram135_run0 0 0 2 8 (-22367183448049) true).map Grid.toRows)
private def box30129_7_gram135_right : Option (Grid 12) := box30129_7_gram135_rightRows.map Grid.ofRows
private theorem box30129_7_gram135_right_eq : splitChild? row30129Orientation.signs box30129_7_gram135_run0 0 0 2 8 (-22367183448049) true = box30129_7_gram135_right := by decide +kernel

private theorem box30129_7_gram136_run : box30129_7_gram135_left.bind (run row30129Orientation.signs 0 0x0) = box30129_7_gram135_left :=
  run_from_zero row30129Orientation.signs 0 box30129_7_gram135_left

private def box30129_7_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram135_left 0 0 5 8 (-52038327616834) false).map Grid.toRows)
private def box30129_7_gram136_left : Option (Grid 12) := box30129_7_gram136_leftRows.map Grid.ofRows
private theorem box30129_7_gram136_left_eq : splitChild? row30129Orientation.signs box30129_7_gram135_left 0 0 5 8 (-52038327616834) false = box30129_7_gram136_left := by decide +kernel

private def box30129_7_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram135_left 0 0 5 8 (-52038327616834) true).map Grid.toRows)
private def box30129_7_gram136_right : Option (Grid 12) := box30129_7_gram136_rightRows.map Grid.ofRows
private theorem box30129_7_gram136_right_eq : splitChild? row30129Orientation.signs box30129_7_gram135_left 0 0 5 8 (-52038327616834) true = box30129_7_gram136_right := by decide +kernel

private def box30129_7_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram136_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_7_gram137_run0 : Option (Grid 12) := box30129_7_gram137_run0Rows.map Grid.ofRows
private theorem box30129_7_gram137_run0_eq : (box30129_7_gram136_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_7_gram137_run0 := by decide +kernel

private theorem box30129_7_gram137_run : box30129_7_gram136_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_7_gram137_run0 :=
  box30129_7_gram137_run0_eq

def box30129_7_gram137 : Tree 12 := .close 1 0x8054
private theorem box30129_7_gram137_checked : box30129_7_gram137.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram136_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram137_run (by decide +kernel)

private def box30129_7_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram136_right.bind (run row30129Orientation.signs 1 0x4285))).map Grid.toRows)
private def box30129_7_gram138_run0 : Option (Grid 12) := box30129_7_gram138_run0Rows.map Grid.ofRows
private theorem box30129_7_gram138_run0_eq : (box30129_7_gram136_right.bind (run row30129Orientation.signs 1 0x4285)) = box30129_7_gram138_run0 := by decide +kernel

private theorem box30129_7_gram138_run : box30129_7_gram136_right.bind (run row30129Orientation.signs 1 0x4285) = box30129_7_gram138_run0 :=
  box30129_7_gram138_run0_eq

private def box30129_7_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram138_run0 0 0 4 5 (184092476015230) false).map Grid.toRows)
private def box30129_7_gram138_left : Option (Grid 12) := box30129_7_gram138_leftRows.map Grid.ofRows
private theorem box30129_7_gram138_left_eq : splitChild? row30129Orientation.signs box30129_7_gram138_run0 0 0 4 5 (184092476015230) false = box30129_7_gram138_left := by decide +kernel

private def box30129_7_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram138_run0 0 0 4 5 (184092476015230) true).map Grid.toRows)
private def box30129_7_gram138_right : Option (Grid 12) := box30129_7_gram138_rightRows.map Grid.ofRows
private theorem box30129_7_gram138_right_eq : splitChild? row30129Orientation.signs box30129_7_gram138_run0 0 0 4 5 (184092476015230) true = box30129_7_gram138_right := by decide +kernel

private def box30129_7_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram138_left.bind (run row30129Orientation.signs 11 0xb98498424251b4982185215498424251219491544251))).map Grid.toRows)
private def box30129_7_gram139_run0 : Option (Grid 12) := box30129_7_gram139_run0Rows.map Grid.ofRows
private theorem box30129_7_gram139_run0_eq : (box30129_7_gram138_left.bind (run row30129Orientation.signs 11 0xb98498424251b4982185215498424251219491544251)) = box30129_7_gram139_run0 := by decide +kernel

private theorem box30129_7_gram139_run : box30129_7_gram138_left.bind (run row30129Orientation.signs 11 0xb98498424251b4982185215498424251219491544251) = box30129_7_gram139_run0 :=
  box30129_7_gram139_run0_eq

def box30129_7_gram139 : Tree 12 := .close 11 0xb98498424251b4982185215498424251219491544251
private theorem box30129_7_gram139_checked : box30129_7_gram139.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram138_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram139_run (by decide +kernel)

private def box30129_7_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram138_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_7_gram140_run0 : Option (Grid 12) := box30129_7_gram140_run0Rows.map Grid.ofRows
private theorem box30129_7_gram140_run0_eq : (box30129_7_gram138_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_7_gram140_run0 := by decide +kernel

private theorem box30129_7_gram140_run : box30129_7_gram138_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_7_gram140_run0 :=
  box30129_7_gram140_run0_eq

def box30129_7_gram140 : Tree 12 := .close 1 0x8054
private theorem box30129_7_gram140_checked : box30129_7_gram140.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram138_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram140_run (by decide +kernel)

def box30129_7_gram138 : Tree 12 := .split 1 0x4285 4 5 (184092476015230) box30129_7_gram139 box30129_7_gram140
private theorem box30129_7_gram138_checked : box30129_7_gram138.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram136_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram138_run box30129_7_gram138_left_eq box30129_7_gram138_right_eq box30129_7_gram139_checked box30129_7_gram140_checked

def box30129_7_gram136 : Tree 12 := .split 0 0x0 5 8 (-52038327616834) box30129_7_gram137 box30129_7_gram138
private theorem box30129_7_gram136_checked : box30129_7_gram136.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram135_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram136_run box30129_7_gram136_left_eq box30129_7_gram136_right_eq box30129_7_gram137_checked box30129_7_gram138_checked

private def box30129_7_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram135_right.bind (run row30129Orientation.signs 9 0x519454829182984242512198428581929852))).map Grid.toRows)
private def box30129_7_gram141_run0 : Option (Grid 12) := box30129_7_gram141_run0Rows.map Grid.ofRows
private theorem box30129_7_gram141_run0_eq : (box30129_7_gram135_right.bind (run row30129Orientation.signs 9 0x519454829182984242512198428581929852)) = box30129_7_gram141_run0 := by decide +kernel

private theorem box30129_7_gram141_run : box30129_7_gram135_right.bind (run row30129Orientation.signs 9 0x519454829182984242512198428581929852) = box30129_7_gram141_run0 :=
  box30129_7_gram141_run0_eq

def box30129_7_gram141 : Tree 12 := .close 9 0x519454829182984242512198428581929852
private theorem box30129_7_gram141_checked : box30129_7_gram141.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram135_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram141_run (by decide +kernel)

def box30129_7_gram135 : Tree 12 := .split 5 0x21505041915440515041 2 8 (-22367183448049) box30129_7_gram136 box30129_7_gram141
private theorem box30129_7_gram135_checked : box30129_7_gram135.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram131_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram135_run box30129_7_gram135_left_eq box30129_7_gram135_right_eq box30129_7_gram136_checked box30129_7_gram141_checked

def box30129_7_gram131 : Tree 12 := .split 1 0xb285 4 5 (161441581636485) box30129_7_gram132 box30129_7_gram135
private theorem box30129_7_gram131_checked : box30129_7_gram131.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram129_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram131_run box30129_7_gram131_left_eq box30129_7_gram131_right_eq box30129_7_gram132_checked box30129_7_gram135_checked

def box30129_7_gram129 : Tree 12 := .split 0 0x0 5 8 (-82930053760888) box30129_7_gram130 box30129_7_gram131
private theorem box30129_7_gram129_checked : box30129_7_gram129.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram128_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram129_run box30129_7_gram129_left_eq box30129_7_gram129_right_eq box30129_7_gram130_checked box30129_7_gram131_checked

private def box30129_7_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram128_right.bind (run row30129Orientation.signs 22 0x42b8b29882b5b2949842425142b9b49821b5b19421949182b1529842425142a8b4982198b285859291829852))).map Grid.toRows)
private def box30129_7_gram142_run0 : Option (Grid 12) := box30129_7_gram142_run0Rows.map Grid.ofRows
private theorem box30129_7_gram142_run0_eq : (box30129_7_gram128_right.bind (run row30129Orientation.signs 22 0x42b8b29882b5b2949842425142b9b49821b5b19421949182b1529842425142a8b4982198b285859291829852)) = box30129_7_gram142_run0 := by decide +kernel

private theorem box30129_7_gram142_run : box30129_7_gram128_right.bind (run row30129Orientation.signs 22 0x42b8b29882b5b2949842425142b9b49821b5b19421949182b1529842425142a8b4982198b285859291829852) = box30129_7_gram142_run0 :=
  box30129_7_gram142_run0_eq

def box30129_7_gram142 : Tree 12 := .close 22 0x42b8b29882b5b2949842425142b9b49821b5b19421949182b1529842425142a8b4982198b285859291829852
private theorem box30129_7_gram142_checked : box30129_7_gram142.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram128_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram142_run (by decide +kernel)

def box30129_7_gram128 : Tree 12 := .split 3 0xb48581a4a451 2 8 (14508053941137) box30129_7_gram129 box30129_7_gram142
private theorem box30129_7_gram128_checked : box30129_7_gram128.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram118_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram128_run box30129_7_gram128_left_eq box30129_7_gram128_right_eq box30129_7_gram129_checked box30129_7_gram142_checked

def box30129_7_gram118 : Tree 12 := .split 0 0x0 4 5 (116139792878994) box30129_7_gram119 box30129_7_gram128
theorem box30129_7_gram118_checked : box30129_7_gram118.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram118_run box30129_7_gram118_left_eq box30129_7_gram118_right_eq box30129_7_gram119_checked box30129_7_gram128_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
