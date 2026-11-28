module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box06.Bounds

/-! # Gram checks for row 30129 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_6_gram122_run : box30129_6_gram0_right.bind (run row30129Orientation.signs 0 0x0) = box30129_6_gram0_right :=
  run_from_zero row30129Orientation.signs 0 box30129_6_gram0_right

private def box30129_6_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram0_right 0 0 4 5 (115447380884958) false).map Grid.toRows)
private def box30129_6_gram122_left : Option (Grid 12) := box30129_6_gram122_leftRows.map Grid.ofRows
private theorem box30129_6_gram122_left_eq : splitChild? row30129Orientation.signs box30129_6_gram0_right 0 0 4 5 (115447380884958) false = box30129_6_gram122_left := by decide +kernel

private def box30129_6_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram0_right 0 0 4 5 (115447380884958) true).map Grid.toRows)
private def box30129_6_gram122_right : Option (Grid 12) := box30129_6_gram122_rightRows.map Grid.ofRows
private theorem box30129_6_gram122_right_eq : splitChild? row30129Orientation.signs box30129_6_gram0_right 0 0 4 5 (115447380884958) true = box30129_6_gram122_right := by decide +kernel

private def box30129_6_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram122_left.bind (run row30129Orientation.signs 3 0xb49542959154))).map Grid.toRows)
private def box30129_6_gram123_run0 : Option (Grid 12) := box30129_6_gram123_run0Rows.map Grid.ofRows
private theorem box30129_6_gram123_run0_eq : (box30129_6_gram122_left.bind (run row30129Orientation.signs 3 0xb49542959154)) = box30129_6_gram123_run0 := by decide +kernel

private theorem box30129_6_gram123_run : box30129_6_gram122_left.bind (run row30129Orientation.signs 3 0xb49542959154) = box30129_6_gram123_run0 :=
  box30129_6_gram123_run0_eq

private def box30129_6_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram123_run0 0 0 2 8 (17117248258378) false).map Grid.toRows)
private def box30129_6_gram123_left : Option (Grid 12) := box30129_6_gram123_leftRows.map Grid.ofRows
private theorem box30129_6_gram123_left_eq : splitChild? row30129Orientation.signs box30129_6_gram123_run0 0 0 2 8 (17117248258378) false = box30129_6_gram123_left := by decide +kernel

private def box30129_6_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram123_run0 0 0 2 8 (17117248258378) true).map Grid.toRows)
private def box30129_6_gram123_right : Option (Grid 12) := box30129_6_gram123_rightRows.map Grid.ofRows
private theorem box30129_6_gram123_right_eq : splitChild? row30129Orientation.signs box30129_6_gram123_run0 0 0 2 8 (17117248258378) true = box30129_6_gram123_right := by decide +kernel

private def box30129_6_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram123_left.bind (run row30129Orientation.signs 1 0x9852))).map Grid.toRows)
private def box30129_6_gram124_run0 : Option (Grid 12) := box30129_6_gram124_run0Rows.map Grid.ofRows
private theorem box30129_6_gram124_run0_eq : (box30129_6_gram123_left.bind (run row30129Orientation.signs 1 0x9852)) = box30129_6_gram124_run0 := by decide +kernel

private theorem box30129_6_gram124_run : box30129_6_gram123_left.bind (run row30129Orientation.signs 1 0x9852) = box30129_6_gram124_run0 :=
  box30129_6_gram124_run0_eq

private def box30129_6_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram124_run0 0 0 5 8 (-82294194938272) false).map Grid.toRows)
private def box30129_6_gram124_left : Option (Grid 12) := box30129_6_gram124_leftRows.map Grid.ofRows
private theorem box30129_6_gram124_left_eq : splitChild? row30129Orientation.signs box30129_6_gram124_run0 0 0 5 8 (-82294194938272) false = box30129_6_gram124_left := by decide +kernel

private def box30129_6_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram124_run0 0 0 5 8 (-82294194938272) true).map Grid.toRows)
private def box30129_6_gram124_right : Option (Grid 12) := box30129_6_gram124_rightRows.map Grid.ofRows
private theorem box30129_6_gram124_right_eq : splitChild? row30129Orientation.signs box30129_6_gram124_run0 0 0 5 8 (-82294194938272) true = box30129_6_gram124_right := by decide +kernel

private def box30129_6_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram124_left.bind (run row30129Orientation.signs 20 0x82b5b2844251542142b882b52194b2845492425142b8b2852194549285ba42b8b498ba85b2859852))).map Grid.toRows)
private def box30129_6_gram125_run0 : Option (Grid 12) := box30129_6_gram125_run0Rows.map Grid.ofRows
private theorem box30129_6_gram125_run0_eq : (box30129_6_gram124_left.bind (run row30129Orientation.signs 20 0x82b5b2844251542142b882b52194b2845492425142b8b2852194549285ba42b8b498ba85b2859852)) = box30129_6_gram125_run0 := by decide +kernel

private theorem box30129_6_gram125_run : box30129_6_gram124_left.bind (run row30129Orientation.signs 20 0x82b5b2844251542142b882b52194b2845492425142b8b2852194549285ba42b8b498ba85b2859852) = box30129_6_gram125_run0 :=
  box30129_6_gram125_run0_eq

def box30129_6_gram125 : Tree 12 := .close 20 0x82b5b2844251542142b882b52194b2845492425142b8b2852194549285ba42b8b498ba85b2859852
private theorem box30129_6_gram125_checked : box30129_6_gram125.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram124_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram125_run (by decide +kernel)

private def box30129_6_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram124_right.bind (run row30129Orientation.signs 4 0x219442b8ba85b285))).map Grid.toRows)
private def box30129_6_gram126_run0 : Option (Grid 12) := box30129_6_gram126_run0Rows.map Grid.ofRows
private theorem box30129_6_gram126_run0_eq : (box30129_6_gram124_right.bind (run row30129Orientation.signs 4 0x219442b8ba85b285)) = box30129_6_gram126_run0 := by decide +kernel

private theorem box30129_6_gram126_run : box30129_6_gram124_right.bind (run row30129Orientation.signs 4 0x219442b8ba85b285) = box30129_6_gram126_run0 :=
  box30129_6_gram126_run0_eq

private def box30129_6_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram126_run0 0 0 4 5 (69984104083915) false).map Grid.toRows)
private def box30129_6_gram126_left : Option (Grid 12) := box30129_6_gram126_leftRows.map Grid.ofRows
private theorem box30129_6_gram126_left_eq : splitChild? row30129Orientation.signs box30129_6_gram126_run0 0 0 4 5 (69984104083915) false = box30129_6_gram126_left := by decide +kernel

private def box30129_6_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram126_run0 0 0 4 5 (69984104083915) true).map Grid.toRows)
private def box30129_6_gram126_right : Option (Grid 12) := box30129_6_gram126_rightRows.map Grid.ofRows
private theorem box30129_6_gram126_right_eq : splitChild? row30129Orientation.signs box30129_6_gram126_run0 0 0 4 5 (69984104083915) true = box30129_6_gram126_right := by decide +kernel

private def box30129_6_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram126_left.bind (run row30129Orientation.signs 4 0xb98498424295b485))).map Grid.toRows)
private def box30129_6_gram127_run0 : Option (Grid 12) := box30129_6_gram127_run0Rows.map Grid.ofRows
private theorem box30129_6_gram127_run0_eq : (box30129_6_gram126_left.bind (run row30129Orientation.signs 4 0xb98498424295b485)) = box30129_6_gram127_run0 := by decide +kernel

private theorem box30129_6_gram127_run : box30129_6_gram126_left.bind (run row30129Orientation.signs 4 0xb98498424295b485) = box30129_6_gram127_run0 :=
  box30129_6_gram127_run0_eq

def box30129_6_gram127 : Tree 12 := .close 4 0xb98498424295b485
private theorem box30129_6_gram127_checked : box30129_6_gram127.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram126_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram127_run (by decide +kernel)

private def box30129_6_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram126_right.bind (run row30129Orientation.signs 27 0xb284b49898424251219898b4b4989842425142a82198a2b581a4b28498424251a4b8b49821949842425142b8b4982194915498424251))).map Grid.toRows)
private def box30129_6_gram128_run0 : Option (Grid 12) := box30129_6_gram128_run0Rows.map Grid.ofRows
private theorem box30129_6_gram128_run0_eq : (box30129_6_gram126_right.bind (run row30129Orientation.signs 27 0xb284b49898424251219898b4b4989842425142a82198a2b581a4b28498424251a4b8b49821949842425142b8b4982194915498424251)) = box30129_6_gram128_run0 := by decide +kernel

private theorem box30129_6_gram128_run : box30129_6_gram126_right.bind (run row30129Orientation.signs 27 0xb284b49898424251219898b4b4989842425142a82198a2b581a4b28498424251a4b8b49821949842425142b8b4982194915498424251) = box30129_6_gram128_run0 :=
  box30129_6_gram128_run0_eq

private def box30129_6_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram128_run0 0 0 2 8 (-20131282199192) false).map Grid.toRows)
private def box30129_6_gram128_left : Option (Grid 12) := box30129_6_gram128_leftRows.map Grid.ofRows
private theorem box30129_6_gram128_left_eq : splitChild? row30129Orientation.signs box30129_6_gram128_run0 0 0 2 8 (-20131282199192) false = box30129_6_gram128_left := by decide +kernel

private def box30129_6_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram128_run0 0 0 2 8 (-20131282199192) true).map Grid.toRows)
private def box30129_6_gram128_right : Option (Grid 12) := box30129_6_gram128_rightRows.map Grid.ofRows
private theorem box30129_6_gram128_right_eq : splitChild? row30129Orientation.signs box30129_6_gram128_run0 0 0 2 8 (-20131282199192) true = box30129_6_gram128_right := by decide +kernel

private def box30129_6_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram128_left.bind (run row30129Orientation.signs 3 0xb984984242b8))).map Grid.toRows)
private def box30129_6_gram129_run0 : Option (Grid 12) := box30129_6_gram129_run0Rows.map Grid.ofRows
private theorem box30129_6_gram129_run0_eq : (box30129_6_gram128_left.bind (run row30129Orientation.signs 3 0xb984984242b8)) = box30129_6_gram129_run0 := by decide +kernel

private theorem box30129_6_gram129_run : box30129_6_gram128_left.bind (run row30129Orientation.signs 3 0xb984984242b8) = box30129_6_gram129_run0 :=
  box30129_6_gram129_run0_eq

def box30129_6_gram129 : Tree 12 := .close 3 0xb984984242b8
private theorem box30129_6_gram129_checked : box30129_6_gram129.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram128_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram129_run (by decide +kernel)

private def box30129_6_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram128_right.bind (run row30129Orientation.signs 6 0xb2858594b28498b285b29842))).map Grid.toRows)
private def box30129_6_gram130_run0 : Option (Grid 12) := box30129_6_gram130_run0Rows.map Grid.ofRows
private theorem box30129_6_gram130_run0_eq : (box30129_6_gram128_right.bind (run row30129Orientation.signs 6 0xb2858594b28498b285b29842)) = box30129_6_gram130_run0 := by decide +kernel

private theorem box30129_6_gram130_run : box30129_6_gram128_right.bind (run row30129Orientation.signs 6 0xb2858594b28498b285b29842) = box30129_6_gram130_run0 :=
  box30129_6_gram130_run0_eq

def box30129_6_gram130 : Tree 12 := .close 6 0xb2858594b28498b285b29842
private theorem box30129_6_gram130_checked : box30129_6_gram130.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram128_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram130_run (by decide +kernel)

def box30129_6_gram128 : Tree 12 := .split 27 0xb284b49898424251219898b4b4989842425142a82198a2b581a4b28498424251a4b8b49821949842425142b8b4982194915498424251 2 8 (-20131282199192) box30129_6_gram129 box30129_6_gram130
private theorem box30129_6_gram128_checked : box30129_6_gram128.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram126_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram128_run box30129_6_gram128_left_eq box30129_6_gram128_right_eq box30129_6_gram129_checked box30129_6_gram130_checked

def box30129_6_gram126 : Tree 12 := .split 4 0x219442b8ba85b285 4 5 (69984104083915) box30129_6_gram127 box30129_6_gram128
private theorem box30129_6_gram126_checked : box30129_6_gram126.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram124_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram126_run box30129_6_gram126_left_eq box30129_6_gram126_right_eq box30129_6_gram127_checked box30129_6_gram128_checked

def box30129_6_gram124 : Tree 12 := .split 1 0x9852 5 8 (-82294194938272) box30129_6_gram125 box30129_6_gram126
private theorem box30129_6_gram124_checked : box30129_6_gram124.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram123_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram124_run box30129_6_gram124_left_eq box30129_6_gram124_right_eq box30129_6_gram125_checked box30129_6_gram126_checked

private def box30129_6_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram123_right.bind (run row30129Orientation.signs 30 0x42b882b54295b2858594b29498b285b2b49254929842b251542142b9b49821b5b285b19421948592b152984242b8b49821a5b285a28598b285929852))).map Grid.toRows)
private def box30129_6_gram131_run0 : Option (Grid 12) := box30129_6_gram131_run0Rows.map Grid.ofRows
private theorem box30129_6_gram131_run0_eq : (box30129_6_gram123_right.bind (run row30129Orientation.signs 30 0x42b882b54295b2858594b29498b285b2b49254929842b251542142b9b49821b5b285b19421948592b152984242b8b49821a5b285a28598b285929852)) = box30129_6_gram131_run0 := by decide +kernel

private theorem box30129_6_gram131_run : box30129_6_gram123_right.bind (run row30129Orientation.signs 30 0x42b882b54295b2858594b29498b285b2b49254929842b251542142b9b49821b5b285b19421948592b152984242b8b49821a5b285a28598b285929852) = box30129_6_gram131_run0 :=
  box30129_6_gram131_run0_eq

def box30129_6_gram131 : Tree 12 := .close 30 0x42b882b54295b2858594b29498b285b2b49254929842b251542142b9b49821b5b285b19421948592b152984242b8b49821a5b285a28598b285929852
private theorem box30129_6_gram131_checked : box30129_6_gram131.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram123_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram131_run (by decide +kernel)

def box30129_6_gram123 : Tree 12 := .split 3 0xb49542959154 2 8 (17117248258378) box30129_6_gram124 box30129_6_gram131
private theorem box30129_6_gram123_checked : box30129_6_gram123.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram122_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram123_run box30129_6_gram123_left_eq box30129_6_gram123_right_eq box30129_6_gram124_checked box30129_6_gram131_checked

private def box30129_6_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram122_right.bind (run row30129Orientation.signs 3 0xb48581a4a451))).map Grid.toRows)
private def box30129_6_gram132_run0 : Option (Grid 12) := box30129_6_gram132_run0Rows.map Grid.ofRows
private theorem box30129_6_gram132_run0_eq : (box30129_6_gram122_right.bind (run row30129Orientation.signs 3 0xb48581a4a451)) = box30129_6_gram132_run0 := by decide +kernel

private theorem box30129_6_gram132_run : box30129_6_gram122_right.bind (run row30129Orientation.signs 3 0xb48581a4a451) = box30129_6_gram132_run0 :=
  box30129_6_gram132_run0_eq

private def box30129_6_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram132_run0 0 0 2 8 (17117248258378) false).map Grid.toRows)
private def box30129_6_gram132_left : Option (Grid 12) := box30129_6_gram132_leftRows.map Grid.ofRows
private theorem box30129_6_gram132_left_eq : splitChild? row30129Orientation.signs box30129_6_gram132_run0 0 0 2 8 (17117248258378) false = box30129_6_gram132_left := by decide +kernel

private def box30129_6_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram132_run0 0 0 2 8 (17117248258378) true).map Grid.toRows)
private def box30129_6_gram132_right : Option (Grid 12) := box30129_6_gram132_rightRows.map Grid.ofRows
private theorem box30129_6_gram132_right_eq : splitChild? row30129Orientation.signs box30129_6_gram132_run0 0 0 2 8 (17117248258378) true = box30129_6_gram132_right := by decide +kernel

private theorem box30129_6_gram133_run : box30129_6_gram132_left.bind (run row30129Orientation.signs 0 0x0) = box30129_6_gram132_left :=
  run_from_zero row30129Orientation.signs 0 box30129_6_gram132_left

private def box30129_6_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram132_left 0 0 5 8 (-82294194938272) false).map Grid.toRows)
private def box30129_6_gram133_left : Option (Grid 12) := box30129_6_gram133_leftRows.map Grid.ofRows
private theorem box30129_6_gram133_left_eq : splitChild? row30129Orientation.signs box30129_6_gram132_left 0 0 5 8 (-82294194938272) false = box30129_6_gram133_left := by decide +kernel

private def box30129_6_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram132_left 0 0 5 8 (-82294194938272) true).map Grid.toRows)
private def box30129_6_gram133_right : Option (Grid 12) := box30129_6_gram133_rightRows.map Grid.ofRows
private theorem box30129_6_gram133_right_eq : splitChild? row30129Orientation.signs box30129_6_gram132_left 0 0 5 8 (-82294194938272) true = box30129_6_gram133_right := by decide +kernel

private def box30129_6_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram133_left.bind (run row30129Orientation.signs 14 0x425142b882b5b2852194b28491545482425154b821a5b485a2854285))).map Grid.toRows)
private def box30129_6_gram134_run0 : Option (Grid 12) := box30129_6_gram134_run0Rows.map Grid.ofRows
private theorem box30129_6_gram134_run0_eq : (box30129_6_gram133_left.bind (run row30129Orientation.signs 14 0x425142b882b5b2852194b28491545482425154b821a5b485a2854285)) = box30129_6_gram134_run0 := by decide +kernel

private theorem box30129_6_gram134_run : box30129_6_gram133_left.bind (run row30129Orientation.signs 14 0x425142b882b5b2852194b28491545482425154b821a5b485a2854285) = box30129_6_gram134_run0 :=
  box30129_6_gram134_run0_eq

def box30129_6_gram134 : Tree 12 := .close 14 0x425142b882b5b2852194b28491545482425154b821a5b485a2854285
private theorem box30129_6_gram134_checked : box30129_6_gram134.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram133_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram134_run (by decide +kernel)

private def box30129_6_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram133_right.bind (run row30129Orientation.signs 1 0xb285))).map Grid.toRows)
private def box30129_6_gram135_run0 : Option (Grid 12) := box30129_6_gram135_run0Rows.map Grid.ofRows
private theorem box30129_6_gram135_run0_eq : (box30129_6_gram133_right.bind (run row30129Orientation.signs 1 0xb285)) = box30129_6_gram135_run0 := by decide +kernel

private theorem box30129_6_gram135_run : box30129_6_gram133_right.bind (run row30129Orientation.signs 1 0xb285) = box30129_6_gram135_run0 :=
  box30129_6_gram135_run0_eq

private def box30129_6_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram135_run0 0 0 4 5 (160910657686000) false).map Grid.toRows)
private def box30129_6_gram135_left : Option (Grid 12) := box30129_6_gram135_leftRows.map Grid.ofRows
private theorem box30129_6_gram135_left_eq : splitChild? row30129Orientation.signs box30129_6_gram135_run0 0 0 4 5 (160910657686000) false = box30129_6_gram135_left := by decide +kernel

private def box30129_6_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram135_run0 0 0 4 5 (160910657686000) true).map Grid.toRows)
private def box30129_6_gram135_right : Option (Grid 12) := box30129_6_gram135_rightRows.map Grid.ofRows
private theorem box30129_6_gram135_right_eq : splitChild? row30129Orientation.signs box30129_6_gram135_run0 0 0 4 5 (160910657686000) true = box30129_6_gram135_right := by decide +kernel

private def box30129_6_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram135_left.bind (run row30129Orientation.signs 1 0x9154))).map Grid.toRows)
private def box30129_6_gram136_run0 : Option (Grid 12) := box30129_6_gram136_run0Rows.map Grid.ofRows
private theorem box30129_6_gram136_run0_eq : (box30129_6_gram135_left.bind (run row30129Orientation.signs 1 0x9154)) = box30129_6_gram136_run0 := by decide +kernel

private theorem box30129_6_gram136_run : box30129_6_gram135_left.bind (run row30129Orientation.signs 1 0x9154) = box30129_6_gram136_run0 :=
  box30129_6_gram136_run0_eq

private def box30129_6_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram136_run0 0 0 2 8 (-20131282199192) false).map Grid.toRows)
private def box30129_6_gram136_left : Option (Grid 12) := box30129_6_gram136_leftRows.map Grid.ofRows
private theorem box30129_6_gram136_left_eq : splitChild? row30129Orientation.signs box30129_6_gram136_run0 0 0 2 8 (-20131282199192) false = box30129_6_gram136_left := by decide +kernel

private def box30129_6_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram136_run0 0 0 2 8 (-20131282199192) true).map Grid.toRows)
private def box30129_6_gram136_right : Option (Grid 12) := box30129_6_gram136_rightRows.map Grid.ofRows
private theorem box30129_6_gram136_right_eq : splitChild? row30129Orientation.signs box30129_6_gram136_run0 0 0 2 8 (-20131282199192) true = box30129_6_gram136_right := by decide +kernel

private def box30129_6_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram136_left.bind (run row30129Orientation.signs 12 0xb98498424251b4982198984242512194425142b821989852))).map Grid.toRows)
private def box30129_6_gram137_run0 : Option (Grid 12) := box30129_6_gram137_run0Rows.map Grid.ofRows
private theorem box30129_6_gram137_run0_eq : (box30129_6_gram136_left.bind (run row30129Orientation.signs 12 0xb98498424251b4982198984242512194425142b821989852)) = box30129_6_gram137_run0 := by decide +kernel

private theorem box30129_6_gram137_run : box30129_6_gram136_left.bind (run row30129Orientation.signs 12 0xb98498424251b4982198984242512194425142b821989852) = box30129_6_gram137_run0 :=
  box30129_6_gram137_run0_eq

def box30129_6_gram137 : Tree 12 := .close 12 0xb98498424251b4982198984242512194425142b821989852
private theorem box30129_6_gram137_checked : box30129_6_gram137.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram136_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram137_run (by decide +kernel)

private def box30129_6_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram136_right.bind (run row30129Orientation.signs 6 0xb9849842425142b821989852))).map Grid.toRows)
private def box30129_6_gram138_run0 : Option (Grid 12) := box30129_6_gram138_run0Rows.map Grid.ofRows
private theorem box30129_6_gram138_run0_eq : (box30129_6_gram136_right.bind (run row30129Orientation.signs 6 0xb9849842425142b821989852)) = box30129_6_gram138_run0 := by decide +kernel

private theorem box30129_6_gram138_run : box30129_6_gram136_right.bind (run row30129Orientation.signs 6 0xb9849842425142b821989852) = box30129_6_gram138_run0 :=
  box30129_6_gram138_run0_eq

def box30129_6_gram138 : Tree 12 := .close 6 0xb9849842425142b821989852
private theorem box30129_6_gram138_checked : box30129_6_gram138.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram136_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram138_run (by decide +kernel)

def box30129_6_gram136 : Tree 12 := .split 1 0x9154 2 8 (-20131282199192) box30129_6_gram137 box30129_6_gram138
private theorem box30129_6_gram136_checked : box30129_6_gram136.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram135_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram136_run box30129_6_gram136_left_eq box30129_6_gram136_right_eq box30129_6_gram137_checked box30129_6_gram138_checked

private def box30129_6_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram135_right.bind (run row30129Orientation.signs 3 0x81a49154a451))).map Grid.toRows)
private def box30129_6_gram139_run0 : Option (Grid 12) := box30129_6_gram139_run0Rows.map Grid.ofRows
private theorem box30129_6_gram139_run0_eq : (box30129_6_gram135_right.bind (run row30129Orientation.signs 3 0x81a49154a451)) = box30129_6_gram139_run0 := by decide +kernel

private theorem box30129_6_gram139_run : box30129_6_gram135_right.bind (run row30129Orientation.signs 3 0x81a49154a451) = box30129_6_gram139_run0 :=
  box30129_6_gram139_run0_eq

private def box30129_6_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram139_run0 0 0 2 8 (-20131282199192) false).map Grid.toRows)
private def box30129_6_gram139_left : Option (Grid 12) := box30129_6_gram139_leftRows.map Grid.ofRows
private theorem box30129_6_gram139_left_eq : splitChild? row30129Orientation.signs box30129_6_gram139_run0 0 0 2 8 (-20131282199192) false = box30129_6_gram139_left := by decide +kernel

private def box30129_6_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram139_run0 0 0 2 8 (-20131282199192) true).map Grid.toRows)
private def box30129_6_gram139_right : Option (Grid 12) := box30129_6_gram139_rightRows.map Grid.ofRows
private theorem box30129_6_gram139_right_eq : splitChild? row30129Orientation.signs box30129_6_gram139_run0 0 0 2 8 (-20131282199192) true = box30129_6_gram139_right := by decide +kernel

private def box30129_6_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram139_left.bind (run row30129Orientation.signs 1 0x9852))).map Grid.toRows)
private def box30129_6_gram140_run0 : Option (Grid 12) := box30129_6_gram140_run0Rows.map Grid.ofRows
private theorem box30129_6_gram140_run0_eq : (box30129_6_gram139_left.bind (run row30129Orientation.signs 1 0x9852)) = box30129_6_gram140_run0 := by decide +kernel

private theorem box30129_6_gram140_run : box30129_6_gram139_left.bind (run row30129Orientation.signs 1 0x9852) = box30129_6_gram140_run0 :=
  box30129_6_gram140_run0_eq

private def box30129_6_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram140_run0 0 0 5 8 (-51179151512125) false).map Grid.toRows)
private def box30129_6_gram140_left : Option (Grid 12) := box30129_6_gram140_leftRows.map Grid.ofRows
private theorem box30129_6_gram140_left_eq : splitChild? row30129Orientation.signs box30129_6_gram140_run0 0 0 5 8 (-51179151512125) false = box30129_6_gram140_left := by decide +kernel

private def box30129_6_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram140_run0 0 0 5 8 (-51179151512125) true).map Grid.toRows)
private def box30129_6_gram140_right : Option (Grid 12) := box30129_6_gram140_rightRows.map Grid.ofRows
private theorem box30129_6_gram140_right_eq : splitChild? row30129Orientation.signs box30129_6_gram140_run0 0 0 5 8 (-51179151512125) true = box30129_6_gram140_right := by decide +kernel

private def box30129_6_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram140_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_6_gram141_run0 : Option (Grid 12) := box30129_6_gram141_run0Rows.map Grid.ofRows
private theorem box30129_6_gram141_run0_eq : (box30129_6_gram140_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_6_gram141_run0 := by decide +kernel

private theorem box30129_6_gram141_run : box30129_6_gram140_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_6_gram141_run0 :=
  box30129_6_gram141_run0_eq

def box30129_6_gram141 : Tree 12 := .close 1 0x8054
private theorem box30129_6_gram141_checked : box30129_6_gram141.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram140_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram141_run (by decide +kernel)

private theorem box30129_6_gram142_run : box30129_6_gram140_right.bind (run row30129Orientation.signs 0 0x0) = box30129_6_gram140_right :=
  run_from_zero row30129Orientation.signs 0 box30129_6_gram140_right

private def box30129_6_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram140_right 0 0 4 5 (183642296086521) false).map Grid.toRows)
private def box30129_6_gram142_left : Option (Grid 12) := box30129_6_gram142_leftRows.map Grid.ofRows
private theorem box30129_6_gram142_left_eq : splitChild? row30129Orientation.signs box30129_6_gram140_right 0 0 4 5 (183642296086521) false = box30129_6_gram142_left := by decide +kernel

private def box30129_6_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram140_right 0 0 4 5 (183642296086521) true).map Grid.toRows)
private def box30129_6_gram142_right : Option (Grid 12) := box30129_6_gram142_rightRows.map Grid.ofRows
private theorem box30129_6_gram142_right_eq : splitChild? row30129Orientation.signs box30129_6_gram140_right 0 0 4 5 (183642296086521) true = box30129_6_gram142_right := by decide +kernel

private def box30129_6_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram142_left.bind (run row30129Orientation.signs 11 0xb9849842425121852184819298424251219842859154))).map Grid.toRows)
private def box30129_6_gram143_run0 : Option (Grid 12) := box30129_6_gram143_run0Rows.map Grid.ofRows
private theorem box30129_6_gram143_run0_eq : (box30129_6_gram142_left.bind (run row30129Orientation.signs 11 0xb9849842425121852184819298424251219842859154)) = box30129_6_gram143_run0 := by decide +kernel

private theorem box30129_6_gram143_run : box30129_6_gram142_left.bind (run row30129Orientation.signs 11 0xb9849842425121852184819298424251219842859154) = box30129_6_gram143_run0 :=
  box30129_6_gram143_run0_eq

def box30129_6_gram143 : Tree 12 := .close 11 0xb9849842425121852184819298424251219842859154
private theorem box30129_6_gram143_checked : box30129_6_gram143.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram142_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram143_run (by decide +kernel)

private def box30129_6_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram142_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_6_gram144_run0 : Option (Grid 12) := box30129_6_gram144_run0Rows.map Grid.ofRows
private theorem box30129_6_gram144_run0_eq : (box30129_6_gram142_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_6_gram144_run0 := by decide +kernel

private theorem box30129_6_gram144_run : box30129_6_gram142_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_6_gram144_run0 :=
  box30129_6_gram144_run0_eq

def box30129_6_gram144 : Tree 12 := .close 1 0x8054
private theorem box30129_6_gram144_checked : box30129_6_gram144.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram142_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram144_run (by decide +kernel)

def box30129_6_gram142 : Tree 12 := .split 0 0x0 4 5 (183642296086521) box30129_6_gram143 box30129_6_gram144
private theorem box30129_6_gram142_checked : box30129_6_gram142.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram140_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram142_run box30129_6_gram142_left_eq box30129_6_gram142_right_eq box30129_6_gram143_checked box30129_6_gram144_checked

def box30129_6_gram140 : Tree 12 := .split 1 0x9852 5 8 (-51179151512125) box30129_6_gram141 box30129_6_gram142
private theorem box30129_6_gram140_checked : box30129_6_gram140.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram139_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram140_run box30129_6_gram140_left_eq box30129_6_gram140_right_eq box30129_6_gram141_checked box30129_6_gram142_checked

private def box30129_6_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram139_right.bind (run row30129Orientation.signs 6 0x519491829842425121989852))).map Grid.toRows)
private def box30129_6_gram145_run0 : Option (Grid 12) := box30129_6_gram145_run0Rows.map Grid.ofRows
private theorem box30129_6_gram145_run0_eq : (box30129_6_gram139_right.bind (run row30129Orientation.signs 6 0x519491829842425121989852)) = box30129_6_gram145_run0 := by decide +kernel

private theorem box30129_6_gram145_run : box30129_6_gram139_right.bind (run row30129Orientation.signs 6 0x519491829842425121989852) = box30129_6_gram145_run0 :=
  box30129_6_gram145_run0_eq

def box30129_6_gram145 : Tree 12 := .close 6 0x519491829842425121989852
private theorem box30129_6_gram145_checked : box30129_6_gram145.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram139_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram145_run (by decide +kernel)

def box30129_6_gram139 : Tree 12 := .split 3 0x81a49154a451 2 8 (-20131282199192) box30129_6_gram140 box30129_6_gram145
private theorem box30129_6_gram139_checked : box30129_6_gram139.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram135_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram139_run box30129_6_gram139_left_eq box30129_6_gram139_right_eq box30129_6_gram140_checked box30129_6_gram145_checked

def box30129_6_gram135 : Tree 12 := .split 1 0xb285 4 5 (160910657686000) box30129_6_gram136 box30129_6_gram139
private theorem box30129_6_gram135_checked : box30129_6_gram135.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram133_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram135_run box30129_6_gram135_left_eq box30129_6_gram135_right_eq box30129_6_gram136_checked box30129_6_gram139_checked

def box30129_6_gram133 : Tree 12 := .split 0 0x0 5 8 (-82294194938272) box30129_6_gram134 box30129_6_gram135
private theorem box30129_6_gram133_checked : box30129_6_gram133.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram132_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram133_run box30129_6_gram133_left_eq box30129_6_gram133_right_eq box30129_6_gram134_checked box30129_6_gram135_checked

private def box30129_6_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram132_right.bind (run row30129Orientation.signs 25 0x9284825498b2b2514251542142b9b49821b5b285b194219485929182b1529842425142a8b4982198b28598b2859291829852))).map Grid.toRows)
private def box30129_6_gram146_run0 : Option (Grid 12) := box30129_6_gram146_run0Rows.map Grid.ofRows
private theorem box30129_6_gram146_run0_eq : (box30129_6_gram132_right.bind (run row30129Orientation.signs 25 0x9284825498b2b2514251542142b9b49821b5b285b194219485929182b1529842425142a8b4982198b28598b2859291829852)) = box30129_6_gram146_run0 := by decide +kernel

private theorem box30129_6_gram146_run : box30129_6_gram132_right.bind (run row30129Orientation.signs 25 0x9284825498b2b2514251542142b9b49821b5b285b194219485929182b1529842425142a8b4982198b28598b2859291829852) = box30129_6_gram146_run0 :=
  box30129_6_gram146_run0_eq

def box30129_6_gram146 : Tree 12 := .close 25 0x9284825498b2b2514251542142b9b49821b5b285b194219485929182b1529842425142a8b4982198b28598b2859291829852
private theorem box30129_6_gram146_checked : box30129_6_gram146.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram132_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram146_run (by decide +kernel)

def box30129_6_gram132 : Tree 12 := .split 3 0xb48581a4a451 2 8 (17117248258378) box30129_6_gram133 box30129_6_gram146
private theorem box30129_6_gram132_checked : box30129_6_gram132.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram122_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram132_run box30129_6_gram132_left_eq box30129_6_gram132_right_eq box30129_6_gram133_checked box30129_6_gram146_checked

def box30129_6_gram122 : Tree 12 := .split 0 0x0 4 5 (115447380884958) box30129_6_gram123 box30129_6_gram132
theorem box30129_6_gram122_checked : box30129_6_gram122.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram122_run box30129_6_gram122_left_eq box30129_6_gram122_right_eq box30129_6_gram123_checked box30129_6_gram132_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
