module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box05.Bounds

/-! # Gram checks for row 30129 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_5_gram122_run : box30129_5_gram0_right.bind (run row30129Orientation.signs 0 0x0) = box30129_5_gram0_right :=
  run_from_zero row30129Orientation.signs 0 box30129_5_gram0_right

private def box30129_5_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram0_right 0 0 4 5 (114756288986714) false).map Grid.toRows)
private def box30129_5_gram122_left : Option (Grid 12) := box30129_5_gram122_leftRows.map Grid.ofRows
private theorem box30129_5_gram122_left_eq : splitChild? row30129Orientation.signs box30129_5_gram0_right 0 0 4 5 (114756288986714) false = box30129_5_gram122_left := by decide +kernel

private def box30129_5_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram0_right 0 0 4 5 (114756288986714) true).map Grid.toRows)
private def box30129_5_gram122_right : Option (Grid 12) := box30129_5_gram122_rightRows.map Grid.ofRows
private theorem box30129_5_gram122_right_eq : splitChild? row30129Orientation.signs box30129_5_gram0_right 0 0 4 5 (114756288986714) true = box30129_5_gram122_right := by decide +kernel

private def box30129_5_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram122_left.bind (run row30129Orientation.signs 3 0xb49542959154))).map Grid.toRows)
private def box30129_5_gram123_run0 : Option (Grid 12) := box30129_5_gram123_run0Rows.map Grid.ofRows
private theorem box30129_5_gram123_run0_eq : (box30129_5_gram122_left.bind (run row30129Orientation.signs 3 0xb49542959154)) = box30129_5_gram123_run0 := by decide +kernel

private theorem box30129_5_gram123_run : box30129_5_gram122_left.bind (run row30129Orientation.signs 3 0xb49542959154) = box30129_5_gram123_run0 :=
  box30129_5_gram123_run0_eq

private def box30129_5_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram123_run0 0 0 2 8 (19683494398995) false).map Grid.toRows)
private def box30129_5_gram123_left : Option (Grid 12) := box30129_5_gram123_leftRows.map Grid.ofRows
private theorem box30129_5_gram123_left_eq : splitChild? row30129Orientation.signs box30129_5_gram123_run0 0 0 2 8 (19683494398995) false = box30129_5_gram123_left := by decide +kernel

private def box30129_5_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram123_run0 0 0 2 8 (19683494398995) true).map Grid.toRows)
private def box30129_5_gram123_right : Option (Grid 12) := box30129_5_gram123_rightRows.map Grid.ofRows
private theorem box30129_5_gram123_right_eq : splitChild? row30129Orientation.signs box30129_5_gram123_run0 0 0 2 8 (19683494398995) true = box30129_5_gram123_right := by decide +kernel

private def box30129_5_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram123_left.bind (run row30129Orientation.signs 1 0x9852))).map Grid.toRows)
private def box30129_5_gram124_run0 : Option (Grid 12) := box30129_5_gram124_run0Rows.map Grid.ofRows
private theorem box30129_5_gram124_run0_eq : (box30129_5_gram123_left.bind (run row30129Orientation.signs 1 0x9852)) = box30129_5_gram124_run0 := by decide +kernel

private theorem box30129_5_gram124_run : box30129_5_gram123_left.bind (run row30129Orientation.signs 1 0x9852) = box30129_5_gram124_run0 :=
  box30129_5_gram124_run0_eq

private def box30129_5_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram124_run0 0 0 5 8 (-81660115695471) false).map Grid.toRows)
private def box30129_5_gram124_left : Option (Grid 12) := box30129_5_gram124_leftRows.map Grid.ofRows
private theorem box30129_5_gram124_left_eq : splitChild? row30129Orientation.signs box30129_5_gram124_run0 0 0 5 8 (-81660115695471) false = box30129_5_gram124_left := by decide +kernel

private def box30129_5_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram124_run0 0 0 5 8 (-81660115695471) true).map Grid.toRows)
private def box30129_5_gram124_right : Option (Grid 12) := box30129_5_gram124_rightRows.map Grid.ofRows
private theorem box30129_5_gram124_right_eq : splitChild? row30129Orientation.signs box30129_5_gram124_run0 0 0 5 8 (-81660115695471) true = box30129_5_gram124_right := by decide +kernel

private def box30129_5_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram124_left.bind (run row30129Orientation.signs 20 0x82b5b2844251542142b882b52194b2845492425142b8b2852194549285ba42b8b498ba85b2859852))).map Grid.toRows)
private def box30129_5_gram125_run0 : Option (Grid 12) := box30129_5_gram125_run0Rows.map Grid.ofRows
private theorem box30129_5_gram125_run0_eq : (box30129_5_gram124_left.bind (run row30129Orientation.signs 20 0x82b5b2844251542142b882b52194b2845492425142b8b2852194549285ba42b8b498ba85b2859852)) = box30129_5_gram125_run0 := by decide +kernel

private theorem box30129_5_gram125_run : box30129_5_gram124_left.bind (run row30129Orientation.signs 20 0x82b5b2844251542142b882b52194b2845492425142b8b2852194549285ba42b8b498ba85b2859852) = box30129_5_gram125_run0 :=
  box30129_5_gram125_run0_eq

def box30129_5_gram125 : Tree 12 := .close 20 0x82b5b2844251542142b882b52194b2845492425142b8b2852194549285ba42b8b498ba85b2859852
private theorem box30129_5_gram125_checked : box30129_5_gram125.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram124_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram125_run (by decide +kernel)

private def box30129_5_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram124_right.bind (run row30129Orientation.signs 5 0x219442b8ba85b285a285))).map Grid.toRows)
private def box30129_5_gram126_run0 : Option (Grid 12) := box30129_5_gram126_run0Rows.map Grid.ofRows
private theorem box30129_5_gram126_run0_eq : (box30129_5_gram124_right.bind (run row30129Orientation.signs 5 0x219442b8ba85b285a285)) = box30129_5_gram126_run0 := by decide +kernel

private theorem box30129_5_gram126_run : box30129_5_gram124_right.bind (run row30129Orientation.signs 5 0x219442b8ba85b285a285) = box30129_5_gram126_run0 :=
  box30129_5_gram126_run0_eq

private def box30129_5_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram126_run0 0 0 4 5 (69132184190016) false).map Grid.toRows)
private def box30129_5_gram126_left : Option (Grid 12) := box30129_5_gram126_leftRows.map Grid.ofRows
private theorem box30129_5_gram126_left_eq : splitChild? row30129Orientation.signs box30129_5_gram126_run0 0 0 4 5 (69132184190016) false = box30129_5_gram126_left := by decide +kernel

private def box30129_5_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram126_run0 0 0 4 5 (69132184190016) true).map Grid.toRows)
private def box30129_5_gram126_right : Option (Grid 12) := box30129_5_gram126_rightRows.map Grid.ofRows
private theorem box30129_5_gram126_right_eq : splitChild? row30129Orientation.signs box30129_5_gram126_run0 0 0 4 5 (69132184190016) true = box30129_5_gram126_right := by decide +kernel

private def box30129_5_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram126_left.bind (run row30129Orientation.signs 12 0xb784b7548754854274b954b942b8b4954295b4857594b754))).map Grid.toRows)
private def box30129_5_gram127_run0 : Option (Grid 12) := box30129_5_gram127_run0Rows.map Grid.ofRows
private theorem box30129_5_gram127_run0_eq : (box30129_5_gram126_left.bind (run row30129Orientation.signs 12 0xb784b7548754854274b954b942b8b4954295b4857594b754)) = box30129_5_gram127_run0 := by decide +kernel

private theorem box30129_5_gram127_run : box30129_5_gram126_left.bind (run row30129Orientation.signs 12 0xb784b7548754854274b954b942b8b4954295b4857594b754) = box30129_5_gram127_run0 :=
  box30129_5_gram127_run0_eq

def box30129_5_gram127 : Tree 12 := .close 12 0xb784b7548754854274b954b942b8b4954295b4857594b754
private theorem box30129_5_gram127_checked : box30129_5_gram127.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram126_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram127_run (by decide +kernel)

private def box30129_5_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram126_right.bind (run row30129Orientation.signs 32 0xb842425154b842b8b498b29882b58594b284984242b8b29882b598b48594b284984242b8b498b29898b498424251b49821949842425142a82198a2b581a4b28498424251a4b8b49821989842425142b8b49881a42194915498424251))).map Grid.toRows)
private def box30129_5_gram128_run0 : Option (Grid 12) := box30129_5_gram128_run0Rows.map Grid.ofRows
private theorem box30129_5_gram128_run0_eq : (box30129_5_gram126_right.bind (run row30129Orientation.signs 32 0xb842425154b842b8b498b29882b58594b284984242b8b29882b598b48594b284984242b8b498b29898b498424251b49821949842425142a82198a2b581a4b28498424251a4b8b49821989842425142b8b49881a42194915498424251)) = box30129_5_gram128_run0 := by decide +kernel

private def box30129_5_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram128_run0.bind (run row30129Orientation.signs 14 0xb842425154b842b8b498b29882b58594b284984242b8b29882b598b4))).map Grid.toRows)
private def box30129_5_gram128_run32 : Option (Grid 12) := box30129_5_gram128_run32Rows.map Grid.ofRows
private theorem box30129_5_gram128_run32_eq : (box30129_5_gram128_run0.bind (run row30129Orientation.signs 14 0xb842425154b842b8b498b29882b58594b284984242b8b29882b598b4)) = box30129_5_gram128_run32 := by decide +kernel

private theorem box30129_5_gram128_run : box30129_5_gram126_right.bind (run row30129Orientation.signs 46 0xb842425154b842b8b498b29882b58594b284984242b8b29882b598b48594b284984242b8b498b29898b498424251b49821949842425142a82198a2b581a4b28498424251a4b8b49821989842425142b8b49881a42194915498424251) = box30129_5_gram128_run32 :=
  run_from_eq row30129Orientation.signs 32 14 0xb842425154b842b8b498b29882b58594b284984242b8b29882b598b48594b284984242b8b498b29898b498424251b49821949842425142a82198a2b581a4b28498424251a4b8b49821989842425142b8b49881a42194915498424251 box30129_5_gram128_run0_eq (box30129_5_gram128_run32_eq)

def box30129_5_gram128 : Tree 12 := .close 46 0xb842425154b842b8b498b29882b58594b284984242b8b29882b598b48594b284984242b8b498b29898b498424251b49821949842425142a82198a2b581a4b28498424251a4b8b49821989842425142b8b49881a42194915498424251
private theorem box30129_5_gram128_checked : box30129_5_gram128.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram126_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram128_run (by decide +kernel)

def box30129_5_gram126 : Tree 12 := .split 5 0x219442b8ba85b285a285 4 5 (69132184190016) box30129_5_gram127 box30129_5_gram128
private theorem box30129_5_gram126_checked : box30129_5_gram126.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram124_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram126_run box30129_5_gram126_left_eq box30129_5_gram126_right_eq box30129_5_gram127_checked box30129_5_gram128_checked

def box30129_5_gram124 : Tree 12 := .split 1 0x9852 5 8 (-81660115695471) box30129_5_gram125 box30129_5_gram126
private theorem box30129_5_gram124_checked : box30129_5_gram124.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram123_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram124_run box30129_5_gram124_left_eq box30129_5_gram124_right_eq box30129_5_gram125_checked box30129_5_gram126_checked

private def box30129_5_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram123_right.bind (run row30129Orientation.signs 26 0x2185829481949284915498b285b2b251542142b9b49821b5b285b19421948592b152984242b8b4982198b285819498b285929852))).map Grid.toRows)
private def box30129_5_gram129_run0 : Option (Grid 12) := box30129_5_gram129_run0Rows.map Grid.ofRows
private theorem box30129_5_gram129_run0_eq : (box30129_5_gram123_right.bind (run row30129Orientation.signs 26 0x2185829481949284915498b285b2b251542142b9b49821b5b285b19421948592b152984242b8b4982198b285819498b285929852)) = box30129_5_gram129_run0 := by decide +kernel

private theorem box30129_5_gram129_run : box30129_5_gram123_right.bind (run row30129Orientation.signs 26 0x2185829481949284915498b285b2b251542142b9b49821b5b285b19421948592b152984242b8b4982198b285819498b285929852) = box30129_5_gram129_run0 :=
  box30129_5_gram129_run0_eq

def box30129_5_gram129 : Tree 12 := .close 26 0x2185829481949284915498b285b2b251542142b9b49821b5b285b19421948592b152984242b8b4982198b285819498b285929852
private theorem box30129_5_gram129_checked : box30129_5_gram129.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram123_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram129_run (by decide +kernel)

def box30129_5_gram123 : Tree 12 := .split 3 0xb49542959154 2 8 (19683494398995) box30129_5_gram124 box30129_5_gram129
private theorem box30129_5_gram123_checked : box30129_5_gram123.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram122_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram123_run box30129_5_gram123_left_eq box30129_5_gram123_right_eq box30129_5_gram124_checked box30129_5_gram129_checked

private def box30129_5_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram122_right.bind (run row30129Orientation.signs 3 0xb48581a4a451))).map Grid.toRows)
private def box30129_5_gram130_run0 : Option (Grid 12) := box30129_5_gram130_run0Rows.map Grid.ofRows
private theorem box30129_5_gram130_run0_eq : (box30129_5_gram122_right.bind (run row30129Orientation.signs 3 0xb48581a4a451)) = box30129_5_gram130_run0 := by decide +kernel

private theorem box30129_5_gram130_run : box30129_5_gram122_right.bind (run row30129Orientation.signs 3 0xb48581a4a451) = box30129_5_gram130_run0 :=
  box30129_5_gram130_run0_eq

private def box30129_5_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram130_run0 0 0 2 8 (19683494398995) false).map Grid.toRows)
private def box30129_5_gram130_left : Option (Grid 12) := box30129_5_gram130_leftRows.map Grid.ofRows
private theorem box30129_5_gram130_left_eq : splitChild? row30129Orientation.signs box30129_5_gram130_run0 0 0 2 8 (19683494398995) false = box30129_5_gram130_left := by decide +kernel

private def box30129_5_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram130_run0 0 0 2 8 (19683494398995) true).map Grid.toRows)
private def box30129_5_gram130_right : Option (Grid 12) := box30129_5_gram130_rightRows.map Grid.ofRows
private theorem box30129_5_gram130_right_eq : splitChild? row30129Orientation.signs box30129_5_gram130_run0 0 0 2 8 (19683494398995) true = box30129_5_gram130_right := by decide +kernel

private theorem box30129_5_gram131_run : box30129_5_gram130_left.bind (run row30129Orientation.signs 0 0x0) = box30129_5_gram130_left :=
  run_from_zero row30129Orientation.signs 0 box30129_5_gram130_left

private def box30129_5_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram130_left 0 0 5 8 (-81660115695471) false).map Grid.toRows)
private def box30129_5_gram131_left : Option (Grid 12) := box30129_5_gram131_leftRows.map Grid.ofRows
private theorem box30129_5_gram131_left_eq : splitChild? row30129Orientation.signs box30129_5_gram130_left 0 0 5 8 (-81660115695471) false = box30129_5_gram131_left := by decide +kernel

private def box30129_5_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram130_left 0 0 5 8 (-81660115695471) true).map Grid.toRows)
private def box30129_5_gram131_right : Option (Grid 12) := box30129_5_gram131_rightRows.map Grid.ofRows
private theorem box30129_5_gram131_right_eq : splitChild? row30129Orientation.signs box30129_5_gram130_left 0 0 5 8 (-81660115695471) true = box30129_5_gram131_right := by decide +kernel

private def box30129_5_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram131_left.bind (run row30129Orientation.signs 15 0x425142b882b5b2852194b284825491545482425154b821a5b485a2854285))).map Grid.toRows)
private def box30129_5_gram132_run0 : Option (Grid 12) := box30129_5_gram132_run0Rows.map Grid.ofRows
private theorem box30129_5_gram132_run0_eq : (box30129_5_gram131_left.bind (run row30129Orientation.signs 15 0x425142b882b5b2852194b284825491545482425154b821a5b485a2854285)) = box30129_5_gram132_run0 := by decide +kernel

private theorem box30129_5_gram132_run : box30129_5_gram131_left.bind (run row30129Orientation.signs 15 0x425142b882b5b2852194b284825491545482425154b821a5b485a2854285) = box30129_5_gram132_run0 :=
  box30129_5_gram132_run0_eq

def box30129_5_gram132 : Tree 12 := .close 15 0x425142b882b5b2852194b284825491545482425154b821a5b485a2854285
private theorem box30129_5_gram132_checked : box30129_5_gram132.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram131_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram132_run (by decide +kernel)

private def box30129_5_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram131_right.bind (run row30129Orientation.signs 1 0xb285))).map Grid.toRows)
private def box30129_5_gram133_run0 : Option (Grid 12) := box30129_5_gram133_run0Rows.map Grid.ofRows
private theorem box30129_5_gram133_run0_eq : (box30129_5_gram131_right.bind (run row30129Orientation.signs 1 0xb285)) = box30129_5_gram133_run0 := by decide +kernel

private theorem box30129_5_gram133_run : box30129_5_gram131_right.bind (run row30129Orientation.signs 1 0xb285) = box30129_5_gram133_run0 :=
  box30129_5_gram133_run0_eq

private def box30129_5_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram133_run0 0 0 4 5 (160380393783412) false).map Grid.toRows)
private def box30129_5_gram133_left : Option (Grid 12) := box30129_5_gram133_leftRows.map Grid.ofRows
private theorem box30129_5_gram133_left_eq : splitChild? row30129Orientation.signs box30129_5_gram133_run0 0 0 4 5 (160380393783412) false = box30129_5_gram133_left := by decide +kernel

private def box30129_5_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram133_run0 0 0 4 5 (160380393783412) true).map Grid.toRows)
private def box30129_5_gram133_right : Option (Grid 12) := box30129_5_gram133_rightRows.map Grid.ofRows
private theorem box30129_5_gram133_right_eq : splitChild? row30129Orientation.signs box30129_5_gram133_run0 0 0 4 5 (160380393783412) true = box30129_5_gram133_right := by decide +kernel

private def box30129_5_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram133_left.bind (run row30129Orientation.signs 1 0x9154))).map Grid.toRows)
private def box30129_5_gram134_run0 : Option (Grid 12) := box30129_5_gram134_run0Rows.map Grid.ofRows
private theorem box30129_5_gram134_run0_eq : (box30129_5_gram133_left.bind (run row30129Orientation.signs 1 0x9154)) = box30129_5_gram134_run0 := by decide +kernel

private theorem box30129_5_gram134_run : box30129_5_gram133_left.bind (run row30129Orientation.signs 1 0x9154) = box30129_5_gram134_run0 :=
  box30129_5_gram134_run0_eq

private def box30129_5_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram134_run0 0 0 2 8 (-17931171097523) false).map Grid.toRows)
private def box30129_5_gram134_left : Option (Grid 12) := box30129_5_gram134_leftRows.map Grid.ofRows
private theorem box30129_5_gram134_left_eq : splitChild? row30129Orientation.signs box30129_5_gram134_run0 0 0 2 8 (-17931171097523) false = box30129_5_gram134_left := by decide +kernel

private def box30129_5_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram134_run0 0 0 2 8 (-17931171097523) true).map Grid.toRows)
private def box30129_5_gram134_right : Option (Grid 12) := box30129_5_gram134_rightRows.map Grid.ofRows
private theorem box30129_5_gram134_right_eq : splitChild? row30129Orientation.signs box30129_5_gram134_run0 0 0 2 8 (-17931171097523) true = box30129_5_gram134_right := by decide +kernel

private def box30129_5_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram134_left.bind (run row30129Orientation.signs 11 0xb9849842425142b8b49821989842425142b821989852))).map Grid.toRows)
private def box30129_5_gram135_run0 : Option (Grid 12) := box30129_5_gram135_run0Rows.map Grid.ofRows
private theorem box30129_5_gram135_run0_eq : (box30129_5_gram134_left.bind (run row30129Orientation.signs 11 0xb9849842425142b8b49821989842425142b821989852)) = box30129_5_gram135_run0 := by decide +kernel

private theorem box30129_5_gram135_run : box30129_5_gram134_left.bind (run row30129Orientation.signs 11 0xb9849842425142b8b49821989842425142b821989852) = box30129_5_gram135_run0 :=
  box30129_5_gram135_run0_eq

def box30129_5_gram135 : Tree 12 := .close 11 0xb9849842425142b8b49821989842425142b821989852
private theorem box30129_5_gram135_checked : box30129_5_gram135.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram134_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram135_run (by decide +kernel)

private def box30129_5_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram134_right.bind (run row30129Orientation.signs 6 0xb9849842425142a821989852))).map Grid.toRows)
private def box30129_5_gram136_run0 : Option (Grid 12) := box30129_5_gram136_run0Rows.map Grid.ofRows
private theorem box30129_5_gram136_run0_eq : (box30129_5_gram134_right.bind (run row30129Orientation.signs 6 0xb9849842425142a821989852)) = box30129_5_gram136_run0 := by decide +kernel

private theorem box30129_5_gram136_run : box30129_5_gram134_right.bind (run row30129Orientation.signs 6 0xb9849842425142a821989852) = box30129_5_gram136_run0 :=
  box30129_5_gram136_run0_eq

def box30129_5_gram136 : Tree 12 := .close 6 0xb9849842425142a821989852
private theorem box30129_5_gram136_checked : box30129_5_gram136.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram134_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram136_run (by decide +kernel)

def box30129_5_gram134 : Tree 12 := .split 1 0x9154 2 8 (-17931171097523) box30129_5_gram135 box30129_5_gram136
private theorem box30129_5_gram134_checked : box30129_5_gram134.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram133_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram134_run box30129_5_gram134_left_eq box30129_5_gram134_right_eq box30129_5_gram135_checked box30129_5_gram136_checked

private def box30129_5_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram133_right.bind (run row30129Orientation.signs 9 0x215050414051504181a49154a45140515041))).map Grid.toRows)
private def box30129_5_gram137_run0 : Option (Grid 12) := box30129_5_gram137_run0Rows.map Grid.ofRows
private theorem box30129_5_gram137_run0_eq : (box30129_5_gram133_right.bind (run row30129Orientation.signs 9 0x215050414051504181a49154a45140515041)) = box30129_5_gram137_run0 := by decide +kernel

private theorem box30129_5_gram137_run : box30129_5_gram133_right.bind (run row30129Orientation.signs 9 0x215050414051504181a49154a45140515041) = box30129_5_gram137_run0 :=
  box30129_5_gram137_run0_eq

private def box30129_5_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram137_run0 0 0 2 8 (-17931171097523) false).map Grid.toRows)
private def box30129_5_gram137_left : Option (Grid 12) := box30129_5_gram137_leftRows.map Grid.ofRows
private theorem box30129_5_gram137_left_eq : splitChild? row30129Orientation.signs box30129_5_gram137_run0 0 0 2 8 (-17931171097523) false = box30129_5_gram137_left := by decide +kernel

private def box30129_5_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram137_run0 0 0 2 8 (-17931171097523) true).map Grid.toRows)
private def box30129_5_gram137_right : Option (Grid 12) := box30129_5_gram137_rightRows.map Grid.ofRows
private theorem box30129_5_gram137_right_eq : splitChild? row30129Orientation.signs box30129_5_gram137_run0 0 0 2 8 (-17931171097523) true = box30129_5_gram137_right := by decide +kernel

private def box30129_5_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram137_left.bind (run row30129Orientation.signs 1 0x9852))).map Grid.toRows)
private def box30129_5_gram138_run0 : Option (Grid 12) := box30129_5_gram138_run0Rows.map Grid.ofRows
private theorem box30129_5_gram138_run0_eq : (box30129_5_gram137_left.bind (run row30129Orientation.signs 1 0x9852)) = box30129_5_gram138_run0 := by decide +kernel

private theorem box30129_5_gram138_run : box30129_5_gram137_left.bind (run row30129Orientation.signs 1 0x9852) = box30129_5_gram138_run0 :=
  box30129_5_gram138_run0_eq

private def box30129_5_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram138_run0 0 0 5 8 (-50321834966579) false).map Grid.toRows)
private def box30129_5_gram138_left : Option (Grid 12) := box30129_5_gram138_leftRows.map Grid.ofRows
private theorem box30129_5_gram138_left_eq : splitChild? row30129Orientation.signs box30129_5_gram138_run0 0 0 5 8 (-50321834966579) false = box30129_5_gram138_left := by decide +kernel

private def box30129_5_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram138_run0 0 0 5 8 (-50321834966579) true).map Grid.toRows)
private def box30129_5_gram138_right : Option (Grid 12) := box30129_5_gram138_rightRows.map Grid.ofRows
private theorem box30129_5_gram138_right_eq : splitChild? row30129Orientation.signs box30129_5_gram138_run0 0 0 5 8 (-50321834966579) true = box30129_5_gram138_right := by decide +kernel

private def box30129_5_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram138_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_5_gram139_run0 : Option (Grid 12) := box30129_5_gram139_run0Rows.map Grid.ofRows
private theorem box30129_5_gram139_run0_eq : (box30129_5_gram138_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_5_gram139_run0 := by decide +kernel

private theorem box30129_5_gram139_run : box30129_5_gram138_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_5_gram139_run0 :=
  box30129_5_gram139_run0_eq

def box30129_5_gram139 : Tree 12 := .close 1 0x8054
private theorem box30129_5_gram139_checked : box30129_5_gram139.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram138_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram139_run (by decide +kernel)

private def box30129_5_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram138_right.bind (run row30129Orientation.signs 1 0x4285))).map Grid.toRows)
private def box30129_5_gram140_run0 : Option (Grid 12) := box30129_5_gram140_run0Rows.map Grid.ofRows
private theorem box30129_5_gram140_run0_eq : (box30129_5_gram138_right.bind (run row30129Orientation.signs 1 0x4285)) = box30129_5_gram140_run0 := by decide +kernel

private theorem box30129_5_gram140_run : box30129_5_gram138_right.bind (run row30129Orientation.signs 1 0x4285) = box30129_5_gram140_run0 :=
  box30129_5_gram140_run0_eq

private def box30129_5_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram140_run0 0 0 4 5 (183192446181761) false).map Grid.toRows)
private def box30129_5_gram140_left : Option (Grid 12) := box30129_5_gram140_leftRows.map Grid.ofRows
private theorem box30129_5_gram140_left_eq : splitChild? row30129Orientation.signs box30129_5_gram140_run0 0 0 4 5 (183192446181761) false = box30129_5_gram140_left := by decide +kernel

private def box30129_5_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram140_run0 0 0 4 5 (183192446181761) true).map Grid.toRows)
private def box30129_5_gram140_right : Option (Grid 12) := box30129_5_gram140_rightRows.map Grid.ofRows
private theorem box30129_5_gram140_right_eq : splitChild? row30129Orientation.signs box30129_5_gram140_run0 0 0 4 5 (183192446181761) true = box30129_5_gram140_right := by decide +kernel

private def box30129_5_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram140_left.bind (run row30129Orientation.signs 9 0xb49898424251219842859154819298424251))).map Grid.toRows)
private def box30129_5_gram141_run0 : Option (Grid 12) := box30129_5_gram141_run0Rows.map Grid.ofRows
private theorem box30129_5_gram141_run0_eq : (box30129_5_gram140_left.bind (run row30129Orientation.signs 9 0xb49898424251219842859154819298424251)) = box30129_5_gram141_run0 := by decide +kernel

private theorem box30129_5_gram141_run : box30129_5_gram140_left.bind (run row30129Orientation.signs 9 0xb49898424251219842859154819298424251) = box30129_5_gram141_run0 :=
  box30129_5_gram141_run0_eq

def box30129_5_gram141 : Tree 12 := .close 9 0xb49898424251219842859154819298424251
private theorem box30129_5_gram141_checked : box30129_5_gram141.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram140_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram141_run (by decide +kernel)

private def box30129_5_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram140_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_5_gram142_run0 : Option (Grid 12) := box30129_5_gram142_run0Rows.map Grid.ofRows
private theorem box30129_5_gram142_run0_eq : (box30129_5_gram140_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_5_gram142_run0 := by decide +kernel

private theorem box30129_5_gram142_run : box30129_5_gram140_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_5_gram142_run0 :=
  box30129_5_gram142_run0_eq

def box30129_5_gram142 : Tree 12 := .close 1 0x8054
private theorem box30129_5_gram142_checked : box30129_5_gram142.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram140_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram142_run (by decide +kernel)

def box30129_5_gram140 : Tree 12 := .split 1 0x4285 4 5 (183192446181761) box30129_5_gram141 box30129_5_gram142
private theorem box30129_5_gram140_checked : box30129_5_gram140.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram138_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram140_run box30129_5_gram140_left_eq box30129_5_gram140_right_eq box30129_5_gram141_checked box30129_5_gram142_checked

def box30129_5_gram138 : Tree 12 := .split 1 0x9852 5 8 (-50321834966579) box30129_5_gram139 box30129_5_gram140
private theorem box30129_5_gram138_checked : box30129_5_gram138.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram137_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram138_run box30129_5_gram138_left_eq box30129_5_gram138_right_eq box30129_5_gram139_checked box30129_5_gram140_checked

private def box30129_5_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram137_right.bind (run row30129Orientation.signs 6 0x519491829842425121989852))).map Grid.toRows)
private def box30129_5_gram143_run0 : Option (Grid 12) := box30129_5_gram143_run0Rows.map Grid.ofRows
private theorem box30129_5_gram143_run0_eq : (box30129_5_gram137_right.bind (run row30129Orientation.signs 6 0x519491829842425121989852)) = box30129_5_gram143_run0 := by decide +kernel

private theorem box30129_5_gram143_run : box30129_5_gram137_right.bind (run row30129Orientation.signs 6 0x519491829842425121989852) = box30129_5_gram143_run0 :=
  box30129_5_gram143_run0_eq

def box30129_5_gram143 : Tree 12 := .close 6 0x519491829842425121989852
private theorem box30129_5_gram143_checked : box30129_5_gram143.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram137_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram143_run (by decide +kernel)

def box30129_5_gram137 : Tree 12 := .split 9 0x215050414051504181a49154a45140515041 2 8 (-17931171097523) box30129_5_gram138 box30129_5_gram143
private theorem box30129_5_gram137_checked : box30129_5_gram137.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram133_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram137_run box30129_5_gram137_left_eq box30129_5_gram137_right_eq box30129_5_gram138_checked box30129_5_gram143_checked

def box30129_5_gram133 : Tree 12 := .split 1 0xb285 4 5 (160380393783412) box30129_5_gram134 box30129_5_gram137
private theorem box30129_5_gram133_checked : box30129_5_gram133.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram131_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram133_run box30129_5_gram133_left_eq box30129_5_gram133_right_eq box30129_5_gram134_checked box30129_5_gram137_checked

def box30129_5_gram131 : Tree 12 := .split 0 0x0 5 8 (-81660115695471) box30129_5_gram132 box30129_5_gram133
private theorem box30129_5_gram131_checked : box30129_5_gram131.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram130_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram131_run box30129_5_gram131_left_eq box30129_5_gram131_right_eq box30129_5_gram132_checked box30129_5_gram133_checked

private def box30129_5_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram130_right.bind (run row30129Orientation.signs 21 0x9284825498b2b2514251542121b5b19421949182b1529842425142b942a8b4982198b285859291829852))).map Grid.toRows)
private def box30129_5_gram144_run0 : Option (Grid 12) := box30129_5_gram144_run0Rows.map Grid.ofRows
private theorem box30129_5_gram144_run0_eq : (box30129_5_gram130_right.bind (run row30129Orientation.signs 21 0x9284825498b2b2514251542121b5b19421949182b1529842425142b942a8b4982198b285859291829852)) = box30129_5_gram144_run0 := by decide +kernel

private theorem box30129_5_gram144_run : box30129_5_gram130_right.bind (run row30129Orientation.signs 21 0x9284825498b2b2514251542121b5b19421949182b1529842425142b942a8b4982198b285859291829852) = box30129_5_gram144_run0 :=
  box30129_5_gram144_run0_eq

def box30129_5_gram144 : Tree 12 := .close 21 0x9284825498b2b2514251542121b5b19421949182b1529842425142b942a8b4982198b285859291829852
private theorem box30129_5_gram144_checked : box30129_5_gram144.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram130_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram144_run (by decide +kernel)

def box30129_5_gram130 : Tree 12 := .split 3 0xb48581a4a451 2 8 (19683494398995) box30129_5_gram131 box30129_5_gram144
private theorem box30129_5_gram130_checked : box30129_5_gram130.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram122_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram130_run box30129_5_gram130_left_eq box30129_5_gram130_right_eq box30129_5_gram131_checked box30129_5_gram144_checked

def box30129_5_gram122 : Tree 12 := .split 0 0x0 4 5 (114756288986714) box30129_5_gram123 box30129_5_gram130
theorem box30129_5_gram122_checked : box30129_5_gram122.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram122_run box30129_5_gram122_left_eq box30129_5_gram122_right_eq box30129_5_gram123_checked box30129_5_gram130_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
