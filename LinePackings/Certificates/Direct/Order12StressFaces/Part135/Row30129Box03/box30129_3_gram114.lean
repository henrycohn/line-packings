module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box03.Bounds

/-! # Gram checks for row 30129 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_3_gram114_run : box30129_3_gram0_right.bind (run row30129Orientation.signs 0 0x0) = box30129_3_gram0_right :=
  run_from_zero row30129Orientation.signs 0 box30129_3_gram0_right

private def box30129_3_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram0_right 0 0 4 5 (113378073571005) false).map Grid.toRows)
private def box30129_3_gram114_left : Option (Grid 12) := box30129_3_gram114_leftRows.map Grid.ofRows
private theorem box30129_3_gram114_left_eq : splitChild? row30129Orientation.signs box30129_3_gram0_right 0 0 4 5 (113378073571005) false = box30129_3_gram114_left := by decide +kernel

private def box30129_3_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram0_right 0 0 4 5 (113378073571005) true).map Grid.toRows)
private def box30129_3_gram114_right : Option (Grid 12) := box30129_3_gram114_rightRows.map Grid.ofRows
private theorem box30129_3_gram114_right_eq : splitChild? row30129Orientation.signs box30129_3_gram0_right 0 0 4 5 (113378073571005) true = box30129_3_gram114_right := by decide +kernel

private def box30129_3_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram114_left.bind (run row30129Orientation.signs 3 0xb49542959154))).map Grid.toRows)
private def box30129_3_gram115_run0 : Option (Grid 12) := box30129_3_gram115_run0Rows.map Grid.ofRows
private theorem box30129_3_gram115_run0_eq : (box30129_3_gram114_left.bind (run row30129Orientation.signs 3 0xb49542959154)) = box30129_3_gram115_run0 := by decide +kernel

private theorem box30129_3_gram115_run : box30129_3_gram114_left.bind (run row30129Orientation.signs 3 0xb49542959154) = box30129_3_gram115_run0 :=
  box30129_3_gram115_run0_eq

private def box30129_3_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram115_run0 0 0 2 8 (24689984003411) false).map Grid.toRows)
private def box30129_3_gram115_left : Option (Grid 12) := box30129_3_gram115_leftRows.map Grid.ofRows
private theorem box30129_3_gram115_left_eq : splitChild? row30129Orientation.signs box30129_3_gram115_run0 0 0 2 8 (24689984003411) false = box30129_3_gram115_left := by decide +kernel

private def box30129_3_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram115_run0 0 0 2 8 (24689984003411) true).map Grid.toRows)
private def box30129_3_gram115_right : Option (Grid 12) := box30129_3_gram115_rightRows.map Grid.ofRows
private theorem box30129_3_gram115_right_eq : splitChild? row30129Orientation.signs box30129_3_gram115_run0 0 0 2 8 (24689984003411) true = box30129_3_gram115_right := by decide +kernel

private def box30129_3_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram115_left.bind (run row30129Orientation.signs 1 0x9852))).map Grid.toRows)
private def box30129_3_gram116_run0 : Option (Grid 12) := box30129_3_gram116_run0Rows.map Grid.ofRows
private theorem box30129_3_gram116_run0_eq : (box30129_3_gram115_left.bind (run row30129Orientation.signs 1 0x9852)) = box30129_3_gram116_run0 := by decide +kernel

private theorem box30129_3_gram116_run : box30129_3_gram115_left.bind (run row30129Orientation.signs 1 0x9852) = box30129_3_gram116_run0 :=
  box30129_3_gram116_run0_eq

private def box30129_3_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram116_run0 0 0 5 8 (-80397301665817) false).map Grid.toRows)
private def box30129_3_gram116_left : Option (Grid 12) := box30129_3_gram116_leftRows.map Grid.ofRows
private theorem box30129_3_gram116_left_eq : splitChild? row30129Orientation.signs box30129_3_gram116_run0 0 0 5 8 (-80397301665817) false = box30129_3_gram116_left := by decide +kernel

private def box30129_3_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram116_run0 0 0 5 8 (-80397301665817) true).map Grid.toRows)
private def box30129_3_gram116_right : Option (Grid 12) := box30129_3_gram116_rightRows.map Grid.ofRows
private theorem box30129_3_gram116_right_eq : splitChild? row30129Orientation.signs box30129_3_gram116_run0 0 0 5 8 (-80397301665817) true = box30129_3_gram116_right := by decide +kernel

private def box30129_3_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram116_left.bind (run row30129Orientation.signs 25 0x42b882b5b285b2844251542185ba42b882b5ba852194b2845492425142b8b2852194549285ba42b8b4988295ba85b2859852))).map Grid.toRows)
private def box30129_3_gram117_run0 : Option (Grid 12) := box30129_3_gram117_run0Rows.map Grid.ofRows
private theorem box30129_3_gram117_run0_eq : (box30129_3_gram116_left.bind (run row30129Orientation.signs 25 0x42b882b5b285b2844251542185ba42b882b5ba852194b2845492425142b8b2852194549285ba42b8b4988295ba85b2859852)) = box30129_3_gram117_run0 := by decide +kernel

private theorem box30129_3_gram117_run : box30129_3_gram116_left.bind (run row30129Orientation.signs 25 0x42b882b5b285b2844251542185ba42b882b5ba852194b2845492425142b8b2852194549285ba42b8b4988295ba85b2859852) = box30129_3_gram117_run0 :=
  box30129_3_gram117_run0_eq

def box30129_3_gram117 : Tree 12 := .close 25 0x42b882b5b285b2844251542185ba42b882b5ba852194b2845492425142b8b2852194549285ba42b8b4988295ba85b2859852
private theorem box30129_3_gram117_checked : box30129_3_gram117.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram116_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram117_run (by decide +kernel)

private def box30129_3_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram116_right.bind (run row30129Orientation.signs 5 0x219442b8ba85b285a285))).map Grid.toRows)
private def box30129_3_gram118_run0 : Option (Grid 12) := box30129_3_gram118_run0Rows.map Grid.ofRows
private theorem box30129_3_gram118_run0_eq : (box30129_3_gram116_right.bind (run row30129Orientation.signs 5 0x219442b8ba85b285a285)) = box30129_3_gram118_run0 := by decide +kernel

private theorem box30129_3_gram118_run : box30129_3_gram116_right.bind (run row30129Orientation.signs 5 0x219442b8ba85b285a285) = box30129_3_gram118_run0 :=
  box30129_3_gram118_run0_eq

private def box30129_3_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram118_run0 0 0 4 5 (67434296973385) false).map Grid.toRows)
private def box30129_3_gram118_left : Option (Grid 12) := box30129_3_gram118_leftRows.map Grid.ofRows
private theorem box30129_3_gram118_left_eq : splitChild? row30129Orientation.signs box30129_3_gram118_run0 0 0 4 5 (67434296973385) false = box30129_3_gram118_left := by decide +kernel

private def box30129_3_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram118_run0 0 0 4 5 (67434296973385) true).map Grid.toRows)
private def box30129_3_gram118_right : Option (Grid 12) := box30129_3_gram118_rightRows.map Grid.ofRows
private theorem box30129_3_gram118_right_eq : splitChild? row30129Orientation.signs box30129_3_gram118_run0 0 0 4 5 (67434296973385) true = box30129_3_gram118_right := by decide +kernel

private def box30129_3_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram118_left.bind (run row30129Orientation.signs 12 0xb874b7548754854274b954b942b8b4954295b4857594b754))).map Grid.toRows)
private def box30129_3_gram119_run0 : Option (Grid 12) := box30129_3_gram119_run0Rows.map Grid.ofRows
private theorem box30129_3_gram119_run0_eq : (box30129_3_gram118_left.bind (run row30129Orientation.signs 12 0xb874b7548754854274b954b942b8b4954295b4857594b754)) = box30129_3_gram119_run0 := by decide +kernel

private theorem box30129_3_gram119_run : box30129_3_gram118_left.bind (run row30129Orientation.signs 12 0xb874b7548754854274b954b942b8b4954295b4857594b754) = box30129_3_gram119_run0 :=
  box30129_3_gram119_run0_eq

def box30129_3_gram119 : Tree 12 := .close 12 0xb874b7548754854274b954b942b8b4954295b4857594b754
private theorem box30129_3_gram119_checked : box30129_3_gram119.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram118_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram119_run (by decide +kernel)

private def box30129_3_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram118_right.bind (run row30129Orientation.signs 32 0x425154b954b842b8b498b29882b598b485b4b584b2849842425154b842b8b498b29821949842425154b842a8b4982198a2b581a4b28498424251a4b8b49821989842425142b8b498219898424251))).map Grid.toRows)
private def box30129_3_gram120_run0 : Option (Grid 12) := box30129_3_gram120_run0Rows.map Grid.ofRows
private theorem box30129_3_gram120_run0_eq : (box30129_3_gram118_right.bind (run row30129Orientation.signs 32 0x425154b954b842b8b498b29882b598b485b4b584b2849842425154b842b8b498b29821949842425154b842a8b4982198a2b581a4b28498424251a4b8b49821989842425142b8b498219898424251)) = box30129_3_gram120_run0 := by decide +kernel

private def box30129_3_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram120_run0.bind (run row30129Orientation.signs 7 0x425154b954b842b8b498b29882b5))).map Grid.toRows)
private def box30129_3_gram120_run32 : Option (Grid 12) := box30129_3_gram120_run32Rows.map Grid.ofRows
private theorem box30129_3_gram120_run32_eq : (box30129_3_gram120_run0.bind (run row30129Orientation.signs 7 0x425154b954b842b8b498b29882b5)) = box30129_3_gram120_run32 := by decide +kernel

private theorem box30129_3_gram120_run : box30129_3_gram118_right.bind (run row30129Orientation.signs 39 0x425154b954b842b8b498b29882b598b485b4b584b2849842425154b842b8b498b29821949842425154b842a8b4982198a2b581a4b28498424251a4b8b49821989842425142b8b498219898424251) = box30129_3_gram120_run32 :=
  run_from_eq row30129Orientation.signs 32 7 0x425154b954b842b8b498b29882b598b485b4b584b2849842425154b842b8b498b29821949842425154b842a8b4982198a2b581a4b28498424251a4b8b49821989842425142b8b498219898424251 box30129_3_gram120_run0_eq (box30129_3_gram120_run32_eq)

def box30129_3_gram120 : Tree 12 := .close 39 0x425154b954b842b8b498b29882b598b485b4b584b2849842425154b842b8b498b29821949842425154b842a8b4982198a2b581a4b28498424251a4b8b49821989842425142b8b498219898424251
private theorem box30129_3_gram120_checked : box30129_3_gram120.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram118_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram120_run (by decide +kernel)

def box30129_3_gram118 : Tree 12 := .split 5 0x219442b8ba85b285a285 4 5 (67434296973385) box30129_3_gram119 box30129_3_gram120
private theorem box30129_3_gram118_checked : box30129_3_gram118.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram116_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram118_run box30129_3_gram118_left_eq box30129_3_gram118_right_eq box30129_3_gram119_checked box30129_3_gram120_checked

def box30129_3_gram116 : Tree 12 := .split 1 0x9852 5 8 (-80397301665817) box30129_3_gram117 box30129_3_gram118
private theorem box30129_3_gram116_checked : box30129_3_gram116.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram115_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram116_run box30129_3_gram116_left_eq box30129_3_gram116_right_eq box30129_3_gram117_checked box30129_3_gram118_checked

private def box30129_3_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram115_right.bind (run row30129Orientation.signs 26 0x542142b954b8b49821b5b28585b29842b25142a821b5b285b19421948592b152a4b842b8b4982198b285819498b28592ba829852))).map Grid.toRows)
private def box30129_3_gram121_run0 : Option (Grid 12) := box30129_3_gram121_run0Rows.map Grid.ofRows
private theorem box30129_3_gram121_run0_eq : (box30129_3_gram115_right.bind (run row30129Orientation.signs 26 0x542142b954b8b49821b5b28585b29842b25142a821b5b285b19421948592b152a4b842b8b4982198b285819498b28592ba829852)) = box30129_3_gram121_run0 := by decide +kernel

private theorem box30129_3_gram121_run : box30129_3_gram115_right.bind (run row30129Orientation.signs 26 0x542142b954b8b49821b5b28585b29842b25142a821b5b285b19421948592b152a4b842b8b4982198b285819498b28592ba829852) = box30129_3_gram121_run0 :=
  box30129_3_gram121_run0_eq

def box30129_3_gram121 : Tree 12 := .close 26 0x542142b954b8b49821b5b28585b29842b25142a821b5b285b19421948592b152a4b842b8b4982198b285819498b28592ba829852
private theorem box30129_3_gram121_checked : box30129_3_gram121.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram115_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram121_run (by decide +kernel)

def box30129_3_gram115 : Tree 12 := .split 3 0xb49542959154 2 8 (24689984003411) box30129_3_gram116 box30129_3_gram121
private theorem box30129_3_gram115_checked : box30129_3_gram115.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram114_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram115_run box30129_3_gram115_left_eq box30129_3_gram115_right_eq box30129_3_gram116_checked box30129_3_gram121_checked

private def box30129_3_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram114_right.bind (run row30129Orientation.signs 3 0x42a881a4a451))).map Grid.toRows)
private def box30129_3_gram122_run0 : Option (Grid 12) := box30129_3_gram122_run0Rows.map Grid.ofRows
private theorem box30129_3_gram122_run0_eq : (box30129_3_gram114_right.bind (run row30129Orientation.signs 3 0x42a881a4a451)) = box30129_3_gram122_run0 := by decide +kernel

private theorem box30129_3_gram122_run : box30129_3_gram114_right.bind (run row30129Orientation.signs 3 0x42a881a4a451) = box30129_3_gram122_run0 :=
  box30129_3_gram122_run0_eq

private def box30129_3_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram122_run0 0 0 2 8 (24689984003411) false).map Grid.toRows)
private def box30129_3_gram122_left : Option (Grid 12) := box30129_3_gram122_leftRows.map Grid.ofRows
private theorem box30129_3_gram122_left_eq : splitChild? row30129Orientation.signs box30129_3_gram122_run0 0 0 2 8 (24689984003411) false = box30129_3_gram122_left := by decide +kernel

private def box30129_3_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram122_run0 0 0 2 8 (24689984003411) true).map Grid.toRows)
private def box30129_3_gram122_right : Option (Grid 12) := box30129_3_gram122_rightRows.map Grid.ofRows
private theorem box30129_3_gram122_right_eq : splitChild? row30129Orientation.signs box30129_3_gram122_run0 0 0 2 8 (24689984003411) true = box30129_3_gram122_right := by decide +kernel

private def box30129_3_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram122_left.bind (run row30129Orientation.signs 1 0x9852))).map Grid.toRows)
private def box30129_3_gram123_run0 : Option (Grid 12) := box30129_3_gram123_run0Rows.map Grid.ofRows
private theorem box30129_3_gram123_run0_eq : (box30129_3_gram122_left.bind (run row30129Orientation.signs 1 0x9852)) = box30129_3_gram123_run0 := by decide +kernel

private theorem box30129_3_gram123_run : box30129_3_gram122_left.bind (run row30129Orientation.signs 1 0x9852) = box30129_3_gram123_run0 :=
  box30129_3_gram123_run0_eq

private def box30129_3_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram123_run0 0 0 5 8 (-80397301665817) false).map Grid.toRows)
private def box30129_3_gram123_left : Option (Grid 12) := box30129_3_gram123_leftRows.map Grid.ofRows
private theorem box30129_3_gram123_left_eq : splitChild? row30129Orientation.signs box30129_3_gram123_run0 0 0 5 8 (-80397301665817) false = box30129_3_gram123_left := by decide +kernel

private def box30129_3_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram123_run0 0 0 5 8 (-80397301665817) true).map Grid.toRows)
private def box30129_3_gram123_right : Option (Grid 12) := box30129_3_gram123_rightRows.map Grid.ofRows
private theorem box30129_3_gram123_right_eq : splitChild? row30129Orientation.signs box30129_3_gram123_run0 0 0 5 8 (-80397301665817) true = box30129_3_gram123_right := by decide +kernel

private def box30129_3_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram123_left.bind (run row30129Orientation.signs 17 0x425142b8219882b5b285b2848254915454828542425154b82198b485428591859852))).map Grid.toRows)
private def box30129_3_gram124_run0 : Option (Grid 12) := box30129_3_gram124_run0Rows.map Grid.ofRows
private theorem box30129_3_gram124_run0_eq : (box30129_3_gram123_left.bind (run row30129Orientation.signs 17 0x425142b8219882b5b285b2848254915454828542425154b82198b485428591859852)) = box30129_3_gram124_run0 := by decide +kernel

private theorem box30129_3_gram124_run : box30129_3_gram123_left.bind (run row30129Orientation.signs 17 0x425142b8219882b5b285b2848254915454828542425154b82198b485428591859852) = box30129_3_gram124_run0 :=
  box30129_3_gram124_run0_eq

def box30129_3_gram124 : Tree 12 := .close 17 0x425142b8219882b5b285b2848254915454828542425154b82198b485428591859852
private theorem box30129_3_gram124_checked : box30129_3_gram124.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram123_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram124_run (by decide +kernel)

private def box30129_3_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram123_right.bind (run row30129Orientation.signs 1 0xb285))).map Grid.toRows)
private def box30129_3_gram125_run0 : Option (Grid 12) := box30129_3_gram125_run0Rows.map Grid.ofRows
private theorem box30129_3_gram125_run0_eq : (box30129_3_gram123_right.bind (run row30129Orientation.signs 1 0xb285)) = box30129_3_gram125_run0 := by decide +kernel

private theorem box30129_3_gram125_run : box30129_3_gram123_right.bind (run row30129Orientation.signs 1 0xb285) = box30129_3_gram125_run0 :=
  box30129_3_gram125_run0_eq

private def box30129_3_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram125_run0 0 0 4 5 (159321850168625) false).map Grid.toRows)
private def box30129_3_gram125_left : Option (Grid 12) := box30129_3_gram125_leftRows.map Grid.ofRows
private theorem box30129_3_gram125_left_eq : splitChild? row30129Orientation.signs box30129_3_gram125_run0 0 0 4 5 (159321850168625) false = box30129_3_gram125_left := by decide +kernel

private def box30129_3_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram125_run0 0 0 4 5 (159321850168625) true).map Grid.toRows)
private def box30129_3_gram125_right : Option (Grid 12) := box30129_3_gram125_rightRows.map Grid.ofRows
private theorem box30129_3_gram125_right_eq : splitChild? row30129Orientation.signs box30129_3_gram125_run0 0 0 4 5 (159321850168625) true = box30129_3_gram125_right := by decide +kernel

private def box30129_3_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram125_left.bind (run row30129Orientation.signs 3 0x425121989154))).map Grid.toRows)
private def box30129_3_gram126_run0 : Option (Grid 12) := box30129_3_gram126_run0Rows.map Grid.ofRows
private theorem box30129_3_gram126_run0_eq : (box30129_3_gram125_left.bind (run row30129Orientation.signs 3 0x425121989154)) = box30129_3_gram126_run0 := by decide +kernel

private theorem box30129_3_gram126_run : box30129_3_gram125_left.bind (run row30129Orientation.signs 3 0x425121989154) = box30129_3_gram126_run0 :=
  box30129_3_gram126_run0_eq

private def box30129_3_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram126_run0 0 0 2 8 (-13635951124865) false).map Grid.toRows)
private def box30129_3_gram126_left : Option (Grid 12) := box30129_3_gram126_leftRows.map Grid.ofRows
private theorem box30129_3_gram126_left_eq : splitChild? row30129Orientation.signs box30129_3_gram126_run0 0 0 2 8 (-13635951124865) false = box30129_3_gram126_left := by decide +kernel

private def box30129_3_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram126_run0 0 0 2 8 (-13635951124865) true).map Grid.toRows)
private def box30129_3_gram126_right : Option (Grid 12) := box30129_3_gram126_rightRows.map Grid.ofRows
private theorem box30129_3_gram126_right_eq : splitChild? row30129Orientation.signs box30129_3_gram126_run0 0 0 2 8 (-13635951124865) true = box30129_3_gram126_right := by decide +kernel

private def box30129_3_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram126_left.bind (run row30129Orientation.signs 10 0xb9849842425142b8b49821989842425121989852))).map Grid.toRows)
private def box30129_3_gram127_run0 : Option (Grid 12) := box30129_3_gram127_run0Rows.map Grid.ofRows
private theorem box30129_3_gram127_run0_eq : (box30129_3_gram126_left.bind (run row30129Orientation.signs 10 0xb9849842425142b8b49821989842425121989852)) = box30129_3_gram127_run0 := by decide +kernel

private theorem box30129_3_gram127_run : box30129_3_gram126_left.bind (run row30129Orientation.signs 10 0xb9849842425142b8b49821989842425121989852) = box30129_3_gram127_run0 :=
  box30129_3_gram127_run0_eq

def box30129_3_gram127 : Tree 12 := .close 10 0xb9849842425142b8b49821989842425121989852
private theorem box30129_3_gram127_checked : box30129_3_gram127.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram126_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram127_run (by decide +kernel)

private def box30129_3_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram126_right.bind (run row30129Orientation.signs 7 0xb284425142b8b4982198b2859842))).map Grid.toRows)
private def box30129_3_gram128_run0 : Option (Grid 12) := box30129_3_gram128_run0Rows.map Grid.ofRows
private theorem box30129_3_gram128_run0_eq : (box30129_3_gram126_right.bind (run row30129Orientation.signs 7 0xb284425142b8b4982198b2859842)) = box30129_3_gram128_run0 := by decide +kernel

private theorem box30129_3_gram128_run : box30129_3_gram126_right.bind (run row30129Orientation.signs 7 0xb284425142b8b4982198b2859842) = box30129_3_gram128_run0 :=
  box30129_3_gram128_run0_eq

def box30129_3_gram128 : Tree 12 := .close 7 0xb284425142b8b4982198b2859842
private theorem box30129_3_gram128_checked : box30129_3_gram128.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram126_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram128_run (by decide +kernel)

def box30129_3_gram126 : Tree 12 := .split 3 0x425121989154 2 8 (-13635951124865) box30129_3_gram127 box30129_3_gram128
private theorem box30129_3_gram126_checked : box30129_3_gram126.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram125_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram126_run box30129_3_gram126_left_eq box30129_3_gram126_right_eq box30129_3_gram127_checked box30129_3_gram128_checked

private def box30129_3_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram125_right.bind (run row30129Orientation.signs 7 0x2195b48587a475a481a49154a451))).map Grid.toRows)
private def box30129_3_gram129_run0 : Option (Grid 12) := box30129_3_gram129_run0Rows.map Grid.ofRows
private theorem box30129_3_gram129_run0_eq : (box30129_3_gram125_right.bind (run row30129Orientation.signs 7 0x2195b48587a475a481a49154a451)) = box30129_3_gram129_run0 := by decide +kernel

private theorem box30129_3_gram129_run : box30129_3_gram125_right.bind (run row30129Orientation.signs 7 0x2195b48587a475a481a49154a451) = box30129_3_gram129_run0 :=
  box30129_3_gram129_run0_eq

private def box30129_3_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram129_run0 0 0 2 8 (-13635951124865) false).map Grid.toRows)
private def box30129_3_gram129_left : Option (Grid 12) := box30129_3_gram129_leftRows.map Grid.ofRows
private theorem box30129_3_gram129_left_eq : splitChild? row30129Orientation.signs box30129_3_gram129_run0 0 0 2 8 (-13635951124865) false = box30129_3_gram129_left := by decide +kernel

private def box30129_3_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram129_run0 0 0 2 8 (-13635951124865) true).map Grid.toRows)
private def box30129_3_gram129_right : Option (Grid 12) := box30129_3_gram129_rightRows.map Grid.ofRows
private theorem box30129_3_gram129_right_eq : splitChild? row30129Orientation.signs box30129_3_gram129_run0 0 0 2 8 (-13635951124865) true = box30129_3_gram129_right := by decide +kernel

private theorem box30129_3_gram130_run : box30129_3_gram129_left.bind (run row30129Orientation.signs 0 0x0) = box30129_3_gram129_left :=
  run_from_zero row30129Orientation.signs 0 box30129_3_gram129_left

private def box30129_3_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram129_left 0 0 5 8 (-48612783411230) false).map Grid.toRows)
private def box30129_3_gram130_left : Option (Grid 12) := box30129_3_gram130_leftRows.map Grid.ofRows
private theorem box30129_3_gram130_left_eq : splitChild? row30129Orientation.signs box30129_3_gram129_left 0 0 5 8 (-48612783411230) false = box30129_3_gram130_left := by decide +kernel

private def box30129_3_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram129_left 0 0 5 8 (-48612783411230) true).map Grid.toRows)
private def box30129_3_gram130_right : Option (Grid 12) := box30129_3_gram130_rightRows.map Grid.ofRows
private theorem box30129_3_gram130_right_eq : splitChild? row30129Orientation.signs box30129_3_gram129_left 0 0 5 8 (-48612783411230) true = box30129_3_gram130_right := by decide +kernel

private def box30129_3_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram130_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_3_gram131_run0 : Option (Grid 12) := box30129_3_gram131_run0Rows.map Grid.ofRows
private theorem box30129_3_gram131_run0_eq : (box30129_3_gram130_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_3_gram131_run0 := by decide +kernel

private theorem box30129_3_gram131_run : box30129_3_gram130_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_3_gram131_run0 :=
  box30129_3_gram131_run0_eq

def box30129_3_gram131 : Tree 12 := .close 1 0x8054
private theorem box30129_3_gram131_checked : box30129_3_gram131.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram130_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram131_run (by decide +kernel)

private def box30129_3_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram130_right.bind (run row30129Orientation.signs 22 0x42b886b5b265658286b5658286b5658286b5658286b5658286b5658286b5658286b565b272a5b285a2857285))).map Grid.toRows)
private def box30129_3_gram132_run0 : Option (Grid 12) := box30129_3_gram132_run0Rows.map Grid.ofRows
private theorem box30129_3_gram132_run0_eq : (box30129_3_gram130_right.bind (run row30129Orientation.signs 22 0x42b886b5b265658286b5658286b5658286b5658286b5658286b5658286b5658286b565b272a5b285a2857285)) = box30129_3_gram132_run0 := by decide +kernel

private theorem box30129_3_gram132_run : box30129_3_gram130_right.bind (run row30129Orientation.signs 22 0x42b886b5b265658286b5658286b5658286b5658286b5658286b5658286b5658286b565b272a5b285a2857285) = box30129_3_gram132_run0 :=
  box30129_3_gram132_run0_eq

private def box30129_3_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram132_run0 0 0 4 5 (182293738467435) false).map Grid.toRows)
private def box30129_3_gram132_left : Option (Grid 12) := box30129_3_gram132_leftRows.map Grid.ofRows
private theorem box30129_3_gram132_left_eq : splitChild? row30129Orientation.signs box30129_3_gram132_run0 0 0 4 5 (182293738467435) false = box30129_3_gram132_left := by decide +kernel

private def box30129_3_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram132_run0 0 0 4 5 (182293738467435) true).map Grid.toRows)
private def box30129_3_gram132_right : Option (Grid 12) := box30129_3_gram132_rightRows.map Grid.ofRows
private theorem box30129_3_gram132_right_eq : splitChild? row30129Orientation.signs box30129_3_gram132_run0 0 0 4 5 (182293738467435) true = box30129_3_gram132_right := by decide +kernel

private def box30129_3_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram132_left.bind (run row30129Orientation.signs 23 0x2064605460734062605276427042645142514051502164b961986195768521852194915481929682615298424251))).map Grid.toRows)
private def box30129_3_gram133_run0 : Option (Grid 12) := box30129_3_gram133_run0Rows.map Grid.ofRows
private theorem box30129_3_gram133_run0_eq : (box30129_3_gram132_left.bind (run row30129Orientation.signs 23 0x2064605460734062605276427042645142514051502164b961986195768521852194915481929682615298424251)) = box30129_3_gram133_run0 := by decide +kernel

private theorem box30129_3_gram133_run : box30129_3_gram132_left.bind (run row30129Orientation.signs 23 0x2064605460734062605276427042645142514051502164b961986195768521852194915481929682615298424251) = box30129_3_gram133_run0 :=
  box30129_3_gram133_run0_eq

def box30129_3_gram133 : Tree 12 := .close 23 0x2064605460734062605276427042645142514051502164b961986195768521852194915481929682615298424251
private theorem box30129_3_gram133_checked : box30129_3_gram133.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram132_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram133_run (by decide +kernel)

private def box30129_3_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram132_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_3_gram134_run0 : Option (Grid 12) := box30129_3_gram134_run0Rows.map Grid.ofRows
private theorem box30129_3_gram134_run0_eq : (box30129_3_gram132_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_3_gram134_run0 := by decide +kernel

private theorem box30129_3_gram134_run : box30129_3_gram132_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_3_gram134_run0 :=
  box30129_3_gram134_run0_eq

def box30129_3_gram134 : Tree 12 := .close 1 0x8054
private theorem box30129_3_gram134_checked : box30129_3_gram134.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram132_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram134_run (by decide +kernel)

def box30129_3_gram132 : Tree 12 := .split 22 0x42b886b5b265658286b5658286b5658286b5658286b5658286b5658286b5658286b565b272a5b285a2857285 4 5 (182293738467435) box30129_3_gram133 box30129_3_gram134
private theorem box30129_3_gram132_checked : box30129_3_gram132.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram130_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram132_run box30129_3_gram132_left_eq box30129_3_gram132_right_eq box30129_3_gram133_checked box30129_3_gram134_checked

def box30129_3_gram130 : Tree 12 := .split 0 0x0 5 8 (-48612783411230) box30129_3_gram131 box30129_3_gram132
private theorem box30129_3_gram130_checked : box30129_3_gram130.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram129_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram130_run box30129_3_gram130_left_eq box30129_3_gram130_right_eq box30129_3_gram131_checked box30129_3_gram132_checked

private def box30129_3_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram129_right.bind (run row30129Orientation.signs 11 0x81428291429192814251984121984285819291829852))).map Grid.toRows)
private def box30129_3_gram135_run0 : Option (Grid 12) := box30129_3_gram135_run0Rows.map Grid.ofRows
private theorem box30129_3_gram135_run0_eq : (box30129_3_gram129_right.bind (run row30129Orientation.signs 11 0x81428291429192814251984121984285819291829852)) = box30129_3_gram135_run0 := by decide +kernel

private theorem box30129_3_gram135_run : box30129_3_gram129_right.bind (run row30129Orientation.signs 11 0x81428291429192814251984121984285819291829852) = box30129_3_gram135_run0 :=
  box30129_3_gram135_run0_eq

def box30129_3_gram135 : Tree 12 := .close 11 0x81428291429192814251984121984285819291829852
private theorem box30129_3_gram135_checked : box30129_3_gram135.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram129_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram135_run (by decide +kernel)

def box30129_3_gram129 : Tree 12 := .split 7 0x2195b48587a475a481a49154a451 2 8 (-13635951124865) box30129_3_gram130 box30129_3_gram135
private theorem box30129_3_gram129_checked : box30129_3_gram129.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram125_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram129_run box30129_3_gram129_left_eq box30129_3_gram129_right_eq box30129_3_gram130_checked box30129_3_gram135_checked

def box30129_3_gram125 : Tree 12 := .split 1 0xb285 4 5 (159321850168625) box30129_3_gram126 box30129_3_gram129
private theorem box30129_3_gram125_checked : box30129_3_gram125.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram123_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram125_run box30129_3_gram125_left_eq box30129_3_gram125_right_eq box30129_3_gram126_checked box30129_3_gram129_checked

def box30129_3_gram123 : Tree 12 := .split 1 0x9852 5 8 (-80397301665817) box30129_3_gram124 box30129_3_gram125
private theorem box30129_3_gram123_checked : box30129_3_gram123.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram122_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram123_run box30129_3_gram123_left_eq box30129_3_gram123_right_eq box30129_3_gram124_checked box30129_3_gram125_checked

private def box30129_3_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram122_right.bind (run row30129Orientation.signs 28 0xb184b15281528542b2514251542142b982b521b5b285b294b194219485929182b1529842425142b942a8b4982198b28598b2859291829852))).map Grid.toRows)
private def box30129_3_gram136_run0 : Option (Grid 12) := box30129_3_gram136_run0Rows.map Grid.ofRows
private theorem box30129_3_gram136_run0_eq : (box30129_3_gram122_right.bind (run row30129Orientation.signs 28 0xb184b15281528542b2514251542142b982b521b5b285b294b194219485929182b1529842425142b942a8b4982198b28598b2859291829852)) = box30129_3_gram136_run0 := by decide +kernel

private theorem box30129_3_gram136_run : box30129_3_gram122_right.bind (run row30129Orientation.signs 28 0xb184b15281528542b2514251542142b982b521b5b285b294b194219485929182b1529842425142b942a8b4982198b28598b2859291829852) = box30129_3_gram136_run0 :=
  box30129_3_gram136_run0_eq

def box30129_3_gram136 : Tree 12 := .close 28 0xb184b15281528542b2514251542142b982b521b5b285b294b194219485929182b1529842425142b942a8b4982198b28598b2859291829852
private theorem box30129_3_gram136_checked : box30129_3_gram136.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram122_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram136_run (by decide +kernel)

def box30129_3_gram122 : Tree 12 := .split 3 0x42a881a4a451 2 8 (24689984003411) box30129_3_gram123 box30129_3_gram136
private theorem box30129_3_gram122_checked : box30129_3_gram122.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram114_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram122_run box30129_3_gram122_left_eq box30129_3_gram122_right_eq box30129_3_gram123_checked box30129_3_gram136_checked

def box30129_3_gram114 : Tree 12 := .split 0 0x0 4 5 (113378073571005) box30129_3_gram115 box30129_3_gram122
theorem box30129_3_gram114_checked : box30129_3_gram114.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram114_run box30129_3_gram114_left_eq box30129_3_gram114_right_eq box30129_3_gram115_checked box30129_3_gram122_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
