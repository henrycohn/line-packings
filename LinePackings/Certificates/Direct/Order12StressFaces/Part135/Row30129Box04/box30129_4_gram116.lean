module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box04.Bounds

/-! # Gram checks for row 30129 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_4_gram116_run : box30129_4_gram0_right.bind (run row30129Orientation.signs 0 0x0) = box30129_4_gram0_right :=
  run_from_zero row30129Orientation.signs 0 box30129_4_gram0_right

private def box30129_4_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram0_right 0 0 4 5 (114066519206825) false).map Grid.toRows)
private def box30129_4_gram116_left : Option (Grid 12) := box30129_4_gram116_leftRows.map Grid.ofRows
private theorem box30129_4_gram116_left_eq : splitChild? row30129Orientation.signs box30129_4_gram0_right 0 0 4 5 (114066519206825) false = box30129_4_gram116_left := by decide +kernel

private def box30129_4_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram0_right 0 0 4 5 (114066519206825) true).map Grid.toRows)
private def box30129_4_gram116_right : Option (Grid 12) := box30129_4_gram116_rightRows.map Grid.ofRows
private theorem box30129_4_gram116_right_eq : splitChild? row30129Orientation.signs box30129_4_gram0_right 0 0 4 5 (114066519206825) true = box30129_4_gram116_right := by decide +kernel

private def box30129_4_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram116_left.bind (run row30129Orientation.signs 3 0xb49542959154))).map Grid.toRows)
private def box30129_4_gram117_run0 : Option (Grid 12) := box30129_4_gram117_run0Rows.map Grid.ofRows
private theorem box30129_4_gram117_run0_eq : (box30129_4_gram116_left.bind (run row30129Orientation.signs 3 0xb49542959154)) = box30129_4_gram117_run0 := by decide +kernel

private theorem box30129_4_gram117_run : box30129_4_gram116_left.bind (run row30129Orientation.signs 3 0xb49542959154) = box30129_4_gram117_run0 :=
  box30129_4_gram117_run0_eq

private def box30129_4_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram117_run0 0 0 2 8 (22207506387292) false).map Grid.toRows)
private def box30129_4_gram117_left : Option (Grid 12) := box30129_4_gram117_leftRows.map Grid.ofRows
private theorem box30129_4_gram117_left_eq : splitChild? row30129Orientation.signs box30129_4_gram117_run0 0 0 2 8 (22207506387292) false = box30129_4_gram117_left := by decide +kernel

private def box30129_4_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram117_run0 0 0 2 8 (22207506387292) true).map Grid.toRows)
private def box30129_4_gram117_right : Option (Grid 12) := box30129_4_gram117_rightRows.map Grid.ofRows
private theorem box30129_4_gram117_right_eq : splitChild? row30129Orientation.signs box30129_4_gram117_run0 0 0 2 8 (22207506387292) true = box30129_4_gram117_right := by decide +kernel

private def box30129_4_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram117_left.bind (run row30129Orientation.signs 1 0x9852))).map Grid.toRows)
private def box30129_4_gram118_run0 : Option (Grid 12) := box30129_4_gram118_run0Rows.map Grid.ofRows
private theorem box30129_4_gram118_run0_eq : (box30129_4_gram117_left.bind (run row30129Orientation.signs 1 0x9852)) = box30129_4_gram118_run0 := by decide +kernel

private theorem box30129_4_gram118_run : box30129_4_gram117_left.bind (run row30129Orientation.signs 1 0x9852) = box30129_4_gram118_run0 :=
  box30129_4_gram118_run0_eq

private def box30129_4_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram118_run0 0 0 5 8 (-81027817457450) false).map Grid.toRows)
private def box30129_4_gram118_left : Option (Grid 12) := box30129_4_gram118_leftRows.map Grid.ofRows
private theorem box30129_4_gram118_left_eq : splitChild? row30129Orientation.signs box30129_4_gram118_run0 0 0 5 8 (-81027817457450) false = box30129_4_gram118_left := by decide +kernel

private def box30129_4_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram118_run0 0 0 5 8 (-81027817457450) true).map Grid.toRows)
private def box30129_4_gram118_right : Option (Grid 12) := box30129_4_gram118_rightRows.map Grid.ofRows
private theorem box30129_4_gram118_right_eq : splitChild? row30129Orientation.signs box30129_4_gram118_run0 0 0 5 8 (-81027817457450) true = box30129_4_gram118_right := by decide +kernel

private def box30129_4_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram118_left.bind (run row30129Orientation.signs 21 0x82b5b2844251542142b882b52194b2845492425142b8b2852194549285ba42b8b4988295ba85b2859852))).map Grid.toRows)
private def box30129_4_gram119_run0 : Option (Grid 12) := box30129_4_gram119_run0Rows.map Grid.ofRows
private theorem box30129_4_gram119_run0_eq : (box30129_4_gram118_left.bind (run row30129Orientation.signs 21 0x82b5b2844251542142b882b52194b2845492425142b8b2852194549285ba42b8b4988295ba85b2859852)) = box30129_4_gram119_run0 := by decide +kernel

private theorem box30129_4_gram119_run : box30129_4_gram118_left.bind (run row30129Orientation.signs 21 0x82b5b2844251542142b882b52194b2845492425142b8b2852194549285ba42b8b4988295ba85b2859852) = box30129_4_gram119_run0 :=
  box30129_4_gram119_run0_eq

def box30129_4_gram119 : Tree 12 := .close 21 0x82b5b2844251542142b882b52194b2845492425142b8b2852194549285ba42b8b4988295ba85b2859852
private theorem box30129_4_gram119_checked : box30129_4_gram119.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram118_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram119_run (by decide +kernel)

private def box30129_4_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram118_right.bind (run row30129Orientation.signs 5 0x219442b8ba85b285a285))).map Grid.toRows)
private def box30129_4_gram120_run0 : Option (Grid 12) := box30129_4_gram120_run0Rows.map Grid.ofRows
private theorem box30129_4_gram120_run0_eq : (box30129_4_gram118_right.bind (run row30129Orientation.signs 5 0x219442b8ba85b285a285)) = box30129_4_gram120_run0 := by decide +kernel

private theorem box30129_4_gram120_run : box30129_4_gram118_right.bind (run row30129Orientation.signs 5 0x219442b8ba85b285a285) = box30129_4_gram120_run0 :=
  box30129_4_gram120_run0_eq

private def box30129_4_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram120_run0 0 0 4 5 (68282247473649) false).map Grid.toRows)
private def box30129_4_gram120_left : Option (Grid 12) := box30129_4_gram120_leftRows.map Grid.ofRows
private theorem box30129_4_gram120_left_eq : splitChild? row30129Orientation.signs box30129_4_gram120_run0 0 0 4 5 (68282247473649) false = box30129_4_gram120_left := by decide +kernel

private def box30129_4_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram120_run0 0 0 4 5 (68282247473649) true).map Grid.toRows)
private def box30129_4_gram120_right : Option (Grid 12) := box30129_4_gram120_rightRows.map Grid.ofRows
private theorem box30129_4_gram120_right_eq : splitChild? row30129Orientation.signs box30129_4_gram120_run0 0 0 4 5 (68282247473649) true = box30129_4_gram120_right := by decide +kernel

private def box30129_4_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram120_left.bind (run row30129Orientation.signs 13 0xb874b7548754b482854274b954b942b8b4954295b4857594b754))).map Grid.toRows)
private def box30129_4_gram121_run0 : Option (Grid 12) := box30129_4_gram121_run0Rows.map Grid.ofRows
private theorem box30129_4_gram121_run0_eq : (box30129_4_gram120_left.bind (run row30129Orientation.signs 13 0xb874b7548754b482854274b954b942b8b4954295b4857594b754)) = box30129_4_gram121_run0 := by decide +kernel

private theorem box30129_4_gram121_run : box30129_4_gram120_left.bind (run row30129Orientation.signs 13 0xb874b7548754b482854274b954b942b8b4954295b4857594b754) = box30129_4_gram121_run0 :=
  box30129_4_gram121_run0_eq

def box30129_4_gram121 : Tree 12 := .close 13 0xb874b7548754b482854274b954b942b8b4954295b4857594b754
private theorem box30129_4_gram121_checked : box30129_4_gram121.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram120_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram121_run (by decide +kernel)

private def box30129_4_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram120_right.bind (run row30129Orientation.signs 32 0xb9849842425154b842b8b498b29882b598b4b2849842425154b842b8b498b29821949842425142a82198a2b581a4b28498424251a4b8b49821989842425142b8b498219881a4915498424251))).map Grid.toRows)
private def box30129_4_gram122_run0 : Option (Grid 12) := box30129_4_gram122_run0Rows.map Grid.ofRows
private theorem box30129_4_gram122_run0_eq : (box30129_4_gram120_right.bind (run row30129Orientation.signs 32 0xb9849842425154b842b8b498b29882b598b4b2849842425154b842b8b498b29821949842425142a82198a2b581a4b28498424251a4b8b49821989842425142b8b498219881a4915498424251)) = box30129_4_gram122_run0 := by decide +kernel

private def box30129_4_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram122_run0.bind (run row30129Orientation.signs 6 0xb9849842425154b842b8b498))).map Grid.toRows)
private def box30129_4_gram122_run32 : Option (Grid 12) := box30129_4_gram122_run32Rows.map Grid.ofRows
private theorem box30129_4_gram122_run32_eq : (box30129_4_gram122_run0.bind (run row30129Orientation.signs 6 0xb9849842425154b842b8b498)) = box30129_4_gram122_run32 := by decide +kernel

private theorem box30129_4_gram122_run : box30129_4_gram120_right.bind (run row30129Orientation.signs 38 0xb9849842425154b842b8b498b29882b598b4b2849842425154b842b8b498b29821949842425142a82198a2b581a4b28498424251a4b8b49821989842425142b8b498219881a4915498424251) = box30129_4_gram122_run32 :=
  run_from_eq row30129Orientation.signs 32 6 0xb9849842425154b842b8b498b29882b598b4b2849842425154b842b8b498b29821949842425142a82198a2b581a4b28498424251a4b8b49821989842425142b8b498219881a4915498424251 box30129_4_gram122_run0_eq (box30129_4_gram122_run32_eq)

def box30129_4_gram122 : Tree 12 := .close 38 0xb9849842425154b842b8b498b29882b598b4b2849842425154b842b8b498b29821949842425142a82198a2b581a4b28498424251a4b8b49821989842425142b8b498219881a4915498424251
private theorem box30129_4_gram122_checked : box30129_4_gram122.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram120_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram122_run (by decide +kernel)

def box30129_4_gram120 : Tree 12 := .split 5 0x219442b8ba85b285a285 4 5 (68282247473649) box30129_4_gram121 box30129_4_gram122
private theorem box30129_4_gram120_checked : box30129_4_gram120.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram118_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram120_run box30129_4_gram120_left_eq box30129_4_gram120_right_eq box30129_4_gram121_checked box30129_4_gram122_checked

def box30129_4_gram118 : Tree 12 := .split 1 0x9852 5 8 (-81027817457450) box30129_4_gram119 box30129_4_gram120
private theorem box30129_4_gram118_checked : box30129_4_gram118.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram117_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram118_run box30129_4_gram118_left_eq box30129_4_gram118_right_eq box30129_4_gram119_checked box30129_4_gram120_checked

private def box30129_4_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram117_right.bind (run row30129Orientation.signs 27 0x9284925498b25492b2514251542142b942a8b49821b5b285b19421948592b1529842a4b842b8b4982198b285819498b28592ba829852))).map Grid.toRows)
private def box30129_4_gram123_run0 : Option (Grid 12) := box30129_4_gram123_run0Rows.map Grid.ofRows
private theorem box30129_4_gram123_run0_eq : (box30129_4_gram117_right.bind (run row30129Orientation.signs 27 0x9284925498b25492b2514251542142b942a8b49821b5b285b19421948592b1529842a4b842b8b4982198b285819498b28592ba829852)) = box30129_4_gram123_run0 := by decide +kernel

private theorem box30129_4_gram123_run : box30129_4_gram117_right.bind (run row30129Orientation.signs 27 0x9284925498b25492b2514251542142b942a8b49821b5b285b19421948592b1529842a4b842b8b4982198b285819498b28592ba829852) = box30129_4_gram123_run0 :=
  box30129_4_gram123_run0_eq

def box30129_4_gram123 : Tree 12 := .close 27 0x9284925498b25492b2514251542142b942a8b49821b5b285b19421948592b1529842a4b842b8b4982198b285819498b28592ba829852
private theorem box30129_4_gram123_checked : box30129_4_gram123.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram117_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram123_run (by decide +kernel)

def box30129_4_gram117 : Tree 12 := .split 3 0xb49542959154 2 8 (22207506387292) box30129_4_gram118 box30129_4_gram123
private theorem box30129_4_gram117_checked : box30129_4_gram117.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram116_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram117_run box30129_4_gram117_left_eq box30129_4_gram117_right_eq box30129_4_gram118_checked box30129_4_gram123_checked

private def box30129_4_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram116_right.bind (run row30129Orientation.signs 4 0x42a8b48581a4a451))).map Grid.toRows)
private def box30129_4_gram124_run0 : Option (Grid 12) := box30129_4_gram124_run0Rows.map Grid.ofRows
private theorem box30129_4_gram124_run0_eq : (box30129_4_gram116_right.bind (run row30129Orientation.signs 4 0x42a8b48581a4a451)) = box30129_4_gram124_run0 := by decide +kernel

private theorem box30129_4_gram124_run : box30129_4_gram116_right.bind (run row30129Orientation.signs 4 0x42a8b48581a4a451) = box30129_4_gram124_run0 :=
  box30129_4_gram124_run0_eq

private def box30129_4_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram124_run0 0 0 2 8 (22207506387292) false).map Grid.toRows)
private def box30129_4_gram124_left : Option (Grid 12) := box30129_4_gram124_leftRows.map Grid.ofRows
private theorem box30129_4_gram124_left_eq : splitChild? row30129Orientation.signs box30129_4_gram124_run0 0 0 2 8 (22207506387292) false = box30129_4_gram124_left := by decide +kernel

private def box30129_4_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram124_run0 0 0 2 8 (22207506387292) true).map Grid.toRows)
private def box30129_4_gram124_right : Option (Grid 12) := box30129_4_gram124_rightRows.map Grid.ofRows
private theorem box30129_4_gram124_right_eq : splitChild? row30129Orientation.signs box30129_4_gram124_run0 0 0 2 8 (22207506387292) true = box30129_4_gram124_right := by decide +kernel

private def box30129_4_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram124_left.bind (run row30129Orientation.signs 1 0x9852))).map Grid.toRows)
private def box30129_4_gram125_run0 : Option (Grid 12) := box30129_4_gram125_run0Rows.map Grid.ofRows
private theorem box30129_4_gram125_run0_eq : (box30129_4_gram124_left.bind (run row30129Orientation.signs 1 0x9852)) = box30129_4_gram125_run0 := by decide +kernel

private theorem box30129_4_gram125_run : box30129_4_gram124_left.bind (run row30129Orientation.signs 1 0x9852) = box30129_4_gram125_run0 :=
  box30129_4_gram125_run0_eq

private def box30129_4_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram125_run0 0 0 5 8 (-81027817457450) false).map Grid.toRows)
private def box30129_4_gram125_left : Option (Grid 12) := box30129_4_gram125_leftRows.map Grid.ofRows
private theorem box30129_4_gram125_left_eq : splitChild? row30129Orientation.signs box30129_4_gram125_run0 0 0 5 8 (-81027817457450) false = box30129_4_gram125_left := by decide +kernel

private def box30129_4_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram125_run0 0 0 5 8 (-81027817457450) true).map Grid.toRows)
private def box30129_4_gram125_right : Option (Grid 12) := box30129_4_gram125_rightRows.map Grid.ofRows
private theorem box30129_4_gram125_right_eq : splitChild? row30129Orientation.signs box30129_4_gram125_run0 0 0 5 8 (-81027817457450) true = box30129_4_gram125_right := by decide +kernel

private def box30129_4_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram125_left.bind (run row30129Orientation.signs 16 0x425142b882b5b2852194b2848254915454828542425154b821a5b485a2854285))).map Grid.toRows)
private def box30129_4_gram126_run0 : Option (Grid 12) := box30129_4_gram126_run0Rows.map Grid.ofRows
private theorem box30129_4_gram126_run0_eq : (box30129_4_gram125_left.bind (run row30129Orientation.signs 16 0x425142b882b5b2852194b2848254915454828542425154b821a5b485a2854285)) = box30129_4_gram126_run0 := by decide +kernel

private theorem box30129_4_gram126_run : box30129_4_gram125_left.bind (run row30129Orientation.signs 16 0x425142b882b5b2852194b2848254915454828542425154b821a5b485a2854285) = box30129_4_gram126_run0 :=
  box30129_4_gram126_run0_eq

def box30129_4_gram126 : Tree 12 := .close 16 0x425142b882b5b2852194b2848254915454828542425154b821a5b485a2854285
private theorem box30129_4_gram126_checked : box30129_4_gram126.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram125_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram126_run (by decide +kernel)

private def box30129_4_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram125_right.bind (run row30129Orientation.signs 1 0xb285))).map Grid.toRows)
private def box30129_4_gram127_run0 : Option (Grid 12) := box30129_4_gram127_run0Rows.map Grid.ofRows
private theorem box30129_4_gram127_run0_eq : (box30129_4_gram125_right.bind (run row30129Orientation.signs 1 0xb285)) = box30129_4_gram127_run0 := by decide +kernel

private theorem box30129_4_gram127_run : box30129_4_gram125_right.bind (run row30129Orientation.signs 1 0xb285) = box30129_4_gram127_run0 :=
  box30129_4_gram127_run0_eq

private def box30129_4_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram127_run0 0 0 4 5 (159850790940001) false).map Grid.toRows)
private def box30129_4_gram127_left : Option (Grid 12) := box30129_4_gram127_leftRows.map Grid.ofRows
private theorem box30129_4_gram127_left_eq : splitChild? row30129Orientation.signs box30129_4_gram127_run0 0 0 4 5 (159850790940001) false = box30129_4_gram127_left := by decide +kernel

private def box30129_4_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram127_run0 0 0 4 5 (159850790940001) true).map Grid.toRows)
private def box30129_4_gram127_right : Option (Grid 12) := box30129_4_gram127_rightRows.map Grid.ofRows
private theorem box30129_4_gram127_right_eq : splitChild? row30129Orientation.signs box30129_4_gram127_run0 0 0 4 5 (159850790940001) true = box30129_4_gram127_right := by decide +kernel

private def box30129_4_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram127_left.bind (run row30129Orientation.signs 3 0x425121989154))).map Grid.toRows)
private def box30129_4_gram128_run0 : Option (Grid 12) := box30129_4_gram128_run0Rows.map Grid.ofRows
private theorem box30129_4_gram128_run0_eq : (box30129_4_gram127_left.bind (run row30129Orientation.signs 3 0x425121989154)) = box30129_4_gram128_run0 := by decide +kernel

private theorem box30129_4_gram128_run : box30129_4_gram127_left.bind (run row30129Orientation.signs 3 0x425121989154) = box30129_4_gram128_run0 :=
  box30129_4_gram128_run0_eq

private def box30129_4_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram128_run0 0 0 2 8 (-15766255122786) false).map Grid.toRows)
private def box30129_4_gram128_left : Option (Grid 12) := box30129_4_gram128_leftRows.map Grid.ofRows
private theorem box30129_4_gram128_left_eq : splitChild? row30129Orientation.signs box30129_4_gram128_run0 0 0 2 8 (-15766255122786) false = box30129_4_gram128_left := by decide +kernel

private def box30129_4_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram128_run0 0 0 2 8 (-15766255122786) true).map Grid.toRows)
private def box30129_4_gram128_right : Option (Grid 12) := box30129_4_gram128_rightRows.map Grid.ofRows
private theorem box30129_4_gram128_right_eq : splitChild? row30129Orientation.signs box30129_4_gram128_run0 0 0 2 8 (-15766255122786) true = box30129_4_gram128_right := by decide +kernel

private def box30129_4_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram128_left.bind (run row30129Orientation.signs 9 0xb9849842425121989842425142b821989852))).map Grid.toRows)
private def box30129_4_gram129_run0 : Option (Grid 12) := box30129_4_gram129_run0Rows.map Grid.ofRows
private theorem box30129_4_gram129_run0_eq : (box30129_4_gram128_left.bind (run row30129Orientation.signs 9 0xb9849842425121989842425142b821989852)) = box30129_4_gram129_run0 := by decide +kernel

private theorem box30129_4_gram129_run : box30129_4_gram128_left.bind (run row30129Orientation.signs 9 0xb9849842425121989842425142b821989852) = box30129_4_gram129_run0 :=
  box30129_4_gram129_run0_eq

def box30129_4_gram129 : Tree 12 := .close 9 0xb9849842425121989842425142b821989852
private theorem box30129_4_gram129_checked : box30129_4_gram129.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram128_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram129_run (by decide +kernel)

private def box30129_4_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram128_right.bind (run row30129Orientation.signs 7 0xb284425142b8b4982198b2859842))).map Grid.toRows)
private def box30129_4_gram130_run0 : Option (Grid 12) := box30129_4_gram130_run0Rows.map Grid.ofRows
private theorem box30129_4_gram130_run0_eq : (box30129_4_gram128_right.bind (run row30129Orientation.signs 7 0xb284425142b8b4982198b2859842)) = box30129_4_gram130_run0 := by decide +kernel

private theorem box30129_4_gram130_run : box30129_4_gram128_right.bind (run row30129Orientation.signs 7 0xb284425142b8b4982198b2859842) = box30129_4_gram130_run0 :=
  box30129_4_gram130_run0_eq

def box30129_4_gram130 : Tree 12 := .close 7 0xb284425142b8b4982198b2859842
private theorem box30129_4_gram130_checked : box30129_4_gram130.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram128_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram130_run (by decide +kernel)

def box30129_4_gram128 : Tree 12 := .split 3 0x425121989154 2 8 (-15766255122786) box30129_4_gram129 box30129_4_gram130
private theorem box30129_4_gram128_checked : box30129_4_gram128.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram127_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram128_run box30129_4_gram128_left_eq box30129_4_gram128_right_eq box30129_4_gram129_checked box30129_4_gram130_checked

private def box30129_4_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram127_right.bind (run row30129Orientation.signs 4 0x219581a49154a451))).map Grid.toRows)
private def box30129_4_gram131_run0 : Option (Grid 12) := box30129_4_gram131_run0Rows.map Grid.ofRows
private theorem box30129_4_gram131_run0_eq : (box30129_4_gram127_right.bind (run row30129Orientation.signs 4 0x219581a49154a451)) = box30129_4_gram131_run0 := by decide +kernel

private theorem box30129_4_gram131_run : box30129_4_gram127_right.bind (run row30129Orientation.signs 4 0x219581a49154a451) = box30129_4_gram131_run0 :=
  box30129_4_gram131_run0_eq

private def box30129_4_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram131_run0 0 0 2 8 (-15766255122786) false).map Grid.toRows)
private def box30129_4_gram131_left : Option (Grid 12) := box30129_4_gram131_leftRows.map Grid.ofRows
private theorem box30129_4_gram131_left_eq : splitChild? row30129Orientation.signs box30129_4_gram131_run0 0 0 2 8 (-15766255122786) false = box30129_4_gram131_left := by decide +kernel

private def box30129_4_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram131_run0 0 0 2 8 (-15766255122786) true).map Grid.toRows)
private def box30129_4_gram131_right : Option (Grid 12) := box30129_4_gram131_rightRows.map Grid.ofRows
private theorem box30129_4_gram131_right_eq : splitChild? row30129Orientation.signs box30129_4_gram131_run0 0 0 2 8 (-15766255122786) true = box30129_4_gram131_right := by decide +kernel

private theorem box30129_4_gram132_run : box30129_4_gram131_left.bind (run row30129Orientation.signs 0 0x0) = box30129_4_gram131_left :=
  run_from_zero row30129Orientation.signs 0 box30129_4_gram131_left

private def box30129_4_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram131_left 0 0 5 8 (-49466378692680) false).map Grid.toRows)
private def box30129_4_gram132_left : Option (Grid 12) := box30129_4_gram132_leftRows.map Grid.ofRows
private theorem box30129_4_gram132_left_eq : splitChild? row30129Orientation.signs box30129_4_gram131_left 0 0 5 8 (-49466378692680) false = box30129_4_gram132_left := by decide +kernel

private def box30129_4_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram131_left 0 0 5 8 (-49466378692680) true).map Grid.toRows)
private def box30129_4_gram132_right : Option (Grid 12) := box30129_4_gram132_rightRows.map Grid.ofRows
private theorem box30129_4_gram132_right_eq : splitChild? row30129Orientation.signs box30129_4_gram131_left 0 0 5 8 (-49466378692680) true = box30129_4_gram132_right := by decide +kernel

private def box30129_4_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram132_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_4_gram133_run0 : Option (Grid 12) := box30129_4_gram133_run0Rows.map Grid.ofRows
private theorem box30129_4_gram133_run0_eq : (box30129_4_gram132_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_4_gram133_run0 := by decide +kernel

private theorem box30129_4_gram133_run : box30129_4_gram132_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_4_gram133_run0 :=
  box30129_4_gram133_run0_eq

def box30129_4_gram133 : Tree 12 := .close 1 0x8054
private theorem box30129_4_gram133_checked : box30129_4_gram133.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram132_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram133_run (by decide +kernel)

private def box30129_4_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram132_right.bind (run row30129Orientation.signs 2 0xb2854285))).map Grid.toRows)
private def box30129_4_gram134_run0 : Option (Grid 12) := box30129_4_gram134_run0Rows.map Grid.ofRows
private theorem box30129_4_gram134_run0_eq : (box30129_4_gram132_right.bind (run row30129Orientation.signs 2 0xb2854285)) = box30129_4_gram134_run0 := by decide +kernel

private theorem box30129_4_gram134_run : box30129_4_gram132_right.bind (run row30129Orientation.signs 2 0xb2854285) = box30129_4_gram134_run0 :=
  box30129_4_gram134_run0_eq

private def box30129_4_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram134_run0 0 0 4 5 (182742926806589) false).map Grid.toRows)
private def box30129_4_gram134_left : Option (Grid 12) := box30129_4_gram134_leftRows.map Grid.ofRows
private theorem box30129_4_gram134_left_eq : splitChild? row30129Orientation.signs box30129_4_gram134_run0 0 0 4 5 (182742926806589) false = box30129_4_gram134_left := by decide +kernel

private def box30129_4_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram134_run0 0 0 4 5 (182742926806589) true).map Grid.toRows)
private def box30129_4_gram134_right : Option (Grid 12) := box30129_4_gram134_rightRows.map Grid.ofRows
private theorem box30129_4_gram134_right_eq : splitChild? row30129Orientation.signs box30129_4_gram134_run0 0 0 4 5 (182742926806589) true = box30129_4_gram134_right := by decide +kernel

private def box30129_4_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram134_left.bind (run row30129Orientation.signs 9 0xb984b48298424251b4982198915498424251))).map Grid.toRows)
private def box30129_4_gram135_run0 : Option (Grid 12) := box30129_4_gram135_run0Rows.map Grid.ofRows
private theorem box30129_4_gram135_run0_eq : (box30129_4_gram134_left.bind (run row30129Orientation.signs 9 0xb984b48298424251b4982198915498424251)) = box30129_4_gram135_run0 := by decide +kernel

private theorem box30129_4_gram135_run : box30129_4_gram134_left.bind (run row30129Orientation.signs 9 0xb984b48298424251b4982198915498424251) = box30129_4_gram135_run0 :=
  box30129_4_gram135_run0_eq

def box30129_4_gram135 : Tree 12 := .close 9 0xb984b48298424251b4982198915498424251
private theorem box30129_4_gram135_checked : box30129_4_gram135.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram134_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram135_run (by decide +kernel)

private def box30129_4_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram134_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_4_gram136_run0 : Option (Grid 12) := box30129_4_gram136_run0Rows.map Grid.ofRows
private theorem box30129_4_gram136_run0_eq : (box30129_4_gram134_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_4_gram136_run0 := by decide +kernel

private theorem box30129_4_gram136_run : box30129_4_gram134_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_4_gram136_run0 :=
  box30129_4_gram136_run0_eq

def box30129_4_gram136 : Tree 12 := .close 1 0x8054
private theorem box30129_4_gram136_checked : box30129_4_gram136.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram134_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram136_run (by decide +kernel)

def box30129_4_gram134 : Tree 12 := .split 2 0xb2854285 4 5 (182742926806589) box30129_4_gram135 box30129_4_gram136
private theorem box30129_4_gram134_checked : box30129_4_gram134.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram132_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram134_run box30129_4_gram134_left_eq box30129_4_gram134_right_eq box30129_4_gram135_checked box30129_4_gram136_checked

def box30129_4_gram132 : Tree 12 := .split 0 0x0 5 8 (-49466378692680) box30129_4_gram133 box30129_4_gram134
private theorem box30129_4_gram132_checked : box30129_4_gram132.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram131_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram132_run box30129_4_gram132_left_eq box30129_4_gram132_right_eq box30129_4_gram133_checked box30129_4_gram134_checked

private def box30129_4_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram131_right.bind (run row30129Orientation.signs 6 0x519491829842425121984285))).map Grid.toRows)
private def box30129_4_gram137_run0 : Option (Grid 12) := box30129_4_gram137_run0Rows.map Grid.ofRows
private theorem box30129_4_gram137_run0_eq : (box30129_4_gram131_right.bind (run row30129Orientation.signs 6 0x519491829842425121984285)) = box30129_4_gram137_run0 := by decide +kernel

private theorem box30129_4_gram137_run : box30129_4_gram131_right.bind (run row30129Orientation.signs 6 0x519491829842425121984285) = box30129_4_gram137_run0 :=
  box30129_4_gram137_run0_eq

def box30129_4_gram137 : Tree 12 := .close 6 0x519491829842425121984285
private theorem box30129_4_gram137_checked : box30129_4_gram137.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram131_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram137_run (by decide +kernel)

def box30129_4_gram131 : Tree 12 := .split 4 0x219581a49154a451 2 8 (-15766255122786) box30129_4_gram132 box30129_4_gram137
private theorem box30129_4_gram131_checked : box30129_4_gram131.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram127_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram131_run box30129_4_gram131_left_eq box30129_4_gram131_right_eq box30129_4_gram132_checked box30129_4_gram137_checked

def box30129_4_gram127 : Tree 12 := .split 1 0xb285 4 5 (159850790940001) box30129_4_gram128 box30129_4_gram131
private theorem box30129_4_gram127_checked : box30129_4_gram127.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram125_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram127_run box30129_4_gram127_left_eq box30129_4_gram127_right_eq box30129_4_gram128_checked box30129_4_gram131_checked

def box30129_4_gram125 : Tree 12 := .split 1 0x9852 5 8 (-81027817457450) box30129_4_gram126 box30129_4_gram127
private theorem box30129_4_gram125_checked : box30129_4_gram125.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram124_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram125_run box30129_4_gram125_left_eq box30129_4_gram125_right_eq box30129_4_gram126_checked box30129_4_gram127_checked

private def box30129_4_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram124_right.bind (run row30129Orientation.signs 20 0x9284825498b2b2514251542121b5b19421949182b1529842425142b942a8b4982198b28585929852))).map Grid.toRows)
private def box30129_4_gram138_run0 : Option (Grid 12) := box30129_4_gram138_run0Rows.map Grid.ofRows
private theorem box30129_4_gram138_run0_eq : (box30129_4_gram124_right.bind (run row30129Orientation.signs 20 0x9284825498b2b2514251542121b5b19421949182b1529842425142b942a8b4982198b28585929852)) = box30129_4_gram138_run0 := by decide +kernel

private theorem box30129_4_gram138_run : box30129_4_gram124_right.bind (run row30129Orientation.signs 20 0x9284825498b2b2514251542121b5b19421949182b1529842425142b942a8b4982198b28585929852) = box30129_4_gram138_run0 :=
  box30129_4_gram138_run0_eq

def box30129_4_gram138 : Tree 12 := .close 20 0x9284825498b2b2514251542121b5b19421949182b1529842425142b942a8b4982198b28585929852
private theorem box30129_4_gram138_checked : box30129_4_gram138.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram124_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram138_run (by decide +kernel)

def box30129_4_gram124 : Tree 12 := .split 4 0x42a8b48581a4a451 2 8 (22207506387292) box30129_4_gram125 box30129_4_gram138
private theorem box30129_4_gram124_checked : box30129_4_gram124.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram116_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram124_run box30129_4_gram124_left_eq box30129_4_gram124_right_eq box30129_4_gram125_checked box30129_4_gram138_checked

def box30129_4_gram116 : Tree 12 := .split 0 0x0 4 5 (114066519206825) box30129_4_gram117 box30129_4_gram124
theorem box30129_4_gram116_checked : box30129_4_gram116.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram116_run box30129_4_gram116_left_eq box30129_4_gram116_right_eq box30129_4_gram117_checked box30129_4_gram124_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
