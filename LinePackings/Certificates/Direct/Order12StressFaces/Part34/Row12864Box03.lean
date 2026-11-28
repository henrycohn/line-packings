module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12864 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12864_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12864Pattern row12864Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box12864_3_start : Option (Grid 12) := box12864_3_startRows.map Grid.ofRows
private theorem box12864_3_start_eq : (some (angleStart row12864Pattern row12864Cuts (204896190859312, 205265626766245))) = box12864_3_start := by decide +kernel

private def box12864_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_3_start.bind (run row12864Orientation.signs 17 0x72a12130321021303210213042baba75321075ba85b78295ba7563b4b17340312130))).map Grid.toRows)
private def box12864_3_gram0_run0 : Option (Grid 12) := box12864_3_gram0_run0Rows.map Grid.ofRows
private theorem box12864_3_gram0_run0_eq : (box12864_3_start.bind (run row12864Orientation.signs 17 0x72a12130321021303210213042baba75321075ba85b78295ba7563b4b17340312130)) = box12864_3_gram0_run0 := by decide +kernel

private theorem box12864_3_gram0_run : box12864_3_start.bind (run row12864Orientation.signs 17 0x72a12130321021303210213042baba75321075ba85b78295ba7563b4b17340312130) = box12864_3_gram0_run0 :=
  box12864_3_gram0_run0_eq

private def box12864_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_3_gram0_run0 0 0 4 6 (-111046945961444) false).map Grid.toRows)
private def box12864_3_gram0_left : Option (Grid 12) := box12864_3_gram0_leftRows.map Grid.ofRows
private theorem box12864_3_gram0_left_eq : splitChild? row12864Orientation.signs box12864_3_gram0_run0 0 0 4 6 (-111046945961444) false = box12864_3_gram0_left := by decide +kernel

private def box12864_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_3_gram0_run0 0 0 4 6 (-111046945961444) true).map Grid.toRows)
private def box12864_3_gram0_right : Option (Grid 12) := box12864_3_gram0_rightRows.map Grid.ofRows
private theorem box12864_3_gram0_right_eq : splitChild? row12864Orientation.signs box12864_3_gram0_run0 0 0 4 6 (-111046945961444) true = box12864_3_gram0_right := by decide +kernel

private def box12864_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_3_gram0_left.bind (run row12864Orientation.signs 2 0x63b465a4))).map Grid.toRows)
private def box12864_3_gram1_run0 : Option (Grid 12) := box12864_3_gram1_run0Rows.map Grid.ofRows
private theorem box12864_3_gram1_run0_eq : (box12864_3_gram0_left.bind (run row12864Orientation.signs 2 0x63b465a4)) = box12864_3_gram1_run0 := by decide +kernel

private theorem box12864_3_gram1_run : box12864_3_gram0_left.bind (run row12864Orientation.signs 2 0x63b465a4) = box12864_3_gram1_run0 :=
  box12864_3_gram1_run0_eq

private def box12864_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_3_gram1_run0 0 0 5 6 (77195144695123) false).map Grid.toRows)
private def box12864_3_gram1_left : Option (Grid 12) := box12864_3_gram1_leftRows.map Grid.ofRows
private theorem box12864_3_gram1_left_eq : splitChild? row12864Orientation.signs box12864_3_gram1_run0 0 0 5 6 (77195144695123) false = box12864_3_gram1_left := by decide +kernel

private def box12864_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_3_gram1_run0 0 0 5 6 (77195144695123) true).map Grid.toRows)
private def box12864_3_gram1_right : Option (Grid 12) := box12864_3_gram1_rightRows.map Grid.ofRows
private theorem box12864_3_gram1_right_eq : splitChild? row12864Orientation.signs box12864_3_gram1_run0 0 0 5 6 (77195144695123) true = box12864_3_gram1_right := by decide +kernel

private def box12864_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_3_gram1_left.bind (run row12864Orientation.signs 1 0xb265))).map Grid.toRows)
private def box12864_3_gram2_run0 : Option (Grid 12) := box12864_3_gram2_run0Rows.map Grid.ofRows
private theorem box12864_3_gram2_run0_eq : (box12864_3_gram1_left.bind (run row12864Orientation.signs 1 0xb265)) = box12864_3_gram2_run0 := by decide +kernel

private theorem box12864_3_gram2_run : box12864_3_gram1_left.bind (run row12864Orientation.signs 1 0xb265) = box12864_3_gram2_run0 :=
  box12864_3_gram2_run0_eq

private def box12864_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_3_gram2_run0 0 0 4 6 (-158156286363845) false).map Grid.toRows)
private def box12864_3_gram2_left : Option (Grid 12) := box12864_3_gram2_leftRows.map Grid.ofRows
private theorem box12864_3_gram2_left_eq : splitChild? row12864Orientation.signs box12864_3_gram2_run0 0 0 4 6 (-158156286363845) false = box12864_3_gram2_left := by decide +kernel

private def box12864_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_3_gram2_run0 0 0 4 6 (-158156286363845) true).map Grid.toRows)
private def box12864_3_gram2_right : Option (Grid 12) := box12864_3_gram2_rightRows.map Grid.ofRows
private theorem box12864_3_gram2_right_eq : splitChild? row12864Orientation.signs box12864_3_gram2_run0 0 0 4 6 (-158156286363845) true = box12864_3_gram2_right := by decide +kernel

private def box12864_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_3_gram2_left.bind (run row12864Orientation.signs 1 0xb264))).map Grid.toRows)
private def box12864_3_gram3_run0 : Option (Grid 12) := box12864_3_gram3_run0Rows.map Grid.ofRows
private theorem box12864_3_gram3_run0_eq : (box12864_3_gram2_left.bind (run row12864Orientation.signs 1 0xb264)) = box12864_3_gram3_run0 := by decide +kernel

private theorem box12864_3_gram3_run : box12864_3_gram2_left.bind (run row12864Orientation.signs 1 0xb264) = box12864_3_gram3_run0 :=
  box12864_3_gram3_run0_eq

def box12864_3_gram3 : Tree 12 := .close 1 0xb264
private theorem box12864_3_gram3_checked : box12864_3_gram3.checkToFrom row12864Orientation.signs (fun _ => false) box12864_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box12864_3_gram3_run (by decide +kernel)

private def box12864_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_3_gram2_right.bind (run row12864Orientation.signs 31 0xa452a291429142612130321061a921a961a791a6a29595a4a694a96461a2a671a921a6212130321021b661b4b164b1a291a2213032102176619491a2a964))).map Grid.toRows)
private def box12864_3_gram4_run0 : Option (Grid 12) := box12864_3_gram4_run0Rows.map Grid.ofRows
private theorem box12864_3_gram4_run0_eq : (box12864_3_gram2_right.bind (run row12864Orientation.signs 31 0xa452a291429142612130321061a921a961a791a6a29595a4a694a96461a2a671a921a6212130321021b661b4b164b1a291a2213032102176619491a2a964)) = box12864_3_gram4_run0 := by decide +kernel

private theorem box12864_3_gram4_run : box12864_3_gram2_right.bind (run row12864Orientation.signs 31 0xa452a291429142612130321061a921a961a791a6a29595a4a694a96461a2a671a921a6212130321021b661b4b164b1a291a2213032102176619491a2a964) = box12864_3_gram4_run0 :=
  box12864_3_gram4_run0_eq

def box12864_3_gram4 : Tree 12 := .close 31 0xa452a291429142612130321061a921a961a791a6a29595a4a694a96461a2a671a921a6212130321021b661b4b164b1a291a2213032102176619491a2a964
private theorem box12864_3_gram4_checked : box12864_3_gram4.checkToFrom row12864Orientation.signs (fun _ => false) box12864_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box12864_3_gram4_run (by decide +kernel)

def box12864_3_gram2 : Tree 12 := .split 1 0xb265 4 6 (-158156286363845) box12864_3_gram3 box12864_3_gram4
private theorem box12864_3_gram2_checked : box12864_3_gram2.checkToFrom row12864Orientation.signs (fun _ => false) box12864_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box12864_3_gram2_run box12864_3_gram2_left_eq box12864_3_gram2_right_eq box12864_3_gram3_checked box12864_3_gram4_checked

private def box12864_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_3_gram1_right.bind (run row12864Orientation.signs 31 0x216561945164517364536543536243212130321021a975a46194a9645364a654645391a25362324074a5426575a465a4a9645364a654403143b764957465))).map Grid.toRows)
private def box12864_3_gram5_run0 : Option (Grid 12) := box12864_3_gram5_run0Rows.map Grid.ofRows
private theorem box12864_3_gram5_run0_eq : (box12864_3_gram1_right.bind (run row12864Orientation.signs 31 0x216561945164517364536543536243212130321021a975a46194a9645364a654645391a25362324074a5426575a465a4a9645364a654403143b764957465)) = box12864_3_gram5_run0 := by decide +kernel

private theorem box12864_3_gram5_run : box12864_3_gram1_right.bind (run row12864Orientation.signs 31 0x216561945164517364536543536243212130321021a975a46194a9645364a654645391a25362324074a5426575a465a4a9645364a654403143b764957465) = box12864_3_gram5_run0 :=
  box12864_3_gram5_run0_eq

def box12864_3_gram5 : Tree 12 := .close 31 0x216561945164517364536543536243212130321021a975a46194a9645364a654645391a25362324074a5426575a465a4a9645364a654403143b764957465
private theorem box12864_3_gram5_checked : box12864_3_gram5.checkToFrom row12864Orientation.signs (fun _ => false) box12864_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box12864_3_gram5_run (by decide +kernel)

def box12864_3_gram1 : Tree 12 := .split 2 0x63b465a4 5 6 (77195144695123) box12864_3_gram2 box12864_3_gram5
private theorem box12864_3_gram1_checked : box12864_3_gram1.checkToFrom row12864Orientation.signs (fun _ => false) box12864_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box12864_3_gram1_run box12864_3_gram1_left_eq box12864_3_gram1_right_eq box12864_3_gram2_checked box12864_3_gram5_checked

private theorem box12864_3_gram6_run : box12864_3_gram0_right.bind (run row12864Orientation.signs 0 0x0) = box12864_3_gram0_right :=
  run_from_zero row12864Orientation.signs 0 box12864_3_gram0_right

private def box12864_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_3_gram0_right 0 0 5 6 (103844435703002) false).map Grid.toRows)
private def box12864_3_gram6_left : Option (Grid 12) := box12864_3_gram6_leftRows.map Grid.ofRows
private theorem box12864_3_gram6_left_eq : splitChild? row12864Orientation.signs box12864_3_gram0_right 0 0 5 6 (103844435703002) false = box12864_3_gram6_left := by decide +kernel

private def box12864_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_3_gram0_right 0 0 5 6 (103844435703002) true).map Grid.toRows)
private def box12864_3_gram6_right : Option (Grid 12) := box12864_3_gram6_rightRows.map Grid.ofRows
private theorem box12864_3_gram6_right_eq : splitChild? row12864Orientation.signs box12864_3_gram0_right 0 0 5 6 (103844435703002) true = box12864_3_gram6_right := by decide +kernel

private theorem box12864_3_gram7_run : box12864_3_gram6_left.bind (run row12864Orientation.signs 0 0x0) = box12864_3_gram6_left :=
  run_from_zero row12864Orientation.signs 0 box12864_3_gram6_left

private def box12864_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_3_gram6_left 0 0 4 6 (-63937605559043) false).map Grid.toRows)
private def box12864_3_gram7_left : Option (Grid 12) := box12864_3_gram7_leftRows.map Grid.ofRows
private theorem box12864_3_gram7_left_eq : splitChild? row12864Orientation.signs box12864_3_gram6_left 0 0 4 6 (-63937605559043) false = box12864_3_gram7_left := by decide +kernel

private def box12864_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_3_gram6_left 0 0 4 6 (-63937605559043) true).map Grid.toRows)
private def box12864_3_gram7_right : Option (Grid 12) := box12864_3_gram7_rightRows.map Grid.ofRows
private theorem box12864_3_gram7_right_eq : splitChild? row12864Orientation.signs box12864_3_gram6_left 0 0 4 6 (-63937605559043) true = box12864_3_gram7_right := by decide +kernel

private theorem box12864_3_gram8_run : box12864_3_gram7_left.bind (run row12864Orientation.signs 0 0x0) = box12864_3_gram7_left :=
  run_from_zero row12864Orientation.signs 0 box12864_3_gram7_left

private def box12864_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_3_gram7_left 0 0 5 6 (60336350429822) false).map Grid.toRows)
private def box12864_3_gram8_left : Option (Grid 12) := box12864_3_gram8_leftRows.map Grid.ofRows
private theorem box12864_3_gram8_left_eq : splitChild? row12864Orientation.signs box12864_3_gram7_left 0 0 5 6 (60336350429822) false = box12864_3_gram8_left := by decide +kernel

private def box12864_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_3_gram7_left 0 0 5 6 (60336350429822) true).map Grid.toRows)
private def box12864_3_gram8_right : Option (Grid 12) := box12864_3_gram8_rightRows.map Grid.ofRows
private theorem box12864_3_gram8_right_eq : splitChild? row12864Orientation.signs box12864_3_gram7_left 0 0 5 6 (60336350429822) true = box12864_3_gram8_right := by decide +kernel

private def box12864_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_3_gram8_left.bind (run row12864Orientation.signs 2 0xb652b265))).map Grid.toRows)
private def box12864_3_gram9_run0 : Option (Grid 12) := box12864_3_gram9_run0Rows.map Grid.ofRows
private theorem box12864_3_gram9_run0_eq : (box12864_3_gram8_left.bind (run row12864Orientation.signs 2 0xb652b265)) = box12864_3_gram9_run0 := by decide +kernel

private theorem box12864_3_gram9_run : box12864_3_gram8_left.bind (run row12864Orientation.signs 2 0xb652b265) = box12864_3_gram9_run0 :=
  box12864_3_gram9_run0_eq

def box12864_3_gram9 : Tree 12 := .close 2 0xb652b265
private theorem box12864_3_gram9_checked : box12864_3_gram9.checkToFrom row12864Orientation.signs (fun _ => false) box12864_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box12864_3_gram9_run (by decide +kernel)

private def box12864_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_3_gram8_right.bind (run row12864Orientation.signs 1 0x91a2))).map Grid.toRows)
private def box12864_3_gram10_run0 : Option (Grid 12) := box12864_3_gram10_run0Rows.map Grid.ofRows
private theorem box12864_3_gram10_run0_eq : (box12864_3_gram8_right.bind (run row12864Orientation.signs 1 0x91a2)) = box12864_3_gram10_run0 := by decide +kernel

private theorem box12864_3_gram10_run : box12864_3_gram8_right.bind (run row12864Orientation.signs 1 0x91a2) = box12864_3_gram10_run0 :=
  box12864_3_gram10_run0_eq

private def box12864_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_3_gram10_run0 0 0 4 6 (-87492275760244) false).map Grid.toRows)
private def box12864_3_gram10_left : Option (Grid 12) := box12864_3_gram10_leftRows.map Grid.ofRows
private theorem box12864_3_gram10_left_eq : splitChild? row12864Orientation.signs box12864_3_gram10_run0 0 0 4 6 (-87492275760244) false = box12864_3_gram10_left := by decide +kernel

private def box12864_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_3_gram10_run0 0 0 4 6 (-87492275760244) true).map Grid.toRows)
private def box12864_3_gram10_right : Option (Grid 12) := box12864_3_gram10_rightRows.map Grid.ofRows
private theorem box12864_3_gram10_right_eq : splitChild? row12864Orientation.signs box12864_3_gram10_run0 0 0 4 6 (-87492275760244) true = box12864_3_gram10_right := by decide +kernel

private def box12864_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_3_gram10_left.bind (run row12864Orientation.signs 19 0xa95292a1a2717261a9212130321021766194a96491a272a1a6712130321021a96194a964a654))).map Grid.toRows)
private def box12864_3_gram11_run0 : Option (Grid 12) := box12864_3_gram11_run0Rows.map Grid.ofRows
private theorem box12864_3_gram11_run0_eq : (box12864_3_gram10_left.bind (run row12864Orientation.signs 19 0xa95292a1a2717261a9212130321021766194a96491a272a1a6712130321021a96194a964a654)) = box12864_3_gram11_run0 := by decide +kernel

private theorem box12864_3_gram11_run : box12864_3_gram10_left.bind (run row12864Orientation.signs 19 0xa95292a1a2717261a9212130321021766194a96491a272a1a6712130321021a96194a964a654) = box12864_3_gram11_run0 :=
  box12864_3_gram11_run0_eq

def box12864_3_gram11 : Tree 12 := .close 19 0xa95292a1a2717261a9212130321021766194a96491a272a1a6712130321021a96194a964a654
private theorem box12864_3_gram11_checked : box12864_3_gram11.checkToFrom row12864Orientation.signs (fun _ => false) box12864_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box12864_3_gram11_run (by decide +kernel)

private def box12864_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_3_gram10_right.bind (run row12864Orientation.signs 18 0xa671a6212130321021a6a16461a26152a6712130321021766194516491a26194a964a654))).map Grid.toRows)
private def box12864_3_gram12_run0 : Option (Grid 12) := box12864_3_gram12_run0Rows.map Grid.ofRows
private theorem box12864_3_gram12_run0_eq : (box12864_3_gram10_right.bind (run row12864Orientation.signs 18 0xa671a6212130321021a6a16461a26152a6712130321021766194516491a26194a964a654)) = box12864_3_gram12_run0 := by decide +kernel

private theorem box12864_3_gram12_run : box12864_3_gram10_right.bind (run row12864Orientation.signs 18 0xa671a6212130321021a6a16461a26152a6712130321021766194516491a26194a964a654) = box12864_3_gram12_run0 :=
  box12864_3_gram12_run0_eq

def box12864_3_gram12 : Tree 12 := .close 18 0xa671a6212130321021a6a16461a26152a6712130321021766194516491a26194a964a654
private theorem box12864_3_gram12_checked : box12864_3_gram12.checkToFrom row12864Orientation.signs (fun _ => false) box12864_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box12864_3_gram12_run (by decide +kernel)

def box12864_3_gram10 : Tree 12 := .split 1 0x91a2 4 6 (-87492275760244) box12864_3_gram11 box12864_3_gram12
private theorem box12864_3_gram10_checked : box12864_3_gram10.checkToFrom row12864Orientation.signs (fun _ => false) box12864_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box12864_3_gram10_run box12864_3_gram10_left_eq box12864_3_gram10_right_eq box12864_3_gram11_checked box12864_3_gram12_checked

def box12864_3_gram8 : Tree 12 := .split 0 0x0 5 6 (60336350429822) box12864_3_gram9 box12864_3_gram10
private theorem box12864_3_gram8_checked : box12864_3_gram8.checkToFrom row12864Orientation.signs (fun _ => false) box12864_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box12864_3_gram8_run box12864_3_gram8_left_eq box12864_3_gram8_right_eq box12864_3_gram9_checked box12864_3_gram10_checked

private theorem box12864_3_gram13_run : box12864_3_gram7_right.bind (run row12864Orientation.signs 0 0x0) = box12864_3_gram7_right :=
  run_from_zero row12864Orientation.signs 0 box12864_3_gram7_right

private def box12864_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_3_gram7_right 0 0 5 6 (60336350429822) false).map Grid.toRows)
private def box12864_3_gram13_left : Option (Grid 12) := box12864_3_gram13_leftRows.map Grid.ofRows
private theorem box12864_3_gram13_left_eq : splitChild? row12864Orientation.signs box12864_3_gram7_right 0 0 5 6 (60336350429822) false = box12864_3_gram13_left := by decide +kernel

private def box12864_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_3_gram7_right 0 0 5 6 (60336350429822) true).map Grid.toRows)
private def box12864_3_gram13_right : Option (Grid 12) := box12864_3_gram13_rightRows.map Grid.ofRows
private theorem box12864_3_gram13_right_eq : splitChild? row12864Orientation.signs box12864_3_gram7_right 0 0 5 6 (60336350429822) true = box12864_3_gram13_right := by decide +kernel

private def box12864_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_3_gram13_left.bind (run row12864Orientation.signs 2 0xb652b265))).map Grid.toRows)
private def box12864_3_gram14_run0 : Option (Grid 12) := box12864_3_gram14_run0Rows.map Grid.ofRows
private theorem box12864_3_gram14_run0_eq : (box12864_3_gram13_left.bind (run row12864Orientation.signs 2 0xb652b265)) = box12864_3_gram14_run0 := by decide +kernel

private theorem box12864_3_gram14_run : box12864_3_gram13_left.bind (run row12864Orientation.signs 2 0xb652b265) = box12864_3_gram14_run0 :=
  box12864_3_gram14_run0_eq

def box12864_3_gram14 : Tree 12 := .close 2 0xb652b265
private theorem box12864_3_gram14_checked : box12864_3_gram14.checkToFrom row12864Orientation.signs (fun _ => false) box12864_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box12864_3_gram14_run (by decide +kernel)

private def box12864_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_3_gram13_right.bind (run row12864Orientation.signs 25 0x3241403121304320324140312130432032414031213043203241403121304320324140312130432032414031432042b6b265))).map Grid.toRows)
private def box12864_3_gram15_run0 : Option (Grid 12) := box12864_3_gram15_run0Rows.map Grid.ofRows
private theorem box12864_3_gram15_run0_eq : (box12864_3_gram13_right.bind (run row12864Orientation.signs 25 0x3241403121304320324140312130432032414031213043203241403121304320324140312130432032414031432042b6b265)) = box12864_3_gram15_run0 := by decide +kernel

private theorem box12864_3_gram15_run : box12864_3_gram13_right.bind (run row12864Orientation.signs 25 0x3241403121304320324140312130432032414031213043203241403121304320324140312130432032414031432042b6b265) = box12864_3_gram15_run0 :=
  box12864_3_gram15_run0_eq

private def box12864_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_3_gram15_run0 0 0 4 6 (-40382935357843) false).map Grid.toRows)
private def box12864_3_gram15_left : Option (Grid 12) := box12864_3_gram15_leftRows.map Grid.ofRows
private theorem box12864_3_gram15_left_eq : splitChild? row12864Orientation.signs box12864_3_gram15_run0 0 0 4 6 (-40382935357843) false = box12864_3_gram15_left := by decide +kernel

private def box12864_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_3_gram15_run0 0 0 4 6 (-40382935357843) true).map Grid.toRows)
private def box12864_3_gram15_right : Option (Grid 12) := box12864_3_gram15_rightRows.map Grid.ofRows
private theorem box12864_3_gram15_right_eq : splitChild? row12864Orientation.signs box12864_3_gram15_run0 0 0 4 6 (-40382935357843) true = box12864_3_gram15_right := by decide +kernel

private def box12864_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_3_gram15_left.bind (run row12864Orientation.signs 32 0x6154657251725162713275a172a172612130321071a621a665a451a4a1645164a6712130321061a72176a194619491a272a12130a964a67132412130612042656194a65491a232412130))).map Grid.toRows)
private def box12864_3_gram16_run0 : Option (Grid 12) := box12864_3_gram16_run0Rows.map Grid.ofRows
private theorem box12864_3_gram16_run0_eq : (box12864_3_gram15_left.bind (run row12864Orientation.signs 32 0x6154657251725162713275a172a172612130321071a621a665a451a4a1645164a6712130321061a72176a194619491a272a12130a964a67132412130612042656194a65491a232412130)) = box12864_3_gram16_run0 := by decide +kernel

private def box12864_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_3_gram16_run0.bind (run row12864Orientation.signs 5 0x61546572517251627132))).map Grid.toRows)
private def box12864_3_gram16_run32 : Option (Grid 12) := box12864_3_gram16_run32Rows.map Grid.ofRows
private theorem box12864_3_gram16_run32_eq : (box12864_3_gram16_run0.bind (run row12864Orientation.signs 5 0x61546572517251627132)) = box12864_3_gram16_run32 := by decide +kernel

private theorem box12864_3_gram16_run : box12864_3_gram15_left.bind (run row12864Orientation.signs 37 0x6154657251725162713275a172a172612130321071a621a665a451a4a1645164a6712130321061a72176a194619491a272a12130a964a67132412130612042656194a65491a232412130) = box12864_3_gram16_run32 :=
  run_from_eq row12864Orientation.signs 32 5 0x6154657251725162713275a172a172612130321071a621a665a451a4a1645164a6712130321061a72176a194619491a272a12130a964a67132412130612042656194a65491a232412130 box12864_3_gram16_run0_eq (box12864_3_gram16_run32_eq)

def box12864_3_gram16 : Tree 12 := .close 37 0x6154657251725162713275a172a172612130321071a621a665a451a4a1645164a6712130321061a72176a194619491a272a12130a964a67132412130612042656194a65491a232412130
private theorem box12864_3_gram16_checked : box12864_3_gram16.checkToFrom row12864Orientation.signs (fun _ => false) box12864_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box12864_3_gram16_run (by decide +kernel)

private def box12864_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_3_gram15_right.bind (run row12864Orientation.signs 32 0x75818571875185b0859090b8b098b9758175907597659065976487b36043b0627062506275a190519041604140314021b34021402130432063a79165b3645164516360435362b062506232414031a321402121402130432063a761a760436152603272a132414031a32121402130432063a732414031a3212130432074a6426595a46194b964a964a65491a23241403121304320))).map Grid.toRows)
private def box12864_3_gram17_run0 : Option (Grid 12) := box12864_3_gram17_run0Rows.map Grid.ofRows
private theorem box12864_3_gram17_run0_eq : (box12864_3_gram15_right.bind (run row12864Orientation.signs 32 0x75818571875185b0859090b8b098b9758175907597659065976487b36043b0627062506275a190519041604140314021b34021402130432063a79165b3645164516360435362b062506232414031a321402121402130432063a761a760436152603272a132414031a32121402130432063a732414031a3212130432074a6426595a46194b964a964a65491a23241403121304320)) = box12864_3_gram17_run0 := by decide +kernel

private def box12864_3_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_3_gram17_run0.bind (run row12864Orientation.signs 32 0x75818571875185b0859090b8b098b9758175907597659065976487b36043b0627062506275a190519041604140314021b34021402130432063a79165b3645164516360435362b062506232414031a32140212140))).map Grid.toRows)
private def box12864_3_gram17_run32 : Option (Grid 12) := box12864_3_gram17_run32Rows.map Grid.ofRows
private theorem box12864_3_gram17_run32_eq : (box12864_3_gram17_run0.bind (run row12864Orientation.signs 32 0x75818571875185b0859090b8b098b9758175907597659065976487b36043b0627062506275a190519041604140314021b34021402130432063a79165b3645164516360435362b062506232414031a32140212140)) = box12864_3_gram17_run32 := by decide +kernel

private def box12864_3_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_3_gram17_run32.bind (run row12864Orientation.signs 10 0x75818571875185b0859090b8b098b97581759075))).map Grid.toRows)
private def box12864_3_gram17_run64 : Option (Grid 12) := box12864_3_gram17_run64Rows.map Grid.ofRows
private theorem box12864_3_gram17_run64_eq : (box12864_3_gram17_run32.bind (run row12864Orientation.signs 10 0x75818571875185b0859090b8b098b97581759075)) = box12864_3_gram17_run64 := by decide +kernel

private theorem box12864_3_gram17_run : box12864_3_gram15_right.bind (run row12864Orientation.signs 74 0x75818571875185b0859090b8b098b9758175907597659065976487b36043b0627062506275a190519041604140314021b34021402130432063a79165b3645164516360435362b062506232414031a321402121402130432063a761a760436152603272a132414031a32121402130432063a732414031a3212130432074a6426595a46194b964a964a65491a23241403121304320) = box12864_3_gram17_run64 :=
  run_from_eq row12864Orientation.signs 32 42 0x75818571875185b0859090b8b098b9758175907597659065976487b36043b0627062506275a190519041604140314021b34021402130432063a79165b3645164516360435362b062506232414031a321402121402130432063a761a760436152603272a132414031a32121402130432063a732414031a3212130432074a6426595a46194b964a964a65491a23241403121304320 box12864_3_gram17_run0_eq (run_from_eq row12864Orientation.signs 32 10 0x75818571875185b0859090b8b098b9758175907597659065976487b36043b0627062506275a190519041604140314021b34021402130432063a79165b3645164516360435362b062506232414031a32140212140 box12864_3_gram17_run32_eq (box12864_3_gram17_run64_eq))

def box12864_3_gram17 : Tree 12 := .close 74 0x75818571875185b0859090b8b098b9758175907597659065976487b36043b0627062506275a190519041604140314021b34021402130432063a79165b3645164516360435362b062506232414031a321402121402130432063a761a760436152603272a132414031a32121402130432063a732414031a3212130432074a6426595a46194b964a964a65491a23241403121304320
private theorem box12864_3_gram17_checked : box12864_3_gram17.checkToFrom row12864Orientation.signs (fun _ => false) box12864_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box12864_3_gram17_run (by decide +kernel)

def box12864_3_gram15 : Tree 12 := .split 25 0x3241403121304320324140312130432032414031213043203241403121304320324140312130432032414031432042b6b265 4 6 (-40382935357843) box12864_3_gram16 box12864_3_gram17
private theorem box12864_3_gram15_checked : box12864_3_gram15.checkToFrom row12864Orientation.signs (fun _ => false) box12864_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box12864_3_gram15_run box12864_3_gram15_left_eq box12864_3_gram15_right_eq box12864_3_gram16_checked box12864_3_gram17_checked

def box12864_3_gram13 : Tree 12 := .split 0 0x0 5 6 (60336350429822) box12864_3_gram14 box12864_3_gram15
private theorem box12864_3_gram13_checked : box12864_3_gram13.checkToFrom row12864Orientation.signs (fun _ => false) box12864_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box12864_3_gram13_run box12864_3_gram13_left_eq box12864_3_gram13_right_eq box12864_3_gram14_checked box12864_3_gram15_checked

def box12864_3_gram7 : Tree 12 := .split 0 0x0 4 6 (-63937605559043) box12864_3_gram8 box12864_3_gram13
private theorem box12864_3_gram7_checked : box12864_3_gram7.checkToFrom row12864Orientation.signs (fun _ => false) box12864_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box12864_3_gram7_run box12864_3_gram7_left_eq box12864_3_gram7_right_eq box12864_3_gram8_checked box12864_3_gram13_checked

private def box12864_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_3_gram6_right.bind (run row12864Orientation.signs 1 0x6052))).map Grid.toRows)
private def box12864_3_gram18_run0 : Option (Grid 12) := box12864_3_gram18_run0Rows.map Grid.ofRows
private theorem box12864_3_gram18_run0_eq : (box12864_3_gram6_right.bind (run row12864Orientation.signs 1 0x6052)) = box12864_3_gram18_run0 := by decide +kernel

private theorem box12864_3_gram18_run : box12864_3_gram6_right.bind (run row12864Orientation.signs 1 0x6052) = box12864_3_gram18_run0 :=
  box12864_3_gram18_run0_eq

private def box12864_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_3_gram18_run0 0 0 4 6 (-63937605559043) false).map Grid.toRows)
private def box12864_3_gram18_left : Option (Grid 12) := box12864_3_gram18_leftRows.map Grid.ofRows
private theorem box12864_3_gram18_left_eq : splitChild? row12864Orientation.signs box12864_3_gram18_run0 0 0 4 6 (-63937605559043) false = box12864_3_gram18_left := by decide +kernel

private def box12864_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_3_gram18_run0 0 0 4 6 (-63937605559043) true).map Grid.toRows)
private def box12864_3_gram18_right : Option (Grid 12) := box12864_3_gram18_rightRows.map Grid.ofRows
private theorem box12864_3_gram18_right_eq : splitChild? row12864Orientation.signs box12864_3_gram18_run0 0 0 4 6 (-63937605559043) true = box12864_3_gram18_right := by decide +kernel

private def box12864_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_3_gram18_left.bind (run row12864Orientation.signs 25 0x6532321021a6635461a253626152a6712130321051b761946354b1a291a253622130321021a9b26563b465a4a9645364a654))).map Grid.toRows)
private def box12864_3_gram19_run0 : Option (Grid 12) := box12864_3_gram19_run0Rows.map Grid.ofRows
private theorem box12864_3_gram19_run0_eq : (box12864_3_gram18_left.bind (run row12864Orientation.signs 25 0x6532321021a6635461a253626152a6712130321051b761946354b1a291a253622130321021a9b26563b465a4a9645364a654)) = box12864_3_gram19_run0 := by decide +kernel

private theorem box12864_3_gram19_run : box12864_3_gram18_left.bind (run row12864Orientation.signs 25 0x6532321021a6635461a253626152a6712130321051b761946354b1a291a253622130321021a9b26563b465a4a9645364a654) = box12864_3_gram19_run0 :=
  box12864_3_gram19_run0_eq

def box12864_3_gram19 : Tree 12 := .close 25 0x6532321021a6635461a253626152a6712130321051b761946354b1a291a253622130321021a9b26563b465a4a9645364a654
private theorem box12864_3_gram19_checked : box12864_3_gram19.checkToFrom row12864Orientation.signs (fun _ => false) box12864_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box12864_3_gram19_run (by decide +kernel)

private def box12864_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_3_gram18_right.bind (run row12864Orientation.signs 3 0x817387b365a4))).map Grid.toRows)
private def box12864_3_gram20_run0 : Option (Grid 12) := box12864_3_gram20_run0Rows.map Grid.ofRows
private theorem box12864_3_gram20_run0_eq : (box12864_3_gram18_right.bind (run row12864Orientation.signs 3 0x817387b365a4)) = box12864_3_gram20_run0 := by decide +kernel

private theorem box12864_3_gram20_run : box12864_3_gram18_right.bind (run row12864Orientation.signs 3 0x817387b365a4) = box12864_3_gram20_run0 :=
  box12864_3_gram20_run0_eq

private def box12864_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_3_gram20_run0 0 0 5 6 (140038457971449) false).map Grid.toRows)
private def box12864_3_gram20_left : Option (Grid 12) := box12864_3_gram20_leftRows.map Grid.ofRows
private theorem box12864_3_gram20_left_eq : splitChild? row12864Orientation.signs box12864_3_gram20_run0 0 0 5 6 (140038457971449) false = box12864_3_gram20_left := by decide +kernel

private def box12864_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_3_gram20_run0 0 0 5 6 (140038457971449) true).map Grid.toRows)
private def box12864_3_gram20_right : Option (Grid 12) := box12864_3_gram20_rightRows.map Grid.ofRows
private theorem box12864_3_gram20_right_eq : splitChild? row12864Orientation.signs box12864_3_gram20_run0 0 0 5 6 (140038457971449) true = box12864_3_gram20_right := by decide +kernel

private def box12864_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_3_gram20_left.bind (run row12864Orientation.signs 3 0x51b7b1a2b265))).map Grid.toRows)
private def box12864_3_gram21_run0 : Option (Grid 12) := box12864_3_gram21_run0Rows.map Grid.ofRows
private theorem box12864_3_gram21_run0_eq : (box12864_3_gram20_left.bind (run row12864Orientation.signs 3 0x51b7b1a2b265)) = box12864_3_gram21_run0 := by decide +kernel

private theorem box12864_3_gram21_run : box12864_3_gram20_left.bind (run row12864Orientation.signs 3 0x51b7b1a2b265) = box12864_3_gram21_run0 :=
  box12864_3_gram21_run0_eq

private def box12864_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_3_gram21_run0 0 0 4 6 (-40382935357843) false).map Grid.toRows)
private def box12864_3_gram21_left : Option (Grid 12) := box12864_3_gram21_leftRows.map Grid.ofRows
private theorem box12864_3_gram21_left_eq : splitChild? row12864Orientation.signs box12864_3_gram21_run0 0 0 4 6 (-40382935357843) false = box12864_3_gram21_left := by decide +kernel

private def box12864_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_3_gram21_run0 0 0 4 6 (-40382935357843) true).map Grid.toRows)
private def box12864_3_gram21_right : Option (Grid 12) := box12864_3_gram21_rightRows.map Grid.ofRows
private theorem box12864_3_gram21_right_eq : splitChild? row12864Orientation.signs box12864_3_gram21_run0 0 0 4 6 (-40382935357843) true = box12864_3_gram21_right := by decide +kernel

private def box12864_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_3_gram21_left.bind (run row12864Orientation.signs 25 0x63a26372635272a1a6717261a621a3212130321021a6a16461a253626152a671213032102176619491a261b4a9645364a654))).map Grid.toRows)
private def box12864_3_gram22_run0 : Option (Grid 12) := box12864_3_gram22_run0Rows.map Grid.ofRows
private theorem box12864_3_gram22_run0_eq : (box12864_3_gram21_left.bind (run row12864Orientation.signs 25 0x63a26372635272a1a6717261a621a3212130321021a6a16461a253626152a671213032102176619491a261b4a9645364a654)) = box12864_3_gram22_run0 := by decide +kernel

private theorem box12864_3_gram22_run : box12864_3_gram21_left.bind (run row12864Orientation.signs 25 0x63a26372635272a1a6717261a621a3212130321021a6a16461a253626152a671213032102176619491a261b4a9645364a654) = box12864_3_gram22_run0 :=
  box12864_3_gram22_run0_eq

def box12864_3_gram22 : Tree 12 := .close 25 0x63a26372635272a1a6717261a621a3212130321021a6a16461a253626152a671213032102176619491a261b4a9645364a654
private theorem box12864_3_gram22_checked : box12864_3_gram22.checkToFrom row12864Orientation.signs (fun _ => false) box12864_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box12864_3_gram22_run (by decide +kernel)

private def box12864_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_3_gram21_right.bind (run row12864Orientation.signs 32 0x8075875375a185b0512085b68695b064857360435362b062506275a132412130432051b763956043b1a275625362324140314021213043206395536272a13241403121304320639553623241403121304320426532414031432042b65364))).map Grid.toRows)
private def box12864_3_gram23_run0 : Option (Grid 12) := box12864_3_gram23_run0Rows.map Grid.ofRows
private theorem box12864_3_gram23_run0_eq : (box12864_3_gram21_right.bind (run row12864Orientation.signs 32 0x8075875375a185b0512085b68695b064857360435362b062506275a132412130432051b763956043b1a275625362324140314021213043206395536272a13241403121304320639553623241403121304320426532414031432042b65364)) = box12864_3_gram23_run0 := by decide +kernel

private def box12864_3_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_3_gram23_run0.bind (run row12864Orientation.signs 15 0x8075875375a185b0512085b68695b064857360435362b062506275a13241))).map Grid.toRows)
private def box12864_3_gram23_run32 : Option (Grid 12) := box12864_3_gram23_run32Rows.map Grid.ofRows
private theorem box12864_3_gram23_run32_eq : (box12864_3_gram23_run0.bind (run row12864Orientation.signs 15 0x8075875375a185b0512085b68695b064857360435362b062506275a13241)) = box12864_3_gram23_run32 := by decide +kernel

private theorem box12864_3_gram23_run : box12864_3_gram21_right.bind (run row12864Orientation.signs 47 0x8075875375a185b0512085b68695b064857360435362b062506275a132412130432051b763956043b1a275625362324140314021213043206395536272a13241403121304320639553623241403121304320426532414031432042b65364) = box12864_3_gram23_run32 :=
  run_from_eq row12864Orientation.signs 32 15 0x8075875375a185b0512085b68695b064857360435362b062506275a132412130432051b763956043b1a275625362324140314021213043206395536272a13241403121304320639553623241403121304320426532414031432042b65364 box12864_3_gram23_run0_eq (box12864_3_gram23_run32_eq)

def box12864_3_gram23 : Tree 12 := .close 47 0x8075875375a185b0512085b68695b064857360435362b062506275a132412130432051b763956043b1a275625362324140314021213043206395536272a13241403121304320639553623241403121304320426532414031432042b65364
private theorem box12864_3_gram23_checked : box12864_3_gram23.checkToFrom row12864Orientation.signs (fun _ => false) box12864_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box12864_3_gram23_run (by decide +kernel)

def box12864_3_gram21 : Tree 12 := .split 3 0x51b7b1a2b265 4 6 (-40382935357843) box12864_3_gram22 box12864_3_gram23
private theorem box12864_3_gram21_checked : box12864_3_gram21.checkToFrom row12864Orientation.signs (fun _ => false) box12864_3_gram20_left = true :=
  Tree.checkToFrom_split_eq box12864_3_gram21_run box12864_3_gram21_left_eq box12864_3_gram21_right_eq box12864_3_gram22_checked box12864_3_gram23_checked

private def box12864_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_3_gram20_right.bind (run row12864Orientation.signs 24 0xb1838173b1a2b3929382b952b93282717280823021303210b3879387218782b6879672b5b2a58695ba759765b2657562))).map Grid.toRows)
private def box12864_3_gram24_run0 : Option (Grid 12) := box12864_3_gram24_run0Rows.map Grid.ofRows
private theorem box12864_3_gram24_run0_eq : (box12864_3_gram20_right.bind (run row12864Orientation.signs 24 0xb1838173b1a2b3929382b952b93282717280823021303210b3879387218782b6879672b5b2a58695ba759765b2657562)) = box12864_3_gram24_run0 := by decide +kernel

private theorem box12864_3_gram24_run : box12864_3_gram20_right.bind (run row12864Orientation.signs 24 0xb1838173b1a2b3929382b952b93282717280823021303210b3879387218782b6879672b5b2a58695ba759765b2657562) = box12864_3_gram24_run0 :=
  box12864_3_gram24_run0_eq

def box12864_3_gram24 : Tree 12 := .close 24 0xb1838173b1a2b3929382b952b93282717280823021303210b3879387218782b6879672b5b2a58695ba759765b2657562
private theorem box12864_3_gram24_checked : box12864_3_gram24.checkToFrom row12864Orientation.signs (fun _ => false) box12864_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box12864_3_gram24_run (by decide +kernel)

def box12864_3_gram20 : Tree 12 := .split 3 0x817387b365a4 5 6 (140038457971449) box12864_3_gram21 box12864_3_gram24
private theorem box12864_3_gram20_checked : box12864_3_gram20.checkToFrom row12864Orientation.signs (fun _ => false) box12864_3_gram18_right = true :=
  Tree.checkToFrom_split_eq box12864_3_gram20_run box12864_3_gram20_left_eq box12864_3_gram20_right_eq box12864_3_gram21_checked box12864_3_gram24_checked

def box12864_3_gram18 : Tree 12 := .split 1 0x6052 4 6 (-63937605559043) box12864_3_gram19 box12864_3_gram20
private theorem box12864_3_gram18_checked : box12864_3_gram18.checkToFrom row12864Orientation.signs (fun _ => false) box12864_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box12864_3_gram18_run box12864_3_gram18_left_eq box12864_3_gram18_right_eq box12864_3_gram19_checked box12864_3_gram20_checked

def box12864_3_gram6 : Tree 12 := .split 0 0x0 5 6 (103844435703002) box12864_3_gram7 box12864_3_gram18
private theorem box12864_3_gram6_checked : box12864_3_gram6.checkToFrom row12864Orientation.signs (fun _ => false) box12864_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box12864_3_gram6_run box12864_3_gram6_left_eq box12864_3_gram6_right_eq box12864_3_gram7_checked box12864_3_gram18_checked

def box12864_3_gram0 : Tree 12 := .split 17 0x72a12130321021303210213042baba75321075ba85b78295ba7563b4b17340312130 4 6 (-111046945961444) box12864_3_gram1 box12864_3_gram6
private theorem box12864_3_gram0_checked : box12864_3_gram0.checkToFrom row12864Orientation.signs (fun _ => false) box12864_3_start = true :=
  Tree.checkToFrom_split_eq box12864_3_gram0_run box12864_3_gram0_left_eq box12864_3_gram0_right_eq box12864_3_gram1_checked box12864_3_gram6_checked

def box12864_3 : CoherenceTree 12 := .box box12864_3_gram0

theorem box12864_3_checked : box12864_3.withAngles row12864Pattern row12864Orientation.signs row12864Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12864Pattern) (s := row12864Orientation.signs) (cuts := row12864Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box12864_3_gram0)
    box12864_3_start_eq box12864_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
