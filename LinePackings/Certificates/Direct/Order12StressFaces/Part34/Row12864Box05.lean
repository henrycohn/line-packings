module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12864 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12864_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12864Pattern row12864Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box12864_5_start : Option (Grid 12) := box12864_5_startRows.map Grid.ofRows
private theorem box12864_5_start_eq : (some (angleStart row12864Pattern row12864Cuts (205635062673177, 206004498580110))) = box12864_5_start := by decide +kernel

private def box12864_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_5_start.bind (run row12864Orientation.signs 16 0x74a5ba7591a22130321075ba40312130321085b78295ba7563b4b17321303210))).map Grid.toRows)
private def box12864_5_gram0_run0 : Option (Grid 12) := box12864_5_gram0_run0Rows.map Grid.ofRows
private theorem box12864_5_gram0_run0_eq : (box12864_5_start.bind (run row12864Orientation.signs 16 0x74a5ba7591a22130321075ba40312130321085b78295ba7563b4b17321303210)) = box12864_5_gram0_run0 := by decide +kernel

private theorem box12864_5_gram0_run : box12864_5_start.bind (run row12864Orientation.signs 16 0x74a5ba7591a22130321075ba40312130321085b78295ba7563b4b17321303210) = box12864_5_gram0_run0 :=
  box12864_5_gram0_run0_eq

private def box12864_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_5_gram0_run0 0 0 4 6 (-112494026408898) false).map Grid.toRows)
private def box12864_5_gram0_left : Option (Grid 12) := box12864_5_gram0_leftRows.map Grid.ofRows
private theorem box12864_5_gram0_left_eq : splitChild? row12864Orientation.signs box12864_5_gram0_run0 0 0 4 6 (-112494026408898) false = box12864_5_gram0_left := by decide +kernel

private def box12864_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_5_gram0_run0 0 0 4 6 (-112494026408898) true).map Grid.toRows)
private def box12864_5_gram0_right : Option (Grid 12) := box12864_5_gram0_rightRows.map Grid.ofRows
private theorem box12864_5_gram0_right_eq : splitChild? row12864Orientation.signs box12864_5_gram0_run0 0 0 4 6 (-112494026408898) true = box12864_5_gram0_right := by decide +kernel

private def box12864_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_5_gram0_left.bind (run row12864Orientation.signs 5 0x403143b774b663b465a4))).map Grid.toRows)
private def box12864_5_gram1_run0 : Option (Grid 12) := box12864_5_gram1_run0Rows.map Grid.ofRows
private theorem box12864_5_gram1_run0_eq : (box12864_5_gram0_left.bind (run row12864Orientation.signs 5 0x403143b774b663b465a4)) = box12864_5_gram1_run0 := by decide +kernel

private theorem box12864_5_gram1_run : box12864_5_gram0_left.bind (run row12864Orientation.signs 5 0x403143b774b663b465a4) = box12864_5_gram1_run0 :=
  box12864_5_gram1_run0_eq

private def box12864_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_5_gram1_run0 0 0 5 6 (76875330906064) false).map Grid.toRows)
private def box12864_5_gram1_left : Option (Grid 12) := box12864_5_gram1_leftRows.map Grid.ofRows
private theorem box12864_5_gram1_left_eq : splitChild? row12864Orientation.signs box12864_5_gram1_run0 0 0 5 6 (76875330906064) false = box12864_5_gram1_left := by decide +kernel

private def box12864_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_5_gram1_run0 0 0 5 6 (76875330906064) true).map Grid.toRows)
private def box12864_5_gram1_right : Option (Grid 12) := box12864_5_gram1_rightRows.map Grid.ofRows
private theorem box12864_5_gram1_right_eq : splitChild? row12864Orientation.signs box12864_5_gram1_run0 0 0 5 6 (76875330906064) true = box12864_5_gram1_right := by decide +kernel

private def box12864_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_5_gram1_left.bind (run row12864Orientation.signs 3 0xb1a265b2b265))).map Grid.toRows)
private def box12864_5_gram2_run0 : Option (Grid 12) := box12864_5_gram2_run0Rows.map Grid.ofRows
private theorem box12864_5_gram2_run0_eq : (box12864_5_gram1_left.bind (run row12864Orientation.signs 3 0xb1a265b2b265)) = box12864_5_gram2_run0 := by decide +kernel

private theorem box12864_5_gram2_run : box12864_5_gram1_left.bind (run row12864Orientation.signs 3 0xb1a265b2b265) = box12864_5_gram2_run0 :=
  box12864_5_gram2_run0_eq

private def box12864_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_5_gram2_run0 0 0 4 6 (-159249262494504) false).map Grid.toRows)
private def box12864_5_gram2_left : Option (Grid 12) := box12864_5_gram2_leftRows.map Grid.ofRows
private theorem box12864_5_gram2_left_eq : splitChild? row12864Orientation.signs box12864_5_gram2_run0 0 0 4 6 (-159249262494504) false = box12864_5_gram2_left := by decide +kernel

private def box12864_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_5_gram2_run0 0 0 4 6 (-159249262494504) true).map Grid.toRows)
private def box12864_5_gram2_right : Option (Grid 12) := box12864_5_gram2_rightRows.map Grid.ofRows
private theorem box12864_5_gram2_right_eq : splitChild? row12864Orientation.signs box12864_5_gram2_run0 0 0 4 6 (-159249262494504) true = box12864_5_gram2_right := by decide +kernel

private def box12864_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_5_gram2_left.bind (run row12864Orientation.signs 1 0xb264))).map Grid.toRows)
private def box12864_5_gram3_run0 : Option (Grid 12) := box12864_5_gram3_run0Rows.map Grid.ofRows
private theorem box12864_5_gram3_run0_eq : (box12864_5_gram2_left.bind (run row12864Orientation.signs 1 0xb264)) = box12864_5_gram3_run0 := by decide +kernel

private theorem box12864_5_gram3_run : box12864_5_gram2_left.bind (run row12864Orientation.signs 1 0xb264) = box12864_5_gram3_run0 :=
  box12864_5_gram3_run0_eq

def box12864_5_gram3 : Tree 12 := .close 1 0xb264
private theorem box12864_5_gram3_checked : box12864_5_gram3.checkToFrom row12864Orientation.signs (fun _ => false) box12864_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box12864_5_gram3_run (by decide +kernel)

private def box12864_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_5_gram2_right.bind (run row12864Orientation.signs 27 0xa17661b4a694a192b162a9212130321021b661b4a964b16491a2b162a671a6212130321021a96194a96491a2a67161b46194a964a654))).map Grid.toRows)
private def box12864_5_gram4_run0 : Option (Grid 12) := box12864_5_gram4_run0Rows.map Grid.ofRows
private theorem box12864_5_gram4_run0_eq : (box12864_5_gram2_right.bind (run row12864Orientation.signs 27 0xa17661b4a694a192b162a9212130321021b661b4a964b16491a2b162a671a6212130321021a96194a96491a2a67161b46194a964a654)) = box12864_5_gram4_run0 := by decide +kernel

private theorem box12864_5_gram4_run : box12864_5_gram2_right.bind (run row12864Orientation.signs 27 0xa17661b4a694a192b162a9212130321021b661b4a964b16491a2b162a671a6212130321021a96194a96491a2a67161b46194a964a654) = box12864_5_gram4_run0 :=
  box12864_5_gram4_run0_eq

def box12864_5_gram4 : Tree 12 := .close 27 0xa17661b4a694a192b162a9212130321021b661b4a964b16491a2b162a671a6212130321021a96194a96491a2a67161b46194a964a654
private theorem box12864_5_gram4_checked : box12864_5_gram4.checkToFrom row12864Orientation.signs (fun _ => false) box12864_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box12864_5_gram4_run (by decide +kernel)

def box12864_5_gram2 : Tree 12 := .split 3 0xb1a265b2b265 4 6 (-159249262494504) box12864_5_gram3 box12864_5_gram4
private theorem box12864_5_gram2_checked : box12864_5_gram2.checkToFrom row12864Orientation.signs (fun _ => false) box12864_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box12864_5_gram2_run box12864_5_gram2_left_eq box12864_5_gram2_right_eq box12864_5_gram3_checked box12864_5_gram4_checked

private def box12864_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_5_gram1_right.bind (run row12864Orientation.signs 25 0x2176726575a461946453654391a2536272a143212130321021a974a575a4a9645364a65464535362324043b7746542655364))).map Grid.toRows)
private def box12864_5_gram5_run0 : Option (Grid 12) := box12864_5_gram5_run0Rows.map Grid.ofRows
private theorem box12864_5_gram5_run0_eq : (box12864_5_gram1_right.bind (run row12864Orientation.signs 25 0x2176726575a461946453654391a2536272a143212130321021a974a575a4a9645364a65464535362324043b7746542655364)) = box12864_5_gram5_run0 := by decide +kernel

private theorem box12864_5_gram5_run : box12864_5_gram1_right.bind (run row12864Orientation.signs 25 0x2176726575a461946453654391a2536272a143212130321021a974a575a4a9645364a65464535362324043b7746542655364) = box12864_5_gram5_run0 :=
  box12864_5_gram5_run0_eq

def box12864_5_gram5 : Tree 12 := .close 25 0x2176726575a461946453654391a2536272a143212130321021a974a575a4a9645364a65464535362324043b7746542655364
private theorem box12864_5_gram5_checked : box12864_5_gram5.checkToFrom row12864Orientation.signs (fun _ => false) box12864_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box12864_5_gram5_run (by decide +kernel)

def box12864_5_gram1 : Tree 12 := .split 5 0x403143b774b663b465a4 5 6 (76875330906064) box12864_5_gram2 box12864_5_gram5
private theorem box12864_5_gram1_checked : box12864_5_gram1.checkToFrom row12864Orientation.signs (fun _ => false) box12864_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box12864_5_gram1_run box12864_5_gram1_left_eq box12864_5_gram1_right_eq box12864_5_gram2_checked box12864_5_gram5_checked

private theorem box12864_5_gram6_run : box12864_5_gram0_right.bind (run row12864Orientation.signs 0 0x0) = box12864_5_gram0_right :=
  run_from_zero row12864Orientation.signs 0 box12864_5_gram0_right

private def box12864_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_5_gram0_right 0 0 5 6 (103536750626720) false).map Grid.toRows)
private def box12864_5_gram6_left : Option (Grid 12) := box12864_5_gram6_leftRows.map Grid.ofRows
private theorem box12864_5_gram6_left_eq : splitChild? row12864Orientation.signs box12864_5_gram0_right 0 0 5 6 (103536750626720) false = box12864_5_gram6_left := by decide +kernel

private def box12864_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_5_gram0_right 0 0 5 6 (103536750626720) true).map Grid.toRows)
private def box12864_5_gram6_right : Option (Grid 12) := box12864_5_gram6_rightRows.map Grid.ofRows
private theorem box12864_5_gram6_right_eq : splitChild? row12864Orientation.signs box12864_5_gram0_right 0 0 5 6 (103536750626720) true = box12864_5_gram6_right := by decide +kernel

private theorem box12864_5_gram7_run : box12864_5_gram6_left.bind (run row12864Orientation.signs 0 0x0) = box12864_5_gram6_left :=
  run_from_zero row12864Orientation.signs 0 box12864_5_gram6_left

private def box12864_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_5_gram6_left 0 0 4 6 (-65738790323292) false).map Grid.toRows)
private def box12864_5_gram7_left : Option (Grid 12) := box12864_5_gram7_leftRows.map Grid.ofRows
private theorem box12864_5_gram7_left_eq : splitChild? row12864Orientation.signs box12864_5_gram6_left 0 0 4 6 (-65738790323292) false = box12864_5_gram7_left := by decide +kernel

private def box12864_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_5_gram6_left 0 0 4 6 (-65738790323292) true).map Grid.toRows)
private def box12864_5_gram7_right : Option (Grid 12) := box12864_5_gram7_rightRows.map Grid.ofRows
private theorem box12864_5_gram7_right_eq : splitChild? row12864Orientation.signs box12864_5_gram6_left 0 0 4 6 (-65738790323292) true = box12864_5_gram7_right := by decide +kernel

private theorem box12864_5_gram8_run : box12864_5_gram7_left.bind (run row12864Orientation.signs 0 0x0) = box12864_5_gram7_left :=
  run_from_zero row12864Orientation.signs 0 box12864_5_gram7_left

private def box12864_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_5_gram7_left 0 0 5 6 (61260152432203) false).map Grid.toRows)
private def box12864_5_gram8_left : Option (Grid 12) := box12864_5_gram8_leftRows.map Grid.ofRows
private theorem box12864_5_gram8_left_eq : splitChild? row12864Orientation.signs box12864_5_gram7_left 0 0 5 6 (61260152432203) false = box12864_5_gram8_left := by decide +kernel

private def box12864_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_5_gram7_left 0 0 5 6 (61260152432203) true).map Grid.toRows)
private def box12864_5_gram8_right : Option (Grid 12) := box12864_5_gram8_rightRows.map Grid.ofRows
private theorem box12864_5_gram8_right_eq : splitChild? row12864Orientation.signs box12864_5_gram7_left 0 0 5 6 (61260152432203) true = box12864_5_gram8_right := by decide +kernel

private def box12864_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_5_gram8_left.bind (run row12864Orientation.signs 2 0xb652b265))).map Grid.toRows)
private def box12864_5_gram9_run0 : Option (Grid 12) := box12864_5_gram9_run0Rows.map Grid.ofRows
private theorem box12864_5_gram9_run0_eq : (box12864_5_gram8_left.bind (run row12864Orientation.signs 2 0xb652b265)) = box12864_5_gram9_run0 := by decide +kernel

private theorem box12864_5_gram9_run : box12864_5_gram8_left.bind (run row12864Orientation.signs 2 0xb652b265) = box12864_5_gram9_run0 :=
  box12864_5_gram9_run0_eq

def box12864_5_gram9 : Tree 12 := .close 2 0xb652b265
private theorem box12864_5_gram9_checked : box12864_5_gram9.checkToFrom row12864Orientation.signs (fun _ => false) box12864_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box12864_5_gram9_run (by decide +kernel)

private def box12864_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_5_gram8_right.bind (run row12864Orientation.signs 4 0x91a2b265a964a654))).map Grid.toRows)
private def box12864_5_gram10_run0 : Option (Grid 12) := box12864_5_gram10_run0Rows.map Grid.ofRows
private theorem box12864_5_gram10_run0_eq : (box12864_5_gram8_right.bind (run row12864Orientation.signs 4 0x91a2b265a964a654)) = box12864_5_gram10_run0 := by decide +kernel

private theorem box12864_5_gram10_run : box12864_5_gram8_right.bind (run row12864Orientation.signs 4 0x91a2b265a964a654) = box12864_5_gram10_run0 :=
  box12864_5_gram10_run0_eq

private def box12864_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_5_gram10_run0 0 0 4 6 (-89116408366095) false).map Grid.toRows)
private def box12864_5_gram10_left : Option (Grid 12) := box12864_5_gram10_leftRows.map Grid.ofRows
private theorem box12864_5_gram10_left_eq : splitChild? row12864Orientation.signs box12864_5_gram10_run0 0 0 4 6 (-89116408366095) false = box12864_5_gram10_left := by decide +kernel

private def box12864_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_5_gram10_run0 0 0 4 6 (-89116408366095) true).map Grid.toRows)
private def box12864_5_gram10_right : Option (Grid 12) := box12864_5_gram10_rightRows.map Grid.ofRows
private theorem box12864_5_gram10_right_eq : splitChild? row12864Orientation.signs box12864_5_gram10_run0 0 0 4 6 (-89116408366095) true = box12864_5_gram10_right := by decide +kernel

private def box12864_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_5_gram10_left.bind (run row12864Orientation.signs 31 0x51a45164516361a26372a1725362a16272a1a671a27172612130321021a961b46194a964b1a291a272a1a671a9212130321021a963b461b46194a964a654))).map Grid.toRows)
private def box12864_5_gram11_run0 : Option (Grid 12) := box12864_5_gram11_run0Rows.map Grid.ofRows
private theorem box12864_5_gram11_run0_eq : (box12864_5_gram10_left.bind (run row12864Orientation.signs 31 0x51a45164516361a26372a1725362a16272a1a671a27172612130321021a961b46194a964b1a291a272a1a671a9212130321021a963b461b46194a964a654)) = box12864_5_gram11_run0 := by decide +kernel

private theorem box12864_5_gram11_run : box12864_5_gram10_left.bind (run row12864Orientation.signs 31 0x51a45164516361a26372a1725362a16272a1a671a27172612130321021a961b46194a964b1a291a272a1a671a9212130321021a963b461b46194a964a654) = box12864_5_gram11_run0 :=
  box12864_5_gram11_run0_eq

def box12864_5_gram11 : Tree 12 := .close 31 0x51a45164516361a26372a1725362a16272a1a671a27172612130321021a961b46194a964b1a291a272a1a671a9212130321021a963b461b46194a964a654
private theorem box12864_5_gram11_checked : box12864_5_gram11.checkToFrom row12864Orientation.signs (fun _ => false) box12864_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box12864_5_gram11_run (by decide +kernel)

private def box12864_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_5_gram10_right.bind (run row12864Orientation.signs 20 0x4196916461a2a162a6712130321021a6a16461a261522130321021a9a964a671619491a2a964a654))).map Grid.toRows)
private def box12864_5_gram12_run0 : Option (Grid 12) := box12864_5_gram12_run0Rows.map Grid.ofRows
private theorem box12864_5_gram12_run0_eq : (box12864_5_gram10_right.bind (run row12864Orientation.signs 20 0x4196916461a2a162a6712130321021a6a16461a261522130321021a9a964a671619491a2a964a654)) = box12864_5_gram12_run0 := by decide +kernel

private theorem box12864_5_gram12_run : box12864_5_gram10_right.bind (run row12864Orientation.signs 20 0x4196916461a2a162a6712130321021a6a16461a261522130321021a9a964a671619491a2a964a654) = box12864_5_gram12_run0 :=
  box12864_5_gram12_run0_eq

def box12864_5_gram12 : Tree 12 := .close 20 0x4196916461a2a162a6712130321021a6a16461a261522130321021a9a964a671619491a2a964a654
private theorem box12864_5_gram12_checked : box12864_5_gram12.checkToFrom row12864Orientation.signs (fun _ => false) box12864_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box12864_5_gram12_run (by decide +kernel)

def box12864_5_gram10 : Tree 12 := .split 4 0x91a2b265a964a654 4 6 (-89116408366095) box12864_5_gram11 box12864_5_gram12
private theorem box12864_5_gram10_checked : box12864_5_gram10.checkToFrom row12864Orientation.signs (fun _ => false) box12864_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box12864_5_gram10_run box12864_5_gram10_left_eq box12864_5_gram10_right_eq box12864_5_gram11_checked box12864_5_gram12_checked

def box12864_5_gram8 : Tree 12 := .split 0 0x0 5 6 (61260152432203) box12864_5_gram9 box12864_5_gram10
private theorem box12864_5_gram8_checked : box12864_5_gram8.checkToFrom row12864Orientation.signs (fun _ => false) box12864_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box12864_5_gram8_run box12864_5_gram8_left_eq box12864_5_gram8_right_eq box12864_5_gram9_checked box12864_5_gram10_checked

private theorem box12864_5_gram13_run : box12864_5_gram7_right.bind (run row12864Orientation.signs 0 0x0) = box12864_5_gram7_right :=
  run_from_zero row12864Orientation.signs 0 box12864_5_gram7_right

private def box12864_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_5_gram7_right 0 0 5 6 (61260152432203) false).map Grid.toRows)
private def box12864_5_gram13_left : Option (Grid 12) := box12864_5_gram13_leftRows.map Grid.ofRows
private theorem box12864_5_gram13_left_eq : splitChild? row12864Orientation.signs box12864_5_gram7_right 0 0 5 6 (61260152432203) false = box12864_5_gram13_left := by decide +kernel

private def box12864_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_5_gram7_right 0 0 5 6 (61260152432203) true).map Grid.toRows)
private def box12864_5_gram13_right : Option (Grid 12) := box12864_5_gram13_rightRows.map Grid.ofRows
private theorem box12864_5_gram13_right_eq : splitChild? row12864Orientation.signs box12864_5_gram7_right 0 0 5 6 (61260152432203) true = box12864_5_gram13_right := by decide +kernel

private def box12864_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_5_gram13_left.bind (run row12864Orientation.signs 2 0xb652b265))).map Grid.toRows)
private def box12864_5_gram14_run0 : Option (Grid 12) := box12864_5_gram14_run0Rows.map Grid.ofRows
private theorem box12864_5_gram14_run0_eq : (box12864_5_gram13_left.bind (run row12864Orientation.signs 2 0xb652b265)) = box12864_5_gram14_run0 := by decide +kernel

private theorem box12864_5_gram14_run : box12864_5_gram13_left.bind (run row12864Orientation.signs 2 0xb652b265) = box12864_5_gram14_run0 :=
  box12864_5_gram14_run0_eq

def box12864_5_gram14 : Tree 12 := .close 2 0xb652b265
private theorem box12864_5_gram14_checked : box12864_5_gram14.checkToFrom row12864Orientation.signs (fun _ => false) box12864_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box12864_5_gram14_run (by decide +kernel)

private def box12864_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_5_gram13_right.bind (run row12864Orientation.signs 14 0x32412130324121303241213032412130324143204031432042b6b265))).map Grid.toRows)
private def box12864_5_gram15_run0 : Option (Grid 12) := box12864_5_gram15_run0Rows.map Grid.ofRows
private theorem box12864_5_gram15_run0_eq : (box12864_5_gram13_right.bind (run row12864Orientation.signs 14 0x32412130324121303241213032412130324143204031432042b6b265)) = box12864_5_gram15_run0 := by decide +kernel

private theorem box12864_5_gram15_run : box12864_5_gram13_right.bind (run row12864Orientation.signs 14 0x32412130324121303241213032412130324143204031432042b6b265) = box12864_5_gram15_run0 :=
  box12864_5_gram15_run0_eq

private def box12864_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_5_gram15_run0 0 0 4 6 (-42361172280489) false).map Grid.toRows)
private def box12864_5_gram15_left : Option (Grid 12) := box12864_5_gram15_leftRows.map Grid.ofRows
private theorem box12864_5_gram15_left_eq : splitChild? row12864Orientation.signs box12864_5_gram15_run0 0 0 4 6 (-42361172280489) false = box12864_5_gram15_left := by decide +kernel

private def box12864_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_5_gram15_run0 0 0 4 6 (-42361172280489) true).map Grid.toRows)
private def box12864_5_gram15_right : Option (Grid 12) := box12864_5_gram15_rightRows.map Grid.ofRows
private theorem box12864_5_gram15_right_eq : splitChild? row12864Orientation.signs box12864_5_gram15_run0 0 0 4 6 (-42361172280489) true = box12864_5_gram15_right := by decide +kernel

private def box12864_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_5_gram15_left.bind (run row12864Orientation.signs 32 0xb1a5ba65a16565a4ba64b18381a25162b342a671a261432182302130321082b621a6a8968695b465b265426565a4a164a6712130321061a721a66194a1645164a67161a791a651a46194a964a16491a2a67161a761b46194a964b364a654b1a291a22130))).map Grid.toRows)
private def box12864_5_gram16_run0 : Option (Grid 12) := box12864_5_gram16_run0Rows.map Grid.ofRows
private theorem box12864_5_gram16_run0_eq : (box12864_5_gram15_left.bind (run row12864Orientation.signs 32 0xb1a5ba65a16565a4ba64b18381a25162b342a671a261432182302130321082b621a6a8968695b465b265426565a4a164a6712130321061a721a66194a1645164a67161a791a651a46194a964a16491a2a67161a761b46194a964b364a654b1a291a22130)) = box12864_5_gram16_run0 := by decide +kernel

private def box12864_5_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_5_gram16_run0.bind (run row12864Orientation.signs 18 0xb1a5ba65a16565a4ba64b18381a25162b342a671a261432182302130321082b621a6a896))).map Grid.toRows)
private def box12864_5_gram16_run32 : Option (Grid 12) := box12864_5_gram16_run32Rows.map Grid.ofRows
private theorem box12864_5_gram16_run32_eq : (box12864_5_gram16_run0.bind (run row12864Orientation.signs 18 0xb1a5ba65a16565a4ba64b18381a25162b342a671a261432182302130321082b621a6a896)) = box12864_5_gram16_run32 := by decide +kernel

private theorem box12864_5_gram16_run : box12864_5_gram15_left.bind (run row12864Orientation.signs 50 0xb1a5ba65a16565a4ba64b18381a25162b342a671a261432182302130321082b621a6a8968695b465b265426565a4a164a6712130321061a721a66194a1645164a67161a791a651a46194a964a16491a2a67161a761b46194a964b364a654b1a291a22130) = box12864_5_gram16_run32 :=
  run_from_eq row12864Orientation.signs 32 18 0xb1a5ba65a16565a4ba64b18381a25162b342a671a261432182302130321082b621a6a8968695b465b265426565a4a164a6712130321061a721a66194a1645164a67161a791a651a46194a964a16491a2a67161a761b46194a964b364a654b1a291a22130 box12864_5_gram16_run0_eq (box12864_5_gram16_run32_eq)

def box12864_5_gram16 : Tree 12 := .close 50 0xb1a5ba65a16565a4ba64b18381a25162b342a671a261432182302130321082b621a6a8968695b465b265426565a4a164a6712130321061a721a66194a1645164a67161a791a651a46194a964a16491a2a67161a761b46194a964b364a654b1a291a22130
private theorem box12864_5_gram16_checked : box12864_5_gram16.checkToFrom row12864Orientation.signs (fun _ => false) box12864_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box12864_5_gram16_run (by decide +kernel)

private def box12864_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_5_gram15_right.bind (run row12864Orientation.signs 32 0x4031214021304320321063a76043506291324031a321402121402130432063a7516487b3324190414031a3214021214021304320b06232414031402121402130432051b79364b1646043324140312130432063a761a761b4b1a232414031a32121304320426532414031432042b66194b3645364a6544031))).map Grid.toRows)
private def box12864_5_gram17_run0 : Option (Grid 12) := box12864_5_gram17_run0Rows.map Grid.ofRows
private theorem box12864_5_gram17_run0_eq : (box12864_5_gram15_right.bind (run row12864Orientation.signs 32 0x4031214021304320321063a76043506291324031a321402121402130432063a7516487b3324190414031a3214021214021304320b06232414031402121402130432051b79364b1646043324140312130432063a761a761b4b1a232414031a32121304320426532414031432042b66194b3645364a6544031)) = box12864_5_gram17_run0 := by decide +kernel

private def box12864_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_5_gram17_run0.bind (run row12864Orientation.signs 28 0x4031214021304320321063a76043506291324031a321402121402130432063a7516487b3324190414031a3214021214021304320b0623241))).map Grid.toRows)
private def box12864_5_gram17_run32 : Option (Grid 12) := box12864_5_gram17_run32Rows.map Grid.ofRows
private theorem box12864_5_gram17_run32_eq : (box12864_5_gram17_run0.bind (run row12864Orientation.signs 28 0x4031214021304320321063a76043506291324031a321402121402130432063a7516487b3324190414031a3214021214021304320b0623241)) = box12864_5_gram17_run32 := by decide +kernel

private theorem box12864_5_gram17_run : box12864_5_gram15_right.bind (run row12864Orientation.signs 60 0x4031214021304320321063a76043506291324031a321402121402130432063a7516487b3324190414031a3214021214021304320b06232414031402121402130432051b79364b1646043324140312130432063a761a761b4b1a232414031a32121304320426532414031432042b66194b3645364a6544031) = box12864_5_gram17_run32 :=
  run_from_eq row12864Orientation.signs 32 28 0x4031214021304320321063a76043506291324031a321402121402130432063a7516487b3324190414031a3214021214021304320b06232414031402121402130432051b79364b1646043324140312130432063a761a761b4b1a232414031a32121304320426532414031432042b66194b3645364a6544031 box12864_5_gram17_run0_eq (box12864_5_gram17_run32_eq)

private def box12864_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_5_gram17_run32 0 0 5 6 (82398451529461) false).map Grid.toRows)
private def box12864_5_gram17_left : Option (Grid 12) := box12864_5_gram17_leftRows.map Grid.ofRows
private theorem box12864_5_gram17_left_eq : splitChild? row12864Orientation.signs box12864_5_gram17_run32 0 0 5 6 (82398451529461) false = box12864_5_gram17_left := by decide +kernel

private def box12864_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_5_gram17_run32 0 0 5 6 (82398451529461) true).map Grid.toRows)
private def box12864_5_gram17_right : Option (Grid 12) := box12864_5_gram17_rightRows.map Grid.ofRows
private theorem box12864_5_gram17_right_eq : splitChild? row12864Orientation.signs box12864_5_gram17_run32 0 0 5 6 (82398451529461) true = box12864_5_gram17_right := by decide +kernel

private def box12864_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_5_gram17_left.bind (run row12864Orientation.signs 23 0x621061a760a7709590759765906595a4a964a654a054a0736043506275a190517051403140212140213043203210))).map Grid.toRows)
private def box12864_5_gram18_run0 : Option (Grid 12) := box12864_5_gram18_run0Rows.map Grid.ofRows
private theorem box12864_5_gram18_run0_eq : (box12864_5_gram17_left.bind (run row12864Orientation.signs 23 0x621061a760a7709590759765906595a4a964a654a054a0736043506275a190517051403140212140213043203210)) = box12864_5_gram18_run0 := by decide +kernel

private theorem box12864_5_gram18_run : box12864_5_gram17_left.bind (run row12864Orientation.signs 23 0x621061a760a7709590759765906595a4a964a654a054a0736043506275a190517051403140212140213043203210) = box12864_5_gram18_run0 :=
  box12864_5_gram18_run0_eq

def box12864_5_gram18 : Tree 12 := .close 23 0x621061a760a7709590759765906595a4a964a654a054a0736043506275a190517051403140212140213043203210
private theorem box12864_5_gram18_checked : box12864_5_gram18.checkToFrom row12864Orientation.signs (fun _ => false) box12864_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box12864_5_gram18_run (by decide +kernel)

private def box12864_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_5_gram17_right.bind (run row12864Orientation.signs 20 0x50b8508785b686b58695b07587b38573b0435362506275a1705140314021b3402140213043203210))).map Grid.toRows)
private def box12864_5_gram19_run0 : Option (Grid 12) := box12864_5_gram19_run0Rows.map Grid.ofRows
private theorem box12864_5_gram19_run0_eq : (box12864_5_gram17_right.bind (run row12864Orientation.signs 20 0x50b8508785b686b58695b07587b38573b0435362506275a1705140314021b3402140213043203210)) = box12864_5_gram19_run0 := by decide +kernel

private theorem box12864_5_gram19_run : box12864_5_gram17_right.bind (run row12864Orientation.signs 20 0x50b8508785b686b58695b07587b38573b0435362506275a1705140314021b3402140213043203210) = box12864_5_gram19_run0 :=
  box12864_5_gram19_run0_eq

def box12864_5_gram19 : Tree 12 := .close 20 0x50b8508785b686b58695b07587b38573b0435362506275a1705140314021b3402140213043203210
private theorem box12864_5_gram19_checked : box12864_5_gram19.checkToFrom row12864Orientation.signs (fun _ => false) box12864_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box12864_5_gram19_run (by decide +kernel)

def box12864_5_gram17 : Tree 12 := .split 60 0x4031214021304320321063a76043506291324031a321402121402130432063a7516487b3324190414031a3214021214021304320b06232414031402121402130432051b79364b1646043324140312130432063a761a761b4b1a232414031a32121304320426532414031432042b66194b3645364a6544031 5 6 (82398451529461) box12864_5_gram18 box12864_5_gram19
private theorem box12864_5_gram17_checked : box12864_5_gram17.checkToFrom row12864Orientation.signs (fun _ => false) box12864_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box12864_5_gram17_run box12864_5_gram17_left_eq box12864_5_gram17_right_eq box12864_5_gram18_checked box12864_5_gram19_checked

def box12864_5_gram15 : Tree 12 := .split 14 0x32412130324121303241213032412130324143204031432042b6b265 4 6 (-42361172280489) box12864_5_gram16 box12864_5_gram17
private theorem box12864_5_gram15_checked : box12864_5_gram15.checkToFrom row12864Orientation.signs (fun _ => false) box12864_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box12864_5_gram15_run box12864_5_gram15_left_eq box12864_5_gram15_right_eq box12864_5_gram16_checked box12864_5_gram17_checked

def box12864_5_gram13 : Tree 12 := .split 0 0x0 5 6 (61260152432203) box12864_5_gram14 box12864_5_gram15
private theorem box12864_5_gram13_checked : box12864_5_gram13.checkToFrom row12864Orientation.signs (fun _ => false) box12864_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box12864_5_gram13_run box12864_5_gram13_left_eq box12864_5_gram13_right_eq box12864_5_gram14_checked box12864_5_gram15_checked

def box12864_5_gram7 : Tree 12 := .split 0 0x0 4 6 (-65738790323292) box12864_5_gram8 box12864_5_gram13
private theorem box12864_5_gram7_checked : box12864_5_gram7.checkToFrom row12864Orientation.signs (fun _ => false) box12864_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box12864_5_gram7_run box12864_5_gram7_left_eq box12864_5_gram7_right_eq box12864_5_gram8_checked box12864_5_gram13_checked

private def box12864_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_5_gram6_right.bind (run row12864Orientation.signs 1 0x8695))).map Grid.toRows)
private def box12864_5_gram20_run0 : Option (Grid 12) := box12864_5_gram20_run0Rows.map Grid.ofRows
private theorem box12864_5_gram20_run0_eq : (box12864_5_gram6_right.bind (run row12864Orientation.signs 1 0x8695)) = box12864_5_gram20_run0 := by decide +kernel

private theorem box12864_5_gram20_run : box12864_5_gram6_right.bind (run row12864Orientation.signs 1 0x8695) = box12864_5_gram20_run0 :=
  box12864_5_gram20_run0_eq

private def box12864_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_5_gram20_run0 0 0 4 6 (-65738790323292) false).map Grid.toRows)
private def box12864_5_gram20_left : Option (Grid 12) := box12864_5_gram20_leftRows.map Grid.ofRows
private theorem box12864_5_gram20_left_eq : splitChild? row12864Orientation.signs box12864_5_gram20_run0 0 0 4 6 (-65738790323292) false = box12864_5_gram20_left := by decide +kernel

private def box12864_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_5_gram20_run0 0 0 4 6 (-65738790323292) true).map Grid.toRows)
private def box12864_5_gram20_right : Option (Grid 12) := box12864_5_gram20_rightRows.map Grid.ofRows
private theorem box12864_5_gram20_right_eq : splitChild? row12864Orientation.signs box12864_5_gram20_run0 0 0 4 6 (-65738790323292) true = box12864_5_gram20_right := by decide +kernel

private def box12864_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_5_gram20_left.bind (run row12864Orientation.signs 32 0x10535362516263522130321021a661945164a6546354645361a2536261522130321021a951b7a96463545362a6712130321061946354b1a291a253622130321021a9b26563b465a4a9645364a654))).map Grid.toRows)
private def box12864_5_gram21_run0 : Option (Grid 12) := box12864_5_gram21_run0Rows.map Grid.ofRows
private theorem box12864_5_gram21_run0_eq : (box12864_5_gram20_left.bind (run row12864Orientation.signs 32 0x10535362516263522130321021a661945164a6546354645361a2536261522130321021a951b7a96463545362a6712130321061946354b1a291a253622130321021a9b26563b465a4a9645364a654)) = box12864_5_gram21_run0 := by decide +kernel

private def box12864_5_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_5_gram21_run0.bind (run row12864Orientation.signs 7 0x10535362516263522130321021a6))).map Grid.toRows)
private def box12864_5_gram21_run32 : Option (Grid 12) := box12864_5_gram21_run32Rows.map Grid.ofRows
private theorem box12864_5_gram21_run32_eq : (box12864_5_gram21_run0.bind (run row12864Orientation.signs 7 0x10535362516263522130321021a6)) = box12864_5_gram21_run32 := by decide +kernel

private theorem box12864_5_gram21_run : box12864_5_gram20_left.bind (run row12864Orientation.signs 39 0x10535362516263522130321021a661945164a6546354645361a2536261522130321021a951b7a96463545362a6712130321061946354b1a291a253622130321021a9b26563b465a4a9645364a654) = box12864_5_gram21_run32 :=
  run_from_eq row12864Orientation.signs 32 7 0x10535362516263522130321021a661945164a6546354645361a2536261522130321021a951b7a96463545362a6712130321061946354b1a291a253622130321021a9b26563b465a4a9645364a654 box12864_5_gram21_run0_eq (box12864_5_gram21_run32_eq)

def box12864_5_gram21 : Tree 12 := .close 39 0x10535362516263522130321021a661945164a6546354645361a2536261522130321021a951b7a96463545362a6712130321061946354b1a291a253622130321021a9b26563b465a4a9645364a654
private theorem box12864_5_gram21_checked : box12864_5_gram21.checkToFrom row12864Orientation.signs (fun _ => false) box12864_5_gram20_left = true :=
  Tree.checkToFrom_close_eq box12864_5_gram21_run (by decide +kernel)

private def box12864_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_5_gram20_right.bind (run row12864Orientation.signs 4 0x7083817387b365a4))).map Grid.toRows)
private def box12864_5_gram22_run0 : Option (Grid 12) := box12864_5_gram22_run0Rows.map Grid.ofRows
private theorem box12864_5_gram22_run0_eq : (box12864_5_gram20_right.bind (run row12864Orientation.signs 4 0x7083817387b365a4)) = box12864_5_gram22_run0 := by decide +kernel

private theorem box12864_5_gram22_run : box12864_5_gram20_right.bind (run row12864Orientation.signs 4 0x7083817387b365a4) = box12864_5_gram22_run0 :=
  box12864_5_gram22_run0_eq

private def box12864_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_5_gram22_run0 0 0 5 6 (138512305581272) false).map Grid.toRows)
private def box12864_5_gram22_left : Option (Grid 12) := box12864_5_gram22_leftRows.map Grid.ofRows
private theorem box12864_5_gram22_left_eq : splitChild? row12864Orientation.signs box12864_5_gram22_run0 0 0 5 6 (138512305581272) false = box12864_5_gram22_left := by decide +kernel

private def box12864_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_5_gram22_run0 0 0 5 6 (138512305581272) true).map Grid.toRows)
private def box12864_5_gram22_right : Option (Grid 12) := box12864_5_gram22_rightRows.map Grid.ofRows
private theorem box12864_5_gram22_right_eq : splitChild? row12864Orientation.signs box12864_5_gram22_run0 0 0 5 6 (138512305581272) true = box12864_5_gram22_right := by decide +kernel

private def box12864_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_5_gram22_left.bind (run row12864Orientation.signs 2 0x85b6b265))).map Grid.toRows)
private def box12864_5_gram23_run0 : Option (Grid 12) := box12864_5_gram23_run0Rows.map Grid.ofRows
private theorem box12864_5_gram23_run0_eq : (box12864_5_gram22_left.bind (run row12864Orientation.signs 2 0x85b6b265)) = box12864_5_gram23_run0 := by decide +kernel

private theorem box12864_5_gram23_run : box12864_5_gram22_left.bind (run row12864Orientation.signs 2 0x85b6b265) = box12864_5_gram23_run0 :=
  box12864_5_gram23_run0_eq

private def box12864_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_5_gram23_run0 0 0 4 6 (-42361172280489) false).map Grid.toRows)
private def box12864_5_gram23_left : Option (Grid 12) := box12864_5_gram23_leftRows.map Grid.ofRows
private theorem box12864_5_gram23_left_eq : splitChild? row12864Orientation.signs box12864_5_gram23_run0 0 0 4 6 (-42361172280489) false = box12864_5_gram23_left := by decide +kernel

private def box12864_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_5_gram23_run0 0 0 4 6 (-42361172280489) true).map Grid.toRows)
private def box12864_5_gram23_right : Option (Grid 12) := box12864_5_gram23_rightRows.map Grid.ofRows
private theorem box12864_5_gram23_right_eq : splitChild? row12864Orientation.signs box12864_5_gram23_run0 0 0 4 6 (-42361172280489) true = box12864_5_gram23_right := by decide +kernel

private def box12864_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_5_gram23_left.bind (run row12864Orientation.signs 9 0x51b7b1a25164619491a2a964b3645364a654))).map Grid.toRows)
private def box12864_5_gram24_run0 : Option (Grid 12) := box12864_5_gram24_run0Rows.map Grid.ofRows
private theorem box12864_5_gram24_run0_eq : (box12864_5_gram23_left.bind (run row12864Orientation.signs 9 0x51b7b1a25164619491a2a964b3645364a654)) = box12864_5_gram24_run0 := by decide +kernel

private theorem box12864_5_gram24_run : box12864_5_gram23_left.bind (run row12864Orientation.signs 9 0x51b7b1a25164619491a2a964b3645364a654) = box12864_5_gram24_run0 :=
  box12864_5_gram24_run0_eq

private def box12864_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_5_gram24_run0 0 0 5 6 (121024528103996) false).map Grid.toRows)
private def box12864_5_gram24_left : Option (Grid 12) := box12864_5_gram24_leftRows.map Grid.ofRows
private theorem box12864_5_gram24_left_eq : splitChild? row12864Orientation.signs box12864_5_gram24_run0 0 0 5 6 (121024528103996) false = box12864_5_gram24_left := by decide +kernel

private def box12864_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_5_gram24_run0 0 0 5 6 (121024528103996) true).map Grid.toRows)
private def box12864_5_gram24_right : Option (Grid 12) := box12864_5_gram24_rightRows.map Grid.ofRows
private theorem box12864_5_gram24_right_eq : splitChild? row12864Orientation.signs box12864_5_gram24_run0 0 0 5 6 (121024528103996) true = box12864_5_gram24_right := by decide +kernel

private def box12864_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_5_gram24_left.bind (run row12864Orientation.signs 32 0x312021b632b5b18381a2a89253626152b34251423241823021304320321021a66395536261523241403121304320a8b751b7426563b4b1a232414031432082b642b6b465b265))).map Grid.toRows)
private def box12864_5_gram25_run0 : Option (Grid 12) := box12864_5_gram25_run0Rows.map Grid.ofRows
private theorem box12864_5_gram25_run0_eq : (box12864_5_gram24_left.bind (run row12864Orientation.signs 32 0x312021b632b5b18381a2a89253626152b34251423241823021304320321021a66395536261523241403121304320a8b751b7426563b4b1a232414031432082b642b6b465b265)) = box12864_5_gram25_run0 := by decide +kernel

private def box12864_5_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_5_gram25_run0.bind (run row12864Orientation.signs 3 0x312021b632b5))).map Grid.toRows)
private def box12864_5_gram25_run32 : Option (Grid 12) := box12864_5_gram25_run32Rows.map Grid.ofRows
private theorem box12864_5_gram25_run32_eq : (box12864_5_gram25_run0.bind (run row12864Orientation.signs 3 0x312021b632b5)) = box12864_5_gram25_run32 := by decide +kernel

private theorem box12864_5_gram25_run : box12864_5_gram24_left.bind (run row12864Orientation.signs 35 0x312021b632b5b18381a2a89253626152b34251423241823021304320321021a66395536261523241403121304320a8b751b7426563b4b1a232414031432082b642b6b465b265) = box12864_5_gram25_run32 :=
  run_from_eq row12864Orientation.signs 32 3 0x312021b632b5b18381a2a89253626152b34251423241823021304320321021a66395536261523241403121304320a8b751b7426563b4b1a232414031432082b642b6b465b265 box12864_5_gram25_run0_eq (box12864_5_gram25_run32_eq)

def box12864_5_gram25 : Tree 12 := .close 35 0x312021b632b5b18381a2a89253626152b34251423241823021304320321021a66395536261523241403121304320a8b751b7426563b4b1a232414031432082b642b6b465b265
private theorem box12864_5_gram25_checked : box12864_5_gram25.checkToFrom row12864Orientation.signs (fun _ => false) box12864_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box12864_5_gram25_run (by decide +kernel)

private def box12864_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_5_gram24_right.bind (run row12864Orientation.signs 11 0x8231823021308120321082b621a68695b265a6546152))).map Grid.toRows)
private def box12864_5_gram26_run0 : Option (Grid 12) := box12864_5_gram26_run0Rows.map Grid.ofRows
private theorem box12864_5_gram26_run0_eq : (box12864_5_gram24_right.bind (run row12864Orientation.signs 11 0x8231823021308120321082b621a68695b265a6546152)) = box12864_5_gram26_run0 := by decide +kernel

private theorem box12864_5_gram26_run : box12864_5_gram24_right.bind (run row12864Orientation.signs 11 0x8231823021308120321082b621a68695b265a6546152) = box12864_5_gram26_run0 :=
  box12864_5_gram26_run0_eq

def box12864_5_gram26 : Tree 12 := .close 11 0x8231823021308120321082b621a68695b265a6546152
private theorem box12864_5_gram26_checked : box12864_5_gram26.checkToFrom row12864Orientation.signs (fun _ => false) box12864_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box12864_5_gram26_run (by decide +kernel)

def box12864_5_gram24 : Tree 12 := .split 9 0x51b7b1a25164619491a2a964b3645364a654 5 6 (121024528103996) box12864_5_gram25 box12864_5_gram26
private theorem box12864_5_gram24_checked : box12864_5_gram24.checkToFrom row12864Orientation.signs (fun _ => false) box12864_5_gram23_left = true :=
  Tree.checkToFrom_split_eq box12864_5_gram24_run box12864_5_gram24_left_eq box12864_5_gram24_right_eq box12864_5_gram25_checked box12864_5_gram26_checked

private def box12864_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_5_gram23_right.bind (run row12864Orientation.signs 32 0x508785b686b586957085857387535362506275a13241758021304320512063958753604375625362506272a132414031213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364))).map Grid.toRows)
private def box12864_5_gram27_run0 : Option (Grid 12) := box12864_5_gram27_run0Rows.map Grid.ofRows
private theorem box12864_5_gram27_run0_eq : (box12864_5_gram23_right.bind (run row12864Orientation.signs 32 0x508785b686b586957085857387535362506275a13241758021304320512063958753604375625362506272a132414031213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364)) = box12864_5_gram27_run0 := by decide +kernel

private def box12864_5_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_5_gram27_run0.bind (run row12864Orientation.signs 19 0x508785b686b586957085857387535362506275a1324175802130432051206395875360437562))).map Grid.toRows)
private def box12864_5_gram27_run32 : Option (Grid 12) := box12864_5_gram27_run32Rows.map Grid.ofRows
private theorem box12864_5_gram27_run32_eq : (box12864_5_gram27_run0.bind (run row12864Orientation.signs 19 0x508785b686b586957085857387535362506275a1324175802130432051206395875360437562)) = box12864_5_gram27_run32 := by decide +kernel

private theorem box12864_5_gram27_run : box12864_5_gram23_right.bind (run row12864Orientation.signs 51 0x508785b686b586957085857387535362506275a13241758021304320512063958753604375625362506272a132414031213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364) = box12864_5_gram27_run32 :=
  run_from_eq row12864Orientation.signs 32 19 0x508785b686b586957085857387535362506275a13241758021304320512063958753604375625362506272a132414031213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364 box12864_5_gram27_run0_eq (box12864_5_gram27_run32_eq)

def box12864_5_gram27 : Tree 12 := .close 51 0x508785b686b586957085857387535362506275a13241758021304320512063958753604375625362506272a132414031213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364
private theorem box12864_5_gram27_checked : box12864_5_gram27.checkToFrom row12864Orientation.signs (fun _ => false) box12864_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box12864_5_gram27_run (by decide +kernel)

def box12864_5_gram23 : Tree 12 := .split 2 0x85b6b265 4 6 (-42361172280489) box12864_5_gram24 box12864_5_gram27
private theorem box12864_5_gram23_checked : box12864_5_gram23.checkToFrom row12864Orientation.signs (fun _ => false) box12864_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box12864_5_gram23_run box12864_5_gram23_left_eq box12864_5_gram23_right_eq box12864_5_gram24_checked box12864_5_gram27_checked

private def box12864_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_5_gram22_right.bind (run row12864Orientation.signs 16 0x306263526052532032102187508785b682b68796759672b586959765b2655364))).map Grid.toRows)
private def box12864_5_gram28_run0 : Option (Grid 12) := box12864_5_gram28_run0Rows.map Grid.ofRows
private theorem box12864_5_gram28_run0_eq : (box12864_5_gram22_right.bind (run row12864Orientation.signs 16 0x306263526052532032102187508785b682b68796759672b586959765b2655364)) = box12864_5_gram28_run0 := by decide +kernel

private theorem box12864_5_gram28_run : box12864_5_gram22_right.bind (run row12864Orientation.signs 16 0x306263526052532032102187508785b682b68796759672b586959765b2655364) = box12864_5_gram28_run0 :=
  box12864_5_gram28_run0_eq

def box12864_5_gram28 : Tree 12 := .close 16 0x306263526052532032102187508785b682b68796759672b586959765b2655364
private theorem box12864_5_gram28_checked : box12864_5_gram28.checkToFrom row12864Orientation.signs (fun _ => false) box12864_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box12864_5_gram28_run (by decide +kernel)

def box12864_5_gram22 : Tree 12 := .split 4 0x7083817387b365a4 5 6 (138512305581272) box12864_5_gram23 box12864_5_gram28
private theorem box12864_5_gram22_checked : box12864_5_gram22.checkToFrom row12864Orientation.signs (fun _ => false) box12864_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box12864_5_gram22_run box12864_5_gram22_left_eq box12864_5_gram22_right_eq box12864_5_gram23_checked box12864_5_gram28_checked

def box12864_5_gram20 : Tree 12 := .split 1 0x8695 4 6 (-65738790323292) box12864_5_gram21 box12864_5_gram22
private theorem box12864_5_gram20_checked : box12864_5_gram20.checkToFrom row12864Orientation.signs (fun _ => false) box12864_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box12864_5_gram20_run box12864_5_gram20_left_eq box12864_5_gram20_right_eq box12864_5_gram21_checked box12864_5_gram22_checked

def box12864_5_gram6 : Tree 12 := .split 0 0x0 5 6 (103536750626720) box12864_5_gram7 box12864_5_gram20
private theorem box12864_5_gram6_checked : box12864_5_gram6.checkToFrom row12864Orientation.signs (fun _ => false) box12864_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box12864_5_gram6_run box12864_5_gram6_left_eq box12864_5_gram6_right_eq box12864_5_gram7_checked box12864_5_gram20_checked

def box12864_5_gram0 : Tree 12 := .split 16 0x74a5ba7591a22130321075ba40312130321085b78295ba7563b4b17321303210 4 6 (-112494026408898) box12864_5_gram1 box12864_5_gram6
private theorem box12864_5_gram0_checked : box12864_5_gram0.checkToFrom row12864Orientation.signs (fun _ => false) box12864_5_start = true :=
  Tree.checkToFrom_split_eq box12864_5_gram0_run box12864_5_gram0_left_eq box12864_5_gram0_right_eq box12864_5_gram1_checked box12864_5_gram6_checked

def box12864_5 : CoherenceTree 12 := .box box12864_5_gram0

theorem box12864_5_checked : box12864_5.withAngles row12864Pattern row12864Orientation.signs row12864Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12864Pattern) (s := row12864Orientation.signs) (cuts := row12864Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box12864_5_gram0)
    box12864_5_start_eq box12864_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
