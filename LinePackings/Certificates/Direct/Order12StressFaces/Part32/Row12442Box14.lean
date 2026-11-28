module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12442 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12442_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12442Pattern row12442Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box12442_14_start : Option (Grid 12) := box12442_14_startRows.map Grid.ofRows
private theorem box12442_14_start_eq : (some (angleStart row12442Pattern row12442Cuts (208959985835573, 209329421742506))) = box12442_14_start := by decide +kernel

private def box12442_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_14_start.bind (run row12442Orientation.signs 7 0x2130327070323270b1a44253a372))).map Grid.toRows)
private def box12442_14_gram0_run0 : Option (Grid 12) := box12442_14_gram0_run0Rows.map Grid.ofRows
private theorem box12442_14_gram0_run0_eq : (box12442_14_start.bind (run row12442Orientation.signs 7 0x2130327070323270b1a44253a372)) = box12442_14_gram0_run0 := by decide +kernel

private theorem box12442_14_gram0_run : box12442_14_start.bind (run row12442Orientation.signs 7 0x2130327070323270b1a44253a372) = box12442_14_gram0_run0 :=
  box12442_14_gram0_run0_eq

private def box12442_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_14_gram0_run0 0 0 4 6 (-115280204358798) false).map Grid.toRows)
private def box12442_14_gram0_left : Option (Grid 12) := box12442_14_gram0_leftRows.map Grid.ofRows
private theorem box12442_14_gram0_left_eq : splitChild? row12442Orientation.signs box12442_14_gram0_run0 0 0 4 6 (-115280204358798) false = box12442_14_gram0_left := by decide +kernel

private def box12442_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_14_gram0_run0 0 0 4 6 (-115280204358798) true).map Grid.toRows)
private def box12442_14_gram0_right : Option (Grid 12) := box12442_14_gram0_rightRows.map Grid.ofRows
private theorem box12442_14_gram0_right_eq : splitChild? row12442Orientation.signs box12442_14_gram0_run0 0 0 4 6 (-115280204358798) true = box12442_14_gram0_right := by decide +kernel

private theorem box12442_14_gram1_run : box12442_14_gram0_left.bind (run row12442Orientation.signs 0 0x0) = box12442_14_gram0_left :=
  run_from_zero row12442Orientation.signs 0 box12442_14_gram0_left

private def box12442_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_14_gram0_left 0 0 5 6 (83334883042751) false).map Grid.toRows)
private def box12442_14_gram1_left : Option (Grid 12) := box12442_14_gram1_leftRows.map Grid.ofRows
private theorem box12442_14_gram1_left_eq : splitChild? row12442Orientation.signs box12442_14_gram0_left 0 0 5 6 (83334883042751) false = box12442_14_gram1_left := by decide +kernel

private def box12442_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_14_gram0_left 0 0 5 6 (83334883042751) true).map Grid.toRows)
private def box12442_14_gram1_right : Option (Grid 12) := box12442_14_gram1_rightRows.map Grid.ofRows
private theorem box12442_14_gram1_right_eq : splitChild? row12442Orientation.signs box12442_14_gram0_left 0 0 5 6 (83334883042751) true = box12442_14_gram1_right := by decide +kernel

private def box12442_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_14_gram1_left.bind (run row12442Orientation.signs 3 0x746565b2b265))).map Grid.toRows)
private def box12442_14_gram2_run0 : Option (Grid 12) := box12442_14_gram2_run0Rows.map Grid.ofRows
private theorem box12442_14_gram2_run0_eq : (box12442_14_gram1_left.bind (run row12442Orientation.signs 3 0x746565b2b265)) = box12442_14_gram2_run0 := by decide +kernel

private theorem box12442_14_gram2_run : box12442_14_gram1_left.bind (run row12442Orientation.signs 3 0x746565b2b265) = box12442_14_gram2_run0 :=
  box12442_14_gram2_run0_eq

private def box12442_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_14_gram2_run0 0 0 4 6 (-158531125408842) false).map Grid.toRows)
private def box12442_14_gram2_left : Option (Grid 12) := box12442_14_gram2_leftRows.map Grid.ofRows
private theorem box12442_14_gram2_left_eq : splitChild? row12442Orientation.signs box12442_14_gram2_run0 0 0 4 6 (-158531125408842) false = box12442_14_gram2_left := by decide +kernel

private def box12442_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_14_gram2_run0 0 0 4 6 (-158531125408842) true).map Grid.toRows)
private def box12442_14_gram2_right : Option (Grid 12) := box12442_14_gram2_rightRows.map Grid.ofRows
private theorem box12442_14_gram2_right_eq : splitChild? row12442Orientation.signs box12442_14_gram2_run0 0 0 4 6 (-158531125408842) true = box12442_14_gram2_right := by decide +kernel

private def box12442_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_14_gram2_left.bind (run row12442Orientation.signs 1 0x6042))).map Grid.toRows)
private def box12442_14_gram3_run0 : Option (Grid 12) := box12442_14_gram3_run0Rows.map Grid.ofRows
private theorem box12442_14_gram3_run0_eq : (box12442_14_gram2_left.bind (run row12442Orientation.signs 1 0x6042)) = box12442_14_gram3_run0 := by decide +kernel

private theorem box12442_14_gram3_run : box12442_14_gram2_left.bind (run row12442Orientation.signs 1 0x6042) = box12442_14_gram3_run0 :=
  box12442_14_gram3_run0_eq

def box12442_14_gram3 : Tree 12 := .close 1 0x6042
private theorem box12442_14_gram3_checked : box12442_14_gram3.checkToFrom row12442Orientation.signs (fun _ => false) box12442_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box12442_14_gram3_run (by decide +kernel)

private def box12442_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_14_gram2_right.bind (run row12442Orientation.signs 3 0x917297a4a964))).map Grid.toRows)
private def box12442_14_gram4_run0 : Option (Grid 12) := box12442_14_gram4_run0Rows.map Grid.ofRows
private theorem box12442_14_gram4_run0_eq : (box12442_14_gram2_right.bind (run row12442Orientation.signs 3 0x917297a4a964)) = box12442_14_gram4_run0 := by decide +kernel

private theorem box12442_14_gram4_run : box12442_14_gram2_right.bind (run row12442Orientation.signs 3 0x917297a4a964) = box12442_14_gram4_run0 :=
  box12442_14_gram4_run0_eq

private def box12442_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_14_gram4_run0 0 0 4 6 (-136905664883820) false).map Grid.toRows)
private def box12442_14_gram4_left : Option (Grid 12) := box12442_14_gram4_leftRows.map Grid.ofRows
private theorem box12442_14_gram4_left_eq : splitChild? row12442Orientation.signs box12442_14_gram4_run0 0 0 4 6 (-136905664883820) false = box12442_14_gram4_left := by decide +kernel

private def box12442_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_14_gram4_run0 0 0 4 6 (-136905664883820) true).map Grid.toRows)
private def box12442_14_gram4_right : Option (Grid 12) := box12442_14_gram4_rightRows.map Grid.ofRows
private theorem box12442_14_gram4_right_eq : splitChild? row12442Orientation.signs box12442_14_gram4_run0 0 0 4 6 (-136905664883820) true = box12442_14_gram4_right := by decide +kernel

private def box12442_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_14_gram4_left.bind (run row12442Orientation.signs 1 0xb264))).map Grid.toRows)
private def box12442_14_gram5_run0 : Option (Grid 12) := box12442_14_gram5_run0Rows.map Grid.ofRows
private theorem box12442_14_gram5_run0_eq : (box12442_14_gram4_left.bind (run row12442Orientation.signs 1 0xb264)) = box12442_14_gram5_run0 := by decide +kernel

private theorem box12442_14_gram5_run : box12442_14_gram4_left.bind (run row12442Orientation.signs 1 0xb264) = box12442_14_gram5_run0 :=
  box12442_14_gram5_run0_eq

def box12442_14_gram5 : Tree 12 := .close 1 0xb264
private theorem box12442_14_gram5_checked : box12442_14_gram5.checkToFrom row12442Orientation.signs (fun _ => false) box12442_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box12442_14_gram5_run (by decide +kernel)

private def box12442_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_14_gram4_right.bind (run row12442Orientation.signs 30 0xa2b1b2a1a261ba212130321021b661b4a1946194b164b1a29172b1522130321021baa1946194b16451649172b15251a7a27697a476a46194a964a564))).map Grid.toRows)
private def box12442_14_gram6_run0 : Option (Grid 12) := box12442_14_gram6_run0Rows.map Grid.ofRows
private theorem box12442_14_gram6_run0_eq : (box12442_14_gram4_right.bind (run row12442Orientation.signs 30 0xa2b1b2a1a261ba212130321021b661b4a1946194b164b1a29172b1522130321021baa1946194b16451649172b15251a7a27697a476a46194a964a564)) = box12442_14_gram6_run0 := by decide +kernel

private theorem box12442_14_gram6_run : box12442_14_gram4_right.bind (run row12442Orientation.signs 30 0xa2b1b2a1a261ba212130321021b661b4a1946194b164b1a29172b1522130321021baa1946194b16451649172b15251a7a27697a476a46194a964a564) = box12442_14_gram6_run0 :=
  box12442_14_gram6_run0_eq

def box12442_14_gram6 : Tree 12 := .close 30 0xa2b1b2a1a261ba212130321021b661b4a1946194b164b1a29172b1522130321021baa1946194b16451649172b15251a7a27697a476a46194a964a564
private theorem box12442_14_gram6_checked : box12442_14_gram6.checkToFrom row12442Orientation.signs (fun _ => false) box12442_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box12442_14_gram6_run (by decide +kernel)

def box12442_14_gram4 : Tree 12 := .split 3 0x917297a4a964 4 6 (-136905664883820) box12442_14_gram5 box12442_14_gram6
private theorem box12442_14_gram4_checked : box12442_14_gram4.checkToFrom row12442Orientation.signs (fun _ => false) box12442_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box12442_14_gram4_run box12442_14_gram4_left_eq box12442_14_gram4_right_eq box12442_14_gram5_checked box12442_14_gram6_checked

def box12442_14_gram2 : Tree 12 := .split 3 0x746565b2b265 4 6 (-158531125408842) box12442_14_gram3 box12442_14_gram4
private theorem box12442_14_gram2_checked : box12442_14_gram2.checkToFrom row12442Orientation.signs (fun _ => false) box12442_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box12442_14_gram2_run box12442_14_gram2_left_eq box12442_14_gram2_right_eq box12442_14_gram3_checked box12442_14_gram4_checked

private def box12442_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_14_gram1_right.bind (run row12442Orientation.signs 2 0x43a77465))).map Grid.toRows)
private def box12442_14_gram7_run0 : Option (Grid 12) := box12442_14_gram7_run0Rows.map Grid.ofRows
private theorem box12442_14_gram7_run0_eq : (box12442_14_gram1_right.bind (run row12442Orientation.signs 2 0x43a77465)) = box12442_14_gram7_run0 := by decide +kernel

private theorem box12442_14_gram7_run : box12442_14_gram1_right.bind (run row12442Orientation.signs 2 0x43a77465) = box12442_14_gram7_run0 :=
  box12442_14_gram7_run0_eq

def box12442_14_gram7 : Tree 12 := .close 2 0x43a77465
private theorem box12442_14_gram7_checked : box12442_14_gram7.checkToFrom row12442Orientation.signs (fun _ => false) box12442_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box12442_14_gram7_run (by decide +kernel)

def box12442_14_gram1 : Tree 12 := .split 0 0x0 5 6 (83334883042751) box12442_14_gram2 box12442_14_gram7
private theorem box12442_14_gram1_checked : box12442_14_gram1.checkToFrom row12442Orientation.signs (fun _ => false) box12442_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box12442_14_gram1_run box12442_14_gram1_left_eq box12442_14_gram1_right_eq box12442_14_gram2_checked box12442_14_gram7_checked

private theorem box12442_14_gram8_run : box12442_14_gram0_right.bind (run row12442Orientation.signs 0 0x0) = box12442_14_gram0_right :=
  run_from_zero row12442Orientation.signs 0 box12442_14_gram0_right

private def box12442_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_14_gram0_right 0 0 5 6 (115280204358797) false).map Grid.toRows)
private def box12442_14_gram8_left : Option (Grid 12) := box12442_14_gram8_leftRows.map Grid.ofRows
private theorem box12442_14_gram8_left_eq : splitChild? row12442Orientation.signs box12442_14_gram0_right 0 0 5 6 (115280204358797) false = box12442_14_gram8_left := by decide +kernel

private def box12442_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_14_gram0_right 0 0 5 6 (115280204358797) true).map Grid.toRows)
private def box12442_14_gram8_right : Option (Grid 12) := box12442_14_gram8_rightRows.map Grid.ofRows
private theorem box12442_14_gram8_right_eq : splitChild? row12442Orientation.signs box12442_14_gram0_right 0 0 5 6 (115280204358797) true = box12442_14_gram8_right := by decide +kernel

private theorem box12442_14_gram9_run : box12442_14_gram8_left.bind (run row12442Orientation.signs 0 0x0) = box12442_14_gram8_left :=
  run_from_zero row12442Orientation.signs 0 box12442_14_gram8_left

private def box12442_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_14_gram8_left 0 0 4 6 (-72029283308754) false).map Grid.toRows)
private def box12442_14_gram9_left : Option (Grid 12) := box12442_14_gram9_leftRows.map Grid.ofRows
private theorem box12442_14_gram9_left_eq : splitChild? row12442Orientation.signs box12442_14_gram8_left 0 0 4 6 (-72029283308754) false = box12442_14_gram9_left := by decide +kernel

private def box12442_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_14_gram8_left 0 0 4 6 (-72029283308754) true).map Grid.toRows)
private def box12442_14_gram9_right : Option (Grid 12) := box12442_14_gram9_rightRows.map Grid.ofRows
private theorem box12442_14_gram9_right_eq : splitChild? row12442Orientation.signs box12442_14_gram8_left 0 0 4 6 (-72029283308754) true = box12442_14_gram9_right := by decide +kernel

private def box12442_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_14_gram9_left.bind (run row12442Orientation.signs 1 0x86b4))).map Grid.toRows)
private def box12442_14_gram10_run0 : Option (Grid 12) := box12442_14_gram10_run0Rows.map Grid.ofRows
private theorem box12442_14_gram10_run0_eq : (box12442_14_gram9_left.bind (run row12442Orientation.signs 1 0x86b4)) = box12442_14_gram10_run0 := by decide +kernel

private theorem box12442_14_gram10_run : box12442_14_gram9_left.bind (run row12442Orientation.signs 1 0x86b4) = box12442_14_gram10_run0 :=
  box12442_14_gram10_run0_eq

private def box12442_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_14_gram10_run0 0 0 5 6 (72029283308753) false).map Grid.toRows)
private def box12442_14_gram10_left : Option (Grid 12) := box12442_14_gram10_leftRows.map Grid.ofRows
private theorem box12442_14_gram10_left_eq : splitChild? row12442Orientation.signs box12442_14_gram10_run0 0 0 5 6 (72029283308753) false = box12442_14_gram10_left := by decide +kernel

private def box12442_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_14_gram10_run0 0 0 5 6 (72029283308753) true).map Grid.toRows)
private def box12442_14_gram10_right : Option (Grid 12) := box12442_14_gram10_rightRows.map Grid.ofRows
private theorem box12442_14_gram10_right_eq : splitChild? row12442Orientation.signs box12442_14_gram10_run0 0 0 5 6 (72029283308753) true = box12442_14_gram10_right := by decide +kernel

private def box12442_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_14_gram10_left.bind (run row12442Orientation.signs 3 0xb26565b2b265))).map Grid.toRows)
private def box12442_14_gram11_run0 : Option (Grid 12) := box12442_14_gram11_run0Rows.map Grid.ofRows
private theorem box12442_14_gram11_run0_eq : (box12442_14_gram10_left.bind (run row12442Orientation.signs 3 0xb26565b2b265)) = box12442_14_gram11_run0 := by decide +kernel

private theorem box12442_14_gram11_run : box12442_14_gram10_left.bind (run row12442Orientation.signs 3 0xb26565b2b265) = box12442_14_gram11_run0 :=
  box12442_14_gram11_run0_eq

def box12442_14_gram11 : Tree 12 := .close 3 0xb26565b2b265
private theorem box12442_14_gram11_checked : box12442_14_gram11.checkToFrom row12442Orientation.signs (fun _ => false) box12442_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box12442_14_gram11_run (by decide +kernel)

private def box12442_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_14_gram10_right.bind (run row12442Orientation.signs 1 0xb265))).map Grid.toRows)
private def box12442_14_gram12_run0 : Option (Grid 12) := box12442_14_gram12_run0Rows.map Grid.ofRows
private theorem box12442_14_gram12_run0_eq : (box12442_14_gram10_right.bind (run row12442Orientation.signs 1 0xb265)) = box12442_14_gram12_run0 := by decide +kernel

private theorem box12442_14_gram12_run : box12442_14_gram10_right.bind (run row12442Orientation.signs 1 0xb265) = box12442_14_gram12_run0 :=
  box12442_14_gram12_run0_eq

private def box12442_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_14_gram12_run0 0 0 4 6 (-93654743833776) false).map Grid.toRows)
private def box12442_14_gram12_left : Option (Grid 12) := box12442_14_gram12_leftRows.map Grid.ofRows
private theorem box12442_14_gram12_left_eq : splitChild? row12442Orientation.signs box12442_14_gram12_run0 0 0 4 6 (-93654743833776) false = box12442_14_gram12_left := by decide +kernel

private def box12442_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_14_gram12_run0 0 0 4 6 (-93654743833776) true).map Grid.toRows)
private def box12442_14_gram12_right : Option (Grid 12) := box12442_14_gram12_rightRows.map Grid.ofRows
private theorem box12442_14_gram12_right_eq : splitChild? row12442Orientation.signs box12442_14_gram12_run0 0 0 4 6 (-93654743833776) true = box12442_14_gram12_right := by decide +kernel

private def box12442_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_14_gram12_left.bind (run row12442Orientation.signs 30 0x51622130321021b6b1a2b15261522130321021b6b1522130321021baa27676a4b1645164b152a194619491a66194615451a791a5746551a4a964a564))).map Grid.toRows)
private def box12442_14_gram13_run0 : Option (Grid 12) := box12442_14_gram13_run0Rows.map Grid.ofRows
private theorem box12442_14_gram13_run0_eq : (box12442_14_gram12_left.bind (run row12442Orientation.signs 30 0x51622130321021b6b1a2b15261522130321021b6b1522130321021baa27676a4b1645164b152a194619491a66194615451a791a5746551a4a964a564)) = box12442_14_gram13_run0 := by decide +kernel

private theorem box12442_14_gram13_run : box12442_14_gram12_left.bind (run row12442Orientation.signs 30 0x51622130321021b6b1a2b15261522130321021b6b1522130321021baa27676a4b1645164b152a194619491a66194615451a791a5746551a4a964a564) = box12442_14_gram13_run0 :=
  box12442_14_gram13_run0_eq

def box12442_14_gram13 : Tree 12 := .close 30 0x51622130321021b6b1a2b15261522130321021b6b1522130321021baa27676a4b1645164b152a194619491a66194615451a791a5746551a4a964a564
private theorem box12442_14_gram13_checked : box12442_14_gram13.checkToFrom row12442Orientation.signs (fun _ => false) box12442_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box12442_14_gram13_run (by decide +kernel)

private def box12442_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_14_gram12_right.bind (run row12442Orientation.signs 6 0xa57151a761a451a4a964a564))).map Grid.toRows)
private def box12442_14_gram14_run0 : Option (Grid 12) := box12442_14_gram14_run0Rows.map Grid.ofRows
private theorem box12442_14_gram14_run0_eq : (box12442_14_gram12_right.bind (run row12442Orientation.signs 6 0xa57151a761a451a4a964a564)) = box12442_14_gram14_run0 := by decide +kernel

private theorem box12442_14_gram14_run : box12442_14_gram12_right.bind (run row12442Orientation.signs 6 0xa57151a761a451a4a964a564) = box12442_14_gram14_run0 :=
  box12442_14_gram14_run0_eq

private def box12442_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_14_gram14_run0 0 0 5 6 (93654743833775) false).map Grid.toRows)
private def box12442_14_gram14_left : Option (Grid 12) := box12442_14_gram14_leftRows.map Grid.ofRows
private theorem box12442_14_gram14_left_eq : splitChild? row12442Orientation.signs box12442_14_gram14_run0 0 0 5 6 (93654743833775) false = box12442_14_gram14_left := by decide +kernel

private def box12442_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_14_gram14_run0 0 0 5 6 (93654743833775) true).map Grid.toRows)
private def box12442_14_gram14_right : Option (Grid 12) := box12442_14_gram14_rightRows.map Grid.ofRows
private theorem box12442_14_gram14_right_eq : splitChild? row12442Orientation.signs box12442_14_gram14_run0 0 0 5 6 (93654743833775) true = box12442_14_gram14_right := by decide +kernel

private def box12442_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_14_gram14_left.bind (run row12442Orientation.signs 3 0xb9a4b465b265))).map Grid.toRows)
private def box12442_14_gram15_run0 : Option (Grid 12) := box12442_14_gram15_run0Rows.map Grid.ofRows
private theorem box12442_14_gram15_run0_eq : (box12442_14_gram14_left.bind (run row12442Orientation.signs 3 0xb9a4b465b265)) = box12442_14_gram15_run0 := by decide +kernel

private theorem box12442_14_gram15_run : box12442_14_gram14_left.bind (run row12442Orientation.signs 3 0xb9a4b465b265) = box12442_14_gram15_run0 :=
  box12442_14_gram15_run0_eq

private def box12442_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_14_gram15_run0 0 0 4 6 (-82842013571265) false).map Grid.toRows)
private def box12442_14_gram15_left : Option (Grid 12) := box12442_14_gram15_leftRows.map Grid.ofRows
private theorem box12442_14_gram15_left_eq : splitChild? row12442Orientation.signs box12442_14_gram15_run0 0 0 4 6 (-82842013571265) false = box12442_14_gram15_left := by decide +kernel

private def box12442_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_14_gram15_run0 0 0 4 6 (-82842013571265) true).map Grid.toRows)
private def box12442_14_gram15_right : Option (Grid 12) := box12442_14_gram15_rightRows.map Grid.ofRows
private theorem box12442_14_gram15_right_eq : splitChild? row12442Orientation.signs box12442_14_gram15_run0 0 0 4 6 (-82842013571265) true = box12442_14_gram15_right := by decide +kernel

private def box12442_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_14_gram15_left.bind (run row12442Orientation.signs 28 0x312021b6b1646154b1625162b15261522130321021b66194b1649164b15261522130321021b691a66194b152615251a791a551a4a964a564))).map Grid.toRows)
private def box12442_14_gram16_run0 : Option (Grid 12) := box12442_14_gram16_run0Rows.map Grid.ofRows
private theorem box12442_14_gram16_run0_eq : (box12442_14_gram15_left.bind (run row12442Orientation.signs 28 0x312021b6b1646154b1625162b15261522130321021b66194b1649164b15261522130321021b691a66194b152615251a791a551a4a964a564)) = box12442_14_gram16_run0 := by decide +kernel

private theorem box12442_14_gram16_run : box12442_14_gram15_left.bind (run row12442Orientation.signs 28 0x312021b6b1646154b1625162b15261522130321021b66194b1649164b15261522130321021b691a66194b152615251a791a551a4a964a564) = box12442_14_gram16_run0 :=
  box12442_14_gram16_run0_eq

def box12442_14_gram16 : Tree 12 := .close 28 0x312021b6b1646154b1625162b15261522130321021b66194b1649164b15261522130321021b691a66194b152615251a791a551a4a964a564
private theorem box12442_14_gram16_checked : box12442_14_gram16.checkToFrom row12442Orientation.signs (fun _ => false) box12442_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box12442_14_gram16_run (by decide +kernel)

private def box12442_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_14_gram15_right.bind (run row12442Orientation.signs 32 0xa19881b6a89686a4a89486949164a15484a38493a8b2a892a392b16251626152b261a2619341823143212130321093b881b621b6b1649164a154b16251626152b34243212130321021b661945164b152915261522130321051a782b6a2542154ba964265b96492b642b6b46551a4b964a964a5649564))).map Grid.toRows)
private def box12442_14_gram17_run0 : Option (Grid 12) := box12442_14_gram17_run0Rows.map Grid.ofRows
private theorem box12442_14_gram17_run0_eq : (box12442_14_gram15_right.bind (run row12442Orientation.signs 32 0xa19881b6a89686a4a89486949164a15484a38493a8b2a892a392b16251626152b261a2619341823143212130321093b881b621b6b1649164a154b16251626152b34243212130321021b661945164b152915261522130321051a782b6a2542154ba964265b96492b642b6b46551a4b964a964a5649564)) = box12442_14_gram17_run0 := by decide +kernel

private def box12442_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_14_gram17_run0.bind (run row12442Orientation.signs 27 0xa19881b6a89686a4a89486949164a15484a38493a8b2a892a392b16251626152b261a2619341823143212130321093b881b621b6b164))).map Grid.toRows)
private def box12442_14_gram17_run32 : Option (Grid 12) := box12442_14_gram17_run32Rows.map Grid.ofRows
private theorem box12442_14_gram17_run32_eq : (box12442_14_gram17_run0.bind (run row12442Orientation.signs 27 0xa19881b6a89686a4a89486949164a15484a38493a8b2a892a392b16251626152b261a2619341823143212130321093b881b621b6b164)) = box12442_14_gram17_run32 := by decide +kernel

private theorem box12442_14_gram17_run : box12442_14_gram15_right.bind (run row12442Orientation.signs 59 0xa19881b6a89686a4a89486949164a15484a38493a8b2a892a392b16251626152b261a2619341823143212130321093b881b621b6b1649164a154b16251626152b34243212130321021b661945164b152915261522130321051a782b6a2542154ba964265b96492b642b6b46551a4b964a964a5649564) = box12442_14_gram17_run32 :=
  run_from_eq row12442Orientation.signs 32 27 0xa19881b6a89686a4a89486949164a15484a38493a8b2a892a392b16251626152b261a2619341823143212130321093b881b621b6b1649164a154b16251626152b34243212130321021b661945164b152915261522130321051a782b6a2542154ba964265b96492b642b6b46551a4b964a964a5649564 box12442_14_gram17_run0_eq (box12442_14_gram17_run32_eq)

def box12442_14_gram17 : Tree 12 := .close 59 0xa19881b6a89686a4a89486949164a15484a38493a8b2a892a392b16251626152b261a2619341823143212130321093b881b621b6b1649164a154b16251626152b34243212130321021b661945164b152915261522130321051a782b6a2542154ba964265b96492b642b6b46551a4b964a964a5649564
private theorem box12442_14_gram17_checked : box12442_14_gram17.checkToFrom row12442Orientation.signs (fun _ => false) box12442_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box12442_14_gram17_run (by decide +kernel)

def box12442_14_gram15 : Tree 12 := .split 3 0xb9a4b465b265 4 6 (-82842013571265) box12442_14_gram16 box12442_14_gram17
private theorem box12442_14_gram15_checked : box12442_14_gram15.checkToFrom row12442Orientation.signs (fun _ => false) box12442_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box12442_14_gram15_run box12442_14_gram15_left_eq box12442_14_gram15_right_eq box12442_14_gram16_checked box12442_14_gram17_checked

private def box12442_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_14_gram14_right.bind (run row12442Orientation.signs 11 0x51622130321021656194615251a791a651a4a5646152))).map Grid.toRows)
private def box12442_14_gram18_run0 : Option (Grid 12) := box12442_14_gram18_run0Rows.map Grid.ofRows
private theorem box12442_14_gram18_run0_eq : (box12442_14_gram14_right.bind (run row12442Orientation.signs 11 0x51622130321021656194615251a791a651a4a5646152)) = box12442_14_gram18_run0 := by decide +kernel

private theorem box12442_14_gram18_run : box12442_14_gram14_right.bind (run row12442Orientation.signs 11 0x51622130321021656194615251a791a651a4a5646152) = box12442_14_gram18_run0 :=
  box12442_14_gram18_run0_eq

def box12442_14_gram18 : Tree 12 := .close 11 0x51622130321021656194615251a791a651a4a5646152
private theorem box12442_14_gram18_checked : box12442_14_gram18.checkToFrom row12442Orientation.signs (fun _ => false) box12442_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box12442_14_gram18_run (by decide +kernel)

def box12442_14_gram14 : Tree 12 := .split 6 0xa57151a761a451a4a964a564 5 6 (93654743833775) box12442_14_gram15 box12442_14_gram18
private theorem box12442_14_gram14_checked : box12442_14_gram14.checkToFrom row12442Orientation.signs (fun _ => false) box12442_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box12442_14_gram14_run box12442_14_gram14_left_eq box12442_14_gram14_right_eq box12442_14_gram15_checked box12442_14_gram18_checked

def box12442_14_gram12 : Tree 12 := .split 1 0xb265 4 6 (-93654743833776) box12442_14_gram13 box12442_14_gram14
private theorem box12442_14_gram12_checked : box12442_14_gram12.checkToFrom row12442Orientation.signs (fun _ => false) box12442_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box12442_14_gram12_run box12442_14_gram12_left_eq box12442_14_gram12_right_eq box12442_14_gram13_checked box12442_14_gram14_checked

def box12442_14_gram10 : Tree 12 := .split 1 0x86b4 5 6 (72029283308753) box12442_14_gram11 box12442_14_gram12
private theorem box12442_14_gram10_checked : box12442_14_gram10.checkToFrom row12442Orientation.signs (fun _ => false) box12442_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box12442_14_gram10_run box12442_14_gram10_left_eq box12442_14_gram10_right_eq box12442_14_gram11_checked box12442_14_gram12_checked

private def box12442_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_14_gram9_right.bind (run row12442Orientation.signs 3 0xa96464a9a964))).map Grid.toRows)
private def box12442_14_gram19_run0 : Option (Grid 12) := box12442_14_gram19_run0Rows.map Grid.ofRows
private theorem box12442_14_gram19_run0_eq : (box12442_14_gram9_right.bind (run row12442Orientation.signs 3 0xa96464a9a964)) = box12442_14_gram19_run0 := by decide +kernel

private theorem box12442_14_gram19_run : box12442_14_gram9_right.bind (run row12442Orientation.signs 3 0xa96464a9a964) = box12442_14_gram19_run0 :=
  box12442_14_gram19_run0_eq

def box12442_14_gram19 : Tree 12 := .close 3 0xa96464a9a964
private theorem box12442_14_gram19_checked : box12442_14_gram19.checkToFrom row12442Orientation.signs (fun _ => false) box12442_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box12442_14_gram19_run (by decide +kernel)

def box12442_14_gram9 : Tree 12 := .split 0 0x0 4 6 (-72029283308754) box12442_14_gram10 box12442_14_gram19
private theorem box12442_14_gram9_checked : box12442_14_gram9.checkToFrom row12442Orientation.signs (fun _ => false) box12442_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box12442_14_gram9_run box12442_14_gram9_left_eq box12442_14_gram9_right_eq box12442_14_gram10_checked box12442_14_gram19_checked

private def box12442_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_14_gram8_right.bind (run row12442Orientation.signs 25 0x5162615265712130321051766175216551a46152a59651767695a9656152a57151a76597617597a451a4a5b6a96597657465))).map Grid.toRows)
private def box12442_14_gram20_run0 : Option (Grid 12) := box12442_14_gram20_run0Rows.map Grid.ofRows
private theorem box12442_14_gram20_run0_eq : (box12442_14_gram8_right.bind (run row12442Orientation.signs 25 0x5162615265712130321051766175216551a46152a59651767695a9656152a57151a76597617597a451a4a5b6a96597657465)) = box12442_14_gram20_run0 := by decide +kernel

private theorem box12442_14_gram20_run : box12442_14_gram8_right.bind (run row12442Orientation.signs 25 0x5162615265712130321051766175216551a46152a59651767695a9656152a57151a76597617597a451a4a5b6a96597657465) = box12442_14_gram20_run0 :=
  box12442_14_gram20_run0_eq

def box12442_14_gram20 : Tree 12 := .close 25 0x5162615265712130321051766175216551a46152a59651767695a9656152a57151a76597617597a451a4a5b6a96597657465
private theorem box12442_14_gram20_checked : box12442_14_gram20.checkToFrom row12442Orientation.signs (fun _ => false) box12442_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box12442_14_gram20_run (by decide +kernel)

def box12442_14_gram8 : Tree 12 := .split 0 0x0 5 6 (115280204358797) box12442_14_gram9 box12442_14_gram20
private theorem box12442_14_gram8_checked : box12442_14_gram8.checkToFrom row12442Orientation.signs (fun _ => false) box12442_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box12442_14_gram8_run box12442_14_gram8_left_eq box12442_14_gram8_right_eq box12442_14_gram9_checked box12442_14_gram20_checked

def box12442_14_gram0 : Tree 12 := .split 7 0x2130327070323270b1a44253a372 4 6 (-115280204358798) box12442_14_gram1 box12442_14_gram8
private theorem box12442_14_gram0_checked : box12442_14_gram0.checkToFrom row12442Orientation.signs (fun _ => false) box12442_14_start = true :=
  Tree.checkToFrom_split_eq box12442_14_gram0_run box12442_14_gram0_left_eq box12442_14_gram0_right_eq box12442_14_gram1_checked box12442_14_gram8_checked

def box12442_14 : CoherenceTree 12 := .box box12442_14_gram0

theorem box12442_14_checked : box12442_14.withAngles row12442Pattern row12442Orientation.signs row12442Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12442Pattern) (s := row12442Orientation.signs) (cuts := row12442Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12442_14_gram0)
    box12442_14_start_eq box12442_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
