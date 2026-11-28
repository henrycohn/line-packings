module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12442 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12442_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12442Pattern row12442Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box12442_5_start : Option (Grid 12) := box12442_5_startRows.map Grid.ofRows
private theorem box12442_5_start_eq : (some (angleStart row12442Pattern row12442Cuts (205635062673177, 206004498580110))) = box12442_5_start := by decide +kernel

private def box12442_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_5_start.bind (run row12442Orientation.signs 3 0x2130b1a43270))).map Grid.toRows)
private def box12442_5_gram0_run0 : Option (Grid 12) := box12442_5_gram0_run0Rows.map Grid.ofRows
private theorem box12442_5_gram0_run0_eq : (box12442_5_start.bind (run row12442Orientation.signs 3 0x2130b1a43270)) = box12442_5_gram0_run0 := by decide +kernel

private theorem box12442_5_gram0_run : box12442_5_start.bind (run row12442Orientation.signs 3 0x2130b1a43270) = box12442_5_gram0_run0 :=
  box12442_5_gram0_run0_eq

private def box12442_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_5_gram0_run0 0 0 4 6 (-112494026408898) false).map Grid.toRows)
private def box12442_5_gram0_left : Option (Grid 12) := box12442_5_gram0_leftRows.map Grid.ofRows
private theorem box12442_5_gram0_left_eq : splitChild? row12442Orientation.signs box12442_5_gram0_run0 0 0 4 6 (-112494026408898) false = box12442_5_gram0_left := by decide +kernel

private def box12442_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_5_gram0_run0 0 0 4 6 (-112494026408898) true).map Grid.toRows)
private def box12442_5_gram0_right : Option (Grid 12) := box12442_5_gram0_rightRows.map Grid.ofRows
private theorem box12442_5_gram0_right_eq : splitChild? row12442Orientation.signs box12442_5_gram0_run0 0 0 4 6 (-112494026408898) true = box12442_5_gram0_right := by decide +kernel

private def box12442_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_5_gram0_left.bind (run row12442Orientation.signs 2 0x6594b264))).map Grid.toRows)
private def box12442_5_gram1_run0 : Option (Grid 12) := box12442_5_gram1_run0Rows.map Grid.ofRows
private theorem box12442_5_gram1_run0_eq : (box12442_5_gram0_left.bind (run row12442Orientation.signs 2 0x6594b264)) = box12442_5_gram1_run0 := by decide +kernel

private theorem box12442_5_gram1_run : box12442_5_gram0_left.bind (run row12442Orientation.signs 2 0x6594b264) = box12442_5_gram1_run0 :=
  box12442_5_gram1_run0_eq

private def box12442_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_5_gram1_run0 0 0 5 6 (81667850810512) false).map Grid.toRows)
private def box12442_5_gram1_left : Option (Grid 12) := box12442_5_gram1_leftRows.map Grid.ofRows
private theorem box12442_5_gram1_left_eq : splitChild? row12442Orientation.signs box12442_5_gram1_run0 0 0 5 6 (81667850810512) false = box12442_5_gram1_left := by decide +kernel

private def box12442_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_5_gram1_run0 0 0 5 6 (81667850810512) true).map Grid.toRows)
private def box12442_5_gram1_right : Option (Grid 12) := box12442_5_gram1_rightRows.map Grid.ofRows
private theorem box12442_5_gram1_right_eq : splitChild? row12442Orientation.signs box12442_5_gram1_run0 0 0 5 6 (81667850810512) true = box12442_5_gram1_right := by decide +kernel

private theorem box12442_5_gram2_run : box12442_5_gram1_left.bind (run row12442Orientation.signs 0 0x0) = box12442_5_gram1_left :=
  run_from_zero row12442Orientation.signs 0 box12442_5_gram1_left

private def box12442_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_5_gram1_left 0 0 4 6 (-159249262494504) false).map Grid.toRows)
private def box12442_5_gram2_left : Option (Grid 12) := box12442_5_gram2_leftRows.map Grid.ofRows
private theorem box12442_5_gram2_left_eq : splitChild? row12442Orientation.signs box12442_5_gram1_left 0 0 4 6 (-159249262494504) false = box12442_5_gram2_left := by decide +kernel

private def box12442_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_5_gram1_left 0 0 4 6 (-159249262494504) true).map Grid.toRows)
private def box12442_5_gram2_right : Option (Grid 12) := box12442_5_gram2_rightRows.map Grid.ofRows
private theorem box12442_5_gram2_right_eq : splitChild? row12442Orientation.signs box12442_5_gram1_left 0 0 4 6 (-159249262494504) true = box12442_5_gram2_right := by decide +kernel

private def box12442_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_5_gram2_left.bind (run row12442Orientation.signs 1 0xb264))).map Grid.toRows)
private def box12442_5_gram3_run0 : Option (Grid 12) := box12442_5_gram3_run0Rows.map Grid.ofRows
private theorem box12442_5_gram3_run0_eq : (box12442_5_gram2_left.bind (run row12442Orientation.signs 1 0xb264)) = box12442_5_gram3_run0 := by decide +kernel

private theorem box12442_5_gram3_run : box12442_5_gram2_left.bind (run row12442Orientation.signs 1 0xb264) = box12442_5_gram3_run0 :=
  box12442_5_gram3_run0_eq

def box12442_5_gram3 : Tree 12 := .close 1 0xb264
private theorem box12442_5_gram3_checked : box12442_5_gram3.checkToFrom row12442Orientation.signs (fun _ => false) box12442_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box12442_5_gram3_run (by decide +kernel)

private def box12442_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_5_gram2_right.bind (run row12442Orientation.signs 1 0xa964))).map Grid.toRows)
private def box12442_5_gram4_run0 : Option (Grid 12) := box12442_5_gram4_run0Rows.map Grid.ofRows
private theorem box12442_5_gram4_run0_eq : (box12442_5_gram2_right.bind (run row12442Orientation.signs 1 0xa964)) = box12442_5_gram4_run0 := by decide +kernel

private theorem box12442_5_gram4_run : box12442_5_gram2_right.bind (run row12442Orientation.signs 1 0xa964) = box12442_5_gram4_run0 :=
  box12442_5_gram4_run0_eq

private def box12442_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_5_gram4_run0 0 0 5 6 (50325702524099) false).map Grid.toRows)
private def box12442_5_gram4_left : Option (Grid 12) := box12442_5_gram4_leftRows.map Grid.ofRows
private theorem box12442_5_gram4_left_eq : splitChild? row12442Orientation.signs box12442_5_gram4_run0 0 0 5 6 (50325702524099) false = box12442_5_gram4_left := by decide +kernel

private def box12442_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_5_gram4_run0 0 0 5 6 (50325702524099) true).map Grid.toRows)
private def box12442_5_gram4_right : Option (Grid 12) := box12442_5_gram4_rightRows.map Grid.ofRows
private theorem box12442_5_gram4_right_eq : splitChild? row12442Orientation.signs box12442_5_gram4_run0 0 0 5 6 (50325702524099) true = box12442_5_gram4_right := by decide +kernel

private def box12442_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_5_gram4_left.bind (run row12442Orientation.signs 1 0xb652))).map Grid.toRows)
private def box12442_5_gram5_run0 : Option (Grid 12) := box12442_5_gram5_run0Rows.map Grid.ofRows
private theorem box12442_5_gram5_run0_eq : (box12442_5_gram4_left.bind (run row12442Orientation.signs 1 0xb652)) = box12442_5_gram5_run0 := by decide +kernel

private theorem box12442_5_gram5_run : box12442_5_gram4_left.bind (run row12442Orientation.signs 1 0xb652) = box12442_5_gram5_run0 :=
  box12442_5_gram5_run0_eq

def box12442_5_gram5 : Tree 12 := .close 1 0xb652
private theorem box12442_5_gram5_checked : box12442_5_gram5.checkToFrom row12442Orientation.signs (fun _ => false) box12442_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box12442_5_gram5_run (by decide +kernel)

private def box12442_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_5_gram4_right.bind (run row12442Orientation.signs 6 0x6194917297a497657465b265))).map Grid.toRows)
private def box12442_5_gram6_run0 : Option (Grid 12) := box12442_5_gram6_run0Rows.map Grid.ofRows
private theorem box12442_5_gram6_run0_eq : (box12442_5_gram4_right.bind (run row12442Orientation.signs 6 0x6194917297a497657465b265)) = box12442_5_gram6_run0 := by decide +kernel

private theorem box12442_5_gram6_run : box12442_5_gram4_right.bind (run row12442Orientation.signs 6 0x6194917297a497657465b265) = box12442_5_gram6_run0 :=
  box12442_5_gram6_run0_eq

private def box12442_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_5_gram6_run0 0 0 4 6 (-135871644451701) false).map Grid.toRows)
private def box12442_5_gram6_left : Option (Grid 12) := box12442_5_gram6_leftRows.map Grid.ofRows
private theorem box12442_5_gram6_left_eq : splitChild? row12442Orientation.signs box12442_5_gram6_run0 0 0 4 6 (-135871644451701) false = box12442_5_gram6_left := by decide +kernel

private def box12442_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_5_gram6_run0 0 0 4 6 (-135871644451701) true).map Grid.toRows)
private def box12442_5_gram6_right : Option (Grid 12) := box12442_5_gram6_rightRows.map Grid.ofRows
private theorem box12442_5_gram6_right_eq : splitChild? row12442Orientation.signs box12442_5_gram6_run0 0 0 4 6 (-135871644451701) true = box12442_5_gram6_right := by decide +kernel

private def box12442_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_5_gram6_left.bind (run row12442Orientation.signs 15 0xb162b15261522130321051a721a6a596a296a27621756194a964b1645164))).map Grid.toRows)
private def box12442_5_gram7_run0 : Option (Grid 12) := box12442_5_gram7_run0Rows.map Grid.ofRows
private theorem box12442_5_gram7_run0_eq : (box12442_5_gram6_left.bind (run row12442Orientation.signs 15 0xb162b15261522130321051a721a6a596a296a27621756194a964b1645164)) = box12442_5_gram7_run0 := by decide +kernel

private theorem box12442_5_gram7_run : box12442_5_gram6_left.bind (run row12442Orientation.signs 15 0xb162b15261522130321051a721a6a596a296a27621756194a964b1645164) = box12442_5_gram7_run0 :=
  box12442_5_gram7_run0_eq

def box12442_5_gram7 : Tree 12 := .close 15 0xb162b15261522130321051a721a6a596a296a27621756194a964b1645164
private theorem box12442_5_gram7_checked : box12442_5_gram7.checkToFrom row12442Orientation.signs (fun _ => false) box12442_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box12442_5_gram7_run (by decide +kernel)

private def box12442_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_5_gram6_right.bind (run row12442Orientation.signs 14 0x21b661b4b164b162b15261522130321051a72197a59697a46194a964))).map Grid.toRows)
private def box12442_5_gram8_run0 : Option (Grid 12) := box12442_5_gram8_run0Rows.map Grid.ofRows
private theorem box12442_5_gram8_run0_eq : (box12442_5_gram6_right.bind (run row12442Orientation.signs 14 0x21b661b4b164b162b15261522130321051a72197a59697a46194a964)) = box12442_5_gram8_run0 := by decide +kernel

private theorem box12442_5_gram8_run : box12442_5_gram6_right.bind (run row12442Orientation.signs 14 0x21b661b4b164b162b15261522130321051a72197a59697a46194a964) = box12442_5_gram8_run0 :=
  box12442_5_gram8_run0_eq

def box12442_5_gram8 : Tree 12 := .close 14 0x21b661b4b164b162b15261522130321051a72197a59697a46194a964
private theorem box12442_5_gram8_checked : box12442_5_gram8.checkToFrom row12442Orientation.signs (fun _ => false) box12442_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box12442_5_gram8_run (by decide +kernel)

def box12442_5_gram6 : Tree 12 := .split 6 0x6194917297a497657465b265 4 6 (-135871644451701) box12442_5_gram7 box12442_5_gram8
private theorem box12442_5_gram6_checked : box12442_5_gram6.checkToFrom row12442Orientation.signs (fun _ => false) box12442_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box12442_5_gram6_run box12442_5_gram6_left_eq box12442_5_gram6_right_eq box12442_5_gram7_checked box12442_5_gram8_checked

def box12442_5_gram4 : Tree 12 := .split 1 0xa964 5 6 (50325702524099) box12442_5_gram5 box12442_5_gram6
private theorem box12442_5_gram4_checked : box12442_5_gram4.checkToFrom row12442Orientation.signs (fun _ => false) box12442_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box12442_5_gram4_run box12442_5_gram4_left_eq box12442_5_gram4_right_eq box12442_5_gram5_checked box12442_5_gram6_checked

def box12442_5_gram2 : Tree 12 := .split 0 0x0 4 6 (-159249262494504) box12442_5_gram3 box12442_5_gram4
private theorem box12442_5_gram2_checked : box12442_5_gram2.checkToFrom row12442Orientation.signs (fun _ => false) box12442_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box12442_5_gram2_run box12442_5_gram2_left_eq box12442_5_gram2_right_eq box12442_5_gram3_checked box12442_5_gram4_checked

private def box12442_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_5_gram1_right.bind (run row12442Orientation.signs 32 0x516265212130321021b651766194615221b651766475b1a2b152615276a1654121303210a27651762176615276a121303210219771546152213097a451643240a96561949172a571403151a797a451a4a57443716495a96574654265))).map Grid.toRows)
private def box12442_5_gram9_run0 : Option (Grid 12) := box12442_5_gram9_run0Rows.map Grid.ofRows
private theorem box12442_5_gram9_run0_eq : (box12442_5_gram1_right.bind (run row12442Orientation.signs 32 0x516265212130321021b651766194615221b651766475b1a2b152615276a1654121303210a27651762176615276a121303210219771546152213097a451643240a96561949172a571403151a797a451a4a57443716495a96574654265)) = box12442_5_gram9_run0 := by decide +kernel

private def box12442_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_5_gram9_run0.bind (run row12442Orientation.signs 14 0x516265212130321021b651766194615221b651766475b1a2b1526152))).map Grid.toRows)
private def box12442_5_gram9_run32 : Option (Grid 12) := box12442_5_gram9_run32Rows.map Grid.ofRows
private theorem box12442_5_gram9_run32_eq : (box12442_5_gram9_run0.bind (run row12442Orientation.signs 14 0x516265212130321021b651766194615221b651766475b1a2b1526152)) = box12442_5_gram9_run32 := by decide +kernel

private theorem box12442_5_gram9_run : box12442_5_gram1_right.bind (run row12442Orientation.signs 46 0x516265212130321021b651766194615221b651766475b1a2b152615276a1654121303210a27651762176615276a121303210219771546152213097a451643240a96561949172a571403151a797a451a4a57443716495a96574654265) = box12442_5_gram9_run32 :=
  run_from_eq row12442Orientation.signs 32 14 0x516265212130321021b651766194615221b651766475b1a2b152615276a1654121303210a27651762176615276a121303210219771546152213097a451643240a96561949172a571403151a797a451a4a57443716495a96574654265 box12442_5_gram9_run0_eq (box12442_5_gram9_run32_eq)

def box12442_5_gram9 : Tree 12 := .close 46 0x516265212130321021b651766194615221b651766475b1a2b152615276a1654121303210a27651762176615276a121303210219771546152213097a451643240a96561949172a571403151a797a451a4a57443716495a96574654265
private theorem box12442_5_gram9_checked : box12442_5_gram9.checkToFrom row12442Orientation.signs (fun _ => false) box12442_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box12442_5_gram9_run (by decide +kernel)

def box12442_5_gram1 : Tree 12 := .split 2 0x6594b264 5 6 (81667850810512) box12442_5_gram2 box12442_5_gram9
private theorem box12442_5_gram1_checked : box12442_5_gram1.checkToFrom row12442Orientation.signs (fun _ => false) box12442_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box12442_5_gram1_run box12442_5_gram1_left_eq box12442_5_gram1_right_eq box12442_5_gram2_checked box12442_5_gram9_checked

private theorem box12442_5_gram10_run : box12442_5_gram0_right.bind (run row12442Orientation.signs 0 0x0) = box12442_5_gram0_right :=
  run_from_zero row12442Orientation.signs 0 box12442_5_gram0_right

private def box12442_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_5_gram0_right 0 0 5 6 (112494026408898) false).map Grid.toRows)
private def box12442_5_gram10_left : Option (Grid 12) := box12442_5_gram10_leftRows.map Grid.ofRows
private theorem box12442_5_gram10_left_eq : splitChild? row12442Orientation.signs box12442_5_gram0_right 0 0 5 6 (112494026408898) false = box12442_5_gram10_left := by decide +kernel

private def box12442_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_5_gram0_right 0 0 5 6 (112494026408898) true).map Grid.toRows)
private def box12442_5_gram10_right : Option (Grid 12) := box12442_5_gram10_rightRows.map Grid.ofRows
private theorem box12442_5_gram10_right_eq : splitChild? row12442Orientation.signs box12442_5_gram0_right 0 0 5 6 (112494026408898) true = box12442_5_gram10_right := by decide +kernel

private theorem box12442_5_gram11_run : box12442_5_gram10_left.bind (run row12442Orientation.signs 0 0x0) = box12442_5_gram10_left :=
  run_from_zero row12442Orientation.signs 0 box12442_5_gram10_left

private def box12442_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_5_gram10_left 0 0 4 6 (-65738790323292) false).map Grid.toRows)
private def box12442_5_gram11_left : Option (Grid 12) := box12442_5_gram11_leftRows.map Grid.ofRows
private theorem box12442_5_gram11_left_eq : splitChild? row12442Orientation.signs box12442_5_gram10_left 0 0 4 6 (-65738790323292) false = box12442_5_gram11_left := by decide +kernel

private def box12442_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_5_gram10_left 0 0 4 6 (-65738790323292) true).map Grid.toRows)
private def box12442_5_gram11_right : Option (Grid 12) := box12442_5_gram11_rightRows.map Grid.ofRows
private theorem box12442_5_gram11_right_eq : splitChild? row12442Orientation.signs box12442_5_gram10_left 0 0 4 6 (-65738790323292) true = box12442_5_gram11_right := by decide +kernel

private def box12442_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_5_gram11_left.bind (run row12442Orientation.signs 1 0xa964))).map Grid.toRows)
private def box12442_5_gram12_run0 : Option (Grid 12) := box12442_5_gram12_run0Rows.map Grid.ofRows
private theorem box12442_5_gram12_run0_eq : (box12442_5_gram11_left.bind (run row12442Orientation.signs 1 0xa964)) = box12442_5_gram12_run0 := by decide +kernel

private theorem box12442_5_gram12_run : box12442_5_gram11_left.bind (run row12442Orientation.signs 1 0xa964) = box12442_5_gram12_run0 :=
  box12442_5_gram12_run0_eq

private def box12442_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_5_gram12_run0 0 0 5 6 (65738790323292) false).map Grid.toRows)
private def box12442_5_gram12_left : Option (Grid 12) := box12442_5_gram12_leftRows.map Grid.ofRows
private theorem box12442_5_gram12_left_eq : splitChild? row12442Orientation.signs box12442_5_gram12_run0 0 0 5 6 (65738790323292) false = box12442_5_gram12_left := by decide +kernel

private def box12442_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_5_gram12_run0 0 0 5 6 (65738790323292) true).map Grid.toRows)
private def box12442_5_gram12_right : Option (Grid 12) := box12442_5_gram12_rightRows.map Grid.ofRows
private theorem box12442_5_gram12_right_eq : splitChild? row12442Orientation.signs box12442_5_gram12_run0 0 0 5 6 (65738790323292) true = box12442_5_gram12_right := by decide +kernel

private def box12442_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_5_gram12_left.bind (run row12442Orientation.signs 16 0x7465b26565b2b26565b242b6b465b26565b2b26565b2b26565b2b952a596b265))).map Grid.toRows)
private def box12442_5_gram13_run0 : Option (Grid 12) := box12442_5_gram13_run0Rows.map Grid.ofRows
private theorem box12442_5_gram13_run0_eq : (box12442_5_gram12_left.bind (run row12442Orientation.signs 16 0x7465b26565b2b26565b242b6b465b26565b2b26565b2b26565b2b952a596b265)) = box12442_5_gram13_run0 := by decide +kernel

private theorem box12442_5_gram13_run : box12442_5_gram12_left.bind (run row12442Orientation.signs 16 0x7465b26565b2b26565b242b6b465b26565b2b26565b2b26565b2b952a596b265) = box12442_5_gram13_run0 :=
  box12442_5_gram13_run0_eq

private def box12442_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_5_gram13_run0 0 0 4 6 (-89116408366095) false).map Grid.toRows)
private def box12442_5_gram13_left : Option (Grid 12) := box12442_5_gram13_leftRows.map Grid.ofRows
private theorem box12442_5_gram13_left_eq : splitChild? row12442Orientation.signs box12442_5_gram13_run0 0 0 4 6 (-89116408366095) false = box12442_5_gram13_left := by decide +kernel

private def box12442_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_5_gram13_run0 0 0 4 6 (-89116408366095) true).map Grid.toRows)
private def box12442_5_gram13_right : Option (Grid 12) := box12442_5_gram13_rightRows.map Grid.ofRows
private theorem box12442_5_gram13_right_eq : splitChild? row12442Orientation.signs box12442_5_gram13_run0 0 0 4 6 (-89116408366095) true = box12442_5_gram13_right := by decide +kernel

private def box12442_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_5_gram13_left.bind (run row12442Orientation.signs 23 0x9283924343929382934243212130321082b993b8219792b682b697a5b9659765426586b497a495a4a964a56465b2))).map Grid.toRows)
private def box12442_5_gram14_run0 : Option (Grid 12) := box12442_5_gram14_run0Rows.map Grid.ofRows
private theorem box12442_5_gram14_run0_eq : (box12442_5_gram13_left.bind (run row12442Orientation.signs 23 0x9283924343929382934243212130321082b993b8219792b682b697a5b9659765426586b497a495a4a964a56465b2)) = box12442_5_gram14_run0 := by decide +kernel

private theorem box12442_5_gram14_run : box12442_5_gram13_left.bind (run row12442Orientation.signs 23 0x9283924343929382934243212130321082b993b8219792b682b697a5b9659765426586b497a495a4a964a56465b2) = box12442_5_gram14_run0 :=
  box12442_5_gram14_run0_eq

def box12442_5_gram14 : Tree 12 := .close 23 0x9283924343929382934243212130321082b993b8219792b682b697a5b9659765426586b497a495a4a964a56465b2
private theorem box12442_5_gram14_checked : box12442_5_gram14.checkToFrom row12442Orientation.signs (fun _ => false) box12442_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box12442_5_gram14_run (by decide +kernel)

private def box12442_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_5_gram13_right.bind (run row12442Orientation.signs 23 0x93209310321093b890b89065215490b29172b0626052504290414031432051a792b6b965426597a495a4a5644031))).map Grid.toRows)
private def box12442_5_gram15_run0 : Option (Grid 12) := box12442_5_gram15_run0Rows.map Grid.ofRows
private theorem box12442_5_gram15_run0_eq : (box12442_5_gram13_right.bind (run row12442Orientation.signs 23 0x93209310321093b890b89065215490b29172b0626052504290414031432051a792b6b965426597a495a4a5644031)) = box12442_5_gram15_run0 := by decide +kernel

private theorem box12442_5_gram15_run : box12442_5_gram13_right.bind (run row12442Orientation.signs 23 0x93209310321093b890b89065215490b29172b0626052504290414031432051a792b6b965426597a495a4a5644031) = box12442_5_gram15_run0 :=
  box12442_5_gram15_run0_eq

def box12442_5_gram15 : Tree 12 := .close 23 0x93209310321093b890b89065215490b29172b0626052504290414031432051a792b6b965426597a495a4a5644031
private theorem box12442_5_gram15_checked : box12442_5_gram15.checkToFrom row12442Orientation.signs (fun _ => false) box12442_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box12442_5_gram15_run (by decide +kernel)

def box12442_5_gram13 : Tree 12 := .split 16 0x7465b26565b2b26565b242b6b465b26565b2b26565b2b26565b2b952a596b265 4 6 (-89116408366095) box12442_5_gram14 box12442_5_gram15
private theorem box12442_5_gram13_checked : box12442_5_gram13.checkToFrom row12442Orientation.signs (fun _ => false) box12442_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box12442_5_gram13_run box12442_5_gram13_left_eq box12442_5_gram13_right_eq box12442_5_gram14_checked box12442_5_gram15_checked

private def box12442_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_5_gram12_right.bind (run row12442Orientation.signs 4 0x917297a47465b265))).map Grid.toRows)
private def box12442_5_gram16_run0 : Option (Grid 12) := box12442_5_gram16_run0Rows.map Grid.ofRows
private theorem box12442_5_gram16_run0_eq : (box12442_5_gram12_right.bind (run row12442Orientation.signs 4 0x917297a47465b265)) = box12442_5_gram16_run0 := by decide +kernel

private theorem box12442_5_gram16_run : box12442_5_gram12_right.bind (run row12442Orientation.signs 4 0x917297a47465b265) = box12442_5_gram16_run0 :=
  box12442_5_gram16_run0_eq

private def box12442_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_5_gram16_run0 0 0 4 6 (-89116408366095) false).map Grid.toRows)
private def box12442_5_gram16_left : Option (Grid 12) := box12442_5_gram16_leftRows.map Grid.ofRows
private theorem box12442_5_gram16_left_eq : splitChild? row12442Orientation.signs box12442_5_gram16_run0 0 0 4 6 (-89116408366095) false = box12442_5_gram16_left := by decide +kernel

private def box12442_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_5_gram16_run0 0 0 4 6 (-89116408366095) true).map Grid.toRows)
private def box12442_5_gram16_right : Option (Grid 12) := box12442_5_gram16_rightRows.map Grid.ofRows
private theorem box12442_5_gram16_right_eq : splitChild? row12442Orientation.signs box12442_5_gram16_run0 0 0 4 6 (-89116408366095) true = box12442_5_gram16_right := by decide +kernel

private def box12442_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_5_gram16_left.bind (run row12442Orientation.signs 32 0x76527632653276a172a1a261632153212130321021b6a1b461b4b1a2637276a1b2a1a2612130321021b6ba96b9a4b164b1526152a2712130321051a7219797a4a194619451649172746597a46194a964a564))).map Grid.toRows)
private def box12442_5_gram17_run0 : Option (Grid 12) := box12442_5_gram17_run0Rows.map Grid.ofRows
private theorem box12442_5_gram17_run0_eq : (box12442_5_gram16_left.bind (run row12442Orientation.signs 32 0x76527632653276a172a1a261632153212130321021b6a1b461b4b1a2637276a1b2a1a2612130321021b6ba96b9a4b164b1526152a2712130321051a7219797a4a194619451649172746597a46194a964a564)) = box12442_5_gram17_run0 := by decide +kernel

private def box12442_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_5_gram17_run0.bind (run row12442Orientation.signs 9 0x76527632653276a172a1a261632153212130))).map Grid.toRows)
private def box12442_5_gram17_run32 : Option (Grid 12) := box12442_5_gram17_run32Rows.map Grid.ofRows
private theorem box12442_5_gram17_run32_eq : (box12442_5_gram17_run0.bind (run row12442Orientation.signs 9 0x76527632653276a172a1a261632153212130)) = box12442_5_gram17_run32 := by decide +kernel

private theorem box12442_5_gram17_run : box12442_5_gram16_left.bind (run row12442Orientation.signs 41 0x76527632653276a172a1a261632153212130321021b6a1b461b4b1a2637276a1b2a1a2612130321021b6ba96b9a4b164b1526152a2712130321051a7219797a4a194619451649172746597a46194a964a564) = box12442_5_gram17_run32 :=
  run_from_eq row12442Orientation.signs 32 9 0x76527632653276a172a1a261632153212130321021b6a1b461b4b1a2637276a1b2a1a2612130321021b6ba96b9a4b164b1526152a2712130321051a7219797a4a194619451649172746597a46194a964a564 box12442_5_gram17_run0_eq (box12442_5_gram17_run32_eq)

def box12442_5_gram17 : Tree 12 := .close 41 0x76527632653276a172a1a261632153212130321021b6a1b461b4b1a2637276a1b2a1a2612130321021b6ba96b9a4b164b1526152a2712130321051a7219797a4a194619451649172746597a46194a964a564
private theorem box12442_5_gram17_checked : box12442_5_gram17.checkToFrom row12442Orientation.signs (fun _ => false) box12442_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box12442_5_gram17_run (by decide +kernel)

private def box12442_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_5_gram16_right.bind (run row12442Orientation.signs 2 0x51a7a564))).map Grid.toRows)
private def box12442_5_gram18_run0 : Option (Grid 12) := box12442_5_gram18_run0Rows.map Grid.ofRows
private theorem box12442_5_gram18_run0_eq : (box12442_5_gram16_right.bind (run row12442Orientation.signs 2 0x51a7a564)) = box12442_5_gram18_run0 := by decide +kernel

private theorem box12442_5_gram18_run : box12442_5_gram16_right.bind (run row12442Orientation.signs 2 0x51a7a564) = box12442_5_gram18_run0 :=
  box12442_5_gram18_run0_eq

private def box12442_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_5_gram18_run0 0 0 5 6 (89116408366095) false).map Grid.toRows)
private def box12442_5_gram18_left : Option (Grid 12) := box12442_5_gram18_leftRows.map Grid.ofRows
private theorem box12442_5_gram18_left_eq : splitChild? row12442Orientation.signs box12442_5_gram18_run0 0 0 5 6 (89116408366095) false = box12442_5_gram18_left := by decide +kernel

private def box12442_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_5_gram18_run0 0 0 5 6 (89116408366095) true).map Grid.toRows)
private def box12442_5_gram18_right : Option (Grid 12) := box12442_5_gram18_rightRows.map Grid.ofRows
private theorem box12442_5_gram18_right_eq : splitChild? row12442Orientation.signs box12442_5_gram18_run0 0 0 5 6 (89116408366095) true = box12442_5_gram18_right := by decide +kernel

private def box12442_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_5_gram18_left.bind (run row12442Orientation.signs 32 0x51646152213051646152324121305164615251646152324121303241213032412130324121305164324121306194917232412130432032414031426597a4437142b6b4657465b265))).map Grid.toRows)
private def box12442_5_gram19_run0 : Option (Grid 12) := box12442_5_gram19_run0Rows.map Grid.ofRows
private theorem box12442_5_gram19_run0_eq : (box12442_5_gram18_left.bind (run row12442Orientation.signs 32 0x51646152213051646152324121305164615251646152324121303241213032412130324121305164324121306194917232412130432032414031426597a4437142b6b4657465b265)) = box12442_5_gram19_run0 := by decide +kernel

private def box12442_5_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_5_gram19_run0.bind (run row12442Orientation.signs 4 0x5164615221305164))).map Grid.toRows)
private def box12442_5_gram19_run32 : Option (Grid 12) := box12442_5_gram19_run32Rows.map Grid.ofRows
private theorem box12442_5_gram19_run32_eq : (box12442_5_gram19_run0.bind (run row12442Orientation.signs 4 0x5164615221305164)) = box12442_5_gram19_run32 := by decide +kernel

private theorem box12442_5_gram19_run : box12442_5_gram18_left.bind (run row12442Orientation.signs 36 0x51646152213051646152324121305164615251646152324121303241213032412130324121305164324121306194917232412130432032414031426597a4437142b6b4657465b265) = box12442_5_gram19_run32 :=
  run_from_eq row12442Orientation.signs 32 4 0x51646152213051646152324121305164615251646152324121303241213032412130324121305164324121306194917232412130432032414031426597a4437142b6b4657465b265 box12442_5_gram19_run0_eq (box12442_5_gram19_run32_eq)

private def box12442_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_5_gram19_run32 0 0 4 6 (-77427599344694) false).map Grid.toRows)
private def box12442_5_gram19_left : Option (Grid 12) := box12442_5_gram19_leftRows.map Grid.ofRows
private theorem box12442_5_gram19_left_eq : splitChild? row12442Orientation.signs box12442_5_gram19_run32 0 0 4 6 (-77427599344694) false = box12442_5_gram19_left := by decide +kernel

private def box12442_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_5_gram19_run32 0 0 4 6 (-77427599344694) true).map Grid.toRows)
private def box12442_5_gram19_right : Option (Grid 12) := box12442_5_gram19_rightRows.map Grid.ofRows
private theorem box12442_5_gram19_right_eq : splitChild? row12442Orientation.signs box12442_5_gram19_run32 0 0 4 6 (-77427599344694) true = box12442_5_gram19_right := by decide +kernel

private def box12442_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_5_gram19_left.bind (run row12442Orientation.signs 14 0x6152213032102165516461522130321021b66194b1645164b1526152))).map Grid.toRows)
private def box12442_5_gram20_run0 : Option (Grid 12) := box12442_5_gram20_run0Rows.map Grid.ofRows
private theorem box12442_5_gram20_run0_eq : (box12442_5_gram19_left.bind (run row12442Orientation.signs 14 0x6152213032102165516461522130321021b66194b1645164b1526152)) = box12442_5_gram20_run0 := by decide +kernel

private theorem box12442_5_gram20_run : box12442_5_gram19_left.bind (run row12442Orientation.signs 14 0x6152213032102165516461522130321021b66194b1645164b1526152) = box12442_5_gram20_run0 :=
  box12442_5_gram20_run0_eq

def box12442_5_gram20 : Tree 12 := .close 14 0x6152213032102165516461522130321021b66194b1645164b1526152
private theorem box12442_5_gram20_checked : box12442_5_gram20.checkToFrom row12442Orientation.signs (fun _ => false) box12442_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box12442_5_gram20_run (by decide +kernel)

private def box12442_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_5_gram19_right.bind (run row12442Orientation.signs 14 0x51622130321021655164615221303210219561949564916451646152))).map Grid.toRows)
private def box12442_5_gram21_run0 : Option (Grid 12) := box12442_5_gram21_run0Rows.map Grid.ofRows
private theorem box12442_5_gram21_run0_eq : (box12442_5_gram19_right.bind (run row12442Orientation.signs 14 0x51622130321021655164615221303210219561949564916451646152)) = box12442_5_gram21_run0 := by decide +kernel

private theorem box12442_5_gram21_run : box12442_5_gram19_right.bind (run row12442Orientation.signs 14 0x51622130321021655164615221303210219561949564916451646152) = box12442_5_gram21_run0 :=
  box12442_5_gram21_run0_eq

def box12442_5_gram21 : Tree 12 := .close 14 0x51622130321021655164615221303210219561949564916451646152
private theorem box12442_5_gram21_checked : box12442_5_gram21.checkToFrom row12442Orientation.signs (fun _ => false) box12442_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box12442_5_gram21_run (by decide +kernel)

def box12442_5_gram19 : Tree 12 := .split 36 0x51646152213051646152324121305164615251646152324121303241213032412130324121305164324121306194917232412130432032414031426597a4437142b6b4657465b265 4 6 (-77427599344694) box12442_5_gram20 box12442_5_gram21
private theorem box12442_5_gram19_checked : box12442_5_gram19.checkToFrom row12442Orientation.signs (fun _ => false) box12442_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box12442_5_gram19_run box12442_5_gram19_left_eq box12442_5_gram19_right_eq box12442_5_gram20_checked box12442_5_gram21_checked

private def box12442_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_5_gram18_right.bind (run row12442Orientation.signs 20 0x516261522130321021b6b1a2b1526152a2612130321021b6a2766194b152615251a7b26551a4a564))).map Grid.toRows)
private def box12442_5_gram22_run0 : Option (Grid 12) := box12442_5_gram22_run0Rows.map Grid.ofRows
private theorem box12442_5_gram22_run0_eq : (box12442_5_gram18_right.bind (run row12442Orientation.signs 20 0x516261522130321021b6b1a2b1526152a2612130321021b6a2766194b152615251a7b26551a4a564)) = box12442_5_gram22_run0 := by decide +kernel

private theorem box12442_5_gram22_run : box12442_5_gram18_right.bind (run row12442Orientation.signs 20 0x516261522130321021b6b1a2b1526152a2612130321021b6a2766194b152615251a7b26551a4a564) = box12442_5_gram22_run0 :=
  box12442_5_gram22_run0_eq

def box12442_5_gram22 : Tree 12 := .close 20 0x516261522130321021b6b1a2b1526152a2612130321021b6a2766194b152615251a7b26551a4a564
private theorem box12442_5_gram22_checked : box12442_5_gram22.checkToFrom row12442Orientation.signs (fun _ => false) box12442_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box12442_5_gram22_run (by decide +kernel)

def box12442_5_gram18 : Tree 12 := .split 2 0x51a7a564 5 6 (89116408366095) box12442_5_gram19 box12442_5_gram22
private theorem box12442_5_gram18_checked : box12442_5_gram18.checkToFrom row12442Orientation.signs (fun _ => false) box12442_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box12442_5_gram18_run box12442_5_gram18_left_eq box12442_5_gram18_right_eq box12442_5_gram19_checked box12442_5_gram22_checked

def box12442_5_gram16 : Tree 12 := .split 4 0x917297a47465b265 4 6 (-89116408366095) box12442_5_gram17 box12442_5_gram18
private theorem box12442_5_gram16_checked : box12442_5_gram16.checkToFrom row12442Orientation.signs (fun _ => false) box12442_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box12442_5_gram16_run box12442_5_gram16_left_eq box12442_5_gram16_right_eq box12442_5_gram17_checked box12442_5_gram18_checked

def box12442_5_gram12 : Tree 12 := .split 1 0xa964 5 6 (65738790323292) box12442_5_gram13 box12442_5_gram16
private theorem box12442_5_gram12_checked : box12442_5_gram12.checkToFrom row12442Orientation.signs (fun _ => false) box12442_5_gram11_left = true :=
  Tree.checkToFrom_split_eq box12442_5_gram12_run box12442_5_gram12_left_eq box12442_5_gram12_right_eq box12442_5_gram13_checked box12442_5_gram16_checked

private def box12442_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_5_gram11_right.bind (run row12442Orientation.signs 12 0x64a9a96464a9a96464a9a96464a9a96464a9b9a461a4a964))).map Grid.toRows)
private def box12442_5_gram23_run0 : Option (Grid 12) := box12442_5_gram23_run0Rows.map Grid.ofRows
private theorem box12442_5_gram23_run0_eq : (box12442_5_gram11_right.bind (run row12442Orientation.signs 12 0x64a9a96464a9a96464a9a96464a9a96464a9b9a461a4a964)) = box12442_5_gram23_run0 := by decide +kernel

private theorem box12442_5_gram23_run : box12442_5_gram11_right.bind (run row12442Orientation.signs 12 0x64a9a96464a9a96464a9a96464a9a96464a9b9a461a4a964) = box12442_5_gram23_run0 :=
  box12442_5_gram23_run0_eq

private def box12442_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_5_gram23_run0 0 0 5 6 (65738790323292) false).map Grid.toRows)
private def box12442_5_gram23_left : Option (Grid 12) := box12442_5_gram23_leftRows.map Grid.ofRows
private theorem box12442_5_gram23_left_eq : splitChild? row12442Orientation.signs box12442_5_gram23_run0 0 0 5 6 (65738790323292) false = box12442_5_gram23_left := by decide +kernel

private def box12442_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_5_gram23_run0 0 0 5 6 (65738790323292) true).map Grid.toRows)
private def box12442_5_gram23_right : Option (Grid 12) := box12442_5_gram23_rightRows.map Grid.ofRows
private theorem box12442_5_gram23_right_eq : splitChild? row12442Orientation.signs box12442_5_gram23_run0 0 0 5 6 (65738790323292) true = box12442_5_gram23_right := by decide +kernel

private def box12442_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_5_gram23_left.bind (run row12442Orientation.signs 18 0x615251422130321051a7219792b697a5b965426597a495a4a56465b274a242b6a596b265))).map Grid.toRows)
private def box12442_5_gram24_run0 : Option (Grid 12) := box12442_5_gram24_run0Rows.map Grid.ofRows
private theorem box12442_5_gram24_run0_eq : (box12442_5_gram23_left.bind (run row12442Orientation.signs 18 0x615251422130321051a7219792b697a5b965426597a495a4a56465b274a242b6a596b265)) = box12442_5_gram24_run0 := by decide +kernel

private theorem box12442_5_gram24_run : box12442_5_gram23_left.bind (run row12442Orientation.signs 18 0x615251422130321051a7219792b697a5b965426597a495a4a56465b274a242b6a596b265) = box12442_5_gram24_run0 :=
  box12442_5_gram24_run0_eq

def box12442_5_gram24 : Tree 12 := .close 18 0x615251422130321051a7219792b697a5b965426597a495a4a56465b274a242b6a596b265
private theorem box12442_5_gram24_checked : box12442_5_gram24.checkToFrom row12442Orientation.signs (fun _ => false) box12442_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box12442_5_gram24_run (by decide +kernel)

private def box12442_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_5_gram23_right.bind (run row12442Orientation.signs 29 0x61522130321021b65164b15261522130321021b65164b15261522130321021b6b152615251a4a564b1645164615264a951a7b26551a4a964a564))).map Grid.toRows)
private def box12442_5_gram25_run0 : Option (Grid 12) := box12442_5_gram25_run0Rows.map Grid.ofRows
private theorem box12442_5_gram25_run0_eq : (box12442_5_gram23_right.bind (run row12442Orientation.signs 29 0x61522130321021b65164b15261522130321021b65164b15261522130321021b6b152615251a4a564b1645164615264a951a7b26551a4a964a564)) = box12442_5_gram25_run0 := by decide +kernel

private theorem box12442_5_gram25_run : box12442_5_gram23_right.bind (run row12442Orientation.signs 29 0x61522130321021b65164b15261522130321021b65164b15261522130321021b6b152615251a4a564b1645164615264a951a7b26551a4a964a564) = box12442_5_gram25_run0 :=
  box12442_5_gram25_run0_eq

def box12442_5_gram25 : Tree 12 := .close 29 0x61522130321021b65164b15261522130321021b65164b15261522130321021b6b152615251a4a564b1645164615264a951a7b26551a4a964a564
private theorem box12442_5_gram25_checked : box12442_5_gram25.checkToFrom row12442Orientation.signs (fun _ => false) box12442_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box12442_5_gram25_run (by decide +kernel)

def box12442_5_gram23 : Tree 12 := .split 12 0x64a9a96464a9a96464a9a96464a9a96464a9b9a461a4a964 5 6 (65738790323292) box12442_5_gram24 box12442_5_gram25
private theorem box12442_5_gram23_checked : box12442_5_gram23.checkToFrom row12442Orientation.signs (fun _ => false) box12442_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box12442_5_gram23_run box12442_5_gram23_left_eq box12442_5_gram23_right_eq box12442_5_gram24_checked box12442_5_gram25_checked

def box12442_5_gram11 : Tree 12 := .split 0 0x0 4 6 (-65738790323292) box12442_5_gram12 box12442_5_gram23
private theorem box12442_5_gram11_checked : box12442_5_gram11.checkToFrom row12442Orientation.signs (fun _ => false) box12442_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box12442_5_gram11_run box12442_5_gram11_left_eq box12442_5_gram11_right_eq box12442_5_gram12_checked box12442_5_gram23_checked

private theorem box12442_5_gram26_run : box12442_5_gram10_right.bind (run row12442Orientation.signs 0 0x0) = box12442_5_gram10_right :=
  run_from_zero row12442Orientation.signs 0 box12442_5_gram10_right

private def box12442_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_5_gram10_right 0 0 4 6 (-65738790323292) false).map Grid.toRows)
private def box12442_5_gram26_left : Option (Grid 12) := box12442_5_gram26_leftRows.map Grid.ofRows
private theorem box12442_5_gram26_left_eq : splitChild? row12442Orientation.signs box12442_5_gram10_right 0 0 4 6 (-65738790323292) false = box12442_5_gram26_left := by decide +kernel

private def box12442_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_5_gram10_right 0 0 4 6 (-65738790323292) true).map Grid.toRows)
private def box12442_5_gram26_right : Option (Grid 12) := box12442_5_gram26_rightRows.map Grid.ofRows
private theorem box12442_5_gram26_right_eq : splitChild? row12442Orientation.signs box12442_5_gram10_right 0 0 4 6 (-65738790323292) true = box12442_5_gram26_right := by decide +kernel

private def box12442_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_5_gram26_left.bind (run row12442Orientation.signs 27 0x71655162615265412130321051762176615276a12130321051766194917261522130321065972197769597a451a7746551a4a964a564))).map Grid.toRows)
private def box12442_5_gram27_run0 : Option (Grid 12) := box12442_5_gram27_run0Rows.map Grid.ofRows
private theorem box12442_5_gram27_run0_eq : (box12442_5_gram26_left.bind (run row12442Orientation.signs 27 0x71655162615265412130321051762176615276a12130321051766194917261522130321065972197769597a451a7746551a4a964a564)) = box12442_5_gram27_run0 := by decide +kernel

private theorem box12442_5_gram27_run : box12442_5_gram26_left.bind (run row12442Orientation.signs 27 0x71655162615265412130321051762176615276a12130321051766194917261522130321065972197769597a451a7746551a4a964a564) = box12442_5_gram27_run0 :=
  box12442_5_gram27_run0_eq

def box12442_5_gram27 : Tree 12 := .close 27 0x71655162615265412130321051762176615276a12130321051766194917261522130321065972197769597a451a7746551a4a964a564
private theorem box12442_5_gram27_checked : box12442_5_gram27.checkToFrom row12442Orientation.signs (fun _ => false) box12442_5_gram26_left = true :=
  Tree.checkToFrom_close_eq box12442_5_gram27_run (by decide +kernel)

private def box12442_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_5_gram26_right.bind (run row12442Orientation.signs 18 0x61755162615276212130321065a92176a96476546152a57164a951a761a451a4a964a564))).map Grid.toRows)
private def box12442_5_gram28_run0 : Option (Grid 12) := box12442_5_gram28_run0Rows.map Grid.ofRows
private theorem box12442_5_gram28_run0_eq : (box12442_5_gram26_right.bind (run row12442Orientation.signs 18 0x61755162615276212130321065a92176a96476546152a57164a951a761a451a4a964a564)) = box12442_5_gram28_run0 := by decide +kernel

private theorem box12442_5_gram28_run : box12442_5_gram26_right.bind (run row12442Orientation.signs 18 0x61755162615276212130321065a92176a96476546152a57164a951a761a451a4a964a564) = box12442_5_gram28_run0 :=
  box12442_5_gram28_run0_eq

def box12442_5_gram28 : Tree 12 := .close 18 0x61755162615276212130321065a92176a96476546152a57164a951a761a451a4a964a564
private theorem box12442_5_gram28_checked : box12442_5_gram28.checkToFrom row12442Orientation.signs (fun _ => false) box12442_5_gram26_right = true :=
  Tree.checkToFrom_close_eq box12442_5_gram28_run (by decide +kernel)

def box12442_5_gram26 : Tree 12 := .split 0 0x0 4 6 (-65738790323292) box12442_5_gram27 box12442_5_gram28
private theorem box12442_5_gram26_checked : box12442_5_gram26.checkToFrom row12442Orientation.signs (fun _ => false) box12442_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box12442_5_gram26_run box12442_5_gram26_left_eq box12442_5_gram26_right_eq box12442_5_gram27_checked box12442_5_gram28_checked

def box12442_5_gram10 : Tree 12 := .split 0 0x0 5 6 (112494026408898) box12442_5_gram11 box12442_5_gram26
private theorem box12442_5_gram10_checked : box12442_5_gram10.checkToFrom row12442Orientation.signs (fun _ => false) box12442_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box12442_5_gram10_run box12442_5_gram10_left_eq box12442_5_gram10_right_eq box12442_5_gram11_checked box12442_5_gram26_checked

def box12442_5_gram0 : Tree 12 := .split 3 0x2130b1a43270 4 6 (-112494026408898) box12442_5_gram1 box12442_5_gram10
private theorem box12442_5_gram0_checked : box12442_5_gram0.checkToFrom row12442Orientation.signs (fun _ => false) box12442_5_start = true :=
  Tree.checkToFrom_split_eq box12442_5_gram0_run box12442_5_gram0_left_eq box12442_5_gram0_right_eq box12442_5_gram1_checked box12442_5_gram10_checked

def box12442_5 : CoherenceTree 12 := .box box12442_5_gram0

theorem box12442_5_checked : box12442_5.withAngles row12442Pattern row12442Orientation.signs row12442Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12442Pattern) (s := row12442Orientation.signs) (cuts := row12442Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box12442_5_gram0)
    box12442_5_start_eq box12442_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
