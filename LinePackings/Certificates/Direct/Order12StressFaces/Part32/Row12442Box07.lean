module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12442 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12442_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12442Pattern row12442Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box12442_7_start : Option (Grid 12) := box12442_7_startRows.map Grid.ofRows
private theorem box12442_7_start_eq : (some (angleStart row12442Pattern row12442Cuts (206373934487043, 206743370393976))) = box12442_7_start := by decide +kernel

private def box12442_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_7_start.bind (run row12442Orientation.signs 3 0x2130b1a43270))).map Grid.toRows)
private def box12442_7_gram0_run0 : Option (Grid 12) := box12442_7_gram0_run0Rows.map Grid.ofRows
private theorem box12442_7_gram0_run0_eq : (box12442_7_start.bind (run row12442Orientation.signs 3 0x2130b1a43270)) = box12442_7_gram0_run0 := by decide +kernel

private theorem box12442_7_gram0_run : box12442_7_start.bind (run row12442Orientation.signs 3 0x2130b1a43270) = box12442_7_gram0_run0 :=
  box12442_7_gram0_run0_eq

private def box12442_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_7_gram0_run0 0 0 4 6 (-113944985933378) false).map Grid.toRows)
private def box12442_7_gram0_left : Option (Grid 12) := box12442_7_gram0_leftRows.map Grid.ofRows
private theorem box12442_7_gram0_left_eq : splitChild? row12442Orientation.signs box12442_7_gram0_run0 0 0 4 6 (-113944985933378) false = box12442_7_gram0_left := by decide +kernel

private def box12442_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_7_gram0_run0 0 0 4 6 (-113944985933378) true).map Grid.toRows)
private def box12442_7_gram0_right : Option (Grid 12) := box12442_7_gram0_rightRows.map Grid.ofRows
private theorem box12442_7_gram0_right_eq : splitChild? row12442Orientation.signs box12442_7_gram0_run0 0 0 4 6 (-113944985933378) true = box12442_7_gram0_right := by decide +kernel

private def box12442_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_7_gram0_left.bind (run row12442Orientation.signs 1 0x6594))).map Grid.toRows)
private def box12442_7_gram1_run0 : Option (Grid 12) := box12442_7_gram1_run0Rows.map Grid.ofRows
private theorem box12442_7_gram1_run0_eq : (box12442_7_gram0_left.bind (run row12442Orientation.signs 1 0x6594)) = box12442_7_gram1_run0 := by decide +kernel

private theorem box12442_7_gram1_run : box12442_7_gram0_left.bind (run row12442Orientation.signs 1 0x6594) = box12442_7_gram1_run0 :=
  box12442_7_gram1_run0_eq

private def box12442_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_7_gram1_run0 0 0 5 6 (81430220119842) false).map Grid.toRows)
private def box12442_7_gram1_left : Option (Grid 12) := box12442_7_gram1_leftRows.map Grid.ofRows
private theorem box12442_7_gram1_left_eq : splitChild? row12442Orientation.signs box12442_7_gram1_run0 0 0 5 6 (81430220119842) false = box12442_7_gram1_left := by decide +kernel

private def box12442_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_7_gram1_run0 0 0 5 6 (81430220119842) true).map Grid.toRows)
private def box12442_7_gram1_right : Option (Grid 12) := box12442_7_gram1_rightRows.map Grid.ofRows
private theorem box12442_7_gram1_right_eq : splitChild? row12442Orientation.signs box12442_7_gram1_run0 0 0 5 6 (81430220119842) true = box12442_7_gram1_right := by decide +kernel

private theorem box12442_7_gram2_run : box12442_7_gram1_left.bind (run row12442Orientation.signs 0 0x0) = box12442_7_gram1_left :=
  run_from_zero row12442Orientation.signs 0 box12442_7_gram1_left

private def box12442_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_7_gram1_left 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box12442_7_gram2_left : Option (Grid 12) := box12442_7_gram2_leftRows.map Grid.ofRows
private theorem box12442_7_gram2_left_eq : splitChild? row12442Orientation.signs box12442_7_gram1_left 0 0 4 6 (-160344178163677) false = box12442_7_gram2_left := by decide +kernel

private def box12442_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_7_gram1_left 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box12442_7_gram2_right : Option (Grid 12) := box12442_7_gram2_rightRows.map Grid.ofRows
private theorem box12442_7_gram2_right_eq : splitChild? row12442Orientation.signs box12442_7_gram1_left 0 0 4 6 (-160344178163677) true = box12442_7_gram2_right := by decide +kernel

private def box12442_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_7_gram2_left.bind (run row12442Orientation.signs 1 0xb264))).map Grid.toRows)
private def box12442_7_gram3_run0 : Option (Grid 12) := box12442_7_gram3_run0Rows.map Grid.ofRows
private theorem box12442_7_gram3_run0_eq : (box12442_7_gram2_left.bind (run row12442Orientation.signs 1 0xb264)) = box12442_7_gram3_run0 := by decide +kernel

private theorem box12442_7_gram3_run : box12442_7_gram2_left.bind (run row12442Orientation.signs 1 0xb264) = box12442_7_gram3_run0 :=
  box12442_7_gram3_run0_eq

def box12442_7_gram3 : Tree 12 := .close 1 0xb264
private theorem box12442_7_gram3_checked : box12442_7_gram3.checkToFrom row12442Orientation.signs (fun _ => false) box12442_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box12442_7_gram3_run (by decide +kernel)

private def box12442_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_7_gram2_right.bind (run row12442Orientation.signs 1 0xa964))).map Grid.toRows)
private def box12442_7_gram4_run0 : Option (Grid 12) := box12442_7_gram4_run0Rows.map Grid.ofRows
private theorem box12442_7_gram4_run0_eq : (box12442_7_gram2_right.bind (run row12442Orientation.signs 1 0xa964)) = box12442_7_gram4_run0 := by decide +kernel

private theorem box12442_7_gram4_run : box12442_7_gram2_right.bind (run row12442Orientation.signs 1 0xa964) = box12442_7_gram4_run0 :=
  box12442_7_gram4_run0_eq

private def box12442_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_7_gram4_run0 0 0 5 6 (52516471055419) false).map Grid.toRows)
private def box12442_7_gram4_left : Option (Grid 12) := box12442_7_gram4_leftRows.map Grid.ofRows
private theorem box12442_7_gram4_left_eq : splitChild? row12442Orientation.signs box12442_7_gram4_run0 0 0 5 6 (52516471055419) false = box12442_7_gram4_left := by decide +kernel

private def box12442_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_7_gram4_run0 0 0 5 6 (52516471055419) true).map Grid.toRows)
private def box12442_7_gram4_right : Option (Grid 12) := box12442_7_gram4_rightRows.map Grid.ofRows
private theorem box12442_7_gram4_right_eq : splitChild? row12442Orientation.signs box12442_7_gram4_run0 0 0 5 6 (52516471055419) true = box12442_7_gram4_right := by decide +kernel

private def box12442_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_7_gram4_left.bind (run row12442Orientation.signs 1 0xb652))).map Grid.toRows)
private def box12442_7_gram5_run0 : Option (Grid 12) := box12442_7_gram5_run0Rows.map Grid.ofRows
private theorem box12442_7_gram5_run0_eq : (box12442_7_gram4_left.bind (run row12442Orientation.signs 1 0xb652)) = box12442_7_gram5_run0 := by decide +kernel

private theorem box12442_7_gram5_run : box12442_7_gram4_left.bind (run row12442Orientation.signs 1 0xb652) = box12442_7_gram5_run0 :=
  box12442_7_gram5_run0_eq

def box12442_7_gram5 : Tree 12 := .close 1 0xb652
private theorem box12442_7_gram5_checked : box12442_7_gram5.checkToFrom row12442Orientation.signs (fun _ => false) box12442_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box12442_7_gram5_run (by decide +kernel)

private def box12442_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_7_gram4_right.bind (run row12442Orientation.signs 6 0x6194917297a497657465b265))).map Grid.toRows)
private def box12442_7_gram6_run0 : Option (Grid 12) := box12442_7_gram6_run0Rows.map Grid.ofRows
private theorem box12442_7_gram6_run0_eq : (box12442_7_gram4_right.bind (run row12442Orientation.signs 6 0x6194917297a497657465b265)) = box12442_7_gram6_run0 := by decide +kernel

private theorem box12442_7_gram6_run : box12442_7_gram4_right.bind (run row12442Orientation.signs 6 0x6194917297a497657465b265) = box12442_7_gram6_run0 :=
  box12442_7_gram6_run0_eq

private def box12442_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_7_gram6_run0 0 0 4 6 (-137144582048528) false).map Grid.toRows)
private def box12442_7_gram6_left : Option (Grid 12) := box12442_7_gram6_leftRows.map Grid.ofRows
private theorem box12442_7_gram6_left_eq : splitChild? row12442Orientation.signs box12442_7_gram6_run0 0 0 4 6 (-137144582048528) false = box12442_7_gram6_left := by decide +kernel

private def box12442_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_7_gram6_run0 0 0 4 6 (-137144582048528) true).map Grid.toRows)
private def box12442_7_gram6_right : Option (Grid 12) := box12442_7_gram6_rightRows.map Grid.ofRows
private theorem box12442_7_gram6_right_eq : splitChild? row12442Orientation.signs box12442_7_gram6_run0 0 0 4 6 (-137144582048528) true = box12442_7_gram6_right := by decide +kernel

private def box12442_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_7_gram6_left.bind (run row12442Orientation.signs 9 0x516261522130321051a721756194a5645164))).map Grid.toRows)
private def box12442_7_gram7_run0 : Option (Grid 12) := box12442_7_gram7_run0Rows.map Grid.ofRows
private theorem box12442_7_gram7_run0_eq : (box12442_7_gram6_left.bind (run row12442Orientation.signs 9 0x516261522130321051a721756194a5645164)) = box12442_7_gram7_run0 := by decide +kernel

private theorem box12442_7_gram7_run : box12442_7_gram6_left.bind (run row12442Orientation.signs 9 0x516261522130321051a721756194a5645164) = box12442_7_gram7_run0 :=
  box12442_7_gram7_run0_eq

def box12442_7_gram7 : Tree 12 := .close 9 0x516261522130321051a721756194a5645164
private theorem box12442_7_gram7_checked : box12442_7_gram7.checkToFrom row12442Orientation.signs (fun _ => false) box12442_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box12442_7_gram7_run (by decide +kernel)

private def box12442_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_7_gram6_right.bind (run row12442Orientation.signs 15 0x21b661b4b164b162b15261522130321051a72197a59697a46194a9645164))).map Grid.toRows)
private def box12442_7_gram8_run0 : Option (Grid 12) := box12442_7_gram8_run0Rows.map Grid.ofRows
private theorem box12442_7_gram8_run0_eq : (box12442_7_gram6_right.bind (run row12442Orientation.signs 15 0x21b661b4b164b162b15261522130321051a72197a59697a46194a9645164)) = box12442_7_gram8_run0 := by decide +kernel

private theorem box12442_7_gram8_run : box12442_7_gram6_right.bind (run row12442Orientation.signs 15 0x21b661b4b164b162b15261522130321051a72197a59697a46194a9645164) = box12442_7_gram8_run0 :=
  box12442_7_gram8_run0_eq

def box12442_7_gram8 : Tree 12 := .close 15 0x21b661b4b164b162b15261522130321051a72197a59697a46194a9645164
private theorem box12442_7_gram8_checked : box12442_7_gram8.checkToFrom row12442Orientation.signs (fun _ => false) box12442_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box12442_7_gram8_run (by decide +kernel)

def box12442_7_gram6 : Tree 12 := .split 6 0x6194917297a497657465b265 4 6 (-137144582048528) box12442_7_gram7 box12442_7_gram8
private theorem box12442_7_gram6_checked : box12442_7_gram6.checkToFrom row12442Orientation.signs (fun _ => false) box12442_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box12442_7_gram6_run box12442_7_gram6_left_eq box12442_7_gram6_right_eq box12442_7_gram7_checked box12442_7_gram8_checked

def box12442_7_gram4 : Tree 12 := .split 1 0xa964 5 6 (52516471055419) box12442_7_gram5 box12442_7_gram6
private theorem box12442_7_gram4_checked : box12442_7_gram4.checkToFrom row12442Orientation.signs (fun _ => false) box12442_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box12442_7_gram4_run box12442_7_gram4_left_eq box12442_7_gram4_right_eq box12442_7_gram5_checked box12442_7_gram6_checked

def box12442_7_gram2 : Tree 12 := .split 0 0x0 4 6 (-160344178163677) box12442_7_gram3 box12442_7_gram4
private theorem box12442_7_gram2_checked : box12442_7_gram2.checkToFrom row12442Orientation.signs (fun _ => false) box12442_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box12442_7_gram2_run box12442_7_gram2_left_eq box12442_7_gram2_right_eq box12442_7_gram3_checked box12442_7_gram4_checked

private def box12442_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_7_gram1_right.bind (run row12442Orientation.signs 32 0x5162615265412130321021b6517661945164b1a2b152615265412130a276517621766475b264516476a16541324071a461949174a15461544371403197a471a45174a56443716495a96574654265))).map Grid.toRows)
private def box12442_7_gram9_run0 : Option (Grid 12) := box12442_7_gram9_run0Rows.map Grid.ofRows
private theorem box12442_7_gram9_run0_eq : (box12442_7_gram1_right.bind (run row12442Orientation.signs 32 0x5162615265412130321021b6517661945164b1a2b152615265412130a276517621766475b264516476a16541324071a461949174a15461544371403197a471a45174a56443716495a96574654265)) = box12442_7_gram9_run0 := by decide +kernel

private def box12442_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_7_gram9_run0.bind (run row12442Orientation.signs 7 0x5162615265412130321021b65176))).map Grid.toRows)
private def box12442_7_gram9_run32 : Option (Grid 12) := box12442_7_gram9_run32Rows.map Grid.ofRows
private theorem box12442_7_gram9_run32_eq : (box12442_7_gram9_run0.bind (run row12442Orientation.signs 7 0x5162615265412130321021b65176)) = box12442_7_gram9_run32 := by decide +kernel

private theorem box12442_7_gram9_run : box12442_7_gram1_right.bind (run row12442Orientation.signs 39 0x5162615265412130321021b6517661945164b1a2b152615265412130a276517621766475b264516476a16541324071a461949174a15461544371403197a471a45174a56443716495a96574654265) = box12442_7_gram9_run32 :=
  run_from_eq row12442Orientation.signs 32 7 0x5162615265412130321021b6517661945164b1a2b152615265412130a276517621766475b264516476a16541324071a461949174a15461544371403197a471a45174a56443716495a96574654265 box12442_7_gram9_run0_eq (box12442_7_gram9_run32_eq)

def box12442_7_gram9 : Tree 12 := .close 39 0x5162615265412130321021b6517661945164b1a2b152615265412130a276517621766475b264516476a16541324071a461949174a15461544371403197a471a45174a56443716495a96574654265
private theorem box12442_7_gram9_checked : box12442_7_gram9.checkToFrom row12442Orientation.signs (fun _ => false) box12442_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box12442_7_gram9_run (by decide +kernel)

def box12442_7_gram1 : Tree 12 := .split 1 0x6594 5 6 (81430220119842) box12442_7_gram2 box12442_7_gram9
private theorem box12442_7_gram1_checked : box12442_7_gram1.checkToFrom row12442Orientation.signs (fun _ => false) box12442_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box12442_7_gram1_run box12442_7_gram1_left_eq box12442_7_gram1_right_eq box12442_7_gram2_checked box12442_7_gram9_checked

private theorem box12442_7_gram10_run : box12442_7_gram0_right.bind (run row12442Orientation.signs 0 0x0) = box12442_7_gram0_right :=
  run_from_zero row12442Orientation.signs 0 box12442_7_gram0_right

private def box12442_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_7_gram0_right 0 0 5 6 (113944985933378) false).map Grid.toRows)
private def box12442_7_gram10_left : Option (Grid 12) := box12442_7_gram10_leftRows.map Grid.ofRows
private theorem box12442_7_gram10_left_eq : splitChild? row12442Orientation.signs box12442_7_gram0_right 0 0 5 6 (113944985933378) false = box12442_7_gram10_left := by decide +kernel

private def box12442_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_7_gram0_right 0 0 5 6 (113944985933378) true).map Grid.toRows)
private def box12442_7_gram10_right : Option (Grid 12) := box12442_7_gram10_rightRows.map Grid.ofRows
private theorem box12442_7_gram10_right_eq : splitChild? row12442Orientation.signs box12442_7_gram0_right 0 0 5 6 (113944985933378) true = box12442_7_gram10_right := by decide +kernel

private theorem box12442_7_gram11_run : box12442_7_gram10_left.bind (run row12442Orientation.signs 0 0x0) = box12442_7_gram10_left :=
  run_from_zero row12442Orientation.signs 0 box12442_7_gram10_left

private def box12442_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_7_gram10_left 0 0 4 6 (-67545793703079) false).map Grid.toRows)
private def box12442_7_gram11_left : Option (Grid 12) := box12442_7_gram11_leftRows.map Grid.ofRows
private theorem box12442_7_gram11_left_eq : splitChild? row12442Orientation.signs box12442_7_gram10_left 0 0 4 6 (-67545793703079) false = box12442_7_gram11_left := by decide +kernel

private def box12442_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_7_gram10_left 0 0 4 6 (-67545793703079) true).map Grid.toRows)
private def box12442_7_gram11_right : Option (Grid 12) := box12442_7_gram11_rightRows.map Grid.ofRows
private theorem box12442_7_gram11_right_eq : splitChild? row12442Orientation.signs box12442_7_gram10_left 0 0 4 6 (-67545793703079) true = box12442_7_gram11_right := by decide +kernel

private def box12442_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_7_gram11_left.bind (run row12442Orientation.signs 2 0x86b4a964))).map Grid.toRows)
private def box12442_7_gram12_run0 : Option (Grid 12) := box12442_7_gram12_run0Rows.map Grid.ofRows
private theorem box12442_7_gram12_run0_eq : (box12442_7_gram11_left.bind (run row12442Orientation.signs 2 0x86b4a964)) = box12442_7_gram12_run0 := by decide +kernel

private theorem box12442_7_gram12_run : box12442_7_gram11_left.bind (run row12442Orientation.signs 2 0x86b4a964) = box12442_7_gram12_run0 :=
  box12442_7_gram12_run0_eq

private def box12442_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_7_gram12_run0 0 0 5 6 (67545793703079) false).map Grid.toRows)
private def box12442_7_gram12_left : Option (Grid 12) := box12442_7_gram12_leftRows.map Grid.ofRows
private theorem box12442_7_gram12_left_eq : splitChild? row12442Orientation.signs box12442_7_gram12_run0 0 0 5 6 (67545793703079) false = box12442_7_gram12_left := by decide +kernel

private def box12442_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_7_gram12_run0 0 0 5 6 (67545793703079) true).map Grid.toRows)
private def box12442_7_gram12_right : Option (Grid 12) := box12442_7_gram12_rightRows.map Grid.ofRows
private theorem box12442_7_gram12_right_eq : splitChild? row12442Orientation.signs box12442_7_gram12_run0 0 0 5 6 (67545793703079) true = box12442_7_gram12_right := by decide +kernel

private def box12442_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_7_gram12_left.bind (run row12442Orientation.signs 30 0x86b9b265516465b2437151a742b6a596b4657465b26565b2b265619465b2917292b6b965b26597a465b27465b26565b2b26565b2b26565b2b952b265))).map Grid.toRows)
private def box12442_7_gram13_run0 : Option (Grid 12) := box12442_7_gram13_run0Rows.map Grid.ofRows
private theorem box12442_7_gram13_run0_eq : (box12442_7_gram12_left.bind (run row12442Orientation.signs 30 0x86b9b265516465b2437151a742b6a596b4657465b26565b2b265619465b2917292b6b965b26597a465b27465b26565b2b26565b2b26565b2b952b265)) = box12442_7_gram13_run0 := by decide +kernel

private theorem box12442_7_gram13_run : box12442_7_gram12_left.bind (run row12442Orientation.signs 30 0x86b9b265516465b2437151a742b6a596b4657465b26565b2b265619465b2917292b6b965b26597a465b27465b26565b2b26565b2b26565b2b952b265) = box12442_7_gram13_run0 :=
  box12442_7_gram13_run0_eq

private def box12442_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_7_gram13_run0 0 0 4 6 (-90745389818229) false).map Grid.toRows)
private def box12442_7_gram13_left : Option (Grid 12) := box12442_7_gram13_leftRows.map Grid.ofRows
private theorem box12442_7_gram13_left_eq : splitChild? row12442Orientation.signs box12442_7_gram13_run0 0 0 4 6 (-90745389818229) false = box12442_7_gram13_left := by decide +kernel

private def box12442_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_7_gram13_run0 0 0 4 6 (-90745389818229) true).map Grid.toRows)
private def box12442_7_gram13_right : Option (Grid 12) := box12442_7_gram13_rightRows.map Grid.ofRows
private theorem box12442_7_gram13_right_eq : splitChild? row12442Orientation.signs box12442_7_gram13_run0 0 0 4 6 (-90745389818229) true = box12442_7_gram13_right := by decide +kernel

private def box12442_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_7_gram13_left.bind (run row12442Orientation.signs 30 0xb9839382b3429342432182402130321084ba21baa8b982b993b8b398a2b692b682b6ba96a896b965a265426595a4b1a4a194a964a56465b2b1524031))).map Grid.toRows)
private def box12442_7_gram14_run0 : Option (Grid 12) := box12442_7_gram14_run0Rows.map Grid.ofRows
private theorem box12442_7_gram14_run0_eq : (box12442_7_gram13_left.bind (run row12442Orientation.signs 30 0xb9839382b3429342432182402130321084ba21baa8b982b993b8b398a2b692b682b6ba96a896b965a265426595a4b1a4a194a964a56465b2b1524031)) = box12442_7_gram14_run0 := by decide +kernel

private theorem box12442_7_gram14_run : box12442_7_gram13_left.bind (run row12442Orientation.signs 30 0xb9839382b3429342432182402130321084ba21baa8b982b993b8b398a2b692b682b6ba96a896b965a265426595a4b1a4a194a964a56465b2b1524031) = box12442_7_gram14_run0 :=
  box12442_7_gram14_run0_eq

def box12442_7_gram14 : Tree 12 := .close 30 0xb9839382b3429342432182402130321084ba21baa8b982b993b8b398a2b692b682b6ba96a896b965a265426595a4b1a4a194a964a56465b2b1524031
private theorem box12442_7_gram14_checked : box12442_7_gram14.checkToFrom row12442Orientation.signs (fun _ => false) box12442_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box12442_7_gram14_run (by decide +kernel)

private def box12442_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_7_gram13_right.bind (run row12442Orientation.signs 29 0x90b89065908390b29382b062605250423241403121304320321021ba82b993b892b682b6ba96b965b265a265426595a4a964a56465b2b1524031))).map Grid.toRows)
private def box12442_7_gram15_run0 : Option (Grid 12) := box12442_7_gram15_run0Rows.map Grid.ofRows
private theorem box12442_7_gram15_run0_eq : (box12442_7_gram13_right.bind (run row12442Orientation.signs 29 0x90b89065908390b29382b062605250423241403121304320321021ba82b993b892b682b6ba96b965b265a265426595a4a964a56465b2b1524031)) = box12442_7_gram15_run0 := by decide +kernel

private theorem box12442_7_gram15_run : box12442_7_gram13_right.bind (run row12442Orientation.signs 29 0x90b89065908390b29382b062605250423241403121304320321021ba82b993b892b682b6ba96b965b265a265426595a4a964a56465b2b1524031) = box12442_7_gram15_run0 :=
  box12442_7_gram15_run0_eq

def box12442_7_gram15 : Tree 12 := .close 29 0x90b89065908390b29382b062605250423241403121304320321021ba82b993b892b682b6ba96b965b265a265426595a4a964a56465b2b1524031
private theorem box12442_7_gram15_checked : box12442_7_gram15.checkToFrom row12442Orientation.signs (fun _ => false) box12442_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box12442_7_gram15_run (by decide +kernel)

def box12442_7_gram13 : Tree 12 := .split 30 0x86b9b265516465b2437151a742b6a596b4657465b26565b2b265619465b2917292b6b965b26597a465b27465b26565b2b26565b2b26565b2b952b265 4 6 (-90745389818229) box12442_7_gram14 box12442_7_gram15
private theorem box12442_7_gram13_checked : box12442_7_gram13.checkToFrom row12442Orientation.signs (fun _ => false) box12442_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box12442_7_gram13_run box12442_7_gram13_left_eq box12442_7_gram13_right_eq box12442_7_gram14_checked box12442_7_gram15_checked

private def box12442_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_7_gram12_right.bind (run row12442Orientation.signs 4 0x917297a47465b265))).map Grid.toRows)
private def box12442_7_gram16_run0 : Option (Grid 12) := box12442_7_gram16_run0Rows.map Grid.ofRows
private theorem box12442_7_gram16_run0_eq : (box12442_7_gram12_right.bind (run row12442Orientation.signs 4 0x917297a47465b265)) = box12442_7_gram16_run0 := by decide +kernel

private theorem box12442_7_gram16_run : box12442_7_gram12_right.bind (run row12442Orientation.signs 4 0x917297a47465b265) = box12442_7_gram16_run0 :=
  box12442_7_gram16_run0_eq

private def box12442_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_7_gram16_run0 0 0 4 6 (-90745389818229) false).map Grid.toRows)
private def box12442_7_gram16_left : Option (Grid 12) := box12442_7_gram16_leftRows.map Grid.ofRows
private theorem box12442_7_gram16_left_eq : splitChild? row12442Orientation.signs box12442_7_gram16_run0 0 0 4 6 (-90745389818229) false = box12442_7_gram16_left := by decide +kernel

private def box12442_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_7_gram16_run0 0 0 4 6 (-90745389818229) true).map Grid.toRows)
private def box12442_7_gram16_right : Option (Grid 12) := box12442_7_gram16_rightRows.map Grid.ofRows
private theorem box12442_7_gram16_right_eq : splitChild? row12442Orientation.signs box12442_7_gram16_run0 0 0 4 6 (-90745389818229) true = box12442_7_gram16_right := by decide +kernel

private def box12442_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_7_gram16_left.bind (run row12442Orientation.signs 29 0x51622130321021b6b1a2b152615221303210217676a16152213032102197a27697a4a1946194b1645164917251a7746597a476a46194a964a564))).map Grid.toRows)
private def box12442_7_gram17_run0 : Option (Grid 12) := box12442_7_gram17_run0Rows.map Grid.ofRows
private theorem box12442_7_gram17_run0_eq : (box12442_7_gram16_left.bind (run row12442Orientation.signs 29 0x51622130321021b6b1a2b152615221303210217676a16152213032102197a27697a4a1946194b1645164917251a7746597a476a46194a964a564)) = box12442_7_gram17_run0 := by decide +kernel

private theorem box12442_7_gram17_run : box12442_7_gram16_left.bind (run row12442Orientation.signs 29 0x51622130321021b6b1a2b152615221303210217676a16152213032102197a27697a4a1946194b1645164917251a7746597a476a46194a964a564) = box12442_7_gram17_run0 :=
  box12442_7_gram17_run0_eq

def box12442_7_gram17 : Tree 12 := .close 29 0x51622130321021b6b1a2b152615221303210217676a16152213032102197a27697a4a1946194b1645164917251a7746597a476a46194a964a564
private theorem box12442_7_gram17_checked : box12442_7_gram17.checkToFrom row12442Orientation.signs (fun _ => false) box12442_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box12442_7_gram17_run (by decide +kernel)

private def box12442_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_7_gram16_right.bind (run row12442Orientation.signs 2 0xb9a4a964))).map Grid.toRows)
private def box12442_7_gram18_run0 : Option (Grid 12) := box12442_7_gram18_run0Rows.map Grid.ofRows
private theorem box12442_7_gram18_run0_eq : (box12442_7_gram16_right.bind (run row12442Orientation.signs 2 0xb9a4a964)) = box12442_7_gram18_run0 := by decide +kernel

private theorem box12442_7_gram18_run : box12442_7_gram16_right.bind (run row12442Orientation.signs 2 0xb9a4a964) = box12442_7_gram18_run0 :=
  box12442_7_gram18_run0_eq

private def box12442_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_7_gram18_run0 0 0 5 6 (90745389818228) false).map Grid.toRows)
private def box12442_7_gram18_left : Option (Grid 12) := box12442_7_gram18_leftRows.map Grid.ofRows
private theorem box12442_7_gram18_left_eq : splitChild? row12442Orientation.signs box12442_7_gram18_run0 0 0 5 6 (90745389818228) false = box12442_7_gram18_left := by decide +kernel

private def box12442_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_7_gram18_run0 0 0 5 6 (90745389818228) true).map Grid.toRows)
private def box12442_7_gram18_right : Option (Grid 12) := box12442_7_gram18_rightRows.map Grid.ofRows
private theorem box12442_7_gram18_right_eq : splitChild? row12442Orientation.signs box12442_7_gram18_run0 0 0 5 6 (90745389818228) true = box12442_7_gram18_right := by decide +kernel

private def box12442_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_7_gram18_left.bind (run row12442Orientation.signs 5 0x619442b6a596b465b265))).map Grid.toRows)
private def box12442_7_gram19_run0 : Option (Grid 12) := box12442_7_gram19_run0Rows.map Grid.ofRows
private theorem box12442_7_gram19_run0_eq : (box12442_7_gram18_left.bind (run row12442Orientation.signs 5 0x619442b6a596b465b265)) = box12442_7_gram19_run0 := by decide +kernel

private theorem box12442_7_gram19_run : box12442_7_gram18_left.bind (run row12442Orientation.signs 5 0x619442b6a596b465b265) = box12442_7_gram19_run0 :=
  box12442_7_gram19_run0_eq

private def box12442_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_7_gram19_run0 0 0 4 6 (-79145591760654) false).map Grid.toRows)
private def box12442_7_gram19_left : Option (Grid 12) := box12442_7_gram19_leftRows.map Grid.ofRows
private theorem box12442_7_gram19_left_eq : splitChild? row12442Orientation.signs box12442_7_gram19_run0 0 0 4 6 (-79145591760654) false = box12442_7_gram19_left := by decide +kernel

private def box12442_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_7_gram19_run0 0 0 4 6 (-79145591760654) true).map Grid.toRows)
private def box12442_7_gram19_right : Option (Grid 12) := box12442_7_gram19_rightRows.map Grid.ofRows
private theorem box12442_7_gram19_right_eq : splitChild? row12442Orientation.signs box12442_7_gram19_run0 0 0 4 6 (-79145591760654) true = box12442_7_gram19_right := by decide +kernel

private def box12442_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_7_gram19_left.bind (run row12442Orientation.signs 20 0x516261522130321021b6b1645164b15261522130321061942154917251a792b64265b964a5645164))).map Grid.toRows)
private def box12442_7_gram20_run0 : Option (Grid 12) := box12442_7_gram20_run0Rows.map Grid.ofRows
private theorem box12442_7_gram20_run0_eq : (box12442_7_gram19_left.bind (run row12442Orientation.signs 20 0x516261522130321021b6b1645164b15261522130321061942154917251a792b64265b964a5645164)) = box12442_7_gram20_run0 := by decide +kernel

private theorem box12442_7_gram20_run : box12442_7_gram19_left.bind (run row12442Orientation.signs 20 0x516261522130321021b6b1645164b15261522130321061942154917251a792b64265b964a5645164) = box12442_7_gram20_run0 :=
  box12442_7_gram20_run0_eq

def box12442_7_gram20 : Tree 12 := .close 20 0x516261522130321021b6b1645164b15261522130321061942154917251a792b64265b964a5645164
private theorem box12442_7_gram20_checked : box12442_7_gram20.checkToFrom row12442Orientation.signs (fun _ => false) box12442_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box12442_7_gram20_run (by decide +kernel)

private def box12442_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_7_gram19_right.bind (run row12442Orientation.signs 32 0x21b5b183b3a2a3725162b261a2612130321081baa8962165b164a1645164b1a2b152615251422130321086b9b398ba966194b964a2542154917297a5b465426595a451a4a964a564))).map Grid.toRows)
private def box12442_7_gram21_run0 : Option (Grid 12) := box12442_7_gram21_run0Rows.map Grid.ofRows
private theorem box12442_7_gram21_run0_eq : (box12442_7_gram19_right.bind (run row12442Orientation.signs 32 0x21b5b183b3a2a3725162b261a2612130321081baa8962165b164a1645164b1a2b152615251422130321086b9b398ba966194b964a2542154917297a5b465426595a451a4a964a564)) = box12442_7_gram21_run0 := by decide +kernel

private def box12442_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_7_gram21_run0.bind (run row12442Orientation.signs 4 0x21b5b183b3a2a372))).map Grid.toRows)
private def box12442_7_gram21_run32 : Option (Grid 12) := box12442_7_gram21_run32Rows.map Grid.ofRows
private theorem box12442_7_gram21_run32_eq : (box12442_7_gram21_run0.bind (run row12442Orientation.signs 4 0x21b5b183b3a2a372)) = box12442_7_gram21_run32 := by decide +kernel

private theorem box12442_7_gram21_run : box12442_7_gram19_right.bind (run row12442Orientation.signs 36 0x21b5b183b3a2a3725162b261a2612130321081baa8962165b164a1645164b1a2b152615251422130321086b9b398ba966194b964a2542154917297a5b465426595a451a4a964a564) = box12442_7_gram21_run32 :=
  run_from_eq row12442Orientation.signs 32 4 0x21b5b183b3a2a3725162b261a2612130321081baa8962165b164a1645164b1a2b152615251422130321086b9b398ba966194b964a2542154917297a5b465426595a451a4a964a564 box12442_7_gram21_run0_eq (box12442_7_gram21_run32_eq)

def box12442_7_gram21 : Tree 12 := .close 36 0x21b5b183b3a2a3725162b261a2612130321081baa8962165b164a1645164b1a2b152615251422130321086b9b398ba966194b964a2542154917297a5b465426595a451a4a964a564
private theorem box12442_7_gram21_checked : box12442_7_gram21.checkToFrom row12442Orientation.signs (fun _ => false) box12442_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box12442_7_gram21_run (by decide +kernel)

def box12442_7_gram19 : Tree 12 := .split 5 0x619442b6a596b465b265 4 6 (-79145591760654) box12442_7_gram20 box12442_7_gram21
private theorem box12442_7_gram19_checked : box12442_7_gram19.checkToFrom row12442Orientation.signs (fun _ => false) box12442_7_gram18_left = true :=
  Tree.checkToFrom_split_eq box12442_7_gram19_run box12442_7_gram19_left_eq box12442_7_gram19_right_eq box12442_7_gram20_checked box12442_7_gram21_checked

private def box12442_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_7_gram18_right.bind (run row12442Orientation.signs 24 0x61522130321021b651766194b1a2b152615276a12130321021b691a6a27661949172b152615251a792b6b26551a4a564))).map Grid.toRows)
private def box12442_7_gram22_run0 : Option (Grid 12) := box12442_7_gram22_run0Rows.map Grid.ofRows
private theorem box12442_7_gram22_run0_eq : (box12442_7_gram18_right.bind (run row12442Orientation.signs 24 0x61522130321021b651766194b1a2b152615276a12130321021b691a6a27661949172b152615251a792b6b26551a4a564)) = box12442_7_gram22_run0 := by decide +kernel

private theorem box12442_7_gram22_run : box12442_7_gram18_right.bind (run row12442Orientation.signs 24 0x61522130321021b651766194b1a2b152615276a12130321021b691a6a27661949172b152615251a792b6b26551a4a564) = box12442_7_gram22_run0 :=
  box12442_7_gram22_run0_eq

def box12442_7_gram22 : Tree 12 := .close 24 0x61522130321021b651766194b1a2b152615276a12130321021b691a6a27661949172b152615251a792b6b26551a4a564
private theorem box12442_7_gram22_checked : box12442_7_gram22.checkToFrom row12442Orientation.signs (fun _ => false) box12442_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box12442_7_gram22_run (by decide +kernel)

def box12442_7_gram18 : Tree 12 := .split 2 0xb9a4a964 5 6 (90745389818228) box12442_7_gram19 box12442_7_gram22
private theorem box12442_7_gram18_checked : box12442_7_gram18.checkToFrom row12442Orientation.signs (fun _ => false) box12442_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box12442_7_gram18_run box12442_7_gram18_left_eq box12442_7_gram18_right_eq box12442_7_gram19_checked box12442_7_gram22_checked

def box12442_7_gram16 : Tree 12 := .split 4 0x917297a47465b265 4 6 (-90745389818229) box12442_7_gram17 box12442_7_gram18
private theorem box12442_7_gram16_checked : box12442_7_gram16.checkToFrom row12442Orientation.signs (fun _ => false) box12442_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box12442_7_gram16_run box12442_7_gram16_left_eq box12442_7_gram16_right_eq box12442_7_gram17_checked box12442_7_gram18_checked

def box12442_7_gram12 : Tree 12 := .split 2 0x86b4a964 5 6 (67545793703079) box12442_7_gram13 box12442_7_gram16
private theorem box12442_7_gram12_checked : box12442_7_gram12.checkToFrom row12442Orientation.signs (fun _ => false) box12442_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box12442_7_gram12_run box12442_7_gram12_left_eq box12442_7_gram12_right_eq box12442_7_gram13_checked box12442_7_gram16_checked

private def box12442_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_7_gram11_right.bind (run row12442Orientation.signs 18 0x86b964a9b964a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9b9a461a4a964))).map Grid.toRows)
private def box12442_7_gram23_run0 : Option (Grid 12) := box12442_7_gram23_run0Rows.map Grid.ofRows
private theorem box12442_7_gram23_run0_eq : (box12442_7_gram11_right.bind (run row12442Orientation.signs 18 0x86b964a9b964a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9b9a461a4a964)) = box12442_7_gram23_run0 := by decide +kernel

private theorem box12442_7_gram23_run : box12442_7_gram11_right.bind (run row12442Orientation.signs 18 0x86b964a9b964a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9b9a461a4a964) = box12442_7_gram23_run0 :=
  box12442_7_gram23_run0_eq

private def box12442_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_7_gram23_run0 0 0 5 6 (67545793703079) false).map Grid.toRows)
private def box12442_7_gram23_left : Option (Grid 12) := box12442_7_gram23_leftRows.map Grid.ofRows
private theorem box12442_7_gram23_left_eq : splitChild? row12442Orientation.signs box12442_7_gram23_run0 0 0 5 6 (67545793703079) false = box12442_7_gram23_left := by decide +kernel

private def box12442_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_7_gram23_run0 0 0 5 6 (67545793703079) true).map Grid.toRows)
private def box12442_7_gram23_right : Option (Grid 12) := box12442_7_gram23_rightRows.map Grid.ofRows
private theorem box12442_7_gram23_right_eq : splitChild? row12442Orientation.signs box12442_7_gram23_run0 0 0 5 6 (67545793703079) true = box12442_7_gram23_right := by decide +kernel

private def box12442_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_7_gram23_left.bind (run row12442Orientation.signs 32 0x98728732823121308120321082baa8b92197ba9697a5a2957295b965926597a495a4a56465b297a274a2a89282ba92b682b642b6ba96a896a596a276b26586b4))).map Grid.toRows)
private def box12442_7_gram24_run0 : Option (Grid 12) := box12442_7_gram24_run0Rows.map Grid.ofRows
private theorem box12442_7_gram24_run0_eq : (box12442_7_gram23_left.bind (run row12442Orientation.signs 32 0x98728732823121308120321082baa8b92197ba9697a5a2957295b965926597a495a4a56465b297a274a2a89282ba92b682b642b6ba96a896a596a276b26586b4)) = box12442_7_gram24_run0 := by decide +kernel

private theorem box12442_7_gram24_run : box12442_7_gram23_left.bind (run row12442Orientation.signs 32 0x98728732823121308120321082baa8b92197ba9697a5a2957295b965926597a495a4a56465b297a274a2a89282ba92b682b642b6ba96a896a596a276b26586b4) = box12442_7_gram24_run0 :=
  box12442_7_gram24_run0_eq

def box12442_7_gram24 : Tree 12 := .close 32 0x98728732823121308120321082baa8b92197ba9697a5a2957295b965926597a495a4a56465b297a274a2a89282ba92b682b642b6ba96a896a596a276b26586b4
private theorem box12442_7_gram24_checked : box12442_7_gram24.checkToFrom row12442Orientation.signs (fun _ => false) box12442_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box12442_7_gram24_run (by decide +kernel)

private def box12442_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_7_gram23_right.bind (run row12442Orientation.signs 32 0x61522130321021b65164b1a2b1526152a2612130321021b65164b15261522130321051a721b6a27651a4a194a564b1649164b152615264a951a7a19491649172615297a451a4a964a56464a951a792b674a5b265a964a564))).map Grid.toRows)
private def box12442_7_gram25_run0 : Option (Grid 12) := box12442_7_gram25_run0Rows.map Grid.ofRows
private theorem box12442_7_gram25_run0_eq : (box12442_7_gram23_right.bind (run row12442Orientation.signs 32 0x61522130321021b65164b1a2b1526152a2612130321021b65164b15261522130321051a721b6a27651a4a194a564b1649164b152615264a951a7a19491649172615297a451a4a964a56464a951a792b674a5b265a964a564)) = box12442_7_gram25_run0 := by decide +kernel

private def box12442_7_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_7_gram25_run0.bind (run row12442Orientation.signs 12 0x61522130321021b65164b1a2b1526152a2612130321021b6))).map Grid.toRows)
private def box12442_7_gram25_run32 : Option (Grid 12) := box12442_7_gram25_run32Rows.map Grid.ofRows
private theorem box12442_7_gram25_run32_eq : (box12442_7_gram25_run0.bind (run row12442Orientation.signs 12 0x61522130321021b65164b1a2b1526152a2612130321021b6)) = box12442_7_gram25_run32 := by decide +kernel

private theorem box12442_7_gram25_run : box12442_7_gram23_right.bind (run row12442Orientation.signs 44 0x61522130321021b65164b1a2b1526152a2612130321021b65164b15261522130321051a721b6a27651a4a194a564b1649164b152615264a951a7a19491649172615297a451a4a964a56464a951a792b674a5b265a964a564) = box12442_7_gram25_run32 :=
  run_from_eq row12442Orientation.signs 32 12 0x61522130321021b65164b1a2b1526152a2612130321021b65164b15261522130321051a721b6a27651a4a194a564b1649164b152615264a951a7a19491649172615297a451a4a964a56464a951a792b674a5b265a964a564 box12442_7_gram25_run0_eq (box12442_7_gram25_run32_eq)

def box12442_7_gram25 : Tree 12 := .close 44 0x61522130321021b65164b1a2b1526152a2612130321021b65164b15261522130321051a721b6a27651a4a194a564b1649164b152615264a951a7a19491649172615297a451a4a964a56464a951a792b674a5b265a964a564
private theorem box12442_7_gram25_checked : box12442_7_gram25.checkToFrom row12442Orientation.signs (fun _ => false) box12442_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box12442_7_gram25_run (by decide +kernel)

def box12442_7_gram23 : Tree 12 := .split 18 0x86b964a9b964a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9b9a461a4a964 5 6 (67545793703079) box12442_7_gram24 box12442_7_gram25
private theorem box12442_7_gram23_checked : box12442_7_gram23.checkToFrom row12442Orientation.signs (fun _ => false) box12442_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box12442_7_gram23_run box12442_7_gram23_left_eq box12442_7_gram23_right_eq box12442_7_gram24_checked box12442_7_gram25_checked

def box12442_7_gram11 : Tree 12 := .split 0 0x0 4 6 (-67545793703079) box12442_7_gram12 box12442_7_gram23
private theorem box12442_7_gram11_checked : box12442_7_gram11.checkToFrom row12442Orientation.signs (fun _ => false) box12442_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box12442_7_gram11_run box12442_7_gram11_left_eq box12442_7_gram11_right_eq box12442_7_gram12_checked box12442_7_gram23_checked

private def box12442_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_7_gram10_right.bind (run row12442Orientation.signs 16 0x659797a47465659797a47465659797a4a9657465a57191a551a451a7a5b69765))).map Grid.toRows)
private def box12442_7_gram26_run0 : Option (Grid 12) := box12442_7_gram26_run0Rows.map Grid.ofRows
private theorem box12442_7_gram26_run0_eq : (box12442_7_gram10_right.bind (run row12442Orientation.signs 16 0x659797a47465659797a47465659797a4a9657465a57191a551a451a7a5b69765)) = box12442_7_gram26_run0 := by decide +kernel

private theorem box12442_7_gram26_run : box12442_7_gram10_right.bind (run row12442Orientation.signs 16 0x659797a47465659797a47465659797a4a9657465a57191a551a451a7a5b69765) = box12442_7_gram26_run0 :=
  box12442_7_gram26_run0_eq

private def box12442_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_7_gram26_run0 0 0 4 6 (-67545793703079) false).map Grid.toRows)
private def box12442_7_gram26_left : Option (Grid 12) := box12442_7_gram26_leftRows.map Grid.ofRows
private theorem box12442_7_gram26_left_eq : splitChild? row12442Orientation.signs box12442_7_gram26_run0 0 0 4 6 (-67545793703079) false = box12442_7_gram26_left := by decide +kernel

private def box12442_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_7_gram26_run0 0 0 4 6 (-67545793703079) true).map Grid.toRows)
private def box12442_7_gram26_right : Option (Grid 12) := box12442_7_gram26_rightRows.map Grid.ofRows
private theorem box12442_7_gram26_right_eq : splitChild? row12442Orientation.signs box12442_7_gram26_run0 0 0 4 6 (-67545793703079) true = box12442_7_gram26_right := by decide +kernel

private def box12442_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_7_gram26_left.bind (run row12442Orientation.signs 31 0x4196917661757154516261526571765121303210517621767695615221303210659751762176769597a461947154615251a791a6746551a46194a5646152))).map Grid.toRows)
private def box12442_7_gram27_run0 : Option (Grid 12) := box12442_7_gram27_run0Rows.map Grid.ofRows
private theorem box12442_7_gram27_run0_eq : (box12442_7_gram26_left.bind (run row12442Orientation.signs 31 0x4196917661757154516261526571765121303210517621767695615221303210659751762176769597a461947154615251a791a6746551a46194a5646152)) = box12442_7_gram27_run0 := by decide +kernel

private theorem box12442_7_gram27_run : box12442_7_gram26_left.bind (run row12442Orientation.signs 31 0x4196917661757154516261526571765121303210517621767695615221303210659751762176769597a461947154615251a791a6746551a46194a5646152) = box12442_7_gram27_run0 :=
  box12442_7_gram27_run0_eq

def box12442_7_gram27 : Tree 12 := .close 31 0x4196917661757154516261526571765121303210517621767695615221303210659751762176769597a461947154615251a791a6746551a46194a5646152
private theorem box12442_7_gram27_checked : box12442_7_gram27.checkToFrom row12442Orientation.signs (fun _ => false) box12442_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box12442_7_gram27_run (by decide +kernel)

private def box12442_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_7_gram26_right.bind (run row12442Orientation.signs 23 0x654165212130321064a951a72176a964a564a1647654516261522130321064a951a72176769561a4a964a5646152))).map Grid.toRows)
private def box12442_7_gram28_run0 : Option (Grid 12) := box12442_7_gram28_run0Rows.map Grid.ofRows
private theorem box12442_7_gram28_run0_eq : (box12442_7_gram26_right.bind (run row12442Orientation.signs 23 0x654165212130321064a951a72176a964a564a1647654516261522130321064a951a72176769561a4a964a5646152)) = box12442_7_gram28_run0 := by decide +kernel

private theorem box12442_7_gram28_run : box12442_7_gram26_right.bind (run row12442Orientation.signs 23 0x654165212130321064a951a72176a964a564a1647654516261522130321064a951a72176769561a4a964a5646152) = box12442_7_gram28_run0 :=
  box12442_7_gram28_run0_eq

def box12442_7_gram28 : Tree 12 := .close 23 0x654165212130321064a951a72176a964a564a1647654516261522130321064a951a72176769561a4a964a5646152
private theorem box12442_7_gram28_checked : box12442_7_gram28.checkToFrom row12442Orientation.signs (fun _ => false) box12442_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box12442_7_gram28_run (by decide +kernel)

def box12442_7_gram26 : Tree 12 := .split 16 0x659797a47465659797a47465659797a4a9657465a57191a551a451a7a5b69765 4 6 (-67545793703079) box12442_7_gram27 box12442_7_gram28
private theorem box12442_7_gram26_checked : box12442_7_gram26.checkToFrom row12442Orientation.signs (fun _ => false) box12442_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box12442_7_gram26_run box12442_7_gram26_left_eq box12442_7_gram26_right_eq box12442_7_gram27_checked box12442_7_gram28_checked

def box12442_7_gram10 : Tree 12 := .split 0 0x0 5 6 (113944985933378) box12442_7_gram11 box12442_7_gram26
private theorem box12442_7_gram10_checked : box12442_7_gram10.checkToFrom row12442Orientation.signs (fun _ => false) box12442_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box12442_7_gram10_run box12442_7_gram10_left_eq box12442_7_gram10_right_eq box12442_7_gram11_checked box12442_7_gram26_checked

def box12442_7_gram0 : Tree 12 := .split 3 0x2130b1a43270 4 6 (-113944985933378) box12442_7_gram1 box12442_7_gram10
private theorem box12442_7_gram0_checked : box12442_7_gram0.checkToFrom row12442Orientation.signs (fun _ => false) box12442_7_start = true :=
  Tree.checkToFrom_split_eq box12442_7_gram0_run box12442_7_gram0_left_eq box12442_7_gram0_right_eq box12442_7_gram1_checked box12442_7_gram10_checked

def box12442_7 : CoherenceTree 12 := .box box12442_7_gram0

theorem box12442_7_checked : box12442_7.withAngles row12442Pattern row12442Orientation.signs row12442Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12442Pattern) (s := row12442Orientation.signs) (cuts := row12442Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box12442_7_gram0)
    box12442_7_start_eq box12442_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
