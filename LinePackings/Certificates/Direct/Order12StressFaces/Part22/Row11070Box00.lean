module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11070 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11070_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11070Pattern row11070Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box11070_0_start : Option (Grid 12) := box11070_0_startRows.map Grid.ofRows
private theorem box11070_0_start_eq : (some (angleStart row11070Pattern row11070Cuts (203787883138514, 204157319045446))) = box11070_0_start := by decide +kernel

private def box11070_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_0_start.bind (run row11070Orientation.signs 4 0x21404021a6b97452))).map Grid.toRows)
private def box11070_0_gram0_run0 : Option (Grid 12) := box11070_0_gram0_run0Rows.map Grid.ofRows
private theorem box11070_0_gram0_run0_eq : (box11070_0_start.bind (run row11070Orientation.signs 4 0x21404021a6b97452)) = box11070_0_gram0_run0 := by decide +kernel

private theorem box11070_0_gram0_run : box11070_0_start.bind (run row11070Orientation.signs 4 0x21404021a6b97452) = box11070_0_gram0_run0 :=
  box11070_0_gram0_run0_eq

private def box11070_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_0_gram0_run0 0 0 4 5 (108883598559678) false).map Grid.toRows)
private def box11070_0_gram0_left : Option (Grid 12) := box11070_0_gram0_leftRows.map Grid.ofRows
private theorem box11070_0_gram0_left_eq : splitChild? row11070Orientation.signs box11070_0_gram0_run0 0 0 4 5 (108883598559678) false = box11070_0_gram0_left := by decide +kernel

private def box11070_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_0_gram0_run0 0 0 4 5 (108883598559678) true).map Grid.toRows)
private def box11070_0_gram0_right : Option (Grid 12) := box11070_0_gram0_rightRows.map Grid.ofRows
private theorem box11070_0_gram0_right_eq : splitChild? row11070Orientation.signs box11070_0_gram0_run0 0 0 4 5 (108883598559678) true = box11070_0_gram0_right := by decide +kernel

private theorem box11070_0_gram1_run : box11070_0_gram0_left.bind (run row11070Orientation.signs 0 0x0) = box11070_0_gram0_left :=
  run_from_zero row11070Orientation.signs 0 box11070_0_gram0_left

private def box11070_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_0_gram0_left 0 0 6 10 (-122461523356815) false).map Grid.toRows)
private def box11070_0_gram1_left : Option (Grid 12) := box11070_0_gram1_leftRows.map Grid.ofRows
private theorem box11070_0_gram1_left_eq : splitChild? row11070Orientation.signs box11070_0_gram0_left 0 0 6 10 (-122461523356815) false = box11070_0_gram1_left := by decide +kernel

private def box11070_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_0_gram0_left 0 0 6 10 (-122461523356815) true).map Grid.toRows)
private def box11070_0_gram1_right : Option (Grid 12) := box11070_0_gram1_rightRows.map Grid.ofRows
private theorem box11070_0_gram1_right_eq : splitChild? row11070Orientation.signs box11070_0_gram0_left 0 0 6 10 (-122461523356815) true = box11070_0_gram1_right := by decide +kernel

private theorem box11070_0_gram2_run : box11070_0_gram1_left.bind (run row11070Orientation.signs 0 0x0) = box11070_0_gram1_left :=
  run_from_zero row11070Orientation.signs 0 box11070_0_gram1_left

private def box11070_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_0_gram1_left 0 0 4 5 (61246738316794) false).map Grid.toRows)
private def box11070_0_gram2_left : Option (Grid 12) := box11070_0_gram2_leftRows.map Grid.ofRows
private theorem box11070_0_gram2_left_eq : splitChild? row11070Orientation.signs box11070_0_gram1_left 0 0 4 5 (61246738316794) false = box11070_0_gram2_left := by decide +kernel

private def box11070_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_0_gram1_left 0 0 4 5 (61246738316794) true).map Grid.toRows)
private def box11070_0_gram2_right : Option (Grid 12) := box11070_0_gram2_rightRows.map Grid.ofRows
private theorem box11070_0_gram2_right_eq : splitChild? row11070Orientation.signs box11070_0_gram1_left 0 0 4 5 (61246738316794) true = box11070_0_gram2_right := by decide +kernel

private def box11070_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_0_gram2_left.bind (run row11070Orientation.signs 2 0xa76565a4))).map Grid.toRows)
private def box11070_0_gram3_run0 : Option (Grid 12) := box11070_0_gram3_run0Rows.map Grid.ofRows
private theorem box11070_0_gram3_run0_eq : (box11070_0_gram2_left.bind (run row11070Orientation.signs 2 0xa76565a4)) = box11070_0_gram3_run0 := by decide +kernel

private theorem box11070_0_gram3_run : box11070_0_gram2_left.bind (run row11070Orientation.signs 2 0xa76565a4) = box11070_0_gram3_run0 :=
  box11070_0_gram3_run0_eq

private def box11070_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_0_gram3_run0 0 0 6 10 (-163309421201131) false).map Grid.toRows)
private def box11070_0_gram3_left : Option (Grid 12) := box11070_0_gram3_leftRows.map Grid.ofRows
private theorem box11070_0_gram3_left_eq : splitChild? row11070Orientation.signs box11070_0_gram3_run0 0 0 6 10 (-163309421201131) false = box11070_0_gram3_left := by decide +kernel

private def box11070_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_0_gram3_run0 0 0 6 10 (-163309421201131) true).map Grid.toRows)
private def box11070_0_gram3_right : Option (Grid 12) := box11070_0_gram3_rightRows.map Grid.ofRows
private theorem box11070_0_gram3_right_eq : splitChild? row11070Orientation.signs box11070_0_gram3_run0 0 0 6 10 (-163309421201131) true = box11070_0_gram3_right := by decide +kernel

private def box11070_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_0_gram3_left.bind (run row11070Orientation.signs 7 0x8496869484a2849686a582a5a264))).map Grid.toRows)
private def box11070_0_gram4_run0 : Option (Grid 12) := box11070_0_gram4_run0Rows.map Grid.ofRows
private theorem box11070_0_gram4_run0_eq : (box11070_0_gram3_left.bind (run row11070Orientation.signs 7 0x8496869484a2849686a582a5a264)) = box11070_0_gram4_run0 := by decide +kernel

private theorem box11070_0_gram4_run : box11070_0_gram3_left.bind (run row11070Orientation.signs 7 0x8496869484a2849686a582a5a264) = box11070_0_gram4_run0 :=
  box11070_0_gram4_run0_eq

def box11070_0_gram4 : Tree 12 := .close 7 0x8496869484a2849686a582a5a264
private theorem box11070_0_gram4_checked : box11070_0_gram4.checkToFrom row11070Orientation.signs (fun _ => false) box11070_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box11070_0_gram4_run (by decide +kernel)

private def box11070_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_0_gram3_right.bind (run row11070Orientation.signs 32 0xa875a765a86487baa7b9b8a9a7b6849697857685b875a76586a4a86495648742b5a865a8b8a684a6b8968496826586a982a5869474bab8a9b4a984a9b4a6a296a964))).map Grid.toRows)
private def box11070_0_gram5_run0 : Option (Grid 12) := box11070_0_gram5_run0Rows.map Grid.ofRows
private theorem box11070_0_gram5_run0_eq : (box11070_0_gram3_right.bind (run row11070Orientation.signs 32 0xa875a765a86487baa7b9b8a9a7b6849697857685b875a76586a4a86495648742b5a865a8b8a684a6b8968496826586a982a5869474bab8a9b4a984a9b4a6a296a964)) = box11070_0_gram5_run0 := by decide +kernel

private def box11070_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_0_gram5_run0.bind (run row11070Orientation.signs 1 0xa875))).map Grid.toRows)
private def box11070_0_gram5_run32 : Option (Grid 12) := box11070_0_gram5_run32Rows.map Grid.ofRows
private theorem box11070_0_gram5_run32_eq : (box11070_0_gram5_run0.bind (run row11070Orientation.signs 1 0xa875)) = box11070_0_gram5_run32 := by decide +kernel

private theorem box11070_0_gram5_run : box11070_0_gram3_right.bind (run row11070Orientation.signs 33 0xa875a765a86487baa7b9b8a9a7b6849697857685b875a76586a4a86495648742b5a865a8b8a684a6b8968496826586a982a5869474bab8a9b4a984a9b4a6a296a964) = box11070_0_gram5_run32 :=
  run_from_eq row11070Orientation.signs 32 1 0xa875a765a86487baa7b9b8a9a7b6849697857685b875a76586a4a86495648742b5a865a8b8a684a6b8968496826586a982a5869474bab8a9b4a984a9b4a6a296a964 box11070_0_gram5_run0_eq (box11070_0_gram5_run32_eq)

def box11070_0_gram5 : Tree 12 := .close 33 0xa875a765a86487baa7b9b8a9a7b6849697857685b875a76586a4a86495648742b5a865a8b8a684a6b8968496826586a982a5869474bab8a9b4a984a9b4a6a296a964
private theorem box11070_0_gram5_checked : box11070_0_gram5.checkToFrom row11070Orientation.signs (fun _ => false) box11070_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box11070_0_gram5_run (by decide +kernel)

def box11070_0_gram3 : Tree 12 := .split 2 0xa76565a4 6 10 (-163309421201131) box11070_0_gram4 box11070_0_gram5
private theorem box11070_0_gram3_checked : box11070_0_gram3.checkToFrom row11070Orientation.signs (fun _ => false) box11070_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box11070_0_gram3_run box11070_0_gram3_left_eq box11070_0_gram3_right_eq box11070_0_gram4_checked box11070_0_gram5_checked

private def box11070_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_0_gram2_right.bind (run row11070Orientation.signs 23 0x1073704371427042403143212130321074a521744372a74274212130321074a52174a75274a5a76565a4a2547452))).map Grid.toRows)
private def box11070_0_gram6_run0 : Option (Grid 12) := box11070_0_gram6_run0Rows.map Grid.ofRows
private theorem box11070_0_gram6_run0_eq : (box11070_0_gram2_right.bind (run row11070Orientation.signs 23 0x1073704371427042403143212130321074a521744372a74274212130321074a52174a75274a5a76565a4a2547452)) = box11070_0_gram6_run0 := by decide +kernel

private theorem box11070_0_gram6_run : box11070_0_gram2_right.bind (run row11070Orientation.signs 23 0x1073704371427042403143212130321074a521744372a74274212130321074a52174a75274a5a76565a4a2547452) = box11070_0_gram6_run0 :=
  box11070_0_gram6_run0_eq

def box11070_0_gram6 : Tree 12 := .close 23 0x1073704371427042403143212130321074a521744372a74274212130321074a52174a75274a5a76565a4a2547452
private theorem box11070_0_gram6_checked : box11070_0_gram6.checkToFrom row11070Orientation.signs (fun _ => false) box11070_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box11070_0_gram6_run (by decide +kernel)

def box11070_0_gram2 : Tree 12 := .split 0 0x0 4 5 (61246738316794) box11070_0_gram3 box11070_0_gram6
private theorem box11070_0_gram2_checked : box11070_0_gram2.checkToFrom row11070Orientation.signs (fun _ => false) box11070_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box11070_0_gram2_run box11070_0_gram2_left_eq box11070_0_gram2_right_eq box11070_0_gram3_checked box11070_0_gram6_checked

private def box11070_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_0_gram1_right.bind (run row11070Orientation.signs 3 0xa761b4a6a164))).map Grid.toRows)
private def box11070_0_gram7_run0 : Option (Grid 12) := box11070_0_gram7_run0Rows.map Grid.ofRows
private theorem box11070_0_gram7_run0_eq : (box11070_0_gram1_right.bind (run row11070Orientation.signs 3 0xa761b4a6a164)) = box11070_0_gram7_run0 := by decide +kernel

private theorem box11070_0_gram7_run : box11070_0_gram1_right.bind (run row11070Orientation.signs 3 0xa761b4a6a164) = box11070_0_gram7_run0 :=
  box11070_0_gram7_run0_eq

private def box11070_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_0_gram7_run0 0 0 4 5 (61246738316794) false).map Grid.toRows)
private def box11070_0_gram7_left : Option (Grid 12) := box11070_0_gram7_leftRows.map Grid.ofRows
private theorem box11070_0_gram7_left_eq : splitChild? row11070Orientation.signs box11070_0_gram7_run0 0 0 4 5 (61246738316794) false = box11070_0_gram7_left := by decide +kernel

private def box11070_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_0_gram7_run0 0 0 4 5 (61246738316794) true).map Grid.toRows)
private def box11070_0_gram7_right : Option (Grid 12) := box11070_0_gram7_rightRows.map Grid.ofRows
private theorem box11070_0_gram7_right_eq : splitChild? row11070Orientation.signs box11070_0_gram7_run0 0 0 4 5 (61246738316794) true = box11070_0_gram7_right := by decide +kernel

private def box11070_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_0_gram7_left.bind (run row11070Orientation.signs 3 0x74a582a5a254))).map Grid.toRows)
private def box11070_0_gram8_run0 : Option (Grid 12) := box11070_0_gram8_run0Rows.map Grid.ofRows
private theorem box11070_0_gram8_run0_eq : (box11070_0_gram7_left.bind (run row11070Orientation.signs 3 0x74a582a5a254)) = box11070_0_gram8_run0 := by decide +kernel

private theorem box11070_0_gram8_run : box11070_0_gram7_left.bind (run row11070Orientation.signs 3 0x74a582a5a254) = box11070_0_gram8_run0 :=
  box11070_0_gram8_run0_eq

private def box11070_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_0_gram8_run0 0 0 6 10 (-81613625512500) false).map Grid.toRows)
private def box11070_0_gram8_left : Option (Grid 12) := box11070_0_gram8_leftRows.map Grid.ofRows
private theorem box11070_0_gram8_left_eq : splitChild? row11070Orientation.signs box11070_0_gram8_run0 0 0 6 10 (-81613625512500) false = box11070_0_gram8_left := by decide +kernel

private def box11070_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_0_gram8_run0 0 0 6 10 (-81613625512500) true).map Grid.toRows)
private def box11070_0_gram8_right : Option (Grid 12) := box11070_0_gram8_rightRows.map Grid.ofRows
private theorem box11070_0_gram8_right_eq : splitChild? row11070Orientation.signs box11070_0_gram8_run0 0 0 6 10 (-81613625512500) true = box11070_0_gram8_right := by decide +kernel

private def box11070_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_0_gram8_left.bind (run row11070Orientation.signs 20 0xa8b6b875b5a48742b5a8b486b875a86482548742b8a9b5a8b8a684a6b89684968265658286a9a964))).map Grid.toRows)
private def box11070_0_gram9_run0 : Option (Grid 12) := box11070_0_gram9_run0Rows.map Grid.ofRows
private theorem box11070_0_gram9_run0_eq : (box11070_0_gram8_left.bind (run row11070Orientation.signs 20 0xa8b6b875b5a48742b5a8b486b875a86482548742b8a9b5a8b8a684a6b89684968265658286a9a964)) = box11070_0_gram9_run0 := by decide +kernel

private theorem box11070_0_gram9_run : box11070_0_gram8_left.bind (run row11070Orientation.signs 20 0xa8b6b875b5a48742b5a8b486b875a86482548742b8a9b5a8b8a684a6b89684968265658286a9a964) = box11070_0_gram9_run0 :=
  box11070_0_gram9_run0_eq

def box11070_0_gram9 : Tree 12 := .close 20 0xa8b6b875b5a48742b5a8b486b875a86482548742b8a9b5a8b8a684a6b89684968265658286a9a964
private theorem box11070_0_gram9_checked : box11070_0_gram9.checkToFrom row11070Orientation.signs (fun _ => false) box11070_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box11070_0_gram9_run (by decide +kernel)

private def box11070_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_0_gram8_right.bind (run row11070Orientation.signs 19 0xb87587baa8b9b5a8b875b5a4a7618761b8a986a9b5a8b8a6b4a681a6b896a6b986a9b9a6a964))).map Grid.toRows)
private def box11070_0_gram10_run0 : Option (Grid 12) := box11070_0_gram10_run0Rows.map Grid.ofRows
private theorem box11070_0_gram10_run0_eq : (box11070_0_gram8_right.bind (run row11070Orientation.signs 19 0xb87587baa8b9b5a8b875b5a4a7618761b8a986a9b5a8b8a6b4a681a6b896a6b986a9b9a6a964)) = box11070_0_gram10_run0 := by decide +kernel

private theorem box11070_0_gram10_run : box11070_0_gram8_right.bind (run row11070Orientation.signs 19 0xb87587baa8b9b5a8b875b5a4a7618761b8a986a9b5a8b8a6b4a681a6b896a6b986a9b9a6a964) = box11070_0_gram10_run0 :=
  box11070_0_gram10_run0_eq

def box11070_0_gram10 : Tree 12 := .close 19 0xb87587baa8b9b5a8b875b5a4a7618761b8a986a9b5a8b8a6b4a681a6b896a6b986a9b9a6a964
private theorem box11070_0_gram10_checked : box11070_0_gram10.checkToFrom row11070Orientation.signs (fun _ => false) box11070_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box11070_0_gram10_run (by decide +kernel)

def box11070_0_gram8 : Tree 12 := .split 3 0x74a582a5a254 6 10 (-81613625512500) box11070_0_gram9 box11070_0_gram10
private theorem box11070_0_gram8_checked : box11070_0_gram8.checkToFrom row11070Orientation.signs (fun _ => false) box11070_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box11070_0_gram8_run box11070_0_gram8_left_eq box11070_0_gram8_right_eq box11070_0_gram9_checked box11070_0_gram10_checked

private def box11070_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_0_gram7_right.bind (run row11070Orientation.signs 25 0x1073714370434372714270427432403143212130321074a521744372a74274212130321074a52174a7b574a5b5a4a2547452))).map Grid.toRows)
private def box11070_0_gram11_run0 : Option (Grid 12) := box11070_0_gram11_run0Rows.map Grid.ofRows
private theorem box11070_0_gram11_run0_eq : (box11070_0_gram7_right.bind (run row11070Orientation.signs 25 0x1073714370434372714270427432403143212130321074a521744372a74274212130321074a52174a7b574a5b5a4a2547452)) = box11070_0_gram11_run0 := by decide +kernel

private theorem box11070_0_gram11_run : box11070_0_gram7_right.bind (run row11070Orientation.signs 25 0x1073714370434372714270427432403143212130321074a521744372a74274212130321074a52174a7b574a5b5a4a2547452) = box11070_0_gram11_run0 :=
  box11070_0_gram11_run0_eq

def box11070_0_gram11 : Tree 12 := .close 25 0x1073714370434372714270427432403143212130321074a521744372a74274212130321074a52174a7b574a5b5a4a2547452
private theorem box11070_0_gram11_checked : box11070_0_gram11.checkToFrom row11070Orientation.signs (fun _ => false) box11070_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box11070_0_gram11_run (by decide +kernel)

def box11070_0_gram7 : Tree 12 := .split 3 0xa761b4a6a164 4 5 (61246738316794) box11070_0_gram8 box11070_0_gram11
private theorem box11070_0_gram7_checked : box11070_0_gram7.checkToFrom row11070Orientation.signs (fun _ => false) box11070_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box11070_0_gram7_run box11070_0_gram7_left_eq box11070_0_gram7_right_eq box11070_0_gram8_checked box11070_0_gram11_checked

def box11070_0_gram1 : Tree 12 := .split 0 0x0 6 10 (-122461523356815) box11070_0_gram2 box11070_0_gram7
private theorem box11070_0_gram1_checked : box11070_0_gram1.checkToFrom row11070Orientation.signs (fun _ => false) box11070_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box11070_0_gram1_run box11070_0_gram1_left_eq box11070_0_gram1_right_eq box11070_0_gram2_checked box11070_0_gram7_checked

private def box11070_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_0_gram0_right.bind (run row11070Orientation.signs 4 0x42a55462654242a5))).map Grid.toRows)
private def box11070_0_gram12_run0 : Option (Grid 12) := box11070_0_gram12_run0Rows.map Grid.ofRows
private theorem box11070_0_gram12_run0_eq : (box11070_0_gram0_right.bind (run row11070Orientation.signs 4 0x42a55462654242a5)) = box11070_0_gram12_run0 := by decide +kernel

private theorem box11070_0_gram12_run : box11070_0_gram0_right.bind (run row11070Orientation.signs 4 0x42a55462654242a5) = box11070_0_gram12_run0 :=
  box11070_0_gram12_run0_eq

def box11070_0_gram12 : Tree 12 := .close 4 0x42a55462654242a5
private theorem box11070_0_gram12_checked : box11070_0_gram12.checkToFrom row11070Orientation.signs (fun _ => false) box11070_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box11070_0_gram12_run (by decide +kernel)

def box11070_0_gram0 : Tree 12 := .split 4 0x21404021a6b97452 4 5 (108883598559678) box11070_0_gram1 box11070_0_gram12
private theorem box11070_0_gram0_checked : box11070_0_gram0.checkToFrom row11070Orientation.signs (fun _ => false) box11070_0_start = true :=
  Tree.checkToFrom_split_eq box11070_0_gram0_run box11070_0_gram0_left_eq box11070_0_gram0_right_eq box11070_0_gram1_checked box11070_0_gram12_checked

def box11070_0 : CoherenceTree 12 := .box box11070_0_gram0

theorem box11070_0_checked : box11070_0.withAngles row11070Pattern row11070Orientation.signs row11070Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11070Pattern) (s := row11070Orientation.signs) (cuts := row11070Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box11070_0_gram0)
    box11070_0_start_eq box11070_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
