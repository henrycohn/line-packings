module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box08.Bounds

/-! # Gram checks for row 23817 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23817_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram0_left.bind (run row23817Orientation.signs 5 0x70323210213032102160))).map Grid.toRows)
private def box23817_8_gram1_run0 : Option (Grid 12) := box23817_8_gram1_run0Rows.map Grid.ofRows
private theorem box23817_8_gram1_run0_eq : (box23817_8_gram0_left.bind (run row23817Orientation.signs 5 0x70323210213032102160)) = box23817_8_gram1_run0 := by decide +kernel

private theorem box23817_8_gram1_run : box23817_8_gram0_left.bind (run row23817Orientation.signs 5 0x70323210213032102160) = box23817_8_gram1_run0 :=
  box23817_8_gram1_run0_eq

private def box23817_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram1_run0 0 0 0 7 (96213855670314) false).map Grid.toRows)
private def box23817_8_gram1_left : Option (Grid 12) := box23817_8_gram1_leftRows.map Grid.ofRows
private theorem box23817_8_gram1_left_eq : splitChild? row23817Orientation.signs box23817_8_gram1_run0 0 0 0 7 (96213855670314) false = box23817_8_gram1_left := by decide +kernel

private def box23817_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram1_run0 0 0 0 7 (96213855670314) true).map Grid.toRows)
private def box23817_8_gram1_right : Option (Grid 12) := box23817_8_gram1_rightRows.map Grid.ofRows
private theorem box23817_8_gram1_right_eq : splitChild? row23817Orientation.signs box23817_8_gram1_run0 0 0 0 7 (96213855670314) true = box23817_8_gram1_right := by decide +kernel

private def box23817_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320))).map Grid.toRows)
private def box23817_8_gram2_run0 : Option (Grid 12) := box23817_8_gram2_run0Rows.map Grid.ofRows
private theorem box23817_8_gram2_run0_eq : (box23817_8_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320)) = box23817_8_gram2_run0 := by decide +kernel

private theorem box23817_8_gram2_run : box23817_8_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320) = box23817_8_gram2_run0 :=
  box23817_8_gram2_run0_eq

def box23817_8_gram2 : Tree 12 := .close 4 0x7531537071307320
private theorem box23817_8_gram2_checked : box23817_8_gram2.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box23817_8_gram2_run (by decide +kernel)

private def box23817_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram1_right.bind (run row23817Orientation.signs 1 0x2130))).map Grid.toRows)
private def box23817_8_gram3_run0 : Option (Grid 12) := box23817_8_gram3_run0Rows.map Grid.ofRows
private theorem box23817_8_gram3_run0_eq : (box23817_8_gram1_right.bind (run row23817Orientation.signs 1 0x2130)) = box23817_8_gram3_run0 := by decide +kernel

private theorem box23817_8_gram3_run : box23817_8_gram1_right.bind (run row23817Orientation.signs 1 0x2130) = box23817_8_gram3_run0 :=
  box23817_8_gram3_run0_eq

private def box23817_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram3_run0 0 0 1 2 (83854864641904) false).map Grid.toRows)
private def box23817_8_gram3_left : Option (Grid 12) := box23817_8_gram3_leftRows.map Grid.ofRows
private theorem box23817_8_gram3_left_eq : splitChild? row23817Orientation.signs box23817_8_gram3_run0 0 0 1 2 (83854864641904) false = box23817_8_gram3_left := by decide +kernel

private def box23817_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram3_run0 0 0 1 2 (83854864641904) true).map Grid.toRows)
private def box23817_8_gram3_right : Option (Grid 12) := box23817_8_gram3_rightRows.map Grid.ofRows
private theorem box23817_8_gram3_right_eq : splitChild? row23817Orientation.signs box23817_8_gram3_run0 0 0 1 2 (83854864641904) true = box23817_8_gram3_right := by decide +kernel

private def box23817_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram3_left.bind (run row23817Orientation.signs 8 0x32102160605250219160216060216120))).map Grid.toRows)
private def box23817_8_gram4_run0 : Option (Grid 12) := box23817_8_gram4_run0Rows.map Grid.ofRows
private theorem box23817_8_gram4_run0_eq : (box23817_8_gram3_left.bind (run row23817Orientation.signs 8 0x32102160605250219160216060216120)) = box23817_8_gram4_run0 := by decide +kernel

private theorem box23817_8_gram4_run : box23817_8_gram3_left.bind (run row23817Orientation.signs 8 0x32102160605250219160216060216120) = box23817_8_gram4_run0 :=
  box23817_8_gram4_run0_eq

private def box23817_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram4_run0 0 0 0 7 (114696988322116) false).map Grid.toRows)
private def box23817_8_gram4_left : Option (Grid 12) := box23817_8_gram4_leftRows.map Grid.ofRows
private theorem box23817_8_gram4_left_eq : splitChild? row23817Orientation.signs box23817_8_gram4_run0 0 0 0 7 (114696988322116) false = box23817_8_gram4_left := by decide +kernel

private def box23817_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram4_run0 0 0 0 7 (114696988322116) true).map Grid.toRows)
private def box23817_8_gram4_right : Option (Grid 12) := box23817_8_gram4_rightRows.map Grid.ofRows
private theorem box23817_8_gram4_right_eq : splitChild? row23817Orientation.signs box23817_8_gram4_run0 0 0 0 7 (114696988322116) true = box23817_8_gram4_right := by decide +kernel

private def box23817_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram4_left.bind (run row23817Orientation.signs 4 0x7531537071307320))).map Grid.toRows)
private def box23817_8_gram5_run0 : Option (Grid 12) := box23817_8_gram5_run0Rows.map Grid.ofRows
private theorem box23817_8_gram5_run0_eq : (box23817_8_gram4_left.bind (run row23817Orientation.signs 4 0x7531537071307320)) = box23817_8_gram5_run0 := by decide +kernel

private theorem box23817_8_gram5_run : box23817_8_gram4_left.bind (run row23817Orientation.signs 4 0x7531537071307320) = box23817_8_gram5_run0 :=
  box23817_8_gram5_run0_eq

def box23817_8_gram5 : Tree 12 := .close 4 0x7531537071307320
private theorem box23817_8_gram5_checked : box23817_8_gram5.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box23817_8_gram5_run (by decide +kernel)

private def box23817_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram4_right.bind (run row23817Orientation.signs 1 0x7620))).map Grid.toRows)
private def box23817_8_gram6_run0 : Option (Grid 12) := box23817_8_gram6_run0Rows.map Grid.ofRows
private theorem box23817_8_gram6_run0_eq : (box23817_8_gram4_right.bind (run row23817Orientation.signs 1 0x7620)) = box23817_8_gram6_run0 := by decide +kernel

private theorem box23817_8_gram6_run : box23817_8_gram4_right.bind (run row23817Orientation.signs 1 0x7620) = box23817_8_gram6_run0 :=
  box23817_8_gram6_run0_eq

private def box23817_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram6_run0 0 0 1 2 (70453133943213) false).map Grid.toRows)
private def box23817_8_gram6_left : Option (Grid 12) := box23817_8_gram6_leftRows.map Grid.ofRows
private theorem box23817_8_gram6_left_eq : splitChild? row23817Orientation.signs box23817_8_gram6_run0 0 0 1 2 (70453133943213) false = box23817_8_gram6_left := by decide +kernel

private def box23817_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram6_run0 0 0 1 2 (70453133943213) true).map Grid.toRows)
private def box23817_8_gram6_right : Option (Grid 12) := box23817_8_gram6_rightRows.map Grid.ofRows
private theorem box23817_8_gram6_right_eq : splitChild? row23817Orientation.signs box23817_8_gram6_run0 0 0 1 2 (70453133943213) true = box23817_8_gram6_right := by decide +kernel

private def box23817_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram6_left.bind (run row23817Orientation.signs 24 0xa096a076a693a372a072a671a24171602160762073206310a17676327132426173513251a64163216021712061204210))).map Grid.toRows)
private def box23817_8_gram7_run0 : Option (Grid 12) := box23817_8_gram7_run0Rows.map Grid.ofRows
private theorem box23817_8_gram7_run0_eq : (box23817_8_gram6_left.bind (run row23817Orientation.signs 24 0xa096a076a693a372a072a671a24171602160762073206310a17676327132426173513251a64163216021712061204210)) = box23817_8_gram7_run0 := by decide +kernel

private theorem box23817_8_gram7_run : box23817_8_gram6_left.bind (run row23817Orientation.signs 24 0xa096a076a693a372a072a671a24171602160762073206310a17676327132426173513251a64163216021712061204210) = box23817_8_gram7_run0 :=
  box23817_8_gram7_run0_eq

def box23817_8_gram7 : Tree 12 := .close 24 0xa096a076a693a372a072a671a24171602160762073206310a17676327132426173513251a64163216021712061204210
private theorem box23817_8_gram7_checked : box23817_8_gram7.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box23817_8_gram7_run (by decide +kernel)

private def box23817_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram6_right.bind (run row23817Orientation.signs 26 0xa693a3726372a671637176a9a396a29697536352a671a64192317621762091626152605275327132923153215021732071203210))).map Grid.toRows)
private def box23817_8_gram8_run0 : Option (Grid 12) := box23817_8_gram8_run0Rows.map Grid.ofRows
private theorem box23817_8_gram8_run0_eq : (box23817_8_gram6_right.bind (run row23817Orientation.signs 26 0xa693a3726372a671637176a9a396a29697536352a671a64192317621762091626152605275327132923153215021732071203210)) = box23817_8_gram8_run0 := by decide +kernel

private theorem box23817_8_gram8_run : box23817_8_gram6_right.bind (run row23817Orientation.signs 26 0xa693a3726372a671637176a9a396a29697536352a671a64192317621762091626152605275327132923153215021732071203210) = box23817_8_gram8_run0 :=
  box23817_8_gram8_run0_eq

def box23817_8_gram8 : Tree 12 := .close 26 0xa693a3726372a671637176a9a396a29697536352a671a64192317621762091626152605275327132923153215021732071203210
private theorem box23817_8_gram8_checked : box23817_8_gram8.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box23817_8_gram8_run (by decide +kernel)

def box23817_8_gram6 : Tree 12 := .split 1 0x7620 1 2 (70453133943213) box23817_8_gram7 box23817_8_gram8
private theorem box23817_8_gram6_checked : box23817_8_gram6.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box23817_8_gram6_run box23817_8_gram6_left_eq box23817_8_gram6_right_eq box23817_8_gram7_checked box23817_8_gram8_checked

def box23817_8_gram4 : Tree 12 := .split 8 0x32102160605250219160216060216120 0 7 (114696988322116) box23817_8_gram5 box23817_8_gram6
private theorem box23817_8_gram4_checked : box23817_8_gram4.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box23817_8_gram4_run box23817_8_gram4_left_eq box23817_8_gram4_right_eq box23817_8_gram5_checked box23817_8_gram6_checked

private def box23817_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram3_right.bind (run row23817Orientation.signs 11 0x73217130731071327031732071203210713221303210))).map Grid.toRows)
private def box23817_8_gram9_run0 : Option (Grid 12) := box23817_8_gram9_run0Rows.map Grid.ofRows
private theorem box23817_8_gram9_run0_eq : (box23817_8_gram3_right.bind (run row23817Orientation.signs 11 0x73217130731071327031732071203210713221303210)) = box23817_8_gram9_run0 := by decide +kernel

private theorem box23817_8_gram9_run : box23817_8_gram3_right.bind (run row23817Orientation.signs 11 0x73217130731071327031732071203210713221303210) = box23817_8_gram9_run0 :=
  box23817_8_gram9_run0_eq

def box23817_8_gram9 : Tree 12 := .close 11 0x73217130731071327031732071203210713221303210
private theorem box23817_8_gram9_checked : box23817_8_gram9.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box23817_8_gram9_run (by decide +kernel)

def box23817_8_gram3 : Tree 12 := .split 1 0x2130 1 2 (83854864641904) box23817_8_gram4 box23817_8_gram9
private theorem box23817_8_gram3_checked : box23817_8_gram3.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box23817_8_gram3_run box23817_8_gram3_left_eq box23817_8_gram3_right_eq box23817_8_gram4_checked box23817_8_gram9_checked

def box23817_8_gram1 : Tree 12 := .split 5 0x70323210213032102160 0 7 (96213855670314) box23817_8_gram2 box23817_8_gram3
theorem box23817_8_gram1_checked : box23817_8_gram1.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box23817_8_gram1_run box23817_8_gram1_left_eq box23817_8_gram1_right_eq box23817_8_gram2_checked box23817_8_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
