module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box09.Bounds

/-! # Gram checks for row 23817 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23817_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram0_left.bind (run row23817Orientation.signs 5 0x70323210213032102160))).map Grid.toRows)
private def box23817_9_gram1_run0 : Option (Grid 12) := box23817_9_gram1_run0Rows.map Grid.ofRows
private theorem box23817_9_gram1_run0_eq : (box23817_9_gram0_left.bind (run row23817Orientation.signs 5 0x70323210213032102160)) = box23817_9_gram1_run0 := by decide +kernel

private theorem box23817_9_gram1_run : box23817_9_gram0_left.bind (run row23817Orientation.signs 5 0x70323210213032102160) = box23817_9_gram1_run0 :=
  box23817_9_gram1_run0_eq

private def box23817_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram1_run0 0 0 0 7 (97003382190808) false).map Grid.toRows)
private def box23817_9_gram1_left : Option (Grid 12) := box23817_9_gram1_leftRows.map Grid.ofRows
private theorem box23817_9_gram1_left_eq : splitChild? row23817Orientation.signs box23817_9_gram1_run0 0 0 0 7 (97003382190808) false = box23817_9_gram1_left := by decide +kernel

private def box23817_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram1_run0 0 0 0 7 (97003382190808) true).map Grid.toRows)
private def box23817_9_gram1_right : Option (Grid 12) := box23817_9_gram1_rightRows.map Grid.ofRows
private theorem box23817_9_gram1_right_eq : splitChild? row23817Orientation.signs box23817_9_gram1_run0 0 0 0 7 (97003382190808) true = box23817_9_gram1_right := by decide +kernel

private def box23817_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320))).map Grid.toRows)
private def box23817_9_gram2_run0 : Option (Grid 12) := box23817_9_gram2_run0Rows.map Grid.ofRows
private theorem box23817_9_gram2_run0_eq : (box23817_9_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320)) = box23817_9_gram2_run0 := by decide +kernel

private theorem box23817_9_gram2_run : box23817_9_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320) = box23817_9_gram2_run0 :=
  box23817_9_gram2_run0_eq

def box23817_9_gram2 : Tree 12 := .close 4 0x7531537071307320
private theorem box23817_9_gram2_checked : box23817_9_gram2.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box23817_9_gram2_run (by decide +kernel)

private def box23817_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram1_right.bind (run row23817Orientation.signs 1 0x2130))).map Grid.toRows)
private def box23817_9_gram3_run0 : Option (Grid 12) := box23817_9_gram3_run0Rows.map Grid.ofRows
private theorem box23817_9_gram3_run0_eq : (box23817_9_gram1_right.bind (run row23817Orientation.signs 1 0x2130)) = box23817_9_gram3_run0 := by decide +kernel

private theorem box23817_9_gram3_run : box23817_9_gram1_right.bind (run row23817Orientation.signs 1 0x2130) = box23817_9_gram3_run0 :=
  box23817_9_gram3_run0_eq

private def box23817_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram3_run0 0 0 1 2 (84658650494360) false).map Grid.toRows)
private def box23817_9_gram3_left : Option (Grid 12) := box23817_9_gram3_leftRows.map Grid.ofRows
private theorem box23817_9_gram3_left_eq : splitChild? row23817Orientation.signs box23817_9_gram3_run0 0 0 1 2 (84658650494360) false = box23817_9_gram3_left := by decide +kernel

private def box23817_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram3_run0 0 0 1 2 (84658650494360) true).map Grid.toRows)
private def box23817_9_gram3_right : Option (Grid 12) := box23817_9_gram3_rightRows.map Grid.ofRows
private theorem box23817_9_gram3_right_eq : splitChild? row23817Orientation.signs box23817_9_gram3_run0 0 0 1 2 (84658650494360) true = box23817_9_gram3_right := by decide +kernel

private def box23817_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram3_left.bind (run row23817Orientation.signs 4 0x3210216060525021))).map Grid.toRows)
private def box23817_9_gram4_run0 : Option (Grid 12) := box23817_9_gram4_run0Rows.map Grid.ofRows
private theorem box23817_9_gram4_run0_eq : (box23817_9_gram3_left.bind (run row23817Orientation.signs 4 0x3210216060525021)) = box23817_9_gram4_run0 := by decide +kernel

private theorem box23817_9_gram4_run : box23817_9_gram3_left.bind (run row23817Orientation.signs 4 0x3210216060525021) = box23817_9_gram4_run0 :=
  box23817_9_gram4_run0_eq

private def box23817_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram4_run0 0 0 0 7 (115416496968538) false).map Grid.toRows)
private def box23817_9_gram4_left : Option (Grid 12) := box23817_9_gram4_leftRows.map Grid.ofRows
private theorem box23817_9_gram4_left_eq : splitChild? row23817Orientation.signs box23817_9_gram4_run0 0 0 0 7 (115416496968538) false = box23817_9_gram4_left := by decide +kernel

private def box23817_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram4_run0 0 0 0 7 (115416496968538) true).map Grid.toRows)
private def box23817_9_gram4_right : Option (Grid 12) := box23817_9_gram4_rightRows.map Grid.ofRows
private theorem box23817_9_gram4_right_eq : splitChild? row23817Orientation.signs box23817_9_gram4_run0 0 0 0 7 (115416496968538) true = box23817_9_gram4_right := by decide +kernel

private def box23817_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram4_left.bind (run row23817Orientation.signs 4 0x7531537071307320))).map Grid.toRows)
private def box23817_9_gram5_run0 : Option (Grid 12) := box23817_9_gram5_run0Rows.map Grid.ofRows
private theorem box23817_9_gram5_run0_eq : (box23817_9_gram4_left.bind (run row23817Orientation.signs 4 0x7531537071307320)) = box23817_9_gram5_run0 := by decide +kernel

private theorem box23817_9_gram5_run : box23817_9_gram4_left.bind (run row23817Orientation.signs 4 0x7531537071307320) = box23817_9_gram5_run0 :=
  box23817_9_gram5_run0_eq

def box23817_9_gram5 : Tree 12 := .close 4 0x7531537071307320
private theorem box23817_9_gram5_checked : box23817_9_gram5.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box23817_9_gram5_run (by decide +kernel)

private def box23817_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram4_right.bind (run row23817Orientation.signs 1 0x7620))).map Grid.toRows)
private def box23817_9_gram6_run0 : Option (Grid 12) := box23817_9_gram6_run0Rows.map Grid.ofRows
private theorem box23817_9_gram6_run0_eq : (box23817_9_gram4_right.bind (run row23817Orientation.signs 1 0x7620)) = box23817_9_gram6_run0 := by decide +kernel

private theorem box23817_9_gram6_run : box23817_9_gram4_right.bind (run row23817Orientation.signs 1 0x7620) = box23817_9_gram6_run0 :=
  box23817_9_gram6_run0_eq

private def box23817_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram6_run0 0 0 1 2 (71355846507430) false).map Grid.toRows)
private def box23817_9_gram6_left : Option (Grid 12) := box23817_9_gram6_leftRows.map Grid.ofRows
private theorem box23817_9_gram6_left_eq : splitChild? row23817Orientation.signs box23817_9_gram6_run0 0 0 1 2 (71355846507430) false = box23817_9_gram6_left := by decide +kernel

private def box23817_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram6_run0 0 0 1 2 (71355846507430) true).map Grid.toRows)
private def box23817_9_gram6_right : Option (Grid 12) := box23817_9_gram6_rightRows.map Grid.ofRows
private theorem box23817_9_gram6_right_eq : splitChild? row23817Orientation.signs box23817_9_gram6_run0 0 0 1 2 (71355846507430) true = box23817_9_gram6_right := by decide +kernel

private def box23817_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram6_left.bind (run row23817Orientation.signs 29 0xa096a076a6939053a372a072a671a24153217160216076207320a17663526052763271327032426173513251a641632153215021712061204210))).map Grid.toRows)
private def box23817_9_gram7_run0 : Option (Grid 12) := box23817_9_gram7_run0Rows.map Grid.ofRows
private theorem box23817_9_gram7_run0_eq : (box23817_9_gram6_left.bind (run row23817Orientation.signs 29 0xa096a076a6939053a372a072a671a24153217160216076207320a17663526052763271327032426173513251a641632153215021712061204210)) = box23817_9_gram7_run0 := by decide +kernel

private theorem box23817_9_gram7_run : box23817_9_gram6_left.bind (run row23817Orientation.signs 29 0xa096a076a6939053a372a072a671a24153217160216076207320a17663526052763271327032426173513251a641632153215021712061204210) = box23817_9_gram7_run0 :=
  box23817_9_gram7_run0_eq

def box23817_9_gram7 : Tree 12 := .close 29 0xa096a076a6939053a372a072a671a24153217160216076207320a17663526052763271327032426173513251a641632153215021712061204210
private theorem box23817_9_gram7_checked : box23817_9_gram7.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box23817_9_gram7_run (by decide +kernel)

private def box23817_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram6_right.bind (run row23817Orientation.signs 24 0xa096a076a693a372a67176a9a396a296a671762192607620975392536352615260527532713253215021732071203210))).map Grid.toRows)
private def box23817_9_gram8_run0 : Option (Grid 12) := box23817_9_gram8_run0Rows.map Grid.ofRows
private theorem box23817_9_gram8_run0_eq : (box23817_9_gram6_right.bind (run row23817Orientation.signs 24 0xa096a076a693a372a67176a9a396a296a671762192607620975392536352615260527532713253215021732071203210)) = box23817_9_gram8_run0 := by decide +kernel

private theorem box23817_9_gram8_run : box23817_9_gram6_right.bind (run row23817Orientation.signs 24 0xa096a076a693a372a67176a9a396a296a671762192607620975392536352615260527532713253215021732071203210) = box23817_9_gram8_run0 :=
  box23817_9_gram8_run0_eq

def box23817_9_gram8 : Tree 12 := .close 24 0xa096a076a693a372a67176a9a396a296a671762192607620975392536352615260527532713253215021732071203210
private theorem box23817_9_gram8_checked : box23817_9_gram8.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box23817_9_gram8_run (by decide +kernel)

def box23817_9_gram6 : Tree 12 := .split 1 0x7620 1 2 (71355846507430) box23817_9_gram7 box23817_9_gram8
private theorem box23817_9_gram6_checked : box23817_9_gram6.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box23817_9_gram6_run box23817_9_gram6_left_eq box23817_9_gram6_right_eq box23817_9_gram7_checked box23817_9_gram8_checked

def box23817_9_gram4 : Tree 12 := .split 4 0x3210216060525021 0 7 (115416496968538) box23817_9_gram5 box23817_9_gram6
private theorem box23817_9_gram4_checked : box23817_9_gram4.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box23817_9_gram4_run box23817_9_gram4_left_eq box23817_9_gram4_right_eq box23817_9_gram5_checked box23817_9_gram6_checked

private def box23817_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram3_right.bind (run row23817Orientation.signs 13 0x7321713021307310713270317321712032107132703221303210))).map Grid.toRows)
private def box23817_9_gram9_run0 : Option (Grid 12) := box23817_9_gram9_run0Rows.map Grid.ofRows
private theorem box23817_9_gram9_run0_eq : (box23817_9_gram3_right.bind (run row23817Orientation.signs 13 0x7321713021307310713270317321712032107132703221303210)) = box23817_9_gram9_run0 := by decide +kernel

private theorem box23817_9_gram9_run : box23817_9_gram3_right.bind (run row23817Orientation.signs 13 0x7321713021307310713270317321712032107132703221303210) = box23817_9_gram9_run0 :=
  box23817_9_gram9_run0_eq

def box23817_9_gram9 : Tree 12 := .close 13 0x7321713021307310713270317321712032107132703221303210
private theorem box23817_9_gram9_checked : box23817_9_gram9.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box23817_9_gram9_run (by decide +kernel)

def box23817_9_gram3 : Tree 12 := .split 1 0x2130 1 2 (84658650494360) box23817_9_gram4 box23817_9_gram9
private theorem box23817_9_gram3_checked : box23817_9_gram3.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box23817_9_gram3_run box23817_9_gram3_left_eq box23817_9_gram3_right_eq box23817_9_gram4_checked box23817_9_gram9_checked

def box23817_9_gram1 : Tree 12 := .split 5 0x70323210213032102160 0 7 (97003382190808) box23817_9_gram2 box23817_9_gram3
theorem box23817_9_gram1_checked : box23817_9_gram1.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box23817_9_gram1_run box23817_9_gram1_left_eq box23817_9_gram1_right_eq box23817_9_gram2_checked box23817_9_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
