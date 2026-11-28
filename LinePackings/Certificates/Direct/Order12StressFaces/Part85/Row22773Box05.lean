module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22773Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22773Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22773 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22773_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22773Pattern row22773Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box22773_5_start : Option (Grid 12) := box22773_5_startRows.map Grid.ofRows
private theorem box22773_5_start_eq : (some (angleStart row22773Pattern row22773Cuts (206004498580110, 206373934487043))) = box22773_5_start := by decide +kernel

private def box22773_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_5_start.bind (run row22773Orientation.signs 26 0x2153503121303210b3a57385b17521538430213032102153b78153718051502121303210ba857385215385716490439021303210))).map Grid.toRows)
private def box22773_5_gram0_run0 : Option (Grid 12) := box22773_5_gram0_run0Rows.map Grid.ofRows
private theorem box22773_5_gram0_run0_eq : (box22773_5_start.bind (run row22773Orientation.signs 26 0x2153503121303210b3a57385b17521538430213032102153b78153718051502121303210ba857385215385716490439021303210)) = box22773_5_gram0_run0 := by decide +kernel

private theorem box22773_5_gram0_run : box22773_5_start.bind (run row22773Orientation.signs 26 0x2153503121303210b3a57385b17521538430213032102153b78153718051502121303210ba857385215385716490439021303210) = box22773_5_gram0_run0 :=
  box22773_5_gram0_run0_eq

private def box22773_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_5_gram0_run0 0 0 4 8 (-112329178307710) false).map Grid.toRows)
private def box22773_5_gram0_left : Option (Grid 12) := box22773_5_gram0_leftRows.map Grid.ofRows
private theorem box22773_5_gram0_left_eq : splitChild? row22773Orientation.signs box22773_5_gram0_run0 0 0 4 8 (-112329178307710) false = box22773_5_gram0_left := by decide +kernel

private def box22773_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_5_gram0_run0 0 0 4 8 (-112329178307710) true).map Grid.toRows)
private def box22773_5_gram0_right : Option (Grid 12) := box22773_5_gram0_rightRows.map Grid.ofRows
private theorem box22773_5_gram0_right_eq : splitChild? row22773Orientation.signs box22773_5_gram0_run0 0 0 4 8 (-112329178307710) true = box22773_5_gram0_right := by decide +kernel

private def box22773_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_5_gram0_left.bind (run row22773Orientation.signs 26 0x312021b5b264b4a84287b29692a384b18271b9413210b4a8b1759184215384b1b781b48121303210b4a8b1752153b78121303210))).map Grid.toRows)
private def box22773_5_gram1_run0 : Option (Grid 12) := box22773_5_gram1_run0Rows.map Grid.ofRows
private theorem box22773_5_gram1_run0_eq : (box22773_5_gram0_left.bind (run row22773Orientation.signs 26 0x312021b5b264b4a84287b29692a384b18271b9413210b4a8b1759184215384b1b781b48121303210b4a8b1752153b78121303210)) = box22773_5_gram1_run0 := by decide +kernel

private theorem box22773_5_gram1_run : box22773_5_gram0_left.bind (run row22773Orientation.signs 26 0x312021b5b264b4a84287b29692a384b18271b9413210b4a8b1759184215384b1b781b48121303210b4a8b1752153b78121303210) = box22773_5_gram1_run0 :=
  box22773_5_gram1_run0_eq

def box22773_5_gram1 : Tree 12 := .close 26 0x312021b5b264b4a84287b29692a384b18271b9413210b4a8b1759184215384b1b781b48121303210b4a8b1752153b78121303210
private theorem box22773_5_gram1_checked : box22773_5_gram1.checkToFrom row22773Orientation.signs (fun _ => false) box22773_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box22773_5_gram1_run (by decide +kernel)

private def box22773_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_5_gram0_right.bind (run row22773Orientation.signs 21 0xb251a05121303210a17592a3215321303210a7b82153b781213032105487b175a7842153b78121303210))).map Grid.toRows)
private def box22773_5_gram2_run0 : Option (Grid 12) := box22773_5_gram2_run0Rows.map Grid.ofRows
private theorem box22773_5_gram2_run0_eq : (box22773_5_gram0_right.bind (run row22773Orientation.signs 21 0xb251a05121303210a17592a3215321303210a7b82153b781213032105487b175a7842153b78121303210)) = box22773_5_gram2_run0 := by decide +kernel

private theorem box22773_5_gram2_run : box22773_5_gram0_right.bind (run row22773Orientation.signs 21 0xb251a05121303210a17592a3215321303210a7b82153b781213032105487b175a7842153b78121303210) = box22773_5_gram2_run0 :=
  box22773_5_gram2_run0_eq

private def box22773_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_5_gram2_run0 0 0 3 4 (112218650785951) false).map Grid.toRows)
private def box22773_5_gram2_left : Option (Grid 12) := box22773_5_gram2_leftRows.map Grid.ofRows
private theorem box22773_5_gram2_left_eq : splitChild? row22773Orientation.signs box22773_5_gram2_run0 0 0 3 4 (112218650785951) false = box22773_5_gram2_left := by decide +kernel

private def box22773_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_5_gram2_run0 0 0 3 4 (112218650785951) true).map Grid.toRows)
private def box22773_5_gram2_right : Option (Grid 12) := box22773_5_gram2_rightRows.map Grid.ofRows
private theorem box22773_5_gram2_right_eq : splitChild? row22773Orientation.signs box22773_5_gram2_run0 0 0 3 4 (112218650785951) true = box22773_5_gram2_right := by decide +kernel

private def box22773_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_5_gram2_left.bind (run row22773Orientation.signs 4 0xb052b4a5b4755431))).map Grid.toRows)
private def box22773_5_gram3_run0 : Option (Grid 12) := box22773_5_gram3_run0Rows.map Grid.ofRows
private theorem box22773_5_gram3_run0_eq : (box22773_5_gram2_left.bind (run row22773Orientation.signs 4 0xb052b4a5b4755431)) = box22773_5_gram3_run0 := by decide +kernel

private theorem box22773_5_gram3_run : box22773_5_gram2_left.bind (run row22773Orientation.signs 4 0xb052b4a5b4755431) = box22773_5_gram3_run0 :=
  box22773_5_gram3_run0_eq

private def box22773_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_5_gram3_run0 0 0 3 4 (78778951777066) false).map Grid.toRows)
private def box22773_5_gram3_left : Option (Grid 12) := box22773_5_gram3_leftRows.map Grid.ofRows
private theorem box22773_5_gram3_left_eq : splitChild? row22773Orientation.signs box22773_5_gram3_run0 0 0 3 4 (78778951777066) false = box22773_5_gram3_left := by decide +kernel

private def box22773_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_5_gram3_run0 0 0 3 4 (78778951777066) true).map Grid.toRows)
private def box22773_5_gram3_right : Option (Grid 12) := box22773_5_gram3_rightRows.map Grid.ofRows
private theorem box22773_5_gram3_right_eq : splitChild? row22773Orientation.signs box22773_5_gram3_run0 0 0 3 4 (78778951777066) true = box22773_5_gram3_right := by decide +kernel

private def box22773_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_5_gram3_left.bind (run row22773Orientation.signs 7 0x40b6b4a554a34093b043b3415431))).map Grid.toRows)
private def box22773_5_gram4_run0 : Option (Grid 12) := box22773_5_gram4_run0Rows.map Grid.ofRows
private theorem box22773_5_gram4_run0_eq : (box22773_5_gram3_left.bind (run row22773Orientation.signs 7 0x40b6b4a554a34093b043b3415431)) = box22773_5_gram4_run0 := by decide +kernel

private theorem box22773_5_gram4_run : box22773_5_gram3_left.bind (run row22773Orientation.signs 7 0x40b6b4a554a34093b043b3415431) = box22773_5_gram4_run0 :=
  box22773_5_gram4_run0_eq

def box22773_5_gram4 : Tree 12 := .close 7 0x40b6b4a554a34093b043b3415431
private theorem box22773_5_gram4_checked : box22773_5_gram4.checkToFrom row22773Orientation.signs (fun _ => false) box22773_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box22773_5_gram4_run (by decide +kernel)

private def box22773_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_5_gram3_right.bind (run row22773Orientation.signs 28 0x431040a6a6b5a043605250b1a051503165b0b064b0525371b251b1a571a4a120a064b296a096a6b5b941a6406540a6b564909143a0434031))).map Grid.toRows)
private def box22773_5_gram5_run0 : Option (Grid 12) := box22773_5_gram5_run0Rows.map Grid.ofRows
private theorem box22773_5_gram5_run0_eq : (box22773_5_gram3_right.bind (run row22773Orientation.signs 28 0x431040a6a6b5a043605250b1a051503165b0b064b0525371b251b1a571a4a120a064b296a096a6b5b941a6406540a6b564909143a0434031)) = box22773_5_gram5_run0 := by decide +kernel

private theorem box22773_5_gram5_run : box22773_5_gram3_right.bind (run row22773Orientation.signs 28 0x431040a6a6b5a043605250b1a051503165b0b064b0525371b251b1a571a4a120a064b296a096a6b5b941a6406540a6b564909143a0434031) = box22773_5_gram5_run0 :=
  box22773_5_gram5_run0_eq

def box22773_5_gram5 : Tree 12 := .close 28 0x431040a6a6b5a043605250b1a051503165b0b064b0525371b251b1a571a4a120a064b296a096a6b5b941a6406540a6b564909143a0434031
private theorem box22773_5_gram5_checked : box22773_5_gram5.checkToFrom row22773Orientation.signs (fun _ => false) box22773_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box22773_5_gram5_run (by decide +kernel)

def box22773_5_gram3 : Tree 12 := .split 4 0xb052b4a5b4755431 3 4 (78778951777066) box22773_5_gram4 box22773_5_gram5
private theorem box22773_5_gram3_checked : box22773_5_gram3.checkToFrom row22773Orientation.signs (fun _ => false) box22773_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box22773_5_gram3_run box22773_5_gram3_left_eq box22773_5_gram3_right_eq box22773_5_gram4_checked box22773_5_gram5_checked

private def box22773_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_5_gram2_right.bind (run row22773Orientation.signs 8 0x64904031b4a5b475847554a343a24231))).map Grid.toRows)
private def box22773_5_gram6_run0 : Option (Grid 12) := box22773_5_gram6_run0Rows.map Grid.ofRows
private theorem box22773_5_gram6_run0_eq : (box22773_5_gram2_right.bind (run row22773Orientation.signs 8 0x64904031b4a5b475847554a343a24231)) = box22773_5_gram6_run0 := by decide +kernel

private theorem box22773_5_gram6_run : box22773_5_gram2_right.bind (run row22773Orientation.signs 8 0x64904031b4a5b475847554a343a24231) = box22773_5_gram6_run0 :=
  box22773_5_gram6_run0_eq

private def box22773_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_5_gram6_run0 0 0 4 8 (-79832821254172) false).map Grid.toRows)
private def box22773_5_gram6_left : Option (Grid 12) := box22773_5_gram6_leftRows.map Grid.ofRows
private theorem box22773_5_gram6_left_eq : splitChild? row22773Orientation.signs box22773_5_gram6_run0 0 0 4 8 (-79832821254172) false = box22773_5_gram6_left := by decide +kernel

private def box22773_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_5_gram6_run0 0 0 4 8 (-79832821254172) true).map Grid.toRows)
private def box22773_5_gram6_right : Option (Grid 12) := box22773_5_gram6_rightRows.map Grid.ofRows
private theorem box22773_5_gram6_right_eq : splitChild? row22773Orientation.signs box22773_5_gram6_run0 0 0 4 8 (-79832821254172) true = box22773_5_gram6_right := by decide +kernel

private def box22773_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_5_gram6_left.bind (run row22773Orientation.signs 14 0xb064b083605250b1b341403165b0b46043b8b4a8b064b0838043b341))).map Grid.toRows)
private def box22773_5_gram7_run0 : Option (Grid 12) := box22773_5_gram7_run0Rows.map Grid.ofRows
private theorem box22773_5_gram7_run0_eq : (box22773_5_gram6_left.bind (run row22773Orientation.signs 14 0xb064b083605250b1b341403165b0b46043b8b4a8b064b0838043b341)) = box22773_5_gram7_run0 := by decide +kernel

private theorem box22773_5_gram7_run : box22773_5_gram6_left.bind (run row22773Orientation.signs 14 0xb064b083605250b1b341403165b0b46043b8b4a8b064b0838043b341) = box22773_5_gram7_run0 :=
  box22773_5_gram7_run0_eq

def box22773_5_gram7 : Tree 12 := .close 14 0xb064b083605250b1b341403165b0b46043b8b4a8b064b0838043b341
private theorem box22773_5_gram7_checked : box22773_5_gram7.checkToFrom row22773Orientation.signs (fun _ => false) box22773_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box22773_5_gram7_run (by decide +kernel)

private def box22773_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_5_gram6_right.bind (run row22773Orientation.signs 2 0xa075a784))).map Grid.toRows)
private def box22773_5_gram8_run0 : Option (Grid 12) := box22773_5_gram8_run0Rows.map Grid.ofRows
private theorem box22773_5_gram8_run0_eq : (box22773_5_gram6_right.bind (run row22773Orientation.signs 2 0xa075a784)) = box22773_5_gram8_run0 := by decide +kernel

private theorem box22773_5_gram8_run : box22773_5_gram6_right.bind (run row22773Orientation.signs 2 0xa075a784) = box22773_5_gram8_run0 :=
  box22773_5_gram8_run0_eq

def box22773_5_gram8 : Tree 12 := .close 2 0xa075a784
private theorem box22773_5_gram8_checked : box22773_5_gram8.checkToFrom row22773Orientation.signs (fun _ => false) box22773_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box22773_5_gram8_run (by decide +kernel)

def box22773_5_gram6 : Tree 12 := .split 8 0x64904031b4a5b475847554a343a24231 4 8 (-79832821254172) box22773_5_gram7 box22773_5_gram8
private theorem box22773_5_gram6_checked : box22773_5_gram6.checkToFrom row22773Orientation.signs (fun _ => false) box22773_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box22773_5_gram6_run box22773_5_gram6_left_eq box22773_5_gram6_right_eq box22773_5_gram7_checked box22773_5_gram8_checked

def box22773_5_gram2 : Tree 12 := .split 21 0xb251a05121303210a17592a3215321303210a7b82153b781213032105487b175a7842153b78121303210 3 4 (112218650785951) box22773_5_gram3 box22773_5_gram6
private theorem box22773_5_gram2_checked : box22773_5_gram2.checkToFrom row22773Orientation.signs (fun _ => false) box22773_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box22773_5_gram2_run box22773_5_gram2_left_eq box22773_5_gram2_right_eq box22773_5_gram3_checked box22773_5_gram6_checked

def box22773_5_gram0 : Tree 12 := .split 26 0x2153503121303210b3a57385b17521538430213032102153b78153718051502121303210ba857385215385716490439021303210 4 8 (-112329178307710) box22773_5_gram1 box22773_5_gram2
private theorem box22773_5_gram0_checked : box22773_5_gram0.checkToFrom row22773Orientation.signs (fun _ => false) box22773_5_start = true :=
  Tree.checkToFrom_split_eq box22773_5_gram0_run box22773_5_gram0_left_eq box22773_5_gram0_right_eq box22773_5_gram1_checked box22773_5_gram2_checked

def box22773_5 : CoherenceTree 12 := .box box22773_5_gram0

theorem box22773_5_checked : box22773_5.withAngles row22773Pattern row22773Orientation.signs row22773Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22773Pattern) (s := row22773Orientation.signs) (cuts := row22773Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box22773_5_gram0)
    box22773_5_start_eq box22773_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
