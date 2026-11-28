module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18679 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18679_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18679Pattern row18679Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box18679_12_start : Option (Grid 12) := box18679_12_startRows.map Grid.ofRows
private theorem box18679_12_start_eq : (some (angleStart row18679Pattern row18679Cuts (208221114021707, 208590549928640))) = box18679_12_start := by decide +kernel

private def box18679_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_12_start.bind (run row18679Orientation.signs 7 0xb498215343716351325143802130))).map Grid.toRows)
private def box18679_12_gram0_run0 : Option (Grid 12) := box18679_12_gram0_run0Rows.map Grid.ofRows
private theorem box18679_12_gram0_run0_eq : (box18679_12_start.bind (run row18679Orientation.signs 7 0xb498215343716351325143802130)) = box18679_12_gram0_run0 := by decide +kernel

private theorem box18679_12_gram0_run : box18679_12_start.bind (run row18679Orientation.signs 7 0xb498215343716351325143802130) = box18679_12_gram0_run0 :=
  box18679_12_gram0_run0_eq

private def box18679_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram0_run0 0 0 3 9 (-117589355706549) false).map Grid.toRows)
private def box18679_12_gram0_left : Option (Grid 12) := box18679_12_gram0_leftRows.map Grid.ofRows
private theorem box18679_12_gram0_left_eq : splitChild? row18679Orientation.signs box18679_12_gram0_run0 0 0 3 9 (-117589355706549) false = box18679_12_gram0_left := by decide +kernel

private def box18679_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram0_run0 0 0 3 9 (-117589355706549) true).map Grid.toRows)
private def box18679_12_gram0_right : Option (Grid 12) := box18679_12_gram0_rightRows.map Grid.ofRows
private theorem box18679_12_gram0_right_eq : splitChild? row18679Orientation.signs box18679_12_gram0_run0 0 0 3 9 (-117589355706549) true = box18679_12_gram0_right := by decide +kernel

private def box18679_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_12_gram0_left.bind (run row18679Orientation.signs 11 0x82318230213032106397819390832153953121303210))).map Grid.toRows)
private def box18679_12_gram1_run0 : Option (Grid 12) := box18679_12_gram1_run0Rows.map Grid.ofRows
private theorem box18679_12_gram1_run0_eq : (box18679_12_gram0_left.bind (run row18679Orientation.signs 11 0x82318230213032106397819390832153953121303210)) = box18679_12_gram1_run0 := by decide +kernel

private theorem box18679_12_gram1_run : box18679_12_gram0_left.bind (run row18679Orientation.signs 11 0x82318230213032106397819390832153953121303210) = box18679_12_gram1_run0 :=
  box18679_12_gram1_run0_eq

private def box18679_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram1_run0 0 0 3 9 (-160656947550875) false).map Grid.toRows)
private def box18679_12_gram1_left : Option (Grid 12) := box18679_12_gram1_leftRows.map Grid.ofRows
private theorem box18679_12_gram1_left_eq : splitChild? row18679Orientation.signs box18679_12_gram1_run0 0 0 3 9 (-160656947550875) false = box18679_12_gram1_left := by decide +kernel

private def box18679_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram1_run0 0 0 3 9 (-160656947550875) true).map Grid.toRows)
private def box18679_12_gram1_right : Option (Grid 12) := box18679_12_gram1_rightRows.map Grid.ofRows
private theorem box18679_12_gram1_right_eq : splitChild? row18679Orientation.signs box18679_12_gram1_run0 0 0 3 9 (-160656947550875) true = box18679_12_gram1_right := by decide +kernel

private def box18679_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_12_gram1_left.bind (run row18679Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18679_12_gram2_run0 : Option (Grid 12) := box18679_12_gram2_run0Rows.map Grid.ofRows
private theorem box18679_12_gram2_run0_eq : (box18679_12_gram1_left.bind (run row18679Orientation.signs 1 0x9043)) = box18679_12_gram2_run0 := by decide +kernel

private theorem box18679_12_gram2_run : box18679_12_gram1_left.bind (run row18679Orientation.signs 1 0x9043) = box18679_12_gram2_run0 :=
  box18679_12_gram2_run0_eq

def box18679_12_gram2 : Tree 12 := .close 1 0x9043
private theorem box18679_12_gram2_checked : box18679_12_gram2.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box18679_12_gram2_run (by decide +kernel)

private theorem box18679_12_gram3_run : box18679_12_gram1_right.bind (run row18679Orientation.signs 0 0x0) = box18679_12_gram1_right :=
  run_from_zero row18679Orientation.signs 0 box18679_12_gram1_right

private def box18679_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram1_right 0 0 3 4 (89742557623100) false).map Grid.toRows)
private def box18679_12_gram3_left : Option (Grid 12) := box18679_12_gram3_leftRows.map Grid.ofRows
private theorem box18679_12_gram3_left_eq : splitChild? row18679Orientation.signs box18679_12_gram1_right 0 0 3 4 (89742557623100) false = box18679_12_gram3_left := by decide +kernel

private def box18679_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram1_right 0 0 3 4 (89742557623100) true).map Grid.toRows)
private def box18679_12_gram3_right : Option (Grid 12) := box18679_12_gram3_rightRows.map Grid.ofRows
private theorem box18679_12_gram3_right_eq : splitChild? row18679Orientation.signs box18679_12_gram1_right 0 0 3 4 (89742557623100) true = box18679_12_gram3_right := by decide +kernel

private def box18679_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_12_gram3_left.bind (run row18679Orientation.signs 15 0xb59895328541824032405432403143803240814340314380908480434031))).map Grid.toRows)
private def box18679_12_gram4_run0 : Option (Grid 12) := box18679_12_gram4_run0Rows.map Grid.ofRows
private theorem box18679_12_gram4_run0_eq : (box18679_12_gram3_left.bind (run row18679Orientation.signs 15 0xb59895328541824032405432403143803240814340314380908480434031)) = box18679_12_gram4_run0 := by decide +kernel

private theorem box18679_12_gram4_run : box18679_12_gram3_left.bind (run row18679Orientation.signs 15 0xb59895328541824032405432403143803240814340314380908480434031) = box18679_12_gram4_run0 :=
  box18679_12_gram4_run0_eq

private def box18679_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram4_run0 0 0 3 9 (-139123151628712) false).map Grid.toRows)
private def box18679_12_gram4_left : Option (Grid 12) := box18679_12_gram4_leftRows.map Grid.ofRows
private theorem box18679_12_gram4_left_eq : splitChild? row18679Orientation.signs box18679_12_gram4_run0 0 0 3 9 (-139123151628712) false = box18679_12_gram4_left := by decide +kernel

private def box18679_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram4_run0 0 0 3 9 (-139123151628712) true).map Grid.toRows)
private def box18679_12_gram4_right : Option (Grid 12) := box18679_12_gram4_rightRows.map Grid.ofRows
private theorem box18679_12_gram4_right_eq : splitChild? row18679Orientation.signs box18679_12_gram4_run0 0 0 3 9 (-139123151628712) true = box18679_12_gram4_right := by decide +kernel

private def box18679_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_12_gram4_left.bind (run row18679Orientation.signs 27 0xb480b420b0984296b062b4919031913092b8b298b19882b6b2656084918390839253b562605265328691639195319031502191302130))).map Grid.toRows)
private def box18679_12_gram5_run0 : Option (Grid 12) := box18679_12_gram5_run0Rows.map Grid.ofRows
private theorem box18679_12_gram5_run0_eq : (box18679_12_gram4_left.bind (run row18679Orientation.signs 27 0xb480b420b0984296b062b4919031913092b8b298b19882b6b2656084918390839253b562605265328691639195319031502191302130)) = box18679_12_gram5_run0 := by decide +kernel

private theorem box18679_12_gram5_run : box18679_12_gram4_left.bind (run row18679Orientation.signs 27 0xb480b420b0984296b062b4919031913092b8b298b19882b6b2656084918390839253b562605265328691639195319031502191302130) = box18679_12_gram5_run0 :=
  box18679_12_gram5_run0_eq

def box18679_12_gram5 : Tree 12 := .close 27 0xb480b420b0984296b062b4919031913092b8b298b19882b6b2656084918390839253b562605265328691639195319031502191302130
private theorem box18679_12_gram5_checked : box18679_12_gram5.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box18679_12_gram5_run (by decide +kernel)

private theorem box18679_12_gram6_run : box18679_12_gram4_right.bind (run row18679Orientation.signs 0 0x0) = box18679_12_gram4_right :=
  run_from_zero row18679Orientation.signs 0 box18679_12_gram4_right

private def box18679_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram4_right 0 0 3 4 (71861472863957) false).map Grid.toRows)
private def box18679_12_gram6_left : Option (Grid 12) := box18679_12_gram6_leftRows.map Grid.ofRows
private theorem box18679_12_gram6_left_eq : splitChild? row18679Orientation.signs box18679_12_gram4_right 0 0 3 4 (71861472863957) false = box18679_12_gram6_left := by decide +kernel

private def box18679_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram4_right 0 0 3 4 (71861472863957) true).map Grid.toRows)
private def box18679_12_gram6_right : Option (Grid 12) := box18679_12_gram6_rightRows.map Grid.ofRows
private theorem box18679_12_gram6_right_eq : splitChild? row18679Orientation.signs box18679_12_gram4_right 0 0 3 4 (71861472863957) true = box18679_12_gram6_right := by decide +kernel

private def box18679_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_12_gram6_left.bind (run row18679Orientation.signs 30 0xb480b420b298b09882b64296b062605286429081923180315021824032402140213092b8b298b2656084408392638653854382438143653263415431))).map Grid.toRows)
private def box18679_12_gram7_run0 : Option (Grid 12) := box18679_12_gram7_run0Rows.map Grid.ofRows
private theorem box18679_12_gram7_run0_eq : (box18679_12_gram6_left.bind (run row18679Orientation.signs 30 0xb480b420b298b09882b64296b062605286429081923180315021824032402140213092b8b298b2656084408392638653854382438143653263415431)) = box18679_12_gram7_run0 := by decide +kernel

private theorem box18679_12_gram7_run : box18679_12_gram6_left.bind (run row18679Orientation.signs 30 0xb480b420b298b09882b64296b062605286429081923180315021824032402140213092b8b298b2656084408392638653854382438143653263415431) = box18679_12_gram7_run0 :=
  box18679_12_gram7_run0_eq

def box18679_12_gram7 : Tree 12 := .close 30 0xb480b420b298b09882b64296b062605286429081923180315021824032402140213092b8b298b2656084408392638653854382438143653263415431
private theorem box18679_12_gram7_checked : box18679_12_gram7.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box18679_12_gram7_run (by decide +kernel)

private def box18679_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_12_gram6_right.bind (run row18679Orientation.signs 26 0x926191302130321090b8219692636392b062605291325021213092b8b29882b6b265608492632153653286918240324091434031))).map Grid.toRows)
private def box18679_12_gram8_run0 : Option (Grid 12) := box18679_12_gram8_run0Rows.map Grid.ofRows
private theorem box18679_12_gram8_run0_eq : (box18679_12_gram6_right.bind (run row18679Orientation.signs 26 0x926191302130321090b8219692636392b062605291325021213092b8b29882b6b265608492632153653286918240324091434031)) = box18679_12_gram8_run0 := by decide +kernel

private theorem box18679_12_gram8_run : box18679_12_gram6_right.bind (run row18679Orientation.signs 26 0x926191302130321090b8219692636392b062605291325021213092b8b29882b6b265608492632153653286918240324091434031) = box18679_12_gram8_run0 :=
  box18679_12_gram8_run0_eq

def box18679_12_gram8 : Tree 12 := .close 26 0x926191302130321090b8219692636392b062605291325021213092b8b29882b6b265608492632153653286918240324091434031
private theorem box18679_12_gram8_checked : box18679_12_gram8.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box18679_12_gram8_run (by decide +kernel)

def box18679_12_gram6 : Tree 12 := .split 0 0x0 3 4 (71861472863957) box18679_12_gram7 box18679_12_gram8
private theorem box18679_12_gram6_checked : box18679_12_gram6.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box18679_12_gram6_run box18679_12_gram6_left_eq box18679_12_gram6_right_eq box18679_12_gram7_checked box18679_12_gram8_checked

def box18679_12_gram4 : Tree 12 := .split 15 0xb59895328541824032405432403143803240814340314380908480434031 3 9 (-139123151628712) box18679_12_gram5 box18679_12_gram6
private theorem box18679_12_gram4_checked : box18679_12_gram4.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box18679_12_gram4_run box18679_12_gram4_left_eq box18679_12_gram4_right_eq box18679_12_gram5_checked box18679_12_gram6_checked

private def box18679_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_12_gram3_right.bind (run row18679Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18679_12_gram9_run0 : Option (Grid 12) := box18679_12_gram9_run0Rows.map Grid.ofRows
private theorem box18679_12_gram9_run0_eq : (box18679_12_gram3_right.bind (run row18679Orientation.signs 1 0x9043)) = box18679_12_gram9_run0 := by decide +kernel

private theorem box18679_12_gram9_run : box18679_12_gram3_right.bind (run row18679Orientation.signs 1 0x9043) = box18679_12_gram9_run0 :=
  box18679_12_gram9_run0_eq

def box18679_12_gram9 : Tree 12 := .close 1 0x9043
private theorem box18679_12_gram9_checked : box18679_12_gram9.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box18679_12_gram9_run (by decide +kernel)

def box18679_12_gram3 : Tree 12 := .split 0 0x0 3 4 (89742557623100) box18679_12_gram4 box18679_12_gram9
private theorem box18679_12_gram3_checked : box18679_12_gram3.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box18679_12_gram3_run box18679_12_gram3_left_eq box18679_12_gram3_right_eq box18679_12_gram4_checked box18679_12_gram9_checked

def box18679_12_gram1 : Tree 12 := .split 11 0x82318230213032106397819390832153953121303210 3 9 (-160656947550875) box18679_12_gram2 box18679_12_gram3
private theorem box18679_12_gram1_checked : box18679_12_gram1.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box18679_12_gram1_run box18679_12_gram1_left_eq box18679_12_gram1_right_eq box18679_12_gram2_checked box18679_12_gram3_checked

private def box18679_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_12_gram0_right.bind (run row18679Orientation.signs 18 0x213032102153823021303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box18679_12_gram10_run0 : Option (Grid 12) := box18679_12_gram10_run0Rows.map Grid.ofRows
private theorem box18679_12_gram10_run0_eq : (box18679_12_gram0_right.bind (run row18679Orientation.signs 18 0x213032102153823021303210215321303210215321303210215321303210215321303210)) = box18679_12_gram10_run0 := by decide +kernel

private theorem box18679_12_gram10_run : box18679_12_gram0_right.bind (run row18679Orientation.signs 18 0x213032102153823021303210215321303210215321303210215321303210215321303210) = box18679_12_gram10_run0 :=
  box18679_12_gram10_run0_eq

private def box18679_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram10_run0 0 0 3 4 (126761267470040) false).map Grid.toRows)
private def box18679_12_gram10_left : Option (Grid 12) := box18679_12_gram10_leftRows.map Grid.ofRows
private theorem box18679_12_gram10_left_eq : splitChild? row18679Orientation.signs box18679_12_gram10_run0 0 0 3 4 (126761267470040) false = box18679_12_gram10_left := by decide +kernel

private def box18679_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram10_run0 0 0 3 4 (126761267470040) true).map Grid.toRows)
private def box18679_12_gram10_right : Option (Grid 12) := box18679_12_gram10_rightRows.map Grid.ofRows
private theorem box18679_12_gram10_right_eq : splitChild? row18679Orientation.signs box18679_12_gram10_run0 0 0 3 4 (126761267470040) true = box18679_12_gram10_right := by decide +kernel

private def box18679_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_12_gram10_left.bind (run row18679Orientation.signs 4 0x9284824082318143))).map Grid.toRows)
private def box18679_12_gram11_run0 : Option (Grid 12) := box18679_12_gram11_run0Rows.map Grid.ofRows
private theorem box18679_12_gram11_run0_eq : (box18679_12_gram10_left.bind (run row18679Orientation.signs 4 0x9284824082318143)) = box18679_12_gram11_run0 := by decide +kernel

private theorem box18679_12_gram11_run : box18679_12_gram10_left.bind (run row18679Orientation.signs 4 0x9284824082318143) = box18679_12_gram11_run0 :=
  box18679_12_gram11_run0_eq

private def box18679_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram11_run0 0 0 3 9 (-72088758595504) false).map Grid.toRows)
private def box18679_12_gram11_left : Option (Grid 12) := box18679_12_gram11_leftRows.map Grid.ofRows
private theorem box18679_12_gram11_left_eq : splitChild? row18679Orientation.signs box18679_12_gram11_run0 0 0 3 9 (-72088758595504) false = box18679_12_gram11_left := by decide +kernel

private def box18679_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram11_run0 0 0 3 9 (-72088758595504) true).map Grid.toRows)
private def box18679_12_gram11_right : Option (Grid 12) := box18679_12_gram11_rightRows.map Grid.ofRows
private theorem box18679_12_gram11_right_eq : splitChild? row18679Orientation.signs box18679_12_gram11_run0 0 0 3 9 (-72088758595504) true = box18679_12_gram11_right := by decide +kernel

private theorem box18679_12_gram12_run : box18679_12_gram11_left.bind (run row18679Orientation.signs 0 0x0) = box18679_12_gram11_left :=
  run_from_zero row18679Orientation.signs 0 box18679_12_gram11_left

private def box18679_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram11_left 0 0 3 4 (88301742794613) false).map Grid.toRows)
private def box18679_12_gram12_left : Option (Grid 12) := box18679_12_gram12_leftRows.map Grid.ofRows
private theorem box18679_12_gram12_left_eq : splitChild? row18679Orientation.signs box18679_12_gram11_left 0 0 3 4 (88301742794613) false = box18679_12_gram12_left := by decide +kernel

private def box18679_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram11_left 0 0 3 4 (88301742794613) true).map Grid.toRows)
private def box18679_12_gram12_right : Option (Grid 12) := box18679_12_gram12_rightRows.map Grid.ofRows
private theorem box18679_12_gram12_right_eq : splitChild? row18679Orientation.signs box18679_12_gram11_left 0 0 3 4 (88301742794613) true = box18679_12_gram12_right := by decide +kernel

private def box18679_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_12_gram12_left.bind (run row18679Orientation.signs 8 0x40314380324040838043954163415431))).map Grid.toRows)
private def box18679_12_gram13_run0 : Option (Grid 12) := box18679_12_gram13_run0Rows.map Grid.ofRows
private theorem box18679_12_gram13_run0_eq : (box18679_12_gram12_left.bind (run row18679Orientation.signs 8 0x40314380324040838043954163415431)) = box18679_12_gram13_run0 := by decide +kernel

private theorem box18679_12_gram13_run : box18679_12_gram12_left.bind (run row18679Orientation.signs 8 0x40314380324040838043954163415431) = box18679_12_gram13_run0 :=
  box18679_12_gram13_run0_eq

private def box18679_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram13_run0 0 0 3 9 (-94839057151027) false).map Grid.toRows)
private def box18679_12_gram13_left : Option (Grid 12) := box18679_12_gram13_leftRows.map Grid.ofRows
private theorem box18679_12_gram13_left_eq : splitChild? row18679Orientation.signs box18679_12_gram13_run0 0 0 3 9 (-94839057151027) false = box18679_12_gram13_left := by decide +kernel

private def box18679_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram13_run0 0 0 3 9 (-94839057151027) true).map Grid.toRows)
private def box18679_12_gram13_right : Option (Grid 12) := box18679_12_gram13_rightRows.map Grid.ofRows
private theorem box18679_12_gram13_right_eq : splitChild? row18679Orientation.signs box18679_12_gram13_run0 0 0 3 9 (-94839057151027) true = box18679_12_gram13_right := by decide +kernel

private theorem box18679_12_gram14_run : box18679_12_gram13_left.bind (run row18679Orientation.signs 0 0x0) = box18679_12_gram13_left :=
  run_from_zero row18679Orientation.signs 0 box18679_12_gram13_left

private def box18679_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram13_left 0 0 3 4 (71449889823661) false).map Grid.toRows)
private def box18679_12_gram14_left : Option (Grid 12) := box18679_12_gram14_leftRows.map Grid.ofRows
private theorem box18679_12_gram14_left_eq : splitChild? row18679Orientation.signs box18679_12_gram13_left 0 0 3 4 (71449889823661) false = box18679_12_gram14_left := by decide +kernel

private def box18679_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram13_left 0 0 3 4 (71449889823661) true).map Grid.toRows)
private def box18679_12_gram14_right : Option (Grid 12) := box18679_12_gram14_rightRows.map Grid.ofRows
private theorem box18679_12_gram14_right_eq : splitChild? row18679Orientation.signs box18679_12_gram13_left 0 0 3 4 (71449889823661) true = box18679_12_gram14_right := by decide +kernel

private def box18679_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_12_gram14_left.bind (run row18679Orientation.signs 2 0x30414083))).map Grid.toRows)
private def box18679_12_gram15_run0 : Option (Grid 12) := box18679_12_gram15_run0Rows.map Grid.ofRows
private theorem box18679_12_gram15_run0_eq : (box18679_12_gram14_left.bind (run row18679Orientation.signs 2 0x30414083)) = box18679_12_gram15_run0 := by decide +kernel

private theorem box18679_12_gram15_run : box18679_12_gram14_left.bind (run row18679Orientation.signs 2 0x30414083) = box18679_12_gram15_run0 :=
  box18679_12_gram15_run0_eq

def box18679_12_gram15 : Tree 12 := .close 2 0x30414083
private theorem box18679_12_gram15_checked : box18679_12_gram15.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box18679_12_gram15_run (by decide +kernel)

private def box18679_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_12_gram14_right.bind (run row18679Orientation.signs 29 0x91629142213032104296219692636392913292b8b29882b6b26592636532b5986384854186429532543282403240213021538243814340313240))).map Grid.toRows)
private def box18679_12_gram16_run0 : Option (Grid 12) := box18679_12_gram16_run0Rows.map Grid.ofRows
private theorem box18679_12_gram16_run0_eq : (box18679_12_gram14_right.bind (run row18679Orientation.signs 29 0x91629142213032104296219692636392913292b8b29882b6b26592636532b5986384854186429532543282403240213021538243814340313240)) = box18679_12_gram16_run0 := by decide +kernel

private theorem box18679_12_gram16_run : box18679_12_gram14_right.bind (run row18679Orientation.signs 29 0x91629142213032104296219692636392913292b8b29882b6b26592636532b5986384854186429532543282403240213021538243814340313240) = box18679_12_gram16_run0 :=
  box18679_12_gram16_run0_eq

def box18679_12_gram16 : Tree 12 := .close 29 0x91629142213032104296219692636392913292b8b29882b6b26592636532b5986384854186429532543282403240213021538243814340313240
private theorem box18679_12_gram16_checked : box18679_12_gram16.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box18679_12_gram16_run (by decide +kernel)

def box18679_12_gram14 : Tree 12 := .split 0 0x0 3 4 (71449889823661) box18679_12_gram15 box18679_12_gram16
private theorem box18679_12_gram14_checked : box18679_12_gram14.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box18679_12_gram14_run box18679_12_gram14_left_eq box18679_12_gram14_right_eq box18679_12_gram15_checked box18679_12_gram16_checked

private def box18679_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_12_gram13_right.bind (run row18679Orientation.signs 1 0x2130))).map Grid.toRows)
private def box18679_12_gram17_run0 : Option (Grid 12) := box18679_12_gram17_run0Rows.map Grid.ofRows
private theorem box18679_12_gram17_run0_eq : (box18679_12_gram13_right.bind (run row18679Orientation.signs 1 0x2130)) = box18679_12_gram17_run0 := by decide +kernel

private theorem box18679_12_gram17_run : box18679_12_gram13_right.bind (run row18679Orientation.signs 1 0x2130) = box18679_12_gram17_run0 :=
  box18679_12_gram17_run0_eq

private def box18679_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram17_run0 0 0 3 4 (71449889823661) false).map Grid.toRows)
private def box18679_12_gram17_left : Option (Grid 12) := box18679_12_gram17_leftRows.map Grid.ofRows
private theorem box18679_12_gram17_left_eq : splitChild? row18679Orientation.signs box18679_12_gram17_run0 0 0 3 4 (71449889823661) false = box18679_12_gram17_left := by decide +kernel

private def box18679_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram17_run0 0 0 3 4 (71449889823661) true).map Grid.toRows)
private def box18679_12_gram17_right : Option (Grid 12) := box18679_12_gram17_rightRows.map Grid.ofRows
private theorem box18679_12_gram17_right_eq : splitChild? row18679Orientation.signs box18679_12_gram17_run0 0 0 3 4 (71449889823661) true = box18679_12_gram17_right := by decide +kernel

private def box18679_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_12_gram17_left.bind (run row18679Orientation.signs 3 0x926392436341))).map Grid.toRows)
private def box18679_12_gram18_run0 : Option (Grid 12) := box18679_12_gram18_run0Rows.map Grid.ofRows
private theorem box18679_12_gram18_run0_eq : (box18679_12_gram17_left.bind (run row18679Orientation.signs 3 0x926392436341)) = box18679_12_gram18_run0 := by decide +kernel

private theorem box18679_12_gram18_run : box18679_12_gram17_left.bind (run row18679Orientation.signs 3 0x926392436341) = box18679_12_gram18_run0 :=
  box18679_12_gram18_run0_eq

def box18679_12_gram18 : Tree 12 := .close 3 0x926392436341
private theorem box18679_12_gram18_checked : box18679_12_gram18.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box18679_12_gram18_run (by decide +kernel)

private def box18679_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_12_gram17_right.bind (run row18679Orientation.signs 24 0x91439362916291429132632132402130321092b8b2984296219682949174749382939183926398439243814340313240))).map Grid.toRows)
private def box18679_12_gram19_run0 : Option (Grid 12) := box18679_12_gram19_run0Rows.map Grid.ofRows
private theorem box18679_12_gram19_run0_eq : (box18679_12_gram17_right.bind (run row18679Orientation.signs 24 0x91439362916291429132632132402130321092b8b2984296219682949174749382939183926398439243814340313240)) = box18679_12_gram19_run0 := by decide +kernel

private theorem box18679_12_gram19_run : box18679_12_gram17_right.bind (run row18679Orientation.signs 24 0x91439362916291429132632132402130321092b8b2984296219682949174749382939183926398439243814340313240) = box18679_12_gram19_run0 :=
  box18679_12_gram19_run0_eq

def box18679_12_gram19 : Tree 12 := .close 24 0x91439362916291429132632132402130321092b8b2984296219682949174749382939183926398439243814340313240
private theorem box18679_12_gram19_checked : box18679_12_gram19.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box18679_12_gram19_run (by decide +kernel)

def box18679_12_gram17 : Tree 12 := .split 1 0x2130 3 4 (71449889823661) box18679_12_gram18 box18679_12_gram19
private theorem box18679_12_gram17_checked : box18679_12_gram17.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box18679_12_gram17_run box18679_12_gram17_left_eq box18679_12_gram17_right_eq box18679_12_gram18_checked box18679_12_gram19_checked

def box18679_12_gram13 : Tree 12 := .split 8 0x40314380324040838043954163415431 3 9 (-94839057151027) box18679_12_gram14 box18679_12_gram17
private theorem box18679_12_gram13_checked : box18679_12_gram13.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box18679_12_gram13_run box18679_12_gram13_left_eq box18679_12_gram13_right_eq box18679_12_gram14_checked box18679_12_gram17_checked

private def box18679_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_12_gram12_right.bind (run row18679Orientation.signs 5 0x21308642824032404031))).map Grid.toRows)
private def box18679_12_gram20_run0 : Option (Grid 12) := box18679_12_gram20_run0Rows.map Grid.ofRows
private theorem box18679_12_gram20_run0_eq : (box18679_12_gram12_right.bind (run row18679Orientation.signs 5 0x21308642824032404031)) = box18679_12_gram20_run0 := by decide +kernel

private theorem box18679_12_gram20_run : box18679_12_gram12_right.bind (run row18679Orientation.signs 5 0x21308642824032404031) = box18679_12_gram20_run0 :=
  box18679_12_gram20_run0_eq

private def box18679_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram20_run0 0 0 3 9 (-94839057151027) false).map Grid.toRows)
private def box18679_12_gram20_left : Option (Grid 12) := box18679_12_gram20_leftRows.map Grid.ofRows
private theorem box18679_12_gram20_left_eq : splitChild? row18679Orientation.signs box18679_12_gram20_run0 0 0 3 9 (-94839057151027) false = box18679_12_gram20_left := by decide +kernel

private def box18679_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram20_run0 0 0 3 9 (-94839057151027) true).map Grid.toRows)
private def box18679_12_gram20_right : Option (Grid 12) := box18679_12_gram20_rightRows.map Grid.ofRows
private theorem box18679_12_gram20_right_eq : splitChild? row18679Orientation.signs box18679_12_gram20_run0 0 0 3 9 (-94839057151027) true = box18679_12_gram20_right := by decide +kernel

private theorem box18679_12_gram21_run : box18679_12_gram20_left.bind (run row18679Orientation.signs 0 0x0) = box18679_12_gram20_left :=
  run_from_zero row18679Orientation.signs 0 box18679_12_gram20_left

private def box18679_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram20_left 0 0 3 4 (107531505132326) false).map Grid.toRows)
private def box18679_12_gram21_left : Option (Grid 12) := box18679_12_gram21_leftRows.map Grid.ofRows
private theorem box18679_12_gram21_left_eq : splitChild? row18679Orientation.signs box18679_12_gram20_left 0 0 3 4 (107531505132326) false = box18679_12_gram21_left := by decide +kernel

private def box18679_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram20_left 0 0 3 4 (107531505132326) true).map Grid.toRows)
private def box18679_12_gram21_right : Option (Grid 12) := box18679_12_gram21_rightRows.map Grid.ofRows
private theorem box18679_12_gram21_right_eq : splitChild? row18679Orientation.signs box18679_12_gram20_left 0 0 3 4 (107531505132326) true = box18679_12_gram21_right := by decide +kernel

private def box18679_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_12_gram21_left.bind (run row18679Orientation.signs 20 0x638486428240324042312130b0848243b0613240b198b384b1849084608491438143214340313240))).map Grid.toRows)
private def box18679_12_gram22_run0 : Option (Grid 12) := box18679_12_gram22_run0Rows.map Grid.ofRows
private theorem box18679_12_gram22_run0_eq : (box18679_12_gram21_left.bind (run row18679Orientation.signs 20 0x638486428240324042312130b0848243b0613240b198b384b1849084608491438143214340313240)) = box18679_12_gram22_run0 := by decide +kernel

private theorem box18679_12_gram22_run : box18679_12_gram21_left.bind (run row18679Orientation.signs 20 0x638486428240324042312130b0848243b0613240b198b384b1849084608491438143214340313240) = box18679_12_gram22_run0 :=
  box18679_12_gram22_run0_eq

private def box18679_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram22_run0 0 0 3 9 (-106214206428788) false).map Grid.toRows)
private def box18679_12_gram22_left : Option (Grid 12) := box18679_12_gram22_leftRows.map Grid.ofRows
private theorem box18679_12_gram22_left_eq : splitChild? row18679Orientation.signs box18679_12_gram22_run0 0 0 3 9 (-106214206428788) false = box18679_12_gram22_left := by decide +kernel

private def box18679_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram22_run0 0 0 3 9 (-106214206428788) true).map Grid.toRows)
private def box18679_12_gram22_right : Option (Grid 12) := box18679_12_gram22_rightRows.map Grid.ofRows
private theorem box18679_12_gram22_right_eq : splitChild? row18679Orientation.signs box18679_12_gram22_run0 0 0 3 9 (-106214206428788) true = box18679_12_gram22_right := by decide +kernel

private def box18679_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_12_gram22_left.bind (run row18679Orientation.signs 31 0x219691b46184b19286919261b4809130213092b890b8b298618492632143b0628691b2913240b19863976394608492639143904360526532423150212130))).map Grid.toRows)
private def box18679_12_gram23_run0 : Option (Grid 12) := box18679_12_gram23_run0Rows.map Grid.ofRows
private theorem box18679_12_gram23_run0_eq : (box18679_12_gram22_left.bind (run row18679Orientation.signs 31 0x219691b46184b19286919261b4809130213092b890b8b298618492632143b0628691b2913240b19863976394608492639143904360526532423150212130)) = box18679_12_gram23_run0 := by decide +kernel

private theorem box18679_12_gram23_run : box18679_12_gram22_left.bind (run row18679Orientation.signs 31 0x219691b46184b19286919261b4809130213092b890b8b298618492632143b0628691b2913240b19863976394608492639143904360526532423150212130) = box18679_12_gram23_run0 :=
  box18679_12_gram23_run0_eq

def box18679_12_gram23 : Tree 12 := .close 31 0x219691b46184b19286919261b4809130213092b890b8b298618492632143b0628691b2913240b19863976394608492639143904360526532423150212130
private theorem box18679_12_gram23_checked : box18679_12_gram23.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box18679_12_gram23_run (by decide +kernel)

private def box18679_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_12_gram22_right.bind (run row18679Orientation.signs 10 0x3210329621966384869292b8b29882b6b2939263))).map Grid.toRows)
private def box18679_12_gram24_run0 : Option (Grid 12) := box18679_12_gram24_run0Rows.map Grid.ofRows
private theorem box18679_12_gram24_run0_eq : (box18679_12_gram22_right.bind (run row18679Orientation.signs 10 0x3210329621966384869292b8b29882b6b2939263)) = box18679_12_gram24_run0 := by decide +kernel

private theorem box18679_12_gram24_run : box18679_12_gram22_right.bind (run row18679Orientation.signs 10 0x3210329621966384869292b8b29882b6b2939263) = box18679_12_gram24_run0 :=
  box18679_12_gram24_run0_eq

def box18679_12_gram24 : Tree 12 := .close 10 0x3210329621966384869292b8b29882b6b2939263
private theorem box18679_12_gram24_checked : box18679_12_gram24.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box18679_12_gram24_run (by decide +kernel)

def box18679_12_gram22 : Tree 12 := .split 20 0x638486428240324042312130b0848243b0613240b198b384b1849084608491438143214340313240 3 9 (-106214206428788) box18679_12_gram23 box18679_12_gram24
private theorem box18679_12_gram22_checked : box18679_12_gram22.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram21_left = true :=
  Tree.checkToFrom_split_eq box18679_12_gram22_run box18679_12_gram22_left_eq box18679_12_gram22_right_eq box18679_12_gram23_checked box18679_12_gram24_checked

private def box18679_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_12_gram21_right.bind (run row18679Orientation.signs 13 0xb493b483b362b291b3613240b198639492439143814342314031))).map Grid.toRows)
private def box18679_12_gram25_run0 : Option (Grid 12) := box18679_12_gram25_run0Rows.map Grid.ofRows
private theorem box18679_12_gram25_run0_eq : (box18679_12_gram21_right.bind (run row18679Orientation.signs 13 0xb493b483b362b291b3613240b198639492439143814342314031)) = box18679_12_gram25_run0 := by decide +kernel

private theorem box18679_12_gram25_run : box18679_12_gram21_right.bind (run row18679Orientation.signs 13 0xb493b483b362b291b3613240b198639492439143814342314031) = box18679_12_gram25_run0 :=
  box18679_12_gram25_run0_eq

def box18679_12_gram25 : Tree 12 := .close 13 0xb493b483b362b291b3613240b198639492439143814342314031
private theorem box18679_12_gram25_checked : box18679_12_gram25.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box18679_12_gram25_run (by decide +kernel)

def box18679_12_gram21 : Tree 12 := .split 0 0x0 3 4 (107531505132326) box18679_12_gram22 box18679_12_gram25
private theorem box18679_12_gram21_checked : box18679_12_gram21.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box18679_12_gram21_run box18679_12_gram21_left_eq box18679_12_gram21_right_eq box18679_12_gram22_checked box18679_12_gram25_checked

private theorem box18679_12_gram26_run : box18679_12_gram20_right.bind (run row18679Orientation.signs 0 0x0) = box18679_12_gram20_right :=
  run_from_zero row18679Orientation.signs 0 box18679_12_gram20_right

private def box18679_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram20_right 0 0 3 4 (107531505132326) false).map Grid.toRows)
private def box18679_12_gram26_left : Option (Grid 12) := box18679_12_gram26_leftRows.map Grid.ofRows
private theorem box18679_12_gram26_left_eq : splitChild? row18679Orientation.signs box18679_12_gram20_right 0 0 3 4 (107531505132326) false = box18679_12_gram26_left := by decide +kernel

private def box18679_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram20_right 0 0 3 4 (107531505132326) true).map Grid.toRows)
private def box18679_12_gram26_right : Option (Grid 12) := box18679_12_gram26_rightRows.map Grid.ofRows
private theorem box18679_12_gram26_right_eq : splitChild? row18679Orientation.signs box18679_12_gram20_right 0 0 3 4 (107531505132326) true = box18679_12_gram26_right := by decide +kernel

private def box18679_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_12_gram26_left.bind (run row18679Orientation.signs 13 0x92839263639282b992b8b29882b6b29392633240b38463844031))).map Grid.toRows)
private def box18679_12_gram27_run0 : Option (Grid 12) := box18679_12_gram27_run0Rows.map Grid.ofRows
private theorem box18679_12_gram27_run0_eq : (box18679_12_gram26_left.bind (run row18679Orientation.signs 13 0x92839263639282b992b8b29882b6b29392633240b38463844031)) = box18679_12_gram27_run0 := by decide +kernel

private theorem box18679_12_gram27_run : box18679_12_gram26_left.bind (run row18679Orientation.signs 13 0x92839263639282b992b8b29882b6b29392633240b38463844031) = box18679_12_gram27_run0 :=
  box18679_12_gram27_run0_eq

def box18679_12_gram27 : Tree 12 := .close 13 0x92839263639282b992b8b29882b6b29392633240b38463844031
private theorem box18679_12_gram27_checked : box18679_12_gram27.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box18679_12_gram27_run (by decide +kernel)

private def box18679_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_12_gram26_right.bind (run row18679Orientation.signs 15 0xb29882b6b296926492638642634242318240213032106384214342314031))).map Grid.toRows)
private def box18679_12_gram28_run0 : Option (Grid 12) := box18679_12_gram28_run0Rows.map Grid.ofRows
private theorem box18679_12_gram28_run0_eq : (box18679_12_gram26_right.bind (run row18679Orientation.signs 15 0xb29882b6b296926492638642634242318240213032106384214342314031)) = box18679_12_gram28_run0 := by decide +kernel

private theorem box18679_12_gram28_run : box18679_12_gram26_right.bind (run row18679Orientation.signs 15 0xb29882b6b296926492638642634242318240213032106384214342314031) = box18679_12_gram28_run0 :=
  box18679_12_gram28_run0_eq

def box18679_12_gram28 : Tree 12 := .close 15 0xb29882b6b296926492638642634242318240213032106384214342314031
private theorem box18679_12_gram28_checked : box18679_12_gram28.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box18679_12_gram28_run (by decide +kernel)

def box18679_12_gram26 : Tree 12 := .split 0 0x0 3 4 (107531505132326) box18679_12_gram27 box18679_12_gram28
private theorem box18679_12_gram26_checked : box18679_12_gram26.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box18679_12_gram26_run box18679_12_gram26_left_eq box18679_12_gram26_right_eq box18679_12_gram27_checked box18679_12_gram28_checked

def box18679_12_gram20 : Tree 12 := .split 5 0x21308642824032404031 3 9 (-94839057151027) box18679_12_gram21 box18679_12_gram26
private theorem box18679_12_gram20_checked : box18679_12_gram20.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box18679_12_gram20_run box18679_12_gram20_left_eq box18679_12_gram20_right_eq box18679_12_gram21_checked box18679_12_gram26_checked

def box18679_12_gram12 : Tree 12 := .split 0 0x0 3 4 (88301742794613) box18679_12_gram13 box18679_12_gram20
private theorem box18679_12_gram12_checked : box18679_12_gram12.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box18679_12_gram12_run box18679_12_gram12_left_eq box18679_12_gram12_right_eq box18679_12_gram13_checked box18679_12_gram20_checked

private def box18679_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_12_gram11_right.bind (run row18679Orientation.signs 27 0x40314380431040b8b496b0626052b932b432502121303210219692846084917474b392b3b2938642b43282404296829492b3b293b398))).map Grid.toRows)
private def box18679_12_gram29_run0 : Option (Grid 12) := box18679_12_gram29_run0Rows.map Grid.ofRows
private theorem box18679_12_gram29_run0_eq : (box18679_12_gram11_right.bind (run row18679Orientation.signs 27 0x40314380431040b8b496b0626052b932b432502121303210219692846084917474b392b3b2938642b43282404296829492b3b293b398)) = box18679_12_gram29_run0 := by decide +kernel

private theorem box18679_12_gram29_run : box18679_12_gram11_right.bind (run row18679Orientation.signs 27 0x40314380431040b8b496b0626052b932b432502121303210219692846084917474b392b3b2938642b43282404296829492b3b293b398) = box18679_12_gram29_run0 :=
  box18679_12_gram29_run0_eq

def box18679_12_gram29 : Tree 12 := .close 27 0x40314380431040b8b496b0626052b932b432502121303210219692846084917474b392b3b2938642b43282404296829492b3b293b398
private theorem box18679_12_gram29_checked : box18679_12_gram29.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box18679_12_gram29_run (by decide +kernel)

def box18679_12_gram11 : Tree 12 := .split 4 0x9284824082318143 3 9 (-72088758595504) box18679_12_gram12 box18679_12_gram29
private theorem box18679_12_gram11_checked : box18679_12_gram11.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box18679_12_gram11_run box18679_12_gram11_left_eq box18679_12_gram11_right_eq box18679_12_gram12_checked box18679_12_gram29_checked

private def box18679_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_12_gram10_right.bind (run row18679Orientation.signs 4 0x8231819491747431))).map Grid.toRows)
private def box18679_12_gram30_run0 : Option (Grid 12) := box18679_12_gram30_run0Rows.map Grid.ofRows
private theorem box18679_12_gram30_run0_eq : (box18679_12_gram10_right.bind (run row18679Orientation.signs 4 0x8231819491747431)) = box18679_12_gram30_run0 := by decide +kernel

private theorem box18679_12_gram30_run : box18679_12_gram10_right.bind (run row18679Orientation.signs 4 0x8231819491747431) = box18679_12_gram30_run0 :=
  box18679_12_gram30_run0_eq

private def box18679_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram30_run0 0 0 3 9 (-72088758595504) false).map Grid.toRows)
private def box18679_12_gram30_left : Option (Grid 12) := box18679_12_gram30_leftRows.map Grid.ofRows
private theorem box18679_12_gram30_left_eq : splitChild? row18679Orientation.signs box18679_12_gram30_run0 0 0 3 9 (-72088758595504) false = box18679_12_gram30_left := by decide +kernel

private def box18679_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram30_run0 0 0 3 9 (-72088758595504) true).map Grid.toRows)
private def box18679_12_gram30_right : Option (Grid 12) := box18679_12_gram30_rightRows.map Grid.ofRows
private theorem box18679_12_gram30_right_eq : splitChild? row18679Orientation.signs box18679_12_gram30_run0 0 0 3 9 (-72088758595504) true = box18679_12_gram30_right := by decide +kernel

private def box18679_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_12_gram30_left.bind (run row18679Orientation.signs 16 0xb29882b6b2969264926363206042423121306084864282403240423140314398))).map Grid.toRows)
private def box18679_12_gram31_run0 : Option (Grid 12) := box18679_12_gram31_run0Rows.map Grid.ofRows
private theorem box18679_12_gram31_run0_eq : (box18679_12_gram30_left.bind (run row18679Orientation.signs 16 0xb29882b6b2969264926363206042423121306084864282403240423140314398)) = box18679_12_gram31_run0 := by decide +kernel

private theorem box18679_12_gram31_run : box18679_12_gram30_left.bind (run row18679Orientation.signs 16 0xb29882b6b2969264926363206042423121306084864282403240423140314398) = box18679_12_gram31_run0 :=
  box18679_12_gram31_run0_eq

def box18679_12_gram31 : Tree 12 := .close 16 0xb29882b6b2969264926363206042423121306084864282403240423140314398
private theorem box18679_12_gram31_checked : box18679_12_gram31.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box18679_12_gram31_run (by decide +kernel)

private def box18679_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_12_gram30_right.bind (run row18679Orientation.signs 3 0x92b3b293b398))).map Grid.toRows)
private def box18679_12_gram32_run0 : Option (Grid 12) := box18679_12_gram32_run0Rows.map Grid.ofRows
private theorem box18679_12_gram32_run0_eq : (box18679_12_gram30_right.bind (run row18679Orientation.signs 3 0x92b3b293b398)) = box18679_12_gram32_run0 := by decide +kernel

private theorem box18679_12_gram32_run : box18679_12_gram30_right.bind (run row18679Orientation.signs 3 0x92b3b293b398) = box18679_12_gram32_run0 :=
  box18679_12_gram32_run0_eq

private def box18679_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram32_run0 0 0 3 4 (165220792145467) false).map Grid.toRows)
private def box18679_12_gram32_left : Option (Grid 12) := box18679_12_gram32_leftRows.map Grid.ofRows
private theorem box18679_12_gram32_left_eq : splitChild? row18679Orientation.signs box18679_12_gram32_run0 0 0 3 4 (165220792145467) false = box18679_12_gram32_left := by decide +kernel

private def box18679_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_12_gram32_run0 0 0 3 4 (165220792145467) true).map Grid.toRows)
private def box18679_12_gram32_right : Option (Grid 12) := box18679_12_gram32_rightRows.map Grid.ofRows
private theorem box18679_12_gram32_right_eq : splitChild? row18679Orientation.signs box18679_12_gram32_run0 0 0 3 4 (165220792145467) true = box18679_12_gram32_right := by decide +kernel

private def box18679_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_12_gram32_left.bind (run row18679Orientation.signs 6 0x428082408294926442314031))).map Grid.toRows)
private def box18679_12_gram33_run0 : Option (Grid 12) := box18679_12_gram33_run0Rows.map Grid.ofRows
private theorem box18679_12_gram33_run0_eq : (box18679_12_gram32_left.bind (run row18679Orientation.signs 6 0x428082408294926442314031)) = box18679_12_gram33_run0 := by decide +kernel

private theorem box18679_12_gram33_run : box18679_12_gram32_left.bind (run row18679Orientation.signs 6 0x428082408294926442314031) = box18679_12_gram33_run0 :=
  box18679_12_gram33_run0_eq

def box18679_12_gram33 : Tree 12 := .close 6 0x428082408294926442314031
private theorem box18679_12_gram33_checked : box18679_12_gram33.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram32_left = true :=
  Tree.checkToFrom_close_eq box18679_12_gram33_run (by decide +kernel)

private def box18679_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_12_gram32_right.bind (run row18679Orientation.signs 28 0x321032b621966194638492849174926486714371743142318240713021303210b39876946394619493849184874382438143704374314031))).map Grid.toRows)
private def box18679_12_gram34_run0 : Option (Grid 12) := box18679_12_gram34_run0Rows.map Grid.ofRows
private theorem box18679_12_gram34_run0_eq : (box18679_12_gram32_right.bind (run row18679Orientation.signs 28 0x321032b621966194638492849174926486714371743142318240713021303210b39876946394619493849184874382438143704374314031)) = box18679_12_gram34_run0 := by decide +kernel

private theorem box18679_12_gram34_run : box18679_12_gram32_right.bind (run row18679Orientation.signs 28 0x321032b621966194638492849174926486714371743142318240713021303210b39876946394619493849184874382438143704374314031) = box18679_12_gram34_run0 :=
  box18679_12_gram34_run0_eq

def box18679_12_gram34 : Tree 12 := .close 28 0x321032b621966194638492849174926486714371743142318240713021303210b39876946394619493849184874382438143704374314031
private theorem box18679_12_gram34_checked : box18679_12_gram34.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box18679_12_gram34_run (by decide +kernel)

def box18679_12_gram32 : Tree 12 := .split 3 0x92b3b293b398 3 4 (165220792145467) box18679_12_gram33 box18679_12_gram34
private theorem box18679_12_gram32_checked : box18679_12_gram32.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box18679_12_gram32_run box18679_12_gram32_left_eq box18679_12_gram32_right_eq box18679_12_gram33_checked box18679_12_gram34_checked

def box18679_12_gram30 : Tree 12 := .split 4 0x8231819491747431 3 9 (-72088758595504) box18679_12_gram31 box18679_12_gram32
private theorem box18679_12_gram30_checked : box18679_12_gram30.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box18679_12_gram30_run box18679_12_gram30_left_eq box18679_12_gram30_right_eq box18679_12_gram31_checked box18679_12_gram32_checked

def box18679_12_gram10 : Tree 12 := .split 18 0x213032102153823021303210215321303210215321303210215321303210215321303210 3 4 (126761267470040) box18679_12_gram11 box18679_12_gram30
private theorem box18679_12_gram10_checked : box18679_12_gram10.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box18679_12_gram10_run box18679_12_gram10_left_eq box18679_12_gram10_right_eq box18679_12_gram11_checked box18679_12_gram30_checked

def box18679_12_gram0 : Tree 12 := .split 7 0xb498215343716351325143802130 3 9 (-117589355706549) box18679_12_gram1 box18679_12_gram10
private theorem box18679_12_gram0_checked : box18679_12_gram0.checkToFrom row18679Orientation.signs (fun _ => false) box18679_12_start = true :=
  Tree.checkToFrom_split_eq box18679_12_gram0_run box18679_12_gram0_left_eq box18679_12_gram0_right_eq box18679_12_gram1_checked box18679_12_gram10_checked

def box18679_12 : CoherenceTree 12 := .box box18679_12_gram0

theorem box18679_12_checked : box18679_12.withAngles row18679Pattern row18679Orientation.signs row18679Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18679Pattern) (s := row18679Orientation.signs) (cuts := row18679Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box18679_12_gram0)
    box18679_12_start_eq box18679_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
