module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11968 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11968_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11968Pattern row11968Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box11968_14_start : Option (Grid 12) := box11968_14_startRows.map Grid.ofRows
private theorem box11968_14_start_eq : (some (angleStart row11968Pattern row11968Cuts (208959985835573, 209329421742506))) = box11968_14_start := by decide +kernel

private def box11968_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_14_start.bind (run row11968Orientation.signs 32 0xb372b263b3728273b2638163b372763261322130a3b8b37632768763b263b37263726172763221303276b2637263b3726372763232766173b2637263a7b2b3727632))).map Grid.toRows)
private def box11968_14_gram0_run0 : Option (Grid 12) := box11968_14_gram0_run0Rows.map Grid.ofRows
private theorem box11968_14_gram0_run0_eq : (box11968_14_start.bind (run row11968Orientation.signs 32 0xb372b263b3728273b2638163b372763261322130a3b8b37632768763b263b37263726172763221303276b2637263b3726372763232766173b2637263a7b2b3727632)) = box11968_14_gram0_run0 := by decide +kernel

private def box11968_14_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_14_gram0_run0.bind (run row11968Orientation.signs 1 0xb372))).map Grid.toRows)
private def box11968_14_gram0_run32 : Option (Grid 12) := box11968_14_gram0_run32Rows.map Grid.ofRows
private theorem box11968_14_gram0_run32_eq : (box11968_14_gram0_run0.bind (run row11968Orientation.signs 1 0xb372)) = box11968_14_gram0_run32 := by decide +kernel

private theorem box11968_14_gram0_run : box11968_14_start.bind (run row11968Orientation.signs 33 0xb372b263b3728273b2638163b372763261322130a3b8b37632768763b263b37263726172763221303276b2637263b3726372763232766173b2637263a7b2b3727632) = box11968_14_gram0_run32 :=
  run_from_eq row11968Orientation.signs 32 1 0xb372b263b3728273b2638163b372763261322130a3b8b37632768763b263b37263726172763221303276b2637263b3726372763232766173b2637263a7b2b3727632 box11968_14_gram0_run0_eq (box11968_14_gram0_run32_eq)

private def box11968_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_14_gram0_run32 0 0 5 11 (-100800185433376) false).map Grid.toRows)
private def box11968_14_gram0_left : Option (Grid 12) := box11968_14_gram0_leftRows.map Grid.ofRows
private theorem box11968_14_gram0_left_eq : splitChild? row11968Orientation.signs box11968_14_gram0_run32 0 0 5 11 (-100800185433376) false = box11968_14_gram0_left := by decide +kernel

private def box11968_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_14_gram0_run32 0 0 5 11 (-100800185433376) true).map Grid.toRows)
private def box11968_14_gram0_right : Option (Grid 12) := box11968_14_gram0_rightRows.map Grid.ofRows
private theorem box11968_14_gram0_right_eq : splitChild? row11968Orientation.signs box11968_14_gram0_run32 0 0 5 11 (-100800185433376) true = box11968_14_gram0_right := by decide +kernel

private def box11968_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_14_gram0_left.bind (run row11968Orientation.signs 32 0x61977196978691a4a1638753a653a972637291726172653271329721a7b8a3b853b8a2b721979786928682b5a2857285b875a875a375a78371838753b592976253b8a3b753b7928682b5))).map Grid.toRows)
private def box11968_14_gram1_run0 : Option (Grid 12) := box11968_14_gram1_run0Rows.map Grid.ofRows
private theorem box11968_14_gram1_run0_eq : (box11968_14_gram0_left.bind (run row11968Orientation.signs 32 0x61977196978691a4a1638753a653a972637291726172653271329721a7b8a3b853b8a2b721979786928682b5a2857285b875a875a375a78371838753b592976253b8a3b753b7928682b5)) = box11968_14_gram1_run0 := by decide +kernel

private def box11968_14_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_14_gram1_run0.bind (run row11968Orientation.signs 5 0x61977196978691a4a163))).map Grid.toRows)
private def box11968_14_gram1_run32 : Option (Grid 12) := box11968_14_gram1_run32Rows.map Grid.ofRows
private theorem box11968_14_gram1_run32_eq : (box11968_14_gram1_run0.bind (run row11968Orientation.signs 5 0x61977196978691a4a163)) = box11968_14_gram1_run32 := by decide +kernel

private theorem box11968_14_gram1_run : box11968_14_gram0_left.bind (run row11968Orientation.signs 37 0x61977196978691a4a1638753a653a972637291726172653271329721a7b8a3b853b8a2b721979786928682b5a2857285b875a875a375a78371838753b592976253b8a3b753b7928682b5) = box11968_14_gram1_run32 :=
  run_from_eq row11968Orientation.signs 32 5 0x61977196978691a4a1638753a653a972637291726172653271329721a7b8a3b853b8a2b721979786928682b5a2857285b875a875a375a78371838753b592976253b8a3b753b7928682b5 box11968_14_gram1_run0_eq (box11968_14_gram1_run32_eq)

def box11968_14_gram1 : Tree 12 := .close 37 0x61977196978691a4a1638753a653a972637291726172653271329721a7b8a3b853b8a2b721979786928682b5a2857285b875a875a375a78371838753b592976253b8a3b753b7928682b5
private theorem box11968_14_gram1_checked : box11968_14_gram1.checkToFrom row11968Orientation.signs (fun _ => false) box11968_14_gram0_left = true :=
  Tree.checkToFrom_close_eq box11968_14_gram1_run (by decide +kernel)

private def box11968_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_14_gram0_right.bind (run row11968Orientation.signs 1 0xa7b5))).map Grid.toRows)
private def box11968_14_gram2_run0 : Option (Grid 12) := box11968_14_gram2_run0Rows.map Grid.ofRows
private theorem box11968_14_gram2_run0_eq : (box11968_14_gram0_right.bind (run row11968Orientation.signs 1 0xa7b5)) = box11968_14_gram2_run0 := by decide +kernel

private theorem box11968_14_gram2_run : box11968_14_gram0_right.bind (run row11968Orientation.signs 1 0xa7b5) = box11968_14_gram2_run0 :=
  box11968_14_gram2_run0_eq

private def box11968_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_14_gram2_run0 0 0 5 6 (121920833612173) false).map Grid.toRows)
private def box11968_14_gram2_left : Option (Grid 12) := box11968_14_gram2_leftRows.map Grid.ofRows
private theorem box11968_14_gram2_left_eq : splitChild? row11968Orientation.signs box11968_14_gram2_run0 0 0 5 6 (121920833612173) false = box11968_14_gram2_left := by decide +kernel

private def box11968_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_14_gram2_run0 0 0 5 6 (121920833612173) true).map Grid.toRows)
private def box11968_14_gram2_right : Option (Grid 12) := box11968_14_gram2_rightRows.map Grid.ofRows
private theorem box11968_14_gram2_right_eq : splitChild? row11968Orientation.signs box11968_14_gram2_run0 0 0 5 6 (121920833612173) true = box11968_14_gram2_right := by decide +kernel

private def box11968_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_14_gram2_left.bind (run row11968Orientation.signs 29 0x91a4a1636372917271326132a3b7619721977285a97563729172973287329721958692867285a675936582656592976287325386928682655362))).map Grid.toRows)
private def box11968_14_gram3_run0 : Option (Grid 12) := box11968_14_gram3_run0Rows.map Grid.ofRows
private theorem box11968_14_gram3_run0_eq : (box11968_14_gram2_left.bind (run row11968Orientation.signs 29 0x91a4a1636372917271326132a3b7619721977285a97563729172973287329721958692867285a675936582656592976287325386928682655362)) = box11968_14_gram3_run0 := by decide +kernel

private theorem box11968_14_gram3_run : box11968_14_gram2_left.bind (run row11968Orientation.signs 29 0x91a4a1636372917271326132a3b7619721977285a97563729172973287329721958692867285a675936582656592976287325386928682655362) = box11968_14_gram3_run0 :=
  box11968_14_gram3_run0_eq

def box11968_14_gram3 : Tree 12 := .close 29 0x91a4a1636372917271326132a3b7619721977285a97563729172973287329721958692867285a675936582656592976287325386928682655362
private theorem box11968_14_gram3_checked : box11968_14_gram3.checkToFrom row11968Orientation.signs (fun _ => false) box11968_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box11968_14_gram3_run (by decide +kernel)

private def box11968_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_14_gram2_right.bind (run row11968Orientation.signs 1 0x5376))).map Grid.toRows)
private def box11968_14_gram4_run0 : Option (Grid 12) := box11968_14_gram4_run0Rows.map Grid.ofRows
private theorem box11968_14_gram4_run0_eq : (box11968_14_gram2_right.bind (run row11968Orientation.signs 1 0x5376)) = box11968_14_gram4_run0 := by decide +kernel

private theorem box11968_14_gram4_run : box11968_14_gram2_right.bind (run row11968Orientation.signs 1 0x5376) = box11968_14_gram4_run0 :=
  box11968_14_gram4_run0_eq

private def box11968_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_14_gram4_run0 0 0 5 11 (-64789273846043) false).map Grid.toRows)
private def box11968_14_gram4_left : Option (Grid 12) := box11968_14_gram4_leftRows.map Grid.ofRows
private theorem box11968_14_gram4_left_eq : splitChild? row11968Orientation.signs box11968_14_gram4_run0 0 0 5 11 (-64789273846043) false = box11968_14_gram4_left := by decide +kernel

private def box11968_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_14_gram4_run0 0 0 5 11 (-64789273846043) true).map Grid.toRows)
private def box11968_14_gram4_right : Option (Grid 12) := box11968_14_gram4_rightRows.map Grid.ofRows
private theorem box11968_14_gram4_right_eq : splitChild? row11968Orientation.signs box11968_14_gram4_run0 0 0 5 11 (-64789273846043) true = box11968_14_gram4_right := by decide +kernel

private def box11968_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_14_gram4_left.bind (run row11968Orientation.signs 1 0xa2b5))).map Grid.toRows)
private def box11968_14_gram5_run0 : Option (Grid 12) := box11968_14_gram5_run0Rows.map Grid.ofRows
private theorem box11968_14_gram5_run0_eq : (box11968_14_gram4_left.bind (run row11968Orientation.signs 1 0xa2b5)) = box11968_14_gram5_run0 := by decide +kernel

private theorem box11968_14_gram5_run : box11968_14_gram4_left.bind (run row11968Orientation.signs 1 0xa2b5) = box11968_14_gram5_run0 :=
  box11968_14_gram5_run0_eq

private def box11968_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_14_gram5_run0 0 0 5 6 (148375350390098) false).map Grid.toRows)
private def box11968_14_gram5_left : Option (Grid 12) := box11968_14_gram5_leftRows.map Grid.ofRows
private theorem box11968_14_gram5_left_eq : splitChild? row11968Orientation.signs box11968_14_gram5_run0 0 0 5 6 (148375350390098) false = box11968_14_gram5_left := by decide +kernel

private def box11968_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_14_gram5_run0 0 0 5 6 (148375350390098) true).map Grid.toRows)
private def box11968_14_gram5_right : Option (Grid 12) := box11968_14_gram5_rightRows.map Grid.ofRows
private theorem box11968_14_gram5_right_eq : splitChild? row11968Orientation.signs box11968_14_gram5_run0 0 0 5 6 (148375350390098) true = box11968_14_gram5_right := by decide +kernel

private def box11968_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_14_gram5_left.bind (run row11968Orientation.signs 30 0xa194a1838163a952a271a361619861a791a4a194a976a285a975a875a1639172a95297328732972195869286a285a675a37597658765936582655362))).map Grid.toRows)
private def box11968_14_gram6_run0 : Option (Grid 12) := box11968_14_gram6_run0Rows.map Grid.ofRows
private theorem box11968_14_gram6_run0_eq : (box11968_14_gram5_left.bind (run row11968Orientation.signs 30 0xa194a1838163a952a271a361619861a791a4a194a976a285a975a875a1639172a95297328732972195869286a285a675a37597658765936582655362)) = box11968_14_gram6_run0 := by decide +kernel

private theorem box11968_14_gram6_run : box11968_14_gram5_left.bind (run row11968Orientation.signs 30 0xa194a1838163a952a271a361619861a791a4a194a976a285a975a875a1639172a95297328732972195869286a285a675a37597658765936582655362) = box11968_14_gram6_run0 :=
  box11968_14_gram6_run0_eq

def box11968_14_gram6 : Tree 12 := .close 30 0xa194a1838163a952a271a361619861a791a4a194a976a285a975a875a1639172a95297328732972195869286a285a675a37597658765936582655362
private theorem box11968_14_gram6_checked : box11968_14_gram6.checkToFrom row11968Orientation.signs (fun _ => false) box11968_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box11968_14_gram6_run (by decide +kernel)

private def box11968_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_14_gram5_right.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_14_gram7_run0 : Option (Grid 12) := box11968_14_gram7_run0Rows.map Grid.ofRows
private theorem box11968_14_gram7_run0_eq : (box11968_14_gram5_right.bind (run row11968Orientation.signs 1 0xb065)) = box11968_14_gram7_run0 := by decide +kernel

private theorem box11968_14_gram7_run : box11968_14_gram5_right.bind (run row11968Orientation.signs 1 0xb065) = box11968_14_gram7_run0 :=
  box11968_14_gram7_run0_eq

def box11968_14_gram7 : Tree 12 := .close 1 0xb065
private theorem box11968_14_gram7_checked : box11968_14_gram7.checkToFrom row11968Orientation.signs (fun _ => false) box11968_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box11968_14_gram7_run (by decide +kernel)

def box11968_14_gram5 : Tree 12 := .split 1 0xa2b5 5 6 (148375350390098) box11968_14_gram6 box11968_14_gram7
private theorem box11968_14_gram5_checked : box11968_14_gram5.checkToFrom row11968Orientation.signs (fun _ => false) box11968_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box11968_14_gram5_run box11968_14_gram5_left_eq box11968_14_gram5_right_eq box11968_14_gram6_checked box11968_14_gram7_checked

private def box11968_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_14_gram4_right.bind (run row11968Orientation.signs 1 0xa7b5))).map Grid.toRows)
private def box11968_14_gram8_run0 : Option (Grid 12) := box11968_14_gram8_run0Rows.map Grid.ofRows
private theorem box11968_14_gram8_run0_eq : (box11968_14_gram4_right.bind (run row11968Orientation.signs 1 0xa7b5)) = box11968_14_gram8_run0 := by decide +kernel

private theorem box11968_14_gram8_run : box11968_14_gram4_right.bind (run row11968Orientation.signs 1 0xa7b5) = box11968_14_gram8_run0 :=
  box11968_14_gram8_run0_eq

def box11968_14_gram8 : Tree 12 := .close 1 0xa7b5
private theorem box11968_14_gram8_checked : box11968_14_gram8.checkToFrom row11968Orientation.signs (fun _ => false) box11968_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box11968_14_gram8_run (by decide +kernel)

def box11968_14_gram4 : Tree 12 := .split 1 0x5376 5 11 (-64789273846043) box11968_14_gram5 box11968_14_gram8
private theorem box11968_14_gram4_checked : box11968_14_gram4.checkToFrom row11968Orientation.signs (fun _ => false) box11968_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box11968_14_gram4_run box11968_14_gram4_left_eq box11968_14_gram4_right_eq box11968_14_gram5_checked box11968_14_gram8_checked

def box11968_14_gram2 : Tree 12 := .split 1 0xa7b5 5 6 (121920833612173) box11968_14_gram3 box11968_14_gram4
private theorem box11968_14_gram2_checked : box11968_14_gram2.checkToFrom row11968Orientation.signs (fun _ => false) box11968_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box11968_14_gram2_run box11968_14_gram2_left_eq box11968_14_gram2_right_eq box11968_14_gram3_checked box11968_14_gram4_checked

def box11968_14_gram0 : Tree 12 := .split 33 0xb372b263b3728273b2638163b372763261322130a3b8b37632768763b263b37263726172763221303276b2637263b3726372763232766173b2637263a7b2b3727632 5 11 (-100800185433376) box11968_14_gram1 box11968_14_gram2
private theorem box11968_14_gram0_checked : box11968_14_gram0.checkToFrom row11968Orientation.signs (fun _ => false) box11968_14_start = true :=
  Tree.checkToFrom_split_eq box11968_14_gram0_run box11968_14_gram0_left_eq box11968_14_gram0_right_eq box11968_14_gram1_checked box11968_14_gram2_checked

def box11968_14 : CoherenceTree 12 := .box box11968_14_gram0

theorem box11968_14_checked : box11968_14.withAngles row11968Pattern row11968Orientation.signs row11968Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11968Pattern) (s := row11968Orientation.signs) (cuts := row11968Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box11968_14_gram0)
    box11968_14_start_eq box11968_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
