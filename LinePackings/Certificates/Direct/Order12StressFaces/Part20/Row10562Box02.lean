module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10562 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10562_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10562Pattern row10562Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box10562_2_start : Option (Grid 12) := box10562_2_startRows.map Grid.ofRows
private theorem box10562_2_start_eq : (some (angleStart row10562Pattern row10562Cuts (204526754952379, 204896190859312))) = box10562_2_start := by decide +kernel

private def box10562_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_2_start.bind (run row10562Orientation.signs 4 0x213072a865823260))).map Grid.toRows)
private def box10562_2_gram0_run0 : Option (Grid 12) := box10562_2_gram0_run0Rows.map Grid.ofRows
private theorem box10562_2_gram0_run0_eq : (box10562_2_start.bind (run row10562Orientation.signs 4 0x213072a865823260)) = box10562_2_gram0_run0 := by decide +kernel

private theorem box10562_2_gram0_run : box10562_2_start.bind (run row10562Orientation.signs 4 0x213072a865823260) = box10562_2_gram0_run0 :=
  box10562_2_gram0_run0_eq

private def box10562_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_2_gram0_run0 0 0 4 7 (-110324860391599) false).map Grid.toRows)
private def box10562_2_gram0_left : Option (Grid 12) := box10562_2_gram0_leftRows.map Grid.ofRows
private theorem box10562_2_gram0_left_eq : splitChild? row10562Orientation.signs box10562_2_gram0_run0 0 0 4 7 (-110324860391599) false = box10562_2_gram0_left := by decide +kernel

private def box10562_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_2_gram0_run0 0 0 4 7 (-110324860391599) true).map Grid.toRows)
private def box10562_2_gram0_right : Option (Grid 12) := box10562_2_gram0_rightRows.map Grid.ofRows
private theorem box10562_2_gram0_right_eq : splitChild? row10562Orientation.signs box10562_2_gram0_run0 0 0 4 7 (-110324860391599) true = box10562_2_gram0_right := by decide +kernel

private def box10562_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_2_gram0_left.bind (run row10562Orientation.signs 29 0x65b885b665b885b6431065b885b640314380431065b885b640314380431065b885b640314380431065b885b64031438065b885b665b8648785b6))).map Grid.toRows)
private def box10562_2_gram1_run0 : Option (Grid 12) := box10562_2_gram1_run0Rows.map Grid.ofRows
private theorem box10562_2_gram1_run0_eq : (box10562_2_gram0_left.bind (run row10562Orientation.signs 29 0x65b885b665b885b6431065b885b640314380431065b885b640314380431065b885b640314380431065b885b64031438065b885b665b8648785b6)) = box10562_2_gram1_run0 := by decide +kernel

private theorem box10562_2_gram1_run : box10562_2_gram0_left.bind (run row10562Orientation.signs 29 0x65b885b665b885b6431065b885b640314380431065b885b640314380431065b885b640314380431065b885b64031438065b885b665b8648785b6) = box10562_2_gram1_run0 :=
  box10562_2_gram1_run0_eq

private def box10562_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_2_gram1_run0 0 0 3 4 (89281067433161) false).map Grid.toRows)
private def box10562_2_gram1_left : Option (Grid 12) := box10562_2_gram1_leftRows.map Grid.ofRows
private theorem box10562_2_gram1_left_eq : splitChild? row10562Orientation.signs box10562_2_gram1_run0 0 0 3 4 (89281067433161) false = box10562_2_gram1_left := by decide +kernel

private def box10562_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_2_gram1_run0 0 0 3 4 (89281067433161) true).map Grid.toRows)
private def box10562_2_gram1_right : Option (Grid 12) := box10562_2_gram1_rightRows.map Grid.ofRows
private theorem box10562_2_gram1_right_eq : splitChild? row10562Orientation.signs box10562_2_gram1_run0 0 0 3 4 (89281067433161) true = box10562_2_gram1_right := by decide +kernel

private def box10562_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_2_gram1_left.bind (run row10562Orientation.signs 28 0x8231213032102183213032102183324021304210403143803260425021306084804350825062603240314380326085b66084648381434031))).map Grid.toRows)
private def box10562_2_gram2_run0 : Option (Grid 12) := box10562_2_gram2_run0Rows.map Grid.ofRows
private theorem box10562_2_gram2_run0_eq : (box10562_2_gram1_left.bind (run row10562Orientation.signs 28 0x8231213032102183213032102183324021304210403143803260425021306084804350825062603240314380326085b66084648381434031)) = box10562_2_gram2_run0 := by decide +kernel

private theorem box10562_2_gram2_run : box10562_2_gram1_left.bind (run row10562Orientation.signs 28 0x8231213032102183213032102183324021304210403143803260425021306084804350825062603240314380326085b66084648381434031) = box10562_2_gram2_run0 :=
  box10562_2_gram2_run0_eq

def box10562_2_gram2 : Tree 12 := .close 28 0x8231213032102183213032102183324021304210403143803260425021306084804350825062603240314380326085b66084648381434031
private theorem box10562_2_gram2_checked : box10562_2_gram2.checkToFrom row10562Orientation.signs (fun _ => false) box10562_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box10562_2_gram2_run (by decide +kernel)

private def box10562_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_2_gram1_right.bind (run row10562Orientation.signs 21 0x408280424231403142502130431042103210218787438143804350825062403172304310608470434031))).map Grid.toRows)
private def box10562_2_gram3_run0 : Option (Grid 12) := box10562_2_gram3_run0Rows.map Grid.ofRows
private theorem box10562_2_gram3_run0_eq : (box10562_2_gram1_right.bind (run row10562Orientation.signs 21 0x408280424231403142502130431042103210218787438143804350825062403172304310608470434031)) = box10562_2_gram3_run0 := by decide +kernel

private theorem box10562_2_gram3_run : box10562_2_gram1_right.bind (run row10562Orientation.signs 21 0x408280424231403142502130431042103210218787438143804350825062403172304310608470434031) = box10562_2_gram3_run0 :=
  box10562_2_gram3_run0_eq

def box10562_2_gram3 : Tree 12 := .close 21 0x408280424231403142502130431042103210218787438143804350825062403172304310608470434031
private theorem box10562_2_gram3_checked : box10562_2_gram3.checkToFrom row10562Orientation.signs (fun _ => false) box10562_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box10562_2_gram3_run (by decide +kernel)

def box10562_2_gram1 : Tree 12 := .split 29 0x65b885b665b885b6431065b885b640314380431065b885b640314380431065b885b640314380431065b885b64031438065b885b665b8648785b6 3 4 (89281067433161) box10562_2_gram2 box10562_2_gram3
private theorem box10562_2_gram1_checked : box10562_2_gram1.checkToFrom row10562Orientation.signs (fun _ => false) box10562_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box10562_2_gram1_run box10562_2_gram1_left_eq box10562_2_gram1_right_eq box10562_2_gram2_checked box10562_2_gram3_checked

private def box10562_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_2_gram0_right.bind (run row10562Orientation.signs 29 0x65b885b665b885b6431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b6403142a8))).map Grid.toRows)
private def box10562_2_gram4_run0 : Option (Grid 12) := box10562_2_gram4_run0Rows.map Grid.ofRows
private theorem box10562_2_gram4_run0_eq : (box10562_2_gram0_right.bind (run row10562Orientation.signs 29 0x65b885b665b885b6431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b6403142a8)) = box10562_2_gram4_run0 := by decide +kernel

private theorem box10562_2_gram4_run : box10562_2_gram0_right.bind (run row10562Orientation.signs 29 0x65b885b665b885b6431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b6403142a8) = box10562_2_gram4_run0 :=
  box10562_2_gram4_run0_eq

private def box10562_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_2_gram4_run0 0 0 3 4 (89281067433161) false).map Grid.toRows)
private def box10562_2_gram4_left : Option (Grid 12) := box10562_2_gram4_leftRows.map Grid.ofRows
private theorem box10562_2_gram4_left_eq : splitChild? row10562Orientation.signs box10562_2_gram4_run0 0 0 3 4 (89281067433161) false = box10562_2_gram4_left := by decide +kernel

private def box10562_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_2_gram4_run0 0 0 3 4 (89281067433161) true).map Grid.toRows)
private def box10562_2_gram4_right : Option (Grid 12) := box10562_2_gram4_rightRows.map Grid.ofRows
private theorem box10562_2_gram4_right_eq : splitChild? row10562Orientation.signs box10562_2_gram4_run0 0 0 3 4 (89281067433161) true = box10562_2_gram4_right := by decide +kernel

private def box10562_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_2_gram4_left.bind (run row10562Orientation.signs 28 0x8231213032102183213032102183324021304210403143803260425021306084804350825062603240314380326085b66084648381434031))).map Grid.toRows)
private def box10562_2_gram5_run0 : Option (Grid 12) := box10562_2_gram5_run0Rows.map Grid.ofRows
private theorem box10562_2_gram5_run0_eq : (box10562_2_gram4_left.bind (run row10562Orientation.signs 28 0x8231213032102183213032102183324021304210403143803260425021306084804350825062603240314380326085b66084648381434031)) = box10562_2_gram5_run0 := by decide +kernel

private theorem box10562_2_gram5_run : box10562_2_gram4_left.bind (run row10562Orientation.signs 28 0x8231213032102183213032102183324021304210403143803260425021306084804350825062603240314380326085b66084648381434031) = box10562_2_gram5_run0 :=
  box10562_2_gram5_run0_eq

def box10562_2_gram5 : Tree 12 := .close 28 0x8231213032102183213032102183324021304210403143803260425021306084804350825062603240314380326085b66084648381434031
private theorem box10562_2_gram5_checked : box10562_2_gram5.checkToFrom row10562Orientation.signs (fun _ => false) box10562_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box10562_2_gram5_run (by decide +kernel)

private def box10562_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_2_gram4_right.bind (run row10562Orientation.signs 16 0x2180213082102183814380434031324021304310421040313260431060434031))).map Grid.toRows)
private def box10562_2_gram6_run0 : Option (Grid 12) := box10562_2_gram6_run0Rows.map Grid.ofRows
private theorem box10562_2_gram6_run0_eq : (box10562_2_gram4_right.bind (run row10562Orientation.signs 16 0x2180213082102183814380434031324021304310421040313260431060434031)) = box10562_2_gram6_run0 := by decide +kernel

private theorem box10562_2_gram6_run : box10562_2_gram4_right.bind (run row10562Orientation.signs 16 0x2180213082102183814380434031324021304310421040313260431060434031) = box10562_2_gram6_run0 :=
  box10562_2_gram6_run0_eq

def box10562_2_gram6 : Tree 12 := .close 16 0x2180213082102183814380434031324021304310421040313260431060434031
private theorem box10562_2_gram6_checked : box10562_2_gram6.checkToFrom row10562Orientation.signs (fun _ => false) box10562_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box10562_2_gram6_run (by decide +kernel)

def box10562_2_gram4 : Tree 12 := .split 29 0x65b885b665b885b6431065b885b640314380431065b885b640314380431065b885b640314380431065b885b640314380431065b885b6403142a8 3 4 (89281067433161) box10562_2_gram5 box10562_2_gram6
private theorem box10562_2_gram4_checked : box10562_2_gram4.checkToFrom row10562Orientation.signs (fun _ => false) box10562_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box10562_2_gram4_run box10562_2_gram4_left_eq box10562_2_gram4_right_eq box10562_2_gram5_checked box10562_2_gram6_checked

def box10562_2_gram0 : Tree 12 := .split 4 0x213072a865823260 4 7 (-110324860391599) box10562_2_gram1 box10562_2_gram4
private theorem box10562_2_gram0_checked : box10562_2_gram0.checkToFrom row10562Orientation.signs (fun _ => false) box10562_2_start = true :=
  Tree.checkToFrom_split_eq box10562_2_gram0_run box10562_2_gram0_left_eq box10562_2_gram0_right_eq box10562_2_gram1_checked box10562_2_gram4_checked

def box10562_2 : CoherenceTree 12 := .box box10562_2_gram0

theorem box10562_2_checked : box10562_2.withAngles row10562Pattern row10562Orientation.signs row10562Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10562Pattern) (s := row10562Orientation.signs) (cuts := row10562Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box10562_2_gram0)
    box10562_2_start_eq box10562_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
