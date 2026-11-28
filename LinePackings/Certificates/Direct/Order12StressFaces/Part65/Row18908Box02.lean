module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18908 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18908_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18908Pattern row18908Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box18908_2_start : Option (Grid 12) := box18908_2_startRows.map Grid.ofRows
private theorem box18908_2_start_eq : (some (angleStart row18908Pattern row18908Cuts (204526754952379, 204896190859312))) = box18908_2_start := by decide +kernel

private def box18908_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_2_start.bind (run row18908Orientation.signs 31 0x2130321072a5b1a5a285a1748253823021303210215374a121303210a174215374a1754121303210a17421532130321074a9b1a775b3215354a121303210))).map Grid.toRows)
private def box18908_2_gram0_run0 : Option (Grid 12) := box18908_2_gram0_run0Rows.map Grid.ofRows
private theorem box18908_2_gram0_run0_eq : (box18908_2_start.bind (run row18908Orientation.signs 31 0x2130321072a5b1a5a285a1748253823021303210215374a121303210a174215374a1754121303210a17421532130321074a9b1a775b3215354a121303210)) = box18908_2_gram0_run0 := by decide +kernel

private theorem box18908_2_gram0_run : box18908_2_start.bind (run row18908Orientation.signs 31 0x2130321072a5b1a5a285a1748253823021303210215374a121303210a174215374a1754121303210a17421532130321074a9b1a775b3215354a121303210) = box18908_2_gram0_run0 :=
  box18908_2_gram0_run0_eq

private def box18908_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_2_gram0_run0 0 0 2 7 (20767671799034) false).map Grid.toRows)
private def box18908_2_gram0_left : Option (Grid 12) := box18908_2_gram0_leftRows.map Grid.ofRows
private theorem box18908_2_gram0_left_eq : splitChild? row18908Orientation.signs box18908_2_gram0_run0 0 0 2 7 (20767671799034) false = box18908_2_gram0_left := by decide +kernel

private def box18908_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_2_gram0_run0 0 0 2 7 (20767671799034) true).map Grid.toRows)
private def box18908_2_gram0_right : Option (Grid 12) := box18908_2_gram0_rightRows.map Grid.ofRows
private theorem box18908_2_gram0_right_eq : splitChild? row18908Orientation.signs box18908_2_gram0_run0 0 0 2 7 (20767671799034) true = box18908_2_gram0_right := by decide +kernel

private def box18908_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_2_gram0_left.bind (run row18908Orientation.signs 5 0x3210b25321535021b271))).map Grid.toRows)
private def box18908_2_gram1_run0 : Option (Grid 12) := box18908_2_gram1_run0Rows.map Grid.ofRows
private theorem box18908_2_gram1_run0_eq : (box18908_2_gram0_left.bind (run row18908Orientation.signs 5 0x3210b25321535021b271)) = box18908_2_gram1_run0 := by decide +kernel

private theorem box18908_2_gram1_run : box18908_2_gram0_left.bind (run row18908Orientation.signs 5 0x3210b25321535021b271) = box18908_2_gram1_run0 :=
  box18908_2_gram1_run0_eq

private def box18908_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_2_gram1_run0 0 0 5 11 (105890030160083) false).map Grid.toRows)
private def box18908_2_gram1_left : Option (Grid 12) := box18908_2_gram1_leftRows.map Grid.ofRows
private theorem box18908_2_gram1_left_eq : splitChild? row18908Orientation.signs box18908_2_gram1_run0 0 0 5 11 (105890030160083) false = box18908_2_gram1_left := by decide +kernel

private def box18908_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_2_gram1_run0 0 0 5 11 (105890030160083) true).map Grid.toRows)
private def box18908_2_gram1_right : Option (Grid 12) := box18908_2_gram1_rightRows.map Grid.ofRows
private theorem box18908_2_gram1_right_eq : splitChild? row18908Orientation.signs box18908_2_gram1_run0 0 0 5 11 (105890030160083) true = box18908_2_gram1_right := by decide +kernel

private def box18908_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_2_gram1_left.bind (run row18908Orientation.signs 5 0x852082baa2b5b253b532))).map Grid.toRows)
private def box18908_2_gram2_run0 : Option (Grid 12) := box18908_2_gram2_run0Rows.map Grid.ofRows
private theorem box18908_2_gram2_run0_eq : (box18908_2_gram1_left.bind (run row18908Orientation.signs 5 0x852082baa2b5b253b532)) = box18908_2_gram2_run0 := by decide +kernel

private theorem box18908_2_gram2_run : box18908_2_gram1_left.bind (run row18908Orientation.signs 5 0x852082baa2b5b253b532) = box18908_2_gram2_run0 :=
  box18908_2_gram2_run0_eq

def box18908_2_gram2 : Tree 12 := .close 5 0x852082baa2b5b253b532
private theorem box18908_2_gram2_checked : box18908_2_gram2.checkToFrom row18908Orientation.signs (fun _ => false) box18908_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box18908_2_gram2_run (by decide +kernel)

private def box18908_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_2_gram1_right.bind (run row18908Orientation.signs 4 0x852082baa2b5b532))).map Grid.toRows)
private def box18908_2_gram3_run0 : Option (Grid 12) := box18908_2_gram3_run0Rows.map Grid.ofRows
private theorem box18908_2_gram3_run0_eq : (box18908_2_gram1_right.bind (run row18908Orientation.signs 4 0x852082baa2b5b532)) = box18908_2_gram3_run0 := by decide +kernel

private theorem box18908_2_gram3_run : box18908_2_gram1_right.bind (run row18908Orientation.signs 4 0x852082baa2b5b532) = box18908_2_gram3_run0 :=
  box18908_2_gram3_run0_eq

def box18908_2_gram3 : Tree 12 := .close 4 0x852082baa2b5b532
private theorem box18908_2_gram3_checked : box18908_2_gram3.checkToFrom row18908Orientation.signs (fun _ => false) box18908_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box18908_2_gram3_run (by decide +kernel)

def box18908_2_gram1 : Tree 12 := .split 5 0x3210b25321535021b271 5 11 (105890030160083) box18908_2_gram2 box18908_2_gram3
private theorem box18908_2_gram1_checked : box18908_2_gram1.checkToFrom row18908Orientation.signs (fun _ => false) box18908_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box18908_2_gram1_run box18908_2_gram1_left_eq box18908_2_gram1_right_eq box18908_2_gram2_checked box18908_2_gram3_checked

private def box18908_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_2_gram0_right.bind (run row18908Orientation.signs 21 0x508353825082805285325021321082baa285b273a273825372532153a3522130321072b3215321303210))).map Grid.toRows)
private def box18908_2_gram4_run0 : Option (Grid 12) := box18908_2_gram4_run0Rows.map Grid.ofRows
private theorem box18908_2_gram4_run0_eq : (box18908_2_gram0_right.bind (run row18908Orientation.signs 21 0x508353825082805285325021321082baa285b273a273825372532153a3522130321072b3215321303210)) = box18908_2_gram4_run0 := by decide +kernel

private theorem box18908_2_gram4_run : box18908_2_gram0_right.bind (run row18908Orientation.signs 21 0x508353825082805285325021321082baa285b273a273825372532153a3522130321072b3215321303210) = box18908_2_gram4_run0 :=
  box18908_2_gram4_run0_eq

def box18908_2_gram4 : Tree 12 := .close 21 0x508353825082805285325021321082baa285b273a273825372532153a3522130321072b3215321303210
private theorem box18908_2_gram4_checked : box18908_2_gram4.checkToFrom row18908Orientation.signs (fun _ => false) box18908_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box18908_2_gram4_run (by decide +kernel)

def box18908_2_gram0 : Tree 12 := .split 31 0x2130321072a5b1a5a285a1748253823021303210215374a121303210a174215374a1754121303210a17421532130321074a9b1a775b3215354a121303210 2 7 (20767671799034) box18908_2_gram1 box18908_2_gram4
private theorem box18908_2_gram0_checked : box18908_2_gram0.checkToFrom row18908Orientation.signs (fun _ => false) box18908_2_start = true :=
  Tree.checkToFrom_split_eq box18908_2_gram0_run box18908_2_gram0_left_eq box18908_2_gram0_right_eq box18908_2_gram1_checked box18908_2_gram4_checked

def box18908_2 : CoherenceTree 12 := .box box18908_2_gram0

theorem box18908_2_checked : box18908_2.withAngles row18908Pattern row18908Orientation.signs row18908Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18908Pattern) (s := row18908Orientation.signs) (cuts := row18908Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box18908_2_gram0)
    box18908_2_start_eq box18908_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
