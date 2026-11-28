module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18908 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18908_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18908Pattern row18908Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box18908_10_start : Option (Grid 12) := box18908_10_startRows.map Grid.ofRows
private theorem box18908_10_start_eq : (some (angleStart row18908Pattern row18908Cuts (207482242207841, 207851678114774))) = box18908_10_start := by decide +kernel

private def box18908_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_10_start.bind (run row18908Orientation.signs 24 0x75a15021823021303210b1a575a4a174215374a121303210a17421533210215374a121303210b1a72153325121303210))).map Grid.toRows)
private def box18908_10_gram0_run0 : Option (Grid 12) := box18908_10_gram0_run0Rows.map Grid.ofRows
private theorem box18908_10_gram0_run0_eq : (box18908_10_start.bind (run row18908Orientation.signs 24 0x75a15021823021303210b1a575a4a174215374a121303210a17421533210215374a121303210b1a72153325121303210)) = box18908_10_gram0_run0 := by decide +kernel

private theorem box18908_10_gram0_run : box18908_10_start.bind (run row18908Orientation.signs 24 0x75a15021823021303210b1a575a4a174215374a121303210a17421533210215374a121303210b1a72153325121303210) = box18908_10_gram0_run0 :=
  box18908_10_gram0_run0_eq

private def box18908_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_10_gram0_run0 0 0 2 8 (-23741270182241) false).map Grid.toRows)
private def box18908_10_gram0_left : Option (Grid 12) := box18908_10_gram0_leftRows.map Grid.ofRows
private theorem box18908_10_gram0_left_eq : splitChild? row18908Orientation.signs box18908_10_gram0_run0 0 0 2 8 (-23741270182241) false = box18908_10_gram0_left := by decide +kernel

private def box18908_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_10_gram0_run0 0 0 2 8 (-23741270182241) true).map Grid.toRows)
private def box18908_10_gram0_right : Option (Grid 12) := box18908_10_gram0_rightRows.map Grid.ofRows
private theorem box18908_10_gram0_right_eq : splitChild? row18908Orientation.signs box18908_10_gram0_run0 0 0 2 8 (-23741270182241) true = box18908_10_gram0_right := by decide +kernel

private def box18908_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_10_gram0_left.bind (run row18908Orientation.signs 12 0xa28582537253321072a5a285825321532130321021533210))).map Grid.toRows)
private def box18908_10_gram1_run0 : Option (Grid 12) := box18908_10_gram1_run0Rows.map Grid.ofRows
private theorem box18908_10_gram1_run0_eq : (box18908_10_gram0_left.bind (run row18908Orientation.signs 12 0xa28582537253321072a5a285825321532130321021533210)) = box18908_10_gram1_run0 := by decide +kernel

private theorem box18908_10_gram1_run : box18908_10_gram0_left.bind (run row18908Orientation.signs 12 0xa28582537253321072a5a285825321532130321021533210) = box18908_10_gram1_run0 :=
  box18908_10_gram1_run0_eq

private def box18908_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_10_gram1_run0 0 0 2 7 (26451664051211) false).map Grid.toRows)
private def box18908_10_gram1_left : Option (Grid 12) := box18908_10_gram1_leftRows.map Grid.ofRows
private theorem box18908_10_gram1_left_eq : splitChild? row18908Orientation.signs box18908_10_gram1_run0 0 0 2 7 (26451664051211) false = box18908_10_gram1_left := by decide +kernel

private def box18908_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_10_gram1_run0 0 0 2 7 (26451664051211) true).map Grid.toRows)
private def box18908_10_gram1_right : Option (Grid 12) := box18908_10_gram1_rightRows.map Grid.ofRows
private theorem box18908_10_gram1_right_eq : splitChild? row18908Orientation.signs box18908_10_gram1_run0 0 0 2 7 (26451664051211) true = box18908_10_gram1_right := by decide +kernel

private def box18908_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_10_gram1_left.bind (run row18908Orientation.signs 2 0xb27172b3))).map Grid.toRows)
private def box18908_10_gram2_run0 : Option (Grid 12) := box18908_10_gram2_run0Rows.map Grid.ofRows
private theorem box18908_10_gram2_run0_eq : (box18908_10_gram1_left.bind (run row18908Orientation.signs 2 0xb27172b3)) = box18908_10_gram2_run0 := by decide +kernel

private theorem box18908_10_gram2_run : box18908_10_gram1_left.bind (run row18908Orientation.signs 2 0xb27172b3) = box18908_10_gram2_run0 :=
  box18908_10_gram2_run0_eq

private def box18908_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_10_gram2_run0 0 0 5 11 (105873087399886) false).map Grid.toRows)
private def box18908_10_gram2_left : Option (Grid 12) := box18908_10_gram2_leftRows.map Grid.ofRows
private theorem box18908_10_gram2_left_eq : splitChild? row18908Orientation.signs box18908_10_gram2_run0 0 0 5 11 (105873087399886) false = box18908_10_gram2_left := by decide +kernel

private def box18908_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_10_gram2_run0 0 0 5 11 (105873087399886) true).map Grid.toRows)
private def box18908_10_gram2_right : Option (Grid 12) := box18908_10_gram2_rightRows.map Grid.ofRows
private theorem box18908_10_gram2_right_eq : splitChild? row18908Orientation.signs box18908_10_gram2_run0 0 0 5 11 (105873087399886) true = box18908_10_gram2_right := by decide +kernel

private def box18908_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_10_gram2_left.bind (run row18908Orientation.signs 10 0x312032b721b772a5b7a175baa2b5b1a5b253b532))).map Grid.toRows)
private def box18908_10_gram3_run0 : Option (Grid 12) := box18908_10_gram3_run0Rows.map Grid.ofRows
private theorem box18908_10_gram3_run0_eq : (box18908_10_gram2_left.bind (run row18908Orientation.signs 10 0x312032b721b772a5b7a175baa2b5b1a5b253b532)) = box18908_10_gram3_run0 := by decide +kernel

private theorem box18908_10_gram3_run : box18908_10_gram2_left.bind (run row18908Orientation.signs 10 0x312032b721b772a5b7a175baa2b5b1a5b253b532) = box18908_10_gram3_run0 :=
  box18908_10_gram3_run0_eq

def box18908_10_gram3 : Tree 12 := .close 10 0x312032b721b772a5b7a175baa2b5b1a5b253b532
private theorem box18908_10_gram3_checked : box18908_10_gram3.checkToFrom row18908Orientation.signs (fun _ => false) box18908_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box18908_10_gram3_run (by decide +kernel)

private def box18908_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_10_gram2_right.bind (run row18908Orientation.signs 8 0x82baa2b8a2b5b253b53282bab253b532))).map Grid.toRows)
private def box18908_10_gram4_run0 : Option (Grid 12) := box18908_10_gram4_run0Rows.map Grid.ofRows
private theorem box18908_10_gram4_run0_eq : (box18908_10_gram2_right.bind (run row18908Orientation.signs 8 0x82baa2b8a2b5b253b53282bab253b532)) = box18908_10_gram4_run0 := by decide +kernel

private theorem box18908_10_gram4_run : box18908_10_gram2_right.bind (run row18908Orientation.signs 8 0x82baa2b8a2b5b253b53282bab253b532) = box18908_10_gram4_run0 :=
  box18908_10_gram4_run0_eq

def box18908_10_gram4 : Tree 12 := .close 8 0x82baa2b8a2b5b253b53282bab253b532
private theorem box18908_10_gram4_checked : box18908_10_gram4.checkToFrom row18908Orientation.signs (fun _ => false) box18908_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box18908_10_gram4_run (by decide +kernel)

def box18908_10_gram2 : Tree 12 := .split 2 0xb27172b3 5 11 (105873087399886) box18908_10_gram3 box18908_10_gram4
private theorem box18908_10_gram2_checked : box18908_10_gram2.checkToFrom row18908Orientation.signs (fun _ => false) box18908_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box18908_10_gram2_run box18908_10_gram2_left_eq box18908_10_gram2_right_eq box18908_10_gram3_checked box18908_10_gram4_checked

private def box18908_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_10_gram1_right.bind (run row18908Orientation.signs 9 0x852082baa2b882bab2a882baa27372b3b273))).map Grid.toRows)
private def box18908_10_gram5_run0 : Option (Grid 12) := box18908_10_gram5_run0Rows.map Grid.ofRows
private theorem box18908_10_gram5_run0_eq : (box18908_10_gram1_right.bind (run row18908Orientation.signs 9 0x852082baa2b882bab2a882baa27372b3b273)) = box18908_10_gram5_run0 := by decide +kernel

private theorem box18908_10_gram5_run : box18908_10_gram1_right.bind (run row18908Orientation.signs 9 0x852082baa2b882bab2a882baa27372b3b273) = box18908_10_gram5_run0 :=
  box18908_10_gram5_run0_eq

def box18908_10_gram5 : Tree 12 := .close 9 0x852082baa2b882bab2a882baa27372b3b273
private theorem box18908_10_gram5_checked : box18908_10_gram5.checkToFrom row18908Orientation.signs (fun _ => false) box18908_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box18908_10_gram5_run (by decide +kernel)

def box18908_10_gram1 : Tree 12 := .split 12 0xa28582537253321072a5a285825321532130321021533210 2 7 (26451664051211) box18908_10_gram2 box18908_10_gram5
private theorem box18908_10_gram1_checked : box18908_10_gram1.checkToFrom row18908Orientation.signs (fun _ => false) box18908_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box18908_10_gram1_run box18908_10_gram1_left_eq box18908_10_gram1_right_eq box18908_10_gram2_checked box18908_10_gram5_checked

private def box18908_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_10_gram0_right.bind (run row18908Orientation.signs 1 0x8520))).map Grid.toRows)
private def box18908_10_gram6_run0 : Option (Grid 12) := box18908_10_gram6_run0Rows.map Grid.ofRows
private theorem box18908_10_gram6_run0_eq : (box18908_10_gram0_right.bind (run row18908Orientation.signs 1 0x8520)) = box18908_10_gram6_run0 := by decide +kernel

private theorem box18908_10_gram6_run : box18908_10_gram0_right.bind (run row18908Orientation.signs 1 0x8520) = box18908_10_gram6_run0 :=
  box18908_10_gram6_run0_eq

def box18908_10_gram6 : Tree 12 := .close 1 0x8520
private theorem box18908_10_gram6_checked : box18908_10_gram6.checkToFrom row18908Orientation.signs (fun _ => false) box18908_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box18908_10_gram6_run (by decide +kernel)

def box18908_10_gram0 : Tree 12 := .split 24 0x75a15021823021303210b1a575a4a174215374a121303210a17421533210215374a121303210b1a72153325121303210 2 8 (-23741270182241) box18908_10_gram1 box18908_10_gram6
private theorem box18908_10_gram0_checked : box18908_10_gram0.checkToFrom row18908Orientation.signs (fun _ => false) box18908_10_start = true :=
  Tree.checkToFrom_split_eq box18908_10_gram0_run box18908_10_gram0_left_eq box18908_10_gram0_right_eq box18908_10_gram1_checked box18908_10_gram6_checked

def box18908_10 : CoherenceTree 12 := .box box18908_10_gram0

theorem box18908_10_checked : box18908_10.withAngles row18908Pattern row18908Orientation.signs row18908Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18908Pattern) (s := row18908Orientation.signs) (cuts := row18908Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box18908_10_gram0)
    box18908_10_start_eq box18908_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
