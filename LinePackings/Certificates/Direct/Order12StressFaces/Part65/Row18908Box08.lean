module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18908 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18908_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18908Pattern row18908Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box18908_8_start : Option (Grid 12) := box18908_8_startRows.map Grid.ofRows
private theorem box18908_8_start_eq : (some (angleStart row18908Pattern row18908Cuts (206743370393976, 207112806300908))) = box18908_8_start := by decide +kernel

private def box18908_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_8_start.bind (run row18908Orientation.signs 32 0x21532130321021535021823021303210215374a121303210b1a5a174215375a174a12130321075a4a174215374a121303210a174215374a121303210a3b7b1a7a175))).map Grid.toRows)
private def box18908_8_gram0_run0 : Option (Grid 12) := box18908_8_gram0_run0Rows.map Grid.ofRows
private theorem box18908_8_gram0_run0_eq : (box18908_8_start.bind (run row18908Orientation.signs 32 0x21532130321021535021823021303210215374a121303210b1a5a174215375a174a12130321075a4a174215374a121303210a174215374a121303210a3b7b1a7a175)) = box18908_8_gram0_run0 := by decide +kernel

private def box18908_8_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_8_gram0_run0.bind (run row18908Orientation.signs 1 0x2153))).map Grid.toRows)
private def box18908_8_gram0_run32 : Option (Grid 12) := box18908_8_gram0_run32Rows.map Grid.ofRows
private theorem box18908_8_gram0_run32_eq : (box18908_8_gram0_run0.bind (run row18908Orientation.signs 1 0x2153)) = box18908_8_gram0_run32 := by decide +kernel

private theorem box18908_8_gram0_run : box18908_8_start.bind (run row18908Orientation.signs 33 0x21532130321021535021823021303210215374a121303210b1a5a174215375a174a12130321075a4a174215374a121303210a174215374a121303210a3b7b1a7a175) = box18908_8_gram0_run32 :=
  run_from_eq row18908Orientation.signs 32 1 0x21532130321021535021823021303210215374a121303210b1a5a174215375a174a12130321075a4a174215374a121303210a174215374a121303210a3b7b1a7a175 box18908_8_gram0_run0_eq (box18908_8_gram0_run32_eq)

private def box18908_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_8_gram0_run32 0 0 2 8 (-22683312675631) false).map Grid.toRows)
private def box18908_8_gram0_left : Option (Grid 12) := box18908_8_gram0_leftRows.map Grid.ofRows
private theorem box18908_8_gram0_left_eq : splitChild? row18908Orientation.signs box18908_8_gram0_run32 0 0 2 8 (-22683312675631) false = box18908_8_gram0_left := by decide +kernel

private def box18908_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_8_gram0_run32 0 0 2 8 (-22683312675631) true).map Grid.toRows)
private def box18908_8_gram0_right : Option (Grid 12) := box18908_8_gram0_rightRows.map Grid.ofRows
private theorem box18908_8_gram0_right_eq : splitChild? row18908Orientation.signs box18908_8_gram0_run32 0 0 2 8 (-22683312675631) true = box18908_8_gram0_right := by decide +kernel

private def box18908_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_8_gram0_left.bind (run row18908Orientation.signs 21 0x32102153a0522130321072a5a28582537253215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box18908_8_gram1_run0 : Option (Grid 12) := box18908_8_gram1_run0Rows.map Grid.ofRows
private theorem box18908_8_gram1_run0_eq : (box18908_8_gram0_left.bind (run row18908Orientation.signs 21 0x32102153a0522130321072a5a28582537253215321303210215321303210215321303210215321303210)) = box18908_8_gram1_run0 := by decide +kernel

private theorem box18908_8_gram1_run : box18908_8_gram0_left.bind (run row18908Orientation.signs 21 0x32102153a0522130321072a5a28582537253215321303210215321303210215321303210215321303210) = box18908_8_gram1_run0 :=
  box18908_8_gram1_run0_eq

private def box18908_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_8_gram1_run0 0 0 2 7 (24996202841737) false).map Grid.toRows)
private def box18908_8_gram1_left : Option (Grid 12) := box18908_8_gram1_leftRows.map Grid.ofRows
private theorem box18908_8_gram1_left_eq : splitChild? row18908Orientation.signs box18908_8_gram1_run0 0 0 2 7 (24996202841737) false = box18908_8_gram1_left := by decide +kernel

private def box18908_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_8_gram1_run0 0 0 2 7 (24996202841737) true).map Grid.toRows)
private def box18908_8_gram1_right : Option (Grid 12) := box18908_8_gram1_rightRows.map Grid.ofRows
private theorem box18908_8_gram1_right_eq : splitChild? row18908Orientation.signs box18908_8_gram1_run0 0 0 2 7 (24996202841737) true = box18908_8_gram1_right := by decide +kernel

private def box18908_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_8_gram1_left.bind (run row18908Orientation.signs 3 0xb253b27172b3))).map Grid.toRows)
private def box18908_8_gram2_run0 : Option (Grid 12) := box18908_8_gram2_run0Rows.map Grid.ofRows
private theorem box18908_8_gram2_run0_eq : (box18908_8_gram1_left.bind (run row18908Orientation.signs 3 0xb253b27172b3)) = box18908_8_gram2_run0 := by decide +kernel

private theorem box18908_8_gram2_run : box18908_8_gram1_left.bind (run row18908Orientation.signs 3 0xb253b27172b3) = box18908_8_gram2_run0 :=
  box18908_8_gram2_run0_eq

private def box18908_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_8_gram2_run0 0 0 5 11 (103952891386737) false).map Grid.toRows)
private def box18908_8_gram2_left : Option (Grid 12) := box18908_8_gram2_leftRows.map Grid.ofRows
private theorem box18908_8_gram2_left_eq : splitChild? row18908Orientation.signs box18908_8_gram2_run0 0 0 5 11 (103952891386737) false = box18908_8_gram2_left := by decide +kernel

private def box18908_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_8_gram2_run0 0 0 5 11 (103952891386737) true).map Grid.toRows)
private def box18908_8_gram2_right : Option (Grid 12) := box18908_8_gram2_rightRows.map Grid.ofRows
private theorem box18908_8_gram2_right_eq : splitChild? row18908Orientation.signs box18908_8_gram2_run0 0 0 5 11 (103952891386737) true = box18908_8_gram2_right := by decide +kernel

private def box18908_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_8_gram2_left.bind (run row18908Orientation.signs 10 0x312032b721b7b1a772a571a575baa2b5b253b532))).map Grid.toRows)
private def box18908_8_gram3_run0 : Option (Grid 12) := box18908_8_gram3_run0Rows.map Grid.ofRows
private theorem box18908_8_gram3_run0_eq : (box18908_8_gram2_left.bind (run row18908Orientation.signs 10 0x312032b721b7b1a772a571a575baa2b5b253b532)) = box18908_8_gram3_run0 := by decide +kernel

private theorem box18908_8_gram3_run : box18908_8_gram2_left.bind (run row18908Orientation.signs 10 0x312032b721b7b1a772a571a575baa2b5b253b532) = box18908_8_gram3_run0 :=
  box18908_8_gram3_run0_eq

def box18908_8_gram3 : Tree 12 := .close 10 0x312032b721b7b1a772a571a575baa2b5b253b532
private theorem box18908_8_gram3_checked : box18908_8_gram3.checkToFrom row18908Orientation.signs (fun _ => false) box18908_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box18908_8_gram3_run (by decide +kernel)

private def box18908_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_8_gram2_right.bind (run row18908Orientation.signs 11 0x30baa3b8a0b8b074a07470b3b352b052b532b253b532))).map Grid.toRows)
private def box18908_8_gram4_run0 : Option (Grid 12) := box18908_8_gram4_run0Rows.map Grid.ofRows
private theorem box18908_8_gram4_run0_eq : (box18908_8_gram2_right.bind (run row18908Orientation.signs 11 0x30baa3b8a0b8b074a07470b3b352b052b532b253b532)) = box18908_8_gram4_run0 := by decide +kernel

private theorem box18908_8_gram4_run : box18908_8_gram2_right.bind (run row18908Orientation.signs 11 0x30baa3b8a0b8b074a07470b3b352b052b532b253b532) = box18908_8_gram4_run0 :=
  box18908_8_gram4_run0_eq

def box18908_8_gram4 : Tree 12 := .close 11 0x30baa3b8a0b8b074a07470b3b352b052b532b253b532
private theorem box18908_8_gram4_checked : box18908_8_gram4.checkToFrom row18908Orientation.signs (fun _ => false) box18908_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box18908_8_gram4_run (by decide +kernel)

def box18908_8_gram2 : Tree 12 := .split 3 0xb253b27172b3 5 11 (103952891386737) box18908_8_gram3 box18908_8_gram4
private theorem box18908_8_gram2_checked : box18908_8_gram2.checkToFrom row18908Orientation.signs (fun _ => false) box18908_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box18908_8_gram2_run box18908_8_gram2_left_eq box18908_8_gram2_right_eq box18908_8_gram3_checked box18908_8_gram4_checked

private def box18908_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_8_gram1_right.bind (run row18908Orientation.signs 7 0x852082baa2b882baa27372b3b273))).map Grid.toRows)
private def box18908_8_gram5_run0 : Option (Grid 12) := box18908_8_gram5_run0Rows.map Grid.ofRows
private theorem box18908_8_gram5_run0_eq : (box18908_8_gram1_right.bind (run row18908Orientation.signs 7 0x852082baa2b882baa27372b3b273)) = box18908_8_gram5_run0 := by decide +kernel

private theorem box18908_8_gram5_run : box18908_8_gram1_right.bind (run row18908Orientation.signs 7 0x852082baa2b882baa27372b3b273) = box18908_8_gram5_run0 :=
  box18908_8_gram5_run0_eq

def box18908_8_gram5 : Tree 12 := .close 7 0x852082baa2b882baa27372b3b273
private theorem box18908_8_gram5_checked : box18908_8_gram5.checkToFrom row18908Orientation.signs (fun _ => false) box18908_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box18908_8_gram5_run (by decide +kernel)

def box18908_8_gram1 : Tree 12 := .split 21 0x32102153a0522130321072a5a28582537253215321303210215321303210215321303210215321303210 2 7 (24996202841737) box18908_8_gram2 box18908_8_gram5
private theorem box18908_8_gram1_checked : box18908_8_gram1.checkToFrom row18908Orientation.signs (fun _ => false) box18908_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box18908_8_gram1_run box18908_8_gram1_left_eq box18908_8_gram1_right_eq box18908_8_gram2_checked box18908_8_gram5_checked

private def box18908_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_8_gram0_right.bind (run row18908Orientation.signs 1 0x8520))).map Grid.toRows)
private def box18908_8_gram6_run0 : Option (Grid 12) := box18908_8_gram6_run0Rows.map Grid.ofRows
private theorem box18908_8_gram6_run0_eq : (box18908_8_gram0_right.bind (run row18908Orientation.signs 1 0x8520)) = box18908_8_gram6_run0 := by decide +kernel

private theorem box18908_8_gram6_run : box18908_8_gram0_right.bind (run row18908Orientation.signs 1 0x8520) = box18908_8_gram6_run0 :=
  box18908_8_gram6_run0_eq

def box18908_8_gram6 : Tree 12 := .close 1 0x8520
private theorem box18908_8_gram6_checked : box18908_8_gram6.checkToFrom row18908Orientation.signs (fun _ => false) box18908_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box18908_8_gram6_run (by decide +kernel)

def box18908_8_gram0 : Tree 12 := .split 33 0x21532130321021535021823021303210215374a121303210b1a5a174215375a174a12130321075a4a174215374a121303210a174215374a121303210a3b7b1a7a175 2 8 (-22683312675631) box18908_8_gram1 box18908_8_gram6
private theorem box18908_8_gram0_checked : box18908_8_gram0.checkToFrom row18908Orientation.signs (fun _ => false) box18908_8_start = true :=
  Tree.checkToFrom_split_eq box18908_8_gram0_run box18908_8_gram0_left_eq box18908_8_gram0_right_eq box18908_8_gram1_checked box18908_8_gram6_checked

def box18908_8 : CoherenceTree 12 := .box box18908_8_gram0

theorem box18908_8_checked : box18908_8.withAngles row18908Pattern row18908Orientation.signs row18908Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18908Pattern) (s := row18908Orientation.signs) (cuts := row18908Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box18908_8_gram0)
    box18908_8_start_eq box18908_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
