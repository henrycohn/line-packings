module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18908 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18908_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18908Pattern row18908Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box18908_7_start : Option (Grid 12) := box18908_7_startRows.map Grid.ofRows
private theorem box18908_7_start_eq : (some (angleStart row18908Pattern row18908Cuts (206373934487043, 206743370393976))) = box18908_7_start := by decide +kernel

private def box18908_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_7_start.bind (run row18908Orientation.signs 28 0x5021823021303210b1a575a4a174215375a174a154712130321075a4a174215374a154712130321075a4a17474a1a1742153321074a9b1a7))).map Grid.toRows)
private def box18908_7_gram0_run0 : Option (Grid 12) := box18908_7_gram0_run0Rows.map Grid.ofRows
private theorem box18908_7_gram0_run0_eq : (box18908_7_start.bind (run row18908Orientation.signs 28 0x5021823021303210b1a575a4a174215375a174a154712130321075a4a174215374a154712130321075a4a17474a1a1742153321074a9b1a7)) = box18908_7_gram0_run0 := by decide +kernel

private theorem box18908_7_gram0_run : box18908_7_start.bind (run row18908Orientation.signs 28 0x5021823021303210b1a575a4a174215375a174a154712130321075a4a174215374a154712130321075a4a17474a1a1742153321074a9b1a7) = box18908_7_gram0_run0 :=
  box18908_7_gram0_run0_eq

private def box18908_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_7_gram0_run0 0 0 2 8 (-22220819433769) false).map Grid.toRows)
private def box18908_7_gram0_left : Option (Grid 12) := box18908_7_gram0_leftRows.map Grid.ofRows
private theorem box18908_7_gram0_left_eq : splitChild? row18908Orientation.signs box18908_7_gram0_run0 0 0 2 8 (-22220819433769) false = box18908_7_gram0_left := by decide +kernel

private def box18908_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_7_gram0_run0 0 0 2 8 (-22220819433769) true).map Grid.toRows)
private def box18908_7_gram0_right : Option (Grid 12) := box18908_7_gram0_rightRows.map Grid.ofRows
private theorem box18908_7_gram0_right_eq : splitChild? row18908Orientation.signs box18908_7_gram0_run0 0 0 2 8 (-22220819433769) true = box18908_7_gram0_right := by decide +kernel

private def box18908_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_7_gram0_left.bind (run row18908Orientation.signs 18 0x2130321072a5a28582537253215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box18908_7_gram1_run0 : Option (Grid 12) := box18908_7_gram1_run0Rows.map Grid.ofRows
private theorem box18908_7_gram1_run0_eq : (box18908_7_gram0_left.bind (run row18908Orientation.signs 18 0x2130321072a5a28582537253215321303210215321303210215321303210215321303210)) = box18908_7_gram1_run0 := by decide +kernel

private theorem box18908_7_gram1_run : box18908_7_gram0_left.bind (run row18908Orientation.signs 18 0x2130321072a5a28582537253215321303210215321303210215321303210215321303210) = box18908_7_gram1_run0 :=
  box18908_7_gram1_run0_eq

private def box18908_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_7_gram1_run0 0 0 2 7 (24277214851939) false).map Grid.toRows)
private def box18908_7_gram1_left : Option (Grid 12) := box18908_7_gram1_leftRows.map Grid.ofRows
private theorem box18908_7_gram1_left_eq : splitChild? row18908Orientation.signs box18908_7_gram1_run0 0 0 2 7 (24277214851939) false = box18908_7_gram1_left := by decide +kernel

private def box18908_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_7_gram1_run0 0 0 2 7 (24277214851939) true).map Grid.toRows)
private def box18908_7_gram1_right : Option (Grid 12) := box18908_7_gram1_rightRows.map Grid.ofRows
private theorem box18908_7_gram1_right_eq : splitChild? row18908Orientation.signs box18908_7_gram1_run0 0 0 2 7 (24277214851939) true = box18908_7_gram1_right := by decide +kernel

private def box18908_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_7_gram1_left.bind (run row18908Orientation.signs 2 0xb27172b3))).map Grid.toRows)
private def box18908_7_gram2_run0 : Option (Grid 12) := box18908_7_gram2_run0Rows.map Grid.ofRows
private theorem box18908_7_gram2_run0_eq : (box18908_7_gram1_left.bind (run row18908Orientation.signs 2 0xb27172b3)) = box18908_7_gram2_run0 := by decide +kernel

private theorem box18908_7_gram2_run : box18908_7_gram1_left.bind (run row18908Orientation.signs 2 0xb27172b3) = box18908_7_gram2_run0 :=
  box18908_7_gram2_run0_eq

private def box18908_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_7_gram2_run0 0 0 5 11 (104310642878113) false).map Grid.toRows)
private def box18908_7_gram2_left : Option (Grid 12) := box18908_7_gram2_leftRows.map Grid.ofRows
private theorem box18908_7_gram2_left_eq : splitChild? row18908Orientation.signs box18908_7_gram2_run0 0 0 5 11 (104310642878113) false = box18908_7_gram2_left := by decide +kernel

private def box18908_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_7_gram2_run0 0 0 5 11 (104310642878113) true).map Grid.toRows)
private def box18908_7_gram2_right : Option (Grid 12) := box18908_7_gram2_rightRows.map Grid.ofRows
private theorem box18908_7_gram2_right_eq : splitChild? row18908Orientation.signs box18908_7_gram2_run0 0 0 5 11 (104310642878113) true = box18908_7_gram2_right := by decide +kernel

private def box18908_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_7_gram2_left.bind (run row18908Orientation.signs 10 0x312032b721b7b1a772a571a575baa2b5b253b532))).map Grid.toRows)
private def box18908_7_gram3_run0 : Option (Grid 12) := box18908_7_gram3_run0Rows.map Grid.ofRows
private theorem box18908_7_gram3_run0_eq : (box18908_7_gram2_left.bind (run row18908Orientation.signs 10 0x312032b721b7b1a772a571a575baa2b5b253b532)) = box18908_7_gram3_run0 := by decide +kernel

private theorem box18908_7_gram3_run : box18908_7_gram2_left.bind (run row18908Orientation.signs 10 0x312032b721b7b1a772a571a575baa2b5b253b532) = box18908_7_gram3_run0 :=
  box18908_7_gram3_run0_eq

def box18908_7_gram3 : Tree 12 := .close 10 0x312032b721b7b1a772a571a575baa2b5b253b532
private theorem box18908_7_gram3_checked : box18908_7_gram3.checkToFrom row18908Orientation.signs (fun _ => false) box18908_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box18908_7_gram3_run (by decide +kernel)

private def box18908_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_7_gram2_right.bind (run row18908Orientation.signs 6 0x52b3b253b352b532b253b532))).map Grid.toRows)
private def box18908_7_gram4_run0 : Option (Grid 12) := box18908_7_gram4_run0Rows.map Grid.ofRows
private theorem box18908_7_gram4_run0_eq : (box18908_7_gram2_right.bind (run row18908Orientation.signs 6 0x52b3b253b352b532b253b532)) = box18908_7_gram4_run0 := by decide +kernel

private theorem box18908_7_gram4_run : box18908_7_gram2_right.bind (run row18908Orientation.signs 6 0x52b3b253b352b532b253b532) = box18908_7_gram4_run0 :=
  box18908_7_gram4_run0_eq

def box18908_7_gram4 : Tree 12 := .close 6 0x52b3b253b352b532b253b532
private theorem box18908_7_gram4_checked : box18908_7_gram4.checkToFrom row18908Orientation.signs (fun _ => false) box18908_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box18908_7_gram4_run (by decide +kernel)

def box18908_7_gram2 : Tree 12 := .split 2 0xb27172b3 5 11 (104310642878113) box18908_7_gram3 box18908_7_gram4
private theorem box18908_7_gram2_checked : box18908_7_gram2.checkToFrom row18908Orientation.signs (fun _ => false) box18908_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box18908_7_gram2_run box18908_7_gram2_left_eq box18908_7_gram2_right_eq box18908_7_gram3_checked box18908_7_gram4_checked

private def box18908_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_7_gram1_right.bind (run row18908Orientation.signs 7 0x852082baa2b882baa27372b3b273))).map Grid.toRows)
private def box18908_7_gram5_run0 : Option (Grid 12) := box18908_7_gram5_run0Rows.map Grid.ofRows
private theorem box18908_7_gram5_run0_eq : (box18908_7_gram1_right.bind (run row18908Orientation.signs 7 0x852082baa2b882baa27372b3b273)) = box18908_7_gram5_run0 := by decide +kernel

private theorem box18908_7_gram5_run : box18908_7_gram1_right.bind (run row18908Orientation.signs 7 0x852082baa2b882baa27372b3b273) = box18908_7_gram5_run0 :=
  box18908_7_gram5_run0_eq

def box18908_7_gram5 : Tree 12 := .close 7 0x852082baa2b882baa27372b3b273
private theorem box18908_7_gram5_checked : box18908_7_gram5.checkToFrom row18908Orientation.signs (fun _ => false) box18908_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box18908_7_gram5_run (by decide +kernel)

def box18908_7_gram1 : Tree 12 := .split 18 0x2130321072a5a28582537253215321303210215321303210215321303210215321303210 2 7 (24277214851939) box18908_7_gram2 box18908_7_gram5
private theorem box18908_7_gram1_checked : box18908_7_gram1.checkToFrom row18908Orientation.signs (fun _ => false) box18908_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box18908_7_gram1_run box18908_7_gram1_left_eq box18908_7_gram1_right_eq box18908_7_gram2_checked box18908_7_gram5_checked

private def box18908_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_7_gram0_right.bind (run row18908Orientation.signs 1 0x8520))).map Grid.toRows)
private def box18908_7_gram6_run0 : Option (Grid 12) := box18908_7_gram6_run0Rows.map Grid.ofRows
private theorem box18908_7_gram6_run0_eq : (box18908_7_gram0_right.bind (run row18908Orientation.signs 1 0x8520)) = box18908_7_gram6_run0 := by decide +kernel

private theorem box18908_7_gram6_run : box18908_7_gram0_right.bind (run row18908Orientation.signs 1 0x8520) = box18908_7_gram6_run0 :=
  box18908_7_gram6_run0_eq

def box18908_7_gram6 : Tree 12 := .close 1 0x8520
private theorem box18908_7_gram6_checked : box18908_7_gram6.checkToFrom row18908Orientation.signs (fun _ => false) box18908_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box18908_7_gram6_run (by decide +kernel)

def box18908_7_gram0 : Tree 12 := .split 28 0x5021823021303210b1a575a4a174215375a174a154712130321075a4a174215374a154712130321075a4a17474a1a1742153321074a9b1a7 2 8 (-22220819433769) box18908_7_gram1 box18908_7_gram6
private theorem box18908_7_gram0_checked : box18908_7_gram0.checkToFrom row18908Orientation.signs (fun _ => false) box18908_7_start = true :=
  Tree.checkToFrom_split_eq box18908_7_gram0_run box18908_7_gram0_left_eq box18908_7_gram0_right_eq box18908_7_gram1_checked box18908_7_gram6_checked

def box18908_7 : CoherenceTree 12 := .box box18908_7_gram0

theorem box18908_7_checked : box18908_7.withAngles row18908Pattern row18908Orientation.signs row18908Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18908Pattern) (s := row18908Orientation.signs) (cuts := row18908Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box18908_7_gram0)
    box18908_7_start_eq box18908_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
