module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27971 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27971_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27971Pattern row27971Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box27971_1_start : Option (Grid 12) := box27971_1_startRows.map Grid.ofRows
private theorem box27971_1_start_eq : (some (angleStart row27971Pattern row27971Cuts (204526754952379, 205265626766245))) = box27971_1_start := by decide +kernel

private def box27971_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_1_start.bind (run row27971Orientation.signs 8 0xa3b921303210ba53213061b8a395b093))).map Grid.toRows)
private def box27971_1_gram0_run0 : Option (Grid 12) := box27971_1_gram0_run0Rows.map Grid.ofRows
private theorem box27971_1_gram0_run0_eq : (box27971_1_start.bind (run row27971Orientation.signs 8 0xa3b921303210ba53213061b8a395b093)) = box27971_1_gram0_run0 := by decide +kernel

private theorem box27971_1_gram0_run : box27971_1_start.bind (run row27971Orientation.signs 8 0xa3b921303210ba53213061b8a395b093) = box27971_1_gram0_run0 :=
  box27971_1_gram0_run0_eq

private def box27971_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_1_gram0_run0 0 0 1 11 (96458662015782) false).map Grid.toRows)
private def box27971_1_gram0_left : Option (Grid 12) := box27971_1_gram0_leftRows.map Grid.ofRows
private theorem box27971_1_gram0_left_eq : splitChild? row27971Orientation.signs box27971_1_gram0_run0 0 0 1 11 (96458662015782) false = box27971_1_gram0_left := by decide +kernel

private def box27971_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_1_gram0_run0 0 0 1 11 (96458662015782) true).map Grid.toRows)
private def box27971_1_gram0_right : Option (Grid 12) := box27971_1_gram0_rightRows.map Grid.ofRows
private theorem box27971_1_gram0_right_eq : splitChild? row27971Orientation.signs box27971_1_gram0_run0 0 0 1 11 (96458662015782) true = box27971_1_gram0_right := by decide +kernel

private def box27971_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_1_gram0_left.bind (run row27971Orientation.signs 1 0x91b8))).map Grid.toRows)
private def box27971_1_gram1_run0 : Option (Grid 12) := box27971_1_gram1_run0Rows.map Grid.ofRows
private theorem box27971_1_gram1_run0_eq : (box27971_1_gram0_left.bind (run row27971Orientation.signs 1 0x91b8)) = box27971_1_gram1_run0 := by decide +kernel

private theorem box27971_1_gram1_run : box27971_1_gram0_left.bind (run row27971Orientation.signs 1 0x91b8) = box27971_1_gram1_run0 :=
  box27971_1_gram1_run0_eq

private def box27971_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_1_gram1_run0 0 0 1 11 (56106095969834) false).map Grid.toRows)
private def box27971_1_gram1_left : Option (Grid 12) := box27971_1_gram1_leftRows.map Grid.ofRows
private theorem box27971_1_gram1_left_eq : splitChild? row27971Orientation.signs box27971_1_gram1_run0 0 0 1 11 (56106095969834) false = box27971_1_gram1_left := by decide +kernel

private def box27971_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_1_gram1_run0 0 0 1 11 (56106095969834) true).map Grid.toRows)
private def box27971_1_gram1_right : Option (Grid 12) := box27971_1_gram1_rightRows.map Grid.ofRows
private theorem box27971_1_gram1_right_eq : splitChild? row27971Orientation.signs box27971_1_gram1_run0 0 0 1 11 (56106095969834) true = box27971_1_gram1_right := by decide +kernel

private def box27971_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_1_gram1_left.bind (run row27971Orientation.signs 14 0x8120821021b682b38193827161b0b21061a8a19591b381b380b3b031))).map Grid.toRows)
private def box27971_1_gram2_run0 : Option (Grid 12) := box27971_1_gram2_run0Rows.map Grid.ofRows
private theorem box27971_1_gram2_run0_eq : (box27971_1_gram1_left.bind (run row27971Orientation.signs 14 0x8120821021b682b38193827161b0b21061a8a19591b381b380b3b031)) = box27971_1_gram2_run0 := by decide +kernel

private theorem box27971_1_gram2_run : box27971_1_gram1_left.bind (run row27971Orientation.signs 14 0x8120821021b682b38193827161b0b21061a8a19591b381b380b3b031) = box27971_1_gram2_run0 :=
  box27971_1_gram2_run0_eq

def box27971_1_gram2 : Tree 12 := .close 14 0x8120821021b682b38193827161b0b21061a8a19591b381b380b3b031
private theorem box27971_1_gram2_checked : box27971_1_gram2.checkToFrom row27971Orientation.signs (fun _ => false) box27971_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box27971_1_gram2_run (by decide +kernel)

private def box27971_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_1_gram1_right.bind (run row27971Orientation.signs 32 0xa862a28182712130321032a8a2b682a6a25332b1827121b0a3b95297b2a692a6ba53a2533210a3b95297a2b652b68193ba5375b1b781927121b0b210a3b975b491b381b3ba5353b1b451b031))).map Grid.toRows)
private def box27971_1_gram3_run0 : Option (Grid 12) := box27971_1_gram3_run0Rows.map Grid.ofRows
private theorem box27971_1_gram3_run0_eq : (box27971_1_gram1_right.bind (run row27971Orientation.signs 32 0xa862a28182712130321032a8a2b682a6a25332b1827121b0a3b95297b2a692a6ba53a2533210a3b95297a2b652b68193ba5375b1b781927121b0b210a3b975b491b381b3ba5353b1b451b031)) = box27971_1_gram3_run0 := by decide +kernel

private def box27971_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_1_gram3_run0.bind (run row27971Orientation.signs 6 0xa862a28182712130321032a8))).map Grid.toRows)
private def box27971_1_gram3_run32 : Option (Grid 12) := box27971_1_gram3_run32Rows.map Grid.ofRows
private theorem box27971_1_gram3_run32_eq : (box27971_1_gram3_run0.bind (run row27971Orientation.signs 6 0xa862a28182712130321032a8)) = box27971_1_gram3_run32 := by decide +kernel

private theorem box27971_1_gram3_run : box27971_1_gram1_right.bind (run row27971Orientation.signs 38 0xa862a28182712130321032a8a2b682a6a25332b1827121b0a3b95297b2a692a6ba53a2533210a3b95297a2b652b68193ba5375b1b781927121b0b210a3b975b491b381b3ba5353b1b451b031) = box27971_1_gram3_run32 :=
  run_from_eq row27971Orientation.signs 32 6 0xa862a28182712130321032a8a2b682a6a25332b1827121b0a3b95297b2a692a6ba53a2533210a3b95297a2b652b68193ba5375b1b781927121b0b210a3b975b491b381b3ba5353b1b451b031 box27971_1_gram3_run0_eq (box27971_1_gram3_run32_eq)

def box27971_1_gram3 : Tree 12 := .close 38 0xa862a28182712130321032a8a2b682a6a25332b1827121b0a3b95297b2a692a6ba53a2533210a3b95297a2b652b68193ba5375b1b781927121b0b210a3b975b491b381b3ba5353b1b451b031
private theorem box27971_1_gram3_checked : box27971_1_gram3.checkToFrom row27971Orientation.signs (fun _ => false) box27971_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box27971_1_gram3_run (by decide +kernel)

def box27971_1_gram1 : Tree 12 := .split 1 0x91b8 1 11 (56106095969834) box27971_1_gram2 box27971_1_gram3
private theorem box27971_1_gram1_checked : box27971_1_gram1.checkToFrom row27971Orientation.signs (fun _ => false) box27971_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27971_1_gram1_run box27971_1_gram1_left_eq box27971_1_gram1_right_eq box27971_1_gram2_checked box27971_1_gram3_checked

private def box27971_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_1_gram0_right.bind (run row27971Orientation.signs 1 0x41b5))).map Grid.toRows)
private def box27971_1_gram4_run0 : Option (Grid 12) := box27971_1_gram4_run0Rows.map Grid.ofRows
private theorem box27971_1_gram4_run0_eq : (box27971_1_gram0_right.bind (run row27971Orientation.signs 1 0x41b5)) = box27971_1_gram4_run0 := by decide +kernel

private theorem box27971_1_gram4_run : box27971_1_gram0_right.bind (run row27971Orientation.signs 1 0x41b5) = box27971_1_gram4_run0 :=
  box27971_1_gram4_run0_eq

def box27971_1_gram4 : Tree 12 := .close 1 0x41b5
private theorem box27971_1_gram4_checked : box27971_1_gram4.checkToFrom row27971Orientation.signs (fun _ => false) box27971_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box27971_1_gram4_run (by decide +kernel)

def box27971_1_gram0 : Tree 12 := .split 8 0xa3b921303210ba53213061b8a395b093 1 11 (96458662015782) box27971_1_gram1 box27971_1_gram4
private theorem box27971_1_gram0_checked : box27971_1_gram0.checkToFrom row27971Orientation.signs (fun _ => false) box27971_1_start = true :=
  Tree.checkToFrom_split_eq box27971_1_gram0_run box27971_1_gram0_left_eq box27971_1_gram0_right_eq box27971_1_gram1_checked box27971_1_gram4_checked

def box27971_1 : CoherenceTree 12 := .box box27971_1_gram0

theorem box27971_1_checked : box27971_1.withAngles row27971Pattern row27971Orientation.signs row27971Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27971Pattern) (s := row27971Orientation.signs) (cuts := row27971Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box27971_1_gram0)
    box27971_1_start_eq box27971_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
