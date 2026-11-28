module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19916Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19916Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19916 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19916_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19916Pattern row19916Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box19916_2_start : Option (Grid 12) := box19916_2_startRows.map Grid.ofRows
private theorem box19916_2_start_eq : (some (angleStart row19916Pattern row19916Cuts (204526754952379, 204896190859312))) = box19916_2_start := by decide +kernel

private def box19916_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_2_start.bind (run row19916Orientation.signs 12 0x21536152653221303210215321303210b175215321303210))).map Grid.toRows)
private def box19916_2_gram0_run0 : Option (Grid 12) := box19916_2_gram0_run0Rows.map Grid.ofRows
private theorem box19916_2_gram0_run0_eq : (box19916_2_start.bind (run row19916Orientation.signs 12 0x21536152653221303210215321303210b175215321303210)) = box19916_2_gram0_run0 := by decide +kernel

private theorem box19916_2_gram0_run : box19916_2_start.bind (run row19916Orientation.signs 12 0x21536152653221303210215321303210b175215321303210) = box19916_2_gram0_run0 :=
  box19916_2_gram0_run0_eq

private def box19916_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_2_gram0_run0 0 0 1 9 (114679797153752) false).map Grid.toRows)
private def box19916_2_gram0_left : Option (Grid 12) := box19916_2_gram0_leftRows.map Grid.ofRows
private theorem box19916_2_gram0_left_eq : splitChild? row19916Orientation.signs box19916_2_gram0_run0 0 0 1 9 (114679797153752) false = box19916_2_gram0_left := by decide +kernel

private def box19916_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_2_gram0_run0 0 0 1 9 (114679797153752) true).map Grid.toRows)
private def box19916_2_gram0_right : Option (Grid 12) := box19916_2_gram0_rightRows.map Grid.ofRows
private theorem box19916_2_gram0_right_eq : splitChild? row19916Orientation.signs box19916_2_gram0_run0 0 0 1 9 (114679797153752) true = box19916_2_gram0_right := by decide +kernel

private def box19916_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_2_gram0_left.bind (run row19916Orientation.signs 5 0xb192913292b1b2919321))).map Grid.toRows)
private def box19916_2_gram1_run0 : Option (Grid 12) := box19916_2_gram1_run0Rows.map Grid.ofRows
private theorem box19916_2_gram1_run0_eq : (box19916_2_gram0_left.bind (run row19916Orientation.signs 5 0xb192913292b1b2919321)) = box19916_2_gram1_run0 := by decide +kernel

private theorem box19916_2_gram1_run : box19916_2_gram0_left.bind (run row19916Orientation.signs 5 0xb192913292b1b2919321) = box19916_2_gram1_run0 :=
  box19916_2_gram1_run0_eq

def box19916_2_gram1 : Tree 12 := .close 5 0xb192913292b1b2919321
private theorem box19916_2_gram1_checked : box19916_2_gram1.checkToFrom row19916Orientation.signs (fun _ => false) box19916_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box19916_2_gram1_run (by decide +kernel)

private def box19916_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_2_gram0_right.bind (run row19916Orientation.signs 19 0xb265816365326132213032102153321021303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19916_2_gram2_run0 : Option (Grid 12) := box19916_2_gram2_run0Rows.map Grid.ofRows
private theorem box19916_2_gram2_run0_eq : (box19916_2_gram0_right.bind (run row19916Orientation.signs 19 0xb265816365326132213032102153321021303210215321303210215321303210215321303210)) = box19916_2_gram2_run0 := by decide +kernel

private theorem box19916_2_gram2_run : box19916_2_gram0_right.bind (run row19916Orientation.signs 19 0xb265816365326132213032102153321021303210215321303210215321303210215321303210) = box19916_2_gram2_run0 :=
  box19916_2_gram2_run0_eq

private def box19916_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_2_gram2_run0 0 0 1 8 (126810050078219) false).map Grid.toRows)
private def box19916_2_gram2_left : Option (Grid 12) := box19916_2_gram2_leftRows.map Grid.ofRows
private theorem box19916_2_gram2_left_eq : splitChild? row19916Orientation.signs box19916_2_gram2_run0 0 0 1 8 (126810050078219) false = box19916_2_gram2_left := by decide +kernel

private def box19916_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_2_gram2_run0 0 0 1 8 (126810050078219) true).map Grid.toRows)
private def box19916_2_gram2_right : Option (Grid 12) := box19916_2_gram2_rightRows.map Grid.ofRows
private theorem box19916_2_gram2_right_eq : splitChild? row19916Orientation.signs box19916_2_gram2_run0 0 0 1 8 (126810050078219) true = box19916_2_gram2_right := by decide +kernel

private def box19916_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_2_gram2_left.bind (run row19916Orientation.signs 22 0x6321619881969186816361322130321061988163216361322130321061988163216361322130321021636198))).map Grid.toRows)
private def box19916_2_gram3_run0 : Option (Grid 12) := box19916_2_gram3_run0Rows.map Grid.ofRows
private theorem box19916_2_gram3_run0_eq : (box19916_2_gram2_left.bind (run row19916Orientation.signs 22 0x6321619881969186816361322130321061988163216361322130321061988163216361322130321021636198)) = box19916_2_gram3_run0 := by decide +kernel

private theorem box19916_2_gram3_run : box19916_2_gram2_left.bind (run row19916Orientation.signs 22 0x6321619881969186816361322130321061988163216361322130321061988163216361322130321021636198) = box19916_2_gram3_run0 :=
  box19916_2_gram3_run0_eq

def box19916_2_gram3 : Tree 12 := .close 22 0x6321619881969186816361322130321061988163216361322130321061988163216361322130321021636198
private theorem box19916_2_gram3_checked : box19916_2_gram3.checkToFrom row19916Orientation.signs (fun _ => false) box19916_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box19916_2_gram3_run (by decide +kernel)

private theorem box19916_2_gram4_run : box19916_2_gram2_right.bind (run row19916Orientation.signs 0 0x0) = box19916_2_gram2_right :=
  run_from_zero row19916Orientation.signs 0 box19916_2_gram2_right

private def box19916_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_2_gram2_right 0 0 1 9 (159787994006532) false).map Grid.toRows)
private def box19916_2_gram4_left : Option (Grid 12) := box19916_2_gram4_leftRows.map Grid.ofRows
private theorem box19916_2_gram4_left_eq : splitChild? row19916Orientation.signs box19916_2_gram2_right 0 0 1 9 (159787994006532) false = box19916_2_gram4_left := by decide +kernel

private def box19916_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_2_gram2_right 0 0 1 9 (159787994006532) true).map Grid.toRows)
private def box19916_2_gram4_right : Option (Grid 12) := box19916_2_gram4_rightRows.map Grid.ofRows
private theorem box19916_2_gram4_right_eq : splitChild? row19916Orientation.signs box19916_2_gram2_right 0 0 1 9 (159787994006532) true = box19916_2_gram4_right := by decide +kernel

private def box19916_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_2_gram4_left.bind (run row19916Orientation.signs 7 0xb198819661946453b19243919381))).map Grid.toRows)
private def box19916_2_gram5_run0 : Option (Grid 12) := box19916_2_gram5_run0Rows.map Grid.ofRows
private theorem box19916_2_gram5_run0_eq : (box19916_2_gram4_left.bind (run row19916Orientation.signs 7 0xb198819661946453b19243919381)) = box19916_2_gram5_run0 := by decide +kernel

private theorem box19916_2_gram5_run : box19916_2_gram4_left.bind (run row19916Orientation.signs 7 0xb198819661946453b19243919381) = box19916_2_gram5_run0 :=
  box19916_2_gram5_run0_eq

def box19916_2_gram5 : Tree 12 := .close 7 0xb198819661946453b19243919381
private theorem box19916_2_gram5_checked : box19916_2_gram5.checkToFrom row19916Orientation.signs (fun _ => false) box19916_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box19916_2_gram5_run (by decide +kernel)

private def box19916_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_2_gram4_right.bind (run row19916Orientation.signs 15 0x918381539352954185969183546393529541649884965463645343919341))).map Grid.toRows)
private def box19916_2_gram6_run0 : Option (Grid 12) := box19916_2_gram6_run0Rows.map Grid.ofRows
private theorem box19916_2_gram6_run0_eq : (box19916_2_gram4_right.bind (run row19916Orientation.signs 15 0x918381539352954185969183546393529541649884965463645343919341)) = box19916_2_gram6_run0 := by decide +kernel

private theorem box19916_2_gram6_run : box19916_2_gram4_right.bind (run row19916Orientation.signs 15 0x918381539352954185969183546393529541649884965463645343919341) = box19916_2_gram6_run0 :=
  box19916_2_gram6_run0_eq

def box19916_2_gram6 : Tree 12 := .close 15 0x918381539352954185969183546393529541649884965463645343919341
private theorem box19916_2_gram6_checked : box19916_2_gram6.checkToFrom row19916Orientation.signs (fun _ => false) box19916_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box19916_2_gram6_run (by decide +kernel)

def box19916_2_gram4 : Tree 12 := .split 0 0x0 1 9 (159787994006532) box19916_2_gram5 box19916_2_gram6
private theorem box19916_2_gram4_checked : box19916_2_gram4.checkToFrom row19916Orientation.signs (fun _ => false) box19916_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box19916_2_gram4_run box19916_2_gram4_left_eq box19916_2_gram4_right_eq box19916_2_gram5_checked box19916_2_gram6_checked

def box19916_2_gram2 : Tree 12 := .split 19 0xb265816365326132213032102153321021303210215321303210215321303210215321303210 1 8 (126810050078219) box19916_2_gram3 box19916_2_gram4
private theorem box19916_2_gram2_checked : box19916_2_gram2.checkToFrom row19916Orientation.signs (fun _ => false) box19916_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box19916_2_gram2_run box19916_2_gram2_left_eq box19916_2_gram2_right_eq box19916_2_gram3_checked box19916_2_gram4_checked

def box19916_2_gram0 : Tree 12 := .split 12 0x21536152653221303210215321303210b175215321303210 1 9 (114679797153752) box19916_2_gram1 box19916_2_gram2
private theorem box19916_2_gram0_checked : box19916_2_gram0.checkToFrom row19916Orientation.signs (fun _ => false) box19916_2_start = true :=
  Tree.checkToFrom_split_eq box19916_2_gram0_run box19916_2_gram0_left_eq box19916_2_gram0_right_eq box19916_2_gram1_checked box19916_2_gram2_checked

def box19916_2 : CoherenceTree 12 := .box box19916_2_gram0

theorem box19916_2_checked : box19916_2.withAngles row19916Pattern row19916Orientation.signs row19916Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19916Pattern) (s := row19916Orientation.signs) (cuts := row19916Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box19916_2_gram0)
    box19916_2_start_eq box19916_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
