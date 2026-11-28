module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14942Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14942Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14942 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14942_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14942Pattern row14942Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box14942_2_start : Option (Grid 12) := box14942_2_startRows.map Grid.ofRows
private theorem box14942_2_start_eq : (some (angleStart row14942Pattern row14942Cuts (204526754952379, 204896190859312))) = box14942_2_start := by decide +kernel

private def box14942_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_2_start.bind (run row14942Orientation.signs 6 0x32102130321021303210b071))).map Grid.toRows)
private def box14942_2_gram0_run0 : Option (Grid 12) := box14942_2_gram0_run0Rows.map Grid.ofRows
private theorem box14942_2_gram0_run0_eq : (box14942_2_start.bind (run row14942Orientation.signs 6 0x32102130321021303210b071)) = box14942_2_gram0_run0 := by decide +kernel

private theorem box14942_2_gram0_run : box14942_2_start.bind (run row14942Orientation.signs 6 0x32102130321021303210b071) = box14942_2_gram0_run0 :=
  box14942_2_gram0_run0_eq

private def box14942_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_2_gram0_run0 0 0 3 4 (83133191263691) false).map Grid.toRows)
private def box14942_2_gram0_left : Option (Grid 12) := box14942_2_gram0_leftRows.map Grid.ofRows
private theorem box14942_2_gram0_left_eq : splitChild? row14942Orientation.signs box14942_2_gram0_run0 0 0 3 4 (83133191263691) false = box14942_2_gram0_left := by decide +kernel

private def box14942_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_2_gram0_run0 0 0 3 4 (83133191263691) true).map Grid.toRows)
private def box14942_2_gram0_right : Option (Grid 12) := box14942_2_gram0_rightRows.map Grid.ofRows
private theorem box14942_2_gram0_right_eq : splitChild? row14942Orientation.signs box14942_2_gram0_run0 0 0 3 4 (83133191263691) true = box14942_2_gram0_right := by decide +kernel

private theorem box14942_2_gram1_run : box14942_2_gram0_left.bind (run row14942Orientation.signs 0 0x0) = box14942_2_gram0_left :=
  run_from_zero row14942Orientation.signs 0 box14942_2_gram0_left

private def box14942_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_2_gram0_left 0 0 3 4 (49443360593788) false).map Grid.toRows)
private def box14942_2_gram1_left : Option (Grid 12) := box14942_2_gram1_leftRows.map Grid.ofRows
private theorem box14942_2_gram1_left_eq : splitChild? row14942Orientation.signs box14942_2_gram0_left 0 0 3 4 (49443360593788) false = box14942_2_gram1_left := by decide +kernel

private def box14942_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_2_gram0_left 0 0 3 4 (49443360593788) true).map Grid.toRows)
private def box14942_2_gram1_right : Option (Grid 12) := box14942_2_gram1_rightRows.map Grid.ofRows
private theorem box14942_2_gram1_right_eq : splitChild? row14942Orientation.signs box14942_2_gram0_left 0 0 3 4 (49443360593788) true = box14942_2_gram1_right := by decide +kernel

private def box14942_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_2_gram1_left.bind (run row14942Orientation.signs 1 0xa341))).map Grid.toRows)
private def box14942_2_gram2_run0 : Option (Grid 12) := box14942_2_gram2_run0Rows.map Grid.ofRows
private theorem box14942_2_gram2_run0_eq : (box14942_2_gram1_left.bind (run row14942Orientation.signs 1 0xa341)) = box14942_2_gram2_run0 := by decide +kernel

private theorem box14942_2_gram2_run : box14942_2_gram1_left.bind (run row14942Orientation.signs 1 0xa341) = box14942_2_gram2_run0 :=
  box14942_2_gram2_run0_eq

private def box14942_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_2_gram2_run0 0 0 1 7 (42140805266420) false).map Grid.toRows)
private def box14942_2_gram2_left : Option (Grid 12) := box14942_2_gram2_leftRows.map Grid.ofRows
private theorem box14942_2_gram2_left_eq : splitChild? row14942Orientation.signs box14942_2_gram2_run0 0 0 1 7 (42140805266420) false = box14942_2_gram2_left := by decide +kernel

private def box14942_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_2_gram2_run0 0 0 1 7 (42140805266420) true).map Grid.toRows)
private def box14942_2_gram2_right : Option (Grid 12) := box14942_2_gram2_rightRows.map Grid.ofRows
private theorem box14942_2_gram2_right_eq : splitChild? row14942Orientation.signs box14942_2_gram2_run0 0 0 1 7 (42140805266420) true = box14942_2_gram2_right := by decide +kernel

private def box14942_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_2_gram2_left.bind (run row14942Orientation.signs 32 0xa852a28182a0a89021303210a0b821a8a2b6b2a682a5a893a193ba43ba81a081a0312130a398a2b6a3b4a893a193ba81a398a3b4a893a193ba533240a398a8b5a3b5a893b54342b1b23040b8b387a3b5b543b081b871b387819391739073807384b1b871b3717031))).map Grid.toRows)
private def box14942_2_gram3_run0 : Option (Grid 12) := box14942_2_gram3_run0Rows.map Grid.ofRows
private theorem box14942_2_gram3_run0_eq : (box14942_2_gram2_left.bind (run row14942Orientation.signs 32 0xa852a28182a0a89021303210a0b821a8a2b6b2a682a5a893a193ba43ba81a081a0312130a398a2b6a3b4a893a193ba81a398a3b4a893a193ba533240a398a8b5a3b5a893b54342b1b23040b8b387a3b5b543b081b871b387819391739073807384b1b871b3717031)) = box14942_2_gram3_run0 := by decide +kernel

private def box14942_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_2_gram3_run0.bind (run row14942Orientation.signs 20 0xa852a28182a0a89021303210a0b821a8a2b6b2a682a5a893a193ba43ba81a081a0312130a398a2b6))).map Grid.toRows)
private def box14942_2_gram3_run32 : Option (Grid 12) := box14942_2_gram3_run32Rows.map Grid.ofRows
private theorem box14942_2_gram3_run32_eq : (box14942_2_gram3_run0.bind (run row14942Orientation.signs 20 0xa852a28182a0a89021303210a0b821a8a2b6b2a682a5a893a193ba43ba81a081a0312130a398a2b6)) = box14942_2_gram3_run32 := by decide +kernel

private theorem box14942_2_gram3_run : box14942_2_gram2_left.bind (run row14942Orientation.signs 52 0xa852a28182a0a89021303210a0b821a8a2b6b2a682a5a893a193ba43ba81a081a0312130a398a2b6a3b4a893a193ba81a398a3b4a893a193ba533240a398a8b5a3b5a893b54342b1b23040b8b387a3b5b543b081b871b387819391739073807384b1b871b3717031) = box14942_2_gram3_run32 :=
  run_from_eq row14942Orientation.signs 32 20 0xa852a28182a0a89021303210a0b821a8a2b6b2a682a5a893a193ba43ba81a081a0312130a398a2b6a3b4a893a193ba81a398a3b4a893a193ba533240a398a8b5a3b5a893b54342b1b23040b8b387a3b5b543b081b871b387819391739073807384b1b871b3717031 box14942_2_gram3_run0_eq (box14942_2_gram3_run32_eq)

def box14942_2_gram3 : Tree 12 := .close 52 0xa852a28182a0a89021303210a0b821a8a2b6b2a682a5a893a193ba43ba81a081a0312130a398a2b6a3b4a893a193ba81a398a3b4a893a193ba533240a398a8b5a3b5a893b54342b1b23040b8b387a3b5b543b081b871b387819391739073807384b1b871b3717031
private theorem box14942_2_gram3_checked : box14942_2_gram3.checkToFrom row14942Orientation.signs (fun _ => false) box14942_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box14942_2_gram3_run (by decide +kernel)

private def box14942_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_2_gram2_right.bind (run row14942Orientation.signs 12 0x83a9a8b5a3b4ba53b543a391b371a143b381b87181939173))).map Grid.toRows)
private def box14942_2_gram4_run0 : Option (Grid 12) := box14942_2_gram4_run0Rows.map Grid.ofRows
private theorem box14942_2_gram4_run0_eq : (box14942_2_gram2_right.bind (run row14942Orientation.signs 12 0x83a9a8b5a3b4ba53b543a391b371a143b381b87181939173)) = box14942_2_gram4_run0 := by decide +kernel

private theorem box14942_2_gram4_run : box14942_2_gram2_right.bind (run row14942Orientation.signs 12 0x83a9a8b5a3b4ba53b543a391b371a143b381b87181939173) = box14942_2_gram4_run0 :=
  box14942_2_gram4_run0_eq

def box14942_2_gram4 : Tree 12 := .close 12 0x83a9a8b5a3b4ba53b543a391b371a143b381b87181939173
private theorem box14942_2_gram4_checked : box14942_2_gram4.checkToFrom row14942Orientation.signs (fun _ => false) box14942_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box14942_2_gram4_run (by decide +kernel)

def box14942_2_gram2 : Tree 12 := .split 1 0xa341 1 7 (42140805266420) box14942_2_gram3 box14942_2_gram4
private theorem box14942_2_gram2_checked : box14942_2_gram2.checkToFrom row14942Orientation.signs (fun _ => false) box14942_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box14942_2_gram2_run box14942_2_gram2_left_eq box14942_2_gram2_right_eq box14942_2_gram3_checked box14942_2_gram4_checked

private def box14942_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_2_gram1_right.bind (run row14942Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box14942_2_gram5_run0 : Option (Grid 12) := box14942_2_gram5_run0Rows.map Grid.ofRows
private theorem box14942_2_gram5_run0_eq : (box14942_2_gram1_right.bind (run row14942Orientation.signs 2 0x43204031)) = box14942_2_gram5_run0 := by decide +kernel

private theorem box14942_2_gram5_run : box14942_2_gram1_right.bind (run row14942Orientation.signs 2 0x43204031) = box14942_2_gram5_run0 :=
  box14942_2_gram5_run0_eq

def box14942_2_gram5 : Tree 12 := .close 2 0x43204031
private theorem box14942_2_gram5_checked : box14942_2_gram5.checkToFrom row14942Orientation.signs (fun _ => false) box14942_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box14942_2_gram5_run (by decide +kernel)

def box14942_2_gram1 : Tree 12 := .split 0 0x0 3 4 (49443360593788) box14942_2_gram2 box14942_2_gram5
private theorem box14942_2_gram1_checked : box14942_2_gram1.checkToFrom row14942Orientation.signs (fun _ => false) box14942_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box14942_2_gram1_run box14942_2_gram1_left_eq box14942_2_gram1_right_eq box14942_2_gram2_checked box14942_2_gram5_checked

private def box14942_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_2_gram0_right.bind (run row14942Orientation.signs 3 0x432042534031))).map Grid.toRows)
private def box14942_2_gram6_run0 : Option (Grid 12) := box14942_2_gram6_run0Rows.map Grid.ofRows
private theorem box14942_2_gram6_run0_eq : (box14942_2_gram0_right.bind (run row14942Orientation.signs 3 0x432042534031)) = box14942_2_gram6_run0 := by decide +kernel

private theorem box14942_2_gram6_run : box14942_2_gram0_right.bind (run row14942Orientation.signs 3 0x432042534031) = box14942_2_gram6_run0 :=
  box14942_2_gram6_run0_eq

def box14942_2_gram6 : Tree 12 := .close 3 0x432042534031
private theorem box14942_2_gram6_checked : box14942_2_gram6.checkToFrom row14942Orientation.signs (fun _ => false) box14942_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box14942_2_gram6_run (by decide +kernel)

def box14942_2_gram0 : Tree 12 := .split 6 0x32102130321021303210b071 3 4 (83133191263691) box14942_2_gram1 box14942_2_gram6
private theorem box14942_2_gram0_checked : box14942_2_gram0.checkToFrom row14942Orientation.signs (fun _ => false) box14942_2_start = true :=
  Tree.checkToFrom_split_eq box14942_2_gram0_run box14942_2_gram0_left_eq box14942_2_gram0_right_eq box14942_2_gram1_checked box14942_2_gram6_checked

def box14942_2 : CoherenceTree 12 := .box box14942_2_gram0

theorem box14942_2_checked : box14942_2.withAngles row14942Pattern row14942Orientation.signs row14942Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14942Pattern) (s := row14942Orientation.signs) (cuts := row14942Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box14942_2_gram0)
    box14942_2_start_eq box14942_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
