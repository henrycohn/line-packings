module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27086 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27086_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27086Pattern row27086Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27086_2_start : Option (Grid 12) := box27086_2_startRows.map Grid.ofRows
private theorem box27086_2_start_eq : (some (angleStart row27086Pattern row27086Cuts (204526754952379, 204896190859312))) = box27086_2_start := by decide +kernel

private def box27086_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_2_start.bind (run row27086Orientation.signs 9 0xa25332102150a0b4a0436092b05280919041))).map Grid.toRows)
private def box27086_2_gram0_run0 : Option (Grid 12) := box27086_2_gram0_run0Rows.map Grid.ofRows
private theorem box27086_2_gram0_run0_eq : (box27086_2_start.bind (run row27086Orientation.signs 9 0xa25332102150a0b4a0436092b05280919041)) = box27086_2_gram0_run0 := by decide +kernel

private theorem box27086_2_gram0_run : box27086_2_start.bind (run row27086Orientation.signs 9 0xa25332102150a0b4a0436092b05280919041) = box27086_2_gram0_run0 :=
  box27086_2_gram0_run0_eq

private def box27086_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_2_gram0_run0 0 0 0 6 (111077265083803) false).map Grid.toRows)
private def box27086_2_gram0_left : Option (Grid 12) := box27086_2_gram0_leftRows.map Grid.ofRows
private theorem box27086_2_gram0_left_eq : splitChild? row27086Orientation.signs box27086_2_gram0_run0 0 0 0 6 (111077265083803) false = box27086_2_gram0_left := by decide +kernel

private def box27086_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_2_gram0_run0 0 0 0 6 (111077265083803) true).map Grid.toRows)
private def box27086_2_gram0_right : Option (Grid 12) := box27086_2_gram0_rightRows.map Grid.ofRows
private theorem box27086_2_gram0_right_eq : splitChild? row27086Orientation.signs box27086_2_gram0_run0 0 0 0 6 (111077265083803) true = box27086_2_gram0_right := by decide +kernel

private def box27086_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_2_gram0_left.bind (run row27086Orientation.signs 9 0x80a480a3a083a0628430841060a880a6a062))).map Grid.toRows)
private def box27086_2_gram1_run0 : Option (Grid 12) := box27086_2_gram1_run0Rows.map Grid.ofRows
private theorem box27086_2_gram1_run0_eq : (box27086_2_gram0_left.bind (run row27086Orientation.signs 9 0x80a480a3a083a0628430841060a880a6a062)) = box27086_2_gram1_run0 := by decide +kernel

private theorem box27086_2_gram1_run : box27086_2_gram0_left.bind (run row27086Orientation.signs 9 0x80a480a3a083a0628430841060a880a6a062) = box27086_2_gram1_run0 :=
  box27086_2_gram1_run0_eq

def box27086_2_gram1 : Tree 12 := .close 9 0x80a480a3a083a0628430841060a880a6a062
private theorem box27086_2_gram1_checked : box27086_2_gram1.checkToFrom row27086Orientation.signs (fun _ => false) box27086_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box27086_2_gram1_run (by decide +kernel)

private def box27086_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_2_gram0_right.bind (run row27086Orientation.signs 2 0xb0a4a062))).map Grid.toRows)
private def box27086_2_gram2_run0 : Option (Grid 12) := box27086_2_gram2_run0Rows.map Grid.ofRows
private theorem box27086_2_gram2_run0_eq : (box27086_2_gram0_right.bind (run row27086Orientation.signs 2 0xb0a4a062)) = box27086_2_gram2_run0 := by decide +kernel

private theorem box27086_2_gram2_run : box27086_2_gram0_right.bind (run row27086Orientation.signs 2 0xb0a4a062) = box27086_2_gram2_run0 :=
  box27086_2_gram2_run0_eq

private def box27086_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_2_gram2_run0 0 0 4 6 (-125560671960010) false).map Grid.toRows)
private def box27086_2_gram2_left : Option (Grid 12) := box27086_2_gram2_leftRows.map Grid.ofRows
private theorem box27086_2_gram2_left_eq : splitChild? row27086Orientation.signs box27086_2_gram2_run0 0 0 4 6 (-125560671960010) false = box27086_2_gram2_left := by decide +kernel

private def box27086_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_2_gram2_run0 0 0 4 6 (-125560671960010) true).map Grid.toRows)
private def box27086_2_gram2_right : Option (Grid 12) := box27086_2_gram2_rightRows.map Grid.ofRows
private theorem box27086_2_gram2_right_eq : splitChild? row27086Orientation.signs box27086_2_gram2_run0 0 0 4 6 (-125560671960010) true = box27086_2_gram2_right := by decide +kernel

private def box27086_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_2_gram2_left.bind (run row27086Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box27086_2_gram3_run0 : Option (Grid 12) := box27086_2_gram3_run0Rows.map Grid.ofRows
private theorem box27086_2_gram3_run0_eq : (box27086_2_gram2_left.bind (run row27086Orientation.signs 1 0x42a6)) = box27086_2_gram3_run0 := by decide +kernel

private theorem box27086_2_gram3_run : box27086_2_gram2_left.bind (run row27086Orientation.signs 1 0x42a6) = box27086_2_gram3_run0 :=
  box27086_2_gram3_run0_eq

private def box27086_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_2_gram3_run0 0 0 0 6 (157986727971557) false).map Grid.toRows)
private def box27086_2_gram3_left : Option (Grid 12) := box27086_2_gram3_leftRows.map Grid.ofRows
private theorem box27086_2_gram3_left_eq : splitChild? row27086Orientation.signs box27086_2_gram3_run0 0 0 0 6 (157986727971557) false = box27086_2_gram3_left := by decide +kernel

private def box27086_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_2_gram3_run0 0 0 0 6 (157986727971557) true).map Grid.toRows)
private def box27086_2_gram3_right : Option (Grid 12) := box27086_2_gram3_rightRows.map Grid.ofRows
private theorem box27086_2_gram3_right_eq : splitChild? row27086Orientation.signs box27086_2_gram3_run0 0 0 0 6 (157986727971557) true = box27086_2_gram3_right := by decide +kernel

private def box27086_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_2_gram3_left.bind (run row27086Orientation.signs 7 0xa980a94090b6b0a460a480a3a062))).map Grid.toRows)
private def box27086_2_gram4_run0 : Option (Grid 12) := box27086_2_gram4_run0Rows.map Grid.ofRows
private theorem box27086_2_gram4_run0_eq : (box27086_2_gram3_left.bind (run row27086Orientation.signs 7 0xa980a94090b6b0a460a480a3a062)) = box27086_2_gram4_run0 := by decide +kernel

private theorem box27086_2_gram4_run : box27086_2_gram3_left.bind (run row27086Orientation.signs 7 0xa980a94090b6b0a460a480a3a062) = box27086_2_gram4_run0 :=
  box27086_2_gram4_run0_eq

def box27086_2_gram4 : Tree 12 := .close 7 0xa980a94090b6b0a460a480a3a062
private theorem box27086_2_gram4_checked : box27086_2_gram4.checkToFrom row27086Orientation.signs (fun _ => false) box27086_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box27086_2_gram4_run (by decide +kernel)

private def box27086_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_2_gram3_right.bind (run row27086Orientation.signs 17 0x3240423032103241213032103294423193212190321090b690424231216061406120))).map Grid.toRows)
private def box27086_2_gram5_run0 : Option (Grid 12) := box27086_2_gram5_run0Rows.map Grid.ofRows
private theorem box27086_2_gram5_run0_eq : (box27086_2_gram3_right.bind (run row27086Orientation.signs 17 0x3240423032103241213032103294423193212190321090b690424231216061406120)) = box27086_2_gram5_run0 := by decide +kernel

private theorem box27086_2_gram5_run : box27086_2_gram3_right.bind (run row27086Orientation.signs 17 0x3240423032103241213032103294423193212190321090b690424231216061406120) = box27086_2_gram5_run0 :=
  box27086_2_gram5_run0_eq

def box27086_2_gram5 : Tree 12 := .close 17 0x3240423032103241213032103294423193212190321090b690424231216061406120
private theorem box27086_2_gram5_checked : box27086_2_gram5.checkToFrom row27086Orientation.signs (fun _ => false) box27086_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box27086_2_gram5_run (by decide +kernel)

def box27086_2_gram3 : Tree 12 := .split 1 0x42a6 0 6 (157986727971557) box27086_2_gram4 box27086_2_gram5
private theorem box27086_2_gram3_checked : box27086_2_gram3.checkToFrom row27086Orientation.signs (fun _ => false) box27086_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box27086_2_gram3_run box27086_2_gram3_left_eq box27086_2_gram3_right_eq box27086_2_gram4_checked box27086_2_gram5_checked

private def box27086_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_2_gram2_right.bind (run row27086Orientation.signs 1 0x60b4))).map Grid.toRows)
private def box27086_2_gram6_run0 : Option (Grid 12) := box27086_2_gram6_run0Rows.map Grid.ofRows
private theorem box27086_2_gram6_run0_eq : (box27086_2_gram2_right.bind (run row27086Orientation.signs 1 0x60b4)) = box27086_2_gram6_run0 := by decide +kernel

private theorem box27086_2_gram6_run : box27086_2_gram2_right.bind (run row27086Orientation.signs 1 0x60b4) = box27086_2_gram6_run0 :=
  box27086_2_gram6_run0_eq

private def box27086_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_2_gram6_run0 0 0 4 6 (-85892912510359) false).map Grid.toRows)
private def box27086_2_gram6_left : Option (Grid 12) := box27086_2_gram6_leftRows.map Grid.ofRows
private theorem box27086_2_gram6_left_eq : splitChild? row27086Orientation.signs box27086_2_gram6_run0 0 0 4 6 (-85892912510359) false = box27086_2_gram6_left := by decide +kernel

private def box27086_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_2_gram6_run0 0 0 4 6 (-85892912510359) true).map Grid.toRows)
private def box27086_2_gram6_right : Option (Grid 12) := box27086_2_gram6_rightRows.map Grid.ofRows
private theorem box27086_2_gram6_right_eq : splitChild? row27086Orientation.signs box27086_2_gram6_run0 0 0 4 6 (-85892912510359) true = box27086_2_gram6_right := by decide +kernel

private def box27086_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_2_gram6_left.bind (run row27086Orientation.signs 7 0x31424231213032103240214042a6))).map Grid.toRows)
private def box27086_2_gram7_run0 : Option (Grid 12) := box27086_2_gram7_run0Rows.map Grid.ofRows
private theorem box27086_2_gram7_run0_eq : (box27086_2_gram6_left.bind (run row27086Orientation.signs 7 0x31424231213032103240214042a6)) = box27086_2_gram7_run0 := by decide +kernel

private theorem box27086_2_gram7_run : box27086_2_gram6_left.bind (run row27086Orientation.signs 7 0x31424231213032103240214042a6) = box27086_2_gram7_run0 :=
  box27086_2_gram7_run0_eq

def box27086_2_gram7 : Tree 12 := .close 7 0x31424231213032103240214042a6
private theorem box27086_2_gram7_checked : box27086_2_gram7.checkToFrom row27086Orientation.signs (fun _ => false) box27086_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box27086_2_gram7_run (by decide +kernel)

private def box27086_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_2_gram6_right.bind (run row27086Orientation.signs 6 0x40b6b09660b490a4a964b064))).map Grid.toRows)
private def box27086_2_gram8_run0 : Option (Grid 12) := box27086_2_gram8_run0Rows.map Grid.ofRows
private theorem box27086_2_gram8_run0_eq : (box27086_2_gram6_right.bind (run row27086Orientation.signs 6 0x40b6b09660b490a4a964b064)) = box27086_2_gram8_run0 := by decide +kernel

private theorem box27086_2_gram8_run : box27086_2_gram6_right.bind (run row27086Orientation.signs 6 0x40b6b09660b490a4a964b064) = box27086_2_gram8_run0 :=
  box27086_2_gram8_run0_eq

def box27086_2_gram8 : Tree 12 := .close 6 0x40b6b09660b490a4a964b064
private theorem box27086_2_gram8_checked : box27086_2_gram8.checkToFrom row27086Orientation.signs (fun _ => false) box27086_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box27086_2_gram8_run (by decide +kernel)

def box27086_2_gram6 : Tree 12 := .split 1 0x60b4 4 6 (-85892912510359) box27086_2_gram7 box27086_2_gram8
private theorem box27086_2_gram6_checked : box27086_2_gram6.checkToFrom row27086Orientation.signs (fun _ => false) box27086_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box27086_2_gram6_run box27086_2_gram6_left_eq box27086_2_gram6_right_eq box27086_2_gram7_checked box27086_2_gram8_checked

def box27086_2_gram2 : Tree 12 := .split 2 0xb0a4a062 4 6 (-125560671960010) box27086_2_gram3 box27086_2_gram6
private theorem box27086_2_gram2_checked : box27086_2_gram2.checkToFrom row27086Orientation.signs (fun _ => false) box27086_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27086_2_gram2_run box27086_2_gram2_left_eq box27086_2_gram2_right_eq box27086_2_gram3_checked box27086_2_gram6_checked

def box27086_2_gram0 : Tree 12 := .split 9 0xa25332102150a0b4a0436092b05280919041 0 6 (111077265083803) box27086_2_gram1 box27086_2_gram2
private theorem box27086_2_gram0_checked : box27086_2_gram0.checkToFrom row27086Orientation.signs (fun _ => false) box27086_2_start = true :=
  Tree.checkToFrom_split_eq box27086_2_gram0_run box27086_2_gram0_left_eq box27086_2_gram0_right_eq box27086_2_gram1_checked box27086_2_gram2_checked

def box27086_2 : CoherenceTree 12 := .box box27086_2_gram0

theorem box27086_2_checked : box27086_2.withAngles row27086Pattern row27086Orientation.signs row27086Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27086Pattern) (s := row27086Orientation.signs) (cuts := row27086Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27086_2_gram0)
    box27086_2_start_eq box27086_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
