module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29682 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29682_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29682Pattern row29682Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box29682_3_start : Option (Grid 12) := box29682_3_startRows.map Grid.ofRows
private theorem box29682_3_start_eq : (some (angleStart row29682Pattern row29682Cuts (205635062673177, 206004498580110))) = box29682_3_start := by decide +kernel

private def box29682_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_3_start.bind (run row29682Orientation.signs 7 0xa5969563b7a994a795a3b092a470))).map Grid.toRows)
private def box29682_3_gram0_run0 : Option (Grid 12) := box29682_3_gram0_run0Rows.map Grid.ofRows
private theorem box29682_3_gram0_run0_eq : (box29682_3_start.bind (run row29682Orientation.signs 7 0xa5969563b7a994a795a3b092a470)) = box29682_3_gram0_run0 := by decide +kernel

private theorem box29682_3_gram0_run : box29682_3_start.bind (run row29682Orientation.signs 7 0xa5969563b7a994a795a3b092a470) = box29682_3_gram0_run0 :=
  box29682_3_gram0_run0_eq

private def box29682_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_3_gram0_run0 0 0 0 6 (106599506247789) false).map Grid.toRows)
private def box29682_3_gram0_left : Option (Grid 12) := box29682_3_gram0_leftRows.map Grid.ofRows
private theorem box29682_3_gram0_left_eq : splitChild? row29682Orientation.signs box29682_3_gram0_run0 0 0 0 6 (106599506247789) false = box29682_3_gram0_left := by decide +kernel

private def box29682_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_3_gram0_run0 0 0 0 6 (106599506247789) true).map Grid.toRows)
private def box29682_3_gram0_right : Option (Grid 12) := box29682_3_gram0_rightRows.map Grid.ofRows
private theorem box29682_3_gram0_right_eq : splitChild? row29682Orientation.signs box29682_3_gram0_run0 0 0 0 6 (106599506247789) true = box29682_3_gram0_right := by decide +kernel

private def box29682_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_3_gram0_left.bind (run row29682Orientation.signs 21 0xb0a7b0a5b0a450a4b784a0636072b7a076a0b4a054a0a4708760b0a550a4a063607276a0a063607276a0))).map Grid.toRows)
private def box29682_3_gram1_run0 : Option (Grid 12) := box29682_3_gram1_run0Rows.map Grid.ofRows
private theorem box29682_3_gram1_run0_eq : (box29682_3_gram0_left.bind (run row29682Orientation.signs 21 0xb0a7b0a5b0a450a4b784a0636072b7a076a0b4a054a0a4708760b0a550a4a063607276a0a063607276a0)) = box29682_3_gram1_run0 := by decide +kernel

private theorem box29682_3_gram1_run : box29682_3_gram0_left.bind (run row29682Orientation.signs 21 0xb0a7b0a5b0a450a4b784a0636072b7a076a0b4a054a0a4708760b0a550a4a063607276a0a063607276a0) = box29682_3_gram1_run0 :=
  box29682_3_gram1_run0_eq

def box29682_3_gram1 : Tree 12 := .close 21 0xb0a7b0a5b0a450a4b784a0636072b7a076a0b4a054a0a4708760b0a550a4a063607276a0a063607276a0
private theorem box29682_3_gram1_checked : box29682_3_gram1.checkToFrom row29682Orientation.signs (fun _ => false) box29682_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box29682_3_gram1_run (by decide +kernel)

private def box29682_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_3_gram0_right.bind (run row29682Orientation.signs 7 0xb4a094a054a07190b0a590635063))).map Grid.toRows)
private def box29682_3_gram2_run0 : Option (Grid 12) := box29682_3_gram2_run0Rows.map Grid.ofRows
private theorem box29682_3_gram2_run0_eq : (box29682_3_gram0_right.bind (run row29682Orientation.signs 7 0xb4a094a054a07190b0a590635063)) = box29682_3_gram2_run0 := by decide +kernel

private theorem box29682_3_gram2_run : box29682_3_gram0_right.bind (run row29682Orientation.signs 7 0xb4a094a054a07190b0a590635063) = box29682_3_gram2_run0 :=
  box29682_3_gram2_run0_eq

private def box29682_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_3_gram2_run0 0 0 0 6 (143597575583768) false).map Grid.toRows)
private def box29682_3_gram2_left : Option (Grid 12) := box29682_3_gram2_leftRows.map Grid.ofRows
private theorem box29682_3_gram2_left_eq : splitChild? row29682Orientation.signs box29682_3_gram2_run0 0 0 0 6 (143597575583768) false = box29682_3_gram2_left := by decide +kernel

private def box29682_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_3_gram2_run0 0 0 0 6 (143597575583768) true).map Grid.toRows)
private def box29682_3_gram2_right : Option (Grid 12) := box29682_3_gram2_rightRows.map Grid.ofRows
private theorem box29682_3_gram2_right_eq : splitChild? row29682Orientation.signs box29682_3_gram2_run0 0 0 0 6 (143597575583768) true = box29682_3_gram2_right := by decide +kernel

private theorem box29682_3_gram3_run : box29682_3_gram2_left.bind (run row29682Orientation.signs 0 0x0) = box29682_3_gram2_left :=
  run_from_zero row29682Orientation.signs 0 box29682_3_gram2_left

private def box29682_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_3_gram2_left 0 0 0 6 (125098540915778) false).map Grid.toRows)
private def box29682_3_gram3_left : Option (Grid 12) := box29682_3_gram3_leftRows.map Grid.ofRows
private theorem box29682_3_gram3_left_eq : splitChild? row29682Orientation.signs box29682_3_gram2_left 0 0 0 6 (125098540915778) false = box29682_3_gram3_left := by decide +kernel

private def box29682_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_3_gram2_left 0 0 0 6 (125098540915778) true).map Grid.toRows)
private def box29682_3_gram3_right : Option (Grid 12) := box29682_3_gram3_rightRows.map Grid.ofRows
private theorem box29682_3_gram3_right_eq : splitChild? row29682Orientation.signs box29682_3_gram2_left 0 0 0 6 (125098540915778) true = box29682_3_gram3_right := by decide +kernel

private def box29682_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_3_gram3_left.bind (run row29682Orientation.signs 21 0x607470647062405176a064a054a0a470764070bab0a540a550a4b784a063649150616451872121606130))).map Grid.toRows)
private def box29682_3_gram4_run0 : Option (Grid 12) := box29682_3_gram4_run0Rows.map Grid.ofRows
private theorem box29682_3_gram4_run0_eq : (box29682_3_gram3_left.bind (run row29682Orientation.signs 21 0x607470647062405176a064a054a0a470764070bab0a540a550a4b784a063649150616451872121606130)) = box29682_3_gram4_run0 := by decide +kernel

private theorem box29682_3_gram4_run : box29682_3_gram3_left.bind (run row29682Orientation.signs 21 0x607470647062405176a064a054a0a470764070bab0a540a550a4b784a063649150616451872121606130) = box29682_3_gram4_run0 :=
  box29682_3_gram4_run0_eq

def box29682_3_gram4 : Tree 12 := .close 21 0x607470647062405176a064a054a0a470764070bab0a540a550a4b784a063649150616451872121606130
private theorem box29682_3_gram4_checked : box29682_3_gram4.checkToFrom row29682Orientation.signs (fun _ => false) box29682_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box29682_3_gram4_run (by decide +kernel)

private def box29682_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_3_gram3_right.bind (run row29682Orientation.signs 13 0xb0a7b0a4b7848721b4a0b7907190a470b0a590635063706276a0))).map Grid.toRows)
private def box29682_3_gram5_run0 : Option (Grid 12) := box29682_3_gram5_run0Rows.map Grid.ofRows
private theorem box29682_3_gram5_run0_eq : (box29682_3_gram3_right.bind (run row29682Orientation.signs 13 0xb0a7b0a4b7848721b4a0b7907190a470b0a590635063706276a0)) = box29682_3_gram5_run0 := by decide +kernel

private theorem box29682_3_gram5_run : box29682_3_gram3_right.bind (run row29682Orientation.signs 13 0xb0a7b0a4b7848721b4a0b7907190a470b0a590635063706276a0) = box29682_3_gram5_run0 :=
  box29682_3_gram5_run0_eq

def box29682_3_gram5 : Tree 12 := .close 13 0xb0a7b0a4b7848721b4a0b7907190a470b0a590635063706276a0
private theorem box29682_3_gram5_checked : box29682_3_gram5.checkToFrom row29682Orientation.signs (fun _ => false) box29682_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box29682_3_gram5_run (by decide +kernel)

def box29682_3_gram3 : Tree 12 := .split 0 0x0 0 6 (125098540915778) box29682_3_gram4 box29682_3_gram5
private theorem box29682_3_gram3_checked : box29682_3_gram3.checkToFrom row29682Orientation.signs (fun _ => false) box29682_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box29682_3_gram3_run box29682_3_gram3_left_eq box29682_3_gram3_right_eq box29682_3_gram4_checked box29682_3_gram5_checked

private def box29682_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_3_gram2_right.bind (run row29682Orientation.signs 1 0x6130))).map Grid.toRows)
private def box29682_3_gram6_run0 : Option (Grid 12) := box29682_3_gram6_run0Rows.map Grid.ofRows
private theorem box29682_3_gram6_run0_eq : (box29682_3_gram2_right.bind (run row29682Orientation.signs 1 0x6130)) = box29682_3_gram6_run0 := by decide +kernel

private theorem box29682_3_gram6_run : box29682_3_gram2_right.bind (run row29682Orientation.signs 1 0x6130) = box29682_3_gram6_run0 :=
  box29682_3_gram6_run0_eq

def box29682_3_gram6 : Tree 12 := .close 1 0x6130
private theorem box29682_3_gram6_checked : box29682_3_gram6.checkToFrom row29682Orientation.signs (fun _ => false) box29682_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box29682_3_gram6_run (by decide +kernel)

def box29682_3_gram2 : Tree 12 := .split 7 0xb4a094a054a07190b0a590635063 0 6 (143597575583768) box29682_3_gram3 box29682_3_gram6
private theorem box29682_3_gram2_checked : box29682_3_gram2.checkToFrom row29682Orientation.signs (fun _ => false) box29682_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box29682_3_gram2_run box29682_3_gram2_left_eq box29682_3_gram2_right_eq box29682_3_gram3_checked box29682_3_gram6_checked

def box29682_3_gram0 : Tree 12 := .split 7 0xa5969563b7a994a795a3b092a470 0 6 (106599506247789) box29682_3_gram1 box29682_3_gram2
private theorem box29682_3_gram0_checked : box29682_3_gram0.checkToFrom row29682Orientation.signs (fun _ => false) box29682_3_start = true :=
  Tree.checkToFrom_split_eq box29682_3_gram0_run box29682_3_gram0_left_eq box29682_3_gram0_right_eq box29682_3_gram1_checked box29682_3_gram2_checked

def box29682_3 : CoherenceTree 12 := .box box29682_3_gram0

theorem box29682_3_checked : box29682_3.withAngles row29682Pattern row29682Orientation.signs row29682Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29682Pattern) (s := row29682Orientation.signs) (cuts := row29682Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box29682_3_gram0)
    box29682_3_start_eq box29682_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
