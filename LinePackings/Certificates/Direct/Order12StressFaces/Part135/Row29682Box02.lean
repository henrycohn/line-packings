module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29682 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29682_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29682Pattern row29682Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box29682_2_start : Option (Grid 12) := box29682_2_startRows.map Grid.ofRows
private theorem box29682_2_start_eq : (some (angleStart row29682Pattern row29682Cuts (205265626766245, 205635062673177))) = box29682_2_start := by decide +kernel

private def box29682_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_2_start.bind (run row29682Orientation.signs 16 0xb4a5b7a054a0b0a550a4a5969563b4a0b7a9b0a550a495a3a563b09254a0a470))).map Grid.toRows)
private def box29682_2_gram0_run0 : Option (Grid 12) := box29682_2_gram0_run0Rows.map Grid.ofRows
private theorem box29682_2_gram0_run0_eq : (box29682_2_start.bind (run row29682Orientation.signs 16 0xb4a5b7a054a0b0a550a4a5969563b4a0b7a9b0a550a495a3a563b09254a0a470)) = box29682_2_gram0_run0 := by decide +kernel

private theorem box29682_2_gram0_run : box29682_2_start.bind (run row29682Orientation.signs 16 0xb4a5b7a054a0b0a550a4a5969563b4a0b7a9b0a550a495a3a563b09254a0a470) = box29682_2_gram0_run0 :=
  box29682_2_gram0_run0_eq

private def box29682_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_2_gram0_run0 0 0 0 6 (106806375193426) false).map Grid.toRows)
private def box29682_2_gram0_left : Option (Grid 12) := box29682_2_gram0_leftRows.map Grid.ofRows
private theorem box29682_2_gram0_left_eq : splitChild? row29682Orientation.signs box29682_2_gram0_run0 0 0 0 6 (106806375193426) false = box29682_2_gram0_left := by decide +kernel

private def box29682_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_2_gram0_run0 0 0 0 6 (106806375193426) true).map Grid.toRows)
private def box29682_2_gram0_right : Option (Grid 12) := box29682_2_gram0_rightRows.map Grid.ofRows
private theorem box29682_2_gram0_right_eq : splitChild? row29682Orientation.signs box29682_2_gram0_run0 0 0 0 6 (106806375193426) true = box29682_2_gram0_right := by decide +kernel

private def box29682_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_2_gram0_left.bind (run row29682Orientation.signs 10 0xb0a7b0a5b0a450a4b784a4708760a063607276a0))).map Grid.toRows)
private def box29682_2_gram1_run0 : Option (Grid 12) := box29682_2_gram1_run0Rows.map Grid.ofRows
private theorem box29682_2_gram1_run0_eq : (box29682_2_gram0_left.bind (run row29682Orientation.signs 10 0xb0a7b0a5b0a450a4b784a4708760a063607276a0)) = box29682_2_gram1_run0 := by decide +kernel

private theorem box29682_2_gram1_run : box29682_2_gram0_left.bind (run row29682Orientation.signs 10 0xb0a7b0a5b0a450a4b784a4708760a063607276a0) = box29682_2_gram1_run0 :=
  box29682_2_gram1_run0_eq

def box29682_2_gram1 : Tree 12 := .close 10 0xb0a7b0a5b0a450a4b784a4708760a063607276a0
private theorem box29682_2_gram1_checked : box29682_2_gram1.checkToFrom row29682Orientation.signs (fun _ => false) box29682_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box29682_2_gram1_run (by decide +kernel)

private def box29682_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_2_gram0_right.bind (run row29682Orientation.signs 2 0x71909063))).map Grid.toRows)
private def box29682_2_gram2_run0 : Option (Grid 12) := box29682_2_gram2_run0Rows.map Grid.ofRows
private theorem box29682_2_gram2_run0_eq : (box29682_2_gram0_right.bind (run row29682Orientation.signs 2 0x71909063)) = box29682_2_gram2_run0 := by decide +kernel

private theorem box29682_2_gram2_run : box29682_2_gram0_right.bind (run row29682Orientation.signs 2 0x71909063) = box29682_2_gram2_run0 :=
  box29682_2_gram2_run0_eq

private def box29682_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_2_gram2_run0 0 0 0 6 (144569539554062) false).map Grid.toRows)
private def box29682_2_gram2_left : Option (Grid 12) := box29682_2_gram2_leftRows.map Grid.ofRows
private theorem box29682_2_gram2_left_eq : splitChild? row29682Orientation.signs box29682_2_gram2_run0 0 0 0 6 (144569539554062) false = box29682_2_gram2_left := by decide +kernel

private def box29682_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_2_gram2_run0 0 0 0 6 (144569539554062) true).map Grid.toRows)
private def box29682_2_gram2_right : Option (Grid 12) := box29682_2_gram2_rightRows.map Grid.ofRows
private theorem box29682_2_gram2_right_eq : splitChild? row29682Orientation.signs box29682_2_gram2_run0 0 0 0 6 (144569539554062) true = box29682_2_gram2_right := by decide +kernel

private theorem box29682_2_gram3_run : box29682_2_gram2_left.bind (run row29682Orientation.signs 0 0x0) = box29682_2_gram2_left :=
  run_from_zero row29682Orientation.signs 0 box29682_2_gram2_left

private def box29682_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_2_gram2_left 0 0 0 6 (125687957373744) false).map Grid.toRows)
private def box29682_2_gram3_left : Option (Grid 12) := box29682_2_gram3_leftRows.map Grid.ofRows
private theorem box29682_2_gram3_left_eq : splitChild? row29682Orientation.signs box29682_2_gram2_left 0 0 0 6 (125687957373744) false = box29682_2_gram3_left := by decide +kernel

private def box29682_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_2_gram2_left 0 0 0 6 (125687957373744) true).map Grid.toRows)
private def box29682_2_gram3_right : Option (Grid 12) := box29682_2_gram3_rightRows.map Grid.ofRows
private theorem box29682_2_gram3_right_eq : splitChild? row29682Orientation.signs box29682_2_gram2_left 0 0 0 6 (125687957373744) true = box29682_2_gram3_right := by decide +kernel

private def box29682_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_2_gram3_left.bind (run row29682Orientation.signs 14 0x10a9a0b790b7b0a790a6b0a550a4b784a163a0635061872121606130))).map Grid.toRows)
private def box29682_2_gram4_run0 : Option (Grid 12) := box29682_2_gram4_run0Rows.map Grid.ofRows
private theorem box29682_2_gram4_run0_eq : (box29682_2_gram3_left.bind (run row29682Orientation.signs 14 0x10a9a0b790b7b0a790a6b0a550a4b784a163a0635061872121606130)) = box29682_2_gram4_run0 := by decide +kernel

private theorem box29682_2_gram4_run : box29682_2_gram3_left.bind (run row29682Orientation.signs 14 0x10a9a0b790b7b0a790a6b0a550a4b784a163a0635061872121606130) = box29682_2_gram4_run0 :=
  box29682_2_gram4_run0_eq

def box29682_2_gram4 : Tree 12 := .close 14 0x10a9a0b790b7b0a790a6b0a550a4b784a163a0635061872121606130
private theorem box29682_2_gram4_checked : box29682_2_gram4.checkToFrom row29682Orientation.signs (fun _ => false) box29682_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box29682_2_gram4_run (by decide +kernel)

private def box29682_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_2_gram3_right.bind (run row29682Orientation.signs 12 0xb0a7b0a4b7848721b4a07190a470b0a590635063706276a0))).map Grid.toRows)
private def box29682_2_gram5_run0 : Option (Grid 12) := box29682_2_gram5_run0Rows.map Grid.ofRows
private theorem box29682_2_gram5_run0_eq : (box29682_2_gram3_right.bind (run row29682Orientation.signs 12 0xb0a7b0a4b7848721b4a07190a470b0a590635063706276a0)) = box29682_2_gram5_run0 := by decide +kernel

private theorem box29682_2_gram5_run : box29682_2_gram3_right.bind (run row29682Orientation.signs 12 0xb0a7b0a4b7848721b4a07190a470b0a590635063706276a0) = box29682_2_gram5_run0 :=
  box29682_2_gram5_run0_eq

def box29682_2_gram5 : Tree 12 := .close 12 0xb0a7b0a4b7848721b4a07190a470b0a590635063706276a0
private theorem box29682_2_gram5_checked : box29682_2_gram5.checkToFrom row29682Orientation.signs (fun _ => false) box29682_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box29682_2_gram5_run (by decide +kernel)

def box29682_2_gram3 : Tree 12 := .split 0 0x0 0 6 (125687957373744) box29682_2_gram4 box29682_2_gram5
private theorem box29682_2_gram3_checked : box29682_2_gram3.checkToFrom row29682Orientation.signs (fun _ => false) box29682_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box29682_2_gram3_run box29682_2_gram3_left_eq box29682_2_gram3_right_eq box29682_2_gram4_checked box29682_2_gram5_checked

private def box29682_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_2_gram2_right.bind (run row29682Orientation.signs 1 0x6130))).map Grid.toRows)
private def box29682_2_gram6_run0 : Option (Grid 12) := box29682_2_gram6_run0Rows.map Grid.ofRows
private theorem box29682_2_gram6_run0_eq : (box29682_2_gram2_right.bind (run row29682Orientation.signs 1 0x6130)) = box29682_2_gram6_run0 := by decide +kernel

private theorem box29682_2_gram6_run : box29682_2_gram2_right.bind (run row29682Orientation.signs 1 0x6130) = box29682_2_gram6_run0 :=
  box29682_2_gram6_run0_eq

def box29682_2_gram6 : Tree 12 := .close 1 0x6130
private theorem box29682_2_gram6_checked : box29682_2_gram6.checkToFrom row29682Orientation.signs (fun _ => false) box29682_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box29682_2_gram6_run (by decide +kernel)

def box29682_2_gram2 : Tree 12 := .split 2 0x71909063 0 6 (144569539554062) box29682_2_gram3 box29682_2_gram6
private theorem box29682_2_gram2_checked : box29682_2_gram2.checkToFrom row29682Orientation.signs (fun _ => false) box29682_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box29682_2_gram2_run box29682_2_gram2_left_eq box29682_2_gram2_right_eq box29682_2_gram3_checked box29682_2_gram6_checked

def box29682_2_gram0 : Tree 12 := .split 16 0xb4a5b7a054a0b0a550a4a5969563b4a0b7a9b0a550a495a3a563b09254a0a470 0 6 (106806375193426) box29682_2_gram1 box29682_2_gram2
private theorem box29682_2_gram0_checked : box29682_2_gram0.checkToFrom row29682Orientation.signs (fun _ => false) box29682_2_start = true :=
  Tree.checkToFrom_split_eq box29682_2_gram0_run box29682_2_gram0_left_eq box29682_2_gram0_right_eq box29682_2_gram1_checked box29682_2_gram2_checked

def box29682_2 : CoherenceTree 12 := .box box29682_2_gram0

theorem box29682_2_checked : box29682_2.withAngles row29682Pattern row29682Orientation.signs row29682Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29682Pattern) (s := row29682Orientation.signs) (cuts := row29682Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box29682_2_gram0)
    box29682_2_start_eq box29682_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
