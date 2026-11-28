module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29682 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29682_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29682Pattern row29682Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box29682_4_start : Option (Grid 12) := box29682_4_startRows.map Grid.ofRows
private theorem box29682_4_start_eq : (some (angleStart row29682Pattern row29682Cuts (206004498580110, 206373934487043))) = box29682_4_start := by decide +kernel

private def box29682_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_4_start.bind (run row29682Orientation.signs 9 0xa596b6a59563b7a994a795a35263b092a470))).map Grid.toRows)
private def box29682_4_gram0_run0 : Option (Grid 12) := box29682_4_gram0_run0Rows.map Grid.ofRows
private theorem box29682_4_gram0_run0_eq : (box29682_4_start.bind (run row29682Orientation.signs 9 0xa596b6a59563b7a994a795a35263b092a470)) = box29682_4_gram0_run0 := by decide +kernel

private theorem box29682_4_gram0_run : box29682_4_start.bind (run row29682Orientation.signs 9 0xa596b6a59563b7a994a795a35263b092a470) = box29682_4_gram0_run0 :=
  box29682_4_gram0_run0_eq

private def box29682_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_4_gram0_run0 0 0 0 6 (106389930001133) false).map Grid.toRows)
private def box29682_4_gram0_left : Option (Grid 12) := box29682_4_gram0_leftRows.map Grid.ofRows
private theorem box29682_4_gram0_left_eq : splitChild? row29682Orientation.signs box29682_4_gram0_run0 0 0 0 6 (106389930001133) false = box29682_4_gram0_left := by decide +kernel

private def box29682_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_4_gram0_run0 0 0 0 6 (106389930001133) true).map Grid.toRows)
private def box29682_4_gram0_right : Option (Grid 12) := box29682_4_gram0_rightRows.map Grid.ofRows
private theorem box29682_4_gram0_right_eq : splitChild? row29682Orientation.signs box29682_4_gram0_run0 0 0 0 6 (106389930001133) true = box29682_4_gram0_right := by decide +kernel

private def box29682_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_4_gram0_left.bind (run row29682Orientation.signs 26 0xb0a7b0a5b0a450a4b784b7a0b4a0a470b0a550a4a0636072706276a0a4708760a0636072706276a0a063607276a0a063607276a0))).map Grid.toRows)
private def box29682_4_gram1_run0 : Option (Grid 12) := box29682_4_gram1_run0Rows.map Grid.ofRows
private theorem box29682_4_gram1_run0_eq : (box29682_4_gram0_left.bind (run row29682Orientation.signs 26 0xb0a7b0a5b0a450a4b784b7a0b4a0a470b0a550a4a0636072706276a0a4708760a0636072706276a0a063607276a0a063607276a0)) = box29682_4_gram1_run0 := by decide +kernel

private theorem box29682_4_gram1_run : box29682_4_gram0_left.bind (run row29682Orientation.signs 26 0xb0a7b0a5b0a450a4b784b7a0b4a0a470b0a550a4a0636072706276a0a4708760a0636072706276a0a063607276a0a063607276a0) = box29682_4_gram1_run0 :=
  box29682_4_gram1_run0_eq

def box29682_4_gram1 : Tree 12 := .close 26 0xb0a7b0a5b0a450a4b784b7a0b4a0a470b0a550a4a0636072706276a0a4708760a0636072706276a0a063607276a0a063607276a0
private theorem box29682_4_gram1_checked : box29682_4_gram1.checkToFrom row29682Orientation.signs (fun _ => false) box29682_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box29682_4_gram1_run (by decide +kernel)

private def box29682_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_4_gram0_right.bind (run row29682Orientation.signs 11 0xb78481748721b4a054a0a19071909470b0a590635063))).map Grid.toRows)
private def box29682_4_gram2_run0 : Option (Grid 12) := box29682_4_gram2_run0Rows.map Grid.ofRows
private theorem box29682_4_gram2_run0_eq : (box29682_4_gram0_right.bind (run row29682Orientation.signs 11 0xb78481748721b4a054a0a19071909470b0a590635063)) = box29682_4_gram2_run0 := by decide +kernel

private theorem box29682_4_gram2_run : box29682_4_gram0_right.bind (run row29682Orientation.signs 11 0xb78481748721b4a054a0a19071909470b0a590635063) = box29682_4_gram2_run0 :=
  box29682_4_gram2_run0_eq

private def box29682_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_4_gram2_run0 0 0 0 6 (142617138022446) false).map Grid.toRows)
private def box29682_4_gram2_left : Option (Grid 12) := box29682_4_gram2_leftRows.map Grid.ofRows
private theorem box29682_4_gram2_left_eq : splitChild? row29682Orientation.signs box29682_4_gram2_run0 0 0 0 6 (142617138022446) false = box29682_4_gram2_left := by decide +kernel

private def box29682_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_4_gram2_run0 0 0 0 6 (142617138022446) true).map Grid.toRows)
private def box29682_4_gram2_right : Option (Grid 12) := box29682_4_gram2_rightRows.map Grid.ofRows
private theorem box29682_4_gram2_right_eq : splitChild? row29682Orientation.signs box29682_4_gram2_run0 0 0 0 6 (142617138022446) true = box29682_4_gram2_right := by decide +kernel

private theorem box29682_4_gram3_run : box29682_4_gram2_left.bind (run row29682Orientation.signs 0 0x0) = box29682_4_gram2_left :=
  run_from_zero row29682Orientation.signs 0 box29682_4_gram2_left

private def box29682_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_4_gram2_left 0 0 0 6 (124503534011789) false).map Grid.toRows)
private def box29682_4_gram3_left : Option (Grid 12) := box29682_4_gram3_leftRows.map Grid.ofRows
private theorem box29682_4_gram3_left_eq : splitChild? row29682Orientation.signs box29682_4_gram2_left 0 0 0 6 (124503534011789) false = box29682_4_gram3_left := by decide +kernel

private def box29682_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_4_gram2_left 0 0 0 6 (124503534011789) true).map Grid.toRows)
private def box29682_4_gram3_right : Option (Grid 12) := box29682_4_gram3_rightRows.map Grid.ofRows
private theorem box29682_4_gram3_right_eq : splitChild? row29682Orientation.signs box29682_4_gram2_left 0 0 0 6 (124503534011789) true = box29682_4_gram3_right := by decide +kernel

private def box29682_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_4_gram3_left.bind (run row29682Orientation.signs 32 0xa7b575b4ba84b784a872a8b18791a541a821b7a097a075a0b4a054a0a190a470a260a450a25090a6b1a5b0a5b165816491a3a163a063719264919861526150616451754121606130))).map Grid.toRows)
private def box29682_4_gram4_run0 : Option (Grid 12) := box29682_4_gram4_run0Rows.map Grid.ofRows
private theorem box29682_4_gram4_run0_eq : (box29682_4_gram3_left.bind (run row29682Orientation.signs 32 0xa7b575b4ba84b784a872a8b18791a541a821b7a097a075a0b4a054a0a190a470a260a450a25090a6b1a5b0a5b165816491a3a163a063719264919861526150616451754121606130)) = box29682_4_gram4_run0 := by decide +kernel

private def box29682_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_4_gram4_run0.bind (run row29682Orientation.signs 4 0xa7b575b4ba84b784))).map Grid.toRows)
private def box29682_4_gram4_run32 : Option (Grid 12) := box29682_4_gram4_run32Rows.map Grid.ofRows
private theorem box29682_4_gram4_run32_eq : (box29682_4_gram4_run0.bind (run row29682Orientation.signs 4 0xa7b575b4ba84b784)) = box29682_4_gram4_run32 := by decide +kernel

private theorem box29682_4_gram4_run : box29682_4_gram3_left.bind (run row29682Orientation.signs 36 0xa7b575b4ba84b784a872a8b18791a541a821b7a097a075a0b4a054a0a190a470a260a450a25090a6b1a5b0a5b165816491a3a163a063719264919861526150616451754121606130) = box29682_4_gram4_run32 :=
  run_from_eq row29682Orientation.signs 32 4 0xa7b575b4ba84b784a872a8b18791a541a821b7a097a075a0b4a054a0a190a470a260a450a25090a6b1a5b0a5b165816491a3a163a063719264919861526150616451754121606130 box29682_4_gram4_run0_eq (box29682_4_gram4_run32_eq)

def box29682_4_gram4 : Tree 12 := .close 36 0xa7b575b4ba84b784a872a8b18791a541a821b7a097a075a0b4a054a0a190a470a260a450a25090a6b1a5b0a5b165816491a3a163a063719264919861526150616451754121606130
private theorem box29682_4_gram4_checked : box29682_4_gram4.checkToFrom row29682Orientation.signs (fun _ => false) box29682_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box29682_4_gram4_run (by decide +kernel)

private def box29682_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_4_gram3_right.bind (run row29682Orientation.signs 15 0xb0a7b097b0a4b784b0748721b4a0b7907190a470b0a590635063706276a0))).map Grid.toRows)
private def box29682_4_gram5_run0 : Option (Grid 12) := box29682_4_gram5_run0Rows.map Grid.ofRows
private theorem box29682_4_gram5_run0_eq : (box29682_4_gram3_right.bind (run row29682Orientation.signs 15 0xb0a7b097b0a4b784b0748721b4a0b7907190a470b0a590635063706276a0)) = box29682_4_gram5_run0 := by decide +kernel

private theorem box29682_4_gram5_run : box29682_4_gram3_right.bind (run row29682Orientation.signs 15 0xb0a7b097b0a4b784b0748721b4a0b7907190a470b0a590635063706276a0) = box29682_4_gram5_run0 :=
  box29682_4_gram5_run0_eq

def box29682_4_gram5 : Tree 12 := .close 15 0xb0a7b097b0a4b784b0748721b4a0b7907190a470b0a590635063706276a0
private theorem box29682_4_gram5_checked : box29682_4_gram5.checkToFrom row29682Orientation.signs (fun _ => false) box29682_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box29682_4_gram5_run (by decide +kernel)

def box29682_4_gram3 : Tree 12 := .split 0 0x0 0 6 (124503534011789) box29682_4_gram4 box29682_4_gram5
private theorem box29682_4_gram3_checked : box29682_4_gram3.checkToFrom row29682Orientation.signs (fun _ => false) box29682_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box29682_4_gram3_run box29682_4_gram3_left_eq box29682_4_gram3_right_eq box29682_4_gram4_checked box29682_4_gram5_checked

private def box29682_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_4_gram2_right.bind (run row29682Orientation.signs 1 0x6130))).map Grid.toRows)
private def box29682_4_gram6_run0 : Option (Grid 12) := box29682_4_gram6_run0Rows.map Grid.ofRows
private theorem box29682_4_gram6_run0_eq : (box29682_4_gram2_right.bind (run row29682Orientation.signs 1 0x6130)) = box29682_4_gram6_run0 := by decide +kernel

private theorem box29682_4_gram6_run : box29682_4_gram2_right.bind (run row29682Orientation.signs 1 0x6130) = box29682_4_gram6_run0 :=
  box29682_4_gram6_run0_eq

def box29682_4_gram6 : Tree 12 := .close 1 0x6130
private theorem box29682_4_gram6_checked : box29682_4_gram6.checkToFrom row29682Orientation.signs (fun _ => false) box29682_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box29682_4_gram6_run (by decide +kernel)

def box29682_4_gram2 : Tree 12 := .split 11 0xb78481748721b4a054a0a19071909470b0a590635063 0 6 (142617138022446) box29682_4_gram3 box29682_4_gram6
private theorem box29682_4_gram2_checked : box29682_4_gram2.checkToFrom row29682Orientation.signs (fun _ => false) box29682_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box29682_4_gram2_run box29682_4_gram2_left_eq box29682_4_gram2_right_eq box29682_4_gram3_checked box29682_4_gram6_checked

def box29682_4_gram0 : Tree 12 := .split 9 0xa596b6a59563b7a994a795a35263b092a470 0 6 (106389930001133) box29682_4_gram1 box29682_4_gram2
private theorem box29682_4_gram0_checked : box29682_4_gram0.checkToFrom row29682Orientation.signs (fun _ => false) box29682_4_start = true :=
  Tree.checkToFrom_split_eq box29682_4_gram0_run box29682_4_gram0_left_eq box29682_4_gram0_right_eq box29682_4_gram1_checked box29682_4_gram2_checked

def box29682_4 : CoherenceTree 12 := .box box29682_4_gram0

theorem box29682_4_checked : box29682_4.withAngles row29682Pattern row29682Orientation.signs row29682Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29682Pattern) (s := row29682Orientation.signs) (cuts := row29682Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box29682_4_gram0)
    box29682_4_start_eq box29682_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
