module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box12.Bounds

/-! # Gram checks for row 27704 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27704_12_gram60_run : box27704_12_gram0_right.bind (run row27704Orientation.signs 0 0x0) = box27704_12_gram0_right :=
  run_from_zero row27704Orientation.signs 0 box27704_12_gram0_right

private def box27704_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram0_right 0 0 2 3 (90789704913072) false).map Grid.toRows)
private def box27704_12_gram60_left : Option (Grid 12) := box27704_12_gram60_leftRows.map Grid.ofRows
private theorem box27704_12_gram60_left_eq : splitChild? row27704Orientation.signs box27704_12_gram0_right 0 0 2 3 (90789704913072) false = box27704_12_gram60_left := by decide +kernel

private def box27704_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram0_right 0 0 2 3 (90789704913072) true).map Grid.toRows)
private def box27704_12_gram60_right : Option (Grid 12) := box27704_12_gram60_rightRows.map Grid.ofRows
private theorem box27704_12_gram60_right_eq : splitChild? row27704Orientation.signs box27704_12_gram0_right 0 0 2 3 (90789704913072) true = box27704_12_gram60_right := by decide +kernel

private theorem box27704_12_gram61_run : box27704_12_gram60_left.bind (run row27704Orientation.signs 0 0x0) = box27704_12_gram60_left :=
  run_from_zero row27704Orientation.signs 0 box27704_12_gram60_left

private def box27704_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram60_left 0 0 0 8 (164106066822922) false).map Grid.toRows)
private def box27704_12_gram61_left : Option (Grid 12) := box27704_12_gram61_leftRows.map Grid.ofRows
private theorem box27704_12_gram61_left_eq : splitChild? row27704Orientation.signs box27704_12_gram60_left 0 0 0 8 (164106066822922) false = box27704_12_gram61_left := by decide +kernel

private def box27704_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram60_left 0 0 0 8 (164106066822922) true).map Grid.toRows)
private def box27704_12_gram61_right : Option (Grid 12) := box27704_12_gram61_rightRows.map Grid.ofRows
private theorem box27704_12_gram61_right_eq : splitChild? row27704Orientation.signs box27704_12_gram60_left 0 0 0 8 (164106066822922) true = box27704_12_gram61_right := by decide +kernel

private def box27704_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram61_left.bind (run row27704Orientation.signs 2 0xa0839083))).map Grid.toRows)
private def box27704_12_gram62_run0 : Option (Grid 12) := box27704_12_gram62_run0Rows.map Grid.ofRows
private theorem box27704_12_gram62_run0_eq : (box27704_12_gram61_left.bind (run row27704Orientation.signs 2 0xa0839083)) = box27704_12_gram62_run0 := by decide +kernel

private theorem box27704_12_gram62_run : box27704_12_gram61_left.bind (run row27704Orientation.signs 2 0xa0839083) = box27704_12_gram62_run0 :=
  box27704_12_gram62_run0_eq

private def box27704_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram62_run0 0 0 2 3 (58688933198765) false).map Grid.toRows)
private def box27704_12_gram62_left : Option (Grid 12) := box27704_12_gram62_leftRows.map Grid.ofRows
private theorem box27704_12_gram62_left_eq : splitChild? row27704Orientation.signs box27704_12_gram62_run0 0 0 2 3 (58688933198765) false = box27704_12_gram62_left := by decide +kernel

private def box27704_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram62_run0 0 0 2 3 (58688933198765) true).map Grid.toRows)
private def box27704_12_gram62_right : Option (Grid 12) := box27704_12_gram62_rightRows.map Grid.ofRows
private theorem box27704_12_gram62_right_eq : splitChild? row27704Orientation.signs box27704_12_gram62_run0 0 0 2 3 (58688933198765) true = box27704_12_gram62_right := by decide +kernel

private def box27704_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram62_left.bind (run row27704Orientation.signs 3 0xb132b2632130))).map Grid.toRows)
private def box27704_12_gram63_run0 : Option (Grid 12) := box27704_12_gram63_run0Rows.map Grid.ofRows
private theorem box27704_12_gram63_run0_eq : (box27704_12_gram62_left.bind (run row27704Orientation.signs 3 0xb132b2632130)) = box27704_12_gram63_run0 := by decide +kernel

private theorem box27704_12_gram63_run : box27704_12_gram62_left.bind (run row27704Orientation.signs 3 0xb132b2632130) = box27704_12_gram63_run0 :=
  box27704_12_gram63_run0_eq

private def box27704_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram63_run0 0 0 0 8 (141863825270063) false).map Grid.toRows)
private def box27704_12_gram63_left : Option (Grid 12) := box27704_12_gram63_leftRows.map Grid.ofRows
private theorem box27704_12_gram63_left_eq : splitChild? row27704Orientation.signs box27704_12_gram63_run0 0 0 0 8 (141863825270063) false = box27704_12_gram63_left := by decide +kernel

private def box27704_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram63_run0 0 0 0 8 (141863825270063) true).map Grid.toRows)
private def box27704_12_gram63_right : Option (Grid 12) := box27704_12_gram63_rightRows.map Grid.ofRows
private theorem box27704_12_gram63_right_eq : splitChild? row27704Orientation.signs box27704_12_gram63_run0 0 0 0 8 (141863825270063) true = box27704_12_gram63_right := by decide +kernel

private def box27704_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram63_left.bind (run row27704Orientation.signs 2 0x43808130))).map Grid.toRows)
private def box27704_12_gram64_run0 : Option (Grid 12) := box27704_12_gram64_run0Rows.map Grid.ofRows
private theorem box27704_12_gram64_run0_eq : (box27704_12_gram63_left.bind (run row27704Orientation.signs 2 0x43808130)) = box27704_12_gram64_run0 := by decide +kernel

private theorem box27704_12_gram64_run : box27704_12_gram63_left.bind (run row27704Orientation.signs 2 0x43808130) = box27704_12_gram64_run0 :=
  box27704_12_gram64_run0_eq

private def box27704_12_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram64_run0 0 0 2 3 (42638547341611) false).map Grid.toRows)
private def box27704_12_gram64_left : Option (Grid 12) := box27704_12_gram64_leftRows.map Grid.ofRows
private theorem box27704_12_gram64_left_eq : splitChild? row27704Orientation.signs box27704_12_gram64_run0 0 0 2 3 (42638547341611) false = box27704_12_gram64_left := by decide +kernel

private def box27704_12_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram64_run0 0 0 2 3 (42638547341611) true).map Grid.toRows)
private def box27704_12_gram64_right : Option (Grid 12) := box27704_12_gram64_rightRows.map Grid.ofRows
private theorem box27704_12_gram64_right_eq : splitChild? row27704Orientation.signs box27704_12_gram64_run0 0 0 2 3 (42638547341611) true = box27704_12_gram64_right := by decide +kernel

private def box27704_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram64_left.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130))).map Grid.toRows)
private def box27704_12_gram65_run0 : Option (Grid 12) := box27704_12_gram65_run0Rows.map Grid.ofRows
private theorem box27704_12_gram65_run0_eq : (box27704_12_gram64_left.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130)) = box27704_12_gram65_run0 := by decide +kernel

private theorem box27704_12_gram65_run : box27704_12_gram64_left.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130) = box27704_12_gram65_run0 :=
  box27704_12_gram65_run0_eq

private def box27704_12_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram65_run0 0 0 0 8 (130742704493633) false).map Grid.toRows)
private def box27704_12_gram65_left : Option (Grid 12) := box27704_12_gram65_leftRows.map Grid.ofRows
private theorem box27704_12_gram65_left_eq : splitChild? row27704Orientation.signs box27704_12_gram65_run0 0 0 0 8 (130742704493633) false = box27704_12_gram65_left := by decide +kernel

private def box27704_12_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram65_run0 0 0 0 8 (130742704493633) true).map Grid.toRows)
private def box27704_12_gram65_right : Option (Grid 12) := box27704_12_gram65_rightRows.map Grid.ofRows
private theorem box27704_12_gram65_right_eq : splitChild? row27704Orientation.signs box27704_12_gram65_run0 0 0 0 8 (130742704493633) true = box27704_12_gram65_right := by decide +kernel

private def box27704_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram65_left.bind (run row27704Orientation.signs 10 0x8490a28770949083a48140818741438082308130))).map Grid.toRows)
private def box27704_12_gram66_run0 : Option (Grid 12) := box27704_12_gram66_run0Rows.map Grid.ofRows
private theorem box27704_12_gram66_run0_eq : (box27704_12_gram65_left.bind (run row27704Orientation.signs 10 0x8490a28770949083a48140818741438082308130)) = box27704_12_gram66_run0 := by decide +kernel

private theorem box27704_12_gram66_run : box27704_12_gram65_left.bind (run row27704Orientation.signs 10 0x8490a28770949083a48140818741438082308130) = box27704_12_gram66_run0 :=
  box27704_12_gram66_run0_eq

private def box27704_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram66_run0 0 0 2 3 (34613354413034) false).map Grid.toRows)
private def box27704_12_gram66_left : Option (Grid 12) := box27704_12_gram66_leftRows.map Grid.ofRows
private theorem box27704_12_gram66_left_eq : splitChild? row27704Orientation.signs box27704_12_gram66_run0 0 0 2 3 (34613354413034) false = box27704_12_gram66_left := by decide +kernel

private def box27704_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram66_run0 0 0 2 3 (34613354413034) true).map Grid.toRows)
private def box27704_12_gram66_right : Option (Grid 12) := box27704_12_gram66_rightRows.map Grid.ofRows
private theorem box27704_12_gram66_right_eq : splitChild? row27704Orientation.signs box27704_12_gram66_run0 0 0 2 3 (34613354413034) true = box27704_12_gram66_right := by decide +kernel

private def box27704_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram66_left.bind (run row27704Orientation.signs 20 0x52a7a287a2b5ba8552b3756385b2b382763252b685b365b3b2637692b38273829230823052307320))).map Grid.toRows)
private def box27704_12_gram67_run0 : Option (Grid 12) := box27704_12_gram67_run0Rows.map Grid.ofRows
private theorem box27704_12_gram67_run0_eq : (box27704_12_gram66_left.bind (run row27704Orientation.signs 20 0x52a7a287a2b5ba8552b3756385b2b382763252b685b365b3b2637692b38273829230823052307320)) = box27704_12_gram67_run0 := by decide +kernel

private theorem box27704_12_gram67_run : box27704_12_gram66_left.bind (run row27704Orientation.signs 20 0x52a7a287a2b5ba8552b3756385b2b382763252b685b365b3b2637692b38273829230823052307320) = box27704_12_gram67_run0 :=
  box27704_12_gram67_run0_eq

def box27704_12_gram67 : Tree 12 := .close 20 0x52a7a287a2b5ba8552b3756385b2b382763252b685b365b3b2637692b38273829230823052307320
private theorem box27704_12_gram67_checked : box27704_12_gram67.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram66_left = true :=
  Tree.checkToFrom_close_eq box27704_12_gram67_run (by decide +kernel)

private def box27704_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram66_right.bind (run row27704Orientation.signs 16 0xa472a481a28142818241824042a7a1b5a274b182a472a2814281423182302130))).map Grid.toRows)
private def box27704_12_gram68_run0 : Option (Grid 12) := box27704_12_gram68_run0Rows.map Grid.ofRows
private theorem box27704_12_gram68_run0_eq : (box27704_12_gram66_right.bind (run row27704Orientation.signs 16 0xa472a481a28142818241824042a7a1b5a274b182a472a2814281423182302130)) = box27704_12_gram68_run0 := by decide +kernel

private theorem box27704_12_gram68_run : box27704_12_gram66_right.bind (run row27704Orientation.signs 16 0xa472a481a28142818241824042a7a1b5a274b182a472a2814281423182302130) = box27704_12_gram68_run0 :=
  box27704_12_gram68_run0_eq

def box27704_12_gram68 : Tree 12 := .close 16 0xa472a481a28142818241824042a7a1b5a274b182a472a2814281423182302130
private theorem box27704_12_gram68_checked : box27704_12_gram68.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram66_right = true :=
  Tree.checkToFrom_close_eq box27704_12_gram68_run (by decide +kernel)

def box27704_12_gram66 : Tree 12 := .split 10 0x8490a28770949083a48140818741438082308130 2 3 (34613354413034) box27704_12_gram67 box27704_12_gram68
private theorem box27704_12_gram66_checked : box27704_12_gram66.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram65_left = true :=
  Tree.checkToFrom_split_eq box27704_12_gram66_run box27704_12_gram66_left_eq box27704_12_gram66_right_eq box27704_12_gram67_checked box27704_12_gram68_checked

private def box27704_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram65_right.bind (run row27704Orientation.signs 11 0x84907094408184904081849092839083a48182308130))).map Grid.toRows)
private def box27704_12_gram69_run0 : Option (Grid 12) := box27704_12_gram69_run0Rows.map Grid.ofRows
private theorem box27704_12_gram69_run0_eq : (box27704_12_gram65_right.bind (run row27704Orientation.signs 11 0x84907094408184904081849092839083a48182308130)) = box27704_12_gram69_run0 := by decide +kernel

private theorem box27704_12_gram69_run : box27704_12_gram65_right.bind (run row27704Orientation.signs 11 0x84907094408184904081849092839083a48182308130) = box27704_12_gram69_run0 :=
  box27704_12_gram69_run0_eq

private def box27704_12_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram69_run0 0 0 2 3 (34613354413034) false).map Grid.toRows)
private def box27704_12_gram69_left : Option (Grid 12) := box27704_12_gram69_leftRows.map Grid.ofRows
private theorem box27704_12_gram69_left_eq : splitChild? row27704Orientation.signs box27704_12_gram69_run0 0 0 2 3 (34613354413034) false = box27704_12_gram69_left := by decide +kernel

private def box27704_12_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram69_run0 0 0 2 3 (34613354413034) true).map Grid.toRows)
private def box27704_12_gram69_right : Option (Grid 12) := box27704_12_gram69_rightRows.map Grid.ofRows
private theorem box27704_12_gram69_right_eq : splitChild? row27704Orientation.signs box27704_12_gram69_run0 0 0 2 3 (34613354413034) true = box27704_12_gram69_right := by decide +kernel

private def box27704_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram69_left.bind (run row27704Orientation.signs 32 0x85b2857287527542753287a1548185415421824052a742a7a287a2b5a1b587a5ba8552b37563b26385b2b382b35276328532a48152b6a1b565b3b2637692b3827382b1827182428192308230523021307320))).map Grid.toRows)
private def box27704_12_gram70_run0 : Option (Grid 12) := box27704_12_gram70_run0Rows.map Grid.ofRows
private theorem box27704_12_gram70_run0_eq : (box27704_12_gram69_left.bind (run row27704Orientation.signs 32 0x85b2857287527542753287a1548185415421824052a742a7a287a2b5a1b587a5ba8552b37563b26385b2b382b35276328532a48152b6a1b565b3b2637692b3827382b1827182428192308230523021307320)) = box27704_12_gram70_run0 := by decide +kernel

private def box27704_12_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram70_run0.bind (run row27704Orientation.signs 9 0x85b2857287527542753287a1548185415421))).map Grid.toRows)
private def box27704_12_gram70_run32 : Option (Grid 12) := box27704_12_gram70_run32Rows.map Grid.ofRows
private theorem box27704_12_gram70_run32_eq : (box27704_12_gram70_run0.bind (run row27704Orientation.signs 9 0x85b2857287527542753287a1548185415421)) = box27704_12_gram70_run32 := by decide +kernel

private theorem box27704_12_gram70_run : box27704_12_gram69_left.bind (run row27704Orientation.signs 41 0x85b2857287527542753287a1548185415421824052a742a7a287a2b5a1b587a5ba8552b37563b26385b2b382b35276328532a48152b6a1b565b3b2637692b3827382b1827182428192308230523021307320) = box27704_12_gram70_run32 :=
  run_from_eq row27704Orientation.signs 32 9 0x85b2857287527542753287a1548185415421824052a742a7a287a2b5a1b587a5ba8552b37563b26385b2b382b35276328532a48152b6a1b565b3b2637692b3827382b1827182428192308230523021307320 box27704_12_gram70_run0_eq (box27704_12_gram70_run32_eq)

def box27704_12_gram70 : Tree 12 := .close 41 0x85b2857287527542753287a1548185415421824052a742a7a287a2b5a1b587a5ba8552b37563b26385b2b382b35276328532a48152b6a1b565b3b2637692b3827382b1827182428192308230523021307320
private theorem box27704_12_gram70_checked : box27704_12_gram70.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram69_left = true :=
  Tree.checkToFrom_close_eq box27704_12_gram70_run (by decide +kernel)

private def box27704_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram69_right.bind (run row27704Orientation.signs 8 0x842042a7a274a472a281428182302130))).map Grid.toRows)
private def box27704_12_gram71_run0 : Option (Grid 12) := box27704_12_gram71_run0Rows.map Grid.ofRows
private theorem box27704_12_gram71_run0_eq : (box27704_12_gram69_right.bind (run row27704Orientation.signs 8 0x842042a7a274a472a281428182302130)) = box27704_12_gram71_run0 := by decide +kernel

private theorem box27704_12_gram71_run : box27704_12_gram69_right.bind (run row27704Orientation.signs 8 0x842042a7a274a472a281428182302130) = box27704_12_gram71_run0 :=
  box27704_12_gram71_run0_eq

def box27704_12_gram71 : Tree 12 := .close 8 0x842042a7a274a472a281428182302130
private theorem box27704_12_gram71_checked : box27704_12_gram71.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram69_right = true :=
  Tree.checkToFrom_close_eq box27704_12_gram71_run (by decide +kernel)

def box27704_12_gram69 : Tree 12 := .split 11 0x84907094408184904081849092839083a48182308130 2 3 (34613354413034) box27704_12_gram70 box27704_12_gram71
private theorem box27704_12_gram69_checked : box27704_12_gram69.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram65_right = true :=
  Tree.checkToFrom_split_eq box27704_12_gram69_run box27704_12_gram69_left_eq box27704_12_gram69_right_eq box27704_12_gram70_checked box27704_12_gram71_checked

def box27704_12_gram65 : Tree 12 := .split 5 0xa1b5ba81b132b2632130 0 8 (130742704493633) box27704_12_gram66 box27704_12_gram69
private theorem box27704_12_gram65_checked : box27704_12_gram65.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram64_left = true :=
  Tree.checkToFrom_split_eq box27704_12_gram65_run box27704_12_gram65_left_eq box27704_12_gram65_right_eq box27704_12_gram66_checked box27704_12_gram69_checked

private def box27704_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram64_right.bind (run row27704Orientation.signs 9 0x42a7a481a281a1b5ba81b132423182302130))).map Grid.toRows)
private def box27704_12_gram72_run0 : Option (Grid 12) := box27704_12_gram72_run0Rows.map Grid.ofRows
private theorem box27704_12_gram72_run0_eq : (box27704_12_gram64_right.bind (run row27704Orientation.signs 9 0x42a7a481a281a1b5ba81b132423182302130)) = box27704_12_gram72_run0 := by decide +kernel

private theorem box27704_12_gram72_run : box27704_12_gram64_right.bind (run row27704Orientation.signs 9 0x42a7a481a281a1b5ba81b132423182302130) = box27704_12_gram72_run0 :=
  box27704_12_gram72_run0_eq

def box27704_12_gram72 : Tree 12 := .close 9 0x42a7a481a281a1b5ba81b132423182302130
private theorem box27704_12_gram72_checked : box27704_12_gram72.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram64_right = true :=
  Tree.checkToFrom_close_eq box27704_12_gram72_run (by decide +kernel)

def box27704_12_gram64 : Tree 12 := .split 2 0x43808130 2 3 (42638547341611) box27704_12_gram65 box27704_12_gram72
private theorem box27704_12_gram64_checked : box27704_12_gram64.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram63_left = true :=
  Tree.checkToFrom_split_eq box27704_12_gram64_run box27704_12_gram64_left_eq box27704_12_gram64_right_eq box27704_12_gram65_checked box27704_12_gram72_checked

private def box27704_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram63_right.bind (run row27704Orientation.signs 32 0xa1b5819390834391a091ba814081804184909140913081308193908380914081849091409130813081939083809140818490914091308130819390838091408184909140913081308193908380914081849091409130819390838091408184909140913081939083809140818490914091308193908380914081849091409130819390838091408184909140819340919140409191409130a08390834081849091808130))).map Grid.toRows)
private def box27704_12_gram73_run0 : Option (Grid 12) := box27704_12_gram73_run0Rows.map Grid.ofRows
private theorem box27704_12_gram73_run0_eq : (box27704_12_gram63_right.bind (run row27704Orientation.signs 32 0xa1b5819390834391a091ba814081804184909140913081308193908380914081849091409130813081939083809140818490914091308130819390838091408184909140913081308193908380914081849091409130819390838091408184909140913081939083809140818490914091308193908380914081849091409130819390838091408184909140819340919140409191409130a08390834081849091808130)) = box27704_12_gram73_run0 := by decide +kernel

private def box27704_12_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram73_run0.bind (run row27704Orientation.signs 32 0xa1b5819390834391a091ba8140818041849091409130813081939083809140818490914091308130819390838091408184909140913081308193908380914081849091409130813081939083809140818490914091308193908380914081849091409130))).map Grid.toRows)
private def box27704_12_gram73_run32 : Option (Grid 12) := box27704_12_gram73_run32Rows.map Grid.ofRows
private theorem box27704_12_gram73_run32_eq : (box27704_12_gram73_run0.bind (run row27704Orientation.signs 32 0xa1b5819390834391a091ba8140818041849091409130813081939083809140818490914091308130819390838091408184909140913081308193908380914081849091409130813081939083809140818490914091308193908380914081849091409130)) = box27704_12_gram73_run32 := by decide +kernel

private def box27704_12_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram73_run32.bind (run row27704Orientation.signs 18 0xa1b5819390834391a091ba81408180418490914091308130819390838091408184909140))).map Grid.toRows)
private def box27704_12_gram73_run64 : Option (Grid 12) := box27704_12_gram73_run64Rows.map Grid.ofRows
private theorem box27704_12_gram73_run64_eq : (box27704_12_gram73_run32.bind (run row27704Orientation.signs 18 0xa1b5819390834391a091ba81408180418490914091308130819390838091408184909140)) = box27704_12_gram73_run64 := by decide +kernel

private theorem box27704_12_gram73_run : box27704_12_gram63_right.bind (run row27704Orientation.signs 82 0xa1b5819390834391a091ba814081804184909140913081308193908380914081849091409130813081939083809140818490914091308130819390838091408184909140913081308193908380914081849091409130819390838091408184909140913081939083809140818490914091308193908380914081849091409130819390838091408184909140819340919140409191409130a08390834081849091808130) = box27704_12_gram73_run64 :=
  run_from_eq row27704Orientation.signs 32 50 0xa1b5819390834391a091ba814081804184909140913081308193908380914081849091409130813081939083809140818490914091308130819390838091408184909140913081308193908380914081849091409130819390838091408184909140913081939083809140818490914091308193908380914081849091409130819390838091408184909140819340919140409191409130a08390834081849091808130 box27704_12_gram73_run0_eq (run_from_eq row27704Orientation.signs 32 18 0xa1b5819390834391a091ba8140818041849091409130813081939083809140818490914091308130819390838091408184909140913081308193908380914081849091409130813081939083809140818490914091308193908380914081849091409130 box27704_12_gram73_run32_eq (box27704_12_gram73_run64_eq))

private def box27704_12_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram73_run64 0 0 2 3 (42638547341611) false).map Grid.toRows)
private def box27704_12_gram73_left : Option (Grid 12) := box27704_12_gram73_leftRows.map Grid.ofRows
private theorem box27704_12_gram73_left_eq : splitChild? row27704Orientation.signs box27704_12_gram73_run64 0 0 2 3 (42638547341611) false = box27704_12_gram73_left := by decide +kernel

private def box27704_12_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram73_run64 0 0 2 3 (42638547341611) true).map Grid.toRows)
private def box27704_12_gram73_right : Option (Grid 12) := box27704_12_gram73_rightRows.map Grid.ofRows
private theorem box27704_12_gram73_right_eq : splitChild? row27704Orientation.signs box27704_12_gram73_run64 0 0 2 3 (42638547341611) true = box27704_12_gram73_right := by decide +kernel

private def box27704_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram73_left.bind (run row27704Orientation.signs 32 0x8490841080949084819390834083804343914081849081909140913080948193908340818041849081909140913081939083408180418490914091308193908340818041849091409130813081939083408180418490914091308130))).map Grid.toRows)
private def box27704_12_gram74_run0 : Option (Grid 12) := box27704_12_gram74_run0Rows.map Grid.ofRows
private theorem box27704_12_gram74_run0_eq : (box27704_12_gram73_left.bind (run row27704Orientation.signs 32 0x8490841080949084819390834083804343914081849081909140913080948193908340818041849081909140913081939083408180418490914091308193908340818041849091409130813081939083408180418490914091308130)) = box27704_12_gram74_run0 := by decide +kernel

private def box27704_12_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram74_run0.bind (run row27704Orientation.signs 14 0x84908410809490848193908340838043439140818490819091409130))).map Grid.toRows)
private def box27704_12_gram74_run32 : Option (Grid 12) := box27704_12_gram74_run32Rows.map Grid.ofRows
private theorem box27704_12_gram74_run32_eq : (box27704_12_gram74_run0.bind (run row27704Orientation.signs 14 0x84908410809490848193908340838043439140818490819091409130)) = box27704_12_gram74_run32 := by decide +kernel

private theorem box27704_12_gram74_run : box27704_12_gram73_left.bind (run row27704Orientation.signs 46 0x8490841080949084819390834083804343914081849081909140913080948193908340818041849081909140913081939083408180418490914091308193908340818041849091409130813081939083408180418490914091308130) = box27704_12_gram74_run32 :=
  run_from_eq row27704Orientation.signs 32 14 0x8490841080949084819390834083804343914081849081909140913080948193908340818041849081909140913081939083408180418490914091308193908340818041849091409130813081939083408180418490914091308130 box27704_12_gram74_run0_eq (box27704_12_gram74_run32_eq)

def box27704_12_gram74 : Tree 12 := .close 46 0x8490841080949084819390834083804343914081849081909140913080948193908340818041849081909140913081939083408180418490914091308193908340818041849091409130813081939083408180418490914091308130
private theorem box27704_12_gram74_checked : box27704_12_gram74.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram73_left = true :=
  Tree.checkToFrom_close_eq box27704_12_gram74_run (by decide +kernel)

private def box27704_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram73_right.bind (run row27704Orientation.signs 25 0xa284a274a472a2818230813042a7a1b5a2748193a472b132ba81a2814281804142318490a480a28091408230913081302130))).map Grid.toRows)
private def box27704_12_gram75_run0 : Option (Grid 12) := box27704_12_gram75_run0Rows.map Grid.ofRows
private theorem box27704_12_gram75_run0_eq : (box27704_12_gram73_right.bind (run row27704Orientation.signs 25 0xa284a274a472a2818230813042a7a1b5a2748193a472b132ba81a2814281804142318490a480a28091408230913081302130)) = box27704_12_gram75_run0 := by decide +kernel

private theorem box27704_12_gram75_run : box27704_12_gram73_right.bind (run row27704Orientation.signs 25 0xa284a274a472a2818230813042a7a1b5a2748193a472b132ba81a2814281804142318490a480a28091408230913081302130) = box27704_12_gram75_run0 :=
  box27704_12_gram75_run0_eq

def box27704_12_gram75 : Tree 12 := .close 25 0xa284a274a472a2818230813042a7a1b5a2748193a472b132ba81a2814281804142318490a480a28091408230913081302130
private theorem box27704_12_gram75_checked : box27704_12_gram75.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram73_right = true :=
  Tree.checkToFrom_close_eq box27704_12_gram75_run (by decide +kernel)

def box27704_12_gram73 : Tree 12 := .split 82 0xa1b5819390834391a091ba814081804184909140913081308193908380914081849091409130813081939083809140818490914091308130819390838091408184909140913081308193908380914081849091409130819390838091408184909140913081939083809140818490914091308193908380914081849091409130819390838091408184909140819340919140409191409130a08390834081849091808130 2 3 (42638547341611) box27704_12_gram74 box27704_12_gram75
private theorem box27704_12_gram73_checked : box27704_12_gram73.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram63_right = true :=
  Tree.checkToFrom_split_eq box27704_12_gram73_run box27704_12_gram73_left_eq box27704_12_gram73_right_eq box27704_12_gram74_checked box27704_12_gram75_checked

def box27704_12_gram63 : Tree 12 := .split 3 0xb132b2632130 0 8 (141863825270063) box27704_12_gram64 box27704_12_gram73
private theorem box27704_12_gram63_checked : box27704_12_gram63.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram62_left = true :=
  Tree.checkToFrom_split_eq box27704_12_gram63_run box27704_12_gram63_left_eq box27704_12_gram63_right_eq box27704_12_gram64_checked box27704_12_gram73_checked

private def box27704_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram62_right.bind (run row27704Orientation.signs 4 0xb263b28182302130))).map Grid.toRows)
private def box27704_12_gram76_run0 : Option (Grid 12) := box27704_12_gram76_run0Rows.map Grid.ofRows
private theorem box27704_12_gram76_run0_eq : (box27704_12_gram62_right.bind (run row27704Orientation.signs 4 0xb263b28182302130)) = box27704_12_gram76_run0 := by decide +kernel

private theorem box27704_12_gram76_run : box27704_12_gram62_right.bind (run row27704Orientation.signs 4 0xb263b28182302130) = box27704_12_gram76_run0 :=
  box27704_12_gram76_run0_eq

private def box27704_12_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram76_run0 0 0 0 8 (141863825270063) false).map Grid.toRows)
private def box27704_12_gram76_left : Option (Grid 12) := box27704_12_gram76_leftRows.map Grid.ofRows
private theorem box27704_12_gram76_left_eq : splitChild? row27704Orientation.signs box27704_12_gram76_run0 0 0 0 8 (141863825270063) false = box27704_12_gram76_left := by decide +kernel

private def box27704_12_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram76_run0 0 0 0 8 (141863825270063) true).map Grid.toRows)
private def box27704_12_gram76_right : Option (Grid 12) := box27704_12_gram76_rightRows.map Grid.ofRows
private theorem box27704_12_gram76_right_eq : splitChild? row27704Orientation.signs box27704_12_gram76_run0 0 0 0 8 (141863825270063) true = box27704_12_gram76_right := by decide +kernel

private def box27704_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram76_left.bind (run row27704Orientation.signs 6 0x849040818490908343808130))).map Grid.toRows)
private def box27704_12_gram77_run0 : Option (Grid 12) := box27704_12_gram77_run0Rows.map Grid.ofRows
private theorem box27704_12_gram77_run0_eq : (box27704_12_gram76_left.bind (run row27704Orientation.signs 6 0x849040818490908343808130)) = box27704_12_gram77_run0 := by decide +kernel

private theorem box27704_12_gram77_run : box27704_12_gram76_left.bind (run row27704Orientation.signs 6 0x849040818490908343808130) = box27704_12_gram77_run0 :=
  box27704_12_gram77_run0_eq

private def box27704_12_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram77_run0 0 0 2 3 (74739319055918) false).map Grid.toRows)
private def box27704_12_gram77_left : Option (Grid 12) := box27704_12_gram77_leftRows.map Grid.ofRows
private theorem box27704_12_gram77_left_eq : splitChild? row27704Orientation.signs box27704_12_gram77_run0 0 0 2 3 (74739319055918) false = box27704_12_gram77_left := by decide +kernel

private def box27704_12_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram77_run0 0 0 2 3 (74739319055918) true).map Grid.toRows)
private def box27704_12_gram77_right : Option (Grid 12) := box27704_12_gram77_rightRows.map Grid.ofRows
private theorem box27704_12_gram77_right_eq : splitChild? row27704Orientation.signs box27704_12_gram77_run0 0 0 2 3 (74739319055918) true = box27704_12_gram77_right := by decide +kernel

private def box27704_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram77_left.bind (run row27704Orientation.signs 24 0x827487a28742a281824042a7a274a472a481a28142a7a1b5ba81a481a281a1b5b132ba81b263b1324231a28082302130))).map Grid.toRows)
private def box27704_12_gram78_run0 : Option (Grid 12) := box27704_12_gram78_run0Rows.map Grid.ofRows
private theorem box27704_12_gram78_run0_eq : (box27704_12_gram77_left.bind (run row27704Orientation.signs 24 0x827487a28742a281824042a7a274a472a481a28142a7a1b5ba81a481a281a1b5b132ba81b263b1324231a28082302130)) = box27704_12_gram78_run0 := by decide +kernel

private theorem box27704_12_gram78_run : box27704_12_gram77_left.bind (run row27704Orientation.signs 24 0x827487a28742a281824042a7a274a472a481a28142a7a1b5ba81a481a281a1b5b132ba81b263b1324231a28082302130) = box27704_12_gram78_run0 :=
  box27704_12_gram78_run0_eq

def box27704_12_gram78 : Tree 12 := .close 24 0x827487a28742a281824042a7a274a472a481a28142a7a1b5ba81a481a281a1b5b132ba81b263b1324231a28082302130
private theorem box27704_12_gram78_checked : box27704_12_gram78.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram77_left = true :=
  Tree.checkToFrom_close_eq box27704_12_gram78_run (by decide +kernel)

private def box27704_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram77_right.bind (run row27704Orientation.signs 29 0xa094a084a092a472a281924042a7a1b5a274a472ba81a281a49042a7a1b5a082b132ba81a490a29082b3b2839283a082b1324231a28082302130))).map Grid.toRows)
private def box27704_12_gram79_run0 : Option (Grid 12) := box27704_12_gram79_run0Rows.map Grid.ofRows
private theorem box27704_12_gram79_run0_eq : (box27704_12_gram77_right.bind (run row27704Orientation.signs 29 0xa094a084a092a472a281924042a7a1b5a274a472ba81a281a49042a7a1b5a082b132ba81a490a29082b3b2839283a082b1324231a28082302130)) = box27704_12_gram79_run0 := by decide +kernel

private theorem box27704_12_gram79_run : box27704_12_gram77_right.bind (run row27704Orientation.signs 29 0xa094a084a092a472a281924042a7a1b5a274a472ba81a281a49042a7a1b5a082b132ba81a490a29082b3b2839283a082b1324231a28082302130) = box27704_12_gram79_run0 :=
  box27704_12_gram79_run0_eq

def box27704_12_gram79 : Tree 12 := .close 29 0xa094a084a092a472a281924042a7a1b5a274a472ba81a281a49042a7a1b5a082b132ba81a490a29082b3b2839283a082b1324231a28082302130
private theorem box27704_12_gram79_checked : box27704_12_gram79.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram77_right = true :=
  Tree.checkToFrom_close_eq box27704_12_gram79_run (by decide +kernel)

def box27704_12_gram77 : Tree 12 := .split 6 0x849040818490908343808130 2 3 (74739319055918) box27704_12_gram78 box27704_12_gram79
private theorem box27704_12_gram77_checked : box27704_12_gram77.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram76_left = true :=
  Tree.checkToFrom_split_eq box27704_12_gram77_run box27704_12_gram77_left_eq box27704_12_gram77_right_eq box27704_12_gram78_checked box27704_12_gram79_checked

private def box27704_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram76_right.bind (run row27704Orientation.signs 27 0x42a7a274a472a481a281a1b5ba81428142318490b198b98681938621a2809140913061846193a0839083408184904380918082308130))).map Grid.toRows)
private def box27704_12_gram80_run0 : Option (Grid 12) := box27704_12_gram80_run0Rows.map Grid.ofRows
private theorem box27704_12_gram80_run0_eq : (box27704_12_gram76_right.bind (run row27704Orientation.signs 27 0x42a7a274a472a481a281a1b5ba81428142318490b198b98681938621a2809140913061846193a0839083408184904380918082308130)) = box27704_12_gram80_run0 := by decide +kernel

private theorem box27704_12_gram80_run : box27704_12_gram76_right.bind (run row27704Orientation.signs 27 0x42a7a274a472a481a281a1b5ba81428142318490b198b98681938621a2809140913061846193a0839083408184904380918082308130) = box27704_12_gram80_run0 :=
  box27704_12_gram80_run0_eq

def box27704_12_gram80 : Tree 12 := .close 27 0x42a7a274a472a481a281a1b5ba81428142318490b198b98681938621a2809140913061846193a0839083408184904380918082308130
private theorem box27704_12_gram80_checked : box27704_12_gram80.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram76_right = true :=
  Tree.checkToFrom_close_eq box27704_12_gram80_run (by decide +kernel)

def box27704_12_gram76 : Tree 12 := .split 4 0xb263b28182302130 0 8 (141863825270063) box27704_12_gram77 box27704_12_gram80
private theorem box27704_12_gram76_checked : box27704_12_gram76.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram62_right = true :=
  Tree.checkToFrom_split_eq box27704_12_gram76_run box27704_12_gram76_left_eq box27704_12_gram76_right_eq box27704_12_gram77_checked box27704_12_gram80_checked

def box27704_12_gram62 : Tree 12 := .split 2 0xa0839083 2 3 (58688933198765) box27704_12_gram63 box27704_12_gram76
private theorem box27704_12_gram62_checked : box27704_12_gram62.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram61_left = true :=
  Tree.checkToFrom_split_eq box27704_12_gram62_run box27704_12_gram62_left_eq box27704_12_gram62_right_eq box27704_12_gram63_checked box27704_12_gram76_checked

private def box27704_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram61_right.bind (run row27704Orientation.signs 2 0x91409083))).map Grid.toRows)
private def box27704_12_gram81_run0 : Option (Grid 12) := box27704_12_gram81_run0Rows.map Grid.ofRows
private theorem box27704_12_gram81_run0_eq : (box27704_12_gram61_right.bind (run row27704Orientation.signs 2 0x91409083)) = box27704_12_gram81_run0 := by decide +kernel

private theorem box27704_12_gram81_run : box27704_12_gram61_right.bind (run row27704Orientation.signs 2 0x91409083) = box27704_12_gram81_run0 :=
  box27704_12_gram81_run0_eq

private def box27704_12_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram81_run0 0 0 2 3 (58688933198765) false).map Grid.toRows)
private def box27704_12_gram81_left : Option (Grid 12) := box27704_12_gram81_leftRows.map Grid.ofRows
private theorem box27704_12_gram81_left_eq : splitChild? row27704Orientation.signs box27704_12_gram81_run0 0 0 2 3 (58688933198765) false = box27704_12_gram81_left := by decide +kernel

private def box27704_12_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram81_run0 0 0 2 3 (58688933198765) true).map Grid.toRows)
private def box27704_12_gram81_right : Option (Grid 12) := box27704_12_gram81_rightRows.map Grid.ofRows
private theorem box27704_12_gram81_right_eq : splitChild? row27704Orientation.signs box27704_12_gram81_run0 0 0 2 3 (58688933198765) true = box27704_12_gram81_right := by decide +kernel

private theorem box27704_12_gram82_run : box27704_12_gram81_left.bind (run row27704Orientation.signs 0 0x0) = box27704_12_gram81_left :=
  run_from_zero row27704Orientation.signs 0 box27704_12_gram81_left

private def box27704_12_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram81_left 0 0 0 8 (186348308375781) false).map Grid.toRows)
private def box27704_12_gram82_left : Option (Grid 12) := box27704_12_gram82_leftRows.map Grid.ofRows
private theorem box27704_12_gram82_left_eq : splitChild? row27704Orientation.signs box27704_12_gram81_left 0 0 0 8 (186348308375781) false = box27704_12_gram82_left := by decide +kernel

private def box27704_12_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram81_left 0 0 0 8 (186348308375781) true).map Grid.toRows)
private def box27704_12_gram82_right : Option (Grid 12) := box27704_12_gram82_rightRows.map Grid.ofRows
private theorem box27704_12_gram82_right_eq : splitChild? row27704Orientation.signs box27704_12_gram81_left 0 0 0 8 (186348308375781) true = box27704_12_gram82_right := by decide +kernel

private def box27704_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram82_left.bind (run row27704Orientation.signs 3 0x109391808130))).map Grid.toRows)
private def box27704_12_gram83_run0 : Option (Grid 12) := box27704_12_gram83_run0Rows.map Grid.ofRows
private theorem box27704_12_gram83_run0_eq : (box27704_12_gram82_left.bind (run row27704Orientation.signs 3 0x109391808130)) = box27704_12_gram83_run0 := by decide +kernel

private theorem box27704_12_gram83_run : box27704_12_gram82_left.bind (run row27704Orientation.signs 3 0x109391808130) = box27704_12_gram83_run0 :=
  box27704_12_gram83_run0_eq

def box27704_12_gram83 : Tree 12 := .close 3 0x109391808130
private theorem box27704_12_gram83_checked : box27704_12_gram83.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram82_left = true :=
  Tree.checkToFrom_close_eq box27704_12_gram83_run (by decide +kernel)

private def box27704_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram82_right.bind (run row27704Orientation.signs 3 0x983191808130))).map Grid.toRows)
private def box27704_12_gram84_run0 : Option (Grid 12) := box27704_12_gram84_run0Rows.map Grid.ofRows
private theorem box27704_12_gram84_run0_eq : (box27704_12_gram82_right.bind (run row27704Orientation.signs 3 0x983191808130)) = box27704_12_gram84_run0 := by decide +kernel

private theorem box27704_12_gram84_run : box27704_12_gram82_right.bind (run row27704Orientation.signs 3 0x983191808130) = box27704_12_gram84_run0 :=
  box27704_12_gram84_run0_eq

def box27704_12_gram84 : Tree 12 := .close 3 0x983191808130
private theorem box27704_12_gram84_checked : box27704_12_gram84.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram82_right = true :=
  Tree.checkToFrom_close_eq box27704_12_gram84_run (by decide +kernel)

def box27704_12_gram82 : Tree 12 := .split 0 0x0 0 8 (186348308375781) box27704_12_gram83 box27704_12_gram84
private theorem box27704_12_gram82_checked : box27704_12_gram82.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram81_left = true :=
  Tree.checkToFrom_split_eq box27704_12_gram82_run box27704_12_gram82_left_eq box27704_12_gram82_right_eq box27704_12_gram83_checked box27704_12_gram84_checked

private def box27704_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram81_right.bind (run row27704Orientation.signs 4 0x823032b882b38230))).map Grid.toRows)
private def box27704_12_gram85_run0 : Option (Grid 12) := box27704_12_gram85_run0Rows.map Grid.ofRows
private theorem box27704_12_gram85_run0_eq : (box27704_12_gram81_right.bind (run row27704Orientation.signs 4 0x823032b882b38230)) = box27704_12_gram85_run0 := by decide +kernel

private theorem box27704_12_gram85_run : box27704_12_gram81_right.bind (run row27704Orientation.signs 4 0x823032b882b38230) = box27704_12_gram85_run0 :=
  box27704_12_gram85_run0_eq

def box27704_12_gram85 : Tree 12 := .close 4 0x823032b882b38230
private theorem box27704_12_gram85_checked : box27704_12_gram85.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram81_right = true :=
  Tree.checkToFrom_close_eq box27704_12_gram85_run (by decide +kernel)

def box27704_12_gram81 : Tree 12 := .split 2 0x91409083 2 3 (58688933198765) box27704_12_gram82 box27704_12_gram85
private theorem box27704_12_gram81_checked : box27704_12_gram81.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram61_right = true :=
  Tree.checkToFrom_split_eq box27704_12_gram81_run box27704_12_gram81_left_eq box27704_12_gram81_right_eq box27704_12_gram82_checked box27704_12_gram85_checked

def box27704_12_gram61 : Tree 12 := .split 0 0x0 0 8 (164106066822922) box27704_12_gram62 box27704_12_gram81
private theorem box27704_12_gram61_checked : box27704_12_gram61.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram60_left = true :=
  Tree.checkToFrom_split_eq box27704_12_gram61_run box27704_12_gram61_left_eq box27704_12_gram61_right_eq box27704_12_gram62_checked box27704_12_gram81_checked

private def box27704_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram60_right.bind (run row27704Orientation.signs 32 0x82a5a27482b352b3b2838563526385b2b382a472a28142318621a49082302130321063b832b842a7a1b586b382b352b3b283908361b2a092b382b13281328032ba818621a490a290438082302130321082b3b2839283a083908361b2a182a082b1328132613280322130321065b382b3b283523121303210b398a298b98282302130))).map Grid.toRows)
private def box27704_12_gram86_run0 : Option (Grid 12) := box27704_12_gram86_run0Rows.map Grid.ofRows
private theorem box27704_12_gram86_run0_eq : (box27704_12_gram60_right.bind (run row27704Orientation.signs 32 0x82a5a27482b352b3b2838563526385b2b382a472a28142318621a49082302130321063b832b842a7a1b586b382b352b3b283908361b2a092b382b13281328032ba818621a490a290438082302130321082b3b2839283a083908361b2a182a082b1328132613280322130321065b382b3b283523121303210b398a298b98282302130)) = box27704_12_gram86_run0 := by decide +kernel

private def box27704_12_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram86_run0.bind (run row27704Orientation.signs 32 0x82a5a27482b352b3b2838563526385b2b382a472a28142318621a49082302130321063b832b842a7a1b586b382b352b3b283908361b2a092b382b13281328032ba81))).map Grid.toRows)
private def box27704_12_gram86_run32 : Option (Grid 12) := box27704_12_gram86_run32Rows.map Grid.ofRows
private theorem box27704_12_gram86_run32_eq : (box27704_12_gram86_run0.bind (run row27704Orientation.signs 32 0x82a5a27482b352b3b2838563526385b2b382a472a28142318621a49082302130321063b832b842a7a1b586b382b352b3b283908361b2a092b382b13281328032ba81)) = box27704_12_gram86_run32 := by decide +kernel

private def box27704_12_gram86_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram86_run32.bind (run row27704Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box27704_12_gram86_run64 : Option (Grid 12) := box27704_12_gram86_run64Rows.map Grid.ofRows
private theorem box27704_12_gram86_run64_eq : (box27704_12_gram86_run32.bind (run row27704Orientation.signs 1 0x82a5)) = box27704_12_gram86_run64 := by decide +kernel

private theorem box27704_12_gram86_run : box27704_12_gram60_right.bind (run row27704Orientation.signs 65 0x82a5a27482b352b3b2838563526385b2b382a472a28142318621a49082302130321063b832b842a7a1b586b382b352b3b283908361b2a092b382b13281328032ba818621a490a290438082302130321082b3b2839283a083908361b2a182a082b1328132613280322130321065b382b3b283523121303210b398a298b98282302130) = box27704_12_gram86_run64 :=
  run_from_eq row27704Orientation.signs 32 33 0x82a5a27482b352b3b2838563526385b2b382a472a28142318621a49082302130321063b832b842a7a1b586b382b352b3b283908361b2a092b382b13281328032ba818621a490a290438082302130321082b3b2839283a083908361b2a182a082b1328132613280322130321065b382b3b283523121303210b398a298b98282302130 box27704_12_gram86_run0_eq (run_from_eq row27704Orientation.signs 32 1 0x82a5a27482b352b3b2838563526385b2b382a472a28142318621a49082302130321063b832b842a7a1b586b382b352b3b283908361b2a092b382b13281328032ba81 box27704_12_gram86_run32_eq (box27704_12_gram86_run64_eq))

def box27704_12_gram86 : Tree 12 := .close 65 0x82a5a27482b352b3b2838563526385b2b382a472a28142318621a49082302130321063b832b842a7a1b586b382b352b3b283908361b2a092b382b13281328032ba818621a490a290438082302130321082b3b2839283a083908361b2a182a082b1328132613280322130321065b382b3b283523121303210b398a298b98282302130
private theorem box27704_12_gram86_checked : box27704_12_gram86.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram60_right = true :=
  Tree.checkToFrom_close_eq box27704_12_gram86_run (by decide +kernel)

def box27704_12_gram60 : Tree 12 := .split 0 0x0 2 3 (90789704913072) box27704_12_gram61 box27704_12_gram86
theorem box27704_12_gram60_checked : box27704_12_gram60.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27704_12_gram60_run box27704_12_gram60_left_eq box27704_12_gram60_right_eq box27704_12_gram61_checked box27704_12_gram86_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
