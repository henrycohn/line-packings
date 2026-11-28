module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box01.Bounds

/-! # Gram checks for row 27034 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram1_left.bind (run row27034Orientation.signs 2 0xb483b320))).map Grid.toRows)
private def box27034_1_gram2_run0 : Option (Grid 12) := box27034_1_gram2_run0Rows.map Grid.ofRows
private theorem box27034_1_gram2_run0_eq : (box27034_1_gram1_left.bind (run row27034Orientation.signs 2 0xb483b320)) = box27034_1_gram2_run0 := by decide +kernel

private theorem box27034_1_gram2_run : box27034_1_gram1_left.bind (run row27034Orientation.signs 2 0xb483b320) = box27034_1_gram2_run0 :=
  box27034_1_gram2_run0_eq

private def box27034_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram2_run0 0 0 4 6 (-109603744591010) false).map Grid.toRows)
private def box27034_1_gram2_left : Option (Grid 12) := box27034_1_gram2_leftRows.map Grid.ofRows
private theorem box27034_1_gram2_left_eq : splitChild? row27034Orientation.signs box27034_1_gram2_run0 0 0 4 6 (-109603744591010) false = box27034_1_gram2_left := by decide +kernel

private def box27034_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram2_run0 0 0 4 6 (-109603744591010) true).map Grid.toRows)
private def box27034_1_gram2_right : Option (Grid 12) := box27034_1_gram2_rightRows.map Grid.ofRows
private theorem box27034_1_gram2_right_eq : splitChild? row27034Orientation.signs box27034_1_gram2_run0 0 0 4 6 (-109603744591010) true = box27034_1_gram2_right := by decide +kernel

private def box27034_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram2_left.bind (run row27034Orientation.signs 23 0x40b880b484b3b483b083804384b0b340b41084b3b483b083b340b083804384b3b340b320321021b0b410b041b496))).map Grid.toRows)
private def box27034_1_gram3_run0 : Option (Grid 12) := box27034_1_gram3_run0Rows.map Grid.ofRows
private theorem box27034_1_gram3_run0_eq : (box27034_1_gram2_left.bind (run row27034Orientation.signs 23 0x40b880b484b3b483b083804384b0b340b41084b3b483b083b340b083804384b3b340b320321021b0b410b041b496)) = box27034_1_gram3_run0 := by decide +kernel

private theorem box27034_1_gram3_run : box27034_1_gram2_left.bind (run row27034Orientation.signs 23 0x40b880b484b3b483b083804384b0b340b41084b3b483b083b340b083804384b3b340b320321021b0b410b041b496) = box27034_1_gram3_run0 :=
  box27034_1_gram3_run0_eq

def box27034_1_gram3 : Tree 12 := .close 23 0x40b880b484b3b483b083804384b0b340b41084b3b483b083b340b083804384b3b340b320321021b0b410b041b496
private theorem box27034_1_gram3_checked : box27034_1_gram3.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram3_run (by decide +kernel)

private theorem box27034_1_gram4_run : box27034_1_gram2_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram2_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram2_right

private def box27034_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram2_right 0 0 0 11 (-129998136918762) false).map Grid.toRows)
private def box27034_1_gram4_left : Option (Grid 12) := box27034_1_gram4_leftRows.map Grid.ofRows
private theorem box27034_1_gram4_left_eq : splitChild? row27034Orientation.signs box27034_1_gram2_right 0 0 0 11 (-129998136918762) false = box27034_1_gram4_left := by decide +kernel

private def box27034_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram2_right 0 0 0 11 (-129998136918762) true).map Grid.toRows)
private def box27034_1_gram4_right : Option (Grid 12) := box27034_1_gram4_rightRows.map Grid.ofRows
private theorem box27034_1_gram4_right_eq : splitChild? row27034Orientation.signs box27034_1_gram2_right 0 0 0 11 (-129998136918762) true = box27034_1_gram4_right := by decide +kernel

private def box27034_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram4_left.bind (run row27034Orientation.signs 5 0xb48384b1b320b120b410))).map Grid.toRows)
private def box27034_1_gram5_run0 : Option (Grid 12) := box27034_1_gram5_run0Rows.map Grid.ofRows
private theorem box27034_1_gram5_run0_eq : (box27034_1_gram4_left.bind (run row27034Orientation.signs 5 0xb48384b1b320b120b410)) = box27034_1_gram5_run0 := by decide +kernel

private theorem box27034_1_gram5_run : box27034_1_gram4_left.bind (run row27034Orientation.signs 5 0xb48384b1b320b120b410) = box27034_1_gram5_run0 :=
  box27034_1_gram5_run0_eq

def box27034_1_gram5 : Tree 12 := .close 5 0xb48384b1b320b120b410
private theorem box27034_1_gram5_checked : box27034_1_gram5.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram5_run (by decide +kernel)

private def box27034_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram4_right.bind (run row27034Orientation.signs 9 0xb083804384b084b3b483b320321021b0b410))).map Grid.toRows)
private def box27034_1_gram6_run0 : Option (Grid 12) := box27034_1_gram6_run0Rows.map Grid.ofRows
private theorem box27034_1_gram6_run0_eq : (box27034_1_gram4_right.bind (run row27034Orientation.signs 9 0xb083804384b084b3b483b320321021b0b410)) = box27034_1_gram6_run0 := by decide +kernel

private theorem box27034_1_gram6_run : box27034_1_gram4_right.bind (run row27034Orientation.signs 9 0xb083804384b084b3b483b320321021b0b410) = box27034_1_gram6_run0 :=
  box27034_1_gram6_run0_eq

def box27034_1_gram6 : Tree 12 := .close 9 0xb083804384b084b3b483b320321021b0b410
private theorem box27034_1_gram6_checked : box27034_1_gram6.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram6_run (by decide +kernel)

def box27034_1_gram4 : Tree 12 := .split 0 0x0 0 11 (-129998136918762) box27034_1_gram5 box27034_1_gram6
private theorem box27034_1_gram4_checked : box27034_1_gram4.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram4_run box27034_1_gram4_left_eq box27034_1_gram4_right_eq box27034_1_gram5_checked box27034_1_gram6_checked

def box27034_1_gram2 : Tree 12 := .split 2 0xb483b320 4 6 (-109603744591010) box27034_1_gram3 box27034_1_gram4
theorem box27034_1_gram2_checked : box27034_1_gram2.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram2_run box27034_1_gram2_left_eq box27034_1_gram2_right_eq box27034_1_gram3_checked box27034_1_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
