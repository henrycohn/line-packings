module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box10.Bounds

/-! # Gram checks for row 27034 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram1_left.bind (run row27034Orientation.signs 32 0x84b3b483b041b320b4103210b48321b02130b3203210b04121b021303210b483b04121b02130b3203210b483b083804321b02130b320321084b3b04121b02130b320b4103210b483b04121b02130b3203210b483b0412130b3203210b48321b02130b320b0413210b4832130b320321021b0))).map Grid.toRows)
private def box27034_10_gram2_run0 : Option (Grid 12) := box27034_10_gram2_run0Rows.map Grid.ofRows
private theorem box27034_10_gram2_run0_eq : (box27034_10_gram1_left.bind (run row27034Orientation.signs 32 0x84b3b483b041b320b4103210b48321b02130b3203210b04121b021303210b483b04121b02130b3203210b483b083804321b02130b320321084b3b04121b02130b320b4103210b483b04121b02130b3203210b483b0412130b3203210b48321b02130b320b0413210b4832130b320321021b0)) = box27034_10_gram2_run0 := by decide +kernel

private def box27034_10_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram2_run0.bind (run row27034Orientation.signs 25 0x84b3b483b041b320b4103210b48321b02130b3203210b04121b021303210b483b04121b02130b3203210b483b083804321b0))).map Grid.toRows)
private def box27034_10_gram2_run32 : Option (Grid 12) := box27034_10_gram2_run32Rows.map Grid.ofRows
private theorem box27034_10_gram2_run32_eq : (box27034_10_gram2_run0.bind (run row27034Orientation.signs 25 0x84b3b483b041b320b4103210b48321b02130b3203210b04121b021303210b483b04121b02130b3203210b483b083804321b0)) = box27034_10_gram2_run32 := by decide +kernel

private theorem box27034_10_gram2_run : box27034_10_gram1_left.bind (run row27034Orientation.signs 57 0x84b3b483b041b320b4103210b48321b02130b3203210b04121b021303210b483b04121b02130b3203210b483b083804321b02130b320321084b3b04121b02130b320b4103210b483b04121b02130b3203210b483b0412130b3203210b48321b02130b320b0413210b4832130b320321021b0) = box27034_10_gram2_run32 :=
  run_from_eq row27034Orientation.signs 32 25 0x84b3b483b041b320b4103210b48321b02130b3203210b04121b021303210b483b04121b02130b3203210b483b083804321b02130b320321084b3b04121b02130b320b4103210b483b04121b02130b3203210b483b0412130b3203210b48321b02130b320b0413210b4832130b320321021b0 box27034_10_gram2_run0_eq (box27034_10_gram2_run32_eq)

private def box27034_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram2_run32 0 0 4 6 (-116128698489512) false).map Grid.toRows)
private def box27034_10_gram2_left : Option (Grid 12) := box27034_10_gram2_leftRows.map Grid.ofRows
private theorem box27034_10_gram2_left_eq : splitChild? row27034Orientation.signs box27034_10_gram2_run32 0 0 4 6 (-116128698489512) false = box27034_10_gram2_left := by decide +kernel

private def box27034_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram2_run32 0 0 4 6 (-116128698489512) true).map Grid.toRows)
private def box27034_10_gram2_right : Option (Grid 12) := box27034_10_gram2_rightRows.map Grid.ofRows
private theorem box27034_10_gram2_right_eq : splitChild? row27034Orientation.signs box27034_10_gram2_run32 0 0 4 6 (-116128698489512) true = box27034_10_gram2_right := by decide +kernel

private def box27034_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram2_left.bind (run row27034Orientation.signs 10 0xb480843080b4b48384b0b410b4838043b041b340))).map Grid.toRows)
private def box27034_10_gram3_run0 : Option (Grid 12) := box27034_10_gram3_run0Rows.map Grid.ofRows
private theorem box27034_10_gram3_run0_eq : (box27034_10_gram2_left.bind (run row27034Orientation.signs 10 0xb480843080b4b48384b0b410b4838043b041b340)) = box27034_10_gram3_run0 := by decide +kernel

private theorem box27034_10_gram3_run : box27034_10_gram2_left.bind (run row27034Orientation.signs 10 0xb480843080b4b48384b0b410b4838043b041b340) = box27034_10_gram3_run0 :=
  box27034_10_gram3_run0_eq

def box27034_10_gram3 : Tree 12 := .close 10 0xb480843080b4b48384b0b410b4838043b041b340
private theorem box27034_10_gram3_checked : box27034_10_gram3.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram3_run (by decide +kernel)

private def box27034_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram2_right.bind (run row27034Orientation.signs 10 0xb480843080b4b48384b0b410b4838043b041b340))).map Grid.toRows)
private def box27034_10_gram4_run0 : Option (Grid 12) := box27034_10_gram4_run0Rows.map Grid.ofRows
private theorem box27034_10_gram4_run0_eq : (box27034_10_gram2_right.bind (run row27034Orientation.signs 10 0xb480843080b4b48384b0b410b4838043b041b340)) = box27034_10_gram4_run0 := by decide +kernel

private theorem box27034_10_gram4_run : box27034_10_gram2_right.bind (run row27034Orientation.signs 10 0xb480843080b4b48384b0b410b4838043b041b340) = box27034_10_gram4_run0 :=
  box27034_10_gram4_run0_eq

def box27034_10_gram4 : Tree 12 := .close 10 0xb480843080b4b48384b0b410b4838043b041b340
private theorem box27034_10_gram4_checked : box27034_10_gram4.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram4_run (by decide +kernel)

def box27034_10_gram2 : Tree 12 := .split 57 0x84b3b483b041b320b4103210b48321b02130b3203210b04121b021303210b483b04121b02130b3203210b483b083804321b02130b320321084b3b04121b02130b320b4103210b483b04121b02130b3203210b483b0412130b3203210b48321b02130b320b0413210b4832130b320321021b0 4 6 (-116128698489512) box27034_10_gram3 box27034_10_gram4
theorem box27034_10_gram2_checked : box27034_10_gram2.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram2_run box27034_10_gram2_left_eq box27034_10_gram2_right_eq box27034_10_gram3_checked box27034_10_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
