module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box06.Bounds

/-! # Gram checks for row 27034 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram1_left.bind (run row27034Orientation.signs 32 0x84b3b483b0838043b320b410321084b3b083804321b02130b320b410321084b3b083804321b02130b320b410321084b3b083804321b02130b320b410321084b3b04121b02130b3203210b483b04121b02130b320b4103210b483b04121b02130b3203210b483b04121b0b3203210b483b0412130b3203210b4832130b32032102130321021b0))).map Grid.toRows)
private def box27034_6_gram2_run0 : Option (Grid 12) := box27034_6_gram2_run0Rows.map Grid.ofRows
private theorem box27034_6_gram2_run0_eq : (box27034_6_gram1_left.bind (run row27034Orientation.signs 32 0x84b3b483b0838043b320b410321084b3b083804321b02130b320b410321084b3b083804321b02130b320b410321084b3b083804321b02130b320b410321084b3b04121b02130b3203210b483b04121b02130b320b4103210b483b04121b02130b3203210b483b04121b0b3203210b483b0412130b3203210b4832130b32032102130321021b0)) = box27034_6_gram2_run0 := by decide +kernel

private def box27034_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram2_run0.bind (run row27034Orientation.signs 32 0x84b3b483b0838043b320b410321084b3b083804321b02130b320b410321084b3b083804321b02130b320b410321084b3b083804321b02130b320b410321084b3b04121b02130))).map Grid.toRows)
private def box27034_6_gram2_run32 : Option (Grid 12) := box27034_6_gram2_run32Rows.map Grid.ofRows
private theorem box27034_6_gram2_run32_eq : (box27034_6_gram2_run0.bind (run row27034Orientation.signs 32 0x84b3b483b0838043b320b410321084b3b083804321b02130b320b410321084b3b083804321b02130b320b410321084b3b083804321b02130b320b410321084b3b04121b02130)) = box27034_6_gram2_run32 := by decide +kernel

private def box27034_6_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram2_run32.bind (run row27034Orientation.signs 3 0x84b3b483b083))).map Grid.toRows)
private def box27034_6_gram2_run64 : Option (Grid 12) := box27034_6_gram2_run64Rows.map Grid.ofRows
private theorem box27034_6_gram2_run64_eq : (box27034_6_gram2_run32.bind (run row27034Orientation.signs 3 0x84b3b483b083)) = box27034_6_gram2_run64 := by decide +kernel

private theorem box27034_6_gram2_run : box27034_6_gram1_left.bind (run row27034Orientation.signs 67 0x84b3b483b0838043b320b410321084b3b083804321b02130b320b410321084b3b083804321b02130b320b410321084b3b083804321b02130b320b410321084b3b04121b02130b3203210b483b04121b02130b320b4103210b483b04121b02130b3203210b483b04121b0b3203210b483b0412130b3203210b4832130b32032102130321021b0) = box27034_6_gram2_run64 :=
  run_from_eq row27034Orientation.signs 32 35 0x84b3b483b0838043b320b410321084b3b083804321b02130b320b410321084b3b083804321b02130b320b410321084b3b083804321b02130b320b410321084b3b04121b02130b3203210b483b04121b02130b320b4103210b483b04121b02130b3203210b483b04121b0b3203210b483b0412130b3203210b4832130b32032102130321021b0 box27034_6_gram2_run0_eq (run_from_eq row27034Orientation.signs 32 3 0x84b3b483b0838043b320b410321084b3b083804321b02130b320b410321084b3b083804321b02130b320b410321084b3b083804321b02130b320b410321084b3b04121b02130 box27034_6_gram2_run32_eq (box27034_6_gram2_run64_eq))

private def box27034_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram2_run64 0 0 4 6 (-113219021286511) false).map Grid.toRows)
private def box27034_6_gram2_left : Option (Grid 12) := box27034_6_gram2_leftRows.map Grid.ofRows
private theorem box27034_6_gram2_left_eq : splitChild? row27034Orientation.signs box27034_6_gram2_run64 0 0 4 6 (-113219021286511) false = box27034_6_gram2_left := by decide +kernel

private def box27034_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram2_run64 0 0 4 6 (-113219021286511) true).map Grid.toRows)
private def box27034_6_gram2_right : Option (Grid 12) := box27034_6_gram2_rightRows.map Grid.ofRows
private theorem box27034_6_gram2_right_eq : splitChild? row27034Orientation.signs box27034_6_gram2_run64 0 0 4 6 (-113219021286511) true = box27034_6_gram2_right := by decide +kernel

private def box27034_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram2_left.bind (run row27034Orientation.signs 11 0x40b880b484b3b48384b0b340b410b483b0838043b340))).map Grid.toRows)
private def box27034_6_gram3_run0 : Option (Grid 12) := box27034_6_gram3_run0Rows.map Grid.ofRows
private theorem box27034_6_gram3_run0_eq : (box27034_6_gram2_left.bind (run row27034Orientation.signs 11 0x40b880b484b3b48384b0b340b410b483b0838043b340)) = box27034_6_gram3_run0 := by decide +kernel

private theorem box27034_6_gram3_run : box27034_6_gram2_left.bind (run row27034Orientation.signs 11 0x40b880b484b3b48384b0b340b410b483b0838043b340) = box27034_6_gram3_run0 :=
  box27034_6_gram3_run0_eq

def box27034_6_gram3 : Tree 12 := .close 11 0x40b880b484b3b48384b0b340b410b483b0838043b340
private theorem box27034_6_gram3_checked : box27034_6_gram3.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram3_run (by decide +kernel)

private def box27034_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram2_right.bind (run row27034Orientation.signs 11 0x40b880b484b3b48384b0b340b410b483b0838043b340))).map Grid.toRows)
private def box27034_6_gram4_run0 : Option (Grid 12) := box27034_6_gram4_run0Rows.map Grid.ofRows
private theorem box27034_6_gram4_run0_eq : (box27034_6_gram2_right.bind (run row27034Orientation.signs 11 0x40b880b484b3b48384b0b340b410b483b0838043b340)) = box27034_6_gram4_run0 := by decide +kernel

private theorem box27034_6_gram4_run : box27034_6_gram2_right.bind (run row27034Orientation.signs 11 0x40b880b484b3b48384b0b340b410b483b0838043b340) = box27034_6_gram4_run0 :=
  box27034_6_gram4_run0_eq

def box27034_6_gram4 : Tree 12 := .close 11 0x40b880b484b3b48384b0b340b410b483b0838043b340
private theorem box27034_6_gram4_checked : box27034_6_gram4.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram4_run (by decide +kernel)

def box27034_6_gram2 : Tree 12 := .split 67 0x84b3b483b0838043b320b410321084b3b083804321b02130b320b410321084b3b083804321b02130b320b410321084b3b083804321b02130b320b410321084b3b04121b02130b3203210b483b04121b02130b320b4103210b483b04121b02130b3203210b483b04121b0b3203210b483b0412130b3203210b4832130b32032102130321021b0 4 6 (-113219021286511) box27034_6_gram3 box27034_6_gram4
theorem box27034_6_gram2_checked : box27034_6_gram2.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram2_run box27034_6_gram2_left_eq box27034_6_gram2_right_eq box27034_6_gram3_checked box27034_6_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
