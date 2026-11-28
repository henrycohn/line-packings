module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box14.Bounds

/-! # Gram checks for row 27034 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram1_left.bind (run row27034Orientation.signs 32 0xb483b341b04121b0b1402130b320b4103210b483b04121b02130b3203210b483b341b04121b0b1402130b3203210b483b0412130b3203210b483b34121b0b1402130b320b4103210b04121b0b483b0412130b3203210b48321b02130b3203210b04121b02130b483b041b3203210b4832130b320321021b0))).map Grid.toRows)
private def box27034_14_gram2_run0 : Option (Grid 12) := box27034_14_gram2_run0Rows.map Grid.ofRows
private theorem box27034_14_gram2_run0_eq : (box27034_14_gram1_left.bind (run row27034Orientation.signs 32 0xb483b341b04121b0b1402130b320b4103210b483b04121b02130b3203210b483b341b04121b0b1402130b3203210b483b0412130b3203210b483b34121b0b1402130b320b4103210b04121b0b483b0412130b3203210b48321b02130b3203210b04121b02130b483b041b3203210b4832130b320321021b0)) = box27034_14_gram2_run0 := by decide +kernel

private def box27034_14_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram2_run0.bind (run row27034Orientation.signs 28 0xb483b341b04121b0b1402130b320b4103210b483b04121b02130b3203210b483b341b04121b0b1402130b3203210b483b0412130b3203210))).map Grid.toRows)
private def box27034_14_gram2_run32 : Option (Grid 12) := box27034_14_gram2_run32Rows.map Grid.ofRows
private theorem box27034_14_gram2_run32_eq : (box27034_14_gram2_run0.bind (run row27034Orientation.signs 28 0xb483b341b04121b0b1402130b320b4103210b483b04121b02130b3203210b483b341b04121b0b1402130b3203210b483b0412130b3203210)) = box27034_14_gram2_run32 := by decide +kernel

private theorem box27034_14_gram2_run : box27034_14_gram1_left.bind (run row27034Orientation.signs 60 0xb483b341b04121b0b1402130b320b4103210b483b04121b02130b3203210b483b341b04121b0b1402130b3203210b483b0412130b3203210b483b34121b0b1402130b320b4103210b04121b0b483b0412130b3203210b48321b02130b3203210b04121b02130b483b041b3203210b4832130b320321021b0) = box27034_14_gram2_run32 :=
  run_from_eq row27034Orientation.signs 32 28 0xb483b341b04121b0b1402130b320b4103210b483b04121b02130b3203210b483b341b04121b0b1402130b3203210b483b0412130b3203210b483b34121b0b1402130b320b4103210b04121b0b483b0412130b3203210b48321b02130b3203210b04121b02130b483b041b3203210b4832130b320321021b0 box27034_14_gram2_run0_eq (box27034_14_gram2_run32_eq)

private def box27034_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram2_run32 0 0 4 6 (-119053892000608) false).map Grid.toRows)
private def box27034_14_gram2_left : Option (Grid 12) := box27034_14_gram2_leftRows.map Grid.ofRows
private theorem box27034_14_gram2_left_eq : splitChild? row27034Orientation.signs box27034_14_gram2_run32 0 0 4 6 (-119053892000608) false = box27034_14_gram2_left := by decide +kernel

private def box27034_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram2_run32 0 0 4 6 (-119053892000608) true).map Grid.toRows)
private def box27034_14_gram2_right : Option (Grid 12) := box27034_14_gram2_rightRows.map Grid.ofRows
private theorem box27034_14_gram2_right_eq : splitChild? row27034Orientation.signs box27034_14_gram2_run32 0 0 4 6 (-119053892000608) true = box27034_14_gram2_right := by decide +kernel

private def box27034_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram2_left.bind (run row27034Orientation.signs 32 0xb84184b0b480b140843080b484b3b483b341b04184b0b140b320b4103210b4838043b341b04121b0b1402130b320b410321084b3b483b341b04121b0b1402130b320b4103210b483b04121b02130b3203210))).map Grid.toRows)
private def box27034_14_gram3_run0 : Option (Grid 12) := box27034_14_gram3_run0Rows.map Grid.ofRows
private theorem box27034_14_gram3_run0_eq : (box27034_14_gram2_left.bind (run row27034Orientation.signs 32 0xb84184b0b480b140843080b484b3b483b341b04184b0b140b320b4103210b4838043b341b04121b0b1402130b320b410321084b3b483b341b04121b0b1402130b320b4103210b483b04121b02130b3203210)) = box27034_14_gram3_run0 := by decide +kernel

private def box27034_14_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram3_run0.bind (run row27034Orientation.signs 9 0xb84184b0b480b140843080b484b3b483b341))).map Grid.toRows)
private def box27034_14_gram3_run32 : Option (Grid 12) := box27034_14_gram3_run32Rows.map Grid.ofRows
private theorem box27034_14_gram3_run32_eq : (box27034_14_gram3_run0.bind (run row27034Orientation.signs 9 0xb84184b0b480b140843080b484b3b483b341)) = box27034_14_gram3_run32 := by decide +kernel

private theorem box27034_14_gram3_run : box27034_14_gram2_left.bind (run row27034Orientation.signs 41 0xb84184b0b480b140843080b484b3b483b341b04184b0b140b320b4103210b4838043b341b04121b0b1402130b320b410321084b3b483b341b04121b0b1402130b320b4103210b483b04121b02130b3203210) = box27034_14_gram3_run32 :=
  run_from_eq row27034Orientation.signs 32 9 0xb84184b0b480b140843080b484b3b483b341b04184b0b140b320b4103210b4838043b341b04121b0b1402130b320b410321084b3b483b341b04121b0b1402130b320b4103210b483b04121b02130b3203210 box27034_14_gram3_run0_eq (box27034_14_gram3_run32_eq)

def box27034_14_gram3 : Tree 12 := .close 41 0xb84184b0b480b140843080b484b3b483b341b04184b0b140b320b4103210b4838043b341b04121b0b1402130b320b410321084b3b483b341b04121b0b1402130b320b4103210b483b04121b02130b3203210
private theorem box27034_14_gram3_checked : box27034_14_gram3.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram3_run (by decide +kernel)

private def box27034_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram2_right.bind (run row27034Orientation.signs 32 0xb84184b0b480b140843080b484b3b483b341b04184b0b140b320b4103210b4838043b341b04121b0b1402130b320b410321084b3b483b341b04121b0b1402130b320b4103210b483b04121b02130b3203210))).map Grid.toRows)
private def box27034_14_gram4_run0 : Option (Grid 12) := box27034_14_gram4_run0Rows.map Grid.ofRows
private theorem box27034_14_gram4_run0_eq : (box27034_14_gram2_right.bind (run row27034Orientation.signs 32 0xb84184b0b480b140843080b484b3b483b341b04184b0b140b320b4103210b4838043b341b04121b0b1402130b320b410321084b3b483b341b04121b0b1402130b320b4103210b483b04121b02130b3203210)) = box27034_14_gram4_run0 := by decide +kernel

private def box27034_14_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram4_run0.bind (run row27034Orientation.signs 9 0xb84184b0b480b140843080b484b3b483b341))).map Grid.toRows)
private def box27034_14_gram4_run32 : Option (Grid 12) := box27034_14_gram4_run32Rows.map Grid.ofRows
private theorem box27034_14_gram4_run32_eq : (box27034_14_gram4_run0.bind (run row27034Orientation.signs 9 0xb84184b0b480b140843080b484b3b483b341)) = box27034_14_gram4_run32 := by decide +kernel

private theorem box27034_14_gram4_run : box27034_14_gram2_right.bind (run row27034Orientation.signs 41 0xb84184b0b480b140843080b484b3b483b341b04184b0b140b320b4103210b4838043b341b04121b0b1402130b320b410321084b3b483b341b04121b0b1402130b320b4103210b483b04121b02130b3203210) = box27034_14_gram4_run32 :=
  run_from_eq row27034Orientation.signs 32 9 0xb84184b0b480b140843080b484b3b483b341b04184b0b140b320b4103210b4838043b341b04121b0b1402130b320b410321084b3b483b341b04121b0b1402130b320b4103210b483b04121b02130b3203210 box27034_14_gram4_run0_eq (box27034_14_gram4_run32_eq)

def box27034_14_gram4 : Tree 12 := .close 41 0xb84184b0b480b140843080b484b3b483b341b04184b0b140b320b4103210b4838043b341b04121b0b1402130b320b410321084b3b483b341b04121b0b1402130b320b4103210b483b04121b02130b3203210
private theorem box27034_14_gram4_checked : box27034_14_gram4.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram2_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram4_run (by decide +kernel)

def box27034_14_gram2 : Tree 12 := .split 60 0xb483b341b04121b0b1402130b320b4103210b483b04121b02130b3203210b483b341b04121b0b1402130b3203210b483b0412130b3203210b483b34121b0b1402130b320b4103210b04121b0b483b0412130b3203210b48321b02130b3203210b04121b02130b483b041b3203210b4832130b320321021b0 4 6 (-119053892000608) box27034_14_gram3 box27034_14_gram4
theorem box27034_14_gram2_checked : box27034_14_gram2.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram2_run box27034_14_gram2_left_eq box27034_14_gram2_right_eq box27034_14_gram3_checked box27034_14_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
