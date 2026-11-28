module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box00.Bounds

/-! # Gram checks for row 27034 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_0_gram1_run : box27034_0_gram0_left.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram0_left :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram0_left

private def box27034_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram0_left 0 0 0 11 (-83143414821301) false).map Grid.toRows)
private def box27034_0_gram1_left : Option (Grid 12) := box27034_0_gram1_leftRows.map Grid.ofRows
private theorem box27034_0_gram1_left_eq : splitChild? row27034Orientation.signs box27034_0_gram0_left 0 0 0 11 (-83143414821301) false = box27034_0_gram1_left := by decide +kernel

private def box27034_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram0_left 0 0 0 11 (-83143414821301) true).map Grid.toRows)
private def box27034_0_gram1_right : Option (Grid 12) := box27034_0_gram1_rightRows.map Grid.ofRows
private theorem box27034_0_gram1_right_eq : splitChild? row27034Orientation.signs box27034_0_gram0_left 0 0 0 11 (-83143414821301) true = box27034_0_gram1_right := by decide +kernel

private def box27034_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram1_left.bind (run row27034Orientation.signs 2 0xb483b320))).map Grid.toRows)
private def box27034_0_gram2_run0 : Option (Grid 12) := box27034_0_gram2_run0Rows.map Grid.ofRows
private theorem box27034_0_gram2_run0_eq : (box27034_0_gram1_left.bind (run row27034Orientation.signs 2 0xb483b320)) = box27034_0_gram2_run0 := by decide +kernel

private theorem box27034_0_gram2_run : box27034_0_gram1_left.bind (run row27034Orientation.signs 2 0xb483b320) = box27034_0_gram2_run0 :=
  box27034_0_gram2_run0_eq

private def box27034_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram2_run0 0 0 4 6 (-108883598559678) false).map Grid.toRows)
private def box27034_0_gram2_left : Option (Grid 12) := box27034_0_gram2_leftRows.map Grid.ofRows
private theorem box27034_0_gram2_left_eq : splitChild? row27034Orientation.signs box27034_0_gram2_run0 0 0 4 6 (-108883598559678) false = box27034_0_gram2_left := by decide +kernel

private def box27034_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram2_run0 0 0 4 6 (-108883598559678) true).map Grid.toRows)
private def box27034_0_gram2_right : Option (Grid 12) := box27034_0_gram2_rightRows.map Grid.ofRows
private theorem box27034_0_gram2_right_eq : splitChild? row27034Orientation.signs box27034_0_gram2_run0 0 0 4 6 (-108883598559678) true = box27034_0_gram2_right := by decide +kernel

private def box27034_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram2_left.bind (run row27034Orientation.signs 22 0xb083804384b084b3b483b08384b0b340b410b483b0838043b34084b3b483b340b320321021b0b410b041b496))).map Grid.toRows)
private def box27034_0_gram3_run0 : Option (Grid 12) := box27034_0_gram3_run0Rows.map Grid.ofRows
private theorem box27034_0_gram3_run0_eq : (box27034_0_gram2_left.bind (run row27034Orientation.signs 22 0xb083804384b084b3b483b08384b0b340b410b483b0838043b34084b3b483b340b320321021b0b410b041b496)) = box27034_0_gram3_run0 := by decide +kernel

private theorem box27034_0_gram3_run : box27034_0_gram2_left.bind (run row27034Orientation.signs 22 0xb083804384b084b3b483b08384b0b340b410b483b0838043b34084b3b483b340b320321021b0b410b041b496) = box27034_0_gram3_run0 :=
  box27034_0_gram3_run0_eq

def box27034_0_gram3 : Tree 12 := .close 22 0xb083804384b084b3b483b08384b0b340b410b483b0838043b34084b3b483b340b320321021b0b410b041b496
private theorem box27034_0_gram3_checked : box27034_0_gram3.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram3_run (by decide +kernel)

private theorem box27034_0_gram4_run : box27034_0_gram2_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram2_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram2_right

private def box27034_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram2_right 0 0 0 11 (-131026870465759) false).map Grid.toRows)
private def box27034_0_gram4_left : Option (Grid 12) := box27034_0_gram4_leftRows.map Grid.ofRows
private theorem box27034_0_gram4_left_eq : splitChild? row27034Orientation.signs box27034_0_gram2_right 0 0 0 11 (-131026870465759) false = box27034_0_gram4_left := by decide +kernel

private def box27034_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram2_right 0 0 0 11 (-131026870465759) true).map Grid.toRows)
private def box27034_0_gram4_right : Option (Grid 12) := box27034_0_gram4_rightRows.map Grid.ofRows
private theorem box27034_0_gram4_right_eq : splitChild? row27034Orientation.signs box27034_0_gram2_right 0 0 0 11 (-131026870465759) true = box27034_0_gram4_right := by decide +kernel

private def box27034_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram4_left.bind (run row27034Orientation.signs 5 0xb48384b1b341b120b410))).map Grid.toRows)
private def box27034_0_gram5_run0 : Option (Grid 12) := box27034_0_gram5_run0Rows.map Grid.ofRows
private theorem box27034_0_gram5_run0_eq : (box27034_0_gram4_left.bind (run row27034Orientation.signs 5 0xb48384b1b341b120b410)) = box27034_0_gram5_run0 := by decide +kernel

private theorem box27034_0_gram5_run : box27034_0_gram4_left.bind (run row27034Orientation.signs 5 0xb48384b1b341b120b410) = box27034_0_gram5_run0 :=
  box27034_0_gram5_run0_eq

def box27034_0_gram5 : Tree 12 := .close 5 0xb48384b1b341b120b410
private theorem box27034_0_gram5_checked : box27034_0_gram5.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram5_run (by decide +kernel)

private def box27034_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram4_right.bind (run row27034Orientation.signs 9 0xb083804384b084b3b483b320321021b0b410))).map Grid.toRows)
private def box27034_0_gram6_run0 : Option (Grid 12) := box27034_0_gram6_run0Rows.map Grid.ofRows
private theorem box27034_0_gram6_run0_eq : (box27034_0_gram4_right.bind (run row27034Orientation.signs 9 0xb083804384b084b3b483b320321021b0b410)) = box27034_0_gram6_run0 := by decide +kernel

private theorem box27034_0_gram6_run : box27034_0_gram4_right.bind (run row27034Orientation.signs 9 0xb083804384b084b3b483b320321021b0b410) = box27034_0_gram6_run0 :=
  box27034_0_gram6_run0_eq

def box27034_0_gram6 : Tree 12 := .close 9 0xb083804384b084b3b483b320321021b0b410
private theorem box27034_0_gram6_checked : box27034_0_gram6.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram6_run (by decide +kernel)

def box27034_0_gram4 : Tree 12 := .split 0 0x0 0 11 (-131026870465759) box27034_0_gram5 box27034_0_gram6
private theorem box27034_0_gram4_checked : box27034_0_gram4.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram4_run box27034_0_gram4_left_eq box27034_0_gram4_right_eq box27034_0_gram5_checked box27034_0_gram6_checked

def box27034_0_gram2 : Tree 12 := .split 2 0xb483b320 4 6 (-108883598559678) box27034_0_gram3 box27034_0_gram4
private theorem box27034_0_gram2_checked : box27034_0_gram2.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram2_run box27034_0_gram2_left_eq box27034_0_gram2_right_eq box27034_0_gram3_checked box27034_0_gram4_checked

private theorem box27034_0_gram7_run : box27034_0_gram1_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram1_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram1_right

private def box27034_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram1_right 0 0 4 6 (-108883598559678) false).map Grid.toRows)
private def box27034_0_gram7_left : Option (Grid 12) := box27034_0_gram7_leftRows.map Grid.ofRows
private theorem box27034_0_gram7_left_eq : splitChild? row27034Orientation.signs box27034_0_gram1_right 0 0 4 6 (-108883598559678) false = box27034_0_gram7_left := by decide +kernel

private def box27034_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram1_right 0 0 4 6 (-108883598559678) true).map Grid.toRows)
private def box27034_0_gram7_right : Option (Grid 12) := box27034_0_gram7_rightRows.map Grid.ofRows
private theorem box27034_0_gram7_right_eq : splitChild? row27034Orientation.signs box27034_0_gram1_right 0 0 4 6 (-108883598559678) true = box27034_0_gram7_right := by decide +kernel

private def box27034_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram7_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_0_gram8_run0 : Option (Grid 12) := box27034_0_gram8_run0Rows.map Grid.ofRows
private theorem box27034_0_gram8_run0_eq : (box27034_0_gram7_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_0_gram8_run0 := by decide +kernel

private theorem box27034_0_gram8_run : box27034_0_gram7_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_0_gram8_run0 :=
  box27034_0_gram8_run0_eq

private def box27034_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram8_run0 0 0 0 6 (82861191784946) false).map Grid.toRows)
private def box27034_0_gram8_left : Option (Grid 12) := box27034_0_gram8_leftRows.map Grid.ofRows
private theorem box27034_0_gram8_left_eq : splitChild? row27034Orientation.signs box27034_0_gram8_run0 0 0 0 6 (82861191784946) false = box27034_0_gram8_left := by decide +kernel

private def box27034_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram8_run0 0 0 0 6 (82861191784946) true).map Grid.toRows)
private def box27034_0_gram8_right : Option (Grid 12) := box27034_0_gram8_rightRows.map Grid.ofRows
private theorem box27034_0_gram8_right_eq : splitChild? row27034Orientation.signs box27034_0_gram8_run0 0 0 0 6 (82861191784946) true = box27034_0_gram8_right := by decide +kernel

private def box27034_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram8_left.bind (run row27034Orientation.signs 2 0x90626140))).map Grid.toRows)
private def box27034_0_gram9_run0 : Option (Grid 12) := box27034_0_gram9_run0Rows.map Grid.ofRows
private theorem box27034_0_gram9_run0_eq : (box27034_0_gram8_left.bind (run row27034Orientation.signs 2 0x90626140)) = box27034_0_gram9_run0 := by decide +kernel

private theorem box27034_0_gram9_run : box27034_0_gram8_left.bind (run row27034Orientation.signs 2 0x90626140) = box27034_0_gram9_run0 :=
  box27034_0_gram9_run0_eq

private def box27034_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram9_run0 0 0 0 11 (-35259959176843) false).map Grid.toRows)
private def box27034_0_gram9_left : Option (Grid 12) := box27034_0_gram9_leftRows.map Grid.ofRows
private theorem box27034_0_gram9_left_eq : splitChild? row27034Orientation.signs box27034_0_gram9_run0 0 0 0 11 (-35259959176843) false = box27034_0_gram9_left := by decide +kernel

private def box27034_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram9_run0 0 0 0 11 (-35259959176843) true).map Grid.toRows)
private def box27034_0_gram9_right : Option (Grid 12) := box27034_0_gram9_rightRows.map Grid.ofRows
private theorem box27034_0_gram9_right_eq : splitChild? row27034Orientation.signs box27034_0_gram9_run0 0 0 0 11 (-35259959176843) true = box27034_0_gram9_right := by decide +kernel

private def box27034_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram9_left.bind (run row27034Orientation.signs 3 0x631061b0b410))).map Grid.toRows)
private def box27034_0_gram10_run0 : Option (Grid 12) := box27034_0_gram10_run0Rows.map Grid.ofRows
private theorem box27034_0_gram10_run0_eq : (box27034_0_gram9_left.bind (run row27034Orientation.signs 3 0x631061b0b410)) = box27034_0_gram10_run0 := by decide +kernel

private theorem box27034_0_gram10_run : box27034_0_gram9_left.bind (run row27034Orientation.signs 3 0x631061b0b410) = box27034_0_gram10_run0 :=
  box27034_0_gram10_run0_eq

private def box27034_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram10_run0 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box27034_0_gram10_left : Option (Grid 12) := box27034_0_gram10_leftRows.map Grid.ofRows
private theorem box27034_0_gram10_left_eq : splitChild? row27034Orientation.signs box27034_0_gram10_run0 0 0 4 6 (-156520458802562) false = box27034_0_gram10_left := by decide +kernel

private def box27034_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram10_run0 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box27034_0_gram10_right : Option (Grid 12) := box27034_0_gram10_rightRows.map Grid.ofRows
private theorem box27034_0_gram10_right_eq : splitChild? row27034Orientation.signs box27034_0_gram10_run0 0 0 4 6 (-156520458802562) true = box27034_0_gram10_right := by decide +kernel

private def box27034_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram10_left.bind (run row27034Orientation.signs 26 0xb964b4906490b960b94090b4b084b9649083b480843098b480b4b964b480843080b4843080b484b3b340b3109364b140b4966394))).map Grid.toRows)
private def box27034_0_gram11_run0 : Option (Grid 12) := box27034_0_gram11_run0Rows.map Grid.ofRows
private theorem box27034_0_gram11_run0_eq : (box27034_0_gram10_left.bind (run row27034Orientation.signs 26 0xb964b4906490b960b94090b4b084b9649083b480843098b480b4b964b480843080b4843080b484b3b340b3109364b140b4966394)) = box27034_0_gram11_run0 := by decide +kernel

private theorem box27034_0_gram11_run : box27034_0_gram10_left.bind (run row27034Orientation.signs 26 0xb964b4906490b960b94090b4b084b9649083b480843098b480b4b964b480843080b4843080b484b3b340b3109364b140b4966394) = box27034_0_gram11_run0 :=
  box27034_0_gram11_run0_eq

def box27034_0_gram11 : Tree 12 := .close 26 0xb964b4906490b960b94090b4b084b9649083b480843098b480b4b964b480843080b4843080b484b3b340b3109364b140b4966394
private theorem box27034_0_gram11_checked : box27034_0_gram11.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram11_run (by decide +kernel)

private def box27034_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram10_right.bind (run row27034Orientation.signs 4 0x904342969364b460))).map Grid.toRows)
private def box27034_0_gram12_run0 : Option (Grid 12) := box27034_0_gram12_run0Rows.map Grid.ofRows
private theorem box27034_0_gram12_run0_eq : (box27034_0_gram10_right.bind (run row27034Orientation.signs 4 0x904342969364b460)) = box27034_0_gram12_run0 := by decide +kernel

private theorem box27034_0_gram12_run : box27034_0_gram10_right.bind (run row27034Orientation.signs 4 0x904342969364b460) = box27034_0_gram12_run0 :=
  box27034_0_gram12_run0_eq

private def box27034_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram12_run0 0 0 0 6 (48235534929428) false).map Grid.toRows)
private def box27034_0_gram12_left : Option (Grid 12) := box27034_0_gram12_leftRows.map Grid.ofRows
private theorem box27034_0_gram12_left_eq : splitChild? row27034Orientation.signs box27034_0_gram12_run0 0 0 0 6 (48235534929428) false = box27034_0_gram12_left := by decide +kernel

private def box27034_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram12_run0 0 0 0 6 (48235534929428) true).map Grid.toRows)
private def box27034_0_gram12_right : Option (Grid 12) := box27034_0_gram12_rightRows.map Grid.ofRows
private theorem box27034_0_gram12_right_eq : splitChild? row27034Orientation.signs box27034_0_gram12_run0 0 0 0 6 (48235534929428) true = box27034_0_gram12_right := by decide +kernel

private def box27034_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram12_left.bind (run row27034Orientation.signs 16 0xb083804384b0b340b49680b4b940843080b4846390628061b460634061406310))).map Grid.toRows)
private def box27034_0_gram13_run0 : Option (Grid 12) := box27034_0_gram13_run0Rows.map Grid.ofRows
private theorem box27034_0_gram13_run0_eq : (box27034_0_gram12_left.bind (run row27034Orientation.signs 16 0xb083804384b0b340b49680b4b940843080b4846390628061b460634061406310)) = box27034_0_gram13_run0 := by decide +kernel

private theorem box27034_0_gram13_run : box27034_0_gram12_left.bind (run row27034Orientation.signs 16 0xb083804384b0b340b49680b4b940843080b4846390628061b460634061406310) = box27034_0_gram13_run0 :=
  box27034_0_gram13_run0_eq

def box27034_0_gram13 : Tree 12 := .close 16 0xb083804384b0b340b49680b4b940843080b4846390628061b460634061406310
private theorem box27034_0_gram13_checked : box27034_0_gram13.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram13_run (by decide +kernel)

private def box27034_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram12_right.bind (run row27034Orientation.signs 7 0x80614260614042b061b0b2604260))).map Grid.toRows)
private def box27034_0_gram14_run0 : Option (Grid 12) := box27034_0_gram14_run0Rows.map Grid.ofRows
private theorem box27034_0_gram14_run0_eq : (box27034_0_gram12_right.bind (run row27034Orientation.signs 7 0x80614260614042b061b0b2604260)) = box27034_0_gram14_run0 := by decide +kernel

private theorem box27034_0_gram14_run : box27034_0_gram12_right.bind (run row27034Orientation.signs 7 0x80614260614042b061b0b2604260) = box27034_0_gram14_run0 :=
  box27034_0_gram14_run0_eq

private def box27034_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram14_run0 0 0 0 11 (-59201686999072) false).map Grid.toRows)
private def box27034_0_gram14_left : Option (Grid 12) := box27034_0_gram14_leftRows.map Grid.ofRows
private theorem box27034_0_gram14_left_eq : splitChild? row27034Orientation.signs box27034_0_gram14_run0 0 0 0 11 (-59201686999072) false = box27034_0_gram14_left := by decide +kernel

private def box27034_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram14_run0 0 0 0 11 (-59201686999072) true).map Grid.toRows)
private def box27034_0_gram14_right : Option (Grid 12) := box27034_0_gram14_rightRows.map Grid.ofRows
private theorem box27034_0_gram14_right_eq : splitChild? row27034Orientation.signs box27034_0_gram14_run0 0 0 0 11 (-59201686999072) true = box27034_0_gram14_right := by decide +kernel

private def box27034_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram14_left.bind (run row27034Orientation.signs 7 0x429692b4b964b48384b0b260b340))).map Grid.toRows)
private def box27034_0_gram15_run0 : Option (Grid 12) := box27034_0_gram15_run0Rows.map Grid.ofRows
private theorem box27034_0_gram15_run0_eq : (box27034_0_gram14_left.bind (run row27034Orientation.signs 7 0x429692b4b964b48384b0b260b340)) = box27034_0_gram15_run0 := by decide +kernel

private theorem box27034_0_gram15_run : box27034_0_gram14_left.bind (run row27034Orientation.signs 7 0x429692b4b964b48384b0b260b340) = box27034_0_gram15_run0 :=
  box27034_0_gram15_run0_eq

def box27034_0_gram15 : Tree 12 := .close 7 0x429692b4b964b48384b0b260b340
private theorem box27034_0_gram15_checked : box27034_0_gram15.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram15_run (by decide +kernel)

private def box27034_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram14_right.bind (run row27034Orientation.signs 12 0xb083804384b080b4b483b340843080b484b3b483b340b460))).map Grid.toRows)
private def box27034_0_gram16_run0 : Option (Grid 12) := box27034_0_gram16_run0Rows.map Grid.ofRows
private theorem box27034_0_gram16_run0_eq : (box27034_0_gram14_right.bind (run row27034Orientation.signs 12 0xb083804384b080b4b483b340843080b484b3b483b340b460)) = box27034_0_gram16_run0 := by decide +kernel

private theorem box27034_0_gram16_run : box27034_0_gram14_right.bind (run row27034Orientation.signs 12 0xb083804384b080b4b483b340843080b484b3b483b340b460) = box27034_0_gram16_run0 :=
  box27034_0_gram16_run0_eq

def box27034_0_gram16 : Tree 12 := .close 12 0xb083804384b080b4b483b340843080b484b3b483b340b460
private theorem box27034_0_gram16_checked : box27034_0_gram16.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram16_run (by decide +kernel)

def box27034_0_gram14 : Tree 12 := .split 7 0x80614260614042b061b0b2604260 0 11 (-59201686999072) box27034_0_gram15 box27034_0_gram16
private theorem box27034_0_gram14_checked : box27034_0_gram14.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram14_run box27034_0_gram14_left_eq box27034_0_gram14_right_eq box27034_0_gram15_checked box27034_0_gram16_checked

def box27034_0_gram12 : Tree 12 := .split 4 0x904342969364b460 0 6 (48235534929428) box27034_0_gram13 box27034_0_gram14
private theorem box27034_0_gram12_checked : box27034_0_gram12.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram10_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram12_run box27034_0_gram12_left_eq box27034_0_gram12_right_eq box27034_0_gram13_checked box27034_0_gram14_checked

def box27034_0_gram10 : Tree 12 := .split 3 0x631061b0b410 4 6 (-156520458802562) box27034_0_gram11 box27034_0_gram12
private theorem box27034_0_gram10_checked : box27034_0_gram10.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram10_run box27034_0_gram10_left_eq box27034_0_gram10_right_eq box27034_0_gram11_checked box27034_0_gram12_checked

private def box27034_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram9_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_0_gram17_run0 : Option (Grid 12) := box27034_0_gram17_run0Rows.map Grid.ofRows
private theorem box27034_0_gram17_run0_eq : (box27034_0_gram9_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_0_gram17_run0 := by decide +kernel

private theorem box27034_0_gram17_run : box27034_0_gram9_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_0_gram17_run0 :=
  box27034_0_gram17_run0_eq

private def box27034_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram17_run0 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box27034_0_gram17_left : Option (Grid 12) := box27034_0_gram17_leftRows.map Grid.ofRows
private theorem box27034_0_gram17_left_eq : splitChild? row27034Orientation.signs box27034_0_gram17_run0 0 0 4 6 (-156520458802562) false = box27034_0_gram17_left := by decide +kernel

private def box27034_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram17_run0 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box27034_0_gram17_right : Option (Grid 12) := box27034_0_gram17_rightRows.map Grid.ofRows
private theorem box27034_0_gram17_right_eq : splitChild? row27034Orientation.signs box27034_0_gram17_run0 0 0 4 6 (-156520458802562) true = box27034_0_gram17_right := by decide +kernel

private def box27034_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram17_left.bind (run row27034Orientation.signs 2 0xb496b460))).map Grid.toRows)
private def box27034_0_gram18_run0 : Option (Grid 12) := box27034_0_gram18_run0Rows.map Grid.ofRows
private theorem box27034_0_gram18_run0_eq : (box27034_0_gram17_left.bind (run row27034Orientation.signs 2 0xb496b460)) = box27034_0_gram18_run0 := by decide +kernel

private theorem box27034_0_gram18_run : box27034_0_gram17_left.bind (run row27034Orientation.signs 2 0xb496b460) = box27034_0_gram18_run0 :=
  box27034_0_gram18_run0_eq

private def box27034_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram18_run0 0 0 0 6 (48235534929428) false).map Grid.toRows)
private def box27034_0_gram18_left : Option (Grid 12) := box27034_0_gram18_leftRows.map Grid.ofRows
private theorem box27034_0_gram18_left_eq : splitChild? row27034Orientation.signs box27034_0_gram18_run0 0 0 0 6 (48235534929428) false = box27034_0_gram18_left := by decide +kernel

private def box27034_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram18_run0 0 0 0 6 (48235534929428) true).map Grid.toRows)
private def box27034_0_gram18_right : Option (Grid 12) := box27034_0_gram18_rightRows.map Grid.ofRows
private theorem box27034_0_gram18_right_eq : splitChild? row27034Orientation.signs box27034_0_gram18_run0 0 0 0 6 (48235534929428) true = box27034_0_gram18_right := by decide +kernel

private def box27034_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram18_left.bind (run row27034Orientation.signs 7 0xb96464b0b94090b6b49664b0b460))).map Grid.toRows)
private def box27034_0_gram19_run0 : Option (Grid 12) := box27034_0_gram19_run0Rows.map Grid.ofRows
private theorem box27034_0_gram19_run0_eq : (box27034_0_gram18_left.bind (run row27034Orientation.signs 7 0xb96464b0b94090b6b49664b0b460)) = box27034_0_gram19_run0 := by decide +kernel

private theorem box27034_0_gram19_run : box27034_0_gram18_left.bind (run row27034Orientation.signs 7 0xb96464b0b94090b6b49664b0b460) = box27034_0_gram19_run0 :=
  box27034_0_gram19_run0_eq

def box27034_0_gram19 : Tree 12 := .close 7 0xb96464b0b94090b6b49664b0b460
private theorem box27034_0_gram19_checked : box27034_0_gram19.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram19_run (by decide +kernel)

private theorem box27034_0_gram20_run : box27034_0_gram18_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram18_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram18_right

private def box27034_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram18_right 0 0 0 11 (-11318231354614) false).map Grid.toRows)
private def box27034_0_gram20_left : Option (Grid 12) := box27034_0_gram20_leftRows.map Grid.ofRows
private theorem box27034_0_gram20_left_eq : splitChild? row27034Orientation.signs box27034_0_gram18_right 0 0 0 11 (-11318231354614) false = box27034_0_gram20_left := by decide +kernel

private def box27034_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram18_right 0 0 0 11 (-11318231354614) true).map Grid.toRows)
private def box27034_0_gram20_right : Option (Grid 12) := box27034_0_gram20_rightRows.map Grid.ofRows
private theorem box27034_0_gram20_right_eq : splitChild? row27034Orientation.signs box27034_0_gram18_right 0 0 0 11 (-11318231354614) true = box27034_0_gram20_right := by decide +kernel

private def box27034_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram20_left.bind (run row27034Orientation.signs 6 0x904393646340631061b0b140))).map Grid.toRows)
private def box27034_0_gram21_run0 : Option (Grid 12) := box27034_0_gram21_run0Rows.map Grid.ofRows
private theorem box27034_0_gram21_run0_eq : (box27034_0_gram20_left.bind (run row27034Orientation.signs 6 0x904393646340631061b0b140)) = box27034_0_gram21_run0 := by decide +kernel

private theorem box27034_0_gram21_run : box27034_0_gram20_left.bind (run row27034Orientation.signs 6 0x904393646340631061b0b140) = box27034_0_gram21_run0 :=
  box27034_0_gram21_run0_eq

private def box27034_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram21_run0 0 0 4 6 (-180338888924004) false).map Grid.toRows)
private def box27034_0_gram21_left : Option (Grid 12) := box27034_0_gram21_leftRows.map Grid.ofRows
private theorem box27034_0_gram21_left_eq : splitChild? row27034Orientation.signs box27034_0_gram21_run0 0 0 4 6 (-180338888924004) false = box27034_0_gram21_left := by decide +kernel

private def box27034_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram21_run0 0 0 4 6 (-180338888924004) true).map Grid.toRows)
private def box27034_0_gram21_right : Option (Grid 12) := box27034_0_gram21_rightRows.map Grid.ofRows
private theorem box27034_0_gram21_right_eq : splitChild? row27034Orientation.signs box27034_0_gram21_run0 0 0 4 6 (-180338888924004) true = box27034_0_gram21_right := by decide +kernel

private def box27034_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram21_left.bind (run row27034Orientation.signs 3 0x964090b4b964))).map Grid.toRows)
private def box27034_0_gram22_run0 : Option (Grid 12) := box27034_0_gram22_run0Rows.map Grid.ofRows
private theorem box27034_0_gram22_run0_eq : (box27034_0_gram21_left.bind (run row27034Orientation.signs 3 0x964090b4b964)) = box27034_0_gram22_run0 := by decide +kernel

private theorem box27034_0_gram22_run : box27034_0_gram21_left.bind (run row27034Orientation.signs 3 0x964090b4b964) = box27034_0_gram22_run0 :=
  box27034_0_gram22_run0_eq

def box27034_0_gram22 : Tree 12 := .close 3 0x964090b4b964
private theorem box27034_0_gram22_checked : box27034_0_gram22.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram22_run (by decide +kernel)

private def box27034_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram21_right.bind (run row27034Orientation.signs 3 0xb094b964b460))).map Grid.toRows)
private def box27034_0_gram23_run0 : Option (Grid 12) := box27034_0_gram23_run0Rows.map Grid.ofRows
private theorem box27034_0_gram23_run0_eq : (box27034_0_gram21_right.bind (run row27034Orientation.signs 3 0xb094b964b460)) = box27034_0_gram23_run0 := by decide +kernel

private theorem box27034_0_gram23_run : box27034_0_gram21_right.bind (run row27034Orientation.signs 3 0xb094b964b460) = box27034_0_gram23_run0 :=
  box27034_0_gram23_run0_eq

def box27034_0_gram23 : Tree 12 := .close 3 0xb094b964b460
private theorem box27034_0_gram23_checked : box27034_0_gram23.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram21_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram23_run (by decide +kernel)

def box27034_0_gram21 : Tree 12 := .split 6 0x904393646340631061b0b140 4 6 (-180338888924004) box27034_0_gram22 box27034_0_gram23
private theorem box27034_0_gram21_checked : box27034_0_gram21.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram20_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram21_run box27034_0_gram21_left_eq box27034_0_gram21_right_eq box27034_0_gram22_checked box27034_0_gram23_checked

private def box27034_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram20_right.bind (run row27034Orientation.signs 3 0xb496b940b460))).map Grid.toRows)
private def box27034_0_gram24_run0 : Option (Grid 12) := box27034_0_gram24_run0Rows.map Grid.ofRows
private theorem box27034_0_gram24_run0_eq : (box27034_0_gram20_right.bind (run row27034Orientation.signs 3 0xb496b940b460)) = box27034_0_gram24_run0 := by decide +kernel

private theorem box27034_0_gram24_run : box27034_0_gram20_right.bind (run row27034Orientation.signs 3 0xb496b940b460) = box27034_0_gram24_run0 :=
  box27034_0_gram24_run0_eq

def box27034_0_gram24 : Tree 12 := .close 3 0xb496b940b460
private theorem box27034_0_gram24_checked : box27034_0_gram24.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram24_run (by decide +kernel)

def box27034_0_gram20 : Tree 12 := .split 0 0x0 0 11 (-11318231354614) box27034_0_gram21 box27034_0_gram24
private theorem box27034_0_gram20_checked : box27034_0_gram20.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram18_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram20_run box27034_0_gram20_left_eq box27034_0_gram20_right_eq box27034_0_gram21_checked box27034_0_gram24_checked

def box27034_0_gram18 : Tree 12 := .split 2 0xb496b460 0 6 (48235534929428) box27034_0_gram19 box27034_0_gram20
private theorem box27034_0_gram18_checked : box27034_0_gram18.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram17_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram18_run box27034_0_gram18_left_eq box27034_0_gram18_right_eq box27034_0_gram19_checked box27034_0_gram20_checked

private def box27034_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram17_right.bind (run row27034Orientation.signs 5 0xb964b940b496b940b460))).map Grid.toRows)
private def box27034_0_gram25_run0 : Option (Grid 12) := box27034_0_gram25_run0Rows.map Grid.ofRows
private theorem box27034_0_gram25_run0_eq : (box27034_0_gram17_right.bind (run row27034Orientation.signs 5 0xb964b940b496b940b460)) = box27034_0_gram25_run0 := by decide +kernel

private theorem box27034_0_gram25_run : box27034_0_gram17_right.bind (run row27034Orientation.signs 5 0xb964b940b496b940b460) = box27034_0_gram25_run0 :=
  box27034_0_gram25_run0_eq

def box27034_0_gram25 : Tree 12 := .close 5 0xb964b940b496b940b460
private theorem box27034_0_gram25_checked : box27034_0_gram25.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram25_run (by decide +kernel)

def box27034_0_gram17 : Tree 12 := .split 1 0xb410 4 6 (-156520458802562) box27034_0_gram18 box27034_0_gram25
private theorem box27034_0_gram17_checked : box27034_0_gram17.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram17_run box27034_0_gram17_left_eq box27034_0_gram17_right_eq box27034_0_gram18_checked box27034_0_gram25_checked

def box27034_0_gram9 : Tree 12 := .split 2 0x90626140 0 11 (-35259959176843) box27034_0_gram10 box27034_0_gram17
private theorem box27034_0_gram9_checked : box27034_0_gram9.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram9_run box27034_0_gram9_left_eq box27034_0_gram9_right_eq box27034_0_gram10_checked box27034_0_gram17_checked

private theorem box27034_0_gram26_run : box27034_0_gram8_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram8_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram8_right

private def box27034_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram8_right 0 0 0 11 (-35259959176843) false).map Grid.toRows)
private def box27034_0_gram26_left : Option (Grid 12) := box27034_0_gram26_leftRows.map Grid.ofRows
private theorem box27034_0_gram26_left_eq : splitChild? row27034Orientation.signs box27034_0_gram8_right 0 0 0 11 (-35259959176843) false = box27034_0_gram26_left := by decide +kernel

private def box27034_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram8_right 0 0 0 11 (-35259959176843) true).map Grid.toRows)
private def box27034_0_gram26_right : Option (Grid 12) := box27034_0_gram26_rightRows.map Grid.ofRows
private theorem box27034_0_gram26_right_eq : splitChild? row27034Orientation.signs box27034_0_gram8_right 0 0 0 11 (-35259959176843) true = box27034_0_gram26_right := by decide +kernel

private def box27034_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram26_left.bind (run row27034Orientation.signs 8 0x631060b2b260614060b261b0b410b210))).map Grid.toRows)
private def box27034_0_gram27_run0 : Option (Grid 12) := box27034_0_gram27_run0Rows.map Grid.ofRows
private theorem box27034_0_gram27_run0_eq : (box27034_0_gram26_left.bind (run row27034Orientation.signs 8 0x631060b2b260614060b261b0b410b210)) = box27034_0_gram27_run0 := by decide +kernel

private theorem box27034_0_gram27_run : box27034_0_gram26_left.bind (run row27034Orientation.signs 8 0x631060b2b260614060b261b0b410b210) = box27034_0_gram27_run0 :=
  box27034_0_gram27_run0_eq

private def box27034_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram27_run0 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box27034_0_gram27_left : Option (Grid 12) := box27034_0_gram27_leftRows.map Grid.ofRows
private theorem box27034_0_gram27_left_eq : splitChild? row27034Orientation.signs box27034_0_gram27_run0 0 0 4 6 (-156520458802562) false = box27034_0_gram27_left := by decide +kernel

private def box27034_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram27_run0 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box27034_0_gram27_right : Option (Grid 12) := box27034_0_gram27_rightRows.map Grid.ofRows
private theorem box27034_0_gram27_right_eq : splitChild? row27034Orientation.signs box27034_0_gram27_run0 0 0 4 6 (-156520458802562) true = box27034_0_gram27_right := by decide +kernel

private def box27034_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram27_left.bind (run row27034Orientation.signs 23 0x906292b1b26191b090b4b084b964b4802160b1406140843080b4b480843090b680b484b3b340b341b140b964b460))).map Grid.toRows)
private def box27034_0_gram28_run0 : Option (Grid 12) := box27034_0_gram28_run0Rows.map Grid.ofRows
private theorem box27034_0_gram28_run0_eq : (box27034_0_gram27_left.bind (run row27034Orientation.signs 23 0x906292b1b26191b090b4b084b964b4802160b1406140843080b4b480843090b680b484b3b340b341b140b964b460)) = box27034_0_gram28_run0 := by decide +kernel

private theorem box27034_0_gram28_run : box27034_0_gram27_left.bind (run row27034Orientation.signs 23 0x906292b1b26191b090b4b084b964b4802160b1406140843080b4b480843090b680b484b3b340b341b140b964b460) = box27034_0_gram28_run0 :=
  box27034_0_gram28_run0_eq

def box27034_0_gram28 : Tree 12 := .close 23 0x906292b1b26191b090b4b084b964b4802160b1406140843080b4b480843090b680b484b3b340b341b140b964b460
private theorem box27034_0_gram28_checked : box27034_0_gram28.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram27_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram28_run (by decide +kernel)

private def box27034_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram27_right.bind (run row27034Orientation.signs 3 0x914393646340))).map Grid.toRows)
private def box27034_0_gram29_run0 : Option (Grid 12) := box27034_0_gram29_run0Rows.map Grid.ofRows
private theorem box27034_0_gram29_run0_eq : (box27034_0_gram27_right.bind (run row27034Orientation.signs 3 0x914393646340)) = box27034_0_gram29_run0 := by decide +kernel

private theorem box27034_0_gram29_run : box27034_0_gram27_right.bind (run row27034Orientation.signs 3 0x914393646340) = box27034_0_gram29_run0 :=
  box27034_0_gram29_run0_eq

private def box27034_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram29_run0 0 0 0 6 (106855767224695) false).map Grid.toRows)
private def box27034_0_gram29_left : Option (Grid 12) := box27034_0_gram29_leftRows.map Grid.ofRows
private theorem box27034_0_gram29_left_eq : splitChild? row27034Orientation.signs box27034_0_gram29_run0 0 0 0 6 (106855767224695) false = box27034_0_gram29_left := by decide +kernel

private def box27034_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram29_run0 0 0 0 6 (106855767224695) true).map Grid.toRows)
private def box27034_0_gram29_right : Option (Grid 12) := box27034_0_gram29_rightRows.map Grid.ofRows
private theorem box27034_0_gram29_right_eq : splitChild? row27034Orientation.signs box27034_0_gram29_run0 0 0 0 6 (106855767224695) true = box27034_0_gram29_right := by decide +kernel

private def box27034_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram29_left.bind (run row27034Orientation.signs 9 0x914393644260631032104231426021606140))).map Grid.toRows)
private def box27034_0_gram30_run0 : Option (Grid 12) := box27034_0_gram30_run0Rows.map Grid.ofRows
private theorem box27034_0_gram30_run0_eq : (box27034_0_gram29_left.bind (run row27034Orientation.signs 9 0x914393644260631032104231426021606140)) = box27034_0_gram30_run0 := by decide +kernel

private theorem box27034_0_gram30_run : box27034_0_gram29_left.bind (run row27034Orientation.signs 9 0x914393644260631032104231426021606140) = box27034_0_gram30_run0 :=
  box27034_0_gram30_run0_eq

private def box27034_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram30_run0 0 0 0 11 (-59201686999072) false).map Grid.toRows)
private def box27034_0_gram30_left : Option (Grid 12) := box27034_0_gram30_leftRows.map Grid.ofRows
private theorem box27034_0_gram30_left_eq : splitChild? row27034Orientation.signs box27034_0_gram30_run0 0 0 0 11 (-59201686999072) false = box27034_0_gram30_left := by decide +kernel

private def box27034_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram30_run0 0 0 0 11 (-59201686999072) true).map Grid.toRows)
private def box27034_0_gram30_right : Option (Grid 12) := box27034_0_gram30_rightRows.map Grid.ofRows
private theorem box27034_0_gram30_right_eq : splitChild? row27034Orientation.signs box27034_0_gram30_run0 0 0 0 11 (-59201686999072) true = box27034_0_gram30_right := by decide +kernel

private def box27034_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram30_left.bind (run row27034Orientation.signs 6 0xb48384b0b460b340b410b310))).map Grid.toRows)
private def box27034_0_gram31_run0 : Option (Grid 12) := box27034_0_gram31_run0Rows.map Grid.ofRows
private theorem box27034_0_gram31_run0_eq : (box27034_0_gram30_left.bind (run row27034Orientation.signs 6 0xb48384b0b460b340b410b310)) = box27034_0_gram31_run0 := by decide +kernel

private theorem box27034_0_gram31_run : box27034_0_gram30_left.bind (run row27034Orientation.signs 6 0xb48384b0b460b340b410b310) = box27034_0_gram31_run0 :=
  box27034_0_gram31_run0_eq

def box27034_0_gram31 : Tree 12 := .close 6 0xb48384b0b460b340b410b310
private theorem box27034_0_gram31_checked : box27034_0_gram31.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram30_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram31_run (by decide +kernel)

private def box27034_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram30_right.bind (run row27034Orientation.signs 9 0x64204296923132b021b0b260b340b410b310))).map Grid.toRows)
private def box27034_0_gram32_run0 : Option (Grid 12) := box27034_0_gram32_run0Rows.map Grid.ofRows
private theorem box27034_0_gram32_run0_eq : (box27034_0_gram30_right.bind (run row27034Orientation.signs 9 0x64204296923132b021b0b260b340b410b310)) = box27034_0_gram32_run0 := by decide +kernel

private theorem box27034_0_gram32_run : box27034_0_gram30_right.bind (run row27034Orientation.signs 9 0x64204296923132b021b0b260b340b410b310) = box27034_0_gram32_run0 :=
  box27034_0_gram32_run0_eq

def box27034_0_gram32 : Tree 12 := .close 9 0x64204296923132b021b0b260b340b410b310
private theorem box27034_0_gram32_checked : box27034_0_gram32.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram30_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram32_run (by decide +kernel)

def box27034_0_gram30 : Tree 12 := .split 9 0x914393644260631032104231426021606140 0 11 (-59201686999072) box27034_0_gram31 box27034_0_gram32
private theorem box27034_0_gram30_checked : box27034_0_gram30.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram29_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram30_run box27034_0_gram30_left_eq box27034_0_gram30_right_eq box27034_0_gram31_checked box27034_0_gram32_checked

private def box27034_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram29_right.bind (run row27034Orientation.signs 17 0xb094b964906460b29062923132b021b0b460b2602160b3406140b31060b2b062b260))).map Grid.toRows)
private def box27034_0_gram33_run0 : Option (Grid 12) := box27034_0_gram33_run0Rows.map Grid.ofRows
private theorem box27034_0_gram33_run0_eq : (box27034_0_gram29_right.bind (run row27034Orientation.signs 17 0xb094b964906460b29062923132b021b0b460b2602160b3406140b31060b2b062b260)) = box27034_0_gram33_run0 := by decide +kernel

private theorem box27034_0_gram33_run : box27034_0_gram29_right.bind (run row27034Orientation.signs 17 0xb094b964906460b29062923132b021b0b460b2602160b3406140b31060b2b062b260) = box27034_0_gram33_run0 :=
  box27034_0_gram33_run0_eq

def box27034_0_gram33 : Tree 12 := .close 17 0xb094b964906460b29062923132b021b0b460b2602160b3406140b31060b2b062b260
private theorem box27034_0_gram33_checked : box27034_0_gram33.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram29_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram33_run (by decide +kernel)

def box27034_0_gram29 : Tree 12 := .split 3 0x914393646340 0 6 (106855767224695) box27034_0_gram30 box27034_0_gram33
private theorem box27034_0_gram29_checked : box27034_0_gram29.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram27_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram29_run box27034_0_gram29_left_eq box27034_0_gram29_right_eq box27034_0_gram30_checked box27034_0_gram33_checked

def box27034_0_gram27 : Tree 12 := .split 8 0x631060b2b260614060b261b0b410b210 4 6 (-156520458802562) box27034_0_gram28 box27034_0_gram29
private theorem box27034_0_gram27_checked : box27034_0_gram27.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram26_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram27_run box27034_0_gram27_left_eq box27034_0_gram27_right_eq box27034_0_gram28_checked box27034_0_gram29_checked

private def box27034_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram26_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_0_gram34_run0 : Option (Grid 12) := box27034_0_gram34_run0Rows.map Grid.ofRows
private theorem box27034_0_gram34_run0_eq : (box27034_0_gram26_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_0_gram34_run0 := by decide +kernel

private theorem box27034_0_gram34_run : box27034_0_gram26_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_0_gram34_run0 :=
  box27034_0_gram34_run0_eq

private def box27034_0_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram34_run0 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box27034_0_gram34_left : Option (Grid 12) := box27034_0_gram34_leftRows.map Grid.ofRows
private theorem box27034_0_gram34_left_eq : splitChild? row27034Orientation.signs box27034_0_gram34_run0 0 0 4 6 (-156520458802562) false = box27034_0_gram34_left := by decide +kernel

private def box27034_0_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram34_run0 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box27034_0_gram34_right : Option (Grid 12) := box27034_0_gram34_rightRows.map Grid.ofRows
private theorem box27034_0_gram34_right_eq : splitChild? row27034Orientation.signs box27034_0_gram34_run0 0 0 4 6 (-156520458802562) true = box27034_0_gram34_right := by decide +kernel

private def box27034_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram34_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_0_gram35_run0 : Option (Grid 12) := box27034_0_gram35_run0Rows.map Grid.ofRows
private theorem box27034_0_gram35_run0_eq : (box27034_0_gram34_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_0_gram35_run0 := by decide +kernel

private theorem box27034_0_gram35_run : box27034_0_gram34_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_0_gram35_run0 :=
  box27034_0_gram35_run0_eq

private def box27034_0_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram35_run0 0 0 0 6 (116736965685092) false).map Grid.toRows)
private def box27034_0_gram35_left : Option (Grid 12) := box27034_0_gram35_leftRows.map Grid.ofRows
private theorem box27034_0_gram35_left_eq : splitChild? row27034Orientation.signs box27034_0_gram35_run0 0 0 0 6 (116736965685092) false = box27034_0_gram35_left := by decide +kernel

private def box27034_0_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram35_run0 0 0 0 6 (116736965685092) true).map Grid.toRows)
private def box27034_0_gram35_right : Option (Grid 12) := box27034_0_gram35_rightRows.map Grid.ofRows
private theorem box27034_0_gram35_right_eq : splitChild? row27034Orientation.signs box27034_0_gram35_run0 0 0 0 6 (116736965685092) true = box27034_0_gram35_right := by decide +kernel

private def box27034_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram35_left.bind (run row27034Orientation.signs 3 0x936490624260))).map Grid.toRows)
private def box27034_0_gram36_run0 : Option (Grid 12) := box27034_0_gram36_run0Rows.map Grid.ofRows
private theorem box27034_0_gram36_run0_eq : (box27034_0_gram35_left.bind (run row27034Orientation.signs 3 0x936490624260)) = box27034_0_gram36_run0 := by decide +kernel

private theorem box27034_0_gram36_run : box27034_0_gram35_left.bind (run row27034Orientation.signs 3 0x936490624260) = box27034_0_gram36_run0 :=
  box27034_0_gram36_run0_eq

private def box27034_0_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram36_run0 0 0 0 11 (-11318231354614) false).map Grid.toRows)
private def box27034_0_gram36_left : Option (Grid 12) := box27034_0_gram36_leftRows.map Grid.ofRows
private theorem box27034_0_gram36_left_eq : splitChild? row27034Orientation.signs box27034_0_gram36_run0 0 0 0 11 (-11318231354614) false = box27034_0_gram36_left := by decide +kernel

private def box27034_0_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram36_run0 0 0 0 11 (-11318231354614) true).map Grid.toRows)
private def box27034_0_gram36_right : Option (Grid 12) := box27034_0_gram36_rightRows.map Grid.ofRows
private theorem box27034_0_gram36_right_eq : splitChild? row27034Orientation.signs box27034_0_gram36_run0 0 0 0 11 (-11318231354614) true = box27034_0_gram36_right := by decide +kernel

private def box27034_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram36_left.bind (run row27034Orientation.signs 6 0x90439364631061b0b260b410))).map Grid.toRows)
private def box27034_0_gram37_run0 : Option (Grid 12) := box27034_0_gram37_run0Rows.map Grid.ofRows
private theorem box27034_0_gram37_run0_eq : (box27034_0_gram36_left.bind (run row27034Orientation.signs 6 0x90439364631061b0b260b410)) = box27034_0_gram37_run0 := by decide +kernel

private theorem box27034_0_gram37_run : box27034_0_gram36_left.bind (run row27034Orientation.signs 6 0x90439364631061b0b260b410) = box27034_0_gram37_run0 :=
  box27034_0_gram37_run0_eq

private def box27034_0_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram37_run0 0 0 4 6 (-180338888924004) false).map Grid.toRows)
private def box27034_0_gram37_left : Option (Grid 12) := box27034_0_gram37_leftRows.map Grid.ofRows
private theorem box27034_0_gram37_left_eq : splitChild? row27034Orientation.signs box27034_0_gram37_run0 0 0 4 6 (-180338888924004) false = box27034_0_gram37_left := by decide +kernel

private def box27034_0_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram37_run0 0 0 4 6 (-180338888924004) true).map Grid.toRows)
private def box27034_0_gram37_right : Option (Grid 12) := box27034_0_gram37_rightRows.map Grid.ofRows
private theorem box27034_0_gram37_right_eq : splitChild? row27034Orientation.signs box27034_0_gram37_run0 0 0 4 6 (-180338888924004) true = box27034_0_gram37_right := by decide +kernel

private def box27034_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram37_left.bind (run row27034Orientation.signs 10 0x92b0b290b9609240b92092b690b4b96442b0b460))).map Grid.toRows)
private def box27034_0_gram38_run0 : Option (Grid 12) := box27034_0_gram38_run0Rows.map Grid.ofRows
private theorem box27034_0_gram38_run0_eq : (box27034_0_gram37_left.bind (run row27034Orientation.signs 10 0x92b0b290b9609240b92092b690b4b96442b0b460)) = box27034_0_gram38_run0 := by decide +kernel

private theorem box27034_0_gram38_run : box27034_0_gram37_left.bind (run row27034Orientation.signs 10 0x92b0b290b9609240b92092b690b4b96442b0b460) = box27034_0_gram38_run0 :=
  box27034_0_gram38_run0_eq

def box27034_0_gram38 : Tree 12 := .close 10 0x92b0b290b9609240b92092b690b4b96442b0b460
private theorem box27034_0_gram38_checked : box27034_0_gram38.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram37_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram38_run (by decide +kernel)

private def box27034_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram37_right.bind (run row27034Orientation.signs 6 0x906292b0b96090b4b964b460))).map Grid.toRows)
private def box27034_0_gram39_run0 : Option (Grid 12) := box27034_0_gram39_run0Rows.map Grid.ofRows
private theorem box27034_0_gram39_run0_eq : (box27034_0_gram37_right.bind (run row27034Orientation.signs 6 0x906292b0b96090b4b964b460)) = box27034_0_gram39_run0 := by decide +kernel

private theorem box27034_0_gram39_run : box27034_0_gram37_right.bind (run row27034Orientation.signs 6 0x906292b0b96090b4b964b460) = box27034_0_gram39_run0 :=
  box27034_0_gram39_run0_eq

def box27034_0_gram39 : Tree 12 := .close 6 0x906292b0b96090b4b964b460
private theorem box27034_0_gram39_checked : box27034_0_gram39.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram37_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram39_run (by decide +kernel)

def box27034_0_gram37 : Tree 12 := .split 6 0x90439364631061b0b260b410 4 6 (-180338888924004) box27034_0_gram38 box27034_0_gram39
private theorem box27034_0_gram37_checked : box27034_0_gram37.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram36_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram37_run box27034_0_gram37_left_eq box27034_0_gram37_right_eq box27034_0_gram38_checked box27034_0_gram39_checked

private def box27034_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram36_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_0_gram40_run0 : Option (Grid 12) := box27034_0_gram40_run0Rows.map Grid.ofRows
private theorem box27034_0_gram40_run0_eq : (box27034_0_gram36_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_0_gram40_run0 := by decide +kernel

private theorem box27034_0_gram40_run : box27034_0_gram36_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_0_gram40_run0 :=
  box27034_0_gram40_run0_eq

private def box27034_0_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram40_run0 0 0 4 6 (-180338888924004) false).map Grid.toRows)
private def box27034_0_gram40_left : Option (Grid 12) := box27034_0_gram40_leftRows.map Grid.ofRows
private theorem box27034_0_gram40_left_eq : splitChild? row27034Orientation.signs box27034_0_gram40_run0 0 0 4 6 (-180338888924004) false = box27034_0_gram40_left := by decide +kernel

private def box27034_0_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram40_run0 0 0 4 6 (-180338888924004) true).map Grid.toRows)
private def box27034_0_gram40_right : Option (Grid 12) := box27034_0_gram40_rightRows.map Grid.ofRows
private theorem box27034_0_gram40_right_eq : splitChild? row27034Orientation.signs box27034_0_gram40_run0 0 0 4 6 (-180338888924004) true = box27034_0_gram40_right := by decide +kernel

private def box27034_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram40_left.bind (run row27034Orientation.signs 8 0xb094b964906292b690b6b496b964b460))).map Grid.toRows)
private def box27034_0_gram41_run0 : Option (Grid 12) := box27034_0_gram41_run0Rows.map Grid.ofRows
private theorem box27034_0_gram41_run0_eq : (box27034_0_gram40_left.bind (run row27034Orientation.signs 8 0xb094b964906292b690b6b496b964b460)) = box27034_0_gram41_run0 := by decide +kernel

private theorem box27034_0_gram41_run : box27034_0_gram40_left.bind (run row27034Orientation.signs 8 0xb094b964906292b690b6b496b964b460) = box27034_0_gram41_run0 :=
  box27034_0_gram41_run0_eq

def box27034_0_gram41 : Tree 12 := .close 8 0xb094b964906292b690b6b496b964b460
private theorem box27034_0_gram41_checked : box27034_0_gram41.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram40_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram41_run (by decide +kernel)

private def box27034_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram40_right.bind (run row27034Orientation.signs 7 0xb92092b690b4b9649063b4606340))).map Grid.toRows)
private def box27034_0_gram42_run0 : Option (Grid 12) := box27034_0_gram42_run0Rows.map Grid.ofRows
private theorem box27034_0_gram42_run0_eq : (box27034_0_gram40_right.bind (run row27034Orientation.signs 7 0xb92092b690b4b9649063b4606340)) = box27034_0_gram42_run0 := by decide +kernel

private theorem box27034_0_gram42_run : box27034_0_gram40_right.bind (run row27034Orientation.signs 7 0xb92092b690b4b9649063b4606340) = box27034_0_gram42_run0 :=
  box27034_0_gram42_run0_eq

def box27034_0_gram42 : Tree 12 := .close 7 0xb92092b690b4b9649063b4606340
private theorem box27034_0_gram42_checked : box27034_0_gram42.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram40_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram42_run (by decide +kernel)

def box27034_0_gram40 : Tree 12 := .split 1 0xb260 4 6 (-180338888924004) box27034_0_gram41 box27034_0_gram42
private theorem box27034_0_gram40_checked : box27034_0_gram40.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram36_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram40_run box27034_0_gram40_left_eq box27034_0_gram40_right_eq box27034_0_gram41_checked box27034_0_gram42_checked

def box27034_0_gram36 : Tree 12 := .split 3 0x936490624260 0 11 (-11318231354614) box27034_0_gram37 box27034_0_gram40
private theorem box27034_0_gram36_checked : box27034_0_gram36.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram35_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram36_run box27034_0_gram36_left_eq box27034_0_gram36_right_eq box27034_0_gram37_checked box27034_0_gram40_checked

private def box27034_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram35_right.bind (run row27034Orientation.signs 3 0x906290b660b2))).map Grid.toRows)
private def box27034_0_gram43_run0 : Option (Grid 12) := box27034_0_gram43_run0Rows.map Grid.ofRows
private theorem box27034_0_gram43_run0_eq : (box27034_0_gram35_right.bind (run row27034Orientation.signs 3 0x906290b660b2)) = box27034_0_gram43_run0 := by decide +kernel

private theorem box27034_0_gram43_run : box27034_0_gram35_right.bind (run row27034Orientation.signs 3 0x906290b660b2) = box27034_0_gram43_run0 :=
  box27034_0_gram43_run0_eq

private def box27034_0_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram43_run0 0 0 0 11 (-11318231354614) false).map Grid.toRows)
private def box27034_0_gram43_left : Option (Grid 12) := box27034_0_gram43_leftRows.map Grid.ofRows
private theorem box27034_0_gram43_left_eq : splitChild? row27034Orientation.signs box27034_0_gram43_run0 0 0 0 11 (-11318231354614) false = box27034_0_gram43_left := by decide +kernel

private def box27034_0_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram43_run0 0 0 0 11 (-11318231354614) true).map Grid.toRows)
private def box27034_0_gram43_right : Option (Grid 12) := box27034_0_gram43_rightRows.map Grid.ofRows
private theorem box27034_0_gram43_right_eq : splitChild? row27034Orientation.signs box27034_0_gram43_run0 0 0 0 11 (-11318231354614) true = box27034_0_gram43_right := by decide +kernel

private def box27034_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram43_left.bind (run row27034Orientation.signs 11 0x906292b0b960b26092b690b4b96460b2b460b260b410))).map Grid.toRows)
private def box27034_0_gram44_run0 : Option (Grid 12) := box27034_0_gram44_run0Rows.map Grid.ofRows
private theorem box27034_0_gram44_run0_eq : (box27034_0_gram43_left.bind (run row27034Orientation.signs 11 0x906292b0b960b26092b690b4b96460b2b460b260b410)) = box27034_0_gram44_run0 := by decide +kernel

private theorem box27034_0_gram44_run : box27034_0_gram43_left.bind (run row27034Orientation.signs 11 0x906292b0b960b26092b690b4b96460b2b460b260b410) = box27034_0_gram44_run0 :=
  box27034_0_gram44_run0_eq

def box27034_0_gram44 : Tree 12 := .close 11 0x906292b0b960b26092b690b4b96460b2b460b260b410
private theorem box27034_0_gram44_checked : box27034_0_gram44.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram43_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram44_run (by decide +kernel)

private def box27034_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram43_right.bind (run row27034Orientation.signs 4 0xb26090b6b964b460))).map Grid.toRows)
private def box27034_0_gram45_run0 : Option (Grid 12) := box27034_0_gram45_run0Rows.map Grid.ofRows
private theorem box27034_0_gram45_run0_eq : (box27034_0_gram43_right.bind (run row27034Orientation.signs 4 0xb26090b6b964b460)) = box27034_0_gram45_run0 := by decide +kernel

private theorem box27034_0_gram45_run : box27034_0_gram43_right.bind (run row27034Orientation.signs 4 0xb26090b6b964b460) = box27034_0_gram45_run0 :=
  box27034_0_gram45_run0_eq

private def box27034_0_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram45_run0 0 0 4 6 (-180338888924004) false).map Grid.toRows)
private def box27034_0_gram45_left : Option (Grid 12) := box27034_0_gram45_leftRows.map Grid.ofRows
private theorem box27034_0_gram45_left_eq : splitChild? row27034Orientation.signs box27034_0_gram45_run0 0 0 4 6 (-180338888924004) false = box27034_0_gram45_left := by decide +kernel

private def box27034_0_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram45_run0 0 0 4 6 (-180338888924004) true).map Grid.toRows)
private def box27034_0_gram45_right : Option (Grid 12) := box27034_0_gram45_rightRows.map Grid.ofRows
private theorem box27034_0_gram45_right_eq : splitChild? row27034Orientation.signs box27034_0_gram45_run0 0 0 4 6 (-180338888924004) true = box27034_0_gram45_right := by decide +kernel

private def box27034_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram45_left.bind (run row27034Orientation.signs 6 0x906292b092b690b4b964b460))).map Grid.toRows)
private def box27034_0_gram46_run0 : Option (Grid 12) := box27034_0_gram46_run0Rows.map Grid.ofRows
private theorem box27034_0_gram46_run0_eq : (box27034_0_gram45_left.bind (run row27034Orientation.signs 6 0x906292b092b690b4b964b460)) = box27034_0_gram46_run0 := by decide +kernel

private theorem box27034_0_gram46_run : box27034_0_gram45_left.bind (run row27034Orientation.signs 6 0x906292b092b690b4b964b460) = box27034_0_gram46_run0 :=
  box27034_0_gram46_run0_eq

def box27034_0_gram46 : Tree 12 := .close 6 0x906292b092b690b4b964b460
private theorem box27034_0_gram46_checked : box27034_0_gram46.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram45_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram46_run (by decide +kernel)

private def box27034_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram45_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964))).map Grid.toRows)
private def box27034_0_gram47_run0 : Option (Grid 12) := box27034_0_gram47_run0Rows.map Grid.ofRows
private theorem box27034_0_gram47_run0_eq : (box27034_0_gram45_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964)) = box27034_0_gram47_run0 := by decide +kernel

private theorem box27034_0_gram47_run : box27034_0_gram45_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964) = box27034_0_gram47_run0 :=
  box27034_0_gram47_run0_eq

def box27034_0_gram47 : Tree 12 := .close 5 0x906292b092b690b4b964
private theorem box27034_0_gram47_checked : box27034_0_gram47.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram45_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram47_run (by decide +kernel)

def box27034_0_gram45 : Tree 12 := .split 4 0xb26090b6b964b460 4 6 (-180338888924004) box27034_0_gram46 box27034_0_gram47
private theorem box27034_0_gram45_checked : box27034_0_gram45.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram43_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram45_run box27034_0_gram45_left_eq box27034_0_gram45_right_eq box27034_0_gram46_checked box27034_0_gram47_checked

def box27034_0_gram43 : Tree 12 := .split 3 0x906290b660b2 0 11 (-11318231354614) box27034_0_gram44 box27034_0_gram45
private theorem box27034_0_gram43_checked : box27034_0_gram43.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram35_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram43_run box27034_0_gram43_left_eq box27034_0_gram43_right_eq box27034_0_gram44_checked box27034_0_gram45_checked

def box27034_0_gram35 : Tree 12 := .split 2 0xb4966394 0 6 (116736965685092) box27034_0_gram36 box27034_0_gram43
private theorem box27034_0_gram35_checked : box27034_0_gram35.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram34_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram35_run box27034_0_gram35_left_eq box27034_0_gram35_right_eq box27034_0_gram36_checked box27034_0_gram43_checked

private theorem box27034_0_gram48_run : box27034_0_gram34_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram34_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram34_right

private def box27034_0_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram34_right 0 0 0 6 (116736965685092) false).map Grid.toRows)
private def box27034_0_gram48_left : Option (Grid 12) := box27034_0_gram48_leftRows.map Grid.ofRows
private theorem box27034_0_gram48_left_eq : splitChild? row27034Orientation.signs box27034_0_gram34_right 0 0 0 6 (116736965685092) false = box27034_0_gram48_left := by decide +kernel

private def box27034_0_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram34_right 0 0 0 6 (116736965685092) true).map Grid.toRows)
private def box27034_0_gram48_right : Option (Grid 12) := box27034_0_gram48_rightRows.map Grid.ofRows
private theorem box27034_0_gram48_right_eq : splitChild? row27034Orientation.signs box27034_0_gram34_right 0 0 0 6 (116736965685092) true = box27034_0_gram48_right := by decide +kernel

private def box27034_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram48_left.bind (run row27034Orientation.signs 11 0x91439043324093646340631042b061b0b460b2606140))).map Grid.toRows)
private def box27034_0_gram49_run0 : Option (Grid 12) := box27034_0_gram49_run0Rows.map Grid.ofRows
private theorem box27034_0_gram49_run0_eq : (box27034_0_gram48_left.bind (run row27034Orientation.signs 11 0x91439043324093646340631042b061b0b460b2606140)) = box27034_0_gram49_run0 := by decide +kernel

private theorem box27034_0_gram49_run : box27034_0_gram48_left.bind (run row27034Orientation.signs 11 0x91439043324093646340631042b061b0b460b2606140) = box27034_0_gram49_run0 :=
  box27034_0_gram49_run0_eq

private def box27034_0_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram49_run0 0 0 0 11 (-11318231354614) false).map Grid.toRows)
private def box27034_0_gram49_left : Option (Grid 12) := box27034_0_gram49_leftRows.map Grid.ofRows
private theorem box27034_0_gram49_left_eq : splitChild? row27034Orientation.signs box27034_0_gram49_run0 0 0 0 11 (-11318231354614) false = box27034_0_gram49_left := by decide +kernel

private def box27034_0_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram49_run0 0 0 0 11 (-11318231354614) true).map Grid.toRows)
private def box27034_0_gram49_right : Option (Grid 12) := box27034_0_gram49_rightRows.map Grid.ofRows
private theorem box27034_0_gram49_right_eq : splitChild? row27034Orientation.signs box27034_0_gram49_run0 0 0 0 11 (-11318231354614) true = box27034_0_gram49_right := by decide +kernel

private def box27034_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram49_left.bind (run row27034Orientation.signs 5 0x32b021b0b260b340b140))).map Grid.toRows)
private def box27034_0_gram50_run0 : Option (Grid 12) := box27034_0_gram50_run0Rows.map Grid.ofRows
private theorem box27034_0_gram50_run0_eq : (box27034_0_gram49_left.bind (run row27034Orientation.signs 5 0x32b021b0b260b340b140)) = box27034_0_gram50_run0 := by decide +kernel

private theorem box27034_0_gram50_run : box27034_0_gram49_left.bind (run row27034Orientation.signs 5 0x32b021b0b260b340b140) = box27034_0_gram50_run0 :=
  box27034_0_gram50_run0_eq

private def box27034_0_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram50_run0 0 0 4 6 (-132702028681120) false).map Grid.toRows)
private def box27034_0_gram50_left : Option (Grid 12) := box27034_0_gram50_leftRows.map Grid.ofRows
private theorem box27034_0_gram50_left_eq : splitChild? row27034Orientation.signs box27034_0_gram50_run0 0 0 4 6 (-132702028681120) false = box27034_0_gram50_left := by decide +kernel

private def box27034_0_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram50_run0 0 0 4 6 (-132702028681120) true).map Grid.toRows)
private def box27034_0_gram50_right : Option (Grid 12) := box27034_0_gram50_rightRows.map Grid.ofRows
private theorem box27034_0_gram50_right_eq : splitChild? row27034Orientation.signs box27034_0_gram50_run0 0 0 4 6 (-132702028681120) true = box27034_0_gram50_right := by decide +kernel

private def box27034_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram50_left.bind (run row27034Orientation.signs 8 0x409690b4b96490629231b46021606140))).map Grid.toRows)
private def box27034_0_gram51_run0 : Option (Grid 12) := box27034_0_gram51_run0Rows.map Grid.ofRows
private theorem box27034_0_gram51_run0_eq : (box27034_0_gram50_left.bind (run row27034Orientation.signs 8 0x409690b4b96490629231b46021606140)) = box27034_0_gram51_run0 := by decide +kernel

private theorem box27034_0_gram51_run : box27034_0_gram50_left.bind (run row27034Orientation.signs 8 0x409690b4b96490629231b46021606140) = box27034_0_gram51_run0 :=
  box27034_0_gram51_run0_eq

def box27034_0_gram51 : Tree 12 := .close 8 0x409690b4b96490629231b46021606140
private theorem box27034_0_gram51_checked : box27034_0_gram51.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram50_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram51_run (by decide +kernel)

private def box27034_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram50_right.bind (run row27034Orientation.signs 6 0x906292b092b690b4b964b460))).map Grid.toRows)
private def box27034_0_gram52_run0 : Option (Grid 12) := box27034_0_gram52_run0Rows.map Grid.ofRows
private theorem box27034_0_gram52_run0_eq : (box27034_0_gram50_right.bind (run row27034Orientation.signs 6 0x906292b092b690b4b964b460)) = box27034_0_gram52_run0 := by decide +kernel

private theorem box27034_0_gram52_run : box27034_0_gram50_right.bind (run row27034Orientation.signs 6 0x906292b092b690b4b964b460) = box27034_0_gram52_run0 :=
  box27034_0_gram52_run0_eq

def box27034_0_gram52 : Tree 12 := .close 6 0x906292b092b690b4b964b460
private theorem box27034_0_gram52_checked : box27034_0_gram52.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram50_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram52_run (by decide +kernel)

def box27034_0_gram50 : Tree 12 := .split 5 0x32b021b0b260b340b140 4 6 (-132702028681120) box27034_0_gram51 box27034_0_gram52
private theorem box27034_0_gram50_checked : box27034_0_gram50.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram49_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram50_run box27034_0_gram50_left_eq box27034_0_gram50_right_eq box27034_0_gram51_checked box27034_0_gram52_checked

private def box27034_0_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram49_right.bind (run row27034Orientation.signs 8 0x6420429692b3b96342b032b0b260b340))).map Grid.toRows)
private def box27034_0_gram53_run0 : Option (Grid 12) := box27034_0_gram53_run0Rows.map Grid.ofRows
private theorem box27034_0_gram53_run0_eq : (box27034_0_gram49_right.bind (run row27034Orientation.signs 8 0x6420429692b3b96342b032b0b260b340)) = box27034_0_gram53_run0 := by decide +kernel

private theorem box27034_0_gram53_run : box27034_0_gram49_right.bind (run row27034Orientation.signs 8 0x6420429692b3b96342b032b0b260b340) = box27034_0_gram53_run0 :=
  box27034_0_gram53_run0_eq

def box27034_0_gram53 : Tree 12 := .close 8 0x6420429692b3b96342b032b0b260b340
private theorem box27034_0_gram53_checked : box27034_0_gram53.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram49_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram53_run (by decide +kernel)

def box27034_0_gram49 : Tree 12 := .split 11 0x91439043324093646340631042b061b0b460b2606140 0 11 (-11318231354614) box27034_0_gram50 box27034_0_gram53
private theorem box27034_0_gram49_checked : box27034_0_gram49.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram48_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram49_run box27034_0_gram49_left_eq box27034_0_gram49_right_eq box27034_0_gram50_checked box27034_0_gram53_checked

private def box27034_0_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram48_right.bind (run row27034Orientation.signs 2 0x614060b2))).map Grid.toRows)
private def box27034_0_gram54_run0 : Option (Grid 12) := box27034_0_gram54_run0Rows.map Grid.ofRows
private theorem box27034_0_gram54_run0_eq : (box27034_0_gram48_right.bind (run row27034Orientation.signs 2 0x614060b2)) = box27034_0_gram54_run0 := by decide +kernel

private theorem box27034_0_gram54_run : box27034_0_gram48_right.bind (run row27034Orientation.signs 2 0x614060b2) = box27034_0_gram54_run0 :=
  box27034_0_gram54_run0_eq

private def box27034_0_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram54_run0 0 0 0 11 (-11318231354614) false).map Grid.toRows)
private def box27034_0_gram54_left : Option (Grid 12) := box27034_0_gram54_leftRows.map Grid.ofRows
private theorem box27034_0_gram54_left_eq : splitChild? row27034Orientation.signs box27034_0_gram54_run0 0 0 0 11 (-11318231354614) false = box27034_0_gram54_left := by decide +kernel

private def box27034_0_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram54_run0 0 0 0 11 (-11318231354614) true).map Grid.toRows)
private def box27034_0_gram54_right : Option (Grid 12) := box27034_0_gram54_rightRows.map Grid.ofRows
private theorem box27034_0_gram54_right_eq : splitChild? row27034Orientation.signs box27034_0_gram54_run0 0 0 0 11 (-11318231354614) true = box27034_0_gram54_right := by decide +kernel

private def box27034_0_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram54_left.bind (run row27034Orientation.signs 20 0x609490649062923190313210906391436340936460b2b260216063406140631060b261b021b0b260))).map Grid.toRows)
private def box27034_0_gram55_run0 : Option (Grid 12) := box27034_0_gram55_run0Rows.map Grid.ofRows
private theorem box27034_0_gram55_run0_eq : (box27034_0_gram54_left.bind (run row27034Orientation.signs 20 0x609490649062923190313210906391436340936460b2b260216063406140631060b261b021b0b260)) = box27034_0_gram55_run0 := by decide +kernel

private theorem box27034_0_gram55_run : box27034_0_gram54_left.bind (run row27034Orientation.signs 20 0x609490649062923190313210906391436340936460b2b260216063406140631060b261b021b0b260) = box27034_0_gram55_run0 :=
  box27034_0_gram55_run0_eq

def box27034_0_gram55 : Tree 12 := .close 20 0x609490649062923190313210906391436340936460b2b260216063406140631060b261b021b0b260
private theorem box27034_0_gram55_checked : box27034_0_gram55.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram54_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram55_run (by decide +kernel)

private def box27034_0_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram54_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_0_gram56_run0 : Option (Grid 12) := box27034_0_gram56_run0Rows.map Grid.ofRows
private theorem box27034_0_gram56_run0_eq : (box27034_0_gram54_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_0_gram56_run0 := by decide +kernel

private theorem box27034_0_gram56_run : box27034_0_gram54_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_0_gram56_run0 :=
  box27034_0_gram56_run0_eq

private def box27034_0_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram56_run0 0 0 4 6 (-132702028681120) false).map Grid.toRows)
private def box27034_0_gram56_left : Option (Grid 12) := box27034_0_gram56_leftRows.map Grid.ofRows
private theorem box27034_0_gram56_left_eq : splitChild? row27034Orientation.signs box27034_0_gram56_run0 0 0 4 6 (-132702028681120) false = box27034_0_gram56_left := by decide +kernel

private def box27034_0_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram56_run0 0 0 4 6 (-132702028681120) true).map Grid.toRows)
private def box27034_0_gram56_right : Option (Grid 12) := box27034_0_gram56_rightRows.map Grid.ofRows
private theorem box27034_0_gram56_right_eq : splitChild? row27034Orientation.signs box27034_0_gram56_run0 0 0 4 6 (-132702028681120) true = box27034_0_gram56_right := by decide +kernel

private def box27034_0_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram56_left.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460))).map Grid.toRows)
private def box27034_0_gram57_run0 : Option (Grid 12) := box27034_0_gram57_run0Rows.map Grid.ofRows
private theorem box27034_0_gram57_run0_eq : (box27034_0_gram56_left.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460)) = box27034_0_gram57_run0 := by decide +kernel

private theorem box27034_0_gram57_run : box27034_0_gram56_left.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460) = box27034_0_gram57_run0 :=
  box27034_0_gram57_run0_eq

def box27034_0_gram57 : Tree 12 := .close 6 0xb0949064906292b6b964b460
private theorem box27034_0_gram57_checked : box27034_0_gram57.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram56_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram57_run (by decide +kernel)

private def box27034_0_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram56_right.bind (run row27034Orientation.signs 5 0x64204296926442b0b460))).map Grid.toRows)
private def box27034_0_gram58_run0 : Option (Grid 12) := box27034_0_gram58_run0Rows.map Grid.ofRows
private theorem box27034_0_gram58_run0_eq : (box27034_0_gram56_right.bind (run row27034Orientation.signs 5 0x64204296926442b0b460)) = box27034_0_gram58_run0 := by decide +kernel

private theorem box27034_0_gram58_run : box27034_0_gram56_right.bind (run row27034Orientation.signs 5 0x64204296926442b0b460) = box27034_0_gram58_run0 :=
  box27034_0_gram58_run0_eq

def box27034_0_gram58 : Tree 12 := .close 5 0x64204296926442b0b460
private theorem box27034_0_gram58_checked : box27034_0_gram58.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram56_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram58_run (by decide +kernel)

def box27034_0_gram56 : Tree 12 := .split 1 0xb260 4 6 (-132702028681120) box27034_0_gram57 box27034_0_gram58
private theorem box27034_0_gram56_checked : box27034_0_gram56.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram54_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram56_run box27034_0_gram56_left_eq box27034_0_gram56_right_eq box27034_0_gram57_checked box27034_0_gram58_checked

def box27034_0_gram54 : Tree 12 := .split 2 0x614060b2 0 11 (-11318231354614) box27034_0_gram55 box27034_0_gram56
private theorem box27034_0_gram54_checked : box27034_0_gram54.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram48_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram54_run box27034_0_gram54_left_eq box27034_0_gram54_right_eq box27034_0_gram55_checked box27034_0_gram56_checked

def box27034_0_gram48 : Tree 12 := .split 0 0x0 0 6 (116736965685092) box27034_0_gram49 box27034_0_gram54
private theorem box27034_0_gram48_checked : box27034_0_gram48.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram34_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram48_run box27034_0_gram48_left_eq box27034_0_gram48_right_eq box27034_0_gram49_checked box27034_0_gram54_checked

def box27034_0_gram34 : Tree 12 := .split 1 0xb410 4 6 (-156520458802562) box27034_0_gram35 box27034_0_gram48
private theorem box27034_0_gram34_checked : box27034_0_gram34.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram26_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram34_run box27034_0_gram34_left_eq box27034_0_gram34_right_eq box27034_0_gram35_checked box27034_0_gram48_checked

def box27034_0_gram26 : Tree 12 := .split 0 0x0 0 11 (-35259959176843) box27034_0_gram27 box27034_0_gram34
private theorem box27034_0_gram26_checked : box27034_0_gram26.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram26_run box27034_0_gram26_left_eq box27034_0_gram26_right_eq box27034_0_gram27_checked box27034_0_gram34_checked

def box27034_0_gram8 : Tree 12 := .split 1 0xb496 0 6 (82861191784946) box27034_0_gram9 box27034_0_gram26
private theorem box27034_0_gram8_checked : box27034_0_gram8.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram8_run box27034_0_gram8_left_eq box27034_0_gram8_right_eq box27034_0_gram9_checked box27034_0_gram26_checked

private theorem box27034_0_gram59_run : box27034_0_gram7_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram7_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram7_right

private def box27034_0_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram7_right 0 0 0 6 (82861191784946) false).map Grid.toRows)
private def box27034_0_gram59_left : Option (Grid 12) := box27034_0_gram59_leftRows.map Grid.ofRows
private theorem box27034_0_gram59_left_eq : splitChild? row27034Orientation.signs box27034_0_gram7_right 0 0 0 6 (82861191784946) false = box27034_0_gram59_left := by decide +kernel

private def box27034_0_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram7_right 0 0 0 6 (82861191784946) true).map Grid.toRows)
private def box27034_0_gram59_right : Option (Grid 12) := box27034_0_gram59_rightRows.map Grid.ofRows
private theorem box27034_0_gram59_right_eq : splitChild? row27034Orientation.signs box27034_0_gram7_right 0 0 0 6 (82861191784946) true = box27034_0_gram59_right := by decide +kernel

private def box27034_0_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram59_left.bind (run row27034Orientation.signs 2 0x90626140))).map Grid.toRows)
private def box27034_0_gram60_run0 : Option (Grid 12) := box27034_0_gram60_run0Rows.map Grid.ofRows
private theorem box27034_0_gram60_run0_eq : (box27034_0_gram59_left.bind (run row27034Orientation.signs 2 0x90626140)) = box27034_0_gram60_run0 := by decide +kernel

private theorem box27034_0_gram60_run : box27034_0_gram59_left.bind (run row27034Orientation.signs 2 0x90626140) = box27034_0_gram60_run0 :=
  box27034_0_gram60_run0_eq

private def box27034_0_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram60_run0 0 0 0 11 (-35259959176843) false).map Grid.toRows)
private def box27034_0_gram60_left : Option (Grid 12) := box27034_0_gram60_leftRows.map Grid.ofRows
private theorem box27034_0_gram60_left_eq : splitChild? row27034Orientation.signs box27034_0_gram60_run0 0 0 0 11 (-35259959176843) false = box27034_0_gram60_left := by decide +kernel

private def box27034_0_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram60_run0 0 0 0 11 (-35259959176843) true).map Grid.toRows)
private def box27034_0_gram60_right : Option (Grid 12) := box27034_0_gram60_rightRows.map Grid.ofRows
private theorem box27034_0_gram60_right_eq : splitChild? row27034Orientation.signs box27034_0_gram60_run0 0 0 0 11 (-35259959176843) true = box27034_0_gram60_right := by decide +kernel

private def box27034_0_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram60_left.bind (run row27034Orientation.signs 10 0x213054106310321050b161b021b0b120b410b210))).map Grid.toRows)
private def box27034_0_gram61_run0 : Option (Grid 12) := box27034_0_gram61_run0Rows.map Grid.ofRows
private theorem box27034_0_gram61_run0_eq : (box27034_0_gram60_left.bind (run row27034Orientation.signs 10 0x213054106310321050b161b021b0b120b410b210)) = box27034_0_gram61_run0 := by decide +kernel

private theorem box27034_0_gram61_run : box27034_0_gram60_left.bind (run row27034Orientation.signs 10 0x213054106310321050b161b021b0b120b410b210) = box27034_0_gram61_run0 :=
  box27034_0_gram61_run0_eq

private def box27034_0_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram61_run0 0 0 4 6 (-61246738316794) false).map Grid.toRows)
private def box27034_0_gram61_left : Option (Grid 12) := box27034_0_gram61_leftRows.map Grid.ofRows
private theorem box27034_0_gram61_left_eq : splitChild? row27034Orientation.signs box27034_0_gram61_run0 0 0 4 6 (-61246738316794) false = box27034_0_gram61_left := by decide +kernel

private def box27034_0_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram61_run0 0 0 4 6 (-61246738316794) true).map Grid.toRows)
private def box27034_0_gram61_right : Option (Grid 12) := box27034_0_gram61_rightRows.map Grid.ofRows
private theorem box27034_0_gram61_right_eq : splitChild? row27034Orientation.signs box27034_0_gram61_run0 0 0 4 6 (-61246738316794) true = box27034_0_gram61_right := by decide +kernel

private def box27034_0_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram61_left.bind (run row27034Orientation.signs 10 0x4231423021303210213032102160614061436340))).map Grid.toRows)
private def box27034_0_gram62_run0 : Option (Grid 12) := box27034_0_gram62_run0Rows.map Grid.ofRows
private theorem box27034_0_gram62_run0_eq : (box27034_0_gram61_left.bind (run row27034Orientation.signs 10 0x4231423021303210213032102160614061436340)) = box27034_0_gram62_run0 := by decide +kernel

private theorem box27034_0_gram62_run : box27034_0_gram61_left.bind (run row27034Orientation.signs 10 0x4231423021303210213032102160614061436340) = box27034_0_gram62_run0 :=
  box27034_0_gram62_run0_eq

private def box27034_0_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram62_run0 0 0 0 6 (48235534929428) false).map Grid.toRows)
private def box27034_0_gram62_left : Option (Grid 12) := box27034_0_gram62_leftRows.map Grid.ofRows
private theorem box27034_0_gram62_left_eq : splitChild? row27034Orientation.signs box27034_0_gram62_run0 0 0 0 6 (48235534929428) false = box27034_0_gram62_left := by decide +kernel

private def box27034_0_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram62_run0 0 0 0 6 (48235534929428) true).map Grid.toRows)
private def box27034_0_gram62_right : Option (Grid 12) := box27034_0_gram62_rightRows.map Grid.ofRows
private theorem box27034_0_gram62_right_eq : splitChild? row27034Orientation.signs box27034_0_gram62_run0 0 0 0 6 (48235534929428) true = box27034_0_gram62_right := by decide +kernel

private def box27034_0_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram62_left.bind (run row27034Orientation.signs 11 0x21402130321042969264423121303210426021606140))).map Grid.toRows)
private def box27034_0_gram63_run0 : Option (Grid 12) := box27034_0_gram63_run0Rows.map Grid.ofRows
private theorem box27034_0_gram63_run0_eq : (box27034_0_gram62_left.bind (run row27034Orientation.signs 11 0x21402130321042969264423121303210426021606140)) = box27034_0_gram63_run0 := by decide +kernel

private theorem box27034_0_gram63_run : box27034_0_gram62_left.bind (run row27034Orientation.signs 11 0x21402130321042969264423121303210426021606140) = box27034_0_gram63_run0 :=
  box27034_0_gram63_run0_eq

def box27034_0_gram63 : Tree 12 := .close 11 0x21402130321042969264423121303210426021606140
private theorem box27034_0_gram63_checked : box27034_0_gram63.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram62_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram63_run (by decide +kernel)

private def box27034_0_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram62_right.bind (run row27034Orientation.signs 22 0x4296927676424231324021402130421021433240429692312130321091432130321093644260216063406140))).map Grid.toRows)
private def box27034_0_gram64_run0 : Option (Grid 12) := box27034_0_gram64_run0Rows.map Grid.ofRows
private theorem box27034_0_gram64_run0_eq : (box27034_0_gram62_right.bind (run row27034Orientation.signs 22 0x4296927676424231324021402130421021433240429692312130321091432130321093644260216063406140)) = box27034_0_gram64_run0 := by decide +kernel

private theorem box27034_0_gram64_run : box27034_0_gram62_right.bind (run row27034Orientation.signs 22 0x4296927676424231324021402130421021433240429692312130321091432130321093644260216063406140) = box27034_0_gram64_run0 :=
  box27034_0_gram64_run0_eq

def box27034_0_gram64 : Tree 12 := .close 22 0x4296927676424231324021402130421021433240429692312130321091432130321093644260216063406140
private theorem box27034_0_gram64_checked : box27034_0_gram64.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram62_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram64_run (by decide +kernel)

def box27034_0_gram62 : Tree 12 := .split 10 0x4231423021303210213032102160614061436340 0 6 (48235534929428) box27034_0_gram63 box27034_0_gram64
private theorem box27034_0_gram62_checked : box27034_0_gram62.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram61_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram62_run box27034_0_gram62_left_eq box27034_0_gram62_right_eq box27034_0_gram63_checked box27034_0_gram64_checked

private def box27034_0_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram61_right.bind (run row27034Orientation.signs 32 0x219091402140921042b921b9b165b264b48391439043906293419231b92165b0b960b4602160b35065403240914021306120421061b5b16560b4b264b48390439341504165b054b0b450b350b94065403240b14021309143904393415041903154b0612042103210b483914393419041504154b0b2402130b3203210b4839143934150414231546065402130b32032109143504154602160654061404296936461435041b460546065406340))).map Grid.toRows)
private def box27034_0_gram65_run0 : Option (Grid 12) := box27034_0_gram65_run0Rows.map Grid.ofRows
private theorem box27034_0_gram65_run0_eq : (box27034_0_gram61_right.bind (run row27034Orientation.signs 32 0x219091402140921042b921b9b165b264b48391439043906293419231b92165b0b960b4602160b35065403240914021306120421061b5b16560b4b264b48390439341504165b054b0b450b350b94065403240b14021309143904393415041903154b0612042103210b483914393419041504154b0b2402130b3203210b4839143934150414231546065402130b32032109143504154602160654061404296936461435041b460546065406340)) = box27034_0_gram65_run0 := by decide +kernel

private def box27034_0_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram65_run0.bind (run row27034Orientation.signs 32 0x219091402140921042b921b9b165b264b48391439043906293419231b92165b0b960b4602160b35065403240914021306120421061b5b16560b4b264b48390439341504165b054b0b450b350b94065403240b14021309143904393415041903154b0612042103210b4839143))).map Grid.toRows)
private def box27034_0_gram65_run32 : Option (Grid 12) := box27034_0_gram65_run32Rows.map Grid.ofRows
private theorem box27034_0_gram65_run32_eq : (box27034_0_gram65_run0.bind (run row27034Orientation.signs 32 0x219091402140921042b921b9b165b264b48391439043906293419231b92165b0b960b4602160b35065403240914021306120421061b5b16560b4b264b48390439341504165b054b0b450b350b94065403240b14021309143904393415041903154b0612042103210b4839143)) = box27034_0_gram65_run32 := by decide +kernel

private def box27034_0_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram65_run32.bind (run row27034Orientation.signs 22 0x219091402140921042b921b9b165b264b48391439043906293419231b92165b0b960b4602160b35065403240))).map Grid.toRows)
private def box27034_0_gram65_run64 : Option (Grid 12) := box27034_0_gram65_run64Rows.map Grid.ofRows
private theorem box27034_0_gram65_run64_eq : (box27034_0_gram65_run32.bind (run row27034Orientation.signs 22 0x219091402140921042b921b9b165b264b48391439043906293419231b92165b0b960b4602160b35065403240)) = box27034_0_gram65_run64 := by decide +kernel

private theorem box27034_0_gram65_run : box27034_0_gram61_right.bind (run row27034Orientation.signs 86 0x219091402140921042b921b9b165b264b48391439043906293419231b92165b0b960b4602160b35065403240914021306120421061b5b16560b4b264b48390439341504165b054b0b450b350b94065403240b14021309143904393415041903154b0612042103210b483914393419041504154b0b2402130b3203210b4839143934150414231546065402130b32032109143504154602160654061404296936461435041b460546065406340) = box27034_0_gram65_run64 :=
  run_from_eq row27034Orientation.signs 32 54 0x219091402140921042b921b9b165b264b48391439043906293419231b92165b0b960b4602160b35065403240914021306120421061b5b16560b4b264b48390439341504165b054b0b450b350b94065403240b14021309143904393415041903154b0612042103210b483914393419041504154b0b2402130b3203210b4839143934150414231546065402130b32032109143504154602160654061404296936461435041b460546065406340 box27034_0_gram65_run0_eq (run_from_eq row27034Orientation.signs 32 22 0x219091402140921042b921b9b165b264b48391439043906293419231b92165b0b960b4602160b35065403240914021306120421061b5b16560b4b264b48390439341504165b054b0b450b350b94065403240b14021309143904393415041903154b0612042103210b4839143 box27034_0_gram65_run32_eq (box27034_0_gram65_run64_eq))

def box27034_0_gram65 : Tree 12 := .close 86 0x219091402140921042b921b9b165b264b48391439043906293419231b92165b0b960b4602160b35065403240914021306120421061b5b16560b4b264b48390439341504165b054b0b450b350b94065403240b14021309143904393415041903154b0612042103210b483914393419041504154b0b2402130b3203210b4839143934150414231546065402130b32032109143504154602160654061404296936461435041b460546065406340
private theorem box27034_0_gram65_checked : box27034_0_gram65.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram61_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram65_run (by decide +kernel)

def box27034_0_gram61 : Tree 12 := .split 10 0x213054106310321050b161b021b0b120b410b210 4 6 (-61246738316794) box27034_0_gram62 box27034_0_gram65
private theorem box27034_0_gram61_checked : box27034_0_gram61.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram60_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram61_run box27034_0_gram61_left_eq box27034_0_gram61_right_eq box27034_0_gram62_checked box27034_0_gram65_checked

private def box27034_0_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram60_right.bind (run row27034Orientation.signs 26 0x40b5504154b0b460b4506450b483504165b05460b350504165b05460504165b0546065405041546065b05041546065b050b1b130))).map Grid.toRows)
private def box27034_0_gram66_run0 : Option (Grid 12) := box27034_0_gram66_run0Rows.map Grid.ofRows
private theorem box27034_0_gram66_run0_eq : (box27034_0_gram60_right.bind (run row27034Orientation.signs 26 0x40b5504154b0b460b4506450b483504165b05460b350504165b05460504165b0546065405041546065b05041546065b050b1b130)) = box27034_0_gram66_run0 := by decide +kernel

private theorem box27034_0_gram66_run : box27034_0_gram60_right.bind (run row27034Orientation.signs 26 0x40b5504154b0b460b4506450b483504165b05460b350504165b05460504165b0546065405041546065b05041546065b050b1b130) = box27034_0_gram66_run0 :=
  box27034_0_gram66_run0_eq

def box27034_0_gram66 : Tree 12 := .close 26 0x40b5504154b0b460b4506450b483504165b05460b350504165b05460504165b0546065405041546065b05041546065b050b1b130
private theorem box27034_0_gram66_checked : box27034_0_gram66.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram60_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram66_run (by decide +kernel)

def box27034_0_gram60 : Tree 12 := .split 2 0x90626140 0 11 (-35259959176843) box27034_0_gram61 box27034_0_gram66
private theorem box27034_0_gram60_checked : box27034_0_gram60.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram59_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram60_run box27034_0_gram60_left_eq box27034_0_gram60_right_eq box27034_0_gram61_checked box27034_0_gram66_checked

private theorem box27034_0_gram67_run : box27034_0_gram59_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram59_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram59_right

private def box27034_0_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram59_right 0 0 0 11 (-35259959176843) false).map Grid.toRows)
private def box27034_0_gram67_left : Option (Grid 12) := box27034_0_gram67_leftRows.map Grid.ofRows
private theorem box27034_0_gram67_left_eq : splitChild? row27034Orientation.signs box27034_0_gram59_right 0 0 0 11 (-35259959176843) false = box27034_0_gram67_left := by decide +kernel

private def box27034_0_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram59_right 0 0 0 11 (-35259959176843) true).map Grid.toRows)
private def box27034_0_gram67_right : Option (Grid 12) := box27034_0_gram67_rightRows.map Grid.ofRows
private theorem box27034_0_gram67_right_eq : splitChild? row27034Orientation.signs box27034_0_gram59_right 0 0 0 11 (-35259959176843) true = box27034_0_gram67_right := by decide +kernel

private def box27034_0_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram67_left.bind (run row27034Orientation.signs 9 0x60b2b26060b2b260631060b2b26060b261b0))).map Grid.toRows)
private def box27034_0_gram68_run0 : Option (Grid 12) := box27034_0_gram68_run0Rows.map Grid.ofRows
private theorem box27034_0_gram68_run0_eq : (box27034_0_gram67_left.bind (run row27034Orientation.signs 9 0x60b2b26060b2b260631060b2b26060b261b0)) = box27034_0_gram68_run0 := by decide +kernel

private theorem box27034_0_gram68_run : box27034_0_gram67_left.bind (run row27034Orientation.signs 9 0x60b2b26060b2b260631060b2b26060b261b0) = box27034_0_gram68_run0 :=
  box27034_0_gram68_run0_eq

private def box27034_0_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram68_run0 0 0 4 6 (-61246738316794) false).map Grid.toRows)
private def box27034_0_gram68_left : Option (Grid 12) := box27034_0_gram68_leftRows.map Grid.ofRows
private theorem box27034_0_gram68_left_eq : splitChild? row27034Orientation.signs box27034_0_gram68_run0 0 0 4 6 (-61246738316794) false = box27034_0_gram68_left := by decide +kernel

private def box27034_0_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram68_run0 0 0 4 6 (-61246738316794) true).map Grid.toRows)
private def box27034_0_gram68_right : Option (Grid 12) := box27034_0_gram68_rightRows.map Grid.ofRows
private theorem box27034_0_gram68_right_eq : splitChild? row27034Orientation.signs box27034_0_gram68_run0 0 0 4 6 (-61246738316794) true = box27034_0_gram68_right := by decide +kernel

private def box27034_0_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram68_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_0_gram69_run0 : Option (Grid 12) := box27034_0_gram69_run0Rows.map Grid.ofRows
private theorem box27034_0_gram69_run0_eq : (box27034_0_gram68_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_0_gram69_run0 := by decide +kernel

private theorem box27034_0_gram69_run : box27034_0_gram68_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_0_gram69_run0 :=
  box27034_0_gram69_run0_eq

private def box27034_0_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram69_run0 0 0 0 6 (106855767224695) false).map Grid.toRows)
private def box27034_0_gram69_left : Option (Grid 12) := box27034_0_gram69_leftRows.map Grid.ofRows
private theorem box27034_0_gram69_left_eq : splitChild? row27034Orientation.signs box27034_0_gram69_run0 0 0 0 6 (106855767224695) false = box27034_0_gram69_left := by decide +kernel

private def box27034_0_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram69_run0 0 0 0 6 (106855767224695) true).map Grid.toRows)
private def box27034_0_gram69_right : Option (Grid 12) := box27034_0_gram69_rightRows.map Grid.ofRows
private theorem box27034_0_gram69_right_eq : splitChild? row27034Orientation.signs box27034_0_gram69_run0 0 0 0 6 (106855767224695) true = box27034_0_gram69_right := by decide +kernel

private def box27034_0_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram69_left.bind (run row27034Orientation.signs 8 0x64204296926442604230321021606140))).map Grid.toRows)
private def box27034_0_gram70_run0 : Option (Grid 12) := box27034_0_gram70_run0Rows.map Grid.ofRows
private theorem box27034_0_gram70_run0_eq : (box27034_0_gram69_left.bind (run row27034Orientation.signs 8 0x64204296926442604230321021606140)) = box27034_0_gram70_run0 := by decide +kernel

private theorem box27034_0_gram70_run : box27034_0_gram69_left.bind (run row27034Orientation.signs 8 0x64204296926442604230321021606140) = box27034_0_gram70_run0 :=
  box27034_0_gram70_run0_eq

def box27034_0_gram70 : Tree 12 := .close 8 0x64204296926442604230321021606140
private theorem box27034_0_gram70_checked : box27034_0_gram70.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram69_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram70_run (by decide +kernel)

private def box27034_0_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram69_right.bind (run row27034Orientation.signs 8 0x64204296926442b0b460b260b410b062))).map Grid.toRows)
private def box27034_0_gram71_run0 : Option (Grid 12) := box27034_0_gram71_run0Rows.map Grid.ofRows
private theorem box27034_0_gram71_run0_eq : (box27034_0_gram69_right.bind (run row27034Orientation.signs 8 0x64204296926442b0b460b260b410b062)) = box27034_0_gram71_run0 := by decide +kernel

private theorem box27034_0_gram71_run : box27034_0_gram69_right.bind (run row27034Orientation.signs 8 0x64204296926442b0b460b260b410b062) = box27034_0_gram71_run0 :=
  box27034_0_gram71_run0_eq

def box27034_0_gram71 : Tree 12 := .close 8 0x64204296926442b0b460b260b410b062
private theorem box27034_0_gram71_checked : box27034_0_gram71.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram69_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram71_run (by decide +kernel)

def box27034_0_gram69 : Tree 12 := .split 1 0x4296 0 6 (106855767224695) box27034_0_gram70 box27034_0_gram71
private theorem box27034_0_gram69_checked : box27034_0_gram69.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram68_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram69_run box27034_0_gram69_left_eq box27034_0_gram69_right_eq box27034_0_gram70_checked box27034_0_gram71_checked

private def box27034_0_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram68_right.bind (run row27034Orientation.signs 30 0x914393414230914393412130321091439341213032109143934121303210914393419143934191439341914393419143216061404296936461436340))).map Grid.toRows)
private def box27034_0_gram72_run0 : Option (Grid 12) := box27034_0_gram72_run0Rows.map Grid.ofRows
private theorem box27034_0_gram72_run0_eq : (box27034_0_gram68_right.bind (run row27034Orientation.signs 30 0x914393414230914393412130321091439341213032109143934121303210914393419143934191439341914393419143216061404296936461436340)) = box27034_0_gram72_run0 := by decide +kernel

private theorem box27034_0_gram72_run : box27034_0_gram68_right.bind (run row27034Orientation.signs 30 0x914393414230914393412130321091439341213032109143934121303210914393419143934191439341914393419143216061404296936461436340) = box27034_0_gram72_run0 :=
  box27034_0_gram72_run0_eq

private def box27034_0_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram72_run0 0 0 0 6 (106855767224695) false).map Grid.toRows)
private def box27034_0_gram72_left : Option (Grid 12) := box27034_0_gram72_leftRows.map Grid.ofRows
private theorem box27034_0_gram72_left_eq : splitChild? row27034Orientation.signs box27034_0_gram72_run0 0 0 0 6 (106855767224695) false = box27034_0_gram72_left := by decide +kernel

private def box27034_0_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram72_run0 0 0 0 6 (106855767224695) true).map Grid.toRows)
private def box27034_0_gram72_right : Option (Grid 12) := box27034_0_gram72_rightRows.map Grid.ofRows
private theorem box27034_0_gram72_right_eq : splitChild? row27034Orientation.signs box27034_0_gram72_run0 0 0 0 6 (106855767224695) true = box27034_0_gram72_right := by decide +kernel

private def box27034_0_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram72_left.bind (run row27034Orientation.signs 20 0x10939043936290629341904132109264914393414260213032109364914393414231216063406140))).map Grid.toRows)
private def box27034_0_gram73_run0 : Option (Grid 12) := box27034_0_gram73_run0Rows.map Grid.ofRows
private theorem box27034_0_gram73_run0_eq : (box27034_0_gram72_left.bind (run row27034Orientation.signs 20 0x10939043936290629341904132109264914393414260213032109364914393414231216063406140)) = box27034_0_gram73_run0 := by decide +kernel

private theorem box27034_0_gram73_run : box27034_0_gram72_left.bind (run row27034Orientation.signs 20 0x10939043936290629341904132109264914393414260213032109364914393414231216063406140) = box27034_0_gram73_run0 :=
  box27034_0_gram73_run0_eq

def box27034_0_gram73 : Tree 12 := .close 20 0x10939043936290629341904132109264914393414260213032109364914393414231216063406140
private theorem box27034_0_gram73_checked : box27034_0_gram73.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram72_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram73_run (by decide +kernel)

private def box27034_0_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram72_right.bind (run row27034Orientation.signs 8 0x31949362324032109264426021606140))).map Grid.toRows)
private def box27034_0_gram74_run0 : Option (Grid 12) := box27034_0_gram74_run0Rows.map Grid.ofRows
private theorem box27034_0_gram74_run0_eq : (box27034_0_gram72_right.bind (run row27034Orientation.signs 8 0x31949362324032109264426021606140)) = box27034_0_gram74_run0 := by decide +kernel

private theorem box27034_0_gram74_run : box27034_0_gram72_right.bind (run row27034Orientation.signs 8 0x31949362324032109264426021606140) = box27034_0_gram74_run0 :=
  box27034_0_gram74_run0_eq

def box27034_0_gram74 : Tree 12 := .close 8 0x31949362324032109264426021606140
private theorem box27034_0_gram74_checked : box27034_0_gram74.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram72_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram74_run (by decide +kernel)

def box27034_0_gram72 : Tree 12 := .split 30 0x914393414230914393412130321091439341213032109143934121303210914393419143934191439341914393419143216061404296936461436340 0 6 (106855767224695) box27034_0_gram73 box27034_0_gram74
private theorem box27034_0_gram72_checked : box27034_0_gram72.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram68_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram72_run box27034_0_gram72_left_eq box27034_0_gram72_right_eq box27034_0_gram73_checked box27034_0_gram74_checked

def box27034_0_gram68 : Tree 12 := .split 9 0x60b2b26060b2b260631060b2b26060b261b0 4 6 (-61246738316794) box27034_0_gram69 box27034_0_gram72
private theorem box27034_0_gram68_checked : box27034_0_gram68.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram67_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram68_run box27034_0_gram68_left_eq box27034_0_gram68_right_eq box27034_0_gram69_checked box27034_0_gram72_checked

private def box27034_0_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram67_right.bind (run row27034Orientation.signs 4 0x6140632060b2b410))).map Grid.toRows)
private def box27034_0_gram75_run0 : Option (Grid 12) := box27034_0_gram75_run0Rows.map Grid.ofRows
private theorem box27034_0_gram75_run0_eq : (box27034_0_gram67_right.bind (run row27034Orientation.signs 4 0x6140632060b2b410)) = box27034_0_gram75_run0 := by decide +kernel

private theorem box27034_0_gram75_run : box27034_0_gram67_right.bind (run row27034Orientation.signs 4 0x6140632060b2b410) = box27034_0_gram75_run0 :=
  box27034_0_gram75_run0_eq

private def box27034_0_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram75_run0 0 0 4 6 (-61246738316794) false).map Grid.toRows)
private def box27034_0_gram75_left : Option (Grid 12) := box27034_0_gram75_leftRows.map Grid.ofRows
private theorem box27034_0_gram75_left_eq : splitChild? row27034Orientation.signs box27034_0_gram75_run0 0 0 4 6 (-61246738316794) false = box27034_0_gram75_left := by decide +kernel

private def box27034_0_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram75_run0 0 0 4 6 (-61246738316794) true).map Grid.toRows)
private def box27034_0_gram75_right : Option (Grid 12) := box27034_0_gram75_rightRows.map Grid.ofRows
private theorem box27034_0_gram75_right_eq : splitChild? row27034Orientation.signs box27034_0_gram75_run0 0 0 4 6 (-61246738316794) true = box27034_0_gram75_right := by decide +kernel

private def box27034_0_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram75_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_0_gram76_run0 : Option (Grid 12) := box27034_0_gram76_run0Rows.map Grid.ofRows
private theorem box27034_0_gram76_run0_eq : (box27034_0_gram75_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_0_gram76_run0 := by decide +kernel

private theorem box27034_0_gram76_run : box27034_0_gram75_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_0_gram76_run0 :=
  box27034_0_gram76_run0_eq

private def box27034_0_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram76_run0 0 0 0 6 (116736965685092) false).map Grid.toRows)
private def box27034_0_gram76_left : Option (Grid 12) := box27034_0_gram76_leftRows.map Grid.ofRows
private theorem box27034_0_gram76_left_eq : splitChild? row27034Orientation.signs box27034_0_gram76_run0 0 0 0 6 (116736965685092) false = box27034_0_gram76_left := by decide +kernel

private def box27034_0_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram76_run0 0 0 0 6 (116736965685092) true).map Grid.toRows)
private def box27034_0_gram76_right : Option (Grid 12) := box27034_0_gram76_rightRows.map Grid.ofRows
private theorem box27034_0_gram76_right_eq : splitChild? row27034Orientation.signs box27034_0_gram76_run0 0 0 0 6 (116736965685092) true = box27034_0_gram76_right := by decide +kernel

private def box27034_0_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram76_left.bind (run row27034Orientation.signs 9 0x42969264642042969264426042b0b460b260))).map Grid.toRows)
private def box27034_0_gram77_run0 : Option (Grid 12) := box27034_0_gram77_run0Rows.map Grid.ofRows
private theorem box27034_0_gram77_run0_eq : (box27034_0_gram76_left.bind (run row27034Orientation.signs 9 0x42969264642042969264426042b0b460b260)) = box27034_0_gram77_run0 := by decide +kernel

private theorem box27034_0_gram77_run : box27034_0_gram76_left.bind (run row27034Orientation.signs 9 0x42969264642042969264426042b0b460b260) = box27034_0_gram77_run0 :=
  box27034_0_gram77_run0_eq

def box27034_0_gram77 : Tree 12 := .close 9 0x42969264642042969264426042b0b460b260
private theorem box27034_0_gram77_checked : box27034_0_gram77.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram76_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram77_run (by decide +kernel)

private def box27034_0_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram76_right.bind (run row27034Orientation.signs 13 0x6420429692644260423142103210216061436340631061b06140))).map Grid.toRows)
private def box27034_0_gram78_run0 : Option (Grid 12) := box27034_0_gram78_run0Rows.map Grid.ofRows
private theorem box27034_0_gram78_run0_eq : (box27034_0_gram76_right.bind (run row27034Orientation.signs 13 0x6420429692644260423142103210216061436340631061b06140)) = box27034_0_gram78_run0 := by decide +kernel

private theorem box27034_0_gram78_run : box27034_0_gram76_right.bind (run row27034Orientation.signs 13 0x6420429692644260423142103210216061436340631061b06140) = box27034_0_gram78_run0 :=
  box27034_0_gram78_run0_eq

def box27034_0_gram78 : Tree 12 := .close 13 0x6420429692644260423142103210216061436340631061b06140
private theorem box27034_0_gram78_checked : box27034_0_gram78.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram76_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram78_run (by decide +kernel)

def box27034_0_gram76 : Tree 12 := .split 1 0x4296 0 6 (116736965685092) box27034_0_gram77 box27034_0_gram78
private theorem box27034_0_gram76_checked : box27034_0_gram76.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram75_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram76_run box27034_0_gram76_left_eq box27034_0_gram76_right_eq box27034_0_gram77_checked box27034_0_gram78_checked

private def box27034_0_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram75_right.bind (run row27034Orientation.signs 7 0x6143631061436310429661436340))).map Grid.toRows)
private def box27034_0_gram79_run0 : Option (Grid 12) := box27034_0_gram79_run0Rows.map Grid.ofRows
private theorem box27034_0_gram79_run0_eq : (box27034_0_gram75_right.bind (run row27034Orientation.signs 7 0x6143631061436310429661436340)) = box27034_0_gram79_run0 := by decide +kernel

private theorem box27034_0_gram79_run : box27034_0_gram75_right.bind (run row27034Orientation.signs 7 0x6143631061436310429661436340) = box27034_0_gram79_run0 :=
  box27034_0_gram79_run0_eq

private def box27034_0_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram79_run0 0 0 0 6 (116736965685092) false).map Grid.toRows)
private def box27034_0_gram79_left : Option (Grid 12) := box27034_0_gram79_leftRows.map Grid.ofRows
private theorem box27034_0_gram79_left_eq : splitChild? row27034Orientation.signs box27034_0_gram79_run0 0 0 0 6 (116736965685092) false = box27034_0_gram79_left := by decide +kernel

private def box27034_0_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram79_run0 0 0 0 6 (116736965685092) true).map Grid.toRows)
private def box27034_0_gram79_right : Option (Grid 12) := box27034_0_gram79_rightRows.map Grid.ofRows
private theorem box27034_0_gram79_right_eq : splitChild? row27034Orientation.signs box27034_0_gram79_run0 0 0 0 6 (116736965685092) true = box27034_0_gram79_right := by decide +kernel

private def box27034_0_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram79_left.bind (run row27034Orientation.signs 20 0x50b4506465b3b451534154b0b350b150b340b1405061b45165b0b4605460b4105061b16063406140))).map Grid.toRows)
private def box27034_0_gram80_run0 : Option (Grid 12) := box27034_0_gram80_run0Rows.map Grid.ofRows
private theorem box27034_0_gram80_run0_eq : (box27034_0_gram79_left.bind (run row27034Orientation.signs 20 0x50b4506465b3b451534154b0b350b150b340b1405061b45165b0b4605460b4105061b16063406140)) = box27034_0_gram80_run0 := by decide +kernel

private theorem box27034_0_gram80_run : box27034_0_gram79_left.bind (run row27034Orientation.signs 20 0x50b4506465b3b451534154b0b350b150b340b1405061b45165b0b4605460b4105061b16063406140) = box27034_0_gram80_run0 :=
  box27034_0_gram80_run0_eq

def box27034_0_gram80 : Tree 12 := .close 20 0x50b4506465b3b451534154b0b350b150b340b1405061b45165b0b4605460b4105061b16063406140
private theorem box27034_0_gram80_checked : box27034_0_gram80.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram79_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram80_run (by decide +kernel)

private def box27034_0_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram79_right.bind (run row27034Orientation.signs 7 0x4230321021606340614060b2b260))).map Grid.toRows)
private def box27034_0_gram81_run0 : Option (Grid 12) := box27034_0_gram81_run0Rows.map Grid.ofRows
private theorem box27034_0_gram81_run0_eq : (box27034_0_gram79_right.bind (run row27034Orientation.signs 7 0x4230321021606340614060b2b260)) = box27034_0_gram81_run0 := by decide +kernel

private theorem box27034_0_gram81_run : box27034_0_gram79_right.bind (run row27034Orientation.signs 7 0x4230321021606340614060b2b260) = box27034_0_gram81_run0 :=
  box27034_0_gram81_run0_eq

private def box27034_0_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram81_run0 0 0 0 11 (-11318231354614) false).map Grid.toRows)
private def box27034_0_gram81_left : Option (Grid 12) := box27034_0_gram81_leftRows.map Grid.ofRows
private theorem box27034_0_gram81_left_eq : splitChild? row27034Orientation.signs box27034_0_gram81_run0 0 0 0 11 (-11318231354614) false = box27034_0_gram81_left := by decide +kernel

private def box27034_0_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram81_run0 0 0 0 11 (-11318231354614) true).map Grid.toRows)
private def box27034_0_gram81_right : Option (Grid 12) := box27034_0_gram81_rightRows.map Grid.ofRows
private theorem box27034_0_gram81_right_eq : splitChild? row27034Orientation.signs box27034_0_gram81_run0 0 0 0 11 (-11318231354614) true = box27034_0_gram81_right := by decide +kernel

private def box27034_0_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram81_left.bind (run row27034Orientation.signs 19 0x9043936290626042934132403210429692649164426021606140642060b242b0b460b260b410))).map Grid.toRows)
private def box27034_0_gram82_run0 : Option (Grid 12) := box27034_0_gram82_run0Rows.map Grid.ofRows
private theorem box27034_0_gram82_run0_eq : (box27034_0_gram81_left.bind (run row27034Orientation.signs 19 0x9043936290626042934132403210429692649164426021606140642060b242b0b460b260b410)) = box27034_0_gram82_run0 := by decide +kernel

private theorem box27034_0_gram82_run : box27034_0_gram81_left.bind (run row27034Orientation.signs 19 0x9043936290626042934132403210429692649164426021606140642060b242b0b460b260b410) = box27034_0_gram82_run0 :=
  box27034_0_gram82_run0_eq

def box27034_0_gram82 : Tree 12 := .close 19 0x9043936290626042934132403210429692649164426021606140642060b242b0b460b260b410
private theorem box27034_0_gram82_checked : box27034_0_gram82.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram81_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram82_run (by decide +kernel)

private def box27034_0_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram81_right.bind (run row27034Orientation.signs 14 0x40b5b451504154b0b4606420b41054636042506142b0b260b160b430))).map Grid.toRows)
private def box27034_0_gram83_run0 : Option (Grid 12) := box27034_0_gram83_run0Rows.map Grid.ofRows
private theorem box27034_0_gram83_run0_eq : (box27034_0_gram81_right.bind (run row27034Orientation.signs 14 0x40b5b451504154b0b4606420b41054636042506142b0b260b160b430)) = box27034_0_gram83_run0 := by decide +kernel

private theorem box27034_0_gram83_run : box27034_0_gram81_right.bind (run row27034Orientation.signs 14 0x40b5b451504154b0b4606420b41054636042506142b0b260b160b430) = box27034_0_gram83_run0 :=
  box27034_0_gram83_run0_eq

def box27034_0_gram83 : Tree 12 := .close 14 0x40b5b451504154b0b4606420b41054636042506142b0b260b160b430
private theorem box27034_0_gram83_checked : box27034_0_gram83.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram81_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram83_run (by decide +kernel)

def box27034_0_gram81 : Tree 12 := .split 7 0x4230321021606340614060b2b260 0 11 (-11318231354614) box27034_0_gram82 box27034_0_gram83
private theorem box27034_0_gram81_checked : box27034_0_gram81.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram79_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram81_run box27034_0_gram81_left_eq box27034_0_gram81_right_eq box27034_0_gram82_checked box27034_0_gram83_checked

def box27034_0_gram79 : Tree 12 := .split 7 0x6143631061436310429661436340 0 6 (116736965685092) box27034_0_gram80 box27034_0_gram81
private theorem box27034_0_gram79_checked : box27034_0_gram79.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram75_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram79_run box27034_0_gram79_left_eq box27034_0_gram79_right_eq box27034_0_gram80_checked box27034_0_gram81_checked

def box27034_0_gram75 : Tree 12 := .split 4 0x6140632060b2b410 4 6 (-61246738316794) box27034_0_gram76 box27034_0_gram79
private theorem box27034_0_gram75_checked : box27034_0_gram75.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram67_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram75_run box27034_0_gram75_left_eq box27034_0_gram75_right_eq box27034_0_gram76_checked box27034_0_gram79_checked

def box27034_0_gram67 : Tree 12 := .split 0 0x0 0 11 (-35259959176843) box27034_0_gram68 box27034_0_gram75
private theorem box27034_0_gram67_checked : box27034_0_gram67.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram59_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram67_run box27034_0_gram67_left_eq box27034_0_gram67_right_eq box27034_0_gram68_checked box27034_0_gram75_checked

def box27034_0_gram59 : Tree 12 := .split 0 0x0 0 6 (82861191784946) box27034_0_gram60 box27034_0_gram67
private theorem box27034_0_gram59_checked : box27034_0_gram59.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram7_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram59_run box27034_0_gram59_left_eq box27034_0_gram59_right_eq box27034_0_gram60_checked box27034_0_gram67_checked

def box27034_0_gram7 : Tree 12 := .split 0 0x0 4 6 (-108883598559678) box27034_0_gram8 box27034_0_gram59
private theorem box27034_0_gram7_checked : box27034_0_gram7.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram7_run box27034_0_gram7_left_eq box27034_0_gram7_right_eq box27034_0_gram8_checked box27034_0_gram59_checked

def box27034_0_gram1 : Tree 12 := .split 0 0x0 0 11 (-83143414821301) box27034_0_gram2 box27034_0_gram7
theorem box27034_0_gram1_checked : box27034_0_gram1.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram1_run box27034_0_gram1_left_eq box27034_0_gram1_right_eq box27034_0_gram2_checked box27034_0_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
