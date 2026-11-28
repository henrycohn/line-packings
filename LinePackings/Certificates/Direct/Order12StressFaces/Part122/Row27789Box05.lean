module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27789 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27789_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27789Pattern row27789Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27789_5_start : Option (Grid 12) := box27789_5_startRows.map Grid.ofRows
private theorem box27789_5_start_eq : (some (angleStart row27789Pattern row27789Cuts (205635062673177, 206004498580110))) = box27789_5_start := by decide +kernel

private def box27789_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_5_start.bind (run row27789Orientation.signs 6 0x61b8a395a175b1846184b041))).map Grid.toRows)
private def box27789_5_gram0_run0 : Option (Grid 12) := box27789_5_gram0_run0Rows.map Grid.ofRows
private theorem box27789_5_gram0_run0_eq : (box27789_5_start.bind (run row27789Orientation.signs 6 0x61b8a395a175b1846184b041)) = box27789_5_gram0_run0 := by decide +kernel

private theorem box27789_5_gram0_run : box27789_5_start.bind (run row27789Orientation.signs 6 0x61b8a395a175b1846184b041) = box27789_5_gram0_run0 :=
  box27789_5_gram0_run0_eq

private def box27789_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_5_gram0_run0 0 0 1 10 (127459561297800) false).map Grid.toRows)
private def box27789_5_gram0_left : Option (Grid 12) := box27789_5_gram0_leftRows.map Grid.ofRows
private theorem box27789_5_gram0_left_eq : splitChild? row27789Orientation.signs box27789_5_gram0_run0 0 0 1 10 (127459561297800) false = box27789_5_gram0_left := by decide +kernel

private def box27789_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_5_gram0_run0 0 0 1 10 (127459561297800) true).map Grid.toRows)
private def box27789_5_gram0_right : Option (Grid 12) := box27789_5_gram0_rightRows.map Grid.ofRows
private theorem box27789_5_gram0_right_eq : splitChild? row27789Orientation.signs box27789_5_gram0_run0 0 0 1 10 (127459561297800) true = box27789_5_gram0_right := by decide +kernel

private def box27789_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_5_gram0_left.bind (run row27789Orientation.signs 4 0xa072709497a191a5))).map Grid.toRows)
private def box27789_5_gram1_run0 : Option (Grid 12) := box27789_5_gram1_run0Rows.map Grid.ofRows
private theorem box27789_5_gram1_run0_eq : (box27789_5_gram0_left.bind (run row27789Orientation.signs 4 0xa072709497a191a5)) = box27789_5_gram1_run0 := by decide +kernel

private theorem box27789_5_gram1_run : box27789_5_gram0_left.bind (run row27789Orientation.signs 4 0xa072709497a191a5) = box27789_5_gram1_run0 :=
  box27789_5_gram1_run0_eq

private def box27789_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_5_gram1_run0 0 0 1 10 (88187092656645) false).map Grid.toRows)
private def box27789_5_gram1_left : Option (Grid 12) := box27789_5_gram1_leftRows.map Grid.ofRows
private theorem box27789_5_gram1_left_eq : splitChild? row27789Orientation.signs box27789_5_gram1_run0 0 0 1 10 (88187092656645) false = box27789_5_gram1_left := by decide +kernel

private def box27789_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_5_gram1_run0 0 0 1 10 (88187092656645) true).map Grid.toRows)
private def box27789_5_gram1_right : Option (Grid 12) := box27789_5_gram1_rightRows.map Grid.ofRows
private theorem box27789_5_gram1_right_eq : splitChild? row27789Orientation.signs box27789_5_gram1_run0 0 0 1 10 (88187092656645) true = box27789_5_gram1_right := by decide +kernel

private def box27789_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_5_gram1_left.bind (run row27789Orientation.signs 16 0x109440838063607270627681903161b991a5439591a471a4709497a187a154a1))).map Grid.toRows)
private def box27789_5_gram2_run0 : Option (Grid 12) := box27789_5_gram2_run0Rows.map Grid.ofRows
private theorem box27789_5_gram2_run0_eq : (box27789_5_gram1_left.bind (run row27789Orientation.signs 16 0x109440838063607270627681903161b991a5439591a471a4709497a187a154a1)) = box27789_5_gram2_run0 := by decide +kernel

private theorem box27789_5_gram2_run : box27789_5_gram1_left.bind (run row27789Orientation.signs 16 0x109440838063607270627681903161b991a5439591a471a4709497a187a154a1) = box27789_5_gram2_run0 :=
  box27789_5_gram2_run0_eq

def box27789_5_gram2 : Tree 12 := .close 16 0x109440838063607270627681903161b991a5439591a471a4709497a187a154a1
private theorem box27789_5_gram2_checked : box27789_5_gram2.checkToFrom row27789Orientation.signs (fun _ => false) box27789_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box27789_5_gram2_run (by decide +kernel)

private def box27789_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_5_gram1_right.bind (run row27789Orientation.signs 5 0x439571a497a154a1a091))).map Grid.toRows)
private def box27789_5_gram3_run0 : Option (Grid 12) := box27789_5_gram3_run0Rows.map Grid.ofRows
private theorem box27789_5_gram3_run0_eq : (box27789_5_gram1_right.bind (run row27789Orientation.signs 5 0x439571a497a154a1a091)) = box27789_5_gram3_run0 := by decide +kernel

private theorem box27789_5_gram3_run : box27789_5_gram1_right.bind (run row27789Orientation.signs 5 0x439571a497a154a1a091) = box27789_5_gram3_run0 :=
  box27789_5_gram3_run0_eq

private def box27789_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_5_gram3_run0 0 0 3 10 (-56948189814858) false).map Grid.toRows)
private def box27789_5_gram3_left : Option (Grid 12) := box27789_5_gram3_leftRows.map Grid.ofRows
private theorem box27789_5_gram3_left_eq : splitChild? row27789Orientation.signs box27789_5_gram3_run0 0 0 3 10 (-56948189814858) false = box27789_5_gram3_left := by decide +kernel

private def box27789_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_5_gram3_run0 0 0 3 10 (-56948189814858) true).map Grid.toRows)
private def box27789_5_gram3_right : Option (Grid 12) := box27789_5_gram3_rightRows.map Grid.ofRows
private theorem box27789_5_gram3_right_eq : splitChild? row27789Orientation.signs box27789_5_gram3_run0 0 0 3 10 (-56948189814858) true = box27789_5_gram3_right := by decide +kernel

private def box27789_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_5_gram3_left.bind (run row27789Orientation.signs 26 0x706276a160316180619480636072768164a960a9709487a361a380a3a683a65397a1a395739597a495a391a3a693a95373a1a031))).map Grid.toRows)
private def box27789_5_gram4_run0 : Option (Grid 12) := box27789_5_gram4_run0Rows.map Grid.ofRows
private theorem box27789_5_gram4_run0_eq : (box27789_5_gram3_left.bind (run row27789Orientation.signs 26 0x706276a160316180619480636072768164a960a9709487a361a380a3a683a65397a1a395739597a495a391a3a693a95373a1a031)) = box27789_5_gram4_run0 := by decide +kernel

private theorem box27789_5_gram4_run : box27789_5_gram3_left.bind (run row27789Orientation.signs 26 0x706276a160316180619480636072768164a960a9709487a361a380a3a683a65397a1a395739597a495a391a3a693a95373a1a031) = box27789_5_gram4_run0 :=
  box27789_5_gram4_run0_eq

def box27789_5_gram4 : Tree 12 := .close 26 0x706276a160316180619480636072768164a960a9709487a361a380a3a683a65397a1a395739597a495a391a3a693a95373a1a031
private theorem box27789_5_gram4_checked : box27789_5_gram4.checkToFrom row27789Orientation.signs (fun _ => false) box27789_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box27789_5_gram4_run (by decide +kernel)

private theorem box27789_5_gram5_run : box27789_5_gram3_right.bind (run row27789Orientation.signs 0 0x0) = box27789_5_gram3_right :=
  run_from_zero row27789Orientation.signs 0 box27789_5_gram3_right

private def box27789_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_5_gram3_right 0 0 1 10 (107823326977222) false).map Grid.toRows)
private def box27789_5_gram5_left : Option (Grid 12) := box27789_5_gram5_leftRows.map Grid.ofRows
private theorem box27789_5_gram5_left_eq : splitChild? row27789Orientation.signs box27789_5_gram3_right 0 0 1 10 (107823326977222) false = box27789_5_gram5_left := by decide +kernel

private def box27789_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_5_gram3_right 0 0 1 10 (107823326977222) true).map Grid.toRows)
private def box27789_5_gram5_right : Option (Grid 12) := box27789_5_gram5_rightRows.map Grid.ofRows
private theorem box27789_5_gram5_right_eq : splitChild? row27789Orientation.signs box27789_5_gram3_right 0 0 1 10 (107823326977222) true = box27789_5_gram5_right := by decide +kernel

private def box27789_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_5_gram5_left.bind (run row27789Orientation.signs 11 0x806360727681703171a4739480a397a187a143a1a031))).map Grid.toRows)
private def box27789_5_gram6_run0 : Option (Grid 12) := box27789_5_gram6_run0Rows.map Grid.ofRows
private theorem box27789_5_gram6_run0_eq : (box27789_5_gram5_left.bind (run row27789Orientation.signs 11 0x806360727681703171a4739480a397a187a143a1a031)) = box27789_5_gram6_run0 := by decide +kernel

private theorem box27789_5_gram6_run : box27789_5_gram5_left.bind (run row27789Orientation.signs 11 0x806360727681703171a4739480a397a187a143a1a031) = box27789_5_gram6_run0 :=
  box27789_5_gram6_run0_eq

def box27789_5_gram6 : Tree 12 := .close 11 0x806360727681703171a4739480a397a187a143a1a031
private theorem box27789_5_gram6_checked : box27789_5_gram6.checkToFrom row27789Orientation.signs (fun _ => false) box27789_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box27789_5_gram6_run (by decide +kernel)

private def box27789_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_5_gram5_right.bind (run row27789Orientation.signs 13 0x706270316083765373a17341534175a471a480a354a143a1a031))).map Grid.toRows)
private def box27789_5_gram7_run0 : Option (Grid 12) := box27789_5_gram7_run0Rows.map Grid.ofRows
private theorem box27789_5_gram7_run0_eq : (box27789_5_gram5_right.bind (run row27789Orientation.signs 13 0x706270316083765373a17341534175a471a480a354a143a1a031)) = box27789_5_gram7_run0 := by decide +kernel

private theorem box27789_5_gram7_run : box27789_5_gram5_right.bind (run row27789Orientation.signs 13 0x706270316083765373a17341534175a471a480a354a143a1a031) = box27789_5_gram7_run0 :=
  box27789_5_gram7_run0_eq

def box27789_5_gram7 : Tree 12 := .close 13 0x706270316083765373a17341534175a471a480a354a143a1a031
private theorem box27789_5_gram7_checked : box27789_5_gram7.checkToFrom row27789Orientation.signs (fun _ => false) box27789_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box27789_5_gram7_run (by decide +kernel)

def box27789_5_gram5 : Tree 12 := .split 0 0x0 1 10 (107823326977222) box27789_5_gram6 box27789_5_gram7
private theorem box27789_5_gram5_checked : box27789_5_gram5.checkToFrom row27789Orientation.signs (fun _ => false) box27789_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box27789_5_gram5_run box27789_5_gram5_left_eq box27789_5_gram5_right_eq box27789_5_gram6_checked box27789_5_gram7_checked

def box27789_5_gram3 : Tree 12 := .split 5 0x439571a497a154a1a091 3 10 (-56948189814858) box27789_5_gram4 box27789_5_gram5
private theorem box27789_5_gram3_checked : box27789_5_gram3.checkToFrom row27789Orientation.signs (fun _ => false) box27789_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27789_5_gram3_run box27789_5_gram3_left_eq box27789_5_gram3_right_eq box27789_5_gram4_checked box27789_5_gram5_checked

def box27789_5_gram1 : Tree 12 := .split 4 0xa072709497a191a5 1 10 (88187092656645) box27789_5_gram2 box27789_5_gram3
private theorem box27789_5_gram1_checked : box27789_5_gram1.checkToFrom row27789Orientation.signs (fun _ => false) box27789_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27789_5_gram1_run box27789_5_gram1_left_eq box27789_5_gram1_right_eq box27789_5_gram2_checked box27789_5_gram3_checked

private def box27789_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_5_gram0_right.bind (run row27789Orientation.signs 3 0xa6b9b1a5ba81))).map Grid.toRows)
private def box27789_5_gram8_run0 : Option (Grid 12) := box27789_5_gram8_run0Rows.map Grid.ofRows
private theorem box27789_5_gram8_run0_eq : (box27789_5_gram0_right.bind (run row27789Orientation.signs 3 0xa6b9b1a5ba81)) = box27789_5_gram8_run0 := by decide +kernel

private theorem box27789_5_gram8_run : box27789_5_gram0_right.bind (run row27789Orientation.signs 3 0xa6b9b1a5ba81) = box27789_5_gram8_run0 :=
  box27789_5_gram8_run0_eq

private def box27789_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_5_gram8_run0 0 0 1 10 (166732029938955) false).map Grid.toRows)
private def box27789_5_gram8_left : Option (Grid 12) := box27789_5_gram8_leftRows.map Grid.ofRows
private theorem box27789_5_gram8_left_eq : splitChild? row27789Orientation.signs box27789_5_gram8_run0 0 0 1 10 (166732029938955) false = box27789_5_gram8_left := by decide +kernel

private def box27789_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_5_gram8_run0 0 0 1 10 (166732029938955) true).map Grid.toRows)
private def box27789_5_gram8_right : Option (Grid 12) := box27789_5_gram8_rightRows.map Grid.ofRows
private theorem box27789_5_gram8_right_eq : splitChild? row27789Orientation.signs box27789_5_gram8_run0 0 0 1 10 (166732029938955) true = box27789_5_gram8_right := by decide +kernel

private def box27789_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_5_gram8_left.bind (run row27789Orientation.signs 2 0xb1a571a4))).map Grid.toRows)
private def box27789_5_gram9_run0 : Option (Grid 12) := box27789_5_gram9_run0Rows.map Grid.ofRows
private theorem box27789_5_gram9_run0_eq : (box27789_5_gram8_left.bind (run row27789Orientation.signs 2 0xb1a571a4)) = box27789_5_gram9_run0 := by decide +kernel

private theorem box27789_5_gram9_run : box27789_5_gram8_left.bind (run row27789Orientation.signs 2 0xb1a571a4) = box27789_5_gram9_run0 :=
  box27789_5_gram9_run0_eq

private def box27789_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_5_gram9_run0 0 0 3 10 (-56948189814858) false).map Grid.toRows)
private def box27789_5_gram9_left : Option (Grid 12) := box27789_5_gram9_leftRows.map Grid.ofRows
private theorem box27789_5_gram9_left_eq : splitChild? row27789Orientation.signs box27789_5_gram9_run0 0 0 3 10 (-56948189814858) false = box27789_5_gram9_left := by decide +kernel

private def box27789_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_5_gram9_run0 0 0 3 10 (-56948189814858) true).map Grid.toRows)
private def box27789_5_gram9_right : Option (Grid 12) := box27789_5_gram9_rightRows.map Grid.ofRows
private theorem box27789_5_gram9_right_eq : splitChild? row27789Orientation.signs box27789_5_gram9_run0 0 0 3 10 (-56948189814858) true = box27789_5_gram9_right := by decide +kernel

private def box27789_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_5_gram9_left.bind (run row27789Orientation.signs 27 0x10636072768170515031619464b361a38193a68398b150b1b03163b943b9b3a953a9b3a891a5b08495a391a380a3a693a09343a1a031))).map Grid.toRows)
private def box27789_5_gram10_run0 : Option (Grid 12) := box27789_5_gram10_run0Rows.map Grid.ofRows
private theorem box27789_5_gram10_run0_eq : (box27789_5_gram9_left.bind (run row27789Orientation.signs 27 0x10636072768170515031619464b361a38193a68398b150b1b03163b943b9b3a953a9b3a891a5b08495a391a380a3a693a09343a1a031)) = box27789_5_gram10_run0 := by decide +kernel

private theorem box27789_5_gram10_run : box27789_5_gram9_left.bind (run row27789Orientation.signs 27 0x10636072768170515031619464b361a38193a68398b150b1b03163b943b9b3a953a9b3a891a5b08495a391a380a3a693a09343a1a031) = box27789_5_gram10_run0 :=
  box27789_5_gram10_run0_eq

def box27789_5_gram10 : Tree 12 := .close 27 0x10636072768170515031619464b361a38193a68398b150b1b03163b943b9b3a953a9b3a891a5b08495a391a380a3a693a09343a1a031
private theorem box27789_5_gram10_checked : box27789_5_gram10.checkToFrom row27789Orientation.signs (fun _ => false) box27789_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box27789_5_gram10_run (by decide +kernel)

private theorem box27789_5_gram11_run : box27789_5_gram9_right.bind (run row27789Orientation.signs 0 0x0) = box27789_5_gram9_right :=
  run_from_zero row27789Orientation.signs 0 box27789_5_gram9_right

private def box27789_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_5_gram9_right 0 0 1 10 (147095795618377) false).map Grid.toRows)
private def box27789_5_gram11_left : Option (Grid 12) := box27789_5_gram11_leftRows.map Grid.ofRows
private theorem box27789_5_gram11_left_eq : splitChild? row27789Orientation.signs box27789_5_gram9_right 0 0 1 10 (147095795618377) false = box27789_5_gram11_left := by decide +kernel

private def box27789_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_5_gram9_right 0 0 1 10 (147095795618377) true).map Grid.toRows)
private def box27789_5_gram11_right : Option (Grid 12) := box27789_5_gram11_rightRows.map Grid.ofRows
private theorem box27789_5_gram11_right_eq : splitChild? row27789Orientation.signs box27789_5_gram9_right 0 0 1 10 (147095795618377) true = box27789_5_gram11_right := by decide +kernel

private def box27789_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_5_gram11_left.bind (run row27789Orientation.signs 6 0x4395a0915471a05191a571a4))).map Grid.toRows)
private def box27789_5_gram12_run0 : Option (Grid 12) := box27789_5_gram12_run0Rows.map Grid.ofRows
private theorem box27789_5_gram12_run0_eq : (box27789_5_gram11_left.bind (run row27789Orientation.signs 6 0x4395a0915471a05191a571a4)) = box27789_5_gram12_run0 := by decide +kernel

private theorem box27789_5_gram12_run : box27789_5_gram11_left.bind (run row27789Orientation.signs 6 0x4395a0915471a05191a571a4) = box27789_5_gram12_run0 :=
  box27789_5_gram12_run0_eq

private def box27789_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_5_gram12_run0 0 0 3 10 (-37965872026272) false).map Grid.toRows)
private def box27789_5_gram12_left : Option (Grid 12) := box27789_5_gram12_leftRows.map Grid.ofRows
private theorem box27789_5_gram12_left_eq : splitChild? row27789Orientation.signs box27789_5_gram12_run0 0 0 3 10 (-37965872026272) false = box27789_5_gram12_left := by decide +kernel

private def box27789_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_5_gram12_run0 0 0 3 10 (-37965872026272) true).map Grid.toRows)
private def box27789_5_gram12_right : Option (Grid 12) := box27789_5_gram12_rightRows.map Grid.ofRows
private theorem box27789_5_gram12_right_eq : splitChild? row27789Orientation.signs box27789_5_gram12_run0 0 0 3 10 (-37965872026272) true = box27789_5_gram12_right := by decide +kernel

private def box27789_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_5_gram12_left.bind (run row27789Orientation.signs 4 0xb3a9b3a891a3a693))).map Grid.toRows)
private def box27789_5_gram13_run0 : Option (Grid 12) := box27789_5_gram13_run0Rows.map Grid.ofRows
private theorem box27789_5_gram13_run0_eq : (box27789_5_gram12_left.bind (run row27789Orientation.signs 4 0xb3a9b3a891a3a693)) = box27789_5_gram13_run0 := by decide +kernel

private theorem box27789_5_gram13_run : box27789_5_gram12_left.bind (run row27789Orientation.signs 4 0xb3a9b3a891a3a693) = box27789_5_gram13_run0 :=
  box27789_5_gram13_run0_eq

private def box27789_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_5_gram13_run0 0 0 1 10 (137277678458088) false).map Grid.toRows)
private def box27789_5_gram13_left : Option (Grid 12) := box27789_5_gram13_leftRows.map Grid.ofRows
private theorem box27789_5_gram13_left_eq : splitChild? row27789Orientation.signs box27789_5_gram13_run0 0 0 1 10 (137277678458088) false = box27789_5_gram13_left := by decide +kernel

private def box27789_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_5_gram13_run0 0 0 1 10 (137277678458088) true).map Grid.toRows)
private def box27789_5_gram13_right : Option (Grid 12) := box27789_5_gram13_rightRows.map Grid.ofRows
private theorem box27789_5_gram13_right_eq : splitChild? row27789Orientation.signs box27789_5_gram13_run0 0 0 1 10 (137277678458088) true = box27789_5_gram13_right := by decide +kernel

private def box27789_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_5_gram13_left.bind (run row27789Orientation.signs 24 0x7630762076536072706276b173a1b78176817051b74173415341612061b975a471a460a350a387a154a153a143a1a031))).map Grid.toRows)
private def box27789_5_gram14_run0 : Option (Grid 12) := box27789_5_gram14_run0Rows.map Grid.ofRows
private theorem box27789_5_gram14_run0_eq : (box27789_5_gram13_left.bind (run row27789Orientation.signs 24 0x7630762076536072706276b173a1b78176817051b74173415341612061b975a471a460a350a387a154a153a143a1a031)) = box27789_5_gram14_run0 := by decide +kernel

private theorem box27789_5_gram14_run : box27789_5_gram13_left.bind (run row27789Orientation.signs 24 0x7630762076536072706276b173a1b78176817051b74173415341612061b975a471a460a350a387a154a153a143a1a031) = box27789_5_gram14_run0 :=
  box27789_5_gram14_run0_eq

def box27789_5_gram14 : Tree 12 := .close 24 0x7630762076536072706276b173a1b78176817051b74173415341612061b975a471a460a350a387a154a153a143a1a031
private theorem box27789_5_gram14_checked : box27789_5_gram14.checkToFrom row27789Orientation.signs (fun _ => false) box27789_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box27789_5_gram14_run (by decide +kernel)

private def box27789_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_5_gram13_right.bind (run row27789Orientation.signs 25 0x40964086608464b38063607276b1b7817051b741403161b9b3a9b3a8b1a575a471a4619464b391a3504387a154a143a1ba81))).map Grid.toRows)
private def box27789_5_gram15_run0 : Option (Grid 12) := box27789_5_gram15_run0Rows.map Grid.ofRows
private theorem box27789_5_gram15_run0_eq : (box27789_5_gram13_right.bind (run row27789Orientation.signs 25 0x40964086608464b38063607276b1b7817051b741403161b9b3a9b3a8b1a575a471a4619464b391a3504387a154a143a1ba81)) = box27789_5_gram15_run0 := by decide +kernel

private theorem box27789_5_gram15_run : box27789_5_gram13_right.bind (run row27789Orientation.signs 25 0x40964086608464b38063607276b1b7817051b741403161b9b3a9b3a8b1a575a471a4619464b391a3504387a154a143a1ba81) = box27789_5_gram15_run0 :=
  box27789_5_gram15_run0_eq

def box27789_5_gram15 : Tree 12 := .close 25 0x40964086608464b38063607276b1b7817051b741403161b9b3a9b3a8b1a575a471a4619464b391a3504387a154a143a1ba81
private theorem box27789_5_gram15_checked : box27789_5_gram15.checkToFrom row27789Orientation.signs (fun _ => false) box27789_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box27789_5_gram15_run (by decide +kernel)

def box27789_5_gram13 : Tree 12 := .split 4 0xb3a9b3a891a3a693 1 10 (137277678458088) box27789_5_gram14 box27789_5_gram15
private theorem box27789_5_gram13_checked : box27789_5_gram13.checkToFrom row27789Orientation.signs (fun _ => false) box27789_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box27789_5_gram13_run box27789_5_gram13_left_eq box27789_5_gram13_right_eq box27789_5_gram14_checked box27789_5_gram15_checked

private def box27789_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_5_gram12_right.bind (run row27789Orientation.signs 11 0x70627031765373a173415341608343a143a580a3a031))).map Grid.toRows)
private def box27789_5_gram16_run0 : Option (Grid 12) := box27789_5_gram16_run0Rows.map Grid.ofRows
private theorem box27789_5_gram16_run0_eq : (box27789_5_gram12_right.bind (run row27789Orientation.signs 11 0x70627031765373a173415341608343a143a580a3a031)) = box27789_5_gram16_run0 := by decide +kernel

private theorem box27789_5_gram16_run : box27789_5_gram12_right.bind (run row27789Orientation.signs 11 0x70627031765373a173415341608343a143a580a3a031) = box27789_5_gram16_run0 :=
  box27789_5_gram16_run0_eq

def box27789_5_gram16 : Tree 12 := .close 11 0x70627031765373a173415341608343a143a580a3a031
private theorem box27789_5_gram16_checked : box27789_5_gram16.checkToFrom row27789Orientation.signs (fun _ => false) box27789_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box27789_5_gram16_run (by decide +kernel)

def box27789_5_gram12 : Tree 12 := .split 6 0x4395a0915471a05191a571a4 3 10 (-37965872026272) box27789_5_gram13 box27789_5_gram16
private theorem box27789_5_gram12_checked : box27789_5_gram12.checkToFrom row27789Orientation.signs (fun _ => false) box27789_5_gram11_left = true :=
  Tree.checkToFrom_split_eq box27789_5_gram12_run box27789_5_gram12_left_eq box27789_5_gram12_right_eq box27789_5_gram13_checked box27789_5_gram16_checked

private def box27789_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_5_gram11_right.bind (run row27789Orientation.signs 32 0xa063a643a072607270627681705161b064906480b084608450848063607276b1b7a1ba51b741b031a6b961b9b3a5b1a5b7a1ba517051ba41b1a575a45471ba51ba4185415041b1a571a491a380a354a1ba81ba51a031))).map Grid.toRows)
private def box27789_5_gram17_run0 : Option (Grid 12) := box27789_5_gram17_run0Rows.map Grid.ofRows
private theorem box27789_5_gram17_run0_eq : (box27789_5_gram11_right.bind (run row27789Orientation.signs 32 0xa063a643a072607270627681705161b064906480b084608450848063607276b1b7a1ba51b741b031a6b961b9b3a5b1a5b7a1ba517051ba41b1a575a45471ba51ba4185415041b1a571a491a380a354a1ba81ba51a031)) = box27789_5_gram17_run0 := by decide +kernel

private def box27789_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_5_gram17_run0.bind (run row27789Orientation.signs 11 0xa063a643a072607270627681705161b064906480b084))).map Grid.toRows)
private def box27789_5_gram17_run32 : Option (Grid 12) := box27789_5_gram17_run32Rows.map Grid.ofRows
private theorem box27789_5_gram17_run32_eq : (box27789_5_gram17_run0.bind (run row27789Orientation.signs 11 0xa063a643a072607270627681705161b064906480b084)) = box27789_5_gram17_run32 := by decide +kernel

private theorem box27789_5_gram17_run : box27789_5_gram11_right.bind (run row27789Orientation.signs 43 0xa063a643a072607270627681705161b064906480b084608450848063607276b1b7a1ba51b741b031a6b961b9b3a5b1a5b7a1ba517051ba41b1a575a45471ba51ba4185415041b1a571a491a380a354a1ba81ba51a031) = box27789_5_gram17_run32 :=
  run_from_eq row27789Orientation.signs 32 11 0xa063a643a072607270627681705161b064906480b084608450848063607276b1b7a1ba51b741b031a6b961b9b3a5b1a5b7a1ba517051ba41b1a575a45471ba51ba4185415041b1a571a491a380a354a1ba81ba51a031 box27789_5_gram17_run0_eq (box27789_5_gram17_run32_eq)

def box27789_5_gram17 : Tree 12 := .close 43 0xa063a643a072607270627681705161b064906480b084608450848063607276b1b7a1ba51b741b031a6b961b9b3a5b1a5b7a1ba517051ba41b1a575a45471ba51ba4185415041b1a571a491a380a354a1ba81ba51a031
private theorem box27789_5_gram17_checked : box27789_5_gram17.checkToFrom row27789Orientation.signs (fun _ => false) box27789_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box27789_5_gram17_run (by decide +kernel)

def box27789_5_gram11 : Tree 12 := .split 0 0x0 1 10 (147095795618377) box27789_5_gram12 box27789_5_gram17
private theorem box27789_5_gram11_checked : box27789_5_gram11.checkToFrom row27789Orientation.signs (fun _ => false) box27789_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box27789_5_gram11_run box27789_5_gram11_left_eq box27789_5_gram11_right_eq box27789_5_gram12_checked box27789_5_gram17_checked

def box27789_5_gram9 : Tree 12 := .split 2 0xb1a571a4 3 10 (-56948189814858) box27789_5_gram10 box27789_5_gram11
private theorem box27789_5_gram9_checked : box27789_5_gram9.checkToFrom row27789Orientation.signs (fun _ => false) box27789_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box27789_5_gram9_run box27789_5_gram9_left_eq box27789_5_gram9_right_eq box27789_5_gram10_checked box27789_5_gram11_checked

private def box27789_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_5_gram8_right.bind (run row27789Orientation.signs 29 0x706276b1b7a1ba51705161b960a9b1a5917575a471a49754a6b3a693504354a143a1ba51a051a6b9b3a950a9b3a8a1b5b1a5ba81ba51a351a031))).map Grid.toRows)
private def box27789_5_gram18_run0 : Option (Grid 12) := box27789_5_gram18_run0Rows.map Grid.ofRows
private theorem box27789_5_gram18_run0_eq : (box27789_5_gram8_right.bind (run row27789Orientation.signs 29 0x706276b1b7a1ba51705161b960a9b1a5917575a471a49754a6b3a693504354a143a1ba51a051a6b9b3a950a9b3a8a1b5b1a5ba81ba51a351a031)) = box27789_5_gram18_run0 := by decide +kernel

private theorem box27789_5_gram18_run : box27789_5_gram8_right.bind (run row27789Orientation.signs 29 0x706276b1b7a1ba51705161b960a9b1a5917575a471a49754a6b3a693504354a143a1ba51a051a6b9b3a950a9b3a8a1b5b1a5ba81ba51a351a031) = box27789_5_gram18_run0 :=
  box27789_5_gram18_run0_eq

def box27789_5_gram18 : Tree 12 := .close 29 0x706276b1b7a1ba51705161b960a9b1a5917575a471a49754a6b3a693504354a143a1ba51a051a6b9b3a950a9b3a8a1b5b1a5ba81ba51a351a031
private theorem box27789_5_gram18_checked : box27789_5_gram18.checkToFrom row27789Orientation.signs (fun _ => false) box27789_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box27789_5_gram18_run (by decide +kernel)

def box27789_5_gram8 : Tree 12 := .split 3 0xa6b9b1a5ba81 1 10 (166732029938955) box27789_5_gram9 box27789_5_gram18
private theorem box27789_5_gram8_checked : box27789_5_gram8.checkToFrom row27789Orientation.signs (fun _ => false) box27789_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27789_5_gram8_run box27789_5_gram8_left_eq box27789_5_gram8_right_eq box27789_5_gram9_checked box27789_5_gram18_checked

def box27789_5_gram0 : Tree 12 := .split 6 0x61b8a395a175b1846184b041 1 10 (127459561297800) box27789_5_gram1 box27789_5_gram8
private theorem box27789_5_gram0_checked : box27789_5_gram0.checkToFrom row27789Orientation.signs (fun _ => false) box27789_5_start = true :=
  Tree.checkToFrom_split_eq box27789_5_gram0_run box27789_5_gram0_left_eq box27789_5_gram0_right_eq box27789_5_gram1_checked box27789_5_gram8_checked

def box27789_5 : CoherenceTree 12 := .box box27789_5_gram0

theorem box27789_5_checked : box27789_5.withAngles row27789Pattern row27789Orientation.signs row27789Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27789Pattern) (s := row27789Orientation.signs) (cuts := row27789Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27789_5_gram0)
    box27789_5_start_eq box27789_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
