module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12095Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12095Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12095 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12095_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12095Pattern row12095Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box12095_9_start : Option (Grid 12) := box12095_9_startRows.map Grid.ofRows
private theorem box12095_9_start_eq : (some (angleStart row12095Pattern row12095Cuts (207112806300908, 207482242207841))) = box12095_9_start := by decide +kernel

private def box12095_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_9_start.bind (run row12095Orientation.signs 7 0xb073b38787b37083b38787b3b083))).map Grid.toRows)
private def box12095_9_gram0_run0 : Option (Grid 12) := box12095_9_gram0_run0Rows.map Grid.ofRows
private theorem box12095_9_gram0_run0_eq : (box12095_9_start.bind (run row12095Orientation.signs 7 0xb073b38787b37083b38787b3b083)) = box12095_9_gram0_run0 := by decide +kernel

private theorem box12095_9_gram0_run : box12095_9_start.bind (run row12095Orientation.signs 7 0xb073b38787b37083b38787b3b083) = box12095_9_gram0_run0 :=
  box12095_9_gram0_run0_eq

private def box12095_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram0_run0 0 0 3 4 (115399824534877) false).map Grid.toRows)
private def box12095_9_gram0_left : Option (Grid 12) := box12095_9_gram0_leftRows.map Grid.ofRows
private theorem box12095_9_gram0_left_eq : splitChild? row12095Orientation.signs box12095_9_gram0_run0 0 0 3 4 (115399824534877) false = box12095_9_gram0_left := by decide +kernel

private def box12095_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram0_run0 0 0 3 4 (115399824534877) true).map Grid.toRows)
private def box12095_9_gram0_right : Option (Grid 12) := box12095_9_gram0_rightRows.map Grid.ofRows
private theorem box12095_9_gram0_right_eq : splitChild? row12095Orientation.signs box12095_9_gram0_run0 0 0 3 4 (115399824534877) true = box12095_9_gram0_right := by decide +kernel

private theorem box12095_9_gram1_run : box12095_9_gram0_left.bind (run row12095Orientation.signs 0 0x0) = box12095_9_gram0_left :=
  run_from_zero row12095Orientation.signs 0 box12095_9_gram0_left

private def box12095_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram0_left 0 0 4 11 (-121893589784175) false).map Grid.toRows)
private def box12095_9_gram1_left : Option (Grid 12) := box12095_9_gram1_leftRows.map Grid.ofRows
private theorem box12095_9_gram1_left_eq : splitChild? row12095Orientation.signs box12095_9_gram0_left 0 0 4 11 (-121893589784175) false = box12095_9_gram1_left := by decide +kernel

private def box12095_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram0_left 0 0 4 11 (-121893589784175) true).map Grid.toRows)
private def box12095_9_gram1_right : Option (Grid 12) := box12095_9_gram1_rightRows.map Grid.ofRows
private theorem box12095_9_gram1_right_eq : splitChild? row12095Orientation.signs box12095_9_gram0_left 0 0 4 11 (-121893589784175) true = box12095_9_gram1_right := by decide +kernel

private theorem box12095_9_gram2_run : box12095_9_gram1_left.bind (run row12095Orientation.signs 0 0x0) = box12095_9_gram1_left :=
  run_from_zero row12095Orientation.signs 0 box12095_9_gram1_left

private def box12095_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram1_left 0 0 3 11 (79857821334057) false).map Grid.toRows)
private def box12095_9_gram2_left : Option (Grid 12) := box12095_9_gram2_leftRows.map Grid.ofRows
private theorem box12095_9_gram2_left_eq : splitChild? row12095Orientation.signs box12095_9_gram1_left 0 0 3 11 (79857821334057) false = box12095_9_gram2_left := by decide +kernel

private def box12095_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram1_left 0 0 3 11 (79857821334057) true).map Grid.toRows)
private def box12095_9_gram2_right : Option (Grid 12) := box12095_9_gram2_rightRows.map Grid.ofRows
private theorem box12095_9_gram2_right_eq : splitChild? row12095Orientation.signs box12095_9_gram1_left 0 0 3 11 (79857821334057) true = box12095_9_gram2_right := by decide +kernel

private def box12095_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_9_gram2_left.bind (run row12095Orientation.signs 1 0xb073))).map Grid.toRows)
private def box12095_9_gram3_run0 : Option (Grid 12) := box12095_9_gram3_run0Rows.map Grid.ofRows
private theorem box12095_9_gram3_run0_eq : (box12095_9_gram2_left.bind (run row12095Orientation.signs 1 0xb073)) = box12095_9_gram3_run0 := by decide +kernel

private theorem box12095_9_gram3_run : box12095_9_gram2_left.bind (run row12095Orientation.signs 1 0xb073) = box12095_9_gram3_run0 :=
  box12095_9_gram3_run0_eq

private def box12095_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram3_run0 0 0 3 4 (69358615698395) false).map Grid.toRows)
private def box12095_9_gram3_left : Option (Grid 12) := box12095_9_gram3_leftRows.map Grid.ofRows
private theorem box12095_9_gram3_left_eq : splitChild? row12095Orientation.signs box12095_9_gram3_run0 0 0 3 4 (69358615698395) false = box12095_9_gram3_left := by decide +kernel

private def box12095_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram3_run0 0 0 3 4 (69358615698395) true).map Grid.toRows)
private def box12095_9_gram3_right : Option (Grid 12) := box12095_9_gram3_rightRows.map Grid.ofRows
private theorem box12095_9_gram3_right_eq : splitChild? row12095Orientation.signs box12095_9_gram3_run0 0 0 3 4 (69358615698395) true = box12095_9_gram3_right := by decide +kernel

private def box12095_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_9_gram3_left.bind (run row12095Orientation.signs 3 0x639493644031))).map Grid.toRows)
private def box12095_9_gram4_run0 : Option (Grid 12) := box12095_9_gram4_run0Rows.map Grid.ofRows
private theorem box12095_9_gram4_run0_eq : (box12095_9_gram3_left.bind (run row12095Orientation.signs 3 0x639493644031)) = box12095_9_gram4_run0 := by decide +kernel

private theorem box12095_9_gram4_run : box12095_9_gram3_left.bind (run row12095Orientation.signs 3 0x639493644031) = box12095_9_gram4_run0 :=
  box12095_9_gram4_run0_eq

private def box12095_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram4_run0 0 0 4 11 (-164687915996008) false).map Grid.toRows)
private def box12095_9_gram4_left : Option (Grid 12) := box12095_9_gram4_leftRows.map Grid.ofRows
private theorem box12095_9_gram4_left_eq : splitChild? row12095Orientation.signs box12095_9_gram4_run0 0 0 4 11 (-164687915996008) false = box12095_9_gram4_left := by decide +kernel

private def box12095_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram4_run0 0 0 4 11 (-164687915996008) true).map Grid.toRows)
private def box12095_9_gram4_right : Option (Grid 12) := box12095_9_gram4_rightRows.map Grid.ofRows
private theorem box12095_9_gram4_right_eq : splitChild? row12095Orientation.signs box12095_9_gram4_run0 0 0 4 11 (-164687915996008) true = box12095_9_gram4_right := by decide +kernel

private theorem box12095_9_gram5_run : box12095_9_gram4_left.bind (run row12095Orientation.signs 0 0x0) = box12095_9_gram4_left :=
  run_from_zero row12095Orientation.signs 0 box12095_9_gram4_left

private def box12095_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram4_left 0 0 3 11 (51587614097985) false).map Grid.toRows)
private def box12095_9_gram5_left : Option (Grid 12) := box12095_9_gram5_leftRows.map Grid.ofRows
private theorem box12095_9_gram5_left_eq : splitChild? row12095Orientation.signs box12095_9_gram4_left 0 0 3 11 (51587614097985) false = box12095_9_gram5_left := by decide +kernel

private def box12095_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram4_left 0 0 3 11 (51587614097985) true).map Grid.toRows)
private def box12095_9_gram5_right : Option (Grid 12) := box12095_9_gram5_rightRows.map Grid.ofRows
private theorem box12095_9_gram5_right_eq : splitChild? row12095Orientation.signs box12095_9_gram4_left 0 0 3 11 (51587614097985) true = box12095_9_gram5_right := by decide +kernel

private def box12095_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_9_gram5_left.bind (run row12095Orientation.signs 7 0x843181b3b194914393b4b173b073))).map Grid.toRows)
private def box12095_9_gram6_run0 : Option (Grid 12) := box12095_9_gram6_run0Rows.map Grid.ofRows
private theorem box12095_9_gram6_run0_eq : (box12095_9_gram5_left.bind (run row12095Orientation.signs 7 0x843181b3b194914393b4b173b073)) = box12095_9_gram6_run0 := by decide +kernel

private theorem box12095_9_gram6_run : box12095_9_gram5_left.bind (run row12095Orientation.signs 7 0x843181b3b194914393b4b173b073) = box12095_9_gram6_run0 :=
  box12095_9_gram6_run0_eq

private def box12095_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram6_run0 0 0 3 4 (46338011280154) false).map Grid.toRows)
private def box12095_9_gram6_left : Option (Grid 12) := box12095_9_gram6_leftRows.map Grid.ofRows
private theorem box12095_9_gram6_left_eq : splitChild? row12095Orientation.signs box12095_9_gram6_run0 0 0 3 4 (46338011280154) false = box12095_9_gram6_left := by decide +kernel

private def box12095_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram6_run0 0 0 3 4 (46338011280154) true).map Grid.toRows)
private def box12095_9_gram6_right : Option (Grid 12) := box12095_9_gram6_rightRows.map Grid.ofRows
private theorem box12095_9_gram6_right_eq : splitChild? row12095Orientation.signs box12095_9_gram6_run0 0 0 3 4 (46338011280154) true = box12095_9_gram6_right := by decide +kernel

private def box12095_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_9_gram6_left.bind (run row12095Orientation.signs 2 0x84b38431))).map Grid.toRows)
private def box12095_9_gram7_run0 : Option (Grid 12) := box12095_9_gram7_run0Rows.map Grid.ofRows
private theorem box12095_9_gram7_run0_eq : (box12095_9_gram6_left.bind (run row12095Orientation.signs 2 0x84b38431)) = box12095_9_gram7_run0 := by decide +kernel

private theorem box12095_9_gram7_run : box12095_9_gram6_left.bind (run row12095Orientation.signs 2 0x84b38431) = box12095_9_gram7_run0 :=
  box12095_9_gram7_run0_eq

def box12095_9_gram7 : Tree 12 := .close 2 0x84b38431
private theorem box12095_9_gram7_checked : box12095_9_gram7.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box12095_9_gram7_run (by decide +kernel)

private def box12095_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_9_gram6_right.bind (run row12095Orientation.signs 4 0xb340b08480434031))).map Grid.toRows)
private def box12095_9_gram8_run0 : Option (Grid 12) := box12095_9_gram8_run0Rows.map Grid.ofRows
private theorem box12095_9_gram8_run0_eq : (box12095_9_gram6_right.bind (run row12095Orientation.signs 4 0xb340b08480434031)) = box12095_9_gram8_run0 := by decide +kernel

private theorem box12095_9_gram8_run : box12095_9_gram6_right.bind (run row12095Orientation.signs 4 0xb340b08480434031) = box12095_9_gram8_run0 :=
  box12095_9_gram8_run0_eq

def box12095_9_gram8 : Tree 12 := .close 4 0xb340b08480434031
private theorem box12095_9_gram8_checked : box12095_9_gram8.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box12095_9_gram8_run (by decide +kernel)

def box12095_9_gram6 : Tree 12 := .split 7 0x843181b3b194914393b4b173b073 3 4 (46338011280154) box12095_9_gram7 box12095_9_gram8
private theorem box12095_9_gram6_checked : box12095_9_gram6.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box12095_9_gram6_run box12095_9_gram6_left_eq box12095_9_gram6_right_eq box12095_9_gram7_checked box12095_9_gram8_checked

private def box12095_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_9_gram5_right.bind (run row12095Orientation.signs 5 0x84b0b073708387b3b083))).map Grid.toRows)
private def box12095_9_gram9_run0 : Option (Grid 12) := box12095_9_gram9_run0Rows.map Grid.ofRows
private theorem box12095_9_gram9_run0_eq : (box12095_9_gram5_right.bind (run row12095Orientation.signs 5 0x84b0b073708387b3b083)) = box12095_9_gram9_run0 := by decide +kernel

private theorem box12095_9_gram9_run : box12095_9_gram5_right.bind (run row12095Orientation.signs 5 0x84b0b073708387b3b083) = box12095_9_gram9_run0 :=
  box12095_9_gram9_run0_eq

private def box12095_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram9_run0 0 0 3 4 (46338011280154) false).map Grid.toRows)
private def box12095_9_gram9_left : Option (Grid 12) := box12095_9_gram9_leftRows.map Grid.ofRows
private theorem box12095_9_gram9_left_eq : splitChild? row12095Orientation.signs box12095_9_gram9_run0 0 0 3 4 (46338011280154) false = box12095_9_gram9_left := by decide +kernel

private def box12095_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram9_run0 0 0 3 4 (46338011280154) true).map Grid.toRows)
private def box12095_9_gram9_right : Option (Grid 12) := box12095_9_gram9_rightRows.map Grid.ofRows
private theorem box12095_9_gram9_right_eq : splitChild? row12095Orientation.signs box12095_9_gram9_run0 0 0 3 4 (46338011280154) true = box12095_9_gram9_right := by decide +kernel

private def box12095_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_9_gram9_left.bind (run row12095Orientation.signs 3 0x439893b484b3))).map Grid.toRows)
private def box12095_9_gram10_run0 : Option (Grid 12) := box12095_9_gram10_run0Rows.map Grid.ofRows
private theorem box12095_9_gram10_run0_eq : (box12095_9_gram9_left.bind (run row12095Orientation.signs 3 0x439893b484b3)) = box12095_9_gram10_run0 := by decide +kernel

private theorem box12095_9_gram10_run : box12095_9_gram9_left.bind (run row12095Orientation.signs 3 0x439893b484b3) = box12095_9_gram10_run0 :=
  box12095_9_gram10_run0_eq

def box12095_9_gram10 : Tree 12 := .close 3 0x439893b484b3
private theorem box12095_9_gram10_checked : box12095_9_gram10.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box12095_9_gram10_run (by decide +kernel)

private def box12095_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_9_gram9_right.bind (run row12095Orientation.signs 5 0xb09490b3b04390414031))).map Grid.toRows)
private def box12095_9_gram11_run0 : Option (Grid 12) := box12095_9_gram11_run0Rows.map Grid.ofRows
private theorem box12095_9_gram11_run0_eq : (box12095_9_gram9_right.bind (run row12095Orientation.signs 5 0xb09490b3b04390414031)) = box12095_9_gram11_run0 := by decide +kernel

private theorem box12095_9_gram11_run : box12095_9_gram9_right.bind (run row12095Orientation.signs 5 0xb09490b3b04390414031) = box12095_9_gram11_run0 :=
  box12095_9_gram11_run0_eq

def box12095_9_gram11 : Tree 12 := .close 5 0xb09490b3b04390414031
private theorem box12095_9_gram11_checked : box12095_9_gram11.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box12095_9_gram11_run (by decide +kernel)

def box12095_9_gram9 : Tree 12 := .split 5 0x84b0b073708387b3b083 3 4 (46338011280154) box12095_9_gram10 box12095_9_gram11
private theorem box12095_9_gram9_checked : box12095_9_gram9.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box12095_9_gram9_run box12095_9_gram9_left_eq box12095_9_gram9_right_eq box12095_9_gram10_checked box12095_9_gram11_checked

def box12095_9_gram5 : Tree 12 := .split 0 0x0 3 11 (51587614097985) box12095_9_gram6 box12095_9_gram9
private theorem box12095_9_gram5_checked : box12095_9_gram5.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box12095_9_gram5_run box12095_9_gram5_left_eq box12095_9_gram5_right_eq box12095_9_gram6_checked box12095_9_gram9_checked

private def box12095_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_9_gram4_right.bind (run row12095Orientation.signs 5 0xb394936464b963b4b643))).map Grid.toRows)
private def box12095_9_gram12_run0 : Option (Grid 12) := box12095_9_gram12_run0Rows.map Grid.ofRows
private theorem box12095_9_gram12_run0_eq : (box12095_9_gram4_right.bind (run row12095Orientation.signs 5 0xb394936464b963b4b643)) = box12095_9_gram12_run0 := by decide +kernel

private theorem box12095_9_gram12_run : box12095_9_gram4_right.bind (run row12095Orientation.signs 5 0xb394936464b963b4b643) = box12095_9_gram12_run0 :=
  box12095_9_gram12_run0_eq

def box12095_9_gram12 : Tree 12 := .close 5 0xb394936464b963b4b643
private theorem box12095_9_gram12_checked : box12095_9_gram12.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box12095_9_gram12_run (by decide +kernel)

def box12095_9_gram4 : Tree 12 := .split 3 0x639493644031 4 11 (-164687915996008) box12095_9_gram5 box12095_9_gram12
private theorem box12095_9_gram4_checked : box12095_9_gram4.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box12095_9_gram4_run box12095_9_gram4_left_eq box12095_9_gram4_right_eq box12095_9_gram5_checked box12095_9_gram12_checked

private def box12095_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_9_gram3_right.bind (run row12095Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12095_9_gram13_run0 : Option (Grid 12) := box12095_9_gram13_run0Rows.map Grid.ofRows
private theorem box12095_9_gram13_run0_eq : (box12095_9_gram3_right.bind (run row12095Orientation.signs 1 0x4031)) = box12095_9_gram13_run0 := by decide +kernel

private theorem box12095_9_gram13_run : box12095_9_gram3_right.bind (run row12095Orientation.signs 1 0x4031) = box12095_9_gram13_run0 :=
  box12095_9_gram13_run0_eq

private def box12095_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram13_run0 0 0 4 11 (-164687915996008) false).map Grid.toRows)
private def box12095_9_gram13_left : Option (Grid 12) := box12095_9_gram13_leftRows.map Grid.ofRows
private theorem box12095_9_gram13_left_eq : splitChild? row12095Orientation.signs box12095_9_gram13_run0 0 0 4 11 (-164687915996008) false = box12095_9_gram13_left := by decide +kernel

private def box12095_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram13_run0 0 0 4 11 (-164687915996008) true).map Grid.toRows)
private def box12095_9_gram13_right : Option (Grid 12) := box12095_9_gram13_rightRows.map Grid.ofRows
private theorem box12095_9_gram13_right_eq : splitChild? row12095Orientation.signs box12095_9_gram13_run0 0 0 4 11 (-164687915996008) true = box12095_9_gram13_right := by decide +kernel

private theorem box12095_9_gram14_run : box12095_9_gram13_left.bind (run row12095Orientation.signs 0 0x0) = box12095_9_gram13_left :=
  run_from_zero row12095Orientation.signs 0 box12095_9_gram13_left

private def box12095_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram13_left 0 0 3 11 (51587614097985) false).map Grid.toRows)
private def box12095_9_gram14_left : Option (Grid 12) := box12095_9_gram14_leftRows.map Grid.ofRows
private theorem box12095_9_gram14_left_eq : splitChild? row12095Orientation.signs box12095_9_gram13_left 0 0 3 11 (51587614097985) false = box12095_9_gram14_left := by decide +kernel

private def box12095_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram13_left 0 0 3 11 (51587614097985) true).map Grid.toRows)
private def box12095_9_gram14_right : Option (Grid 12) := box12095_9_gram14_rightRows.map Grid.ofRows
private theorem box12095_9_gram14_right_eq : splitChild? row12095Orientation.signs box12095_9_gram13_left 0 0 3 11 (51587614097985) true = box12095_9_gram14_right := by decide +kernel

private def box12095_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_9_gram14_left.bind (run row12095Orientation.signs 2 0x84b0b073))).map Grid.toRows)
private def box12095_9_gram15_run0 : Option (Grid 12) := box12095_9_gram15_run0Rows.map Grid.ofRows
private theorem box12095_9_gram15_run0_eq : (box12095_9_gram14_left.bind (run row12095Orientation.signs 2 0x84b0b073)) = box12095_9_gram15_run0 := by decide +kernel

private theorem box12095_9_gram15_run : box12095_9_gram14_left.bind (run row12095Orientation.signs 2 0x84b0b073) = box12095_9_gram15_run0 :=
  box12095_9_gram15_run0_eq

private def box12095_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram15_run0 0 0 3 4 (92379220116636) false).map Grid.toRows)
private def box12095_9_gram15_left : Option (Grid 12) := box12095_9_gram15_leftRows.map Grid.ofRows
private theorem box12095_9_gram15_left_eq : splitChild? row12095Orientation.signs box12095_9_gram15_run0 0 0 3 4 (92379220116636) false = box12095_9_gram15_left := by decide +kernel

private def box12095_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram15_run0 0 0 3 4 (92379220116636) true).map Grid.toRows)
private def box12095_9_gram15_right : Option (Grid 12) := box12095_9_gram15_rightRows.map Grid.ofRows
private theorem box12095_9_gram15_right_eq : splitChild? row12095Orientation.signs box12095_9_gram15_run0 0 0 3 4 (92379220116636) true = box12095_9_gram15_right := by decide +kernel

private def box12095_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_9_gram15_left.bind (run row12095Orientation.signs 3 0x439893b484b3))).map Grid.toRows)
private def box12095_9_gram16_run0 : Option (Grid 12) := box12095_9_gram16_run0Rows.map Grid.ofRows
private theorem box12095_9_gram16_run0_eq : (box12095_9_gram15_left.bind (run row12095Orientation.signs 3 0x439893b484b3)) = box12095_9_gram16_run0 := by decide +kernel

private theorem box12095_9_gram16_run : box12095_9_gram15_left.bind (run row12095Orientation.signs 3 0x439893b484b3) = box12095_9_gram16_run0 :=
  box12095_9_gram16_run0_eq

def box12095_9_gram16 : Tree 12 := .close 3 0x439893b484b3
private theorem box12095_9_gram16_checked : box12095_9_gram16.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box12095_9_gram16_run (by decide +kernel)

private def box12095_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_9_gram15_right.bind (run row12095Orientation.signs 11 0x809490b3b043403184b0431093b44031431090414031))).map Grid.toRows)
private def box12095_9_gram17_run0 : Option (Grid 12) := box12095_9_gram17_run0Rows.map Grid.ofRows
private theorem box12095_9_gram17_run0_eq : (box12095_9_gram15_right.bind (run row12095Orientation.signs 11 0x809490b3b043403184b0431093b44031431090414031)) = box12095_9_gram17_run0 := by decide +kernel

private theorem box12095_9_gram17_run : box12095_9_gram15_right.bind (run row12095Orientation.signs 11 0x809490b3b043403184b0431093b44031431090414031) = box12095_9_gram17_run0 :=
  box12095_9_gram17_run0_eq

def box12095_9_gram17 : Tree 12 := .close 11 0x809490b3b043403184b0431093b44031431090414031
private theorem box12095_9_gram17_checked : box12095_9_gram17.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box12095_9_gram17_run (by decide +kernel)

def box12095_9_gram15 : Tree 12 := .split 2 0x84b0b073 3 4 (92379220116636) box12095_9_gram16 box12095_9_gram17
private theorem box12095_9_gram15_checked : box12095_9_gram15.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box12095_9_gram15_run box12095_9_gram15_left_eq box12095_9_gram15_right_eq box12095_9_gram16_checked box12095_9_gram17_checked

private def box12095_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_9_gram14_right.bind (run row12095Orientation.signs 32 0x431040b9b094b05490b35062605293b0654054ba90b4b05460545043b54054ba53b8b5a8a840b5409084a0545043904154ba53b8b5a8a894918484b0b540b073548070838173a043504384b0a3b853b887b3b083b073))).map Grid.toRows)
private def box12095_9_gram18_run0 : Option (Grid 12) := box12095_9_gram18_run0Rows.map Grid.ofRows
private theorem box12095_9_gram18_run0_eq : (box12095_9_gram14_right.bind (run row12095Orientation.signs 32 0x431040b9b094b05490b35062605293b0654054ba90b4b05460545043b54054ba53b8b5a8a840b5409084a0545043904154ba53b8b5a8a894918484b0b540b073548070838173a043504384b0a3b853b887b3b083b073)) = box12095_9_gram18_run0 := by decide +kernel

private def box12095_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_9_gram18_run0.bind (run row12095Orientation.signs 11 0x431040b9b094b05490b35062605293b0654054ba90b4))).map Grid.toRows)
private def box12095_9_gram18_run32 : Option (Grid 12) := box12095_9_gram18_run32Rows.map Grid.ofRows
private theorem box12095_9_gram18_run32_eq : (box12095_9_gram18_run0.bind (run row12095Orientation.signs 11 0x431040b9b094b05490b35062605293b0654054ba90b4)) = box12095_9_gram18_run32 := by decide +kernel

private theorem box12095_9_gram18_run : box12095_9_gram14_right.bind (run row12095Orientation.signs 43 0x431040b9b094b05490b35062605293b0654054ba90b4b05460545043b54054ba53b8b5a8a840b5409084a0545043904154ba53b8b5a8a894918484b0b540b073548070838173a043504384b0a3b853b887b3b083b073) = box12095_9_gram18_run32 :=
  run_from_eq row12095Orientation.signs 32 11 0x431040b9b094b05490b35062605293b0654054ba90b4b05460545043b54054ba53b8b5a8a840b5409084a0545043904154ba53b8b5a8a894918484b0b540b073548070838173a043504384b0a3b853b887b3b083b073 box12095_9_gram18_run0_eq (box12095_9_gram18_run32_eq)

def box12095_9_gram18 : Tree 12 := .close 43 0x431040b9b094b05490b35062605293b0654054ba90b4b05460545043b54054ba53b8b5a8a840b5409084a0545043904154ba53b8b5a8a894918484b0b540b073548070838173a043504384b0a3b853b887b3b083b073
private theorem box12095_9_gram18_checked : box12095_9_gram18.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box12095_9_gram18_run (by decide +kernel)

def box12095_9_gram14 : Tree 12 := .split 0 0x0 3 11 (51587614097985) box12095_9_gram15 box12095_9_gram18
private theorem box12095_9_gram14_checked : box12095_9_gram14.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box12095_9_gram14_run box12095_9_gram14_left_eq box12095_9_gram14_right_eq box12095_9_gram15_checked box12095_9_gram18_checked

private def box12095_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_9_gram13_right.bind (run row12095Orientation.signs 5 0x80b484baa89484b384b0))).map Grid.toRows)
private def box12095_9_gram19_run0 : Option (Grid 12) := box12095_9_gram19_run0Rows.map Grid.ofRows
private theorem box12095_9_gram19_run0_eq : (box12095_9_gram13_right.bind (run row12095Orientation.signs 5 0x80b484baa89484b384b0)) = box12095_9_gram19_run0 := by decide +kernel

private theorem box12095_9_gram19_run : box12095_9_gram13_right.bind (run row12095Orientation.signs 5 0x80b484baa89484b384b0) = box12095_9_gram19_run0 :=
  box12095_9_gram19_run0_eq

def box12095_9_gram19 : Tree 12 := .close 5 0x80b484baa89484b384b0
private theorem box12095_9_gram19_checked : box12095_9_gram19.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box12095_9_gram19_run (by decide +kernel)

def box12095_9_gram13 : Tree 12 := .split 1 0x4031 4 11 (-164687915996008) box12095_9_gram14 box12095_9_gram19
private theorem box12095_9_gram13_checked : box12095_9_gram13.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box12095_9_gram13_run box12095_9_gram13_left_eq box12095_9_gram13_right_eq box12095_9_gram14_checked box12095_9_gram19_checked

def box12095_9_gram3 : Tree 12 := .split 1 0xb073 3 4 (69358615698395) box12095_9_gram4 box12095_9_gram13
private theorem box12095_9_gram3_checked : box12095_9_gram3.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box12095_9_gram3_run box12095_9_gram3_left_eq box12095_9_gram3_right_eq box12095_9_gram4_checked box12095_9_gram13_checked

private def box12095_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_9_gram2_right.bind (run row12095Orientation.signs 13 0xb07370b8b38787b3b07370b863b7b38787b3b693b083b873b073))).map Grid.toRows)
private def box12095_9_gram20_run0 : Option (Grid 12) := box12095_9_gram20_run0Rows.map Grid.ofRows
private theorem box12095_9_gram20_run0_eq : (box12095_9_gram2_right.bind (run row12095Orientation.signs 13 0xb07370b8b38787b3b07370b863b7b38787b3b693b083b873b073)) = box12095_9_gram20_run0 := by decide +kernel

private theorem box12095_9_gram20_run : box12095_9_gram2_right.bind (run row12095Orientation.signs 13 0xb07370b8b38787b3b07370b863b7b38787b3b693b083b873b073) = box12095_9_gram20_run0 :=
  box12095_9_gram20_run0_eq

private def box12095_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram20_run0 0 0 3 4 (69358615698395) false).map Grid.toRows)
private def box12095_9_gram20_left : Option (Grid 12) := box12095_9_gram20_leftRows.map Grid.ofRows
private theorem box12095_9_gram20_left_eq : splitChild? row12095Orientation.signs box12095_9_gram20_run0 0 0 3 4 (69358615698395) false = box12095_9_gram20_left := by decide +kernel

private def box12095_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram20_run0 0 0 3 4 (69358615698395) true).map Grid.toRows)
private def box12095_9_gram20_right : Option (Grid 12) := box12095_9_gram20_rightRows.map Grid.ofRows
private theorem box12095_9_gram20_right_eq : splitChild? row12095Orientation.signs box12095_9_gram20_run0 0 0 3 4 (69358615698395) true = box12095_9_gram20_right := by decide +kernel

private def box12095_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_9_gram20_left.bind (run row12095Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12095_9_gram21_run0 : Option (Grid 12) := box12095_9_gram21_run0Rows.map Grid.ofRows
private theorem box12095_9_gram21_run0_eq : (box12095_9_gram20_left.bind (run row12095Orientation.signs 1 0x4031)) = box12095_9_gram21_run0 := by decide +kernel

private theorem box12095_9_gram21_run : box12095_9_gram20_left.bind (run row12095Orientation.signs 1 0x4031) = box12095_9_gram21_run0 :=
  box12095_9_gram21_run0_eq

private def box12095_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram21_run0 0 0 4 11 (-164687915996008) false).map Grid.toRows)
private def box12095_9_gram21_left : Option (Grid 12) := box12095_9_gram21_leftRows.map Grid.ofRows
private theorem box12095_9_gram21_left_eq : splitChild? row12095Orientation.signs box12095_9_gram21_run0 0 0 4 11 (-164687915996008) false = box12095_9_gram21_left := by decide +kernel

private def box12095_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram21_run0 0 0 4 11 (-164687915996008) true).map Grid.toRows)
private def box12095_9_gram21_right : Option (Grid 12) := box12095_9_gram21_rightRows.map Grid.ofRows
private theorem box12095_9_gram21_right_eq : splitChild? row12095Orientation.signs box12095_9_gram21_run0 0 0 4 11 (-164687915996008) true = box12095_9_gram21_right := by decide +kernel

private theorem box12095_9_gram22_run : box12095_9_gram21_left.bind (run row12095Orientation.signs 0 0x0) = box12095_9_gram21_left :=
  run_from_zero row12095Orientation.signs 0 box12095_9_gram21_left

private def box12095_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram21_left 0 0 3 11 (106174467177763) false).map Grid.toRows)
private def box12095_9_gram22_left : Option (Grid 12) := box12095_9_gram22_leftRows.map Grid.ofRows
private theorem box12095_9_gram22_left_eq : splitChild? row12095Orientation.signs box12095_9_gram21_left 0 0 3 11 (106174467177763) false = box12095_9_gram22_left := by decide +kernel

private def box12095_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram21_left 0 0 3 11 (106174467177763) true).map Grid.toRows)
private def box12095_9_gram22_right : Option (Grid 12) := box12095_9_gram22_rightRows.map Grid.ofRows
private theorem box12095_9_gram22_right_eq : splitChild? row12095Orientation.signs box12095_9_gram21_left 0 0 3 11 (106174467177763) true = box12095_9_gram22_right := by decide +kernel

private def box12095_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_9_gram22_left.bind (run row12095Orientation.signs 1 0xb073))).map Grid.toRows)
private def box12095_9_gram23_run0 : Option (Grid 12) := box12095_9_gram23_run0Rows.map Grid.ofRows
private theorem box12095_9_gram23_run0_eq : (box12095_9_gram22_left.bind (run row12095Orientation.signs 1 0xb073)) = box12095_9_gram23_run0 := by decide +kernel

private theorem box12095_9_gram23_run : box12095_9_gram22_left.bind (run row12095Orientation.signs 1 0xb073) = box12095_9_gram23_run0 :=
  box12095_9_gram23_run0_eq

private def box12095_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram23_run0 0 0 3 4 (46338011280154) false).map Grid.toRows)
private def box12095_9_gram23_left : Option (Grid 12) := box12095_9_gram23_leftRows.map Grid.ofRows
private theorem box12095_9_gram23_left_eq : splitChild? row12095Orientation.signs box12095_9_gram23_run0 0 0 3 4 (46338011280154) false = box12095_9_gram23_left := by decide +kernel

private def box12095_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram23_run0 0 0 3 4 (46338011280154) true).map Grid.toRows)
private def box12095_9_gram23_right : Option (Grid 12) := box12095_9_gram23_rightRows.map Grid.ofRows
private theorem box12095_9_gram23_right_eq : splitChild? row12095Orientation.signs box12095_9_gram23_run0 0 0 3 4 (46338011280154) true = box12095_9_gram23_right := by decide +kernel

private def box12095_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_9_gram23_left.bind (run row12095Orientation.signs 5 0xb08440b3b04384314031))).map Grid.toRows)
private def box12095_9_gram24_run0 : Option (Grid 12) := box12095_9_gram24_run0Rows.map Grid.ofRows
private theorem box12095_9_gram24_run0_eq : (box12095_9_gram23_left.bind (run row12095Orientation.signs 5 0xb08440b3b04384314031)) = box12095_9_gram24_run0 := by decide +kernel

private theorem box12095_9_gram24_run : box12095_9_gram23_left.bind (run row12095Orientation.signs 5 0xb08440b3b04384314031) = box12095_9_gram24_run0 :=
  box12095_9_gram24_run0_eq

def box12095_9_gram24 : Tree 12 := .close 5 0xb08440b3b04384314031
private theorem box12095_9_gram24_checked : box12095_9_gram24.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box12095_9_gram24_run (by decide +kernel)

private def box12095_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_9_gram23_right.bind (run row12095Orientation.signs 5 0xb094906490b360434031))).map Grid.toRows)
private def box12095_9_gram25_run0 : Option (Grid 12) := box12095_9_gram25_run0Rows.map Grid.ofRows
private theorem box12095_9_gram25_run0_eq : (box12095_9_gram23_right.bind (run row12095Orientation.signs 5 0xb094906490b360434031)) = box12095_9_gram25_run0 := by decide +kernel

private theorem box12095_9_gram25_run : box12095_9_gram23_right.bind (run row12095Orientation.signs 5 0xb094906490b360434031) = box12095_9_gram25_run0 :=
  box12095_9_gram25_run0_eq

def box12095_9_gram25 : Tree 12 := .close 5 0xb094906490b360434031
private theorem box12095_9_gram25_checked : box12095_9_gram25.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box12095_9_gram25_run (by decide +kernel)

def box12095_9_gram23 : Tree 12 := .split 1 0xb073 3 4 (46338011280154) box12095_9_gram24 box12095_9_gram25
private theorem box12095_9_gram23_checked : box12095_9_gram23.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box12095_9_gram23_run box12095_9_gram23_left_eq box12095_9_gram23_right_eq box12095_9_gram24_checked box12095_9_gram25_checked

private def box12095_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_9_gram22_right.bind (run row12095Orientation.signs 1 0xb873))).map Grid.toRows)
private def box12095_9_gram26_run0 : Option (Grid 12) := box12095_9_gram26_run0Rows.map Grid.ofRows
private theorem box12095_9_gram26_run0_eq : (box12095_9_gram22_right.bind (run row12095Orientation.signs 1 0xb873)) = box12095_9_gram26_run0 := by decide +kernel

private theorem box12095_9_gram26_run : box12095_9_gram22_right.bind (run row12095Orientation.signs 1 0xb873) = box12095_9_gram26_run0 :=
  box12095_9_gram26_run0_eq

def box12095_9_gram26 : Tree 12 := .close 1 0xb873
private theorem box12095_9_gram26_checked : box12095_9_gram26.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box12095_9_gram26_run (by decide +kernel)

def box12095_9_gram22 : Tree 12 := .split 0 0x0 3 11 (106174467177763) box12095_9_gram23 box12095_9_gram26
private theorem box12095_9_gram22_checked : box12095_9_gram22.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram21_left = true :=
  Tree.checkToFrom_split_eq box12095_9_gram22_run box12095_9_gram22_left_eq box12095_9_gram22_right_eq box12095_9_gram23_checked box12095_9_gram26_checked

private def box12095_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_9_gram21_right.bind (run row12095Orientation.signs 8 0xb84084ba40b880b4a894b084408384b0))).map Grid.toRows)
private def box12095_9_gram27_run0 : Option (Grid 12) := box12095_9_gram27_run0Rows.map Grid.ofRows
private theorem box12095_9_gram27_run0_eq : (box12095_9_gram21_right.bind (run row12095Orientation.signs 8 0xb84084ba40b880b4a894b084408384b0)) = box12095_9_gram27_run0 := by decide +kernel

private theorem box12095_9_gram27_run : box12095_9_gram21_right.bind (run row12095Orientation.signs 8 0xb84084ba40b880b4a894b084408384b0) = box12095_9_gram27_run0 :=
  box12095_9_gram27_run0_eq

def box12095_9_gram27 : Tree 12 := .close 8 0xb84084ba40b880b4a894b084408384b0
private theorem box12095_9_gram27_checked : box12095_9_gram27.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box12095_9_gram27_run (by decide +kernel)

def box12095_9_gram21 : Tree 12 := .split 1 0x4031 4 11 (-164687915996008) box12095_9_gram22 box12095_9_gram27
private theorem box12095_9_gram21_checked : box12095_9_gram21.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box12095_9_gram21_run box12095_9_gram21_left_eq box12095_9_gram21_right_eq box12095_9_gram22_checked box12095_9_gram27_checked

private def box12095_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_9_gram20_right.bind (run row12095Orientation.signs 8 0x64306320604360323260634060434031))).map Grid.toRows)
private def box12095_9_gram28_run0 : Option (Grid 12) := box12095_9_gram28_run0Rows.map Grid.ofRows
private theorem box12095_9_gram28_run0_eq : (box12095_9_gram20_right.bind (run row12095Orientation.signs 8 0x64306320604360323260634060434031)) = box12095_9_gram28_run0 := by decide +kernel

private theorem box12095_9_gram28_run : box12095_9_gram20_right.bind (run row12095Orientation.signs 8 0x64306320604360323260634060434031) = box12095_9_gram28_run0 :=
  box12095_9_gram28_run0_eq

def box12095_9_gram28 : Tree 12 := .close 8 0x64306320604360323260634060434031
private theorem box12095_9_gram28_checked : box12095_9_gram28.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box12095_9_gram28_run (by decide +kernel)

def box12095_9_gram20 : Tree 12 := .split 13 0xb07370b8b38787b3b07370b863b7b38787b3b693b083b873b073 3 4 (69358615698395) box12095_9_gram21 box12095_9_gram28
private theorem box12095_9_gram20_checked : box12095_9_gram20.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box12095_9_gram20_run box12095_9_gram20_left_eq box12095_9_gram20_right_eq box12095_9_gram21_checked box12095_9_gram28_checked

def box12095_9_gram2 : Tree 12 := .split 0 0x0 3 11 (79857821334057) box12095_9_gram3 box12095_9_gram20
private theorem box12095_9_gram2_checked : box12095_9_gram2.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box12095_9_gram2_run box12095_9_gram2_left_eq box12095_9_gram2_right_eq box12095_9_gram3_checked box12095_9_gram20_checked

private def box12095_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_9_gram1_right.bind (run row12095Orientation.signs 4 0x403140b884ba84b9))).map Grid.toRows)
private def box12095_9_gram29_run0 : Option (Grid 12) := box12095_9_gram29_run0Rows.map Grid.ofRows
private theorem box12095_9_gram29_run0_eq : (box12095_9_gram1_right.bind (run row12095Orientation.signs 4 0x403140b884ba84b9)) = box12095_9_gram29_run0 := by decide +kernel

private theorem box12095_9_gram29_run : box12095_9_gram1_right.bind (run row12095Orientation.signs 4 0x403140b884ba84b9) = box12095_9_gram29_run0 :=
  box12095_9_gram29_run0_eq

private def box12095_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram29_run0 0 0 3 11 (79857821334057) false).map Grid.toRows)
private def box12095_9_gram29_left : Option (Grid 12) := box12095_9_gram29_leftRows.map Grid.ofRows
private theorem box12095_9_gram29_left_eq : splitChild? row12095Orientation.signs box12095_9_gram29_run0 0 0 3 11 (79857821334057) false = box12095_9_gram29_left := by decide +kernel

private def box12095_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_9_gram29_run0 0 0 3 11 (79857821334057) true).map Grid.toRows)
private def box12095_9_gram29_right : Option (Grid 12) := box12095_9_gram29_rightRows.map Grid.ofRows
private theorem box12095_9_gram29_right_eq : splitChild? row12095Orientation.signs box12095_9_gram29_run0 0 0 3 11 (79857821334057) true = box12095_9_gram29_right := by decide +kernel

private def box12095_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_9_gram29_left.bind (run row12095Orientation.signs 8 0x308686b463b4b684b38484b3b4834310))).map Grid.toRows)
private def box12095_9_gram30_run0 : Option (Grid 12) := box12095_9_gram30_run0Rows.map Grid.ofRows
private theorem box12095_9_gram30_run0_eq : (box12095_9_gram29_left.bind (run row12095Orientation.signs 8 0x308686b463b4b684b38484b3b4834310)) = box12095_9_gram30_run0 := by decide +kernel

private theorem box12095_9_gram30_run : box12095_9_gram29_left.bind (run row12095Orientation.signs 8 0x308686b463b4b684b38484b3b4834310) = box12095_9_gram30_run0 :=
  box12095_9_gram30_run0_eq

def box12095_9_gram30 : Tree 12 := .close 8 0x308686b463b4b684b38484b3b4834310
private theorem box12095_9_gram30_checked : box12095_9_gram30.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box12095_9_gram30_run (by decide +kernel)

private def box12095_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_9_gram29_right.bind (run row12095Orientation.signs 2 0x80b4b073))).map Grid.toRows)
private def box12095_9_gram31_run0 : Option (Grid 12) := box12095_9_gram31_run0Rows.map Grid.ofRows
private theorem box12095_9_gram31_run0_eq : (box12095_9_gram29_right.bind (run row12095Orientation.signs 2 0x80b4b073)) = box12095_9_gram31_run0 := by decide +kernel

private theorem box12095_9_gram31_run : box12095_9_gram29_right.bind (run row12095Orientation.signs 2 0x80b4b073) = box12095_9_gram31_run0 :=
  box12095_9_gram31_run0_eq

def box12095_9_gram31 : Tree 12 := .close 2 0x80b4b073
private theorem box12095_9_gram31_checked : box12095_9_gram31.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box12095_9_gram31_run (by decide +kernel)

def box12095_9_gram29 : Tree 12 := .split 4 0x403140b884ba84b9 3 11 (79857821334057) box12095_9_gram30 box12095_9_gram31
private theorem box12095_9_gram29_checked : box12095_9_gram29.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box12095_9_gram29_run box12095_9_gram29_left_eq box12095_9_gram29_right_eq box12095_9_gram30_checked box12095_9_gram31_checked

def box12095_9_gram1 : Tree 12 := .split 0 0x0 4 11 (-121893589784175) box12095_9_gram2 box12095_9_gram29
private theorem box12095_9_gram1_checked : box12095_9_gram1.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box12095_9_gram1_run box12095_9_gram1_left_eq box12095_9_gram1_right_eq box12095_9_gram2_checked box12095_9_gram29_checked

private def box12095_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_9_gram0_right.bind (run row12095Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12095_9_gram32_run0 : Option (Grid 12) := box12095_9_gram32_run0Rows.map Grid.ofRows
private theorem box12095_9_gram32_run0_eq : (box12095_9_gram0_right.bind (run row12095Orientation.signs 1 0x3041)) = box12095_9_gram32_run0 := by decide +kernel

private theorem box12095_9_gram32_run : box12095_9_gram0_right.bind (run row12095Orientation.signs 1 0x3041) = box12095_9_gram32_run0 :=
  box12095_9_gram32_run0_eq

def box12095_9_gram32 : Tree 12 := .close 1 0x3041
private theorem box12095_9_gram32_checked : box12095_9_gram32.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box12095_9_gram32_run (by decide +kernel)

def box12095_9_gram0 : Tree 12 := .split 7 0xb073b38787b37083b38787b3b083 3 4 (115399824534877) box12095_9_gram1 box12095_9_gram32
private theorem box12095_9_gram0_checked : box12095_9_gram0.checkToFrom row12095Orientation.signs (fun _ => false) box12095_9_start = true :=
  Tree.checkToFrom_split_eq box12095_9_gram0_run box12095_9_gram0_left_eq box12095_9_gram0_right_eq box12095_9_gram1_checked box12095_9_gram32_checked

def box12095_9 : CoherenceTree 12 := .box box12095_9_gram0

theorem box12095_9_checked : box12095_9.withAngles row12095Pattern row12095Orientation.signs row12095Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12095Pattern) (s := row12095Orientation.signs) (cuts := row12095Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box12095_9_gram0)
    box12095_9_start_eq box12095_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
