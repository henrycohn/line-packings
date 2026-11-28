module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27074 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27074_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27074Pattern row27074Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27074_11_start : Option (Grid 12) := box27074_11_startRows.map Grid.ofRows
private theorem box27074_11_start_eq : (some (angleStart row27074Pattern row27074Cuts (207851678114774, 208221114021707))) = box27074_11_start := by decide +kernel

private def box27074_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_11_start.bind (run row27074Orientation.signs 10 0xa25342103210215084a3a573a043904150212150))).map Grid.toRows)
private def box27074_11_gram0_run0 : Option (Grid 12) := box27074_11_gram0_run0Rows.map Grid.ofRows
private theorem box27074_11_gram0_run0_eq : (box27074_11_start.bind (run row27074Orientation.signs 10 0xa25342103210215084a3a573a043904150212150)) = box27074_11_gram0_run0 := by decide +kernel

private theorem box27074_11_gram0_run : box27074_11_start.bind (run row27074Orientation.signs 10 0xa25342103210215084a3a573a043904150212150) = box27074_11_gram0_run0 :=
  box27074_11_gram0_run0_eq

private def box27074_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_11_gram0_run0 0 0 4 7 (-116858542213403) false).map Grid.toRows)
private def box27074_11_gram0_left : Option (Grid 12) := box27074_11_gram0_leftRows.map Grid.ofRows
private theorem box27074_11_gram0_left_eq : splitChild? row27074Orientation.signs box27074_11_gram0_run0 0 0 4 7 (-116858542213403) false = box27074_11_gram0_left := by decide +kernel

private def box27074_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_11_gram0_run0 0 0 4 7 (-116858542213403) true).map Grid.toRows)
private def box27074_11_gram0_right : Option (Grid 12) := box27074_11_gram0_rightRows.map Grid.ofRows
private theorem box27074_11_gram0_right_eq : splitChild? row27074Orientation.signs box27074_11_gram0_run0 0 0 4 7 (-116858542213403) true = box27074_11_gram0_right := by decide +kernel

private theorem box27074_11_gram1_run : box27074_11_gram0_left.bind (run row27074Orientation.signs 0 0x0) = box27074_11_gram0_left :=
  run_from_zero row27074Orientation.signs 0 box27074_11_gram0_left

private def box27074_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_11_gram0_left 0 0 0 7 (113624103092562) false).map Grid.toRows)
private def box27074_11_gram1_left : Option (Grid 12) := box27074_11_gram1_leftRows.map Grid.ofRows
private theorem box27074_11_gram1_left_eq : splitChild? row27074Orientation.signs box27074_11_gram0_left 0 0 0 7 (113624103092562) false = box27074_11_gram1_left := by decide +kernel

private def box27074_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_11_gram0_left 0 0 0 7 (113624103092562) true).map Grid.toRows)
private def box27074_11_gram1_right : Option (Grid 12) := box27074_11_gram1_rightRows.map Grid.ofRows
private theorem box27074_11_gram1_right_eq : splitChild? row27074Orientation.signs box27074_11_gram0_left 0 0 0 7 (113624103092562) true = box27074_11_gram1_right := by decide +kernel

private def box27074_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_11_gram1_left.bind (run row27074Orientation.signs 1 0x7130))).map Grid.toRows)
private def box27074_11_gram2_run0 : Option (Grid 12) := box27074_11_gram2_run0Rows.map Grid.ofRows
private theorem box27074_11_gram2_run0_eq : (box27074_11_gram1_left.bind (run row27074Orientation.signs 1 0x7130)) = box27074_11_gram2_run0 := by decide +kernel

private theorem box27074_11_gram2_run : box27074_11_gram1_left.bind (run row27074Orientation.signs 1 0x7130) = box27074_11_gram2_run0 :=
  box27074_11_gram2_run0_eq

private def box27074_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_11_gram2_run0 0 0 4 7 (-162539828117555) false).map Grid.toRows)
private def box27074_11_gram2_left : Option (Grid 12) := box27074_11_gram2_leftRows.map Grid.ofRows
private theorem box27074_11_gram2_left_eq : splitChild? row27074Orientation.signs box27074_11_gram2_run0 0 0 4 7 (-162539828117555) false = box27074_11_gram2_left := by decide +kernel

private def box27074_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_11_gram2_run0 0 0 4 7 (-162539828117555) true).map Grid.toRows)
private def box27074_11_gram2_right : Option (Grid 12) := box27074_11_gram2_rightRows.map Grid.ofRows
private theorem box27074_11_gram2_right_eq : splitChild? row27074Orientation.signs box27074_11_gram2_run0 0 0 4 7 (-162539828117555) true = box27074_11_gram2_right := by decide +kernel

private def box27074_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_11_gram2_left.bind (run row27074Orientation.signs 4 0x732032a770437340))).map Grid.toRows)
private def box27074_11_gram3_run0 : Option (Grid 12) := box27074_11_gram3_run0Rows.map Grid.ofRows
private theorem box27074_11_gram3_run0_eq : (box27074_11_gram2_left.bind (run row27074Orientation.signs 4 0x732032a770437340)) = box27074_11_gram3_run0 := by decide +kernel

private theorem box27074_11_gram3_run : box27074_11_gram2_left.bind (run row27074Orientation.signs 4 0x732032a770437340) = box27074_11_gram3_run0 :=
  box27074_11_gram3_run0_eq

def box27074_11_gram3 : Tree 12 := .close 4 0x732032a770437340
private theorem box27074_11_gram3_checked : box27074_11_gram3.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box27074_11_gram3_run (by decide +kernel)

private def box27074_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_11_gram2_right.bind (run row27074Orientation.signs 2 0xa031a174))).map Grid.toRows)
private def box27074_11_gram4_run0 : Option (Grid 12) := box27074_11_gram4_run0Rows.map Grid.ofRows
private theorem box27074_11_gram4_run0_eq : (box27074_11_gram2_right.bind (run row27074Orientation.signs 2 0xa031a174)) = box27074_11_gram4_run0 := by decide +kernel

private theorem box27074_11_gram4_run : box27074_11_gram2_right.bind (run row27074Orientation.signs 2 0xa031a174) = box27074_11_gram4_run0 :=
  box27074_11_gram4_run0_eq

private def box27074_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_11_gram4_run0 0 0 0 7 (69560036748830) false).map Grid.toRows)
private def box27074_11_gram4_left : Option (Grid 12) := box27074_11_gram4_leftRows.map Grid.ofRows
private theorem box27074_11_gram4_left_eq : splitChild? row27074Orientation.signs box27074_11_gram4_run0 0 0 0 7 (69560036748830) false = box27074_11_gram4_left := by decide +kernel

private def box27074_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_11_gram4_run0 0 0 0 7 (69560036748830) true).map Grid.toRows)
private def box27074_11_gram4_right : Option (Grid 12) := box27074_11_gram4_rightRows.map Grid.ofRows
private theorem box27074_11_gram4_right_eq : splitChild? row27074Orientation.signs box27074_11_gram4_run0 0 0 0 7 (69560036748830) true = box27074_11_gram4_right := by decide +kernel

private def box27074_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_11_gram4_left.bind (run row27074Orientation.signs 10 0x321032404230213042a732a74231427032707340))).map Grid.toRows)
private def box27074_11_gram5_run0 : Option (Grid 12) := box27074_11_gram5_run0Rows.map Grid.ofRows
private theorem box27074_11_gram5_run0_eq : (box27074_11_gram4_left.bind (run row27074Orientation.signs 10 0x321032404230213042a732a74231427032707340)) = box27074_11_gram5_run0 := by decide +kernel

private theorem box27074_11_gram5_run : box27074_11_gram4_left.bind (run row27074Orientation.signs 10 0x321032404230213042a732a74231427032707340) = box27074_11_gram5_run0 :=
  box27074_11_gram5_run0_eq

def box27074_11_gram5 : Tree 12 := .close 10 0x321032404230213042a732a74231427032707340
private theorem box27074_11_gram5_checked : box27074_11_gram5.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box27074_11_gram5_run (by decide +kernel)

private def box27074_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_11_gram4_right.bind (run row27074Orientation.signs 2 0x70a4a072))).map Grid.toRows)
private def box27074_11_gram6_run0 : Option (Grid 12) := box27074_11_gram6_run0Rows.map Grid.ofRows
private theorem box27074_11_gram6_run0_eq : (box27074_11_gram4_right.bind (run row27074Orientation.signs 2 0x70a4a072)) = box27074_11_gram6_run0 := by decide +kernel

private theorem box27074_11_gram6_run : box27074_11_gram4_right.bind (run row27074Orientation.signs 2 0x70a4a072) = box27074_11_gram6_run0 :=
  box27074_11_gram6_run0_eq

def box27074_11_gram6 : Tree 12 := .close 2 0x70a4a072
private theorem box27074_11_gram6_checked : box27074_11_gram6.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box27074_11_gram6_run (by decide +kernel)

def box27074_11_gram4 : Tree 12 := .split 2 0xa031a174 0 7 (69560036748830) box27074_11_gram5 box27074_11_gram6
private theorem box27074_11_gram4_checked : box27074_11_gram4.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27074_11_gram4_run box27074_11_gram4_left_eq box27074_11_gram4_right_eq box27074_11_gram5_checked box27074_11_gram6_checked

def box27074_11_gram2 : Tree 12 := .split 1 0x7130 4 7 (-162539828117555) box27074_11_gram3 box27074_11_gram4
private theorem box27074_11_gram2_checked : box27074_11_gram2.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27074_11_gram2_run box27074_11_gram2_left_eq box27074_11_gram2_right_eq box27074_11_gram3_checked box27074_11_gram4_checked

private theorem box27074_11_gram7_run : box27074_11_gram1_right.bind (run row27074Orientation.signs 0 0x0) = box27074_11_gram1_right :=
  run_from_zero row27074Orientation.signs 0 box27074_11_gram1_right

private def box27074_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_11_gram1_right 0 0 4 7 (-162539828117555) false).map Grid.toRows)
private def box27074_11_gram7_left : Option (Grid 12) := box27074_11_gram7_leftRows.map Grid.ofRows
private theorem box27074_11_gram7_left_eq : splitChild? row27074Orientation.signs box27074_11_gram1_right 0 0 4 7 (-162539828117555) false = box27074_11_gram7_left := by decide +kernel

private def box27074_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_11_gram1_right 0 0 4 7 (-162539828117555) true).map Grid.toRows)
private def box27074_11_gram7_right : Option (Grid 12) := box27074_11_gram7_rightRows.map Grid.ofRows
private theorem box27074_11_gram7_right_eq : splitChild? row27074Orientation.signs box27074_11_gram1_right 0 0 4 7 (-162539828117555) true = box27074_11_gram7_right := by decide +kernel

private def box27074_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_11_gram7_left.bind (run row27074Orientation.signs 3 0x732032a773a4))).map Grid.toRows)
private def box27074_11_gram8_run0 : Option (Grid 12) := box27074_11_gram8_run0Rows.map Grid.ofRows
private theorem box27074_11_gram8_run0_eq : (box27074_11_gram7_left.bind (run row27074Orientation.signs 3 0x732032a773a4)) = box27074_11_gram8_run0 := by decide +kernel

private theorem box27074_11_gram8_run : box27074_11_gram7_left.bind (run row27074Orientation.signs 3 0x732032a773a4) = box27074_11_gram8_run0 :=
  box27074_11_gram8_run0_eq

def box27074_11_gram8 : Tree 12 := .close 3 0x732032a773a4
private theorem box27074_11_gram8_checked : box27074_11_gram8.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box27074_11_gram8_run (by decide +kernel)

private def box27074_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_11_gram7_right.bind (run row27074Orientation.signs 7 0x92a697a4a98198a1a031a1747140))).map Grid.toRows)
private def box27074_11_gram9_run0 : Option (Grid 12) := box27074_11_gram9_run0Rows.map Grid.ofRows
private theorem box27074_11_gram9_run0_eq : (box27074_11_gram7_right.bind (run row27074Orientation.signs 7 0x92a697a4a98198a1a031a1747140)) = box27074_11_gram9_run0 := by decide +kernel

private theorem box27074_11_gram9_run : box27074_11_gram7_right.bind (run row27074Orientation.signs 7 0x92a697a4a98198a1a031a1747140) = box27074_11_gram9_run0 :=
  box27074_11_gram9_run0_eq

private def box27074_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_11_gram9_run0 0 0 0 7 (157688169436294) false).map Grid.toRows)
private def box27074_11_gram9_left : Option (Grid 12) := box27074_11_gram9_leftRows.map Grid.ofRows
private theorem box27074_11_gram9_left_eq : splitChild? row27074Orientation.signs box27074_11_gram9_run0 0 0 0 7 (157688169436294) false = box27074_11_gram9_left := by decide +kernel

private def box27074_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_11_gram9_run0 0 0 0 7 (157688169436294) true).map Grid.toRows)
private def box27074_11_gram9_right : Option (Grid 12) := box27074_11_gram9_rightRows.map Grid.ofRows
private theorem box27074_11_gram9_right_eq : splitChild? row27074Orientation.signs box27074_11_gram9_run0 0 0 0 7 (157688169436294) true = box27074_11_gram9_right := by decide +kernel

private def box27074_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_11_gram9_left.bind (run row27074Orientation.signs 3 0x70a4a074a072))).map Grid.toRows)
private def box27074_11_gram10_run0 : Option (Grid 12) := box27074_11_gram10_run0Rows.map Grid.ofRows
private theorem box27074_11_gram10_run0_eq : (box27074_11_gram9_left.bind (run row27074Orientation.signs 3 0x70a4a074a072)) = box27074_11_gram10_run0 := by decide +kernel

private theorem box27074_11_gram10_run : box27074_11_gram9_left.bind (run row27074Orientation.signs 3 0x70a4a074a072) = box27074_11_gram10_run0 :=
  box27074_11_gram10_run0_eq

def box27074_11_gram10 : Tree 12 := .close 3 0x70a4a074a072
private theorem box27074_11_gram10_checked : box27074_11_gram10.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box27074_11_gram10_run (by decide +kernel)

private def box27074_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_11_gram9_right.bind (run row27074Orientation.signs 6 0x107570929051504154709740))).map Grid.toRows)
private def box27074_11_gram11_run0 : Option (Grid 12) := box27074_11_gram11_run0Rows.map Grid.ofRows
private theorem box27074_11_gram11_run0_eq : (box27074_11_gram9_right.bind (run row27074Orientation.signs 6 0x107570929051504154709740)) = box27074_11_gram11_run0 := by decide +kernel

private theorem box27074_11_gram11_run : box27074_11_gram9_right.bind (run row27074Orientation.signs 6 0x107570929051504154709740) = box27074_11_gram11_run0 :=
  box27074_11_gram11_run0_eq

def box27074_11_gram11 : Tree 12 := .close 6 0x107570929051504154709740
private theorem box27074_11_gram11_checked : box27074_11_gram11.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box27074_11_gram11_run (by decide +kernel)

def box27074_11_gram9 : Tree 12 := .split 7 0x92a697a4a98198a1a031a1747140 0 7 (157688169436294) box27074_11_gram10 box27074_11_gram11
private theorem box27074_11_gram9_checked : box27074_11_gram9.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box27074_11_gram9_run box27074_11_gram9_left_eq box27074_11_gram9_right_eq box27074_11_gram10_checked box27074_11_gram11_checked

def box27074_11_gram7 : Tree 12 := .split 0 0x0 4 7 (-162539828117555) box27074_11_gram8 box27074_11_gram9
private theorem box27074_11_gram7_checked : box27074_11_gram7.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27074_11_gram7_run box27074_11_gram7_left_eq box27074_11_gram7_right_eq box27074_11_gram8_checked box27074_11_gram9_checked

def box27074_11_gram1 : Tree 12 := .split 0 0x0 0 7 (113624103092562) box27074_11_gram2 box27074_11_gram7
private theorem box27074_11_gram1_checked : box27074_11_gram1.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27074_11_gram1_run box27074_11_gram1_left_eq box27074_11_gram1_right_eq box27074_11_gram2_checked box27074_11_gram7_checked

private def box27074_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_11_gram0_right.bind (run row27074Orientation.signs 1 0x7041))).map Grid.toRows)
private def box27074_11_gram12_run0 : Option (Grid 12) := box27074_11_gram12_run0Rows.map Grid.ofRows
private theorem box27074_11_gram12_run0_eq : (box27074_11_gram0_right.bind (run row27074Orientation.signs 1 0x7041)) = box27074_11_gram12_run0 := by decide +kernel

private theorem box27074_11_gram12_run : box27074_11_gram0_right.bind (run row27074Orientation.signs 1 0x7041) = box27074_11_gram12_run0 :=
  box27074_11_gram12_run0_eq

private def box27074_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_11_gram12_run0 0 0 0 7 (108609923435078) false).map Grid.toRows)
private def box27074_11_gram12_left : Option (Grid 12) := box27074_11_gram12_leftRows.map Grid.ofRows
private theorem box27074_11_gram12_left_eq : splitChild? row27074Orientation.signs box27074_11_gram12_run0 0 0 0 7 (108609923435078) false = box27074_11_gram12_left := by decide +kernel

private def box27074_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_11_gram12_run0 0 0 0 7 (108609923435078) true).map Grid.toRows)
private def box27074_11_gram12_right : Option (Grid 12) := box27074_11_gram12_rightRows.map Grid.ofRows
private theorem box27074_11_gram12_right_eq : splitChild? row27074Orientation.signs box27074_11_gram12_run0 0 0 0 7 (108609923435078) true = box27074_11_gram12_right := by decide +kernel

private theorem box27074_11_gram13_run : box27074_11_gram12_left.bind (run row27074Orientation.signs 0 0x0) = box27074_11_gram12_left :=
  run_from_zero row27074Orientation.signs 0 box27074_11_gram12_left

private def box27074_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_11_gram12_left 0 0 4 7 (-71177256309251) false).map Grid.toRows)
private def box27074_11_gram13_left : Option (Grid 12) := box27074_11_gram13_leftRows.map Grid.ofRows
private theorem box27074_11_gram13_left_eq : splitChild? row27074Orientation.signs box27074_11_gram12_left 0 0 4 7 (-71177256309251) false = box27074_11_gram13_left := by decide +kernel

private def box27074_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_11_gram12_left 0 0 4 7 (-71177256309251) true).map Grid.toRows)
private def box27074_11_gram13_right : Option (Grid 12) := box27074_11_gram13_rightRows.map Grid.ofRows
private theorem box27074_11_gram13_right_eq : splitChild? row27074Orientation.signs box27074_11_gram12_left 0 0 4 7 (-71177256309251) true = box27074_11_gram13_right := by decide +kernel

private def box27074_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_11_gram13_left.bind (run row27074Orientation.signs 1 0x42a7))).map Grid.toRows)
private def box27074_11_gram14_run0 : Option (Grid 12) := box27074_11_gram14_run0Rows.map Grid.ofRows
private theorem box27074_11_gram14_run0_eq : (box27074_11_gram13_left.bind (run row27074Orientation.signs 1 0x42a7)) = box27074_11_gram14_run0 := by decide +kernel

private theorem box27074_11_gram14_run : box27074_11_gram13_left.bind (run row27074Orientation.signs 1 0x42a7) = box27074_11_gram14_run0 :=
  box27074_11_gram14_run0_eq

private def box27074_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_11_gram14_run0 0 0 0 7 (67052946920088) false).map Grid.toRows)
private def box27074_11_gram14_left : Option (Grid 12) := box27074_11_gram14_leftRows.map Grid.ofRows
private theorem box27074_11_gram14_left_eq : splitChild? row27074Orientation.signs box27074_11_gram14_run0 0 0 0 7 (67052946920088) false = box27074_11_gram14_left := by decide +kernel

private def box27074_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_11_gram14_run0 0 0 0 7 (67052946920088) true).map Grid.toRows)
private def box27074_11_gram14_right : Option (Grid 12) := box27074_11_gram14_rightRows.map Grid.ofRows
private theorem box27074_11_gram14_right_eq : splitChild? row27074Orientation.signs box27074_11_gram14_run0 0 0 0 7 (67052946920088) true = box27074_11_gram14_right := by decide +kernel

private def box27074_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_11_gram14_left.bind (run row27074Orientation.signs 6 0x324042303210423121303270))).map Grid.toRows)
private def box27074_11_gram15_run0 : Option (Grid 12) := box27074_11_gram15_run0Rows.map Grid.ofRows
private theorem box27074_11_gram15_run0_eq : (box27074_11_gram14_left.bind (run row27074Orientation.signs 6 0x324042303210423121303270)) = box27074_11_gram15_run0 := by decide +kernel

private theorem box27074_11_gram15_run : box27074_11_gram14_left.bind (run row27074Orientation.signs 6 0x324042303210423121303270) = box27074_11_gram15_run0 :=
  box27074_11_gram15_run0_eq

def box27074_11_gram15 : Tree 12 := .close 6 0x324042303210423121303270
private theorem box27074_11_gram15_checked : box27074_11_gram15.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box27074_11_gram15_run (by decide +kernel)

private def box27074_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_11_gram14_right.bind (run row27074Orientation.signs 9 0x43212180827042703270734070a480a3a072))).map Grid.toRows)
private def box27074_11_gram16_run0 : Option (Grid 12) := box27074_11_gram16_run0Rows.map Grid.ofRows
private theorem box27074_11_gram16_run0_eq : (box27074_11_gram14_right.bind (run row27074Orientation.signs 9 0x43212180827042703270734070a480a3a072)) = box27074_11_gram16_run0 := by decide +kernel

private theorem box27074_11_gram16_run : box27074_11_gram14_right.bind (run row27074Orientation.signs 9 0x43212180827042703270734070a480a3a072) = box27074_11_gram16_run0 :=
  box27074_11_gram16_run0_eq

def box27074_11_gram16 : Tree 12 := .close 9 0x43212180827042703270734070a480a3a072
private theorem box27074_11_gram16_checked : box27074_11_gram16.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box27074_11_gram16_run (by decide +kernel)

def box27074_11_gram14 : Tree 12 := .split 1 0x42a7 0 7 (67052946920088) box27074_11_gram15 box27074_11_gram16
private theorem box27074_11_gram14_checked : box27074_11_gram14.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box27074_11_gram14_run box27074_11_gram14_left_eq box27074_11_gram14_right_eq box27074_11_gram15_checked box27074_11_gram16_checked

private theorem box27074_11_gram17_run : box27074_11_gram13_right.bind (run row27074Orientation.signs 0 0x0) = box27074_11_gram13_right :=
  run_from_zero row27074Orientation.signs 0 box27074_11_gram13_right

private def box27074_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_11_gram13_right 0 0 0 7 (67052946920088) false).map Grid.toRows)
private def box27074_11_gram17_left : Option (Grid 12) := box27074_11_gram17_leftRows.map Grid.ofRows
private theorem box27074_11_gram17_left_eq : splitChild? row27074Orientation.signs box27074_11_gram13_right 0 0 0 7 (67052946920088) false = box27074_11_gram17_left := by decide +kernel

private def box27074_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_11_gram13_right 0 0 0 7 (67052946920088) true).map Grid.toRows)
private def box27074_11_gram17_right : Option (Grid 12) := box27074_11_gram17_rightRows.map Grid.ofRows
private theorem box27074_11_gram17_right_eq : splitChild? row27074Orientation.signs box27074_11_gram13_right 0 0 0 7 (67052946920088) true = box27074_11_gram17_right := by decide +kernel

private def box27074_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_11_gram17_left.bind (run row27074Orientation.signs 24 0x50a4a5735473a043a372a07270325471a241542153215021423071302130732032102130a17442314270327073407140))).map Grid.toRows)
private def box27074_11_gram18_run0 : Option (Grid 12) := box27074_11_gram18_run0Rows.map Grid.ofRows
private theorem box27074_11_gram18_run0_eq : (box27074_11_gram17_left.bind (run row27074Orientation.signs 24 0x50a4a5735473a043a372a07270325471a241542153215021423071302130732032102130a17442314270327073407140)) = box27074_11_gram18_run0 := by decide +kernel

private theorem box27074_11_gram18_run : box27074_11_gram17_left.bind (run row27074Orientation.signs 24 0x50a4a5735473a043a372a07270325471a241542153215021423071302130732032102130a17442314270327073407140) = box27074_11_gram18_run0 :=
  box27074_11_gram18_run0_eq

def box27074_11_gram18 : Tree 12 := .close 24 0x50a4a5735473a043a372a07270325471a241542153215021423071302130732032102130a17442314270327073407140
private theorem box27074_11_gram18_checked : box27074_11_gram18.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box27074_11_gram18_run (by decide +kernel)

private def box27074_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_11_gram17_right.bind (run row27074Orientation.signs 6 0x80a3a0724231213032707340))).map Grid.toRows)
private def box27074_11_gram19_run0 : Option (Grid 12) := box27074_11_gram19_run0Rows.map Grid.ofRows
private theorem box27074_11_gram19_run0_eq : (box27074_11_gram17_right.bind (run row27074Orientation.signs 6 0x80a3a0724231213032707340)) = box27074_11_gram19_run0 := by decide +kernel

private theorem box27074_11_gram19_run : box27074_11_gram17_right.bind (run row27074Orientation.signs 6 0x80a3a0724231213032707340) = box27074_11_gram19_run0 :=
  box27074_11_gram19_run0_eq

private def box27074_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_11_gram19_run0 0 0 4 7 (-48336613357175) false).map Grid.toRows)
private def box27074_11_gram19_left : Option (Grid 12) := box27074_11_gram19_leftRows.map Grid.ofRows
private theorem box27074_11_gram19_left_eq : splitChild? row27074Orientation.signs box27074_11_gram19_run0 0 0 4 7 (-48336613357175) false = box27074_11_gram19_left := by decide +kernel

private def box27074_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_11_gram19_run0 0 0 4 7 (-48336613357175) true).map Grid.toRows)
private def box27074_11_gram19_right : Option (Grid 12) := box27074_11_gram19_rightRows.map Grid.ofRows
private theorem box27074_11_gram19_right_eq : splitChild? row27074Orientation.signs box27074_11_gram19_run0 0 0 4 7 (-48336613357175) true = box27074_11_gram19_right := by decide +kernel

private def box27074_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_11_gram19_left.bind (run row27074Orientation.signs 2 0x742042a7))).map Grid.toRows)
private def box27074_11_gram20_run0 : Option (Grid 12) := box27074_11_gram20_run0Rows.map Grid.ofRows
private theorem box27074_11_gram20_run0_eq : (box27074_11_gram19_left.bind (run row27074Orientation.signs 2 0x742042a7)) = box27074_11_gram20_run0 := by decide +kernel

private theorem box27074_11_gram20_run : box27074_11_gram19_left.bind (run row27074Orientation.signs 2 0x742042a7) = box27074_11_gram20_run0 :=
  box27074_11_gram20_run0_eq

def box27074_11_gram20 : Tree 12 := .close 2 0x742042a7
private theorem box27074_11_gram20_checked : box27074_11_gram20.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box27074_11_gram20_run (by decide +kernel)

private def box27074_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_11_gram19_right.bind (run row27074Orientation.signs 26 0x9753a25380438470321092a6a2538043847021303210804384702130321080438470213042a7a174a57380438470327073407140))).map Grid.toRows)
private def box27074_11_gram21_run0 : Option (Grid 12) := box27074_11_gram21_run0Rows.map Grid.ofRows
private theorem box27074_11_gram21_run0_eq : (box27074_11_gram19_right.bind (run row27074Orientation.signs 26 0x9753a25380438470321092a6a2538043847021303210804384702130321080438470213042a7a174a57380438470327073407140)) = box27074_11_gram21_run0 := by decide +kernel

private theorem box27074_11_gram21_run : box27074_11_gram19_right.bind (run row27074Orientation.signs 26 0x9753a25380438470321092a6a2538043847021303210804384702130321080438470213042a7a174a57380438470327073407140) = box27074_11_gram21_run0 :=
  box27074_11_gram21_run0_eq

private def box27074_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_11_gram21_run0 0 0 0 7 (87831435177583) false).map Grid.toRows)
private def box27074_11_gram21_left : Option (Grid 12) := box27074_11_gram21_leftRows.map Grid.ofRows
private theorem box27074_11_gram21_left_eq : splitChild? row27074Orientation.signs box27074_11_gram21_run0 0 0 0 7 (87831435177583) false = box27074_11_gram21_left := by decide +kernel

private def box27074_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_11_gram21_run0 0 0 0 7 (87831435177583) true).map Grid.toRows)
private def box27074_11_gram21_right : Option (Grid 12) := box27074_11_gram21_rightRows.map Grid.ofRows
private theorem box27074_11_gram21_right_eq : splitChild? row27074Orientation.signs box27074_11_gram21_run0 0 0 0 7 (87831435177583) true = box27074_11_gram21_right := by decide +kernel

private def box27074_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_11_gram21_left.bind (run row27074Orientation.signs 8 0x42a77421423071203210213032707340))).map Grid.toRows)
private def box27074_11_gram22_run0 : Option (Grid 12) := box27074_11_gram22_run0Rows.map Grid.ofRows
private theorem box27074_11_gram22_run0_eq : (box27074_11_gram21_left.bind (run row27074Orientation.signs 8 0x42a77421423071203210213032707340)) = box27074_11_gram22_run0 := by decide +kernel

private theorem box27074_11_gram22_run : box27074_11_gram21_left.bind (run row27074Orientation.signs 8 0x42a77421423071203210213032707340) = box27074_11_gram22_run0 :=
  box27074_11_gram22_run0_eq

def box27074_11_gram22 : Tree 12 := .close 8 0x42a77421423071203210213032707340
private theorem box27074_11_gram22_checked : box27074_11_gram22.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box27074_11_gram22_run (by decide +kernel)

private def box27074_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_11_gram21_right.bind (run row27074Orientation.signs 32 0x742042a7a296928198218270a9402130321092a69174907481438043974297819281a0414231982197218470a27082703240a130213097b892a6a174b75381438043a0728271a0419821847082704270327073407140))).map Grid.toRows)
private def box27074_11_gram23_run0 : Option (Grid 12) := box27074_11_gram23_run0Rows.map Grid.ofRows
private theorem box27074_11_gram23_run0_eq : (box27074_11_gram21_right.bind (run row27074Orientation.signs 32 0x742042a7a296928198218270a9402130321092a69174907481438043974297819281a0414231982197218470a27082703240a130213097b892a6a174b75381438043a0728271a0419821847082704270327073407140)) = box27074_11_gram23_run0 := by decide +kernel

private def box27074_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_11_gram23_run0.bind (run row27074Orientation.signs 11 0x742042a7a296928198218270a9402130321092a69174))).map Grid.toRows)
private def box27074_11_gram23_run32 : Option (Grid 12) := box27074_11_gram23_run32Rows.map Grid.ofRows
private theorem box27074_11_gram23_run32_eq : (box27074_11_gram23_run0.bind (run row27074Orientation.signs 11 0x742042a7a296928198218270a9402130321092a69174)) = box27074_11_gram23_run32 := by decide +kernel

private theorem box27074_11_gram23_run : box27074_11_gram21_right.bind (run row27074Orientation.signs 43 0x742042a7a296928198218270a9402130321092a69174907481438043974297819281a0414231982197218470a27082703240a130213097b892a6a174b75381438043a0728271a0419821847082704270327073407140) = box27074_11_gram23_run32 :=
  run_from_eq row27074Orientation.signs 32 11 0x742042a7a296928198218270a9402130321092a69174907481438043974297819281a0414231982197218470a27082703240a130213097b892a6a174b75381438043a0728271a0419821847082704270327073407140 box27074_11_gram23_run0_eq (box27074_11_gram23_run32_eq)

def box27074_11_gram23 : Tree 12 := .close 43 0x742042a7a296928198218270a9402130321092a69174907481438043974297819281a0414231982197218470a27082703240a130213097b892a6a174b75381438043a0728271a0419821847082704270327073407140
private theorem box27074_11_gram23_checked : box27074_11_gram23.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box27074_11_gram23_run (by decide +kernel)

def box27074_11_gram21 : Tree 12 := .split 26 0x9753a25380438470321092a6a2538043847021303210804384702130321080438470213042a7a174a57380438470327073407140 0 7 (87831435177583) box27074_11_gram22 box27074_11_gram23
private theorem box27074_11_gram21_checked : box27074_11_gram21.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box27074_11_gram21_run box27074_11_gram21_left_eq box27074_11_gram21_right_eq box27074_11_gram22_checked box27074_11_gram23_checked

def box27074_11_gram19 : Tree 12 := .split 6 0x80a3a0724231213032707340 4 7 (-48336613357175) box27074_11_gram20 box27074_11_gram21
private theorem box27074_11_gram19_checked : box27074_11_gram19.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box27074_11_gram19_run box27074_11_gram19_left_eq box27074_11_gram19_right_eq box27074_11_gram20_checked box27074_11_gram21_checked

def box27074_11_gram17 : Tree 12 := .split 0 0x0 0 7 (67052946920088) box27074_11_gram18 box27074_11_gram19
private theorem box27074_11_gram17_checked : box27074_11_gram17.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box27074_11_gram17_run box27074_11_gram17_left_eq box27074_11_gram17_right_eq box27074_11_gram18_checked box27074_11_gram19_checked

def box27074_11_gram13 : Tree 12 := .split 0 0x0 4 7 (-71177256309251) box27074_11_gram14 box27074_11_gram17
private theorem box27074_11_gram13_checked : box27074_11_gram13.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box27074_11_gram13_run box27074_11_gram13_left_eq box27074_11_gram13_right_eq box27074_11_gram14_checked box27074_11_gram17_checked

private theorem box27074_11_gram24_run : box27074_11_gram12_right.bind (run row27074Orientation.signs 0 0x0) = box27074_11_gram12_right :=
  run_from_zero row27074Orientation.signs 0 box27074_11_gram12_right

private def box27074_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_11_gram12_right 0 0 4 7 (-71177256309251) false).map Grid.toRows)
private def box27074_11_gram24_left : Option (Grid 12) := box27074_11_gram24_leftRows.map Grid.ofRows
private theorem box27074_11_gram24_left_eq : splitChild? row27074Orientation.signs box27074_11_gram12_right 0 0 4 7 (-71177256309251) false = box27074_11_gram24_left := by decide +kernel

private def box27074_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_11_gram12_right 0 0 4 7 (-71177256309251) true).map Grid.toRows)
private def box27074_11_gram24_right : Option (Grid 12) := box27074_11_gram24_rightRows.map Grid.ofRows
private theorem box27074_11_gram24_right_eq : splitChild? row27074Orientation.signs box27074_11_gram12_right 0 0 4 7 (-71177256309251) true = box27074_11_gram24_right := by decide +kernel

private def box27074_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_11_gram24_left.bind (run row27074Orientation.signs 32 0x40323241423121808270824084304230321042a721a770a4a17480a3a253a07284718071a04132702150a340714050a770a4a174a253a072a571a04132707140a13070a4a174a0727341a041a0317140a13070a4a174a072a0317140a13070a4a174a072a0317140a13070a4a031a130a174a07270417140))).map Grid.toRows)
private def box27074_11_gram25_run0 : Option (Grid 12) := box27074_11_gram25_run0Rows.map Grid.ofRows
private theorem box27074_11_gram25_run0_eq : (box27074_11_gram24_left.bind (run row27074Orientation.signs 32 0x40323241423121808270824084304230321042a721a770a4a17480a3a253a07284718071a04132702150a340714050a770a4a174a253a072a571a04132707140a13070a4a174a0727341a041a0317140a13070a4a174a072a0317140a13070a4a174a072a0317140a13070a4a031a130a174a07270417140)) = box27074_11_gram25_run0 := by decide +kernel

private def box27074_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_11_gram25_run0.bind (run row27074Orientation.signs 28 0x40323241423121808270824084304230321042a721a770a4a17480a3a253a07284718071a04132702150a340714050a770a4a174a253a072))).map Grid.toRows)
private def box27074_11_gram25_run32 : Option (Grid 12) := box27074_11_gram25_run32Rows.map Grid.ofRows
private theorem box27074_11_gram25_run32_eq : (box27074_11_gram25_run0.bind (run row27074Orientation.signs 28 0x40323241423121808270824084304230321042a721a770a4a17480a3a253a07284718071a04132702150a340714050a770a4a174a253a072)) = box27074_11_gram25_run32 := by decide +kernel

private theorem box27074_11_gram25_run : box27074_11_gram24_left.bind (run row27074Orientation.signs 60 0x40323241423121808270824084304230321042a721a770a4a17480a3a253a07284718071a04132702150a340714050a770a4a174a253a072a571a04132707140a13070a4a174a0727341a041a0317140a13070a4a174a072a0317140a13070a4a174a072a0317140a13070a4a031a130a174a07270417140) = box27074_11_gram25_run32 :=
  run_from_eq row27074Orientation.signs 32 28 0x40323241423121808270824084304230321042a721a770a4a17480a3a253a07284718071a04132702150a340714050a770a4a174a253a072a571a04132707140a13070a4a174a0727341a041a0317140a13070a4a174a072a0317140a13070a4a174a072a0317140a13070a4a031a130a174a07270417140 box27074_11_gram25_run0_eq (box27074_11_gram25_run32_eq)

def box27074_11_gram25 : Tree 12 := .close 60 0x40323241423121808270824084304230321042a721a770a4a17480a3a253a07284718071a04132702150a340714050a770a4a174a253a072a571a04132707140a13070a4a174a0727341a041a0317140a13070a4a174a072a0317140a13070a4a174a072a0317140a13070a4a031a130a174a07270417140
private theorem box27074_11_gram25_checked : box27074_11_gram25.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box27074_11_gram25_run (by decide +kernel)

private def box27074_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_11_gram24_right.bind (run row27074Orientation.signs 13 0x428384a0a0418270a13080a3a072a253a174a573734070417140))).map Grid.toRows)
private def box27074_11_gram26_run0 : Option (Grid 12) := box27074_11_gram26_run0Rows.map Grid.ofRows
private theorem box27074_11_gram26_run0_eq : (box27074_11_gram24_right.bind (run row27074Orientation.signs 13 0x428384a0a0418270a13080a3a072a253a174a573734070417140)) = box27074_11_gram26_run0 := by decide +kernel

private theorem box27074_11_gram26_run : box27074_11_gram24_right.bind (run row27074Orientation.signs 13 0x428384a0a0418270a13080a3a072a253a174a573734070417140) = box27074_11_gram26_run0 :=
  box27074_11_gram26_run0_eq

private def box27074_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_11_gram26_run0 0 0 0 7 (135408116036729) false).map Grid.toRows)
private def box27074_11_gram26_left : Option (Grid 12) := box27074_11_gram26_leftRows.map Grid.ofRows
private theorem box27074_11_gram26_left_eq : splitChild? row27074Orientation.signs box27074_11_gram26_run0 0 0 0 7 (135408116036729) false = box27074_11_gram26_left := by decide +kernel

private def box27074_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_11_gram26_run0 0 0 0 7 (135408116036729) true).map Grid.toRows)
private def box27074_11_gram26_right : Option (Grid 12) := box27074_11_gram26_rightRows.map Grid.ofRows
private theorem box27074_11_gram26_right_eq : splitChild? row27074Orientation.signs box27074_11_gram26_run0 0 0 0 7 (135408116036729) true = box27074_11_gram26_right := by decide +kernel

private def box27074_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_11_gram26_left.bind (run row27074Orientation.signs 15 0x92a6a270a253a072a571a041a140a130a253a07242312180827032707340))).map Grid.toRows)
private def box27074_11_gram27_run0 : Option (Grid 12) := box27074_11_gram27_run0Rows.map Grid.ofRows
private theorem box27074_11_gram27_run0_eq : (box27074_11_gram26_left.bind (run row27074Orientation.signs 15 0x92a6a270a253a072a571a041a140a130a253a07242312180827032707340)) = box27074_11_gram27_run0 := by decide +kernel

private theorem box27074_11_gram27_run : box27074_11_gram26_left.bind (run row27074Orientation.signs 15 0x92a6a270a253a072a571a041a140a130a253a07242312180827032707340) = box27074_11_gram27_run0 :=
  box27074_11_gram27_run0_eq

private def box27074_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_11_gram27_run0 0 0 4 7 (-48336613357175) false).map Grid.toRows)
private def box27074_11_gram27_left : Option (Grid 12) := box27074_11_gram27_leftRows.map Grid.ofRows
private theorem box27074_11_gram27_left_eq : splitChild? row27074Orientation.signs box27074_11_gram27_run0 0 0 4 7 (-48336613357175) false = box27074_11_gram27_left := by decide +kernel

private def box27074_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_11_gram27_run0 0 0 4 7 (-48336613357175) true).map Grid.toRows)
private def box27074_11_gram27_right : Option (Grid 12) := box27074_11_gram27_rightRows.map Grid.ofRows
private theorem box27074_11_gram27_right_eq : splitChild? row27074Orientation.signs box27074_11_gram27_run0 0 0 4 7 (-48336613357175) true = box27074_11_gram27_right := by decide +kernel

private def box27074_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_11_gram27_left.bind (run row27074Orientation.signs 2 0xa1747140))).map Grid.toRows)
private def box27074_11_gram28_run0 : Option (Grid 12) := box27074_11_gram28_run0Rows.map Grid.ofRows
private theorem box27074_11_gram28_run0_eq : (box27074_11_gram27_left.bind (run row27074Orientation.signs 2 0xa1747140)) = box27074_11_gram28_run0 := by decide +kernel

private theorem box27074_11_gram28_run : box27074_11_gram27_left.bind (run row27074Orientation.signs 2 0xa1747140) = box27074_11_gram28_run0 :=
  box27074_11_gram28_run0_eq

def box27074_11_gram28 : Tree 12 := .close 2 0xa1747140
private theorem box27074_11_gram28_checked : box27074_11_gram28.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box27074_11_gram28_run (by decide +kernel)

private def box27074_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_11_gram27_right.bind (run row27074Orientation.signs 32 0x742042a7a296927497819821a94092a6917490748143a9629781928182719821972121402130321097b892a684a0a270a9402130321081439081a041982184708270213042a7a174b7538043847197514270327073407140))).map Grid.toRows)
private def box27074_11_gram29_run0 : Option (Grid 12) := box27074_11_gram29_run0Rows.map Grid.ofRows
private theorem box27074_11_gram29_run0_eq : (box27074_11_gram27_right.bind (run row27074Orientation.signs 32 0x742042a7a296927497819821a94092a6917490748143a9629781928182719821972121402130321097b892a684a0a270a9402130321081439081a041982184708270213042a7a174b7538043847197514270327073407140)) = box27074_11_gram29_run0 := by decide +kernel

private def box27074_11_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_11_gram29_run0.bind (run row27074Orientation.signs 12 0x742042a7a296927497819821a94092a6917490748143a962))).map Grid.toRows)
private def box27074_11_gram29_run32 : Option (Grid 12) := box27074_11_gram29_run32Rows.map Grid.ofRows
private theorem box27074_11_gram29_run32_eq : (box27074_11_gram29_run0.bind (run row27074Orientation.signs 12 0x742042a7a296927497819821a94092a6917490748143a962)) = box27074_11_gram29_run32 := by decide +kernel

private theorem box27074_11_gram29_run : box27074_11_gram27_right.bind (run row27074Orientation.signs 44 0x742042a7a296927497819821a94092a6917490748143a9629781928182719821972121402130321097b892a684a0a270a9402130321081439081a041982184708270213042a7a174b7538043847197514270327073407140) = box27074_11_gram29_run32 :=
  run_from_eq row27074Orientation.signs 32 12 0x742042a7a296927497819821a94092a6917490748143a9629781928182719821972121402130321097b892a684a0a270a9402130321081439081a041982184708270213042a7a174b7538043847197514270327073407140 box27074_11_gram29_run0_eq (box27074_11_gram29_run32_eq)

def box27074_11_gram29 : Tree 12 := .close 44 0x742042a7a296927497819821a94092a6917490748143a9629781928182719821972121402130321097b892a684a0a270a9402130321081439081a041982184708270213042a7a174b7538043847197514270327073407140
private theorem box27074_11_gram29_checked : box27074_11_gram29.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box27074_11_gram29_run (by decide +kernel)

def box27074_11_gram27 : Tree 12 := .split 15 0x92a6a270a253a072a571a041a140a130a253a07242312180827032707340 4 7 (-48336613357175) box27074_11_gram28 box27074_11_gram29
private theorem box27074_11_gram27_checked : box27074_11_gram27.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box27074_11_gram27_run box27074_11_gram27_left_eq box27074_11_gram27_right_eq box27074_11_gram28_checked box27074_11_gram29_checked

private def box27074_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_11_gram26_right.bind (run row27074Orientation.signs 19 0x1075504154a0a530508780a350a3a07285a3a573a253a053a571547180715071327073407140))).map Grid.toRows)
private def box27074_11_gram30_run0 : Option (Grid 12) := box27074_11_gram30_run0Rows.map Grid.ofRows
private theorem box27074_11_gram30_run0_eq : (box27074_11_gram26_right.bind (run row27074Orientation.signs 19 0x1075504154a0a530508780a350a3a07285a3a573a253a053a571547180715071327073407140)) = box27074_11_gram30_run0 := by decide +kernel

private theorem box27074_11_gram30_run : box27074_11_gram26_right.bind (run row27074Orientation.signs 19 0x1075504154a0a530508780a350a3a07285a3a573a253a053a571547180715071327073407140) = box27074_11_gram30_run0 :=
  box27074_11_gram30_run0_eq

def box27074_11_gram30 : Tree 12 := .close 19 0x1075504154a0a530508780a350a3a07285a3a573a253a053a571547180715071327073407140
private theorem box27074_11_gram30_checked : box27074_11_gram30.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box27074_11_gram30_run (by decide +kernel)

def box27074_11_gram26 : Tree 12 := .split 13 0x428384a0a0418270a13080a3a072a253a174a573734070417140 0 7 (135408116036729) box27074_11_gram27 box27074_11_gram30
private theorem box27074_11_gram26_checked : box27074_11_gram26.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box27074_11_gram26_run box27074_11_gram26_left_eq box27074_11_gram26_right_eq box27074_11_gram27_checked box27074_11_gram30_checked

def box27074_11_gram24 : Tree 12 := .split 0 0x0 4 7 (-71177256309251) box27074_11_gram25 box27074_11_gram26
private theorem box27074_11_gram24_checked : box27074_11_gram24.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box27074_11_gram24_run box27074_11_gram24_left_eq box27074_11_gram24_right_eq box27074_11_gram25_checked box27074_11_gram26_checked

def box27074_11_gram12 : Tree 12 := .split 1 0x7041 0 7 (108609923435078) box27074_11_gram13 box27074_11_gram24
private theorem box27074_11_gram12_checked : box27074_11_gram12.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27074_11_gram12_run box27074_11_gram12_left_eq box27074_11_gram12_right_eq box27074_11_gram13_checked box27074_11_gram24_checked

def box27074_11_gram0 : Tree 12 := .split 10 0xa25342103210215084a3a573a043904150212150 4 7 (-116858542213403) box27074_11_gram1 box27074_11_gram12
private theorem box27074_11_gram0_checked : box27074_11_gram0.checkToFrom row27074Orientation.signs (fun _ => false) box27074_11_start = true :=
  Tree.checkToFrom_split_eq box27074_11_gram0_run box27074_11_gram0_left_eq box27074_11_gram0_right_eq box27074_11_gram1_checked box27074_11_gram12_checked

def box27074_11 : CoherenceTree 12 := .box box27074_11_gram0

theorem box27074_11_checked : box27074_11.withAngles row27074Pattern row27074Orientation.signs row27074Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27074Pattern) (s := row27074Orientation.signs) (cuts := row27074Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27074_11_gram0)
    box27074_11_start_eq box27074_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
