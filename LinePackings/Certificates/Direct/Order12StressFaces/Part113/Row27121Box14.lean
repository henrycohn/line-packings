module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27121 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27121_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27121Pattern row27121Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27121_14_start : Option (Grid 12) := box27121_14_startRows.map Grid.ofRows
private theorem box27121_14_start_eq : (some (angleStart row27121Pattern row27121Cuts (208959985835573, 209329421742506))) = box27121_14_start := by decide +kernel

private def box27121_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_14_start.bind (run row27121Orientation.signs 8 0x42b674959275b16454a3b043a0439041))).map Grid.toRows)
private def box27121_14_gram0_run0 : Option (Grid 12) := box27121_14_gram0_run0Rows.map Grid.ofRows
private theorem box27121_14_gram0_run0_eq : (box27121_14_start.bind (run row27121Orientation.signs 8 0x42b674959275b16454a3b043a0439041)) = box27121_14_gram0_run0 := by decide +kernel

private theorem box27121_14_gram0_run : box27121_14_start.bind (run row27121Orientation.signs 8 0x42b674959275b16454a3b043a0439041) = box27121_14_gram0_run0 :=
  box27121_14_gram0_run0_eq

private def box27121_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_14_gram0_run0 0 0 0 7 (119053892000608) false).map Grid.toRows)
private def box27121_14_gram0_left : Option (Grid 12) := box27121_14_gram0_leftRows.map Grid.ofRows
private theorem box27121_14_gram0_left_eq : splitChild? row27121Orientation.signs box27121_14_gram0_run0 0 0 0 7 (119053892000608) false = box27121_14_gram0_left := by decide +kernel

private def box27121_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_14_gram0_run0 0 0 0 7 (119053892000608) true).map Grid.toRows)
private def box27121_14_gram0_right : Option (Grid 12) := box27121_14_gram0_rightRows.map Grid.ofRows
private theorem box27121_14_gram0_right_eq : splitChild? row27121Orientation.signs box27121_14_gram0_run0 0 0 0 7 (119053892000608) true = box27121_14_gram0_right := by decide +kernel

private def box27121_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_14_gram0_left.bind (run row27121Orientation.signs 1 0xb072))).map Grid.toRows)
private def box27121_14_gram1_run0 : Option (Grid 12) := box27121_14_gram1_run0Rows.map Grid.ofRows
private theorem box27121_14_gram1_run0_eq : (box27121_14_gram0_left.bind (run row27121Orientation.signs 1 0xb072)) = box27121_14_gram1_run0 := by decide +kernel

private theorem box27121_14_gram1_run : box27121_14_gram0_left.bind (run row27121Orientation.signs 1 0xb072) = box27121_14_gram1_run0 :=
  box27121_14_gram1_run0_eq

private def box27121_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_14_gram1_run0 0 0 4 7 (-132666234102801) false).map Grid.toRows)
private def box27121_14_gram1_left : Option (Grid 12) := box27121_14_gram1_leftRows.map Grid.ofRows
private theorem box27121_14_gram1_left_eq : splitChild? row27121Orientation.signs box27121_14_gram1_run0 0 0 4 7 (-132666234102801) false = box27121_14_gram1_left := by decide +kernel

private def box27121_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_14_gram1_run0 0 0 4 7 (-132666234102801) true).map Grid.toRows)
private def box27121_14_gram1_right : Option (Grid 12) := box27121_14_gram1_rightRows.map Grid.ofRows
private theorem box27121_14_gram1_right_eq : splitChild? row27121Orientation.signs box27121_14_gram1_run0 0 0 4 7 (-132666234102801) true = box27121_14_gram1_right := by decide +kernel

private theorem box27121_14_gram2_run : box27121_14_gram1_left.bind (run row27121Orientation.signs 0 0x0) = box27121_14_gram1_left :=
  run_from_zero row27121Orientation.signs 0 box27121_14_gram1_left

private def box27121_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_14_gram1_left 0 0 0 7 (73916127129659) false).map Grid.toRows)
private def box27121_14_gram2_left : Option (Grid 12) := box27121_14_gram2_leftRows.map Grid.ofRows
private theorem box27121_14_gram2_left_eq : splitChild? row27121Orientation.signs box27121_14_gram1_left 0 0 0 7 (73916127129659) false = box27121_14_gram2_left := by decide +kernel

private def box27121_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_14_gram1_left 0 0 0 7 (73916127129659) true).map Grid.toRows)
private def box27121_14_gram2_right : Option (Grid 12) := box27121_14_gram2_rightRows.map Grid.ofRows
private theorem box27121_14_gram2_right_eq : splitChild? row27121Orientation.signs box27121_14_gram1_left 0 0 0 7 (73916127129659) true = box27121_14_gram2_right := by decide +kernel

private def box27121_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_14_gram2_left.bind (run row27121Orientation.signs 5 0xb0a7a0b4b072b740b072))).map Grid.toRows)
private def box27121_14_gram3_run0 : Option (Grid 12) := box27121_14_gram3_run0Rows.map Grid.ofRows
private theorem box27121_14_gram3_run0_eq : (box27121_14_gram2_left.bind (run row27121Orientation.signs 5 0xb0a7a0b4b072b740b072)) = box27121_14_gram3_run0 := by decide +kernel

private theorem box27121_14_gram3_run : box27121_14_gram2_left.bind (run row27121Orientation.signs 5 0xb0a7a0b4b072b740b072) = box27121_14_gram3_run0 :=
  box27121_14_gram3_run0_eq

def box27121_14_gram3 : Tree 12 := .close 5 0xb0a7a0b4b072b740b072
private theorem box27121_14_gram3_checked : box27121_14_gram3.checkToFrom row27121Orientation.signs (fun _ => false) box27121_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box27121_14_gram3_run (by decide +kernel)

private theorem box27121_14_gram4_run : box27121_14_gram2_right.bind (run row27121Orientation.signs 0 0x0) = box27121_14_gram2_right :=
  run_from_zero row27121Orientation.signs 0 box27121_14_gram2_right

private def box27121_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_14_gram2_right 0 0 4 7 (-170997827922654) false).map Grid.toRows)
private def box27121_14_gram4_left : Option (Grid 12) := box27121_14_gram4_leftRows.map Grid.ofRows
private theorem box27121_14_gram4_left_eq : splitChild? row27121Orientation.signs box27121_14_gram2_right 0 0 4 7 (-170997827922654) false = box27121_14_gram4_left := by decide +kernel

private def box27121_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_14_gram2_right 0 0 4 7 (-170997827922654) true).map Grid.toRows)
private def box27121_14_gram4_right : Option (Grid 12) := box27121_14_gram4_rightRows.map Grid.ofRows
private theorem box27121_14_gram4_right_eq : splitChild? row27121Orientation.signs box27121_14_gram2_right 0 0 4 7 (-170997827922654) true = box27121_14_gram4_right := by decide +kernel

private theorem box27121_14_gram5_run : box27121_14_gram4_left.bind (run row27121Orientation.signs 0 0x0) = box27121_14_gram4_left :=
  run_from_zero row27121Orientation.signs 0 box27121_14_gram4_left

private def box27121_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_14_gram4_left 0 0 0 7 (96485009565133) false).map Grid.toRows)
private def box27121_14_gram5_left : Option (Grid 12) := box27121_14_gram5_leftRows.map Grid.ofRows
private theorem box27121_14_gram5_left_eq : splitChild? row27121Orientation.signs box27121_14_gram4_left 0 0 0 7 (96485009565133) false = box27121_14_gram5_left := by decide +kernel

private def box27121_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_14_gram4_left 0 0 0 7 (96485009565133) true).map Grid.toRows)
private def box27121_14_gram5_right : Option (Grid 12) := box27121_14_gram5_rightRows.map Grid.ofRows
private theorem box27121_14_gram5_right_eq : splitChild? row27121Orientation.signs box27121_14_gram4_left 0 0 0 7 (96485009565133) true = box27121_14_gram5_right := by decide +kernel

private def box27121_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_14_gram5_left.bind (run row27121Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27121_14_gram6_run0 : Option (Grid 12) := box27121_14_gram6_run0Rows.map Grid.ofRows
private theorem box27121_14_gram6_run0_eq : (box27121_14_gram5_left.bind (run row27121Orientation.signs 1 0x9072)) = box27121_14_gram6_run0 := by decide +kernel

private theorem box27121_14_gram6_run : box27121_14_gram5_left.bind (run row27121Orientation.signs 1 0x9072) = box27121_14_gram6_run0 :=
  box27121_14_gram6_run0_eq

private def box27121_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_14_gram6_run0 0 0 4 7 (-190163624832580) false).map Grid.toRows)
private def box27121_14_gram6_left : Option (Grid 12) := box27121_14_gram6_leftRows.map Grid.ofRows
private theorem box27121_14_gram6_left_eq : splitChild? row27121Orientation.signs box27121_14_gram6_run0 0 0 4 7 (-190163624832580) false = box27121_14_gram6_left := by decide +kernel

private def box27121_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_14_gram6_run0 0 0 4 7 (-190163624832580) true).map Grid.toRows)
private def box27121_14_gram6_right : Option (Grid 12) := box27121_14_gram6_rightRows.map Grid.ofRows
private theorem box27121_14_gram6_right_eq : splitChild? row27121Orientation.signs box27121_14_gram6_run0 0 0 4 7 (-190163624832580) true = box27121_14_gram6_right := by decide +kernel

private def box27121_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_14_gram6_left.bind (run row27121Orientation.signs 4 0xa094a974a0749074))).map Grid.toRows)
private def box27121_14_gram7_run0 : Option (Grid 12) := box27121_14_gram7_run0Rows.map Grid.ofRows
private theorem box27121_14_gram7_run0_eq : (box27121_14_gram6_left.bind (run row27121Orientation.signs 4 0xa094a974a0749074)) = box27121_14_gram7_run0 := by decide +kernel

private theorem box27121_14_gram7_run : box27121_14_gram6_left.bind (run row27121Orientation.signs 4 0xa094a974a0749074) = box27121_14_gram7_run0 :=
  box27121_14_gram7_run0_eq

def box27121_14_gram7 : Tree 12 := .close 4 0xa094a974a0749074
private theorem box27121_14_gram7_checked : box27121_14_gram7.checkToFrom row27121Orientation.signs (fun _ => false) box27121_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box27121_14_gram7_run (by decide +kernel)

private def box27121_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_14_gram6_right.bind (run row27121Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box27121_14_gram8_run0 : Option (Grid 12) := box27121_14_gram8_run0Rows.map Grid.ofRows
private theorem box27121_14_gram8_run0_eq : (box27121_14_gram6_right.bind (run row27121Orientation.signs 2 0x70949074)) = box27121_14_gram8_run0 := by decide +kernel

private theorem box27121_14_gram8_run : box27121_14_gram6_right.bind (run row27121Orientation.signs 2 0x70949074) = box27121_14_gram8_run0 :=
  box27121_14_gram8_run0_eq

def box27121_14_gram8 : Tree 12 := .close 2 0x70949074
private theorem box27121_14_gram8_checked : box27121_14_gram8.checkToFrom row27121Orientation.signs (fun _ => false) box27121_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box27121_14_gram8_run (by decide +kernel)

def box27121_14_gram6 : Tree 12 := .split 1 0x9072 4 7 (-190163624832580) box27121_14_gram7 box27121_14_gram8
private theorem box27121_14_gram6_checked : box27121_14_gram6.checkToFrom row27121Orientation.signs (fun _ => false) box27121_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box27121_14_gram6_run box27121_14_gram6_left_eq box27121_14_gram6_right_eq box27121_14_gram7_checked box27121_14_gram8_checked

private def box27121_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_14_gram5_right.bind (run row27121Orientation.signs 2 0x90727320))).map Grid.toRows)
private def box27121_14_gram9_run0 : Option (Grid 12) := box27121_14_gram9_run0Rows.map Grid.ofRows
private theorem box27121_14_gram9_run0_eq : (box27121_14_gram5_right.bind (run row27121Orientation.signs 2 0x90727320)) = box27121_14_gram9_run0 := by decide +kernel

private theorem box27121_14_gram9_run : box27121_14_gram5_right.bind (run row27121Orientation.signs 2 0x90727320) = box27121_14_gram9_run0 :=
  box27121_14_gram9_run0_eq

private def box27121_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_14_gram9_run0 0 0 4 7 (-190163624832580) false).map Grid.toRows)
private def box27121_14_gram9_left : Option (Grid 12) := box27121_14_gram9_leftRows.map Grid.ofRows
private theorem box27121_14_gram9_left_eq : splitChild? row27121Orientation.signs box27121_14_gram9_run0 0 0 4 7 (-190163624832580) false = box27121_14_gram9_left := by decide +kernel

private def box27121_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_14_gram9_run0 0 0 4 7 (-190163624832580) true).map Grid.toRows)
private def box27121_14_gram9_right : Option (Grid 12) := box27121_14_gram9_rightRows.map Grid.ofRows
private theorem box27121_14_gram9_right_eq : splitChild? row27121Orientation.signs box27121_14_gram9_run0 0 0 4 7 (-190163624832580) true = box27121_14_gram9_right := by decide +kernel

private def box27121_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_14_gram9_left.bind (run row27121Orientation.signs 2 0xa194a974))).map Grid.toRows)
private def box27121_14_gram10_run0 : Option (Grid 12) := box27121_14_gram10_run0Rows.map Grid.ofRows
private theorem box27121_14_gram10_run0_eq : (box27121_14_gram9_left.bind (run row27121Orientation.signs 2 0xa194a974)) = box27121_14_gram10_run0 := by decide +kernel

private theorem box27121_14_gram10_run : box27121_14_gram9_left.bind (run row27121Orientation.signs 2 0xa194a974) = box27121_14_gram10_run0 :=
  box27121_14_gram10_run0_eq

private def box27121_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_14_gram10_run0 0 0 0 7 (107769450782870) false).map Grid.toRows)
private def box27121_14_gram10_left : Option (Grid 12) := box27121_14_gram10_leftRows.map Grid.ofRows
private theorem box27121_14_gram10_left_eq : splitChild? row27121Orientation.signs box27121_14_gram10_run0 0 0 0 7 (107769450782870) false = box27121_14_gram10_left := by decide +kernel

private def box27121_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_14_gram10_run0 0 0 0 7 (107769450782870) true).map Grid.toRows)
private def box27121_14_gram10_right : Option (Grid 12) := box27121_14_gram10_rightRows.map Grid.ofRows
private theorem box27121_14_gram10_right_eq : splitChild? row27121Orientation.signs box27121_14_gram10_run0 0 0 0 7 (107769450782870) true = box27121_14_gram10_right := by decide +kernel

private def box27121_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_14_gram10_left.bind (run row27121Orientation.signs 5 0xa074a073a043a3707340))).map Grid.toRows)
private def box27121_14_gram11_run0 : Option (Grid 12) := box27121_14_gram11_run0Rows.map Grid.ofRows
private theorem box27121_14_gram11_run0_eq : (box27121_14_gram10_left.bind (run row27121Orientation.signs 5 0xa074a073a043a3707340)) = box27121_14_gram11_run0 := by decide +kernel

private theorem box27121_14_gram11_run : box27121_14_gram10_left.bind (run row27121Orientation.signs 5 0xa074a073a043a3707340) = box27121_14_gram11_run0 :=
  box27121_14_gram11_run0_eq

def box27121_14_gram11 : Tree 12 := .close 5 0xa074a073a043a3707340
private theorem box27121_14_gram11_checked : box27121_14_gram11.checkToFrom row27121Orientation.signs (fun _ => false) box27121_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box27121_14_gram11_run (by decide +kernel)

private def box27121_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_14_gram10_right.bind (run row27121Orientation.signs 15 0x21402130421032104297219792a07130213071a4a273a073327073407320))).map Grid.toRows)
private def box27121_14_gram12_run0 : Option (Grid 12) := box27121_14_gram12_run0Rows.map Grid.ofRows
private theorem box27121_14_gram12_run0_eq : (box27121_14_gram10_right.bind (run row27121Orientation.signs 15 0x21402130421032104297219792a07130213071a4a273a073327073407320)) = box27121_14_gram12_run0 := by decide +kernel

private theorem box27121_14_gram12_run : box27121_14_gram10_right.bind (run row27121Orientation.signs 15 0x21402130421032104297219792a07130213071a4a273a073327073407320) = box27121_14_gram12_run0 :=
  box27121_14_gram12_run0_eq

def box27121_14_gram12 : Tree 12 := .close 15 0x21402130421032104297219792a07130213071a4a273a073327073407320
private theorem box27121_14_gram12_checked : box27121_14_gram12.checkToFrom row27121Orientation.signs (fun _ => false) box27121_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box27121_14_gram12_run (by decide +kernel)

def box27121_14_gram10 : Tree 12 := .split 2 0xa194a974 0 7 (107769450782870) box27121_14_gram11 box27121_14_gram12
private theorem box27121_14_gram10_checked : box27121_14_gram10.checkToFrom row27121Orientation.signs (fun _ => false) box27121_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box27121_14_gram10_run box27121_14_gram10_left_eq box27121_14_gram10_right_eq box27121_14_gram11_checked box27121_14_gram12_checked

private def box27121_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_14_gram9_right.bind (run row27121Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box27121_14_gram13_run0 : Option (Grid 12) := box27121_14_gram13_run0Rows.map Grid.ofRows
private theorem box27121_14_gram13_run0_eq : (box27121_14_gram9_right.bind (run row27121Orientation.signs 2 0x70949074)) = box27121_14_gram13_run0 := by decide +kernel

private theorem box27121_14_gram13_run : box27121_14_gram9_right.bind (run row27121Orientation.signs 2 0x70949074) = box27121_14_gram13_run0 :=
  box27121_14_gram13_run0_eq

def box27121_14_gram13 : Tree 12 := .close 2 0x70949074
private theorem box27121_14_gram13_checked : box27121_14_gram13.checkToFrom row27121Orientation.signs (fun _ => false) box27121_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box27121_14_gram13_run (by decide +kernel)

def box27121_14_gram9 : Tree 12 := .split 2 0x90727320 4 7 (-190163624832580) box27121_14_gram10 box27121_14_gram13
private theorem box27121_14_gram9_checked : box27121_14_gram9.checkToFrom row27121Orientation.signs (fun _ => false) box27121_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box27121_14_gram9_run box27121_14_gram9_left_eq box27121_14_gram9_right_eq box27121_14_gram10_checked box27121_14_gram13_checked

def box27121_14_gram5 : Tree 12 := .split 0 0x0 0 7 (96485009565133) box27121_14_gram6 box27121_14_gram9
private theorem box27121_14_gram5_checked : box27121_14_gram5.checkToFrom row27121Orientation.signs (fun _ => false) box27121_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box27121_14_gram5_run box27121_14_gram5_left_eq box27121_14_gram5_right_eq box27121_14_gram6_checked box27121_14_gram9_checked

private def box27121_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_14_gram4_right.bind (run row27121Orientation.signs 8 0x70949074749090a7a974749090a7a974))).map Grid.toRows)
private def box27121_14_gram14_run0 : Option (Grid 12) := box27121_14_gram14_run0Rows.map Grid.ofRows
private theorem box27121_14_gram14_run0_eq : (box27121_14_gram4_right.bind (run row27121Orientation.signs 8 0x70949074749090a7a974749090a7a974)) = box27121_14_gram14_run0 := by decide +kernel

private theorem box27121_14_gram14_run : box27121_14_gram4_right.bind (run row27121Orientation.signs 8 0x70949074749090a7a974749090a7a974) = box27121_14_gram14_run0 :=
  box27121_14_gram14_run0_eq

def box27121_14_gram14 : Tree 12 := .close 8 0x70949074749090a7a974749090a7a974
private theorem box27121_14_gram14_checked : box27121_14_gram14.checkToFrom row27121Orientation.signs (fun _ => false) box27121_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box27121_14_gram14_run (by decide +kernel)

def box27121_14_gram4 : Tree 12 := .split 0 0x0 4 7 (-170997827922654) box27121_14_gram5 box27121_14_gram14
private theorem box27121_14_gram4_checked : box27121_14_gram4.checkToFrom row27121Orientation.signs (fun _ => false) box27121_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27121_14_gram4_run box27121_14_gram4_left_eq box27121_14_gram4_right_eq box27121_14_gram5_checked box27121_14_gram14_checked

def box27121_14_gram2 : Tree 12 := .split 0 0x0 0 7 (73916127129659) box27121_14_gram3 box27121_14_gram4
private theorem box27121_14_gram2_checked : box27121_14_gram2.checkToFrom row27121Orientation.signs (fun _ => false) box27121_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27121_14_gram2_run box27121_14_gram2_left_eq box27121_14_gram2_right_eq box27121_14_gram3_checked box27121_14_gram4_checked

private def box27121_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_14_gram1_right.bind (run row27121Orientation.signs 6 0xb0a770b4b794b074b072b740))).map Grid.toRows)
private def box27121_14_gram15_run0 : Option (Grid 12) := box27121_14_gram15_run0Rows.map Grid.ofRows
private theorem box27121_14_gram15_run0_eq : (box27121_14_gram1_right.bind (run row27121Orientation.signs 6 0xb0a770b4b794b074b072b740)) = box27121_14_gram15_run0 := by decide +kernel

private theorem box27121_14_gram15_run : box27121_14_gram1_right.bind (run row27121Orientation.signs 6 0xb0a770b4b794b074b072b740) = box27121_14_gram15_run0 :=
  box27121_14_gram15_run0_eq

def box27121_14_gram15 : Tree 12 := .close 6 0xb0a770b4b794b074b072b740
private theorem box27121_14_gram15_checked : box27121_14_gram15.checkToFrom row27121Orientation.signs (fun _ => false) box27121_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box27121_14_gram15_run (by decide +kernel)

def box27121_14_gram1 : Tree 12 := .split 1 0xb072 4 7 (-132666234102801) box27121_14_gram2 box27121_14_gram15
private theorem box27121_14_gram1_checked : box27121_14_gram1.checkToFrom row27121Orientation.signs (fun _ => false) box27121_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27121_14_gram1_run box27121_14_gram1_left_eq box27121_14_gram1_right_eq box27121_14_gram2_checked box27121_14_gram15_checked

private def box27121_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_14_gram0_right.bind (run row27121Orientation.signs 11 0xb5732130b7a8b3a873a8a873327073a8a87373a87320))).map Grid.toRows)
private def box27121_14_gram16_run0 : Option (Grid 12) := box27121_14_gram16_run0Rows.map Grid.ofRows
private theorem box27121_14_gram16_run0_eq : (box27121_14_gram0_right.bind (run row27121Orientation.signs 11 0xb5732130b7a8b3a873a8a873327073a8a87373a87320)) = box27121_14_gram16_run0 := by decide +kernel

private theorem box27121_14_gram16_run : box27121_14_gram0_right.bind (run row27121Orientation.signs 11 0xb5732130b7a8b3a873a8a873327073a8a87373a87320) = box27121_14_gram16_run0 :=
  box27121_14_gram16_run0_eq

private def box27121_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_14_gram16_run0 0 0 4 7 (-132666234102801) false).map Grid.toRows)
private def box27121_14_gram16_left : Option (Grid 12) := box27121_14_gram16_leftRows.map Grid.ofRows
private theorem box27121_14_gram16_left_eq : splitChild? row27121Orientation.signs box27121_14_gram16_run0 0 0 4 7 (-132666234102801) false = box27121_14_gram16_left := by decide +kernel

private def box27121_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_14_gram16_run0 0 0 4 7 (-132666234102801) true).map Grid.toRows)
private def box27121_14_gram16_right : Option (Grid 12) := box27121_14_gram16_rightRows.map Grid.ofRows
private theorem box27121_14_gram16_right_eq : splitChild? row27121Orientation.signs box27121_14_gram16_run0 0 0 4 7 (-132666234102801) true = box27121_14_gram16_right := by decide +kernel

private theorem box27121_14_gram17_run : box27121_14_gram16_left.bind (run row27121Orientation.signs 0 0x0) = box27121_14_gram16_left :=
  run_from_zero row27121Orientation.signs 0 box27121_14_gram16_left

private def box27121_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_14_gram16_left 0 0 0 7 (160835402214771) false).map Grid.toRows)
private def box27121_14_gram17_left : Option (Grid 12) := box27121_14_gram17_leftRows.map Grid.ofRows
private theorem box27121_14_gram17_left_eq : splitChild? row27121Orientation.signs box27121_14_gram16_left 0 0 0 7 (160835402214771) false = box27121_14_gram17_left := by decide +kernel

private def box27121_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_14_gram16_left 0 0 0 7 (160835402214771) true).map Grid.toRows)
private def box27121_14_gram17_right : Option (Grid 12) := box27121_14_gram17_rightRows.map Grid.ofRows
private theorem box27121_14_gram17_right_eq : splitChild? row27121Orientation.signs box27121_14_gram16_left 0 0 0 7 (160835402214771) true = box27121_14_gram17_right := by decide +kernel

private theorem box27121_14_gram18_run : box27121_14_gram17_left.bind (run row27121Orientation.signs 0 0x0) = box27121_14_gram17_left :=
  run_from_zero row27121Orientation.signs 0 box27121_14_gram17_left

private def box27121_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_14_gram17_left 0 0 4 7 (-170997827922654) false).map Grid.toRows)
private def box27121_14_gram18_left : Option (Grid 12) := box27121_14_gram18_leftRows.map Grid.ofRows
private theorem box27121_14_gram18_left_eq : splitChild? row27121Orientation.signs box27121_14_gram17_left 0 0 4 7 (-170997827922654) false = box27121_14_gram18_left := by decide +kernel

private def box27121_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_14_gram17_left 0 0 4 7 (-170997827922654) true).map Grid.toRows)
private def box27121_14_gram18_right : Option (Grid 12) := box27121_14_gram18_rightRows.map Grid.ofRows
private theorem box27121_14_gram18_right_eq : splitChild? row27121Orientation.signs box27121_14_gram17_left 0 0 4 7 (-170997827922654) true = box27121_14_gram18_right := by decide +kernel

private def box27121_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_14_gram18_left.bind (run row27121Orientation.signs 3 0xb7a8a8737340))).map Grid.toRows)
private def box27121_14_gram19_run0 : Option (Grid 12) := box27121_14_gram19_run0Rows.map Grid.ofRows
private theorem box27121_14_gram19_run0_eq : (box27121_14_gram18_left.bind (run row27121Orientation.signs 3 0xb7a8a8737340)) = box27121_14_gram19_run0 := by decide +kernel

private theorem box27121_14_gram19_run : box27121_14_gram18_left.bind (run row27121Orientation.signs 3 0xb7a8a8737340) = box27121_14_gram19_run0 :=
  box27121_14_gram19_run0_eq

private def box27121_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_14_gram19_run0 0 0 0 7 (139944647107689) false).map Grid.toRows)
private def box27121_14_gram19_left : Option (Grid 12) := box27121_14_gram19_leftRows.map Grid.ofRows
private theorem box27121_14_gram19_left_eq : splitChild? row27121Orientation.signs box27121_14_gram19_run0 0 0 0 7 (139944647107689) false = box27121_14_gram19_left := by decide +kernel

private def box27121_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_14_gram19_run0 0 0 0 7 (139944647107689) true).map Grid.toRows)
private def box27121_14_gram19_right : Option (Grid 12) := box27121_14_gram19_rightRows.map Grid.ofRows
private theorem box27121_14_gram19_right_eq : splitChild? row27121Orientation.signs box27121_14_gram19_run0 0 0 0 7 (139944647107689) true = box27121_14_gram19_right := by decide +kernel

private def box27121_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_14_gram19_left.bind (run row27121Orientation.signs 32 0x50315398509893a785b6864250918490a94093409310429782969072857192a0a940907292819081423182707130213085b68296927586b4b5738473a27382735273a073807332707340))).map Grid.toRows)
private def box27121_14_gram20_run0 : Option (Grid 12) := box27121_14_gram20_run0Rows.map Grid.ofRows
private theorem box27121_14_gram20_run0_eq : (box27121_14_gram19_left.bind (run row27121Orientation.signs 32 0x50315398509893a785b6864250918490a94093409310429782969072857192a0a940907292819081423182707130213085b68296927586b4b5738473a27382735273a073807332707340)) = box27121_14_gram20_run0 := by decide +kernel

private def box27121_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_14_gram20_run0.bind (run row27121Orientation.signs 5 0x50315398509893a785b6))).map Grid.toRows)
private def box27121_14_gram20_run32 : Option (Grid 12) := box27121_14_gram20_run32Rows.map Grid.ofRows
private theorem box27121_14_gram20_run32_eq : (box27121_14_gram20_run0.bind (run row27121Orientation.signs 5 0x50315398509893a785b6)) = box27121_14_gram20_run32 := by decide +kernel

private theorem box27121_14_gram20_run : box27121_14_gram19_left.bind (run row27121Orientation.signs 37 0x50315398509893a785b6864250918490a94093409310429782969072857192a0a940907292819081423182707130213085b68296927586b4b5738473a27382735273a073807332707340) = box27121_14_gram20_run32 :=
  run_from_eq row27121Orientation.signs 32 5 0x50315398509893a785b6864250918490a94093409310429782969072857192a0a940907292819081423182707130213085b68296927586b4b5738473a27382735273a073807332707340 box27121_14_gram20_run0_eq (box27121_14_gram20_run32_eq)

def box27121_14_gram20 : Tree 12 := .close 37 0x50315398509893a785b6864250918490a94093409310429782969072857192a0a940907292819081423182707130213085b68296927586b4b5738473a27382735273a073807332707340
private theorem box27121_14_gram20_checked : box27121_14_gram20.checkToFrom row27121Orientation.signs (fun _ => false) box27121_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box27121_14_gram20_run (by decide +kernel)

private def box27121_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_14_gram19_right.bind (run row27121Orientation.signs 32 0x4021214021304210321042972187829692767185867575a3827381437632857184a032a071302130a320632063b8b3a885b6b3a586b4a873b5738473a273a073807376b2a072b732327073407320))).map Grid.toRows)
private def box27121_14_gram21_run0 : Option (Grid 12) := box27121_14_gram21_run0Rows.map Grid.ofRows
private theorem box27121_14_gram21_run0_eq : (box27121_14_gram19_right.bind (run row27121Orientation.signs 32 0x4021214021304210321042972187829692767185867575a3827381437632857184a032a071302130a320632063b8b3a885b6b3a586b4a873b5738473a273a073807376b2a072b732327073407320)) = box27121_14_gram21_run0 := by decide +kernel

private def box27121_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_14_gram21_run0.bind (run row27121Orientation.signs 7 0x4021214021304210321042972187))).map Grid.toRows)
private def box27121_14_gram21_run32 : Option (Grid 12) := box27121_14_gram21_run32Rows.map Grid.ofRows
private theorem box27121_14_gram21_run32_eq : (box27121_14_gram21_run0.bind (run row27121Orientation.signs 7 0x4021214021304210321042972187)) = box27121_14_gram21_run32 := by decide +kernel

private theorem box27121_14_gram21_run : box27121_14_gram19_right.bind (run row27121Orientation.signs 39 0x4021214021304210321042972187829692767185867575a3827381437632857184a032a071302130a320632063b8b3a885b6b3a586b4a873b5738473a273a073807376b2a072b732327073407320) = box27121_14_gram21_run32 :=
  run_from_eq row27121Orientation.signs 32 7 0x4021214021304210321042972187829692767185867575a3827381437632857184a032a071302130a320632063b8b3a885b6b3a586b4a873b5738473a273a073807376b2a072b732327073407320 box27121_14_gram21_run0_eq (box27121_14_gram21_run32_eq)

def box27121_14_gram21 : Tree 12 := .close 39 0x4021214021304210321042972187829692767185867575a3827381437632857184a032a071302130a320632063b8b3a885b6b3a586b4a873b5738473a273a073807376b2a072b732327073407320
private theorem box27121_14_gram21_checked : box27121_14_gram21.checkToFrom row27121Orientation.signs (fun _ => false) box27121_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box27121_14_gram21_run (by decide +kernel)

def box27121_14_gram19 : Tree 12 := .split 3 0xb7a8a8737340 0 7 (139944647107689) box27121_14_gram20 box27121_14_gram21
private theorem box27121_14_gram19_checked : box27121_14_gram19.checkToFrom row27121Orientation.signs (fun _ => false) box27121_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box27121_14_gram19_run box27121_14_gram19_left_eq box27121_14_gram19_right_eq box27121_14_gram20_checked box27121_14_gram21_checked

private def box27121_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_14_gram18_right.bind (run row27121Orientation.signs 1 0x84a7))).map Grid.toRows)
private def box27121_14_gram22_run0 : Option (Grid 12) := box27121_14_gram22_run0Rows.map Grid.ofRows
private theorem box27121_14_gram22_run0_eq : (box27121_14_gram18_right.bind (run row27121Orientation.signs 1 0x84a7)) = box27121_14_gram22_run0 := by decide +kernel

private theorem box27121_14_gram22_run : box27121_14_gram18_right.bind (run row27121Orientation.signs 1 0x84a7) = box27121_14_gram22_run0 :=
  box27121_14_gram22_run0_eq

private def box27121_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_14_gram22_run0 0 0 0 7 (139944647107689) false).map Grid.toRows)
private def box27121_14_gram22_left : Option (Grid 12) := box27121_14_gram22_leftRows.map Grid.ofRows
private theorem box27121_14_gram22_left_eq : splitChild? row27121Orientation.signs box27121_14_gram22_run0 0 0 0 7 (139944647107689) false = box27121_14_gram22_left := by decide +kernel

private def box27121_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_14_gram22_run0 0 0 0 7 (139944647107689) true).map Grid.toRows)
private def box27121_14_gram22_right : Option (Grid 12) := box27121_14_gram22_rightRows.map Grid.ofRows
private theorem box27121_14_gram22_right_eq : splitChild? row27121Orientation.signs box27121_14_gram22_run0 0 0 0 7 (139944647107689) true = box27121_14_gram22_right := by decide +kernel

private def box27121_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_14_gram22_left.bind (run row27121Orientation.signs 4 0x4231213042973270))).map Grid.toRows)
private def box27121_14_gram23_run0 : Option (Grid 12) := box27121_14_gram23_run0Rows.map Grid.ofRows
private theorem box27121_14_gram23_run0_eq : (box27121_14_gram22_left.bind (run row27121Orientation.signs 4 0x4231213042973270)) = box27121_14_gram23_run0 := by decide +kernel

private theorem box27121_14_gram23_run : box27121_14_gram22_left.bind (run row27121Orientation.signs 4 0x4231213042973270) = box27121_14_gram23_run0 :=
  box27121_14_gram23_run0_eq

private def box27121_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_14_gram23_run0 0 0 4 7 (-151832031012728) false).map Grid.toRows)
private def box27121_14_gram23_left : Option (Grid 12) := box27121_14_gram23_leftRows.map Grid.ofRows
private theorem box27121_14_gram23_left_eq : splitChild? row27121Orientation.signs box27121_14_gram23_run0 0 0 4 7 (-151832031012728) false = box27121_14_gram23_left := by decide +kernel

private def box27121_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_14_gram23_run0 0 0 4 7 (-151832031012728) true).map Grid.toRows)
private def box27121_14_gram23_right : Option (Grid 12) := box27121_14_gram23_rightRows.map Grid.ofRows
private theorem box27121_14_gram23_right_eq : splitChild? row27121Orientation.signs box27121_14_gram23_run0 0 0 4 7 (-151832031012728) true = box27121_14_gram23_right := by decide +kernel

private def box27121_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_14_gram23_left.bind (run row27121Orientation.signs 4 0x70a4a074a0737340))).map Grid.toRows)
private def box27121_14_gram24_run0 : Option (Grid 12) := box27121_14_gram24_run0Rows.map Grid.ofRows
private theorem box27121_14_gram24_run0_eq : (box27121_14_gram23_left.bind (run row27121Orientation.signs 4 0x70a4a074a0737340)) = box27121_14_gram24_run0 := by decide +kernel

private theorem box27121_14_gram24_run : box27121_14_gram23_left.bind (run row27121Orientation.signs 4 0x70a4a074a0737340) = box27121_14_gram24_run0 :=
  box27121_14_gram24_run0_eq

def box27121_14_gram24 : Tree 12 := .close 4 0x70a4a074a0737340
private theorem box27121_14_gram24_checked : box27121_14_gram24.checkToFrom row27121Orientation.signs (fun _ => false) box27121_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box27121_14_gram24_run (by decide +kernel)

private def box27121_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_14_gram23_right.bind (run row27121Orientation.signs 2 0x70424270))).map Grid.toRows)
private def box27121_14_gram25_run0 : Option (Grid 12) := box27121_14_gram25_run0Rows.map Grid.ofRows
private theorem box27121_14_gram25_run0_eq : (box27121_14_gram23_right.bind (run row27121Orientation.signs 2 0x70424270)) = box27121_14_gram25_run0 := by decide +kernel

private theorem box27121_14_gram25_run : box27121_14_gram23_right.bind (run row27121Orientation.signs 2 0x70424270) = box27121_14_gram25_run0 :=
  box27121_14_gram25_run0_eq

def box27121_14_gram25 : Tree 12 := .close 2 0x70424270
private theorem box27121_14_gram25_checked : box27121_14_gram25.checkToFrom row27121Orientation.signs (fun _ => false) box27121_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box27121_14_gram25_run (by decide +kernel)

def box27121_14_gram23 : Tree 12 := .split 4 0x4231213042973270 4 7 (-151832031012728) box27121_14_gram24 box27121_14_gram25
private theorem box27121_14_gram23_checked : box27121_14_gram23.checkToFrom row27121Orientation.signs (fun _ => false) box27121_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box27121_14_gram23_run box27121_14_gram23_left_eq box27121_14_gram23_right_eq box27121_14_gram24_checked box27121_14_gram25_checked

private def box27121_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_14_gram22_right.bind (run row27121Orientation.signs 32 0x214021304210321042972187829671a4a132928186403240a1408296604242318270864071302130429792758473a27382735273a0738073a072607232707320))).map Grid.toRows)
private def box27121_14_gram26_run0 : Option (Grid 12) := box27121_14_gram26_run0Rows.map Grid.ofRows
private theorem box27121_14_gram26_run0_eq : (box27121_14_gram22_right.bind (run row27121Orientation.signs 32 0x214021304210321042972187829671a4a132928186403240a1408296604242318270864071302130429792758473a27382735273a0738073a072607232707320)) = box27121_14_gram26_run0 := by decide +kernel

private theorem box27121_14_gram26_run : box27121_14_gram22_right.bind (run row27121Orientation.signs 32 0x214021304210321042972187829671a4a132928186403240a1408296604242318270864071302130429792758473a27382735273a0738073a072607232707320) = box27121_14_gram26_run0 :=
  box27121_14_gram26_run0_eq

def box27121_14_gram26 : Tree 12 := .close 32 0x214021304210321042972187829671a4a132928186403240a1408296604242318270864071302130429792758473a27382735273a0738073a072607232707320
private theorem box27121_14_gram26_checked : box27121_14_gram26.checkToFrom row27121Orientation.signs (fun _ => false) box27121_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box27121_14_gram26_run (by decide +kernel)

def box27121_14_gram22 : Tree 12 := .split 1 0x84a7 0 7 (139944647107689) box27121_14_gram23 box27121_14_gram26
private theorem box27121_14_gram22_checked : box27121_14_gram22.checkToFrom row27121Orientation.signs (fun _ => false) box27121_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box27121_14_gram22_run box27121_14_gram22_left_eq box27121_14_gram22_right_eq box27121_14_gram23_checked box27121_14_gram26_checked

def box27121_14_gram18 : Tree 12 := .split 0 0x0 4 7 (-170997827922654) box27121_14_gram19 box27121_14_gram22
private theorem box27121_14_gram18_checked : box27121_14_gram18.checkToFrom row27121Orientation.signs (fun _ => false) box27121_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box27121_14_gram18_run box27121_14_gram18_left_eq box27121_14_gram18_right_eq box27121_14_gram19_checked box27121_14_gram22_checked

private def box27121_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_14_gram17_right.bind (run row27121Orientation.signs 5 0x732032a7a27332707320))).map Grid.toRows)
private def box27121_14_gram27_run0 : Option (Grid 12) := box27121_14_gram27_run0Rows.map Grid.ofRows
private theorem box27121_14_gram27_run0_eq : (box27121_14_gram17_right.bind (run row27121Orientation.signs 5 0x732032a7a27332707320)) = box27121_14_gram27_run0 := by decide +kernel

private theorem box27121_14_gram27_run : box27121_14_gram17_right.bind (run row27121Orientation.signs 5 0x732032a7a27332707320) = box27121_14_gram27_run0 :=
  box27121_14_gram27_run0_eq

def box27121_14_gram27 : Tree 12 := .close 5 0x732032a7a27332707320
private theorem box27121_14_gram27_checked : box27121_14_gram27.checkToFrom row27121Orientation.signs (fun _ => false) box27121_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box27121_14_gram27_run (by decide +kernel)

def box27121_14_gram17 : Tree 12 := .split 0 0x0 0 7 (160835402214771) box27121_14_gram18 box27121_14_gram27
private theorem box27121_14_gram17_checked : box27121_14_gram17.checkToFrom row27121Orientation.signs (fun _ => false) box27121_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box27121_14_gram17_run box27121_14_gram17_left_eq box27121_14_gram17_right_eq box27121_14_gram18_checked box27121_14_gram27_checked

private def box27121_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_14_gram16_right.bind (run row27121Orientation.signs 19 0x40323241423121402130321042a7a29792a642a621b4a64242a7a29792a6b1a5a695a195a974))).map Grid.toRows)
private def box27121_14_gram28_run0 : Option (Grid 12) := box27121_14_gram28_run0Rows.map Grid.ofRows
private theorem box27121_14_gram28_run0_eq : (box27121_14_gram16_right.bind (run row27121Orientation.signs 19 0x40323241423121402130321042a7a29792a642a621b4a64242a7a29792a6b1a5a695a195a974)) = box27121_14_gram28_run0 := by decide +kernel

private theorem box27121_14_gram28_run : box27121_14_gram16_right.bind (run row27121Orientation.signs 19 0x40323241423121402130321042a7a29792a642a621b4a64242a7a29792a6b1a5a695a195a974) = box27121_14_gram28_run0 :=
  box27121_14_gram28_run0_eq

def box27121_14_gram28 : Tree 12 := .close 19 0x40323241423121402130321042a7a29792a642a621b4a64242a7a29792a6b1a5a695a195a974
private theorem box27121_14_gram28_checked : box27121_14_gram28.checkToFrom row27121Orientation.signs (fun _ => false) box27121_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box27121_14_gram28_run (by decide +kernel)

def box27121_14_gram16 : Tree 12 := .split 11 0xb5732130b7a8b3a873a8a873327073a8a87373a87320 4 7 (-132666234102801) box27121_14_gram17 box27121_14_gram28
private theorem box27121_14_gram16_checked : box27121_14_gram16.checkToFrom row27121Orientation.signs (fun _ => false) box27121_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27121_14_gram16_run box27121_14_gram16_left_eq box27121_14_gram16_right_eq box27121_14_gram17_checked box27121_14_gram28_checked

def box27121_14_gram0 : Tree 12 := .split 8 0x42b674959275b16454a3b043a0439041 0 7 (119053892000608) box27121_14_gram1 box27121_14_gram16
private theorem box27121_14_gram0_checked : box27121_14_gram0.checkToFrom row27121Orientation.signs (fun _ => false) box27121_14_start = true :=
  Tree.checkToFrom_split_eq box27121_14_gram0_run box27121_14_gram0_left_eq box27121_14_gram0_right_eq box27121_14_gram1_checked box27121_14_gram16_checked

def box27121_14 : CoherenceTree 12 := .box box27121_14_gram0

theorem box27121_14_checked : box27121_14.withAngles row27121Pattern row27121Orientation.signs row27121Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27121Pattern) (s := row27121Orientation.signs) (cuts := row27121Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27121_14_gram0)
    box27121_14_start_eq box27121_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
