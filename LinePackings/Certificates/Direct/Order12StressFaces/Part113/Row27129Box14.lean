module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27129 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27129_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27129Pattern row27129Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27129_14_start : Option (Grid 12) := box27129_14_startRows.map Grid.ofRows
private theorem box27129_14_start_eq : (some (angleStart row27129Pattern row27129Cuts (208959985835573, 209329421742506))) = box27129_14_start := by decide +kernel

private def box27129_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_14_start.bind (run row27129Orientation.signs 7 0x649554a350a3a043549190419031))).map Grid.toRows)
private def box27129_14_gram0_run0 : Option (Grid 12) := box27129_14_gram0_run0Rows.map Grid.ofRows
private theorem box27129_14_gram0_run0_eq : (box27129_14_start.bind (run row27129Orientation.signs 7 0x649554a350a3a043549190419031)) = box27129_14_gram0_run0 := by decide +kernel

private theorem box27129_14_gram0_run : box27129_14_start.bind (run row27129Orientation.signs 7 0x649554a350a3a043549190419031) = box27129_14_gram0_run0 :=
  box27129_14_gram0_run0_eq

private def box27129_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram0_run0 0 0 0 6 (119053892000608) false).map Grid.toRows)
private def box27129_14_gram0_left : Option (Grid 12) := box27129_14_gram0_leftRows.map Grid.ofRows
private theorem box27129_14_gram0_left_eq : splitChild? row27129Orientation.signs box27129_14_gram0_run0 0 0 0 6 (119053892000608) false = box27129_14_gram0_left := by decide +kernel

private def box27129_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram0_run0 0 0 0 6 (119053892000608) true).map Grid.toRows)
private def box27129_14_gram0_right : Option (Grid 12) := box27129_14_gram0_rightRows.map Grid.ofRows
private theorem box27129_14_gram0_right_eq : splitChild? row27129Orientation.signs box27129_14_gram0_run0 0 0 0 6 (119053892000608) true = box27129_14_gram0_right := by decide +kernel

private theorem box27129_14_gram1_run : box27129_14_gram0_left.bind (run row27129Orientation.signs 0 0x0) = box27129_14_gram0_left :=
  run_from_zero row27129Orientation.signs 0 box27129_14_gram0_left

private def box27129_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram0_left 0 0 4 6 (-132666234102801) false).map Grid.toRows)
private def box27129_14_gram1_left : Option (Grid 12) := box27129_14_gram1_leftRows.map Grid.ofRows
private theorem box27129_14_gram1_left_eq : splitChild? row27129Orientation.signs box27129_14_gram0_left 0 0 4 6 (-132666234102801) false = box27129_14_gram1_left := by decide +kernel

private def box27129_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram0_left 0 0 4 6 (-132666234102801) true).map Grid.toRows)
private def box27129_14_gram1_right : Option (Grid 12) := box27129_14_gram1_rightRows.map Grid.ofRows
private theorem box27129_14_gram1_right_eq : splitChild? row27129Orientation.signs box27129_14_gram0_left 0 0 4 6 (-132666234102801) true = box27129_14_gram1_right := by decide +kernel

private theorem box27129_14_gram2_run : box27129_14_gram1_left.bind (run row27129Orientation.signs 0 0x0) = box27129_14_gram1_left :=
  run_from_zero row27129Orientation.signs 0 box27129_14_gram1_left

private def box27129_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram1_left 0 0 0 6 (73916127129659) false).map Grid.toRows)
private def box27129_14_gram2_left : Option (Grid 12) := box27129_14_gram2_leftRows.map Grid.ofRows
private theorem box27129_14_gram2_left_eq : splitChild? row27129Orientation.signs box27129_14_gram1_left 0 0 0 6 (73916127129659) false = box27129_14_gram2_left := by decide +kernel

private def box27129_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram1_left 0 0 0 6 (73916127129659) true).map Grid.toRows)
private def box27129_14_gram2_right : Option (Grid 12) := box27129_14_gram2_rightRows.map Grid.ofRows
private theorem box27129_14_gram2_right_eq : splitChild? row27129Orientation.signs box27129_14_gram1_left 0 0 0 6 (73916127129659) true = box27129_14_gram2_right := by decide +kernel

private theorem box27129_14_gram3_run : box27129_14_gram2_left.bind (run row27129Orientation.signs 0 0x0) = box27129_14_gram2_left :=
  run_from_zero row27129Orientation.signs 0 box27129_14_gram2_left

private def box27129_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram2_left 0 0 4 6 (-170997827922654) false).map Grid.toRows)
private def box27129_14_gram3_left : Option (Grid 12) := box27129_14_gram3_leftRows.map Grid.ofRows
private theorem box27129_14_gram3_left_eq : splitChild? row27129Orientation.signs box27129_14_gram2_left 0 0 4 6 (-170997827922654) false = box27129_14_gram3_left := by decide +kernel

private def box27129_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram2_left 0 0 4 6 (-170997827922654) true).map Grid.toRows)
private def box27129_14_gram3_right : Option (Grid 12) := box27129_14_gram3_rightRows.map Grid.ofRows
private theorem box27129_14_gram3_right_eq : splitChild? row27129Orientation.signs box27129_14_gram2_left 0 0 4 6 (-170997827922654) true = box27129_14_gram3_right := by decide +kernel

private def box27129_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_14_gram3_left.bind (run row27129Orientation.signs 7 0x409690a460a4a094a964a0649064))).map Grid.toRows)
private def box27129_14_gram4_run0 : Option (Grid 12) := box27129_14_gram4_run0Rows.map Grid.ofRows
private theorem box27129_14_gram4_run0_eq : (box27129_14_gram3_left.bind (run row27129Orientation.signs 7 0x409690a460a4a094a964a0649064)) = box27129_14_gram4_run0 := by decide +kernel

private theorem box27129_14_gram4_run : box27129_14_gram3_left.bind (run row27129Orientation.signs 7 0x409690a460a4a094a964a0649064) = box27129_14_gram4_run0 :=
  box27129_14_gram4_run0_eq

def box27129_14_gram4 : Tree 12 := .close 7 0x409690a460a4a094a964a0649064
private theorem box27129_14_gram4_checked : box27129_14_gram4.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box27129_14_gram4_run (by decide +kernel)

private def box27129_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_14_gram3_right.bind (run row27129Orientation.signs 3 0xa096a964a064))).map Grid.toRows)
private def box27129_14_gram5_run0 : Option (Grid 12) := box27129_14_gram5_run0Rows.map Grid.ofRows
private theorem box27129_14_gram5_run0_eq : (box27129_14_gram3_right.bind (run row27129Orientation.signs 3 0xa096a964a064)) = box27129_14_gram5_run0 := by decide +kernel

private theorem box27129_14_gram5_run : box27129_14_gram3_right.bind (run row27129Orientation.signs 3 0xa096a964a064) = box27129_14_gram5_run0 :=
  box27129_14_gram5_run0_eq

def box27129_14_gram5 : Tree 12 := .close 3 0xa096a964a064
private theorem box27129_14_gram5_checked : box27129_14_gram5.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box27129_14_gram5_run (by decide +kernel)

def box27129_14_gram3 : Tree 12 := .split 0 0x0 4 6 (-170997827922654) box27129_14_gram4 box27129_14_gram5
private theorem box27129_14_gram3_checked : box27129_14_gram3.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box27129_14_gram3_run box27129_14_gram3_left_eq box27129_14_gram3_right_eq box27129_14_gram4_checked box27129_14_gram5_checked

private theorem box27129_14_gram6_run : box27129_14_gram2_right.bind (run row27129Orientation.signs 0 0x0) = box27129_14_gram2_right :=
  run_from_zero row27129Orientation.signs 0 box27129_14_gram2_right

private def box27129_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram2_right 0 0 4 6 (-170997827922654) false).map Grid.toRows)
private def box27129_14_gram6_left : Option (Grid 12) := box27129_14_gram6_leftRows.map Grid.ofRows
private theorem box27129_14_gram6_left_eq : splitChild? row27129Orientation.signs box27129_14_gram2_right 0 0 4 6 (-170997827922654) false = box27129_14_gram6_left := by decide +kernel

private def box27129_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram2_right 0 0 4 6 (-170997827922654) true).map Grid.toRows)
private def box27129_14_gram6_right : Option (Grid 12) := box27129_14_gram6_rightRows.map Grid.ofRows
private theorem box27129_14_gram6_right_eq : splitChild? row27129Orientation.signs box27129_14_gram2_right 0 0 4 6 (-170997827922654) true = box27129_14_gram6_right := by decide +kernel

private theorem box27129_14_gram7_run : box27129_14_gram6_left.bind (run row27129Orientation.signs 0 0x0) = box27129_14_gram6_left :=
  run_from_zero row27129Orientation.signs 0 box27129_14_gram6_left

private def box27129_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram6_left 0 0 0 6 (96485009565133) false).map Grid.toRows)
private def box27129_14_gram7_left : Option (Grid 12) := box27129_14_gram7_leftRows.map Grid.ofRows
private theorem box27129_14_gram7_left_eq : splitChild? row27129Orientation.signs box27129_14_gram6_left 0 0 0 6 (96485009565133) false = box27129_14_gram7_left := by decide +kernel

private def box27129_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram6_left 0 0 0 6 (96485009565133) true).map Grid.toRows)
private def box27129_14_gram7_right : Option (Grid 12) := box27129_14_gram7_rightRows.map Grid.ofRows
private theorem box27129_14_gram7_right_eq : splitChild? row27129Orientation.signs box27129_14_gram6_left 0 0 0 6 (96485009565133) true = box27129_14_gram7_right := by decide +kernel

private theorem box27129_14_gram8_run : box27129_14_gram7_left.bind (run row27129Orientation.signs 0 0x0) = box27129_14_gram7_left :=
  run_from_zero row27129Orientation.signs 0 box27129_14_gram7_left

private def box27129_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram7_left 0 0 4 6 (-190163624832580) false).map Grid.toRows)
private def box27129_14_gram8_left : Option (Grid 12) := box27129_14_gram8_leftRows.map Grid.ofRows
private theorem box27129_14_gram8_left_eq : splitChild? row27129Orientation.signs box27129_14_gram7_left 0 0 4 6 (-190163624832580) false = box27129_14_gram8_left := by decide +kernel

private def box27129_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram7_left 0 0 4 6 (-190163624832580) true).map Grid.toRows)
private def box27129_14_gram8_right : Option (Grid 12) := box27129_14_gram8_rightRows.map Grid.ofRows
private theorem box27129_14_gram8_right_eq : splitChild? row27129Orientation.signs box27129_14_gram7_left 0 0 4 6 (-190163624832580) true = box27129_14_gram8_right := by decide +kernel

private def box27129_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_14_gram8_left.bind (run row27129Orientation.signs 4 0xa094a964a0649064))).map Grid.toRows)
private def box27129_14_gram9_run0 : Option (Grid 12) := box27129_14_gram9_run0Rows.map Grid.ofRows
private theorem box27129_14_gram9_run0_eq : (box27129_14_gram8_left.bind (run row27129Orientation.signs 4 0xa094a964a0649064)) = box27129_14_gram9_run0 := by decide +kernel

private theorem box27129_14_gram9_run : box27129_14_gram8_left.bind (run row27129Orientation.signs 4 0xa094a964a0649064) = box27129_14_gram9_run0 :=
  box27129_14_gram9_run0_eq

def box27129_14_gram9 : Tree 12 := .close 4 0xa094a964a0649064
private theorem box27129_14_gram9_checked : box27129_14_gram9.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box27129_14_gram9_run (by decide +kernel)

private def box27129_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_14_gram8_right.bind (run row27129Orientation.signs 4 0xa094a964a0649064))).map Grid.toRows)
private def box27129_14_gram10_run0 : Option (Grid 12) := box27129_14_gram10_run0Rows.map Grid.ofRows
private theorem box27129_14_gram10_run0_eq : (box27129_14_gram8_right.bind (run row27129Orientation.signs 4 0xa094a964a0649064)) = box27129_14_gram10_run0 := by decide +kernel

private theorem box27129_14_gram10_run : box27129_14_gram8_right.bind (run row27129Orientation.signs 4 0xa094a964a0649064) = box27129_14_gram10_run0 :=
  box27129_14_gram10_run0_eq

def box27129_14_gram10 : Tree 12 := .close 4 0xa094a964a0649064
private theorem box27129_14_gram10_checked : box27129_14_gram10.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box27129_14_gram10_run (by decide +kernel)

def box27129_14_gram8 : Tree 12 := .split 0 0x0 4 6 (-190163624832580) box27129_14_gram9 box27129_14_gram10
private theorem box27129_14_gram8_checked : box27129_14_gram8.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box27129_14_gram8_run box27129_14_gram8_left_eq box27129_14_gram8_right_eq box27129_14_gram9_checked box27129_14_gram10_checked

private def box27129_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_14_gram7_right.bind (run row27129Orientation.signs 3 0x906161406120))).map Grid.toRows)
private def box27129_14_gram11_run0 : Option (Grid 12) := box27129_14_gram11_run0Rows.map Grid.ofRows
private theorem box27129_14_gram11_run0_eq : (box27129_14_gram7_right.bind (run row27129Orientation.signs 3 0x906161406120)) = box27129_14_gram11_run0 := by decide +kernel

private theorem box27129_14_gram11_run : box27129_14_gram7_right.bind (run row27129Orientation.signs 3 0x906161406120) = box27129_14_gram11_run0 :=
  box27129_14_gram11_run0_eq

private def box27129_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram11_run0 0 0 4 6 (-190163624832580) false).map Grid.toRows)
private def box27129_14_gram11_left : Option (Grid 12) := box27129_14_gram11_leftRows.map Grid.ofRows
private theorem box27129_14_gram11_left_eq : splitChild? row27129Orientation.signs box27129_14_gram11_run0 0 0 4 6 (-190163624832580) false = box27129_14_gram11_left := by decide +kernel

private def box27129_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram11_run0 0 0 4 6 (-190163624832580) true).map Grid.toRows)
private def box27129_14_gram11_right : Option (Grid 12) := box27129_14_gram11_rightRows.map Grid.ofRows
private theorem box27129_14_gram11_right_eq : splitChild? row27129Orientation.signs box27129_14_gram11_run0 0 0 4 6 (-190163624832580) true = box27129_14_gram11_right := by decide +kernel

private def box27129_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_14_gram11_left.bind (run row27129Orientation.signs 6 0x321042a6a194a96421606140))).map Grid.toRows)
private def box27129_14_gram12_run0 : Option (Grid 12) := box27129_14_gram12_run0Rows.map Grid.ofRows
private theorem box27129_14_gram12_run0_eq : (box27129_14_gram11_left.bind (run row27129Orientation.signs 6 0x321042a6a194a96421606140)) = box27129_14_gram12_run0 := by decide +kernel

private theorem box27129_14_gram12_run : box27129_14_gram11_left.bind (run row27129Orientation.signs 6 0x321042a6a194a96421606140) = box27129_14_gram12_run0 :=
  box27129_14_gram12_run0_eq

private def box27129_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram12_run0 0 0 0 6 (107769450782870) false).map Grid.toRows)
private def box27129_14_gram12_left : Option (Grid 12) := box27129_14_gram12_leftRows.map Grid.ofRows
private theorem box27129_14_gram12_left_eq : splitChild? row27129Orientation.signs box27129_14_gram12_run0 0 0 0 6 (107769450782870) false = box27129_14_gram12_left := by decide +kernel

private def box27129_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram12_run0 0 0 0 6 (107769450782870) true).map Grid.toRows)
private def box27129_14_gram12_right : Option (Grid 12) := box27129_14_gram12_rightRows.map Grid.ofRows
private theorem box27129_14_gram12_right_eq : splitChild? row27129Orientation.signs box27129_14_gram12_run0 0 0 0 6 (107769450782870) true = box27129_14_gram12_right := by decide +kernel

private def box27129_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_14_gram12_left.bind (run row27129Orientation.signs 5 0x90649061904191606140))).map Grid.toRows)
private def box27129_14_gram13_run0 : Option (Grid 12) := box27129_14_gram13_run0Rows.map Grid.ofRows
private theorem box27129_14_gram13_run0_eq : (box27129_14_gram12_left.bind (run row27129Orientation.signs 5 0x90649061904191606140)) = box27129_14_gram13_run0 := by decide +kernel

private theorem box27129_14_gram13_run : box27129_14_gram12_left.bind (run row27129Orientation.signs 5 0x90649061904191606140) = box27129_14_gram13_run0 :=
  box27129_14_gram13_run0_eq

def box27129_14_gram13 : Tree 12 := .close 5 0x90649061904191606140
private theorem box27129_14_gram13_checked : box27129_14_gram13.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box27129_14_gram13_run (by decide +kernel)

private def box27129_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_14_gram12_right.bind (run row27129Orientation.signs 20 0x4032426032404230321042a63241a260214042a6a296a053a062a291926150614231216061406120))).map Grid.toRows)
private def box27129_14_gram14_run0 : Option (Grid 12) := box27129_14_gram14_run0Rows.map Grid.ofRows
private theorem box27129_14_gram14_run0_eq : (box27129_14_gram12_right.bind (run row27129Orientation.signs 20 0x4032426032404230321042a63241a260214042a6a296a053a062a291926150614231216061406120)) = box27129_14_gram14_run0 := by decide +kernel

private theorem box27129_14_gram14_run : box27129_14_gram12_right.bind (run row27129Orientation.signs 20 0x4032426032404230321042a63241a260214042a6a296a053a062a291926150614231216061406120) = box27129_14_gram14_run0 :=
  box27129_14_gram14_run0_eq

def box27129_14_gram14 : Tree 12 := .close 20 0x4032426032404230321042a63241a260214042a6a296a053a062a291926150614231216061406120
private theorem box27129_14_gram14_checked : box27129_14_gram14.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box27129_14_gram14_run (by decide +kernel)

def box27129_14_gram12 : Tree 12 := .split 6 0x321042a6a194a96421606140 0 6 (107769450782870) box27129_14_gram13 box27129_14_gram14
private theorem box27129_14_gram12_checked : box27129_14_gram12.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box27129_14_gram12_run box27129_14_gram12_left_eq box27129_14_gram12_right_eq box27129_14_gram13_checked box27129_14_gram14_checked

private def box27129_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_14_gram11_right.bind (run row27129Orientation.signs 2 0x60949064))).map Grid.toRows)
private def box27129_14_gram15_run0 : Option (Grid 12) := box27129_14_gram15_run0Rows.map Grid.ofRows
private theorem box27129_14_gram15_run0_eq : (box27129_14_gram11_right.bind (run row27129Orientation.signs 2 0x60949064)) = box27129_14_gram15_run0 := by decide +kernel

private theorem box27129_14_gram15_run : box27129_14_gram11_right.bind (run row27129Orientation.signs 2 0x60949064) = box27129_14_gram15_run0 :=
  box27129_14_gram15_run0_eq

def box27129_14_gram15 : Tree 12 := .close 2 0x60949064
private theorem box27129_14_gram15_checked : box27129_14_gram15.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box27129_14_gram15_run (by decide +kernel)

def box27129_14_gram11 : Tree 12 := .split 3 0x906161406120 4 6 (-190163624832580) box27129_14_gram12 box27129_14_gram15
private theorem box27129_14_gram11_checked : box27129_14_gram11.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box27129_14_gram11_run box27129_14_gram11_left_eq box27129_14_gram11_right_eq box27129_14_gram12_checked box27129_14_gram15_checked

def box27129_14_gram7 : Tree 12 := .split 0 0x0 0 6 (96485009565133) box27129_14_gram8 box27129_14_gram11
private theorem box27129_14_gram7_checked : box27129_14_gram7.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box27129_14_gram7_run box27129_14_gram7_left_eq box27129_14_gram7_right_eq box27129_14_gram8_checked box27129_14_gram11_checked

private def box27129_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_14_gram6_right.bind (run row27129Orientation.signs 10 0x60949064649090a690a460a4a96464a0a096a964))).map Grid.toRows)
private def box27129_14_gram16_run0 : Option (Grid 12) := box27129_14_gram16_run0Rows.map Grid.ofRows
private theorem box27129_14_gram16_run0_eq : (box27129_14_gram6_right.bind (run row27129Orientation.signs 10 0x60949064649090a690a460a4a96464a0a096a964)) = box27129_14_gram16_run0 := by decide +kernel

private theorem box27129_14_gram16_run : box27129_14_gram6_right.bind (run row27129Orientation.signs 10 0x60949064649090a690a460a4a96464a0a096a964) = box27129_14_gram16_run0 :=
  box27129_14_gram16_run0_eq

def box27129_14_gram16 : Tree 12 := .close 10 0x60949064649090a690a460a4a96464a0a096a964
private theorem box27129_14_gram16_checked : box27129_14_gram16.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box27129_14_gram16_run (by decide +kernel)

def box27129_14_gram6 : Tree 12 := .split 0 0x0 4 6 (-170997827922654) box27129_14_gram7 box27129_14_gram16
private theorem box27129_14_gram6_checked : box27129_14_gram6.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27129_14_gram6_run box27129_14_gram6_left_eq box27129_14_gram6_right_eq box27129_14_gram7_checked box27129_14_gram16_checked

def box27129_14_gram2 : Tree 12 := .split 0 0x0 0 6 (73916127129659) box27129_14_gram3 box27129_14_gram6
private theorem box27129_14_gram2_checked : box27129_14_gram2.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27129_14_gram2_run box27129_14_gram2_left_eq box27129_14_gram2_right_eq box27129_14_gram3_checked box27129_14_gram6_checked

private def box27129_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_14_gram1_right.bind (run row27129Orientation.signs 10 0x654054105064504164a054105496a096a9645064))).map Grid.toRows)
private def box27129_14_gram17_run0 : Option (Grid 12) := box27129_14_gram17_run0Rows.map Grid.ofRows
private theorem box27129_14_gram17_run0_eq : (box27129_14_gram1_right.bind (run row27129Orientation.signs 10 0x654054105064504164a054105496a096a9645064)) = box27129_14_gram17_run0 := by decide +kernel

private theorem box27129_14_gram17_run : box27129_14_gram1_right.bind (run row27129Orientation.signs 10 0x654054105064504164a054105496a096a9645064) = box27129_14_gram17_run0 :=
  box27129_14_gram17_run0_eq

def box27129_14_gram17 : Tree 12 := .close 10 0x654054105064504164a054105496a096a9645064
private theorem box27129_14_gram17_checked : box27129_14_gram17.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box27129_14_gram17_run (by decide +kernel)

def box27129_14_gram1 : Tree 12 := .split 0 0x0 4 6 (-132666234102801) box27129_14_gram2 box27129_14_gram17
private theorem box27129_14_gram1_checked : box27129_14_gram1.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27129_14_gram1_run box27129_14_gram1_left_eq box27129_14_gram1_right_eq box27129_14_gram2_checked box27129_14_gram17_checked

private def box27129_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_14_gram0_right.bind (run row27129Orientation.signs 10 0x6195956150616195956161959561619590626120))).map Grid.toRows)
private def box27129_14_gram18_run0 : Option (Grid 12) := box27129_14_gram18_run0Rows.map Grid.ofRows
private theorem box27129_14_gram18_run0_eq : (box27129_14_gram0_right.bind (run row27129Orientation.signs 10 0x6195956150616195956161959561619590626120)) = box27129_14_gram18_run0 := by decide +kernel

private theorem box27129_14_gram18_run : box27129_14_gram0_right.bind (run row27129Orientation.signs 10 0x6195956150616195956161959561619590626120) = box27129_14_gram18_run0 :=
  box27129_14_gram18_run0_eq

private def box27129_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram18_run0 0 0 4 6 (-132666234102801) false).map Grid.toRows)
private def box27129_14_gram18_left : Option (Grid 12) := box27129_14_gram18_leftRows.map Grid.ofRows
private theorem box27129_14_gram18_left_eq : splitChild? row27129Orientation.signs box27129_14_gram18_run0 0 0 4 6 (-132666234102801) false = box27129_14_gram18_left := by decide +kernel

private def box27129_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram18_run0 0 0 4 6 (-132666234102801) true).map Grid.toRows)
private def box27129_14_gram18_right : Option (Grid 12) := box27129_14_gram18_rightRows.map Grid.ofRows
private theorem box27129_14_gram18_right_eq : splitChild? row27129Orientation.signs box27129_14_gram18_run0 0 0 4 6 (-132666234102801) true = box27129_14_gram18_right := by decide +kernel

private theorem box27129_14_gram19_run : box27129_14_gram18_left.bind (run row27129Orientation.signs 0 0x0) = box27129_14_gram18_left :=
  run_from_zero row27129Orientation.signs 0 box27129_14_gram18_left

private def box27129_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram18_left 0 0 0 6 (164191656871557) false).map Grid.toRows)
private def box27129_14_gram19_left : Option (Grid 12) := box27129_14_gram19_leftRows.map Grid.ofRows
private theorem box27129_14_gram19_left_eq : splitChild? row27129Orientation.signs box27129_14_gram18_left 0 0 0 6 (164191656871557) false = box27129_14_gram19_left := by decide +kernel

private def box27129_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram18_left 0 0 0 6 (164191656871557) true).map Grid.toRows)
private def box27129_14_gram19_right : Option (Grid 12) := box27129_14_gram19_rightRows.map Grid.ofRows
private theorem box27129_14_gram19_right_eq : splitChild? row27129Orientation.signs box27129_14_gram18_left 0 0 0 6 (164191656871557) true = box27129_14_gram19_right := by decide +kernel

private def box27129_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_14_gram19_left.bind (run row27129Orientation.signs 2 0x32102160))).map Grid.toRows)
private def box27129_14_gram20_run0 : Option (Grid 12) := box27129_14_gram20_run0Rows.map Grid.ofRows
private theorem box27129_14_gram20_run0_eq : (box27129_14_gram19_left.bind (run row27129Orientation.signs 2 0x32102160)) = box27129_14_gram20_run0 := by decide +kernel

private theorem box27129_14_gram20_run : box27129_14_gram19_left.bind (run row27129Orientation.signs 2 0x32102160) = box27129_14_gram20_run0 :=
  box27129_14_gram20_run0_eq

private def box27129_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram20_run0 0 0 4 6 (-170997827922654) false).map Grid.toRows)
private def box27129_14_gram20_left : Option (Grid 12) := box27129_14_gram20_leftRows.map Grid.ofRows
private theorem box27129_14_gram20_left_eq : splitChild? row27129Orientation.signs box27129_14_gram20_run0 0 0 4 6 (-170997827922654) false = box27129_14_gram20_left := by decide +kernel

private def box27129_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram20_run0 0 0 4 6 (-170997827922654) true).map Grid.toRows)
private def box27129_14_gram20_right : Option (Grid 12) := box27129_14_gram20_rightRows.map Grid.ofRows
private theorem box27129_14_gram20_right_eq : splitChild? row27129Orientation.signs box27129_14_gram20_run0 0 0 4 6 (-170997827922654) true = box27129_14_gram20_right := by decide +kernel

private def box27129_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_14_gram20_left.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_14_gram21_run0 : Option (Grid 12) := box27129_14_gram21_run0Rows.map Grid.ofRows
private theorem box27129_14_gram21_run0_eq : (box27129_14_gram20_left.bind (run row27129Orientation.signs 1 0xa964)) = box27129_14_gram21_run0 := by decide +kernel

private theorem box27129_14_gram21_run : box27129_14_gram20_left.bind (run row27129Orientation.signs 1 0xa964) = box27129_14_gram21_run0 :=
  box27129_14_gram21_run0_eq

private def box27129_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram21_run0 0 0 0 6 (141622774436082) false).map Grid.toRows)
private def box27129_14_gram21_left : Option (Grid 12) := box27129_14_gram21_leftRows.map Grid.ofRows
private theorem box27129_14_gram21_left_eq : splitChild? row27129Orientation.signs box27129_14_gram21_run0 0 0 0 6 (141622774436082) false = box27129_14_gram21_left := by decide +kernel

private def box27129_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram21_run0 0 0 0 6 (141622774436082) true).map Grid.toRows)
private def box27129_14_gram21_right : Option (Grid 12) := box27129_14_gram21_rightRows.map Grid.ofRows
private theorem box27129_14_gram21_right_eq : splitChild? row27129Orientation.signs box27129_14_gram21_run0 0 0 0 6 (141622774436082) true = box27129_14_gram21_right := by decide +kernel

private def box27129_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_14_gram21_left.bind (run row27129Orientation.signs 32 0x3120324042a63294a253926152614231932121405210321042a65041423154a0a290214042a6a062a290a0624231321042a6a296a05392619061506121606140))).map Grid.toRows)
private def box27129_14_gram22_run0 : Option (Grid 12) := box27129_14_gram22_run0Rows.map Grid.ofRows
private theorem box27129_14_gram22_run0_eq : (box27129_14_gram21_left.bind (run row27129Orientation.signs 32 0x3120324042a63294a253926152614231932121405210321042a65041423154a0a290214042a6a062a290a0624231321042a6a296a05392619061506121606140)) = box27129_14_gram22_run0 := by decide +kernel

private theorem box27129_14_gram22_run : box27129_14_gram21_left.bind (run row27129Orientation.signs 32 0x3120324042a63294a253926152614231932121405210321042a65041423154a0a290214042a6a062a290a0624231321042a6a296a05392619061506121606140) = box27129_14_gram22_run0 :=
  box27129_14_gram22_run0_eq

def box27129_14_gram22 : Tree 12 := .close 32 0x3120324042a63294a253926152614231932121405210321042a65041423154a0a290214042a6a062a290a0624231321042a6a296a05392619061506121606140
private theorem box27129_14_gram22_checked : box27129_14_gram22.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box27129_14_gram22_run (by decide +kernel)

private def box27129_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_14_gram21_right.bind (run row27129Orientation.signs 32 0x2176716576838673736276527352635261527542869186715261635153414231982186217621652176a054a073403240714021404230321082a752a742a671a570a550a43294a053a162a06286915491829192615041423198215490a290219075409340912071209310321042a6a296a196a094a053906270625461926190615061216061406120))).map Grid.toRows)
private def box27129_14_gram23_run0 : Option (Grid 12) := box27129_14_gram23_run0Rows.map Grid.ofRows
private theorem box27129_14_gram23_run0_eq : (box27129_14_gram21_right.bind (run row27129Orientation.signs 32 0x2176716576838673736276527352635261527542869186715261635153414231982186217621652176a054a073403240714021404230321082a752a742a671a570a550a43294a053a162a06286915491829192615041423198215490a290219075409340912071209310321042a6a296a196a094a053906270625461926190615061216061406120)) = box27129_14_gram23_run0 := by decide +kernel

private def box27129_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_14_gram23_run0.bind (run row27129Orientation.signs 32 0x2176716576838673736276527352635261527542869186715261635153414231982186217621652176a054a073403240714021404230321082a752a742a671a570a550a43294a053))).map Grid.toRows)
private def box27129_14_gram23_run32 : Option (Grid 12) := box27129_14_gram23_run32Rows.map Grid.ofRows
private theorem box27129_14_gram23_run32_eq : (box27129_14_gram23_run0.bind (run row27129Orientation.signs 32 0x2176716576838673736276527352635261527542869186715261635153414231982186217621652176a054a073403240714021404230321082a752a742a671a570a550a43294a053)) = box27129_14_gram23_run32 := by decide +kernel

private def box27129_14_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_14_gram23_run32.bind (run row27129Orientation.signs 4 0x2176716576838673))).map Grid.toRows)
private def box27129_14_gram23_run64 : Option (Grid 12) := box27129_14_gram23_run64Rows.map Grid.ofRows
private theorem box27129_14_gram23_run64_eq : (box27129_14_gram23_run32.bind (run row27129Orientation.signs 4 0x2176716576838673)) = box27129_14_gram23_run64 := by decide +kernel

private theorem box27129_14_gram23_run : box27129_14_gram21_right.bind (run row27129Orientation.signs 68 0x2176716576838673736276527352635261527542869186715261635153414231982186217621652176a054a073403240714021404230321082a752a742a671a570a550a43294a053a162a06286915491829192615041423198215490a290219075409340912071209310321042a6a296a196a094a053906270625461926190615061216061406120) = box27129_14_gram23_run64 :=
  run_from_eq row27129Orientation.signs 32 36 0x2176716576838673736276527352635261527542869186715261635153414231982186217621652176a054a073403240714021404230321082a752a742a671a570a550a43294a053a162a06286915491829192615041423198215490a290219075409340912071209310321042a6a296a196a094a053906270625461926190615061216061406120 box27129_14_gram23_run0_eq (run_from_eq row27129Orientation.signs 32 4 0x2176716576838673736276527352635261527542869186715261635153414231982186217621652176a054a073403240714021404230321082a752a742a671a570a550a43294a053 box27129_14_gram23_run32_eq (box27129_14_gram23_run64_eq))

def box27129_14_gram23 : Tree 12 := .close 68 0x2176716576838673736276527352635261527542869186715261635153414231982186217621652176a054a073403240714021404230321082a752a742a671a570a550a43294a053a162a06286915491829192615041423198215490a290219075409340912071209310321042a6a296a196a094a053906270625461926190615061216061406120
private theorem box27129_14_gram23_checked : box27129_14_gram23.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box27129_14_gram23_run (by decide +kernel)

def box27129_14_gram21 : Tree 12 := .split 1 0xa964 0 6 (141622774436082) box27129_14_gram22 box27129_14_gram23
private theorem box27129_14_gram21_checked : box27129_14_gram21.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box27129_14_gram21_run box27129_14_gram21_left_eq box27129_14_gram21_right_eq box27129_14_gram22_checked box27129_14_gram23_checked

private def box27129_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_14_gram20_right.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_14_gram24_run0 : Option (Grid 12) := box27129_14_gram24_run0Rows.map Grid.ofRows
private theorem box27129_14_gram24_run0_eq : (box27129_14_gram20_right.bind (run row27129Orientation.signs 1 0xa964)) = box27129_14_gram24_run0 := by decide +kernel

private theorem box27129_14_gram24_run : box27129_14_gram20_right.bind (run row27129Orientation.signs 1 0xa964) = box27129_14_gram24_run0 :=
  box27129_14_gram24_run0_eq

private def box27129_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram24_run0 0 0 0 6 (141622774436082) false).map Grid.toRows)
private def box27129_14_gram24_left : Option (Grid 12) := box27129_14_gram24_leftRows.map Grid.ofRows
private theorem box27129_14_gram24_left_eq : splitChild? row27129Orientation.signs box27129_14_gram24_run0 0 0 0 6 (141622774436082) false = box27129_14_gram24_left := by decide +kernel

private def box27129_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram24_run0 0 0 0 6 (141622774436082) true).map Grid.toRows)
private def box27129_14_gram24_right : Option (Grid 12) := box27129_14_gram24_rightRows.map Grid.ofRows
private theorem box27129_14_gram24_right_eq : splitChild? row27129Orientation.signs box27129_14_gram24_run0 0 0 0 6 (141622774436082) true = box27129_14_gram24_right := by decide +kernel

private theorem box27129_14_gram25_run : box27129_14_gram24_left.bind (run row27129Orientation.signs 0 0x0) = box27129_14_gram24_left :=
  run_from_zero row27129Orientation.signs 0 box27129_14_gram24_left

private def box27129_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram24_left 0 0 4 6 (-151832031012728) false).map Grid.toRows)
private def box27129_14_gram25_left : Option (Grid 12) := box27129_14_gram25_leftRows.map Grid.ofRows
private theorem box27129_14_gram25_left_eq : splitChild? row27129Orientation.signs box27129_14_gram24_left 0 0 4 6 (-151832031012728) false = box27129_14_gram25_left := by decide +kernel

private def box27129_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram24_left 0 0 4 6 (-151832031012728) true).map Grid.toRows)
private def box27129_14_gram25_right : Option (Grid 12) := box27129_14_gram25_rightRows.map Grid.ofRows
private theorem box27129_14_gram25_right_eq : splitChild? row27129Orientation.signs box27129_14_gram24_left 0 0 4 6 (-151832031012728) true = box27129_14_gram25_right := by decide +kernel

private def box27129_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_14_gram25_left.bind (run row27129Orientation.signs 4 0x6094906490616140))).map Grid.toRows)
private def box27129_14_gram26_run0 : Option (Grid 12) := box27129_14_gram26_run0Rows.map Grid.ofRows
private theorem box27129_14_gram26_run0_eq : (box27129_14_gram25_left.bind (run row27129Orientation.signs 4 0x6094906490616140)) = box27129_14_gram26_run0 := by decide +kernel

private theorem box27129_14_gram26_run : box27129_14_gram25_left.bind (run row27129Orientation.signs 4 0x6094906490616140) = box27129_14_gram26_run0 :=
  box27129_14_gram26_run0_eq

def box27129_14_gram26 : Tree 12 := .close 4 0x6094906490616140
private theorem box27129_14_gram26_checked : box27129_14_gram26.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box27129_14_gram26_run (by decide +kernel)

private def box27129_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_14_gram25_right.bind (run row27129Orientation.signs 4 0x9061904191606140))).map Grid.toRows)
private def box27129_14_gram27_run0 : Option (Grid 12) := box27129_14_gram27_run0Rows.map Grid.ofRows
private theorem box27129_14_gram27_run0_eq : (box27129_14_gram25_right.bind (run row27129Orientation.signs 4 0x9061904191606140)) = box27129_14_gram27_run0 := by decide +kernel

private theorem box27129_14_gram27_run : box27129_14_gram25_right.bind (run row27129Orientation.signs 4 0x9061904191606140) = box27129_14_gram27_run0 :=
  box27129_14_gram27_run0_eq

def box27129_14_gram27 : Tree 12 := .close 4 0x9061904191606140
private theorem box27129_14_gram27_checked : box27129_14_gram27.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box27129_14_gram27_run (by decide +kernel)

def box27129_14_gram25 : Tree 12 := .split 0 0x0 4 6 (-151832031012728) box27129_14_gram26 box27129_14_gram27
private theorem box27129_14_gram25_checked : box27129_14_gram25.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box27129_14_gram25_run box27129_14_gram25_left_eq box27129_14_gram25_right_eq box27129_14_gram26_checked box27129_14_gram27_checked

private def box27129_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_14_gram24_right.bind (run row27129Orientation.signs 17 0x43213240214042a6a294926142312140321042966195956192614231426021606120))).map Grid.toRows)
private def box27129_14_gram28_run0 : Option (Grid 12) := box27129_14_gram28_run0Rows.map Grid.ofRows
private theorem box27129_14_gram28_run0_eq : (box27129_14_gram24_right.bind (run row27129Orientation.signs 17 0x43213240214042a6a294926142312140321042966195956192614231426021606120)) = box27129_14_gram28_run0 := by decide +kernel

private theorem box27129_14_gram28_run : box27129_14_gram24_right.bind (run row27129Orientation.signs 17 0x43213240214042a6a294926142312140321042966195956192614231426021606120) = box27129_14_gram28_run0 :=
  box27129_14_gram28_run0_eq

def box27129_14_gram28 : Tree 12 := .close 17 0x43213240214042a6a294926142312140321042966195956192614231426021606120
private theorem box27129_14_gram28_checked : box27129_14_gram28.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box27129_14_gram28_run (by decide +kernel)

def box27129_14_gram24 : Tree 12 := .split 1 0xa964 0 6 (141622774436082) box27129_14_gram25 box27129_14_gram28
private theorem box27129_14_gram24_checked : box27129_14_gram24.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box27129_14_gram24_run box27129_14_gram24_left_eq box27129_14_gram24_right_eq box27129_14_gram25_checked box27129_14_gram28_checked

def box27129_14_gram20 : Tree 12 := .split 2 0x32102160 4 6 (-170997827922654) box27129_14_gram21 box27129_14_gram24
private theorem box27129_14_gram20_checked : box27129_14_gram20.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box27129_14_gram20_run box27129_14_gram20_left_eq box27129_14_gram20_right_eq box27129_14_gram21_checked box27129_14_gram24_checked

private def box27129_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_14_gram19_right.bind (run row27129Orientation.signs 5 0x61202196926121606120))).map Grid.toRows)
private def box27129_14_gram29_run0 : Option (Grid 12) := box27129_14_gram29_run0Rows.map Grid.ofRows
private theorem box27129_14_gram29_run0_eq : (box27129_14_gram19_right.bind (run row27129Orientation.signs 5 0x61202196926121606120)) = box27129_14_gram29_run0 := by decide +kernel

private theorem box27129_14_gram29_run : box27129_14_gram19_right.bind (run row27129Orientation.signs 5 0x61202196926121606120) = box27129_14_gram29_run0 :=
  box27129_14_gram29_run0_eq

def box27129_14_gram29 : Tree 12 := .close 5 0x61202196926121606120
private theorem box27129_14_gram29_checked : box27129_14_gram29.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box27129_14_gram29_run (by decide +kernel)

def box27129_14_gram19 : Tree 12 := .split 0 0x0 0 6 (164191656871557) box27129_14_gram20 box27129_14_gram29
private theorem box27129_14_gram19_checked : box27129_14_gram19.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box27129_14_gram19_run box27129_14_gram19_left_eq box27129_14_gram19_right_eq box27129_14_gram20_checked box27129_14_gram29_checked

private def box27129_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_14_gram18_right.bind (run row27129Orientation.signs 2 0x76545496))).map Grid.toRows)
private def box27129_14_gram30_run0 : Option (Grid 12) := box27129_14_gram30_run0Rows.map Grid.ofRows
private theorem box27129_14_gram30_run0_eq : (box27129_14_gram18_right.bind (run row27129Orientation.signs 2 0x76545496)) = box27129_14_gram30_run0 := by decide +kernel

private theorem box27129_14_gram30_run : box27129_14_gram18_right.bind (run row27129Orientation.signs 2 0x76545496) = box27129_14_gram30_run0 :=
  box27129_14_gram30_run0_eq

private def box27129_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram30_run0 0 0 0 6 (164191656871557) false).map Grid.toRows)
private def box27129_14_gram30_left : Option (Grid 12) := box27129_14_gram30_leftRows.map Grid.ofRows
private theorem box27129_14_gram30_left_eq : splitChild? row27129Orientation.signs box27129_14_gram30_run0 0 0 0 6 (164191656871557) false = box27129_14_gram30_left := by decide +kernel

private def box27129_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_14_gram30_run0 0 0 0 6 (164191656871557) true).map Grid.toRows)
private def box27129_14_gram30_right : Option (Grid 12) := box27129_14_gram30_rightRows.map Grid.ofRows
private theorem box27129_14_gram30_right_eq : splitChild? row27129Orientation.signs box27129_14_gram30_run0 0 0 0 6 (164191656871557) true = box27129_14_gram30_right := by decide +kernel

private def box27129_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_14_gram30_left.bind (run row27129Orientation.signs 19 0x1065506460545463645365436143637260726370327076407340732070627640321070622160))).map Grid.toRows)
private def box27129_14_gram31_run0 : Option (Grid 12) := box27129_14_gram31_run0Rows.map Grid.ofRows
private theorem box27129_14_gram31_run0_eq : (box27129_14_gram30_left.bind (run row27129Orientation.signs 19 0x1065506460545463645365436143637260726370327076407340732070627640321070622160)) = box27129_14_gram31_run0 := by decide +kernel

private theorem box27129_14_gram31_run : box27129_14_gram30_left.bind (run row27129Orientation.signs 19 0x1065506460545463645365436143637260726370327076407340732070627640321070622160) = box27129_14_gram31_run0 :=
  box27129_14_gram31_run0_eq

def box27129_14_gram31 : Tree 12 := .close 19 0x1065506460545463645365436143637260726370327076407340732070627640321070622160
private theorem box27129_14_gram31_checked : box27129_14_gram31.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box27129_14_gram31_run (by decide +kernel)

private def box27129_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_14_gram30_right.bind (run row27129Orientation.signs 5 0x61202196926121606120))).map Grid.toRows)
private def box27129_14_gram32_run0 : Option (Grid 12) := box27129_14_gram32_run0Rows.map Grid.ofRows
private theorem box27129_14_gram32_run0_eq : (box27129_14_gram30_right.bind (run row27129Orientation.signs 5 0x61202196926121606120)) = box27129_14_gram32_run0 := by decide +kernel

private theorem box27129_14_gram32_run : box27129_14_gram30_right.bind (run row27129Orientation.signs 5 0x61202196926121606120) = box27129_14_gram32_run0 :=
  box27129_14_gram32_run0_eq

def box27129_14_gram32 : Tree 12 := .close 5 0x61202196926121606120
private theorem box27129_14_gram32_checked : box27129_14_gram32.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box27129_14_gram32_run (by decide +kernel)

def box27129_14_gram30 : Tree 12 := .split 2 0x76545496 0 6 (164191656871557) box27129_14_gram31 box27129_14_gram32
private theorem box27129_14_gram30_checked : box27129_14_gram30.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box27129_14_gram30_run box27129_14_gram30_left_eq box27129_14_gram30_right_eq box27129_14_gram31_checked box27129_14_gram32_checked

def box27129_14_gram18 : Tree 12 := .split 10 0x6195956150616195956161959561619590626120 4 6 (-132666234102801) box27129_14_gram19 box27129_14_gram30
private theorem box27129_14_gram18_checked : box27129_14_gram18.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27129_14_gram18_run box27129_14_gram18_left_eq box27129_14_gram18_right_eq box27129_14_gram19_checked box27129_14_gram30_checked

def box27129_14_gram0 : Tree 12 := .split 7 0x649554a350a3a043549190419031 0 6 (119053892000608) box27129_14_gram1 box27129_14_gram18
private theorem box27129_14_gram0_checked : box27129_14_gram0.checkToFrom row27129Orientation.signs (fun _ => false) box27129_14_start = true :=
  Tree.checkToFrom_split_eq box27129_14_gram0_run box27129_14_gram0_left_eq box27129_14_gram0_right_eq box27129_14_gram1_checked box27129_14_gram18_checked

def box27129_14 : CoherenceTree 12 := .box box27129_14_gram0

theorem box27129_14_checked : box27129_14.withAngles row27129Pattern row27129Orientation.signs row27129Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27129Pattern) (s := row27129Orientation.signs) (cuts := row27129Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27129_14_gram0)
    box27129_14_start_eq box27129_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
