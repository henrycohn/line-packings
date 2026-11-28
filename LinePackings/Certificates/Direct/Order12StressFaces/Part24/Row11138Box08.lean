module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11138 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11138_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11138Pattern row11138Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box11138_8_start : Option (Grid 12) := box11138_8_startRows.map Grid.ofRows
private theorem box11138_8_start_eq : (some (angleStart row11138Pattern row11138Cuts (206743370393976, 207112806300908))) = box11138_8_start := by decide +kernel

private def box11138_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_start.bind (run row11138Orientation.signs 1 0x7261))).map Grid.toRows)
private def box11138_8_gram0_run0 : Option (Grid 12) := box11138_8_gram0_run0Rows.map Grid.ofRows
private theorem box11138_8_gram0_run0_eq : (box11138_8_start.bind (run row11138Orientation.signs 1 0x7261)) = box11138_8_gram0_run0 := by decide +kernel

private theorem box11138_8_gram0_run : box11138_8_start.bind (run row11138Orientation.signs 1 0x7261) = box11138_8_gram0_run0 :=
  box11138_8_gram0_run0_eq

private def box11138_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram0_run0 0 0 3 4 (102681399283098) false).map Grid.toRows)
private def box11138_8_gram0_left : Option (Grid 12) := box11138_8_gram0_leftRows.map Grid.ofRows
private theorem box11138_8_gram0_left_eq : splitChild? row11138Orientation.signs box11138_8_gram0_run0 0 0 3 4 (102681399283098) false = box11138_8_gram0_left := by decide +kernel

private def box11138_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram0_run0 0 0 3 4 (102681399283098) true).map Grid.toRows)
private def box11138_8_gram0_right : Option (Grid 12) := box11138_8_gram0_rightRows.map Grid.ofRows
private theorem box11138_8_gram0_right_eq : splitChild? row11138Orientation.signs box11138_8_gram0_run0 0 0 3 4 (102681399283098) true = box11138_8_gram0_right := by decide +kernel

private def box11138_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram0_left.bind (run row11138Orientation.signs 2 0x32102140))).map Grid.toRows)
private def box11138_8_gram1_run0 : Option (Grid 12) := box11138_8_gram1_run0Rows.map Grid.ofRows
private theorem box11138_8_gram1_run0_eq : (box11138_8_gram0_left.bind (run row11138Orientation.signs 2 0x32102140)) = box11138_8_gram1_run0 := by decide +kernel

private theorem box11138_8_gram1_run : box11138_8_gram0_left.bind (run row11138Orientation.signs 2 0x32102140) = box11138_8_gram1_run0 :=
  box11138_8_gram1_run0_eq

private def box11138_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram1_run0 0 0 4 7 (-126943906612381) false).map Grid.toRows)
private def box11138_8_gram1_left : Option (Grid 12) := box11138_8_gram1_leftRows.map Grid.ofRows
private theorem box11138_8_gram1_left_eq : splitChild? row11138Orientation.signs box11138_8_gram1_run0 0 0 4 7 (-126943906612381) false = box11138_8_gram1_left := by decide +kernel

private def box11138_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram1_run0 0 0 4 7 (-126943906612381) true).map Grid.toRows)
private def box11138_8_gram1_right : Option (Grid 12) := box11138_8_gram1_rightRows.map Grid.ofRows
private theorem box11138_8_gram1_right_eq : splitChild? row11138Orientation.signs box11138_8_gram1_run0 0 0 4 7 (-126943906612381) true = box11138_8_gram1_right := by decide +kernel

private theorem box11138_8_gram2_run : box11138_8_gram1_left.bind (run row11138Orientation.signs 0 0x0) = box11138_8_gram1_left :=
  run_from_zero row11138Orientation.signs 0 box11138_8_gram1_left

private def box11138_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram1_left 0 0 3 4 (62456216840595) false).map Grid.toRows)
private def box11138_8_gram2_left : Option (Grid 12) := box11138_8_gram2_leftRows.map Grid.ofRows
private theorem box11138_8_gram2_left_eq : splitChild? row11138Orientation.signs box11138_8_gram1_left 0 0 3 4 (62456216840595) false = box11138_8_gram2_left := by decide +kernel

private def box11138_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram1_left 0 0 3 4 (62456216840595) true).map Grid.toRows)
private def box11138_8_gram2_right : Option (Grid 12) := box11138_8_gram2_rightRows.map Grid.ofRows
private theorem box11138_8_gram2_right_eq : splitChild? row11138Orientation.signs box11138_8_gram1_left 0 0 3 4 (62456216840595) true = box11138_8_gram2_right := by decide +kernel

private theorem box11138_8_gram3_run : box11138_8_gram2_left.bind (run row11138Orientation.signs 0 0x0) = box11138_8_gram2_left :=
  run_from_zero row11138Orientation.signs 0 box11138_8_gram2_left

private def box11138_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram2_left 0 0 4 7 (-167028356456645) false).map Grid.toRows)
private def box11138_8_gram3_left : Option (Grid 12) := box11138_8_gram3_leftRows.map Grid.ofRows
private theorem box11138_8_gram3_left_eq : splitChild? row11138Orientation.signs box11138_8_gram2_left 0 0 4 7 (-167028356456645) false = box11138_8_gram3_left := by decide +kernel

private def box11138_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram2_left 0 0 4 7 (-167028356456645) true).map Grid.toRows)
private def box11138_8_gram3_right : Option (Grid 12) := box11138_8_gram3_rightRows.map Grid.ofRows
private theorem box11138_8_gram3_right_eq : splitChild? row11138Orientation.signs box11138_8_gram2_left 0 0 4 7 (-167028356456645) true = box11138_8_gram3_right := by decide +kernel

private def box11138_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram3_left.bind (run row11138Orientation.signs 3 0x823081438473))).map Grid.toRows)
private def box11138_8_gram4_run0 : Option (Grid 12) := box11138_8_gram4_run0Rows.map Grid.ofRows
private theorem box11138_8_gram4_run0_eq : (box11138_8_gram3_left.bind (run row11138Orientation.signs 3 0x823081438473)) = box11138_8_gram4_run0 := by decide +kernel

private theorem box11138_8_gram4_run : box11138_8_gram3_left.bind (run row11138Orientation.signs 3 0x823081438473) = box11138_8_gram4_run0 :=
  box11138_8_gram4_run0_eq

private def box11138_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram4_run0 0 0 4 7 (-187070581378777) false).map Grid.toRows)
private def box11138_8_gram4_left : Option (Grid 12) := box11138_8_gram4_leftRows.map Grid.ofRows
private theorem box11138_8_gram4_left_eq : splitChild? row11138Orientation.signs box11138_8_gram4_run0 0 0 4 7 (-187070581378777) false = box11138_8_gram4_left := by decide +kernel

private def box11138_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram4_run0 0 0 4 7 (-187070581378777) true).map Grid.toRows)
private def box11138_8_gram4_right : Option (Grid 12) := box11138_8_gram4_rightRows.map Grid.ofRows
private theorem box11138_8_gram4_right_eq : splitChild? row11138Orientation.signs box11138_8_gram4_run0 0 0 4 7 (-187070581378777) true = box11138_8_gram4_right := by decide +kernel

private def box11138_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram4_left.bind (run row11138Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11138_8_gram5_run0 : Option (Grid 12) := box11138_8_gram5_run0Rows.map Grid.ofRows
private theorem box11138_8_gram5_run0_eq : (box11138_8_gram4_left.bind (run row11138Orientation.signs 1 0x7041)) = box11138_8_gram5_run0 := by decide +kernel

private theorem box11138_8_gram5_run : box11138_8_gram4_left.bind (run row11138Orientation.signs 1 0x7041) = box11138_8_gram5_run0 :=
  box11138_8_gram5_run0_eq

def box11138_8_gram5 : Tree 12 := .close 1 0x7041
private theorem box11138_8_gram5_checked : box11138_8_gram5.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box11138_8_gram5_run (by decide +kernel)

private def box11138_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram4_right.bind (run row11138Orientation.signs 4 0x84a7a861a674a174))).map Grid.toRows)
private def box11138_8_gram6_run0 : Option (Grid 12) := box11138_8_gram6_run0Rows.map Grid.ofRows
private theorem box11138_8_gram6_run0_eq : (box11138_8_gram4_right.bind (run row11138Orientation.signs 4 0x84a7a861a674a174)) = box11138_8_gram6_run0 := by decide +kernel

private theorem box11138_8_gram6_run : box11138_8_gram4_right.bind (run row11138Orientation.signs 4 0x84a7a861a674a174) = box11138_8_gram6_run0 :=
  box11138_8_gram6_run0_eq

private def box11138_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram6_run0 0 0 3 4 (40485362863036) false).map Grid.toRows)
private def box11138_8_gram6_left : Option (Grid 12) := box11138_8_gram6_leftRows.map Grid.ofRows
private theorem box11138_8_gram6_left_eq : splitChild? row11138Orientation.signs box11138_8_gram6_run0 0 0 3 4 (40485362863036) false = box11138_8_gram6_left := by decide +kernel

private def box11138_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram6_run0 0 0 3 4 (40485362863036) true).map Grid.toRows)
private def box11138_8_gram6_right : Option (Grid 12) := box11138_8_gram6_rightRows.map Grid.ofRows
private theorem box11138_8_gram6_right_eq : splitChild? row11138Orientation.signs box11138_8_gram6_run0 0 0 3 4 (40485362863036) true = box11138_8_gram6_right := by decide +kernel

private def box11138_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram6_left.bind (run row11138Orientation.signs 5 0xa2433240b38484734031))).map Grid.toRows)
private def box11138_8_gram7_run0 : Option (Grid 12) := box11138_8_gram7_run0Rows.map Grid.ofRows
private theorem box11138_8_gram7_run0_eq : (box11138_8_gram6_left.bind (run row11138Orientation.signs 5 0xa2433240b38484734031)) = box11138_8_gram7_run0 := by decide +kernel

private theorem box11138_8_gram7_run : box11138_8_gram6_left.bind (run row11138Orientation.signs 5 0xa2433240b38484734031) = box11138_8_gram7_run0 :=
  box11138_8_gram7_run0_eq

private def box11138_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram7_run0 0 0 4 7 (-177049468917711) false).map Grid.toRows)
private def box11138_8_gram7_left : Option (Grid 12) := box11138_8_gram7_leftRows.map Grid.ofRows
private theorem box11138_8_gram7_left_eq : splitChild? row11138Orientation.signs box11138_8_gram7_run0 0 0 4 7 (-177049468917711) false = box11138_8_gram7_left := by decide +kernel

private def box11138_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram7_run0 0 0 4 7 (-177049468917711) true).map Grid.toRows)
private def box11138_8_gram7_right : Option (Grid 12) := box11138_8_gram7_rightRows.map Grid.ofRows
private theorem box11138_8_gram7_right_eq : splitChild? row11138Orientation.signs box11138_8_gram7_run0 0 0 4 7 (-177049468917711) true = box11138_8_gram7_right := by decide +kernel

private def box11138_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram7_left.bind (run row11138Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11138_8_gram8_run0 : Option (Grid 12) := box11138_8_gram8_run0Rows.map Grid.ofRows
private theorem box11138_8_gram8_run0_eq : (box11138_8_gram7_left.bind (run row11138Orientation.signs 1 0x7041)) = box11138_8_gram8_run0 := by decide +kernel

private theorem box11138_8_gram8_run : box11138_8_gram7_left.bind (run row11138Orientation.signs 1 0x7041) = box11138_8_gram8_run0 :=
  box11138_8_gram8_run0_eq

def box11138_8_gram8 : Tree 12 := .close 1 0x7041
private theorem box11138_8_gram8_checked : box11138_8_gram8.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box11138_8_gram8_run (by decide +kernel)

private def box11138_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram7_right.bind (run row11138Orientation.signs 25 0x92b898a792a69286a2b5b2a582b4b284a964a8648264ba93b493b243824384b9b39898a793a7a974a674a37493749764a843))).map Grid.toRows)
private def box11138_8_gram9_run0 : Option (Grid 12) := box11138_8_gram9_run0Rows.map Grid.ofRows
private theorem box11138_8_gram9_run0_eq : (box11138_8_gram7_right.bind (run row11138Orientation.signs 25 0x92b898a792a69286a2b5b2a582b4b284a964a8648264ba93b493b243824384b9b39898a793a7a974a674a37493749764a843)) = box11138_8_gram9_run0 := by decide +kernel

private theorem box11138_8_gram9_run : box11138_8_gram7_right.bind (run row11138Orientation.signs 25 0x92b898a792a69286a2b5b2a582b4b284a964a8648264ba93b493b243824384b9b39898a793a7a974a674a37493749764a843) = box11138_8_gram9_run0 :=
  box11138_8_gram9_run0_eq

def box11138_8_gram9 : Tree 12 := .close 25 0x92b898a792a69286a2b5b2a582b4b284a964a8648264ba93b493b243824384b9b39898a793a7a974a674a37493749764a843
private theorem box11138_8_gram9_checked : box11138_8_gram9.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box11138_8_gram9_run (by decide +kernel)

def box11138_8_gram7 : Tree 12 := .split 5 0xa2433240b38484734031 4 7 (-177049468917711) box11138_8_gram8 box11138_8_gram9
private theorem box11138_8_gram7_checked : box11138_8_gram7.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box11138_8_gram7_run box11138_8_gram7_left_eq box11138_8_gram7_right_eq box11138_8_gram8_checked box11138_8_gram9_checked

private def box11138_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram6_right.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_8_gram10_run0 : Option (Grid 12) := box11138_8_gram10_run0Rows.map Grid.ofRows
private theorem box11138_8_gram10_run0_eq : (box11138_8_gram6_right.bind (run row11138Orientation.signs 1 0x7043)) = box11138_8_gram10_run0 := by decide +kernel

private theorem box11138_8_gram10_run : box11138_8_gram6_right.bind (run row11138Orientation.signs 1 0x7043) = box11138_8_gram10_run0 :=
  box11138_8_gram10_run0_eq

def box11138_8_gram10 : Tree 12 := .close 1 0x7043
private theorem box11138_8_gram10_checked : box11138_8_gram10.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box11138_8_gram10_run (by decide +kernel)

def box11138_8_gram6 : Tree 12 := .split 4 0x84a7a861a674a174 3 4 (40485362863036) box11138_8_gram7 box11138_8_gram10
private theorem box11138_8_gram6_checked : box11138_8_gram6.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box11138_8_gram6_run box11138_8_gram6_left_eq box11138_8_gram6_right_eq box11138_8_gram7_checked box11138_8_gram10_checked

def box11138_8_gram4 : Tree 12 := .split 3 0x823081438473 4 7 (-187070581378777) box11138_8_gram5 box11138_8_gram6
private theorem box11138_8_gram4_checked : box11138_8_gram4.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box11138_8_gram4_run box11138_8_gram4_left_eq box11138_8_gram4_right_eq box11138_8_gram5_checked box11138_8_gram6_checked

private theorem box11138_8_gram11_run : box11138_8_gram3_right.bind (run row11138Orientation.signs 0 0x0) = box11138_8_gram3_right :=
  run_from_zero row11138Orientation.signs 0 box11138_8_gram3_right

private def box11138_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram3_right 0 0 3 4 (42343625619343) false).map Grid.toRows)
private def box11138_8_gram11_left : Option (Grid 12) := box11138_8_gram11_leftRows.map Grid.ofRows
private theorem box11138_8_gram11_left_eq : splitChild? row11138Orientation.signs box11138_8_gram3_right 0 0 3 4 (42343625619343) false = box11138_8_gram11_left := by decide +kernel

private def box11138_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram3_right 0 0 3 4 (42343625619343) true).map Grid.toRows)
private def box11138_8_gram11_right : Option (Grid 12) := box11138_8_gram11_rightRows.map Grid.ofRows
private theorem box11138_8_gram11_right_eq : splitChild? row11138Orientation.signs box11138_8_gram3_right 0 0 3 4 (42343625619343) true = box11138_8_gram11_right := by decide +kernel

private def box11138_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram11_left.bind (run row11138Orientation.signs 4 0x8230a24332404031))).map Grid.toRows)
private def box11138_8_gram12_run0 : Option (Grid 12) := box11138_8_gram12_run0Rows.map Grid.ofRows
private theorem box11138_8_gram12_run0_eq : (box11138_8_gram11_left.bind (run row11138Orientation.signs 4 0x8230a24332404031)) = box11138_8_gram12_run0 := by decide +kernel

private theorem box11138_8_gram12_run : box11138_8_gram11_left.bind (run row11138Orientation.signs 4 0x8230a24332404031) = box11138_8_gram12_run0 :=
  box11138_8_gram12_run0_eq

private def box11138_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram12_run0 0 0 4 7 (-146986131534513) false).map Grid.toRows)
private def box11138_8_gram12_left : Option (Grid 12) := box11138_8_gram12_leftRows.map Grid.ofRows
private theorem box11138_8_gram12_left_eq : splitChild? row11138Orientation.signs box11138_8_gram12_run0 0 0 4 7 (-146986131534513) false = box11138_8_gram12_left := by decide +kernel

private def box11138_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram12_run0 0 0 4 7 (-146986131534513) true).map Grid.toRows)
private def box11138_8_gram12_right : Option (Grid 12) := box11138_8_gram12_rightRows.map Grid.ofRows
private theorem box11138_8_gram12_right_eq : splitChild? row11138Orientation.signs box11138_8_gram12_run0 0 0 4 7 (-146986131534513) true = box11138_8_gram12_right := by decide +kernel

private def box11138_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram12_left.bind (run row11138Orientation.signs 18 0x84b998a7a84384b998a7a84384b998a7a84384a7a296a964a86363a763a4a67497648473))).map Grid.toRows)
private def box11138_8_gram13_run0 : Option (Grid 12) := box11138_8_gram13_run0Rows.map Grid.ofRows
private theorem box11138_8_gram13_run0_eq : (box11138_8_gram12_left.bind (run row11138Orientation.signs 18 0x84b998a7a84384b998a7a84384b998a7a84384a7a296a964a86363a763a4a67497648473)) = box11138_8_gram13_run0 := by decide +kernel

private theorem box11138_8_gram13_run : box11138_8_gram12_left.bind (run row11138Orientation.signs 18 0x84b998a7a84384b998a7a84384b998a7a84384a7a296a964a86363a763a4a67497648473) = box11138_8_gram13_run0 :=
  box11138_8_gram13_run0_eq

private def box11138_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram13_run0 0 0 3 4 (32287330008717) false).map Grid.toRows)
private def box11138_8_gram13_left : Option (Grid 12) := box11138_8_gram13_leftRows.map Grid.ofRows
private theorem box11138_8_gram13_left_eq : splitChild? row11138Orientation.signs box11138_8_gram13_run0 0 0 3 4 (32287330008717) false = box11138_8_gram13_left := by decide +kernel

private def box11138_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram13_run0 0 0 3 4 (32287330008717) true).map Grid.toRows)
private def box11138_8_gram13_right : Option (Grid 12) := box11138_8_gram13_rightRows.map Grid.ofRows
private theorem box11138_8_gram13_right_eq : splitChild? row11138Orientation.signs box11138_8_gram13_run0 0 0 3 4 (32287330008717) true = box11138_8_gram13_right := by decide +kernel

private def box11138_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram13_left.bind (run row11138Orientation.signs 9 0x9364638484b998a7a843a243324084734031))).map Grid.toRows)
private def box11138_8_gram14_run0 : Option (Grid 12) := box11138_8_gram14_run0Rows.map Grid.ofRows
private theorem box11138_8_gram14_run0_eq : (box11138_8_gram13_left.bind (run row11138Orientation.signs 9 0x9364638484b998a7a843a243324084734031)) = box11138_8_gram14_run0 := by decide +kernel

private theorem box11138_8_gram14_run : box11138_8_gram13_left.bind (run row11138Orientation.signs 9 0x9364638484b998a7a843a243324084734031) = box11138_8_gram14_run0 :=
  box11138_8_gram14_run0_eq

private def box11138_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram14_run0 0 0 4 7 (-157007243995579) false).map Grid.toRows)
private def box11138_8_gram14_left : Option (Grid 12) := box11138_8_gram14_leftRows.map Grid.ofRows
private theorem box11138_8_gram14_left_eq : splitChild? row11138Orientation.signs box11138_8_gram14_run0 0 0 4 7 (-157007243995579) false = box11138_8_gram14_left := by decide +kernel

private def box11138_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram14_run0 0 0 4 7 (-157007243995579) true).map Grid.toRows)
private def box11138_8_gram14_right : Option (Grid 12) := box11138_8_gram14_rightRows.map Grid.ofRows
private theorem box11138_8_gram14_right_eq : splitChild? row11138Orientation.signs box11138_8_gram14_run0 0 0 4 7 (-157007243995579) true = box11138_8_gram14_right := by decide +kernel

private def box11138_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram14_left.bind (run row11138Orientation.signs 21 0x82b992b898a79286b2a582b4b284a9648264ba93b493b243824384b9b39898a7a974a674937497648473))).map Grid.toRows)
private def box11138_8_gram15_run0 : Option (Grid 12) := box11138_8_gram15_run0Rows.map Grid.ofRows
private theorem box11138_8_gram15_run0_eq : (box11138_8_gram14_left.bind (run row11138Orientation.signs 21 0x82b992b898a79286b2a582b4b284a9648264ba93b493b243824384b9b39898a7a974a674937497648473)) = box11138_8_gram15_run0 := by decide +kernel

private theorem box11138_8_gram15_run : box11138_8_gram14_left.bind (run row11138Orientation.signs 21 0x82b992b898a79286b2a582b4b284a9648264ba93b493b243824384b9b39898a7a974a674937497648473) = box11138_8_gram15_run0 :=
  box11138_8_gram15_run0_eq

def box11138_8_gram15 : Tree 12 := .close 21 0x82b992b898a79286b2a582b4b284a9648264ba93b493b243824384b9b39898a7a974a674937497648473
private theorem box11138_8_gram15_checked : box11138_8_gram15.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box11138_8_gram15_run (by decide +kernel)

private def box11138_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram14_right.bind (run row11138Orientation.signs 16 0xb2a5b284ba93b493a2438243b39898a79376a37493746374a864976482648473))).map Grid.toRows)
private def box11138_8_gram16_run0 : Option (Grid 12) := box11138_8_gram16_run0Rows.map Grid.ofRows
private theorem box11138_8_gram16_run0_eq : (box11138_8_gram14_right.bind (run row11138Orientation.signs 16 0xb2a5b284ba93b493a2438243b39898a79376a37493746374a864976482648473)) = box11138_8_gram16_run0 := by decide +kernel

private theorem box11138_8_gram16_run : box11138_8_gram14_right.bind (run row11138Orientation.signs 16 0xb2a5b284ba93b493a2438243b39898a79376a37493746374a864976482648473) = box11138_8_gram16_run0 :=
  box11138_8_gram16_run0_eq

def box11138_8_gram16 : Tree 12 := .close 16 0xb2a5b284ba93b493a2438243b39898a79376a37493746374a864976482648473
private theorem box11138_8_gram16_checked : box11138_8_gram16.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box11138_8_gram16_run (by decide +kernel)

def box11138_8_gram14 : Tree 12 := .split 9 0x9364638484b998a7a843a243324084734031 4 7 (-157007243995579) box11138_8_gram15 box11138_8_gram16
private theorem box11138_8_gram14_checked : box11138_8_gram14.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box11138_8_gram14_run box11138_8_gram14_left_eq box11138_8_gram14_right_eq box11138_8_gram15_checked box11138_8_gram16_checked

private def box11138_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram13_right.bind (run row11138Orientation.signs 30 0x82b5b2438243854084b9508454a3b49354a25362506253b8b39898a74286658460848273a843a24382438043324084b998a7937493648473a8434031))).map Grid.toRows)
private def box11138_8_gram17_run0 : Option (Grid 12) := box11138_8_gram17_run0Rows.map Grid.ofRows
private theorem box11138_8_gram17_run0_eq : (box11138_8_gram13_right.bind (run row11138Orientation.signs 30 0x82b5b2438243854084b9508454a3b49354a25362506253b8b39898a74286658460848273a843a24382438043324084b998a7937493648473a8434031)) = box11138_8_gram17_run0 := by decide +kernel

private theorem box11138_8_gram17_run : box11138_8_gram13_right.bind (run row11138Orientation.signs 30 0x82b5b2438243854084b9508454a3b49354a25362506253b8b39898a74286658460848273a843a24382438043324084b998a7937493648473a8434031) = box11138_8_gram17_run0 :=
  box11138_8_gram17_run0_eq

def box11138_8_gram17 : Tree 12 := .close 30 0x82b5b2438243854084b9508454a3b49354a25362506253b8b39898a74286658460848273a843a24382438043324084b998a7937493648473a8434031
private theorem box11138_8_gram17_checked : box11138_8_gram17.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box11138_8_gram17_run (by decide +kernel)

def box11138_8_gram13 : Tree 12 := .split 18 0x84b998a7a84384b998a7a84384b998a7a84384a7a296a964a86363a763a4a67497648473 3 4 (32287330008717) box11138_8_gram14 box11138_8_gram17
private theorem box11138_8_gram13_checked : box11138_8_gram13.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box11138_8_gram13_run box11138_8_gram13_left_eq box11138_8_gram13_right_eq box11138_8_gram14_checked box11138_8_gram17_checked

private def box11138_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram12_right.bind (run row11138Orientation.signs 10 0xb4a984a7a9648273a86363a472a4a67493749764))).map Grid.toRows)
private def box11138_8_gram18_run0 : Option (Grid 12) := box11138_8_gram18_run0Rows.map Grid.ofRows
private theorem box11138_8_gram18_run0_eq : (box11138_8_gram12_right.bind (run row11138Orientation.signs 10 0xb4a984a7a9648273a86363a472a4a67493749764)) = box11138_8_gram18_run0 := by decide +kernel

private theorem box11138_8_gram18_run : box11138_8_gram12_right.bind (run row11138Orientation.signs 10 0xb4a984a7a9648273a86363a472a4a67493749764) = box11138_8_gram18_run0 :=
  box11138_8_gram18_run0_eq

private def box11138_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram18_run0 0 0 3 4 (32287330008717) false).map Grid.toRows)
private def box11138_8_gram18_left : Option (Grid 12) := box11138_8_gram18_leftRows.map Grid.ofRows
private theorem box11138_8_gram18_left_eq : splitChild? row11138Orientation.signs box11138_8_gram18_run0 0 0 3 4 (32287330008717) false = box11138_8_gram18_left := by decide +kernel

private def box11138_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram18_run0 0 0 3 4 (32287330008717) true).map Grid.toRows)
private def box11138_8_gram18_right : Option (Grid 12) := box11138_8_gram18_rightRows.map Grid.ofRows
private theorem box11138_8_gram18_right_eq : splitChild? row11138Orientation.signs box11138_8_gram18_run0 0 0 3 4 (32287330008717) true = box11138_8_gram18_right := by decide +kernel

private def box11138_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram18_left.bind (run row11138Orientation.signs 25 0x32b4b384b284b493937272612130b38493743274b49371839243824381437261324021309376b38432846374826484734031))).map Grid.toRows)
private def box11138_8_gram19_run0 : Option (Grid 12) := box11138_8_gram19_run0Rows.map Grid.ofRows
private theorem box11138_8_gram19_run0_eq : (box11138_8_gram18_left.bind (run row11138Orientation.signs 25 0x32b4b384b284b493937272612130b38493743274b49371839243824381437261324021309376b38432846374826484734031)) = box11138_8_gram19_run0 := by decide +kernel

private theorem box11138_8_gram19_run : box11138_8_gram18_left.bind (run row11138Orientation.signs 25 0x32b4b384b284b493937272612130b38493743274b49371839243824381437261324021309376b38432846374826484734031) = box11138_8_gram19_run0 :=
  box11138_8_gram19_run0_eq

def box11138_8_gram19 : Tree 12 := .close 25 0x32b4b384b284b493937272612130b38493743274b49371839243824381437261324021309376b38432846374826484734031
private theorem box11138_8_gram19_checked : box11138_8_gram19.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box11138_8_gram19_run (by decide +kernel)

private def box11138_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram18_right.bind (run row11138Orientation.signs 10 0x72644273724372307043324070a4a043a0424031))).map Grid.toRows)
private def box11138_8_gram20_run0 : Option (Grid 12) := box11138_8_gram20_run0Rows.map Grid.ofRows
private theorem box11138_8_gram20_run0_eq : (box11138_8_gram18_right.bind (run row11138Orientation.signs 10 0x72644273724372307043324070a4a043a0424031)) = box11138_8_gram20_run0 := by decide +kernel

private theorem box11138_8_gram20_run : box11138_8_gram18_right.bind (run row11138Orientation.signs 10 0x72644273724372307043324070a4a043a0424031) = box11138_8_gram20_run0 :=
  box11138_8_gram20_run0_eq

def box11138_8_gram20 : Tree 12 := .close 10 0x72644273724372307043324070a4a043a0424031
private theorem box11138_8_gram20_checked : box11138_8_gram20.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box11138_8_gram20_run (by decide +kernel)

def box11138_8_gram18 : Tree 12 := .split 10 0xb4a984a7a9648273a86363a472a4a67493749764 3 4 (32287330008717) box11138_8_gram19 box11138_8_gram20
private theorem box11138_8_gram18_checked : box11138_8_gram18.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box11138_8_gram18_run box11138_8_gram18_left_eq box11138_8_gram18_right_eq box11138_8_gram19_checked box11138_8_gram20_checked

def box11138_8_gram12 : Tree 12 := .split 4 0x8230a24332404031 4 7 (-146986131534513) box11138_8_gram13 box11138_8_gram18
private theorem box11138_8_gram12_checked : box11138_8_gram12.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box11138_8_gram12_run box11138_8_gram12_left_eq box11138_8_gram12_right_eq box11138_8_gram13_checked box11138_8_gram18_checked

private def box11138_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram11_right.bind (run row11138Orientation.signs 6 0x72a3a2436342324082304031))).map Grid.toRows)
private def box11138_8_gram21_run0 : Option (Grid 12) := box11138_8_gram21_run0Rows.map Grid.ofRows
private theorem box11138_8_gram21_run0_eq : (box11138_8_gram11_right.bind (run row11138Orientation.signs 6 0x72a3a2436342324082304031)) = box11138_8_gram21_run0 := by decide +kernel

private theorem box11138_8_gram21_run : box11138_8_gram11_right.bind (run row11138Orientation.signs 6 0x72a3a2436342324082304031) = box11138_8_gram21_run0 :=
  box11138_8_gram21_run0_eq

private def box11138_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram21_run0 0 0 4 7 (-146986131534513) false).map Grid.toRows)
private def box11138_8_gram21_left : Option (Grid 12) := box11138_8_gram21_leftRows.map Grid.ofRows
private theorem box11138_8_gram21_left_eq : splitChild? row11138Orientation.signs box11138_8_gram21_run0 0 0 4 7 (-146986131534513) false = box11138_8_gram21_left := by decide +kernel

private def box11138_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram21_run0 0 0 4 7 (-146986131534513) true).map Grid.toRows)
private def box11138_8_gram21_right : Option (Grid 12) := box11138_8_gram21_rightRows.map Grid.ofRows
private theorem box11138_8_gram21_right_eq : splitChild? row11138Orientation.signs box11138_8_gram21_run0 0 0 4 7 (-146986131534513) true = box11138_8_gram21_right := by decide +kernel

private def box11138_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram21_left.bind (run row11138Orientation.signs 26 0xb394b384b493b48282b993b892b892868264b243b342b493b243824384b9b4a9b39898a7a9649364a86363a7a674937497648473))).map Grid.toRows)
private def box11138_8_gram22_run0 : Option (Grid 12) := box11138_8_gram22_run0Rows.map Grid.ofRows
private theorem box11138_8_gram22_run0_eq : (box11138_8_gram21_left.bind (run row11138Orientation.signs 26 0xb394b384b493b48282b993b892b892868264b243b342b493b243824384b9b4a9b39898a7a9649364a86363a7a674937497648473)) = box11138_8_gram22_run0 := by decide +kernel

private theorem box11138_8_gram22_run : box11138_8_gram21_left.bind (run row11138Orientation.signs 26 0xb394b384b493b48282b993b892b892868264b243b342b493b243824384b9b4a9b39898a7a9649364a86363a7a674937497648473) = box11138_8_gram22_run0 :=
  box11138_8_gram22_run0_eq

def box11138_8_gram22 : Tree 12 := .close 26 0xb394b384b493b48282b993b892b892868264b243b342b493b243824384b9b4a9b39898a7a9649364a86363a7a674937497648473
private theorem box11138_8_gram22_checked : box11138_8_gram22.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box11138_8_gram22_run (by decide +kernel)

private def box11138_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram21_right.bind (run row11138Orientation.signs 26 0x8642824084b9b48284624286b24382438043846284b9b4a9b39898a793a7a9648273a86393729362634263a792764276a6749764))).map Grid.toRows)
private def box11138_8_gram23_run0 : Option (Grid 12) := box11138_8_gram23_run0Rows.map Grid.ofRows
private theorem box11138_8_gram23_run0_eq : (box11138_8_gram21_right.bind (run row11138Orientation.signs 26 0x8642824084b9b48284624286b24382438043846284b9b4a9b39898a793a7a9648273a86393729362634263a792764276a6749764)) = box11138_8_gram23_run0 := by decide +kernel

private theorem box11138_8_gram23_run : box11138_8_gram21_right.bind (run row11138Orientation.signs 26 0x8642824084b9b48284624286b24382438043846284b9b4a9b39898a793a7a9648273a86393729362634263a792764276a6749764) = box11138_8_gram23_run0 :=
  box11138_8_gram23_run0_eq

def box11138_8_gram23 : Tree 12 := .close 26 0x8642824084b9b48284624286b24382438043846284b9b4a9b39898a793a7a9648273a86393729362634263a792764276a6749764
private theorem box11138_8_gram23_checked : box11138_8_gram23.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box11138_8_gram23_run (by decide +kernel)

def box11138_8_gram21 : Tree 12 := .split 6 0x72a3a2436342324082304031 4 7 (-146986131534513) box11138_8_gram22 box11138_8_gram23
private theorem box11138_8_gram21_checked : box11138_8_gram21.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box11138_8_gram21_run box11138_8_gram21_left_eq box11138_8_gram21_right_eq box11138_8_gram22_checked box11138_8_gram23_checked

def box11138_8_gram11 : Tree 12 := .split 0 0x0 3 4 (42343625619343) box11138_8_gram12 box11138_8_gram21
private theorem box11138_8_gram11_checked : box11138_8_gram11.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box11138_8_gram11_run box11138_8_gram11_left_eq box11138_8_gram11_right_eq box11138_8_gram12_checked box11138_8_gram21_checked

def box11138_8_gram3 : Tree 12 := .split 0 0x0 4 7 (-167028356456645) box11138_8_gram4 box11138_8_gram11
private theorem box11138_8_gram3_checked : box11138_8_gram3.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box11138_8_gram3_run box11138_8_gram3_left_eq box11138_8_gram3_right_eq box11138_8_gram4_checked box11138_8_gram11_checked

private def box11138_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram2_right.bind (run row11138Orientation.signs 2 0x84734031))).map Grid.toRows)
private def box11138_8_gram24_run0 : Option (Grid 12) := box11138_8_gram24_run0Rows.map Grid.ofRows
private theorem box11138_8_gram24_run0_eq : (box11138_8_gram2_right.bind (run row11138Orientation.signs 2 0x84734031)) = box11138_8_gram24_run0 := by decide +kernel

private theorem box11138_8_gram24_run : box11138_8_gram2_right.bind (run row11138Orientation.signs 2 0x84734031) = box11138_8_gram24_run0 :=
  box11138_8_gram24_run0_eq

private def box11138_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram24_run0 0 0 4 7 (-147545250070610) false).map Grid.toRows)
private def box11138_8_gram24_left : Option (Grid 12) := box11138_8_gram24_leftRows.map Grid.ofRows
private theorem box11138_8_gram24_left_eq : splitChild? row11138Orientation.signs box11138_8_gram24_run0 0 0 4 7 (-147545250070610) false = box11138_8_gram24_left := by decide +kernel

private def box11138_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram24_run0 0 0 4 7 (-147545250070610) true).map Grid.toRows)
private def box11138_8_gram24_right : Option (Grid 12) := box11138_8_gram24_rightRows.map Grid.ofRows
private theorem box11138_8_gram24_right_eq : splitChild? row11138Orientation.signs box11138_8_gram24_run0 0 0 4 7 (-147545250070610) true = box11138_8_gram24_right := by decide +kernel

private def box11138_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram24_left.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_8_gram25_run0 : Option (Grid 12) := box11138_8_gram25_run0Rows.map Grid.ofRows
private theorem box11138_8_gram25_run0_eq : (box11138_8_gram24_left.bind (run row11138Orientation.signs 1 0x7043)) = box11138_8_gram25_run0 := by decide +kernel

private theorem box11138_8_gram25_run : box11138_8_gram24_left.bind (run row11138Orientation.signs 1 0x7043) = box11138_8_gram25_run0 :=
  box11138_8_gram25_run0_eq

def box11138_8_gram25 : Tree 12 := .close 1 0x7043
private theorem box11138_8_gram25_checked : box11138_8_gram25.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box11138_8_gram25_run (by decide +kernel)

private def box11138_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram24_right.bind (run row11138Orientation.signs 14 0x84b9b4a9b39898a786a793a7a9648273a86363423240a67493749764))).map Grid.toRows)
private def box11138_8_gram26_run0 : Option (Grid 12) := box11138_8_gram26_run0Rows.map Grid.ofRows
private theorem box11138_8_gram26_run0_eq : (box11138_8_gram24_right.bind (run row11138Orientation.signs 14 0x84b9b4a9b39898a786a793a7a9648273a86363423240a67493749764)) = box11138_8_gram26_run0 := by decide +kernel

private theorem box11138_8_gram26_run : box11138_8_gram24_right.bind (run row11138Orientation.signs 14 0x84b9b4a9b39898a786a793a7a9648273a86363423240a67493749764) = box11138_8_gram26_run0 :=
  box11138_8_gram26_run0_eq

private def box11138_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram26_run0 0 0 3 4 (82568808061846) false).map Grid.toRows)
private def box11138_8_gram26_left : Option (Grid 12) := box11138_8_gram26_leftRows.map Grid.ofRows
private theorem box11138_8_gram26_left_eq : splitChild? row11138Orientation.signs box11138_8_gram26_run0 0 0 3 4 (82568808061846) false = box11138_8_gram26_left := by decide +kernel

private def box11138_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram26_run0 0 0 3 4 (82568808061846) true).map Grid.toRows)
private def box11138_8_gram26_right : Option (Grid 12) := box11138_8_gram26_rightRows.map Grid.ofRows
private theorem box11138_8_gram26_right_eq : splitChild? row11138Orientation.signs box11138_8_gram26_run0 0 0 3 4 (82568808061846) true = box11138_8_gram26_right := by decide +kernel

private def box11138_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram26_left.bind (run row11138Orientation.signs 13 0x43b993b8b394b4828240428682648473b2438243804340313240))).map Grid.toRows)
private def box11138_8_gram27_run0 : Option (Grid 12) := box11138_8_gram27_run0Rows.map Grid.ofRows
private theorem box11138_8_gram27_run0_eq : (box11138_8_gram26_left.bind (run row11138Orientation.signs 13 0x43b993b8b394b4828240428682648473b2438243804340313240)) = box11138_8_gram27_run0 := by decide +kernel

private theorem box11138_8_gram27_run : box11138_8_gram26_left.bind (run row11138Orientation.signs 13 0x43b993b8b394b4828240428682648473b2438243804340313240) = box11138_8_gram27_run0 :=
  box11138_8_gram27_run0_eq

def box11138_8_gram27 : Tree 12 := .close 13 0x43b993b8b394b4828240428682648473b2438243804340313240
private theorem box11138_8_gram27_checked : box11138_8_gram27.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box11138_8_gram27_run (by decide +kernel)

private def box11138_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram26_right.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_8_gram28_run0 : Option (Grid 12) := box11138_8_gram28_run0Rows.map Grid.ofRows
private theorem box11138_8_gram28_run0_eq : (box11138_8_gram26_right.bind (run row11138Orientation.signs 1 0x7043)) = box11138_8_gram28_run0 := by decide +kernel

private theorem box11138_8_gram28_run : box11138_8_gram26_right.bind (run row11138Orientation.signs 1 0x7043) = box11138_8_gram28_run0 :=
  box11138_8_gram28_run0_eq

def box11138_8_gram28 : Tree 12 := .close 1 0x7043
private theorem box11138_8_gram28_checked : box11138_8_gram28.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box11138_8_gram28_run (by decide +kernel)

def box11138_8_gram26 : Tree 12 := .split 14 0x84b9b4a9b39898a786a793a7a9648273a86363423240a67493749764 3 4 (82568808061846) box11138_8_gram27 box11138_8_gram28
private theorem box11138_8_gram26_checked : box11138_8_gram26.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box11138_8_gram26_run box11138_8_gram26_left_eq box11138_8_gram26_right_eq box11138_8_gram27_checked box11138_8_gram28_checked

def box11138_8_gram24 : Tree 12 := .split 2 0x84734031 4 7 (-147545250070610) box11138_8_gram25 box11138_8_gram26
private theorem box11138_8_gram24_checked : box11138_8_gram24.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box11138_8_gram24_run box11138_8_gram24_left_eq box11138_8_gram24_right_eq box11138_8_gram25_checked box11138_8_gram26_checked

def box11138_8_gram2 : Tree 12 := .split 0 0x0 3 4 (62456216840595) box11138_8_gram3 box11138_8_gram24
private theorem box11138_8_gram2_checked : box11138_8_gram2.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box11138_8_gram2_run box11138_8_gram2_left_eq box11138_8_gram2_right_eq box11138_8_gram3_checked box11138_8_gram24_checked

private def box11138_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram1_right.bind (run row11138Orientation.signs 2 0x547672a4))).map Grid.toRows)
private def box11138_8_gram29_run0 : Option (Grid 12) := box11138_8_gram29_run0Rows.map Grid.ofRows
private theorem box11138_8_gram29_run0_eq : (box11138_8_gram1_right.bind (run row11138Orientation.signs 2 0x547672a4)) = box11138_8_gram29_run0 := by decide +kernel

private theorem box11138_8_gram29_run : box11138_8_gram1_right.bind (run row11138Orientation.signs 2 0x547672a4) = box11138_8_gram29_run0 :=
  box11138_8_gram29_run0_eq

private def box11138_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram29_run0 0 0 3 4 (62456216840595) false).map Grid.toRows)
private def box11138_8_gram29_left : Option (Grid 12) := box11138_8_gram29_leftRows.map Grid.ofRows
private theorem box11138_8_gram29_left_eq : splitChild? row11138Orientation.signs box11138_8_gram29_run0 0 0 3 4 (62456216840595) false = box11138_8_gram29_left := by decide +kernel

private def box11138_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram29_run0 0 0 3 4 (62456216840595) true).map Grid.toRows)
private def box11138_8_gram29_right : Option (Grid 12) := box11138_8_gram29_rightRows.map Grid.ofRows
private theorem box11138_8_gram29_right_eq : splitChild? row11138Orientation.signs box11138_8_gram29_run0 0 0 3 4 (62456216840595) true = box11138_8_gram29_right := by decide +kernel

private theorem box11138_8_gram30_run : box11138_8_gram29_left.bind (run row11138Orientation.signs 0 0x0) = box11138_8_gram29_left :=
  run_from_zero row11138Orientation.signs 0 box11138_8_gram29_left

private def box11138_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram29_left 0 0 4 7 (-86859456768118) false).map Grid.toRows)
private def box11138_8_gram30_left : Option (Grid 12) := box11138_8_gram30_leftRows.map Grid.ofRows
private theorem box11138_8_gram30_left_eq : splitChild? row11138Orientation.signs box11138_8_gram29_left 0 0 4 7 (-86859456768118) false = box11138_8_gram30_left := by decide +kernel

private def box11138_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram29_left 0 0 4 7 (-86859456768118) true).map Grid.toRows)
private def box11138_8_gram30_right : Option (Grid 12) := box11138_8_gram30_rightRows.map Grid.ofRows
private theorem box11138_8_gram30_right_eq : splitChild? row11138Orientation.signs box11138_8_gram29_left 0 0 4 7 (-86859456768118) true = box11138_8_gram30_right := by decide +kernel

private def box11138_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram30_left.bind (run row11138Orientation.signs 2 0x63a4a674))).map Grid.toRows)
private def box11138_8_gram31_run0 : Option (Grid 12) := box11138_8_gram31_run0Rows.map Grid.ofRows
private theorem box11138_8_gram31_run0_eq : (box11138_8_gram30_left.bind (run row11138Orientation.signs 2 0x63a4a674)) = box11138_8_gram31_run0 := by decide +kernel

private theorem box11138_8_gram31_run : box11138_8_gram30_left.bind (run row11138Orientation.signs 2 0x63a4a674) = box11138_8_gram31_run0 :=
  box11138_8_gram31_run0_eq

private def box11138_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram31_run0 0 0 3 4 (42343625619343) false).map Grid.toRows)
private def box11138_8_gram31_left : Option (Grid 12) := box11138_8_gram31_leftRows.map Grid.ofRows
private theorem box11138_8_gram31_left_eq : splitChild? row11138Orientation.signs box11138_8_gram31_run0 0 0 3 4 (42343625619343) false = box11138_8_gram31_left := by decide +kernel

private def box11138_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram31_run0 0 0 3 4 (42343625619343) true).map Grid.toRows)
private def box11138_8_gram31_right : Option (Grid 12) := box11138_8_gram31_rightRows.map Grid.ofRows
private theorem box11138_8_gram31_right_eq : splitChild? row11138Orientation.signs box11138_8_gram31_run0 0 0 3 4 (42343625619343) true = box11138_8_gram31_right := by decide +kernel

private def box11138_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram31_left.bind (run row11138Orientation.signs 6 0x72a46374a243324063a44031))).map Grid.toRows)
private def box11138_8_gram32_run0 : Option (Grid 12) := box11138_8_gram32_run0Rows.map Grid.ofRows
private theorem box11138_8_gram32_run0_eq : (box11138_8_gram31_left.bind (run row11138Orientation.signs 6 0x72a46374a243324063a44031)) = box11138_8_gram32_run0 := by decide +kernel

private theorem box11138_8_gram32_run : box11138_8_gram31_left.bind (run row11138Orientation.signs 6 0x72a46374a243324063a44031) = box11138_8_gram32_run0 :=
  box11138_8_gram32_run0_eq

private def box11138_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram32_run0 0 0 4 7 (-106901681690250) false).map Grid.toRows)
private def box11138_8_gram32_left : Option (Grid 12) := box11138_8_gram32_leftRows.map Grid.ofRows
private theorem box11138_8_gram32_left_eq : splitChild? row11138Orientation.signs box11138_8_gram32_run0 0 0 4 7 (-106901681690250) false = box11138_8_gram32_left := by decide +kernel

private def box11138_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram32_run0 0 0 4 7 (-106901681690250) true).map Grid.toRows)
private def box11138_8_gram32_right : Option (Grid 12) := box11138_8_gram32_rightRows.map Grid.ofRows
private theorem box11138_8_gram32_right_eq : splitChild? row11138Orientation.signs box11138_8_gram32_run0 0 0 4 7 (-106901681690250) true = box11138_8_gram32_right := by decide +kernel

private def box11138_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram32_left.bind (run row11138Orientation.signs 8 0x72644273724372612130327663747264))).map Grid.toRows)
private def box11138_8_gram33_run0 : Option (Grid 12) := box11138_8_gram33_run0Rows.map Grid.ofRows
private theorem box11138_8_gram33_run0_eq : (box11138_8_gram32_left.bind (run row11138Orientation.signs 8 0x72644273724372612130327663747264)) = box11138_8_gram33_run0 := by decide +kernel

private theorem box11138_8_gram33_run : box11138_8_gram32_left.bind (run row11138Orientation.signs 8 0x72644273724372612130327663747264) = box11138_8_gram33_run0 :=
  box11138_8_gram33_run0_eq

def box11138_8_gram33 : Tree 12 := .close 8 0x72644273724372612130327663747264
private theorem box11138_8_gram33_checked : box11138_8_gram33.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box11138_8_gram33_run (by decide +kernel)

private def box11138_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram32_right.bind (run row11138Orientation.signs 4 0x3274326442737243))).map Grid.toRows)
private def box11138_8_gram34_run0 : Option (Grid 12) := box11138_8_gram34_run0Rows.map Grid.ofRows
private theorem box11138_8_gram34_run0_eq : (box11138_8_gram32_right.bind (run row11138Orientation.signs 4 0x3274326442737243)) = box11138_8_gram34_run0 := by decide +kernel

private theorem box11138_8_gram34_run : box11138_8_gram32_right.bind (run row11138Orientation.signs 4 0x3274326442737243) = box11138_8_gram34_run0 :=
  box11138_8_gram34_run0_eq

def box11138_8_gram34 : Tree 12 := .close 4 0x3274326442737243
private theorem box11138_8_gram34_checked : box11138_8_gram34.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box11138_8_gram34_run (by decide +kernel)

def box11138_8_gram32 : Tree 12 := .split 6 0x72a46374a243324063a44031 4 7 (-106901681690250) box11138_8_gram33 box11138_8_gram34
private theorem box11138_8_gram32_checked : box11138_8_gram32.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram31_left = true :=
  Tree.checkToFrom_split_eq box11138_8_gram32_run box11138_8_gram32_left_eq box11138_8_gram32_right_eq box11138_8_gram33_checked box11138_8_gram34_checked

private def box11138_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram31_right.bind (run row11138Orientation.signs 9 0x3276327472a342a3a273a243724332404031))).map Grid.toRows)
private def box11138_8_gram35_run0 : Option (Grid 12) := box11138_8_gram35_run0Rows.map Grid.ofRows
private theorem box11138_8_gram35_run0_eq : (box11138_8_gram31_right.bind (run row11138Orientation.signs 9 0x3276327472a342a3a273a243724332404031)) = box11138_8_gram35_run0 := by decide +kernel

private theorem box11138_8_gram35_run : box11138_8_gram31_right.bind (run row11138Orientation.signs 9 0x3276327472a342a3a273a243724332404031) = box11138_8_gram35_run0 :=
  box11138_8_gram35_run0_eq

def box11138_8_gram35 : Tree 12 := .close 9 0x3276327472a342a3a273a243724332404031
private theorem box11138_8_gram35_checked : box11138_8_gram35.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box11138_8_gram35_run (by decide +kernel)

def box11138_8_gram31 : Tree 12 := .split 2 0x63a4a674 3 4 (42343625619343) box11138_8_gram32 box11138_8_gram35
private theorem box11138_8_gram31_checked : box11138_8_gram31.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram30_left = true :=
  Tree.checkToFrom_split_eq box11138_8_gram31_run box11138_8_gram31_left_eq box11138_8_gram31_right_eq box11138_8_gram32_checked box11138_8_gram35_checked

private def box11138_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram30_right.bind (run row11138Orientation.signs 6 0x3210327663a4a67421747264))).map Grid.toRows)
private def box11138_8_gram36_run0 : Option (Grid 12) := box11138_8_gram36_run0Rows.map Grid.ofRows
private theorem box11138_8_gram36_run0_eq : (box11138_8_gram30_right.bind (run row11138Orientation.signs 6 0x3210327663a4a67421747264)) = box11138_8_gram36_run0 := by decide +kernel

private theorem box11138_8_gram36_run : box11138_8_gram30_right.bind (run row11138Orientation.signs 6 0x3210327663a4a67421747264) = box11138_8_gram36_run0 :=
  box11138_8_gram36_run0_eq

def box11138_8_gram36 : Tree 12 := .close 6 0x3210327663a4a67421747264
private theorem box11138_8_gram36_checked : box11138_8_gram36.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box11138_8_gram36_run (by decide +kernel)

def box11138_8_gram30 : Tree 12 := .split 0 0x0 4 7 (-86859456768118) box11138_8_gram31 box11138_8_gram36
private theorem box11138_8_gram30_checked : box11138_8_gram30.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box11138_8_gram30_run box11138_8_gram30_left_eq box11138_8_gram30_right_eq box11138_8_gram31_checked box11138_8_gram36_checked

private def box11138_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram29_right.bind (run row11138Orientation.signs 5 0xa042704272a332404031))).map Grid.toRows)
private def box11138_8_gram37_run0 : Option (Grid 12) := box11138_8_gram37_run0Rows.map Grid.ofRows
private theorem box11138_8_gram37_run0_eq : (box11138_8_gram29_right.bind (run row11138Orientation.signs 5 0xa042704272a332404031)) = box11138_8_gram37_run0 := by decide +kernel

private theorem box11138_8_gram37_run : box11138_8_gram29_right.bind (run row11138Orientation.signs 5 0xa042704272a332404031) = box11138_8_gram37_run0 :=
  box11138_8_gram37_run0_eq

private def box11138_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram37_run0 0 0 4 7 (-86859456768118) false).map Grid.toRows)
private def box11138_8_gram37_left : Option (Grid 12) := box11138_8_gram37_leftRows.map Grid.ofRows
private theorem box11138_8_gram37_left_eq : splitChild? row11138Orientation.signs box11138_8_gram37_run0 0 0 4 7 (-86859456768118) false = box11138_8_gram37_left := by decide +kernel

private def box11138_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram37_run0 0 0 4 7 (-86859456768118) true).map Grid.toRows)
private def box11138_8_gram37_right : Option (Grid 12) := box11138_8_gram37_rightRows.map Grid.ofRows
private theorem box11138_8_gram37_right_eq : splitChild? row11138Orientation.signs box11138_8_gram37_run0 0 0 4 7 (-86859456768118) true = box11138_8_gram37_right := by decide +kernel

private def box11138_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram37_left.bind (run row11138Orientation.signs 3 0x8273a6747264))).map Grid.toRows)
private def box11138_8_gram38_run0 : Option (Grid 12) := box11138_8_gram38_run0Rows.map Grid.ofRows
private theorem box11138_8_gram38_run0_eq : (box11138_8_gram37_left.bind (run row11138Orientation.signs 3 0x8273a6747264)) = box11138_8_gram38_run0 := by decide +kernel

private theorem box11138_8_gram38_run : box11138_8_gram37_left.bind (run row11138Orientation.signs 3 0x8273a6747264) = box11138_8_gram38_run0 :=
  box11138_8_gram38_run0_eq

private def box11138_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram38_run0 0 0 3 4 (82568808061846) false).map Grid.toRows)
private def box11138_8_gram38_left : Option (Grid 12) := box11138_8_gram38_leftRows.map Grid.ofRows
private theorem box11138_8_gram38_left_eq : splitChild? row11138Orientation.signs box11138_8_gram38_run0 0 0 3 4 (82568808061846) false = box11138_8_gram38_left := by decide +kernel

private def box11138_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram38_run0 0 0 3 4 (82568808061846) true).map Grid.toRows)
private def box11138_8_gram38_right : Option (Grid 12) := box11138_8_gram38_rightRows.map Grid.ofRows
private theorem box11138_8_gram38_right_eq : splitChild? row11138Orientation.signs box11138_8_gram38_run0 0 0 3 4 (82568808061846) true = box11138_8_gram38_right := by decide +kernel

private def box11138_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram38_left.bind (run row11138Orientation.signs 30 0x906260a4843282408273a863a6327264b25463423240427672a3a263a243846293628240324084a74276927472a38273a863a0438462634240313240))).map Grid.toRows)
private def box11138_8_gram39_run0 : Option (Grid 12) := box11138_8_gram39_run0Rows.map Grid.ofRows
private theorem box11138_8_gram39_run0_eq : (box11138_8_gram38_left.bind (run row11138Orientation.signs 30 0x906260a4843282408273a863a6327264b25463423240427672a3a263a243846293628240324084a74276927472a38273a863a0438462634240313240)) = box11138_8_gram39_run0 := by decide +kernel

private theorem box11138_8_gram39_run : box11138_8_gram38_left.bind (run row11138Orientation.signs 30 0x906260a4843282408273a863a6327264b25463423240427672a3a263a243846293628240324084a74276927472a38273a863a0438462634240313240) = box11138_8_gram39_run0 :=
  box11138_8_gram39_run0_eq

private def box11138_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram39_run0 0 0 4 7 (-106901681690250) false).map Grid.toRows)
private def box11138_8_gram39_left : Option (Grid 12) := box11138_8_gram39_leftRows.map Grid.ofRows
private theorem box11138_8_gram39_left_eq : splitChild? row11138Orientation.signs box11138_8_gram39_run0 0 0 4 7 (-106901681690250) false = box11138_8_gram39_left := by decide +kernel

private def box11138_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram39_run0 0 0 4 7 (-106901681690250) true).map Grid.toRows)
private def box11138_8_gram39_right : Option (Grid 12) := box11138_8_gram39_rightRows.map Grid.ofRows
private theorem box11138_8_gram39_right_eq : splitChild? row11138Orientation.signs box11138_8_gram39_run0 0 0 4 7 (-106901681690250) true = box11138_8_gram39_right := by decide +kernel

private def box11138_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram39_left.bind (run row11138Orientation.signs 32 0x826442b3b493b2438243b4828462b34293408240324084b982b992b8b39842869074b4937083b24382438043b48284629340824084b9b4a9b39898a786a793a7a9648273a8638043846290629340824084a763a460a4a6749274a0749074976472647042))).map Grid.toRows)
private def box11138_8_gram40_run0 : Option (Grid 12) := box11138_8_gram40_run0Rows.map Grid.ofRows
private theorem box11138_8_gram40_run0_eq : (box11138_8_gram39_left.bind (run row11138Orientation.signs 32 0x826442b3b493b2438243b4828462b34293408240324084b982b992b8b39842869074b4937083b24382438043b48284629340824084b9b4a9b39898a786a793a7a9648273a8638043846290629340824084a763a460a4a6749274a0749074976472647042)) = box11138_8_gram40_run0 := by decide +kernel

private def box11138_8_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram40_run0.bind (run row11138Orientation.signs 18 0x826442b3b493b2438243b4828462b34293408240324084b982b992b8b39842869074b493))).map Grid.toRows)
private def box11138_8_gram40_run32 : Option (Grid 12) := box11138_8_gram40_run32Rows.map Grid.ofRows
private theorem box11138_8_gram40_run32_eq : (box11138_8_gram40_run0.bind (run row11138Orientation.signs 18 0x826442b3b493b2438243b4828462b34293408240324084b982b992b8b39842869074b493)) = box11138_8_gram40_run32 := by decide +kernel

private theorem box11138_8_gram40_run : box11138_8_gram39_left.bind (run row11138Orientation.signs 50 0x826442b3b493b2438243b4828462b34293408240324084b982b992b8b39842869074b4937083b24382438043b48284629340824084b9b4a9b39898a786a793a7a9648273a8638043846290629340824084a763a460a4a6749274a0749074976472647042) = box11138_8_gram40_run32 :=
  run_from_eq row11138Orientation.signs 32 18 0x826442b3b493b2438243b4828462b34293408240324084b982b992b8b39842869074b4937083b24382438043b48284629340824084b9b4a9b39898a786a793a7a9648273a8638043846290629340824084a763a460a4a6749274a0749074976472647042 box11138_8_gram40_run0_eq (box11138_8_gram40_run32_eq)

def box11138_8_gram40 : Tree 12 := .close 50 0x826442b3b493b2438243b4828462b34293408240324084b982b992b8b39842869074b4937083b24382438043b48284629340824084b9b4a9b39898a786a793a7a9648273a8638043846290629340824084a763a460a4a6749274a0749074976472647042
private theorem box11138_8_gram40_checked : box11138_8_gram40.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram39_left = true :=
  Tree.checkToFrom_close_eq box11138_8_gram40_run (by decide +kernel)

private def box11138_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram39_right.bind (run row11138Orientation.signs 4 0x1073714370437042))).map Grid.toRows)
private def box11138_8_gram41_run0 : Option (Grid 12) := box11138_8_gram41_run0Rows.map Grid.ofRows
private theorem box11138_8_gram41_run0_eq : (box11138_8_gram39_right.bind (run row11138Orientation.signs 4 0x1073714370437042)) = box11138_8_gram41_run0 := by decide +kernel

private theorem box11138_8_gram41_run : box11138_8_gram39_right.bind (run row11138Orientation.signs 4 0x1073714370437042) = box11138_8_gram41_run0 :=
  box11138_8_gram41_run0_eq

def box11138_8_gram41 : Tree 12 := .close 4 0x1073714370437042
private theorem box11138_8_gram41_checked : box11138_8_gram41.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box11138_8_gram41_run (by decide +kernel)

def box11138_8_gram39 : Tree 12 := .split 30 0x906260a4843282408273a863a6327264b25463423240427672a3a263a243846293628240324084a74276927472a38273a863a0438462634240313240 4 7 (-106901681690250) box11138_8_gram40 box11138_8_gram41
private theorem box11138_8_gram39_checked : box11138_8_gram39.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram38_left = true :=
  Tree.checkToFrom_split_eq box11138_8_gram39_run box11138_8_gram39_left_eq box11138_8_gram39_right_eq box11138_8_gram40_checked box11138_8_gram41_checked

private def box11138_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram38_right.bind (run row11138Orientation.signs 10 0x846293626342824032409274a043846284314031))).map Grid.toRows)
private def box11138_8_gram42_run0 : Option (Grid 12) := box11138_8_gram42_run0Rows.map Grid.ofRows
private theorem box11138_8_gram42_run0_eq : (box11138_8_gram38_right.bind (run row11138Orientation.signs 10 0x846293626342824032409274a043846284314031)) = box11138_8_gram42_run0 := by decide +kernel

private theorem box11138_8_gram42_run : box11138_8_gram38_right.bind (run row11138Orientation.signs 10 0x846293626342824032409274a043846284314031) = box11138_8_gram42_run0 :=
  box11138_8_gram42_run0_eq

private def box11138_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram42_run0 0 0 4 7 (-106901681690250) false).map Grid.toRows)
private def box11138_8_gram42_left : Option (Grid 12) := box11138_8_gram42_leftRows.map Grid.ofRows
private theorem box11138_8_gram42_left_eq : splitChild? row11138Orientation.signs box11138_8_gram42_run0 0 0 4 7 (-106901681690250) false = box11138_8_gram42_left := by decide +kernel

private def box11138_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_8_gram42_run0 0 0 4 7 (-106901681690250) true).map Grid.toRows)
private def box11138_8_gram42_right : Option (Grid 12) := box11138_8_gram42_rightRows.map Grid.ofRows
private theorem box11138_8_gram42_right_eq : splitChild? row11138Orientation.signs box11138_8_gram42_run0 0 0 4 7 (-106901681690250) true = box11138_8_gram42_right := by decide +kernel

private def box11138_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram42_left.bind (run row11138Orientation.signs 32 0x842084b982b992b882b5b284b493b243b48284624231854093408240213084b9b4a9b39898a793a7a964b2548273a863846290625062634250428240324084a763a760a4a67497649264726484624231a84082402130))).map Grid.toRows)
private def box11138_8_gram43_run0 : Option (Grid 12) := box11138_8_gram43_run0Rows.map Grid.ofRows
private theorem box11138_8_gram43_run0_eq : (box11138_8_gram42_left.bind (run row11138Orientation.signs 32 0x842084b982b992b882b5b284b493b243b48284624231854093408240213084b9b4a9b39898a793a7a964b2548273a863846290625062634250428240324084a763a760a4a67497649264726484624231a84082402130)) = box11138_8_gram43_run0 := by decide +kernel

private def box11138_8_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram43_run0.bind (run row11138Orientation.signs 11 0x842084b982b992b882b5b284b493b243b48284624231))).map Grid.toRows)
private def box11138_8_gram43_run32 : Option (Grid 12) := box11138_8_gram43_run32Rows.map Grid.ofRows
private theorem box11138_8_gram43_run32_eq : (box11138_8_gram43_run0.bind (run row11138Orientation.signs 11 0x842084b982b992b882b5b284b493b243b48284624231)) = box11138_8_gram43_run32 := by decide +kernel

private theorem box11138_8_gram43_run : box11138_8_gram42_left.bind (run row11138Orientation.signs 43 0x842084b982b992b882b5b284b493b243b48284624231854093408240213084b9b4a9b39898a793a7a964b2548273a863846290625062634250428240324084a763a760a4a67497649264726484624231a84082402130) = box11138_8_gram43_run32 :=
  run_from_eq row11138Orientation.signs 32 11 0x842084b982b992b882b5b284b493b243b48284624231854093408240213084b9b4a9b39898a793a7a964b2548273a863846290625062634250428240324084a763a760a4a67497649264726484624231a84082402130 box11138_8_gram43_run0_eq (box11138_8_gram43_run32_eq)

def box11138_8_gram43 : Tree 12 := .close 43 0x842084b982b992b882b5b284b493b243b48284624231854093408240213084b9b4a9b39898a793a7a964b2548273a863846290625062634250428240324084a763a760a4a67497649264726484624231a84082402130
private theorem box11138_8_gram43_checked : box11138_8_gram43.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram42_left = true :=
  Tree.checkToFrom_close_eq box11138_8_gram43_run (by decide +kernel)

private def box11138_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram42_right.bind (run row11138Orientation.signs 32 0x73b8b794b394b493b48293408240843084b9b39898a7a964b25482738073a8729062934270429341904182403240427660a4a6749274917497647264423172402130))).map Grid.toRows)
private def box11138_8_gram44_run0 : Option (Grid 12) := box11138_8_gram44_run0Rows.map Grid.ofRows
private theorem box11138_8_gram44_run0_eq : (box11138_8_gram42_right.bind (run row11138Orientation.signs 32 0x73b8b794b394b493b48293408240843084b9b39898a7a964b25482738073a8729062934270429341904182403240427660a4a6749274917497647264423172402130)) = box11138_8_gram44_run0 := by decide +kernel

private def box11138_8_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram44_run0.bind (run row11138Orientation.signs 1 0x73b8))).map Grid.toRows)
private def box11138_8_gram44_run32 : Option (Grid 12) := box11138_8_gram44_run32Rows.map Grid.ofRows
private theorem box11138_8_gram44_run32_eq : (box11138_8_gram44_run0.bind (run row11138Orientation.signs 1 0x73b8)) = box11138_8_gram44_run32 := by decide +kernel

private theorem box11138_8_gram44_run : box11138_8_gram42_right.bind (run row11138Orientation.signs 33 0x73b8b794b394b493b48293408240843084b9b39898a7a964b25482738073a8729062934270429341904182403240427660a4a6749274917497647264423172402130) = box11138_8_gram44_run32 :=
  run_from_eq row11138Orientation.signs 32 1 0x73b8b794b394b493b48293408240843084b9b39898a7a964b25482738073a8729062934270429341904182403240427660a4a6749274917497647264423172402130 box11138_8_gram44_run0_eq (box11138_8_gram44_run32_eq)

def box11138_8_gram44 : Tree 12 := .close 33 0x73b8b794b394b493b48293408240843084b9b39898a7a964b25482738073a8729062934270429341904182403240427660a4a6749274917497647264423172402130
private theorem box11138_8_gram44_checked : box11138_8_gram44.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box11138_8_gram44_run (by decide +kernel)

def box11138_8_gram42 : Tree 12 := .split 10 0x846293626342824032409274a043846284314031 4 7 (-106901681690250) box11138_8_gram43 box11138_8_gram44
private theorem box11138_8_gram42_checked : box11138_8_gram42.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram38_right = true :=
  Tree.checkToFrom_split_eq box11138_8_gram42_run box11138_8_gram42_left_eq box11138_8_gram42_right_eq box11138_8_gram43_checked box11138_8_gram44_checked

def box11138_8_gram38 : Tree 12 := .split 3 0x8273a6747264 3 4 (82568808061846) box11138_8_gram39 box11138_8_gram42
private theorem box11138_8_gram38_checked : box11138_8_gram38.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram37_left = true :=
  Tree.checkToFrom_split_eq box11138_8_gram38_run box11138_8_gram38_left_eq box11138_8_gram38_right_eq box11138_8_gram39_checked box11138_8_gram42_checked

private def box11138_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram37_right.bind (run row11138Orientation.signs 4 0x7264427372437240))).map Grid.toRows)
private def box11138_8_gram45_run0 : Option (Grid 12) := box11138_8_gram45_run0Rows.map Grid.ofRows
private theorem box11138_8_gram45_run0_eq : (box11138_8_gram37_right.bind (run row11138Orientation.signs 4 0x7264427372437240)) = box11138_8_gram45_run0 := by decide +kernel

private theorem box11138_8_gram45_run : box11138_8_gram37_right.bind (run row11138Orientation.signs 4 0x7264427372437240) = box11138_8_gram45_run0 :=
  box11138_8_gram45_run0_eq

def box11138_8_gram45 : Tree 12 := .close 4 0x7264427372437240
private theorem box11138_8_gram45_checked : box11138_8_gram45.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram37_right = true :=
  Tree.checkToFrom_close_eq box11138_8_gram45_run (by decide +kernel)

def box11138_8_gram37 : Tree 12 := .split 5 0xa042704272a332404031 4 7 (-86859456768118) box11138_8_gram38 box11138_8_gram45
private theorem box11138_8_gram37_checked : box11138_8_gram37.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box11138_8_gram37_run box11138_8_gram37_left_eq box11138_8_gram37_right_eq box11138_8_gram38_checked box11138_8_gram45_checked

def box11138_8_gram29 : Tree 12 := .split 2 0x547672a4 3 4 (62456216840595) box11138_8_gram30 box11138_8_gram37
private theorem box11138_8_gram29_checked : box11138_8_gram29.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box11138_8_gram29_run box11138_8_gram29_left_eq box11138_8_gram29_right_eq box11138_8_gram30_checked box11138_8_gram37_checked

def box11138_8_gram1 : Tree 12 := .split 2 0x32102140 4 7 (-126943906612381) box11138_8_gram2 box11138_8_gram29
private theorem box11138_8_gram1_checked : box11138_8_gram1.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box11138_8_gram1_run box11138_8_gram1_left_eq box11138_8_gram1_right_eq box11138_8_gram2_checked box11138_8_gram29_checked

private def box11138_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_8_gram0_right.bind (run row11138Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11138_8_gram46_run0 : Option (Grid 12) := box11138_8_gram46_run0Rows.map Grid.ofRows
private theorem box11138_8_gram46_run0_eq : (box11138_8_gram0_right.bind (run row11138Orientation.signs 1 0x3041)) = box11138_8_gram46_run0 := by decide +kernel

private theorem box11138_8_gram46_run : box11138_8_gram0_right.bind (run row11138Orientation.signs 1 0x3041) = box11138_8_gram46_run0 :=
  box11138_8_gram46_run0_eq

def box11138_8_gram46 : Tree 12 := .close 1 0x3041
private theorem box11138_8_gram46_checked : box11138_8_gram46.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box11138_8_gram46_run (by decide +kernel)

def box11138_8_gram0 : Tree 12 := .split 1 0x7261 3 4 (102681399283098) box11138_8_gram1 box11138_8_gram46
private theorem box11138_8_gram0_checked : box11138_8_gram0.checkToFrom row11138Orientation.signs (fun _ => false) box11138_8_start = true :=
  Tree.checkToFrom_split_eq box11138_8_gram0_run box11138_8_gram0_left_eq box11138_8_gram0_right_eq box11138_8_gram1_checked box11138_8_gram46_checked

def box11138_8 : CoherenceTree 12 := .box box11138_8_gram0

theorem box11138_8_checked : box11138_8.withAngles row11138Pattern row11138Orientation.signs row11138Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11138Pattern) (s := row11138Orientation.signs) (cuts := row11138Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box11138_8_gram0)
    box11138_8_start_eq box11138_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
