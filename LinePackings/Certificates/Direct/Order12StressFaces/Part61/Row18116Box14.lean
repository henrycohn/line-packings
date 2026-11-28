module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18116Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18116Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18116 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18116_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18116Pattern row18116Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box18116_14_start : Option (Grid 12) := box18116_14_startRows.map Grid.ofRows
private theorem box18116_14_start_eq : (some (angleStart row18116Pattern row18116Cuts (208959985835573, 209329421742506))) = box18116_14_start := by decide +kernel

private def box18116_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_14_start.bind (run row18116Orientation.signs 25 0x423121303210215321303210215354a142302130321098a4a394749342532153904374817081a04180417531723021303210))).map Grid.toRows)
private def box18116_14_gram0_run0 : Option (Grid 12) := box18116_14_gram0_run0Rows.map Grid.ofRows
private theorem box18116_14_gram0_run0_eq : (box18116_14_start.bind (run row18116Orientation.signs 25 0x423121303210215321303210215354a142302130321098a4a394749342532153904374817081a04180417531723021303210)) = box18116_14_gram0_run0 := by decide +kernel

private theorem box18116_14_gram0_run : box18116_14_start.bind (run row18116Orientation.signs 25 0x423121303210215321303210215354a142302130321098a4a394749342532153904374817081a04180417531723021303210) = box18116_14_gram0_run0 :=
  box18116_14_gram0_run0_eq

private def box18116_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_14_gram0_run0 0 0 0 6 (108509198232146) false).map Grid.toRows)
private def box18116_14_gram0_left : Option (Grid 12) := box18116_14_gram0_leftRows.map Grid.ofRows
private theorem box18116_14_gram0_left_eq : splitChild? row18116Orientation.signs box18116_14_gram0_run0 0 0 0 6 (108509198232146) false = box18116_14_gram0_left := by decide +kernel

private def box18116_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_14_gram0_run0 0 0 0 6 (108509198232146) true).map Grid.toRows)
private def box18116_14_gram0_right : Option (Grid 12) := box18116_14_gram0_rightRows.map Grid.ofRows
private theorem box18116_14_gram0_right_eq : splitChild? row18116Orientation.signs box18116_14_gram0_run0 0 0 0 6 (108509198232146) true = box18116_14_gram0_right := by decide +kernel

private def box18116_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_14_gram0_left.bind (run row18116Orientation.signs 25 0x5410502121304210321021533210213032102153213032102153213032102153213032102153213032102153213063203210))).map Grid.toRows)
private def box18116_14_gram1_run0 : Option (Grid 12) := box18116_14_gram1_run0Rows.map Grid.ofRows
private theorem box18116_14_gram1_run0_eq : (box18116_14_gram0_left.bind (run row18116Orientation.signs 25 0x5410502121304210321021533210213032102153213032102153213032102153213032102153213032102153213063203210)) = box18116_14_gram1_run0 := by decide +kernel

private theorem box18116_14_gram1_run : box18116_14_gram0_left.bind (run row18116Orientation.signs 25 0x5410502121304210321021533210213032102153213032102153213032102153213032102153213032102153213063203210) = box18116_14_gram1_run0 :=
  box18116_14_gram1_run0_eq

private def box18116_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_14_gram1_run0 0 0 4 6 (-132666234102801) false).map Grid.toRows)
private def box18116_14_gram1_left : Option (Grid 12) := box18116_14_gram1_leftRows.map Grid.ofRows
private theorem box18116_14_gram1_left_eq : splitChild? row18116Orientation.signs box18116_14_gram1_run0 0 0 4 6 (-132666234102801) false = box18116_14_gram1_left := by decide +kernel

private def box18116_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_14_gram1_run0 0 0 4 6 (-132666234102801) true).map Grid.toRows)
private def box18116_14_gram1_right : Option (Grid 12) := box18116_14_gram1_rightRows.map Grid.ofRows
private theorem box18116_14_gram1_right_eq : splitChild? row18116Orientation.signs box18116_14_gram1_run0 0 0 4 6 (-132666234102801) true = box18116_14_gram1_right := by decide +kernel

private theorem box18116_14_gram2_run : box18116_14_gram1_left.bind (run row18116Orientation.signs 0 0x0) = box18116_14_gram1_left :=
  run_from_zero row18116Orientation.signs 0 box18116_14_gram1_left

private def box18116_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_14_gram1_left 0 0 0 6 (68643780245428) false).map Grid.toRows)
private def box18116_14_gram2_left : Option (Grid 12) := box18116_14_gram2_leftRows.map Grid.ofRows
private theorem box18116_14_gram2_left_eq : splitChild? row18116Orientation.signs box18116_14_gram1_left 0 0 0 6 (68643780245428) false = box18116_14_gram2_left := by decide +kernel

private def box18116_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_14_gram1_left 0 0 0 6 (68643780245428) true).map Grid.toRows)
private def box18116_14_gram2_right : Option (Grid 12) := box18116_14_gram2_rightRows.map Grid.ofRows
private theorem box18116_14_gram2_right_eq : splitChild? row18116Orientation.signs box18116_14_gram1_left 0 0 0 6 (68643780245428) true = box18116_14_gram2_right := by decide +kernel

private theorem box18116_14_gram3_run : box18116_14_gram2_left.bind (run row18116Orientation.signs 0 0x0) = box18116_14_gram2_left :=
  run_from_zero row18116Orientation.signs 0 box18116_14_gram2_left

private def box18116_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_14_gram2_left 0 0 4 6 (-170997827922654) false).map Grid.toRows)
private def box18116_14_gram3_left : Option (Grid 12) := box18116_14_gram3_leftRows.map Grid.ofRows
private theorem box18116_14_gram3_left_eq : splitChild? row18116Orientation.signs box18116_14_gram2_left 0 0 4 6 (-170997827922654) false = box18116_14_gram3_left := by decide +kernel

private def box18116_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_14_gram2_left 0 0 4 6 (-170997827922654) true).map Grid.toRows)
private def box18116_14_gram3_right : Option (Grid 12) := box18116_14_gram3_rightRows.map Grid.ofRows
private theorem box18116_14_gram3_right_eq : splitChild? row18116Orientation.signs box18116_14_gram2_left 0 0 4 6 (-170997827922654) true = box18116_14_gram3_right := by decide +kernel

private def box18116_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_14_gram3_left.bind (run row18116Orientation.signs 5 0x60949084986490648064))).map Grid.toRows)
private def box18116_14_gram4_run0 : Option (Grid 12) := box18116_14_gram4_run0Rows.map Grid.ofRows
private theorem box18116_14_gram4_run0_eq : (box18116_14_gram3_left.bind (run row18116Orientation.signs 5 0x60949084986490648064)) = box18116_14_gram4_run0 := by decide +kernel

private theorem box18116_14_gram4_run : box18116_14_gram3_left.bind (run row18116Orientation.signs 5 0x60949084986490648064) = box18116_14_gram4_run0 :=
  box18116_14_gram4_run0_eq

def box18116_14_gram4 : Tree 12 := .close 5 0x60949084986490648064
private theorem box18116_14_gram4_checked : box18116_14_gram4.checkToFrom row18116Orientation.signs (fun _ => false) box18116_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box18116_14_gram4_run (by decide +kernel)

private def box18116_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_14_gram3_right.bind (run row18116Orientation.signs 3 0x706470437460))).map Grid.toRows)
private def box18116_14_gram5_run0 : Option (Grid 12) := box18116_14_gram5_run0Rows.map Grid.ofRows
private theorem box18116_14_gram5_run0_eq : (box18116_14_gram3_right.bind (run row18116Orientation.signs 3 0x706470437460)) = box18116_14_gram5_run0 := by decide +kernel

private theorem box18116_14_gram5_run : box18116_14_gram3_right.bind (run row18116Orientation.signs 3 0x706470437460) = box18116_14_gram5_run0 :=
  box18116_14_gram5_run0_eq

def box18116_14_gram5 : Tree 12 := .close 3 0x706470437460
private theorem box18116_14_gram5_checked : box18116_14_gram5.checkToFrom row18116Orientation.signs (fun _ => false) box18116_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box18116_14_gram5_run (by decide +kernel)

def box18116_14_gram3 : Tree 12 := .split 0 0x0 4 6 (-170997827922654) box18116_14_gram4 box18116_14_gram5
private theorem box18116_14_gram3_checked : box18116_14_gram3.checkToFrom row18116Orientation.signs (fun _ => false) box18116_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box18116_14_gram3_run box18116_14_gram3_left_eq box18116_14_gram3_right_eq box18116_14_gram4_checked box18116_14_gram5_checked

private theorem box18116_14_gram6_run : box18116_14_gram2_right.bind (run row18116Orientation.signs 0 0x0) = box18116_14_gram2_right :=
  run_from_zero row18116Orientation.signs 0 box18116_14_gram2_right

private def box18116_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_14_gram2_right 0 0 4 6 (-170997827922654) false).map Grid.toRows)
private def box18116_14_gram6_left : Option (Grid 12) := box18116_14_gram6_leftRows.map Grid.ofRows
private theorem box18116_14_gram6_left_eq : splitChild? row18116Orientation.signs box18116_14_gram2_right 0 0 4 6 (-170997827922654) false = box18116_14_gram6_left := by decide +kernel

private def box18116_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_14_gram2_right 0 0 4 6 (-170997827922654) true).map Grid.toRows)
private def box18116_14_gram6_right : Option (Grid 12) := box18116_14_gram6_rightRows.map Grid.ofRows
private theorem box18116_14_gram6_right_eq : splitChild? row18116Orientation.signs box18116_14_gram2_right 0 0 4 6 (-170997827922654) true = box18116_14_gram6_right := by decide +kernel

private theorem box18116_14_gram7_run : box18116_14_gram6_left.bind (run row18116Orientation.signs 0 0x0) = box18116_14_gram6_left :=
  run_from_zero row18116Orientation.signs 0 box18116_14_gram6_left

private def box18116_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_14_gram6_left 0 0 0 6 (88576489238787) false).map Grid.toRows)
private def box18116_14_gram7_left : Option (Grid 12) := box18116_14_gram7_leftRows.map Grid.ofRows
private theorem box18116_14_gram7_left_eq : splitChild? row18116Orientation.signs box18116_14_gram6_left 0 0 0 6 (88576489238787) false = box18116_14_gram7_left := by decide +kernel

private def box18116_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_14_gram6_left 0 0 0 6 (88576489238787) true).map Grid.toRows)
private def box18116_14_gram7_right : Option (Grid 12) := box18116_14_gram7_rightRows.map Grid.ofRows
private theorem box18116_14_gram7_right_eq : splitChild? row18116Orientation.signs box18116_14_gram6_left 0 0 0 6 (88576489238787) true = box18116_14_gram7_right := by decide +kernel

private def box18116_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_14_gram7_left.bind (run row18116Orientation.signs 4 0x8640809690648064))).map Grid.toRows)
private def box18116_14_gram8_run0 : Option (Grid 12) := box18116_14_gram8_run0Rows.map Grid.ofRows
private theorem box18116_14_gram8_run0_eq : (box18116_14_gram7_left.bind (run row18116Orientation.signs 4 0x8640809690648064)) = box18116_14_gram8_run0 := by decide +kernel

private theorem box18116_14_gram8_run : box18116_14_gram7_left.bind (run row18116Orientation.signs 4 0x8640809690648064) = box18116_14_gram8_run0 :=
  box18116_14_gram8_run0_eq

def box18116_14_gram8 : Tree 12 := .close 4 0x8640809690648064
private theorem box18116_14_gram8_checked : box18116_14_gram8.checkToFrom row18116Orientation.signs (fun _ => false) box18116_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box18116_14_gram8_run (by decide +kernel)

private def box18116_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_14_gram7_right.bind (run row18116Orientation.signs 3 0x653265206320))).map Grid.toRows)
private def box18116_14_gram9_run0 : Option (Grid 12) := box18116_14_gram9_run0Rows.map Grid.ofRows
private theorem box18116_14_gram9_run0_eq : (box18116_14_gram7_right.bind (run row18116Orientation.signs 3 0x653265206320)) = box18116_14_gram9_run0 := by decide +kernel

private theorem box18116_14_gram9_run : box18116_14_gram7_right.bind (run row18116Orientation.signs 3 0x653265206320) = box18116_14_gram9_run0 :=
  box18116_14_gram9_run0_eq

private def box18116_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_14_gram9_run0 0 0 4 6 (-190163624832580) false).map Grid.toRows)
private def box18116_14_gram9_left : Option (Grid 12) := box18116_14_gram9_leftRows.map Grid.ofRows
private theorem box18116_14_gram9_left_eq : splitChild? row18116Orientation.signs box18116_14_gram9_run0 0 0 4 6 (-190163624832580) false = box18116_14_gram9_left := by decide +kernel

private def box18116_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_14_gram9_run0 0 0 4 6 (-190163624832580) true).map Grid.toRows)
private def box18116_14_gram9_right : Option (Grid 12) := box18116_14_gram9_rightRows.map Grid.ofRows
private theorem box18116_14_gram9_right_eq : splitChild? row18116Orientation.signs box18116_14_gram9_run0 0 0 4 6 (-190163624832580) true = box18116_14_gram9_right := by decide +kernel

private def box18116_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_14_gram9_left.bind (run row18116Orientation.signs 3 0x619491849864))).map Grid.toRows)
private def box18116_14_gram10_run0 : Option (Grid 12) := box18116_14_gram10_run0Rows.map Grid.ofRows
private theorem box18116_14_gram10_run0_eq : (box18116_14_gram9_left.bind (run row18116Orientation.signs 3 0x619491849864)) = box18116_14_gram10_run0 := by decide +kernel

private theorem box18116_14_gram10_run : box18116_14_gram9_left.bind (run row18116Orientation.signs 3 0x619491849864) = box18116_14_gram10_run0 :=
  box18116_14_gram10_run0_eq

private def box18116_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_14_gram10_run0 0 0 0 6 (98542843735466) false).map Grid.toRows)
private def box18116_14_gram10_left : Option (Grid 12) := box18116_14_gram10_leftRows.map Grid.ofRows
private theorem box18116_14_gram10_left_eq : splitChild? row18116Orientation.signs box18116_14_gram10_run0 0 0 0 6 (98542843735466) false = box18116_14_gram10_left := by decide +kernel

private def box18116_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_14_gram10_run0 0 0 0 6 (98542843735466) true).map Grid.toRows)
private def box18116_14_gram10_right : Option (Grid 12) := box18116_14_gram10_rightRows.map Grid.ofRows
private theorem box18116_14_gram10_right_eq : splitChild? row18116Orientation.signs box18116_14_gram10_run0 0 0 0 6 (98542843735466) true = box18116_14_gram10_right := by decide +kernel

private def box18116_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_14_gram10_left.bind (run row18116Orientation.signs 3 0x316063406120))).map Grid.toRows)
private def box18116_14_gram11_run0 : Option (Grid 12) := box18116_14_gram11_run0Rows.map Grid.ofRows
private theorem box18116_14_gram11_run0_eq : (box18116_14_gram10_left.bind (run row18116Orientation.signs 3 0x316063406120)) = box18116_14_gram11_run0 := by decide +kernel

private theorem box18116_14_gram11_run : box18116_14_gram10_left.bind (run row18116Orientation.signs 3 0x316063406120) = box18116_14_gram11_run0 :=
  box18116_14_gram11_run0_eq

def box18116_14_gram11 : Tree 12 := .close 3 0x316063406120
private theorem box18116_14_gram11_checked : box18116_14_gram11.checkToFrom row18116Orientation.signs (fun _ => false) box18116_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box18116_14_gram11_run (by decide +kernel)

private def box18116_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_14_gram10_right.bind (run row18116Orientation.signs 5 0x60949064906363406320))).map Grid.toRows)
private def box18116_14_gram12_run0 : Option (Grid 12) := box18116_14_gram12_run0Rows.map Grid.ofRows
private theorem box18116_14_gram12_run0_eq : (box18116_14_gram10_right.bind (run row18116Orientation.signs 5 0x60949064906363406320)) = box18116_14_gram12_run0 := by decide +kernel

private theorem box18116_14_gram12_run : box18116_14_gram10_right.bind (run row18116Orientation.signs 5 0x60949064906363406320) = box18116_14_gram12_run0 :=
  box18116_14_gram12_run0_eq

def box18116_14_gram12 : Tree 12 := .close 5 0x60949064906363406320
private theorem box18116_14_gram12_checked : box18116_14_gram12.checkToFrom row18116Orientation.signs (fun _ => false) box18116_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box18116_14_gram12_run (by decide +kernel)

def box18116_14_gram10 : Tree 12 := .split 3 0x619491849864 0 6 (98542843735466) box18116_14_gram11 box18116_14_gram12
private theorem box18116_14_gram10_checked : box18116_14_gram10.checkToFrom row18116Orientation.signs (fun _ => false) box18116_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box18116_14_gram10_run box18116_14_gram10_left_eq box18116_14_gram10_right_eq box18116_14_gram11_checked box18116_14_gram12_checked

private def box18116_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_14_gram9_right.bind (run row18116Orientation.signs 4 0x5042504154604260))).map Grid.toRows)
private def box18116_14_gram13_run0 : Option (Grid 12) := box18116_14_gram13_run0Rows.map Grid.ofRows
private theorem box18116_14_gram13_run0_eq : (box18116_14_gram9_right.bind (run row18116Orientation.signs 4 0x5042504154604260)) = box18116_14_gram13_run0 := by decide +kernel

private theorem box18116_14_gram13_run : box18116_14_gram9_right.bind (run row18116Orientation.signs 4 0x5042504154604260) = box18116_14_gram13_run0 :=
  box18116_14_gram13_run0_eq

def box18116_14_gram13 : Tree 12 := .close 4 0x5042504154604260
private theorem box18116_14_gram13_checked : box18116_14_gram13.checkToFrom row18116Orientation.signs (fun _ => false) box18116_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box18116_14_gram13_run (by decide +kernel)

def box18116_14_gram9 : Tree 12 := .split 3 0x653265206320 4 6 (-190163624832580) box18116_14_gram10 box18116_14_gram13
private theorem box18116_14_gram9_checked : box18116_14_gram9.checkToFrom row18116Orientation.signs (fun _ => false) box18116_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box18116_14_gram9_run box18116_14_gram9_left_eq box18116_14_gram9_right_eq box18116_14_gram10_checked box18116_14_gram13_checked

def box18116_14_gram7 : Tree 12 := .split 0 0x0 0 6 (88576489238787) box18116_14_gram8 box18116_14_gram9
private theorem box18116_14_gram7_checked : box18116_14_gram7.checkToFrom row18116Orientation.signs (fun _ => false) box18116_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box18116_14_gram7_run box18116_14_gram7_left_eq box18116_14_gram7_right_eq box18116_14_gram8_checked box18116_14_gram9_checked

private def box18116_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_14_gram6_right.bind (run row18116Orientation.signs 6 0x908680949084986490648064))).map Grid.toRows)
private def box18116_14_gram14_run0 : Option (Grid 12) := box18116_14_gram14_run0Rows.map Grid.ofRows
private theorem box18116_14_gram14_run0_eq : (box18116_14_gram6_right.bind (run row18116Orientation.signs 6 0x908680949084986490648064)) = box18116_14_gram14_run0 := by decide +kernel

private theorem box18116_14_gram14_run : box18116_14_gram6_right.bind (run row18116Orientation.signs 6 0x908680949084986490648064) = box18116_14_gram14_run0 :=
  box18116_14_gram14_run0_eq

def box18116_14_gram14 : Tree 12 := .close 6 0x908680949084986490648064
private theorem box18116_14_gram14_checked : box18116_14_gram14.checkToFrom row18116Orientation.signs (fun _ => false) box18116_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box18116_14_gram14_run (by decide +kernel)

def box18116_14_gram6 : Tree 12 := .split 0 0x0 4 6 (-170997827922654) box18116_14_gram7 box18116_14_gram14
private theorem box18116_14_gram6_checked : box18116_14_gram6.checkToFrom row18116Orientation.signs (fun _ => false) box18116_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box18116_14_gram6_run box18116_14_gram6_left_eq box18116_14_gram6_right_eq box18116_14_gram7_checked box18116_14_gram14_checked

def box18116_14_gram2 : Tree 12 := .split 0 0x0 0 6 (68643780245428) box18116_14_gram3 box18116_14_gram6
private theorem box18116_14_gram2_checked : box18116_14_gram2.checkToFrom row18116Orientation.signs (fun _ => false) box18116_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box18116_14_gram2_run box18116_14_gram2_left_eq box18116_14_gram2_right_eq box18116_14_gram3_checked box18116_14_gram6_checked

private def box18116_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_14_gram1_right.bind (run row18116Orientation.signs 10 0x9320928690868076986470646473635260526540))).map Grid.toRows)
private def box18116_14_gram15_run0 : Option (Grid 12) := box18116_14_gram15_run0Rows.map Grid.ofRows
private theorem box18116_14_gram15_run0_eq : (box18116_14_gram1_right.bind (run row18116Orientation.signs 10 0x9320928690868076986470646473635260526540)) = box18116_14_gram15_run0 := by decide +kernel

private theorem box18116_14_gram15_run : box18116_14_gram1_right.bind (run row18116Orientation.signs 10 0x9320928690868076986470646473635260526540) = box18116_14_gram15_run0 :=
  box18116_14_gram15_run0_eq

def box18116_14_gram15 : Tree 12 := .close 10 0x9320928690868076986470646473635260526540
private theorem box18116_14_gram15_checked : box18116_14_gram15.checkToFrom row18116Orientation.signs (fun _ => false) box18116_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box18116_14_gram15_run (by decide +kernel)

def box18116_14_gram1 : Tree 12 := .split 25 0x5410502121304210321021533210213032102153213032102153213032102153213032102153213032102153213063203210 4 6 (-132666234102801) box18116_14_gram2 box18116_14_gram15
private theorem box18116_14_gram1_checked : box18116_14_gram1.checkToFrom row18116Orientation.signs (fun _ => false) box18116_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box18116_14_gram1_run box18116_14_gram1_left_eq box18116_14_gram1_right_eq box18116_14_gram2_checked box18116_14_gram15_checked

private def box18116_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_14_gram0_right.bind (run row18116Orientation.signs 32 0x9263421063979763213032106397976321533210502121303210639797632153213032106397976321532130321063979763215321303210639721535062213063203210))).map Grid.toRows)
private def box18116_14_gram16_run0 : Option (Grid 12) := box18116_14_gram16_run0Rows.map Grid.ofRows
private theorem box18116_14_gram16_run0_eq : (box18116_14_gram0_right.bind (run row18116Orientation.signs 32 0x9263421063979763213032106397976321533210502121303210639797632153213032106397976321532130321063979763215321303210639721535062213063203210)) = box18116_14_gram16_run0 := by decide +kernel

private def box18116_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_14_gram16_run0.bind (run row18116Orientation.signs 2 0x92634210))).map Grid.toRows)
private def box18116_14_gram16_run32 : Option (Grid 12) := box18116_14_gram16_run32Rows.map Grid.ofRows
private theorem box18116_14_gram16_run32_eq : (box18116_14_gram16_run0.bind (run row18116Orientation.signs 2 0x92634210)) = box18116_14_gram16_run32 := by decide +kernel

private theorem box18116_14_gram16_run : box18116_14_gram0_right.bind (run row18116Orientation.signs 34 0x9263421063979763213032106397976321533210502121303210639797632153213032106397976321532130321063979763215321303210639721535062213063203210) = box18116_14_gram16_run32 :=
  run_from_eq row18116Orientation.signs 32 2 0x9263421063979763213032106397976321533210502121303210639797632153213032106397976321532130321063979763215321303210639721535062213063203210 box18116_14_gram16_run0_eq (box18116_14_gram16_run32_eq)

private def box18116_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_14_gram16_run32 0 0 4 6 (-133169042995008) false).map Grid.toRows)
private def box18116_14_gram16_left : Option (Grid 12) := box18116_14_gram16_leftRows.map Grid.ofRows
private theorem box18116_14_gram16_left_eq : splitChild? row18116Orientation.signs box18116_14_gram16_run32 0 0 4 6 (-133169042995008) false = box18116_14_gram16_left := by decide +kernel

private def box18116_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_14_gram16_run32 0 0 4 6 (-133169042995008) true).map Grid.toRows)
private def box18116_14_gram16_right : Option (Grid 12) := box18116_14_gram16_rightRows.map Grid.ofRows
private theorem box18116_14_gram16_right_eq : splitChild? row18116Orientation.signs box18116_14_gram16_run32 0 0 4 6 (-133169042995008) true = box18116_14_gram16_right := by decide +kernel

private theorem box18116_14_gram17_run : box18116_14_gram16_left.bind (run row18116Orientation.signs 0 0x0) = box18116_14_gram16_left :=
  run_from_zero row18116Orientation.signs 0 box18116_14_gram16_left

private def box18116_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_14_gram16_left 0 0 0 6 (148373575122561) false).map Grid.toRows)
private def box18116_14_gram17_left : Option (Grid 12) := box18116_14_gram17_leftRows.map Grid.ofRows
private theorem box18116_14_gram17_left_eq : splitChild? row18116Orientation.signs box18116_14_gram16_left 0 0 0 6 (148373575122561) false = box18116_14_gram17_left := by decide +kernel

private def box18116_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_14_gram16_left 0 0 0 6 (148373575122561) true).map Grid.toRows)
private def box18116_14_gram17_right : Option (Grid 12) := box18116_14_gram17_rightRows.map Grid.ofRows
private theorem box18116_14_gram17_right_eq : splitChild? row18116Orientation.signs box18116_14_gram16_left 0 0 0 6 (148373575122561) true = box18116_14_gram17_right := by decide +kernel

private theorem box18116_14_gram18_run : box18116_14_gram17_left.bind (run row18116Orientation.signs 0 0x0) = box18116_14_gram17_left :=
  run_from_zero row18116Orientation.signs 0 box18116_14_gram17_left

private def box18116_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_14_gram17_left 0 0 4 6 (-171249232368757) false).map Grid.toRows)
private def box18116_14_gram18_left : Option (Grid 12) := box18116_14_gram18_leftRows.map Grid.ofRows
private theorem box18116_14_gram18_left_eq : splitChild? row18116Orientation.signs box18116_14_gram17_left 0 0 4 6 (-171249232368757) false = box18116_14_gram18_left := by decide +kernel

private def box18116_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_14_gram17_left 0 0 4 6 (-171249232368757) true).map Grid.toRows)
private def box18116_14_gram18_right : Option (Grid 12) := box18116_14_gram18_rightRows.map Grid.ofRows
private theorem box18116_14_gram18_right_eq : splitChild? row18116Orientation.signs box18116_14_gram17_left 0 0 4 6 (-171249232368757) true = box18116_14_gram18_right := by decide +kernel

private def box18116_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_14_gram18_left.bind (run row18116Orientation.signs 7 0xb697b39782968394986492636340))).map Grid.toRows)
private def box18116_14_gram19_run0 : Option (Grid 12) := box18116_14_gram19_run0Rows.map Grid.ofRows
private theorem box18116_14_gram19_run0_eq : (box18116_14_gram18_left.bind (run row18116Orientation.signs 7 0xb697b39782968394986492636340)) = box18116_14_gram19_run0 := by decide +kernel

private theorem box18116_14_gram19_run : box18116_14_gram18_left.bind (run row18116Orientation.signs 7 0xb697b39782968394986492636340) = box18116_14_gram19_run0 :=
  box18116_14_gram19_run0_eq

private def box18116_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_14_gram19_run0 0 0 0 6 (128441386677353) false).map Grid.toRows)
private def box18116_14_gram19_left : Option (Grid 12) := box18116_14_gram19_leftRows.map Grid.ofRows
private theorem box18116_14_gram19_left_eq : splitChild? row18116Orientation.signs box18116_14_gram19_run0 0 0 0 6 (128441386677353) false = box18116_14_gram19_left := by decide +kernel

private def box18116_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_14_gram19_run0 0 0 0 6 (128441386677353) true).map Grid.toRows)
private def box18116_14_gram19_right : Option (Grid 12) := box18116_14_gram19_rightRows.map Grid.ofRows
private theorem box18116_14_gram19_right_eq : splitChild? row18116Orientation.signs box18116_14_gram19_run0 0 0 0 6 (128441386677353) true = box18116_14_gram19_right := by decide +kernel

private def box18116_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_14_gram19_left.bind (run row18116Orientation.signs 32 0xa053a352a052a25153215021a2403240214021304210a387a187a0874286a274a074a1547143214370438062a05282717480a74032407430723021305410831042104286a265a0747263215370438062a052653250218290748098403240213042104286a2659263215380626532904182909840324042868062913282718071829072607430926372639063706380626340))).map Grid.toRows)
private def box18116_14_gram20_run0 : Option (Grid 12) := box18116_14_gram20_run0Rows.map Grid.ofRows
private theorem box18116_14_gram20_run0_eq : (box18116_14_gram19_left.bind (run row18116Orientation.signs 32 0xa053a352a052a25153215021a2403240214021304210a387a187a0874286a274a074a1547143214370438062a05282717480a74032407430723021305410831042104286a265a0747263215370438062a052653250218290748098403240213042104286a2659263215380626532904182909840324042868062913282718071829072607430926372639063706380626340)) = box18116_14_gram20_run0 := by decide +kernel

private def box18116_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_14_gram20_run0.bind (run row18116Orientation.signs 32 0xa053a352a052a25153215021a2403240214021304210a387a187a0874286a274a074a1547143214370438062a05282717480a74032407430723021305410831042104286a265a0747263215370438062a052))).map Grid.toRows)
private def box18116_14_gram20_run32 : Option (Grid 12) := box18116_14_gram20_run32Rows.map Grid.ofRows
private theorem box18116_14_gram20_run32_eq : (box18116_14_gram20_run0.bind (run row18116Orientation.signs 32 0xa053a352a052a25153215021a2403240214021304210a387a187a0874286a274a074a1547143214370438062a05282717480a74032407430723021305410831042104286a265a0747263215370438062a052)) = box18116_14_gram20_run32 := by decide +kernel

private def box18116_14_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_14_gram20_run32.bind (run row18116Orientation.signs 9 0xa053a352a052a25153215021a24032402140))).map Grid.toRows)
private def box18116_14_gram20_run64 : Option (Grid 12) := box18116_14_gram20_run64Rows.map Grid.ofRows
private theorem box18116_14_gram20_run64_eq : (box18116_14_gram20_run32.bind (run row18116Orientation.signs 9 0xa053a352a052a25153215021a24032402140)) = box18116_14_gram20_run64 := by decide +kernel

private theorem box18116_14_gram20_run : box18116_14_gram19_left.bind (run row18116Orientation.signs 73 0xa053a352a052a25153215021a2403240214021304210a387a187a0874286a274a074a1547143214370438062a05282717480a74032407430723021305410831042104286a265a0747263215370438062a052653250218290748098403240213042104286a2659263215380626532904182909840324042868062913282718071829072607430926372639063706380626340) = box18116_14_gram20_run64 :=
  run_from_eq row18116Orientation.signs 32 41 0xa053a352a052a25153215021a2403240214021304210a387a187a0874286a274a074a1547143214370438062a05282717480a74032407430723021305410831042104286a265a0747263215370438062a052653250218290748098403240213042104286a2659263215380626532904182909840324042868062913282718071829072607430926372639063706380626340 box18116_14_gram20_run0_eq (run_from_eq row18116Orientation.signs 32 9 0xa053a352a052a25153215021a2403240214021304210a387a187a0874286a274a074a1547143214370438062a05282717480a74032407430723021305410831042104286a265a0747263215370438062a052 box18116_14_gram20_run32_eq (box18116_14_gram20_run64_eq))

def box18116_14_gram20 : Tree 12 := .close 73 0xa053a352a052a25153215021a2403240214021304210a387a187a0874286a274a074a1547143214370438062a05282717480a74032407430723021305410831042104286a265a0747263215370438062a052653250218290748098403240213042104286a2659263215380626532904182909840324042868062913282718071829072607430926372639063706380626340
private theorem box18116_14_gram20_checked : box18116_14_gram20.checkToFrom row18116Orientation.signs (fun _ => false) box18116_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box18116_14_gram20_run (by decide +kernel)

private def box18116_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_14_gram19_right.bind (run row18116Orientation.signs 32 0x705454737463706376537453748075baa765a693b563a7438062a3528290541075bab697b397a3878396a265a7b49763b56375637463926390637063906280625062653263406320))).map Grid.toRows)
private def box18116_14_gram21_run0 : Option (Grid 12) := box18116_14_gram21_run0Rows.map Grid.ofRows
private theorem box18116_14_gram21_run0_eq : (box18116_14_gram19_right.bind (run row18116Orientation.signs 32 0x705454737463706376537453748075baa765a693b563a7438062a3528290541075bab697b397a3878396a265a7b49763b56375637463926390637063906280625062653263406320)) = box18116_14_gram21_run0 := by decide +kernel

private def box18116_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_14_gram21_run0.bind (run row18116Orientation.signs 4 0x7054547374637063))).map Grid.toRows)
private def box18116_14_gram21_run32 : Option (Grid 12) := box18116_14_gram21_run32Rows.map Grid.ofRows
private theorem box18116_14_gram21_run32_eq : (box18116_14_gram21_run0.bind (run row18116Orientation.signs 4 0x7054547374637063)) = box18116_14_gram21_run32 := by decide +kernel

private theorem box18116_14_gram21_run : box18116_14_gram19_right.bind (run row18116Orientation.signs 36 0x705454737463706376537453748075baa765a693b563a7438062a3528290541075bab697b397a3878396a265a7b49763b56375637463926390637063906280625062653263406320) = box18116_14_gram21_run32 :=
  run_from_eq row18116Orientation.signs 32 4 0x705454737463706376537453748075baa765a693b563a7438062a3528290541075bab697b397a3878396a265a7b49763b56375637463926390637063906280625062653263406320 box18116_14_gram21_run0_eq (box18116_14_gram21_run32_eq)

def box18116_14_gram21 : Tree 12 := .close 36 0x705454737463706376537453748075baa765a693b563a7438062a3528290541075bab697b397a3878396a265a7b49763b56375637463926390637063906280625062653263406320
private theorem box18116_14_gram21_checked : box18116_14_gram21.checkToFrom row18116Orientation.signs (fun _ => false) box18116_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box18116_14_gram21_run (by decide +kernel)

def box18116_14_gram19 : Tree 12 := .split 7 0xb697b39782968394986492636340 0 6 (128441386677353) box18116_14_gram20 box18116_14_gram21
private theorem box18116_14_gram19_checked : box18116_14_gram19.checkToFrom row18116Orientation.signs (fun _ => false) box18116_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box18116_14_gram19_run box18116_14_gram19_left_eq box18116_14_gram19_right_eq box18116_14_gram20_checked box18116_14_gram21_checked

private def box18116_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_14_gram18_right.bind (run row18116Orientation.signs 17 0x42104286829492642143423132402130642042104286829492632153324042969864))).map Grid.toRows)
private def box18116_14_gram22_run0 : Option (Grid 12) := box18116_14_gram22_run0Rows.map Grid.ofRows
private theorem box18116_14_gram22_run0_eq : (box18116_14_gram18_right.bind (run row18116Orientation.signs 17 0x42104286829492642143423132402130642042104286829492632153324042969864)) = box18116_14_gram22_run0 := by decide +kernel

private theorem box18116_14_gram22_run : box18116_14_gram18_right.bind (run row18116Orientation.signs 17 0x42104286829492642143423132402130642042104286829492632153324042969864) = box18116_14_gram22_run0 :=
  box18116_14_gram22_run0_eq

def box18116_14_gram22 : Tree 12 := .close 17 0x42104286829492642143423132402130642042104286829492632153324042969864
private theorem box18116_14_gram22_checked : box18116_14_gram22.checkToFrom row18116Orientation.signs (fun _ => false) box18116_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box18116_14_gram22_run (by decide +kernel)

def box18116_14_gram18 : Tree 12 := .split 0 0x0 4 6 (-171249232368757) box18116_14_gram19 box18116_14_gram22
private theorem box18116_14_gram18_checked : box18116_14_gram18.checkToFrom row18116Orientation.signs (fun _ => false) box18116_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box18116_14_gram18_run box18116_14_gram18_left_eq box18116_14_gram18_right_eq box18116_14_gram19_checked box18116_14_gram22_checked

private def box18116_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_14_gram17_right.bind (run row18116Orientation.signs 17 0x40a5a043a352a05254105310a3b7b397b376a265a7b4b69397637463506265326320))).map Grid.toRows)
private def box18116_14_gram23_run0 : Option (Grid 12) := box18116_14_gram23_run0Rows.map Grid.ofRows
private theorem box18116_14_gram23_run0_eq : (box18116_14_gram17_right.bind (run row18116Orientation.signs 17 0x40a5a043a352a05254105310a3b7b397b376a265a7b4b69397637463506265326320)) = box18116_14_gram23_run0 := by decide +kernel

private theorem box18116_14_gram23_run : box18116_14_gram17_right.bind (run row18116Orientation.signs 17 0x40a5a043a352a05254105310a3b7b397b376a265a7b4b69397637463506265326320) = box18116_14_gram23_run0 :=
  box18116_14_gram23_run0_eq

def box18116_14_gram23 : Tree 12 := .close 17 0x40a5a043a352a05254105310a3b7b397b376a265a7b4b69397637463506265326320
private theorem box18116_14_gram23_checked : box18116_14_gram23.checkToFrom row18116Orientation.signs (fun _ => false) box18116_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box18116_14_gram23_run (by decide +kernel)

def box18116_14_gram17 : Tree 12 := .split 0 0x0 0 6 (148373575122561) box18116_14_gram18 box18116_14_gram23
private theorem box18116_14_gram17_checked : box18116_14_gram17.checkToFrom row18116Orientation.signs (fun _ => false) box18116_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box18116_14_gram17_run box18116_14_gram17_left_eq box18116_14_gram17_right_eq box18116_14_gram18_checked box18116_14_gram23_checked

private def box18116_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_14_gram16_right.bind (run row18116Orientation.signs 4 0x4296928682949864))).map Grid.toRows)
private def box18116_14_gram24_run0 : Option (Grid 12) := box18116_14_gram24_run0Rows.map Grid.ofRows
private theorem box18116_14_gram24_run0_eq : (box18116_14_gram16_right.bind (run row18116Orientation.signs 4 0x4296928682949864)) = box18116_14_gram24_run0 := by decide +kernel

private theorem box18116_14_gram24_run : box18116_14_gram16_right.bind (run row18116Orientation.signs 4 0x4296928682949864) = box18116_14_gram24_run0 :=
  box18116_14_gram24_run0_eq

def box18116_14_gram24 : Tree 12 := .close 4 0x4296928682949864
private theorem box18116_14_gram24_checked : box18116_14_gram24.checkToFrom row18116Orientation.signs (fun _ => false) box18116_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box18116_14_gram24_run (by decide +kernel)

def box18116_14_gram16 : Tree 12 := .split 34 0x9263421063979763213032106397976321533210502121303210639797632153213032106397976321532130321063979763215321303210639721535062213063203210 4 6 (-133169042995008) box18116_14_gram17 box18116_14_gram24
private theorem box18116_14_gram16_checked : box18116_14_gram16.checkToFrom row18116Orientation.signs (fun _ => false) box18116_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box18116_14_gram16_run box18116_14_gram16_left_eq box18116_14_gram16_right_eq box18116_14_gram17_checked box18116_14_gram24_checked

def box18116_14_gram0 : Tree 12 := .split 25 0x423121303210215321303210215354a142302130321098a4a394749342532153904374817081a04180417531723021303210 0 6 (108509198232146) box18116_14_gram1 box18116_14_gram16
private theorem box18116_14_gram0_checked : box18116_14_gram0.checkToFrom row18116Orientation.signs (fun _ => false) box18116_14_start = true :=
  Tree.checkToFrom_split_eq box18116_14_gram0_run box18116_14_gram0_left_eq box18116_14_gram0_right_eq box18116_14_gram1_checked box18116_14_gram16_checked

def box18116_14 : CoherenceTree 12 := .box box18116_14_gram0

theorem box18116_14_checked : box18116_14.withAngles row18116Pattern row18116Orientation.signs row18116Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18116Pattern) (s := row18116Orientation.signs) (cuts := row18116Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box18116_14_gram0)
    box18116_14_start_eq box18116_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
