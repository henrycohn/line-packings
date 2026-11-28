module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26369 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26369_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26369Pattern row26369Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box26369_6_start : Option (Grid 12) := box26369_6_startRows.map Grid.ofRows
private theorem box26369_6_start_eq : (some (angleStart row26369Pattern row26369Cuts (206004498580110, 206373934487043))) = box26369_6_start := by decide +kernel

private def box26369_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_start.bind (run row26369Orientation.signs 5 0x549391539043a8b28531))).map Grid.toRows)
private def box26369_6_gram0_run0 : Option (Grid 12) := box26369_6_gram0_run0Rows.map Grid.ofRows
private theorem box26369_6_gram0_run0_eq : (box26369_6_start.bind (run row26369Orientation.signs 5 0x549391539043a8b28531)) = box26369_6_gram0_run0 := by decide +kernel

private theorem box26369_6_gram0_run : box26369_6_start.bind (run row26369Orientation.signs 5 0x549391539043a8b28531) = box26369_6_gram0_run0 :=
  box26369_6_gram0_run0_eq

private def box26369_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram0_run0 0 0 0 7 (113219021286510) false).map Grid.toRows)
private def box26369_6_gram0_left : Option (Grid 12) := box26369_6_gram0_leftRows.map Grid.ofRows
private theorem box26369_6_gram0_left_eq : splitChild? row26369Orientation.signs box26369_6_gram0_run0 0 0 0 7 (113219021286510) false = box26369_6_gram0_left := by decide +kernel

private def box26369_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram0_run0 0 0 0 7 (113219021286510) true).map Grid.toRows)
private def box26369_6_gram0_right : Option (Grid 12) := box26369_6_gram0_rightRows.map Grid.ofRows
private theorem box26369_6_gram0_right_eq : splitChild? row26369Orientation.signs box26369_6_gram0_run0 0 0 0 7 (113219021286510) true = box26369_6_gram0_right := by decide +kernel

private theorem box26369_6_gram1_run : box26369_6_gram0_left.bind (run row26369Orientation.signs 0 0x0) = box26369_6_gram0_left :=
  run_from_zero row26369Orientation.signs 0 box26369_6_gram0_left

private def box26369_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram0_left 0 0 4 7 (-113219021286511) false).map Grid.toRows)
private def box26369_6_gram1_left : Option (Grid 12) := box26369_6_gram1_leftRows.map Grid.ofRows
private theorem box26369_6_gram1_left_eq : splitChild? row26369Orientation.signs box26369_6_gram0_left 0 0 4 7 (-113219021286511) false = box26369_6_gram1_left := by decide +kernel

private def box26369_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram0_left 0 0 4 7 (-113219021286511) true).map Grid.toRows)
private def box26369_6_gram1_right : Option (Grid 12) := box26369_6_gram1_rightRows.map Grid.ofRows
private theorem box26369_6_gram1_right_eq : splitChild? row26369Orientation.signs box26369_6_gram0_left 0 0 4 7 (-113219021286511) true = box26369_6_gram1_right := by decide +kernel

private def box26369_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram1_left.bind (run row26369Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26369_6_gram2_run0 : Option (Grid 12) := box26369_6_gram2_run0Rows.map Grid.ofRows
private theorem box26369_6_gram2_run0_eq : (box26369_6_gram1_left.bind (run row26369Orientation.signs 1 0x7340)) = box26369_6_gram2_run0 := by decide +kernel

private theorem box26369_6_gram2_run : box26369_6_gram1_left.bind (run row26369Orientation.signs 1 0x7340) = box26369_6_gram2_run0 :=
  box26369_6_gram2_run0_eq

private def box26369_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram2_run0 0 0 0 7 (66641564686244) false).map Grid.toRows)
private def box26369_6_gram2_left : Option (Grid 12) := box26369_6_gram2_leftRows.map Grid.ofRows
private theorem box26369_6_gram2_left_eq : splitChild? row26369Orientation.signs box26369_6_gram2_run0 0 0 0 7 (66641564686244) false = box26369_6_gram2_left := by decide +kernel

private def box26369_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram2_run0 0 0 0 7 (66641564686244) true).map Grid.toRows)
private def box26369_6_gram2_right : Option (Grid 12) := box26369_6_gram2_rightRows.map Grid.ofRows
private theorem box26369_6_gram2_right_eq : splitChild? row26369Orientation.signs box26369_6_gram2_run0 0 0 0 7 (66641564686244) true = box26369_6_gram2_right := by decide +kernel

private def box26369_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram2_left.bind (run row26369Orientation.signs 9 0xa195a975a175917575937340714074307130))).map Grid.toRows)
private def box26369_6_gram3_run0 : Option (Grid 12) := box26369_6_gram3_run0Rows.map Grid.ofRows
private theorem box26369_6_gram3_run0_eq : (box26369_6_gram2_left.bind (run row26369Orientation.signs 9 0xa195a975a175917575937340714074307130)) = box26369_6_gram3_run0 := by decide +kernel

private theorem box26369_6_gram3_run : box26369_6_gram2_left.bind (run row26369Orientation.signs 9 0xa195a975a175917575937340714074307130) = box26369_6_gram3_run0 :=
  box26369_6_gram3_run0_eq

def box26369_6_gram3 : Tree 12 := .close 9 0xa195a975a175917575937340714074307130
private theorem box26369_6_gram3_checked : box26369_6_gram3.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box26369_6_gram3_run (by decide +kernel)

private def box26369_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram2_right.bind (run row26369Orientation.signs 2 0x71309072))).map Grid.toRows)
private def box26369_6_gram4_run0 : Option (Grid 12) := box26369_6_gram4_run0Rows.map Grid.ofRows
private theorem box26369_6_gram4_run0_eq : (box26369_6_gram2_right.bind (run row26369Orientation.signs 2 0x71309072)) = box26369_6_gram4_run0 := by decide +kernel

private theorem box26369_6_gram4_run : box26369_6_gram2_right.bind (run row26369Orientation.signs 2 0x71309072) = box26369_6_gram4_run0 :=
  box26369_6_gram4_run0_eq

private def box26369_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram4_run0 0 0 4 7 (-159053855663654) false).map Grid.toRows)
private def box26369_6_gram4_left : Option (Grid 12) := box26369_6_gram4_leftRows.map Grid.ofRows
private theorem box26369_6_gram4_left_eq : splitChild? row26369Orientation.signs box26369_6_gram4_run0 0 0 4 7 (-159053855663654) false = box26369_6_gram4_left := by decide +kernel

private def box26369_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram4_run0 0 0 4 7 (-159053855663654) true).map Grid.toRows)
private def box26369_6_gram4_right : Option (Grid 12) := box26369_6_gram4_rightRows.map Grid.ofRows
private theorem box26369_6_gram4_right_eq : splitChild? row26369Orientation.signs box26369_6_gram4_run0 0 0 4 7 (-159053855663654) true = box26369_6_gram4_right := by decide +kernel

private def box26369_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340))).map Grid.toRows)
private def box26369_6_gram5_run0 : Option (Grid 12) := box26369_6_gram5_run0Rows.map Grid.ofRows
private theorem box26369_6_gram5_run0_eq : (box26369_6_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340)) = box26369_6_gram5_run0 := by decide +kernel

private theorem box26369_6_gram5_run : box26369_6_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340) = box26369_6_gram5_run0 :=
  box26369_6_gram5_run0_eq

def box26369_6_gram5 : Tree 12 := .close 5 0x71959184759384737340
private theorem box26369_6_gram5_checked : box26369_6_gram5.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box26369_6_gram5_run (by decide +kernel)

private def box26369_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram4_right.bind (run row26369Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box26369_6_gram6_run0 : Option (Grid 12) := box26369_6_gram6_run0Rows.map Grid.ofRows
private theorem box26369_6_gram6_run0_eq : (box26369_6_gram4_right.bind (run row26369Orientation.signs 2 0x70949074)) = box26369_6_gram6_run0 := by decide +kernel

private theorem box26369_6_gram6_run : box26369_6_gram4_right.bind (run row26369Orientation.signs 2 0x70949074) = box26369_6_gram6_run0 :=
  box26369_6_gram6_run0_eq

def box26369_6_gram6 : Tree 12 := .close 2 0x70949074
private theorem box26369_6_gram6_checked : box26369_6_gram6.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box26369_6_gram6_run (by decide +kernel)

def box26369_6_gram4 : Tree 12 := .split 2 0x71309072 4 7 (-159053855663654) box26369_6_gram5 box26369_6_gram6
private theorem box26369_6_gram4_checked : box26369_6_gram4.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box26369_6_gram4_run box26369_6_gram4_left_eq box26369_6_gram4_right_eq box26369_6_gram5_checked box26369_6_gram6_checked

def box26369_6_gram2 : Tree 12 := .split 1 0x7340 0 7 (66641564686244) box26369_6_gram3 box26369_6_gram4
private theorem box26369_6_gram2_checked : box26369_6_gram2.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box26369_6_gram2_run box26369_6_gram2_left_eq box26369_6_gram2_right_eq box26369_6_gram3_checked box26369_6_gram4_checked

private theorem box26369_6_gram7_run : box26369_6_gram1_right.bind (run row26369Orientation.signs 0 0x0) = box26369_6_gram1_right :=
  run_from_zero row26369Orientation.signs 0 box26369_6_gram1_right

private def box26369_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram1_right 0 0 4 7 (-66641564686245) false).map Grid.toRows)
private def box26369_6_gram7_left : Option (Grid 12) := box26369_6_gram7_leftRows.map Grid.ofRows
private theorem box26369_6_gram7_left_eq : splitChild? row26369Orientation.signs box26369_6_gram1_right 0 0 4 7 (-66641564686245) false = box26369_6_gram7_left := by decide +kernel

private def box26369_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram1_right 0 0 4 7 (-66641564686245) true).map Grid.toRows)
private def box26369_6_gram7_right : Option (Grid 12) := box26369_6_gram7_rightRows.map Grid.ofRows
private theorem box26369_6_gram7_right_eq : splitChild? row26369Orientation.signs box26369_6_gram1_right 0 0 4 7 (-66641564686245) true = box26369_6_gram7_right := by decide +kernel

private def box26369_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram7_left.bind (run row26369Orientation.signs 6 0x704171407041713071947340))).map Grid.toRows)
private def box26369_6_gram8_run0 : Option (Grid 12) := box26369_6_gram8_run0Rows.map Grid.ofRows
private theorem box26369_6_gram8_run0_eq : (box26369_6_gram7_left.bind (run row26369Orientation.signs 6 0x704171407041713071947340)) = box26369_6_gram8_run0 := by decide +kernel

private theorem box26369_6_gram8_run : box26369_6_gram7_left.bind (run row26369Orientation.signs 6 0x704171407041713071947340) = box26369_6_gram8_run0 :=
  box26369_6_gram8_run0_eq

private def box26369_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram8_run0 0 0 0 7 (86193831392374) false).map Grid.toRows)
private def box26369_6_gram8_left : Option (Grid 12) := box26369_6_gram8_leftRows.map Grid.ofRows
private theorem box26369_6_gram8_left_eq : splitChild? row26369Orientation.signs box26369_6_gram8_run0 0 0 0 7 (86193831392374) false = box26369_6_gram8_left := by decide +kernel

private def box26369_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram8_run0 0 0 0 7 (86193831392374) true).map Grid.toRows)
private def box26369_6_gram8_right : Option (Grid 12) := box26369_6_gram8_rightRows.map Grid.ofRows
private theorem box26369_6_gram8_right_eq : splitChild? row26369Orientation.signs box26369_6_gram8_run0 0 0 0 7 (86193831392374) true = box26369_6_gram8_right := by decide +kernel

private def box26369_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram8_left.bind (run row26369Orientation.signs 6 0x719491545471754171407410))).map Grid.toRows)
private def box26369_6_gram9_run0 : Option (Grid 12) := box26369_6_gram9_run0Rows.map Grid.ofRows
private theorem box26369_6_gram9_run0_eq : (box26369_6_gram8_left.bind (run row26369Orientation.signs 6 0x719491545471754171407410)) = box26369_6_gram9_run0 := by decide +kernel

private theorem box26369_6_gram9_run : box26369_6_gram8_left.bind (run row26369Orientation.signs 6 0x719491545471754171407410) = box26369_6_gram9_run0 :=
  box26369_6_gram9_run0_eq

def box26369_6_gram9 : Tree 12 := .close 6 0x719491545471754171407410
private theorem box26369_6_gram9_checked : box26369_6_gram9.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box26369_6_gram9_run (by decide +kernel)

private def box26369_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram8_right.bind (run row26369Orientation.signs 29 0x40977094907292838270809390729281827080939072928182708093804390729281847082702130809380738043907284718271327073407140))).map Grid.toRows)
private def box26369_6_gram10_run0 : Option (Grid 12) := box26369_6_gram10_run0Rows.map Grid.ofRows
private theorem box26369_6_gram10_run0_eq : (box26369_6_gram8_right.bind (run row26369Orientation.signs 29 0x40977094907292838270809390729281827080939072928182708093804390729281847082702130809380738043907284718271327073407140)) = box26369_6_gram10_run0 := by decide +kernel

private theorem box26369_6_gram10_run : box26369_6_gram8_right.bind (run row26369Orientation.signs 29 0x40977094907292838270809390729281827080939072928182708093804390729281847082702130809380738043907284718271327073407140) = box26369_6_gram10_run0 :=
  box26369_6_gram10_run0_eq

def box26369_6_gram10 : Tree 12 := .close 29 0x40977094907292838270809390729281827080939072928182708093804390729281847082702130809380738043907284718271327073407140
private theorem box26369_6_gram10_checked : box26369_6_gram10.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box26369_6_gram10_run (by decide +kernel)

def box26369_6_gram8 : Tree 12 := .split 6 0x704171407041713071947340 0 7 (86193831392374) box26369_6_gram9 box26369_6_gram10
private theorem box26369_6_gram8_checked : box26369_6_gram8.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box26369_6_gram8_run box26369_6_gram8_left_eq box26369_6_gram8_right_eq box26369_6_gram9_checked box26369_6_gram10_checked

private def box26369_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram7_right.bind (run row26369Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26369_6_gram11_run0 : Option (Grid 12) := box26369_6_gram11_run0Rows.map Grid.ofRows
private theorem box26369_6_gram11_run0_eq : (box26369_6_gram7_right.bind (run row26369Orientation.signs 1 0x7340)) = box26369_6_gram11_run0 := by decide +kernel

private theorem box26369_6_gram11_run : box26369_6_gram7_right.bind (run row26369Orientation.signs 1 0x7340) = box26369_6_gram11_run0 :=
  box26369_6_gram11_run0_eq

private def box26369_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram11_run0 0 0 0 7 (66641564686244) false).map Grid.toRows)
private def box26369_6_gram11_left : Option (Grid 12) := box26369_6_gram11_leftRows.map Grid.ofRows
private theorem box26369_6_gram11_left_eq : splitChild? row26369Orientation.signs box26369_6_gram11_run0 0 0 0 7 (66641564686244) false = box26369_6_gram11_left := by decide +kernel

private def box26369_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram11_run0 0 0 0 7 (66641564686244) true).map Grid.toRows)
private def box26369_6_gram11_right : Option (Grid 12) := box26369_6_gram11_rightRows.map Grid.ofRows
private theorem box26369_6_gram11_right_eq : splitChild? row26369Orientation.signs box26369_6_gram11_run0 0 0 0 7 (66641564686244) true = box26369_6_gram11_right := by decide +kernel

private def box26369_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram11_left.bind (run row26369Orientation.signs 24 0x712071947043917271429281742142708230423071302130732032102130321091742174807382713270734071407130))).map Grid.toRows)
private def box26369_6_gram12_run0 : Option (Grid 12) := box26369_6_gram12_run0Rows.map Grid.ofRows
private theorem box26369_6_gram12_run0_eq : (box26369_6_gram11_left.bind (run row26369Orientation.signs 24 0x712071947043917271429281742142708230423071302130732032102130321091742174807382713270734071407130)) = box26369_6_gram12_run0 := by decide +kernel

private theorem box26369_6_gram12_run : box26369_6_gram11_left.bind (run row26369Orientation.signs 24 0x712071947043917271429281742142708230423071302130732032102130321091742174807382713270734071407130) = box26369_6_gram12_run0 :=
  box26369_6_gram12_run0_eq

def box26369_6_gram12 : Tree 12 := .close 24 0x712071947043917271429281742142708230423071302130732032102130321091742174807382713270734071407130
private theorem box26369_6_gram12_checked : box26369_6_gram12.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box26369_6_gram12_run (by decide +kernel)

private def box26369_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram11_right.bind (run row26369Orientation.signs 13 0x8043847032108093907221303210927421744270327073407130))).map Grid.toRows)
private def box26369_6_gram13_run0 : Option (Grid 12) := box26369_6_gram13_run0Rows.map Grid.ofRows
private theorem box26369_6_gram13_run0_eq : (box26369_6_gram11_right.bind (run row26369Orientation.signs 13 0x8043847032108093907221303210927421744270327073407130)) = box26369_6_gram13_run0 := by decide +kernel

private theorem box26369_6_gram13_run : box26369_6_gram11_right.bind (run row26369Orientation.signs 13 0x8043847032108093907221303210927421744270327073407130) = box26369_6_gram13_run0 :=
  box26369_6_gram13_run0_eq

private def box26369_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram13_run0 0 0 4 7 (-43352836386112) false).map Grid.toRows)
private def box26369_6_gram13_left : Option (Grid 12) := box26369_6_gram13_leftRows.map Grid.ofRows
private theorem box26369_6_gram13_left_eq : splitChild? row26369Orientation.signs box26369_6_gram13_run0 0 0 4 7 (-43352836386112) false = box26369_6_gram13_left := by decide +kernel

private def box26369_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram13_run0 0 0 4 7 (-43352836386112) true).map Grid.toRows)
private def box26369_6_gram13_right : Option (Grid 12) := box26369_6_gram13_rightRows.map Grid.ofRows
private theorem box26369_6_gram13_right_eq : splitChild? row26369Orientation.signs box26369_6_gram13_run0 0 0 4 7 (-43352836386112) true = box26369_6_gram13_right := by decide +kernel

private def box26369_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram13_left.bind (run row26369Orientation.signs 20 0x71a5a195a982a1829172928182712170714071947094915490725471704154977194917475417140))).map Grid.toRows)
private def box26369_6_gram14_run0 : Option (Grid 12) := box26369_6_gram14_run0Rows.map Grid.ofRows
private theorem box26369_6_gram14_run0_eq : (box26369_6_gram13_left.bind (run row26369Orientation.signs 20 0x71a5a195a982a1829172928182712170714071947094915490725471704154977194917475417140)) = box26369_6_gram14_run0 := by decide +kernel

private theorem box26369_6_gram14_run : box26369_6_gram13_left.bind (run row26369Orientation.signs 20 0x71a5a195a982a1829172928182712170714071947094915490725471704154977194917475417140) = box26369_6_gram14_run0 :=
  box26369_6_gram14_run0_eq

def box26369_6_gram14 : Tree 12 := .close 20 0x71a5a195a982a1829172928182712170714071947094915490725471704154977194917475417140
private theorem box26369_6_gram14_checked : box26369_6_gram14.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box26369_6_gram14_run (by decide +kernel)

private def box26369_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram13_right.bind (run row26369Orientation.signs 22 0x91858593985191408510509885a79072a82182702130a1959274917480438271754184704270327073407140))).map Grid.toRows)
private def box26369_6_gram15_run0 : Option (Grid 12) := box26369_6_gram15_run0Rows.map Grid.ofRows
private theorem box26369_6_gram15_run0_eq : (box26369_6_gram13_right.bind (run row26369Orientation.signs 22 0x91858593985191408510509885a79072a82182702130a1959274917480438271754184704270327073407140)) = box26369_6_gram15_run0 := by decide +kernel

private theorem box26369_6_gram15_run : box26369_6_gram13_right.bind (run row26369Orientation.signs 22 0x91858593985191408510509885a79072a82182702130a1959274917480438271754184704270327073407140) = box26369_6_gram15_run0 :=
  box26369_6_gram15_run0_eq

def box26369_6_gram15 : Tree 12 := .close 22 0x91858593985191408510509885a79072a82182702130a1959274917480438271754184704270327073407140
private theorem box26369_6_gram15_checked : box26369_6_gram15.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box26369_6_gram15_run (by decide +kernel)

def box26369_6_gram13 : Tree 12 := .split 13 0x8043847032108093907221303210927421744270327073407130 4 7 (-43352836386112) box26369_6_gram14 box26369_6_gram15
private theorem box26369_6_gram13_checked : box26369_6_gram13.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box26369_6_gram13_run box26369_6_gram13_left_eq box26369_6_gram13_right_eq box26369_6_gram14_checked box26369_6_gram15_checked

def box26369_6_gram11 : Tree 12 := .split 1 0x7340 0 7 (66641564686244) box26369_6_gram12 box26369_6_gram13
private theorem box26369_6_gram11_checked : box26369_6_gram11.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box26369_6_gram11_run box26369_6_gram11_left_eq box26369_6_gram11_right_eq box26369_6_gram12_checked box26369_6_gram13_checked

def box26369_6_gram7 : Tree 12 := .split 0 0x0 4 7 (-66641564686245) box26369_6_gram8 box26369_6_gram11
private theorem box26369_6_gram7_checked : box26369_6_gram7.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box26369_6_gram7_run box26369_6_gram7_left_eq box26369_6_gram7_right_eq box26369_6_gram8_checked box26369_6_gram11_checked

def box26369_6_gram1 : Tree 12 := .split 0 0x0 4 7 (-113219021286511) box26369_6_gram2 box26369_6_gram7
private theorem box26369_6_gram1_checked : box26369_6_gram1.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box26369_6_gram1_run box26369_6_gram1_left_eq box26369_6_gram1_right_eq box26369_6_gram2_checked box26369_6_gram7_checked

private theorem box26369_6_gram16_run : box26369_6_gram0_right.bind (run row26369Orientation.signs 0 0x0) = box26369_6_gram0_right :=
  run_from_zero row26369Orientation.signs 0 box26369_6_gram0_right

private def box26369_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram0_right 0 0 4 7 (-113219021286511) false).map Grid.toRows)
private def box26369_6_gram16_left : Option (Grid 12) := box26369_6_gram16_leftRows.map Grid.ofRows
private theorem box26369_6_gram16_left_eq : splitChild? row26369Orientation.signs box26369_6_gram0_right 0 0 4 7 (-113219021286511) false = box26369_6_gram16_left := by decide +kernel

private def box26369_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram0_right 0 0 4 7 (-113219021286511) true).map Grid.toRows)
private def box26369_6_gram16_right : Option (Grid 12) := box26369_6_gram16_rightRows.map Grid.ofRows
private theorem box26369_6_gram16_right_eq : splitChild? row26369Orientation.signs box26369_6_gram0_right 0 0 4 7 (-113219021286511) true = box26369_6_gram16_right := by decide +kernel

private theorem box26369_6_gram17_run : box26369_6_gram16_left.bind (run row26369Orientation.signs 0 0x0) = box26369_6_gram16_left :=
  run_from_zero row26369Orientation.signs 0 box26369_6_gram16_left

private def box26369_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram16_left 0 0 0 7 (159796477886776) false).map Grid.toRows)
private def box26369_6_gram17_left : Option (Grid 12) := box26369_6_gram17_leftRows.map Grid.ofRows
private theorem box26369_6_gram17_left_eq : splitChild? row26369Orientation.signs box26369_6_gram16_left 0 0 0 7 (159796477886776) false = box26369_6_gram17_left := by decide +kernel

private def box26369_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram16_left 0 0 0 7 (159796477886776) true).map Grid.toRows)
private def box26369_6_gram17_right : Option (Grid 12) := box26369_6_gram17_rightRows.map Grid.ofRows
private theorem box26369_6_gram17_right_eq : splitChild? row26369Orientation.signs box26369_6_gram16_left 0 0 0 7 (159796477886776) true = box26369_6_gram17_right := by decide +kernel

private theorem box26369_6_gram18_run : box26369_6_gram17_left.bind (run row26369Orientation.signs 0 0x0) = box26369_6_gram17_left :=
  run_from_zero row26369Orientation.signs 0 box26369_6_gram17_left

private def box26369_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram17_left 0 0 4 7 (-159796477886777) false).map Grid.toRows)
private def box26369_6_gram18_left : Option (Grid 12) := box26369_6_gram18_leftRows.map Grid.ofRows
private theorem box26369_6_gram18_left_eq : splitChild? row26369Orientation.signs box26369_6_gram17_left 0 0 4 7 (-159796477886777) false = box26369_6_gram18_left := by decide +kernel

private def box26369_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram17_left 0 0 4 7 (-159796477886777) true).map Grid.toRows)
private def box26369_6_gram18_right : Option (Grid 12) := box26369_6_gram18_rightRows.map Grid.ofRows
private theorem box26369_6_gram18_right_eq : splitChild? row26369Orientation.signs box26369_6_gram17_left 0 0 4 7 (-159796477886777) true = box26369_6_gram18_right := by decide +kernel

private def box26369_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram18_left.bind (run row26369Orientation.signs 7 0x71a5a195a9757184759384737340))).map Grid.toRows)
private def box26369_6_gram19_run0 : Option (Grid 12) := box26369_6_gram19_run0Rows.map Grid.ofRows
private theorem box26369_6_gram19_run0_eq : (box26369_6_gram18_left.bind (run row26369Orientation.signs 7 0x71a5a195a9757184759384737340)) = box26369_6_gram19_run0 := by decide +kernel

private theorem box26369_6_gram19_run : box26369_6_gram18_left.bind (run row26369Orientation.signs 7 0x71a5a195a9757184759384737340) = box26369_6_gram19_run0 :=
  box26369_6_gram19_run0_eq

def box26369_6_gram19 : Tree 12 := .close 7 0x71a5a195a9757184759384737340
private theorem box26369_6_gram19_checked : box26369_6_gram19.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box26369_6_gram19_run (by decide +kernel)

private theorem box26369_6_gram20_run : box26369_6_gram18_right.bind (run row26369Orientation.signs 0 0x0) = box26369_6_gram18_right :=
  run_from_zero row26369Orientation.signs 0 box26369_6_gram18_right

private def box26369_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram18_right 0 0 0 7 (136507749586643) false).map Grid.toRows)
private def box26369_6_gram20_left : Option (Grid 12) := box26369_6_gram20_leftRows.map Grid.ofRows
private theorem box26369_6_gram20_left_eq : splitChild? row26369Orientation.signs box26369_6_gram18_right 0 0 0 7 (136507749586643) false = box26369_6_gram20_left := by decide +kernel

private def box26369_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram18_right 0 0 0 7 (136507749586643) true).map Grid.toRows)
private def box26369_6_gram20_right : Option (Grid 12) := box26369_6_gram20_rightRows.map Grid.ofRows
private theorem box26369_6_gram20_right_eq : splitChild? row26369Orientation.signs box26369_6_gram18_right 0 0 0 7 (136507749586643) true = box26369_6_gram20_right := by decide +kernel

private def box26369_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram20_left.bind (run row26369Orientation.signs 7 0x9072924090749083807342707340))).map Grid.toRows)
private def box26369_6_gram21_run0 : Option (Grid 12) := box26369_6_gram21_run0Rows.map Grid.ofRows
private theorem box26369_6_gram21_run0_eq : (box26369_6_gram20_left.bind (run row26369Orientation.signs 7 0x9072924090749083807342707340)) = box26369_6_gram21_run0 := by decide +kernel

private theorem box26369_6_gram21_run : box26369_6_gram20_left.bind (run row26369Orientation.signs 7 0x9072924090749083807342707340) = box26369_6_gram21_run0 :=
  box26369_6_gram21_run0_eq

def box26369_6_gram21 : Tree 12 := .close 7 0x9072924090749083807342707340
private theorem box26369_6_gram21_checked : box26369_6_gram21.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box26369_6_gram21_run (by decide +kernel)

private def box26369_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram20_right.bind (run row26369Orientation.signs 7 0x7620607276949640908380737340))).map Grid.toRows)
private def box26369_6_gram22_run0 : Option (Grid 12) := box26369_6_gram22_run0Rows.map Grid.ofRows
private theorem box26369_6_gram22_run0_eq : (box26369_6_gram20_right.bind (run row26369Orientation.signs 7 0x7620607276949640908380737340)) = box26369_6_gram22_run0 := by decide +kernel

private theorem box26369_6_gram22_run : box26369_6_gram20_right.bind (run row26369Orientation.signs 7 0x7620607276949640908380737340) = box26369_6_gram22_run0 :=
  box26369_6_gram22_run0_eq

private def box26369_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram22_run0 0 0 4 7 (-136507749586644) false).map Grid.toRows)
private def box26369_6_gram22_left : Option (Grid 12) := box26369_6_gram22_leftRows.map Grid.ofRows
private theorem box26369_6_gram22_left_eq : splitChild? row26369Orientation.signs box26369_6_gram22_run0 0 0 4 7 (-136507749586644) false = box26369_6_gram22_left := by decide +kernel

private def box26369_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram22_run0 0 0 4 7 (-136507749586644) true).map Grid.toRows)
private def box26369_6_gram22_right : Option (Grid 12) := box26369_6_gram22_rightRows.map Grid.ofRows
private theorem box26369_6_gram22_right_eq : splitChild? row26369Orientation.signs box26369_6_gram22_run0 0 0 4 7 (-136507749586644) true = box26369_6_gram22_right := by decide +kernel

private def box26369_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram22_left.bind (run row26369Orientation.signs 6 0x907676946094967490747640))).map Grid.toRows)
private def box26369_6_gram23_run0 : Option (Grid 12) := box26369_6_gram23_run0Rows.map Grid.ofRows
private theorem box26369_6_gram23_run0_eq : (box26369_6_gram22_left.bind (run row26369Orientation.signs 6 0x907676946094967490747640)) = box26369_6_gram23_run0 := by decide +kernel

private theorem box26369_6_gram23_run : box26369_6_gram22_left.bind (run row26369Orientation.signs 6 0x907676946094967490747640) = box26369_6_gram23_run0 :=
  box26369_6_gram23_run0_eq

def box26369_6_gram23 : Tree 12 := .close 6 0x907676946094967490747640
private theorem box26369_6_gram23_checked : box26369_6_gram23.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box26369_6_gram23_run (by decide +kernel)

private def box26369_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram22_right.bind (run row26369Orientation.signs 3 0x976496707640))).map Grid.toRows)
private def box26369_6_gram24_run0 : Option (Grid 12) := box26369_6_gram24_run0Rows.map Grid.ofRows
private theorem box26369_6_gram24_run0_eq : (box26369_6_gram22_right.bind (run row26369Orientation.signs 3 0x976496707640)) = box26369_6_gram24_run0 := by decide +kernel

private theorem box26369_6_gram24_run : box26369_6_gram22_right.bind (run row26369Orientation.signs 3 0x976496707640) = box26369_6_gram24_run0 :=
  box26369_6_gram24_run0_eq

def box26369_6_gram24 : Tree 12 := .close 3 0x976496707640
private theorem box26369_6_gram24_checked : box26369_6_gram24.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box26369_6_gram24_run (by decide +kernel)

def box26369_6_gram22 : Tree 12 := .split 7 0x7620607276949640908380737340 4 7 (-136507749586644) box26369_6_gram23 box26369_6_gram24
private theorem box26369_6_gram22_checked : box26369_6_gram22.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box26369_6_gram22_run box26369_6_gram22_left_eq box26369_6_gram22_right_eq box26369_6_gram23_checked box26369_6_gram24_checked

def box26369_6_gram20 : Tree 12 := .split 0 0x0 0 7 (136507749586643) box26369_6_gram21 box26369_6_gram22
private theorem box26369_6_gram20_checked : box26369_6_gram20.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box26369_6_gram20_run box26369_6_gram20_left_eq box26369_6_gram20_right_eq box26369_6_gram21_checked box26369_6_gram22_checked

def box26369_6_gram18 : Tree 12 := .split 0 0x0 4 7 (-159796477886777) box26369_6_gram19 box26369_6_gram20
private theorem box26369_6_gram18_checked : box26369_6_gram18.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box26369_6_gram18_run box26369_6_gram18_left_eq box26369_6_gram18_right_eq box26369_6_gram19_checked box26369_6_gram20_checked

private def box26369_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram17_right.bind (run row26369Orientation.signs 4 0x9640908380747320))).map Grid.toRows)
private def box26369_6_gram25_run0 : Option (Grid 12) := box26369_6_gram25_run0Rows.map Grid.ofRows
private theorem box26369_6_gram25_run0_eq : (box26369_6_gram17_right.bind (run row26369Orientation.signs 4 0x9640908380747320)) = box26369_6_gram25_run0 := by decide +kernel

private theorem box26369_6_gram25_run : box26369_6_gram17_right.bind (run row26369Orientation.signs 4 0x9640908380747320) = box26369_6_gram25_run0 :=
  box26369_6_gram25_run0_eq

private def box26369_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram25_run0 0 0 4 7 (-159796477886777) false).map Grid.toRows)
private def box26369_6_gram25_left : Option (Grid 12) := box26369_6_gram25_leftRows.map Grid.ofRows
private theorem box26369_6_gram25_left_eq : splitChild? row26369Orientation.signs box26369_6_gram25_run0 0 0 4 7 (-159796477886777) false = box26369_6_gram25_left := by decide +kernel

private def box26369_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram25_run0 0 0 4 7 (-159796477886777) true).map Grid.toRows)
private def box26369_6_gram25_right : Option (Grid 12) := box26369_6_gram25_rightRows.map Grid.ofRows
private theorem box26369_6_gram25_right_eq : splitChild? row26369Orientation.signs box26369_6_gram25_run0 0 0 4 7 (-159796477886777) true = box26369_6_gram25_right := by decide +kernel

private def box26369_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram25_left.bind (run row26369Orientation.signs 6 0x719591847184759384737340))).map Grid.toRows)
private def box26369_6_gram26_run0 : Option (Grid 12) := box26369_6_gram26_run0Rows.map Grid.ofRows
private theorem box26369_6_gram26_run0_eq : (box26369_6_gram25_left.bind (run row26369Orientation.signs 6 0x719591847184759384737340)) = box26369_6_gram26_run0 := by decide +kernel

private theorem box26369_6_gram26_run : box26369_6_gram25_left.bind (run row26369Orientation.signs 6 0x719591847184759384737340) = box26369_6_gram26_run0 :=
  box26369_6_gram26_run0_eq

def box26369_6_gram26 : Tree 12 := .close 6 0x719591847184759384737340
private theorem box26369_6_gram26_checked : box26369_6_gram26.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box26369_6_gram26_run (by decide +kernel)

private def box26369_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram25_right.bind (run row26369Orientation.signs 1 0x7694))).map Grid.toRows)
private def box26369_6_gram27_run0 : Option (Grid 12) := box26369_6_gram27_run0Rows.map Grid.ofRows
private theorem box26369_6_gram27_run0_eq : (box26369_6_gram25_right.bind (run row26369Orientation.signs 1 0x7694)) = box26369_6_gram27_run0 := by decide +kernel

private theorem box26369_6_gram27_run : box26369_6_gram25_right.bind (run row26369Orientation.signs 1 0x7694) = box26369_6_gram27_run0 :=
  box26369_6_gram27_run0_eq

private def box26369_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram27_run0 0 0 0 7 (183085206186909) false).map Grid.toRows)
private def box26369_6_gram27_left : Option (Grid 12) := box26369_6_gram27_leftRows.map Grid.ofRows
private theorem box26369_6_gram27_left_eq : splitChild? row26369Orientation.signs box26369_6_gram27_run0 0 0 0 7 (183085206186909) false = box26369_6_gram27_left := by decide +kernel

private def box26369_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram27_run0 0 0 0 7 (183085206186909) true).map Grid.toRows)
private def box26369_6_gram27_right : Option (Grid 12) := box26369_6_gram27_rightRows.map Grid.ofRows
private theorem box26369_6_gram27_right_eq : splitChild? row26369Orientation.signs box26369_6_gram27_run0 0 0 0 7 (183085206186909) true = box26369_6_gram27_right := by decide +kernel

private def box26369_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram27_left.bind (run row26369Orientation.signs 19 0x6098869760977694967480939072607276424231964021404297928390838073827032707340))).map Grid.toRows)
private def box26369_6_gram28_run0 : Option (Grid 12) := box26369_6_gram28_run0Rows.map Grid.ofRows
private theorem box26369_6_gram28_run0_eq : (box26369_6_gram27_left.bind (run row26369Orientation.signs 19 0x6098869760977694967480939072607276424231964021404297928390838073827032707340)) = box26369_6_gram28_run0 := by decide +kernel

private theorem box26369_6_gram28_run : box26369_6_gram27_left.bind (run row26369Orientation.signs 19 0x6098869760977694967480939072607276424231964021404297928390838073827032707340) = box26369_6_gram28_run0 :=
  box26369_6_gram28_run0_eq

def box26369_6_gram28 : Tree 12 := .close 19 0x6098869760977694967480939072607276424231964021404297928390838073827032707340
private theorem box26369_6_gram28_checked : box26369_6_gram28.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box26369_6_gram28_run (by decide +kernel)

private def box26369_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram27_right.bind (run row26369Orientation.signs 7 0x4120429792838270327073407320))).map Grid.toRows)
private def box26369_6_gram29_run0 : Option (Grid 12) := box26369_6_gram29_run0Rows.map Grid.ofRows
private theorem box26369_6_gram29_run0_eq : (box26369_6_gram27_right.bind (run row26369Orientation.signs 7 0x4120429792838270327073407320)) = box26369_6_gram29_run0 := by decide +kernel

private theorem box26369_6_gram29_run : box26369_6_gram27_right.bind (run row26369Orientation.signs 7 0x4120429792838270327073407320) = box26369_6_gram29_run0 :=
  box26369_6_gram29_run0_eq

def box26369_6_gram29 : Tree 12 := .close 7 0x4120429792838270327073407320
private theorem box26369_6_gram29_checked : box26369_6_gram29.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box26369_6_gram29_run (by decide +kernel)

def box26369_6_gram27 : Tree 12 := .split 1 0x7694 0 7 (183085206186909) box26369_6_gram28 box26369_6_gram29
private theorem box26369_6_gram27_checked : box26369_6_gram27.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram25_right = true :=
  Tree.checkToFrom_split_eq box26369_6_gram27_run box26369_6_gram27_left_eq box26369_6_gram27_right_eq box26369_6_gram28_checked box26369_6_gram29_checked

def box26369_6_gram25 : Tree 12 := .split 4 0x9640908380747320 4 7 (-159796477886777) box26369_6_gram26 box26369_6_gram27
private theorem box26369_6_gram25_checked : box26369_6_gram25.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box26369_6_gram25_run box26369_6_gram25_left_eq box26369_6_gram25_right_eq box26369_6_gram26_checked box26369_6_gram27_checked

def box26369_6_gram17 : Tree 12 := .split 0 0x0 0 7 (159796477886776) box26369_6_gram18 box26369_6_gram25
private theorem box26369_6_gram17_checked : box26369_6_gram17.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box26369_6_gram17_run box26369_6_gram17_left_eq box26369_6_gram17_right_eq box26369_6_gram18_checked box26369_6_gram25_checked

private theorem box26369_6_gram30_run : box26369_6_gram16_right.bind (run row26369Orientation.signs 0 0x0) = box26369_6_gram16_right :=
  run_from_zero row26369Orientation.signs 0 box26369_6_gram16_right

private def box26369_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram16_right 0 0 0 7 (159796477886776) false).map Grid.toRows)
private def box26369_6_gram30_left : Option (Grid 12) := box26369_6_gram30_leftRows.map Grid.ofRows
private theorem box26369_6_gram30_left_eq : splitChild? row26369Orientation.signs box26369_6_gram16_right 0 0 0 7 (159796477886776) false = box26369_6_gram30_left := by decide +kernel

private def box26369_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram16_right 0 0 0 7 (159796477886776) true).map Grid.toRows)
private def box26369_6_gram30_right : Option (Grid 12) := box26369_6_gram30_rightRows.map Grid.ofRows
private theorem box26369_6_gram30_right_eq : splitChild? row26369Orientation.signs box26369_6_gram16_right 0 0 0 7 (159796477886776) true = box26369_6_gram30_right := by decide +kernel

private def box26369_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram30_left.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_6_gram31_run0 : Option (Grid 12) := box26369_6_gram31_run0Rows.map Grid.ofRows
private theorem box26369_6_gram31_run0_eq : (box26369_6_gram30_left.bind (run row26369Orientation.signs 1 0x7130)) = box26369_6_gram31_run0 := by decide +kernel

private theorem box26369_6_gram31_run : box26369_6_gram30_left.bind (run row26369Orientation.signs 1 0x7130) = box26369_6_gram31_run0 :=
  box26369_6_gram31_run0_eq

private def box26369_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram31_run0 0 0 4 7 (-66641564686245) false).map Grid.toRows)
private def box26369_6_gram31_left : Option (Grid 12) := box26369_6_gram31_leftRows.map Grid.ofRows
private theorem box26369_6_gram31_left_eq : splitChild? row26369Orientation.signs box26369_6_gram31_run0 0 0 4 7 (-66641564686245) false = box26369_6_gram31_left := by decide +kernel

private def box26369_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram31_run0 0 0 4 7 (-66641564686245) true).map Grid.toRows)
private def box26369_6_gram31_right : Option (Grid 12) := box26369_6_gram31_rightRows.map Grid.ofRows
private theorem box26369_6_gram31_right_eq : splitChild? row26369Orientation.signs box26369_6_gram31_run0 0 0 4 7 (-66641564686245) true = box26369_6_gram31_right := by decide +kernel

private def box26369_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram31_left.bind (run row26369Orientation.signs 1 0xa497))).map Grid.toRows)
private def box26369_6_gram32_run0 : Option (Grid 12) := box26369_6_gram32_run0Rows.map Grid.ofRows
private theorem box26369_6_gram32_run0_eq : (box26369_6_gram31_left.bind (run row26369Orientation.signs 1 0xa497)) = box26369_6_gram32_run0 := by decide +kernel

private theorem box26369_6_gram32_run : box26369_6_gram31_left.bind (run row26369Orientation.signs 1 0xa497) = box26369_6_gram32_run0 :=
  box26369_6_gram32_run0_eq

private def box26369_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram32_run0 0 0 0 7 (136507749586643) false).map Grid.toRows)
private def box26369_6_gram32_left : Option (Grid 12) := box26369_6_gram32_leftRows.map Grid.ofRows
private theorem box26369_6_gram32_left_eq : splitChild? row26369Orientation.signs box26369_6_gram32_run0 0 0 0 7 (136507749586643) false = box26369_6_gram32_left := by decide +kernel

private def box26369_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram32_run0 0 0 0 7 (136507749586643) true).map Grid.toRows)
private def box26369_6_gram32_right : Option (Grid 12) := box26369_6_gram32_rightRows.map Grid.ofRows
private theorem box26369_6_gram32_right_eq : splitChild? row26369Orientation.signs box26369_6_gram32_run0 0 0 0 7 (136507749586643) true = box26369_6_gram32_right := by decide +kernel

private def box26369_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram32_left.bind (run row26369Orientation.signs 8 0x40979074907292838270807332707340))).map Grid.toRows)
private def box26369_6_gram33_run0 : Option (Grid 12) := box26369_6_gram33_run0Rows.map Grid.ofRows
private theorem box26369_6_gram33_run0_eq : (box26369_6_gram32_left.bind (run row26369Orientation.signs 8 0x40979074907292838270807332707340)) = box26369_6_gram33_run0 := by decide +kernel

private theorem box26369_6_gram33_run : box26369_6_gram32_left.bind (run row26369Orientation.signs 8 0x40979074907292838270807332707340) = box26369_6_gram33_run0 :=
  box26369_6_gram33_run0_eq

def box26369_6_gram33 : Tree 12 := .close 8 0x40979074907292838270807332707340
private theorem box26369_6_gram33_checked : box26369_6_gram33.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box26369_6_gram33_run (by decide +kernel)

private def box26369_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram32_right.bind (run row26369Orientation.signs 32 0xa953a392a382a9325391a9519341a821a321218091409130a38791a5a1959074809392838043a982a18290729280218084708270913080939072928382702140a374807332707340))).map Grid.toRows)
private def box26369_6_gram34_run0 : Option (Grid 12) := box26369_6_gram34_run0Rows.map Grid.ofRows
private theorem box26369_6_gram34_run0_eq : (box26369_6_gram32_right.bind (run row26369Orientation.signs 32 0xa953a392a382a9325391a9519341a821a321218091409130a38791a5a1959074809392838043a982a18290729280218084708270913080939072928382702140a374807332707340)) = box26369_6_gram34_run0 := by decide +kernel

private def box26369_6_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram34_run0.bind (run row26369Orientation.signs 4 0xa953a392a382a932))).map Grid.toRows)
private def box26369_6_gram34_run32 : Option (Grid 12) := box26369_6_gram34_run32Rows.map Grid.ofRows
private theorem box26369_6_gram34_run32_eq : (box26369_6_gram34_run0.bind (run row26369Orientation.signs 4 0xa953a392a382a932)) = box26369_6_gram34_run32 := by decide +kernel

private theorem box26369_6_gram34_run : box26369_6_gram32_right.bind (run row26369Orientation.signs 36 0xa953a392a382a9325391a9519341a821a321218091409130a38791a5a1959074809392838043a982a18290729280218084708270913080939072928382702140a374807332707340) = box26369_6_gram34_run32 :=
  run_from_eq row26369Orientation.signs 32 4 0xa953a392a382a9325391a9519341a821a321218091409130a38791a5a1959074809392838043a982a18290729280218084708270913080939072928382702140a374807332707340 box26369_6_gram34_run0_eq (box26369_6_gram34_run32_eq)

def box26369_6_gram34 : Tree 12 := .close 36 0xa953a392a382a9325391a9519341a821a321218091409130a38791a5a1959074809392838043a982a18290729280218084708270913080939072928382702140a374807332707340
private theorem box26369_6_gram34_checked : box26369_6_gram34.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram32_right = true :=
  Tree.checkToFrom_close_eq box26369_6_gram34_run (by decide +kernel)

def box26369_6_gram32 : Tree 12 := .split 1 0xa497 0 7 (136507749586643) box26369_6_gram33 box26369_6_gram34
private theorem box26369_6_gram32_checked : box26369_6_gram32.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram31_left = true :=
  Tree.checkToFrom_split_eq box26369_6_gram32_run box26369_6_gram32_left_eq box26369_6_gram32_right_eq box26369_6_gram33_checked box26369_6_gram34_checked

private theorem box26369_6_gram35_run : box26369_6_gram31_right.bind (run row26369Orientation.signs 0 0x0) = box26369_6_gram31_right :=
  run_from_zero row26369Orientation.signs 0 box26369_6_gram31_right

private def box26369_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram31_right 0 0 4 7 (-43352836386112) false).map Grid.toRows)
private def box26369_6_gram35_left : Option (Grid 12) := box26369_6_gram35_leftRows.map Grid.ofRows
private theorem box26369_6_gram35_left_eq : splitChild? row26369Orientation.signs box26369_6_gram31_right 0 0 4 7 (-43352836386112) false = box26369_6_gram35_left := by decide +kernel

private def box26369_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram31_right 0 0 4 7 (-43352836386112) true).map Grid.toRows)
private def box26369_6_gram35_right : Option (Grid 12) := box26369_6_gram35_rightRows.map Grid.ofRows
private theorem box26369_6_gram35_right_eq : splitChild? row26369Orientation.signs box26369_6_gram31_right 0 0 4 7 (-43352836386112) true = box26369_6_gram35_right := by decide +kernel

private def box26369_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram35_left.bind (run row26369Orientation.signs 8 0x80939072a49792742174427142707140))).map Grid.toRows)
private def box26369_6_gram36_run0 : Option (Grid 12) := box26369_6_gram36_run0Rows.map Grid.ofRows
private theorem box26369_6_gram36_run0_eq : (box26369_6_gram35_left.bind (run row26369Orientation.signs 8 0x80939072a49792742174427142707140)) = box26369_6_gram36_run0 := by decide +kernel

private theorem box26369_6_gram36_run : box26369_6_gram35_left.bind (run row26369Orientation.signs 8 0x80939072a49792742174427142707140) = box26369_6_gram36_run0 :=
  box26369_6_gram36_run0_eq

private def box26369_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram36_run0 0 0 0 7 (136507749586643) false).map Grid.toRows)
private def box26369_6_gram36_left : Option (Grid 12) := box26369_6_gram36_leftRows.map Grid.ofRows
private theorem box26369_6_gram36_left_eq : splitChild? row26369Orientation.signs box26369_6_gram36_run0 0 0 0 7 (136507749586643) false = box26369_6_gram36_left := by decide +kernel

private def box26369_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram36_run0 0 0 0 7 (136507749586643) true).map Grid.toRows)
private def box26369_6_gram36_right : Option (Grid 12) := box26369_6_gram36_rightRows.map Grid.ofRows
private theorem box26369_6_gram36_right_eq : splitChild? row26369Orientation.signs box26369_6_gram36_run0 0 0 0 7 (136507749586643) true = box26369_6_gram36_right := by decide +kernel

private def box26369_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram36_left.bind (run row26369Orientation.signs 29 0xa195a953a982a182a951a321927082709340914091302130a387a195a374927490748093a982a1829072a8219280218082704270327073409130))).map Grid.toRows)
private def box26369_6_gram37_run0 : Option (Grid 12) := box26369_6_gram37_run0Rows.map Grid.ofRows
private theorem box26369_6_gram37_run0_eq : (box26369_6_gram36_left.bind (run row26369Orientation.signs 29 0xa195a953a982a182a951a321927082709340914091302130a387a195a374927490748093a982a1829072a8219280218082704270327073409130)) = box26369_6_gram37_run0 := by decide +kernel

private theorem box26369_6_gram37_run : box26369_6_gram36_left.bind (run row26369Orientation.signs 29 0xa195a953a982a182a951a321927082709340914091302130a387a195a374927490748093a982a1829072a8219280218082704270327073409130) = box26369_6_gram37_run0 :=
  box26369_6_gram37_run0_eq

def box26369_6_gram37 : Tree 12 := .close 29 0xa195a953a982a182a951a321927082709340914091302130a387a195a374927490748093a982a1829072a8219280218082704270327073409130
private theorem box26369_6_gram37_checked : box26369_6_gram37.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram36_left = true :=
  Tree.checkToFrom_close_eq box26369_6_gram37_run (by decide +kernel)

private def box26369_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram36_right.bind (run row26369Orientation.signs 20 0xa195a982a182a9512180827091409130809791a5a19590748093a982a18290729280218082709130))).map Grid.toRows)
private def box26369_6_gram38_run0 : Option (Grid 12) := box26369_6_gram38_run0Rows.map Grid.ofRows
private theorem box26369_6_gram38_run0_eq : (box26369_6_gram36_right.bind (run row26369Orientation.signs 20 0xa195a982a182a9512180827091409130809791a5a19590748093a982a18290729280218082709130)) = box26369_6_gram38_run0 := by decide +kernel

private theorem box26369_6_gram38_run : box26369_6_gram36_right.bind (run row26369Orientation.signs 20 0xa195a982a182a9512180827091409130809791a5a19590748093a982a18290729280218082709130) = box26369_6_gram38_run0 :=
  box26369_6_gram38_run0_eq

def box26369_6_gram38 : Tree 12 := .close 20 0xa195a982a182a9512180827091409130809791a5a19590748093a982a18290729280218082709130
private theorem box26369_6_gram38_checked : box26369_6_gram38.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram36_right = true :=
  Tree.checkToFrom_close_eq box26369_6_gram38_run (by decide +kernel)

def box26369_6_gram36 : Tree 12 := .split 8 0x80939072a49792742174427142707140 0 7 (136507749586643) box26369_6_gram37 box26369_6_gram38
private theorem box26369_6_gram36_checked : box26369_6_gram36.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram35_left = true :=
  Tree.checkToFrom_split_eq box26369_6_gram36_run box26369_6_gram36_left_eq box26369_6_gram36_right_eq box26369_6_gram37_checked box26369_6_gram38_checked

private def box26369_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram35_right.bind (run row26369Orientation.signs 31 0x831080a990a881a7a097a195a953a971a871a321a387a187a087a195a951a8213210a195a182218082709140913080939072927421744271427073407140))).map Grid.toRows)
private def box26369_6_gram39_run0 : Option (Grid 12) := box26369_6_gram39_run0Rows.map Grid.ofRows
private theorem box26369_6_gram39_run0_eq : (box26369_6_gram35_right.bind (run row26369Orientation.signs 31 0x831080a990a881a7a097a195a953a971a871a321a387a187a087a195a951a8213210a195a182218082709140913080939072927421744271427073407140)) = box26369_6_gram39_run0 := by decide +kernel

private theorem box26369_6_gram39_run : box26369_6_gram35_right.bind (run row26369Orientation.signs 31 0x831080a990a881a7a097a195a953a971a871a321a387a187a087a195a951a8213210a195a182218082709140913080939072927421744271427073407140) = box26369_6_gram39_run0 :=
  box26369_6_gram39_run0_eq

def box26369_6_gram39 : Tree 12 := .close 31 0x831080a990a881a7a097a195a953a971a871a321a387a187a087a195a951a8213210a195a182218082709140913080939072927421744271427073407140
private theorem box26369_6_gram39_checked : box26369_6_gram39.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram35_right = true :=
  Tree.checkToFrom_close_eq box26369_6_gram39_run (by decide +kernel)

def box26369_6_gram35 : Tree 12 := .split 0 0x0 4 7 (-43352836386112) box26369_6_gram36 box26369_6_gram39
private theorem box26369_6_gram35_checked : box26369_6_gram35.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram31_right = true :=
  Tree.checkToFrom_split_eq box26369_6_gram35_run box26369_6_gram35_left_eq box26369_6_gram35_right_eq box26369_6_gram36_checked box26369_6_gram39_checked

def box26369_6_gram31 : Tree 12 := .split 1 0x7130 4 7 (-66641564686245) box26369_6_gram32 box26369_6_gram35
private theorem box26369_6_gram31_checked : box26369_6_gram31.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram30_left = true :=
  Tree.checkToFrom_split_eq box26369_6_gram31_run box26369_6_gram31_left_eq box26369_6_gram31_right_eq box26369_6_gram32_checked box26369_6_gram35_checked

private def box26369_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram30_right.bind (run row26369Orientation.signs 2 0x80727320))).map Grid.toRows)
private def box26369_6_gram40_run0 : Option (Grid 12) := box26369_6_gram40_run0Rows.map Grid.ofRows
private theorem box26369_6_gram40_run0_eq : (box26369_6_gram30_right.bind (run row26369Orientation.signs 2 0x80727320)) = box26369_6_gram40_run0 := by decide +kernel

private theorem box26369_6_gram40_run : box26369_6_gram30_right.bind (run row26369Orientation.signs 2 0x80727320) = box26369_6_gram40_run0 :=
  box26369_6_gram40_run0_eq

private def box26369_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram40_run0 0 0 4 7 (-66641564686245) false).map Grid.toRows)
private def box26369_6_gram40_left : Option (Grid 12) := box26369_6_gram40_leftRows.map Grid.ofRows
private theorem box26369_6_gram40_left_eq : splitChild? row26369Orientation.signs box26369_6_gram40_run0 0 0 4 7 (-66641564686245) false = box26369_6_gram40_left := by decide +kernel

private def box26369_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram40_run0 0 0 4 7 (-66641564686245) true).map Grid.toRows)
private def box26369_6_gram40_right : Option (Grid 12) := box26369_6_gram40_rightRows.map Grid.ofRows
private theorem box26369_6_gram40_right_eq : splitChild? row26369Orientation.signs box26369_6_gram40_run0 0 0 4 7 (-66641564686245) true = box26369_6_gram40_right := by decide +kernel

private def box26369_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram40_left.bind (run row26369Orientation.signs 2 0xa4977340))).map Grid.toRows)
private def box26369_6_gram41_run0 : Option (Grid 12) := box26369_6_gram41_run0Rows.map Grid.ofRows
private theorem box26369_6_gram41_run0_eq : (box26369_6_gram40_left.bind (run row26369Orientation.signs 2 0xa4977340)) = box26369_6_gram41_run0 := by decide +kernel

private theorem box26369_6_gram41_run : box26369_6_gram40_left.bind (run row26369Orientation.signs 2 0xa4977340) = box26369_6_gram41_run0 :=
  box26369_6_gram41_run0_eq

private def box26369_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram41_run0 0 0 0 7 (183085206186909) false).map Grid.toRows)
private def box26369_6_gram41_left : Option (Grid 12) := box26369_6_gram41_leftRows.map Grid.ofRows
private theorem box26369_6_gram41_left_eq : splitChild? row26369Orientation.signs box26369_6_gram41_run0 0 0 0 7 (183085206186909) false = box26369_6_gram41_left := by decide +kernel

private def box26369_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram41_run0 0 0 0 7 (183085206186909) true).map Grid.toRows)
private def box26369_6_gram41_right : Option (Grid 12) := box26369_6_gram41_rightRows.map Grid.ofRows
private theorem box26369_6_gram41_right_eq : splitChild? row26369Orientation.signs box26369_6_gram41_run0 0 0 0 7 (183085206186909) true = box26369_6_gram41_right := by decide +kernel

private def box26369_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram41_left.bind (run row26369Orientation.signs 32 0x91409130908791a590748093a1829072a932a3212180a387a195a3749283a982a182a87282709130a49780939072a93292838072827182702130a387a3743270734071407130))).map Grid.toRows)
private def box26369_6_gram42_run0 : Option (Grid 12) := box26369_6_gram42_run0Rows.map Grid.ofRows
private theorem box26369_6_gram42_run0_eq : (box26369_6_gram41_left.bind (run row26369Orientation.signs 32 0x91409130908791a590748093a1829072a932a3212180a387a195a3749283a982a182a87282709130a49780939072a93292838072827182702130a387a3743270734071407130)) = box26369_6_gram42_run0 := by decide +kernel

private def box26369_6_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram42_run0.bind (run row26369Orientation.signs 3 0x914091309087))).map Grid.toRows)
private def box26369_6_gram42_run32 : Option (Grid 12) := box26369_6_gram42_run32Rows.map Grid.ofRows
private theorem box26369_6_gram42_run32_eq : (box26369_6_gram42_run0.bind (run row26369Orientation.signs 3 0x914091309087)) = box26369_6_gram42_run32 := by decide +kernel

private theorem box26369_6_gram42_run : box26369_6_gram41_left.bind (run row26369Orientation.signs 35 0x91409130908791a590748093a1829072a932a3212180a387a195a3749283a982a182a87282709130a49780939072a93292838072827182702130a387a3743270734071407130) = box26369_6_gram42_run32 :=
  run_from_eq row26369Orientation.signs 32 3 0x91409130908791a590748093a1829072a932a3212180a387a195a3749283a982a182a87282709130a49780939072a93292838072827182702130a387a3743270734071407130 box26369_6_gram42_run0_eq (box26369_6_gram42_run32_eq)

def box26369_6_gram42 : Tree 12 := .close 35 0x91409130908791a590748093a1829072a932a3212180a387a195a3749283a982a182a87282709130a49780939072a93292838072827182702130a387a3743270734071407130
private theorem box26369_6_gram42_checked : box26369_6_gram42.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram41_left = true :=
  Tree.checkToFrom_close_eq box26369_6_gram42_run (by decide +kernel)

private def box26369_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram41_right.bind (run row26369Orientation.signs 32 0x321032a8219891a5a395a983a8328270a187a395a382a932a820a387a374a074809390728270a84021408430a4974297a0749283a9828072a0518270a49780939083a982a182907280729283847182718270714071302130a4713270734071307320))).map Grid.toRows)
private def box26369_6_gram43_run0 : Option (Grid 12) := box26369_6_gram43_run0Rows.map Grid.ofRows
private theorem box26369_6_gram43_run0_eq : (box26369_6_gram41_right.bind (run row26369Orientation.signs 32 0x321032a8219891a5a395a983a8328270a187a395a382a932a820a387a374a074809390728270a84021408430a4974297a0749283a9828072a0518270a49780939083a982a182907280729283847182718270714071302130a4713270734071307320)) = box26369_6_gram43_run0 := by decide +kernel

private def box26369_6_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram43_run0.bind (run row26369Orientation.signs 17 0x321032a8219891a5a395a983a8328270a187a395a382a932a820a387a374a0748093))).map Grid.toRows)
private def box26369_6_gram43_run32 : Option (Grid 12) := box26369_6_gram43_run32Rows.map Grid.ofRows
private theorem box26369_6_gram43_run32_eq : (box26369_6_gram43_run0.bind (run row26369Orientation.signs 17 0x321032a8219891a5a395a983a8328270a187a395a382a932a820a387a374a0748093)) = box26369_6_gram43_run32 := by decide +kernel

private theorem box26369_6_gram43_run : box26369_6_gram41_right.bind (run row26369Orientation.signs 49 0x321032a8219891a5a395a983a8328270a187a395a382a932a820a387a374a074809390728270a84021408430a4974297a0749283a9828072a0518270a49780939083a982a182907280729283847182718270714071302130a4713270734071307320) = box26369_6_gram43_run32 :=
  run_from_eq row26369Orientation.signs 32 17 0x321032a8219891a5a395a983a8328270a187a395a382a932a820a387a374a074809390728270a84021408430a4974297a0749283a9828072a0518270a49780939083a982a182907280729283847182718270714071302130a4713270734071307320 box26369_6_gram43_run0_eq (box26369_6_gram43_run32_eq)

def box26369_6_gram43 : Tree 12 := .close 49 0x321032a8219891a5a395a983a8328270a187a395a382a932a820a387a374a074809390728270a84021408430a4974297a0749283a9828072a0518270a49780939083a982a182907280729283847182718270714071302130a4713270734071307320
private theorem box26369_6_gram43_checked : box26369_6_gram43.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box26369_6_gram43_run (by decide +kernel)

def box26369_6_gram41 : Tree 12 := .split 2 0xa4977340 0 7 (183085206186909) box26369_6_gram42 box26369_6_gram43
private theorem box26369_6_gram41_checked : box26369_6_gram41.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram40_left = true :=
  Tree.checkToFrom_split_eq box26369_6_gram41_run box26369_6_gram41_left_eq box26369_6_gram41_right_eq box26369_6_gram42_checked box26369_6_gram43_checked

private theorem box26369_6_gram44_run : box26369_6_gram40_right.bind (run row26369Orientation.signs 0 0x0) = box26369_6_gram40_right :=
  run_from_zero row26369Orientation.signs 0 box26369_6_gram40_right

private def box26369_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram40_right 0 0 0 7 (183085206186909) false).map Grid.toRows)
private def box26369_6_gram44_left : Option (Grid 12) := box26369_6_gram44_leftRows.map Grid.ofRows
private theorem box26369_6_gram44_left_eq : splitChild? row26369Orientation.signs box26369_6_gram40_right 0 0 0 7 (183085206186909) false = box26369_6_gram44_left := by decide +kernel

private def box26369_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_6_gram40_right 0 0 0 7 (183085206186909) true).map Grid.toRows)
private def box26369_6_gram44_right : Option (Grid 12) := box26369_6_gram44_rightRows.map Grid.ofRows
private theorem box26369_6_gram44_right_eq : splitChild? row26369Orientation.signs box26369_6_gram40_right 0 0 0 7 (183085206186909) true = box26369_6_gram44_right := by decide +kernel

private def box26369_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram44_left.bind (run row26369Orientation.signs 30 0xa395a983a382a83282712180a3958093a9829072827121808270a38780939283a3729072807282713270734021409274427173418270427071407130))).map Grid.toRows)
private def box26369_6_gram45_run0 : Option (Grid 12) := box26369_6_gram45_run0Rows.map Grid.ofRows
private theorem box26369_6_gram45_run0_eq : (box26369_6_gram44_left.bind (run row26369Orientation.signs 30 0xa395a983a382a83282712180a3958093a9829072827121808270a38780939283a3729072807282713270734021409274427173418270427071407130)) = box26369_6_gram45_run0 := by decide +kernel

private theorem box26369_6_gram45_run : box26369_6_gram44_left.bind (run row26369Orientation.signs 30 0xa395a983a382a83282712180a3958093a9829072827121808270a38780939283a3729072807282713270734021409274427173418270427071407130) = box26369_6_gram45_run0 :=
  box26369_6_gram45_run0_eq

def box26369_6_gram45 : Tree 12 := .close 30 0xa395a983a382a83282712180a3958093a9829072827121808270a38780939283a3729072807282713270734021409274427173418270427071407130
private theorem box26369_6_gram45_checked : box26369_6_gram45.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram44_left = true :=
  Tree.checkToFrom_close_eq box26369_6_gram45_run (by decide +kernel)

private def box26369_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_6_gram44_right.bind (run row26369Orientation.signs 20 0xa983a953a932a387a395a982a832a387a3959283a98282712130a372827032707340714071307320))).map Grid.toRows)
private def box26369_6_gram46_run0 : Option (Grid 12) := box26369_6_gram46_run0Rows.map Grid.ofRows
private theorem box26369_6_gram46_run0_eq : (box26369_6_gram44_right.bind (run row26369Orientation.signs 20 0xa983a953a932a387a395a982a832a387a3959283a98282712130a372827032707340714071307320)) = box26369_6_gram46_run0 := by decide +kernel

private theorem box26369_6_gram46_run : box26369_6_gram44_right.bind (run row26369Orientation.signs 20 0xa983a953a932a387a395a982a832a387a3959283a98282712130a372827032707340714071307320) = box26369_6_gram46_run0 :=
  box26369_6_gram46_run0_eq

def box26369_6_gram46 : Tree 12 := .close 20 0xa983a953a932a387a395a982a832a387a3959283a98282712130a372827032707340714071307320
private theorem box26369_6_gram46_checked : box26369_6_gram46.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram44_right = true :=
  Tree.checkToFrom_close_eq box26369_6_gram46_run (by decide +kernel)

def box26369_6_gram44 : Tree 12 := .split 0 0x0 0 7 (183085206186909) box26369_6_gram45 box26369_6_gram46
private theorem box26369_6_gram44_checked : box26369_6_gram44.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram40_right = true :=
  Tree.checkToFrom_split_eq box26369_6_gram44_run box26369_6_gram44_left_eq box26369_6_gram44_right_eq box26369_6_gram45_checked box26369_6_gram46_checked

def box26369_6_gram40 : Tree 12 := .split 2 0x80727320 4 7 (-66641564686245) box26369_6_gram41 box26369_6_gram44
private theorem box26369_6_gram40_checked : box26369_6_gram40.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram30_right = true :=
  Tree.checkToFrom_split_eq box26369_6_gram40_run box26369_6_gram40_left_eq box26369_6_gram40_right_eq box26369_6_gram41_checked box26369_6_gram44_checked

def box26369_6_gram30 : Tree 12 := .split 0 0x0 0 7 (159796477886776) box26369_6_gram31 box26369_6_gram40
private theorem box26369_6_gram30_checked : box26369_6_gram30.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box26369_6_gram30_run box26369_6_gram30_left_eq box26369_6_gram30_right_eq box26369_6_gram31_checked box26369_6_gram40_checked

def box26369_6_gram16 : Tree 12 := .split 0 0x0 4 7 (-113219021286511) box26369_6_gram17 box26369_6_gram30
private theorem box26369_6_gram16_checked : box26369_6_gram16.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box26369_6_gram16_run box26369_6_gram16_left_eq box26369_6_gram16_right_eq box26369_6_gram17_checked box26369_6_gram30_checked

def box26369_6_gram0 : Tree 12 := .split 5 0x549391539043a8b28531 0 7 (113219021286510) box26369_6_gram1 box26369_6_gram16
private theorem box26369_6_gram0_checked : box26369_6_gram0.checkToFrom row26369Orientation.signs (fun _ => false) box26369_6_start = true :=
  Tree.checkToFrom_split_eq box26369_6_gram0_run box26369_6_gram0_left_eq box26369_6_gram0_right_eq box26369_6_gram1_checked box26369_6_gram16_checked

def box26369_6 : CoherenceTree 12 := .box box26369_6_gram0

theorem box26369_6_checked : box26369_6.withAngles row26369Pattern row26369Orientation.signs row26369Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26369Pattern) (s := row26369Orientation.signs) (cuts := row26369Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box26369_6_gram0)
    box26369_6_start_eq box26369_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
