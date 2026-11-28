module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box09.Bounds

/-! # Gram checks for row 12184 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12184_9_gram1_run : box12184_9_gram0_left.bind (run row12184Orientation.signs 0 0x0) = box12184_9_gram0_left :=
  run_from_zero row12184Orientation.signs 0 box12184_9_gram0_left

private def box12184_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram0_left 0 0 0 7 (117528569079968) false).map Grid.toRows)
private def box12184_9_gram1_left : Option (Grid 12) := box12184_9_gram1_leftRows.map Grid.ofRows
private theorem box12184_9_gram1_left_eq : splitChild? row12184Orientation.signs box12184_9_gram0_left 0 0 0 7 (117528569079968) false = box12184_9_gram1_left := by decide +kernel

private def box12184_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram0_left 0 0 0 7 (117528569079968) true).map Grid.toRows)
private def box12184_9_gram1_right : Option (Grid 12) := box12184_9_gram1_rightRows.map Grid.ofRows
private theorem box12184_9_gram1_right_eq : splitChild? row12184Orientation.signs box12184_9_gram0_left 0 0 0 7 (117528569079968) true = box12184_9_gram1_right := by decide +kernel

private def box12184_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram1_left.bind (run row12184Orientation.signs 11 0x875085b787b587a585a3857053a887a5857087a58570))).map Grid.toRows)
private def box12184_9_gram2_run0 : Option (Grid 12) := box12184_9_gram2_run0Rows.map Grid.ofRows
private theorem box12184_9_gram2_run0_eq : (box12184_9_gram1_left.bind (run row12184Orientation.signs 11 0x875085b787b587a585a3857053a887a5857087a58570)) = box12184_9_gram2_run0 := by decide +kernel

private theorem box12184_9_gram2_run : box12184_9_gram1_left.bind (run row12184Orientation.signs 11 0x875085b787b587a585a3857053a887a5857087a58570) = box12184_9_gram2_run0 :=
  box12184_9_gram2_run0_eq

def box12184_9_gram2 : Tree 12 := .close 11 0x875085b787b587a585a3857053a887a5857087a58570
private theorem box12184_9_gram2_checked : box12184_9_gram2.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box12184_9_gram2_run (by decide +kernel)

private def box12184_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram1_right.bind (run row12184Orientation.signs 2 0x50735320))).map Grid.toRows)
private def box12184_9_gram3_run0 : Option (Grid 12) := box12184_9_gram3_run0Rows.map Grid.ofRows
private theorem box12184_9_gram3_run0_eq : (box12184_9_gram1_right.bind (run row12184Orientation.signs 2 0x50735320)) = box12184_9_gram3_run0 := by decide +kernel

private theorem box12184_9_gram3_run : box12184_9_gram1_right.bind (run row12184Orientation.signs 2 0x50735320) = box12184_9_gram3_run0 :=
  box12184_9_gram3_run0_eq

private def box12184_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram3_run0 0 0 0 7 (162505405643904) false).map Grid.toRows)
private def box12184_9_gram3_left : Option (Grid 12) := box12184_9_gram3_leftRows.map Grid.ofRows
private theorem box12184_9_gram3_left_eq : splitChild? row12184Orientation.signs box12184_9_gram3_run0 0 0 0 7 (162505405643904) false = box12184_9_gram3_left := by decide +kernel

private def box12184_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram3_run0 0 0 0 7 (162505405643904) true).map Grid.toRows)
private def box12184_9_gram3_right : Option (Grid 12) := box12184_9_gram3_rightRows.map Grid.ofRows
private theorem box12184_9_gram3_right_eq : splitChild? row12184Orientation.signs box12184_9_gram3_run0 0 0 0 7 (162505405643904) true = box12184_9_gram3_right := by decide +kernel

private def box12184_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram3_left.bind (run row12184Orientation.signs 7 0x5370532032107053217072505073))).map Grid.toRows)
private def box12184_9_gram4_run0 : Option (Grid 12) := box12184_9_gram4_run0Rows.map Grid.ofRows
private theorem box12184_9_gram4_run0_eq : (box12184_9_gram3_left.bind (run row12184Orientation.signs 7 0x5370532032107053217072505073)) = box12184_9_gram4_run0 := by decide +kernel

private theorem box12184_9_gram4_run : box12184_9_gram3_left.bind (run row12184Orientation.signs 7 0x5370532032107053217072505073) = box12184_9_gram4_run0 :=
  box12184_9_gram4_run0_eq

def box12184_9_gram4 : Tree 12 := .close 7 0x5370532032107053217072505073
private theorem box12184_9_gram4_checked : box12184_9_gram4.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box12184_9_gram4_run (by decide +kernel)

private theorem box12184_9_gram5_run : box12184_9_gram3_right.bind (run row12184Orientation.signs 0 0x0) = box12184_9_gram3_right :=
  run_from_zero row12184Orientation.signs 0 box12184_9_gram3_right

private def box12184_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram3_right 0 0 0 5 (71999326607162) false).map Grid.toRows)
private def box12184_9_gram5_left : Option (Grid 12) := box12184_9_gram5_leftRows.map Grid.ofRows
private theorem box12184_9_gram5_left_eq : splitChild? row12184Orientation.signs box12184_9_gram3_right 0 0 0 5 (71999326607162) false = box12184_9_gram5_left := by decide +kernel

private def box12184_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram3_right 0 0 0 5 (71999326607162) true).map Grid.toRows)
private def box12184_9_gram5_right : Option (Grid 12) := box12184_9_gram5_rightRows.map Grid.ofRows
private theorem box12184_9_gram5_right_eq : splitChild? row12184Orientation.signs box12184_9_gram3_right 0 0 0 5 (71999326607162) true = box12184_9_gram5_right := by decide +kernel

private def box12184_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram5_left.bind (run row12184Orientation.signs 2 0x75305320))).map Grid.toRows)
private def box12184_9_gram6_run0 : Option (Grid 12) := box12184_9_gram6_run0Rows.map Grid.ofRows
private theorem box12184_9_gram6_run0_eq : (box12184_9_gram5_left.bind (run row12184Orientation.signs 2 0x75305320)) = box12184_9_gram6_run0 := by decide +kernel

private theorem box12184_9_gram6_run : box12184_9_gram5_left.bind (run row12184Orientation.signs 2 0x75305320) = box12184_9_gram6_run0 :=
  box12184_9_gram6_run0_eq

def box12184_9_gram6 : Tree 12 := .close 2 0x75305320
private theorem box12184_9_gram6_checked : box12184_9_gram6.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box12184_9_gram6_run (by decide +kernel)

private theorem box12184_9_gram7_run : box12184_9_gram5_right.bind (run row12184Orientation.signs 0 0x0) = box12184_9_gram5_right :=
  run_from_zero row12184Orientation.signs 0 box12184_9_gram5_right

private def box12184_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram5_right 0 0 0 7 (184993823925872) false).map Grid.toRows)
private def box12184_9_gram7_left : Option (Grid 12) := box12184_9_gram7_leftRows.map Grid.ofRows
private theorem box12184_9_gram7_left_eq : splitChild? row12184Orientation.signs box12184_9_gram5_right 0 0 0 7 (184993823925872) false = box12184_9_gram7_left := by decide +kernel

private def box12184_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram5_right 0 0 0 7 (184993823925872) true).map Grid.toRows)
private def box12184_9_gram7_right : Option (Grid 12) := box12184_9_gram7_rightRows.map Grid.ofRows
private theorem box12184_9_gram7_right_eq : splitChild? row12184Orientation.signs box12184_9_gram5_right 0 0 0 7 (184993823925872) true = box12184_9_gram7_right := by decide +kernel

private def box12184_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram7_left.bind (run row12184Orientation.signs 2 0x70535370))).map Grid.toRows)
private def box12184_9_gram8_run0 : Option (Grid 12) := box12184_9_gram8_run0Rows.map Grid.ofRows
private theorem box12184_9_gram8_run0_eq : (box12184_9_gram7_left.bind (run row12184Orientation.signs 2 0x70535370)) = box12184_9_gram8_run0 := by decide +kernel

private theorem box12184_9_gram8_run : box12184_9_gram7_left.bind (run row12184Orientation.signs 2 0x70535370) = box12184_9_gram8_run0 :=
  box12184_9_gram8_run0_eq

def box12184_9_gram8 : Tree 12 := .close 2 0x70535370
private theorem box12184_9_gram8_checked : box12184_9_gram8.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box12184_9_gram8_run (by decide +kernel)

private def box12184_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram7_right.bind (run row12184Orientation.signs 32 0x30755073705353705320507332505320507332505320507332505320507332505320507332505320325050735320327072ba53b7b3a5a2535320a275327072507230))).map Grid.toRows)
private def box12184_9_gram9_run0 : Option (Grid 12) := box12184_9_gram9_run0Rows.map Grid.ofRows
private theorem box12184_9_gram9_run0_eq : (box12184_9_gram7_right.bind (run row12184Orientation.signs 32 0x30755073705353705320507332505320507332505320507332505320507332505320507332505320325050735320327072ba53b7b3a5a2535320a275327072507230)) = box12184_9_gram9_run0 := by decide +kernel

private def box12184_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram9_run0.bind (run row12184Orientation.signs 1 0x3075))).map Grid.toRows)
private def box12184_9_gram9_run32 : Option (Grid 12) := box12184_9_gram9_run32Rows.map Grid.ofRows
private theorem box12184_9_gram9_run32_eq : (box12184_9_gram9_run0.bind (run row12184Orientation.signs 1 0x3075)) = box12184_9_gram9_run32 := by decide +kernel

private theorem box12184_9_gram9_run : box12184_9_gram7_right.bind (run row12184Orientation.signs 33 0x30755073705353705320507332505320507332505320507332505320507332505320507332505320325050735320327072ba53b7b3a5a2535320a275327072507230) = box12184_9_gram9_run32 :=
  run_from_eq row12184Orientation.signs 32 1 0x30755073705353705320507332505320507332505320507332505320507332505320507332505320325050735320327072ba53b7b3a5a2535320a275327072507230 box12184_9_gram9_run0_eq (box12184_9_gram9_run32_eq)

def box12184_9_gram9 : Tree 12 := .close 33 0x30755073705353705320507332505320507332505320507332505320507332505320507332505320325050735320327072ba53b7b3a5a2535320a275327072507230
private theorem box12184_9_gram9_checked : box12184_9_gram9.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box12184_9_gram9_run (by decide +kernel)

def box12184_9_gram7 : Tree 12 := .split 0 0x0 0 7 (184993823925872) box12184_9_gram8 box12184_9_gram9
private theorem box12184_9_gram7_checked : box12184_9_gram7.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box12184_9_gram7_run box12184_9_gram7_left_eq box12184_9_gram7_right_eq box12184_9_gram8_checked box12184_9_gram9_checked

def box12184_9_gram5 : Tree 12 := .split 0 0x0 0 5 (71999326607162) box12184_9_gram6 box12184_9_gram7
private theorem box12184_9_gram5_checked : box12184_9_gram5.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box12184_9_gram5_run box12184_9_gram5_left_eq box12184_9_gram5_right_eq box12184_9_gram6_checked box12184_9_gram7_checked

def box12184_9_gram3 : Tree 12 := .split 2 0x50735320 0 7 (162505405643904) box12184_9_gram4 box12184_9_gram5
private theorem box12184_9_gram3_checked : box12184_9_gram3.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box12184_9_gram3_run box12184_9_gram3_left_eq box12184_9_gram3_right_eq box12184_9_gram4_checked box12184_9_gram5_checked

def box12184_9_gram1 : Tree 12 := .split 0 0x0 0 7 (117528569079968) box12184_9_gram2 box12184_9_gram3
theorem box12184_9_gram1_checked : box12184_9_gram1.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box12184_9_gram1_run box12184_9_gram1_left_eq box12184_9_gram1_right_eq box12184_9_gram2_checked box12184_9_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
