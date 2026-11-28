module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27074 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27074_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27074Pattern row27074Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27074_4_start : Option (Grid 12) := box27074_4_startRows.map Grid.ofRows
private theorem box27074_4_start_eq : (some (angleStart row27074Pattern row27074Cuts (205265626766245, 205635062673177))) = box27074_4_start := by decide +kernel

private def box27074_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_4_start.bind (run row27074Orientation.signs 5 0xa2533210a573a0432150))).map Grid.toRows)
private def box27074_4_gram0_run0 : Option (Grid 12) := box27074_4_gram0_run0Rows.map Grid.ofRows
private theorem box27074_4_gram0_run0_eq : (box27074_4_start.bind (run row27074Orientation.signs 5 0xa2533210a573a0432150)) = box27074_4_gram0_run0 := by decide +kernel

private theorem box27074_4_gram0_run : box27074_4_start.bind (run row27074Orientation.signs 5 0xa2533210a573a0432150) = box27074_4_gram0_run0 :=
  box27074_4_gram0_run0_eq

private def box27074_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_4_gram0_run0 0 0 0 7 (111770001300543) false).map Grid.toRows)
private def box27074_4_gram0_left : Option (Grid 12) := box27074_4_gram0_leftRows.map Grid.ofRows
private theorem box27074_4_gram0_left_eq : splitChild? row27074Orientation.signs box27074_4_gram0_run0 0 0 0 7 (111770001300543) false = box27074_4_gram0_left := by decide +kernel

private def box27074_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_4_gram0_run0 0 0 0 7 (111770001300543) true).map Grid.toRows)
private def box27074_4_gram0_right : Option (Grid 12) := box27074_4_gram0_rightRows.map Grid.ofRows
private theorem box27074_4_gram0_right_eq : splitChild? row27074Orientation.signs box27074_4_gram0_run0 0 0 0 7 (111770001300543) true = box27074_4_gram0_right := by decide +kernel

private theorem box27074_4_gram1_run : box27074_4_gram0_left.bind (run row27074Orientation.signs 0 0x0) = box27074_4_gram0_left :=
  run_from_zero row27074Orientation.signs 0 box27074_4_gram0_left

private def box27074_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_4_gram0_left 0 0 4 7 (-111770001300544) false).map Grid.toRows)
private def box27074_4_gram1_left : Option (Grid 12) := box27074_4_gram1_leftRows.map Grid.ofRows
private theorem box27074_4_gram1_left_eq : splitChild? row27074Orientation.signs box27074_4_gram0_left 0 0 4 7 (-111770001300544) false = box27074_4_gram1_left := by decide +kernel

private def box27074_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_4_gram0_left 0 0 4 7 (-111770001300544) true).map Grid.toRows)
private def box27074_4_gram1_right : Option (Grid 12) := box27074_4_gram1_rightRows.map Grid.ofRows
private theorem box27074_4_gram1_right_eq : splitChild? row27074Orientation.signs box27074_4_gram0_left 0 0 4 7 (-111770001300544) true = box27074_4_gram1_right := by decide +kernel

private theorem box27074_4_gram2_run : box27074_4_gram1_left.bind (run row27074Orientation.signs 0 0x0) = box27074_4_gram1_left :=
  run_from_zero row27074Orientation.signs 0 box27074_4_gram1_left

private def box27074_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_4_gram1_left 0 0 0 7 (64837470614226) false).map Grid.toRows)
private def box27074_4_gram2_left : Option (Grid 12) := box27074_4_gram2_leftRows.map Grid.ofRows
private theorem box27074_4_gram2_left_eq : splitChild? row27074Orientation.signs box27074_4_gram1_left 0 0 0 7 (64837470614226) false = box27074_4_gram2_left := by decide +kernel

private def box27074_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_4_gram1_left 0 0 0 7 (64837470614226) true).map Grid.toRows)
private def box27074_4_gram2_right : Option (Grid 12) := box27074_4_gram2_rightRows.map Grid.ofRows
private theorem box27074_4_gram2_right_eq : splitChild? row27074Orientation.signs box27074_4_gram1_left 0 0 0 7 (64837470614226) true = box27074_4_gram2_right := by decide +kernel

private def box27074_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_4_gram2_left.bind (run row27074Orientation.signs 6 0x70a4a07270a4a074a0727430))).map Grid.toRows)
private def box27074_4_gram3_run0 : Option (Grid 12) := box27074_4_gram3_run0Rows.map Grid.ofRows
private theorem box27074_4_gram3_run0_eq : (box27074_4_gram2_left.bind (run row27074Orientation.signs 6 0x70a4a07270a4a074a0727430)) = box27074_4_gram3_run0 := by decide +kernel

private theorem box27074_4_gram3_run : box27074_4_gram2_left.bind (run row27074Orientation.signs 6 0x70a4a07270a4a074a0727430) = box27074_4_gram3_run0 :=
  box27074_4_gram3_run0_eq

def box27074_4_gram3 : Tree 12 := .close 6 0x70a4a07270a4a074a0727430
private theorem box27074_4_gram3_checked : box27074_4_gram3.checkToFrom row27074Orientation.signs (fun _ => false) box27074_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box27074_4_gram3_run (by decide +kernel)

private def box27074_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_4_gram2_right.bind (run row27074Orientation.signs 8 0x7430732032a770a4a253a07232707340))).map Grid.toRows)
private def box27074_4_gram4_run0 : Option (Grid 12) := box27074_4_gram4_run0Rows.map Grid.ofRows
private theorem box27074_4_gram4_run0_eq : (box27074_4_gram2_right.bind (run row27074Orientation.signs 8 0x7430732032a770a4a253a07232707340)) = box27074_4_gram4_run0 := by decide +kernel

private theorem box27074_4_gram4_run : box27074_4_gram2_right.bind (run row27074Orientation.signs 8 0x7430732032a770a4a253a07232707340) = box27074_4_gram4_run0 :=
  box27074_4_gram4_run0_eq

def box27074_4_gram4 : Tree 12 := .close 8 0x7430732032a770a4a253a07232707340
private theorem box27074_4_gram4_checked : box27074_4_gram4.checkToFrom row27074Orientation.signs (fun _ => false) box27074_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box27074_4_gram4_run (by decide +kernel)

def box27074_4_gram2 : Tree 12 := .split 0 0x0 0 7 (64837470614226) box27074_4_gram3 box27074_4_gram4
private theorem box27074_4_gram2_checked : box27074_4_gram2.checkToFrom row27074Orientation.signs (fun _ => false) box27074_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27074_4_gram2_run box27074_4_gram2_left_eq box27074_4_gram2_right_eq box27074_4_gram3_checked box27074_4_gram4_checked

private theorem box27074_4_gram5_run : box27074_4_gram1_right.bind (run row27074Orientation.signs 0 0x0) = box27074_4_gram1_right :=
  run_from_zero row27074Orientation.signs 0 box27074_4_gram1_right

private def box27074_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_4_gram1_right 0 0 4 7 (-64837470614227) false).map Grid.toRows)
private def box27074_4_gram5_left : Option (Grid 12) := box27074_4_gram5_leftRows.map Grid.ofRows
private theorem box27074_4_gram5_left_eq : splitChild? row27074Orientation.signs box27074_4_gram1_right 0 0 4 7 (-64837470614227) false = box27074_4_gram5_left := by decide +kernel

private def box27074_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_4_gram1_right 0 0 4 7 (-64837470614227) true).map Grid.toRows)
private def box27074_4_gram5_right : Option (Grid 12) := box27074_4_gram5_rightRows.map Grid.ofRows
private theorem box27074_4_gram5_right_eq : splitChild? row27074Orientation.signs box27074_4_gram1_right 0 0 4 7 (-64837470614227) true = box27074_4_gram5_right := by decide +kernel

private def box27074_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_4_gram5_left.bind (run row27074Orientation.signs 1 0x42a7))).map Grid.toRows)
private def box27074_4_gram6_run0 : Option (Grid 12) := box27074_4_gram6_run0Rows.map Grid.ofRows
private theorem box27074_4_gram6_run0_eq : (box27074_4_gram5_left.bind (run row27074Orientation.signs 1 0x42a7)) = box27074_4_gram6_run0 := by decide +kernel

private theorem box27074_4_gram6_run : box27074_4_gram5_left.bind (run row27074Orientation.signs 1 0x42a7) = box27074_4_gram6_run0 :=
  box27074_4_gram6_run0_eq

private def box27074_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_4_gram6_run0 0 0 0 7 (64837470614226) false).map Grid.toRows)
private def box27074_4_gram6_left : Option (Grid 12) := box27074_4_gram6_leftRows.map Grid.ofRows
private theorem box27074_4_gram6_left_eq : splitChild? row27074Orientation.signs box27074_4_gram6_run0 0 0 0 7 (64837470614226) false = box27074_4_gram6_left := by decide +kernel

private def box27074_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_4_gram6_run0 0 0 0 7 (64837470614226) true).map Grid.toRows)
private def box27074_4_gram6_right : Option (Grid 12) := box27074_4_gram6_rightRows.map Grid.ofRows
private theorem box27074_4_gram6_right_eq : splitChild? row27074Orientation.signs box27074_4_gram6_run0 0 0 0 7 (64837470614226) true = box27074_4_gram6_right := by decide +kernel

private def box27074_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_4_gram6_left.bind (run row27074Orientation.signs 5 0x31203241213042703270))).map Grid.toRows)
private def box27074_4_gram7_run0 : Option (Grid 12) := box27074_4_gram7_run0Rows.map Grid.ofRows
private theorem box27074_4_gram7_run0_eq : (box27074_4_gram6_left.bind (run row27074Orientation.signs 5 0x31203241213042703270)) = box27074_4_gram7_run0 := by decide +kernel

private theorem box27074_4_gram7_run : box27074_4_gram6_left.bind (run row27074Orientation.signs 5 0x31203241213042703270) = box27074_4_gram7_run0 :=
  box27074_4_gram7_run0_eq

def box27074_4_gram7 : Tree 12 := .close 5 0x31203241213042703270
private theorem box27074_4_gram7_checked : box27074_4_gram7.checkToFrom row27074Orientation.signs (fun _ => false) box27074_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box27074_4_gram7_run (by decide +kernel)

private def box27074_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_4_gram6_right.bind (run row27074Orientation.signs 2 0x70a4a072))).map Grid.toRows)
private def box27074_4_gram8_run0 : Option (Grid 12) := box27074_4_gram8_run0Rows.map Grid.ofRows
private theorem box27074_4_gram8_run0_eq : (box27074_4_gram6_right.bind (run row27074Orientation.signs 2 0x70a4a072)) = box27074_4_gram8_run0 := by decide +kernel

private theorem box27074_4_gram8_run : box27074_4_gram6_right.bind (run row27074Orientation.signs 2 0x70a4a072) = box27074_4_gram8_run0 :=
  box27074_4_gram8_run0_eq

def box27074_4_gram8 : Tree 12 := .close 2 0x70a4a072
private theorem box27074_4_gram8_checked : box27074_4_gram8.checkToFrom row27074Orientation.signs (fun _ => false) box27074_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box27074_4_gram8_run (by decide +kernel)

def box27074_4_gram6 : Tree 12 := .split 1 0x42a7 0 7 (64837470614226) box27074_4_gram7 box27074_4_gram8
private theorem box27074_4_gram6_checked : box27074_4_gram6.checkToFrom row27074Orientation.signs (fun _ => false) box27074_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box27074_4_gram6_run box27074_4_gram6_left_eq box27074_4_gram6_right_eq box27074_4_gram7_checked box27074_4_gram8_checked

private theorem box27074_4_gram9_run : box27074_4_gram5_right.bind (run row27074Orientation.signs 0 0x0) = box27074_4_gram5_right :=
  run_from_zero row27074Orientation.signs 0 box27074_4_gram5_right

private def box27074_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_4_gram5_right 0 0 0 7 (64837470614226) false).map Grid.toRows)
private def box27074_4_gram9_left : Option (Grid 12) := box27074_4_gram9_leftRows.map Grid.ofRows
private theorem box27074_4_gram9_left_eq : splitChild? row27074Orientation.signs box27074_4_gram5_right 0 0 0 7 (64837470614226) false = box27074_4_gram9_left := by decide +kernel

private def box27074_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_4_gram5_right 0 0 0 7 (64837470614226) true).map Grid.toRows)
private def box27074_4_gram9_right : Option (Grid 12) := box27074_4_gram9_rightRows.map Grid.ofRows
private theorem box27074_4_gram9_right_eq : splitChild? row27074Orientation.signs box27074_4_gram5_right 0 0 0 7 (64837470614226) true = box27074_4_gram9_right := by decide +kernel

private def box27074_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_4_gram9_left.bind (run row27074Orientation.signs 8 0x72a3a273a37273203210213032707340))).map Grid.toRows)
private def box27074_4_gram10_run0 : Option (Grid 12) := box27074_4_gram10_run0Rows.map Grid.ofRows
private theorem box27074_4_gram10_run0_eq : (box27074_4_gram9_left.bind (run row27074Orientation.signs 8 0x72a3a273a37273203210213032707340)) = box27074_4_gram10_run0 := by decide +kernel

private theorem box27074_4_gram10_run : box27074_4_gram9_left.bind (run row27074Orientation.signs 8 0x72a3a273a37273203210213032707340) = box27074_4_gram10_run0 :=
  box27074_4_gram10_run0_eq

def box27074_4_gram10 : Tree 12 := .close 8 0x72a3a273a37273203210213032707340
private theorem box27074_4_gram10_checked : box27074_4_gram10.checkToFrom row27074Orientation.signs (fun _ => false) box27074_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box27074_4_gram10_run (by decide +kernel)

private def box27074_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_4_gram9_right.bind (run row27074Orientation.signs 22 0x8043321092a684a021303210a2538043423184a0213032108043a04184a042a0a130213080a3a07232707340))).map Grid.toRows)
private def box27074_4_gram11_run0 : Option (Grid 12) := box27074_4_gram11_run0Rows.map Grid.ofRows
private theorem box27074_4_gram11_run0_eq : (box27074_4_gram9_right.bind (run row27074Orientation.signs 22 0x8043321092a684a021303210a2538043423184a0213032108043a04184a042a0a130213080a3a07232707340)) = box27074_4_gram11_run0 := by decide +kernel

private theorem box27074_4_gram11_run : box27074_4_gram9_right.bind (run row27074Orientation.signs 22 0x8043321092a684a021303210a2538043423184a0213032108043a04184a042a0a130213080a3a07232707340) = box27074_4_gram11_run0 :=
  box27074_4_gram11_run0_eq

private def box27074_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_4_gram11_run0 0 0 0 7 (88303735957384) false).map Grid.toRows)
private def box27074_4_gram11_left : Option (Grid 12) := box27074_4_gram11_leftRows.map Grid.ofRows
private theorem box27074_4_gram11_left_eq : splitChild? row27074Orientation.signs box27074_4_gram11_run0 0 0 0 7 (88303735957384) false = box27074_4_gram11_left := by decide +kernel

private def box27074_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_4_gram11_run0 0 0 0 7 (88303735957384) true).map Grid.toRows)
private def box27074_4_gram11_right : Option (Grid 12) := box27074_4_gram11_rightRows.map Grid.ofRows
private theorem box27074_4_gram11_right_eq : splitChild? row27074Orientation.signs box27074_4_gram11_run0 0 0 0 7 (88303735957384) true = box27074_4_gram11_right := by decide +kernel

private def box27074_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_4_gram11_left.bind (run row27074Orientation.signs 32 0x4230321032a7a2964296a98192818271982173408230713021307320321064a992a681438043a962a98192818271982174a08470a270827032707340a1407140213092a681438043a07274a08470a27032707340))).map Grid.toRows)
private def box27074_4_gram12_run0 : Option (Grid 12) := box27074_4_gram12_run0Rows.map Grid.ofRows
private theorem box27074_4_gram12_run0_eq : (box27074_4_gram11_left.bind (run row27074Orientation.signs 32 0x4230321032a7a2964296a98192818271982173408230713021307320321064a992a681438043a962a98192818271982174a08470a270827032707340a1407140213092a681438043a07274a08470a27032707340)) = box27074_4_gram12_run0 := by decide +kernel

private def box27074_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_4_gram12_run0.bind (run row27074Orientation.signs 10 0x4230321032a7a2964296a9819281827198217340))).map Grid.toRows)
private def box27074_4_gram12_run32 : Option (Grid 12) := box27074_4_gram12_run32Rows.map Grid.ofRows
private theorem box27074_4_gram12_run32_eq : (box27074_4_gram12_run0.bind (run row27074Orientation.signs 10 0x4230321032a7a2964296a9819281827198217340)) = box27074_4_gram12_run32 := by decide +kernel

private theorem box27074_4_gram12_run : box27074_4_gram11_left.bind (run row27074Orientation.signs 42 0x4230321032a7a2964296a98192818271982173408230713021307320321064a992a681438043a962a98192818271982174a08470a270827032707340a1407140213092a681438043a07274a08470a27032707340) = box27074_4_gram12_run32 :=
  run_from_eq row27074Orientation.signs 32 10 0x4230321032a7a2964296a98192818271982173408230713021307320321064a992a681438043a962a98192818271982174a08470a270827032707340a1407140213092a681438043a07274a08470a27032707340 box27074_4_gram12_run0_eq (box27074_4_gram12_run32_eq)

def box27074_4_gram12 : Tree 12 := .close 42 0x4230321032a7a2964296a98192818271982173408230713021307320321064a992a681438043a962a98192818271982174a08470a270827032707340a1407140213092a681438043a07274a08470a27032707340
private theorem box27074_4_gram12_checked : box27074_4_gram12.checkToFrom row27074Orientation.signs (fun _ => false) box27074_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box27074_4_gram12_run (by decide +kernel)

private def box27074_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_4_gram11_right.bind (run row27074Orientation.signs 32 0x429692819821827042702130321064a992a681438043a962a9819281982184a074a08470a2708270a1402130321092a680a38143a072a9629281827184a021808470a270827032707340))).map Grid.toRows)
private def box27074_4_gram13_run0 : Option (Grid 12) := box27074_4_gram13_run0Rows.map Grid.ofRows
private theorem box27074_4_gram13_run0_eq : (box27074_4_gram11_right.bind (run row27074Orientation.signs 32 0x429692819821827042702130321064a992a681438043a962a9819281982184a074a08470a2708270a1402130321092a680a38143a072a9629281827184a021808470a270827032707340)) = box27074_4_gram13_run0 := by decide +kernel

private def box27074_4_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_4_gram13_run0.bind (run row27074Orientation.signs 5 0x42969281982182704270))).map Grid.toRows)
private def box27074_4_gram13_run32 : Option (Grid 12) := box27074_4_gram13_run32Rows.map Grid.ofRows
private theorem box27074_4_gram13_run32_eq : (box27074_4_gram13_run0.bind (run row27074Orientation.signs 5 0x42969281982182704270)) = box27074_4_gram13_run32 := by decide +kernel

private theorem box27074_4_gram13_run : box27074_4_gram11_right.bind (run row27074Orientation.signs 37 0x429692819821827042702130321064a992a681438043a962a9819281982184a074a08470a2708270a1402130321092a680a38143a072a9629281827184a021808470a270827032707340) = box27074_4_gram13_run32 :=
  run_from_eq row27074Orientation.signs 32 5 0x429692819821827042702130321064a992a681438043a962a9819281982184a074a08470a2708270a1402130321092a680a38143a072a9629281827184a021808470a270827032707340 box27074_4_gram13_run0_eq (box27074_4_gram13_run32_eq)

def box27074_4_gram13 : Tree 12 := .close 37 0x429692819821827042702130321064a992a681438043a962a9819281982184a074a08470a2708270a1402130321092a680a38143a072a9629281827184a021808470a270827032707340
private theorem box27074_4_gram13_checked : box27074_4_gram13.checkToFrom row27074Orientation.signs (fun _ => false) box27074_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box27074_4_gram13_run (by decide +kernel)

def box27074_4_gram11 : Tree 12 := .split 22 0x8043321092a684a021303210a2538043423184a0213032108043a04184a042a0a130213080a3a07232707340 0 7 (88303735957384) box27074_4_gram12 box27074_4_gram13
private theorem box27074_4_gram11_checked : box27074_4_gram11.checkToFrom row27074Orientation.signs (fun _ => false) box27074_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box27074_4_gram11_run box27074_4_gram11_left_eq box27074_4_gram11_right_eq box27074_4_gram12_checked box27074_4_gram13_checked

def box27074_4_gram9 : Tree 12 := .split 0 0x0 0 7 (64837470614226) box27074_4_gram10 box27074_4_gram11
private theorem box27074_4_gram9_checked : box27074_4_gram9.checkToFrom row27074Orientation.signs (fun _ => false) box27074_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box27074_4_gram9_run box27074_4_gram9_left_eq box27074_4_gram9_right_eq box27074_4_gram10_checked box27074_4_gram11_checked

def box27074_4_gram5 : Tree 12 := .split 0 0x0 4 7 (-64837470614227) box27074_4_gram6 box27074_4_gram9
private theorem box27074_4_gram5_checked : box27074_4_gram5.checkToFrom row27074Orientation.signs (fun _ => false) box27074_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27074_4_gram5_run box27074_4_gram5_left_eq box27074_4_gram5_right_eq box27074_4_gram6_checked box27074_4_gram9_checked

def box27074_4_gram1 : Tree 12 := .split 0 0x0 4 7 (-111770001300544) box27074_4_gram2 box27074_4_gram5
private theorem box27074_4_gram1_checked : box27074_4_gram1.checkToFrom row27074Orientation.signs (fun _ => false) box27074_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27074_4_gram1_run box27074_4_gram1_left_eq box27074_4_gram1_right_eq box27074_4_gram2_checked box27074_4_gram5_checked

private def box27074_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_4_gram0_right.bind (run row27074Orientation.signs 1 0xa072))).map Grid.toRows)
private def box27074_4_gram14_run0 : Option (Grid 12) := box27074_4_gram14_run0Rows.map Grid.ofRows
private theorem box27074_4_gram14_run0_eq : (box27074_4_gram0_right.bind (run row27074Orientation.signs 1 0xa072)) = box27074_4_gram14_run0 := by decide +kernel

private theorem box27074_4_gram14_run : box27074_4_gram0_right.bind (run row27074Orientation.signs 1 0xa072) = box27074_4_gram14_run0 :=
  box27074_4_gram14_run0_eq

private def box27074_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_4_gram14_run0 0 0 4 7 (-111770001300544) false).map Grid.toRows)
private def box27074_4_gram14_left : Option (Grid 12) := box27074_4_gram14_leftRows.map Grid.ofRows
private theorem box27074_4_gram14_left_eq : splitChild? row27074Orientation.signs box27074_4_gram14_run0 0 0 4 7 (-111770001300544) false = box27074_4_gram14_left := by decide +kernel

private def box27074_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_4_gram14_run0 0 0 4 7 (-111770001300544) true).map Grid.toRows)
private def box27074_4_gram14_right : Option (Grid 12) := box27074_4_gram14_rightRows.map Grid.ofRows
private theorem box27074_4_gram14_right_eq : splitChild? row27074Orientation.signs box27074_4_gram14_run0 0 0 4 7 (-111770001300544) true = box27074_4_gram14_right := by decide +kernel

private def box27074_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_4_gram14_left.bind (run row27074Orientation.signs 2 0x804384a7))).map Grid.toRows)
private def box27074_4_gram15_run0 : Option (Grid 12) := box27074_4_gram15_run0Rows.map Grid.ofRows
private theorem box27074_4_gram15_run0_eq : (box27074_4_gram14_left.bind (run row27074Orientation.signs 2 0x804384a7)) = box27074_4_gram15_run0 := by decide +kernel

private theorem box27074_4_gram15_run : box27074_4_gram14_left.bind (run row27074Orientation.signs 2 0x804384a7) = box27074_4_gram15_run0 :=
  box27074_4_gram15_run0_eq

private def box27074_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_4_gram15_run0 0 0 0 7 (158702531986860) false).map Grid.toRows)
private def box27074_4_gram15_left : Option (Grid 12) := box27074_4_gram15_leftRows.map Grid.ofRows
private theorem box27074_4_gram15_left_eq : splitChild? row27074Orientation.signs box27074_4_gram15_run0 0 0 0 7 (158702531986860) false = box27074_4_gram15_left := by decide +kernel

private def box27074_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_4_gram15_run0 0 0 0 7 (158702531986860) true).map Grid.toRows)
private def box27074_4_gram15_right : Option (Grid 12) := box27074_4_gram15_rightRows.map Grid.ofRows
private theorem box27074_4_gram15_right_eq : splitChild? row27074Orientation.signs box27074_4_gram15_run0 0 0 0 7 (158702531986860) true = box27074_4_gram15_right := by decide +kernel

private def box27074_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_4_gram15_left.bind (run row27074Orientation.signs 13 0x50425041542142802180827054a742a780a3a072a53232707340))).map Grid.toRows)
private def box27074_4_gram16_run0 : Option (Grid 12) := box27074_4_gram16_run0Rows.map Grid.ofRows
private theorem box27074_4_gram16_run0_eq : (box27074_4_gram15_left.bind (run row27074Orientation.signs 13 0x50425041542142802180827054a742a780a3a072a53232707340)) = box27074_4_gram16_run0 := by decide +kernel

private theorem box27074_4_gram16_run : box27074_4_gram15_left.bind (run row27074Orientation.signs 13 0x50425041542142802180827054a742a780a3a072a53232707340) = box27074_4_gram16_run0 :=
  box27074_4_gram16_run0_eq

def box27074_4_gram16 : Tree 12 := .close 13 0x50425041542142802180827054a742a780a3a072a53232707340
private theorem box27074_4_gram16_checked : box27074_4_gram16.checkToFrom row27074Orientation.signs (fun _ => false) box27074_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box27074_4_gram16_run (by decide +kernel)

private def box27074_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_4_gram15_right.bind (run row27074Orientation.signs 19 0x80a480a3a0727052504284325432423184a0218082703250843042a7508785a380a3a0838071))).map Grid.toRows)
private def box27074_4_gram17_run0 : Option (Grid 12) := box27074_4_gram17_run0Rows.map Grid.ofRows
private theorem box27074_4_gram17_run0_eq : (box27074_4_gram15_right.bind (run row27074Orientation.signs 19 0x80a480a3a0727052504284325432423184a0218082703250843042a7508785a380a3a0838071)) = box27074_4_gram17_run0 := by decide +kernel

private theorem box27074_4_gram17_run : box27074_4_gram15_right.bind (run row27074Orientation.signs 19 0x80a480a3a0727052504284325432423184a0218082703250843042a7508785a380a3a0838071) = box27074_4_gram17_run0 :=
  box27074_4_gram17_run0_eq

def box27074_4_gram17 : Tree 12 := .close 19 0x80a480a3a0727052504284325432423184a0218082703250843042a7508785a380a3a0838071
private theorem box27074_4_gram17_checked : box27074_4_gram17.checkToFrom row27074Orientation.signs (fun _ => false) box27074_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box27074_4_gram17_run (by decide +kernel)

def box27074_4_gram15 : Tree 12 := .split 2 0x804384a7 0 7 (158702531986860) box27074_4_gram16 box27074_4_gram17
private theorem box27074_4_gram15_checked : box27074_4_gram15.checkToFrom row27074Orientation.signs (fun _ => false) box27074_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box27074_4_gram15_run box27074_4_gram15_left_eq box27074_4_gram15_right_eq box27074_4_gram16_checked box27074_4_gram17_checked

private theorem box27074_4_gram18_run : box27074_4_gram14_right.bind (run row27074Orientation.signs 0 0x0) = box27074_4_gram14_right :=
  run_from_zero row27074Orientation.signs 0 box27074_4_gram14_right

private def box27074_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_4_gram14_right 0 0 4 7 (-64837470614227) false).map Grid.toRows)
private def box27074_4_gram18_left : Option (Grid 12) := box27074_4_gram18_leftRows.map Grid.ofRows
private theorem box27074_4_gram18_left_eq : splitChild? row27074Orientation.signs box27074_4_gram14_right 0 0 4 7 (-64837470614227) false = box27074_4_gram18_left := by decide +kernel

private def box27074_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_4_gram14_right 0 0 4 7 (-64837470614227) true).map Grid.toRows)
private def box27074_4_gram18_right : Option (Grid 12) := box27074_4_gram18_rightRows.map Grid.ofRows
private theorem box27074_4_gram18_right_eq : splitChild? row27074Orientation.signs box27074_4_gram14_right 0 0 4 7 (-64837470614227) true = box27074_4_gram18_right := by decide +kernel

private def box27074_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_4_gram18_left.bind (run row27074Orientation.signs 25 0xa0838043807284a182918471a3412150a1407140a13050a792a670a4a17498a1a981a041a0317140a130a174a07270417140))).map Grid.toRows)
private def box27074_4_gram19_run0 : Option (Grid 12) := box27074_4_gram19_run0Rows.map Grid.ofRows
private theorem box27074_4_gram19_run0_eq : (box27074_4_gram18_left.bind (run row27074Orientation.signs 25 0xa0838043807284a182918471a3412150a1407140a13050a792a670a4a17498a1a981a041a0317140a130a174a07270417140)) = box27074_4_gram19_run0 := by decide +kernel

private theorem box27074_4_gram19_run : box27074_4_gram18_left.bind (run row27074Orientation.signs 25 0xa0838043807284a182918471a3412150a1407140a13050a792a670a4a17498a1a981a041a0317140a130a174a07270417140) = box27074_4_gram19_run0 :=
  box27074_4_gram19_run0_eq

def box27074_4_gram19 : Tree 12 := .close 25 0xa0838043807284a182918471a3412150a1407140a13050a792a670a4a17498a1a981a041a0317140a130a174a07270417140
private theorem box27074_4_gram19_checked : box27074_4_gram19.checkToFrom row27074Orientation.signs (fun _ => false) box27074_4_gram18_left = true :=
  Tree.checkToFrom_close_eq box27074_4_gram19_run (by decide +kernel)

private def box27074_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_4_gram18_right.bind (run row27074Orientation.signs 11 0x42704231428384a021808270a13042a780a3a0727041))).map Grid.toRows)
private def box27074_4_gram20_run0 : Option (Grid 12) := box27074_4_gram20_run0Rows.map Grid.ofRows
private theorem box27074_4_gram20_run0_eq : (box27074_4_gram18_right.bind (run row27074Orientation.signs 11 0x42704231428384a021808270a13042a780a3a0727041)) = box27074_4_gram20_run0 := by decide +kernel

private theorem box27074_4_gram20_run : box27074_4_gram18_right.bind (run row27074Orientation.signs 11 0x42704231428384a021808270a13042a780a3a0727041) = box27074_4_gram20_run0 :=
  box27074_4_gram20_run0_eq

private def box27074_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_4_gram20_run0 0 0 0 7 (140612576631584) false).map Grid.toRows)
private def box27074_4_gram20_left : Option (Grid 12) := box27074_4_gram20_leftRows.map Grid.ofRows
private theorem box27074_4_gram20_left_eq : splitChild? row27074Orientation.signs box27074_4_gram20_run0 0 0 0 7 (140612576631584) false = box27074_4_gram20_left := by decide +kernel

private def box27074_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_4_gram20_run0 0 0 0 7 (140612576631584) true).map Grid.toRows)
private def box27074_4_gram20_right : Option (Grid 12) := box27074_4_gram20_rightRows.map Grid.ofRows
private theorem box27074_4_gram20_right_eq : splitChild? row27074Orientation.signs box27074_4_gram20_run0 0 0 0 7 (140612576631584) true = box27074_4_gram20_right := by decide +kernel

private def box27074_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_4_gram20_left.bind (run row27074Orientation.signs 14 0x742042a7a296a981928198212180827092a6a17480a3a072a1407140))).map Grid.toRows)
private def box27074_4_gram21_run0 : Option (Grid 12) := box27074_4_gram21_run0Rows.map Grid.ofRows
private theorem box27074_4_gram21_run0_eq : (box27074_4_gram20_left.bind (run row27074Orientation.signs 14 0x742042a7a296a981928198212180827092a6a17480a3a072a1407140)) = box27074_4_gram21_run0 := by decide +kernel

private theorem box27074_4_gram21_run : box27074_4_gram20_left.bind (run row27074Orientation.signs 14 0x742042a7a296a981928198212180827092a6a17480a3a072a1407140) = box27074_4_gram21_run0 :=
  box27074_4_gram21_run0_eq

def box27074_4_gram21 : Tree 12 := .close 14 0x742042a7a296a981928198212180827092a6a17480a3a072a1407140
private theorem box27074_4_gram21_checked : box27074_4_gram21.checkToFrom row27074Orientation.signs (fun _ => false) box27074_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box27074_4_gram21_run (by decide +kernel)

private def box27074_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_4_gram20_right.bind (run row27074Orientation.signs 9 0x107550a4a072a57154717041a14071407420))).map Grid.toRows)
private def box27074_4_gram22_run0 : Option (Grid 12) := box27074_4_gram22_run0Rows.map Grid.ofRows
private theorem box27074_4_gram22_run0_eq : (box27074_4_gram20_right.bind (run row27074Orientation.signs 9 0x107550a4a072a57154717041a14071407420)) = box27074_4_gram22_run0 := by decide +kernel

private theorem box27074_4_gram22_run : box27074_4_gram20_right.bind (run row27074Orientation.signs 9 0x107550a4a072a57154717041a14071407420) = box27074_4_gram22_run0 :=
  box27074_4_gram22_run0_eq

def box27074_4_gram22 : Tree 12 := .close 9 0x107550a4a072a57154717041a14071407420
private theorem box27074_4_gram22_checked : box27074_4_gram22.checkToFrom row27074Orientation.signs (fun _ => false) box27074_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box27074_4_gram22_run (by decide +kernel)

def box27074_4_gram20 : Tree 12 := .split 11 0x42704231428384a021808270a13042a780a3a0727041 0 7 (140612576631584) box27074_4_gram21 box27074_4_gram22
private theorem box27074_4_gram20_checked : box27074_4_gram20.checkToFrom row27074Orientation.signs (fun _ => false) box27074_4_gram18_right = true :=
  Tree.checkToFrom_split_eq box27074_4_gram20_run box27074_4_gram20_left_eq box27074_4_gram20_right_eq box27074_4_gram21_checked box27074_4_gram22_checked

def box27074_4_gram18 : Tree 12 := .split 0 0x0 4 7 (-64837470614227) box27074_4_gram19 box27074_4_gram20
private theorem box27074_4_gram18_checked : box27074_4_gram18.checkToFrom row27074Orientation.signs (fun _ => false) box27074_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box27074_4_gram18_run box27074_4_gram18_left_eq box27074_4_gram18_right_eq box27074_4_gram19_checked box27074_4_gram20_checked

def box27074_4_gram14 : Tree 12 := .split 1 0xa072 4 7 (-111770001300544) box27074_4_gram15 box27074_4_gram18
private theorem box27074_4_gram14_checked : box27074_4_gram14.checkToFrom row27074Orientation.signs (fun _ => false) box27074_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27074_4_gram14_run box27074_4_gram14_left_eq box27074_4_gram14_right_eq box27074_4_gram15_checked box27074_4_gram18_checked

def box27074_4_gram0 : Tree 12 := .split 5 0xa2533210a573a0432150 0 7 (111770001300543) box27074_4_gram1 box27074_4_gram14
private theorem box27074_4_gram0_checked : box27074_4_gram0.checkToFrom row27074Orientation.signs (fun _ => false) box27074_4_start = true :=
  Tree.checkToFrom_split_eq box27074_4_gram0_run box27074_4_gram0_left_eq box27074_4_gram0_right_eq box27074_4_gram1_checked box27074_4_gram14_checked

def box27074_4 : CoherenceTree 12 := .box box27074_4_gram0

theorem box27074_4_checked : box27074_4.withAngles row27074Pattern row27074Orientation.signs row27074Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27074Pattern) (s := row27074Orientation.signs) (cuts := row27074Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27074_4_gram0)
    box27074_4_start_eq box27074_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
