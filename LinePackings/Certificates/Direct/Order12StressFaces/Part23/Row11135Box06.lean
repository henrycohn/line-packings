module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11135 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11135_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11135Pattern row11135Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box11135_6_start : Option (Grid 12) := box11135_6_startRows.map Grid.ofRows
private theorem box11135_6_start_eq : (some (angleStart row11135Pattern row11135Cuts (206004498580110, 206373934487043))) = box11135_6_start := by decide +kernel

private def box11135_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_6_start.bind (run row11135Orientation.signs 2 0x85b6b265))).map Grid.toRows)
private def box11135_6_gram0_run0 : Option (Grid 12) := box11135_6_gram0_run0Rows.map Grid.ofRows
private theorem box11135_6_gram0_run0_eq : (box11135_6_start.bind (run row11135Orientation.signs 2 0x85b6b265)) = box11135_6_gram0_run0 := by decide +kernel

private theorem box11135_6_gram0_run : box11135_6_start.bind (run row11135Orientation.signs 2 0x85b6b265) = box11135_6_gram0_run0 :=
  box11135_6_gram0_run0_eq

private def box11135_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_6_gram0_run0 0 0 3 6 (115447380884958) false).map Grid.toRows)
private def box11135_6_gram0_left : Option (Grid 12) := box11135_6_gram0_leftRows.map Grid.ofRows
private theorem box11135_6_gram0_left_eq : splitChild? row11135Orientation.signs box11135_6_gram0_run0 0 0 3 6 (115447380884958) false = box11135_6_gram0_left := by decide +kernel

private def box11135_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_6_gram0_run0 0 0 3 6 (115447380884958) true).map Grid.toRows)
private def box11135_6_gram0_right : Option (Grid 12) := box11135_6_gram0_rightRows.map Grid.ofRows
private theorem box11135_6_gram0_right_eq : splitChild? row11135Orientation.signs box11135_6_gram0_run0 0 0 3 6 (115447380884958) true = box11135_6_gram0_right := by decide +kernel

private theorem box11135_6_gram1_run : box11135_6_gram0_left.bind (run row11135Orientation.signs 0 0x0) = box11135_6_gram0_left :=
  run_from_zero row11135Orientation.signs 0 box11135_6_gram0_left

private def box11135_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_6_gram0_left 0 0 3 4 (101688156262597) false).map Grid.toRows)
private def box11135_6_gram1_left : Option (Grid 12) := box11135_6_gram1_leftRows.map Grid.ofRows
private theorem box11135_6_gram1_left_eq : splitChild? row11135Orientation.signs box11135_6_gram0_left 0 0 3 4 (101688156262597) false = box11135_6_gram1_left := by decide +kernel

private def box11135_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_6_gram0_left 0 0 3 4 (101688156262597) true).map Grid.toRows)
private def box11135_6_gram1_right : Option (Grid 12) := box11135_6_gram1_rightRows.map Grid.ofRows
private theorem box11135_6_gram1_right_eq : splitChild? row11135Orientation.signs box11135_6_gram0_left 0 0 3 4 (101688156262597) true = box11135_6_gram1_right := by decide +kernel

private def box11135_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_6_gram1_left.bind (run row11135Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11135_6_gram2_run0 : Option (Grid 12) := box11135_6_gram2_run0Rows.map Grid.ofRows
private theorem box11135_6_gram2_run0_eq : (box11135_6_gram1_left.bind (run row11135Orientation.signs 1 0x3210)) = box11135_6_gram2_run0 := by decide +kernel

private theorem box11135_6_gram2_run : box11135_6_gram1_left.bind (run row11135Orientation.signs 1 0x3210) = box11135_6_gram2_run0 :=
  box11135_6_gram2_run0_eq

private def box11135_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_6_gram2_run0 0 0 3 6 (69984104083915) false).map Grid.toRows)
private def box11135_6_gram2_left : Option (Grid 12) := box11135_6_gram2_leftRows.map Grid.ofRows
private theorem box11135_6_gram2_left_eq : splitChild? row11135Orientation.signs box11135_6_gram2_run0 0 0 3 6 (69984104083915) false = box11135_6_gram2_left := by decide +kernel

private def box11135_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_6_gram2_run0 0 0 3 6 (69984104083915) true).map Grid.toRows)
private def box11135_6_gram2_right : Option (Grid 12) := box11135_6_gram2_rightRows.map Grid.ofRows
private theorem box11135_6_gram2_right_eq : splitChild? row11135Orientation.signs box11135_6_gram2_run0 0 0 3 6 (69984104083915) true = box11135_6_gram2_right := by decide +kernel

private def box11135_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_6_gram2_left.bind (run row11135Orientation.signs 5 0x946393b8b9a7b376ba63))).map Grid.toRows)
private def box11135_6_gram3_run0 : Option (Grid 12) := box11135_6_gram3_run0Rows.map Grid.ofRows
private theorem box11135_6_gram3_run0_eq : (box11135_6_gram2_left.bind (run row11135Orientation.signs 5 0x946393b8b9a7b376ba63)) = box11135_6_gram3_run0 := by decide +kernel

private theorem box11135_6_gram3_run : box11135_6_gram2_left.bind (run row11135Orientation.signs 5 0x946393b8b9a7b376ba63) = box11135_6_gram3_run0 :=
  box11135_6_gram3_run0_eq

def box11135_6_gram3 : Tree 12 := .close 5 0x946393b8b9a7b376ba63
private theorem box11135_6_gram3_checked : box11135_6_gram3.checkToFrom row11135Orientation.signs (fun _ => false) box11135_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box11135_6_gram3_run (by decide +kernel)

private def box11135_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_6_gram2_right.bind (run row11135Orientation.signs 1 0xb496))).map Grid.toRows)
private def box11135_6_gram4_run0 : Option (Grid 12) := box11135_6_gram4_run0Rows.map Grid.ofRows
private theorem box11135_6_gram4_run0_eq : (box11135_6_gram2_right.bind (run row11135Orientation.signs 1 0xb496)) = box11135_6_gram4_run0 := by decide +kernel

private theorem box11135_6_gram4_run : box11135_6_gram2_right.bind (run row11135Orientation.signs 1 0xb496) = box11135_6_gram4_run0 :=
  box11135_6_gram4_run0_eq

private def box11135_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_6_gram4_run0 0 0 3 4 (60876132174287) false).map Grid.toRows)
private def box11135_6_gram4_left : Option (Grid 12) := box11135_6_gram4_leftRows.map Grid.ofRows
private theorem box11135_6_gram4_left_eq : splitChild? row11135Orientation.signs box11135_6_gram4_run0 0 0 3 4 (60876132174287) false = box11135_6_gram4_left := by decide +kernel

private def box11135_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_6_gram4_run0 0 0 3 4 (60876132174287) true).map Grid.toRows)
private def box11135_6_gram4_right : Option (Grid 12) := box11135_6_gram4_rightRows.map Grid.ofRows
private theorem box11135_6_gram4_right_eq : splitChild? row11135Orientation.signs box11135_6_gram4_run0 0 0 3 4 (60876132174287) true = box11135_6_gram4_right := by decide +kernel

private def box11135_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_6_gram4_left.bind (run row11135Orientation.signs 10 0xb398b9a7b496ba63b398b9a79364ba63a6434031))).map Grid.toRows)
private def box11135_6_gram5_run0 : Option (Grid 12) := box11135_6_gram5_run0Rows.map Grid.ofRows
private theorem box11135_6_gram5_run0_eq : (box11135_6_gram4_left.bind (run row11135Orientation.signs 10 0xb398b9a7b496ba63b398b9a79364ba63a6434031)) = box11135_6_gram5_run0 := by decide +kernel

private theorem box11135_6_gram5_run : box11135_6_gram4_left.bind (run row11135Orientation.signs 10 0xb398b9a7b496ba63b398b9a79364ba63a6434031) = box11135_6_gram5_run0 :=
  box11135_6_gram5_run0_eq

private def box11135_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_6_gram5_run0 0 0 3 6 (92715742484436) false).map Grid.toRows)
private def box11135_6_gram5_left : Option (Grid 12) := box11135_6_gram5_leftRows.map Grid.ofRows
private theorem box11135_6_gram5_left_eq : splitChild? row11135Orientation.signs box11135_6_gram5_run0 0 0 3 6 (92715742484436) false = box11135_6_gram5_left := by decide +kernel

private def box11135_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_6_gram5_run0 0 0 3 6 (92715742484436) true).map Grid.toRows)
private def box11135_6_gram5_right : Option (Grid 12) := box11135_6_gram5_rightRows.map Grid.ofRows
private theorem box11135_6_gram5_right_eq : splitChild? row11135Orientation.signs box11135_6_gram5_run0 0 0 3 6 (92715742484436) true = box11135_6_gram5_right := by decide +kernel

private def box11135_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_6_gram5_left.bind (run row11135Orientation.signs 4 0xb398b3a69364a643))).map Grid.toRows)
private def box11135_6_gram6_run0 : Option (Grid 12) := box11135_6_gram6_run0Rows.map Grid.ofRows
private theorem box11135_6_gram6_run0_eq : (box11135_6_gram5_left.bind (run row11135Orientation.signs 4 0xb398b3a69364a643)) = box11135_6_gram6_run0 := by decide +kernel

private theorem box11135_6_gram6_run : box11135_6_gram5_left.bind (run row11135Orientation.signs 4 0xb398b3a69364a643) = box11135_6_gram6_run0 :=
  box11135_6_gram6_run0_eq

def box11135_6_gram6 : Tree 12 := .close 4 0xb398b3a69364a643
private theorem box11135_6_gram6_checked : box11135_6_gram6.checkToFrom row11135Orientation.signs (fun _ => false) box11135_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box11135_6_gram6_run (by decide +kernel)

private def box11135_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_6_gram5_right.bind (run row11135Orientation.signs 3 0xa6b3ba63b3a6))).map Grid.toRows)
private def box11135_6_gram7_run0 : Option (Grid 12) := box11135_6_gram7_run0Rows.map Grid.ofRows
private theorem box11135_6_gram7_run0_eq : (box11135_6_gram5_right.bind (run row11135Orientation.signs 3 0xa6b3ba63b3a6)) = box11135_6_gram7_run0 := by decide +kernel

private theorem box11135_6_gram7_run : box11135_6_gram5_right.bind (run row11135Orientation.signs 3 0xa6b3ba63b3a6) = box11135_6_gram7_run0 :=
  box11135_6_gram7_run0_eq

private def box11135_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_6_gram7_run0 0 0 3 4 (40470120130132) false).map Grid.toRows)
private def box11135_6_gram7_left : Option (Grid 12) := box11135_6_gram7_leftRows.map Grid.ofRows
private theorem box11135_6_gram7_left_eq : splitChild? row11135Orientation.signs box11135_6_gram7_run0 0 0 3 4 (40470120130132) false = box11135_6_gram7_left := by decide +kernel

private def box11135_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_6_gram7_run0 0 0 3 4 (40470120130132) true).map Grid.toRows)
private def box11135_6_gram7_right : Option (Grid 12) := box11135_6_gram7_rightRows.map Grid.ofRows
private theorem box11135_6_gram7_right_eq : splitChild? row11135Orientation.signs box11135_6_gram7_run0 0 0 3 4 (40470120130132) true = box11135_6_gram7_right := by decide +kernel

private def box11135_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_6_gram7_left.bind (run row11135Orientation.signs 6 0xb398b9a7b3a6a9649364a643))).map Grid.toRows)
private def box11135_6_gram8_run0 : Option (Grid 12) := box11135_6_gram8_run0Rows.map Grid.ofRows
private theorem box11135_6_gram8_run0_eq : (box11135_6_gram7_left.bind (run row11135Orientation.signs 6 0xb398b9a7b3a6a9649364a643)) = box11135_6_gram8_run0 := by decide +kernel

private theorem box11135_6_gram8_run : box11135_6_gram7_left.bind (run row11135Orientation.signs 6 0xb398b9a7b3a6a9649364a643) = box11135_6_gram8_run0 :=
  box11135_6_gram8_run0_eq

def box11135_6_gram8 : Tree 12 := .close 6 0xb398b9a7b3a6a9649364a643
private theorem box11135_6_gram8_checked : box11135_6_gram8.checkToFrom row11135Orientation.signs (fun _ => false) box11135_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box11135_6_gram8_run (by decide +kernel)

private def box11135_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_6_gram7_right.bind (run row11135Orientation.signs 16 0xb2a3ba43a243a3b2ba32b4323240b398b9a7a2b5a9649364b263a64340313240))).map Grid.toRows)
private def box11135_6_gram9_run0 : Option (Grid 12) := box11135_6_gram9_run0Rows.map Grid.ofRows
private theorem box11135_6_gram9_run0_eq : (box11135_6_gram7_right.bind (run row11135Orientation.signs 16 0xb2a3ba43a243a3b2ba32b4323240b398b9a7a2b5a9649364b263a64340313240)) = box11135_6_gram9_run0 := by decide +kernel

private theorem box11135_6_gram9_run : box11135_6_gram7_right.bind (run row11135Orientation.signs 16 0xb2a3ba43a243a3b2ba32b4323240b398b9a7a2b5a9649364b263a64340313240) = box11135_6_gram9_run0 :=
  box11135_6_gram9_run0_eq

def box11135_6_gram9 : Tree 12 := .close 16 0xb2a3ba43a243a3b2ba32b4323240b398b9a7a2b5a9649364b263a64340313240
private theorem box11135_6_gram9_checked : box11135_6_gram9.checkToFrom row11135Orientation.signs (fun _ => false) box11135_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box11135_6_gram9_run (by decide +kernel)

def box11135_6_gram7 : Tree 12 := .split 3 0xa6b3ba63b3a6 3 4 (40470120130132) box11135_6_gram8 box11135_6_gram9
private theorem box11135_6_gram7_checked : box11135_6_gram7.checkToFrom row11135Orientation.signs (fun _ => false) box11135_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box11135_6_gram7_run box11135_6_gram7_left_eq box11135_6_gram7_right_eq box11135_6_gram8_checked box11135_6_gram9_checked

def box11135_6_gram5 : Tree 12 := .split 10 0xb398b9a7b496ba63b398b9a79364ba63a6434031 3 6 (92715742484436) box11135_6_gram6 box11135_6_gram7
private theorem box11135_6_gram5_checked : box11135_6_gram5.checkToFrom row11135Orientation.signs (fun _ => false) box11135_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box11135_6_gram5_run box11135_6_gram5_left_eq box11135_6_gram5_right_eq box11135_6_gram6_checked box11135_6_gram7_checked

private def box11135_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_6_gram4_right.bind (run row11135Orientation.signs 32 0x4032324142314031432132402130432032a993b8a3b7b9a7a2b5b3a5ba64b2a3a2535362ba326532b43253b8b398b9a7b4a7a2b5b265ba63b26365b25362b3426342743293403240b398b9a7b4a7b265ba63b26372634263904365b29062b34260427432934032407430b4a7b2659264ba63b2637263426365b29362906263427042604274326032726132407430b376b265926472634263214365b2634270327261324072634263634232404263924332409364a6434031))).map Grid.toRows)
private def box11135_6_gram10_run0 : Option (Grid 12) := box11135_6_gram10_run0Rows.map Grid.ofRows
private theorem box11135_6_gram10_run0_eq : (box11135_6_gram4_right.bind (run row11135Orientation.signs 32 0x4032324142314031432132402130432032a993b8a3b7b9a7a2b5b3a5ba64b2a3a2535362ba326532b43253b8b398b9a7b4a7a2b5b265ba63b26365b25362b3426342743293403240b398b9a7b4a7b265ba63b26372634263904365b29062b34260427432934032407430b4a7b2659264ba63b2637263426365b29362906263427042604274326032726132407430b376b265926472634263214365b2634270327261324072634263634232404263924332409364a6434031)) = box11135_6_gram10_run0 := by decide +kernel

private def box11135_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_6_gram10_run0.bind (run row11135Orientation.signs 32 0x4032324142314031432132402130432032a993b8a3b7b9a7a2b5b3a5ba64b2a3a2535362ba326532b43253b8b398b9a7b4a7a2b5b265ba63b26365b25362b3426342743293403240b398b9a7b4a7b265ba63b26372634263904365b29062b34260427432934032407430b4a7b2659264ba63b26372634263))).map Grid.toRows)
private def box11135_6_gram10_run32 : Option (Grid 12) := box11135_6_gram10_run32Rows.map Grid.ofRows
private theorem box11135_6_gram10_run32_eq : (box11135_6_gram10_run0.bind (run row11135Orientation.signs 32 0x4032324142314031432132402130432032a993b8a3b7b9a7a2b5b3a5ba64b2a3a2535362ba326532b43253b8b398b9a7b4a7a2b5b265ba63b26365b25362b3426342743293403240b398b9a7b4a7b265ba63b26372634263904365b29062b34260427432934032407430b4a7b2659264ba63b26372634263)) = box11135_6_gram10_run32 := by decide +kernel

private def box11135_6_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_6_gram10_run32.bind (run row11135Orientation.signs 28 0x4032324142314031432132402130432032a993b8a3b7b9a7a2b5b3a5ba64b2a3a2535362ba326532b43253b8b398b9a7b4a7a2b5b265ba63))).map Grid.toRows)
private def box11135_6_gram10_run64 : Option (Grid 12) := box11135_6_gram10_run64Rows.map Grid.ofRows
private theorem box11135_6_gram10_run64_eq : (box11135_6_gram10_run32.bind (run row11135Orientation.signs 28 0x4032324142314031432132402130432032a993b8a3b7b9a7a2b5b3a5ba64b2a3a2535362ba326532b43253b8b398b9a7b4a7a2b5b265ba63)) = box11135_6_gram10_run64 := by decide +kernel

private theorem box11135_6_gram10_run : box11135_6_gram4_right.bind (run row11135Orientation.signs 92 0x4032324142314031432132402130432032a993b8a3b7b9a7a2b5b3a5ba64b2a3a2535362ba326532b43253b8b398b9a7b4a7a2b5b265ba63b26365b25362b3426342743293403240b398b9a7b4a7b265ba63b26372634263904365b29062b34260427432934032407430b4a7b2659264ba63b2637263426365b29362906263427042604274326032726132407430b376b265926472634263214365b2634270327261324072634263634232404263924332409364a6434031) = box11135_6_gram10_run64 :=
  run_from_eq row11135Orientation.signs 32 60 0x4032324142314031432132402130432032a993b8a3b7b9a7a2b5b3a5ba64b2a3a2535362ba326532b43253b8b398b9a7b4a7a2b5b265ba63b26365b25362b3426342743293403240b398b9a7b4a7b265ba63b26372634263904365b29062b34260427432934032407430b4a7b2659264ba63b2637263426365b29362906263427042604274326032726132407430b376b265926472634263214365b2634270327261324072634263634232404263924332409364a6434031 box11135_6_gram10_run0_eq (run_from_eq row11135Orientation.signs 32 28 0x4032324142314031432132402130432032a993b8a3b7b9a7a2b5b3a5ba64b2a3a2535362ba326532b43253b8b398b9a7b4a7a2b5b265ba63b26365b25362b3426342743293403240b398b9a7b4a7b265ba63b26372634263904365b29062b34260427432934032407430b4a7b2659264ba63b26372634263 box11135_6_gram10_run32_eq (box11135_6_gram10_run64_eq))

def box11135_6_gram10 : Tree 12 := .close 92 0x4032324142314031432132402130432032a993b8a3b7b9a7a2b5b3a5ba64b2a3a2535362ba326532b43253b8b398b9a7b4a7a2b5b265ba63b26365b25362b3426342743293403240b398b9a7b4a7b265ba63b26372634263904365b29062b34260427432934032407430b4a7b2659264ba63b2637263426365b29362906263427042604274326032726132407430b376b265926472634263214365b2634270327261324072634263634232404263924332409364a6434031
private theorem box11135_6_gram10_checked : box11135_6_gram10.checkToFrom row11135Orientation.signs (fun _ => false) box11135_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box11135_6_gram10_run (by decide +kernel)

def box11135_6_gram4 : Tree 12 := .split 1 0xb496 3 4 (60876132174287) box11135_6_gram5 box11135_6_gram10
private theorem box11135_6_gram4_checked : box11135_6_gram4.checkToFrom row11135Orientation.signs (fun _ => false) box11135_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box11135_6_gram4_run box11135_6_gram4_left_eq box11135_6_gram4_right_eq box11135_6_gram5_checked box11135_6_gram10_checked

def box11135_6_gram2 : Tree 12 := .split 1 0x3210 3 6 (69984104083915) box11135_6_gram3 box11135_6_gram4
private theorem box11135_6_gram2_checked : box11135_6_gram2.checkToFrom row11135Orientation.signs (fun _ => false) box11135_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box11135_6_gram2_run box11135_6_gram2_left_eq box11135_6_gram2_right_eq box11135_6_gram3_checked box11135_6_gram4_checked

private def box11135_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_6_gram1_right.bind (run row11135Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11135_6_gram11_run0 : Option (Grid 12) := box11135_6_gram11_run0Rows.map Grid.ofRows
private theorem box11135_6_gram11_run0_eq : (box11135_6_gram1_right.bind (run row11135Orientation.signs 1 0x3041)) = box11135_6_gram11_run0 := by decide +kernel

private theorem box11135_6_gram11_run : box11135_6_gram1_right.bind (run row11135Orientation.signs 1 0x3041) = box11135_6_gram11_run0 :=
  box11135_6_gram11_run0_eq

def box11135_6_gram11 : Tree 12 := .close 1 0x3041
private theorem box11135_6_gram11_checked : box11135_6_gram11.checkToFrom row11135Orientation.signs (fun _ => false) box11135_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box11135_6_gram11_run (by decide +kernel)

def box11135_6_gram1 : Tree 12 := .split 0 0x0 3 4 (101688156262597) box11135_6_gram2 box11135_6_gram11
private theorem box11135_6_gram1_checked : box11135_6_gram1.checkToFrom row11135Orientation.signs (fun _ => false) box11135_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11135_6_gram1_run box11135_6_gram1_left_eq box11135_6_gram1_right_eq box11135_6_gram2_checked box11135_6_gram11_checked

private def box11135_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_6_gram0_right.bind (run row11135Orientation.signs 2 0xb3864361))).map Grid.toRows)
private def box11135_6_gram12_run0 : Option (Grid 12) := box11135_6_gram12_run0Rows.map Grid.ofRows
private theorem box11135_6_gram12_run0_eq : (box11135_6_gram0_right.bind (run row11135Orientation.signs 2 0xb3864361)) = box11135_6_gram12_run0 := by decide +kernel

private theorem box11135_6_gram12_run : box11135_6_gram0_right.bind (run row11135Orientation.signs 2 0xb3864361) = box11135_6_gram12_run0 :=
  box11135_6_gram12_run0_eq

private def box11135_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_6_gram12_run0 0 0 3 4 (72146618438735) false).map Grid.toRows)
private def box11135_6_gram12_left : Option (Grid 12) := box11135_6_gram12_leftRows.map Grid.ofRows
private theorem box11135_6_gram12_left_eq : splitChild? row11135Orientation.signs box11135_6_gram12_run0 0 0 3 4 (72146618438735) false = box11135_6_gram12_left := by decide +kernel

private def box11135_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_6_gram12_run0 0 0 3 4 (72146618438735) true).map Grid.toRows)
private def box11135_6_gram12_right : Option (Grid 12) := box11135_6_gram12_rightRows.map Grid.ofRows
private theorem box11135_6_gram12_right_eq : splitChild? row11135Orientation.signs box11135_6_gram12_run0 0 0 3 4 (72146618438735) true = box11135_6_gram12_right := by decide +kernel

private def box11135_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_6_gram12_left.bind (run row11135Orientation.signs 9 0x321072612130321021303210213063943264))).map Grid.toRows)
private def box11135_6_gram13_run0 : Option (Grid 12) := box11135_6_gram13_run0Rows.map Grid.ofRows
private theorem box11135_6_gram13_run0_eq : (box11135_6_gram12_left.bind (run row11135Orientation.signs 9 0x321072612130321021303210213063943264)) = box11135_6_gram13_run0 := by decide +kernel

private theorem box11135_6_gram13_run : box11135_6_gram12_left.bind (run row11135Orientation.signs 9 0x321072612130321021303210213063943264) = box11135_6_gram13_run0 :=
  box11135_6_gram13_run0_eq

private def box11135_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_6_gram13_run0 0 0 3 6 (144637889977114) false).map Grid.toRows)
private def box11135_6_gram13_left : Option (Grid 12) := box11135_6_gram13_leftRows.map Grid.ofRows
private theorem box11135_6_gram13_left_eq : splitChild? row11135Orientation.signs box11135_6_gram13_run0 0 0 3 6 (144637889977114) false = box11135_6_gram13_left := by decide +kernel

private def box11135_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_6_gram13_run0 0 0 3 6 (144637889977114) true).map Grid.toRows)
private def box11135_6_gram13_right : Option (Grid 12) := box11135_6_gram13_rightRows.map Grid.ofRows
private theorem box11135_6_gram13_right_eq : splitChild? row11135Orientation.signs box11135_6_gram13_run0 0 0 3 6 (144637889977114) true = box11135_6_gram13_right := by decide +kernel

private theorem box11135_6_gram14_run : box11135_6_gram13_left.bind (run row11135Orientation.signs 0 0x0) = box11135_6_gram13_left :=
  run_from_zero row11135Orientation.signs 0 box11135_6_gram13_left

private def box11135_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_6_gram13_left 0 0 3 4 (46105363262356) false).map Grid.toRows)
private def box11135_6_gram14_left : Option (Grid 12) := box11135_6_gram14_leftRows.map Grid.ofRows
private theorem box11135_6_gram14_left_eq : splitChild? row11135Orientation.signs box11135_6_gram13_left 0 0 3 4 (46105363262356) false = box11135_6_gram14_left := by decide +kernel

private def box11135_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_6_gram13_left 0 0 3 4 (46105363262356) true).map Grid.toRows)
private def box11135_6_gram14_right : Option (Grid 12) := box11135_6_gram14_rightRows.map Grid.ofRows
private theorem box11135_6_gram14_right_eq : splitChild? row11135Orientation.signs box11135_6_gram13_left 0 0 3 4 (46105363262356) true = box11135_6_gram14_right := by decide +kernel

private def box11135_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_6_gram14_left.bind (run row11135Orientation.signs 7 0x743290837263a243324093644031))).map Grid.toRows)
private def box11135_6_gram15_run0 : Option (Grid 12) := box11135_6_gram15_run0Rows.map Grid.ofRows
private theorem box11135_6_gram15_run0_eq : (box11135_6_gram14_left.bind (run row11135Orientation.signs 7 0x743290837263a243324093644031)) = box11135_6_gram15_run0 := by decide +kernel

private theorem box11135_6_gram15_run : box11135_6_gram14_left.bind (run row11135Orientation.signs 7 0x743290837263a243324093644031) = box11135_6_gram15_run0 :=
  box11135_6_gram15_run0_eq

private def box11135_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_6_gram15_run0 0 0 3 6 (130042635431036) false).map Grid.toRows)
private def box11135_6_gram15_left : Option (Grid 12) := box11135_6_gram15_leftRows.map Grid.ofRows
private theorem box11135_6_gram15_left_eq : splitChild? row11135Orientation.signs box11135_6_gram15_run0 0 0 3 6 (130042635431036) false = box11135_6_gram15_left := by decide +kernel

private def box11135_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_6_gram15_run0 0 0 3 6 (130042635431036) true).map Grid.toRows)
private def box11135_6_gram15_right : Option (Grid 12) := box11135_6_gram15_rightRows.map Grid.ofRows
private theorem box11135_6_gram15_right_eq : splitChild? row11135Orientation.signs box11135_6_gram15_run0 0 0 3 6 (130042635431036) true = box11135_6_gram15_right := by decide +kernel

private def box11135_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_6_gram15_left.bind (run row11135Orientation.signs 32 0x21b7b2a5b183ba637263a643a243b342b1422130a3b7b2a532b4b183ba63b342b432b398b9a7b4a7a2b5b2a5ba63b243b398b9a7b4a7a9649364ba6374638163a643))).map Grid.toRows)
private def box11135_6_gram16_run0 : Option (Grid 12) := box11135_6_gram16_run0Rows.map Grid.ofRows
private theorem box11135_6_gram16_run0_eq : (box11135_6_gram15_left.bind (run row11135Orientation.signs 32 0x21b7b2a5b183ba637263a643a243b342b1422130a3b7b2a532b4b183ba63b342b432b398b9a7b4a7a2b5b2a5ba63b243b398b9a7b4a7a9649364ba6374638163a643)) = box11135_6_gram16_run0 := by decide +kernel

private def box11135_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_6_gram16_run0.bind (run row11135Orientation.signs 1 0x21b7))).map Grid.toRows)
private def box11135_6_gram16_run32 : Option (Grid 12) := box11135_6_gram16_run32Rows.map Grid.ofRows
private theorem box11135_6_gram16_run32_eq : (box11135_6_gram16_run0.bind (run row11135Orientation.signs 1 0x21b7)) = box11135_6_gram16_run32 := by decide +kernel

private theorem box11135_6_gram16_run : box11135_6_gram15_left.bind (run row11135Orientation.signs 33 0x21b7b2a5b183ba637263a643a243b342b1422130a3b7b2a532b4b183ba63b342b432b398b9a7b4a7a2b5b2a5ba63b243b398b9a7b4a7a9649364ba6374638163a643) = box11135_6_gram16_run32 :=
  run_from_eq row11135Orientation.signs 32 1 0x21b7b2a5b183ba637263a643a243b342b1422130a3b7b2a532b4b183ba63b342b432b398b9a7b4a7a2b5b2a5ba63b243b398b9a7b4a7a9649364ba6374638163a643 box11135_6_gram16_run0_eq (box11135_6_gram16_run32_eq)

def box11135_6_gram16 : Tree 12 := .close 33 0x21b7b2a5b183ba637263a643a243b342b1422130a3b7b2a532b4b183ba63b342b432b398b9a7b4a7a2b5b2a5ba63b243b398b9a7b4a7a9649364ba6374638163a643
private theorem box11135_6_gram16_checked : box11135_6_gram16.checkToFrom row11135Orientation.signs (fun _ => false) box11135_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box11135_6_gram16_run (by decide +kernel)

private def box11135_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_6_gram15_right.bind (run row11135Orientation.signs 32 0xb05454a354b250b240b2b452b05253425042b2712130b4203210b198b098b9a7b98653b450b48694ba64b354b25454a381639072b452b152b05253425142504271324032b271b42121303210b098b9a751b6b4968496b986b2658694619454a372634263ba7290729162b152534251427132b271726165212130321084968694619454a372634263b0637063a24392439162b1525342514271326032b2717261213032108496b2658694619454a35463726342635362916253427132213032108496869472634263924365b2b2612130321084968694b183a94390432130b38693643264b073846381637063a643))).map Grid.toRows)
private def box11135_6_gram17_run0 : Option (Grid 12) := box11135_6_gram17_run0Rows.map Grid.ofRows
private theorem box11135_6_gram17_run0_eq : (box11135_6_gram15_right.bind (run row11135Orientation.signs 32 0xb05454a354b250b240b2b452b05253425042b2712130b4203210b198b098b9a7b98653b450b48694ba64b354b25454a381639072b452b152b05253425142504271324032b271b42121303210b098b9a751b6b4968496b986b2658694619454a372634263ba7290729162b152534251427132b271726165212130321084968694619454a372634263b0637063a24392439162b1525342514271326032b2717261213032108496b2658694619454a35463726342635362916253427132213032108496869472634263924365b2b2612130321084968694b183a94390432130b38693643264b073846381637063a643)) = box11135_6_gram17_run0 := by decide +kernel

private def box11135_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_6_gram17_run0.bind (run row11135Orientation.signs 32 0xb05454a354b250b240b2b452b05253425042b2712130b4203210b198b098b9a7b98653b450b48694ba64b354b25454a381639072b452b152b05253425142504271324032b271b42121303210b098b9a751b6b4968496b986b2658694619454a372634263ba7290729162b152534251427132b271726165212130321084968694619454a372634263b0637063a24392439162b1525342514271326032b2717261213032108496b2658694619454a3))).map Grid.toRows)
private def box11135_6_gram17_run32 : Option (Grid 12) := box11135_6_gram17_run32Rows.map Grid.ofRows
private theorem box11135_6_gram17_run32_eq : (box11135_6_gram17_run0.bind (run row11135Orientation.signs 32 0xb05454a354b250b240b2b452b05253425042b2712130b4203210b198b098b9a7b98653b450b48694ba64b354b25454a381639072b452b152b05253425142504271324032b271b42121303210b098b9a751b6b4968496b986b2658694619454a372634263ba7290729162b152534251427132b271726165212130321084968694619454a372634263b0637063a24392439162b1525342514271326032b2717261213032108496b2658694619454a3)) = box11135_6_gram17_run32 := by decide +kernel

private def box11135_6_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_6_gram17_run32.bind (run row11135Orientation.signs 32 0xb05454a354b250b240b2b452b05253425042b2712130b4203210b198b098b9a7b98653b450b48694ba64b354b25454a381639072b452b152b05253425142504271324032b271b42121303210b098b9a751b6b4968496b986b2658694619454a372634263ba7290729162b1525342))).map Grid.toRows)
private def box11135_6_gram17_run64 : Option (Grid 12) := box11135_6_gram17_run64Rows.map Grid.ofRows
private theorem box11135_6_gram17_run64_eq : (box11135_6_gram17_run32.bind (run row11135Orientation.signs 32 0xb05454a354b250b240b2b452b05253425042b2712130b4203210b198b098b9a7b98653b450b48694ba64b354b25454a381639072b452b152b05253425142504271324032b271b42121303210b098b9a751b6b4968496b986b2658694619454a372634263ba7290729162b1525342)) = box11135_6_gram17_run64 := by decide +kernel

private def box11135_6_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_6_gram17_run64.bind (run row11135Orientation.signs 23 0xb05454a354b250b240b2b452b05253425042b2712130b4203210b198b098b9a7b98653b450b48694ba64b354b254))).map Grid.toRows)
private def box11135_6_gram17_run96 : Option (Grid 12) := box11135_6_gram17_run96Rows.map Grid.ofRows
private theorem box11135_6_gram17_run96_eq : (box11135_6_gram17_run64.bind (run row11135Orientation.signs 23 0xb05454a354b250b240b2b452b05253425042b2712130b4203210b198b098b9a7b98653b450b48694ba64b354b254)) = box11135_6_gram17_run96 := by decide +kernel

private theorem box11135_6_gram17_run : box11135_6_gram15_right.bind (run row11135Orientation.signs 119 0xb05454a354b250b240b2b452b05253425042b2712130b4203210b198b098b9a7b98653b450b48694ba64b354b25454a381639072b452b152b05253425142504271324032b271b42121303210b098b9a751b6b4968496b986b2658694619454a372634263ba7290729162b152534251427132b271726165212130321084968694619454a372634263b0637063a24392439162b1525342514271326032b2717261213032108496b2658694619454a35463726342635362916253427132213032108496869472634263924365b2b2612130321084968694b183a94390432130b38693643264b073846381637063a643) = box11135_6_gram17_run96 :=
  run_from_eq row11135Orientation.signs 32 87 0xb05454a354b250b240b2b452b05253425042b2712130b4203210b198b098b9a7b98653b450b48694ba64b354b25454a381639072b452b152b05253425142504271324032b271b42121303210b098b9a751b6b4968496b986b2658694619454a372634263ba7290729162b152534251427132b271726165212130321084968694619454a372634263b0637063a24392439162b1525342514271326032b2717261213032108496b2658694619454a35463726342635362916253427132213032108496869472634263924365b2b2612130321084968694b183a94390432130b38693643264b073846381637063a643 box11135_6_gram17_run0_eq (run_from_eq row11135Orientation.signs 32 55 0xb05454a354b250b240b2b452b05253425042b2712130b4203210b198b098b9a7b98653b450b48694ba64b354b25454a381639072b452b152b05253425142504271324032b271b42121303210b098b9a751b6b4968496b986b2658694619454a372634263ba7290729162b152534251427132b271726165212130321084968694619454a372634263b0637063a24392439162b1525342514271326032b2717261213032108496b2658694619454a3 box11135_6_gram17_run32_eq (run_from_eq row11135Orientation.signs 32 23 0xb05454a354b250b240b2b452b05253425042b2712130b4203210b198b098b9a7b98653b450b48694ba64b354b25454a381639072b452b152b05253425142504271324032b271b42121303210b098b9a751b6b4968496b986b2658694619454a372634263ba7290729162b1525342 box11135_6_gram17_run64_eq (box11135_6_gram17_run96_eq)))

def box11135_6_gram17 : Tree 12 := .close 119 0xb05454a354b250b240b2b452b05253425042b2712130b4203210b198b098b9a7b98653b450b48694ba64b354b25454a381639072b452b152b05253425142504271324032b271b42121303210b098b9a751b6b4968496b986b2658694619454a372634263ba7290729162b152534251427132b271726165212130321084968694619454a372634263b0637063a24392439162b1525342514271326032b2717261213032108496b2658694619454a35463726342635362916253427132213032108496869472634263924365b2b2612130321084968694b183a94390432130b38693643264b073846381637063a643
private theorem box11135_6_gram17_checked : box11135_6_gram17.checkToFrom row11135Orientation.signs (fun _ => false) box11135_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box11135_6_gram17_run (by decide +kernel)

def box11135_6_gram15 : Tree 12 := .split 7 0x743290837263a243324093644031 3 6 (130042635431036) box11135_6_gram16 box11135_6_gram17
private theorem box11135_6_gram15_checked : box11135_6_gram15.checkToFrom row11135Orientation.signs (fun _ => false) box11135_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box11135_6_gram15_run box11135_6_gram15_left_eq box11135_6_gram15_right_eq box11135_6_gram16_checked box11135_6_gram17_checked

private def box11135_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_6_gram14_right.bind (run row11135Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11135_6_gram18_run0 : Option (Grid 12) := box11135_6_gram18_run0Rows.map Grid.ofRows
private theorem box11135_6_gram18_run0_eq : (box11135_6_gram14_right.bind (run row11135Orientation.signs 3 0x432032644031)) = box11135_6_gram18_run0 := by decide +kernel

private theorem box11135_6_gram18_run : box11135_6_gram14_right.bind (run row11135Orientation.signs 3 0x432032644031) = box11135_6_gram18_run0 :=
  box11135_6_gram18_run0_eq

def box11135_6_gram18 : Tree 12 := .close 3 0x432032644031
private theorem box11135_6_gram18_checked : box11135_6_gram18.checkToFrom row11135Orientation.signs (fun _ => false) box11135_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box11135_6_gram18_run (by decide +kernel)

def box11135_6_gram14 : Tree 12 := .split 0 0x0 3 4 (46105363262356) box11135_6_gram15 box11135_6_gram18
private theorem box11135_6_gram14_checked : box11135_6_gram14.checkToFrom row11135Orientation.signs (fun _ => false) box11135_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box11135_6_gram14_run box11135_6_gram14_left_eq box11135_6_gram14_right_eq box11135_6_gram15_checked box11135_6_gram18_checked

private def box11135_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_6_gram13_right.bind (run row11135Orientation.signs 32 0xb25454a3426354b25362436263425342b2616521b42142306130213051203210b4a7b186b26586946194ba643264ba93b463914365b29162506251426032b26192414031b421742143212130b4968496b986b386b186639493643264b18360838463726391638163a643436232618631))).map Grid.toRows)
private def box11135_6_gram19_run0 : Option (Grid 12) := box11135_6_gram19_run0Rows.map Grid.ofRows
private theorem box11135_6_gram19_run0_eq : (box11135_6_gram13_right.bind (run row11135Orientation.signs 32 0xb25454a3426354b25362436263425342b2616521b42142306130213051203210b4a7b186b26586946194ba643264ba93b463914365b29162506251426032b26192414031b421742143212130b4968496b986b386b186639493643264b18360838463726391638163a643436232618631)) = box11135_6_gram19_run0 := by decide +kernel

private def box11135_6_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_6_gram19_run0.bind (run row11135Orientation.signs 24 0xb25454a3426354b25362436263425342b2616521b42142306130213051203210b4a7b186b26586946194ba643264ba93))).map Grid.toRows)
private def box11135_6_gram19_run32 : Option (Grid 12) := box11135_6_gram19_run32Rows.map Grid.ofRows
private theorem box11135_6_gram19_run32_eq : (box11135_6_gram19_run0.bind (run row11135Orientation.signs 24 0xb25454a3426354b25362436263425342b2616521b42142306130213051203210b4a7b186b26586946194ba643264ba93)) = box11135_6_gram19_run32 := by decide +kernel

private theorem box11135_6_gram19_run : box11135_6_gram13_right.bind (run row11135Orientation.signs 56 0xb25454a3426354b25362436263425342b2616521b42142306130213051203210b4a7b186b26586946194ba643264ba93b463914365b29162506251426032b26192414031b421742143212130b4968496b986b386b186639493643264b18360838463726391638163a643436232618631) = box11135_6_gram19_run32 :=
  run_from_eq row11135Orientation.signs 32 24 0xb25454a3426354b25362436263425342b2616521b42142306130213051203210b4a7b186b26586946194ba643264ba93b463914365b29162506251426032b26192414031b421742143212130b4968496b986b386b186639493643264b18360838463726391638163a643436232618631 box11135_6_gram19_run0_eq (box11135_6_gram19_run32_eq)

def box11135_6_gram19 : Tree 12 := .close 56 0xb25454a3426354b25362436263425342b2616521b42142306130213051203210b4a7b186b26586946194ba643264ba93b463914365b29162506251426032b26192414031b421742143212130b4968496b986b386b186639493643264b18360838463726391638163a643436232618631
private theorem box11135_6_gram19_checked : box11135_6_gram19.checkToFrom row11135Orientation.signs (fun _ => false) box11135_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box11135_6_gram19_run (by decide +kernel)

def box11135_6_gram13 : Tree 12 := .split 9 0x321072612130321021303210213063943264 3 6 (144637889977114) box11135_6_gram14 box11135_6_gram19
private theorem box11135_6_gram13_checked : box11135_6_gram13.checkToFrom row11135Orientation.signs (fun _ => false) box11135_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box11135_6_gram13_run box11135_6_gram13_left_eq box11135_6_gram13_right_eq box11135_6_gram14_checked box11135_6_gram19_checked

private def box11135_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_6_gram12_right.bind (run row11135Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11135_6_gram20_run0 : Option (Grid 12) := box11135_6_gram20_run0Rows.map Grid.ofRows
private theorem box11135_6_gram20_run0_eq : (box11135_6_gram12_right.bind (run row11135Orientation.signs 2 0x31203264)) = box11135_6_gram20_run0 := by decide +kernel

private theorem box11135_6_gram20_run : box11135_6_gram12_right.bind (run row11135Orientation.signs 2 0x31203264) = box11135_6_gram20_run0 :=
  box11135_6_gram20_run0_eq

def box11135_6_gram20 : Tree 12 := .close 2 0x31203264
private theorem box11135_6_gram20_checked : box11135_6_gram20.checkToFrom row11135Orientation.signs (fun _ => false) box11135_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box11135_6_gram20_run (by decide +kernel)

def box11135_6_gram12 : Tree 12 := .split 2 0xb3864361 3 4 (72146618438735) box11135_6_gram13 box11135_6_gram20
private theorem box11135_6_gram12_checked : box11135_6_gram12.checkToFrom row11135Orientation.signs (fun _ => false) box11135_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box11135_6_gram12_run box11135_6_gram12_left_eq box11135_6_gram12_right_eq box11135_6_gram13_checked box11135_6_gram20_checked

def box11135_6_gram0 : Tree 12 := .split 2 0x85b6b265 3 6 (115447380884958) box11135_6_gram1 box11135_6_gram12
private theorem box11135_6_gram0_checked : box11135_6_gram0.checkToFrom row11135Orientation.signs (fun _ => false) box11135_6_start = true :=
  Tree.checkToFrom_split_eq box11135_6_gram0_run box11135_6_gram0_left_eq box11135_6_gram0_right_eq box11135_6_gram1_checked box11135_6_gram12_checked

def box11135_6 : CoherenceTree 12 := .box box11135_6_gram0

theorem box11135_6_checked : box11135_6.withAngles row11135Pattern row11135Orientation.signs row11135Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11135Pattern) (s := row11135Orientation.signs) (cuts := row11135Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11135_6_gram0)
    box11135_6_start_eq box11135_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
