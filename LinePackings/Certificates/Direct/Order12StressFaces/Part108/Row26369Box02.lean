module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26369 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26369_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26369Pattern row26369Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box26369_2_start : Option (Grid 12) := box26369_2_startRows.map Grid.ofRows
private theorem box26369_2_start_eq : (some (angleStart row26369Pattern row26369Cuts (204526754952379, 204896190859312))) = box26369_2_start := by decide +kernel

private def box26369_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_2_start.bind (run row26369Orientation.signs 14 0x7395759885a7759885a7321075988593549391539043a8b285312160))).map Grid.toRows)
private def box26369_2_gram0_run0 : Option (Grid 12) := box26369_2_gram0_run0Rows.map Grid.ofRows
private theorem box26369_2_gram0_run0_eq : (box26369_2_start.bind (run row26369Orientation.signs 14 0x7395759885a7759885a7321075988593549391539043a8b285312160)) = box26369_2_gram0_run0 := by decide +kernel

private theorem box26369_2_gram0_run : box26369_2_start.bind (run row26369Orientation.signs 14 0x7395759885a7759885a7321075988593549391539043a8b285312160) = box26369_2_gram0_run0 :=
  box26369_2_gram0_run0_eq

private def box26369_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram0_run0 0 0 0 7 (110324860391599) false).map Grid.toRows)
private def box26369_2_gram0_left : Option (Grid 12) := box26369_2_gram0_leftRows.map Grid.ofRows
private theorem box26369_2_gram0_left_eq : splitChild? row26369Orientation.signs box26369_2_gram0_run0 0 0 0 7 (110324860391599) false = box26369_2_gram0_left := by decide +kernel

private def box26369_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram0_run0 0 0 0 7 (110324860391599) true).map Grid.toRows)
private def box26369_2_gram0_right : Option (Grid 12) := box26369_2_gram0_rightRows.map Grid.ofRows
private theorem box26369_2_gram0_right_eq : splitChild? row26369Orientation.signs box26369_2_gram0_run0 0 0 0 7 (110324860391599) true = box26369_2_gram0_right := by decide +kernel

private theorem box26369_2_gram1_run : box26369_2_gram0_left.bind (run row26369Orientation.signs 0 0x0) = box26369_2_gram0_left :=
  run_from_zero row26369Orientation.signs 0 box26369_2_gram0_left

private def box26369_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram0_left 0 0 4 7 (-109309598680143) false).map Grid.toRows)
private def box26369_2_gram1_left : Option (Grid 12) := box26369_2_gram1_leftRows.map Grid.ofRows
private theorem box26369_2_gram1_left_eq : splitChild? row26369Orientation.signs box26369_2_gram0_left 0 0 4 7 (-109309598680143) false = box26369_2_gram1_left := by decide +kernel

private def box26369_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram0_left 0 0 4 7 (-109309598680143) true).map Grid.toRows)
private def box26369_2_gram1_right : Option (Grid 12) := box26369_2_gram1_rightRows.map Grid.ofRows
private theorem box26369_2_gram1_right_eq : splitChild? row26369Orientation.signs box26369_2_gram0_left 0 0 4 7 (-109309598680143) true = box26369_2_gram1_right := by decide +kernel

private def box26369_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_2_gram1_left.bind (run row26369Orientation.signs 2 0x71947340))).map Grid.toRows)
private def box26369_2_gram2_run0 : Option (Grid 12) := box26369_2_gram2_run0Rows.map Grid.ofRows
private theorem box26369_2_gram2_run0_eq : (box26369_2_gram1_left.bind (run row26369Orientation.signs 2 0x71947340)) = box26369_2_gram2_run0 := by decide +kernel

private theorem box26369_2_gram2_run : box26369_2_gram1_left.bind (run row26369Orientation.signs 2 0x71947340) = box26369_2_gram2_run0 :=
  box26369_2_gram2_run0_eq

private def box26369_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram2_run0 0 0 0 7 (63039195157742) false).map Grid.toRows)
private def box26369_2_gram2_left : Option (Grid 12) := box26369_2_gram2_leftRows.map Grid.ofRows
private theorem box26369_2_gram2_left_eq : splitChild? row26369Orientation.signs box26369_2_gram2_run0 0 0 0 7 (63039195157742) false = box26369_2_gram2_left := by decide +kernel

private def box26369_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram2_run0 0 0 0 7 (63039195157742) true).map Grid.toRows)
private def box26369_2_gram2_right : Option (Grid 12) := box26369_2_gram2_rightRows.map Grid.ofRows
private theorem box26369_2_gram2_right_eq : splitChild? row26369Orientation.signs box26369_2_gram2_run0 0 0 0 7 (63039195157742) true = box26369_2_gram2_right := by decide +kernel

private def box26369_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_2_gram2_left.bind (run row26369Orientation.signs 6 0x759375417340714074307130))).map Grid.toRows)
private def box26369_2_gram3_run0 : Option (Grid 12) := box26369_2_gram3_run0Rows.map Grid.ofRows
private theorem box26369_2_gram3_run0_eq : (box26369_2_gram2_left.bind (run row26369Orientation.signs 6 0x759375417340714074307130)) = box26369_2_gram3_run0 := by decide +kernel

private theorem box26369_2_gram3_run : box26369_2_gram2_left.bind (run row26369Orientation.signs 6 0x759375417340714074307130) = box26369_2_gram3_run0 :=
  box26369_2_gram3_run0_eq

def box26369_2_gram3 : Tree 12 := .close 6 0x759375417340714074307130
private theorem box26369_2_gram3_checked : box26369_2_gram3.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box26369_2_gram3_run (by decide +kernel)

private def box26369_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_2_gram2_right.bind (run row26369Orientation.signs 25 0x7094907274307395709490727430759885a7a876739570949072762174307130759885a7a876709490727621734074307130))).map Grid.toRows)
private def box26369_2_gram4_run0 : Option (Grid 12) := box26369_2_gram4_run0Rows.map Grid.ofRows
private theorem box26369_2_gram4_run0_eq : (box26369_2_gram2_right.bind (run row26369Orientation.signs 25 0x7094907274307395709490727430759885a7a876739570949072762174307130759885a7a876709490727621734074307130)) = box26369_2_gram4_run0 := by decide +kernel

private theorem box26369_2_gram4_run : box26369_2_gram2_right.bind (run row26369Orientation.signs 25 0x7094907274307395709490727430759885a7a876739570949072762174307130759885a7a876709490727621734074307130) = box26369_2_gram4_run0 :=
  box26369_2_gram4_run0_eq

private def box26369_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram4_run0 0 0 4 7 (-146883725918967) false).map Grid.toRows)
private def box26369_2_gram4_left : Option (Grid 12) := box26369_2_gram4_leftRows.map Grid.ofRows
private theorem box26369_2_gram4_left_eq : splitChild? row26369Orientation.signs box26369_2_gram4_run0 0 0 4 7 (-146883725918967) false = box26369_2_gram4_left := by decide +kernel

private def box26369_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram4_run0 0 0 4 7 (-146883725918967) true).map Grid.toRows)
private def box26369_2_gram4_right : Option (Grid 12) := box26369_2_gram4_rightRows.map Grid.ofRows
private theorem box26369_2_gram4_right_eq : splitChild? row26369Orientation.signs box26369_2_gram4_run0 0 0 4 7 (-146883725918967) true = box26369_2_gram4_right := by decide +kernel

private def box26369_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_2_gram4_left.bind (run row26369Orientation.signs 7 0x9283927382738271327073407140))).map Grid.toRows)
private def box26369_2_gram5_run0 : Option (Grid 12) := box26369_2_gram5_run0Rows.map Grid.ofRows
private theorem box26369_2_gram5_run0_eq : (box26369_2_gram4_left.bind (run row26369Orientation.signs 7 0x9283927382738271327073407140)) = box26369_2_gram5_run0 := by decide +kernel

private theorem box26369_2_gram5_run : box26369_2_gram4_left.bind (run row26369Orientation.signs 7 0x9283927382738271327073407140) = box26369_2_gram5_run0 :=
  box26369_2_gram5_run0_eq

def box26369_2_gram5 : Tree 12 := .close 7 0x9283927382738271327073407140
private theorem box26369_2_gram5_checked : box26369_2_gram5.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box26369_2_gram5_run (by decide +kernel)

private def box26369_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_2_gram4_right.bind (run row26369Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box26369_2_gram6_run0 : Option (Grid 12) := box26369_2_gram6_run0Rows.map Grid.ofRows
private theorem box26369_2_gram6_run0_eq : (box26369_2_gram4_right.bind (run row26369Orientation.signs 2 0x70949074)) = box26369_2_gram6_run0 := by decide +kernel

private theorem box26369_2_gram6_run : box26369_2_gram4_right.bind (run row26369Orientation.signs 2 0x70949074) = box26369_2_gram6_run0 :=
  box26369_2_gram6_run0_eq

def box26369_2_gram6 : Tree 12 := .close 2 0x70949074
private theorem box26369_2_gram6_checked : box26369_2_gram6.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box26369_2_gram6_run (by decide +kernel)

def box26369_2_gram4 : Tree 12 := .split 25 0x7094907274307395709490727430759885a7a876739570949072762174307130759885a7a876709490727621734074307130 4 7 (-146883725918967) box26369_2_gram5 box26369_2_gram6
private theorem box26369_2_gram4_checked : box26369_2_gram4.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box26369_2_gram4_run box26369_2_gram4_left_eq box26369_2_gram4_right_eq box26369_2_gram5_checked box26369_2_gram6_checked

def box26369_2_gram2 : Tree 12 := .split 2 0x71947340 0 7 (63039195157742) box26369_2_gram3 box26369_2_gram4
private theorem box26369_2_gram2_checked : box26369_2_gram2.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box26369_2_gram2_run box26369_2_gram2_left_eq box26369_2_gram2_right_eq box26369_2_gram3_checked box26369_2_gram4_checked

private theorem box26369_2_gram7_run : box26369_2_gram1_right.bind (run row26369Orientation.signs 0 0x0) = box26369_2_gram1_right :=
  run_from_zero row26369Orientation.signs 0 box26369_2_gram1_right

private def box26369_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram1_right 0 0 0 7 (63039195157742) false).map Grid.toRows)
private def box26369_2_gram7_left : Option (Grid 12) := box26369_2_gram7_leftRows.map Grid.ofRows
private theorem box26369_2_gram7_left_eq : splitChild? row26369Orientation.signs box26369_2_gram1_right 0 0 0 7 (63039195157742) false = box26369_2_gram7_left := by decide +kernel

private def box26369_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram1_right 0 0 0 7 (63039195157742) true).map Grid.toRows)
private def box26369_2_gram7_right : Option (Grid 12) := box26369_2_gram7_rightRows.map Grid.ofRows
private theorem box26369_2_gram7_right_eq : splitChild? row26369Orientation.signs box26369_2_gram1_right 0 0 0 7 (63039195157742) true = box26369_2_gram7_right := by decide +kernel

private def box26369_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_2_gram7_left.bind (run row26369Orientation.signs 32 0x90439372907292414231213073203210329773959283827390737062764291329281827142317130213073203210759885a773956021327021303210759885a77395a8212130759885a7a8b282713270714071307320))).map Grid.toRows)
private def box26369_2_gram8_run0 : Option (Grid 12) := box26369_2_gram8_run0Rows.map Grid.ofRows
private theorem box26369_2_gram8_run0_eq : (box26369_2_gram7_left.bind (run row26369Orientation.signs 32 0x90439372907292414231213073203210329773959283827390737062764291329281827142317130213073203210759885a773956021327021303210759885a77395a8212130759885a7a8b282713270714071307320)) = box26369_2_gram8_run0 := by decide +kernel

private def box26369_2_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_2_gram8_run0.bind (run row26369Orientation.signs 11 0x90439372907292414231213073203210329773959283))).map Grid.toRows)
private def box26369_2_gram8_run32 : Option (Grid 12) := box26369_2_gram8_run32Rows.map Grid.ofRows
private theorem box26369_2_gram8_run32_eq : (box26369_2_gram8_run0.bind (run row26369Orientation.signs 11 0x90439372907292414231213073203210329773959283)) = box26369_2_gram8_run32 := by decide +kernel

private theorem box26369_2_gram8_run : box26369_2_gram7_left.bind (run row26369Orientation.signs 43 0x90439372907292414231213073203210329773959283827390737062764291329281827142317130213073203210759885a773956021327021303210759885a77395a8212130759885a7a8b282713270714071307320) = box26369_2_gram8_run32 :=
  run_from_eq row26369Orientation.signs 32 11 0x90439372907292414231213073203210329773959283827390737062764291329281827142317130213073203210759885a773956021327021303210759885a77395a8212130759885a7a8b282713270714071307320 box26369_2_gram8_run0_eq (box26369_2_gram8_run32_eq)

def box26369_2_gram8 : Tree 12 := .close 43 0x90439372907292414231213073203210329773959283827390737062764291329281827142317130213073203210759885a773956021327021303210759885a77395a8212130759885a7a8b282713270714071307320
private theorem box26369_2_gram8_checked : box26369_2_gram8.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box26369_2_gram8_run (by decide +kernel)

private def box26369_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_2_gram7_right.bind (run row26369Orientation.signs 2 0x90727130))).map Grid.toRows)
private def box26369_2_gram9_run0 : Option (Grid 12) := box26369_2_gram9_run0Rows.map Grid.ofRows
private theorem box26369_2_gram9_run0_eq : (box26369_2_gram7_right.bind (run row26369Orientation.signs 2 0x90727130)) = box26369_2_gram9_run0 := by decide +kernel

private theorem box26369_2_gram9_run : box26369_2_gram7_right.bind (run row26369Orientation.signs 2 0x90727130) = box26369_2_gram9_run0 :=
  box26369_2_gram9_run0_eq

private def box26369_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram9_run0 0 0 4 7 (-62531564302015) false).map Grid.toRows)
private def box26369_2_gram9_left : Option (Grid 12) := box26369_2_gram9_leftRows.map Grid.ofRows
private theorem box26369_2_gram9_left_eq : splitChild? row26369Orientation.signs box26369_2_gram9_run0 0 0 4 7 (-62531564302015) false = box26369_2_gram9_left := by decide +kernel

private def box26369_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram9_run0 0 0 4 7 (-62531564302015) true).map Grid.toRows)
private def box26369_2_gram9_right : Option (Grid 12) := box26369_2_gram9_rightRows.map Grid.ofRows
private theorem box26369_2_gram9_right_eq : splitChild? row26369Orientation.signs box26369_2_gram9_run0 0 0 4 7 (-62531564302015) true = box26369_2_gram9_right := by decide +kernel

private def box26369_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_2_gram9_left.bind (run row26369Orientation.signs 5 0x70949072927070949074))).map Grid.toRows)
private def box26369_2_gram10_run0 : Option (Grid 12) := box26369_2_gram10_run0Rows.map Grid.ofRows
private theorem box26369_2_gram10_run0_eq : (box26369_2_gram9_left.bind (run row26369Orientation.signs 5 0x70949072927070949074)) = box26369_2_gram10_run0 := by decide +kernel

private theorem box26369_2_gram10_run : box26369_2_gram9_left.bind (run row26369Orientation.signs 5 0x70949072927070949074) = box26369_2_gram10_run0 :=
  box26369_2_gram10_run0_eq

def box26369_2_gram10 : Tree 12 := .close 5 0x70949072927070949074
private theorem box26369_2_gram10_checked : box26369_2_gram10.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box26369_2_gram10_run (by decide +kernel)

private def box26369_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_2_gram9_right.bind (run row26369Orientation.signs 32 0x9851914085a781959072a82192808270914091302130321085a7a195804390729281a82184708270913021303210809390722130927475414270327073407140))).map Grid.toRows)
private def box26369_2_gram11_run0 : Option (Grid 12) := box26369_2_gram11_run0Rows.map Grid.ofRows
private theorem box26369_2_gram11_run0_eq : (box26369_2_gram9_right.bind (run row26369Orientation.signs 32 0x9851914085a781959072a82192808270914091302130321085a7a195804390729281a82184708270913021303210809390722130927475414270327073407140)) = box26369_2_gram11_run0 := by decide +kernel

private theorem box26369_2_gram11_run : box26369_2_gram9_right.bind (run row26369Orientation.signs 32 0x9851914085a781959072a82192808270914091302130321085a7a195804390729281a82184708270913021303210809390722130927475414270327073407140) = box26369_2_gram11_run0 :=
  box26369_2_gram11_run0_eq

def box26369_2_gram11 : Tree 12 := .close 32 0x9851914085a781959072a82192808270914091302130321085a7a195804390729281a82184708270913021303210809390722130927475414270327073407140
private theorem box26369_2_gram11_checked : box26369_2_gram11.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box26369_2_gram11_run (by decide +kernel)

def box26369_2_gram9 : Tree 12 := .split 2 0x90727130 4 7 (-62531564302015) box26369_2_gram10 box26369_2_gram11
private theorem box26369_2_gram9_checked : box26369_2_gram9.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram7_right = true :=
  Tree.checkToFrom_split_eq box26369_2_gram9_run box26369_2_gram9_left_eq box26369_2_gram9_right_eq box26369_2_gram10_checked box26369_2_gram11_checked

def box26369_2_gram7 : Tree 12 := .split 0 0x0 0 7 (63039195157742) box26369_2_gram8 box26369_2_gram9
private theorem box26369_2_gram7_checked : box26369_2_gram7.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box26369_2_gram7_run box26369_2_gram7_left_eq box26369_2_gram7_right_eq box26369_2_gram8_checked box26369_2_gram9_checked

def box26369_2_gram1 : Tree 12 := .split 0 0x0 4 7 (-109309598680143) box26369_2_gram2 box26369_2_gram7
private theorem box26369_2_gram1_checked : box26369_2_gram1.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box26369_2_gram1_run box26369_2_gram1_left_eq box26369_2_gram1_right_eq box26369_2_gram2_checked box26369_2_gram7_checked

private theorem box26369_2_gram12_run : box26369_2_gram0_right.bind (run row26369Orientation.signs 0 0x0) = box26369_2_gram0_right :=
  run_from_zero row26369Orientation.signs 0 box26369_2_gram0_right

private def box26369_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram0_right 0 0 4 7 (-110324860391599) false).map Grid.toRows)
private def box26369_2_gram12_left : Option (Grid 12) := box26369_2_gram12_leftRows.map Grid.ofRows
private theorem box26369_2_gram12_left_eq : splitChild? row26369Orientation.signs box26369_2_gram0_right 0 0 4 7 (-110324860391599) false = box26369_2_gram12_left := by decide +kernel

private def box26369_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram0_right 0 0 4 7 (-110324860391599) true).map Grid.toRows)
private def box26369_2_gram12_right : Option (Grid 12) := box26369_2_gram12_rightRows.map Grid.ofRows
private theorem box26369_2_gram12_right_eq : splitChild? row26369Orientation.signs box26369_2_gram0_right 0 0 4 7 (-110324860391599) true = box26369_2_gram12_right := by decide +kernel

private def box26369_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_2_gram12_left.bind (run row26369Orientation.signs 1 0x5497))).map Grid.toRows)
private def box26369_2_gram13_run0 : Option (Grid 12) := box26369_2_gram13_run0Rows.map Grid.ofRows
private theorem box26369_2_gram13_run0_eq : (box26369_2_gram12_left.bind (run row26369Orientation.signs 1 0x5497)) = box26369_2_gram13_run0 := by decide +kernel

private theorem box26369_2_gram13_run : box26369_2_gram12_left.bind (run row26369Orientation.signs 1 0x5497) = box26369_2_gram13_run0 :=
  box26369_2_gram13_run0_eq

private def box26369_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram13_run0 0 0 0 7 (157610525625455) false).map Grid.toRows)
private def box26369_2_gram13_left : Option (Grid 12) := box26369_2_gram13_leftRows.map Grid.ofRows
private theorem box26369_2_gram13_left_eq : splitChild? row26369Orientation.signs box26369_2_gram13_run0 0 0 0 7 (157610525625455) false = box26369_2_gram13_left := by decide +kernel

private def box26369_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram13_run0 0 0 0 7 (157610525625455) true).map Grid.toRows)
private def box26369_2_gram13_right : Option (Grid 12) := box26369_2_gram13_rightRows.map Grid.ofRows
private theorem box26369_2_gram13_right_eq : splitChild? row26369Orientation.signs box26369_2_gram13_run0 0 0 0 7 (157610525625455) true = box26369_2_gram13_right := by decide +kernel

private def box26369_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_2_gram13_left.bind (run row26369Orientation.signs 2 0x71307340))).map Grid.toRows)
private def box26369_2_gram14_run0 : Option (Grid 12) := box26369_2_gram14_run0Rows.map Grid.ofRows
private theorem box26369_2_gram14_run0_eq : (box26369_2_gram13_left.bind (run row26369Orientation.signs 2 0x71307340)) = box26369_2_gram14_run0 := by decide +kernel

private theorem box26369_2_gram14_run : box26369_2_gram13_left.bind (run row26369Orientation.signs 2 0x71307340) = box26369_2_gram14_run0 :=
  box26369_2_gram14_run0_eq

private def box26369_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram14_run0 0 0 4 7 (-157610525625456) false).map Grid.toRows)
private def box26369_2_gram14_left : Option (Grid 12) := box26369_2_gram14_leftRows.map Grid.ofRows
private theorem box26369_2_gram14_left_eq : splitChild? row26369Orientation.signs box26369_2_gram14_run0 0 0 4 7 (-157610525625456) false = box26369_2_gram14_left := by decide +kernel

private def box26369_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram14_run0 0 0 4 7 (-157610525625456) true).map Grid.toRows)
private def box26369_2_gram14_right : Option (Grid 12) := box26369_2_gram14_rightRows.map Grid.ofRows
private theorem box26369_2_gram14_right_eq : splitChild? row26369Orientation.signs box26369_2_gram14_run0 0 0 4 7 (-157610525625456) true = box26369_2_gram14_right := by decide +kernel

private def box26369_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_2_gram14_left.bind (run row26369Orientation.signs 3 0x987575937340))).map Grid.toRows)
private def box26369_2_gram15_run0 : Option (Grid 12) := box26369_2_gram15_run0Rows.map Grid.ofRows
private theorem box26369_2_gram15_run0_eq : (box26369_2_gram14_left.bind (run row26369Orientation.signs 3 0x987575937340)) = box26369_2_gram15_run0 := by decide +kernel

private theorem box26369_2_gram15_run : box26369_2_gram14_left.bind (run row26369Orientation.signs 3 0x987575937340) = box26369_2_gram15_run0 :=
  box26369_2_gram15_run0_eq

def box26369_2_gram15 : Tree 12 := .close 3 0x987575937340
private theorem box26369_2_gram15_checked : box26369_2_gram15.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box26369_2_gram15_run (by decide +kernel)

private def box26369_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_2_gram14_right.bind (run row26369Orientation.signs 24 0x51a7a19791a571a5a195a97591547593759885a7549773957594759885a754977594759885a75497a876759476217140))).map Grid.toRows)
private def box26369_2_gram16_run0 : Option (Grid 12) := box26369_2_gram16_run0Rows.map Grid.ofRows
private theorem box26369_2_gram16_run0_eq : (box26369_2_gram14_right.bind (run row26369Orientation.signs 24 0x51a7a19791a571a5a195a97591547593759885a7549773957594759885a754977594759885a75497a876759476217140)) = box26369_2_gram16_run0 := by decide +kernel

private theorem box26369_2_gram16_run : box26369_2_gram14_right.bind (run row26369Orientation.signs 24 0x51a7a19791a571a5a195a97591547593759885a7549773957594759885a754977594759885a75497a876759476217140) = box26369_2_gram16_run0 :=
  box26369_2_gram16_run0_eq

def box26369_2_gram16 : Tree 12 := .close 24 0x51a7a19791a571a5a195a97591547593759885a7549773957594759885a754977594759885a75497a876759476217140
private theorem box26369_2_gram16_checked : box26369_2_gram16.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box26369_2_gram16_run (by decide +kernel)

def box26369_2_gram14 : Tree 12 := .split 2 0x71307340 4 7 (-157610525625456) box26369_2_gram15 box26369_2_gram16
private theorem box26369_2_gram14_checked : box26369_2_gram14.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box26369_2_gram14_run box26369_2_gram14_left_eq box26369_2_gram14_right_eq box26369_2_gram15_checked box26369_2_gram16_checked

private def box26369_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_2_gram13_right.bind (run row26369Orientation.signs 6 0x964090838270807460727340))).map Grid.toRows)
private def box26369_2_gram17_run0 : Option (Grid 12) := box26369_2_gram17_run0Rows.map Grid.ofRows
private theorem box26369_2_gram17_run0_eq : (box26369_2_gram13_right.bind (run row26369Orientation.signs 6 0x964090838270807460727340)) = box26369_2_gram17_run0 := by decide +kernel

private theorem box26369_2_gram17_run : box26369_2_gram13_right.bind (run row26369Orientation.signs 6 0x964090838270807460727340) = box26369_2_gram17_run0 :=
  box26369_2_gram17_run0_eq

private def box26369_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram17_run0 0 0 4 7 (-157610525625456) false).map Grid.toRows)
private def box26369_2_gram17_left : Option (Grid 12) := box26369_2_gram17_leftRows.map Grid.ofRows
private theorem box26369_2_gram17_left_eq : splitChild? row26369Orientation.signs box26369_2_gram17_run0 0 0 4 7 (-157610525625456) false = box26369_2_gram17_left := by decide +kernel

private def box26369_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram17_run0 0 0 4 7 (-157610525625456) true).map Grid.toRows)
private def box26369_2_gram17_right : Option (Grid 12) := box26369_2_gram17_rightRows.map Grid.ofRows
private theorem box26369_2_gram17_right_eq : splitChild? row26369Orientation.signs box26369_2_gram17_run0 0 0 4 7 (-157610525625456) true = box26369_2_gram17_right := by decide +kernel

private def box26369_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_2_gram17_left.bind (run row26369Orientation.signs 6 0x719571949184759384737340))).map Grid.toRows)
private def box26369_2_gram18_run0 : Option (Grid 12) := box26369_2_gram18_run0Rows.map Grid.ofRows
private theorem box26369_2_gram18_run0_eq : (box26369_2_gram17_left.bind (run row26369Orientation.signs 6 0x719571949184759384737340)) = box26369_2_gram18_run0 := by decide +kernel

private theorem box26369_2_gram18_run : box26369_2_gram17_left.bind (run row26369Orientation.signs 6 0x719571949184759384737340) = box26369_2_gram18_run0 :=
  box26369_2_gram18_run0_eq

def box26369_2_gram18 : Tree 12 := .close 6 0x719571949184759384737340
private theorem box26369_2_gram18_checked : box26369_2_gram18.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box26369_2_gram18_run (by decide +kernel)

private def box26369_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_2_gram17_right.bind (run row26369Orientation.signs 32 0x90839853905380535043805150415431539885a754979853a821759885a7a195a97575949154a82121305497a195a975759491543270759885a7549773957594759885a754977594759885a75497a876769475949640759885a7549775946072759885a7549776947594))).map Grid.toRows)
private def box26369_2_gram19_run0 : Option (Grid 12) := box26369_2_gram19_run0Rows.map Grid.ofRows
private theorem box26369_2_gram19_run0_eq : (box26369_2_gram17_right.bind (run row26369Orientation.signs 32 0x90839853905380535043805150415431539885a754979853a821759885a7a195a97575949154a82121305497a195a975759491543270759885a7549773957594759885a754977594759885a75497a876769475949640759885a7549775946072759885a7549776947594)) = box26369_2_gram19_run0 := by decide +kernel

private def box26369_2_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_2_gram19_run0.bind (run row26369Orientation.signs 21 0x90839853905380535043805150415431539885a754979853a821759885a7a195a97575949154a8212130))).map Grid.toRows)
private def box26369_2_gram19_run32 : Option (Grid 12) := box26369_2_gram19_run32Rows.map Grid.ofRows
private theorem box26369_2_gram19_run32_eq : (box26369_2_gram19_run0.bind (run row26369Orientation.signs 21 0x90839853905380535043805150415431539885a754979853a821759885a7a195a97575949154a8212130)) = box26369_2_gram19_run32 := by decide +kernel

private theorem box26369_2_gram19_run : box26369_2_gram17_right.bind (run row26369Orientation.signs 53 0x90839853905380535043805150415431539885a754979853a821759885a7a195a97575949154a82121305497a195a975759491543270759885a7549773957594759885a754977594759885a75497a876769475949640759885a7549775946072759885a7549776947594) = box26369_2_gram19_run32 :=
  run_from_eq row26369Orientation.signs 32 21 0x90839853905380535043805150415431539885a754979853a821759885a7a195a97575949154a82121305497a195a975759491543270759885a7549773957594759885a754977594759885a75497a876769475949640759885a7549775946072759885a7549776947594 box26369_2_gram19_run0_eq (box26369_2_gram19_run32_eq)

def box26369_2_gram19 : Tree 12 := .close 53 0x90839853905380535043805150415431539885a754979853a821759885a7a195a97575949154a82121305497a195a975759491543270759885a7549773957594759885a754977594759885a75497a876769475949640759885a7549775946072759885a7549776947594
private theorem box26369_2_gram19_checked : box26369_2_gram19.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box26369_2_gram19_run (by decide +kernel)

def box26369_2_gram17 : Tree 12 := .split 6 0x964090838270807460727340 4 7 (-157610525625456) box26369_2_gram18 box26369_2_gram19
private theorem box26369_2_gram17_checked : box26369_2_gram17.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box26369_2_gram17_run box26369_2_gram17_left_eq box26369_2_gram17_right_eq box26369_2_gram18_checked box26369_2_gram19_checked

def box26369_2_gram13 : Tree 12 := .split 1 0x5497 0 7 (157610525625455) box26369_2_gram14 box26369_2_gram17
private theorem box26369_2_gram13_checked : box26369_2_gram13.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box26369_2_gram13_run box26369_2_gram13_left_eq box26369_2_gram13_right_eq box26369_2_gram14_checked box26369_2_gram17_checked

private theorem box26369_2_gram20_run : box26369_2_gram12_right.bind (run row26369Orientation.signs 0 0x0) = box26369_2_gram12_right :=
  run_from_zero row26369Orientation.signs 0 box26369_2_gram12_right

private def box26369_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram12_right 0 0 0 7 (157610525625455) false).map Grid.toRows)
private def box26369_2_gram20_left : Option (Grid 12) := box26369_2_gram20_leftRows.map Grid.ofRows
private theorem box26369_2_gram20_left_eq : splitChild? row26369Orientation.signs box26369_2_gram12_right 0 0 0 7 (157610525625455) false = box26369_2_gram20_left := by decide +kernel

private def box26369_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram12_right 0 0 0 7 (157610525625455) true).map Grid.toRows)
private def box26369_2_gram20_right : Option (Grid 12) := box26369_2_gram20_rightRows.map Grid.ofRows
private theorem box26369_2_gram20_right_eq : splitChild? row26369Orientation.signs box26369_2_gram12_right 0 0 0 7 (157610525625455) true = box26369_2_gram20_right := by decide +kernel

private theorem box26369_2_gram21_run : box26369_2_gram20_left.bind (run row26369Orientation.signs 0 0x0) = box26369_2_gram20_left :=
  run_from_zero row26369Orientation.signs 0 box26369_2_gram20_left

private def box26369_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram20_left 0 0 4 7 (-63039195157743) false).map Grid.toRows)
private def box26369_2_gram21_left : Option (Grid 12) := box26369_2_gram21_leftRows.map Grid.ofRows
private theorem box26369_2_gram21_left_eq : splitChild? row26369Orientation.signs box26369_2_gram20_left 0 0 4 7 (-63039195157743) false = box26369_2_gram21_left := by decide +kernel

private def box26369_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram20_left 0 0 4 7 (-63039195157743) true).map Grid.toRows)
private def box26369_2_gram21_right : Option (Grid 12) := box26369_2_gram21_rightRows.map Grid.ofRows
private theorem box26369_2_gram21_right_eq : splitChild? row26369Orientation.signs box26369_2_gram20_left 0 0 4 7 (-63039195157743) true = box26369_2_gram21_right := by decide +kernel

private theorem box26369_2_gram22_run : box26369_2_gram21_left.bind (run row26369Orientation.signs 0 0x0) = box26369_2_gram21_left :=
  run_from_zero row26369Orientation.signs 0 box26369_2_gram21_left

private def box26369_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram21_left 0 0 0 7 (133967693008527) false).map Grid.toRows)
private def box26369_2_gram22_left : Option (Grid 12) := box26369_2_gram22_leftRows.map Grid.ofRows
private theorem box26369_2_gram22_left_eq : splitChild? row26369Orientation.signs box26369_2_gram21_left 0 0 0 7 (133967693008527) false = box26369_2_gram22_left := by decide +kernel

private def box26369_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram21_left 0 0 0 7 (133967693008527) true).map Grid.toRows)
private def box26369_2_gram22_right : Option (Grid 12) := box26369_2_gram22_rightRows.map Grid.ofRows
private theorem box26369_2_gram22_right_eq : splitChild? row26369Orientation.signs box26369_2_gram21_left 0 0 0 7 (133967693008527) true = box26369_2_gram22_right := by decide +kernel

private def box26369_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_2_gram22_left.bind (run row26369Orientation.signs 7 0x4097709490729283827332707340))).map Grid.toRows)
private def box26369_2_gram23_run0 : Option (Grid 12) := box26369_2_gram23_run0Rows.map Grid.ofRows
private theorem box26369_2_gram23_run0_eq : (box26369_2_gram22_left.bind (run row26369Orientation.signs 7 0x4097709490729283827332707340)) = box26369_2_gram23_run0 := by decide +kernel

private theorem box26369_2_gram23_run : box26369_2_gram22_left.bind (run row26369Orientation.signs 7 0x4097709490729283827332707340) = box26369_2_gram23_run0 :=
  box26369_2_gram23_run0_eq

def box26369_2_gram23 : Tree 12 := .close 7 0x4097709490729283827332707340
private theorem box26369_2_gram23_checked : box26369_2_gram23.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram22_left = true :=
  Tree.checkToFrom_close_eq box26369_2_gram23_run (by decide +kernel)

private def box26369_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_2_gram22_right.bind (run row26369Orientation.signs 12 0xa195a982a182218082709130809390729283827332707340))).map Grid.toRows)
private def box26369_2_gram24_run0 : Option (Grid 12) := box26369_2_gram24_run0Rows.map Grid.ofRows
private theorem box26369_2_gram24_run0_eq : (box26369_2_gram22_right.bind (run row26369Orientation.signs 12 0xa195a982a182218082709130809390729283827332707340)) = box26369_2_gram24_run0 := by decide +kernel

private theorem box26369_2_gram24_run : box26369_2_gram22_right.bind (run row26369Orientation.signs 12 0xa195a982a182218082709130809390729283827332707340) = box26369_2_gram24_run0 :=
  box26369_2_gram24_run0_eq

def box26369_2_gram24 : Tree 12 := .close 12 0xa195a982a182218082709130809390729283827332707340
private theorem box26369_2_gram24_checked : box26369_2_gram24.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box26369_2_gram24_run (by decide +kernel)

def box26369_2_gram22 : Tree 12 := .split 0 0x0 0 7 (133967693008527) box26369_2_gram23 box26369_2_gram24
private theorem box26369_2_gram22_checked : box26369_2_gram22.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram21_left = true :=
  Tree.checkToFrom_split_eq box26369_2_gram22_run box26369_2_gram22_left_eq box26369_2_gram22_right_eq box26369_2_gram23_checked box26369_2_gram24_checked

private def box26369_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_2_gram21_right.bind (run row26369Orientation.signs 32 0xa480a4308430a4108410a31080a990a8a098a497a097a1958195a9858093a953a982a1829072a951a051a821928021808270914085a7a387a1958093a18290729041a82192802180827091409130759885a7a19580939072a821928021808270913080939072927442707340))).map Grid.toRows)
private def box26369_2_gram25_run0 : Option (Grid 12) := box26369_2_gram25_run0Rows.map Grid.ofRows
private theorem box26369_2_gram25_run0_eq : (box26369_2_gram21_right.bind (run row26369Orientation.signs 32 0xa480a4308430a4108410a31080a990a8a098a497a097a1958195a9858093a953a982a1829072a951a051a821928021808270914085a7a387a1958093a18290729041a82192802180827091409130759885a7a19580939072a821928021808270913080939072927442707340)) = box26369_2_gram25_run0 := by decide +kernel

private def box26369_2_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_2_gram25_run0.bind (run row26369Orientation.signs 22 0xa480a4308430a4108410a31080a990a8a098a497a097a1958195a9858093a953a982a1829072a951a051a821))).map Grid.toRows)
private def box26369_2_gram25_run32 : Option (Grid 12) := box26369_2_gram25_run32Rows.map Grid.ofRows
private theorem box26369_2_gram25_run32_eq : (box26369_2_gram25_run0.bind (run row26369Orientation.signs 22 0xa480a4308430a4108410a31080a990a8a098a497a097a1958195a9858093a953a982a1829072a951a051a821)) = box26369_2_gram25_run32 := by decide +kernel

private theorem box26369_2_gram25_run : box26369_2_gram21_right.bind (run row26369Orientation.signs 54 0xa480a4308430a4108410a31080a990a8a098a497a097a1958195a9858093a953a982a1829072a951a051a821928021808270914085a7a387a1958093a18290729041a82192802180827091409130759885a7a19580939072a821928021808270913080939072927442707340) = box26369_2_gram25_run32 :=
  run_from_eq row26369Orientation.signs 32 22 0xa480a4308430a4108410a31080a990a8a098a497a097a1958195a9858093a953a982a1829072a951a051a821928021808270914085a7a387a1958093a18290729041a82192802180827091409130759885a7a19580939072a821928021808270913080939072927442707340 box26369_2_gram25_run0_eq (box26369_2_gram25_run32_eq)

def box26369_2_gram25 : Tree 12 := .close 54 0xa480a4308430a4108410a31080a990a8a098a497a097a1958195a9858093a953a982a1829072a951a051a821928021808270914085a7a387a1958093a18290729041a82192802180827091409130759885a7a19580939072a821928021808270913080939072927442707340
private theorem box26369_2_gram25_checked : box26369_2_gram25.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box26369_2_gram25_run (by decide +kernel)

def box26369_2_gram21 : Tree 12 := .split 0 0x0 4 7 (-63039195157743) box26369_2_gram22 box26369_2_gram25
private theorem box26369_2_gram21_checked : box26369_2_gram21.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box26369_2_gram21_run box26369_2_gram21_left_eq box26369_2_gram21_right_eq box26369_2_gram22_checked box26369_2_gram25_checked

private def box26369_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_2_gram20_right.bind (run row26369Orientation.signs 1 0x8072))).map Grid.toRows)
private def box26369_2_gram26_run0 : Option (Grid 12) := box26369_2_gram26_run0Rows.map Grid.ofRows
private theorem box26369_2_gram26_run0_eq : (box26369_2_gram20_right.bind (run row26369Orientation.signs 1 0x8072)) = box26369_2_gram26_run0 := by decide +kernel

private theorem box26369_2_gram26_run : box26369_2_gram20_right.bind (run row26369Orientation.signs 1 0x8072) = box26369_2_gram26_run0 :=
  box26369_2_gram26_run0_eq

private def box26369_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram26_run0 0 0 4 7 (-63039195157743) false).map Grid.toRows)
private def box26369_2_gram26_left : Option (Grid 12) := box26369_2_gram26_leftRows.map Grid.ofRows
private theorem box26369_2_gram26_left_eq : splitChild? row26369Orientation.signs box26369_2_gram26_run0 0 0 4 7 (-63039195157743) false = box26369_2_gram26_left := by decide +kernel

private def box26369_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram26_run0 0 0 4 7 (-63039195157743) true).map Grid.toRows)
private def box26369_2_gram26_right : Option (Grid 12) := box26369_2_gram26_rightRows.map Grid.ofRows
private theorem box26369_2_gram26_right_eq : splitChild? row26369Orientation.signs box26369_2_gram26_run0 0 0 4 7 (-63039195157743) true = box26369_2_gram26_right := by decide +kernel

private theorem box26369_2_gram27_run : box26369_2_gram26_left.bind (run row26369Orientation.signs 0 0x0) = box26369_2_gram26_left :=
  run_from_zero row26369Orientation.signs 0 box26369_2_gram26_left

private def box26369_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram26_left 0 0 0 7 (181253358242383) false).map Grid.toRows)
private def box26369_2_gram27_left : Option (Grid 12) := box26369_2_gram27_leftRows.map Grid.ofRows
private theorem box26369_2_gram27_left_eq : splitChild? row26369Orientation.signs box26369_2_gram26_left 0 0 0 7 (181253358242383) false = box26369_2_gram27_left := by decide +kernel

private def box26369_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram26_left 0 0 0 7 (181253358242383) true).map Grid.toRows)
private def box26369_2_gram27_right : Option (Grid 12) := box26369_2_gram27_rightRows.map Grid.ofRows
private theorem box26369_2_gram27_right_eq : splitChild? row26369Orientation.signs box26369_2_gram26_left 0 0 0 7 (181253358242383) true = box26369_2_gram27_right := by decide +kernel

private def box26369_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_2_gram27_left.bind (run row26369Orientation.signs 13 0xa195a982a1822180827091309074809390729283827032707340))).map Grid.toRows)
private def box26369_2_gram28_run0 : Option (Grid 12) := box26369_2_gram28_run0Rows.map Grid.ofRows
private theorem box26369_2_gram28_run0_eq : (box26369_2_gram27_left.bind (run row26369Orientation.signs 13 0xa195a982a1822180827091309074809390729283827032707340)) = box26369_2_gram28_run0 := by decide +kernel

private theorem box26369_2_gram28_run : box26369_2_gram27_left.bind (run row26369Orientation.signs 13 0xa195a982a1822180827091309074809390729283827032707340) = box26369_2_gram28_run0 :=
  box26369_2_gram28_run0_eq

def box26369_2_gram28 : Tree 12 := .close 13 0xa195a982a1822180827091309074809390729283827032707340
private theorem box26369_2_gram28_checked : box26369_2_gram28.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram27_left = true :=
  Tree.checkToFrom_close_eq box26369_2_gram28_run (by decide +kernel)

private def box26369_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_2_gram27_right.bind (run row26369Orientation.signs 24 0x93a5a374a982a3828271a8212140a4974297a387a1959283a872a93282718270714071302130a387a372327073407320))).map Grid.toRows)
private def box26369_2_gram29_run0 : Option (Grid 12) := box26369_2_gram29_run0Rows.map Grid.ofRows
private theorem box26369_2_gram29_run0_eq : (box26369_2_gram27_right.bind (run row26369Orientation.signs 24 0x93a5a374a982a3828271a8212140a4974297a387a1959283a872a93282718270714071302130a387a372327073407320)) = box26369_2_gram29_run0 := by decide +kernel

private theorem box26369_2_gram29_run : box26369_2_gram27_right.bind (run row26369Orientation.signs 24 0x93a5a374a982a3828271a8212140a4974297a387a1959283a872a93282718270714071302130a387a372327073407320) = box26369_2_gram29_run0 :=
  box26369_2_gram29_run0_eq

def box26369_2_gram29 : Tree 12 := .close 24 0x93a5a374a982a3828271a8212140a4974297a387a1959283a872a93282718270714071302130a387a372327073407320
private theorem box26369_2_gram29_checked : box26369_2_gram29.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram27_right = true :=
  Tree.checkToFrom_close_eq box26369_2_gram29_run (by decide +kernel)

def box26369_2_gram27 : Tree 12 := .split 0 0x0 0 7 (181253358242383) box26369_2_gram28 box26369_2_gram29
private theorem box26369_2_gram27_checked : box26369_2_gram27.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram26_left = true :=
  Tree.checkToFrom_split_eq box26369_2_gram27_run box26369_2_gram27_left_eq box26369_2_gram27_right_eq box26369_2_gram28_checked box26369_2_gram29_checked

private theorem box26369_2_gram30_run : box26369_2_gram26_right.bind (run row26369Orientation.signs 0 0x0) = box26369_2_gram26_right :=
  run_from_zero row26369Orientation.signs 0 box26369_2_gram26_right

private def box26369_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram26_right 0 0 0 7 (181253358242383) false).map Grid.toRows)
private def box26369_2_gram30_left : Option (Grid 12) := box26369_2_gram30_leftRows.map Grid.ofRows
private theorem box26369_2_gram30_left_eq : splitChild? row26369Orientation.signs box26369_2_gram26_right 0 0 0 7 (181253358242383) false = box26369_2_gram30_left := by decide +kernel

private def box26369_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_2_gram26_right 0 0 0 7 (181253358242383) true).map Grid.toRows)
private def box26369_2_gram30_right : Option (Grid 12) := box26369_2_gram30_rightRows.map Grid.ofRows
private theorem box26369_2_gram30_right_eq : splitChild? row26369Orientation.signs box26369_2_gram26_right 0 0 0 7 (181253358242383) true = box26369_2_gram30_right := by decide +kernel

private def box26369_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_2_gram30_left.bind (run row26369Orientation.signs 13 0xa195a982a1829182827121808270809390729274427071407130))).map Grid.toRows)
private def box26369_2_gram31_run0 : Option (Grid 12) := box26369_2_gram31_run0Rows.map Grid.ofRows
private theorem box26369_2_gram31_run0_eq : (box26369_2_gram30_left.bind (run row26369Orientation.signs 13 0xa195a982a1829182827121808270809390729274427071407130)) = box26369_2_gram31_run0 := by decide +kernel

private theorem box26369_2_gram31_run : box26369_2_gram30_left.bind (run row26369Orientation.signs 13 0xa195a982a1829182827121808270809390729274427071407130) = box26369_2_gram31_run0 :=
  box26369_2_gram31_run0_eq

def box26369_2_gram31 : Tree 12 := .close 13 0xa195a982a1829182827121808270809390729274427071407130
private theorem box26369_2_gram31_checked : box26369_2_gram31.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram30_left = true :=
  Tree.checkToFrom_close_eq box26369_2_gram31_run (by decide +kernel)

private def box26369_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_2_gram30_right.bind (run row26369Orientation.signs 22 0xa953a982a382a832827121303298a387a3959283a982a3728271327073402140734182704270714071307320))).map Grid.toRows)
private def box26369_2_gram32_run0 : Option (Grid 12) := box26369_2_gram32_run0Rows.map Grid.ofRows
private theorem box26369_2_gram32_run0_eq : (box26369_2_gram30_right.bind (run row26369Orientation.signs 22 0xa953a982a382a832827121303298a387a3959283a982a3728271327073402140734182704270714071307320)) = box26369_2_gram32_run0 := by decide +kernel

private theorem box26369_2_gram32_run : box26369_2_gram30_right.bind (run row26369Orientation.signs 22 0xa953a982a382a832827121303298a387a3959283a982a3728271327073402140734182704270714071307320) = box26369_2_gram32_run0 :=
  box26369_2_gram32_run0_eq

def box26369_2_gram32 : Tree 12 := .close 22 0xa953a982a382a832827121303298a387a3959283a982a3728271327073402140734182704270714071307320
private theorem box26369_2_gram32_checked : box26369_2_gram32.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram30_right = true :=
  Tree.checkToFrom_close_eq box26369_2_gram32_run (by decide +kernel)

def box26369_2_gram30 : Tree 12 := .split 0 0x0 0 7 (181253358242383) box26369_2_gram31 box26369_2_gram32
private theorem box26369_2_gram30_checked : box26369_2_gram30.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram26_right = true :=
  Tree.checkToFrom_split_eq box26369_2_gram30_run box26369_2_gram30_left_eq box26369_2_gram30_right_eq box26369_2_gram31_checked box26369_2_gram32_checked

def box26369_2_gram26 : Tree 12 := .split 1 0x8072 4 7 (-63039195157743) box26369_2_gram27 box26369_2_gram30
private theorem box26369_2_gram26_checked : box26369_2_gram26.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram20_right = true :=
  Tree.checkToFrom_split_eq box26369_2_gram26_run box26369_2_gram26_left_eq box26369_2_gram26_right_eq box26369_2_gram27_checked box26369_2_gram30_checked

def box26369_2_gram20 : Tree 12 := .split 0 0x0 0 7 (157610525625455) box26369_2_gram21 box26369_2_gram26
private theorem box26369_2_gram20_checked : box26369_2_gram20.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box26369_2_gram20_run box26369_2_gram20_left_eq box26369_2_gram20_right_eq box26369_2_gram21_checked box26369_2_gram26_checked

def box26369_2_gram12 : Tree 12 := .split 0 0x0 4 7 (-110324860391599) box26369_2_gram13 box26369_2_gram20
private theorem box26369_2_gram12_checked : box26369_2_gram12.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box26369_2_gram12_run box26369_2_gram12_left_eq box26369_2_gram12_right_eq box26369_2_gram13_checked box26369_2_gram20_checked

def box26369_2_gram0 : Tree 12 := .split 14 0x7395759885a7759885a7321075988593549391539043a8b285312160 0 7 (110324860391599) box26369_2_gram1 box26369_2_gram12
private theorem box26369_2_gram0_checked : box26369_2_gram0.checkToFrom row26369Orientation.signs (fun _ => false) box26369_2_start = true :=
  Tree.checkToFrom_split_eq box26369_2_gram0_run box26369_2_gram0_left_eq box26369_2_gram0_right_eq box26369_2_gram1_checked box26369_2_gram12_checked

def box26369_2 : CoherenceTree 12 := .box box26369_2_gram0

theorem box26369_2_checked : box26369_2.withAngles row26369Pattern row26369Orientation.signs row26369Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26369Pattern) (s := row26369Orientation.signs) (cuts := row26369Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box26369_2_gram0)
    box26369_2_start_eq box26369_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
