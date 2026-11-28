module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12806 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12806_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12806Pattern row12806Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box12806_2_start : Option (Grid 12) := box12806_2_startRows.map Grid.ofRows
private theorem box12806_2_start_eq : (some (angleStart row12806Pattern row12806Cuts (204526754952379, 204896190859312))) = box12806_2_start := by decide +kernel

private def box12806_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_2_start.bind (run row12806Orientation.signs 6 0x21303210213032102130b1a4))).map Grid.toRows)
private def box12806_2_gram0_run0 : Option (Grid 12) := box12806_2_gram0_run0Rows.map Grid.ofRows
private theorem box12806_2_gram0_run0_eq : (box12806_2_start.bind (run row12806Orientation.signs 6 0x21303210213032102130b1a4)) = box12806_2_gram0_run0 := by decide +kernel

private theorem box12806_2_gram0_run : box12806_2_start.bind (run row12806Orientation.signs 6 0x21303210213032102130b1a4) = box12806_2_gram0_run0 :=
  box12806_2_gram0_run0_eq

private def box12806_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_2_gram0_run0 0 0 3 4 (110324860391599) false).map Grid.toRows)
private def box12806_2_gram0_left : Option (Grid 12) := box12806_2_gram0_leftRows.map Grid.ofRows
private theorem box12806_2_gram0_left_eq : splitChild? row12806Orientation.signs box12806_2_gram0_run0 0 0 3 4 (110324860391599) false = box12806_2_gram0_left := by decide +kernel

private def box12806_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_2_gram0_run0 0 0 3 4 (110324860391599) true).map Grid.toRows)
private def box12806_2_gram0_right : Option (Grid 12) := box12806_2_gram0_rightRows.map Grid.ofRows
private theorem box12806_2_gram0_right_eq : splitChild? row12806Orientation.signs box12806_2_gram0_run0 0 0 3 4 (110324860391599) true = box12806_2_gram0_right := by decide +kernel

private theorem box12806_2_gram1_run : box12806_2_gram0_left.bind (run row12806Orientation.signs 0 0x0) = box12806_2_gram0_left :=
  run_from_zero row12806Orientation.signs 0 box12806_2_gram0_left

private def box12806_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_2_gram0_left 0 0 3 11 (-110324860391599) false).map Grid.toRows)
private def box12806_2_gram1_left : Option (Grid 12) := box12806_2_gram1_leftRows.map Grid.ofRows
private theorem box12806_2_gram1_left_eq : splitChild? row12806Orientation.signs box12806_2_gram0_left 0 0 3 11 (-110324860391599) false = box12806_2_gram1_left := by decide +kernel

private def box12806_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_2_gram0_left 0 0 3 11 (-110324860391599) true).map Grid.toRows)
private def box12806_2_gram1_right : Option (Grid 12) := box12806_2_gram1_rightRows.map Grid.ofRows
private theorem box12806_2_gram1_right_eq : splitChild? row12806Orientation.signs box12806_2_gram0_left 0 0 3 11 (-110324860391599) true = box12806_2_gram1_right := by decide +kernel

private def box12806_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_2_gram1_left.bind (run row12806Orientation.signs 1 0x93b8))).map Grid.toRows)
private def box12806_2_gram2_run0 : Option (Grid 12) := box12806_2_gram2_run0Rows.map Grid.ofRows
private theorem box12806_2_gram2_run0_eq : (box12806_2_gram1_left.bind (run row12806Orientation.signs 1 0x93b8)) = box12806_2_gram2_run0 := by decide +kernel

private theorem box12806_2_gram2_run : box12806_2_gram1_left.bind (run row12806Orientation.signs 1 0x93b8) = box12806_2_gram2_run0 :=
  box12806_2_gram2_run0_eq

private def box12806_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_2_gram2_run0 0 0 3 4 (63039195157742) false).map Grid.toRows)
private def box12806_2_gram2_left : Option (Grid 12) := box12806_2_gram2_leftRows.map Grid.ofRows
private theorem box12806_2_gram2_left_eq : splitChild? row12806Orientation.signs box12806_2_gram2_run0 0 0 3 4 (63039195157742) false = box12806_2_gram2_left := by decide +kernel

private def box12806_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_2_gram2_run0 0 0 3 4 (63039195157742) true).map Grid.toRows)
private def box12806_2_gram2_right : Option (Grid 12) := box12806_2_gram2_rightRows.map Grid.ofRows
private theorem box12806_2_gram2_right_eq : splitChild? row12806Orientation.signs box12806_2_gram2_run0 0 0 3 4 (63039195157742) true = box12806_2_gram2_right := by decide +kernel

private def box12806_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_2_gram2_left.bind (run row12806Orientation.signs 2 0x81434031))).map Grid.toRows)
private def box12806_2_gram3_run0 : Option (Grid 12) := box12806_2_gram3_run0Rows.map Grid.ofRows
private theorem box12806_2_gram3_run0_eq : (box12806_2_gram2_left.bind (run row12806Orientation.signs 2 0x81434031)) = box12806_2_gram3_run0 := by decide +kernel

private theorem box12806_2_gram3_run : box12806_2_gram2_left.bind (run row12806Orientation.signs 2 0x81434031) = box12806_2_gram3_run0 :=
  box12806_2_gram3_run0_eq

private def box12806_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_2_gram3_run0 0 0 3 11 (-157610525625456) false).map Grid.toRows)
private def box12806_2_gram3_left : Option (Grid 12) := box12806_2_gram3_leftRows.map Grid.ofRows
private theorem box12806_2_gram3_left_eq : splitChild? row12806Orientation.signs box12806_2_gram3_run0 0 0 3 11 (-157610525625456) false = box12806_2_gram3_left := by decide +kernel

private def box12806_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_2_gram3_run0 0 0 3 11 (-157610525625456) true).map Grid.toRows)
private def box12806_2_gram3_right : Option (Grid 12) := box12806_2_gram3_rightRows.map Grid.ofRows
private theorem box12806_2_gram3_right_eq : splitChild? row12806Orientation.signs box12806_2_gram3_run0 0 0 3 11 (-157610525625456) true = box12806_2_gram3_right := by decide +kernel

private def box12806_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_2_gram3_left.bind (run row12806Orientation.signs 32 0x50879276b98597859385908385b7938570b4875385b7b087875372a185b753b470b4537175ba51b487b3b17374b1b7a151bab183b04381b785b487b3b073b7a1b183708374ba81b787b3b7a1b183814384b3b783b083))).map Grid.toRows)
private def box12806_2_gram4_run0 : Option (Grid 12) := box12806_2_gram4_run0Rows.map Grid.ofRows
private theorem box12806_2_gram4_run0_eq : (box12806_2_gram3_left.bind (run row12806Orientation.signs 32 0x50879276b98597859385908385b7938570b4875385b7b087875372a185b753b470b4537175ba51b487b3b17374b1b7a151bab183b04381b785b487b3b073b7a1b183708374ba81b787b3b7a1b183814384b3b783b083)) = box12806_2_gram4_run0 := by decide +kernel

private def box12806_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_2_gram4_run0.bind (run row12806Orientation.signs 11 0x50879276b98597859385908385b7938570b4875385b7))).map Grid.toRows)
private def box12806_2_gram4_run32 : Option (Grid 12) := box12806_2_gram4_run32Rows.map Grid.ofRows
private theorem box12806_2_gram4_run32_eq : (box12806_2_gram4_run0.bind (run row12806Orientation.signs 11 0x50879276b98597859385908385b7938570b4875385b7)) = box12806_2_gram4_run32 := by decide +kernel

private theorem box12806_2_gram4_run : box12806_2_gram3_left.bind (run row12806Orientation.signs 43 0x50879276b98597859385908385b7938570b4875385b7b087875372a185b753b470b4537175ba51b487b3b17374b1b7a151bab183b04381b785b487b3b073b7a1b183708374ba81b787b3b7a1b183814384b3b783b083) = box12806_2_gram4_run32 :=
  run_from_eq row12806Orientation.signs 32 11 0x50879276b98597859385908385b7938570b4875385b7b087875372a185b753b470b4537175ba51b487b3b17374b1b7a151bab183b04381b785b487b3b073b7a1b183708374ba81b787b3b7a1b183814384b3b783b083 box12806_2_gram4_run0_eq (box12806_2_gram4_run32_eq)

private def box12806_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_2_gram4_run32 0 0 3 4 (39396362540814) false).map Grid.toRows)
private def box12806_2_gram4_left : Option (Grid 12) := box12806_2_gram4_leftRows.map Grid.ofRows
private theorem box12806_2_gram4_left_eq : splitChild? row12806Orientation.signs box12806_2_gram4_run32 0 0 3 4 (39396362540814) false = box12806_2_gram4_left := by decide +kernel

private def box12806_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_2_gram4_run32 0 0 3 4 (39396362540814) true).map Grid.toRows)
private def box12806_2_gram4_right : Option (Grid 12) := box12806_2_gram4_rightRows.map Grid.ofRows
private theorem box12806_2_gram4_right_eq : splitChild? row12806Orientation.signs box12806_2_gram4_run32 0 0 3 4 (39396362540814) true = box12806_2_gram4_right := by decide +kernel

private def box12806_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_2_gram4_left.bind (run row12806Orientation.signs 12 0x905250879276975387539543904393b853b4b94370434031))).map Grid.toRows)
private def box12806_2_gram5_run0 : Option (Grid 12) := box12806_2_gram5_run0Rows.map Grid.ofRows
private theorem box12806_2_gram5_run0_eq : (box12806_2_gram4_left.bind (run row12806Orientation.signs 12 0x905250879276975387539543904393b853b4b94370434031)) = box12806_2_gram5_run0 := by decide +kernel

private theorem box12806_2_gram5_run : box12806_2_gram4_left.bind (run row12806Orientation.signs 12 0x905250879276975387539543904393b853b4b94370434031) = box12806_2_gram5_run0 :=
  box12806_2_gram5_run0_eq

def box12806_2_gram5 : Tree 12 := .close 12 0x905250879276975387539543904393b853b4b94370434031
private theorem box12806_2_gram5_checked : box12806_2_gram5.checkToFrom row12806Orientation.signs (fun _ => false) box12806_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box12806_2_gram5_run (by decide +kernel)

private def box12806_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_2_gram4_right.bind (run row12806Orientation.signs 20 0x927672b597b4b7a475a492539543b980b7409340b240324074304320421053b470b4b04390524031))).map Grid.toRows)
private def box12806_2_gram6_run0 : Option (Grid 12) := box12806_2_gram6_run0Rows.map Grid.ofRows
private theorem box12806_2_gram6_run0_eq : (box12806_2_gram4_right.bind (run row12806Orientation.signs 20 0x927672b597b4b7a475a492539543b980b7409340b240324074304320421053b470b4b04390524031)) = box12806_2_gram6_run0 := by decide +kernel

private theorem box12806_2_gram6_run : box12806_2_gram4_right.bind (run row12806Orientation.signs 20 0x927672b597b4b7a475a492539543b980b7409340b240324074304320421053b470b4b04390524031) = box12806_2_gram6_run0 :=
  box12806_2_gram6_run0_eq

def box12806_2_gram6 : Tree 12 := .close 20 0x927672b597b4b7a475a492539543b980b7409340b240324074304320421053b470b4b04390524031
private theorem box12806_2_gram6_checked : box12806_2_gram6.checkToFrom row12806Orientation.signs (fun _ => false) box12806_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box12806_2_gram6_run (by decide +kernel)

def box12806_2_gram4 : Tree 12 := .split 43 0x50879276b98597859385908385b7938570b4875385b7b087875372a185b753b470b4537175ba51b487b3b17374b1b7a151bab183b04381b785b487b3b073b7a1b183708374ba81b787b3b7a1b183814384b3b783b083 3 4 (39396362540814) box12806_2_gram5 box12806_2_gram6
private theorem box12806_2_gram4_checked : box12806_2_gram4.checkToFrom row12806Orientation.signs (fun _ => false) box12806_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box12806_2_gram4_run box12806_2_gram4_left_eq box12806_2_gram4_right_eq box12806_2_gram5_checked box12806_2_gram6_checked

private def box12806_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_2_gram3_right.bind (run row12806Orientation.signs 32 0xb983b943b342934243212130321093b8927642b5978521b487b3b183b943b243b342934272a1432121303210927642b59785938521b44253b24372a12130321085b742b521b4a15487b34253b243b7a132402130321042b551b42154b183b2a142ba81b751b487b3b183b7a1b2a151ba81b753b487b3b1838143b7a153baa3b484b3b183))).map Grid.toRows)
private def box12806_2_gram7_run0 : Option (Grid 12) := box12806_2_gram7_run0Rows.map Grid.ofRows
private theorem box12806_2_gram7_run0_eq : (box12806_2_gram3_right.bind (run row12806Orientation.signs 32 0xb983b943b342934243212130321093b8927642b5978521b487b3b183b943b243b342934272a1432121303210927642b59785938521b44253b24372a12130321085b742b521b4a15487b34253b243b7a132402130321042b551b42154b183b2a142ba81b751b487b3b183b7a1b2a151ba81b753b487b3b1838143b7a153baa3b484b3b183)) = box12806_2_gram7_run0 := by decide +kernel

private def box12806_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_2_gram7_run0.bind (run row12806Orientation.signs 32 0xb983b943b342934243212130321093b8927642b5978521b487b3b183b943b243b342934272a1432121303210927642b59785938521b44253b24372a12130321085b742b5))).map Grid.toRows)
private def box12806_2_gram7_run32 : Option (Grid 12) := box12806_2_gram7_run32Rows.map Grid.ofRows
private theorem box12806_2_gram7_run32_eq : (box12806_2_gram7_run0.bind (run row12806Orientation.signs 32 0xb983b943b342934243212130321093b8927642b5978521b487b3b183b943b243b342934272a1432121303210927642b59785938521b44253b24372a12130321085b742b5)) = box12806_2_gram7_run32 := by decide +kernel

private def box12806_2_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_2_gram7_run32.bind (run row12806Orientation.signs 2 0xb983b943))).map Grid.toRows)
private def box12806_2_gram7_run64 : Option (Grid 12) := box12806_2_gram7_run64Rows.map Grid.ofRows
private theorem box12806_2_gram7_run64_eq : (box12806_2_gram7_run32.bind (run row12806Orientation.signs 2 0xb983b943)) = box12806_2_gram7_run64 := by decide +kernel

private theorem box12806_2_gram7_run : box12806_2_gram3_right.bind (run row12806Orientation.signs 66 0xb983b943b342934243212130321093b8927642b5978521b487b3b183b943b243b342934272a1432121303210927642b59785938521b44253b24372a12130321085b742b521b4a15487b34253b243b7a132402130321042b551b42154b183b2a142ba81b751b487b3b183b7a1b2a151ba81b753b487b3b1838143b7a153baa3b484b3b183) = box12806_2_gram7_run64 :=
  run_from_eq row12806Orientation.signs 32 34 0xb983b943b342934243212130321093b8927642b5978521b487b3b183b943b243b342934272a1432121303210927642b59785938521b44253b24372a12130321085b742b521b4a15487b34253b243b7a132402130321042b551b42154b183b2a142ba81b751b487b3b183b7a1b2a151ba81b753b487b3b1838143b7a153baa3b484b3b183 box12806_2_gram7_run0_eq (run_from_eq row12806Orientation.signs 32 2 0xb983b943b342934243212130321093b8927642b5978521b487b3b183b943b243b342934272a1432121303210927642b59785938521b44253b24372a12130321085b742b5 box12806_2_gram7_run32_eq (box12806_2_gram7_run64_eq))

def box12806_2_gram7 : Tree 12 := .close 66 0xb983b943b342934243212130321093b8927642b5978521b487b3b183b943b243b342934272a1432121303210927642b59785938521b44253b24372a12130321085b742b521b4a15487b34253b243b7a132402130321042b551b42154b183b2a142ba81b751b487b3b183b7a1b2a151ba81b753b487b3b1838143b7a153baa3b484b3b183
private theorem box12806_2_gram7_checked : box12806_2_gram7.checkToFrom row12806Orientation.signs (fun _ => false) box12806_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box12806_2_gram7_run (by decide +kernel)

def box12806_2_gram3 : Tree 12 := .split 2 0x81434031 3 11 (-157610525625456) box12806_2_gram4 box12806_2_gram7
private theorem box12806_2_gram3_checked : box12806_2_gram3.checkToFrom row12806Orientation.signs (fun _ => false) box12806_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box12806_2_gram3_run box12806_2_gram3_left_eq box12806_2_gram3_right_eq box12806_2_gram4_checked box12806_2_gram7_checked

private def box12806_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_2_gram2_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_2_gram8_run0 : Option (Grid 12) := box12806_2_gram8_run0Rows.map Grid.ofRows
private theorem box12806_2_gram8_run0_eq : (box12806_2_gram2_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_2_gram8_run0 := by decide +kernel

private theorem box12806_2_gram8_run : box12806_2_gram2_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_2_gram8_run0 :=
  box12806_2_gram8_run0_eq

def box12806_2_gram8 : Tree 12 := .close 2 0x43204031
private theorem box12806_2_gram8_checked : box12806_2_gram8.checkToFrom row12806Orientation.signs (fun _ => false) box12806_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box12806_2_gram8_run (by decide +kernel)

def box12806_2_gram2 : Tree 12 := .split 1 0x93b8 3 4 (63039195157742) box12806_2_gram3 box12806_2_gram8
private theorem box12806_2_gram2_checked : box12806_2_gram2.checkToFrom row12806Orientation.signs (fun _ => false) box12806_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box12806_2_gram2_run box12806_2_gram2_left_eq box12806_2_gram2_right_eq box12806_2_gram3_checked box12806_2_gram8_checked

private def box12806_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_2_gram1_right.bind (run row12806Orientation.signs 1 0xb083))).map Grid.toRows)
private def box12806_2_gram9_run0 : Option (Grid 12) := box12806_2_gram9_run0Rows.map Grid.ofRows
private theorem box12806_2_gram9_run0_eq : (box12806_2_gram1_right.bind (run row12806Orientation.signs 1 0xb083)) = box12806_2_gram9_run0 := by decide +kernel

private theorem box12806_2_gram9_run : box12806_2_gram1_right.bind (run row12806Orientation.signs 1 0xb083) = box12806_2_gram9_run0 :=
  box12806_2_gram9_run0_eq

private def box12806_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_2_gram9_run0 0 0 3 4 (63039195157742) false).map Grid.toRows)
private def box12806_2_gram9_left : Option (Grid 12) := box12806_2_gram9_leftRows.map Grid.ofRows
private theorem box12806_2_gram9_left_eq : splitChild? row12806Orientation.signs box12806_2_gram9_run0 0 0 3 4 (63039195157742) false = box12806_2_gram9_left := by decide +kernel

private def box12806_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_2_gram9_run0 0 0 3 4 (63039195157742) true).map Grid.toRows)
private def box12806_2_gram9_right : Option (Grid 12) := box12806_2_gram9_rightRows.map Grid.ofRows
private theorem box12806_2_gram9_right_eq : splitChild? row12806Orientation.signs box12806_2_gram9_run0 0 0 3 4 (63039195157742) true = box12806_2_gram9_right := by decide +kernel

private def box12806_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_2_gram9_left.bind (run row12806Orientation.signs 29 0x432042b532b44253b243324042b5b24342bab24342bab24342bab24342bab243321042ba53b4b24321a053ba42baa3b4a0b4b243b043a0414031))).map Grid.toRows)
private def box12806_2_gram10_run0 : Option (Grid 12) := box12806_2_gram10_run0Rows.map Grid.ofRows
private theorem box12806_2_gram10_run0_eq : (box12806_2_gram9_left.bind (run row12806Orientation.signs 29 0x432042b532b44253b243324042b5b24342bab24342bab24342bab24342bab243321042ba53b4b24321a053ba42baa3b4a0b4b243b043a0414031)) = box12806_2_gram10_run0 := by decide +kernel

private theorem box12806_2_gram10_run : box12806_2_gram9_left.bind (run row12806Orientation.signs 29 0x432042b532b44253b243324042b5b24342bab24342bab24342bab24342bab243321042ba53b4b24321a053ba42baa3b4a0b4b243b043a0414031) = box12806_2_gram10_run0 :=
  box12806_2_gram10_run0_eq

def box12806_2_gram10 : Tree 12 := .close 29 0x432042b532b44253b243324042b5b24342bab24342bab24342bab24342bab243321042ba53b4b24321a053ba42baa3b4a0b4b243b043a0414031
private theorem box12806_2_gram10_checked : box12806_2_gram10.checkToFrom row12806Orientation.signs (fun _ => false) box12806_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box12806_2_gram10_run (by decide +kernel)

private def box12806_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_2_gram9_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_2_gram11_run0 : Option (Grid 12) := box12806_2_gram11_run0Rows.map Grid.ofRows
private theorem box12806_2_gram11_run0_eq : (box12806_2_gram9_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_2_gram11_run0 := by decide +kernel

private theorem box12806_2_gram11_run : box12806_2_gram9_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_2_gram11_run0 :=
  box12806_2_gram11_run0_eq

def box12806_2_gram11 : Tree 12 := .close 2 0x43204031
private theorem box12806_2_gram11_checked : box12806_2_gram11.checkToFrom row12806Orientation.signs (fun _ => false) box12806_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box12806_2_gram11_run (by decide +kernel)

def box12806_2_gram9 : Tree 12 := .split 1 0xb083 3 4 (63039195157742) box12806_2_gram10 box12806_2_gram11
private theorem box12806_2_gram9_checked : box12806_2_gram9.checkToFrom row12806Orientation.signs (fun _ => false) box12806_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box12806_2_gram9_run box12806_2_gram9_left_eq box12806_2_gram9_right_eq box12806_2_gram10_checked box12806_2_gram11_checked

def box12806_2_gram1 : Tree 12 := .split 0 0x0 3 11 (-110324860391599) box12806_2_gram2 box12806_2_gram9
private theorem box12806_2_gram1_checked : box12806_2_gram1.checkToFrom row12806Orientation.signs (fun _ => false) box12806_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box12806_2_gram1_run box12806_2_gram1_left_eq box12806_2_gram1_right_eq box12806_2_gram2_checked box12806_2_gram9_checked

private def box12806_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_2_gram0_right.bind (run row12806Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12806_2_gram12_run0 : Option (Grid 12) := box12806_2_gram12_run0Rows.map Grid.ofRows
private theorem box12806_2_gram12_run0_eq : (box12806_2_gram0_right.bind (run row12806Orientation.signs 1 0x3041)) = box12806_2_gram12_run0 := by decide +kernel

private theorem box12806_2_gram12_run : box12806_2_gram0_right.bind (run row12806Orientation.signs 1 0x3041) = box12806_2_gram12_run0 :=
  box12806_2_gram12_run0_eq

def box12806_2_gram12 : Tree 12 := .close 1 0x3041
private theorem box12806_2_gram12_checked : box12806_2_gram12.checkToFrom row12806Orientation.signs (fun _ => false) box12806_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box12806_2_gram12_run (by decide +kernel)

def box12806_2_gram0 : Tree 12 := .split 6 0x21303210213032102130b1a4 3 4 (110324860391599) box12806_2_gram1 box12806_2_gram12
private theorem box12806_2_gram0_checked : box12806_2_gram0.checkToFrom row12806Orientation.signs (fun _ => false) box12806_2_start = true :=
  Tree.checkToFrom_split_eq box12806_2_gram0_run box12806_2_gram0_left_eq box12806_2_gram0_right_eq box12806_2_gram1_checked box12806_2_gram12_checked

def box12806_2 : CoherenceTree 12 := .box box12806_2_gram0

theorem box12806_2_checked : box12806_2.withAngles row12806Pattern row12806Orientation.signs row12806Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12806Pattern) (s := row12806Orientation.signs) (cuts := row12806Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box12806_2_gram0)
    box12806_2_start_eq box12806_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
