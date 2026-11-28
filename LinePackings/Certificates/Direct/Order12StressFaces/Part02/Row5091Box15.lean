module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5091Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5091Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5091 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5091_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5091Pattern row5091Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box5091_15_start : Option (Grid 12) := box5091_15_startRows.map Grid.ofRows
private theorem box5091_15_start_eq : (some (angleStart row5091Pattern row5091Cuts (209329421742506, 209698857649439))) = box5091_15_start := by decide +kernel

private def box5091_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_start.bind (run row5091Orientation.signs 6 0x403151636572438121305120))).map Grid.toRows)
private def box5091_15_gram0_run0 : Option (Grid 12) := box5091_15_gram0_run0Rows.map Grid.ofRows
private theorem box5091_15_gram0_run0_eq : (box5091_15_start.bind (run row5091Orientation.signs 6 0x403151636572438121305120)) = box5091_15_gram0_run0 := by decide +kernel

private theorem box5091_15_gram0_run : box5091_15_start.bind (run row5091Orientation.signs 6 0x403151636572438121305120) = box5091_15_gram0_run0 :=
  box5091_15_gram0_run0_eq

private def box5091_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram0_run0 0 0 6 7 (113418281432939) false).map Grid.toRows)
private def box5091_15_gram0_left : Option (Grid 12) := box5091_15_gram0_leftRows.map Grid.ofRows
private theorem box5091_15_gram0_left_eq : splitChild? row5091Orientation.signs box5091_15_gram0_run0 0 0 6 7 (113418281432939) false = box5091_15_gram0_left := by decide +kernel

private def box5091_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram0_run0 0 0 6 7 (113418281432939) true).map Grid.toRows)
private def box5091_15_gram0_right : Option (Grid 12) := box5091_15_gram0_rightRows.map Grid.ofRows
private theorem box5091_15_gram0_right_eq : splitChild? row5091Orientation.signs box5091_15_gram0_run0 0 0 6 7 (113418281432939) true = box5091_15_gram0_right := by decide +kernel

private def box5091_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram0_left.bind (run row5091Orientation.signs 8 0x6032321021303210326121303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5091_15_gram1_run0 : Option (Grid 12) := box5091_15_gram1_run0Rows.map Grid.ofRows
private theorem box5091_15_gram1_run0_eq : (box5091_15_gram0_left.bind (run row5091Orientation.signs 8 0x6032321021303210326121303210326121303210326121303210326121303210326121303210)) = box5091_15_gram1_run0 := by decide +kernel

private def box5091_15_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram1_run0.bind (run row5091Orientation.signs 8 0x60323210213032103261213032103261213032103261))).map Grid.toRows)
private def box5091_15_gram1_run8 : Option (Grid 12) := box5091_15_gram1_run8Rows.map Grid.ofRows
private theorem box5091_15_gram1_run8_eq : (box5091_15_gram1_run0.bind (run row5091Orientation.signs 8 0x60323210213032103261213032103261213032103261)) = box5091_15_gram1_run8 := by decide +kernel

private def box5091_15_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram1_run8.bind (run row5091Orientation.signs 3 0x603232102130))).map Grid.toRows)
private def box5091_15_gram1_run16 : Option (Grid 12) := box5091_15_gram1_run16Rows.map Grid.ofRows
private theorem box5091_15_gram1_run16_eq : (box5091_15_gram1_run8.bind (run row5091Orientation.signs 3 0x603232102130)) = box5091_15_gram1_run16 := by decide +kernel

private theorem box5091_15_gram1_run : box5091_15_gram0_left.bind (run row5091Orientation.signs 19 0x6032321021303210326121303210326121303210326121303210326121303210326121303210) = box5091_15_gram1_run16 :=
  run_from_eq row5091Orientation.signs 8 11 0x6032321021303210326121303210326121303210326121303210326121303210326121303210 box5091_15_gram1_run0_eq (run_from_eq row5091Orientation.signs 8 3 0x60323210213032103261213032103261213032103261 box5091_15_gram1_run8_eq (box5091_15_gram1_run16_eq))

private def box5091_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram1_run16 0 0 5 6 (104906853276244) false).map Grid.toRows)
private def box5091_15_gram1_left : Option (Grid 12) := box5091_15_gram1_leftRows.map Grid.ofRows
private theorem box5091_15_gram1_left_eq : splitChild? row5091Orientation.signs box5091_15_gram1_run16 0 0 5 6 (104906853276244) false = box5091_15_gram1_left := by decide +kernel

private def box5091_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram1_run16 0 0 5 6 (104906853276244) true).map Grid.toRows)
private def box5091_15_gram1_right : Option (Grid 12) := box5091_15_gram1_rightRows.map Grid.ofRows
private theorem box5091_15_gram1_right_eq : splitChild? row5091Orientation.signs box5091_15_gram1_run16 0 0 5 6 (104906853276244) true = box5091_15_gram1_right := by decide +kernel

private theorem box5091_15_gram2_run : box5091_15_gram1_left.bind (run row5091Orientation.signs 0 0x0) = box5091_15_gram1_left :=
  run_from_zero row5091Orientation.signs 0 box5091_15_gram1_left

private def box5091_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram1_left 0 0 6 7 (73586082504915) false).map Grid.toRows)
private def box5091_15_gram2_left : Option (Grid 12) := box5091_15_gram2_leftRows.map Grid.ofRows
private theorem box5091_15_gram2_left_eq : splitChild? row5091Orientation.signs box5091_15_gram1_left 0 0 6 7 (73586082504915) false = box5091_15_gram2_left := by decide +kernel

private def box5091_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram1_left 0 0 6 7 (73586082504915) true).map Grid.toRows)
private def box5091_15_gram2_right : Option (Grid 12) := box5091_15_gram2_rightRows.map Grid.ofRows
private theorem box5091_15_gram2_right_eq : splitChild? row5091Orientation.signs box5091_15_gram1_left 0 0 6 7 (73586082504915) true = box5091_15_gram2_right := by decide +kernel

private def box5091_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram2_left.bind (run row5091Orientation.signs 6 0x3120327676b33260b3766072))).map Grid.toRows)
private def box5091_15_gram3_run0 : Option (Grid 12) := box5091_15_gram3_run0Rows.map Grid.ofRows
private theorem box5091_15_gram3_run0_eq : (box5091_15_gram2_left.bind (run row5091Orientation.signs 6 0x3120327676b33260b3766072)) = box5091_15_gram3_run0 := by decide +kernel

private theorem box5091_15_gram3_run : box5091_15_gram2_left.bind (run row5091Orientation.signs 6 0x3120327676b33260b3766072) = box5091_15_gram3_run0 :=
  box5091_15_gram3_run0_eq

def box5091_15_gram3 : Tree 12 := .close 6 0x3120327676b33260b3766072
private theorem box5091_15_gram3_checked : box5091_15_gram3.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box5091_15_gram3_run (by decide +kernel)

private theorem box5091_15_gram4_run : box5091_15_gram2_right.bind (run row5091Orientation.signs 0 0x0) = box5091_15_gram2_right :=
  run_from_zero row5091Orientation.signs 0 box5091_15_gram2_right

private def box5091_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram2_right 0 0 5 6 (67391612614923) false).map Grid.toRows)
private def box5091_15_gram4_left : Option (Grid 12) := box5091_15_gram4_leftRows.map Grid.ofRows
private theorem box5091_15_gram4_left_eq : splitChild? row5091Orientation.signs box5091_15_gram2_right 0 0 5 6 (67391612614923) false = box5091_15_gram4_left := by decide +kernel

private def box5091_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram2_right 0 0 5 6 (67391612614923) true).map Grid.toRows)
private def box5091_15_gram4_right : Option (Grid 12) := box5091_15_gram4_rightRows.map Grid.ofRows
private theorem box5091_15_gram4_right_eq : splitChild? row5091Orientation.signs box5091_15_gram2_right 0 0 5 6 (67391612614923) true = box5091_15_gram4_right := by decide +kernel

private theorem box5091_15_gram5_run : box5091_15_gram4_left.bind (run row5091Orientation.signs 0 0x0) = box5091_15_gram4_left :=
  run_from_zero row5091Orientation.signs 0 box5091_15_gram4_left

private def box5091_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram4_left 0 0 6 7 (93502181968927) false).map Grid.toRows)
private def box5091_15_gram5_left : Option (Grid 12) := box5091_15_gram5_leftRows.map Grid.ofRows
private theorem box5091_15_gram5_left_eq : splitChild? row5091Orientation.signs box5091_15_gram4_left 0 0 6 7 (93502181968927) false = box5091_15_gram5_left := by decide +kernel

private def box5091_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram4_left 0 0 6 7 (93502181968927) true).map Grid.toRows)
private def box5091_15_gram5_right : Option (Grid 12) := box5091_15_gram5_rightRows.map Grid.ofRows
private theorem box5091_15_gram5_right_eq : splitChild? row5091Orientation.signs box5091_15_gram4_left 0 0 6 7 (93502181968927) true = box5091_15_gram5_right := by decide +kernel

private def box5091_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram5_left.bind (run row5091Orientation.signs 2 0x32b7b376))).map Grid.toRows)
private def box5091_15_gram6_run0 : Option (Grid 12) := box5091_15_gram6_run0Rows.map Grid.ofRows
private theorem box5091_15_gram6_run0_eq : (box5091_15_gram5_left.bind (run row5091Orientation.signs 2 0x32b7b376)) = box5091_15_gram6_run0 := by decide +kernel

private theorem box5091_15_gram6_run : box5091_15_gram5_left.bind (run row5091Orientation.signs 2 0x32b7b376) = box5091_15_gram6_run0 :=
  box5091_15_gram6_run0_eq

private def box5091_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram6_run0 0 0 5 6 (48633992284262) false).map Grid.toRows)
private def box5091_15_gram6_left : Option (Grid 12) := box5091_15_gram6_leftRows.map Grid.ofRows
private theorem box5091_15_gram6_left_eq : splitChild? row5091Orientation.signs box5091_15_gram6_run0 0 0 5 6 (48633992284262) false = box5091_15_gram6_left := by decide +kernel

private def box5091_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram6_run0 0 0 5 6 (48633992284262) true).map Grid.toRows)
private def box5091_15_gram6_right : Option (Grid 12) := box5091_15_gram6_rightRows.map Grid.ofRows
private theorem box5091_15_gram6_right_eq : splitChild? row5091Orientation.signs box5091_15_gram6_run0 0 0 5 6 (48633992284262) true = box5091_15_gram6_right := by decide +kernel

private def box5091_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram6_left.bind (run row5091Orientation.signs 4 0x3210213032102130))).map Grid.toRows)
private def box5091_15_gram7_run0 : Option (Grid 12) := box5091_15_gram7_run0Rows.map Grid.ofRows
private theorem box5091_15_gram7_run0_eq : (box5091_15_gram6_left.bind (run row5091Orientation.signs 4 0x3210213032102130)) = box5091_15_gram7_run0 := by decide +kernel

private theorem box5091_15_gram7_run : box5091_15_gram6_left.bind (run row5091Orientation.signs 4 0x3210213032102130) = box5091_15_gram7_run0 :=
  box5091_15_gram7_run0_eq

private def box5091_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram7_run0 0 0 6 7 (83544132236921) false).map Grid.toRows)
private def box5091_15_gram7_left : Option (Grid 12) := box5091_15_gram7_leftRows.map Grid.ofRows
private theorem box5091_15_gram7_left_eq : splitChild? row5091Orientation.signs box5091_15_gram7_run0 0 0 6 7 (83544132236921) false = box5091_15_gram7_left := by decide +kernel

private def box5091_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram7_run0 0 0 6 7 (83544132236921) true).map Grid.toRows)
private def box5091_15_gram7_right : Option (Grid 12) := box5091_15_gram7_rightRows.map Grid.ofRows
private theorem box5091_15_gram7_right_eq : splitChild? row5091Orientation.signs box5091_15_gram7_run0 0 0 6 7 (83544132236921) true = box5091_15_gram7_right := by decide +kernel

private def box5091_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram7_left.bind (run row5091Orientation.signs 7 0x32103276213032b7b376b2767263))).map Grid.toRows)
private def box5091_15_gram8_run0 : Option (Grid 12) := box5091_15_gram8_run0Rows.map Grid.ofRows
private theorem box5091_15_gram8_run0_eq : (box5091_15_gram7_left.bind (run row5091Orientation.signs 7 0x32103276213032b7b376b2767263)) = box5091_15_gram8_run0 := by decide +kernel

private theorem box5091_15_gram8_run : box5091_15_gram7_left.bind (run row5091Orientation.signs 7 0x32103276213032b7b376b2767263) = box5091_15_gram8_run0 :=
  box5091_15_gram8_run0_eq

def box5091_15_gram8 : Tree 12 := .close 7 0x32103276213032b7b376b2767263
private theorem box5091_15_gram8_checked : box5091_15_gram8.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box5091_15_gram8_run (by decide +kernel)

private def box5091_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram7_right.bind (run row5091Orientation.signs 5 0x31203276726332b7b376))).map Grid.toRows)
private def box5091_15_gram9_run0 : Option (Grid 12) := box5091_15_gram9_run0Rows.map Grid.ofRows
private theorem box5091_15_gram9_run0_eq : (box5091_15_gram7_right.bind (run row5091Orientation.signs 5 0x31203276726332b7b376)) = box5091_15_gram9_run0 := by decide +kernel

private theorem box5091_15_gram9_run : box5091_15_gram7_right.bind (run row5091Orientation.signs 5 0x31203276726332b7b376) = box5091_15_gram9_run0 :=
  box5091_15_gram9_run0_eq

def box5091_15_gram9 : Tree 12 := .close 5 0x31203276726332b7b376
private theorem box5091_15_gram9_checked : box5091_15_gram9.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box5091_15_gram9_run (by decide +kernel)

def box5091_15_gram7 : Tree 12 := .split 4 0x3210213032102130 6 7 (83544132236921) box5091_15_gram8 box5091_15_gram9
private theorem box5091_15_gram7_checked : box5091_15_gram7.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box5091_15_gram7_run box5091_15_gram7_left_eq box5091_15_gram7_right_eq box5091_15_gram8_checked box5091_15_gram9_checked

private def box5091_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram6_right.bind (run row5091Orientation.signs 8 0x657376535362321032b7537672652130))).map Grid.toRows)
private def box5091_15_gram10_run0 : Option (Grid 12) := box5091_15_gram10_run0Rows.map Grid.ofRows
private theorem box5091_15_gram10_run0_eq : (box5091_15_gram6_right.bind (run row5091Orientation.signs 8 0x657376535362321032b7537672652130)) = box5091_15_gram10_run0 := by decide +kernel

private theorem box5091_15_gram10_run : box5091_15_gram6_right.bind (run row5091Orientation.signs 8 0x657376535362321032b7537672652130) = box5091_15_gram10_run0 :=
  box5091_15_gram10_run0_eq

def box5091_15_gram10 : Tree 12 := .close 8 0x657376535362321032b7537672652130
private theorem box5091_15_gram10_checked : box5091_15_gram10.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box5091_15_gram10_run (by decide +kernel)

def box5091_15_gram6 : Tree 12 := .split 2 0x32b7b376 5 6 (48633992284262) box5091_15_gram7 box5091_15_gram10
private theorem box5091_15_gram6_checked : box5091_15_gram6.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box5091_15_gram6_run box5091_15_gram6_left_eq box5091_15_gram6_right_eq box5091_15_gram7_checked box5091_15_gram10_checked

private def box5091_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram5_right.bind (run row5091Orientation.signs 6 0x321021303210213032b7b376))).map Grid.toRows)
private def box5091_15_gram11_run0 : Option (Grid 12) := box5091_15_gram11_run0Rows.map Grid.ofRows
private theorem box5091_15_gram11_run0_eq : (box5091_15_gram5_right.bind (run row5091Orientation.signs 6 0x321021303210213032b7b376)) = box5091_15_gram11_run0 := by decide +kernel

private theorem box5091_15_gram11_run : box5091_15_gram5_right.bind (run row5091Orientation.signs 6 0x321021303210213032b7b376) = box5091_15_gram11_run0 :=
  box5091_15_gram11_run0_eq

private def box5091_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram11_run0 0 0 5 6 (48633992284262) false).map Grid.toRows)
private def box5091_15_gram11_left : Option (Grid 12) := box5091_15_gram11_leftRows.map Grid.ofRows
private theorem box5091_15_gram11_left_eq : splitChild? row5091Orientation.signs box5091_15_gram11_run0 0 0 5 6 (48633992284262) false = box5091_15_gram11_left := by decide +kernel

private def box5091_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram11_run0 0 0 5 6 (48633992284262) true).map Grid.toRows)
private def box5091_15_gram11_right : Option (Grid 12) := box5091_15_gram11_rightRows.map Grid.ofRows
private theorem box5091_15_gram11_right_eq : splitChild? row5091Orientation.signs box5091_15_gram11_run0 0 0 5 6 (48633992284262) true = box5091_15_gram11_right := by decide +kernel

private def box5091_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram11_left.bind (run row5091Orientation.signs 6 0xa26585a6a67593659265b563))).map Grid.toRows)
private def box5091_15_gram12_run0 : Option (Grid 12) := box5091_15_gram12_run0Rows.map Grid.ofRows
private theorem box5091_15_gram12_run0_eq : (box5091_15_gram11_left.bind (run row5091Orientation.signs 6 0xa26585a6a67593659265b563)) = box5091_15_gram12_run0 := by decide +kernel

private theorem box5091_15_gram12_run : box5091_15_gram11_left.bind (run row5091Orientation.signs 6 0xa26585a6a67593659265b563) = box5091_15_gram12_run0 :=
  box5091_15_gram12_run0_eq

private def box5091_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram12_run0 0 0 6 7 (103460231700933) false).map Grid.toRows)
private def box5091_15_gram12_left : Option (Grid 12) := box5091_15_gram12_leftRows.map Grid.ofRows
private theorem box5091_15_gram12_left_eq : splitChild? row5091Orientation.signs box5091_15_gram12_run0 0 0 6 7 (103460231700933) false = box5091_15_gram12_left := by decide +kernel

private def box5091_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram12_run0 0 0 6 7 (103460231700933) true).map Grid.toRows)
private def box5091_15_gram12_right : Option (Grid 12) := box5091_15_gram12_rightRows.map Grid.ofRows
private theorem box5091_15_gram12_right_eq : splitChild? row5091Orientation.signs box5091_15_gram12_run0 0 0 6 7 (103460231700933) true = box5091_15_gram12_right := by decide +kernel

private def box5091_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram12_left.bind (run row5091Orientation.signs 8 0x617271326132213032107263213032103276213032b7b376b276))).map Grid.toRows)
private def box5091_15_gram13_run0 : Option (Grid 12) := box5091_15_gram13_run0Rows.map Grid.ofRows
private theorem box5091_15_gram13_run0_eq : (box5091_15_gram12_left.bind (run row5091Orientation.signs 8 0x617271326132213032107263213032103276213032b7b376b276)) = box5091_15_gram13_run0 := by decide +kernel

private def box5091_15_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram13_run0.bind (run row5091Orientation.signs 5 0x61727132613221303210))).map Grid.toRows)
private def box5091_15_gram13_run8 : Option (Grid 12) := box5091_15_gram13_run8Rows.map Grid.ofRows
private theorem box5091_15_gram13_run8_eq : (box5091_15_gram13_run0.bind (run row5091Orientation.signs 5 0x61727132613221303210)) = box5091_15_gram13_run8 := by decide +kernel

private theorem box5091_15_gram13_run : box5091_15_gram12_left.bind (run row5091Orientation.signs 13 0x617271326132213032107263213032103276213032b7b376b276) = box5091_15_gram13_run8 :=
  run_from_eq row5091Orientation.signs 8 5 0x617271326132213032107263213032103276213032b7b376b276 box5091_15_gram13_run0_eq (box5091_15_gram13_run8_eq)

def box5091_15_gram13 : Tree 12 := .close 13 0x617271326132213032107263213032103276213032b7b376b276
private theorem box5091_15_gram13_checked : box5091_15_gram13.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box5091_15_gram13_run (by decide +kernel)

private def box5091_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram12_right.bind (run row5091Orientation.signs 8 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b5637263985392539153615381626152b832853251322130321093ba53b7a38783b632768765a365b5638253b83285322130321032b783b6b2868253b83285322130321053b732b783b6b276827672a5b563a253b83221305120321053b732b750b7a38787b6b276827672a5ba75b563b063a253b832213093b753b732b7a38785a6b876b5768576b376b2768276a6758765))).map Grid.toRows)
private def box5091_15_gram14_run0 : Option (Grid 12) := box5091_15_gram14_run0Rows.map Grid.ofRows
private theorem box5091_15_gram14_run0_eq : (box5091_15_gram12_right.bind (run row5091Orientation.signs 8 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b5637263985392539153615381626152b832853251322130321093ba53b7a38783b632768765a365b5638253b83285322130321032b783b6b2868253b83285322130321053b732b783b6b276827672a5b563a253b83221305120321053b732b750b7a38787b6b276827672a5ba75b563b063a253b832213093b753b732b7a38785a6b876b5768576b376b2768276a6758765)) = box5091_15_gram14_run0 := by decide +kernel

private def box5091_15_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram14_run0.bind (run row5091Orientation.signs 8 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b5637263985392539153615381626152b832853251322130321093ba53b7a38783b632768765a365b5638253b83285322130321032b783b6b2868253b83285322130321053b732b783b6b276827672a5b563a253b83221305120321053b732b750b7a38787b6b276827672a5ba75b563b063a253b832213093b753b732b7a38785a6))).map Grid.toRows)
private def box5091_15_gram14_run8 : Option (Grid 12) := box5091_15_gram14_run8Rows.map Grid.ofRows
private theorem box5091_15_gram14_run8_eq : (box5091_15_gram14_run0.bind (run row5091Orientation.signs 8 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b5637263985392539153615381626152b832853251322130321093ba53b7a38783b632768765a365b5638253b83285322130321032b783b6b2868253b83285322130321053b732b783b6b276827672a5b563a253b83221305120321053b732b750b7a38787b6b276827672a5ba75b563b063a253b832213093b753b732b7a38785a6)) = box5091_15_gram14_run8 := by decide +kernel

private def box5091_15_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram14_run8.bind (run row5091Orientation.signs 8 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b5637263985392539153615381626152b832853251322130321093ba53b7a38783b632768765a365b5638253b83285322130321032b783b6b2868253b83285322130321053b732b783b6b276827672a5b563a253b83221305120321053b732b750b7a38787b6b276827672a5ba75b563b063))).map Grid.toRows)
private def box5091_15_gram14_run16 : Option (Grid 12) := box5091_15_gram14_run16Rows.map Grid.ofRows
private theorem box5091_15_gram14_run16_eq : (box5091_15_gram14_run8.bind (run row5091Orientation.signs 8 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b5637263985392539153615381626152b832853251322130321093ba53b7a38783b632768765a365b5638253b83285322130321032b783b6b2868253b83285322130321053b732b783b6b276827672a5b563a253b83221305120321053b732b750b7a38787b6b276827672a5ba75b563b063)) = box5091_15_gram14_run16 := by decide +kernel

private def box5091_15_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram14_run16.bind (run row5091Orientation.signs 8 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b5637263985392539153615381626152b832853251322130321093ba53b7a38783b632768765a365b5638253b83285322130321032b783b6b2868253b83285322130321053b732b783b6b276827672a5b563a253b83221305120321053b732b750b7))).map Grid.toRows)
private def box5091_15_gram14_run24 : Option (Grid 12) := box5091_15_gram14_run24Rows.map Grid.ofRows
private theorem box5091_15_gram14_run24_eq : (box5091_15_gram14_run16.bind (run row5091Orientation.signs 8 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b5637263985392539153615381626152b832853251322130321093ba53b7a38783b632768765a365b5638253b83285322130321032b783b6b2868253b83285322130321053b732b783b6b276827672a5b563a253b83221305120321053b732b750b7)) = box5091_15_gram14_run24 := by decide +kernel

private def box5091_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram14_run24.bind (run row5091Orientation.signs 8 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b5637263985392539153615381626152b832853251322130321093ba53b7a38783b632768765a365b5638253b83285322130321032b783b6b2868253b83285322130321053b732b783b6b276827672a5b563))).map Grid.toRows)
private def box5091_15_gram14_run32 : Option (Grid 12) := box5091_15_gram14_run32Rows.map Grid.ofRows
private theorem box5091_15_gram14_run32_eq : (box5091_15_gram14_run24.bind (run row5091Orientation.signs 8 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b5637263985392539153615381626152b832853251322130321093ba53b7a38783b632768765a365b5638253b83285322130321032b783b6b2868253b83285322130321053b732b783b6b276827672a5b563)) = box5091_15_gram14_run32 := by decide +kernel

private def box5091_15_gram14_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram14_run32.bind (run row5091Orientation.signs 8 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b5637263985392539153615381626152b832853251322130321093ba53b7a38783b632768765a365b5638253b83285322130321032b783b6b2868253b83285322130))).map Grid.toRows)
private def box5091_15_gram14_run40 : Option (Grid 12) := box5091_15_gram14_run40Rows.map Grid.ofRows
private theorem box5091_15_gram14_run40_eq : (box5091_15_gram14_run32.bind (run row5091Orientation.signs 8 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b5637263985392539153615381626152b832853251322130321093ba53b7a38783b632768765a365b5638253b83285322130321032b783b6b2868253b83285322130)) = box5091_15_gram14_run40 := by decide +kernel

private def box5091_15_gram14_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram14_run40.bind (run row5091Orientation.signs 8 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b5637263985392539153615381626152b832853251322130321093ba53b7a38783b632768765a365b5638253b83285322130))).map Grid.toRows)
private def box5091_15_gram14_run48 : Option (Grid 12) := box5091_15_gram14_run48Rows.map Grid.ofRows
private theorem box5091_15_gram14_run48_eq : (box5091_15_gram14_run40.bind (run row5091Orientation.signs 8 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b5637263985392539153615381626152b832853251322130321093ba53b7a38783b632768765a365b5638253b83285322130)) = box5091_15_gram14_run48 := by decide +kernel

private def box5091_15_gram14_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram14_run48.bind (run row5091Orientation.signs 8 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b5637263985392539153615381626152b832853251322130321093ba53b7a38783b6))).map Grid.toRows)
private def box5091_15_gram14_run56 : Option (Grid 12) := box5091_15_gram14_run56Rows.map Grid.ofRows
private theorem box5091_15_gram14_run56_eq : (box5091_15_gram14_run48.bind (run row5091Orientation.signs 8 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b5637263985392539153615381626152b832853251322130321093ba53b7a38783b6)) = box5091_15_gram14_run56 := by decide +kernel

private def box5091_15_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram14_run56.bind (run row5091Orientation.signs 8 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b5637263985392539153615381626152b832))).map Grid.toRows)
private def box5091_15_gram14_run64 : Option (Grid 12) := box5091_15_gram14_run64Rows.map Grid.ofRows
private theorem box5091_15_gram14_run64_eq : (box5091_15_gram14_run56.bind (run row5091Orientation.signs 8 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b5637263985392539153615381626152b832)) = box5091_15_gram14_run64 := by decide +kernel

private def box5091_15_gram14_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram14_run64.bind (run row5091Orientation.signs 8 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b563))).map Grid.toRows)
private def box5091_15_gram14_run72 : Option (Grid 12) := box5091_15_gram14_run72Rows.map Grid.ofRows
private theorem box5091_15_gram14_run72_eq : (box5091_15_gram14_run64.bind (run row5091Orientation.signs 8 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b563)) = box5091_15_gram14_run72 := by decide +kernel

private def box5091_15_gram14_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram14_run72.bind (run row5091Orientation.signs 8 0x71b6b1959184b17361735163985381626152853271325132))).map Grid.toRows)
private def box5091_15_gram14_run80 : Option (Grid 12) := box5091_15_gram14_run80Rows.map Grid.ofRows
private theorem box5091_15_gram14_run80_eq : (box5091_15_gram14_run72.bind (run row5091Orientation.signs 8 0x71b6b1959184b17361735163985381626152853271325132)) = box5091_15_gram14_run80 := by decide +kernel

private def box5091_15_gram14_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram14_run80.bind (run row5091Orientation.signs 4 0x71b6b1959184b173))).map Grid.toRows)
private def box5091_15_gram14_run88 : Option (Grid 12) := box5091_15_gram14_run88Rows.map Grid.ofRows
private theorem box5091_15_gram14_run88_eq : (box5091_15_gram14_run80.bind (run row5091Orientation.signs 4 0x71b6b1959184b173)) = box5091_15_gram14_run88 := by decide +kernel

private theorem box5091_15_gram14_run : box5091_15_gram12_right.bind (run row5091Orientation.signs 92 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b5637263985392539153615381626152b832853251322130321093ba53b7a38783b632768765a365b5638253b83285322130321032b783b6b2868253b83285322130321053b732b783b6b276827672a5b563a253b83221305120321053b732b750b7a38787b6b276827672a5ba75b563b063a253b832213093b753b732b7a38785a6b876b5768576b376b2768276a6758765) = box5091_15_gram14_run88 :=
  run_from_eq row5091Orientation.signs 8 84 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b5637263985392539153615381626152b832853251322130321093ba53b7a38783b632768765a365b5638253b83285322130321032b783b6b2868253b83285322130321053b732b783b6b276827672a5b563a253b83221305120321053b732b750b7a38787b6b276827672a5ba75b563b063a253b832213093b753b732b7a38785a6b876b5768576b376b2768276a6758765 box5091_15_gram14_run0_eq (run_from_eq row5091Orientation.signs 8 76 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b5637263985392539153615381626152b832853251322130321093ba53b7a38783b632768765a365b5638253b83285322130321032b783b6b2868253b83285322130321053b732b783b6b276827672a5b563a253b83221305120321053b732b750b7a38787b6b276827672a5ba75b563b063a253b832213093b753b732b7a38785a6 box5091_15_gram14_run8_eq (run_from_eq row5091Orientation.signs 8 68 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b5637263985392539153615381626152b832853251322130321093ba53b7a38783b632768765a365b5638253b83285322130321032b783b6b2868253b83285322130321053b732b783b6b276827672a5b563a253b83221305120321053b732b750b7a38787b6b276827672a5ba75b563b063 box5091_15_gram14_run16_eq (run_from_eq row5091Orientation.signs 8 60 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b5637263985392539153615381626152b832853251322130321093ba53b7a38783b632768765a365b5638253b83285322130321032b783b6b2868253b83285322130321053b732b783b6b276827672a5b563a253b83221305120321053b732b750b7 box5091_15_gram14_run24_eq (run_from_eq row5091Orientation.signs 8 52 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b5637263985392539153615381626152b832853251322130321093ba53b7a38783b632768765a365b5638253b83285322130321032b783b6b2868253b83285322130321053b732b783b6b276827672a5b563 box5091_15_gram14_run32_eq (run_from_eq row5091Orientation.signs 8 44 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b5637263985392539153615381626152b832853251322130321093ba53b7a38783b632768765a365b5638253b83285322130321032b783b6b2868253b83285322130 box5091_15_gram14_run40_eq (run_from_eq row5091Orientation.signs 8 36 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b5637263985392539153615381626152b832853251322130321093ba53b7a38783b632768765a365b5638253b83285322130 box5091_15_gram14_run48_eq (run_from_eq row5091Orientation.signs 8 28 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b5637263985392539153615381626152b832853251322130321093ba53b7a38783b6 box5091_15_gram14_run56_eq (run_from_eq row5091Orientation.signs 8 20 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b5637263985392539153615381626152b832 box5091_15_gram14_run64_eq (run_from_eq row5091Orientation.signs 8 12 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b563 box5091_15_gram14_run72_eq (run_from_eq row5091Orientation.signs 8 4 0x71b6b1959184b17361735163985381626152853271325132 box5091_15_gram14_run80_eq (box5091_15_gram14_run88_eq)))))))))))

def box5091_15_gram14 : Tree 12 := .close 92 0x71b6b1959184b1736173516398538162615285327132513293212130321053b783b682769184b5637263985392539153615381626152b832853251322130321093ba53b7a38783b632768765a365b5638253b83285322130321032b783b6b2868253b83285322130321053b732b783b6b276827672a5b563a253b83221305120321053b732b750b7a38787b6b276827672a5ba75b563b063a253b832213093b753b732b7a38785a6b876b5768576b376b2768276a6758765
private theorem box5091_15_gram14_checked : box5091_15_gram14.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box5091_15_gram14_run (by decide +kernel)

def box5091_15_gram12 : Tree 12 := .split 6 0xa26585a6a67593659265b563 6 7 (103460231700933) box5091_15_gram13 box5091_15_gram14
private theorem box5091_15_gram12_checked : box5091_15_gram12.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box5091_15_gram12_run box5091_15_gram12_left_eq box5091_15_gram12_right_eq box5091_15_gram13_checked box5091_15_gram14_checked

private def box5091_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram11_right.bind (run row5091Orientation.signs 6 0x3210213032b772a5a265a675))).map Grid.toRows)
private def box5091_15_gram15_run0 : Option (Grid 12) := box5091_15_gram15_run0Rows.map Grid.ofRows
private theorem box5091_15_gram15_run0_eq : (box5091_15_gram11_right.bind (run row5091Orientation.signs 6 0x3210213032b772a5a265a675)) = box5091_15_gram15_run0 := by decide +kernel

private theorem box5091_15_gram15_run : box5091_15_gram11_right.bind (run row5091Orientation.signs 6 0x3210213032b772a5a265a675) = box5091_15_gram15_run0 :=
  box5091_15_gram15_run0_eq

private def box5091_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram15_run0 0 0 6 7 (103460231700933) false).map Grid.toRows)
private def box5091_15_gram15_left : Option (Grid 12) := box5091_15_gram15_leftRows.map Grid.ofRows
private theorem box5091_15_gram15_left_eq : splitChild? row5091Orientation.signs box5091_15_gram15_run0 0 0 6 7 (103460231700933) false = box5091_15_gram15_left := by decide +kernel

private def box5091_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram15_run0 0 0 6 7 (103460231700933) true).map Grid.toRows)
private def box5091_15_gram15_right : Option (Grid 12) := box5091_15_gram15_rightRows.map Grid.ofRows
private theorem box5091_15_gram15_right_eq : splitChild? row5091Orientation.signs box5091_15_gram15_run0 0 0 6 7 (103460231700933) true = box5091_15_gram15_right := by decide +kernel

private def box5091_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram15_left.bind (run row5091Orientation.signs 2 0x32767265))).map Grid.toRows)
private def box5091_15_gram16_run0 : Option (Grid 12) := box5091_15_gram16_run0Rows.map Grid.ofRows
private theorem box5091_15_gram16_run0_eq : (box5091_15_gram15_left.bind (run row5091Orientation.signs 2 0x32767265)) = box5091_15_gram16_run0 := by decide +kernel

private theorem box5091_15_gram16_run : box5091_15_gram15_left.bind (run row5091Orientation.signs 2 0x32767265) = box5091_15_gram16_run0 :=
  box5091_15_gram16_run0_eq

def box5091_15_gram16 : Tree 12 := .close 2 0x32767265
private theorem box5091_15_gram16_checked : box5091_15_gram16.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box5091_15_gram16_run (by decide +kernel)

private def box5091_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram15_right.bind (run row5091Orientation.signs 7 0x32656573536232b7b3765376b276))).map Grid.toRows)
private def box5091_15_gram17_run0 : Option (Grid 12) := box5091_15_gram17_run0Rows.map Grid.ofRows
private theorem box5091_15_gram17_run0_eq : (box5091_15_gram15_right.bind (run row5091Orientation.signs 7 0x32656573536232b7b3765376b276)) = box5091_15_gram17_run0 := by decide +kernel

private theorem box5091_15_gram17_run : box5091_15_gram15_right.bind (run row5091Orientation.signs 7 0x32656573536232b7b3765376b276) = box5091_15_gram17_run0 :=
  box5091_15_gram17_run0_eq

def box5091_15_gram17 : Tree 12 := .close 7 0x32656573536232b7b3765376b276
private theorem box5091_15_gram17_checked : box5091_15_gram17.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box5091_15_gram17_run (by decide +kernel)

def box5091_15_gram15 : Tree 12 := .split 6 0x3210213032b772a5a265a675 6 7 (103460231700933) box5091_15_gram16 box5091_15_gram17
private theorem box5091_15_gram15_checked : box5091_15_gram15.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box5091_15_gram15_run box5091_15_gram15_left_eq box5091_15_gram15_right_eq box5091_15_gram16_checked box5091_15_gram17_checked

def box5091_15_gram11 : Tree 12 := .split 6 0x321021303210213032b7b376 5 6 (48633992284262) box5091_15_gram12 box5091_15_gram15
private theorem box5091_15_gram11_checked : box5091_15_gram11.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box5091_15_gram11_run box5091_15_gram11_left_eq box5091_15_gram11_right_eq box5091_15_gram12_checked box5091_15_gram15_checked

def box5091_15_gram5 : Tree 12 := .split 0 0x0 6 7 (93502181968927) box5091_15_gram6 box5091_15_gram11
private theorem box5091_15_gram5_checked : box5091_15_gram5.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box5091_15_gram5_run box5091_15_gram5_left_eq box5091_15_gram5_right_eq box5091_15_gram6_checked box5091_15_gram11_checked

private def box5091_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram4_right.bind (run row5091Orientation.signs 2 0x42515162))).map Grid.toRows)
private def box5091_15_gram18_run0 : Option (Grid 12) := box5091_15_gram18_run0Rows.map Grid.ofRows
private theorem box5091_15_gram18_run0_eq : (box5091_15_gram4_right.bind (run row5091Orientation.signs 2 0x42515162)) = box5091_15_gram18_run0 := by decide +kernel

private theorem box5091_15_gram18_run : box5091_15_gram4_right.bind (run row5091Orientation.signs 2 0x42515162) = box5091_15_gram18_run0 :=
  box5091_15_gram18_run0_eq

private def box5091_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram18_run0 0 0 6 7 (93502181968927) false).map Grid.toRows)
private def box5091_15_gram18_left : Option (Grid 12) := box5091_15_gram18_leftRows.map Grid.ofRows
private theorem box5091_15_gram18_left_eq : splitChild? row5091Orientation.signs box5091_15_gram18_run0 0 0 6 7 (93502181968927) false = box5091_15_gram18_left := by decide +kernel

private def box5091_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram18_run0 0 0 6 7 (93502181968927) true).map Grid.toRows)
private def box5091_15_gram18_right : Option (Grid 12) := box5091_15_gram18_rightRows.map Grid.ofRows
private theorem box5091_15_gram18_right_eq : splitChild? row5091Orientation.signs box5091_15_gram18_run0 0 0 6 7 (93502181968927) true = box5091_15_gram18_right := by decide +kernel

private def box5091_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram18_left.bind (run row5091Orientation.signs 8 0xb3a5a375b5735341432142103210a3875162213032b7b576b376))).map Grid.toRows)
private def box5091_15_gram19_run0 : Option (Grid 12) := box5091_15_gram19_run0Rows.map Grid.ofRows
private theorem box5091_15_gram19_run0_eq : (box5091_15_gram18_left.bind (run row5091Orientation.signs 8 0xb3a5a375b5735341432142103210a3875162213032b7b576b376)) = box5091_15_gram19_run0 := by decide +kernel

private def box5091_15_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram19_run0.bind (run row5091Orientation.signs 5 0xb3a5a375b57353414321))).map Grid.toRows)
private def box5091_15_gram19_run8 : Option (Grid 12) := box5091_15_gram19_run8Rows.map Grid.ofRows
private theorem box5091_15_gram19_run8_eq : (box5091_15_gram19_run0.bind (run row5091Orientation.signs 5 0xb3a5a375b57353414321)) = box5091_15_gram19_run8 := by decide +kernel

private theorem box5091_15_gram19_run : box5091_15_gram18_left.bind (run row5091Orientation.signs 13 0xb3a5a375b5735341432142103210a3875162213032b7b576b376) = box5091_15_gram19_run8 :=
  run_from_eq row5091Orientation.signs 8 5 0xb3a5a375b5735341432142103210a3875162213032b7b576b376 box5091_15_gram19_run0_eq (box5091_15_gram19_run8_eq)

def box5091_15_gram19 : Tree 12 := .close 13 0xb3a5a375b5735341432142103210a3875162213032b7b576b376
private theorem box5091_15_gram19_checked : box5091_15_gram19.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box5091_15_gram19_run (by decide +kernel)

private def box5091_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram18_right.bind (run row5091Orientation.signs 8 0x53414321513021304210321032ba53a750a7a375a075a0737063a3b2a0625062603253414031432121303210a38787a5a26551624261213032b785a78576b376a6758762))).map Grid.toRows)
private def box5091_15_gram20_run0 : Option (Grid 12) := box5091_15_gram20_run0Rows.map Grid.ofRows
private theorem box5091_15_gram20_run0_eq : (box5091_15_gram18_right.bind (run row5091Orientation.signs 8 0x53414321513021304210321032ba53a750a7a375a075a0737063a3b2a0625062603253414031432121303210a38787a5a26551624261213032b785a78576b376a6758762)) = box5091_15_gram20_run0 := by decide +kernel

private def box5091_15_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram20_run0.bind (run row5091Orientation.signs 8 0x53414321513021304210321032ba53a750a7a375a075a0737063a3b2a0625062603253414031432121303210a38787a5a2655162))).map Grid.toRows)
private def box5091_15_gram20_run8 : Option (Grid 12) := box5091_15_gram20_run8Rows.map Grid.ofRows
private theorem box5091_15_gram20_run8_eq : (box5091_15_gram20_run0.bind (run row5091Orientation.signs 8 0x53414321513021304210321032ba53a750a7a375a075a0737063a3b2a0625062603253414031432121303210a38787a5a2655162)) = box5091_15_gram20_run8 := by decide +kernel

private def box5091_15_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram20_run8.bind (run row5091Orientation.signs 8 0x53414321513021304210321032ba53a750a7a375a075a0737063a3b2a062506260325341))).map Grid.toRows)
private def box5091_15_gram20_run16 : Option (Grid 12) := box5091_15_gram20_run16Rows.map Grid.ofRows
private theorem box5091_15_gram20_run16_eq : (box5091_15_gram20_run8.bind (run row5091Orientation.signs 8 0x53414321513021304210321032ba53a750a7a375a075a0737063a3b2a062506260325341)) = box5091_15_gram20_run16 := by decide +kernel

private def box5091_15_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram20_run16.bind (run row5091Orientation.signs 8 0x53414321513021304210321032ba53a750a7a375))).map Grid.toRows)
private def box5091_15_gram20_run24 : Option (Grid 12) := box5091_15_gram20_run24Rows.map Grid.ofRows
private theorem box5091_15_gram20_run24_eq : (box5091_15_gram20_run16.bind (run row5091Orientation.signs 8 0x53414321513021304210321032ba53a750a7a375)) = box5091_15_gram20_run24 := by decide +kernel

private def box5091_15_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram20_run24.bind (run row5091Orientation.signs 2 0x53414321))).map Grid.toRows)
private def box5091_15_gram20_run32 : Option (Grid 12) := box5091_15_gram20_run32Rows.map Grid.ofRows
private theorem box5091_15_gram20_run32_eq : (box5091_15_gram20_run24.bind (run row5091Orientation.signs 2 0x53414321)) = box5091_15_gram20_run32 := by decide +kernel

private theorem box5091_15_gram20_run : box5091_15_gram18_right.bind (run row5091Orientation.signs 34 0x53414321513021304210321032ba53a750a7a375a075a0737063a3b2a0625062603253414031432121303210a38787a5a26551624261213032b785a78576b376a6758762) = box5091_15_gram20_run32 :=
  run_from_eq row5091Orientation.signs 8 26 0x53414321513021304210321032ba53a750a7a375a075a0737063a3b2a0625062603253414031432121303210a38787a5a26551624261213032b785a78576b376a6758762 box5091_15_gram20_run0_eq (run_from_eq row5091Orientation.signs 8 18 0x53414321513021304210321032ba53a750a7a375a075a0737063a3b2a0625062603253414031432121303210a38787a5a2655162 box5091_15_gram20_run8_eq (run_from_eq row5091Orientation.signs 8 10 0x53414321513021304210321032ba53a750a7a375a075a0737063a3b2a062506260325341 box5091_15_gram20_run16_eq (run_from_eq row5091Orientation.signs 8 2 0x53414321513021304210321032ba53a750a7a375 box5091_15_gram20_run24_eq (box5091_15_gram20_run32_eq))))

def box5091_15_gram20 : Tree 12 := .close 34 0x53414321513021304210321032ba53a750a7a375a075a0737063a3b2a0625062603253414031432121303210a38787a5a26551624261213032b785a78576b376a6758762
private theorem box5091_15_gram20_checked : box5091_15_gram20.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box5091_15_gram20_run (by decide +kernel)

def box5091_15_gram18 : Tree 12 := .split 2 0x42515162 6 7 (93502181968927) box5091_15_gram19 box5091_15_gram20
private theorem box5091_15_gram18_checked : box5091_15_gram18.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box5091_15_gram18_run box5091_15_gram18_left_eq box5091_15_gram18_right_eq box5091_15_gram19_checked box5091_15_gram20_checked

def box5091_15_gram4 : Tree 12 := .split 0 0x0 5 6 (67391612614923) box5091_15_gram5 box5091_15_gram18
private theorem box5091_15_gram4_checked : box5091_15_gram4.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box5091_15_gram4_run box5091_15_gram4_left_eq box5091_15_gram4_right_eq box5091_15_gram5_checked box5091_15_gram18_checked

def box5091_15_gram2 : Tree 12 := .split 0 0x0 6 7 (73586082504915) box5091_15_gram3 box5091_15_gram4
private theorem box5091_15_gram2_checked : box5091_15_gram2.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box5091_15_gram2_run box5091_15_gram2_left_eq box5091_15_gram2_right_eq box5091_15_gram3_checked box5091_15_gram4_checked

private def box5091_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram1_right.bind (run row5091Orientation.signs 6 0x504140314350541051625062))).map Grid.toRows)
private def box5091_15_gram21_run0 : Option (Grid 12) := box5091_15_gram21_run0Rows.map Grid.ofRows
private theorem box5091_15_gram21_run0_eq : (box5091_15_gram1_right.bind (run row5091Orientation.signs 6 0x504140314350541051625062)) = box5091_15_gram21_run0 := by decide +kernel

private theorem box5091_15_gram21_run : box5091_15_gram1_right.bind (run row5091Orientation.signs 6 0x504140314350541051625062) = box5091_15_gram21_run0 :=
  box5091_15_gram21_run0_eq

def box5091_15_gram21 : Tree 12 := .close 6 0x504140314350541051625062
private theorem box5091_15_gram21_checked : box5091_15_gram21.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box5091_15_gram21_run (by decide +kernel)

def box5091_15_gram1 : Tree 12 := .split 19 0x6032321021303210326121303210326121303210326121303210326121303210326121303210 5 6 (104906853276244) box5091_15_gram2 box5091_15_gram21
private theorem box5091_15_gram1_checked : box5091_15_gram1.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box5091_15_gram1_run box5091_15_gram1_left_eq box5091_15_gram1_right_eq box5091_15_gram2_checked box5091_15_gram21_checked

private def box5091_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram0_right.bind (run row5091Orientation.signs 8 0x3210706360322130321032612130321032612130321032612130321032612130321085a7857676a565728762326121303210))).map Grid.toRows)
private def box5091_15_gram22_run0 : Option (Grid 12) := box5091_15_gram22_run0Rows.map Grid.ofRows
private theorem box5091_15_gram22_run0_eq : (box5091_15_gram0_right.bind (run row5091Orientation.signs 8 0x3210706360322130321032612130321032612130321032612130321032612130321085a7857676a565728762326121303210)) = box5091_15_gram22_run0 := by decide +kernel

private def box5091_15_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram22_run0.bind (run row5091Orientation.signs 8 0x32107063603221303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5091_15_gram22_run8 : Option (Grid 12) := box5091_15_gram22_run8Rows.map Grid.ofRows
private theorem box5091_15_gram22_run8_eq : (box5091_15_gram22_run0.bind (run row5091Orientation.signs 8 0x32107063603221303210326121303210326121303210326121303210326121303210)) = box5091_15_gram22_run8 := by decide +kernel

private def box5091_15_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram22_run8.bind (run row5091Orientation.signs 8 0x321070636032213032103261213032103261))).map Grid.toRows)
private def box5091_15_gram22_run16 : Option (Grid 12) := box5091_15_gram22_run16Rows.map Grid.ofRows
private theorem box5091_15_gram22_run16_eq : (box5091_15_gram22_run8.bind (run row5091Orientation.signs 8 0x321070636032213032103261213032103261)) = box5091_15_gram22_run16 := by decide +kernel

private def box5091_15_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram22_run16.bind (run row5091Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5091_15_gram22_run24 : Option (Grid 12) := box5091_15_gram22_run24Rows.map Grid.ofRows
private theorem box5091_15_gram22_run24_eq : (box5091_15_gram22_run16.bind (run row5091Orientation.signs 1 0x3210)) = box5091_15_gram22_run24 := by decide +kernel

private theorem box5091_15_gram22_run : box5091_15_gram0_right.bind (run row5091Orientation.signs 25 0x3210706360322130321032612130321032612130321032612130321032612130321085a7857676a565728762326121303210) = box5091_15_gram22_run24 :=
  run_from_eq row5091Orientation.signs 8 17 0x3210706360322130321032612130321032612130321032612130321032612130321085a7857676a565728762326121303210 box5091_15_gram22_run0_eq (run_from_eq row5091Orientation.signs 8 9 0x32107063603221303210326121303210326121303210326121303210326121303210 box5091_15_gram22_run8_eq (run_from_eq row5091Orientation.signs 8 1 0x321070636032213032103261213032103261 box5091_15_gram22_run16_eq (box5091_15_gram22_run24_eq)))

private def box5091_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram22_run24 0 0 5 6 (81144766225647) false).map Grid.toRows)
private def box5091_15_gram22_left : Option (Grid 12) := box5091_15_gram22_leftRows.map Grid.ofRows
private theorem box5091_15_gram22_left_eq : splitChild? row5091Orientation.signs box5091_15_gram22_run24 0 0 5 6 (81144766225647) false = box5091_15_gram22_left := by decide +kernel

private def box5091_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram22_run24 0 0 5 6 (81144766225647) true).map Grid.toRows)
private def box5091_15_gram22_right : Option (Grid 12) := box5091_15_gram22_rightRows.map Grid.ofRows
private theorem box5091_15_gram22_right_eq : splitChild? row5091Orientation.signs box5091_15_gram22_run24 0 0 5 6 (81144766225647) true = box5091_15_gram22_right := by decide +kernel

private def box5091_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram22_left.bind (run row5091Orientation.signs 3 0x827676a5a675))).map Grid.toRows)
private def box5091_15_gram23_run0 : Option (Grid 12) := box5091_15_gram23_run0Rows.map Grid.ofRows
private theorem box5091_15_gram23_run0_eq : (box5091_15_gram22_left.bind (run row5091Orientation.signs 3 0x827676a5a675)) = box5091_15_gram23_run0 := by decide +kernel

private theorem box5091_15_gram23_run : box5091_15_gram22_left.bind (run row5091Orientation.signs 3 0x827676a5a675) = box5091_15_gram23_run0 :=
  box5091_15_gram23_run0_eq

private def box5091_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram23_run0 0 0 5 6 (55510569089624) false).map Grid.toRows)
private def box5091_15_gram23_left : Option (Grid 12) := box5091_15_gram23_leftRows.map Grid.ofRows
private theorem box5091_15_gram23_left_eq : splitChild? row5091Orientation.signs box5091_15_gram23_run0 0 0 5 6 (55510569089624) false = box5091_15_gram23_left := by decide +kernel

private def box5091_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram23_run0 0 0 5 6 (55510569089624) true).map Grid.toRows)
private def box5091_15_gram23_right : Option (Grid 12) := box5091_15_gram23_rightRows.map Grid.ofRows
private theorem box5091_15_gram23_right_eq : splitChild? row5091Orientation.signs box5091_15_gram23_run0 0 0 5 6 (55510569089624) true = box5091_15_gram23_right := by decide +kernel

private def box5091_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram23_left.bind (run row5091Orientation.signs 1 0x76a5))).map Grid.toRows)
private def box5091_15_gram24_run0 : Option (Grid 12) := box5091_15_gram24_run0Rows.map Grid.ofRows
private theorem box5091_15_gram24_run0_eq : (box5091_15_gram23_left.bind (run row5091Orientation.signs 1 0x76a5)) = box5091_15_gram24_run0 := by decide +kernel

private theorem box5091_15_gram24_run : box5091_15_gram23_left.bind (run row5091Orientation.signs 1 0x76a5) = box5091_15_gram24_run0 :=
  box5091_15_gram24_run0_eq

private def box5091_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram24_run0 0 0 6 7 (133259004511588) false).map Grid.toRows)
private def box5091_15_gram24_left : Option (Grid 12) := box5091_15_gram24_leftRows.map Grid.ofRows
private theorem box5091_15_gram24_left_eq : splitChild? row5091Orientation.signs box5091_15_gram24_run0 0 0 6 7 (133259004511588) false = box5091_15_gram24_left := by decide +kernel

private def box5091_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram24_run0 0 0 6 7 (133259004511588) true).map Grid.toRows)
private def box5091_15_gram24_right : Option (Grid 12) := box5091_15_gram24_rightRows.map Grid.ofRows
private theorem box5091_15_gram24_right_eq : splitChild? row5091Orientation.signs box5091_15_gram24_run0 0 0 6 7 (133259004511588) true = box5091_15_gram24_right := by decide +kernel

private def box5091_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram24_left.bind (run row5091Orientation.signs 7 0xb5a3a38787b6b173b832b876b376))).map Grid.toRows)
private def box5091_15_gram25_run0 : Option (Grid 12) := box5091_15_gram25_run0Rows.map Grid.ofRows
private theorem box5091_15_gram25_run0_eq : (box5091_15_gram24_left.bind (run row5091Orientation.signs 7 0xb5a3a38787b6b173b832b876b376)) = box5091_15_gram25_run0 := by decide +kernel

private theorem box5091_15_gram25_run : box5091_15_gram24_left.bind (run row5091Orientation.signs 7 0xb5a3a38787b6b173b832b876b376) = box5091_15_gram25_run0 :=
  box5091_15_gram25_run0_eq

private def box5091_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram25_run0 0 0 5 6 (42693470521613) false).map Grid.toRows)
private def box5091_15_gram25_left : Option (Grid 12) := box5091_15_gram25_leftRows.map Grid.ofRows
private theorem box5091_15_gram25_left_eq : splitChild? row5091Orientation.signs box5091_15_gram25_run0 0 0 5 6 (42693470521613) false = box5091_15_gram25_left := by decide +kernel

private def box5091_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram25_run0 0 0 5 6 (42693470521613) true).map Grid.toRows)
private def box5091_15_gram25_right : Option (Grid 12) := box5091_15_gram25_rightRows.map Grid.ofRows
private theorem box5091_15_gram25_right_eq : splitChild? row5091Orientation.signs box5091_15_gram25_run0 0 0 5 6 (42693470521613) true = box5091_15_gram25_right := by decide +kernel

private def box5091_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram25_left.bind (run row5091Orientation.signs 8 0x32a581438162438121303210a38787b683b6827672a5a253b83221303210a38787b6b28682768162b8322130321090522130a365a2653265506353b7b576a67574659365))).map Grid.toRows)
private def box5091_15_gram26_run0 : Option (Grid 12) := box5091_15_gram26_run0Rows.map Grid.ofRows
private theorem box5091_15_gram26_run0_eq : (box5091_15_gram25_left.bind (run row5091Orientation.signs 8 0x32a581438162438121303210a38787b683b6827672a5a253b83221303210a38787b6b28682768162b8322130321090522130a365a2653265506353b7b576a67574659365)) = box5091_15_gram26_run0 := by decide +kernel

private def box5091_15_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram26_run0.bind (run row5091Orientation.signs 8 0x32a581438162438121303210a38787b683b6827672a5a253b83221303210a38787b6b28682768162b8322130321090522130a365))).map Grid.toRows)
private def box5091_15_gram26_run8 : Option (Grid 12) := box5091_15_gram26_run8Rows.map Grid.ofRows
private theorem box5091_15_gram26_run8_eq : (box5091_15_gram26_run0.bind (run row5091Orientation.signs 8 0x32a581438162438121303210a38787b683b6827672a5a253b83221303210a38787b6b28682768162b8322130321090522130a365)) = box5091_15_gram26_run8 := by decide +kernel

private def box5091_15_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram26_run8.bind (run row5091Orientation.signs 8 0x32a581438162438121303210a38787b683b6827672a5a253b83221303210a38787b6b286))).map Grid.toRows)
private def box5091_15_gram26_run16 : Option (Grid 12) := box5091_15_gram26_run16Rows.map Grid.ofRows
private theorem box5091_15_gram26_run16_eq : (box5091_15_gram26_run8.bind (run row5091Orientation.signs 8 0x32a581438162438121303210a38787b683b6827672a5a253b83221303210a38787b6b286)) = box5091_15_gram26_run16 := by decide +kernel

private def box5091_15_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram26_run16.bind (run row5091Orientation.signs 8 0x32a581438162438121303210a38787b683b68276))).map Grid.toRows)
private def box5091_15_gram26_run24 : Option (Grid 12) := box5091_15_gram26_run24Rows.map Grid.ofRows
private theorem box5091_15_gram26_run24_eq : (box5091_15_gram26_run16.bind (run row5091Orientation.signs 8 0x32a581438162438121303210a38787b683b68276)) = box5091_15_gram26_run24 := by decide +kernel

private def box5091_15_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram26_run24.bind (run row5091Orientation.signs 2 0x32a58143))).map Grid.toRows)
private def box5091_15_gram26_run32 : Option (Grid 12) := box5091_15_gram26_run32Rows.map Grid.ofRows
private theorem box5091_15_gram26_run32_eq : (box5091_15_gram26_run24.bind (run row5091Orientation.signs 2 0x32a58143)) = box5091_15_gram26_run32 := by decide +kernel

private theorem box5091_15_gram26_run : box5091_15_gram25_left.bind (run row5091Orientation.signs 34 0x32a581438162438121303210a38787b683b6827672a5a253b83221303210a38787b6b28682768162b8322130321090522130a365a2653265506353b7b576a67574659365) = box5091_15_gram26_run32 :=
  run_from_eq row5091Orientation.signs 8 26 0x32a581438162438121303210a38787b683b6827672a5a253b83221303210a38787b6b28682768162b8322130321090522130a365a2653265506353b7b576a67574659365 box5091_15_gram26_run0_eq (run_from_eq row5091Orientation.signs 8 18 0x32a581438162438121303210a38787b683b6827672a5a253b83221303210a38787b6b28682768162b8322130321090522130a365 box5091_15_gram26_run8_eq (run_from_eq row5091Orientation.signs 8 10 0x32a581438162438121303210a38787b683b6827672a5a253b83221303210a38787b6b286 box5091_15_gram26_run16_eq (run_from_eq row5091Orientation.signs 8 2 0x32a581438162438121303210a38787b683b68276 box5091_15_gram26_run24_eq (box5091_15_gram26_run32_eq))))

private def box5091_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram26_run32 0 0 6 7 (123338642972263) false).map Grid.toRows)
private def box5091_15_gram26_left : Option (Grid 12) := box5091_15_gram26_leftRows.map Grid.ofRows
private theorem box5091_15_gram26_left_eq : splitChild? row5091Orientation.signs box5091_15_gram26_run32 0 0 6 7 (123338642972263) false = box5091_15_gram26_left := by decide +kernel

private def box5091_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_15_gram26_run32 0 0 6 7 (123338642972263) true).map Grid.toRows)
private def box5091_15_gram26_right : Option (Grid 12) := box5091_15_gram26_rightRows.map Grid.ofRows
private theorem box5091_15_gram26_right_eq : splitChild? row5091Orientation.signs box5091_15_gram26_run32 0 0 6 7 (123338642972263) true = box5091_15_gram26_right := by decide +kernel

private def box5091_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram26_left.bind (run row5091Orientation.signs 8 0x8541813054b951b983b6b495918454839853814380438162806261526052b8328532b13251324031b421432142702130321093ba54b993b753b783b6b286327672a54283b56370635063b453a253825361536052b8328532b132513260324031432142702130321053b732b7a387428783b6b286876574835483b5637063506382534253b83285326032403121305120321053b732b785a6b286b876b576b376827672a5a675a253b8322130))).map Grid.toRows)
private def box5091_15_gram27_run0 : Option (Grid 12) := box5091_15_gram27_run0Rows.map Grid.ofRows
private theorem box5091_15_gram27_run0_eq : (box5091_15_gram26_left.bind (run row5091Orientation.signs 8 0x8541813054b951b983b6b495918454839853814380438162806261526052b8328532b13251324031b421432142702130321093ba54b993b753b783b6b286327672a54283b56370635063b453a253825361536052b8328532b132513260324031432142702130321053b732b7a387428783b6b286876574835483b5637063506382534253b83285326032403121305120321053b732b785a6b286b876b576b376827672a5a675a253b8322130)) = box5091_15_gram27_run0 := by decide +kernel

private def box5091_15_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram27_run0.bind (run row5091Orientation.signs 8 0x8541813054b951b983b6b495918454839853814380438162806261526052b8328532b13251324031b421432142702130321093ba54b993b753b783b6b286327672a54283b56370635063b453a253825361536052b8328532b132513260324031432142702130321053b732b7a387428783b6b286876574835483b5637063506382534253b83285326032403121305120321053b732b785a6b286b876))).map Grid.toRows)
private def box5091_15_gram27_run8 : Option (Grid 12) := box5091_15_gram27_run8Rows.map Grid.ofRows
private theorem box5091_15_gram27_run8_eq : (box5091_15_gram27_run0.bind (run row5091Orientation.signs 8 0x8541813054b951b983b6b495918454839853814380438162806261526052b8328532b13251324031b421432142702130321093ba54b993b753b783b6b286327672a54283b56370635063b453a253825361536052b8328532b132513260324031432142702130321053b732b7a387428783b6b286876574835483b5637063506382534253b83285326032403121305120321053b732b785a6b286b876)) = box5091_15_gram27_run8 := by decide +kernel

private def box5091_15_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram27_run8.bind (run row5091Orientation.signs 8 0x8541813054b951b983b6b495918454839853814380438162806261526052b8328532b13251324031b421432142702130321093ba54b993b753b783b6b286327672a54283b56370635063b453a253825361536052b8328532b132513260324031432142702130321053b732b7a387428783b6b286876574835483b5637063506382534253b832853260324031))).map Grid.toRows)
private def box5091_15_gram27_run16 : Option (Grid 12) := box5091_15_gram27_run16Rows.map Grid.ofRows
private theorem box5091_15_gram27_run16_eq : (box5091_15_gram27_run8.bind (run row5091Orientation.signs 8 0x8541813054b951b983b6b495918454839853814380438162806261526052b8328532b13251324031b421432142702130321093ba54b993b753b783b6b286327672a54283b56370635063b453a253825361536052b8328532b132513260324031432142702130321053b732b7a387428783b6b286876574835483b5637063506382534253b832853260324031)) = box5091_15_gram27_run16 := by decide +kernel

private def box5091_15_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram27_run16.bind (run row5091Orientation.signs 8 0x8541813054b951b983b6b495918454839853814380438162806261526052b8328532b13251324031b421432142702130321093ba54b993b753b783b6b286327672a54283b56370635063b453a253825361536052b8328532b132513260324031432142702130321053b732b7a387428783b6b286876574835483b563))).map Grid.toRows)
private def box5091_15_gram27_run24 : Option (Grid 12) := box5091_15_gram27_run24Rows.map Grid.ofRows
private theorem box5091_15_gram27_run24_eq : (box5091_15_gram27_run16.bind (run row5091Orientation.signs 8 0x8541813054b951b983b6b495918454839853814380438162806261526052b8328532b13251324031b421432142702130321093ba54b993b753b783b6b286327672a54283b56370635063b453a253825361536052b8328532b132513260324031432142702130321053b732b7a387428783b6b286876574835483b563)) = box5091_15_gram27_run24 := by decide +kernel

private def box5091_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram27_run24.bind (run row5091Orientation.signs 8 0x8541813054b951b983b6b495918454839853814380438162806261526052b8328532b13251324031b421432142702130321093ba54b993b753b783b6b286327672a54283b56370635063b453a253825361536052b8328532b132513260324031432142702130321053b732b7))).map Grid.toRows)
private def box5091_15_gram27_run32 : Option (Grid 12) := box5091_15_gram27_run32Rows.map Grid.ofRows
private theorem box5091_15_gram27_run32_eq : (box5091_15_gram27_run24.bind (run row5091Orientation.signs 8 0x8541813054b951b983b6b495918454839853814380438162806261526052b8328532b13251324031b421432142702130321093ba54b993b753b783b6b286327672a54283b56370635063b453a253825361536052b8328532b132513260324031432142702130321053b732b7)) = box5091_15_gram27_run32 := by decide +kernel

private def box5091_15_gram27_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram27_run32.bind (run row5091Orientation.signs 8 0x8541813054b951b983b6b495918454839853814380438162806261526052b8328532b13251324031b421432142702130321093ba54b993b753b783b6b286327672a54283b56370635063b453a253825361536052b8328532b1325132))).map Grid.toRows)
private def box5091_15_gram27_run40 : Option (Grid 12) := box5091_15_gram27_run40Rows.map Grid.ofRows
private theorem box5091_15_gram27_run40_eq : (box5091_15_gram27_run32.bind (run row5091Orientation.signs 8 0x8541813054b951b983b6b495918454839853814380438162806261526052b8328532b13251324031b421432142702130321093ba54b993b753b783b6b286327672a54283b56370635063b453a253825361536052b8328532b1325132)) = box5091_15_gram27_run40 := by decide +kernel

private def box5091_15_gram27_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram27_run40.bind (run row5091Orientation.signs 8 0x8541813054b951b983b6b495918454839853814380438162806261526052b8328532b13251324031b421432142702130321093ba54b993b753b783b6b286327672a54283b56370635063b453))).map Grid.toRows)
private def box5091_15_gram27_run48 : Option (Grid 12) := box5091_15_gram27_run48Rows.map Grid.ofRows
private theorem box5091_15_gram27_run48_eq : (box5091_15_gram27_run40.bind (run row5091Orientation.signs 8 0x8541813054b951b983b6b495918454839853814380438162806261526052b8328532b13251324031b421432142702130321093ba54b993b753b783b6b286327672a54283b56370635063b453)) = box5091_15_gram27_run48 := by decide +kernel

private def box5091_15_gram27_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram27_run48.bind (run row5091Orientation.signs 8 0x8541813054b951b983b6b495918454839853814380438162806261526052b8328532b13251324031b421432142702130321093ba54b993b753b783b6))).map Grid.toRows)
private def box5091_15_gram27_run56 : Option (Grid 12) := box5091_15_gram27_run56Rows.map Grid.ofRows
private theorem box5091_15_gram27_run56_eq : (box5091_15_gram27_run48.bind (run row5091Orientation.signs 8 0x8541813054b951b983b6b495918454839853814380438162806261526052b8328532b13251324031b421432142702130321093ba54b993b753b783b6)) = box5091_15_gram27_run56 := by decide +kernel

private def box5091_15_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram27_run56.bind (run row5091Orientation.signs 8 0x8541813054b951b983b6b495918454839853814380438162806261526052b8328532b13251324031b4214321))).map Grid.toRows)
private def box5091_15_gram27_run64 : Option (Grid 12) := box5091_15_gram27_run64Rows.map Grid.ofRows
private theorem box5091_15_gram27_run64_eq : (box5091_15_gram27_run56.bind (run row5091Orientation.signs 8 0x8541813054b951b983b6b495918454839853814380438162806261526052b8328532b13251324031b4214321)) = box5091_15_gram27_run64 := by decide +kernel

private def box5091_15_gram27_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram27_run64.bind (run row5091Orientation.signs 8 0x8541813054b951b983b6b49591845483985381438043816280626152))).map Grid.toRows)
private def box5091_15_gram27_run72 : Option (Grid 12) := box5091_15_gram27_run72Rows.map Grid.ofRows
private theorem box5091_15_gram27_run72_eq : (box5091_15_gram27_run64.bind (run row5091Orientation.signs 8 0x8541813054b951b983b6b49591845483985381438043816280626152)) = box5091_15_gram27_run72 := by decide +kernel

private def box5091_15_gram27_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram27_run72.bind (run row5091Orientation.signs 6 0x8541813054b951b983b6b495))).map Grid.toRows)
private def box5091_15_gram27_run80 : Option (Grid 12) := box5091_15_gram27_run80Rows.map Grid.ofRows
private theorem box5091_15_gram27_run80_eq : (box5091_15_gram27_run72.bind (run row5091Orientation.signs 6 0x8541813054b951b983b6b495)) = box5091_15_gram27_run80 := by decide +kernel

private theorem box5091_15_gram27_run : box5091_15_gram26_left.bind (run row5091Orientation.signs 86 0x8541813054b951b983b6b495918454839853814380438162806261526052b8328532b13251324031b421432142702130321093ba54b993b753b783b6b286327672a54283b56370635063b453a253825361536052b8328532b132513260324031432142702130321053b732b7a387428783b6b286876574835483b5637063506382534253b83285326032403121305120321053b732b785a6b286b876b576b376827672a5a675a253b8322130) = box5091_15_gram27_run80 :=
  run_from_eq row5091Orientation.signs 8 78 0x8541813054b951b983b6b495918454839853814380438162806261526052b8328532b13251324031b421432142702130321093ba54b993b753b783b6b286327672a54283b56370635063b453a253825361536052b8328532b132513260324031432142702130321053b732b7a387428783b6b286876574835483b5637063506382534253b83285326032403121305120321053b732b785a6b286b876b576b376827672a5a675a253b8322130 box5091_15_gram27_run0_eq (run_from_eq row5091Orientation.signs 8 70 0x8541813054b951b983b6b495918454839853814380438162806261526052b8328532b13251324031b421432142702130321093ba54b993b753b783b6b286327672a54283b56370635063b453a253825361536052b8328532b132513260324031432142702130321053b732b7a387428783b6b286876574835483b5637063506382534253b83285326032403121305120321053b732b785a6b286b876 box5091_15_gram27_run8_eq (run_from_eq row5091Orientation.signs 8 62 0x8541813054b951b983b6b495918454839853814380438162806261526052b8328532b13251324031b421432142702130321093ba54b993b753b783b6b286327672a54283b56370635063b453a253825361536052b8328532b132513260324031432142702130321053b732b7a387428783b6b286876574835483b5637063506382534253b832853260324031 box5091_15_gram27_run16_eq (run_from_eq row5091Orientation.signs 8 54 0x8541813054b951b983b6b495918454839853814380438162806261526052b8328532b13251324031b421432142702130321093ba54b993b753b783b6b286327672a54283b56370635063b453a253825361536052b8328532b132513260324031432142702130321053b732b7a387428783b6b286876574835483b563 box5091_15_gram27_run24_eq (run_from_eq row5091Orientation.signs 8 46 0x8541813054b951b983b6b495918454839853814380438162806261526052b8328532b13251324031b421432142702130321093ba54b993b753b783b6b286327672a54283b56370635063b453a253825361536052b8328532b132513260324031432142702130321053b732b7 box5091_15_gram27_run32_eq (run_from_eq row5091Orientation.signs 8 38 0x8541813054b951b983b6b495918454839853814380438162806261526052b8328532b13251324031b421432142702130321093ba54b993b753b783b6b286327672a54283b56370635063b453a253825361536052b8328532b1325132 box5091_15_gram27_run40_eq (run_from_eq row5091Orientation.signs 8 30 0x8541813054b951b983b6b495918454839853814380438162806261526052b8328532b13251324031b421432142702130321093ba54b993b753b783b6b286327672a54283b56370635063b453 box5091_15_gram27_run48_eq (run_from_eq row5091Orientation.signs 8 22 0x8541813054b951b983b6b495918454839853814380438162806261526052b8328532b13251324031b421432142702130321093ba54b993b753b783b6 box5091_15_gram27_run56_eq (run_from_eq row5091Orientation.signs 8 14 0x8541813054b951b983b6b495918454839853814380438162806261526052b8328532b13251324031b4214321 box5091_15_gram27_run64_eq (run_from_eq row5091Orientation.signs 8 6 0x8541813054b951b983b6b49591845483985381438043816280626152 box5091_15_gram27_run72_eq (box5091_15_gram27_run80_eq))))))))))

def box5091_15_gram27 : Tree 12 := .close 86 0x8541813054b951b983b6b495918454839853814380438162806261526052b8328532b13251324031b421432142702130321093ba54b993b753b783b6b286327672a54283b56370635063b453a253825361536052b8328532b132513260324031432142702130321053b732b7a387428783b6b286876574835483b5637063506382534253b83285326032403121305120321053b732b785a6b286b876b576b376827672a5a675a253b8322130
private theorem box5091_15_gram27_checked : box5091_15_gram27.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box5091_15_gram27_run (by decide +kernel)

private def box5091_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram26_right.bind (run row5091Orientation.signs 8 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6827672a5a975976574837063a2536052b8328732603250324031b421432142702130321096ba32b7a387428783b6b286827687a572a5ba75a97597657465a365a2657483b173b56371637063a253b8328532b132603240312130321096ba96b793b753b785a76487a38787b683b632b6b286b876b5768576b376827672a5a67597657465a2534253b832438121303210))).map Grid.toRows)
private def box5091_15_gram28_run0 : Option (Grid 12) := box5091_15_gram28_run0Rows.map Grid.ofRows
private theorem box5091_15_gram28_run0_eq : (box5091_15_gram26_right.bind (run row5091Orientation.signs 8 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6827672a5a975976574837063a2536052b8328732603250324031b421432142702130321096ba32b7a387428783b6b286827687a572a5ba75a97597657465a365a2657483b173b56371637063a253b8328532b132603240312130321096ba96b793b753b785a76487a38787b683b632b6b286b876b5768576b376827672a5a67597657465a2534253b832438121303210)) = box5091_15_gram28_run0 := by decide +kernel

private def box5091_15_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram28_run0.bind (run row5091Orientation.signs 8 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6827672a5a975976574837063a2536052b8328732603250324031b421432142702130321096ba32b7a387428783b6b286827687a572a5ba75a97597657465a365a2657483b173b56371637063a253b8328532b132603240312130321096ba96b793b753b785a76487a38787b683b632b6b286b876b5768576b376827672a5a675))).map Grid.toRows)
private def box5091_15_gram28_run8 : Option (Grid 12) := box5091_15_gram28_run8Rows.map Grid.ofRows
private theorem box5091_15_gram28_run8_eq : (box5091_15_gram28_run0.bind (run row5091Orientation.signs 8 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6827672a5a975976574837063a2536052b8328732603250324031b421432142702130321096ba32b7a387428783b6b286827687a572a5ba75a97597657465a365a2657483b173b56371637063a253b8328532b132603240312130321096ba96b793b753b785a76487a38787b683b632b6b286b876b5768576b376827672a5a675)) = box5091_15_gram28_run8 := by decide +kernel

private def box5091_15_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram28_run8.bind (run row5091Orientation.signs 8 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6827672a5a975976574837063a2536052b8328732603250324031b421432142702130321096ba32b7a387428783b6b286827687a572a5ba75a97597657465a365a2657483b173b56371637063a253b8328532b132603240312130321096ba96b793b753b785a76487a38787b683b632b6))).map Grid.toRows)
private def box5091_15_gram28_run16 : Option (Grid 12) := box5091_15_gram28_run16Rows.map Grid.ofRows
private theorem box5091_15_gram28_run16_eq : (box5091_15_gram28_run8.bind (run row5091Orientation.signs 8 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6827672a5a975976574837063a2536052b8328732603250324031b421432142702130321096ba32b7a387428783b6b286827687a572a5ba75a97597657465a365a2657483b173b56371637063a253b8328532b132603240312130321096ba96b793b753b785a76487a38787b683b632b6)) = box5091_15_gram28_run16 := by decide +kernel

private def box5091_15_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram28_run16.bind (run row5091Orientation.signs 8 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6827672a5a975976574837063a2536052b8328732603250324031b421432142702130321096ba32b7a387428783b6b286827687a572a5ba75a97597657465a365a2657483b173b56371637063a253b8328532b132603240312130321096ba96b7))).map Grid.toRows)
private def box5091_15_gram28_run24 : Option (Grid 12) := box5091_15_gram28_run24Rows.map Grid.ofRows
private theorem box5091_15_gram28_run24_eq : (box5091_15_gram28_run16.bind (run row5091Orientation.signs 8 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6827672a5a975976574837063a2536052b8328732603250324031b421432142702130321096ba32b7a387428783b6b286827687a572a5ba75a97597657465a365a2657483b173b56371637063a253b8328532b132603240312130321096ba96b7)) = box5091_15_gram28_run24 := by decide +kernel

private def box5091_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram28_run24.bind (run row5091Orientation.signs 8 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6827672a5a975976574837063a2536052b8328732603250324031b421432142702130321096ba32b7a387428783b6b286827687a572a5ba75a97597657465a365a2657483b173b56371637063a253b832))).map Grid.toRows)
private def box5091_15_gram28_run32 : Option (Grid 12) := box5091_15_gram28_run32Rows.map Grid.ofRows
private theorem box5091_15_gram28_run32_eq : (box5091_15_gram28_run24.bind (run row5091Orientation.signs 8 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6827672a5a975976574837063a2536052b8328732603250324031b421432142702130321096ba32b7a387428783b6b286827687a572a5ba75a97597657465a365a2657483b173b56371637063a253b832)) = box5091_15_gram28_run32 := by decide +kernel

private def box5091_15_gram28_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram28_run32.bind (run row5091Orientation.signs 8 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6827672a5a975976574837063a2536052b8328732603250324031b421432142702130321096ba32b7a387428783b6b286827687a572a5ba75a97597657465a365))).map Grid.toRows)
private def box5091_15_gram28_run40 : Option (Grid 12) := box5091_15_gram28_run40Rows.map Grid.ofRows
private theorem box5091_15_gram28_run40_eq : (box5091_15_gram28_run32.bind (run row5091Orientation.signs 8 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6827672a5a975976574837063a2536052b8328732603250324031b421432142702130321096ba32b7a387428783b6b286827687a572a5ba75a97597657465a365)) = box5091_15_gram28_run40 := by decide +kernel

private def box5091_15_gram28_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram28_run40.bind (run row5091Orientation.signs 8 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6827672a5a975976574837063a2536052b8328732603250324031b421432142702130321096ba32b7a387428783b6b286))).map Grid.toRows)
private def box5091_15_gram28_run48 : Option (Grid 12) := box5091_15_gram28_run48Rows.map Grid.ofRows
private theorem box5091_15_gram28_run48_eq : (box5091_15_gram28_run40.bind (run row5091Orientation.signs 8 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6827672a5a975976574837063a2536052b8328732603250324031b421432142702130321096ba32b7a387428783b6b286)) = box5091_15_gram28_run48 := by decide +kernel

private def box5091_15_gram28_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram28_run48.bind (run row5091Orientation.signs 8 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6827672a5a975976574837063a2536052b8328732603250324031b42143214270))).map Grid.toRows)
private def box5091_15_gram28_run56 : Option (Grid 12) := box5091_15_gram28_run56Rows.map Grid.ofRows
private theorem box5091_15_gram28_run56_eq : (box5091_15_gram28_run48.bind (run row5091Orientation.signs 8 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6827672a5a975976574837063a2536052b8328732603250324031b42143214270)) = box5091_15_gram28_run56 := by decide +kernel

private def box5091_15_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram28_run56.bind (run row5091Orientation.signs 8 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6827672a5a975976574837063a2536052))).map Grid.toRows)
private def box5091_15_gram28_run64 : Option (Grid 12) := box5091_15_gram28_run64Rows.map Grid.ofRows
private theorem box5091_15_gram28_run64_eq : (box5091_15_gram28_run56.bind (run row5091Orientation.signs 8 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6827672a5a975976574837063a2536052)) = box5091_15_gram28_run64 := by decide +kernel

private def box5091_15_gram28_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram28_run64.bind (run row5091Orientation.signs 8 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6))).map Grid.toRows)
private def box5091_15_gram28_run72 : Option (Grid 12) := box5091_15_gram28_run72Rows.map Grid.ofRows
private theorem box5091_15_gram28_run72_eq : (box5091_15_gram28_run64.bind (run row5091Orientation.signs 8 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6)) = box5091_15_gram28_run72 := by decide +kernel

private def box5091_15_gram28_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram28_run72.bind (run row5091Orientation.signs 8 0x50949054548390835083408398438043837280725062873285326032403143214270))).map Grid.toRows)
private def box5091_15_gram28_run80 : Option (Grid 12) := box5091_15_gram28_run80Rows.map Grid.ofRows
private theorem box5091_15_gram28_run80_eq : (box5091_15_gram28_run72.bind (run row5091Orientation.signs 8 0x50949054548390835083408398438043837280725062873285326032403143214270)) = box5091_15_gram28_run80 := by decide +kernel

private def box5091_15_gram28_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram28_run80.bind (run row5091Orientation.signs 8 0x509490545483908350834083984380438372))).map Grid.toRows)
private def box5091_15_gram28_run88 : Option (Grid 12) := box5091_15_gram28_run88Rows.map Grid.ofRows
private theorem box5091_15_gram28_run88_eq : (box5091_15_gram28_run80.bind (run row5091Orientation.signs 8 0x509490545483908350834083984380438372)) = box5091_15_gram28_run88 := by decide +kernel

private def box5091_15_gram28_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram28_run88.bind (run row5091Orientation.signs 1 0x5094))).map Grid.toRows)
private def box5091_15_gram28_run96 : Option (Grid 12) := box5091_15_gram28_run96Rows.map Grid.ofRows
private theorem box5091_15_gram28_run96_eq : (box5091_15_gram28_run88.bind (run row5091Orientation.signs 1 0x5094)) = box5091_15_gram28_run96 := by decide +kernel

private theorem box5091_15_gram28_run : box5091_15_gram26_right.bind (run row5091Orientation.signs 97 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6827672a5a975976574837063a2536052b8328732603250324031b421432142702130321096ba32b7a387428783b6b286827687a572a5ba75a97597657465a365a2657483b173b56371637063a253b8328532b132603240312130321096ba96b793b753b785a76487a38787b683b632b6b286b876b5768576b376827672a5a67597657465a2534253b832438121303210) = box5091_15_gram28_run96 :=
  run_from_eq row5091Orientation.signs 8 89 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6827672a5a975976574837063a2536052b8328732603250324031b421432142702130321096ba32b7a387428783b6b286827687a572a5ba75a97597657465a365a2657483b173b56371637063a253b8328532b132603240312130321096ba96b793b753b785a76487a38787b683b632b6b286b876b5768576b376827672a5a67597657465a2534253b832438121303210 box5091_15_gram28_run0_eq (run_from_eq row5091Orientation.signs 8 81 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6827672a5a975976574837063a2536052b8328732603250324031b421432142702130321096ba32b7a387428783b6b286827687a572a5ba75a97597657465a365a2657483b173b56371637063a253b8328532b132603240312130321096ba96b793b753b785a76487a38787b683b632b6b286b876b5768576b376827672a5a675 box5091_15_gram28_run8_eq (run_from_eq row5091Orientation.signs 8 73 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6827672a5a975976574837063a2536052b8328732603250324031b421432142702130321096ba32b7a387428783b6b286827687a572a5ba75a97597657465a365a2657483b173b56371637063a253b8328532b132603240312130321096ba96b793b753b785a76487a38787b683b632b6 box5091_15_gram28_run16_eq (run_from_eq row5091Orientation.signs 8 65 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6827672a5a975976574837063a2536052b8328732603250324031b421432142702130321096ba32b7a387428783b6b286827687a572a5ba75a97597657465a365a2657483b173b56371637063a253b8328532b132603240312130321096ba96b7 box5091_15_gram28_run24_eq (run_from_eq row5091Orientation.signs 8 57 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6827672a5a975976574837063a2536052b8328732603250324031b421432142702130321096ba32b7a387428783b6b286827687a572a5ba75a97597657465a365a2657483b173b56371637063a253b832 box5091_15_gram28_run32_eq (run_from_eq row5091Orientation.signs 8 49 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6827672a5a975976574837063a2536052b8328732603250324031b421432142702130321096ba32b7a387428783b6b286827687a572a5ba75a97597657465a365 box5091_15_gram28_run40_eq (run_from_eq row5091Orientation.signs 8 41 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6827672a5a975976574837063a2536052b8328732603250324031b421432142702130321096ba32b7a387428783b6b286 box5091_15_gram28_run48_eq (run_from_eq row5091Orientation.signs 8 33 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6827672a5a975976574837063a2536052b8328732603250324031b42143214270 box5091_15_gram28_run56_eq (run_from_eq row5091Orientation.signs 8 25 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6827672a5a975976574837063a2536052 box5091_15_gram28_run64_eq (run_from_eq row5091Orientation.signs 8 17 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6 box5091_15_gram28_run72_eq (run_from_eq row5091Orientation.signs 8 9 0x50949054548390835083408398438043837280725062873285326032403143214270 box5091_15_gram28_run80_eq (run_from_eq row5091Orientation.signs 8 1 0x509490545483908350834083984380438372 box5091_15_gram28_run88_eq (box5091_15_gram28_run96_eq))))))))))))

def box5091_15_gram28 : Tree 12 := .close 97 0x509490545483908350834083984380438372807250628732853260324031432142702130321093ba54b9a3874287328783b6827672a5a975976574837063a2536052b8328732603250324031b421432142702130321096ba32b7a387428783b6b286827687a572a5ba75a97597657465a365a2657483b173b56371637063a253b8328532b132603240312130321096ba96b793b753b785a76487a38787b683b632b6b286b876b5768576b376827672a5a67597657465a2534253b832438121303210
private theorem box5091_15_gram28_checked : box5091_15_gram28.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram26_right = true :=
  Tree.checkToFrom_close_eq box5091_15_gram28_run (by decide +kernel)

def box5091_15_gram26 : Tree 12 := .split 34 0x32a581438162438121303210a38787b683b6827672a5a253b83221303210a38787b6b28682768162b8322130321090522130a365a2653265506353b7b576a67574659365 6 7 (123338642972263) box5091_15_gram27 box5091_15_gram28
private theorem box5091_15_gram26_checked : box5091_15_gram26.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box5091_15_gram26_run box5091_15_gram26_left_eq box5091_15_gram26_right_eq box5091_15_gram27_checked box5091_15_gram28_checked

private def box5091_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram25_right.bind (run row5091Orientation.signs 8 0xa375a365536253a732a5a365a26553b7b576a675))).map Grid.toRows)
private def box5091_15_gram29_run0 : Option (Grid 12) := box5091_15_gram29_run0Rows.map Grid.ofRows
private theorem box5091_15_gram29_run0_eq : (box5091_15_gram25_right.bind (run row5091Orientation.signs 8 0xa375a365536253a732a5a365a26553b7b576a675)) = box5091_15_gram29_run0 := by decide +kernel

private def box5091_15_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram29_run0.bind (run row5091Orientation.signs 2 0xa375a365))).map Grid.toRows)
private def box5091_15_gram29_run8 : Option (Grid 12) := box5091_15_gram29_run8Rows.map Grid.ofRows
private theorem box5091_15_gram29_run8_eq : (box5091_15_gram29_run0.bind (run row5091Orientation.signs 2 0xa375a365)) = box5091_15_gram29_run8 := by decide +kernel

private theorem box5091_15_gram29_run : box5091_15_gram25_right.bind (run row5091Orientation.signs 10 0xa375a365536253a732a5a365a26553b7b576a675) = box5091_15_gram29_run8 :=
  run_from_eq row5091Orientation.signs 8 2 0xa375a365536253a732a5a365a26553b7b576a675 box5091_15_gram29_run0_eq (box5091_15_gram29_run8_eq)

def box5091_15_gram29 : Tree 12 := .close 10 0xa375a365536253a732a5a365a26553b7b576a675
private theorem box5091_15_gram29_checked : box5091_15_gram29.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box5091_15_gram29_run (by decide +kernel)

def box5091_15_gram25 : Tree 12 := .split 7 0xb5a3a38787b6b173b832b876b376 5 6 (42693470521613) box5091_15_gram26 box5091_15_gram29
private theorem box5091_15_gram25_checked : box5091_15_gram25.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box5091_15_gram25_run box5091_15_gram25_left_eq box5091_15_gram25_right_eq box5091_15_gram26_checked box5091_15_gram29_checked

private def box5091_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram24_right.bind (run row5091Orientation.signs 8 0x31203287827672a5a285a275728383728732321085a787a572a5a2858365a2b32130321085a753a7a38732b6b28687a5a365b832213085a732b6b8768576b3768276a6758762))).map Grid.toRows)
private def box5091_15_gram30_run0 : Option (Grid 12) := box5091_15_gram30_run0Rows.map Grid.ofRows
private theorem box5091_15_gram30_run0_eq : (box5091_15_gram24_right.bind (run row5091Orientation.signs 8 0x31203287827672a5a285a275728383728732321085a787a572a5a2858365a2b32130321085a753a7a38732b6b28687a5a365b832213085a732b6b8768576b3768276a6758762)) = box5091_15_gram30_run0 := by decide +kernel

private def box5091_15_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram30_run0.bind (run row5091Orientation.signs 8 0x31203287827672a5a285a275728383728732321085a787a572a5a2858365a2b32130321085a753a7a38732b6b28687a5a365b8322130))).map Grid.toRows)
private def box5091_15_gram30_run8 : Option (Grid 12) := box5091_15_gram30_run8Rows.map Grid.ofRows
private theorem box5091_15_gram30_run8_eq : (box5091_15_gram30_run0.bind (run row5091Orientation.signs 8 0x31203287827672a5a285a275728383728732321085a787a572a5a2858365a2b32130321085a753a7a38732b6b28687a5a365b8322130)) = box5091_15_gram30_run8 := by decide +kernel

private def box5091_15_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram30_run8.bind (run row5091Orientation.signs 8 0x31203287827672a5a285a275728383728732321085a787a572a5a2858365a2b32130321085a7))).map Grid.toRows)
private def box5091_15_gram30_run16 : Option (Grid 12) := box5091_15_gram30_run16Rows.map Grid.ofRows
private theorem box5091_15_gram30_run16_eq : (box5091_15_gram30_run8.bind (run row5091Orientation.signs 8 0x31203287827672a5a285a275728383728732321085a787a572a5a2858365a2b32130321085a7)) = box5091_15_gram30_run16 := by decide +kernel

private def box5091_15_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram30_run16.bind (run row5091Orientation.signs 8 0x31203287827672a5a285a275728383728732321085a7))).map Grid.toRows)
private def box5091_15_gram30_run24 : Option (Grid 12) := box5091_15_gram30_run24Rows.map Grid.ofRows
private theorem box5091_15_gram30_run24_eq : (box5091_15_gram30_run16.bind (run row5091Orientation.signs 8 0x31203287827672a5a285a275728383728732321085a7)) = box5091_15_gram30_run24 := by decide +kernel

private def box5091_15_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram30_run24.bind (run row5091Orientation.signs 3 0x312032878276))).map Grid.toRows)
private def box5091_15_gram30_run32 : Option (Grid 12) := box5091_15_gram30_run32Rows.map Grid.ofRows
private theorem box5091_15_gram30_run32_eq : (box5091_15_gram30_run24.bind (run row5091Orientation.signs 3 0x312032878276)) = box5091_15_gram30_run32 := by decide +kernel

private theorem box5091_15_gram30_run : box5091_15_gram24_right.bind (run row5091Orientation.signs 35 0x31203287827672a5a285a275728383728732321085a787a572a5a2858365a2b32130321085a753a7a38732b6b28687a5a365b832213085a732b6b8768576b3768276a6758762) = box5091_15_gram30_run32 :=
  run_from_eq row5091Orientation.signs 8 27 0x31203287827672a5a285a275728383728732321085a787a572a5a2858365a2b32130321085a753a7a38732b6b28687a5a365b832213085a732b6b8768576b3768276a6758762 box5091_15_gram30_run0_eq (run_from_eq row5091Orientation.signs 8 19 0x31203287827672a5a285a275728383728732321085a787a572a5a2858365a2b32130321085a753a7a38732b6b28687a5a365b8322130 box5091_15_gram30_run8_eq (run_from_eq row5091Orientation.signs 8 11 0x31203287827672a5a285a275728383728732321085a787a572a5a2858365a2b32130321085a7 box5091_15_gram30_run16_eq (run_from_eq row5091Orientation.signs 8 3 0x31203287827672a5a285a275728383728732321085a7 box5091_15_gram30_run24_eq (box5091_15_gram30_run32_eq))))

def box5091_15_gram30 : Tree 12 := .close 35 0x31203287827672a5a285a275728383728732321085a787a572a5a2858365a2b32130321085a753a7a38732b6b28687a5a365b832213085a732b6b8768576b3768276a6758762
private theorem box5091_15_gram30_checked : box5091_15_gram30.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box5091_15_gram30_run (by decide +kernel)

def box5091_15_gram24 : Tree 12 := .split 1 0x76a5 6 7 (133259004511588) box5091_15_gram25 box5091_15_gram30
private theorem box5091_15_gram24_checked : box5091_15_gram24.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box5091_15_gram24_run box5091_15_gram24_left_eq box5091_15_gram24_right_eq box5091_15_gram25_checked box5091_15_gram30_checked

private def box5091_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram23_right.bind (run row5091Orientation.signs 8 0x70a5a075a073706350626052603232ba50a7a38787a5a075a265a065a2b3a073a3b2a06285a7a3878576b37687a576a5a675a26585625062))).map Grid.toRows)
private def box5091_15_gram31_run0 : Option (Grid 12) := box5091_15_gram31_run0Rows.map Grid.ofRows
private theorem box5091_15_gram31_run0_eq : (box5091_15_gram23_right.bind (run row5091Orientation.signs 8 0x70a5a075a073706350626052603232ba50a7a38787a5a075a265a065a2b3a073a3b2a06285a7a3878576b37687a576a5a675a26585625062)) = box5091_15_gram31_run0 := by decide +kernel

private def box5091_15_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram31_run0.bind (run row5091Orientation.signs 8 0x70a5a075a073706350626052603232ba50a7a38787a5a075a265a065a2b3a073a3b2a06285a7a387))).map Grid.toRows)
private def box5091_15_gram31_run8 : Option (Grid 12) := box5091_15_gram31_run8Rows.map Grid.ofRows
private theorem box5091_15_gram31_run8_eq : (box5091_15_gram31_run0.bind (run row5091Orientation.signs 8 0x70a5a075a073706350626052603232ba50a7a38787a5a075a265a065a2b3a073a3b2a06285a7a387)) = box5091_15_gram31_run8 := by decide +kernel

private def box5091_15_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram31_run8.bind (run row5091Orientation.signs 8 0x70a5a075a073706350626052603232ba50a7a38787a5a075))).map Grid.toRows)
private def box5091_15_gram31_run16 : Option (Grid 12) := box5091_15_gram31_run16Rows.map Grid.ofRows
private theorem box5091_15_gram31_run16_eq : (box5091_15_gram31_run8.bind (run row5091Orientation.signs 8 0x70a5a075a073706350626052603232ba50a7a38787a5a075)) = box5091_15_gram31_run16 := by decide +kernel

private def box5091_15_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram31_run16.bind (run row5091Orientation.signs 4 0x70a5a075a0737063))).map Grid.toRows)
private def box5091_15_gram31_run24 : Option (Grid 12) := box5091_15_gram31_run24Rows.map Grid.ofRows
private theorem box5091_15_gram31_run24_eq : (box5091_15_gram31_run16.bind (run row5091Orientation.signs 4 0x70a5a075a0737063)) = box5091_15_gram31_run24 := by decide +kernel

private theorem box5091_15_gram31_run : box5091_15_gram23_right.bind (run row5091Orientation.signs 28 0x70a5a075a073706350626052603232ba50a7a38787a5a075a265a065a2b3a073a3b2a06285a7a3878576b37687a576a5a675a26585625062) = box5091_15_gram31_run24 :=
  run_from_eq row5091Orientation.signs 8 20 0x70a5a075a073706350626052603232ba50a7a38787a5a075a265a065a2b3a073a3b2a06285a7a3878576b37687a576a5a675a26585625062 box5091_15_gram31_run0_eq (run_from_eq row5091Orientation.signs 8 12 0x70a5a075a073706350626052603232ba50a7a38787a5a075a265a065a2b3a073a3b2a06285a7a387 box5091_15_gram31_run8_eq (run_from_eq row5091Orientation.signs 8 4 0x70a5a075a073706350626052603232ba50a7a38787a5a075 box5091_15_gram31_run16_eq (box5091_15_gram31_run24_eq)))

def box5091_15_gram31 : Tree 12 := .close 28 0x70a5a075a073706350626052603232ba50a7a38787a5a075a265a065a2b3a073a3b2a06285a7a3878576b37687a576a5a675a26585625062
private theorem box5091_15_gram31_checked : box5091_15_gram31.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box5091_15_gram31_run (by decide +kernel)

def box5091_15_gram23 : Tree 12 := .split 3 0x827676a5a675 5 6 (55510569089624) box5091_15_gram24 box5091_15_gram31
private theorem box5091_15_gram23_checked : box5091_15_gram23.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box5091_15_gram23_run box5091_15_gram23_left_eq box5091_15_gram23_right_eq box5091_15_gram24_checked box5091_15_gram31_checked

private def box5091_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_15_gram22_right.bind (run row5091Orientation.signs 1 0xa576))).map Grid.toRows)
private def box5091_15_gram32_run0 : Option (Grid 12) := box5091_15_gram32_run0Rows.map Grid.ofRows
private theorem box5091_15_gram32_run0_eq : (box5091_15_gram22_right.bind (run row5091Orientation.signs 1 0xa576)) = box5091_15_gram32_run0 := by decide +kernel

private theorem box5091_15_gram32_run : box5091_15_gram22_right.bind (run row5091Orientation.signs 1 0xa576) = box5091_15_gram32_run0 :=
  box5091_15_gram32_run0_eq

def box5091_15_gram32 : Tree 12 := .close 1 0xa576
private theorem box5091_15_gram32_checked : box5091_15_gram32.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box5091_15_gram32_run (by decide +kernel)

def box5091_15_gram22 : Tree 12 := .split 25 0x3210706360322130321032612130321032612130321032612130321032612130321085a7857676a565728762326121303210 5 6 (81144766225647) box5091_15_gram23 box5091_15_gram32
private theorem box5091_15_gram22_checked : box5091_15_gram22.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box5091_15_gram22_run box5091_15_gram22_left_eq box5091_15_gram22_right_eq box5091_15_gram23_checked box5091_15_gram32_checked

def box5091_15_gram0 : Tree 12 := .split 6 0x403151636572438121305120 6 7 (113418281432939) box5091_15_gram1 box5091_15_gram22
private theorem box5091_15_gram0_checked : box5091_15_gram0.checkToFrom row5091Orientation.signs (fun _ => false) box5091_15_start = true :=
  Tree.checkToFrom_split_eq box5091_15_gram0_run box5091_15_gram0_left_eq box5091_15_gram0_right_eq box5091_15_gram1_checked box5091_15_gram22_checked

def box5091_15 : CoherenceTree 12 := .box box5091_15_gram0

theorem box5091_15_checked : box5091_15.withAngles row5091Pattern row5091Orientation.signs row5091Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5091Pattern) (s := row5091Orientation.signs) (cuts := row5091Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box5091_15_gram0)
    box5091_15_start_eq box5091_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
