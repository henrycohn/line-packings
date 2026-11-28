module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 7225 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box7225_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row7225Pattern row7225Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box7225_6_start : Option (Grid 12) := box7225_6_startRows.map Grid.ofRows
private theorem box7225_6_start_eq : (some (angleStart row7225Pattern row7225Cuts (206004498580110, 206373934487043))) = box7225_6_start := by decide +kernel

private def box7225_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_start.bind (run row7225Orientation.signs 6 0xb586b0837263516332612130))).map Grid.toRows)
private def box7225_6_gram0_run0 : Option (Grid 12) := box7225_6_gram0_run0Rows.map Grid.ofRows
private theorem box7225_6_gram0_run0_eq : (box7225_6_start.bind (run row7225Orientation.signs 6 0xb586b0837263516332612130)) = box7225_6_gram0_run0 := by decide +kernel

private theorem box7225_6_gram0_run : box7225_6_start.bind (run row7225Orientation.signs 6 0xb586b0837263516332612130) = box7225_6_gram0_run0 :=
  box7225_6_gram0_run0_eq

private def box7225_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram0_run0 0 0 3 5 (-113219021286511) false).map Grid.toRows)
private def box7225_6_gram0_left : Option (Grid 12) := box7225_6_gram0_leftRows.map Grid.ofRows
private theorem box7225_6_gram0_left_eq : splitChild? row7225Orientation.signs box7225_6_gram0_run0 0 0 3 5 (-113219021286511) false = box7225_6_gram0_left := by decide +kernel

private def box7225_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram0_run0 0 0 3 5 (-113219021286511) true).map Grid.toRows)
private def box7225_6_gram0_right : Option (Grid 12) := box7225_6_gram0_rightRows.map Grid.ofRows
private theorem box7225_6_gram0_right_eq : splitChild? row7225Orientation.signs box7225_6_gram0_run0 0 0 3 5 (-113219021286511) true = box7225_6_gram0_right := by decide +kernel

private def box7225_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram0_left.bind (run row7225Orientation.signs 10 0x6185867387536153536165315183536151835163))).map Grid.toRows)
private def box7225_6_gram1_run0 : Option (Grid 12) := box7225_6_gram1_run0Rows.map Grid.ofRows
private theorem box7225_6_gram1_run0_eq : (box7225_6_gram0_left.bind (run row7225Orientation.signs 10 0x6185867387536153536165315183536151835163)) = box7225_6_gram1_run0 := by decide +kernel

private theorem box7225_6_gram1_run : box7225_6_gram0_left.bind (run row7225Orientation.signs 10 0x6185867387536153536165315183536151835163) = box7225_6_gram1_run0 :=
  box7225_6_gram1_run0_eq

def box7225_6_gram1 : Tree 12 := .close 10 0x6185867387536153536165315183536151835163
private theorem box7225_6_gram1_checked : box7225_6_gram1.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box7225_6_gram1_run (by decide +kernel)

private def box7225_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram0_right.bind (run row7225Orientation.signs 19 0x32107261a32121303210b2868265658232612130321032612130321032612130321032612130))).map Grid.toRows)
private def box7225_6_gram2_run0 : Option (Grid 12) := box7225_6_gram2_run0Rows.map Grid.ofRows
private theorem box7225_6_gram2_run0_eq : (box7225_6_gram0_right.bind (run row7225Orientation.signs 19 0x32107261a32121303210b2868265658232612130321032612130321032612130321032612130)) = box7225_6_gram2_run0 := by decide +kernel

private theorem box7225_6_gram2_run : box7225_6_gram0_right.bind (run row7225Orientation.signs 19 0x32107261a32121303210b2868265658232612130321032612130321032612130321032612130) = box7225_6_gram2_run0 :=
  box7225_6_gram2_run0_eq

private def box7225_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram2_run0 0 0 3 10 (-109803070887290) false).map Grid.toRows)
private def box7225_6_gram2_left : Option (Grid 12) := box7225_6_gram2_leftRows.map Grid.ofRows
private theorem box7225_6_gram2_left_eq : splitChild? row7225Orientation.signs box7225_6_gram2_run0 0 0 3 10 (-109803070887290) false = box7225_6_gram2_left := by decide +kernel

private def box7225_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram2_run0 0 0 3 10 (-109803070887290) true).map Grid.toRows)
private def box7225_6_gram2_right : Option (Grid 12) := box7225_6_gram2_rightRows.map Grid.ofRows
private theorem box7225_6_gram2_right_eq : splitChild? row7225Orientation.signs box7225_6_gram2_run0 0 0 3 10 (-109803070887290) true = box7225_6_gram2_right := by decide +kernel

private def box7225_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram2_left.bind (run row7225Orientation.signs 12 0x823121303210218682a5a285a873a361a261a183a873a673))).map Grid.toRows)
private def box7225_6_gram3_run0 : Option (Grid 12) := box7225_6_gram3_run0Rows.map Grid.ofRows
private theorem box7225_6_gram3_run0_eq : (box7225_6_gram2_left.bind (run row7225Orientation.signs 12 0x823121303210218682a5a285a873a361a261a183a873a673)) = box7225_6_gram3_run0 := by decide +kernel

private theorem box7225_6_gram3_run : box7225_6_gram2_left.bind (run row7225Orientation.signs 12 0x823121303210218682a5a285a873a361a261a183a873a673) = box7225_6_gram3_run0 :=
  box7225_6_gram3_run0_eq

def box7225_6_gram3 : Tree 12 := .close 12 0x823121303210218682a5a285a873a361a261a183a873a673
private theorem box7225_6_gram3_checked : box7225_6_gram3.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box7225_6_gram3_run (by decide +kernel)

private theorem box7225_6_gram4_run : box7225_6_gram2_right.bind (run row7225Orientation.signs 0 0x0) = box7225_6_gram2_right :=
  run_from_zero row7225Orientation.signs 0 box7225_6_gram2_right

private def box7225_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram2_right 0 0 0 5 (97395306926373) false).map Grid.toRows)
private def box7225_6_gram4_left : Option (Grid 12) := box7225_6_gram4_leftRows.map Grid.ofRows
private theorem box7225_6_gram4_left_eq : splitChild? row7225Orientation.signs box7225_6_gram2_right 0 0 0 5 (97395306926373) false = box7225_6_gram4_left := by decide +kernel

private def box7225_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram2_right 0 0 0 5 (97395306926373) true).map Grid.toRows)
private def box7225_6_gram4_right : Option (Grid 12) := box7225_6_gram4_rightRows.map Grid.ofRows
private theorem box7225_6_gram4_right_eq : splitChild? row7225Orientation.signs box7225_6_gram2_right 0 0 0 5 (97395306926373) true = box7225_6_gram4_right := by decide +kernel

private theorem box7225_6_gram5_run : box7225_6_gram4_left.bind (run row7225Orientation.signs 0 0x0) = box7225_6_gram4_left :=
  run_from_zero row7225Orientation.signs 0 box7225_6_gram4_left

private def box7225_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram4_left 0 0 3 5 (-66641564686245) false).map Grid.toRows)
private def box7225_6_gram5_left : Option (Grid 12) := box7225_6_gram5_leftRows.map Grid.ofRows
private theorem box7225_6_gram5_left_eq : splitChild? row7225Orientation.signs box7225_6_gram4_left 0 0 3 5 (-66641564686245) false = box7225_6_gram5_left := by decide +kernel

private def box7225_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram4_left 0 0 3 5 (-66641564686245) true).map Grid.toRows)
private def box7225_6_gram5_right : Option (Grid 12) := box7225_6_gram5_rightRows.map Grid.ofRows
private theorem box7225_6_gram5_right_eq : splitChild? row7225Orientation.signs box7225_6_gram4_left 0 0 3 5 (-66641564686245) true = box7225_6_gram5_right := by decide +kernel

private def box7225_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram5_left.bind (run row7225Orientation.signs 12 0x806550626052658086505086608550316521517051835163))).map Grid.toRows)
private def box7225_6_gram6_run0 : Option (Grid 12) := box7225_6_gram6_run0Rows.map Grid.ofRows
private theorem box7225_6_gram6_run0_eq : (box7225_6_gram5_left.bind (run row7225Orientation.signs 12 0x806550626052658086505086608550316521517051835163)) = box7225_6_gram6_run0 := by decide +kernel

private theorem box7225_6_gram6_run : box7225_6_gram5_left.bind (run row7225Orientation.signs 12 0x806550626052658086505086608550316521517051835163) = box7225_6_gram6_run0 :=
  box7225_6_gram6_run0_eq

def box7225_6_gram6 : Tree 12 := .close 12 0x806550626052658086505086608550316521517051835163
private theorem box7225_6_gram6_checked : box7225_6_gram6.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box7225_6_gram6_run (by decide +kernel)

private theorem box7225_6_gram7_run : box7225_6_gram5_right.bind (run row7225Orientation.signs 0 0x0) = box7225_6_gram5_right :=
  run_from_zero row7225Orientation.signs 0 box7225_6_gram5_right

private def box7225_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram5_right 0 0 3 10 (-64933589486634) false).map Grid.toRows)
private def box7225_6_gram7_left : Option (Grid 12) := box7225_6_gram7_leftRows.map Grid.ofRows
private theorem box7225_6_gram7_left_eq : splitChild? row7225Orientation.signs box7225_6_gram5_right 0 0 3 10 (-64933589486634) false = box7225_6_gram7_left := by decide +kernel

private def box7225_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram5_right 0 0 3 10 (-64933589486634) true).map Grid.toRows)
private def box7225_6_gram7_right : Option (Grid 12) := box7225_6_gram7_rightRows.map Grid.ofRows
private theorem box7225_6_gram7_right_eq : splitChild? row7225Orientation.signs box7225_6_gram5_right 0 0 3 10 (-64933589486634) true = box7225_6_gram7_right := by decide +kernel

private def box7225_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram7_left.bind (run row7225Orientation.signs 18 0x3210218682a532a5a285a26182612170728582656573a153a6317580517075a3a873a673))).map Grid.toRows)
private def box7225_6_gram8_run0 : Option (Grid 12) := box7225_6_gram8_run0Rows.map Grid.ofRows
private theorem box7225_6_gram8_run0_eq : (box7225_6_gram7_left.bind (run row7225Orientation.signs 18 0x3210218682a532a5a285a26182612170728582656573a153a6317580517075a3a873a673)) = box7225_6_gram8_run0 := by decide +kernel

private theorem box7225_6_gram8_run : box7225_6_gram7_left.bind (run row7225Orientation.signs 18 0x3210218682a532a5a285a26182612170728582656573a153a6317580517075a3a873a673) = box7225_6_gram8_run0 :=
  box7225_6_gram8_run0_eq

def box7225_6_gram8 : Tree 12 := .close 18 0x3210218682a532a5a285a26182612170728582656573a153a6317580517075a3a873a673
private theorem box7225_6_gram8_checked : box7225_6_gram8.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box7225_6_gram8_run (by decide +kernel)

private theorem box7225_6_gram9_run : box7225_6_gram7_right.bind (run row7225Orientation.signs 0 0x0) = box7225_6_gram7_right :=
  run_from_zero row7225Orientation.signs 0 box7225_6_gram7_right

private def box7225_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram7_right 0 0 0 5 (58729707506175) false).map Grid.toRows)
private def box7225_6_gram9_left : Option (Grid 12) := box7225_6_gram9_leftRows.map Grid.ofRows
private theorem box7225_6_gram9_left_eq : splitChild? row7225Orientation.signs box7225_6_gram7_right 0 0 0 5 (58729707506175) false = box7225_6_gram9_left := by decide +kernel

private def box7225_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram7_right 0 0 0 5 (58729707506175) true).map Grid.toRows)
private def box7225_6_gram9_right : Option (Grid 12) := box7225_6_gram9_rightRows.map Grid.ofRows
private theorem box7225_6_gram9_right_eq : splitChild? row7225Orientation.signs box7225_6_gram7_right 0 0 0 5 (58729707506175) true = box7225_6_gram9_right := by decide +kernel

private def box7225_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram9_left.bind (run row7225Orientation.signs 5 0x708575a1753151305120))).map Grid.toRows)
private def box7225_6_gram10_run0 : Option (Grid 12) := box7225_6_gram10_run0Rows.map Grid.ofRows
private theorem box7225_6_gram10_run0_eq : (box7225_6_gram9_left.bind (run row7225Orientation.signs 5 0x708575a1753151305120)) = box7225_6_gram10_run0 := by decide +kernel

private theorem box7225_6_gram10_run : box7225_6_gram9_left.bind (run row7225Orientation.signs 5 0x708575a1753151305120) = box7225_6_gram10_run0 :=
  box7225_6_gram10_run0_eq

def box7225_6_gram10 : Tree 12 := .close 5 0x708575a1753151305120
private theorem box7225_6_gram10_checked : box7225_6_gram10.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box7225_6_gram10_run (by decide +kernel)

private def box7225_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram9_right.bind (run row7225Orientation.signs 6 0x518353414310405151305120))).map Grid.toRows)
private def box7225_6_gram11_run0 : Option (Grid 12) := box7225_6_gram11_run0Rows.map Grid.ofRows
private theorem box7225_6_gram11_run0_eq : (box7225_6_gram9_right.bind (run row7225Orientation.signs 6 0x518353414310405151305120)) = box7225_6_gram11_run0 := by decide +kernel

private theorem box7225_6_gram11_run : box7225_6_gram9_right.bind (run row7225Orientation.signs 6 0x518353414310405151305120) = box7225_6_gram11_run0 :=
  box7225_6_gram11_run0_eq

def box7225_6_gram11 : Tree 12 := .close 6 0x518353414310405151305120
private theorem box7225_6_gram11_checked : box7225_6_gram11.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box7225_6_gram11_run (by decide +kernel)

def box7225_6_gram9 : Tree 12 := .split 0 0x0 0 5 (58729707506175) box7225_6_gram10 box7225_6_gram11
private theorem box7225_6_gram9_checked : box7225_6_gram9.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box7225_6_gram9_run box7225_6_gram9_left_eq box7225_6_gram9_right_eq box7225_6_gram10_checked box7225_6_gram11_checked

def box7225_6_gram7 : Tree 12 := .split 0 0x0 3 10 (-64933589486634) box7225_6_gram8 box7225_6_gram9
private theorem box7225_6_gram7_checked : box7225_6_gram7.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box7225_6_gram7_run box7225_6_gram7_left_eq box7225_6_gram7_right_eq box7225_6_gram8_checked box7225_6_gram9_checked

def box7225_6_gram5 : Tree 12 := .split 0 0x0 3 5 (-66641564686245) box7225_6_gram6 box7225_6_gram7
private theorem box7225_6_gram5_checked : box7225_6_gram5.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box7225_6_gram5_run box7225_6_gram5_left_eq box7225_6_gram5_right_eq box7225_6_gram6_checked box7225_6_gram7_checked

private def box7225_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram4_right.bind (run row7225Orientation.signs 2 0x60525120))).map Grid.toRows)
private def box7225_6_gram12_run0 : Option (Grid 12) := box7225_6_gram12_run0Rows.map Grid.ofRows
private theorem box7225_6_gram12_run0_eq : (box7225_6_gram4_right.bind (run row7225Orientation.signs 2 0x60525120)) = box7225_6_gram12_run0 := by decide +kernel

private theorem box7225_6_gram12_run : box7225_6_gram4_right.bind (run row7225Orientation.signs 2 0x60525120) = box7225_6_gram12_run0 :=
  box7225_6_gram12_run0_eq

private def box7225_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram12_run0 0 0 3 5 (-66641564686245) false).map Grid.toRows)
private def box7225_6_gram12_left : Option (Grid 12) := box7225_6_gram12_leftRows.map Grid.ofRows
private theorem box7225_6_gram12_left_eq : splitChild? row7225Orientation.signs box7225_6_gram12_run0 0 0 3 5 (-66641564686245) false = box7225_6_gram12_left := by decide +kernel

private def box7225_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram12_run0 0 0 3 5 (-66641564686245) true).map Grid.toRows)
private def box7225_6_gram12_right : Option (Grid 12) := box7225_6_gram12_rightRows.map Grid.ofRows
private theorem box7225_6_gram12_right_eq : splitChild? row7225Orientation.signs box7225_6_gram12_run0 0 0 3 5 (-66641564686245) true = box7225_6_gram12_right := by decide +kernel

private def box7225_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram12_left.bind (run row7225Orientation.signs 3 0x652175835163))).map Grid.toRows)
private def box7225_6_gram13_run0 : Option (Grid 12) := box7225_6_gram13_run0Rows.map Grid.ofRows
private theorem box7225_6_gram13_run0_eq : (box7225_6_gram12_left.bind (run row7225Orientation.signs 3 0x652175835163)) = box7225_6_gram13_run0 := by decide +kernel

private theorem box7225_6_gram13_run : box7225_6_gram12_left.bind (run row7225Orientation.signs 3 0x652175835163) = box7225_6_gram13_run0 :=
  box7225_6_gram13_run0_eq

private def box7225_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram13_run0 0 0 3 10 (-64933589486634) false).map Grid.toRows)
private def box7225_6_gram13_left : Option (Grid 12) := box7225_6_gram13_leftRows.map Grid.ofRows
private theorem box7225_6_gram13_left_eq : splitChild? row7225Orientation.signs box7225_6_gram13_run0 0 0 3 10 (-64933589486634) false = box7225_6_gram13_left := by decide +kernel

private def box7225_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram13_run0 0 0 3 10 (-64933589486634) true).map Grid.toRows)
private def box7225_6_gram13_right : Option (Grid 12) := box7225_6_gram13_rightRows.map Grid.ofRows
private theorem box7225_6_gram13_right_eq : splitChild? row7225Orientation.signs box7225_6_gram13_run0 0 0 3 10 (-64933589486634) true = box7225_6_gram13_right := by decide +kernel

private def box7225_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram13_left.bind (run row7225Orientation.signs 9 0xa38787a5a385a86587a375a3a873a673a853))).map Grid.toRows)
private def box7225_6_gram14_run0 : Option (Grid 12) := box7225_6_gram14_run0Rows.map Grid.ofRows
private theorem box7225_6_gram14_run0_eq : (box7225_6_gram13_left.bind (run row7225Orientation.signs 9 0xa38787a5a385a86587a375a3a873a673a853)) = box7225_6_gram14_run0 := by decide +kernel

private theorem box7225_6_gram14_run : box7225_6_gram13_left.bind (run row7225Orientation.signs 9 0xa38787a5a385a86587a375a3a873a673a853) = box7225_6_gram14_run0 :=
  box7225_6_gram14_run0_eq

def box7225_6_gram14 : Tree 12 := .close 9 0xa38787a5a385a86587a375a3a873a673a853
private theorem box7225_6_gram14_checked : box7225_6_gram14.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box7225_6_gram14_run (by decide +kernel)

private def box7225_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram13_right.bind (run row7225Orientation.signs 1 0xa073))).map Grid.toRows)
private def box7225_6_gram15_run0 : Option (Grid 12) := box7225_6_gram15_run0Rows.map Grid.ofRows
private theorem box7225_6_gram15_run0_eq : (box7225_6_gram13_right.bind (run row7225Orientation.signs 1 0xa073)) = box7225_6_gram15_run0 := by decide +kernel

private theorem box7225_6_gram15_run : box7225_6_gram13_right.bind (run row7225Orientation.signs 1 0xa073) = box7225_6_gram15_run0 :=
  box7225_6_gram15_run0_eq

private def box7225_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram15_run0 0 0 0 5 (136060906346571) false).map Grid.toRows)
private def box7225_6_gram15_left : Option (Grid 12) := box7225_6_gram15_leftRows.map Grid.ofRows
private theorem box7225_6_gram15_left_eq : splitChild? row7225Orientation.signs box7225_6_gram15_run0 0 0 0 5 (136060906346571) false = box7225_6_gram15_left := by decide +kernel

private def box7225_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram15_run0 0 0 0 5 (136060906346571) true).map Grid.toRows)
private def box7225_6_gram15_right : Option (Grid 12) := box7225_6_gram15_rightRows.map Grid.ofRows
private theorem box7225_6_gram15_right_eq : splitChild? row7225Orientation.signs box7225_6_gram15_run0 0 0 0 5 (136060906346571) true = box7225_6_gram15_right := by decide +kernel

private theorem box7225_6_gram16_run : box7225_6_gram15_left.bind (run row7225Orientation.signs 0 0x0) = box7225_6_gram15_left :=
  run_from_zero row7225Orientation.signs 0 box7225_6_gram15_left

private def box7225_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram15_left 0 0 3 5 (-89930292986378) false).map Grid.toRows)
private def box7225_6_gram16_left : Option (Grid 12) := box7225_6_gram16_leftRows.map Grid.ofRows
private theorem box7225_6_gram16_left_eq : splitChild? row7225Orientation.signs box7225_6_gram15_left 0 0 3 5 (-89930292986378) false = box7225_6_gram16_left := by decide +kernel

private def box7225_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram15_left 0 0 3 5 (-89930292986378) true).map Grid.toRows)
private def box7225_6_gram16_right : Option (Grid 12) := box7225_6_gram16_rightRows.map Grid.ofRows
private theorem box7225_6_gram16_right_eq : splitChild? row7225Orientation.signs box7225_6_gram15_left 0 0 3 5 (-89930292986378) true = box7225_6_gram16_right := by decide +kernel

private def box7225_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram16_left.bind (run row7225Orientation.signs 32 0xb086916596b895b88465b87064506430b08654a1b57164314031b87043104031431040314310b086b165a154b0714031652121704310b165b5717251843180314031652121704310b18781536153725140517583a1837183518386735163a85387536053))).map Grid.toRows)
private def box7225_6_gram17_run0 : Option (Grid 12) := box7225_6_gram17_run0Rows.map Grid.ofRows
private theorem box7225_6_gram17_run0_eq : (box7225_6_gram16_left.bind (run row7225Orientation.signs 32 0xb086916596b895b88465b87064506430b08654a1b57164314031b87043104031431040314310b086b165a154b0714031652121704310b165b5717251843180314031652121704310b18781536153725140517583a1837183518386735163a85387536053)) = box7225_6_gram17_run0 := by decide +kernel

private def box7225_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram17_run0.bind (run row7225Orientation.signs 18 0xb086916596b895b88465b87064506430b08654a1b57164314031b8704310403143104031))).map Grid.toRows)
private def box7225_6_gram17_run32 : Option (Grid 12) := box7225_6_gram17_run32Rows.map Grid.ofRows
private theorem box7225_6_gram17_run32_eq : (box7225_6_gram17_run0.bind (run row7225Orientation.signs 18 0xb086916596b895b88465b87064506430b08654a1b57164314031b8704310403143104031)) = box7225_6_gram17_run32 := by decide +kernel

private theorem box7225_6_gram17_run : box7225_6_gram16_left.bind (run row7225Orientation.signs 50 0xb086916596b895b88465b87064506430b08654a1b57164314031b87043104031431040314310b086b165a154b0714031652121704310b165b5717251843180314031652121704310b18781536153725140517583a1837183518386735163a85387536053) = box7225_6_gram17_run32 :=
  run_from_eq row7225Orientation.signs 32 18 0xb086916596b895b88465b87064506430b08654a1b57164314031b87043104031431040314310b086b165a154b0714031652121704310b165b5717251843180314031652121704310b18781536153725140517583a1837183518386735163a85387536053 box7225_6_gram17_run0_eq (box7225_6_gram17_run32_eq)

private def box7225_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram17_run32 0 0 3 10 (-42498848786306) false).map Grid.toRows)
private def box7225_6_gram17_left : Option (Grid 12) := box7225_6_gram17_leftRows.map Grid.ofRows
private theorem box7225_6_gram17_left_eq : splitChild? row7225Orientation.signs box7225_6_gram17_run32 0 0 3 10 (-42498848786306) false = box7225_6_gram17_left := by decide +kernel

private def box7225_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram17_run32 0 0 3 10 (-42498848786306) true).map Grid.toRows)
private def box7225_6_gram17_right : Option (Grid 12) := box7225_6_gram17_rightRows.map Grid.ofRows
private theorem box7225_6_gram17_right_eq : splitChild? row7225Orientation.signs box7225_6_gram17_run32 0 0 3 10 (-42498848786306) true = box7225_6_gram17_right := by decide +kernel

private def box7225_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram17_left.bind (run row7225Orientation.signs 5 0x87a587a375a3a873a853))).map Grid.toRows)
private def box7225_6_gram18_run0 : Option (Grid 12) := box7225_6_gram18_run0Rows.map Grid.ofRows
private theorem box7225_6_gram18_run0_eq : (box7225_6_gram17_left.bind (run row7225Orientation.signs 5 0x87a587a375a3a873a853)) = box7225_6_gram18_run0 := by decide +kernel

private theorem box7225_6_gram18_run : box7225_6_gram17_left.bind (run row7225Orientation.signs 5 0x87a587a375a3a873a853) = box7225_6_gram18_run0 :=
  box7225_6_gram18_run0_eq

def box7225_6_gram18 : Tree 12 := .close 5 0x87a587a375a3a873a853
private theorem box7225_6_gram18_checked : box7225_6_gram18.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box7225_6_gram18_run (by decide +kernel)

private def box7225_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram17_right.bind (run row7225Orientation.signs 13 0xb651b541b15454a3b571b4514351b586b19454a3b480b8704310))).map Grid.toRows)
private def box7225_6_gram19_run0 : Option (Grid 12) := box7225_6_gram19_run0Rows.map Grid.ofRows
private theorem box7225_6_gram19_run0_eq : (box7225_6_gram17_right.bind (run row7225Orientation.signs 13 0xb651b541b15454a3b571b4514351b586b19454a3b480b8704310)) = box7225_6_gram19_run0 := by decide +kernel

private theorem box7225_6_gram19_run : box7225_6_gram17_right.bind (run row7225Orientation.signs 13 0xb651b541b15454a3b571b4514351b586b19454a3b480b8704310) = box7225_6_gram19_run0 :=
  box7225_6_gram19_run0_eq

def box7225_6_gram19 : Tree 12 := .close 13 0xb651b541b15454a3b571b4514351b586b19454a3b480b8704310
private theorem box7225_6_gram19_checked : box7225_6_gram19.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box7225_6_gram19_run (by decide +kernel)

def box7225_6_gram17 : Tree 12 := .split 50 0xb086916596b895b88465b87064506430b08654a1b57164314031b87043104031431040314310b086b165a154b0714031652121704310b165b5717251843180314031652121704310b18781536153725140517583a1837183518386735163a85387536053 3 10 (-42498848786306) box7225_6_gram18 box7225_6_gram19
private theorem box7225_6_gram17_checked : box7225_6_gram17.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box7225_6_gram17_run box7225_6_gram17_left_eq box7225_6_gram17_right_eq box7225_6_gram18_checked box7225_6_gram19_checked

private def box7225_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram16_right.bind (run row7225Orientation.signs 4 0x6521a1835183a853))).map Grid.toRows)
private def box7225_6_gram20_run0 : Option (Grid 12) := box7225_6_gram20_run0Rows.map Grid.ofRows
private theorem box7225_6_gram20_run0_eq : (box7225_6_gram16_right.bind (run row7225Orientation.signs 4 0x6521a1835183a853)) = box7225_6_gram20_run0 := by decide +kernel

private theorem box7225_6_gram20_run : box7225_6_gram16_right.bind (run row7225Orientation.signs 4 0x6521a1835183a853) = box7225_6_gram20_run0 :=
  box7225_6_gram20_run0_eq

private def box7225_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram20_run0 0 0 3 10 (-42498848786306) false).map Grid.toRows)
private def box7225_6_gram20_left : Option (Grid 12) := box7225_6_gram20_leftRows.map Grid.ofRows
private theorem box7225_6_gram20_left_eq : splitChild? row7225Orientation.signs box7225_6_gram20_run0 0 0 3 10 (-42498848786306) false = box7225_6_gram20_left := by decide +kernel

private def box7225_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram20_run0 0 0 3 10 (-42498848786306) true).map Grid.toRows)
private def box7225_6_gram20_right : Option (Grid 12) := box7225_6_gram20_rightRows.map Grid.ofRows
private theorem box7225_6_gram20_right_eq : splitChild? row7225Orientation.signs box7225_6_gram20_run0 0 0 3 10 (-42498848786306) true = box7225_6_gram20_right := by decide +kernel

private def box7225_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram20_left.bind (run row7225Orientation.signs 8 0x8063605286a365a3a673a853a653a631))).map Grid.toRows)
private def box7225_6_gram21_run0 : Option (Grid 12) := box7225_6_gram21_run0Rows.map Grid.ofRows
private theorem box7225_6_gram21_run0_eq : (box7225_6_gram20_left.bind (run row7225Orientation.signs 8 0x8063605286a365a3a673a853a653a631)) = box7225_6_gram21_run0 := by decide +kernel

private theorem box7225_6_gram21_run : box7225_6_gram20_left.bind (run row7225Orientation.signs 8 0x8063605286a365a3a673a853a653a631) = box7225_6_gram21_run0 :=
  box7225_6_gram21_run0_eq

def box7225_6_gram21 : Tree 12 := .close 8 0x8063605286a365a3a673a853a653a631
private theorem box7225_6_gram21_checked : box7225_6_gram21.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box7225_6_gram21_run (by decide +kernel)

private def box7225_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram20_right.bind (run row7225Orientation.signs 1 0xa631))).map Grid.toRows)
private def box7225_6_gram22_run0 : Option (Grid 12) := box7225_6_gram22_run0Rows.map Grid.ofRows
private theorem box7225_6_gram22_run0_eq : (box7225_6_gram20_right.bind (run row7225Orientation.signs 1 0xa631)) = box7225_6_gram22_run0 := by decide +kernel

private theorem box7225_6_gram22_run : box7225_6_gram20_right.bind (run row7225Orientation.signs 1 0xa631) = box7225_6_gram22_run0 :=
  box7225_6_gram22_run0_eq

private def box7225_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram22_run0 0 0 0 5 (116728106636472) false).map Grid.toRows)
private def box7225_6_gram22_left : Option (Grid 12) := box7225_6_gram22_leftRows.map Grid.ofRows
private theorem box7225_6_gram22_left_eq : splitChild? row7225Orientation.signs box7225_6_gram22_run0 0 0 0 5 (116728106636472) false = box7225_6_gram22_left := by decide +kernel

private def box7225_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram22_run0 0 0 0 5 (116728106636472) true).map Grid.toRows)
private def box7225_6_gram22_right : Option (Grid 12) := box7225_6_gram22_rightRows.map Grid.ofRows
private theorem box7225_6_gram22_right_eq : splitChild? row7225Orientation.signs box7225_6_gram22_run0 0 0 0 5 (116728106636472) true = box7225_6_gram22_right := by decide +kernel

private theorem box7225_6_gram23_run : box7225_6_gram22_left.bind (run row7225Orientation.signs 0 0x0) = box7225_6_gram22_left :=
  run_from_zero row7225Orientation.signs 0 box7225_6_gram22_left

private def box7225_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram22_left 0 0 3 5 (-78285928836312) false).map Grid.toRows)
private def box7225_6_gram23_left : Option (Grid 12) := box7225_6_gram23_leftRows.map Grid.ofRows
private theorem box7225_6_gram23_left_eq : splitChild? row7225Orientation.signs box7225_6_gram22_left 0 0 3 5 (-78285928836312) false = box7225_6_gram23_left := by decide +kernel

private def box7225_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram22_left 0 0 3 5 (-78285928836312) true).map Grid.toRows)
private def box7225_6_gram23_right : Option (Grid 12) := box7225_6_gram23_rightRows.map Grid.ofRows
private theorem box7225_6_gram23_right_eq : splitChild? row7225Orientation.signs box7225_6_gram22_left 0 0 3 5 (-78285928836312) true = box7225_6_gram23_right := by decide +kernel

private def box7225_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram23_left.bind (run row7225Orientation.signs 32 0xb651b541b15454a3b571b4514351b450b165b1a454a34351432143103210b5a754a1ba71b0714251403121704310b586b165a154865354a1b5717251403165802170b187b586a154758371838653815354a17251605140516521a15487a375a3a18351835163a853))).map Grid.toRows)
private def box7225_6_gram24_run0 : Option (Grid 12) := box7225_6_gram24_run0Rows.map Grid.ofRows
private theorem box7225_6_gram24_run0_eq : (box7225_6_gram23_left.bind (run row7225Orientation.signs 32 0xb651b541b15454a3b571b4514351b450b165b1a454a34351432143103210b5a754a1ba71b0714251403121704310b586b165a154865354a1b5717251403165802170b187b586a154758371838653815354a17251605140516521a15487a375a3a18351835163a853)) = box7225_6_gram24_run0 := by decide +kernel

private def box7225_6_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram24_run0.bind (run row7225Orientation.signs 20 0xb651b541b15454a3b571b4514351b450b165b1a454a34351432143103210b5a754a1ba71b0714251))).map Grid.toRows)
private def box7225_6_gram24_run32 : Option (Grid 12) := box7225_6_gram24_run32Rows.map Grid.ofRows
private theorem box7225_6_gram24_run32_eq : (box7225_6_gram24_run0.bind (run row7225Orientation.signs 20 0xb651b541b15454a3b571b4514351b450b165b1a454a34351432143103210b5a754a1ba71b0714251)) = box7225_6_gram24_run32 := by decide +kernel

private theorem box7225_6_gram24_run : box7225_6_gram23_left.bind (run row7225Orientation.signs 52 0xb651b541b15454a3b571b4514351b450b165b1a454a34351432143103210b5a754a1ba71b0714251403121704310b586b165a154865354a1b5717251403165802170b187b586a154758371838653815354a17251605140516521a15487a375a3a18351835163a853) = box7225_6_gram24_run32 :=
  run_from_eq row7225Orientation.signs 32 20 0xb651b541b15454a3b571b4514351b450b165b1a454a34351432143103210b5a754a1ba71b0714251403121704310b586b165a154865354a1b5717251403165802170b187b586a154758371838653815354a17251605140516521a15487a375a3a18351835163a853 box7225_6_gram24_run0_eq (box7225_6_gram24_run32_eq)

def box7225_6_gram24 : Tree 12 := .close 52 0xb651b541b15454a3b571b4514351b450b165b1a454a34351432143103210b5a754a1ba71b0714251403121704310b586b165a154865354a1b5717251403165802170b187b586a154758371838653815354a17251605140516521a15487a375a3a18351835163a853
private theorem box7225_6_gram24_checked : box7225_6_gram24.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box7225_6_gram24_run (by decide +kernel)

private def box7225_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram23_right.bind (run row7225Orientation.signs 3 0x315051305183))).map Grid.toRows)
private def box7225_6_gram25_run0 : Option (Grid 12) := box7225_6_gram25_run0Rows.map Grid.ofRows
private theorem box7225_6_gram25_run0_eq : (box7225_6_gram23_right.bind (run row7225Orientation.signs 3 0x315051305183)) = box7225_6_gram25_run0 := by decide +kernel

private theorem box7225_6_gram25_run : box7225_6_gram23_right.bind (run row7225Orientation.signs 3 0x315051305183) = box7225_6_gram25_run0 :=
  box7225_6_gram25_run0_eq

def box7225_6_gram25 : Tree 12 := .close 3 0x315051305183
private theorem box7225_6_gram25_checked : box7225_6_gram25.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box7225_6_gram25_run (by decide +kernel)

def box7225_6_gram23 : Tree 12 := .split 0 0x0 3 5 (-78285928836312) box7225_6_gram24 box7225_6_gram25
private theorem box7225_6_gram23_checked : box7225_6_gram23.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box7225_6_gram23_run box7225_6_gram23_left_eq box7225_6_gram23_right_eq box7225_6_gram24_checked box7225_6_gram25_checked

private def box7225_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram22_right.bind (run row7225Orientation.signs 11 0x725165212170a2508730a0637063a653605272515120))).map Grid.toRows)
private def box7225_6_gram26_run0 : Option (Grid 12) := box7225_6_gram26_run0Rows.map Grid.ofRows
private theorem box7225_6_gram26_run0_eq : (box7225_6_gram22_right.bind (run row7225Orientation.signs 11 0x725165212170a2508730a0637063a653605272515120)) = box7225_6_gram26_run0 := by decide +kernel

private theorem box7225_6_gram26_run : box7225_6_gram22_right.bind (run row7225Orientation.signs 11 0x725165212170a2508730a0637063a653605272515120) = box7225_6_gram26_run0 :=
  box7225_6_gram26_run0_eq

private def box7225_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram26_run0 0 0 3 5 (-78285928836312) false).map Grid.toRows)
private def box7225_6_gram26_left : Option (Grid 12) := box7225_6_gram26_leftRows.map Grid.ofRows
private theorem box7225_6_gram26_left_eq : splitChild? row7225Orientation.signs box7225_6_gram26_run0 0 0 3 5 (-78285928836312) false = box7225_6_gram26_left := by decide +kernel

private def box7225_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram26_run0 0 0 3 5 (-78285928836312) true).map Grid.toRows)
private def box7225_6_gram26_right : Option (Grid 12) := box7225_6_gram26_rightRows.map Grid.ofRows
private theorem box7225_6_gram26_right_eq : splitChild? row7225Orientation.signs box7225_6_gram26_run0 0 0 3 5 (-78285928836312) true = box7225_6_gram26_right := by decide +kernel

private def box7225_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram26_left.bind (run row7225Orientation.signs 32 0xb15454a3b1727261b45143517251b570b2702170b450b586b286b086b16554a38063865372516521432142a0b87021708260a25043103210b5a7ba86b586b086a285826571835163a063a653b06254a17261725142514051403161306520b8a7b187b286a15487a375a3a183718351835163a853875386538153615360537530))).map Grid.toRows)
private def box7225_6_gram27_run0 : Option (Grid 12) := box7225_6_gram27_run0Rows.map Grid.ofRows
private theorem box7225_6_gram27_run0_eq : (box7225_6_gram26_left.bind (run row7225Orientation.signs 32 0xb15454a3b1727261b45143517251b570b2702170b450b586b286b086b16554a38063865372516521432142a0b87021708260a25043103210b5a7ba86b586b086a285826571835163a063a653b06254a17261725142514051403161306520b8a7b187b286a15487a375a3a183718351835163a853875386538153615360537530)) = box7225_6_gram27_run0 := by decide +kernel

private def box7225_6_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram27_run0.bind (run row7225Orientation.signs 32 0xb15454a3b1727261b45143517251b570b2702170b450b586b286b086b16554a38063865372516521432142a0b87021708260a25043103210b5a7ba86b586b086))).map Grid.toRows)
private def box7225_6_gram27_run32 : Option (Grid 12) := box7225_6_gram27_run32Rows.map Grid.ofRows
private theorem box7225_6_gram27_run32_eq : (box7225_6_gram27_run0.bind (run row7225Orientation.signs 32 0xb15454a3b1727261b45143517251b570b2702170b450b586b286b086b16554a38063865372516521432142a0b87021708260a25043103210b5a7ba86b586b086)) = box7225_6_gram27_run32 := by decide +kernel

private theorem box7225_6_gram27_run : box7225_6_gram26_left.bind (run row7225Orientation.signs 64 0xb15454a3b1727261b45143517251b570b2702170b450b586b286b086b16554a38063865372516521432142a0b87021708260a25043103210b5a7ba86b586b086a285826571835163a063a653b06254a17261725142514051403161306520b8a7b187b286a15487a375a3a183718351835163a853875386538153615360537530) = box7225_6_gram27_run32 :=
  run_from_eq row7225Orientation.signs 32 32 0xb15454a3b1727261b45143517251b570b2702170b450b586b286b086b16554a38063865372516521432142a0b87021708260a25043103210b5a7ba86b586b086a285826571835163a063a653b06254a17261725142514051403161306520b8a7b187b286a15487a375a3a183718351835163a853875386538153615360537530 box7225_6_gram27_run0_eq (box7225_6_gram27_run32_eq)

def box7225_6_gram27 : Tree 12 := .close 64 0xb15454a3b1727261b45143517251b570b2702170b450b586b286b086b16554a38063865372516521432142a0b87021708260a25043103210b5a7ba86b586b086a285826571835163a063a653b06254a17261725142514051403161306520b8a7b187b286a15487a375a3a183718351835163a853875386538153615360537530
private theorem box7225_6_gram27_checked : box7225_6_gram27.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box7225_6_gram27_run (by decide +kernel)

private def box7225_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram26_right.bind (run row7225Orientation.signs 32 0xa6b7ba71b165a2534031b57043103210b5a7b0867563a6537653ba7140316521b87021704310b086b1658653725140316521b870b57021704310b586b086b173b073756386537261725142514031652121704310b36540314310b586b37671838653765361537261725140514031652121707250b8a787a375a3a18351837563a85361536053))).map Grid.toRows)
private def box7225_6_gram28_run0 : Option (Grid 12) := box7225_6_gram28_run0Rows.map Grid.ofRows
private theorem box7225_6_gram28_run0_eq : (box7225_6_gram26_right.bind (run row7225Orientation.signs 32 0xa6b7ba71b165a2534031b57043103210b5a7b0867563a6537653ba7140316521b87021704310b086b1658653725140316521b870b57021704310b586b086b173b073756386537261725142514031652121704310b36540314310b586b37671838653765361537261725140514031652121707250b8a787a375a3a18351837563a85361536053)) = box7225_6_gram28_run0 := by decide +kernel

private def box7225_6_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram28_run0.bind (run row7225Orientation.signs 32 0xa6b7ba71b165a2534031b57043103210b5a7b0867563a6537653ba7140316521b87021704310b086b1658653725140316521b870b57021704310b586b086b173b07375638653))).map Grid.toRows)
private def box7225_6_gram28_run32 : Option (Grid 12) := box7225_6_gram28_run32Rows.map Grid.ofRows
private theorem box7225_6_gram28_run32_eq : (box7225_6_gram28_run0.bind (run row7225Orientation.signs 32 0xa6b7ba71b165a2534031b57043103210b5a7b0867563a6537653ba7140316521b87021704310b086b1658653725140316521b870b57021704310b586b086b173b07375638653)) = box7225_6_gram28_run32 := by decide +kernel

private def box7225_6_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram28_run32.bind (run row7225Orientation.signs 3 0xa6b7ba71b165))).map Grid.toRows)
private def box7225_6_gram28_run64 : Option (Grid 12) := box7225_6_gram28_run64Rows.map Grid.ofRows
private theorem box7225_6_gram28_run64_eq : (box7225_6_gram28_run32.bind (run row7225Orientation.signs 3 0xa6b7ba71b165)) = box7225_6_gram28_run64 := by decide +kernel

private theorem box7225_6_gram28_run : box7225_6_gram26_right.bind (run row7225Orientation.signs 67 0xa6b7ba71b165a2534031b57043103210b5a7b0867563a6537653ba7140316521b87021704310b086b1658653725140316521b870b57021704310b586b086b173b073756386537261725142514031652121704310b36540314310b586b37671838653765361537261725140514031652121707250b8a787a375a3a18351837563a85361536053) = box7225_6_gram28_run64 :=
  run_from_eq row7225Orientation.signs 32 35 0xa6b7ba71b165a2534031b57043103210b5a7b0867563a6537653ba7140316521b87021704310b086b1658653725140316521b870b57021704310b586b086b173b073756386537261725142514031652121704310b36540314310b586b37671838653765361537261725140514031652121707250b8a787a375a3a18351837563a85361536053 box7225_6_gram28_run0_eq (run_from_eq row7225Orientation.signs 32 3 0xa6b7ba71b165a2534031b57043103210b5a7b0867563a6537653ba7140316521b87021704310b086b1658653725140316521b870b57021704310b586b086b173b07375638653 box7225_6_gram28_run32_eq (box7225_6_gram28_run64_eq))

private def box7225_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram28_run64 0 0 3 10 (-31281478436142) false).map Grid.toRows)
private def box7225_6_gram28_left : Option (Grid 12) := box7225_6_gram28_leftRows.map Grid.ofRows
private theorem box7225_6_gram28_left_eq : splitChild? row7225Orientation.signs box7225_6_gram28_run64 0 0 3 10 (-31281478436142) false = box7225_6_gram28_left := by decide +kernel

private def box7225_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram28_run64 0 0 3 10 (-31281478436142) true).map Grid.toRows)
private def box7225_6_gram28_right : Option (Grid 12) := box7225_6_gram28_rightRows.map Grid.ofRows
private theorem box7225_6_gram28_right_eq : splitChild? row7225Orientation.signs box7225_6_gram28_run64 0 0 3 10 (-31281478436142) true = box7225_6_gram28_right := by decide +kernel

private def box7225_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram28_left.bind (run row7225Orientation.signs 10 0x321021863285826586a365a382a3a673a853a253))).map Grid.toRows)
private def box7225_6_gram29_run0 : Option (Grid 12) := box7225_6_gram29_run0Rows.map Grid.ofRows
private theorem box7225_6_gram29_run0_eq : (box7225_6_gram28_left.bind (run row7225Orientation.signs 10 0x321021863285826586a365a382a3a673a853a253)) = box7225_6_gram29_run0 := by decide +kernel

private theorem box7225_6_gram29_run : box7225_6_gram28_left.bind (run row7225Orientation.signs 10 0x321021863285826586a365a382a3a673a853a253) = box7225_6_gram29_run0 :=
  box7225_6_gram29_run0_eq

def box7225_6_gram29 : Tree 12 := .close 10 0x321021863285826586a365a382a3a673a853a253
private theorem box7225_6_gram29_checked : box7225_6_gram29.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram28_left = true :=
  Tree.checkToFrom_close_eq box7225_6_gram29_run (by decide +kernel)

private def box7225_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram28_right.bind (run row7225Orientation.signs 19 0xb15454a3b563b453b1724351b365b16554a3432154a042a04310b5a7b3a775a340a3ba73a063))).map Grid.toRows)
private def box7225_6_gram30_run0 : Option (Grid 12) := box7225_6_gram30_run0Rows.map Grid.ofRows
private theorem box7225_6_gram30_run0_eq : (box7225_6_gram28_right.bind (run row7225Orientation.signs 19 0xb15454a3b563b453b1724351b365b16554a3432154a042a04310b5a7b3a775a340a3ba73a063)) = box7225_6_gram30_run0 := by decide +kernel

private theorem box7225_6_gram30_run : box7225_6_gram28_right.bind (run row7225Orientation.signs 19 0xb15454a3b563b453b1724351b365b16554a3432154a042a04310b5a7b3a775a340a3ba73a063) = box7225_6_gram30_run0 :=
  box7225_6_gram30_run0_eq

def box7225_6_gram30 : Tree 12 := .close 19 0xb15454a3b563b453b1724351b365b16554a3432154a042a04310b5a7b3a775a340a3ba73a063
private theorem box7225_6_gram30_checked : box7225_6_gram30.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box7225_6_gram30_run (by decide +kernel)

def box7225_6_gram28 : Tree 12 := .split 67 0xa6b7ba71b165a2534031b57043103210b5a7b0867563a6537653ba7140316521b87021704310b086b1658653725140316521b870b57021704310b586b086b173b073756386537261725142514031652121704310b36540314310b586b37671838653765361537261725140514031652121707250b8a787a375a3a18351837563a85361536053 3 10 (-31281478436142) box7225_6_gram29 box7225_6_gram30
private theorem box7225_6_gram28_checked : box7225_6_gram28.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram26_right = true :=
  Tree.checkToFrom_split_eq box7225_6_gram28_run box7225_6_gram28_left_eq box7225_6_gram28_right_eq box7225_6_gram29_checked box7225_6_gram30_checked

def box7225_6_gram26 : Tree 12 := .split 11 0x725165212170a2508730a0637063a653605272515120 3 5 (-78285928836312) box7225_6_gram27 box7225_6_gram28
private theorem box7225_6_gram26_checked : box7225_6_gram26.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box7225_6_gram26_run box7225_6_gram26_left_eq box7225_6_gram26_right_eq box7225_6_gram27_checked box7225_6_gram28_checked

def box7225_6_gram22 : Tree 12 := .split 1 0xa631 0 5 (116728106636472) box7225_6_gram23 box7225_6_gram26
private theorem box7225_6_gram22_checked : box7225_6_gram22.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box7225_6_gram22_run box7225_6_gram22_left_eq box7225_6_gram22_right_eq box7225_6_gram23_checked box7225_6_gram26_checked

def box7225_6_gram20 : Tree 12 := .split 4 0x6521a1835183a853 3 10 (-42498848786306) box7225_6_gram21 box7225_6_gram22
private theorem box7225_6_gram20_checked : box7225_6_gram20.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box7225_6_gram20_run box7225_6_gram20_left_eq box7225_6_gram20_right_eq box7225_6_gram21_checked box7225_6_gram22_checked

def box7225_6_gram16 : Tree 12 := .split 0 0x0 3 5 (-89930292986378) box7225_6_gram17 box7225_6_gram20
private theorem box7225_6_gram16_checked : box7225_6_gram16.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box7225_6_gram16_run box7225_6_gram16_left_eq box7225_6_gram16_right_eq box7225_6_gram17_checked box7225_6_gram20_checked

private def box7225_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram15_right.bind (run row7225Orientation.signs 2 0x60536052))).map Grid.toRows)
private def box7225_6_gram31_run0 : Option (Grid 12) := box7225_6_gram31_run0Rows.map Grid.ofRows
private theorem box7225_6_gram31_run0_eq : (box7225_6_gram15_right.bind (run row7225Orientation.signs 2 0x60536052)) = box7225_6_gram31_run0 := by decide +kernel

private theorem box7225_6_gram31_run : box7225_6_gram15_right.bind (run row7225Orientation.signs 2 0x60536052) = box7225_6_gram31_run0 :=
  box7225_6_gram31_run0_eq

def box7225_6_gram31 : Tree 12 := .close 2 0x60536052
private theorem box7225_6_gram31_checked : box7225_6_gram31.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box7225_6_gram31_run (by decide +kernel)

def box7225_6_gram15 : Tree 12 := .split 1 0xa073 0 5 (136060906346571) box7225_6_gram16 box7225_6_gram31
private theorem box7225_6_gram15_checked : box7225_6_gram15.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box7225_6_gram15_run box7225_6_gram15_left_eq box7225_6_gram15_right_eq box7225_6_gram16_checked box7225_6_gram31_checked

def box7225_6_gram13 : Tree 12 := .split 3 0x652175835163 3 10 (-64933589486634) box7225_6_gram14 box7225_6_gram15
private theorem box7225_6_gram13_checked : box7225_6_gram13.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box7225_6_gram13_run box7225_6_gram13_left_eq box7225_6_gram13_right_eq box7225_6_gram14_checked box7225_6_gram15_checked

private theorem box7225_6_gram32_run : box7225_6_gram12_right.bind (run row7225Orientation.signs 0 0x0) = box7225_6_gram12_right :=
  run_from_zero row7225Orientation.signs 0 box7225_6_gram12_right

private def box7225_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram12_right 0 0 3 10 (-64933589486634) false).map Grid.toRows)
private def box7225_6_gram32_left : Option (Grid 12) := box7225_6_gram32_leftRows.map Grid.ofRows
private theorem box7225_6_gram32_left_eq : splitChild? row7225Orientation.signs box7225_6_gram12_right 0 0 3 10 (-64933589486634) false = box7225_6_gram32_left := by decide +kernel

private def box7225_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram12_right 0 0 3 10 (-64933589486634) true).map Grid.toRows)
private def box7225_6_gram32_right : Option (Grid 12) := box7225_6_gram32_rightRows.map Grid.ofRows
private theorem box7225_6_gram32_right_eq : splitChild? row7225Orientation.signs box7225_6_gram12_right 0 0 3 10 (-64933589486634) true = box7225_6_gram32_right := by decide +kernel

private def box7225_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram32_left.bind (run row7225Orientation.signs 14 0x7052726172515021217051a6a685a16372517521652175a3a873a673))).map Grid.toRows)
private def box7225_6_gram33_run0 : Option (Grid 12) := box7225_6_gram33_run0Rows.map Grid.ofRows
private theorem box7225_6_gram33_run0_eq : (box7225_6_gram32_left.bind (run row7225Orientation.signs 14 0x7052726172515021217051a6a685a16372517521652175a3a873a673)) = box7225_6_gram33_run0 := by decide +kernel

private theorem box7225_6_gram33_run : box7225_6_gram32_left.bind (run row7225Orientation.signs 14 0x7052726172515021217051a6a685a16372517521652175a3a873a673) = box7225_6_gram33_run0 :=
  box7225_6_gram33_run0_eq

def box7225_6_gram33 : Tree 12 := .close 14 0x7052726172515021217051a6a685a16372517521652175a3a873a673
private theorem box7225_6_gram33_checked : box7225_6_gram33.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box7225_6_gram33_run (by decide +kernel)

private def box7225_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram32_right.bind (run row7225Orientation.signs 1 0xa853))).map Grid.toRows)
private def box7225_6_gram34_run0 : Option (Grid 12) := box7225_6_gram34_run0Rows.map Grid.ofRows
private theorem box7225_6_gram34_run0_eq : (box7225_6_gram32_right.bind (run row7225Orientation.signs 1 0xa853)) = box7225_6_gram34_run0 := by decide +kernel

private theorem box7225_6_gram34_run : box7225_6_gram32_right.bind (run row7225Orientation.signs 1 0xa853) = box7225_6_gram34_run0 :=
  box7225_6_gram34_run0_eq

private def box7225_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram34_run0 0 0 0 5 (136060906346571) false).map Grid.toRows)
private def box7225_6_gram34_left : Option (Grid 12) := box7225_6_gram34_leftRows.map Grid.ofRows
private theorem box7225_6_gram34_left_eq : splitChild? row7225Orientation.signs box7225_6_gram34_run0 0 0 0 5 (136060906346571) false = box7225_6_gram34_left := by decide +kernel

private def box7225_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram34_run0 0 0 0 5 (136060906346571) true).map Grid.toRows)
private def box7225_6_gram34_right : Option (Grid 12) := box7225_6_gram34_rightRows.map Grid.ofRows
private theorem box7225_6_gram34_right_eq : splitChild? row7225Orientation.signs box7225_6_gram34_run0 0 0 0 5 (136060906346571) true = box7225_6_gram34_right := by decide +kernel

private theorem box7225_6_gram35_run : box7225_6_gram34_left.bind (run row7225Orientation.signs 0 0x0) = box7225_6_gram34_left :=
  run_from_zero row7225Orientation.signs 0 box7225_6_gram34_left

private def box7225_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram34_left 0 0 3 5 (-43352836386112) false).map Grid.toRows)
private def box7225_6_gram35_left : Option (Grid 12) := box7225_6_gram35_leftRows.map Grid.ofRows
private theorem box7225_6_gram35_left_eq : splitChild? row7225Orientation.signs box7225_6_gram34_left 0 0 3 5 (-43352836386112) false = box7225_6_gram35_left := by decide +kernel

private def box7225_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram34_left 0 0 3 5 (-43352836386112) true).map Grid.toRows)
private def box7225_6_gram35_right : Option (Grid 12) := box7225_6_gram35_rightRows.map Grid.ofRows
private theorem box7225_6_gram35_right_eq : splitChild? row7225Orientation.signs box7225_6_gram34_left 0 0 3 5 (-43352836386112) true = box7225_6_gram35_right := by decide +kernel

private def box7225_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram35_left.bind (run row7225Orientation.signs 3 0x652151835163))).map Grid.toRows)
private def box7225_6_gram36_run0 : Option (Grid 12) := box7225_6_gram36_run0Rows.map Grid.ofRows
private theorem box7225_6_gram36_run0_eq : (box7225_6_gram35_left.bind (run row7225Orientation.signs 3 0x652151835163)) = box7225_6_gram36_run0 := by decide +kernel

private theorem box7225_6_gram36_run : box7225_6_gram35_left.bind (run row7225Orientation.signs 3 0x652151835163) = box7225_6_gram36_run0 :=
  box7225_6_gram36_run0_eq

private def box7225_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram36_run0 0 0 3 10 (-42498848786306) false).map Grid.toRows)
private def box7225_6_gram36_left : Option (Grid 12) := box7225_6_gram36_leftRows.map Grid.ofRows
private theorem box7225_6_gram36_left_eq : splitChild? row7225Orientation.signs box7225_6_gram36_run0 0 0 3 10 (-42498848786306) false = box7225_6_gram36_left := by decide +kernel

private def box7225_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram36_run0 0 0 3 10 (-42498848786306) true).map Grid.toRows)
private def box7225_6_gram36_right : Option (Grid 12) := box7225_6_gram36_rightRows.map Grid.ofRows
private theorem box7225_6_gram36_right_eq : splitChild? row7225Orientation.signs box7225_6_gram36_run0 0 0 3 10 (-42498848786306) true = box7225_6_gram36_right := by decide +kernel

private def box7225_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram36_left.bind (run row7225Orientation.signs 21 0x20858265806565a3608386738273a65350626052657175617651725165215170a68587a375a3a673a853))).map Grid.toRows)
private def box7225_6_gram37_run0 : Option (Grid 12) := box7225_6_gram37_run0Rows.map Grid.ofRows
private theorem box7225_6_gram37_run0_eq : (box7225_6_gram36_left.bind (run row7225Orientation.signs 21 0x20858265806565a3608386738273a65350626052657175617651725165215170a68587a375a3a673a853)) = box7225_6_gram37_run0 := by decide +kernel

private theorem box7225_6_gram37_run : box7225_6_gram36_left.bind (run row7225Orientation.signs 21 0x20858265806565a3608386738273a65350626052657175617651725165215170a68587a375a3a673a853) = box7225_6_gram37_run0 :=
  box7225_6_gram37_run0_eq

def box7225_6_gram37 : Tree 12 := .close 21 0x20858265806565a3608386738273a65350626052657175617651725165215170a68587a375a3a673a853
private theorem box7225_6_gram37_checked : box7225_6_gram37.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram36_left = true :=
  Tree.checkToFrom_close_eq box7225_6_gram37_run (by decide +kernel)

private def box7225_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram36_right.bind (run row7225Orientation.signs 2 0x517075a3))).map Grid.toRows)
private def box7225_6_gram38_run0 : Option (Grid 12) := box7225_6_gram38_run0Rows.map Grid.ofRows
private theorem box7225_6_gram38_run0_eq : (box7225_6_gram36_right.bind (run row7225Orientation.signs 2 0x517075a3)) = box7225_6_gram38_run0 := by decide +kernel

private theorem box7225_6_gram38_run : box7225_6_gram36_right.bind (run row7225Orientation.signs 2 0x517075a3) = box7225_6_gram38_run0 :=
  box7225_6_gram38_run0_eq

private def box7225_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram38_run0 0 0 0 5 (116728106636472) false).map Grid.toRows)
private def box7225_6_gram38_left : Option (Grid 12) := box7225_6_gram38_leftRows.map Grid.ofRows
private theorem box7225_6_gram38_left_eq : splitChild? row7225Orientation.signs box7225_6_gram38_run0 0 0 0 5 (116728106636472) false = box7225_6_gram38_left := by decide +kernel

private def box7225_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram38_run0 0 0 0 5 (116728106636472) true).map Grid.toRows)
private def box7225_6_gram38_right : Option (Grid 12) := box7225_6_gram38_rightRows.map Grid.ofRows
private theorem box7225_6_gram38_right_eq : splitChild? row7225Orientation.signs box7225_6_gram38_run0 0 0 0 5 (116728106636472) true = box7225_6_gram38_right := by decide +kernel

private def box7225_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram38_left.bind (run row7225Orientation.signs 9 0x513053205120321021533251503121505130))).map Grid.toRows)
private def box7225_6_gram39_run0 : Option (Grid 12) := box7225_6_gram39_run0Rows.map Grid.ofRows
private theorem box7225_6_gram39_run0_eq : (box7225_6_gram38_left.bind (run row7225Orientation.signs 9 0x513053205120321021533251503121505130)) = box7225_6_gram39_run0 := by decide +kernel

private theorem box7225_6_gram39_run : box7225_6_gram38_left.bind (run row7225Orientation.signs 9 0x513053205120321021533251503121505130) = box7225_6_gram39_run0 :=
  box7225_6_gram39_run0_eq

def box7225_6_gram39 : Tree 12 := .close 9 0x513053205120321021533251503121505130
private theorem box7225_6_gram39_checked : box7225_6_gram39.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box7225_6_gram39_run (by decide +kernel)

private def box7225_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram38_right.bind (run row7225Orientation.signs 15 0xb1633210b365b376b5737563765365215170217072507063605272515120))).map Grid.toRows)
private def box7225_6_gram40_run0 : Option (Grid 12) := box7225_6_gram40_run0Rows.map Grid.ofRows
private theorem box7225_6_gram40_run0_eq : (box7225_6_gram38_right.bind (run row7225Orientation.signs 15 0xb1633210b365b376b5737563765365215170217072507063605272515120)) = box7225_6_gram40_run0 := by decide +kernel

private theorem box7225_6_gram40_run : box7225_6_gram38_right.bind (run row7225Orientation.signs 15 0xb1633210b365b376b5737563765365215170217072507063605272515120) = box7225_6_gram40_run0 :=
  box7225_6_gram40_run0_eq

private def box7225_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram40_run0 0 0 3 5 (-54997200536179) false).map Grid.toRows)
private def box7225_6_gram40_left : Option (Grid 12) := box7225_6_gram40_leftRows.map Grid.ofRows
private theorem box7225_6_gram40_left_eq : splitChild? row7225Orientation.signs box7225_6_gram40_run0 0 0 3 5 (-54997200536179) false = box7225_6_gram40_left := by decide +kernel

private def box7225_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram40_run0 0 0 3 5 (-54997200536179) true).map Grid.toRows)
private def box7225_6_gram40_right : Option (Grid 12) := box7225_6_gram40_rightRows.map Grid.ofRows
private theorem box7225_6_gram40_right_eq : splitChild? row7225Orientation.signs box7225_6_gram40_run0 0 0 3 5 (-54997200536179) true = box7225_6_gram40_right := by decide +kernel

private def box7225_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram40_left.bind (run row7225Orientation.signs 32 0xb36521703210b5a3ba737563a653a253a0527261425140316521217043103210a6b7b365b5a3ba737653a25372613261725140316521217043103210b365b5a3ba73726172514031652121704310b365b5a3ba73726172514051403165215170b365b5a375a3))).map Grid.toRows)
private def box7225_6_gram41_run0 : Option (Grid 12) := box7225_6_gram41_run0Rows.map Grid.ofRows
private theorem box7225_6_gram41_run0_eq : (box7225_6_gram40_left.bind (run row7225Orientation.signs 32 0xb36521703210b5a3ba737563a653a253a0527261425140316521217043103210a6b7b365b5a3ba737653a25372613261725140316521217043103210b365b5a3ba73726172514031652121704310b365b5a3ba73726172514051403165215170b365b5a375a3)) = box7225_6_gram41_run0 := by decide +kernel

private def box7225_6_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram41_run0.bind (run row7225Orientation.signs 19 0xb36521703210b5a3ba737563a653a253a0527261425140316521217043103210a6b7b365b5a3))).map Grid.toRows)
private def box7225_6_gram41_run32 : Option (Grid 12) := box7225_6_gram41_run32Rows.map Grid.ofRows
private theorem box7225_6_gram41_run32_eq : (box7225_6_gram41_run0.bind (run row7225Orientation.signs 19 0xb36521703210b5a3ba737563a653a253a0527261425140316521217043103210a6b7b365b5a3)) = box7225_6_gram41_run32 := by decide +kernel

private theorem box7225_6_gram41_run : box7225_6_gram40_left.bind (run row7225Orientation.signs 51 0xb36521703210b5a3ba737563a653a253a0527261425140316521217043103210a6b7b365b5a3ba737653a25372613261725140316521217043103210b365b5a3ba73726172514031652121704310b365b5a3ba73726172514051403165215170b365b5a375a3) = box7225_6_gram41_run32 :=
  run_from_eq row7225Orientation.signs 32 19 0xb36521703210b5a3ba737563a653a253a0527261425140316521217043103210a6b7b365b5a3ba737653a25372613261725140316521217043103210b365b5a3ba73726172514031652121704310b365b5a3ba73726172514051403165215170b365b5a375a3 box7225_6_gram41_run0_eq (box7225_6_gram41_run32_eq)

private def box7225_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram41_run32 0 0 3 10 (-31281478436142) false).map Grid.toRows)
private def box7225_6_gram41_left : Option (Grid 12) := box7225_6_gram41_leftRows.map Grid.ofRows
private theorem box7225_6_gram41_left_eq : splitChild? row7225Orientation.signs box7225_6_gram41_run32 0 0 3 10 (-31281478436142) false = box7225_6_gram41_left := by decide +kernel

private def box7225_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_6_gram41_run32 0 0 3 10 (-31281478436142) true).map Grid.toRows)
private def box7225_6_gram41_right : Option (Grid 12) := box7225_6_gram41_rightRows.map Grid.ofRows
private theorem box7225_6_gram41_right_eq : splitChild? row7225Orientation.signs box7225_6_gram41_run32 0 0 3 10 (-31281478436142) true = box7225_6_gram41_right := by decide +kernel

private def box7225_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram41_left.bind (run row7225Orientation.signs 3 0x216565a3a673))).map Grid.toRows)
private def box7225_6_gram42_run0 : Option (Grid 12) := box7225_6_gram42_run0Rows.map Grid.ofRows
private theorem box7225_6_gram42_run0_eq : (box7225_6_gram41_left.bind (run row7225Orientation.signs 3 0x216565a3a673)) = box7225_6_gram42_run0 := by decide +kernel

private theorem box7225_6_gram42_run : box7225_6_gram41_left.bind (run row7225Orientation.signs 3 0x216565a3a673) = box7225_6_gram42_run0 :=
  box7225_6_gram42_run0_eq

def box7225_6_gram42 : Tree 12 := .close 3 0x216565a3a673
private theorem box7225_6_gram42_checked : box7225_6_gram42.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram41_left = true :=
  Tree.checkToFrom_close_eq box7225_6_gram42_run (by decide +kernel)

private def box7225_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram41_right.bind (run row7225Orientation.signs 25 0xb154b4a354a3ba73b453432154a042a04310b5a7b3a7a285b3658265b16586a3b5a340a3ba73b573a063a853b17240314310))).map Grid.toRows)
private def box7225_6_gram43_run0 : Option (Grid 12) := box7225_6_gram43_run0Rows.map Grid.ofRows
private theorem box7225_6_gram43_run0_eq : (box7225_6_gram41_right.bind (run row7225Orientation.signs 25 0xb154b4a354a3ba73b453432154a042a04310b5a7b3a7a285b3658265b16586a3b5a340a3ba73b573a063a853b17240314310)) = box7225_6_gram43_run0 := by decide +kernel

private theorem box7225_6_gram43_run : box7225_6_gram41_right.bind (run row7225Orientation.signs 25 0xb154b4a354a3ba73b453432154a042a04310b5a7b3a7a285b3658265b16586a3b5a340a3ba73b573a063a853b17240314310) = box7225_6_gram43_run0 :=
  box7225_6_gram43_run0_eq

def box7225_6_gram43 : Tree 12 := .close 25 0xb154b4a354a3ba73b453432154a042a04310b5a7b3a7a285b3658265b16586a3b5a340a3ba73b573a063a853b17240314310
private theorem box7225_6_gram43_checked : box7225_6_gram43.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box7225_6_gram43_run (by decide +kernel)

def box7225_6_gram41 : Tree 12 := .split 51 0xb36521703210b5a3ba737563a653a253a0527261425140316521217043103210a6b7b365b5a3ba737653a25372613261725140316521217043103210b365b5a3ba73726172514031652121704310b365b5a3ba73726172514051403165215170b365b5a375a3 3 10 (-31281478436142) box7225_6_gram42 box7225_6_gram43
private theorem box7225_6_gram41_checked : box7225_6_gram41.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram40_left = true :=
  Tree.checkToFrom_split_eq box7225_6_gram41_run box7225_6_gram41_left_eq box7225_6_gram41_right_eq box7225_6_gram42_checked box7225_6_gram43_checked

private def box7225_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram40_right.bind (run row7225Orientation.signs 3 0x205332515130))).map Grid.toRows)
private def box7225_6_gram44_run0 : Option (Grid 12) := box7225_6_gram44_run0Rows.map Grid.ofRows
private theorem box7225_6_gram44_run0_eq : (box7225_6_gram40_right.bind (run row7225Orientation.signs 3 0x205332515130)) = box7225_6_gram44_run0 := by decide +kernel

private theorem box7225_6_gram44_run : box7225_6_gram40_right.bind (run row7225Orientation.signs 3 0x205332515130) = box7225_6_gram44_run0 :=
  box7225_6_gram44_run0_eq

def box7225_6_gram44 : Tree 12 := .close 3 0x205332515130
private theorem box7225_6_gram44_checked : box7225_6_gram44.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram40_right = true :=
  Tree.checkToFrom_close_eq box7225_6_gram44_run (by decide +kernel)

def box7225_6_gram40 : Tree 12 := .split 15 0xb1633210b365b376b5737563765365215170217072507063605272515120 3 5 (-54997200536179) box7225_6_gram41 box7225_6_gram44
private theorem box7225_6_gram40_checked : box7225_6_gram40.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram38_right = true :=
  Tree.checkToFrom_split_eq box7225_6_gram40_run box7225_6_gram40_left_eq box7225_6_gram40_right_eq box7225_6_gram41_checked box7225_6_gram44_checked

def box7225_6_gram38 : Tree 12 := .split 2 0x517075a3 0 5 (116728106636472) box7225_6_gram39 box7225_6_gram40
private theorem box7225_6_gram38_checked : box7225_6_gram38.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram36_right = true :=
  Tree.checkToFrom_split_eq box7225_6_gram38_run box7225_6_gram38_left_eq box7225_6_gram38_right_eq box7225_6_gram39_checked box7225_6_gram40_checked

def box7225_6_gram36 : Tree 12 := .split 3 0x652151835163 3 10 (-42498848786306) box7225_6_gram37 box7225_6_gram38
private theorem box7225_6_gram36_checked : box7225_6_gram36.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram35_left = true :=
  Tree.checkToFrom_split_eq box7225_6_gram36_run box7225_6_gram36_left_eq box7225_6_gram36_right_eq box7225_6_gram37_checked box7225_6_gram38_checked

private def box7225_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram35_right.bind (run row7225Orientation.signs 6 0x513232515130517075a35183))).map Grid.toRows)
private def box7225_6_gram45_run0 : Option (Grid 12) := box7225_6_gram45_run0Rows.map Grid.ofRows
private theorem box7225_6_gram45_run0_eq : (box7225_6_gram35_right.bind (run row7225Orientation.signs 6 0x513232515130517075a35183)) = box7225_6_gram45_run0 := by decide +kernel

private theorem box7225_6_gram45_run : box7225_6_gram35_right.bind (run row7225Orientation.signs 6 0x513232515130517075a35183) = box7225_6_gram45_run0 :=
  box7225_6_gram45_run0_eq

def box7225_6_gram45 : Tree 12 := .close 6 0x513232515130517075a35183
private theorem box7225_6_gram45_checked : box7225_6_gram45.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram35_right = true :=
  Tree.checkToFrom_close_eq box7225_6_gram45_run (by decide +kernel)

def box7225_6_gram35 : Tree 12 := .split 0 0x0 3 5 (-43352836386112) box7225_6_gram36 box7225_6_gram45
private theorem box7225_6_gram35_checked : box7225_6_gram35.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram34_left = true :=
  Tree.checkToFrom_split_eq box7225_6_gram35_run box7225_6_gram35_left_eq box7225_6_gram35_right_eq box7225_6_gram36_checked box7225_6_gram45_checked

private def box7225_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram34_right.bind (run row7225Orientation.signs 32 0xb165b1a451a4b5a3a1635163a653b45343a2536254b154a142a1ba71b571a2617521652142a0326051607230613021303210a6b7b365a365b165a165b5a3a163a653a253b172536250626032ba71b571726172514031752165213260516076307230613021303210a6b7ba86a285a865b365b165a165b5a375a3a063ba53a653b172536250626032b571725175216521b870b270326051608730723071306130213076103210a6b7b286b365b1657063ba535062603282617261652121303210b5865186b3656521b380b870b57021303210b1875186b086a68581636521b8702170326087306130761080637063b062a052605275215120))).map Grid.toRows)
private def box7225_6_gram46_run0 : Option (Grid 12) := box7225_6_gram46_run0Rows.map Grid.ofRows
private theorem box7225_6_gram46_run0_eq : (box7225_6_gram34_right.bind (run row7225Orientation.signs 32 0xb165b1a451a4b5a3a1635163a653b45343a2536254b154a142a1ba71b571a2617521652142a0326051607230613021303210a6b7b365a365b165a165b5a3a163a653a253b172536250626032ba71b571726172514031752165213260516076307230613021303210a6b7ba86a285a865b365b165a165b5a375a3a063ba53a653b172536250626032b571725175216521b870b270326051608730723071306130213076103210a6b7b286b365b1657063ba535062603282617261652121303210b5865186b3656521b380b870b57021303210b1875186b086a68581636521b8702170326087306130761080637063b062a052605275215120)) = box7225_6_gram46_run0 := by decide +kernel

private def box7225_6_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram46_run0.bind (run row7225Orientation.signs 32 0xb165b1a451a4b5a3a1635163a653b45343a2536254b154a142a1ba71b571a2617521652142a0326051607230613021303210a6b7b365a365b165a165b5a3a163a653a253b172536250626032ba71b571726172514031752165213260516076307230613021303210a6b7ba86a285a865b365b165a165b5a375a3a063ba53a653b172536250626032b571725175216521b870b270326051608730723071306130213076103210a6b7b286b365b1657063ba53506260328261))).map Grid.toRows)
private def box7225_6_gram46_run32 : Option (Grid 12) := box7225_6_gram46_run32Rows.map Grid.ofRows
private theorem box7225_6_gram46_run32_eq : (box7225_6_gram46_run0.bind (run row7225Orientation.signs 32 0xb165b1a451a4b5a3a1635163a653b45343a2536254b154a142a1ba71b571a2617521652142a0326051607230613021303210a6b7b365a365b165a165b5a3a163a653a253b172536250626032ba71b571726172514031752165213260516076307230613021303210a6b7ba86a285a865b365b165a165b5a375a3a063ba53a653b172536250626032b571725175216521b870b270326051608730723071306130213076103210a6b7b286b365b1657063ba53506260328261)) = box7225_6_gram46_run32 := by decide +kernel

private def box7225_6_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram46_run32.bind (run row7225Orientation.signs 32 0xb165b1a451a4b5a3a1635163a653b45343a2536254b154a142a1ba71b571a2617521652142a0326051607230613021303210a6b7b365a365b165a165b5a3a163a653a253b172536250626032ba71b571726172514031752165213260516076307230613021303210a6b7ba86a285a865b365b165a165b5a3))).map Grid.toRows)
private def box7225_6_gram46_run64 : Option (Grid 12) := box7225_6_gram46_run64Rows.map Grid.ofRows
private theorem box7225_6_gram46_run64_eq : (box7225_6_gram46_run32.bind (run row7225Orientation.signs 32 0xb165b1a451a4b5a3a1635163a653b45343a2536254b154a142a1ba71b571a2617521652142a0326051607230613021303210a6b7b365a365b165a165b5a3a163a653a253b172536250626032ba71b571726172514031752165213260516076307230613021303210a6b7ba86a285a865b365b165a165b5a3)) = box7225_6_gram46_run64 := by decide +kernel

private def box7225_6_gram46_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_6_gram46_run64.bind (run row7225Orientation.signs 28 0xb165b1a451a4b5a3a1635163a653b45343a2536254b154a142a1ba71b571a2617521652142a0326051607230613021303210a6b7b365a365))).map Grid.toRows)
private def box7225_6_gram46_run96 : Option (Grid 12) := box7225_6_gram46_run96Rows.map Grid.ofRows
private theorem box7225_6_gram46_run96_eq : (box7225_6_gram46_run64.bind (run row7225Orientation.signs 28 0xb165b1a451a4b5a3a1635163a653b45343a2536254b154a142a1ba71b571a2617521652142a0326051607230613021303210a6b7b365a365)) = box7225_6_gram46_run96 := by decide +kernel

private theorem box7225_6_gram46_run : box7225_6_gram34_right.bind (run row7225Orientation.signs 124 0xb165b1a451a4b5a3a1635163a653b45343a2536254b154a142a1ba71b571a2617521652142a0326051607230613021303210a6b7b365a365b165a165b5a3a163a653a253b172536250626032ba71b571726172514031752165213260516076307230613021303210a6b7ba86a285a865b365b165a165b5a375a3a063ba53a653b172536250626032b571725175216521b870b270326051608730723071306130213076103210a6b7b286b365b1657063ba535062603282617261652121303210b5865186b3656521b380b870b57021303210b1875186b086a68581636521b8702170326087306130761080637063b062a052605275215120) = box7225_6_gram46_run96 :=
  run_from_eq row7225Orientation.signs 32 92 0xb165b1a451a4b5a3a1635163a653b45343a2536254b154a142a1ba71b571a2617521652142a0326051607230613021303210a6b7b365a365b165a165b5a3a163a653a253b172536250626032ba71b571726172514031752165213260516076307230613021303210a6b7ba86a285a865b365b165a165b5a375a3a063ba53a653b172536250626032b571725175216521b870b270326051608730723071306130213076103210a6b7b286b365b1657063ba535062603282617261652121303210b5865186b3656521b380b870b57021303210b1875186b086a68581636521b8702170326087306130761080637063b062a052605275215120 box7225_6_gram46_run0_eq (run_from_eq row7225Orientation.signs 32 60 0xb165b1a451a4b5a3a1635163a653b45343a2536254b154a142a1ba71b571a2617521652142a0326051607230613021303210a6b7b365a365b165a165b5a3a163a653a253b172536250626032ba71b571726172514031752165213260516076307230613021303210a6b7ba86a285a865b365b165a165b5a375a3a063ba53a653b172536250626032b571725175216521b870b270326051608730723071306130213076103210a6b7b286b365b1657063ba53506260328261 box7225_6_gram46_run32_eq (run_from_eq row7225Orientation.signs 32 28 0xb165b1a451a4b5a3a1635163a653b45343a2536254b154a142a1ba71b571a2617521652142a0326051607230613021303210a6b7b365a365b165a165b5a3a163a653a253b172536250626032ba71b571726172514031752165213260516076307230613021303210a6b7ba86a285a865b365b165a165b5a3 box7225_6_gram46_run64_eq (box7225_6_gram46_run96_eq)))

def box7225_6_gram46 : Tree 12 := .close 124 0xb165b1a451a4b5a3a1635163a653b45343a2536254b154a142a1ba71b571a2617521652142a0326051607230613021303210a6b7b365a365b165a165b5a3a163a653a253b172536250626032ba71b571726172514031752165213260516076307230613021303210a6b7ba86a285a865b365b165a165b5a375a3a063ba53a653b172536250626032b571725175216521b870b270326051608730723071306130213076103210a6b7b286b365b1657063ba535062603282617261652121303210b5865186b3656521b380b870b57021303210b1875186b086a68581636521b8702170326087306130761080637063b062a052605275215120
private theorem box7225_6_gram46_checked : box7225_6_gram46.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram34_right = true :=
  Tree.checkToFrom_close_eq box7225_6_gram46_run (by decide +kernel)

def box7225_6_gram34 : Tree 12 := .split 1 0xa853 0 5 (136060906346571) box7225_6_gram35 box7225_6_gram46
private theorem box7225_6_gram34_checked : box7225_6_gram34.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram32_right = true :=
  Tree.checkToFrom_split_eq box7225_6_gram34_run box7225_6_gram34_left_eq box7225_6_gram34_right_eq box7225_6_gram35_checked box7225_6_gram46_checked

def box7225_6_gram32 : Tree 12 := .split 0 0x0 3 10 (-64933589486634) box7225_6_gram33 box7225_6_gram34
private theorem box7225_6_gram32_checked : box7225_6_gram32.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box7225_6_gram32_run box7225_6_gram32_left_eq box7225_6_gram32_right_eq box7225_6_gram33_checked box7225_6_gram34_checked

def box7225_6_gram12 : Tree 12 := .split 2 0x60525120 3 5 (-66641564686245) box7225_6_gram13 box7225_6_gram32
private theorem box7225_6_gram12_checked : box7225_6_gram12.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box7225_6_gram12_run box7225_6_gram12_left_eq box7225_6_gram12_right_eq box7225_6_gram13_checked box7225_6_gram32_checked

def box7225_6_gram4 : Tree 12 := .split 0 0x0 0 5 (97395306926373) box7225_6_gram5 box7225_6_gram12
private theorem box7225_6_gram4_checked : box7225_6_gram4.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box7225_6_gram4_run box7225_6_gram4_left_eq box7225_6_gram4_right_eq box7225_6_gram5_checked box7225_6_gram12_checked

def box7225_6_gram2 : Tree 12 := .split 19 0x32107261a32121303210b2868265658232612130321032612130321032612130321032612130 3 10 (-109803070887290) box7225_6_gram3 box7225_6_gram4
private theorem box7225_6_gram2_checked : box7225_6_gram2.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box7225_6_gram2_run box7225_6_gram2_left_eq box7225_6_gram2_right_eq box7225_6_gram3_checked box7225_6_gram4_checked

def box7225_6_gram0 : Tree 12 := .split 6 0xb586b0837263516332612130 3 5 (-113219021286511) box7225_6_gram1 box7225_6_gram2
private theorem box7225_6_gram0_checked : box7225_6_gram0.checkToFrom row7225Orientation.signs (fun _ => false) box7225_6_start = true :=
  Tree.checkToFrom_split_eq box7225_6_gram0_run box7225_6_gram0_left_eq box7225_6_gram0_right_eq box7225_6_gram1_checked box7225_6_gram2_checked

def box7225_6 : CoherenceTree 12 := .box box7225_6_gram0

theorem box7225_6_checked : box7225_6.withAngles row7225Pattern row7225Orientation.signs row7225Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row7225Pattern) (s := row7225Orientation.signs) (cuts := row7225Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box7225_6_gram0)
    box7225_6_start_eq box7225_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
