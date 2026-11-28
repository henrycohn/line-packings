module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21513 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21513_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21513Pattern row21513Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box21513_6_start : Option (Grid 12) := box21513_6_startRows.map Grid.ofRows
private theorem box21513_6_start_eq : (some (angleStart row21513Pattern row21513Cuts (206004498580110, 206373934487043))) = box21513_6_start := by decide +kernel

private def box21513_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_6_start.bind (run row21513Orientation.signs 13 0x5432423121303210215342302130321021537382954121303210))).map Grid.toRows)
private def box21513_6_gram0_run0 : Option (Grid 12) := box21513_6_gram0_run0Rows.map Grid.ofRows
private theorem box21513_6_gram0_run0_eq : (box21513_6_start.bind (run row21513Orientation.signs 13 0x5432423121303210215342302130321021537382954121303210)) = box21513_6_gram0_run0 := by decide +kernel

private theorem box21513_6_gram0_run : box21513_6_start.bind (run row21513Orientation.signs 13 0x5432423121303210215342302130321021537382954121303210) = box21513_6_gram0_run0 :=
  box21513_6_gram0_run0_eq

private def box21513_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_6_gram0_run0 0 0 4 7 (-113219021286511) false).map Grid.toRows)
private def box21513_6_gram0_left : Option (Grid 12) := box21513_6_gram0_leftRows.map Grid.ofRows
private theorem box21513_6_gram0_left_eq : splitChild? row21513Orientation.signs box21513_6_gram0_run0 0 0 4 7 (-113219021286511) false = box21513_6_gram0_left := by decide +kernel

private def box21513_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_6_gram0_run0 0 0 4 7 (-113219021286511) true).map Grid.toRows)
private def box21513_6_gram0_right : Option (Grid 12) := box21513_6_gram0_rightRows.map Grid.ofRows
private theorem box21513_6_gram0_right_eq : splitChild? row21513Orientation.signs box21513_6_gram0_run0 0 0 4 7 (-113219021286511) true = box21513_6_gram0_right := by decide +kernel

private def box21513_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_6_gram0_left.bind (run row21513Orientation.signs 13 0x2130541042103210215350212130321021532130321071942153))).map Grid.toRows)
private def box21513_6_gram1_run0 : Option (Grid 12) := box21513_6_gram1_run0Rows.map Grid.ofRows
private theorem box21513_6_gram1_run0_eq : (box21513_6_gram0_left.bind (run row21513Orientation.signs 13 0x2130541042103210215350212130321021532130321071942153)) = box21513_6_gram1_run0 := by decide +kernel

private theorem box21513_6_gram1_run : box21513_6_gram0_left.bind (run row21513Orientation.signs 13 0x2130541042103210215350212130321021532130321071942153) = box21513_6_gram1_run0 :=
  box21513_6_gram1_run0_eq

private def box21513_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_6_gram1_run0 0 0 0 7 (115447380884958) false).map Grid.toRows)
private def box21513_6_gram1_left : Option (Grid 12) := box21513_6_gram1_leftRows.map Grid.ofRows
private theorem box21513_6_gram1_left_eq : splitChild? row21513Orientation.signs box21513_6_gram1_run0 0 0 0 7 (115447380884958) false = box21513_6_gram1_left := by decide +kernel

private def box21513_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_6_gram1_run0 0 0 0 7 (115447380884958) true).map Grid.toRows)
private def box21513_6_gram1_right : Option (Grid 12) := box21513_6_gram1_rightRows.map Grid.ofRows
private theorem box21513_6_gram1_right_eq : splitChild? row21513Orientation.signs box21513_6_gram1_run0 0 0 0 7 (115447380884958) true = box21513_6_gram1_right := by decide +kernel

private theorem box21513_6_gram2_run : box21513_6_gram1_left.bind (run row21513Orientation.signs 0 0x0) = box21513_6_gram1_left :=
  run_from_zero row21513Orientation.signs 0 box21513_6_gram1_left

private def box21513_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_6_gram1_left 0 0 4 7 (-159796477886777) false).map Grid.toRows)
private def box21513_6_gram2_left : Option (Grid 12) := box21513_6_gram2_leftRows.map Grid.ofRows
private theorem box21513_6_gram2_left_eq : splitChild? row21513Orientation.signs box21513_6_gram1_left 0 0 4 7 (-159796477886777) false = box21513_6_gram2_left := by decide +kernel

private def box21513_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_6_gram1_left 0 0 4 7 (-159796477886777) true).map Grid.toRows)
private def box21513_6_gram2_right : Option (Grid 12) := box21513_6_gram2_rightRows.map Grid.ofRows
private theorem box21513_6_gram2_right_eq : splitChild? row21513Orientation.signs box21513_6_gram1_left 0 0 4 7 (-159796477886777) true = box21513_6_gram2_right := by decide +kernel

private def box21513_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_6_gram2_left.bind (run row21513Orientation.signs 1 0x7194))).map Grid.toRows)
private def box21513_6_gram3_run0 : Option (Grid 12) := box21513_6_gram3_run0Rows.map Grid.ofRows
private theorem box21513_6_gram3_run0_eq : (box21513_6_gram2_left.bind (run row21513Orientation.signs 1 0x7194)) = box21513_6_gram3_run0 := by decide +kernel

private theorem box21513_6_gram3_run : box21513_6_gram2_left.bind (run row21513Orientation.signs 1 0x7194) = box21513_6_gram3_run0 :=
  box21513_6_gram3_run0_eq

private def box21513_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_6_gram3_run0 0 0 0 7 (70471186094999) false).map Grid.toRows)
private def box21513_6_gram3_left : Option (Grid 12) := box21513_6_gram3_leftRows.map Grid.ofRows
private theorem box21513_6_gram3_left_eq : splitChild? row21513Orientation.signs box21513_6_gram3_run0 0 0 0 7 (70471186094999) false = box21513_6_gram3_left := by decide +kernel

private def box21513_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_6_gram3_run0 0 0 0 7 (70471186094999) true).map Grid.toRows)
private def box21513_6_gram3_right : Option (Grid 12) := box21513_6_gram3_rightRows.map Grid.ofRows
private theorem box21513_6_gram3_right_eq : splitChild? row21513Orientation.signs box21513_6_gram3_run0 0 0 0 7 (70471186094999) true = box21513_6_gram3_right := by decide +kernel

private def box21513_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_6_gram3_left.bind (run row21513Orientation.signs 4 0x7541547071307320))).map Grid.toRows)
private def box21513_6_gram4_run0 : Option (Grid 12) := box21513_6_gram4_run0Rows.map Grid.ofRows
private theorem box21513_6_gram4_run0_eq : (box21513_6_gram3_left.bind (run row21513Orientation.signs 4 0x7541547071307320)) = box21513_6_gram4_run0 := by decide +kernel

private theorem box21513_6_gram4_run : box21513_6_gram3_left.bind (run row21513Orientation.signs 4 0x7541547071307320) = box21513_6_gram4_run0 :=
  box21513_6_gram4_run0_eq

def box21513_6_gram4 : Tree 12 := .close 4 0x7541547071307320
private theorem box21513_6_gram4_checked : box21513_6_gram4.checkToFrom row21513Orientation.signs (fun _ => false) box21513_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box21513_6_gram4_run (by decide +kernel)

private theorem box21513_6_gram5_run : box21513_6_gram3_right.bind (run row21513Orientation.signs 0 0x0) = box21513_6_gram3_right :=
  run_from_zero row21513Orientation.signs 0 box21513_6_gram3_right

private def box21513_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_6_gram3_right 0 0 4 7 (-183085206186910) false).map Grid.toRows)
private def box21513_6_gram5_left : Option (Grid 12) := box21513_6_gram5_leftRows.map Grid.ofRows
private theorem box21513_6_gram5_left_eq : splitChild? row21513Orientation.signs box21513_6_gram3_right 0 0 4 7 (-183085206186910) false = box21513_6_gram5_left := by decide +kernel

private def box21513_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_6_gram3_right 0 0 4 7 (-183085206186910) true).map Grid.toRows)
private def box21513_6_gram5_right : Option (Grid 12) := box21513_6_gram5_rightRows.map Grid.ofRows
private theorem box21513_6_gram5_right_eq : splitChild? row21513Orientation.signs box21513_6_gram3_right 0 0 4 7 (-183085206186910) true = box21513_6_gram5_right := by decide +kernel

private def box21513_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_6_gram5_left.bind (run row21513Orientation.signs 11 0x21404297215392813240429791749281719491747140))).map Grid.toRows)
private def box21513_6_gram6_run0 : Option (Grid 12) := box21513_6_gram6_run0Rows.map Grid.ofRows
private theorem box21513_6_gram6_run0_eq : (box21513_6_gram5_left.bind (run row21513Orientation.signs 11 0x21404297215392813240429791749281719491747140)) = box21513_6_gram6_run0 := by decide +kernel

private theorem box21513_6_gram6_run : box21513_6_gram5_left.bind (run row21513Orientation.signs 11 0x21404297215392813240429791749281719491747140) = box21513_6_gram6_run0 :=
  box21513_6_gram6_run0_eq

def box21513_6_gram6 : Tree 12 := .close 11 0x21404297215392813240429791749281719491747140
private theorem box21513_6_gram6_checked : box21513_6_gram6.checkToFrom row21513Orientation.signs (fun _ => false) box21513_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box21513_6_gram6_run (by decide +kernel)

private def box21513_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_6_gram5_right.bind (run row21513Orientation.signs 2 0x50415470))).map Grid.toRows)
private def box21513_6_gram7_run0 : Option (Grid 12) := box21513_6_gram7_run0Rows.map Grid.ofRows
private theorem box21513_6_gram7_run0_eq : (box21513_6_gram5_right.bind (run row21513Orientation.signs 2 0x50415470)) = box21513_6_gram7_run0 := by decide +kernel

private theorem box21513_6_gram7_run : box21513_6_gram5_right.bind (run row21513Orientation.signs 2 0x50415470) = box21513_6_gram7_run0 :=
  box21513_6_gram7_run0_eq

def box21513_6_gram7 : Tree 12 := .close 2 0x50415470
private theorem box21513_6_gram7_checked : box21513_6_gram7.checkToFrom row21513Orientation.signs (fun _ => false) box21513_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box21513_6_gram7_run (by decide +kernel)

def box21513_6_gram5 : Tree 12 := .split 0 0x0 4 7 (-183085206186910) box21513_6_gram6 box21513_6_gram7
private theorem box21513_6_gram5_checked : box21513_6_gram5.checkToFrom row21513Orientation.signs (fun _ => false) box21513_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box21513_6_gram5_run box21513_6_gram5_left_eq box21513_6_gram5_right_eq box21513_6_gram6_checked box21513_6_gram7_checked

def box21513_6_gram3 : Tree 12 := .split 1 0x7194 0 7 (70471186094999) box21513_6_gram4 box21513_6_gram5
private theorem box21513_6_gram3_checked : box21513_6_gram3.checkToFrom row21513Orientation.signs (fun _ => false) box21513_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box21513_6_gram3_run box21513_6_gram3_left_eq box21513_6_gram3_right_eq box21513_6_gram4_checked box21513_6_gram5_checked

private def box21513_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_6_gram2_right.bind (run row21513Orientation.signs 2 0x50415470))).map Grid.toRows)
private def box21513_6_gram8_run0 : Option (Grid 12) := box21513_6_gram8_run0Rows.map Grid.ofRows
private theorem box21513_6_gram8_run0_eq : (box21513_6_gram2_right.bind (run row21513Orientation.signs 2 0x50415470)) = box21513_6_gram8_run0 := by decide +kernel

private theorem box21513_6_gram8_run : box21513_6_gram2_right.bind (run row21513Orientation.signs 2 0x50415470) = box21513_6_gram8_run0 :=
  box21513_6_gram8_run0_eq

def box21513_6_gram8 : Tree 12 := .close 2 0x50415470
private theorem box21513_6_gram8_checked : box21513_6_gram8.checkToFrom row21513Orientation.signs (fun _ => false) box21513_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box21513_6_gram8_run (by decide +kernel)

def box21513_6_gram2 : Tree 12 := .split 0 0x0 4 7 (-159796477886777) box21513_6_gram3 box21513_6_gram8
private theorem box21513_6_gram2_checked : box21513_6_gram2.checkToFrom row21513Orientation.signs (fun _ => false) box21513_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box21513_6_gram2_run box21513_6_gram2_left_eq box21513_6_gram2_right_eq box21513_6_gram3_checked box21513_6_gram8_checked

private def box21513_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_6_gram1_right.bind (run row21513Orientation.signs 1 0x7320))).map Grid.toRows)
private def box21513_6_gram9_run0 : Option (Grid 12) := box21513_6_gram9_run0Rows.map Grid.ofRows
private theorem box21513_6_gram9_run0_eq : (box21513_6_gram1_right.bind (run row21513Orientation.signs 1 0x7320)) = box21513_6_gram9_run0 := by decide +kernel

private theorem box21513_6_gram9_run : box21513_6_gram1_right.bind (run row21513Orientation.signs 1 0x7320) = box21513_6_gram9_run0 :=
  box21513_6_gram9_run0_eq

private def box21513_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_6_gram9_run0 0 0 4 7 (-159796477886777) false).map Grid.toRows)
private def box21513_6_gram9_left : Option (Grid 12) := box21513_6_gram9_leftRows.map Grid.ofRows
private theorem box21513_6_gram9_left_eq : splitChild? row21513Orientation.signs box21513_6_gram9_run0 0 0 4 7 (-159796477886777) false = box21513_6_gram9_left := by decide +kernel

private def box21513_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_6_gram9_run0 0 0 4 7 (-159796477886777) true).map Grid.toRows)
private def box21513_6_gram9_right : Option (Grid 12) := box21513_6_gram9_rightRows.map Grid.ofRows
private theorem box21513_6_gram9_right_eq : splitChild? row21513Orientation.signs box21513_6_gram9_run0 0 0 4 7 (-159796477886777) true = box21513_6_gram9_right := by decide +kernel

private def box21513_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_6_gram9_left.bind (run row21513Orientation.signs 3 0x719491747140))).map Grid.toRows)
private def box21513_6_gram10_run0 : Option (Grid 12) := box21513_6_gram10_run0Rows.map Grid.ofRows
private theorem box21513_6_gram10_run0_eq : (box21513_6_gram9_left.bind (run row21513Orientation.signs 3 0x719491747140)) = box21513_6_gram10_run0 := by decide +kernel

private theorem box21513_6_gram10_run : box21513_6_gram9_left.bind (run row21513Orientation.signs 3 0x719491747140) = box21513_6_gram10_run0 :=
  box21513_6_gram10_run0_eq

private def box21513_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_6_gram10_run0 0 0 0 7 (160894361339732) false).map Grid.toRows)
private def box21513_6_gram10_left : Option (Grid 12) := box21513_6_gram10_leftRows.map Grid.ofRows
private theorem box21513_6_gram10_left_eq : splitChild? row21513Orientation.signs box21513_6_gram10_run0 0 0 0 7 (160894361339732) false = box21513_6_gram10_left := by decide +kernel

private def box21513_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_6_gram10_run0 0 0 0 7 (160894361339732) true).map Grid.toRows)
private def box21513_6_gram10_right : Option (Grid 12) := box21513_6_gram10_rightRows.map Grid.ofRows
private theorem box21513_6_gram10_right_eq : splitChild? row21513Orientation.signs box21513_6_gram10_run0 0 0 0 7 (160894361339732) true = box21513_6_gram10_right := by decide +kernel

private def box21513_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_6_gram10_left.bind (run row21513Orientation.signs 28 0x4297215392815021324021304210429792813240213042103240213042104297215392813240213042102153324042979281917473407140))).map Grid.toRows)
private def box21513_6_gram11_run0 : Option (Grid 12) := box21513_6_gram11_run0Rows.map Grid.ofRows
private theorem box21513_6_gram11_run0_eq : (box21513_6_gram10_left.bind (run row21513Orientation.signs 28 0x4297215392815021324021304210429792813240213042103240213042104297215392813240213042102153324042979281917473407140)) = box21513_6_gram11_run0 := by decide +kernel

private theorem box21513_6_gram11_run : box21513_6_gram10_left.bind (run row21513Orientation.signs 28 0x4297215392815021324021304210429792813240213042103240213042104297215392813240213042102153324042979281917473407140) = box21513_6_gram11_run0 :=
  box21513_6_gram11_run0_eq

private def box21513_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_6_gram11_run0 0 0 4 7 (-183085206186910) false).map Grid.toRows)
private def box21513_6_gram11_left : Option (Grid 12) := box21513_6_gram11_leftRows.map Grid.ofRows
private theorem box21513_6_gram11_left_eq : splitChild? row21513Orientation.signs box21513_6_gram11_run0 0 0 4 7 (-183085206186910) false = box21513_6_gram11_left := by decide +kernel

private def box21513_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_6_gram11_run0 0 0 4 7 (-183085206186910) true).map Grid.toRows)
private def box21513_6_gram11_right : Option (Grid 12) := box21513_6_gram11_rightRows.map Grid.ofRows
private theorem box21513_6_gram11_right_eq : splitChild? row21513Orientation.signs box21513_6_gram11_run0 0 0 4 7 (-183085206186910) true = box21513_6_gram11_right := by decide +kernel

private def box21513_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_6_gram11_left.bind (run row21513Orientation.signs 20 0x21402130429792759574214375325471324042104297927571949574753295717340714021305410))).map Grid.toRows)
private def box21513_6_gram12_run0 : Option (Grid 12) := box21513_6_gram12_run0Rows.map Grid.ofRows
private theorem box21513_6_gram12_run0_eq : (box21513_6_gram11_left.bind (run row21513Orientation.signs 20 0x21402130429792759574214375325471324042104297927571949574753295717340714021305410)) = box21513_6_gram12_run0 := by decide +kernel

private theorem box21513_6_gram12_run : box21513_6_gram11_left.bind (run row21513Orientation.signs 20 0x21402130429792759574214375325471324042104297927571949574753295717340714021305410) = box21513_6_gram12_run0 :=
  box21513_6_gram12_run0_eq

def box21513_6_gram12 : Tree 12 := .close 20 0x21402130429792759574214375325471324042104297927571949574753295717340714021305410
private theorem box21513_6_gram12_checked : box21513_6_gram12.checkToFrom row21513Orientation.signs (fun _ => false) box21513_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box21513_6_gram12_run (by decide +kernel)

private def box21513_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_6_gram11_right.bind (run row21513Orientation.signs 12 0x214042104297927595742153753295713240213054104210))).map Grid.toRows)
private def box21513_6_gram13_run0 : Option (Grid 12) := box21513_6_gram13_run0Rows.map Grid.ofRows
private theorem box21513_6_gram13_run0_eq : (box21513_6_gram11_right.bind (run row21513Orientation.signs 12 0x214042104297927595742153753295713240213054104210)) = box21513_6_gram13_run0 := by decide +kernel

private theorem box21513_6_gram13_run : box21513_6_gram11_right.bind (run row21513Orientation.signs 12 0x214042104297927595742153753295713240213054104210) = box21513_6_gram13_run0 :=
  box21513_6_gram13_run0_eq

def box21513_6_gram13 : Tree 12 := .close 12 0x214042104297927595742153753295713240213054104210
private theorem box21513_6_gram13_checked : box21513_6_gram13.checkToFrom row21513Orientation.signs (fun _ => false) box21513_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box21513_6_gram13_run (by decide +kernel)

def box21513_6_gram11 : Tree 12 := .split 28 0x4297215392815021324021304210429792813240213042103240213042104297215392813240213042102153324042979281917473407140 4 7 (-183085206186910) box21513_6_gram12 box21513_6_gram13
private theorem box21513_6_gram11_checked : box21513_6_gram11.checkToFrom row21513Orientation.signs (fun _ => false) box21513_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box21513_6_gram11_run box21513_6_gram11_left_eq box21513_6_gram11_right_eq box21513_6_gram12_checked box21513_6_gram13_checked

private def box21513_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_6_gram10_right.bind (run row21513Orientation.signs 13 0x2140429721979275957491747453753295715371734171407320))).map Grid.toRows)
private def box21513_6_gram14_run0 : Option (Grid 12) := box21513_6_gram14_run0Rows.map Grid.ofRows
private theorem box21513_6_gram14_run0_eq : (box21513_6_gram10_right.bind (run row21513Orientation.signs 13 0x2140429721979275957491747453753295715371734171407320)) = box21513_6_gram14_run0 := by decide +kernel

private theorem box21513_6_gram14_run : box21513_6_gram10_right.bind (run row21513Orientation.signs 13 0x2140429721979275957491747453753295715371734171407320) = box21513_6_gram14_run0 :=
  box21513_6_gram14_run0_eq

def box21513_6_gram14 : Tree 12 := .close 13 0x2140429721979275957491747453753295715371734171407320
private theorem box21513_6_gram14_checked : box21513_6_gram14.checkToFrom row21513Orientation.signs (fun _ => false) box21513_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box21513_6_gram14_run (by decide +kernel)

def box21513_6_gram10 : Tree 12 := .split 3 0x719491747140 0 7 (160894361339732) box21513_6_gram11 box21513_6_gram14
private theorem box21513_6_gram10_checked : box21513_6_gram10.checkToFrom row21513Orientation.signs (fun _ => false) box21513_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box21513_6_gram10_run box21513_6_gram10_left_eq box21513_6_gram10_right_eq box21513_6_gram11_checked box21513_6_gram14_checked

private theorem box21513_6_gram15_run : box21513_6_gram9_right.bind (run row21513Orientation.signs 0 0x0) = box21513_6_gram9_right :=
  run_from_zero row21513Orientation.signs 0 box21513_6_gram9_right

private def box21513_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_6_gram9_right 0 0 0 7 (160910657686000) false).map Grid.toRows)
private def box21513_6_gram15_left : Option (Grid 12) := box21513_6_gram15_leftRows.map Grid.ofRows
private theorem box21513_6_gram15_left_eq : splitChild? row21513Orientation.signs box21513_6_gram9_right 0 0 0 7 (160910657686000) false = box21513_6_gram15_left := by decide +kernel

private def box21513_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_6_gram9_right 0 0 0 7 (160910657686000) true).map Grid.toRows)
private def box21513_6_gram15_right : Option (Grid 12) := box21513_6_gram15_rightRows.map Grid.ofRows
private theorem box21513_6_gram15_right_eq : splitChild? row21513Orientation.signs box21513_6_gram9_right 0 0 0 7 (160910657686000) true = box21513_6_gram15_right := by decide +kernel

private def box21513_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_6_gram15_left.bind (run row21513Orientation.signs 12 0x214021303210429721433240742042979281917471407120))).map Grid.toRows)
private def box21513_6_gram16_run0 : Option (Grid 12) := box21513_6_gram16_run0Rows.map Grid.ofRows
private theorem box21513_6_gram16_run0_eq : (box21513_6_gram15_left.bind (run row21513Orientation.signs 12 0x214021303210429721433240742042979281917471407120)) = box21513_6_gram16_run0 := by decide +kernel

private theorem box21513_6_gram16_run : box21513_6_gram15_left.bind (run row21513Orientation.signs 12 0x214021303210429721433240742042979281917471407120) = box21513_6_gram16_run0 :=
  box21513_6_gram16_run0_eq

def box21513_6_gram16 : Tree 12 := .close 12 0x214021303210429721433240742042979281917471407120
private theorem box21513_6_gram16_checked : box21513_6_gram16.checkToFrom row21513Orientation.signs (fun _ => false) box21513_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box21513_6_gram16_run (by decide +kernel)

private def box21513_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_6_gram15_right.bind (run row21513Orientation.signs 3 0x928191747140))).map Grid.toRows)
private def box21513_6_gram17_run0 : Option (Grid 12) := box21513_6_gram17_run0Rows.map Grid.ofRows
private theorem box21513_6_gram17_run0_eq : (box21513_6_gram15_right.bind (run row21513Orientation.signs 3 0x928191747140)) = box21513_6_gram17_run0 := by decide +kernel

private theorem box21513_6_gram17_run : box21513_6_gram15_right.bind (run row21513Orientation.signs 3 0x928191747140) = box21513_6_gram17_run0 :=
  box21513_6_gram17_run0_eq

private def box21513_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_6_gram17_run0 0 0 4 7 (-136507749586644) false).map Grid.toRows)
private def box21513_6_gram17_left : Option (Grid 12) := box21513_6_gram17_leftRows.map Grid.ofRows
private theorem box21513_6_gram17_left_eq : splitChild? row21513Orientation.signs box21513_6_gram17_run0 0 0 4 7 (-136507749586644) false = box21513_6_gram17_left := by decide +kernel

private def box21513_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_6_gram17_run0 0 0 4 7 (-136507749586644) true).map Grid.toRows)
private def box21513_6_gram17_right : Option (Grid 12) := box21513_6_gram17_rightRows.map Grid.ofRows
private theorem box21513_6_gram17_right_eq : splitChild? row21513Orientation.signs box21513_6_gram17_run0 0 0 4 7 (-136507749586644) true = box21513_6_gram17_right := by decide +kernel

private def box21513_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_6_gram17_left.bind (run row21513Orientation.signs 14 0x21404210429792759574215375329571547132404297719473407140))).map Grid.toRows)
private def box21513_6_gram18_run0 : Option (Grid 12) := box21513_6_gram18_run0Rows.map Grid.ofRows
private theorem box21513_6_gram18_run0_eq : (box21513_6_gram17_left.bind (run row21513Orientation.signs 14 0x21404210429792759574215375329571547132404297719473407140)) = box21513_6_gram18_run0 := by decide +kernel

private theorem box21513_6_gram18_run : box21513_6_gram17_left.bind (run row21513Orientation.signs 14 0x21404210429792759574215375329571547132404297719473407140) = box21513_6_gram18_run0 :=
  box21513_6_gram18_run0_eq

def box21513_6_gram18 : Tree 12 := .close 14 0x21404210429792759574215375329571547132404297719473407140
private theorem box21513_6_gram18_checked : box21513_6_gram18.checkToFrom row21513Orientation.signs (fun _ => false) box21513_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box21513_6_gram18_run (by decide +kernel)

private def box21513_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_6_gram17_right.bind (run row21513Orientation.signs 4 0x4297928191747140))).map Grid.toRows)
private def box21513_6_gram19_run0 : Option (Grid 12) := box21513_6_gram19_run0Rows.map Grid.ofRows
private theorem box21513_6_gram19_run0_eq : (box21513_6_gram17_right.bind (run row21513Orientation.signs 4 0x4297928191747140)) = box21513_6_gram19_run0 := by decide +kernel

private theorem box21513_6_gram19_run : box21513_6_gram17_right.bind (run row21513Orientation.signs 4 0x4297928191747140) = box21513_6_gram19_run0 :=
  box21513_6_gram19_run0_eq

def box21513_6_gram19 : Tree 12 := .close 4 0x4297928191747140
private theorem box21513_6_gram19_checked : box21513_6_gram19.checkToFrom row21513Orientation.signs (fun _ => false) box21513_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box21513_6_gram19_run (by decide +kernel)

def box21513_6_gram17 : Tree 12 := .split 3 0x928191747140 4 7 (-136507749586644) box21513_6_gram18 box21513_6_gram19
private theorem box21513_6_gram17_checked : box21513_6_gram17.checkToFrom row21513Orientation.signs (fun _ => false) box21513_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box21513_6_gram17_run box21513_6_gram17_left_eq box21513_6_gram17_right_eq box21513_6_gram18_checked box21513_6_gram19_checked

def box21513_6_gram15 : Tree 12 := .split 0 0x0 0 7 (160910657686000) box21513_6_gram16 box21513_6_gram17
private theorem box21513_6_gram15_checked : box21513_6_gram15.checkToFrom row21513Orientation.signs (fun _ => false) box21513_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box21513_6_gram15_run box21513_6_gram15_left_eq box21513_6_gram15_right_eq box21513_6_gram16_checked box21513_6_gram17_checked

def box21513_6_gram9 : Tree 12 := .split 1 0x7320 4 7 (-159796477886777) box21513_6_gram10 box21513_6_gram15
private theorem box21513_6_gram9_checked : box21513_6_gram9.checkToFrom row21513Orientation.signs (fun _ => false) box21513_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box21513_6_gram9_run box21513_6_gram9_left_eq box21513_6_gram9_right_eq box21513_6_gram10_checked box21513_6_gram15_checked

def box21513_6_gram1 : Tree 12 := .split 13 0x2130541042103210215350212130321021532130321071942153 0 7 (115447380884958) box21513_6_gram2 box21513_6_gram9
private theorem box21513_6_gram1_checked : box21513_6_gram1.checkToFrom row21513Orientation.signs (fun _ => false) box21513_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box21513_6_gram1_run box21513_6_gram1_left_eq box21513_6_gram1_right_eq box21513_6_gram2_checked box21513_6_gram9_checked

private def box21513_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_6_gram0_right.bind (run row21513Orientation.signs 12 0x421070542130321021532130541032102153502121303210))).map Grid.toRows)
private def box21513_6_gram20_run0 : Option (Grid 12) := box21513_6_gram20_run0Rows.map Grid.ofRows
private theorem box21513_6_gram20_run0_eq : (box21513_6_gram0_right.bind (run row21513Orientation.signs 12 0x421070542130321021532130541032102153502121303210)) = box21513_6_gram20_run0 := by decide +kernel

private theorem box21513_6_gram20_run : box21513_6_gram0_right.bind (run row21513Orientation.signs 12 0x421070542130321021532130541032102153502121303210) = box21513_6_gram20_run0 :=
  box21513_6_gram20_run0_eq

private def box21513_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_6_gram20_run0 0 0 0 7 (157648797037347) false).map Grid.toRows)
private def box21513_6_gram20_left : Option (Grid 12) := box21513_6_gram20_leftRows.map Grid.ofRows
private theorem box21513_6_gram20_left_eq : splitChild? row21513Orientation.signs box21513_6_gram20_run0 0 0 0 7 (157648797037347) false = box21513_6_gram20_left := by decide +kernel

private def box21513_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_6_gram20_run0 0 0 0 7 (157648797037347) true).map Grid.toRows)
private def box21513_6_gram20_right : Option (Grid 12) := box21513_6_gram20_rightRows.map Grid.ofRows
private theorem box21513_6_gram20_right_eq : splitChild? row21513Orientation.signs box21513_6_gram20_run0 0 0 0 7 (157648797037347) true = box21513_6_gram20_right := by decide +kernel

private def box21513_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_6_gram20_left.bind (run row21513Orientation.signs 2 0x54707540))).map Grid.toRows)
private def box21513_6_gram21_run0 : Option (Grid 12) := box21513_6_gram21_run0Rows.map Grid.ofRows
private theorem box21513_6_gram21_run0_eq : (box21513_6_gram20_left.bind (run row21513Orientation.signs 2 0x54707540)) = box21513_6_gram21_run0 := by decide +kernel

private theorem box21513_6_gram21_run : box21513_6_gram20_left.bind (run row21513Orientation.signs 2 0x54707540) = box21513_6_gram21_run0 :=
  box21513_6_gram21_run0_eq

def box21513_6_gram21 : Tree 12 := .close 2 0x54707540
private theorem box21513_6_gram21_checked : box21513_6_gram21.checkToFrom row21513Orientation.signs (fun _ => false) box21513_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box21513_6_gram21_run (by decide +kernel)

private def box21513_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_6_gram20_right.bind (run row21513Orientation.signs 1 0x7120))).map Grid.toRows)
private def box21513_6_gram22_run0 : Option (Grid 12) := box21513_6_gram22_run0Rows.map Grid.ofRows
private theorem box21513_6_gram22_run0_eq : (box21513_6_gram20_right.bind (run row21513Orientation.signs 1 0x7120)) = box21513_6_gram22_run0 := by decide +kernel

private theorem box21513_6_gram22_run : box21513_6_gram20_right.bind (run row21513Orientation.signs 1 0x7120) = box21513_6_gram22_run0 :=
  box21513_6_gram22_run0_eq

private def box21513_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_6_gram22_run0 0 0 4 7 (-66641564686245) false).map Grid.toRows)
private def box21513_6_gram22_left : Option (Grid 12) := box21513_6_gram22_leftRows.map Grid.ofRows
private theorem box21513_6_gram22_left_eq : splitChild? row21513Orientation.signs box21513_6_gram22_run0 0 0 4 7 (-66641564686245) false = box21513_6_gram22_left := by decide +kernel

private def box21513_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_6_gram22_run0 0 0 4 7 (-66641564686245) true).map Grid.toRows)
private def box21513_6_gram22_right : Option (Grid 12) := box21513_6_gram22_rightRows.map Grid.ofRows
private theorem box21513_6_gram22_right_eq : splitChild? row21513Orientation.signs box21513_6_gram22_run0 0 0 4 7 (-66641564686245) true = box21513_6_gram22_right := by decide +kernel

private def box21513_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_6_gram22_left.bind (run row21513Orientation.signs 6 0x724074204297928191747140))).map Grid.toRows)
private def box21513_6_gram23_run0 : Option (Grid 12) := box21513_6_gram23_run0Rows.map Grid.ofRows
private theorem box21513_6_gram23_run0_eq : (box21513_6_gram22_left.bind (run row21513Orientation.signs 6 0x724074204297928191747140)) = box21513_6_gram23_run0 := by decide +kernel

private theorem box21513_6_gram23_run : box21513_6_gram22_left.bind (run row21513Orientation.signs 6 0x724074204297928191747140) = box21513_6_gram23_run0 :=
  box21513_6_gram23_run0_eq

def box21513_6_gram23 : Tree 12 := .close 6 0x724074204297928191747140
private theorem box21513_6_gram23_checked : box21513_6_gram23.checkToFrom row21513Orientation.signs (fun _ => false) box21513_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box21513_6_gram23_run (by decide +kernel)

private def box21513_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_6_gram22_right.bind (run row21513Orientation.signs 3 0x429754717140))).map Grid.toRows)
private def box21513_6_gram24_run0 : Option (Grid 12) := box21513_6_gram24_run0Rows.map Grid.ofRows
private theorem box21513_6_gram24_run0_eq : (box21513_6_gram22_right.bind (run row21513Orientation.signs 3 0x429754717140)) = box21513_6_gram24_run0 := by decide +kernel

private theorem box21513_6_gram24_run : box21513_6_gram22_right.bind (run row21513Orientation.signs 3 0x429754717140) = box21513_6_gram24_run0 :=
  box21513_6_gram24_run0_eq

private def box21513_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_6_gram24_run0 0 0 0 7 (182011365762195) false).map Grid.toRows)
private def box21513_6_gram24_left : Option (Grid 12) := box21513_6_gram24_leftRows.map Grid.ofRows
private theorem box21513_6_gram24_left_eq : splitChild? row21513Orientation.signs box21513_6_gram24_run0 0 0 0 7 (182011365762195) false = box21513_6_gram24_left := by decide +kernel

private def box21513_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_6_gram24_run0 0 0 0 7 (182011365762195) true).map Grid.toRows)
private def box21513_6_gram24_right : Option (Grid 12) := box21513_6_gram24_rightRows.map Grid.ofRows
private theorem box21513_6_gram24_right_eq : splitChild? row21513Orientation.signs box21513_6_gram24_run0 0 0 0 7 (182011365762195) true = box21513_6_gram24_right := by decide +kernel

private def box21513_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_6_gram24_left.bind (run row21513Orientation.signs 4 0x7052504154707540))).map Grid.toRows)
private def box21513_6_gram25_run0 : Option (Grid 12) := box21513_6_gram25_run0Rows.map Grid.ofRows
private theorem box21513_6_gram25_run0_eq : (box21513_6_gram24_left.bind (run row21513Orientation.signs 4 0x7052504154707540)) = box21513_6_gram25_run0 := by decide +kernel

private theorem box21513_6_gram25_run : box21513_6_gram24_left.bind (run row21513Orientation.signs 4 0x7052504154707540) = box21513_6_gram25_run0 :=
  box21513_6_gram25_run0_eq

def box21513_6_gram25 : Tree 12 := .close 4 0x7052504154707540
private theorem box21513_6_gram25_checked : box21513_6_gram25.checkToFrom row21513Orientation.signs (fun _ => false) box21513_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box21513_6_gram25_run (by decide +kernel)

private def box21513_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_6_gram24_right.bind (run row21513Orientation.signs 4 0x7420429792747420))).map Grid.toRows)
private def box21513_6_gram26_run0 : Option (Grid 12) := box21513_6_gram26_run0Rows.map Grid.ofRows
private theorem box21513_6_gram26_run0_eq : (box21513_6_gram24_right.bind (run row21513Orientation.signs 4 0x7420429792747420)) = box21513_6_gram26_run0 := by decide +kernel

private theorem box21513_6_gram26_run : box21513_6_gram24_right.bind (run row21513Orientation.signs 4 0x7420429792747420) = box21513_6_gram26_run0 :=
  box21513_6_gram26_run0_eq

def box21513_6_gram26 : Tree 12 := .close 4 0x7420429792747420
private theorem box21513_6_gram26_checked : box21513_6_gram26.checkToFrom row21513Orientation.signs (fun _ => false) box21513_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box21513_6_gram26_run (by decide +kernel)

def box21513_6_gram24 : Tree 12 := .split 3 0x429754717140 0 7 (182011365762195) box21513_6_gram25 box21513_6_gram26
private theorem box21513_6_gram24_checked : box21513_6_gram24.checkToFrom row21513Orientation.signs (fun _ => false) box21513_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box21513_6_gram24_run box21513_6_gram24_left_eq box21513_6_gram24_right_eq box21513_6_gram25_checked box21513_6_gram26_checked

def box21513_6_gram22 : Tree 12 := .split 1 0x7120 4 7 (-66641564686245) box21513_6_gram23 box21513_6_gram24
private theorem box21513_6_gram22_checked : box21513_6_gram22.checkToFrom row21513Orientation.signs (fun _ => false) box21513_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box21513_6_gram22_run box21513_6_gram22_left_eq box21513_6_gram22_right_eq box21513_6_gram23_checked box21513_6_gram24_checked

def box21513_6_gram20 : Tree 12 := .split 12 0x421070542130321021532130541032102153502121303210 0 7 (157648797037347) box21513_6_gram21 box21513_6_gram22
private theorem box21513_6_gram20_checked : box21513_6_gram20.checkToFrom row21513Orientation.signs (fun _ => false) box21513_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box21513_6_gram20_run box21513_6_gram20_left_eq box21513_6_gram20_right_eq box21513_6_gram21_checked box21513_6_gram22_checked

def box21513_6_gram0 : Tree 12 := .split 13 0x5432423121303210215342302130321021537382954121303210 4 7 (-113219021286511) box21513_6_gram1 box21513_6_gram20
private theorem box21513_6_gram0_checked : box21513_6_gram0.checkToFrom row21513Orientation.signs (fun _ => false) box21513_6_start = true :=
  Tree.checkToFrom_split_eq box21513_6_gram0_run box21513_6_gram0_left_eq box21513_6_gram0_right_eq box21513_6_gram1_checked box21513_6_gram20_checked

def box21513_6 : CoherenceTree 12 := .box box21513_6_gram0

theorem box21513_6_checked : box21513_6.withAngles row21513Pattern row21513Orientation.signs row21513Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21513Pattern) (s := row21513Orientation.signs) (cuts := row21513Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box21513_6_gram0)
    box21513_6_start_eq box21513_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
