module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27033 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27033_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27033Pattern row27033Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27033_6_start : Option (Grid 12) := box27033_6_startRows.map Grid.ofRows
private theorem box27033_6_start_eq : (some (angleStart row27033Pattern row27033Cuts (206004498580110, 206373934487043))) = box27033_6_start := by decide +kernel

private def box27033_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_6_start.bind (run row27033Orientation.signs 11 0x934190412130321091545491213092b77195915476b2))).map Grid.toRows)
private def box27033_6_gram0_run0 : Option (Grid 12) := box27033_6_gram0_run0Rows.map Grid.ofRows
private theorem box27033_6_gram0_run0_eq : (box27033_6_start.bind (run row27033Orientation.signs 11 0x934190412130321091545491213092b77195915476b2)) = box27033_6_gram0_run0 := by decide +kernel

private theorem box27033_6_gram0_run : box27033_6_start.bind (run row27033Orientation.signs 11 0x934190412130321091545491213092b77195915476b2) = box27033_6_gram0_run0 :=
  box27033_6_gram0_run0_eq

private def box27033_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_6_gram0_run0 0 0 0 7 (113219021286510) false).map Grid.toRows)
private def box27033_6_gram0_left : Option (Grid 12) := box27033_6_gram0_leftRows.map Grid.ofRows
private theorem box27033_6_gram0_left_eq : splitChild? row27033Orientation.signs box27033_6_gram0_run0 0 0 0 7 (113219021286510) false = box27033_6_gram0_left := by decide +kernel

private def box27033_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_6_gram0_run0 0 0 0 7 (113219021286510) true).map Grid.toRows)
private def box27033_6_gram0_right : Option (Grid 12) := box27033_6_gram0_rightRows.map Grid.ofRows
private theorem box27033_6_gram0_right_eq : splitChild? row27033Orientation.signs box27033_6_gram0_run0 0 0 0 7 (113219021286510) true = box27033_6_gram0_right := by decide +kernel

private theorem box27033_6_gram1_run : box27033_6_gram0_left.bind (run row27033Orientation.signs 0 0x0) = box27033_6_gram0_left :=
  run_from_zero row27033Orientation.signs 0 box27033_6_gram0_left

private def box27033_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_6_gram0_left 0 0 4 7 (-118102107965449) false).map Grid.toRows)
private def box27033_6_gram1_left : Option (Grid 12) := box27033_6_gram1_leftRows.map Grid.ofRows
private theorem box27033_6_gram1_left_eq : splitChild? row27033Orientation.signs box27033_6_gram0_left 0 0 4 7 (-118102107965449) false = box27033_6_gram1_left := by decide +kernel

private def box27033_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_6_gram0_left 0 0 4 7 (-118102107965449) true).map Grid.toRows)
private def box27033_6_gram1_right : Option (Grid 12) := box27033_6_gram1_rightRows.map Grid.ofRows
private theorem box27033_6_gram1_right_eq : splitChild? row27033Orientation.signs box27033_6_gram0_left 0 0 4 7 (-118102107965449) true = box27033_6_gram1_right := by decide +kernel

private theorem box27033_6_gram2_run : box27033_6_gram1_left.bind (run row27033Orientation.signs 0 0x0) = box27033_6_gram1_left :=
  run_from_zero row27033Orientation.signs 0 box27033_6_gram1_left

private def box27033_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_6_gram1_left 0 0 0 7 (66641564686244) false).map Grid.toRows)
private def box27033_6_gram2_left : Option (Grid 12) := box27033_6_gram2_leftRows.map Grid.ofRows
private theorem box27033_6_gram2_left_eq : splitChild? row27033Orientation.signs box27033_6_gram1_left 0 0 0 7 (66641564686244) false = box27033_6_gram2_left := by decide +kernel

private def box27033_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_6_gram1_left 0 0 0 7 (66641564686244) true).map Grid.toRows)
private def box27033_6_gram2_right : Option (Grid 12) := box27033_6_gram2_rightRows.map Grid.ofRows
private theorem box27033_6_gram2_right_eq : splitChild? row27033Orientation.signs box27033_6_gram1_left 0 0 0 7 (66641564686244) true = box27033_6_gram2_right := by decide +kernel

private theorem box27033_6_gram3_run : box27033_6_gram2_left.bind (run row27033Orientation.signs 0 0x0) = box27033_6_gram2_left :=
  run_from_zero row27033Orientation.signs 0 box27033_6_gram2_left

private def box27033_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_6_gram2_left 0 0 4 7 (-162238021226246) false).map Grid.toRows)
private def box27033_6_gram3_left : Option (Grid 12) := box27033_6_gram3_leftRows.map Grid.ofRows
private theorem box27033_6_gram3_left_eq : splitChild? row27033Orientation.signs box27033_6_gram2_left 0 0 4 7 (-162238021226246) false = box27033_6_gram3_left := by decide +kernel

private def box27033_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_6_gram2_left 0 0 4 7 (-162238021226246) true).map Grid.toRows)
private def box27033_6_gram3_right : Option (Grid 12) := box27033_6_gram3_rightRows.map Grid.ofRows
private theorem box27033_6_gram3_right_eq : splitChild? row27033Orientation.signs box27033_6_gram2_left 0 0 4 7 (-162238021226246) true = box27033_6_gram3_right := by decide +kernel

private theorem box27033_6_gram4_run : box27033_6_gram3_left.bind (run row27033Orientation.signs 0 0x0) = box27033_6_gram3_left :=
  run_from_zero row27033Orientation.signs 0 box27033_6_gram3_left

private def box27033_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_6_gram3_left 0 0 0 7 (43352836386111) false).map Grid.toRows)
private def box27033_6_gram4_left : Option (Grid 12) := box27033_6_gram4_leftRows.map Grid.ofRows
private theorem box27033_6_gram4_left_eq : splitChild? row27033Orientation.signs box27033_6_gram3_left 0 0 0 7 (43352836386111) false = box27033_6_gram4_left := by decide +kernel

private def box27033_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_6_gram3_left 0 0 0 7 (43352836386111) true).map Grid.toRows)
private def box27033_6_gram4_right : Option (Grid 12) := box27033_6_gram4_rightRows.map Grid.ofRows
private theorem box27033_6_gram4_right_eq : splitChild? row27033Orientation.signs box27033_6_gram3_left 0 0 0 7 (43352836386111) true = box27033_6_gram4_right := by decide +kernel

private def box27033_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_6_gram4_left.bind (run row27033Orientation.signs 20 0x60727640607276406072764060727640759660727640607276406072764060727640607242707640))).map Grid.toRows)
private def box27033_6_gram5_run0 : Option (Grid 12) := box27033_6_gram5_run0Rows.map Grid.ofRows
private theorem box27033_6_gram5_run0_eq : (box27033_6_gram4_left.bind (run row27033Orientation.signs 20 0x60727640607276406072764060727640759660727640607276406072764060727640607242707640)) = box27033_6_gram5_run0 := by decide +kernel

private theorem box27033_6_gram5_run : box27033_6_gram4_left.bind (run row27033Orientation.signs 20 0x60727640607276406072764060727640759660727640607276406072764060727640607242707640) = box27033_6_gram5_run0 :=
  box27033_6_gram5_run0_eq

private def box27033_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_6_gram5_run0 0 0 4 7 (-184305977856645) false).map Grid.toRows)
private def box27033_6_gram5_left : Option (Grid 12) := box27033_6_gram5_leftRows.map Grid.ofRows
private theorem box27033_6_gram5_left_eq : splitChild? row27033Orientation.signs box27033_6_gram5_run0 0 0 4 7 (-184305977856645) false = box27033_6_gram5_left := by decide +kernel

private def box27033_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_6_gram5_run0 0 0 4 7 (-184305977856645) true).map Grid.toRows)
private def box27033_6_gram5_right : Option (Grid 12) := box27033_6_gram5_rightRows.map Grid.ofRows
private theorem box27033_6_gram5_right_eq : splitChild? row27033Orientation.signs box27033_6_gram5_run0 0 0 4 7 (-184305977856645) true = box27033_6_gram5_right := by decide +kernel

private def box27033_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_6_gram5_left.bind (run row27033Orientation.signs 32 0x60747064605460735073756354637653637263715470764075407340614032107596719591745073604254717341217076407540714042977596719450746072427076407340))).map Grid.toRows)
private def box27033_6_gram6_run0 : Option (Grid 12) := box27033_6_gram6_run0Rows.map Grid.ofRows
private theorem box27033_6_gram6_run0_eq : (box27033_6_gram5_left.bind (run row27033Orientation.signs 32 0x60747064605460735073756354637653637263715470764075407340614032107596719591745073604254717341217076407540714042977596719450746072427076407340)) = box27033_6_gram6_run0 := by decide +kernel

private def box27033_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_6_gram6_run0.bind (run row27033Orientation.signs 3 0x607470646054))).map Grid.toRows)
private def box27033_6_gram6_run32 : Option (Grid 12) := box27033_6_gram6_run32Rows.map Grid.ofRows
private theorem box27033_6_gram6_run32_eq : (box27033_6_gram6_run0.bind (run row27033Orientation.signs 3 0x607470646054)) = box27033_6_gram6_run32 := by decide +kernel

private theorem box27033_6_gram6_run : box27033_6_gram5_left.bind (run row27033Orientation.signs 35 0x60747064605460735073756354637653637263715470764075407340614032107596719591745073604254717341217076407540714042977596719450746072427076407340) = box27033_6_gram6_run32 :=
  run_from_eq row27033Orientation.signs 32 3 0x60747064605460735073756354637653637263715470764075407340614032107596719591745073604254717341217076407540714042977596719450746072427076407340 box27033_6_gram6_run0_eq (box27033_6_gram6_run32_eq)

def box27033_6_gram6 : Tree 12 := .close 35 0x60747064605460735073756354637653637263715470764075407340614032107596719591745073604254717341217076407540714042977596719450746072427076407340
private theorem box27033_6_gram6_checked : box27033_6_gram6.checkToFrom row27033Orientation.signs (fun _ => false) box27033_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box27033_6_gram6_run (by decide +kernel)

private def box27033_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_6_gram5_right.bind (run row27033Orientation.signs 3 0x642042976074))).map Grid.toRows)
private def box27033_6_gram7_run0 : Option (Grid 12) := box27033_6_gram7_run0Rows.map Grid.ofRows
private theorem box27033_6_gram7_run0_eq : (box27033_6_gram5_right.bind (run row27033Orientation.signs 3 0x642042976074)) = box27033_6_gram7_run0 := by decide +kernel

private theorem box27033_6_gram7_run : box27033_6_gram5_right.bind (run row27033Orientation.signs 3 0x642042976074) = box27033_6_gram7_run0 :=
  box27033_6_gram7_run0_eq

def box27033_6_gram7 : Tree 12 := .close 3 0x642042976074
private theorem box27033_6_gram7_checked : box27033_6_gram7.checkToFrom row27033Orientation.signs (fun _ => false) box27033_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box27033_6_gram7_run (by decide +kernel)

def box27033_6_gram5 : Tree 12 := .split 20 0x60727640607276406072764060727640759660727640607276406072764060727640607242707640 4 7 (-184305977856645) box27033_6_gram6 box27033_6_gram7
private theorem box27033_6_gram5_checked : box27033_6_gram5.checkToFrom row27033Orientation.signs (fun _ => false) box27033_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box27033_6_gram5_run box27033_6_gram5_left_eq box27033_6_gram5_right_eq box27033_6_gram6_checked box27033_6_gram7_checked

private def box27033_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_6_gram4_right.bind (run row27033Orientation.signs 10 0x9140913093109074907292767640607276406072))).map Grid.toRows)
private def box27033_6_gram8_run0 : Option (Grid 12) := box27033_6_gram8_run0Rows.map Grid.ofRows
private theorem box27033_6_gram8_run0_eq : (box27033_6_gram4_right.bind (run row27033Orientation.signs 10 0x9140913093109074907292767640607276406072)) = box27033_6_gram8_run0 := by decide +kernel

private theorem box27033_6_gram8_run : box27033_6_gram4_right.bind (run row27033Orientation.signs 10 0x9140913093109074907292767640607276406072) = box27033_6_gram8_run0 :=
  box27033_6_gram8_run0_eq

def box27033_6_gram8 : Tree 12 := .close 10 0x9140913093109074907292767640607276406072
private theorem box27033_6_gram8_checked : box27033_6_gram8.checkToFrom row27033Orientation.signs (fun _ => false) box27033_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box27033_6_gram8_run (by decide +kernel)

def box27033_6_gram4 : Tree 12 := .split 0 0x0 0 7 (43352836386111) box27033_6_gram5 box27033_6_gram8
private theorem box27033_6_gram4_checked : box27033_6_gram4.checkToFrom row27033Orientation.signs (fun _ => false) box27033_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box27033_6_gram4_run box27033_6_gram4_left_eq box27033_6_gram4_right_eq box27033_6_gram5_checked box27033_6_gram8_checked

private def box27033_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_6_gram3_right.bind (run row27033Orientation.signs 6 0x706460727640607460727640))).map Grid.toRows)
private def box27033_6_gram9_run0 : Option (Grid 12) := box27033_6_gram9_run0Rows.map Grid.ofRows
private theorem box27033_6_gram9_run0_eq : (box27033_6_gram3_right.bind (run row27033Orientation.signs 6 0x706460727640607460727640)) = box27033_6_gram9_run0 := by decide +kernel

private theorem box27033_6_gram9_run : box27033_6_gram3_right.bind (run row27033Orientation.signs 6 0x706460727640607460727640) = box27033_6_gram9_run0 :=
  box27033_6_gram9_run0_eq

def box27033_6_gram9 : Tree 12 := .close 6 0x706460727640607460727640
private theorem box27033_6_gram9_checked : box27033_6_gram9.checkToFrom row27033Orientation.signs (fun _ => false) box27033_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box27033_6_gram9_run (by decide +kernel)

def box27033_6_gram3 : Tree 12 := .split 0 0x0 4 7 (-162238021226246) box27033_6_gram4 box27033_6_gram9
private theorem box27033_6_gram3_checked : box27033_6_gram3.checkToFrom row27033Orientation.signs (fun _ => false) box27033_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box27033_6_gram3_run box27033_6_gram3_left_eq box27033_6_gram3_right_eq box27033_6_gram4_checked box27033_6_gram9_checked

private def box27033_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_6_gram2_right.bind (run row27033Orientation.signs 3 0x607273407320))).map Grid.toRows)
private def box27033_6_gram10_run0 : Option (Grid 12) := box27033_6_gram10_run0Rows.map Grid.ofRows
private theorem box27033_6_gram10_run0_eq : (box27033_6_gram2_right.bind (run row27033Orientation.signs 3 0x607273407320)) = box27033_6_gram10_run0 := by decide +kernel

private theorem box27033_6_gram10_run : box27033_6_gram2_right.bind (run row27033Orientation.signs 3 0x607273407320) = box27033_6_gram10_run0 :=
  box27033_6_gram10_run0_eq

private def box27033_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_6_gram10_run0 0 0 4 7 (-162238021226246) false).map Grid.toRows)
private def box27033_6_gram10_left : Option (Grid 12) := box27033_6_gram10_leftRows.map Grid.ofRows
private theorem box27033_6_gram10_left_eq : splitChild? row27033Orientation.signs box27033_6_gram10_run0 0 0 4 7 (-162238021226246) false = box27033_6_gram10_left := by decide +kernel

private def box27033_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_6_gram10_run0 0 0 4 7 (-162238021226246) true).map Grid.toRows)
private def box27033_6_gram10_right : Option (Grid 12) := box27033_6_gram10_rightRows.map Grid.ofRows
private theorem box27033_6_gram10_right_eq : splitChild? row27033Orientation.signs box27033_6_gram10_run0 0 0 4 7 (-162238021226246) true = box27033_6_gram10_right := by decide +kernel

private def box27033_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_6_gram10_left.bind (run row27033Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27033_6_gram11_run0 : Option (Grid 12) := box27033_6_gram11_run0Rows.map Grid.ofRows
private theorem box27033_6_gram11_run0_eq : (box27033_6_gram10_left.bind (run row27033Orientation.signs 1 0x7194)) = box27033_6_gram11_run0 := by decide +kernel

private theorem box27033_6_gram11_run : box27033_6_gram10_left.bind (run row27033Orientation.signs 1 0x7194) = box27033_6_gram11_run0 :=
  box27033_6_gram11_run0_eq

private def box27033_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_6_gram11_run0 0 0 0 7 (89930292986377) false).map Grid.toRows)
private def box27033_6_gram11_left : Option (Grid 12) := box27033_6_gram11_leftRows.map Grid.ofRows
private theorem box27033_6_gram11_left_eq : splitChild? row27033Orientation.signs box27033_6_gram11_run0 0 0 0 7 (89930292986377) false = box27033_6_gram11_left := by decide +kernel

private def box27033_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_6_gram11_run0 0 0 0 7 (89930292986377) true).map Grid.toRows)
private def box27033_6_gram11_right : Option (Grid 12) := box27033_6_gram11_rightRows.map Grid.ofRows
private theorem box27033_6_gram11_right_eq : splitChild? row27033Orientation.signs box27033_6_gram11_run0 0 0 0 7 (89930292986377) true = box27033_6_gram11_right := by decide +kernel

private def box27033_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_6_gram11_left.bind (run row27033Orientation.signs 18 0xb07373b2b372b072b7327340321073949364b06221606340614063206072327076407340))).map Grid.toRows)
private def box27033_6_gram12_run0 : Option (Grid 12) := box27033_6_gram12_run0Rows.map Grid.ofRows
private theorem box27033_6_gram12_run0_eq : (box27033_6_gram11_left.bind (run row27033Orientation.signs 18 0xb07373b2b372b072b7327340321073949364b06221606340614063206072327076407340)) = box27033_6_gram12_run0 := by decide +kernel

private theorem box27033_6_gram12_run : box27033_6_gram11_left.bind (run row27033Orientation.signs 18 0xb07373b2b372b072b7327340321073949364b06221606340614063206072327076407340) = box27033_6_gram12_run0 :=
  box27033_6_gram12_run0_eq

def box27033_6_gram12 : Tree 12 := .close 18 0xb07373b2b372b072b7327340321073949364b06221606340614063206072327076407340
private theorem box27033_6_gram12_checked : box27033_6_gram12.checkToFrom row27033Orientation.signs (fun _ => false) box27033_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box27033_6_gram12_run (by decide +kernel)

private def box27033_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_6_gram11_right.bind (run row27033Orientation.signs 3 0xb06290726072))).map Grid.toRows)
private def box27033_6_gram13_run0 : Option (Grid 12) := box27033_6_gram13_run0Rows.map Grid.ofRows
private theorem box27033_6_gram13_run0_eq : (box27033_6_gram11_right.bind (run row27033Orientation.signs 3 0xb06290726072)) = box27033_6_gram13_run0 := by decide +kernel

private theorem box27033_6_gram13_run : box27033_6_gram11_right.bind (run row27033Orientation.signs 3 0xb06290726072) = box27033_6_gram13_run0 :=
  box27033_6_gram13_run0_eq

private def box27033_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_6_gram13_run0 0 0 4 7 (-184305977856645) false).map Grid.toRows)
private def box27033_6_gram13_left : Option (Grid 12) := box27033_6_gram13_leftRows.map Grid.ofRows
private theorem box27033_6_gram13_left_eq : splitChild? row27033Orientation.signs box27033_6_gram13_run0 0 0 4 7 (-184305977856645) false = box27033_6_gram13_left := by decide +kernel

private def box27033_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_6_gram13_run0 0 0 4 7 (-184305977856645) true).map Grid.toRows)
private def box27033_6_gram13_right : Option (Grid 12) := box27033_6_gram13_rightRows.map Grid.ofRows
private theorem box27033_6_gram13_right_eq : splitChild? row27033Orientation.signs box27033_6_gram13_run0 0 0 4 7 (-184305977856645) true = box27033_6_gram13_right := by decide +kernel

private def box27033_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_6_gram13_left.bind (run row27033Orientation.signs 10 0xb083b0738073b372b07232707340734171407194))).map Grid.toRows)
private def box27033_6_gram14_run0 : Option (Grid 12) := box27033_6_gram14_run0Rows.map Grid.ofRows
private theorem box27033_6_gram14_run0_eq : (box27033_6_gram13_left.bind (run row27033Orientation.signs 10 0xb083b0738073b372b07232707340734171407194)) = box27033_6_gram14_run0 := by decide +kernel

private theorem box27033_6_gram14_run : box27033_6_gram13_left.bind (run row27033Orientation.signs 10 0xb083b0738073b372b07232707340734171407194) = box27033_6_gram14_run0 :=
  box27033_6_gram14_run0_eq

def box27033_6_gram14 : Tree 12 := .close 10 0xb083b0738073b372b07232707340734171407194
private theorem box27033_6_gram14_checked : box27033_6_gram14.checkToFrom row27033Orientation.signs (fun _ => false) box27033_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box27033_6_gram14_run (by decide +kernel)

private def box27033_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_6_gram13_right.bind (run row27033Orientation.signs 4 0x1094917490747140))).map Grid.toRows)
private def box27033_6_gram15_run0 : Option (Grid 12) := box27033_6_gram15_run0Rows.map Grid.ofRows
private theorem box27033_6_gram15_run0_eq : (box27033_6_gram13_right.bind (run row27033Orientation.signs 4 0x1094917490747140)) = box27033_6_gram15_run0 := by decide +kernel

private theorem box27033_6_gram15_run : box27033_6_gram13_right.bind (run row27033Orientation.signs 4 0x1094917490747140) = box27033_6_gram15_run0 :=
  box27033_6_gram15_run0_eq

def box27033_6_gram15 : Tree 12 := .close 4 0x1094917490747140
private theorem box27033_6_gram15_checked : box27033_6_gram15.checkToFrom row27033Orientation.signs (fun _ => false) box27033_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box27033_6_gram15_run (by decide +kernel)

def box27033_6_gram13 : Tree 12 := .split 3 0xb06290726072 4 7 (-184305977856645) box27033_6_gram14 box27033_6_gram15
private theorem box27033_6_gram13_checked : box27033_6_gram13.checkToFrom row27033Orientation.signs (fun _ => false) box27033_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box27033_6_gram13_run box27033_6_gram13_left_eq box27033_6_gram13_right_eq box27033_6_gram14_checked box27033_6_gram15_checked

def box27033_6_gram11 : Tree 12 := .split 1 0x7194 0 7 (89930292986377) box27033_6_gram12 box27033_6_gram13
private theorem box27033_6_gram11_checked : box27033_6_gram11.checkToFrom row27033Orientation.signs (fun _ => false) box27033_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box27033_6_gram11_run box27033_6_gram11_left_eq box27033_6_gram11_right_eq box27033_6_gram12_checked box27033_6_gram13_checked

private def box27033_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_6_gram10_right.bind (run row27033Orientation.signs 15 0x705373615061756076407340634061407130632060747354607275627640))).map Grid.toRows)
private def box27033_6_gram16_run0 : Option (Grid 12) := box27033_6_gram16_run0Rows.map Grid.ofRows
private theorem box27033_6_gram16_run0_eq : (box27033_6_gram10_right.bind (run row27033Orientation.signs 15 0x705373615061756076407340634061407130632060747354607275627640)) = box27033_6_gram16_run0 := by decide +kernel

private theorem box27033_6_gram16_run : box27033_6_gram10_right.bind (run row27033Orientation.signs 15 0x705373615061756076407340634061407130632060747354607275627640) = box27033_6_gram16_run0 :=
  box27033_6_gram16_run0_eq

def box27033_6_gram16 : Tree 12 := .close 15 0x705373615061756076407340634061407130632060747354607275627640
private theorem box27033_6_gram16_checked : box27033_6_gram16.checkToFrom row27033Orientation.signs (fun _ => false) box27033_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box27033_6_gram16_run (by decide +kernel)

def box27033_6_gram10 : Tree 12 := .split 3 0x607273407320 4 7 (-162238021226246) box27033_6_gram11 box27033_6_gram16
private theorem box27033_6_gram10_checked : box27033_6_gram10.checkToFrom row27033Orientation.signs (fun _ => false) box27033_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27033_6_gram10_run box27033_6_gram10_left_eq box27033_6_gram10_right_eq box27033_6_gram11_checked box27033_6_gram16_checked

def box27033_6_gram2 : Tree 12 := .split 0 0x0 0 7 (66641564686244) box27033_6_gram3 box27033_6_gram10
private theorem box27033_6_gram2_checked : box27033_6_gram2.checkToFrom row27033Orientation.signs (fun _ => false) box27033_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27033_6_gram2_run box27033_6_gram2_left_eq box27033_6_gram2_right_eq box27033_6_gram3_checked box27033_6_gram10_checked

private def box27033_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_6_gram1_right.bind (run row27033Orientation.signs 6 0x706460727640607460727640))).map Grid.toRows)
private def box27033_6_gram17_run0 : Option (Grid 12) := box27033_6_gram17_run0Rows.map Grid.ofRows
private theorem box27033_6_gram17_run0_eq : (box27033_6_gram1_right.bind (run row27033Orientation.signs 6 0x706460727640607460727640)) = box27033_6_gram17_run0 := by decide +kernel

private theorem box27033_6_gram17_run : box27033_6_gram1_right.bind (run row27033Orientation.signs 6 0x706460727640607460727640) = box27033_6_gram17_run0 :=
  box27033_6_gram17_run0_eq

def box27033_6_gram17 : Tree 12 := .close 6 0x706460727640607460727640
private theorem box27033_6_gram17_checked : box27033_6_gram17.checkToFrom row27033Orientation.signs (fun _ => false) box27033_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box27033_6_gram17_run (by decide +kernel)

def box27033_6_gram1 : Tree 12 := .split 0 0x0 4 7 (-118102107965449) box27033_6_gram2 box27033_6_gram17
private theorem box27033_6_gram1_checked : box27033_6_gram1.checkToFrom row27033Orientation.signs (fun _ => false) box27033_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27033_6_gram1_run box27033_6_gram1_left_eq box27033_6_gram1_right_eq box27033_6_gram2_checked box27033_6_gram17_checked

private def box27033_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_6_gram0_right.bind (run row27033Orientation.signs 9 0x93646340b1406310b072b062614060727320))).map Grid.toRows)
private def box27033_6_gram18_run0 : Option (Grid 12) := box27033_6_gram18_run0Rows.map Grid.ofRows
private theorem box27033_6_gram18_run0_eq : (box27033_6_gram0_right.bind (run row27033Orientation.signs 9 0x93646340b1406310b072b062614060727320)) = box27033_6_gram18_run0 := by decide +kernel

private theorem box27033_6_gram18_run : box27033_6_gram0_right.bind (run row27033Orientation.signs 9 0x93646340b1406310b072b062614060727320) = box27033_6_gram18_run0 :=
  box27033_6_gram18_run0_eq

private def box27033_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_6_gram18_run0 0 0 4 7 (-118102107965449) false).map Grid.toRows)
private def box27033_6_gram18_left : Option (Grid 12) := box27033_6_gram18_leftRows.map Grid.ofRows
private theorem box27033_6_gram18_left_eq : splitChild? row27033Orientation.signs box27033_6_gram18_run0 0 0 4 7 (-118102107965449) false = box27033_6_gram18_left := by decide +kernel

private def box27033_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_6_gram18_run0 0 0 4 7 (-118102107965449) true).map Grid.toRows)
private def box27033_6_gram18_right : Option (Grid 12) := box27033_6_gram18_rightRows.map Grid.ofRows
private theorem box27033_6_gram18_right_eq : splitChild? row27033Orientation.signs box27033_6_gram18_run0 0 0 4 7 (-118102107965449) true = box27033_6_gram18_right := by decide +kernel

private def box27033_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_6_gram18_left.bind (run row27033Orientation.signs 5 0x91439341429771949143))).map Grid.toRows)
private def box27033_6_gram19_run0 : Option (Grid 12) := box27033_6_gram19_run0Rows.map Grid.ofRows
private theorem box27033_6_gram19_run0_eq : (box27033_6_gram18_left.bind (run row27033Orientation.signs 5 0x91439341429771949143)) = box27033_6_gram19_run0 := by decide +kernel

private theorem box27033_6_gram19_run : box27033_6_gram18_left.bind (run row27033Orientation.signs 5 0x91439341429771949143) = box27033_6_gram19_run0 :=
  box27033_6_gram19_run0_eq

private def box27033_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_6_gram19_run0 0 0 0 7 (159796477886776) false).map Grid.toRows)
private def box27033_6_gram19_left : Option (Grid 12) := box27033_6_gram19_leftRows.map Grid.ofRows
private theorem box27033_6_gram19_left_eq : splitChild? row27033Orientation.signs box27033_6_gram19_run0 0 0 0 7 (159796477886776) false = box27033_6_gram19_left := by decide +kernel

private def box27033_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_6_gram19_run0 0 0 0 7 (159796477886776) true).map Grid.toRows)
private def box27033_6_gram19_right : Option (Grid 12) := box27033_6_gram19_rightRows.map Grid.ofRows
private theorem box27033_6_gram19_right_eq : splitChild? row27033Orientation.signs box27033_6_gram19_run0 0 0 0 7 (159796477886776) true = box27033_6_gram19_right := by decide +kernel

private def box27033_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_6_gram19_left.bind (run row27033Orientation.signs 3 0x6340b0726072))).map Grid.toRows)
private def box27033_6_gram20_run0 : Option (Grid 12) := box27033_6_gram20_run0Rows.map Grid.ofRows
private theorem box27033_6_gram20_run0_eq : (box27033_6_gram19_left.bind (run row27033Orientation.signs 3 0x6340b0726072)) = box27033_6_gram20_run0 := by decide +kernel

private theorem box27033_6_gram20_run : box27033_6_gram19_left.bind (run row27033Orientation.signs 3 0x6340b0726072) = box27033_6_gram20_run0 :=
  box27033_6_gram20_run0_eq

private def box27033_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_6_gram20_run0 0 0 4 7 (-162238021226246) false).map Grid.toRows)
private def box27033_6_gram20_left : Option (Grid 12) := box27033_6_gram20_leftRows.map Grid.ofRows
private theorem box27033_6_gram20_left_eq : splitChild? row27033Orientation.signs box27033_6_gram20_run0 0 0 4 7 (-162238021226246) false = box27033_6_gram20_left := by decide +kernel

private def box27033_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_6_gram20_run0 0 0 4 7 (-162238021226246) true).map Grid.toRows)
private def box27033_6_gram20_right : Option (Grid 12) := box27033_6_gram20_rightRows.map Grid.ofRows
private theorem box27033_6_gram20_right_eq : splitChild? row27033Orientation.signs box27033_6_gram20_run0 0 0 4 7 (-162238021226246) true = box27033_6_gram20_right := by decide +kernel

private def box27033_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_6_gram20_left.bind (run row27033Orientation.signs 17 0xb073b043b472b372423132702130732032b7b083b3723270732032b7732032b77364))).map Grid.toRows)
private def box27033_6_gram21_run0 : Option (Grid 12) := box27033_6_gram21_run0Rows.map Grid.ofRows
private theorem box27033_6_gram21_run0_eq : (box27033_6_gram20_left.bind (run row27033Orientation.signs 17 0xb073b043b472b372423132702130732032b7b083b3723270732032b7732032b77364)) = box27033_6_gram21_run0 := by decide +kernel

private theorem box27033_6_gram21_run : box27033_6_gram20_left.bind (run row27033Orientation.signs 17 0xb073b043b472b372423132702130732032b7b083b3723270732032b7732032b77364) = box27033_6_gram21_run0 :=
  box27033_6_gram21_run0_eq

def box27033_6_gram21 : Tree 12 := .close 17 0xb073b043b472b372423132702130732032b7b083b3723270732032b7732032b77364
private theorem box27033_6_gram21_checked : box27033_6_gram21.checkToFrom row27033Orientation.signs (fun _ => false) box27033_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box27033_6_gram21_run (by decide +kernel)

private def box27033_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_6_gram20_right.bind (run row27033Orientation.signs 10 0x93b6b39693649341b36063409143607293417640))).map Grid.toRows)
private def box27033_6_gram22_run0 : Option (Grid 12) := box27033_6_gram22_run0Rows.map Grid.ofRows
private theorem box27033_6_gram22_run0_eq : (box27033_6_gram20_right.bind (run row27033Orientation.signs 10 0x93b6b39693649341b36063409143607293417640)) = box27033_6_gram22_run0 := by decide +kernel

private theorem box27033_6_gram22_run : box27033_6_gram20_right.bind (run row27033Orientation.signs 10 0x93b6b39693649341b36063409143607293417640) = box27033_6_gram22_run0 :=
  box27033_6_gram22_run0_eq

def box27033_6_gram22 : Tree 12 := .close 10 0x93b6b39693649341b36063409143607293417640
private theorem box27033_6_gram22_checked : box27033_6_gram22.checkToFrom row27033Orientation.signs (fun _ => false) box27033_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box27033_6_gram22_run (by decide +kernel)

def box27033_6_gram20 : Tree 12 := .split 3 0x6340b0726072 4 7 (-162238021226246) box27033_6_gram21 box27033_6_gram22
private theorem box27033_6_gram20_checked : box27033_6_gram20.checkToFrom row27033Orientation.signs (fun _ => false) box27033_6_gram19_left = true :=
  Tree.checkToFrom_split_eq box27033_6_gram20_run box27033_6_gram20_left_eq box27033_6_gram20_right_eq box27033_6_gram21_checked box27033_6_gram22_checked

private def box27033_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_6_gram19_right.bind (run row27033Orientation.signs 22 0xb721b13021307120321021b7b083b14371b2b472b37242312130321021b7b194736476539143934171307320))).map Grid.toRows)
private def box27033_6_gram23_run0 : Option (Grid 12) := box27033_6_gram23_run0Rows.map Grid.ofRows
private theorem box27033_6_gram23_run0_eq : (box27033_6_gram19_right.bind (run row27033Orientation.signs 22 0xb721b13021307120321021b7b083b14371b2b472b37242312130321021b7b194736476539143934171307320)) = box27033_6_gram23_run0 := by decide +kernel

private theorem box27033_6_gram23_run : box27033_6_gram19_right.bind (run row27033Orientation.signs 22 0xb721b13021307120321021b7b083b14371b2b472b37242312130321021b7b194736476539143934171307320) = box27033_6_gram23_run0 :=
  box27033_6_gram23_run0_eq

def box27033_6_gram23 : Tree 12 := .close 22 0xb721b13021307120321021b7b083b14371b2b472b37242312130321021b7b194736476539143934171307320
private theorem box27033_6_gram23_checked : box27033_6_gram23.checkToFrom row27033Orientation.signs (fun _ => false) box27033_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box27033_6_gram23_run (by decide +kernel)

def box27033_6_gram19 : Tree 12 := .split 5 0x91439341429771949143 0 7 (159796477886776) box27033_6_gram20 box27033_6_gram23
private theorem box27033_6_gram19_checked : box27033_6_gram19.checkToFrom row27033Orientation.signs (fun _ => false) box27033_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box27033_6_gram19_run box27033_6_gram19_left_eq box27033_6_gram19_right_eq box27033_6_gram20_checked box27033_6_gram23_checked

private def box27033_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_6_gram18_right.bind (run row27033Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27033_6_gram24_run0 : Option (Grid 12) := box27033_6_gram24_run0Rows.map Grid.ofRows
private theorem box27033_6_gram24_run0_eq : (box27033_6_gram18_right.bind (run row27033Orientation.signs 1 0x4297)) = box27033_6_gram24_run0 := by decide +kernel

private theorem box27033_6_gram24_run : box27033_6_gram18_right.bind (run row27033Orientation.signs 1 0x4297) = box27033_6_gram24_run0 :=
  box27033_6_gram24_run0_eq

private def box27033_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_6_gram24_run0 0 0 0 7 (159796477886776) false).map Grid.toRows)
private def box27033_6_gram24_left : Option (Grid 12) := box27033_6_gram24_leftRows.map Grid.ofRows
private theorem box27033_6_gram24_left_eq : splitChild? row27033Orientation.signs box27033_6_gram24_run0 0 0 0 7 (159796477886776) false = box27033_6_gram24_left := by decide +kernel

private def box27033_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_6_gram24_run0 0 0 0 7 (159796477886776) true).map Grid.toRows)
private def box27033_6_gram24_right : Option (Grid 12) := box27033_6_gram24_rightRows.map Grid.ofRows
private theorem box27033_6_gram24_right_eq : splitChild? row27033Orientation.signs box27033_6_gram24_run0 0 0 0 7 (159796477886776) true = box27033_6_gram24_right := by decide +kernel

private def box27033_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_6_gram24_left.bind (run row27033Orientation.signs 5 0x70656074706250417640))).map Grid.toRows)
private def box27033_6_gram25_run0 : Option (Grid 12) := box27033_6_gram25_run0Rows.map Grid.ofRows
private theorem box27033_6_gram25_run0_eq : (box27033_6_gram24_left.bind (run row27033Orientation.signs 5 0x70656074706250417640)) = box27033_6_gram25_run0 := by decide +kernel

private theorem box27033_6_gram25_run : box27033_6_gram24_left.bind (run row27033Orientation.signs 5 0x70656074706250417640) = box27033_6_gram25_run0 :=
  box27033_6_gram25_run0_eq

def box27033_6_gram25 : Tree 12 := .close 5 0x70656074706250417640
private theorem box27033_6_gram25_checked : box27033_6_gram25.checkToFrom row27033Orientation.signs (fun _ => false) box27033_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box27033_6_gram25_run (by decide +kernel)

private def box27033_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_6_gram24_right.bind (run row27033Orientation.signs 15 0x42b742977496b4727642423142302130321021b7b1947653914371407320))).map Grid.toRows)
private def box27033_6_gram26_run0 : Option (Grid 12) := box27033_6_gram26_run0Rows.map Grid.ofRows
private theorem box27033_6_gram26_run0_eq : (box27033_6_gram24_right.bind (run row27033Orientation.signs 15 0x42b742977496b4727642423142302130321021b7b1947653914371407320)) = box27033_6_gram26_run0 := by decide +kernel

private theorem box27033_6_gram26_run : box27033_6_gram24_right.bind (run row27033Orientation.signs 15 0x42b742977496b4727642423142302130321021b7b1947653914371407320) = box27033_6_gram26_run0 :=
  box27033_6_gram26_run0_eq

def box27033_6_gram26 : Tree 12 := .close 15 0x42b742977496b4727642423142302130321021b7b1947653914371407320
private theorem box27033_6_gram26_checked : box27033_6_gram26.checkToFrom row27033Orientation.signs (fun _ => false) box27033_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box27033_6_gram26_run (by decide +kernel)

def box27033_6_gram24 : Tree 12 := .split 1 0x4297 0 7 (159796477886776) box27033_6_gram25 box27033_6_gram26
private theorem box27033_6_gram24_checked : box27033_6_gram24.checkToFrom row27033Orientation.signs (fun _ => false) box27033_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box27033_6_gram24_run box27033_6_gram24_left_eq box27033_6_gram24_right_eq box27033_6_gram25_checked box27033_6_gram26_checked

def box27033_6_gram18 : Tree 12 := .split 9 0x93646340b1406310b072b062614060727320 4 7 (-118102107965449) box27033_6_gram19 box27033_6_gram24
private theorem box27033_6_gram18_checked : box27033_6_gram18.checkToFrom row27033Orientation.signs (fun _ => false) box27033_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27033_6_gram18_run box27033_6_gram18_left_eq box27033_6_gram18_right_eq box27033_6_gram19_checked box27033_6_gram24_checked

def box27033_6_gram0 : Tree 12 := .split 11 0x934190412130321091545491213092b77195915476b2 0 7 (113219021286510) box27033_6_gram1 box27033_6_gram18
private theorem box27033_6_gram0_checked : box27033_6_gram0.checkToFrom row27033Orientation.signs (fun _ => false) box27033_6_start = true :=
  Tree.checkToFrom_split_eq box27033_6_gram0_run box27033_6_gram0_left_eq box27033_6_gram0_right_eq box27033_6_gram1_checked box27033_6_gram18_checked

def box27033_6 : CoherenceTree 12 := .box box27033_6_gram0

theorem box27033_6_checked : box27033_6.withAngles row27033Pattern row27033Orientation.signs row27033Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27033Pattern) (s := row27033Orientation.signs) (cuts := row27033Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27033_6_gram0)
    box27033_6_start_eq box27033_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
