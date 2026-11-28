module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26369 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26369_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26369Pattern row26369Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box26369_5_start : Option (Grid 12) := box26369_5_startRows.map Grid.ofRows
private theorem box26369_5_start_eq : (some (angleStart row26369Pattern row26369Cuts (205635062673177, 206004498580110))) = box26369_5_start := by decide +kernel

private def box26369_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_start.bind (run row26369Orientation.signs 5 0x2160549391539043a8b2))).map Grid.toRows)
private def box26369_5_gram0_run0 : Option (Grid 12) := box26369_5_gram0_run0Rows.map Grid.ofRows
private theorem box26369_5_gram0_run0_eq : (box26369_5_start.bind (run row26369Orientation.signs 5 0x2160549391539043a8b2)) = box26369_5_gram0_run0 := by decide +kernel

private theorem box26369_5_gram0_run : box26369_5_start.bind (run row26369Orientation.signs 5 0x2160549391539043a8b2) = box26369_5_gram0_run0 :=
  box26369_5_gram0_run0_eq

private def box26369_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram0_run0 0 0 0 7 (112494026408898) false).map Grid.toRows)
private def box26369_5_gram0_left : Option (Grid 12) := box26369_5_gram0_leftRows.map Grid.ofRows
private theorem box26369_5_gram0_left_eq : splitChild? row26369Orientation.signs box26369_5_gram0_run0 0 0 0 7 (112494026408898) false = box26369_5_gram0_left := by decide +kernel

private def box26369_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram0_run0 0 0 0 7 (112494026408898) true).map Grid.toRows)
private def box26369_5_gram0_right : Option (Grid 12) := box26369_5_gram0_rightRows.map Grid.ofRows
private theorem box26369_5_gram0_right_eq : splitChild? row26369Orientation.signs box26369_5_gram0_run0 0 0 0 7 (112494026408898) true = box26369_5_gram0_right := by decide +kernel

private def box26369_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram0_left.bind (run row26369Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26369_5_gram1_run0 : Option (Grid 12) := box26369_5_gram1_run0Rows.map Grid.ofRows
private theorem box26369_5_gram1_run0_eq : (box26369_5_gram0_left.bind (run row26369Orientation.signs 1 0x7340)) = box26369_5_gram1_run0 := by decide +kernel

private theorem box26369_5_gram1_run : box26369_5_gram0_left.bind (run row26369Orientation.signs 1 0x7340) = box26369_5_gram1_run0 :=
  box26369_5_gram1_run0_eq

private def box26369_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram1_run0 0 0 4 7 (-112494026408898) false).map Grid.toRows)
private def box26369_5_gram1_left : Option (Grid 12) := box26369_5_gram1_leftRows.map Grid.ofRows
private theorem box26369_5_gram1_left_eq : splitChild? row26369Orientation.signs box26369_5_gram1_run0 0 0 4 7 (-112494026408898) false = box26369_5_gram1_left := by decide +kernel

private def box26369_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram1_run0 0 0 4 7 (-112494026408898) true).map Grid.toRows)
private def box26369_5_gram1_right : Option (Grid 12) := box26369_5_gram1_rightRows.map Grid.ofRows
private theorem box26369_5_gram1_right_eq : splitChild? row26369Orientation.signs box26369_5_gram1_run0 0 0 4 7 (-112494026408898) true = box26369_5_gram1_right := by decide +kernel

private def box26369_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram1_left.bind (run row26369Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26369_5_gram2_run0 : Option (Grid 12) := box26369_5_gram2_run0Rows.map Grid.ofRows
private theorem box26369_5_gram2_run0_eq : (box26369_5_gram1_left.bind (run row26369Orientation.signs 1 0x7340)) = box26369_5_gram2_run0 := by decide +kernel

private theorem box26369_5_gram2_run : box26369_5_gram1_left.bind (run row26369Orientation.signs 1 0x7340) = box26369_5_gram2_run0 :=
  box26369_5_gram2_run0_eq

private def box26369_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram2_run0 0 0 0 7 (65738790323292) false).map Grid.toRows)
private def box26369_5_gram2_left : Option (Grid 12) := box26369_5_gram2_leftRows.map Grid.ofRows
private theorem box26369_5_gram2_left_eq : splitChild? row26369Orientation.signs box26369_5_gram2_run0 0 0 0 7 (65738790323292) false = box26369_5_gram2_left := by decide +kernel

private def box26369_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram2_run0 0 0 0 7 (65738790323292) true).map Grid.toRows)
private def box26369_5_gram2_right : Option (Grid 12) := box26369_5_gram2_rightRows.map Grid.ofRows
private theorem box26369_5_gram2_right_eq : splitChild? row26369Orientation.signs box26369_5_gram2_run0 0 0 0 7 (65738790323292) true = box26369_5_gram2_right := by decide +kernel

private def box26369_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram2_left.bind (run row26369Orientation.signs 9 0xa195a975a175917575937340714074307130))).map Grid.toRows)
private def box26369_5_gram3_run0 : Option (Grid 12) := box26369_5_gram3_run0Rows.map Grid.ofRows
private theorem box26369_5_gram3_run0_eq : (box26369_5_gram2_left.bind (run row26369Orientation.signs 9 0xa195a975a175917575937340714074307130)) = box26369_5_gram3_run0 := by decide +kernel

private theorem box26369_5_gram3_run : box26369_5_gram2_left.bind (run row26369Orientation.signs 9 0xa195a975a175917575937340714074307130) = box26369_5_gram3_run0 :=
  box26369_5_gram3_run0_eq

def box26369_5_gram3 : Tree 12 := .close 9 0xa195a975a175917575937340714074307130
private theorem box26369_5_gram3_checked : box26369_5_gram3.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box26369_5_gram3_run (by decide +kernel)

private def box26369_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram2_right.bind (run row26369Orientation.signs 2 0x71309072))).map Grid.toRows)
private def box26369_5_gram4_run0 : Option (Grid 12) := box26369_5_gram4_run0Rows.map Grid.ofRows
private theorem box26369_5_gram4_run0_eq : (box26369_5_gram2_right.bind (run row26369Orientation.signs 2 0x71309072)) = box26369_5_gram4_run0 := by decide +kernel

private theorem box26369_5_gram4_run : box26369_5_gram2_right.bind (run row26369Orientation.signs 2 0x71309072) = box26369_5_gram4_run0 :=
  box26369_5_gram4_run0_eq

private def box26369_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram4_run0 0 0 4 7 (-159248773215113) false).map Grid.toRows)
private def box26369_5_gram4_left : Option (Grid 12) := box26369_5_gram4_leftRows.map Grid.ofRows
private theorem box26369_5_gram4_left_eq : splitChild? row26369Orientation.signs box26369_5_gram4_run0 0 0 4 7 (-159248773215113) false = box26369_5_gram4_left := by decide +kernel

private def box26369_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram4_run0 0 0 4 7 (-159248773215113) true).map Grid.toRows)
private def box26369_5_gram4_right : Option (Grid 12) := box26369_5_gram4_rightRows.map Grid.ofRows
private theorem box26369_5_gram4_right_eq : splitChild? row26369Orientation.signs box26369_5_gram4_run0 0 0 4 7 (-159248773215113) true = box26369_5_gram4_right := by decide +kernel

private def box26369_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340))).map Grid.toRows)
private def box26369_5_gram5_run0 : Option (Grid 12) := box26369_5_gram5_run0Rows.map Grid.ofRows
private theorem box26369_5_gram5_run0_eq : (box26369_5_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340)) = box26369_5_gram5_run0 := by decide +kernel

private theorem box26369_5_gram5_run : box26369_5_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340) = box26369_5_gram5_run0 :=
  box26369_5_gram5_run0_eq

def box26369_5_gram5 : Tree 12 := .close 5 0x71959184759384737340
private theorem box26369_5_gram5_checked : box26369_5_gram5.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box26369_5_gram5_run (by decide +kernel)

private def box26369_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram4_right.bind (run row26369Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box26369_5_gram6_run0 : Option (Grid 12) := box26369_5_gram6_run0Rows.map Grid.ofRows
private theorem box26369_5_gram6_run0_eq : (box26369_5_gram4_right.bind (run row26369Orientation.signs 2 0x70949074)) = box26369_5_gram6_run0 := by decide +kernel

private theorem box26369_5_gram6_run : box26369_5_gram4_right.bind (run row26369Orientation.signs 2 0x70949074) = box26369_5_gram6_run0 :=
  box26369_5_gram6_run0_eq

def box26369_5_gram6 : Tree 12 := .close 2 0x70949074
private theorem box26369_5_gram6_checked : box26369_5_gram6.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box26369_5_gram6_run (by decide +kernel)

def box26369_5_gram4 : Tree 12 := .split 2 0x71309072 4 7 (-159248773215113) box26369_5_gram5 box26369_5_gram6
private theorem box26369_5_gram4_checked : box26369_5_gram4.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box26369_5_gram4_run box26369_5_gram4_left_eq box26369_5_gram4_right_eq box26369_5_gram5_checked box26369_5_gram6_checked

def box26369_5_gram2 : Tree 12 := .split 1 0x7340 0 7 (65738790323292) box26369_5_gram3 box26369_5_gram4
private theorem box26369_5_gram2_checked : box26369_5_gram2.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box26369_5_gram2_run box26369_5_gram2_left_eq box26369_5_gram2_right_eq box26369_5_gram3_checked box26369_5_gram4_checked

private theorem box26369_5_gram7_run : box26369_5_gram1_right.bind (run row26369Orientation.signs 0 0x0) = box26369_5_gram1_right :=
  run_from_zero row26369Orientation.signs 0 box26369_5_gram1_right

private def box26369_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram1_right 0 0 0 7 (65738790323292) false).map Grid.toRows)
private def box26369_5_gram7_left : Option (Grid 12) := box26369_5_gram7_leftRows.map Grid.ofRows
private theorem box26369_5_gram7_left_eq : splitChild? row26369Orientation.signs box26369_5_gram1_right 0 0 0 7 (65738790323292) false = box26369_5_gram7_left := by decide +kernel

private def box26369_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram1_right 0 0 0 7 (65738790323292) true).map Grid.toRows)
private def box26369_5_gram7_right : Option (Grid 12) := box26369_5_gram7_rightRows.map Grid.ofRows
private theorem box26369_5_gram7_right_eq : splitChild? row26369Orientation.signs box26369_5_gram1_right 0 0 0 7 (65738790323292) true = box26369_5_gram7_right := by decide +kernel

private def box26369_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram7_left.bind (run row26369Orientation.signs 9 0x732032107130213032102130321032707340))).map Grid.toRows)
private def box26369_5_gram8_run0 : Option (Grid 12) := box26369_5_gram8_run0Rows.map Grid.ofRows
private theorem box26369_5_gram8_run0_eq : (box26369_5_gram7_left.bind (run row26369Orientation.signs 9 0x732032107130213032102130321032707340)) = box26369_5_gram8_run0 := by decide +kernel

private theorem box26369_5_gram8_run : box26369_5_gram7_left.bind (run row26369Orientation.signs 9 0x732032107130213032102130321032707340) = box26369_5_gram8_run0 :=
  box26369_5_gram8_run0_eq

private def box26369_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram8_run0 0 0 4 7 (-65738790323292) false).map Grid.toRows)
private def box26369_5_gram8_left : Option (Grid 12) := box26369_5_gram8_leftRows.map Grid.ofRows
private theorem box26369_5_gram8_left_eq : splitChild? row26369Orientation.signs box26369_5_gram8_run0 0 0 4 7 (-65738790323292) false = box26369_5_gram8_left := by decide +kernel

private def box26369_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram8_run0 0 0 4 7 (-65738790323292) true).map Grid.toRows)
private def box26369_5_gram8_right : Option (Grid 12) := box26369_5_gram8_rightRows.map Grid.ofRows
private theorem box26369_5_gram8_right_eq : splitChild? row26369Orientation.signs box26369_5_gram8_run0 0 0 4 7 (-65738790323292) true = box26369_5_gram8_right := by decide +kernel

private def box26369_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram8_left.bind (run row26369Orientation.signs 3 0x704174107194))).map Grid.toRows)
private def box26369_5_gram9_run0 : Option (Grid 12) := box26369_5_gram9_run0Rows.map Grid.ofRows
private theorem box26369_5_gram9_run0_eq : (box26369_5_gram8_left.bind (run row26369Orientation.signs 3 0x704174107194)) = box26369_5_gram9_run0 := by decide +kernel

private theorem box26369_5_gram9_run : box26369_5_gram8_left.bind (run row26369Orientation.signs 3 0x704174107194) = box26369_5_gram9_run0 :=
  box26369_5_gram9_run0_eq

def box26369_5_gram9 : Tree 12 := .close 3 0x704174107194
private theorem box26369_5_gram9_checked : box26369_5_gram9.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box26369_5_gram9_run (by decide +kernel)

private def box26369_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram8_right.bind (run row26369Orientation.signs 10 0x7293927393727340329792838273703232707340))).map Grid.toRows)
private def box26369_5_gram10_run0 : Option (Grid 12) := box26369_5_gram10_run0Rows.map Grid.ofRows
private theorem box26369_5_gram10_run0_eq : (box26369_5_gram8_right.bind (run row26369Orientation.signs 10 0x7293927393727340329792838273703232707340)) = box26369_5_gram10_run0 := by decide +kernel

private theorem box26369_5_gram10_run : box26369_5_gram8_right.bind (run row26369Orientation.signs 10 0x7293927393727340329792838273703232707340) = box26369_5_gram10_run0 :=
  box26369_5_gram10_run0_eq

def box26369_5_gram10 : Tree 12 := .close 10 0x7293927393727340329792838273703232707340
private theorem box26369_5_gram10_checked : box26369_5_gram10.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box26369_5_gram10_run (by decide +kernel)

def box26369_5_gram8 : Tree 12 := .split 9 0x732032107130213032102130321032707340 4 7 (-65738790323292) box26369_5_gram9 box26369_5_gram10
private theorem box26369_5_gram8_checked : box26369_5_gram8.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box26369_5_gram8_run box26369_5_gram8_left_eq box26369_5_gram8_right_eq box26369_5_gram9_checked box26369_5_gram10_checked

private def box26369_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram7_right.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_5_gram11_run0 : Option (Grid 12) := box26369_5_gram11_run0Rows.map Grid.ofRows
private theorem box26369_5_gram11_run0_eq : (box26369_5_gram7_right.bind (run row26369Orientation.signs 1 0x7130)) = box26369_5_gram11_run0 := by decide +kernel

private theorem box26369_5_gram11_run : box26369_5_gram7_right.bind (run row26369Orientation.signs 1 0x7130) = box26369_5_gram11_run0 :=
  box26369_5_gram11_run0_eq

private def box26369_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram11_run0 0 0 4 7 (-65738790323292) false).map Grid.toRows)
private def box26369_5_gram11_left : Option (Grid 12) := box26369_5_gram11_leftRows.map Grid.ofRows
private theorem box26369_5_gram11_left_eq : splitChild? row26369Orientation.signs box26369_5_gram11_run0 0 0 4 7 (-65738790323292) false = box26369_5_gram11_left := by decide +kernel

private def box26369_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram11_run0 0 0 4 7 (-65738790323292) true).map Grid.toRows)
private def box26369_5_gram11_right : Option (Grid 12) := box26369_5_gram11_rightRows.map Grid.ofRows
private theorem box26369_5_gram11_right_eq : splitChild? row26369Orientation.signs box26369_5_gram11_run0 0 0 4 7 (-65738790323292) true = box26369_5_gram11_right := by decide +kernel

private def box26369_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram11_left.bind (run row26369Orientation.signs 2 0x71947140))).map Grid.toRows)
private def box26369_5_gram12_run0 : Option (Grid 12) := box26369_5_gram12_run0Rows.map Grid.ofRows
private theorem box26369_5_gram12_run0_eq : (box26369_5_gram11_left.bind (run row26369Orientation.signs 2 0x71947140)) = box26369_5_gram12_run0 := by decide +kernel

private theorem box26369_5_gram12_run : box26369_5_gram11_left.bind (run row26369Orientation.signs 2 0x71947140) = box26369_5_gram12_run0 :=
  box26369_5_gram12_run0_eq

private def box26369_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram12_run0 0 0 0 7 (89116408366095) false).map Grid.toRows)
private def box26369_5_gram12_left : Option (Grid 12) := box26369_5_gram12_leftRows.map Grid.ofRows
private theorem box26369_5_gram12_left_eq : splitChild? row26369Orientation.signs box26369_5_gram12_run0 0 0 0 7 (89116408366095) false = box26369_5_gram12_left := by decide +kernel

private def box26369_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram12_run0 0 0 0 7 (89116408366095) true).map Grid.toRows)
private def box26369_5_gram12_right : Option (Grid 12) := box26369_5_gram12_rightRows.map Grid.ofRows
private theorem box26369_5_gram12_right_eq : splitChild? row26369Orientation.signs box26369_5_gram12_run0 0 0 0 7 (89116408366095) true = box26369_5_gram12_right := by decide +kernel

private def box26369_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram12_left.bind (run row26369Orientation.signs 6 0x719491545471754171407410))).map Grid.toRows)
private def box26369_5_gram13_run0 : Option (Grid 12) := box26369_5_gram13_run0Rows.map Grid.ofRows
private theorem box26369_5_gram13_run0_eq : (box26369_5_gram12_left.bind (run row26369Orientation.signs 6 0x719491545471754171407410)) = box26369_5_gram13_run0 := by decide +kernel

private theorem box26369_5_gram13_run : box26369_5_gram12_left.bind (run row26369Orientation.signs 6 0x719491545471754171407410) = box26369_5_gram13_run0 :=
  box26369_5_gram13_run0_eq

def box26369_5_gram13 : Tree 12 := .close 6 0x719491545471754171407410
private theorem box26369_5_gram13_checked : box26369_5_gram13.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box26369_5_gram13_run (by decide +kernel)

private def box26369_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram12_right.bind (run row26369Orientation.signs 9 0x907474909072928182702130807332707340))).map Grid.toRows)
private def box26369_5_gram14_run0 : Option (Grid 12) := box26369_5_gram14_run0Rows.map Grid.ofRows
private theorem box26369_5_gram14_run0_eq : (box26369_5_gram12_right.bind (run row26369Orientation.signs 9 0x907474909072928182702130807332707340)) = box26369_5_gram14_run0 := by decide +kernel

private theorem box26369_5_gram14_run : box26369_5_gram12_right.bind (run row26369Orientation.signs 9 0x907474909072928182702130807332707340) = box26369_5_gram14_run0 :=
  box26369_5_gram14_run0_eq

def box26369_5_gram14 : Tree 12 := .close 9 0x907474909072928182702130807332707340
private theorem box26369_5_gram14_checked : box26369_5_gram14.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box26369_5_gram14_run (by decide +kernel)

def box26369_5_gram12 : Tree 12 := .split 2 0x71947140 0 7 (89116408366095) box26369_5_gram13 box26369_5_gram14
private theorem box26369_5_gram12_checked : box26369_5_gram12.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram11_left = true :=
  Tree.checkToFrom_split_eq box26369_5_gram12_run box26369_5_gram12_left_eq box26369_5_gram12_right_eq box26369_5_gram13_checked box26369_5_gram14_checked

private def box26369_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram11_right.bind (run row26369Orientation.signs 23 0x80439072928184708270213032108043847021303210804384708043847080939072927482714270327073407140))).map Grid.toRows)
private def box26369_5_gram15_run0 : Option (Grid 12) := box26369_5_gram15_run0Rows.map Grid.ofRows
private theorem box26369_5_gram15_run0_eq : (box26369_5_gram11_right.bind (run row26369Orientation.signs 23 0x80439072928184708270213032108043847021303210804384708043847080939072927482714270327073407140)) = box26369_5_gram15_run0 := by decide +kernel

private theorem box26369_5_gram15_run : box26369_5_gram11_right.bind (run row26369Orientation.signs 23 0x80439072928184708270213032108043847021303210804384708043847080939072927482714270327073407140) = box26369_5_gram15_run0 :=
  box26369_5_gram15_run0_eq

private def box26369_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram15_run0 0 0 0 7 (89116408366095) false).map Grid.toRows)
private def box26369_5_gram15_left : Option (Grid 12) := box26369_5_gram15_leftRows.map Grid.ofRows
private theorem box26369_5_gram15_left_eq : splitChild? row26369Orientation.signs box26369_5_gram15_run0 0 0 0 7 (89116408366095) false = box26369_5_gram15_left := by decide +kernel

private def box26369_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram15_run0 0 0 0 7 (89116408366095) true).map Grid.toRows)
private def box26369_5_gram15_right : Option (Grid 12) := box26369_5_gram15_rightRows.map Grid.ofRows
private theorem box26369_5_gram15_right_eq : splitChild? row26369Orientation.signs box26369_5_gram15_run0 0 0 0 7 (89116408366095) true = box26369_5_gram15_right := by decide +kernel

private def box26369_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram15_left.bind (run row26369Orientation.signs 30 0xa932a951927091409230a120a310a2103210a387a08791a5a195a982a1829072a8218270914092309130213081438043907292808470827032707340))).map Grid.toRows)
private def box26369_5_gram16_run0 : Option (Grid 12) := box26369_5_gram16_run0Rows.map Grid.ofRows
private theorem box26369_5_gram16_run0_eq : (box26369_5_gram15_left.bind (run row26369Orientation.signs 30 0xa932a951927091409230a120a310a2103210a387a08791a5a195a982a1829072a8218270914092309130213081438043907292808470827032707340)) = box26369_5_gram16_run0 := by decide +kernel

private theorem box26369_5_gram16_run : box26369_5_gram15_left.bind (run row26369Orientation.signs 30 0xa932a951927091409230a120a310a2103210a387a08791a5a195a982a1829072a8218270914092309130213081438043907292808470827032707340) = box26369_5_gram16_run0 :=
  box26369_5_gram16_run0_eq

def box26369_5_gram16 : Tree 12 := .close 30 0xa932a951927091409230a120a310a2103210a387a08791a5a195a982a1829072a8218270914092309130213081438043907292808470827032707340
private theorem box26369_5_gram16_checked : box26369_5_gram16.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box26369_5_gram16_run (by decide +kernel)

private def box26369_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram15_right.bind (run row26369Orientation.signs 22 0xa195a953a982a1829281a9518270914091302130a38791a58093a982a182a3729072a8219280827032707340))).map Grid.toRows)
private def box26369_5_gram17_run0 : Option (Grid 12) := box26369_5_gram17_run0Rows.map Grid.ofRows
private theorem box26369_5_gram17_run0_eq : (box26369_5_gram15_right.bind (run row26369Orientation.signs 22 0xa195a953a982a1829281a9518270914091302130a38791a58093a982a182a3729072a8219280827032707340)) = box26369_5_gram17_run0 := by decide +kernel

private theorem box26369_5_gram17_run : box26369_5_gram15_right.bind (run row26369Orientation.signs 22 0xa195a953a982a1829281a9518270914091302130a38791a58093a982a182a3729072a8219280827032707340) = box26369_5_gram17_run0 :=
  box26369_5_gram17_run0_eq

def box26369_5_gram17 : Tree 12 := .close 22 0xa195a953a982a1829281a9518270914091302130a38791a58093a982a182a3729072a8219280827032707340
private theorem box26369_5_gram17_checked : box26369_5_gram17.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box26369_5_gram17_run (by decide +kernel)

def box26369_5_gram15 : Tree 12 := .split 23 0x80439072928184708270213032108043847021303210804384708043847080939072927482714270327073407140 0 7 (89116408366095) box26369_5_gram16 box26369_5_gram17
private theorem box26369_5_gram15_checked : box26369_5_gram15.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box26369_5_gram15_run box26369_5_gram15_left_eq box26369_5_gram15_right_eq box26369_5_gram16_checked box26369_5_gram17_checked

def box26369_5_gram11 : Tree 12 := .split 1 0x7130 4 7 (-65738790323292) box26369_5_gram12 box26369_5_gram15
private theorem box26369_5_gram11_checked : box26369_5_gram11.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box26369_5_gram11_run box26369_5_gram11_left_eq box26369_5_gram11_right_eq box26369_5_gram12_checked box26369_5_gram15_checked

def box26369_5_gram7 : Tree 12 := .split 0 0x0 0 7 (65738790323292) box26369_5_gram8 box26369_5_gram11
private theorem box26369_5_gram7_checked : box26369_5_gram7.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box26369_5_gram7_run box26369_5_gram7_left_eq box26369_5_gram7_right_eq box26369_5_gram8_checked box26369_5_gram11_checked

def box26369_5_gram1 : Tree 12 := .split 1 0x7340 4 7 (-112494026408898) box26369_5_gram2 box26369_5_gram7
private theorem box26369_5_gram1_checked : box26369_5_gram1.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box26369_5_gram1_run box26369_5_gram1_left_eq box26369_5_gram1_right_eq box26369_5_gram2_checked box26369_5_gram7_checked

private theorem box26369_5_gram18_run : box26369_5_gram0_right.bind (run row26369Orientation.signs 0 0x0) = box26369_5_gram0_right :=
  run_from_zero row26369Orientation.signs 0 box26369_5_gram0_right

private def box26369_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram0_right 0 0 4 7 (-112494026408898) false).map Grid.toRows)
private def box26369_5_gram18_left : Option (Grid 12) := box26369_5_gram18_leftRows.map Grid.ofRows
private theorem box26369_5_gram18_left_eq : splitChild? row26369Orientation.signs box26369_5_gram0_right 0 0 4 7 (-112494026408898) false = box26369_5_gram18_left := by decide +kernel

private def box26369_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram0_right 0 0 4 7 (-112494026408898) true).map Grid.toRows)
private def box26369_5_gram18_right : Option (Grid 12) := box26369_5_gram18_rightRows.map Grid.ofRows
private theorem box26369_5_gram18_right_eq : splitChild? row26369Orientation.signs box26369_5_gram0_right 0 0 4 7 (-112494026408898) true = box26369_5_gram18_right := by decide +kernel

private theorem box26369_5_gram19_run : box26369_5_gram18_left.bind (run row26369Orientation.signs 0 0x0) = box26369_5_gram18_left :=
  run_from_zero row26369Orientation.signs 0 box26369_5_gram18_left

private def box26369_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram18_left 0 0 0 7 (159249262494504) false).map Grid.toRows)
private def box26369_5_gram19_left : Option (Grid 12) := box26369_5_gram19_leftRows.map Grid.ofRows
private theorem box26369_5_gram19_left_eq : splitChild? row26369Orientation.signs box26369_5_gram18_left 0 0 0 7 (159249262494504) false = box26369_5_gram19_left := by decide +kernel

private def box26369_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram18_left 0 0 0 7 (159249262494504) true).map Grid.toRows)
private def box26369_5_gram19_right : Option (Grid 12) := box26369_5_gram19_rightRows.map Grid.ofRows
private theorem box26369_5_gram19_right_eq : splitChild? row26369Orientation.signs box26369_5_gram18_left 0 0 0 7 (159249262494504) true = box26369_5_gram19_right := by decide +kernel

private def box26369_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram19_left.bind (run row26369Orientation.signs 4 0x4231213032707340))).map Grid.toRows)
private def box26369_5_gram20_run0 : Option (Grid 12) := box26369_5_gram20_run0Rows.map Grid.ofRows
private theorem box26369_5_gram20_run0_eq : (box26369_5_gram19_left.bind (run row26369Orientation.signs 4 0x4231213032707340)) = box26369_5_gram20_run0 := by decide +kernel

private theorem box26369_5_gram20_run : box26369_5_gram19_left.bind (run row26369Orientation.signs 4 0x4231213032707340) = box26369_5_gram20_run0 :=
  box26369_5_gram20_run0_eq

private def box26369_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram20_run0 0 0 4 7 (-159249262494504) false).map Grid.toRows)
private def box26369_5_gram20_left : Option (Grid 12) := box26369_5_gram20_leftRows.map Grid.ofRows
private theorem box26369_5_gram20_left_eq : splitChild? row26369Orientation.signs box26369_5_gram20_run0 0 0 4 7 (-159249262494504) false = box26369_5_gram20_left := by decide +kernel

private def box26369_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram20_run0 0 0 4 7 (-159249262494504) true).map Grid.toRows)
private def box26369_5_gram20_right : Option (Grid 12) := box26369_5_gram20_rightRows.map Grid.ofRows
private theorem box26369_5_gram20_right_eq : splitChild? row26369Orientation.signs box26369_5_gram20_run0 0 0 4 7 (-159249262494504) true = box26369_5_gram20_right := by decide +kernel

private def box26369_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram20_left.bind (run row26369Orientation.signs 7 0x71a5a195a9757184759384737340))).map Grid.toRows)
private def box26369_5_gram21_run0 : Option (Grid 12) := box26369_5_gram21_run0Rows.map Grid.ofRows
private theorem box26369_5_gram21_run0_eq : (box26369_5_gram20_left.bind (run row26369Orientation.signs 7 0x71a5a195a9757184759384737340)) = box26369_5_gram21_run0 := by decide +kernel

private theorem box26369_5_gram21_run : box26369_5_gram20_left.bind (run row26369Orientation.signs 7 0x71a5a195a9757184759384737340) = box26369_5_gram21_run0 :=
  box26369_5_gram21_run0_eq

def box26369_5_gram21 : Tree 12 := .close 7 0x71a5a195a9757184759384737340
private theorem box26369_5_gram21_checked : box26369_5_gram21.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram20_left = true :=
  Tree.checkToFrom_close_eq box26369_5_gram21_run (by decide +kernel)

private theorem box26369_5_gram22_run : box26369_5_gram20_right.bind (run row26369Orientation.signs 0 0x0) = box26369_5_gram20_right :=
  run_from_zero row26369Orientation.signs 0 box26369_5_gram20_right

private def box26369_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram20_right 0 0 0 7 (135871644451701) false).map Grid.toRows)
private def box26369_5_gram22_left : Option (Grid 12) := box26369_5_gram22_leftRows.map Grid.ofRows
private theorem box26369_5_gram22_left_eq : splitChild? row26369Orientation.signs box26369_5_gram20_right 0 0 0 7 (135871644451701) false = box26369_5_gram22_left := by decide +kernel

private def box26369_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram20_right 0 0 0 7 (135871644451701) true).map Grid.toRows)
private def box26369_5_gram22_right : Option (Grid 12) := box26369_5_gram22_rightRows.map Grid.ofRows
private theorem box26369_5_gram22_right_eq : splitChild? row26369Orientation.signs box26369_5_gram20_right 0 0 0 7 (135871644451701) true = box26369_5_gram22_right := by decide +kernel

private def box26369_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram22_left.bind (run row26369Orientation.signs 12 0x704242909270427070949274907490838073907242707340))).map Grid.toRows)
private def box26369_5_gram23_run0 : Option (Grid 12) := box26369_5_gram23_run0Rows.map Grid.ofRows
private theorem box26369_5_gram23_run0_eq : (box26369_5_gram22_left.bind (run row26369Orientation.signs 12 0x704242909270427070949274907490838073907242707340)) = box26369_5_gram23_run0 := by decide +kernel

private theorem box26369_5_gram23_run : box26369_5_gram22_left.bind (run row26369Orientation.signs 12 0x704242909270427070949274907490838073907242707340) = box26369_5_gram23_run0 :=
  box26369_5_gram23_run0_eq

def box26369_5_gram23 : Tree 12 := .close 12 0x704242909270427070949274907490838073907242707340
private theorem box26369_5_gram23_checked : box26369_5_gram23.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram22_left = true :=
  Tree.checkToFrom_close_eq box26369_5_gram23_run (by decide +kernel)

private def box26369_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram22_right.bind (run row26369Orientation.signs 17 0x74907480843070948093907292839287927442318270213090838073427032707340))).map Grid.toRows)
private def box26369_5_gram24_run0 : Option (Grid 12) := box26369_5_gram24_run0Rows.map Grid.ofRows
private theorem box26369_5_gram24_run0_eq : (box26369_5_gram22_right.bind (run row26369Orientation.signs 17 0x74907480843070948093907292839287927442318270213090838073427032707340)) = box26369_5_gram24_run0 := by decide +kernel

private theorem box26369_5_gram24_run : box26369_5_gram22_right.bind (run row26369Orientation.signs 17 0x74907480843070948093907292839287927442318270213090838073427032707340) = box26369_5_gram24_run0 :=
  box26369_5_gram24_run0_eq

def box26369_5_gram24 : Tree 12 := .close 17 0x74907480843070948093907292839287927442318270213090838073427032707340
private theorem box26369_5_gram24_checked : box26369_5_gram24.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box26369_5_gram24_run (by decide +kernel)

def box26369_5_gram22 : Tree 12 := .split 0 0x0 0 7 (135871644451701) box26369_5_gram23 box26369_5_gram24
private theorem box26369_5_gram22_checked : box26369_5_gram22.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box26369_5_gram22_run box26369_5_gram22_left_eq box26369_5_gram22_right_eq box26369_5_gram23_checked box26369_5_gram24_checked

def box26369_5_gram20 : Tree 12 := .split 4 0x4231213032707340 4 7 (-159249262494504) box26369_5_gram21 box26369_5_gram22
private theorem box26369_5_gram20_checked : box26369_5_gram20.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram19_left = true :=
  Tree.checkToFrom_split_eq box26369_5_gram20_run box26369_5_gram20_left_eq box26369_5_gram20_right_eq box26369_5_gram21_checked box26369_5_gram22_checked

private def box26369_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram19_right.bind (run row26369Orientation.signs 4 0x9640908380747320))).map Grid.toRows)
private def box26369_5_gram25_run0 : Option (Grid 12) := box26369_5_gram25_run0Rows.map Grid.ofRows
private theorem box26369_5_gram25_run0_eq : (box26369_5_gram19_right.bind (run row26369Orientation.signs 4 0x9640908380747320)) = box26369_5_gram25_run0 := by decide +kernel

private theorem box26369_5_gram25_run : box26369_5_gram19_right.bind (run row26369Orientation.signs 4 0x9640908380747320) = box26369_5_gram25_run0 :=
  box26369_5_gram25_run0_eq

private def box26369_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram25_run0 0 0 4 7 (-159249262494504) false).map Grid.toRows)
private def box26369_5_gram25_left : Option (Grid 12) := box26369_5_gram25_leftRows.map Grid.ofRows
private theorem box26369_5_gram25_left_eq : splitChild? row26369Orientation.signs box26369_5_gram25_run0 0 0 4 7 (-159249262494504) false = box26369_5_gram25_left := by decide +kernel

private def box26369_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram25_run0 0 0 4 7 (-159249262494504) true).map Grid.toRows)
private def box26369_5_gram25_right : Option (Grid 12) := box26369_5_gram25_rightRows.map Grid.ofRows
private theorem box26369_5_gram25_right_eq : splitChild? row26369Orientation.signs box26369_5_gram25_run0 0 0 4 7 (-159249262494504) true = box26369_5_gram25_right := by decide +kernel

private def box26369_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram25_left.bind (run row26369Orientation.signs 6 0x719591847184759384737340))).map Grid.toRows)
private def box26369_5_gram26_run0 : Option (Grid 12) := box26369_5_gram26_run0Rows.map Grid.ofRows
private theorem box26369_5_gram26_run0_eq : (box26369_5_gram25_left.bind (run row26369Orientation.signs 6 0x719591847184759384737340)) = box26369_5_gram26_run0 := by decide +kernel

private theorem box26369_5_gram26_run : box26369_5_gram25_left.bind (run row26369Orientation.signs 6 0x719591847184759384737340) = box26369_5_gram26_run0 :=
  box26369_5_gram26_run0_eq

def box26369_5_gram26 : Tree 12 := .close 6 0x719591847184759384737340
private theorem box26369_5_gram26_checked : box26369_5_gram26.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box26369_5_gram26_run (by decide +kernel)

private def box26369_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram25_right.bind (run row26369Orientation.signs 1 0x7694))).map Grid.toRows)
private def box26369_5_gram27_run0 : Option (Grid 12) := box26369_5_gram27_run0Rows.map Grid.ofRows
private theorem box26369_5_gram27_run0_eq : (box26369_5_gram25_right.bind (run row26369Orientation.signs 1 0x7694)) = box26369_5_gram27_run0 := by decide +kernel

private theorem box26369_5_gram27_run : box26369_5_gram25_right.bind (run row26369Orientation.signs 1 0x7694) = box26369_5_gram27_run0 :=
  box26369_5_gram27_run0_eq

private def box26369_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram27_run0 0 0 0 7 (182626880537307) false).map Grid.toRows)
private def box26369_5_gram27_left : Option (Grid 12) := box26369_5_gram27_leftRows.map Grid.ofRows
private theorem box26369_5_gram27_left_eq : splitChild? row26369Orientation.signs box26369_5_gram27_run0 0 0 0 7 (182626880537307) false = box26369_5_gram27_left := by decide +kernel

private def box26369_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram27_run0 0 0 0 7 (182626880537307) true).map Grid.toRows)
private def box26369_5_gram27_right : Option (Grid 12) := box26369_5_gram27_rightRows.map Grid.ofRows
private theorem box26369_5_gram27_right_eq : splitChild? row26369Orientation.signs box26369_5_gram27_run0 0 0 0 7 (182626880537307) true = box26369_5_gram27_right := by decide +kernel

private def box26369_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram27_left.bind (run row26369Orientation.signs 19 0x6098869760977694967480939072607276424231964021404297928390838073827032707340))).map Grid.toRows)
private def box26369_5_gram28_run0 : Option (Grid 12) := box26369_5_gram28_run0Rows.map Grid.ofRows
private theorem box26369_5_gram28_run0_eq : (box26369_5_gram27_left.bind (run row26369Orientation.signs 19 0x6098869760977694967480939072607276424231964021404297928390838073827032707340)) = box26369_5_gram28_run0 := by decide +kernel

private theorem box26369_5_gram28_run : box26369_5_gram27_left.bind (run row26369Orientation.signs 19 0x6098869760977694967480939072607276424231964021404297928390838073827032707340) = box26369_5_gram28_run0 :=
  box26369_5_gram28_run0_eq

def box26369_5_gram28 : Tree 12 := .close 19 0x6098869760977694967480939072607276424231964021404297928390838073827032707340
private theorem box26369_5_gram28_checked : box26369_5_gram28.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram27_left = true :=
  Tree.checkToFrom_close_eq box26369_5_gram28_run (by decide +kernel)

private def box26369_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram27_right.bind (run row26369Orientation.signs 7 0x4120429792838273327073407320))).map Grid.toRows)
private def box26369_5_gram29_run0 : Option (Grid 12) := box26369_5_gram29_run0Rows.map Grid.ofRows
private theorem box26369_5_gram29_run0_eq : (box26369_5_gram27_right.bind (run row26369Orientation.signs 7 0x4120429792838273327073407320)) = box26369_5_gram29_run0 := by decide +kernel

private theorem box26369_5_gram29_run : box26369_5_gram27_right.bind (run row26369Orientation.signs 7 0x4120429792838273327073407320) = box26369_5_gram29_run0 :=
  box26369_5_gram29_run0_eq

def box26369_5_gram29 : Tree 12 := .close 7 0x4120429792838273327073407320
private theorem box26369_5_gram29_checked : box26369_5_gram29.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram27_right = true :=
  Tree.checkToFrom_close_eq box26369_5_gram29_run (by decide +kernel)

def box26369_5_gram27 : Tree 12 := .split 1 0x7694 0 7 (182626880537307) box26369_5_gram28 box26369_5_gram29
private theorem box26369_5_gram27_checked : box26369_5_gram27.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram25_right = true :=
  Tree.checkToFrom_split_eq box26369_5_gram27_run box26369_5_gram27_left_eq box26369_5_gram27_right_eq box26369_5_gram28_checked box26369_5_gram29_checked

def box26369_5_gram25 : Tree 12 := .split 4 0x9640908380747320 4 7 (-159249262494504) box26369_5_gram26 box26369_5_gram27
private theorem box26369_5_gram25_checked : box26369_5_gram25.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box26369_5_gram25_run box26369_5_gram25_left_eq box26369_5_gram25_right_eq box26369_5_gram26_checked box26369_5_gram27_checked

def box26369_5_gram19 : Tree 12 := .split 0 0x0 0 7 (159249262494504) box26369_5_gram20 box26369_5_gram25
private theorem box26369_5_gram19_checked : box26369_5_gram19.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box26369_5_gram19_run box26369_5_gram19_left_eq box26369_5_gram19_right_eq box26369_5_gram20_checked box26369_5_gram25_checked

private theorem box26369_5_gram30_run : box26369_5_gram18_right.bind (run row26369Orientation.signs 0 0x0) = box26369_5_gram18_right :=
  run_from_zero row26369Orientation.signs 0 box26369_5_gram18_right

private def box26369_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram18_right 0 0 0 7 (159249262494504) false).map Grid.toRows)
private def box26369_5_gram30_left : Option (Grid 12) := box26369_5_gram30_leftRows.map Grid.ofRows
private theorem box26369_5_gram30_left_eq : splitChild? row26369Orientation.signs box26369_5_gram18_right 0 0 0 7 (159249262494504) false = box26369_5_gram30_left := by decide +kernel

private def box26369_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram18_right 0 0 0 7 (159249262494504) true).map Grid.toRows)
private def box26369_5_gram30_right : Option (Grid 12) := box26369_5_gram30_rightRows.map Grid.ofRows
private theorem box26369_5_gram30_right_eq : splitChild? row26369Orientation.signs box26369_5_gram18_right 0 0 0 7 (159249262494504) true = box26369_5_gram30_right := by decide +kernel

private def box26369_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram30_left.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_5_gram31_run0 : Option (Grid 12) := box26369_5_gram31_run0Rows.map Grid.ofRows
private theorem box26369_5_gram31_run0_eq : (box26369_5_gram30_left.bind (run row26369Orientation.signs 1 0x7130)) = box26369_5_gram31_run0 := by decide +kernel

private theorem box26369_5_gram31_run : box26369_5_gram30_left.bind (run row26369Orientation.signs 1 0x7130) = box26369_5_gram31_run0 :=
  box26369_5_gram31_run0_eq

private def box26369_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram31_run0 0 0 4 7 (-65738790323292) false).map Grid.toRows)
private def box26369_5_gram31_left : Option (Grid 12) := box26369_5_gram31_leftRows.map Grid.ofRows
private theorem box26369_5_gram31_left_eq : splitChild? row26369Orientation.signs box26369_5_gram31_run0 0 0 4 7 (-65738790323292) false = box26369_5_gram31_left := by decide +kernel

private def box26369_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram31_run0 0 0 4 7 (-65738790323292) true).map Grid.toRows)
private def box26369_5_gram31_right : Option (Grid 12) := box26369_5_gram31_rightRows.map Grid.ofRows
private theorem box26369_5_gram31_right_eq : splitChild? row26369Orientation.signs box26369_5_gram31_run0 0 0 4 7 (-65738790323292) true = box26369_5_gram31_right := by decide +kernel

private theorem box26369_5_gram32_run : box26369_5_gram31_left.bind (run row26369Orientation.signs 0 0x0) = box26369_5_gram31_left :=
  run_from_zero row26369Orientation.signs 0 box26369_5_gram31_left

private def box26369_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram31_left 0 0 0 7 (135871644451701) false).map Grid.toRows)
private def box26369_5_gram32_left : Option (Grid 12) := box26369_5_gram32_leftRows.map Grid.ofRows
private theorem box26369_5_gram32_left_eq : splitChild? row26369Orientation.signs box26369_5_gram31_left 0 0 0 7 (135871644451701) false = box26369_5_gram32_left := by decide +kernel

private def box26369_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram31_left 0 0 0 7 (135871644451701) true).map Grid.toRows)
private def box26369_5_gram32_right : Option (Grid 12) := box26369_5_gram32_rightRows.map Grid.ofRows
private theorem box26369_5_gram32_right_eq : splitChild? row26369Orientation.signs box26369_5_gram31_left 0 0 0 7 (135871644451701) true = box26369_5_gram32_right := by decide +kernel

private def box26369_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram32_left.bind (run row26369Orientation.signs 8 0x40979074907292838270807332707340))).map Grid.toRows)
private def box26369_5_gram33_run0 : Option (Grid 12) := box26369_5_gram33_run0Rows.map Grid.ofRows
private theorem box26369_5_gram33_run0_eq : (box26369_5_gram32_left.bind (run row26369Orientation.signs 8 0x40979074907292838270807332707340)) = box26369_5_gram33_run0 := by decide +kernel

private theorem box26369_5_gram33_run : box26369_5_gram32_left.bind (run row26369Orientation.signs 8 0x40979074907292838270807332707340) = box26369_5_gram33_run0 :=
  box26369_5_gram33_run0_eq

def box26369_5_gram33 : Tree 12 := .close 8 0x40979074907292838270807332707340
private theorem box26369_5_gram33_checked : box26369_5_gram33.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box26369_5_gram33_run (by decide +kernel)

private def box26369_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram32_right.bind (run row26369Orientation.signs 14 0x91a5a982a18221808270914091309074809390729283827332707340))).map Grid.toRows)
private def box26369_5_gram34_run0 : Option (Grid 12) := box26369_5_gram34_run0Rows.map Grid.ofRows
private theorem box26369_5_gram34_run0_eq : (box26369_5_gram32_right.bind (run row26369Orientation.signs 14 0x91a5a982a18221808270914091309074809390729283827332707340)) = box26369_5_gram34_run0 := by decide +kernel

private theorem box26369_5_gram34_run : box26369_5_gram32_right.bind (run row26369Orientation.signs 14 0x91a5a982a18221808270914091309074809390729283827332707340) = box26369_5_gram34_run0 :=
  box26369_5_gram34_run0_eq

def box26369_5_gram34 : Tree 12 := .close 14 0x91a5a982a18221808270914091309074809390729283827332707340
private theorem box26369_5_gram34_checked : box26369_5_gram34.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box26369_5_gram34_run (by decide +kernel)

def box26369_5_gram32 : Tree 12 := .split 0 0x0 0 7 (135871644451701) box26369_5_gram33 box26369_5_gram34
private theorem box26369_5_gram32_checked : box26369_5_gram32.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram31_left = true :=
  Tree.checkToFrom_split_eq box26369_5_gram32_run box26369_5_gram32_left_eq box26369_5_gram32_right_eq box26369_5_gram33_checked box26369_5_gram34_checked

private def box26369_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram31_right.bind (run row26369Orientation.signs 16 0x8093907292744231218082708093907292744231218082708093907292744270))).map Grid.toRows)
private def box26369_5_gram35_run0 : Option (Grid 12) := box26369_5_gram35_run0Rows.map Grid.ofRows
private theorem box26369_5_gram35_run0_eq : (box26369_5_gram31_right.bind (run row26369Orientation.signs 16 0x8093907292744231218082708093907292744231218082708093907292744270)) = box26369_5_gram35_run0 := by decide +kernel

private theorem box26369_5_gram35_run : box26369_5_gram31_right.bind (run row26369Orientation.signs 16 0x8093907292744231218082708093907292744231218082708093907292744270) = box26369_5_gram35_run0 :=
  box26369_5_gram35_run0_eq

private def box26369_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram35_run0 0 0 0 7 (135871644451701) false).map Grid.toRows)
private def box26369_5_gram35_left : Option (Grid 12) := box26369_5_gram35_leftRows.map Grid.ofRows
private theorem box26369_5_gram35_left_eq : splitChild? row26369Orientation.signs box26369_5_gram35_run0 0 0 0 7 (135871644451701) false = box26369_5_gram35_left := by decide +kernel

private def box26369_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram35_run0 0 0 0 7 (135871644451701) true).map Grid.toRows)
private def box26369_5_gram35_right : Option (Grid 12) := box26369_5_gram35_rightRows.map Grid.ofRows
private theorem box26369_5_gram35_right_eq : splitChild? row26369Orientation.signs box26369_5_gram35_run0 0 0 0 7 (135871644451701) true = box26369_5_gram35_right := by decide +kernel

private def box26369_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram35_left.bind (run row26369Orientation.signs 25 0xa21021a881a7a08771a5a195a982a182a82192808270914091302130a1958093a98290727541928082703270734071409130))).map Grid.toRows)
private def box26369_5_gram36_run0 : Option (Grid 12) := box26369_5_gram36_run0Rows.map Grid.ofRows
private theorem box26369_5_gram36_run0_eq : (box26369_5_gram35_left.bind (run row26369Orientation.signs 25 0xa21021a881a7a08771a5a195a982a182a82192808270914091302130a1958093a98290727541928082703270734071409130)) = box26369_5_gram36_run0 := by decide +kernel

private theorem box26369_5_gram36_run : box26369_5_gram35_left.bind (run row26369Orientation.signs 25 0xa21021a881a7a08771a5a195a982a182a82192808270914091302130a1958093a98290727541928082703270734071409130) = box26369_5_gram36_run0 :=
  box26369_5_gram36_run0_eq

def box26369_5_gram36 : Tree 12 := .close 25 0xa21021a881a7a08771a5a195a982a182a82192808270914091302130a1958093a98290727541928082703270734071409130
private theorem box26369_5_gram36_checked : box26369_5_gram36.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box26369_5_gram36_run (by decide +kernel)

private def box26369_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram35_right.bind (run row26369Orientation.signs 32 0xa932a3919281a9519341218091409130a387a18791a5a1958093a982a1829072a8219280218082709130a1958093a98290728072928082703270734071409130))).map Grid.toRows)
private def box26369_5_gram37_run0 : Option (Grid 12) := box26369_5_gram37_run0Rows.map Grid.ofRows
private theorem box26369_5_gram37_run0_eq : (box26369_5_gram35_right.bind (run row26369Orientation.signs 32 0xa932a3919281a9519341218091409130a387a18791a5a1958093a982a1829072a8219280218082709130a1958093a98290728072928082703270734071409130)) = box26369_5_gram37_run0 := by decide +kernel

private theorem box26369_5_gram37_run : box26369_5_gram35_right.bind (run row26369Orientation.signs 32 0xa932a3919281a9519341218091409130a387a18791a5a1958093a982a1829072a8219280218082709130a1958093a98290728072928082703270734071409130) = box26369_5_gram37_run0 :=
  box26369_5_gram37_run0_eq

def box26369_5_gram37 : Tree 12 := .close 32 0xa932a3919281a9519341218091409130a387a18791a5a1958093a982a1829072a8219280218082709130a1958093a98290728072928082703270734071409130
private theorem box26369_5_gram37_checked : box26369_5_gram37.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box26369_5_gram37_run (by decide +kernel)

def box26369_5_gram35 : Tree 12 := .split 16 0x8093907292744231218082708093907292744231218082708093907292744270 0 7 (135871644451701) box26369_5_gram36 box26369_5_gram37
private theorem box26369_5_gram35_checked : box26369_5_gram35.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram31_right = true :=
  Tree.checkToFrom_split_eq box26369_5_gram35_run box26369_5_gram35_left_eq box26369_5_gram35_right_eq box26369_5_gram36_checked box26369_5_gram37_checked

def box26369_5_gram31 : Tree 12 := .split 1 0x7130 4 7 (-65738790323292) box26369_5_gram32 box26369_5_gram35
private theorem box26369_5_gram31_checked : box26369_5_gram31.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram30_left = true :=
  Tree.checkToFrom_split_eq box26369_5_gram31_run box26369_5_gram31_left_eq box26369_5_gram31_right_eq box26369_5_gram32_checked box26369_5_gram35_checked

private def box26369_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram30_right.bind (run row26369Orientation.signs 2 0x80727320))).map Grid.toRows)
private def box26369_5_gram38_run0 : Option (Grid 12) := box26369_5_gram38_run0Rows.map Grid.ofRows
private theorem box26369_5_gram38_run0_eq : (box26369_5_gram30_right.bind (run row26369Orientation.signs 2 0x80727320)) = box26369_5_gram38_run0 := by decide +kernel

private theorem box26369_5_gram38_run : box26369_5_gram30_right.bind (run row26369Orientation.signs 2 0x80727320) = box26369_5_gram38_run0 :=
  box26369_5_gram38_run0_eq

private def box26369_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram38_run0 0 0 4 7 (-65738790323292) false).map Grid.toRows)
private def box26369_5_gram38_left : Option (Grid 12) := box26369_5_gram38_leftRows.map Grid.ofRows
private theorem box26369_5_gram38_left_eq : splitChild? row26369Orientation.signs box26369_5_gram38_run0 0 0 4 7 (-65738790323292) false = box26369_5_gram38_left := by decide +kernel

private def box26369_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram38_run0 0 0 4 7 (-65738790323292) true).map Grid.toRows)
private def box26369_5_gram38_right : Option (Grid 12) := box26369_5_gram38_rightRows.map Grid.ofRows
private theorem box26369_5_gram38_right_eq : splitChild? row26369Orientation.signs box26369_5_gram38_run0 0 0 4 7 (-65738790323292) true = box26369_5_gram38_right := by decide +kernel

private def box26369_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram38_left.bind (run row26369Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26369_5_gram39_run0 : Option (Grid 12) := box26369_5_gram39_run0Rows.map Grid.ofRows
private theorem box26369_5_gram39_run0_eq : (box26369_5_gram38_left.bind (run row26369Orientation.signs 1 0x7340)) = box26369_5_gram39_run0 := by decide +kernel

private theorem box26369_5_gram39_run : box26369_5_gram38_left.bind (run row26369Orientation.signs 1 0x7340) = box26369_5_gram39_run0 :=
  box26369_5_gram39_run0_eq

private def box26369_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram39_run0 0 0 0 7 (182626880537307) false).map Grid.toRows)
private def box26369_5_gram39_left : Option (Grid 12) := box26369_5_gram39_leftRows.map Grid.ofRows
private theorem box26369_5_gram39_left_eq : splitChild? row26369Orientation.signs box26369_5_gram39_run0 0 0 0 7 (182626880537307) false = box26369_5_gram39_left := by decide +kernel

private def box26369_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram39_run0 0 0 0 7 (182626880537307) true).map Grid.toRows)
private def box26369_5_gram39_right : Option (Grid 12) := box26369_5_gram39_rightRows.map Grid.ofRows
private theorem box26369_5_gram39_right_eq : splitChild? row26369Orientation.signs box26369_5_gram39_run0 0 0 0 7 (182626880537307) true = box26369_5_gram39_right := by decide +kernel

private def box26369_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram39_left.bind (run row26369Orientation.signs 32 0x619791a571949674a1827642a9329681a321218082709130a8204297a387a08791a5a195a374a07480939283a982a182907280724231a82121808270a497a1958093928390728072a93282712130a3879283a37282703270734071407130))).map Grid.toRows)
private def box26369_5_gram40_run0 : Option (Grid 12) := box26369_5_gram40_run0Rows.map Grid.ofRows
private theorem box26369_5_gram40_run0_eq : (box26369_5_gram39_left.bind (run row26369Orientation.signs 32 0x619791a571949674a1827642a9329681a321218082709130a8204297a387a08791a5a195a374a07480939283a982a182907280724231a82121808270a497a1958093928390728072a93282712130a3879283a37282703270734071407130)) = box26369_5_gram40_run0 := by decide +kernel

private def box26369_5_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram40_run0.bind (run row26369Orientation.signs 15 0x619791a571949674a1827642a9329681a321218082709130a8204297a387))).map Grid.toRows)
private def box26369_5_gram40_run32 : Option (Grid 12) := box26369_5_gram40_run32Rows.map Grid.ofRows
private theorem box26369_5_gram40_run32_eq : (box26369_5_gram40_run0.bind (run row26369Orientation.signs 15 0x619791a571949674a1827642a9329681a321218082709130a8204297a387)) = box26369_5_gram40_run32 := by decide +kernel

private theorem box26369_5_gram40_run : box26369_5_gram39_left.bind (run row26369Orientation.signs 47 0x619791a571949674a1827642a9329681a321218082709130a8204297a387a08791a5a195a374a07480939283a982a182907280724231a82121808270a497a1958093928390728072a93282712130a3879283a37282703270734071407130) = box26369_5_gram40_run32 :=
  run_from_eq row26369Orientation.signs 32 15 0x619791a571949674a1827642a9329681a321218082709130a8204297a387a08791a5a195a374a07480939283a982a182907280724231a82121808270a497a1958093928390728072a93282712130a3879283a37282703270734071407130 box26369_5_gram40_run0_eq (box26369_5_gram40_run32_eq)

def box26369_5_gram40 : Tree 12 := .close 47 0x619791a571949674a1827642a9329681a321218082709130a8204297a387a08791a5a195a374a07480939283a982a182907280724231a82121808270a497a1958093928390728072a93282712130a3879283a37282703270734071407130
private theorem box26369_5_gram40_checked : box26369_5_gram40.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram39_left = true :=
  Tree.checkToFrom_close_eq box26369_5_gram40_run (by decide +kernel)

private def box26369_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram39_right.bind (run row26369Orientation.signs 27 0xa395a983a382a832a395a374a9828270a49780939083a98290728072827121404297a387928382718270714071302130327073407320))).map Grid.toRows)
private def box26369_5_gram41_run0 : Option (Grid 12) := box26369_5_gram41_run0Rows.map Grid.ofRows
private theorem box26369_5_gram41_run0_eq : (box26369_5_gram39_right.bind (run row26369Orientation.signs 27 0xa395a983a382a832a395a374a9828270a49780939083a98290728072827121404297a387928382718270714071302130327073407320)) = box26369_5_gram41_run0 := by decide +kernel

private theorem box26369_5_gram41_run : box26369_5_gram39_right.bind (run row26369Orientation.signs 27 0xa395a983a382a832a395a374a9828270a49780939083a98290728072827121404297a387928382718270714071302130327073407320) = box26369_5_gram41_run0 :=
  box26369_5_gram41_run0_eq

def box26369_5_gram41 : Tree 12 := .close 27 0xa395a983a382a832a395a374a9828270a49780939083a98290728072827121404297a387928382718270714071302130327073407320
private theorem box26369_5_gram41_checked : box26369_5_gram41.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram39_right = true :=
  Tree.checkToFrom_close_eq box26369_5_gram41_run (by decide +kernel)

def box26369_5_gram39 : Tree 12 := .split 1 0x7340 0 7 (182626880537307) box26369_5_gram40 box26369_5_gram41
private theorem box26369_5_gram39_checked : box26369_5_gram39.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram38_left = true :=
  Tree.checkToFrom_split_eq box26369_5_gram39_run box26369_5_gram39_left_eq box26369_5_gram39_right_eq box26369_5_gram40_checked box26369_5_gram41_checked

private theorem box26369_5_gram42_run : box26369_5_gram38_right.bind (run row26369Orientation.signs 0 0x0) = box26369_5_gram38_right :=
  run_from_zero row26369Orientation.signs 0 box26369_5_gram38_right

private def box26369_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram38_right 0 0 0 7 (182626880537307) false).map Grid.toRows)
private def box26369_5_gram42_left : Option (Grid 12) := box26369_5_gram42_leftRows.map Grid.ofRows
private theorem box26369_5_gram42_left_eq : splitChild? row26369Orientation.signs box26369_5_gram38_right 0 0 0 7 (182626880537307) false = box26369_5_gram42_left := by decide +kernel

private def box26369_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_5_gram38_right 0 0 0 7 (182626880537307) true).map Grid.toRows)
private def box26369_5_gram42_right : Option (Grid 12) := box26369_5_gram42_rightRows.map Grid.ofRows
private theorem box26369_5_gram42_right_eq : splitChild? row26369Orientation.signs box26369_5_gram38_right 0 0 0 7 (182626880537307) true = box26369_5_gram42_right := by decide +kernel

private def box26369_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram42_left.bind (run row26369Orientation.signs 28 0x90729271904192312180913091a58093a982a182a87290728271218082708093928390728271327073402140927473418270427071407130))).map Grid.toRows)
private def box26369_5_gram43_run0 : Option (Grid 12) := box26369_5_gram43_run0Rows.map Grid.ofRows
private theorem box26369_5_gram43_run0_eq : (box26369_5_gram42_left.bind (run row26369Orientation.signs 28 0x90729271904192312180913091a58093a982a182a87290728271218082708093928390728271327073402140927473418270427071407130)) = box26369_5_gram43_run0 := by decide +kernel

private theorem box26369_5_gram43_run : box26369_5_gram42_left.bind (run row26369Orientation.signs 28 0x90729271904192312180913091a58093a982a182a87290728271218082708093928390728271327073402140927473418270427071407130) = box26369_5_gram43_run0 :=
  box26369_5_gram43_run0_eq

def box26369_5_gram43 : Tree 12 := .close 28 0x90729271904192312180913091a58093a982a182a87290728271218082708093928390728271327073402140927473418270427071407130
private theorem box26369_5_gram43_checked : box26369_5_gram43.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram42_left = true :=
  Tree.checkToFrom_close_eq box26369_5_gram43_run (by decide +kernel)

private def box26369_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_5_gram42_right.bind (run row26369Orientation.signs 24 0xa983a953a382a83282712180a39580939083a9829072807282712130a3879283a3728271827032707340714071307320))).map Grid.toRows)
private def box26369_5_gram44_run0 : Option (Grid 12) := box26369_5_gram44_run0Rows.map Grid.ofRows
private theorem box26369_5_gram44_run0_eq : (box26369_5_gram42_right.bind (run row26369Orientation.signs 24 0xa983a953a382a83282712180a39580939083a9829072807282712130a3879283a3728271827032707340714071307320)) = box26369_5_gram44_run0 := by decide +kernel

private theorem box26369_5_gram44_run : box26369_5_gram42_right.bind (run row26369Orientation.signs 24 0xa983a953a382a83282712180a39580939083a9829072807282712130a3879283a3728271827032707340714071307320) = box26369_5_gram44_run0 :=
  box26369_5_gram44_run0_eq

def box26369_5_gram44 : Tree 12 := .close 24 0xa983a953a382a83282712180a39580939083a9829072807282712130a3879283a3728271827032707340714071307320
private theorem box26369_5_gram44_checked : box26369_5_gram44.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram42_right = true :=
  Tree.checkToFrom_close_eq box26369_5_gram44_run (by decide +kernel)

def box26369_5_gram42 : Tree 12 := .split 0 0x0 0 7 (182626880537307) box26369_5_gram43 box26369_5_gram44
private theorem box26369_5_gram42_checked : box26369_5_gram42.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram38_right = true :=
  Tree.checkToFrom_split_eq box26369_5_gram42_run box26369_5_gram42_left_eq box26369_5_gram42_right_eq box26369_5_gram43_checked box26369_5_gram44_checked

def box26369_5_gram38 : Tree 12 := .split 2 0x80727320 4 7 (-65738790323292) box26369_5_gram39 box26369_5_gram42
private theorem box26369_5_gram38_checked : box26369_5_gram38.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram30_right = true :=
  Tree.checkToFrom_split_eq box26369_5_gram38_run box26369_5_gram38_left_eq box26369_5_gram38_right_eq box26369_5_gram39_checked box26369_5_gram42_checked

def box26369_5_gram30 : Tree 12 := .split 0 0x0 0 7 (159249262494504) box26369_5_gram31 box26369_5_gram38
private theorem box26369_5_gram30_checked : box26369_5_gram30.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram18_right = true :=
  Tree.checkToFrom_split_eq box26369_5_gram30_run box26369_5_gram30_left_eq box26369_5_gram30_right_eq box26369_5_gram31_checked box26369_5_gram38_checked

def box26369_5_gram18 : Tree 12 := .split 0 0x0 4 7 (-112494026408898) box26369_5_gram19 box26369_5_gram30
private theorem box26369_5_gram18_checked : box26369_5_gram18.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box26369_5_gram18_run box26369_5_gram18_left_eq box26369_5_gram18_right_eq box26369_5_gram19_checked box26369_5_gram30_checked

def box26369_5_gram0 : Tree 12 := .split 5 0x2160549391539043a8b2 0 7 (112494026408898) box26369_5_gram1 box26369_5_gram18
private theorem box26369_5_gram0_checked : box26369_5_gram0.checkToFrom row26369Orientation.signs (fun _ => false) box26369_5_start = true :=
  Tree.checkToFrom_split_eq box26369_5_gram0_run box26369_5_gram0_left_eq box26369_5_gram0_right_eq box26369_5_gram1_checked box26369_5_gram18_checked

def box26369_5 : CoherenceTree 12 := .box box26369_5_gram0

theorem box26369_5_checked : box26369_5.withAngles row26369Pattern row26369Orientation.signs row26369Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26369Pattern) (s := row26369Orientation.signs) (cuts := row26369Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box26369_5_gram0)
    box26369_5_start_eq box26369_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
