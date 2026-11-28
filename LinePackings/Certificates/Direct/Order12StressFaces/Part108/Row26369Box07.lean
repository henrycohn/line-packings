module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26369 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26369_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26369Pattern row26369Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box26369_7_start : Option (Grid 12) := box26369_7_startRows.map Grid.ofRows
private theorem box26369_7_start_eq : (some (angleStart row26369Pattern row26369Cuts (206373934487043, 206743370393976))) = box26369_7_start := by decide +kernel

private def box26369_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_start.bind (run row26369Orientation.signs 7 0x42312160549391539043a8b26031))).map Grid.toRows)
private def box26369_7_gram0_run0 : Option (Grid 12) := box26369_7_gram0_run0Rows.map Grid.ofRows
private theorem box26369_7_gram0_run0_eq : (box26369_7_start.bind (run row26369Orientation.signs 7 0x42312160549391539043a8b26031)) = box26369_7_gram0_run0 := by decide +kernel

private theorem box26369_7_gram0_run : box26369_7_start.bind (run row26369Orientation.signs 7 0x42312160549391539043a8b26031) = box26369_7_gram0_run0 :=
  box26369_7_gram0_run0_eq

private def box26369_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram0_run0 0 0 0 7 (113944985933378) false).map Grid.toRows)
private def box26369_7_gram0_left : Option (Grid 12) := box26369_7_gram0_leftRows.map Grid.ofRows
private theorem box26369_7_gram0_left_eq : splitChild? row26369Orientation.signs box26369_7_gram0_run0 0 0 0 7 (113944985933378) false = box26369_7_gram0_left := by decide +kernel

private def box26369_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram0_run0 0 0 0 7 (113944985933378) true).map Grid.toRows)
private def box26369_7_gram0_right : Option (Grid 12) := box26369_7_gram0_rightRows.map Grid.ofRows
private theorem box26369_7_gram0_right_eq : splitChild? row26369Orientation.signs box26369_7_gram0_run0 0 0 0 7 (113944985933378) true = box26369_7_gram0_right := by decide +kernel

private def box26369_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram0_left.bind (run row26369Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26369_7_gram1_run0 : Option (Grid 12) := box26369_7_gram1_run0Rows.map Grid.ofRows
private theorem box26369_7_gram1_run0_eq : (box26369_7_gram0_left.bind (run row26369Orientation.signs 1 0x7340)) = box26369_7_gram1_run0 := by decide +kernel

private theorem box26369_7_gram1_run : box26369_7_gram0_left.bind (run row26369Orientation.signs 1 0x7340) = box26369_7_gram1_run0 :=
  box26369_7_gram1_run0_eq

private def box26369_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram1_run0 0 0 4 7 (-113944985933378) false).map Grid.toRows)
private def box26369_7_gram1_left : Option (Grid 12) := box26369_7_gram1_leftRows.map Grid.ofRows
private theorem box26369_7_gram1_left_eq : splitChild? row26369Orientation.signs box26369_7_gram1_run0 0 0 4 7 (-113944985933378) false = box26369_7_gram1_left := by decide +kernel

private def box26369_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram1_run0 0 0 4 7 (-113944985933378) true).map Grid.toRows)
private def box26369_7_gram1_right : Option (Grid 12) := box26369_7_gram1_rightRows.map Grid.ofRows
private theorem box26369_7_gram1_right_eq : splitChild? row26369Orientation.signs box26369_7_gram1_run0 0 0 4 7 (-113944985933378) true = box26369_7_gram1_right := by decide +kernel

private def box26369_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram1_left.bind (run row26369Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26369_7_gram2_run0 : Option (Grid 12) := box26369_7_gram2_run0Rows.map Grid.ofRows
private theorem box26369_7_gram2_run0_eq : (box26369_7_gram1_left.bind (run row26369Orientation.signs 1 0x7340)) = box26369_7_gram2_run0 := by decide +kernel

private theorem box26369_7_gram2_run : box26369_7_gram1_left.bind (run row26369Orientation.signs 1 0x7340) = box26369_7_gram2_run0 :=
  box26369_7_gram2_run0_eq

private def box26369_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram2_run0 0 0 0 7 (67545793703079) false).map Grid.toRows)
private def box26369_7_gram2_left : Option (Grid 12) := box26369_7_gram2_leftRows.map Grid.ofRows
private theorem box26369_7_gram2_left_eq : splitChild? row26369Orientation.signs box26369_7_gram2_run0 0 0 0 7 (67545793703079) false = box26369_7_gram2_left := by decide +kernel

private def box26369_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram2_run0 0 0 0 7 (67545793703079) true).map Grid.toRows)
private def box26369_7_gram2_right : Option (Grid 12) := box26369_7_gram2_rightRows.map Grid.ofRows
private theorem box26369_7_gram2_right_eq : splitChild? row26369Orientation.signs box26369_7_gram2_run0 0 0 0 7 (67545793703079) true = box26369_7_gram2_right := by decide +kernel

private def box26369_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram2_left.bind (run row26369Orientation.signs 9 0xa195a975a175917575937340714074307130))).map Grid.toRows)
private def box26369_7_gram3_run0 : Option (Grid 12) := box26369_7_gram3_run0Rows.map Grid.ofRows
private theorem box26369_7_gram3_run0_eq : (box26369_7_gram2_left.bind (run row26369Orientation.signs 9 0xa195a975a175917575937340714074307130)) = box26369_7_gram3_run0 := by decide +kernel

private theorem box26369_7_gram3_run : box26369_7_gram2_left.bind (run row26369Orientation.signs 9 0xa195a975a175917575937340714074307130) = box26369_7_gram3_run0 :=
  box26369_7_gram3_run0_eq

def box26369_7_gram3 : Tree 12 := .close 9 0xa195a975a175917575937340714074307130
private theorem box26369_7_gram3_checked : box26369_7_gram3.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box26369_7_gram3_run (by decide +kernel)

private def box26369_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram2_right.bind (run row26369Orientation.signs 2 0x71309072))).map Grid.toRows)
private def box26369_7_gram4_run0 : Option (Grid 12) := box26369_7_gram4_run0Rows.map Grid.ofRows
private theorem box26369_7_gram4_run0_eq : (box26369_7_gram2_right.bind (run row26369Orientation.signs 2 0x71309072)) = box26369_7_gram4_run0 := by decide +kernel

private theorem box26369_7_gram4_run : box26369_7_gram2_right.bind (run row26369Orientation.signs 2 0x71309072) = box26369_7_gram4_run0 :=
  box26369_7_gram4_run0_eq

private def box26369_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram4_run0 0 0 4 7 (-158853981703860) false).map Grid.toRows)
private def box26369_7_gram4_left : Option (Grid 12) := box26369_7_gram4_leftRows.map Grid.ofRows
private theorem box26369_7_gram4_left_eq : splitChild? row26369Orientation.signs box26369_7_gram4_run0 0 0 4 7 (-158853981703860) false = box26369_7_gram4_left := by decide +kernel

private def box26369_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram4_run0 0 0 4 7 (-158853981703860) true).map Grid.toRows)
private def box26369_7_gram4_right : Option (Grid 12) := box26369_7_gram4_rightRows.map Grid.ofRows
private theorem box26369_7_gram4_right_eq : splitChild? row26369Orientation.signs box26369_7_gram4_run0 0 0 4 7 (-158853981703860) true = box26369_7_gram4_right := by decide +kernel

private def box26369_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340))).map Grid.toRows)
private def box26369_7_gram5_run0 : Option (Grid 12) := box26369_7_gram5_run0Rows.map Grid.ofRows
private theorem box26369_7_gram5_run0_eq : (box26369_7_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340)) = box26369_7_gram5_run0 := by decide +kernel

private theorem box26369_7_gram5_run : box26369_7_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340) = box26369_7_gram5_run0 :=
  box26369_7_gram5_run0_eq

def box26369_7_gram5 : Tree 12 := .close 5 0x71959184759384737340
private theorem box26369_7_gram5_checked : box26369_7_gram5.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box26369_7_gram5_run (by decide +kernel)

private def box26369_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram4_right.bind (run row26369Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box26369_7_gram6_run0 : Option (Grid 12) := box26369_7_gram6_run0Rows.map Grid.ofRows
private theorem box26369_7_gram6_run0_eq : (box26369_7_gram4_right.bind (run row26369Orientation.signs 2 0x70949074)) = box26369_7_gram6_run0 := by decide +kernel

private theorem box26369_7_gram6_run : box26369_7_gram4_right.bind (run row26369Orientation.signs 2 0x70949074) = box26369_7_gram6_run0 :=
  box26369_7_gram6_run0_eq

def box26369_7_gram6 : Tree 12 := .close 2 0x70949074
private theorem box26369_7_gram6_checked : box26369_7_gram6.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box26369_7_gram6_run (by decide +kernel)

def box26369_7_gram4 : Tree 12 := .split 2 0x71309072 4 7 (-158853981703860) box26369_7_gram5 box26369_7_gram6
private theorem box26369_7_gram4_checked : box26369_7_gram4.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box26369_7_gram4_run box26369_7_gram4_left_eq box26369_7_gram4_right_eq box26369_7_gram5_checked box26369_7_gram6_checked

def box26369_7_gram2 : Tree 12 := .split 1 0x7340 0 7 (67545793703079) box26369_7_gram3 box26369_7_gram4
private theorem box26369_7_gram2_checked : box26369_7_gram2.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box26369_7_gram2_run box26369_7_gram2_left_eq box26369_7_gram2_right_eq box26369_7_gram3_checked box26369_7_gram4_checked

private theorem box26369_7_gram7_run : box26369_7_gram1_right.bind (run row26369Orientation.signs 0 0x0) = box26369_7_gram1_right :=
  run_from_zero row26369Orientation.signs 0 box26369_7_gram1_right

private def box26369_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram1_right 0 0 0 7 (67545793703079) false).map Grid.toRows)
private def box26369_7_gram7_left : Option (Grid 12) := box26369_7_gram7_leftRows.map Grid.ofRows
private theorem box26369_7_gram7_left_eq : splitChild? row26369Orientation.signs box26369_7_gram1_right 0 0 0 7 (67545793703079) false = box26369_7_gram7_left := by decide +kernel

private def box26369_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram1_right 0 0 0 7 (67545793703079) true).map Grid.toRows)
private def box26369_7_gram7_right : Option (Grid 12) := box26369_7_gram7_rightRows.map Grid.ofRows
private theorem box26369_7_gram7_right_eq : splitChild? row26369Orientation.signs box26369_7_gram1_right 0 0 0 7 (67545793703079) true = box26369_7_gram7_right := by decide +kernel

private def box26369_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram7_left.bind (run row26369Orientation.signs 9 0x732032107130213032102130321032707340))).map Grid.toRows)
private def box26369_7_gram8_run0 : Option (Grid 12) := box26369_7_gram8_run0Rows.map Grid.ofRows
private theorem box26369_7_gram8_run0_eq : (box26369_7_gram7_left.bind (run row26369Orientation.signs 9 0x732032107130213032102130321032707340)) = box26369_7_gram8_run0 := by decide +kernel

private theorem box26369_7_gram8_run : box26369_7_gram7_left.bind (run row26369Orientation.signs 9 0x732032107130213032102130321032707340) = box26369_7_gram8_run0 :=
  box26369_7_gram8_run0_eq

private def box26369_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram8_run0 0 0 4 7 (-67545793703079) false).map Grid.toRows)
private def box26369_7_gram8_left : Option (Grid 12) := box26369_7_gram8_leftRows.map Grid.ofRows
private theorem box26369_7_gram8_left_eq : splitChild? row26369Orientation.signs box26369_7_gram8_run0 0 0 4 7 (-67545793703079) false = box26369_7_gram8_left := by decide +kernel

private def box26369_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram8_run0 0 0 4 7 (-67545793703079) true).map Grid.toRows)
private def box26369_7_gram8_right : Option (Grid 12) := box26369_7_gram8_rightRows.map Grid.ofRows
private theorem box26369_7_gram8_right_eq : splitChild? row26369Orientation.signs box26369_7_gram8_run0 0 0 4 7 (-67545793703079) true = box26369_7_gram8_right := by decide +kernel

private def box26369_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram8_left.bind (run row26369Orientation.signs 9 0x907292818271704191407140741071949074))).map Grid.toRows)
private def box26369_7_gram9_run0 : Option (Grid 12) := box26369_7_gram9_run0Rows.map Grid.ofRows
private theorem box26369_7_gram9_run0_eq : (box26369_7_gram8_left.bind (run row26369Orientation.signs 9 0x907292818271704191407140741071949074)) = box26369_7_gram9_run0 := by decide +kernel

private theorem box26369_7_gram9_run : box26369_7_gram8_left.bind (run row26369Orientation.signs 9 0x907292818271704191407140741071949074) = box26369_7_gram9_run0 :=
  box26369_7_gram9_run0_eq

def box26369_7_gram9 : Tree 12 := .close 9 0x907292818271704191407140741071949074
private theorem box26369_7_gram9_checked : box26369_7_gram9.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box26369_7_gram9_run (by decide +kernel)

private def box26369_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram8_right.bind (run row26369Orientation.signs 23 0xa2512130a12052103210a08750738043a8218470327073402130a195917452939283827380737032327073407140))).map Grid.toRows)
private def box26369_7_gram10_run0 : Option (Grid 12) := box26369_7_gram10_run0Rows.map Grid.ofRows
private theorem box26369_7_gram10_run0_eq : (box26369_7_gram8_right.bind (run row26369Orientation.signs 23 0xa2512130a12052103210a08750738043a8218470327073402130a195917452939283827380737032327073407140)) = box26369_7_gram10_run0 := by decide +kernel

private theorem box26369_7_gram10_run : box26369_7_gram8_right.bind (run row26369Orientation.signs 23 0xa2512130a12052103210a08750738043a8218470327073402130a195917452939283827380737032327073407140) = box26369_7_gram10_run0 :=
  box26369_7_gram10_run0_eq

def box26369_7_gram10 : Tree 12 := .close 23 0xa2512130a12052103210a08750738043a8218470327073402130a195917452939283827380737032327073407140
private theorem box26369_7_gram10_checked : box26369_7_gram10.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box26369_7_gram10_run (by decide +kernel)

def box26369_7_gram8 : Tree 12 := .split 9 0x732032107130213032102130321032707340 4 7 (-67545793703079) box26369_7_gram9 box26369_7_gram10
private theorem box26369_7_gram8_checked : box26369_7_gram8.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box26369_7_gram8_run box26369_7_gram8_left_eq box26369_7_gram8_right_eq box26369_7_gram9_checked box26369_7_gram10_checked

private def box26369_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram7_right.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_7_gram11_run0 : Option (Grid 12) := box26369_7_gram11_run0Rows.map Grid.ofRows
private theorem box26369_7_gram11_run0_eq : (box26369_7_gram7_right.bind (run row26369Orientation.signs 1 0x7130)) = box26369_7_gram11_run0 := by decide +kernel

private theorem box26369_7_gram11_run : box26369_7_gram7_right.bind (run row26369Orientation.signs 1 0x7130) = box26369_7_gram11_run0 :=
  box26369_7_gram11_run0_eq

private def box26369_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram11_run0 0 0 4 7 (-67545793703079) false).map Grid.toRows)
private def box26369_7_gram11_left : Option (Grid 12) := box26369_7_gram11_leftRows.map Grid.ofRows
private theorem box26369_7_gram11_left_eq : splitChild? row26369Orientation.signs box26369_7_gram11_run0 0 0 4 7 (-67545793703079) false = box26369_7_gram11_left := by decide +kernel

private def box26369_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram11_run0 0 0 4 7 (-67545793703079) true).map Grid.toRows)
private def box26369_7_gram11_right : Option (Grid 12) := box26369_7_gram11_rightRows.map Grid.ofRows
private theorem box26369_7_gram11_right_eq : splitChild? row26369Orientation.signs box26369_7_gram11_run0 0 0 4 7 (-67545793703079) true = box26369_7_gram11_right := by decide +kernel

private theorem box26369_7_gram12_run : box26369_7_gram11_left.bind (run row26369Orientation.signs 0 0x0) = box26369_7_gram11_left :=
  run_from_zero row26369Orientation.signs 0 box26369_7_gram11_left

private def box26369_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram11_left 0 0 0 7 (90745389818228) false).map Grid.toRows)
private def box26369_7_gram12_left : Option (Grid 12) := box26369_7_gram12_leftRows.map Grid.ofRows
private theorem box26369_7_gram12_left_eq : splitChild? row26369Orientation.signs box26369_7_gram11_left 0 0 0 7 (90745389818228) false = box26369_7_gram12_left := by decide +kernel

private def box26369_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram11_left 0 0 0 7 (90745389818228) true).map Grid.toRows)
private def box26369_7_gram12_right : Option (Grid 12) := box26369_7_gram12_rightRows.map Grid.ofRows
private theorem box26369_7_gram12_right_eq : splitChild? row26369Orientation.signs box26369_7_gram11_left 0 0 0 7 (90745389818228) true = box26369_7_gram12_right := by decide +kernel

private def box26369_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram12_left.bind (run row26369Orientation.signs 7 0x9072928191402130907432707340))).map Grid.toRows)
private def box26369_7_gram13_run0 : Option (Grid 12) := box26369_7_gram13_run0Rows.map Grid.ofRows
private theorem box26369_7_gram13_run0_eq : (box26369_7_gram12_left.bind (run row26369Orientation.signs 7 0x9072928191402130907432707340)) = box26369_7_gram13_run0 := by decide +kernel

private theorem box26369_7_gram13_run : box26369_7_gram12_left.bind (run row26369Orientation.signs 7 0x9072928191402130907432707340) = box26369_7_gram13_run0 :=
  box26369_7_gram13_run0_eq

def box26369_7_gram13 : Tree 12 := .close 7 0x9072928191402130907432707340
private theorem box26369_7_gram13_checked : box26369_7_gram13.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box26369_7_gram13_run (by decide +kernel)

private def box26369_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram12_right.bind (run row26369Orientation.signs 10 0x4097709490729283827080738271327073407140))).map Grid.toRows)
private def box26369_7_gram14_run0 : Option (Grid 12) := box26369_7_gram14_run0Rows.map Grid.ofRows
private theorem box26369_7_gram14_run0_eq : (box26369_7_gram12_right.bind (run row26369Orientation.signs 10 0x4097709490729283827080738271327073407140)) = box26369_7_gram14_run0 := by decide +kernel

private theorem box26369_7_gram14_run : box26369_7_gram12_right.bind (run row26369Orientation.signs 10 0x4097709490729283827080738271327073407140) = box26369_7_gram14_run0 :=
  box26369_7_gram14_run0_eq

def box26369_7_gram14 : Tree 12 := .close 10 0x4097709490729283827080738271327073407140
private theorem box26369_7_gram14_checked : box26369_7_gram14.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box26369_7_gram14_run (by decide +kernel)

def box26369_7_gram12 : Tree 12 := .split 0 0x0 0 7 (90745389818228) box26369_7_gram13 box26369_7_gram14
private theorem box26369_7_gram12_checked : box26369_7_gram12.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box26369_7_gram12_run box26369_7_gram12_left_eq box26369_7_gram12_right_eq box26369_7_gram13_checked box26369_7_gram14_checked

private def box26369_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram11_right.bind (run row26369Orientation.signs 14 0x80438470321080438470804384708093907221309274427032707340))).map Grid.toRows)
private def box26369_7_gram15_run0 : Option (Grid 12) := box26369_7_gram15_run0Rows.map Grid.ofRows
private theorem box26369_7_gram15_run0_eq : (box26369_7_gram11_right.bind (run row26369Orientation.signs 14 0x80438470321080438470804384708093907221309274427032707340)) = box26369_7_gram15_run0 := by decide +kernel

private theorem box26369_7_gram15_run : box26369_7_gram11_right.bind (run row26369Orientation.signs 14 0x80438470321080438470804384708093907221309274427032707340) = box26369_7_gram15_run0 :=
  box26369_7_gram15_run0_eq

private def box26369_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram15_run0 0 0 0 7 (90745389818228) false).map Grid.toRows)
private def box26369_7_gram15_left : Option (Grid 12) := box26369_7_gram15_leftRows.map Grid.ofRows
private theorem box26369_7_gram15_left_eq : splitChild? row26369Orientation.signs box26369_7_gram15_run0 0 0 0 7 (90745389818228) false = box26369_7_gram15_left := by decide +kernel

private def box26369_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram15_run0 0 0 0 7 (90745389818228) true).map Grid.toRows)
private def box26369_7_gram15_right : Option (Grid 12) := box26369_7_gram15_rightRows.map Grid.ofRows
private theorem box26369_7_gram15_right_eq : splitChild? row26369Orientation.signs box26369_7_gram15_run0 0 0 0 7 (90745389818228) true = box26369_7_gram15_right := by decide +kernel

private def box26369_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram15_left.bind (run row26369Orientation.signs 30 0xa195a932a132a951a32191402130a120a3103210a387a087a1958043a18291729072a821847082709230913021308043907282718470327073407140))).map Grid.toRows)
private def box26369_7_gram16_run0 : Option (Grid 12) := box26369_7_gram16_run0Rows.map Grid.ofRows
private theorem box26369_7_gram16_run0_eq : (box26369_7_gram15_left.bind (run row26369Orientation.signs 30 0xa195a932a132a951a32191402130a120a3103210a387a087a1958043a18291729072a821847082709230913021308043907282718470327073407140)) = box26369_7_gram16_run0 := by decide +kernel

private theorem box26369_7_gram16_run : box26369_7_gram15_left.bind (run row26369Orientation.signs 30 0xa195a932a132a951a32191402130a120a3103210a387a087a1958043a18291729072a821847082709230913021308043907282718470327073407140) = box26369_7_gram16_run0 :=
  box26369_7_gram16_run0_eq

def box26369_7_gram16 : Tree 12 := .close 30 0xa195a932a132a951a32191402130a120a3103210a387a087a1958043a18291729072a821847082709230913021308043907282718470327073407140
private theorem box26369_7_gram16_checked : box26369_7_gram16.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box26369_7_gram16_run (by decide +kernel)

private def box26369_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram15_right.bind (run row26369Orientation.signs 29 0xa18771a5a195a982a951a8218270914092309130a1958093a982a182907292808270913021308043907282717541928084708270327073407140))).map Grid.toRows)
private def box26369_7_gram17_run0 : Option (Grid 12) := box26369_7_gram17_run0Rows.map Grid.ofRows
private theorem box26369_7_gram17_run0_eq : (box26369_7_gram15_right.bind (run row26369Orientation.signs 29 0xa18771a5a195a982a951a8218270914092309130a1958093a982a182907292808270913021308043907282717541928084708270327073407140)) = box26369_7_gram17_run0 := by decide +kernel

private theorem box26369_7_gram17_run : box26369_7_gram15_right.bind (run row26369Orientation.signs 29 0xa18771a5a195a982a951a8218270914092309130a1958093a982a182907292808270913021308043907282717541928084708270327073407140) = box26369_7_gram17_run0 :=
  box26369_7_gram17_run0_eq

def box26369_7_gram17 : Tree 12 := .close 29 0xa18771a5a195a982a951a8218270914092309130a1958093a982a182907292808270913021308043907282717541928084708270327073407140
private theorem box26369_7_gram17_checked : box26369_7_gram17.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box26369_7_gram17_run (by decide +kernel)

def box26369_7_gram15 : Tree 12 := .split 14 0x80438470321080438470804384708093907221309274427032707340 0 7 (90745389818228) box26369_7_gram16 box26369_7_gram17
private theorem box26369_7_gram15_checked : box26369_7_gram15.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box26369_7_gram15_run box26369_7_gram15_left_eq box26369_7_gram15_right_eq box26369_7_gram16_checked box26369_7_gram17_checked

def box26369_7_gram11 : Tree 12 := .split 1 0x7130 4 7 (-67545793703079) box26369_7_gram12 box26369_7_gram15
private theorem box26369_7_gram11_checked : box26369_7_gram11.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box26369_7_gram11_run box26369_7_gram11_left_eq box26369_7_gram11_right_eq box26369_7_gram12_checked box26369_7_gram15_checked

def box26369_7_gram7 : Tree 12 := .split 0 0x0 0 7 (67545793703079) box26369_7_gram8 box26369_7_gram11
private theorem box26369_7_gram7_checked : box26369_7_gram7.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box26369_7_gram7_run box26369_7_gram7_left_eq box26369_7_gram7_right_eq box26369_7_gram8_checked box26369_7_gram11_checked

def box26369_7_gram1 : Tree 12 := .split 1 0x7340 4 7 (-113944985933378) box26369_7_gram2 box26369_7_gram7
private theorem box26369_7_gram1_checked : box26369_7_gram1.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box26369_7_gram1_run box26369_7_gram1_left_eq box26369_7_gram1_right_eq box26369_7_gram2_checked box26369_7_gram7_checked

private theorem box26369_7_gram18_run : box26369_7_gram0_right.bind (run row26369Orientation.signs 0 0x0) = box26369_7_gram0_right :=
  run_from_zero row26369Orientation.signs 0 box26369_7_gram0_right

private def box26369_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram0_right 0 0 4 7 (-113944985933378) false).map Grid.toRows)
private def box26369_7_gram18_left : Option (Grid 12) := box26369_7_gram18_leftRows.map Grid.ofRows
private theorem box26369_7_gram18_left_eq : splitChild? row26369Orientation.signs box26369_7_gram0_right 0 0 4 7 (-113944985933378) false = box26369_7_gram18_left := by decide +kernel

private def box26369_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram0_right 0 0 4 7 (-113944985933378) true).map Grid.toRows)
private def box26369_7_gram18_right : Option (Grid 12) := box26369_7_gram18_rightRows.map Grid.ofRows
private theorem box26369_7_gram18_right_eq : splitChild? row26369Orientation.signs box26369_7_gram0_right 0 0 4 7 (-113944985933378) true = box26369_7_gram18_right := by decide +kernel

private theorem box26369_7_gram19_run : box26369_7_gram18_left.bind (run row26369Orientation.signs 0 0x0) = box26369_7_gram18_left :=
  run_from_zero row26369Orientation.signs 0 box26369_7_gram18_left

private def box26369_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram18_left 0 0 0 7 (160344178163677) false).map Grid.toRows)
private def box26369_7_gram19_left : Option (Grid 12) := box26369_7_gram19_leftRows.map Grid.ofRows
private theorem box26369_7_gram19_left_eq : splitChild? row26369Orientation.signs box26369_7_gram18_left 0 0 0 7 (160344178163677) false = box26369_7_gram19_left := by decide +kernel

private def box26369_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram18_left 0 0 0 7 (160344178163677) true).map Grid.toRows)
private def box26369_7_gram19_right : Option (Grid 12) := box26369_7_gram19_rightRows.map Grid.ofRows
private theorem box26369_7_gram19_right_eq : splitChild? row26369Orientation.signs box26369_7_gram18_left 0 0 0 7 (160344178163677) true = box26369_7_gram19_right := by decide +kernel

private theorem box26369_7_gram20_run : box26369_7_gram19_left.bind (run row26369Orientation.signs 0 0x0) = box26369_7_gram19_left :=
  run_from_zero row26369Orientation.signs 0 box26369_7_gram19_left

private def box26369_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram19_left 0 0 4 7 (-160344178163677) false).map Grid.toRows)
private def box26369_7_gram20_left : Option (Grid 12) := box26369_7_gram20_leftRows.map Grid.ofRows
private theorem box26369_7_gram20_left_eq : splitChild? row26369Orientation.signs box26369_7_gram19_left 0 0 4 7 (-160344178163677) false = box26369_7_gram20_left := by decide +kernel

private def box26369_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram19_left 0 0 4 7 (-160344178163677) true).map Grid.toRows)
private def box26369_7_gram20_right : Option (Grid 12) := box26369_7_gram20_rightRows.map Grid.ofRows
private theorem box26369_7_gram20_right_eq : splitChild? row26369Orientation.signs box26369_7_gram19_left 0 0 4 7 (-160344178163677) true = box26369_7_gram20_right := by decide +kernel

private def box26369_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram20_left.bind (run row26369Orientation.signs 6 0x719591847184759384737340))).map Grid.toRows)
private def box26369_7_gram21_run0 : Option (Grid 12) := box26369_7_gram21_run0Rows.map Grid.ofRows
private theorem box26369_7_gram21_run0_eq : (box26369_7_gram20_left.bind (run row26369Orientation.signs 6 0x719591847184759384737340)) = box26369_7_gram21_run0 := by decide +kernel

private theorem box26369_7_gram21_run : box26369_7_gram20_left.bind (run row26369Orientation.signs 6 0x719591847184759384737340) = box26369_7_gram21_run0 :=
  box26369_7_gram21_run0_eq

def box26369_7_gram21 : Tree 12 := .close 6 0x719591847184759384737340
private theorem box26369_7_gram21_checked : box26369_7_gram21.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box26369_7_gram21_run (by decide +kernel)

private theorem box26369_7_gram22_run : box26369_7_gram20_right.bind (run row26369Orientation.signs 0 0x0) = box26369_7_gram20_right :=
  run_from_zero row26369Orientation.signs 0 box26369_7_gram20_right

private def box26369_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram20_right 0 0 0 7 (137144582048527) false).map Grid.toRows)
private def box26369_7_gram22_left : Option (Grid 12) := box26369_7_gram22_leftRows.map Grid.ofRows
private theorem box26369_7_gram22_left_eq : splitChild? row26369Orientation.signs box26369_7_gram20_right 0 0 0 7 (137144582048527) false = box26369_7_gram22_left := by decide +kernel

private def box26369_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram20_right 0 0 0 7 (137144582048527) true).map Grid.toRows)
private def box26369_7_gram22_right : Option (Grid 12) := box26369_7_gram22_rightRows.map Grid.ofRows
private theorem box26369_7_gram22_right_eq : splitChild? row26369Orientation.signs box26369_7_gram20_right 0 0 0 7 (137144582048527) true = box26369_7_gram22_right := by decide +kernel

private def box26369_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram22_left.bind (run row26369Orientation.signs 3 0x907292744270))).map Grid.toRows)
private def box26369_7_gram23_run0 : Option (Grid 12) := box26369_7_gram23_run0Rows.map Grid.ofRows
private theorem box26369_7_gram23_run0_eq : (box26369_7_gram22_left.bind (run row26369Orientation.signs 3 0x907292744270)) = box26369_7_gram23_run0 := by decide +kernel

private theorem box26369_7_gram23_run : box26369_7_gram22_left.bind (run row26369Orientation.signs 3 0x907292744270) = box26369_7_gram23_run0 :=
  box26369_7_gram23_run0_eq

private def box26369_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram23_run0 0 0 4 7 (-137144582048528) false).map Grid.toRows)
private def box26369_7_gram23_left : Option (Grid 12) := box26369_7_gram23_leftRows.map Grid.ofRows
private theorem box26369_7_gram23_left_eq : splitChild? row26369Orientation.signs box26369_7_gram23_run0 0 0 4 7 (-137144582048528) false = box26369_7_gram23_left := by decide +kernel

private def box26369_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram23_run0 0 0 4 7 (-137144582048528) true).map Grid.toRows)
private def box26369_7_gram23_right : Option (Grid 12) := box26369_7_gram23_rightRows.map Grid.ofRows
private theorem box26369_7_gram23_right_eq : splitChild? row26369Orientation.signs box26369_7_gram23_run0 0 0 4 7 (-137144582048528) true = box26369_7_gram23_right := by decide +kernel

private def box26369_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram23_left.bind (run row26369Orientation.signs 5 0x20949074927332707340))).map Grid.toRows)
private def box26369_7_gram24_run0 : Option (Grid 12) := box26369_7_gram24_run0Rows.map Grid.ofRows
private theorem box26369_7_gram24_run0_eq : (box26369_7_gram23_left.bind (run row26369Orientation.signs 5 0x20949074927332707340)) = box26369_7_gram24_run0 := by decide +kernel

private theorem box26369_7_gram24_run : box26369_7_gram23_left.bind (run row26369Orientation.signs 5 0x20949074927332707340) = box26369_7_gram24_run0 :=
  box26369_7_gram24_run0_eq

def box26369_7_gram24 : Tree 12 := .close 5 0x20949074927332707340
private theorem box26369_7_gram24_checked : box26369_7_gram24.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box26369_7_gram24_run (by decide +kernel)

private def box26369_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram23_right.bind (run row26369Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box26369_7_gram25_run0 : Option (Grid 12) := box26369_7_gram25_run0Rows.map Grid.ofRows
private theorem box26369_7_gram25_run0_eq : (box26369_7_gram23_right.bind (run row26369Orientation.signs 2 0x70949074)) = box26369_7_gram25_run0 := by decide +kernel

private theorem box26369_7_gram25_run : box26369_7_gram23_right.bind (run row26369Orientation.signs 2 0x70949074) = box26369_7_gram25_run0 :=
  box26369_7_gram25_run0_eq

def box26369_7_gram25 : Tree 12 := .close 2 0x70949074
private theorem box26369_7_gram25_checked : box26369_7_gram25.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box26369_7_gram25_run (by decide +kernel)

def box26369_7_gram23 : Tree 12 := .split 3 0x907292744270 4 7 (-137144582048528) box26369_7_gram24 box26369_7_gram25
private theorem box26369_7_gram23_checked : box26369_7_gram23.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box26369_7_gram23_run box26369_7_gram23_left_eq box26369_7_gram23_right_eq box26369_7_gram24_checked box26369_7_gram25_checked

private def box26369_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram22_right.bind (run row26369Orientation.signs 7 0x7620607276949640908380737340))).map Grid.toRows)
private def box26369_7_gram26_run0 : Option (Grid 12) := box26369_7_gram26_run0Rows.map Grid.ofRows
private theorem box26369_7_gram26_run0_eq : (box26369_7_gram22_right.bind (run row26369Orientation.signs 7 0x7620607276949640908380737340)) = box26369_7_gram26_run0 := by decide +kernel

private theorem box26369_7_gram26_run : box26369_7_gram22_right.bind (run row26369Orientation.signs 7 0x7620607276949640908380737340) = box26369_7_gram26_run0 :=
  box26369_7_gram26_run0_eq

private def box26369_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram26_run0 0 0 4 7 (-137144582048528) false).map Grid.toRows)
private def box26369_7_gram26_left : Option (Grid 12) := box26369_7_gram26_leftRows.map Grid.ofRows
private theorem box26369_7_gram26_left_eq : splitChild? row26369Orientation.signs box26369_7_gram26_run0 0 0 4 7 (-137144582048528) false = box26369_7_gram26_left := by decide +kernel

private def box26369_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram26_run0 0 0 4 7 (-137144582048528) true).map Grid.toRows)
private def box26369_7_gram26_right : Option (Grid 12) := box26369_7_gram26_rightRows.map Grid.ofRows
private theorem box26369_7_gram26_right_eq : splitChild? row26369Orientation.signs box26369_7_gram26_run0 0 0 4 7 (-137144582048528) true = box26369_7_gram26_right := by decide +kernel

private def box26369_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram26_left.bind (run row26369Orientation.signs 6 0x907676946094967490747640))).map Grid.toRows)
private def box26369_7_gram27_run0 : Option (Grid 12) := box26369_7_gram27_run0Rows.map Grid.ofRows
private theorem box26369_7_gram27_run0_eq : (box26369_7_gram26_left.bind (run row26369Orientation.signs 6 0x907676946094967490747640)) = box26369_7_gram27_run0 := by decide +kernel

private theorem box26369_7_gram27_run : box26369_7_gram26_left.bind (run row26369Orientation.signs 6 0x907676946094967490747640) = box26369_7_gram27_run0 :=
  box26369_7_gram27_run0_eq

def box26369_7_gram27 : Tree 12 := .close 6 0x907676946094967490747640
private theorem box26369_7_gram27_checked : box26369_7_gram27.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box26369_7_gram27_run (by decide +kernel)

private def box26369_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram26_right.bind (run row26369Orientation.signs 3 0x976496707640))).map Grid.toRows)
private def box26369_7_gram28_run0 : Option (Grid 12) := box26369_7_gram28_run0Rows.map Grid.ofRows
private theorem box26369_7_gram28_run0_eq : (box26369_7_gram26_right.bind (run row26369Orientation.signs 3 0x976496707640)) = box26369_7_gram28_run0 := by decide +kernel

private theorem box26369_7_gram28_run : box26369_7_gram26_right.bind (run row26369Orientation.signs 3 0x976496707640) = box26369_7_gram28_run0 :=
  box26369_7_gram28_run0_eq

def box26369_7_gram28 : Tree 12 := .close 3 0x976496707640
private theorem box26369_7_gram28_checked : box26369_7_gram28.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box26369_7_gram28_run (by decide +kernel)

def box26369_7_gram26 : Tree 12 := .split 7 0x7620607276949640908380737340 4 7 (-137144582048528) box26369_7_gram27 box26369_7_gram28
private theorem box26369_7_gram26_checked : box26369_7_gram26.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box26369_7_gram26_run box26369_7_gram26_left_eq box26369_7_gram26_right_eq box26369_7_gram27_checked box26369_7_gram28_checked

def box26369_7_gram22 : Tree 12 := .split 0 0x0 0 7 (137144582048527) box26369_7_gram23 box26369_7_gram26
private theorem box26369_7_gram22_checked : box26369_7_gram22.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box26369_7_gram22_run box26369_7_gram22_left_eq box26369_7_gram22_right_eq box26369_7_gram23_checked box26369_7_gram26_checked

def box26369_7_gram20 : Tree 12 := .split 0 0x0 4 7 (-160344178163677) box26369_7_gram21 box26369_7_gram22
private theorem box26369_7_gram20_checked : box26369_7_gram20.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram19_left = true :=
  Tree.checkToFrom_split_eq box26369_7_gram20_run box26369_7_gram20_left_eq box26369_7_gram20_right_eq box26369_7_gram21_checked box26369_7_gram22_checked

private def box26369_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram19_right.bind (run row26369Orientation.signs 4 0x9640908380747320))).map Grid.toRows)
private def box26369_7_gram29_run0 : Option (Grid 12) := box26369_7_gram29_run0Rows.map Grid.ofRows
private theorem box26369_7_gram29_run0_eq : (box26369_7_gram19_right.bind (run row26369Orientation.signs 4 0x9640908380747320)) = box26369_7_gram29_run0 := by decide +kernel

private theorem box26369_7_gram29_run : box26369_7_gram19_right.bind (run row26369Orientation.signs 4 0x9640908380747320) = box26369_7_gram29_run0 :=
  box26369_7_gram29_run0_eq

private def box26369_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram29_run0 0 0 4 7 (-160344178163677) false).map Grid.toRows)
private def box26369_7_gram29_left : Option (Grid 12) := box26369_7_gram29_leftRows.map Grid.ofRows
private theorem box26369_7_gram29_left_eq : splitChild? row26369Orientation.signs box26369_7_gram29_run0 0 0 4 7 (-160344178163677) false = box26369_7_gram29_left := by decide +kernel

private def box26369_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram29_run0 0 0 4 7 (-160344178163677) true).map Grid.toRows)
private def box26369_7_gram29_right : Option (Grid 12) := box26369_7_gram29_rightRows.map Grid.ofRows
private theorem box26369_7_gram29_right_eq : splitChild? row26369Orientation.signs box26369_7_gram29_run0 0 0 4 7 (-160344178163677) true = box26369_7_gram29_right := by decide +kernel

private def box26369_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram29_left.bind (run row26369Orientation.signs 9 0x619496849184967484738671764073407140))).map Grid.toRows)
private def box26369_7_gram30_run0 : Option (Grid 12) := box26369_7_gram30_run0Rows.map Grid.ofRows
private theorem box26369_7_gram30_run0_eq : (box26369_7_gram29_left.bind (run row26369Orientation.signs 9 0x619496849184967484738671764073407140)) = box26369_7_gram30_run0 := by decide +kernel

private theorem box26369_7_gram30_run : box26369_7_gram29_left.bind (run row26369Orientation.signs 9 0x619496849184967484738671764073407140) = box26369_7_gram30_run0 :=
  box26369_7_gram30_run0_eq

def box26369_7_gram30 : Tree 12 := .close 9 0x619496849184967484738671764073407140
private theorem box26369_7_gram30_checked : box26369_7_gram30.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram29_left = true :=
  Tree.checkToFrom_close_eq box26369_7_gram30_run (by decide +kernel)

private def box26369_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram29_right.bind (run row26369Orientation.signs 1 0x7694))).map Grid.toRows)
private def box26369_7_gram31_run0 : Option (Grid 12) := box26369_7_gram31_run0Rows.map Grid.ofRows
private theorem box26369_7_gram31_run0_eq : (box26369_7_gram29_right.bind (run row26369Orientation.signs 1 0x7694)) = box26369_7_gram31_run0 := by decide +kernel

private theorem box26369_7_gram31_run : box26369_7_gram29_right.bind (run row26369Orientation.signs 1 0x7694) = box26369_7_gram31_run0 :=
  box26369_7_gram31_run0_eq

private def box26369_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram31_run0 0 0 0 7 (183543774278826) false).map Grid.toRows)
private def box26369_7_gram31_left : Option (Grid 12) := box26369_7_gram31_leftRows.map Grid.ofRows
private theorem box26369_7_gram31_left_eq : splitChild? row26369Orientation.signs box26369_7_gram31_run0 0 0 0 7 (183543774278826) false = box26369_7_gram31_left := by decide +kernel

private def box26369_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram31_run0 0 0 0 7 (183543774278826) true).map Grid.toRows)
private def box26369_7_gram31_right : Option (Grid 12) := box26369_7_gram31_rightRows.map Grid.ofRows
private theorem box26369_7_gram31_right_eq : splitChild? row26369Orientation.signs box26369_7_gram31_run0 0 0 0 7 (183543774278826) true = box26369_7_gram31_right := by decide +kernel

private def box26369_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram31_left.bind (run row26369Orientation.signs 19 0x6098869760977694967480939072607276424231964021404297928390838073827032707340))).map Grid.toRows)
private def box26369_7_gram32_run0 : Option (Grid 12) := box26369_7_gram32_run0Rows.map Grid.ofRows
private theorem box26369_7_gram32_run0_eq : (box26369_7_gram31_left.bind (run row26369Orientation.signs 19 0x6098869760977694967480939072607276424231964021404297928390838073827032707340)) = box26369_7_gram32_run0 := by decide +kernel

private theorem box26369_7_gram32_run : box26369_7_gram31_left.bind (run row26369Orientation.signs 19 0x6098869760977694967480939072607276424231964021404297928390838073827032707340) = box26369_7_gram32_run0 :=
  box26369_7_gram32_run0_eq

def box26369_7_gram32 : Tree 12 := .close 19 0x6098869760977694967480939072607276424231964021404297928390838073827032707340
private theorem box26369_7_gram32_checked : box26369_7_gram32.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box26369_7_gram32_run (by decide +kernel)

private def box26369_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram31_right.bind (run row26369Orientation.signs 7 0x4120429792838270327073407320))).map Grid.toRows)
private def box26369_7_gram33_run0 : Option (Grid 12) := box26369_7_gram33_run0Rows.map Grid.ofRows
private theorem box26369_7_gram33_run0_eq : (box26369_7_gram31_right.bind (run row26369Orientation.signs 7 0x4120429792838270327073407320)) = box26369_7_gram33_run0 := by decide +kernel

private theorem box26369_7_gram33_run : box26369_7_gram31_right.bind (run row26369Orientation.signs 7 0x4120429792838270327073407320) = box26369_7_gram33_run0 :=
  box26369_7_gram33_run0_eq

def box26369_7_gram33 : Tree 12 := .close 7 0x4120429792838270327073407320
private theorem box26369_7_gram33_checked : box26369_7_gram33.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram31_right = true :=
  Tree.checkToFrom_close_eq box26369_7_gram33_run (by decide +kernel)

def box26369_7_gram31 : Tree 12 := .split 1 0x7694 0 7 (183543774278826) box26369_7_gram32 box26369_7_gram33
private theorem box26369_7_gram31_checked : box26369_7_gram31.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box26369_7_gram31_run box26369_7_gram31_left_eq box26369_7_gram31_right_eq box26369_7_gram32_checked box26369_7_gram33_checked

def box26369_7_gram29 : Tree 12 := .split 4 0x9640908380747320 4 7 (-160344178163677) box26369_7_gram30 box26369_7_gram31
private theorem box26369_7_gram29_checked : box26369_7_gram29.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box26369_7_gram29_run box26369_7_gram29_left_eq box26369_7_gram29_right_eq box26369_7_gram30_checked box26369_7_gram31_checked

def box26369_7_gram19 : Tree 12 := .split 0 0x0 0 7 (160344178163677) box26369_7_gram20 box26369_7_gram29
private theorem box26369_7_gram19_checked : box26369_7_gram19.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram18_left = true :=
  Tree.checkToFrom_split_eq box26369_7_gram19_run box26369_7_gram19_left_eq box26369_7_gram19_right_eq box26369_7_gram20_checked box26369_7_gram29_checked

private theorem box26369_7_gram34_run : box26369_7_gram18_right.bind (run row26369Orientation.signs 0 0x0) = box26369_7_gram18_right :=
  run_from_zero row26369Orientation.signs 0 box26369_7_gram18_right

private def box26369_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram18_right 0 0 0 7 (160344178163677) false).map Grid.toRows)
private def box26369_7_gram34_left : Option (Grid 12) := box26369_7_gram34_leftRows.map Grid.ofRows
private theorem box26369_7_gram34_left_eq : splitChild? row26369Orientation.signs box26369_7_gram18_right 0 0 0 7 (160344178163677) false = box26369_7_gram34_left := by decide +kernel

private def box26369_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram18_right 0 0 0 7 (160344178163677) true).map Grid.toRows)
private def box26369_7_gram34_right : Option (Grid 12) := box26369_7_gram34_rightRows.map Grid.ofRows
private theorem box26369_7_gram34_right_eq : splitChild? row26369Orientation.signs box26369_7_gram18_right 0 0 0 7 (160344178163677) true = box26369_7_gram34_right := by decide +kernel

private def box26369_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram34_left.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_7_gram35_run0 : Option (Grid 12) := box26369_7_gram35_run0Rows.map Grid.ofRows
private theorem box26369_7_gram35_run0_eq : (box26369_7_gram34_left.bind (run row26369Orientation.signs 1 0x7130)) = box26369_7_gram35_run0 := by decide +kernel

private theorem box26369_7_gram35_run : box26369_7_gram34_left.bind (run row26369Orientation.signs 1 0x7130) = box26369_7_gram35_run0 :=
  box26369_7_gram35_run0_eq

private def box26369_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram35_run0 0 0 4 7 (-67545793703079) false).map Grid.toRows)
private def box26369_7_gram35_left : Option (Grid 12) := box26369_7_gram35_leftRows.map Grid.ofRows
private theorem box26369_7_gram35_left_eq : splitChild? row26369Orientation.signs box26369_7_gram35_run0 0 0 4 7 (-67545793703079) false = box26369_7_gram35_left := by decide +kernel

private def box26369_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram35_run0 0 0 4 7 (-67545793703079) true).map Grid.toRows)
private def box26369_7_gram35_right : Option (Grid 12) := box26369_7_gram35_rightRows.map Grid.ofRows
private theorem box26369_7_gram35_right_eq : splitChild? row26369Orientation.signs box26369_7_gram35_run0 0 0 4 7 (-67545793703079) true = box26369_7_gram35_right := by decide +kernel

private def box26369_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram35_left.bind (run row26369Orientation.signs 1 0xa497))).map Grid.toRows)
private def box26369_7_gram36_run0 : Option (Grid 12) := box26369_7_gram36_run0Rows.map Grid.ofRows
private theorem box26369_7_gram36_run0_eq : (box26369_7_gram35_left.bind (run row26369Orientation.signs 1 0xa497)) = box26369_7_gram36_run0 := by decide +kernel

private theorem box26369_7_gram36_run : box26369_7_gram35_left.bind (run row26369Orientation.signs 1 0xa497) = box26369_7_gram36_run0 :=
  box26369_7_gram36_run0_eq

private def box26369_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram36_run0 0 0 0 7 (137144582048527) false).map Grid.toRows)
private def box26369_7_gram36_left : Option (Grid 12) := box26369_7_gram36_leftRows.map Grid.ofRows
private theorem box26369_7_gram36_left_eq : splitChild? row26369Orientation.signs box26369_7_gram36_run0 0 0 0 7 (137144582048527) false = box26369_7_gram36_left := by decide +kernel

private def box26369_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram36_run0 0 0 0 7 (137144582048527) true).map Grid.toRows)
private def box26369_7_gram36_right : Option (Grid 12) := box26369_7_gram36_rightRows.map Grid.ofRows
private theorem box26369_7_gram36_right_eq : splitChild? row26369Orientation.signs box26369_7_gram36_run0 0 0 0 7 (137144582048527) true = box26369_7_gram36_right := by decide +kernel

private def box26369_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram36_left.bind (run row26369Orientation.signs 12 0x409790747490907292838270807382713270734071407130))).map Grid.toRows)
private def box26369_7_gram37_run0 : Option (Grid 12) := box26369_7_gram37_run0Rows.map Grid.ofRows
private theorem box26369_7_gram37_run0_eq : (box26369_7_gram36_left.bind (run row26369Orientation.signs 12 0x409790747490907292838270807382713270734071407130)) = box26369_7_gram37_run0 := by decide +kernel

private theorem box26369_7_gram37_run : box26369_7_gram36_left.bind (run row26369Orientation.signs 12 0x409790747490907292838270807382713270734071407130) = box26369_7_gram37_run0 :=
  box26369_7_gram37_run0_eq

def box26369_7_gram37 : Tree 12 := .close 12 0x409790747490907292838270807382713270734071407130
private theorem box26369_7_gram37_checked : box26369_7_gram37.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram36_left = true :=
  Tree.checkToFrom_close_eq box26369_7_gram37_run (by decide +kernel)

private def box26369_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram36_right.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_7_gram38_run0 : Option (Grid 12) := box26369_7_gram38_run0Rows.map Grid.ofRows
private theorem box26369_7_gram38_run0_eq : (box26369_7_gram36_right.bind (run row26369Orientation.signs 1 0x7130)) = box26369_7_gram38_run0 := by decide +kernel

private theorem box26369_7_gram38_run : box26369_7_gram36_right.bind (run row26369Orientation.signs 1 0x7130) = box26369_7_gram38_run0 :=
  box26369_7_gram38_run0_eq

private def box26369_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram38_run0 0 0 4 7 (-90745389818229) false).map Grid.toRows)
private def box26369_7_gram38_left : Option (Grid 12) := box26369_7_gram38_leftRows.map Grid.ofRows
private theorem box26369_7_gram38_left_eq : splitChild? row26369Orientation.signs box26369_7_gram38_run0 0 0 4 7 (-90745389818229) false = box26369_7_gram38_left := by decide +kernel

private def box26369_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram38_run0 0 0 4 7 (-90745389818229) true).map Grid.toRows)
private def box26369_7_gram38_right : Option (Grid 12) := box26369_7_gram38_rightRows.map Grid.ofRows
private theorem box26369_7_gram38_right_eq : splitChild? row26369Orientation.signs box26369_7_gram38_run0 0 0 4 7 (-90745389818229) true = box26369_7_gram38_right := by decide +kernel

private def box26369_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram38_left.bind (run row26369Orientation.signs 22 0x7196917691a596746174a1827642a9328271423121404297a387a37492749283827382714270327073407140))).map Grid.toRows)
private def box26369_7_gram39_run0 : Option (Grid 12) := box26369_7_gram39_run0Rows.map Grid.ofRows
private theorem box26369_7_gram39_run0_eq : (box26369_7_gram38_left.bind (run row26369Orientation.signs 22 0x7196917691a596746174a1827642a9328271423121404297a387a37492749283827382714270327073407140)) = box26369_7_gram39_run0 := by decide +kernel

private theorem box26369_7_gram39_run : box26369_7_gram38_left.bind (run row26369Orientation.signs 22 0x7196917691a596746174a1827642a9328271423121404297a387a37492749283827382714270327073407140) = box26369_7_gram39_run0 :=
  box26369_7_gram39_run0_eq

def box26369_7_gram39 : Tree 12 := .close 22 0x7196917691a596746174a1827642a9328271423121404297a387a37492749283827382714270327073407140
private theorem box26369_7_gram39_checked : box26369_7_gram39.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram38_left = true :=
  Tree.checkToFrom_close_eq box26369_7_gram39_run (by decide +kernel)

private def box26369_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram38_right.bind (run row26369Orientation.signs 20 0xa953a982a382a832827093408097a395a374907480939072a932a497a387a3749283827332707340))).map Grid.toRows)
private def box26369_7_gram40_run0 : Option (Grid 12) := box26369_7_gram40_run0Rows.map Grid.ofRows
private theorem box26369_7_gram40_run0_eq : (box26369_7_gram38_right.bind (run row26369Orientation.signs 20 0xa953a982a382a832827093408097a395a374907480939072a932a497a387a3749283827332707340)) = box26369_7_gram40_run0 := by decide +kernel

private theorem box26369_7_gram40_run : box26369_7_gram38_right.bind (run row26369Orientation.signs 20 0xa953a982a382a832827093408097a395a374907480939072a932a497a387a3749283827332707340) = box26369_7_gram40_run0 :=
  box26369_7_gram40_run0_eq

def box26369_7_gram40 : Tree 12 := .close 20 0xa953a982a382a832827093408097a395a374907480939072a932a497a387a3749283827332707340
private theorem box26369_7_gram40_checked : box26369_7_gram40.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box26369_7_gram40_run (by decide +kernel)

def box26369_7_gram38 : Tree 12 := .split 1 0x7130 4 7 (-90745389818229) box26369_7_gram39 box26369_7_gram40
private theorem box26369_7_gram38_checked : box26369_7_gram38.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram36_right = true :=
  Tree.checkToFrom_split_eq box26369_7_gram38_run box26369_7_gram38_left_eq box26369_7_gram38_right_eq box26369_7_gram39_checked box26369_7_gram40_checked

def box26369_7_gram36 : Tree 12 := .split 1 0xa497 0 7 (137144582048527) box26369_7_gram37 box26369_7_gram38
private theorem box26369_7_gram36_checked : box26369_7_gram36.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram35_left = true :=
  Tree.checkToFrom_split_eq box26369_7_gram36_run box26369_7_gram36_left_eq box26369_7_gram36_right_eq box26369_7_gram37_checked box26369_7_gram38_checked

private def box26369_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram35_right.bind (run row26369Orientation.signs 2 0x92744270))).map Grid.toRows)
private def box26369_7_gram41_run0 : Option (Grid 12) := box26369_7_gram41_run0Rows.map Grid.ofRows
private theorem box26369_7_gram41_run0_eq : (box26369_7_gram35_right.bind (run row26369Orientation.signs 2 0x92744270)) = box26369_7_gram41_run0 := by decide +kernel

private theorem box26369_7_gram41_run : box26369_7_gram35_right.bind (run row26369Orientation.signs 2 0x92744270) = box26369_7_gram41_run0 :=
  box26369_7_gram41_run0_eq

private def box26369_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram41_run0 0 0 0 7 (137144582048527) false).map Grid.toRows)
private def box26369_7_gram41_left : Option (Grid 12) := box26369_7_gram41_leftRows.map Grid.ofRows
private theorem box26369_7_gram41_left_eq : splitChild? row26369Orientation.signs box26369_7_gram41_run0 0 0 0 7 (137144582048527) false = box26369_7_gram41_left := by decide +kernel

private def box26369_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram41_run0 0 0 0 7 (137144582048527) true).map Grid.toRows)
private def box26369_7_gram41_right : Option (Grid 12) := box26369_7_gram41_rightRows.map Grid.ofRows
private theorem box26369_7_gram41_right_eq : splitChild? row26369Orientation.signs box26369_7_gram41_run0 0 0 0 7 (137144582048527) true = box26369_7_gram41_right := by decide +kernel

private def box26369_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram41_left.bind (run row26369Orientation.signs 28 0xa18771a5a195a982a182a951a821928082709140913091a5a1958093a982a182907282709130213092748093907275414270327073407140))).map Grid.toRows)
private def box26369_7_gram42_run0 : Option (Grid 12) := box26369_7_gram42_run0Rows.map Grid.ofRows
private theorem box26369_7_gram42_run0_eq : (box26369_7_gram41_left.bind (run row26369Orientation.signs 28 0xa18771a5a195a982a182a951a821928082709140913091a5a1958093a982a182907282709130213092748093907275414270327073407140)) = box26369_7_gram42_run0 := by decide +kernel

private theorem box26369_7_gram42_run : box26369_7_gram41_left.bind (run row26369Orientation.signs 28 0xa18771a5a195a982a182a951a821928082709140913091a5a1958093a982a182907282709130213092748093907275414270327073407140) = box26369_7_gram42_run0 :=
  box26369_7_gram42_run0_eq

def box26369_7_gram42 : Tree 12 := .close 28 0xa18771a5a195a982a182a951a821928082709140913091a5a1958093a982a182907282709130213092748093907275414270327073407140
private theorem box26369_7_gram42_checked : box26369_7_gram42.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram41_left = true :=
  Tree.checkToFrom_close_eq box26369_7_gram42_run (by decide +kernel)

private def box26369_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram41_right.bind (run row26369Orientation.signs 32 0x93a2a392a951934192709140a387a18791a5a195a982a182907292819041a82121808270913091a5a1958093a982a1829072928021808270913080939072927480724270327073407140))).map Grid.toRows)
private def box26369_7_gram43_run0 : Option (Grid 12) := box26369_7_gram43_run0Rows.map Grid.ofRows
private theorem box26369_7_gram43_run0_eq : (box26369_7_gram41_right.bind (run row26369Orientation.signs 32 0x93a2a392a951934192709140a387a18791a5a195a982a182907292819041a82121808270913091a5a1958093a982a1829072928021808270913080939072927480724270327073407140)) = box26369_7_gram43_run0 := by decide +kernel

private def box26369_7_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram43_run0.bind (run row26369Orientation.signs 5 0x93a2a392a95193419270))).map Grid.toRows)
private def box26369_7_gram43_run32 : Option (Grid 12) := box26369_7_gram43_run32Rows.map Grid.ofRows
private theorem box26369_7_gram43_run32_eq : (box26369_7_gram43_run0.bind (run row26369Orientation.signs 5 0x93a2a392a95193419270)) = box26369_7_gram43_run32 := by decide +kernel

private theorem box26369_7_gram43_run : box26369_7_gram41_right.bind (run row26369Orientation.signs 37 0x93a2a392a951934192709140a387a18791a5a195a982a182907292819041a82121808270913091a5a1958093a982a1829072928021808270913080939072927480724270327073407140) = box26369_7_gram43_run32 :=
  run_from_eq row26369Orientation.signs 32 5 0x93a2a392a951934192709140a387a18791a5a195a982a182907292819041a82121808270913091a5a1958093a982a1829072928021808270913080939072927480724270327073407140 box26369_7_gram43_run0_eq (box26369_7_gram43_run32_eq)

def box26369_7_gram43 : Tree 12 := .close 37 0x93a2a392a951934192709140a387a18791a5a195a982a182907292819041a82121808270913091a5a1958093a982a1829072928021808270913080939072927480724270327073407140
private theorem box26369_7_gram43_checked : box26369_7_gram43.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram41_right = true :=
  Tree.checkToFrom_close_eq box26369_7_gram43_run (by decide +kernel)

def box26369_7_gram41 : Tree 12 := .split 2 0x92744270 0 7 (137144582048527) box26369_7_gram42 box26369_7_gram43
private theorem box26369_7_gram41_checked : box26369_7_gram41.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram35_right = true :=
  Tree.checkToFrom_split_eq box26369_7_gram41_run box26369_7_gram41_left_eq box26369_7_gram41_right_eq box26369_7_gram42_checked box26369_7_gram43_checked

def box26369_7_gram35 : Tree 12 := .split 1 0x7130 4 7 (-67545793703079) box26369_7_gram36 box26369_7_gram41
private theorem box26369_7_gram35_checked : box26369_7_gram35.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram34_left = true :=
  Tree.checkToFrom_split_eq box26369_7_gram35_run box26369_7_gram35_left_eq box26369_7_gram35_right_eq box26369_7_gram36_checked box26369_7_gram41_checked

private def box26369_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram34_right.bind (run row26369Orientation.signs 2 0x80727320))).map Grid.toRows)
private def box26369_7_gram44_run0 : Option (Grid 12) := box26369_7_gram44_run0Rows.map Grid.ofRows
private theorem box26369_7_gram44_run0_eq : (box26369_7_gram34_right.bind (run row26369Orientation.signs 2 0x80727320)) = box26369_7_gram44_run0 := by decide +kernel

private theorem box26369_7_gram44_run : box26369_7_gram34_right.bind (run row26369Orientation.signs 2 0x80727320) = box26369_7_gram44_run0 :=
  box26369_7_gram44_run0_eq

private def box26369_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram44_run0 0 0 4 7 (-67545793703079) false).map Grid.toRows)
private def box26369_7_gram44_left : Option (Grid 12) := box26369_7_gram44_leftRows.map Grid.ofRows
private theorem box26369_7_gram44_left_eq : splitChild? row26369Orientation.signs box26369_7_gram44_run0 0 0 4 7 (-67545793703079) false = box26369_7_gram44_left := by decide +kernel

private def box26369_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram44_run0 0 0 4 7 (-67545793703079) true).map Grid.toRows)
private def box26369_7_gram44_right : Option (Grid 12) := box26369_7_gram44_rightRows.map Grid.ofRows
private theorem box26369_7_gram44_right_eq : splitChild? row26369Orientation.signs box26369_7_gram44_run0 0 0 4 7 (-67545793703079) true = box26369_7_gram44_right := by decide +kernel

private def box26369_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram44_left.bind (run row26369Orientation.signs 2 0xa4977340))).map Grid.toRows)
private def box26369_7_gram45_run0 : Option (Grid 12) := box26369_7_gram45_run0Rows.map Grid.ofRows
private theorem box26369_7_gram45_run0_eq : (box26369_7_gram44_left.bind (run row26369Orientation.signs 2 0xa4977340)) = box26369_7_gram45_run0 := by decide +kernel

private theorem box26369_7_gram45_run : box26369_7_gram44_left.bind (run row26369Orientation.signs 2 0xa4977340) = box26369_7_gram45_run0 :=
  box26369_7_gram45_run0_eq

private def box26369_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram45_run0 0 0 0 7 (183543774278826) false).map Grid.toRows)
private def box26369_7_gram45_left : Option (Grid 12) := box26369_7_gram45_leftRows.map Grid.ofRows
private theorem box26369_7_gram45_left_eq : splitChild? row26369Orientation.signs box26369_7_gram45_run0 0 0 0 7 (183543774278826) false = box26369_7_gram45_left := by decide +kernel

private def box26369_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram45_run0 0 0 0 7 (183543774278826) true).map Grid.toRows)
private def box26369_7_gram45_right : Option (Grid 12) := box26369_7_gram45_rightRows.map Grid.ofRows
private theorem box26369_7_gram45_right_eq : splitChild? row26369Orientation.signs box26369_7_gram45_run0 0 0 0 7 (183543774278826) true = box26369_7_gram45_right := by decide +kernel

private def box26369_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram45_left.bind (run row26369Orientation.signs 9 0x907292838271827021303270734071407130))).map Grid.toRows)
private def box26369_7_gram46_run0 : Option (Grid 12) := box26369_7_gram46_run0Rows.map Grid.ofRows
private theorem box26369_7_gram46_run0_eq : (box26369_7_gram45_left.bind (run row26369Orientation.signs 9 0x907292838271827021303270734071407130)) = box26369_7_gram46_run0 := by decide +kernel

private theorem box26369_7_gram46_run : box26369_7_gram45_left.bind (run row26369Orientation.signs 9 0x907292838271827021303270734071407130) = box26369_7_gram46_run0 :=
  box26369_7_gram46_run0_eq

private def box26369_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram46_run0 0 0 4 7 (-90745389818229) false).map Grid.toRows)
private def box26369_7_gram46_left : Option (Grid 12) := box26369_7_gram46_leftRows.map Grid.ofRows
private theorem box26369_7_gram46_left_eq : splitChild? row26369Orientation.signs box26369_7_gram46_run0 0 0 4 7 (-90745389818229) false = box26369_7_gram46_left := by decide +kernel

private def box26369_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram46_run0 0 0 4 7 (-90745389818229) true).map Grid.toRows)
private def box26369_7_gram46_right : Option (Grid 12) := box26369_7_gram46_rightRows.map Grid.ofRows
private theorem box26369_7_gram46_right_eq : splitChild? row26369Orientation.signs box26369_7_gram46_run0 0 0 4 7 (-90745389818229) true = box26369_7_gram46_right := by decide +kernel

private def box26369_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram46_left.bind (run row26369Orientation.signs 7 0x8074809384909074809380737340))).map Grid.toRows)
private def box26369_7_gram47_run0 : Option (Grid 12) := box26369_7_gram47_run0Rows.map Grid.ofRows
private theorem box26369_7_gram47_run0_eq : (box26369_7_gram46_left.bind (run row26369Orientation.signs 7 0x8074809384909074809380737340)) = box26369_7_gram47_run0 := by decide +kernel

private theorem box26369_7_gram47_run : box26369_7_gram46_left.bind (run row26369Orientation.signs 7 0x8074809384909074809380737340) = box26369_7_gram47_run0 :=
  box26369_7_gram47_run0_eq

def box26369_7_gram47 : Tree 12 := .close 7 0x8074809384909074809380737340
private theorem box26369_7_gram47_checked : box26369_7_gram47.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram46_left = true :=
  Tree.checkToFrom_close_eq box26369_7_gram47_run (by decide +kernel)

private def box26369_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram46_right.bind (run row26369Orientation.signs 11 0x91a5a982a18282709140913080979074809380737340))).map Grid.toRows)
private def box26369_7_gram48_run0 : Option (Grid 12) := box26369_7_gram48_run0Rows.map Grid.ofRows
private theorem box26369_7_gram48_run0_eq : (box26369_7_gram46_right.bind (run row26369Orientation.signs 11 0x91a5a982a18282709140913080979074809380737340)) = box26369_7_gram48_run0 := by decide +kernel

private theorem box26369_7_gram48_run : box26369_7_gram46_right.bind (run row26369Orientation.signs 11 0x91a5a982a18282709140913080979074809380737340) = box26369_7_gram48_run0 :=
  box26369_7_gram48_run0_eq

def box26369_7_gram48 : Tree 12 := .close 11 0x91a5a982a18282709140913080979074809380737340
private theorem box26369_7_gram48_checked : box26369_7_gram48.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram46_right = true :=
  Tree.checkToFrom_close_eq box26369_7_gram48_run (by decide +kernel)

def box26369_7_gram46 : Tree 12 := .split 9 0x907292838271827021303270734071407130 4 7 (-90745389818229) box26369_7_gram47 box26369_7_gram48
private theorem box26369_7_gram46_checked : box26369_7_gram46.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram45_left = true :=
  Tree.checkToFrom_split_eq box26369_7_gram46_run box26369_7_gram46_left_eq box26369_7_gram46_right_eq box26369_7_gram47_checked box26369_7_gram48_checked

private def box26369_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram45_right.bind (run row26369Orientation.signs 16 0xa0514297928382714231827071302130a320a387a07480723270734071407320))).map Grid.toRows)
private def box26369_7_gram49_run0 : Option (Grid 12) := box26369_7_gram49_run0Rows.map Grid.ofRows
private theorem box26369_7_gram49_run0_eq : (box26369_7_gram45_right.bind (run row26369Orientation.signs 16 0xa0514297928382714231827071302130a320a387a07480723270734071407320)) = box26369_7_gram49_run0 := by decide +kernel

private theorem box26369_7_gram49_run : box26369_7_gram45_right.bind (run row26369Orientation.signs 16 0xa0514297928382714231827071302130a320a387a07480723270734071407320) = box26369_7_gram49_run0 :=
  box26369_7_gram49_run0_eq

private def box26369_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram49_run0 0 0 4 7 (-90745389818229) false).map Grid.toRows)
private def box26369_7_gram49_left : Option (Grid 12) := box26369_7_gram49_leftRows.map Grid.ofRows
private theorem box26369_7_gram49_left_eq : splitChild? row26369Orientation.signs box26369_7_gram49_run0 0 0 4 7 (-90745389818229) false = box26369_7_gram49_left := by decide +kernel

private def box26369_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram49_run0 0 0 4 7 (-90745389818229) true).map Grid.toRows)
private def box26369_7_gram49_right : Option (Grid 12) := box26369_7_gram49_rightRows.map Grid.ofRows
private theorem box26369_7_gram49_right_eq : splitChild? row26369Orientation.signs box26369_7_gram49_run0 0 0 4 7 (-90745389818229) true = box26369_7_gram49_right := by decide +kernel

private def box26369_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram49_left.bind (run row26369Orientation.signs 23 0xa953a982a382a8328271a3213240a140714021407130a320a49742979274a0749283a182a9328271327073407140))).map Grid.toRows)
private def box26369_7_gram50_run0 : Option (Grid 12) := box26369_7_gram50_run0Rows.map Grid.ofRows
private theorem box26369_7_gram50_run0_eq : (box26369_7_gram49_left.bind (run row26369Orientation.signs 23 0xa953a982a382a8328271a3213240a140714021407130a320a49742979274a0749283a182a9328271327073407140)) = box26369_7_gram50_run0 := by decide +kernel

private theorem box26369_7_gram50_run : box26369_7_gram49_left.bind (run row26369Orientation.signs 23 0xa953a982a382a8328271a3213240a140714021407130a320a49742979274a0749283a182a9328271327073407140) = box26369_7_gram50_run0 :=
  box26369_7_gram50_run0_eq

def box26369_7_gram50 : Tree 12 := .close 23 0xa953a982a382a8328271a3213240a140714021407130a320a49742979274a0749283a182a9328271327073407140
private theorem box26369_7_gram50_checked : box26369_7_gram50.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram49_left = true :=
  Tree.checkToFrom_close_eq box26369_7_gram50_run (by decide +kernel)

private def box26369_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram49_right.bind (run row26369Orientation.signs 15 0xa953a982a382a832827121404297a395a3749283a9828271327073407140))).map Grid.toRows)
private def box26369_7_gram51_run0 : Option (Grid 12) := box26369_7_gram51_run0Rows.map Grid.ofRows
private theorem box26369_7_gram51_run0_eq : (box26369_7_gram49_right.bind (run row26369Orientation.signs 15 0xa953a982a382a832827121404297a395a3749283a9828271327073407140)) = box26369_7_gram51_run0 := by decide +kernel

private theorem box26369_7_gram51_run : box26369_7_gram49_right.bind (run row26369Orientation.signs 15 0xa953a982a382a832827121404297a395a3749283a9828271327073407140) = box26369_7_gram51_run0 :=
  box26369_7_gram51_run0_eq

def box26369_7_gram51 : Tree 12 := .close 15 0xa953a982a382a832827121404297a395a3749283a9828271327073407140
private theorem box26369_7_gram51_checked : box26369_7_gram51.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram49_right = true :=
  Tree.checkToFrom_close_eq box26369_7_gram51_run (by decide +kernel)

def box26369_7_gram49 : Tree 12 := .split 16 0xa0514297928382714231827071302130a320a387a07480723270734071407320 4 7 (-90745389818229) box26369_7_gram50 box26369_7_gram51
private theorem box26369_7_gram49_checked : box26369_7_gram49.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram45_right = true :=
  Tree.checkToFrom_split_eq box26369_7_gram49_run box26369_7_gram49_left_eq box26369_7_gram49_right_eq box26369_7_gram50_checked box26369_7_gram51_checked

def box26369_7_gram45 : Tree 12 := .split 2 0xa4977340 0 7 (183543774278826) box26369_7_gram46 box26369_7_gram49
private theorem box26369_7_gram45_checked : box26369_7_gram45.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram44_left = true :=
  Tree.checkToFrom_split_eq box26369_7_gram45_run box26369_7_gram45_left_eq box26369_7_gram45_right_eq box26369_7_gram46_checked box26369_7_gram49_checked

private theorem box26369_7_gram52_run : box26369_7_gram44_right.bind (run row26369Orientation.signs 0 0x0) = box26369_7_gram44_right :=
  run_from_zero row26369Orientation.signs 0 box26369_7_gram44_right

private def box26369_7_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram44_right 0 0 0 7 (183543774278826) false).map Grid.toRows)
private def box26369_7_gram52_left : Option (Grid 12) := box26369_7_gram52_leftRows.map Grid.ofRows
private theorem box26369_7_gram52_left_eq : splitChild? row26369Orientation.signs box26369_7_gram44_right 0 0 0 7 (183543774278826) false = box26369_7_gram52_left := by decide +kernel

private def box26369_7_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_7_gram44_right 0 0 0 7 (183543774278826) true).map Grid.toRows)
private def box26369_7_gram52_right : Option (Grid 12) := box26369_7_gram52_rightRows.map Grid.ofRows
private theorem box26369_7_gram52_right_eq : splitChild? row26369Orientation.signs box26369_7_gram44_right 0 0 0 7 (183543774278826) true = box26369_7_gram52_right := by decide +kernel

private def box26369_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram52_left.bind (run row26369Orientation.signs 32 0xa983a953a382a8328271a95121809130a387908791a5a395a1958093a982a18290728271a821218082709130a19580939283a9829072827121808270809392838073a372907280728271327073402140927473418270427071407130))).map Grid.toRows)
private def box26369_7_gram53_run0 : Option (Grid 12) := box26369_7_gram53_run0Rows.map Grid.ofRows
private theorem box26369_7_gram53_run0_eq : (box26369_7_gram52_left.bind (run row26369Orientation.signs 32 0xa983a953a382a8328271a95121809130a387908791a5a395a1958093a982a18290728271a821218082709130a19580939283a9829072827121808270809392838073a372907280728271327073402140927473418270427071407130)) = box26369_7_gram53_run0 := by decide +kernel

private def box26369_7_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram53_run0.bind (run row26369Orientation.signs 14 0xa983a953a382a8328271a95121809130a387908791a5a395a1958093))).map Grid.toRows)
private def box26369_7_gram53_run32 : Option (Grid 12) := box26369_7_gram53_run32Rows.map Grid.ofRows
private theorem box26369_7_gram53_run32_eq : (box26369_7_gram53_run0.bind (run row26369Orientation.signs 14 0xa983a953a382a8328271a95121809130a387908791a5a395a1958093)) = box26369_7_gram53_run32 := by decide +kernel

private theorem box26369_7_gram53_run : box26369_7_gram52_left.bind (run row26369Orientation.signs 46 0xa983a953a382a8328271a95121809130a387908791a5a395a1958093a982a18290728271a821218082709130a19580939283a9829072827121808270809392838073a372907280728271327073402140927473418270427071407130) = box26369_7_gram53_run32 :=
  run_from_eq row26369Orientation.signs 32 14 0xa983a953a382a8328271a95121809130a387908791a5a395a1958093a982a18290728271a821218082709130a19580939283a9829072827121808270809392838073a372907280728271327073402140927473418270427071407130 box26369_7_gram53_run0_eq (box26369_7_gram53_run32_eq)

def box26369_7_gram53 : Tree 12 := .close 46 0xa983a953a382a8328271a95121809130a387908791a5a395a1958093a982a18290728271a821218082709130a19580939283a9829072827121808270809392838073a372907280728271327073402140927473418270427071407130
private theorem box26369_7_gram53_checked : box26369_7_gram53.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram52_left = true :=
  Tree.checkToFrom_close_eq box26369_7_gram53_run (by decide +kernel)

private def box26369_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_7_gram52_right.bind (run row26369Orientation.signs 17 0xa293a953a387a832a387a395a982a87282712130a372827032707340714071307320))).map Grid.toRows)
private def box26369_7_gram54_run0 : Option (Grid 12) := box26369_7_gram54_run0Rows.map Grid.ofRows
private theorem box26369_7_gram54_run0_eq : (box26369_7_gram52_right.bind (run row26369Orientation.signs 17 0xa293a953a387a832a387a395a982a87282712130a372827032707340714071307320)) = box26369_7_gram54_run0 := by decide +kernel

private theorem box26369_7_gram54_run : box26369_7_gram52_right.bind (run row26369Orientation.signs 17 0xa293a953a387a832a387a395a982a87282712130a372827032707340714071307320) = box26369_7_gram54_run0 :=
  box26369_7_gram54_run0_eq

def box26369_7_gram54 : Tree 12 := .close 17 0xa293a953a387a832a387a395a982a87282712130a372827032707340714071307320
private theorem box26369_7_gram54_checked : box26369_7_gram54.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram52_right = true :=
  Tree.checkToFrom_close_eq box26369_7_gram54_run (by decide +kernel)

def box26369_7_gram52 : Tree 12 := .split 0 0x0 0 7 (183543774278826) box26369_7_gram53 box26369_7_gram54
private theorem box26369_7_gram52_checked : box26369_7_gram52.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram44_right = true :=
  Tree.checkToFrom_split_eq box26369_7_gram52_run box26369_7_gram52_left_eq box26369_7_gram52_right_eq box26369_7_gram53_checked box26369_7_gram54_checked

def box26369_7_gram44 : Tree 12 := .split 2 0x80727320 4 7 (-67545793703079) box26369_7_gram45 box26369_7_gram52
private theorem box26369_7_gram44_checked : box26369_7_gram44.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram34_right = true :=
  Tree.checkToFrom_split_eq box26369_7_gram44_run box26369_7_gram44_left_eq box26369_7_gram44_right_eq box26369_7_gram45_checked box26369_7_gram52_checked

def box26369_7_gram34 : Tree 12 := .split 0 0x0 0 7 (160344178163677) box26369_7_gram35 box26369_7_gram44
private theorem box26369_7_gram34_checked : box26369_7_gram34.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box26369_7_gram34_run box26369_7_gram34_left_eq box26369_7_gram34_right_eq box26369_7_gram35_checked box26369_7_gram44_checked

def box26369_7_gram18 : Tree 12 := .split 0 0x0 4 7 (-113944985933378) box26369_7_gram19 box26369_7_gram34
private theorem box26369_7_gram18_checked : box26369_7_gram18.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box26369_7_gram18_run box26369_7_gram18_left_eq box26369_7_gram18_right_eq box26369_7_gram19_checked box26369_7_gram34_checked

def box26369_7_gram0 : Tree 12 := .split 7 0x42312160549391539043a8b26031 0 7 (113944985933378) box26369_7_gram1 box26369_7_gram18
private theorem box26369_7_gram0_checked : box26369_7_gram0.checkToFrom row26369Orientation.signs (fun _ => false) box26369_7_start = true :=
  Tree.checkToFrom_split_eq box26369_7_gram0_run box26369_7_gram0_left_eq box26369_7_gram0_right_eq box26369_7_gram1_checked box26369_7_gram18_checked

def box26369_7 : CoherenceTree 12 := .box box26369_7_gram0

theorem box26369_7_checked : box26369_7.withAngles row26369Pattern row26369Orientation.signs row26369Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26369Pattern) (s := row26369Orientation.signs) (cuts := row26369Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box26369_7_gram0)
    box26369_7_start_eq box26369_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
