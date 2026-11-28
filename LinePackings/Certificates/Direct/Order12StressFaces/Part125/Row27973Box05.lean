module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27973 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27973_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27973Pattern row27973Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27973_5_start : Option (Grid 12) := box27973_5_startRows.map Grid.ofRows
private theorem box27973_5_start_eq : (some (angleStart row27973Pattern row27973Cuts (206004498580110, 206373934487043))) = box27973_5_start := by decide +kernel

private def box27973_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_5_start.bind (run row27973Orientation.signs 7 0x3210213032105263604221303210))).map Grid.toRows)
private def box27973_5_gram0_run0 : Option (Grid 12) := box27973_5_gram0_run0Rows.map Grid.ofRows
private theorem box27973_5_gram0_run0_eq : (box27973_5_start.bind (run row27973Orientation.signs 7 0x3210213032105263604221303210)) = box27973_5_gram0_run0 := by decide +kernel

private theorem box27973_5_gram0_run : box27973_5_start.bind (run row27973Orientation.signs 7 0x3210213032105263604221303210) = box27973_5_gram0_run0 :=
  box27973_5_gram0_run0_eq

private def box27973_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_5_gram0_run0 0 0 1 9 (115294288355272) false).map Grid.toRows)
private def box27973_5_gram0_left : Option (Grid 12) := box27973_5_gram0_leftRows.map Grid.ofRows
private theorem box27973_5_gram0_left_eq : splitChild? row27973Orientation.signs box27973_5_gram0_run0 0 0 1 9 (115294288355272) false = box27973_5_gram0_left := by decide +kernel

private def box27973_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_5_gram0_run0 0 0 1 9 (115294288355272) true).map Grid.toRows)
private def box27973_5_gram0_right : Option (Grid 12) := box27973_5_gram0_rightRows.map Grid.ofRows
private theorem box27973_5_gram0_right_eq : splitChild? row27973Orientation.signs box27973_5_gram0_run0 0 0 1 9 (115294288355272) true = box27973_5_gram0_right := by decide +kernel

private def box27973_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_5_gram0_left.bind (run row27973Orientation.signs 1 0x9541))).map Grid.toRows)
private def box27973_5_gram1_run0 : Option (Grid 12) := box27973_5_gram1_run0Rows.map Grid.ofRows
private theorem box27973_5_gram1_run0_eq : (box27973_5_gram0_left.bind (run row27973Orientation.signs 1 0x9541)) = box27973_5_gram1_run0 := by decide +kernel

private theorem box27973_5_gram1_run : box27973_5_gram0_left.bind (run row27973Orientation.signs 1 0x9541) = box27973_5_gram1_run0 :=
  box27973_5_gram1_run0_eq

private def box27973_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_5_gram1_run0 0 0 5 9 (-101962436781092) false).map Grid.toRows)
private def box27973_5_gram1_left : Option (Grid 12) := box27973_5_gram1_leftRows.map Grid.ofRows
private theorem box27973_5_gram1_left_eq : splitChild? row27973Orientation.signs box27973_5_gram1_run0 0 0 5 9 (-101962436781092) false = box27973_5_gram1_left := by decide +kernel

private def box27973_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_5_gram1_run0 0 0 5 9 (-101962436781092) true).map Grid.toRows)
private def box27973_5_gram1_right : Option (Grid 12) := box27973_5_gram1_rightRows.map Grid.ofRows
private theorem box27973_5_gram1_right_eq : splitChild? row27973Orientation.signs box27973_5_gram1_run0 0 0 5 9 (-101962436781092) true = box27973_5_gram1_right := by decide +kernel

private def box27973_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_5_gram1_left.bind (run row27973Orientation.signs 8 0x51424251213032102154529692409465))).map Grid.toRows)
private def box27973_5_gram2_run0 : Option (Grid 12) := box27973_5_gram2_run0Rows.map Grid.ofRows
private theorem box27973_5_gram2_run0_eq : (box27973_5_gram1_left.bind (run row27973Orientation.signs 8 0x51424251213032102154529692409465)) = box27973_5_gram2_run0 := by decide +kernel

private theorem box27973_5_gram2_run : box27973_5_gram1_left.bind (run row27973Orientation.signs 8 0x51424251213032102154529692409465) = box27973_5_gram2_run0 :=
  box27973_5_gram2_run0_eq

def box27973_5_gram2 : Tree 12 := .close 8 0x51424251213032102154529692409465
private theorem box27973_5_gram2_checked : box27973_5_gram2.checkToFrom row27973Orientation.signs (fun _ => false) box27973_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box27973_5_gram2_run (by decide +kernel)

private def box27973_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_5_gram1_right.bind (run row27973Orientation.signs 1 0xb695))).map Grid.toRows)
private def box27973_5_gram3_run0 : Option (Grid 12) := box27973_5_gram3_run0Rows.map Grid.ofRows
private theorem box27973_5_gram3_run0_eq : (box27973_5_gram1_right.bind (run row27973Orientation.signs 1 0xb695)) = box27973_5_gram3_run0 := by decide +kernel

private theorem box27973_5_gram3_run : box27973_5_gram1_right.bind (run row27973Orientation.signs 1 0xb695) = box27973_5_gram3_run0 :=
  box27973_5_gram3_run0_eq

private def box27973_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_5_gram3_run0 0 0 1 9 (69907557819072) false).map Grid.toRows)
private def box27973_5_gram3_left : Option (Grid 12) := box27973_5_gram3_leftRows.map Grid.ofRows
private theorem box27973_5_gram3_left_eq : splitChild? row27973Orientation.signs box27973_5_gram3_run0 0 0 1 9 (69907557819072) false = box27973_5_gram3_left := by decide +kernel

private def box27973_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_5_gram3_run0 0 0 1 9 (69907557819072) true).map Grid.toRows)
private def box27973_5_gram3_right : Option (Grid 12) := box27973_5_gram3_rightRows.map Grid.ofRows
private theorem box27973_5_gram3_right_eq : splitChild? row27973Orientation.signs box27973_5_gram3_run0 0 0 1 9 (69907557819072) true = box27973_5_gram3_right := by decide +kernel

private def box27973_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_5_gram3_left.bind (run row27973Orientation.signs 16 0x80636042409194519031803186b963b9b39894a78193918398b1809198319731))).map Grid.toRows)
private def box27973_5_gram4_run0 : Option (Grid 12) := box27973_5_gram4_run0Rows.map Grid.ofRows
private theorem box27973_5_gram4_run0_eq : (box27973_5_gram3_left.bind (run row27973Orientation.signs 16 0x80636042409194519031803186b963b9b39894a78193918398b1809198319731)) = box27973_5_gram4_run0 := by decide +kernel

private theorem box27973_5_gram4_run : box27973_5_gram3_left.bind (run row27973Orientation.signs 16 0x80636042409194519031803186b963b9b39894a78193918398b1809198319731) = box27973_5_gram4_run0 :=
  box27973_5_gram4_run0_eq

def box27973_5_gram4 : Tree 12 := .close 16 0x80636042409194519031803186b963b9b39894a78193918398b1809198319731
private theorem box27973_5_gram4_checked : box27973_5_gram4.checkToFrom row27973Orientation.signs (fun _ => false) box27973_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box27973_5_gram4_run (by decide +kernel)

private theorem box27973_5_gram5_run : box27973_5_gram3_right.bind (run row27973Orientation.signs 0 0x0) = box27973_5_gram3_right :=
  run_from_zero row27973Orientation.signs 0 box27973_5_gram3_right

private def box27973_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_5_gram3_right 0 0 5 9 (-61013272433535) false).map Grid.toRows)
private def box27973_5_gram5_left : Option (Grid 12) := box27973_5_gram5_leftRows.map Grid.ofRows
private theorem box27973_5_gram5_left_eq : splitChild? row27973Orientation.signs box27973_5_gram3_right 0 0 5 9 (-61013272433535) false = box27973_5_gram5_left := by decide +kernel

private def box27973_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_5_gram3_right 0 0 5 9 (-61013272433535) true).map Grid.toRows)
private def box27973_5_gram5_right : Option (Grid 12) := box27973_5_gram5_rightRows.map Grid.ofRows
private theorem box27973_5_gram5_right_eq : splitChild? row27973Orientation.signs box27973_5_gram3_right 0 0 5 9 (-61013272433535) true = box27973_5_gram5_right := by decide +kernel

private theorem box27973_5_gram6_run : box27973_5_gram5_left.bind (run row27973Orientation.signs 0 0x0) = box27973_5_gram5_left :=
  run_from_zero row27973Orientation.signs 0 box27973_5_gram5_left

private def box27973_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_5_gram5_left 0 0 1 9 (92600923087172) false).map Grid.toRows)
private def box27973_5_gram6_left : Option (Grid 12) := box27973_5_gram6_leftRows.map Grid.ofRows
private theorem box27973_5_gram6_left_eq : splitChild? row27973Orientation.signs box27973_5_gram5_left 0 0 1 9 (92600923087172) false = box27973_5_gram6_left := by decide +kernel

private def box27973_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_5_gram5_left 0 0 1 9 (92600923087172) true).map Grid.toRows)
private def box27973_5_gram6_right : Option (Grid 12) := box27973_5_gram6_rightRows.map Grid.ofRows
private theorem box27973_5_gram6_right_eq : splitChild? row27973Orientation.signs box27973_5_gram5_left 0 0 1 9 (92600923087172) true = box27973_5_gram6_right := by decide +kernel

private def box27973_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_5_gram6_left.bind (run row27973Orientation.signs 31 0x514242515240213032105296509621549260213060b950b95296b09660836042b091b08180319240324086b9819398b14391809150914091945198319031))).map Grid.toRows)
private def box27973_5_gram7_run0 : Option (Grid 12) := box27973_5_gram7_run0Rows.map Grid.ofRows
private theorem box27973_5_gram7_run0_eq : (box27973_5_gram6_left.bind (run row27973Orientation.signs 31 0x514242515240213032105296509621549260213060b950b95296b09660836042b091b08180319240324086b9819398b14391809150914091945198319031)) = box27973_5_gram7_run0 := by decide +kernel

private theorem box27973_5_gram7_run : box27973_5_gram6_left.bind (run row27973Orientation.signs 31 0x514242515240213032105296509621549260213060b950b95296b09660836042b091b08180319240324086b9819398b14391809150914091945198319031) = box27973_5_gram7_run0 :=
  box27973_5_gram7_run0_eq

def box27973_5_gram7 : Tree 12 := .close 31 0x514242515240213032105296509621549260213060b950b95296b09660836042b091b08180319240324086b9819398b14391809150914091945198319031
private theorem box27973_5_gram7_checked : box27973_5_gram7.checkToFrom row27973Orientation.signs (fun _ => false) box27973_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box27973_5_gram7_run (by decide +kernel)

private def box27973_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_5_gram6_right.bind (run row27973Orientation.signs 22 0x5142425121303210529692652154524343529240324021305296409194609240324060434391409194519031))).map Grid.toRows)
private def box27973_5_gram8_run0 : Option (Grid 12) := box27973_5_gram8_run0Rows.map Grid.ofRows
private theorem box27973_5_gram8_run0_eq : (box27973_5_gram6_right.bind (run row27973Orientation.signs 22 0x5142425121303210529692652154524343529240324021305296409194609240324060434391409194519031)) = box27973_5_gram8_run0 := by decide +kernel

private theorem box27973_5_gram8_run : box27973_5_gram6_right.bind (run row27973Orientation.signs 22 0x5142425121303210529692652154524343529240324021305296409194609240324060434391409194519031) = box27973_5_gram8_run0 :=
  box27973_5_gram8_run0_eq

def box27973_5_gram8 : Tree 12 := .close 22 0x5142425121303210529692652154524343529240324021305296409194609240324060434391409194519031
private theorem box27973_5_gram8_checked : box27973_5_gram8.checkToFrom row27973Orientation.signs (fun _ => false) box27973_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box27973_5_gram8_run (by decide +kernel)

def box27973_5_gram6 : Tree 12 := .split 0 0x0 1 9 (92600923087172) box27973_5_gram7 box27973_5_gram8
private theorem box27973_5_gram6_checked : box27973_5_gram6.checkToFrom row27973Orientation.signs (fun _ => false) box27973_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box27973_5_gram6_run box27973_5_gram6_left_eq box27973_5_gram6_right_eq box27973_5_gram7_checked box27973_5_gram8_checked

private def box27973_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_5_gram5_right.bind (run row27973Orientation.signs 2 0xb596b695))).map Grid.toRows)
private def box27973_5_gram9_run0 : Option (Grid 12) := box27973_5_gram9_run0Rows.map Grid.ofRows
private theorem box27973_5_gram9_run0_eq : (box27973_5_gram5_right.bind (run row27973Orientation.signs 2 0xb596b695)) = box27973_5_gram9_run0 := by decide +kernel

private theorem box27973_5_gram9_run : box27973_5_gram5_right.bind (run row27973Orientation.signs 2 0xb596b695) = box27973_5_gram9_run0 :=
  box27973_5_gram9_run0_eq

def box27973_5_gram9 : Tree 12 := .close 2 0xb596b695
private theorem box27973_5_gram9_checked : box27973_5_gram9.checkToFrom row27973Orientation.signs (fun _ => false) box27973_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box27973_5_gram9_run (by decide +kernel)

def box27973_5_gram5 : Tree 12 := .split 0 0x0 5 9 (-61013272433535) box27973_5_gram6 box27973_5_gram9
private theorem box27973_5_gram5_checked : box27973_5_gram5.checkToFrom row27973Orientation.signs (fun _ => false) box27973_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box27973_5_gram5_run box27973_5_gram5_left_eq box27973_5_gram5_right_eq box27973_5_gram6_checked box27973_5_gram9_checked

def box27973_5_gram3 : Tree 12 := .split 1 0xb695 1 9 (69907557819072) box27973_5_gram4 box27973_5_gram5
private theorem box27973_5_gram3_checked : box27973_5_gram3.checkToFrom row27973Orientation.signs (fun _ => false) box27973_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27973_5_gram3_run box27973_5_gram3_left_eq box27973_5_gram3_right_eq box27973_5_gram4_checked box27973_5_gram5_checked

def box27973_5_gram1 : Tree 12 := .split 1 0x9541 5 9 (-101962436781092) box27973_5_gram2 box27973_5_gram3
private theorem box27973_5_gram1_checked : box27973_5_gram1.checkToFrom row27973Orientation.signs (fun _ => false) box27973_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27973_5_gram1_run box27973_5_gram1_left_eq box27973_5_gram1_right_eq box27973_5_gram2_checked box27973_5_gram3_checked

private def box27973_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_5_gram0_right.bind (run row27973Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box27973_5_gram10_run0 : Option (Grid 12) := box27973_5_gram10_run0Rows.map Grid.ofRows
private theorem box27973_5_gram10_run0_eq : (box27973_5_gram0_right.bind (run row27973Orientation.signs 1 0x98b1)) = box27973_5_gram10_run0 := by decide +kernel

private theorem box27973_5_gram10_run : box27973_5_gram0_right.bind (run row27973Orientation.signs 1 0x98b1) = box27973_5_gram10_run0 :=
  box27973_5_gram10_run0_eq

private def box27973_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_5_gram10_run0 0 0 5 9 (-69431517553536) false).map Grid.toRows)
private def box27973_5_gram10_left : Option (Grid 12) := box27973_5_gram10_leftRows.map Grid.ofRows
private theorem box27973_5_gram10_left_eq : splitChild? row27973Orientation.signs box27973_5_gram10_run0 0 0 5 9 (-69431517553536) false = box27973_5_gram10_left := by decide +kernel

private def box27973_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_5_gram10_run0 0 0 5 9 (-69431517553536) true).map Grid.toRows)
private def box27973_5_gram10_right : Option (Grid 12) := box27973_5_gram10_rightRows.map Grid.ofRows
private theorem box27973_5_gram10_right_eq : splitChild? row27973Orientation.signs box27973_5_gram10_run0 0 0 5 9 (-69431517553536) true = box27973_5_gram10_right := by decide +kernel

private def box27973_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_5_gram10_left.bind (run row27973Orientation.signs 7 0x506252969240b695957194519153))).map Grid.toRows)
private def box27973_5_gram11_run0 : Option (Grid 12) := box27973_5_gram11_run0Rows.map Grid.ofRows
private theorem box27973_5_gram11_run0_eq : (box27973_5_gram10_left.bind (run row27973Orientation.signs 7 0x506252969240b695957194519153)) = box27973_5_gram11_run0 := by decide +kernel

private theorem box27973_5_gram11_run : box27973_5_gram10_left.bind (run row27973Orientation.signs 7 0x506252969240b695957194519153) = box27973_5_gram11_run0 :=
  box27973_5_gram11_run0_eq

private def box27973_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_5_gram11_run0 0 0 1 9 (144234848416853) false).map Grid.toRows)
private def box27973_5_gram11_left : Option (Grid 12) := box27973_5_gram11_leftRows.map Grid.ofRows
private theorem box27973_5_gram11_left_eq : splitChild? row27973Orientation.signs box27973_5_gram11_run0 0 0 1 9 (144234848416853) false = box27973_5_gram11_left := by decide +kernel

private def box27973_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_5_gram11_run0 0 0 1 9 (144234848416853) true).map Grid.toRows)
private def box27973_5_gram11_right : Option (Grid 12) := box27973_5_gram11_rightRows.map Grid.ofRows
private theorem box27973_5_gram11_right_eq : splitChild? row27973Orientation.signs box27973_5_gram11_run0 0 0 1 9 (144234848416853) true = box27973_5_gram11_right := by decide +kernel

private def box27973_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_5_gram11_left.bind (run row27973Orientation.signs 13 0x60516150613060b95096b06560434391b0915091945195419031))).map Grid.toRows)
private def box27973_5_gram12_run0 : Option (Grid 12) := box27973_5_gram12_run0Rows.map Grid.ofRows
private theorem box27973_5_gram12_run0_eq : (box27973_5_gram11_left.bind (run row27973Orientation.signs 13 0x60516150613060b95096b06560434391b0915091945195419031)) = box27973_5_gram12_run0 := by decide +kernel

private theorem box27973_5_gram12_run : box27973_5_gram11_left.bind (run row27973Orientation.signs 13 0x60516150613060b95096b06560434391b0915091945195419031) = box27973_5_gram12_run0 :=
  box27973_5_gram12_run0_eq

def box27973_5_gram12 : Tree 12 := .close 13 0x60516150613060b95096b06560434391b0915091945195419031
private theorem box27973_5_gram12_checked : box27973_5_gram12.checkToFrom row27973Orientation.signs (fun _ => false) box27973_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box27973_5_gram12_run (by decide +kernel)

private def box27973_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_5_gram11_right.bind (run row27973Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27973_5_gram13_run0 : Option (Grid 12) := box27973_5_gram13_run0Rows.map Grid.ofRows
private theorem box27973_5_gram13_run0_eq : (box27973_5_gram11_right.bind (run row27973Orientation.signs 1 0x9051)) = box27973_5_gram13_run0 := by decide +kernel

private theorem box27973_5_gram13_run : box27973_5_gram11_right.bind (run row27973Orientation.signs 1 0x9051) = box27973_5_gram13_run0 :=
  box27973_5_gram13_run0_eq

def box27973_5_gram13 : Tree 12 := .close 1 0x9051
private theorem box27973_5_gram13_checked : box27973_5_gram13.checkToFrom row27973Orientation.signs (fun _ => false) box27973_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box27973_5_gram13_run (by decide +kernel)

def box27973_5_gram11 : Tree 12 := .split 7 0x506252969240b695957194519153 1 9 (144234848416853) box27973_5_gram12 box27973_5_gram13
private theorem box27973_5_gram11_checked : box27973_5_gram11.checkToFrom row27973Orientation.signs (fun _ => false) box27973_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box27973_5_gram11_run box27973_5_gram11_left_eq box27973_5_gram11_right_eq box27973_5_gram12_checked box27973_5_gram13_checked

private def box27973_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_5_gram10_right.bind (run row27973Orientation.signs 32 0x1063604240616451613063b960836042806140616130631064b5b495b3956195608386b1b461806194314360613063b995b6b695b395619560838061613063b995b6b695b39586b1603163b995b6b695b3956195b365915395b6b69586b995b6b695))).map Grid.toRows)
private def box27973_5_gram14_run0 : Option (Grid 12) := box27973_5_gram14_run0Rows.map Grid.ofRows
private theorem box27973_5_gram14_run0_eq : (box27973_5_gram10_right.bind (run row27973Orientation.signs 32 0x1063604240616451613063b960836042806140616130631064b5b495b3956195608386b1b461806194314360613063b995b6b695b395619560838061613063b995b6b695b39586b1603163b995b6b695b3956195b365915395b6b69586b995b6b695)) = box27973_5_gram14_run0 := by decide +kernel

private def box27973_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_5_gram14_run0.bind (run row27973Orientation.signs 17 0x1063604240616451613063b960836042806140616130631064b5b495b39561956083))).map Grid.toRows)
private def box27973_5_gram14_run32 : Option (Grid 12) := box27973_5_gram14_run32Rows.map Grid.ofRows
private theorem box27973_5_gram14_run32_eq : (box27973_5_gram14_run0.bind (run row27973Orientation.signs 17 0x1063604240616451613063b960836042806140616130631064b5b495b39561956083)) = box27973_5_gram14_run32 := by decide +kernel

private theorem box27973_5_gram14_run : box27973_5_gram10_right.bind (run row27973Orientation.signs 49 0x1063604240616451613063b960836042806140616130631064b5b495b3956195608386b1b461806194314360613063b995b6b695b395619560838061613063b995b6b695b39586b1603163b995b6b695b3956195b365915395b6b69586b995b6b695) = box27973_5_gram14_run32 :=
  run_from_eq row27973Orientation.signs 32 17 0x1063604240616451613063b960836042806140616130631064b5b495b3956195608386b1b461806194314360613063b995b6b695b395619560838061613063b995b6b695b39586b1603163b995b6b695b3956195b365915395b6b69586b995b6b695 box27973_5_gram14_run0_eq (box27973_5_gram14_run32_eq)

def box27973_5_gram14 : Tree 12 := .close 49 0x1063604240616451613063b960836042806140616130631064b5b495b3956195608386b1b461806194314360613063b995b6b695b395619560838061613063b995b6b695b39586b1603163b995b6b695b3956195b365915395b6b69586b995b6b695
private theorem box27973_5_gram14_checked : box27973_5_gram14.checkToFrom row27973Orientation.signs (fun _ => false) box27973_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box27973_5_gram14_run (by decide +kernel)

def box27973_5_gram10 : Tree 12 := .split 1 0x98b1 5 9 (-69431517553536) box27973_5_gram11 box27973_5_gram14
private theorem box27973_5_gram10_checked : box27973_5_gram10.checkToFrom row27973Orientation.signs (fun _ => false) box27973_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27973_5_gram10_run box27973_5_gram10_left_eq box27973_5_gram10_right_eq box27973_5_gram11_checked box27973_5_gram14_checked

def box27973_5_gram0 : Tree 12 := .split 7 0x3210213032105263604221303210 1 9 (115294288355272) box27973_5_gram1 box27973_5_gram10
private theorem box27973_5_gram0_checked : box27973_5_gram0.checkToFrom row27973Orientation.signs (fun _ => false) box27973_5_start = true :=
  Tree.checkToFrom_split_eq box27973_5_gram0_run box27973_5_gram0_left_eq box27973_5_gram0_right_eq box27973_5_gram1_checked box27973_5_gram10_checked

def box27973_5 : CoherenceTree 12 := .box box27973_5_gram0

theorem box27973_5_checked : box27973_5.withAngles row27973Pattern row27973Orientation.signs row27973Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27973Pattern) (s := row27973Orientation.signs) (cuts := row27973Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27973_5_gram0)
    box27973_5_start_eq box27973_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
