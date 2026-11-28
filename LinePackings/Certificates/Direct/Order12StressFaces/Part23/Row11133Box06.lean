module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11133 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11133_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11133Pattern row11133Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box11133_6_start : Option (Grid 12) := box11133_6_startRows.map Grid.ofRows
private theorem box11133_6_start_eq : (some (angleStart row11133Pattern row11133Cuts (206004498580110, 206373934487043))) = box11133_6_start := by decide +kernel

private def box11133_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_start.bind (run row11133Orientation.signs 7 0xb2a5a2b5b2a5a2b5b2a5a2b595a7))).map Grid.toRows)
private def box11133_6_gram0_run0 : Option (Grid 12) := box11133_6_gram0_run0Rows.map Grid.ofRows
private theorem box11133_6_gram0_run0_eq : (box11133_6_start.bind (run row11133Orientation.signs 7 0xb2a5a2b5b2a5a2b5b2a5a2b595a7)) = box11133_6_gram0_run0 := by decide +kernel

private theorem box11133_6_gram0_run : box11133_6_start.bind (run row11133Orientation.signs 7 0xb2a5a2b5b2a5a2b5b2a5a2b595a7) = box11133_6_gram0_run0 :=
  box11133_6_gram0_run0_eq

private def box11133_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram0_run0 0 0 3 6 (113219021286510) false).map Grid.toRows)
private def box11133_6_gram0_left : Option (Grid 12) := box11133_6_gram0_leftRows.map Grid.ofRows
private theorem box11133_6_gram0_left_eq : splitChild? row11133Orientation.signs box11133_6_gram0_run0 0 0 3 6 (113219021286510) false = box11133_6_gram0_left := by decide +kernel

private def box11133_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram0_run0 0 0 3 6 (113219021286510) true).map Grid.toRows)
private def box11133_6_gram0_right : Option (Grid 12) := box11133_6_gram0_rightRows.map Grid.ofRows
private theorem box11133_6_gram0_right_eq : splitChild? row11133Orientation.signs box11133_6_gram0_run0 0 0 3 6 (113219021286510) true = box11133_6_gram0_right := by decide +kernel

private theorem box11133_6_gram1_run : box11133_6_gram0_left.bind (run row11133Orientation.signs 0 0x0) = box11133_6_gram0_left :=
  run_from_zero row11133Orientation.signs 0 box11133_6_gram0_left

private def box11133_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram0_left 0 0 3 4 (101688156262597) false).map Grid.toRows)
private def box11133_6_gram1_left : Option (Grid 12) := box11133_6_gram1_leftRows.map Grid.ofRows
private theorem box11133_6_gram1_left_eq : splitChild? row11133Orientation.signs box11133_6_gram0_left 0 0 3 4 (101688156262597) false = box11133_6_gram1_left := by decide +kernel

private def box11133_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram0_left 0 0 3 4 (101688156262597) true).map Grid.toRows)
private def box11133_6_gram1_right : Option (Grid 12) := box11133_6_gram1_rightRows.map Grid.ofRows
private theorem box11133_6_gram1_right_eq : splitChild? row11133Orientation.signs box11133_6_gram0_left 0 0 3 4 (101688156262597) true = box11133_6_gram1_right := by decide +kernel

private def box11133_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram1_left.bind (run row11133Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11133_6_gram2_run0 : Option (Grid 12) := box11133_6_gram2_run0Rows.map Grid.ofRows
private theorem box11133_6_gram2_run0_eq : (box11133_6_gram1_left.bind (run row11133Orientation.signs 1 0x3210)) = box11133_6_gram2_run0 := by decide +kernel

private theorem box11133_6_gram2_run : box11133_6_gram1_left.bind (run row11133Orientation.signs 1 0x3210) = box11133_6_gram2_run0 :=
  box11133_6_gram2_run0_eq

private def box11133_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram2_run0 0 0 3 6 (66641564686244) false).map Grid.toRows)
private def box11133_6_gram2_left : Option (Grid 12) := box11133_6_gram2_leftRows.map Grid.ofRows
private theorem box11133_6_gram2_left_eq : splitChild? row11133Orientation.signs box11133_6_gram2_run0 0 0 3 6 (66641564686244) false = box11133_6_gram2_left := by decide +kernel

private def box11133_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram2_run0 0 0 3 6 (66641564686244) true).map Grid.toRows)
private def box11133_6_gram2_right : Option (Grid 12) := box11133_6_gram2_rightRows.map Grid.ofRows
private theorem box11133_6_gram2_right_eq : splitChild? row11133Orientation.signs box11133_6_gram2_run0 0 0 3 6 (66641564686244) true = box11133_6_gram2_right := by decide +kernel

private theorem box11133_6_gram3_run : box11133_6_gram2_left.bind (run row11133Orientation.signs 0 0x0) = box11133_6_gram2_left :=
  run_from_zero row11133Orientation.signs 0 box11133_6_gram2_left

private def box11133_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram2_left 0 0 3 4 (60876132174287) false).map Grid.toRows)
private def box11133_6_gram3_left : Option (Grid 12) := box11133_6_gram3_leftRows.map Grid.ofRows
private theorem box11133_6_gram3_left_eq : splitChild? row11133Orientation.signs box11133_6_gram2_left 0 0 3 4 (60876132174287) false = box11133_6_gram3_left := by decide +kernel

private def box11133_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram2_left 0 0 3 4 (60876132174287) true).map Grid.toRows)
private def box11133_6_gram3_right : Option (Grid 12) := box11133_6_gram3_rightRows.map Grid.ofRows
private theorem box11133_6_gram3_right_eq : splitChild? row11133Orientation.signs box11133_6_gram2_left 0 0 3 4 (60876132174287) true = box11133_6_gram3_right := by decide +kernel

private def box11133_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram3_left.bind (run row11133Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11133_6_gram4_run0 : Option (Grid 12) := box11133_6_gram4_run0Rows.map Grid.ofRows
private theorem box11133_6_gram4_run0_eq : (box11133_6_gram3_left.bind (run row11133Orientation.signs 2 0x32404031)) = box11133_6_gram4_run0 := by decide +kernel

private theorem box11133_6_gram4_run : box11133_6_gram3_left.bind (run row11133Orientation.signs 2 0x32404031) = box11133_6_gram4_run0 :=
  box11133_6_gram4_run0_eq

private def box11133_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram4_run0 0 0 3 6 (43352836386111) false).map Grid.toRows)
private def box11133_6_gram4_left : Option (Grid 12) := box11133_6_gram4_leftRows.map Grid.ofRows
private theorem box11133_6_gram4_left_eq : splitChild? row11133Orientation.signs box11133_6_gram4_run0 0 0 3 6 (43352836386111) false = box11133_6_gram4_left := by decide +kernel

private def box11133_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram4_run0 0 0 3 6 (43352836386111) true).map Grid.toRows)
private def box11133_6_gram4_right : Option (Grid 12) := box11133_6_gram4_rightRows.map Grid.ofRows
private theorem box11133_6_gram4_right_eq : splitChild? row11133Orientation.signs box11133_6_gram4_run0 0 0 3 6 (43352836386111) true = box11133_6_gram4_right := by decide +kernel

private def box11133_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram4_left.bind (run row11133Orientation.signs 24 0xb04343b2b4a2b0623210a2b5b2a542632163b643b243b652b3423210a2b542632163b24332602140b398936460326031))).map Grid.toRows)
private def box11133_6_gram5_run0 : Option (Grid 12) := box11133_6_gram5_run0Rows.map Grid.ofRows
private theorem box11133_6_gram5_run0_eq : (box11133_6_gram4_left.bind (run row11133Orientation.signs 24 0xb04343b2b4a2b0623210a2b5b2a542632163b643b243b652b3423210a2b542632163b24332602140b398936460326031)) = box11133_6_gram5_run0 := by decide +kernel

private theorem box11133_6_gram5_run : box11133_6_gram4_left.bind (run row11133Orientation.signs 24 0xb04343b2b4a2b0623210a2b5b2a542632163b643b243b652b3423210a2b542632163b24332602140b398936460326031) = box11133_6_gram5_run0 :=
  box11133_6_gram5_run0_eq

def box11133_6_gram5 : Tree 12 := .close 24 0xb04343b2b4a2b0623210a2b5b2a542632163b643b243b652b3423210a2b542632163b24332602140b398936460326031
private theorem box11133_6_gram5_checked : box11133_6_gram5.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box11133_6_gram5_run (by decide +kernel)

private def box11133_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram4_right.bind (run row11133Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11133_6_gram6_run0 : Option (Grid 12) := box11133_6_gram6_run0Rows.map Grid.ofRows
private theorem box11133_6_gram6_run0_eq : (box11133_6_gram4_right.bind (run row11133Orientation.signs 1 0x9364)) = box11133_6_gram6_run0 := by decide +kernel

private theorem box11133_6_gram6_run : box11133_6_gram4_right.bind (run row11133Orientation.signs 1 0x9364) = box11133_6_gram6_run0 :=
  box11133_6_gram6_run0_eq

private def box11133_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram6_run0 0 0 3 4 (40470120130132) false).map Grid.toRows)
private def box11133_6_gram6_left : Option (Grid 12) := box11133_6_gram6_leftRows.map Grid.ofRows
private theorem box11133_6_gram6_left_eq : splitChild? row11133Orientation.signs box11133_6_gram6_run0 0 0 3 4 (40470120130132) false = box11133_6_gram6_left := by decide +kernel

private def box11133_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram6_run0 0 0 3 4 (40470120130132) true).map Grid.toRows)
private def box11133_6_gram6_right : Option (Grid 12) := box11133_6_gram6_rightRows.map Grid.ofRows
private theorem box11133_6_gram6_right_eq : splitChild? row11133Orientation.signs box11133_6_gram6_run0 0 0 3 4 (40470120130132) true = box11133_6_gram6_right := by decide +kernel

private def box11133_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram6_left.bind (run row11133Orientation.signs 7 0x632032b4b38484936031b3989364))).map Grid.toRows)
private def box11133_6_gram7_run0 : Option (Grid 12) := box11133_6_gram7_run0Rows.map Grid.ofRows
private theorem box11133_6_gram7_run0_eq : (box11133_6_gram6_left.bind (run row11133Orientation.signs 7 0x632032b4b38484936031b3989364)) = box11133_6_gram7_run0 := by decide +kernel

private theorem box11133_6_gram7_run : box11133_6_gram6_left.bind (run row11133Orientation.signs 7 0x632032b4b38484936031b3989364) = box11133_6_gram7_run0 :=
  box11133_6_gram7_run0_eq

def box11133_6_gram7 : Tree 12 := .close 7 0x632032b4b38484936031b3989364
private theorem box11133_6_gram7_checked : box11133_6_gram7.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box11133_6_gram7_run (by decide +kernel)

private def box11133_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram6_right.bind (run row11133Orientation.signs 13 0xb38484b38493b483b34284903240b39893648493904390414031))).map Grid.toRows)
private def box11133_6_gram8_run0 : Option (Grid 12) := box11133_6_gram8_run0Rows.map Grid.ofRows
private theorem box11133_6_gram8_run0_eq : (box11133_6_gram6_right.bind (run row11133Orientation.signs 13 0xb38484b38493b483b34284903240b39893648493904390414031)) = box11133_6_gram8_run0 := by decide +kernel

private theorem box11133_6_gram8_run : box11133_6_gram6_right.bind (run row11133Orientation.signs 13 0xb38484b38493b483b34284903240b39893648493904390414031) = box11133_6_gram8_run0 :=
  box11133_6_gram8_run0_eq

def box11133_6_gram8 : Tree 12 := .close 13 0xb38484b38493b483b34284903240b39893648493904390414031
private theorem box11133_6_gram8_checked : box11133_6_gram8.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box11133_6_gram8_run (by decide +kernel)

def box11133_6_gram6 : Tree 12 := .split 1 0x9364 3 4 (40470120130132) box11133_6_gram7 box11133_6_gram8
private theorem box11133_6_gram6_checked : box11133_6_gram6.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box11133_6_gram6_run box11133_6_gram6_left_eq box11133_6_gram6_right_eq box11133_6_gram7_checked box11133_6_gram8_checked

def box11133_6_gram4 : Tree 12 := .split 2 0x32404031 3 6 (43352836386111) box11133_6_gram5 box11133_6_gram6
private theorem box11133_6_gram4_checked : box11133_6_gram4.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box11133_6_gram4_run box11133_6_gram4_left_eq box11133_6_gram4_right_eq box11133_6_gram5_checked box11133_6_gram6_checked

private def box11133_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram3_right.bind (run row11133Orientation.signs 9 0x9243213093b8b043b3423240a34290414031))).map Grid.toRows)
private def box11133_6_gram9_run0 : Option (Grid 12) := box11133_6_gram9_run0Rows.map Grid.ofRows
private theorem box11133_6_gram9_run0_eq : (box11133_6_gram3_right.bind (run row11133Orientation.signs 9 0x9243213093b8b043b3423240a34290414031)) = box11133_6_gram9_run0 := by decide +kernel

private theorem box11133_6_gram9_run : box11133_6_gram3_right.bind (run row11133Orientation.signs 9 0x9243213093b8b043b3423240a34290414031) = box11133_6_gram9_run0 :=
  box11133_6_gram9_run0_eq

private def box11133_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram9_run0 0 0 3 6 (43352836386111) false).map Grid.toRows)
private def box11133_6_gram9_left : Option (Grid 12) := box11133_6_gram9_leftRows.map Grid.ofRows
private theorem box11133_6_gram9_left_eq : splitChild? row11133Orientation.signs box11133_6_gram9_run0 0 0 3 6 (43352836386111) false = box11133_6_gram9_left := by decide +kernel

private def box11133_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram9_run0 0 0 3 6 (43352836386111) true).map Grid.toRows)
private def box11133_6_gram9_right : Option (Grid 12) := box11133_6_gram9_rightRows.map Grid.ofRows
private theorem box11133_6_gram9_right_eq : splitChild? row11133Orientation.signs box11133_6_gram9_run0 0 0 3 6 (43352836386111) true = box11133_6_gram9_right := by decide +kernel

private def box11133_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram9_left.bind (run row11133Orientation.signs 22 0x938686949384864384b084908493b043904393b8b07370639062b342b0426031b398b2a59364a27372636032))).map Grid.toRows)
private def box11133_6_gram10_run0 : Option (Grid 12) := box11133_6_gram10_run0Rows.map Grid.ofRows
private theorem box11133_6_gram10_run0_eq : (box11133_6_gram9_left.bind (run row11133Orientation.signs 22 0x938686949384864384b084908493b043904393b8b07370639062b342b0426031b398b2a59364a27372636032)) = box11133_6_gram10_run0 := by decide +kernel

private theorem box11133_6_gram10_run : box11133_6_gram9_left.bind (run row11133Orientation.signs 22 0x938686949384864384b084908493b043904393b8b07370639062b342b0426031b398b2a59364a27372636032) = box11133_6_gram10_run0 :=
  box11133_6_gram10_run0_eq

def box11133_6_gram10 : Tree 12 := .close 22 0x938686949384864384b084908493b043904393b8b07370639062b342b0426031b398b2a59364a27372636032
private theorem box11133_6_gram10_checked : box11133_6_gram10.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box11133_6_gram10_run (by decide +kernel)

private def box11133_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram9_right.bind (run row11133Orientation.signs 3 0x726370636031))).map Grid.toRows)
private def box11133_6_gram11_run0 : Option (Grid 12) := box11133_6_gram11_run0Rows.map Grid.ofRows
private theorem box11133_6_gram11_run0_eq : (box11133_6_gram9_right.bind (run row11133Orientation.signs 3 0x726370636031)) = box11133_6_gram11_run0 := by decide +kernel

private theorem box11133_6_gram11_run : box11133_6_gram9_right.bind (run row11133Orientation.signs 3 0x726370636031) = box11133_6_gram11_run0 :=
  box11133_6_gram11_run0_eq

private def box11133_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram11_run0 0 0 3 4 (81282144218442) false).map Grid.toRows)
private def box11133_6_gram11_left : Option (Grid 12) := box11133_6_gram11_leftRows.map Grid.ofRows
private theorem box11133_6_gram11_left_eq : splitChild? row11133Orientation.signs box11133_6_gram11_run0 0 0 3 4 (81282144218442) false = box11133_6_gram11_left := by decide +kernel

private def box11133_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram11_run0 0 0 3 4 (81282144218442) true).map Grid.toRows)
private def box11133_6_gram11_right : Option (Grid 12) := box11133_6_gram11_rightRows.map Grid.ofRows
private theorem box11133_6_gram11_right_eq : splitChild? row11133Orientation.signs box11133_6_gram11_run0 0 0 3 4 (81282144218442) true = box11133_6_gram11_right := by decide +kernel

private def box11133_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram11_left.bind (run row11133Orientation.signs 6 0xb398b943b3423240b3989364))).map Grid.toRows)
private def box11133_6_gram12_run0 : Option (Grid 12) := box11133_6_gram12_run0Rows.map Grid.ofRows
private theorem box11133_6_gram12_run0_eq : (box11133_6_gram11_left.bind (run row11133Orientation.signs 6 0xb398b943b3423240b3989364)) = box11133_6_gram12_run0 := by decide +kernel

private theorem box11133_6_gram12_run : box11133_6_gram11_left.bind (run row11133Orientation.signs 6 0xb398b943b3423240b3989364) = box11133_6_gram12_run0 :=
  box11133_6_gram12_run0_eq

def box11133_6_gram12 : Tree 12 := .close 6 0xb398b943b3423240b3989364
private theorem box11133_6_gram12_checked : box11133_6_gram12.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box11133_6_gram12_run (by decide +kernel)

private def box11133_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram11_right.bind (run row11133Orientation.signs 20 0xa2b3b253a2535362b3426532324053bab398b9a7936442635362b742a34274324231403132407430))).map Grid.toRows)
private def box11133_6_gram13_run0 : Option (Grid 12) := box11133_6_gram13_run0Rows.map Grid.ofRows
private theorem box11133_6_gram13_run0_eq : (box11133_6_gram11_right.bind (run row11133Orientation.signs 20 0xa2b3b253a2535362b3426532324053bab398b9a7936442635362b742a34274324231403132407430)) = box11133_6_gram13_run0 := by decide +kernel

private theorem box11133_6_gram13_run : box11133_6_gram11_right.bind (run row11133Orientation.signs 20 0xa2b3b253a2535362b3426532324053bab398b9a7936442635362b742a34274324231403132407430) = box11133_6_gram13_run0 :=
  box11133_6_gram13_run0_eq

def box11133_6_gram13 : Tree 12 := .close 20 0xa2b3b253a2535362b3426532324053bab398b9a7936442635362b742a34274324231403132407430
private theorem box11133_6_gram13_checked : box11133_6_gram13.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box11133_6_gram13_run (by decide +kernel)

def box11133_6_gram11 : Tree 12 := .split 3 0x726370636031 3 4 (81282144218442) box11133_6_gram12 box11133_6_gram13
private theorem box11133_6_gram11_checked : box11133_6_gram11.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box11133_6_gram11_run box11133_6_gram11_left_eq box11133_6_gram11_right_eq box11133_6_gram12_checked box11133_6_gram13_checked

def box11133_6_gram9 : Tree 12 := .split 9 0x9243213093b8b043b3423240a34290414031 3 6 (43352836386111) box11133_6_gram10 box11133_6_gram11
private theorem box11133_6_gram9_checked : box11133_6_gram9.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box11133_6_gram9_run box11133_6_gram9_left_eq box11133_6_gram9_right_eq box11133_6_gram10_checked box11133_6_gram11_checked

def box11133_6_gram3 : Tree 12 := .split 0 0x0 3 4 (60876132174287) box11133_6_gram4 box11133_6_gram9
private theorem box11133_6_gram3_checked : box11133_6_gram3.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box11133_6_gram3_run box11133_6_gram3_left_eq box11133_6_gram3_right_eq box11133_6_gram4_checked box11133_6_gram9_checked

private theorem box11133_6_gram14_run : box11133_6_gram2_right.bind (run row11133Orientation.signs 0 0x0) = box11133_6_gram2_right :=
  run_from_zero row11133Orientation.signs 0 box11133_6_gram2_right

private def box11133_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram2_right 0 0 3 4 (60876132174287) false).map Grid.toRows)
private def box11133_6_gram14_left : Option (Grid 12) := box11133_6_gram14_leftRows.map Grid.ofRows
private theorem box11133_6_gram14_left_eq : splitChild? row11133Orientation.signs box11133_6_gram2_right 0 0 3 4 (60876132174287) false = box11133_6_gram14_left := by decide +kernel

private def box11133_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram2_right 0 0 3 4 (60876132174287) true).map Grid.toRows)
private def box11133_6_gram14_right : Option (Grid 12) := box11133_6_gram14_rightRows.map Grid.ofRows
private theorem box11133_6_gram14_right_eq : splitChild? row11133Orientation.signs box11133_6_gram2_right 0 0 3 4 (60876132174287) true = box11133_6_gram14_right := by decide +kernel

private theorem box11133_6_gram15_run : box11133_6_gram14_left.bind (run row11133Orientation.signs 0 0x0) = box11133_6_gram14_left :=
  run_from_zero row11133Orientation.signs 0 box11133_6_gram14_left

private def box11133_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram14_left 0 0 3 6 (89930292986377) false).map Grid.toRows)
private def box11133_6_gram15_left : Option (Grid 12) := box11133_6_gram15_leftRows.map Grid.ofRows
private theorem box11133_6_gram15_left_eq : splitChild? row11133Orientation.signs box11133_6_gram14_left 0 0 3 6 (89930292986377) false = box11133_6_gram15_left := by decide +kernel

private def box11133_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram14_left 0 0 3 6 (89930292986377) true).map Grid.toRows)
private def box11133_6_gram15_right : Option (Grid 12) := box11133_6_gram15_rightRows.map Grid.ofRows
private theorem box11133_6_gram15_right_eq : splitChild? row11133Orientation.signs box11133_6_gram14_left 0 0 3 6 (89930292986377) true = box11133_6_gram15_right := by decide +kernel

private theorem box11133_6_gram16_run : box11133_6_gram15_left.bind (run row11133Orientation.signs 0 0x0) = box11133_6_gram15_left :=
  run_from_zero row11133Orientation.signs 0 box11133_6_gram15_left

private def box11133_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram15_left 0 0 3 4 (40470120130132) false).map Grid.toRows)
private def box11133_6_gram16_left : Option (Grid 12) := box11133_6_gram16_leftRows.map Grid.ofRows
private theorem box11133_6_gram16_left_eq : splitChild? row11133Orientation.signs box11133_6_gram15_left 0 0 3 4 (40470120130132) false = box11133_6_gram16_left := by decide +kernel

private def box11133_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram15_left 0 0 3 4 (40470120130132) true).map Grid.toRows)
private def box11133_6_gram16_right : Option (Grid 12) := box11133_6_gram16_rightRows.map Grid.ofRows
private theorem box11133_6_gram16_right_eq : splitChild? row11133Orientation.signs box11133_6_gram15_left 0 0 3 4 (40470120130132) true = box11133_6_gram16_right := by decide +kernel

private def box11133_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram16_left.bind (run row11133Orientation.signs 10 0xb2a5b342a2b5b2a5a2b58493b243324093644031))).map Grid.toRows)
private def box11133_6_gram17_run0 : Option (Grid 12) := box11133_6_gram17_run0Rows.map Grid.ofRows
private theorem box11133_6_gram17_run0_eq : (box11133_6_gram16_left.bind (run row11133Orientation.signs 10 0xb2a5b342a2b5b2a5a2b58493b243324093644031)) = box11133_6_gram17_run0 := by decide +kernel

private theorem box11133_6_gram17_run : box11133_6_gram16_left.bind (run row11133Orientation.signs 10 0xb2a5b342a2b5b2a5a2b58493b243324093644031) = box11133_6_gram17_run0 :=
  box11133_6_gram17_run0_eq

private def box11133_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram17_run0 0 0 3 6 (78285928836310) false).map Grid.toRows)
private def box11133_6_gram17_left : Option (Grid 12) := box11133_6_gram17_leftRows.map Grid.ofRows
private theorem box11133_6_gram17_left_eq : splitChild? row11133Orientation.signs box11133_6_gram17_run0 0 0 3 6 (78285928836310) false = box11133_6_gram17_left := by decide +kernel

private def box11133_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram17_run0 0 0 3 6 (78285928836310) true).map Grid.toRows)
private def box11133_6_gram17_right : Option (Grid 12) := box11133_6_gram17_rightRows.map Grid.ofRows
private theorem box11133_6_gram17_right_eq : splitChild? row11133Orientation.signs box11133_6_gram17_run0 0 0 3 6 (78285928836310) true = box11133_6_gram17_right := by decide +kernel

private def box11133_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram17_left.bind (run row11133Orientation.signs 12 0x32b4b3848493b4834263b3423260b3989364426360436031))).map Grid.toRows)
private def box11133_6_gram18_run0 : Option (Grid 12) := box11133_6_gram18_run0Rows.map Grid.ofRows
private theorem box11133_6_gram18_run0_eq : (box11133_6_gram17_left.bind (run row11133Orientation.signs 12 0x32b4b3848493b4834263b3423260b3989364426360436031)) = box11133_6_gram18_run0 := by decide +kernel

private theorem box11133_6_gram18_run : box11133_6_gram17_left.bind (run row11133Orientation.signs 12 0x32b4b3848493b4834263b3423260b3989364426360436031) = box11133_6_gram18_run0 :=
  box11133_6_gram18_run0_eq

def box11133_6_gram18 : Tree 12 := .close 12 0x32b4b3848493b4834263b3423260b3989364426360436031
private theorem box11133_6_gram18_checked : box11133_6_gram18.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box11133_6_gram18_run (by decide +kernel)

private def box11133_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram17_right.bind (run row11133Orientation.signs 7 0xb394b3848493b983b398b9439364))).map Grid.toRows)
private def box11133_6_gram19_run0 : Option (Grid 12) := box11133_6_gram19_run0Rows.map Grid.ofRows
private theorem box11133_6_gram19_run0_eq : (box11133_6_gram17_right.bind (run row11133Orientation.signs 7 0xb394b3848493b983b398b9439364)) = box11133_6_gram19_run0 := by decide +kernel

private theorem box11133_6_gram19_run : box11133_6_gram17_right.bind (run row11133Orientation.signs 7 0xb394b3848493b983b398b9439364) = box11133_6_gram19_run0 :=
  box11133_6_gram19_run0_eq

def box11133_6_gram19 : Tree 12 := .close 7 0xb394b3848493b983b398b9439364
private theorem box11133_6_gram19_checked : box11133_6_gram19.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box11133_6_gram19_run (by decide +kernel)

def box11133_6_gram17 : Tree 12 := .split 10 0xb2a5b342a2b5b2a5a2b58493b243324093644031 3 6 (78285928836310) box11133_6_gram18 box11133_6_gram19
private theorem box11133_6_gram17_checked : box11133_6_gram17.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box11133_6_gram17_run box11133_6_gram17_left_eq box11133_6_gram17_right_eq box11133_6_gram18_checked box11133_6_gram19_checked

private def box11133_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram16_right.bind (run row11133Orientation.signs 11 0xa3b2a342b398a2b54263b943b243b342324093644031))).map Grid.toRows)
private def box11133_6_gram20_run0 : Option (Grid 12) := box11133_6_gram20_run0Rows.map Grid.ofRows
private theorem box11133_6_gram20_run0_eq : (box11133_6_gram16_right.bind (run row11133Orientation.signs 11 0xa3b2a342b398a2b54263b943b243b342324093644031)) = box11133_6_gram20_run0 := by decide +kernel

private theorem box11133_6_gram20_run : box11133_6_gram16_right.bind (run row11133Orientation.signs 11 0xa3b2a342b398a2b54263b943b243b342324093644031) = box11133_6_gram20_run0 :=
  box11133_6_gram20_run0_eq

def box11133_6_gram20 : Tree 12 := .close 11 0xa3b2a342b398a2b54263b943b243b342324093644031
private theorem box11133_6_gram20_checked : box11133_6_gram20.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box11133_6_gram20_run (by decide +kernel)

def box11133_6_gram16 : Tree 12 := .split 0 0x0 3 4 (40470120130132) box11133_6_gram17 box11133_6_gram20
private theorem box11133_6_gram16_checked : box11133_6_gram16.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box11133_6_gram16_run box11133_6_gram16_left_eq box11133_6_gram16_right_eq box11133_6_gram17_checked box11133_6_gram20_checked

private theorem box11133_6_gram21_run : box11133_6_gram15_right.bind (run row11133Orientation.signs 0 0x0) = box11133_6_gram15_right :=
  run_from_zero row11133Orientation.signs 0 box11133_6_gram15_right

private def box11133_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram15_right 0 0 3 4 (40470120130132) false).map Grid.toRows)
private def box11133_6_gram21_left : Option (Grid 12) := box11133_6_gram21_leftRows.map Grid.ofRows
private theorem box11133_6_gram21_left_eq : splitChild? row11133Orientation.signs box11133_6_gram15_right 0 0 3 4 (40470120130132) false = box11133_6_gram21_left := by decide +kernel

private def box11133_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram15_right 0 0 3 4 (40470120130132) true).map Grid.toRows)
private def box11133_6_gram21_right : Option (Grid 12) := box11133_6_gram21_rightRows.map Grid.ofRows
private theorem box11133_6_gram21_right_eq : splitChild? row11133Orientation.signs box11133_6_gram15_right 0 0 3 4 (40470120130132) true = box11133_6_gram21_right := by decide +kernel

private def box11133_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram21_left.bind (run row11133Orientation.signs 27 0xb4323261213032bab398a376a2b5b2a5b943a643b243b342a34293b8b398a2b5b2a5b943b243b398a2b5b943b243b342324093644031))).map Grid.toRows)
private def box11133_6_gram22_run0 : Option (Grid 12) := box11133_6_gram22_run0Rows.map Grid.ofRows
private theorem box11133_6_gram22_run0_eq : (box11133_6_gram21_left.bind (run row11133Orientation.signs 27 0xb4323261213032bab398a376a2b5b2a5b943a643b243b342a34293b8b398a2b5b2a5b943b243b398a2b5b943b243b342324093644031)) = box11133_6_gram22_run0 := by decide +kernel

private theorem box11133_6_gram22_run : box11133_6_gram21_left.bind (run row11133Orientation.signs 27 0xb4323261213032bab398a376a2b5b2a5b943a643b243b342a34293b8b398a2b5b2a5b943b243b398a2b5b943b243b342324093644031) = box11133_6_gram22_run0 :=
  box11133_6_gram22_run0_eq

def box11133_6_gram22 : Tree 12 := .close 27 0xb4323261213032bab398a376a2b5b2a5b943a643b243b342a34293b8b398a2b5b2a5b943b243b398a2b5b943b243b342324093644031
private theorem box11133_6_gram22_checked : box11133_6_gram22.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box11133_6_gram22_run (by decide +kernel)

private def box11133_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram21_right.bind (run row11133Orientation.signs 7 0x724374a2a2b57263b24332404031))).map Grid.toRows)
private def box11133_6_gram23_run0 : Option (Grid 12) := box11133_6_gram23_run0Rows.map Grid.ofRows
private theorem box11133_6_gram23_run0_eq : (box11133_6_gram21_right.bind (run row11133Orientation.signs 7 0x724374a2a2b57263b24332404031)) = box11133_6_gram23_run0 := by decide +kernel

private theorem box11133_6_gram23_run : box11133_6_gram21_right.bind (run row11133Orientation.signs 7 0x724374a2a2b57263b24332404031) = box11133_6_gram23_run0 :=
  box11133_6_gram23_run0_eq

def box11133_6_gram23 : Tree 12 := .close 7 0x724374a2a2b57263b24332404031
private theorem box11133_6_gram23_checked : box11133_6_gram23.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box11133_6_gram23_run (by decide +kernel)

def box11133_6_gram21 : Tree 12 := .split 0 0x0 3 4 (40470120130132) box11133_6_gram22 box11133_6_gram23
private theorem box11133_6_gram21_checked : box11133_6_gram21.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box11133_6_gram21_run box11133_6_gram21_left_eq box11133_6_gram21_right_eq box11133_6_gram22_checked box11133_6_gram23_checked

def box11133_6_gram15 : Tree 12 := .split 0 0x0 3 6 (89930292986377) box11133_6_gram16 box11133_6_gram21
private theorem box11133_6_gram15_checked : box11133_6_gram15.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box11133_6_gram15_run box11133_6_gram15_left_eq box11133_6_gram15_right_eq box11133_6_gram16_checked box11133_6_gram21_checked

private def box11133_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram14_right.bind (run row11133Orientation.signs 6 0x324042639243324093644031))).map Grid.toRows)
private def box11133_6_gram24_run0 : Option (Grid 12) := box11133_6_gram24_run0Rows.map Grid.ofRows
private theorem box11133_6_gram24_run0_eq : (box11133_6_gram14_right.bind (run row11133Orientation.signs 6 0x324042639243324093644031)) = box11133_6_gram24_run0 := by decide +kernel

private theorem box11133_6_gram24_run : box11133_6_gram14_right.bind (run row11133Orientation.signs 6 0x324042639243324093644031) = box11133_6_gram24_run0 :=
  box11133_6_gram24_run0_eq

private def box11133_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram24_run0 0 0 3 6 (89922613692432) false).map Grid.toRows)
private def box11133_6_gram24_left : Option (Grid 12) := box11133_6_gram24_leftRows.map Grid.ofRows
private theorem box11133_6_gram24_left_eq : splitChild? row11133Orientation.signs box11133_6_gram24_run0 0 0 3 6 (89922613692432) false = box11133_6_gram24_left := by decide +kernel

private def box11133_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram24_run0 0 0 3 6 (89922613692432) true).map Grid.toRows)
private def box11133_6_gram24_right : Option (Grid 12) := box11133_6_gram24_rightRows.map Grid.ofRows
private theorem box11133_6_gram24_right_eq : splitChild? row11133Orientation.signs box11133_6_gram24_run0 0 0 3 6 (89922613692432) true = box11133_6_gram24_right := by decide +kernel

private def box11133_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram24_left.bind (run row11133Orientation.signs 25 0x32b532b4b253b24353725362653253bab398b9a793625362b742b342a3427432324074309264726342637063654353626031))).map Grid.toRows)
private def box11133_6_gram25_run0 : Option (Grid 12) := box11133_6_gram25_run0Rows.map Grid.ofRows
private theorem box11133_6_gram25_run0_eq : (box11133_6_gram24_left.bind (run row11133Orientation.signs 25 0x32b532b4b253b24353725362653253bab398b9a793625362b742b342a3427432324074309264726342637063654353626031)) = box11133_6_gram25_run0 := by decide +kernel

private theorem box11133_6_gram25_run : box11133_6_gram24_left.bind (run row11133Orientation.signs 25 0x32b532b4b253b24353725362653253bab398b9a793625362b742b342a3427432324074309264726342637063654353626031) = box11133_6_gram25_run0 :=
  box11133_6_gram25_run0_eq

def box11133_6_gram25 : Tree 12 := .close 25 0x32b532b4b253b24353725362653253bab398b9a793625362b742b342a3427432324074309264726342637063654353626031
private theorem box11133_6_gram25_checked : box11133_6_gram25.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box11133_6_gram25_run (by decide +kernel)

private def box11133_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram24_right.bind (run row11133Orientation.signs 4 0x3120326421434362))).map Grid.toRows)
private def box11133_6_gram26_run0 : Option (Grid 12) := box11133_6_gram26_run0Rows.map Grid.ofRows
private theorem box11133_6_gram26_run0_eq : (box11133_6_gram24_right.bind (run row11133Orientation.signs 4 0x3120326421434362)) = box11133_6_gram26_run0 := by decide +kernel

private theorem box11133_6_gram26_run : box11133_6_gram24_right.bind (run row11133Orientation.signs 4 0x3120326421434362) = box11133_6_gram26_run0 :=
  box11133_6_gram26_run0_eq

def box11133_6_gram26 : Tree 12 := .close 4 0x3120326421434362
private theorem box11133_6_gram26_checked : box11133_6_gram26.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box11133_6_gram26_run (by decide +kernel)

def box11133_6_gram24 : Tree 12 := .split 6 0x324042639243324093644031 3 6 (89922613692432) box11133_6_gram25 box11133_6_gram26
private theorem box11133_6_gram24_checked : box11133_6_gram24.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box11133_6_gram24_run box11133_6_gram24_left_eq box11133_6_gram24_right_eq box11133_6_gram25_checked box11133_6_gram26_checked

def box11133_6_gram14 : Tree 12 := .split 0 0x0 3 4 (60876132174287) box11133_6_gram15 box11133_6_gram24
private theorem box11133_6_gram14_checked : box11133_6_gram14.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box11133_6_gram14_run box11133_6_gram14_left_eq box11133_6_gram14_right_eq box11133_6_gram15_checked box11133_6_gram24_checked

def box11133_6_gram2 : Tree 12 := .split 1 0x3210 3 6 (66641564686244) box11133_6_gram3 box11133_6_gram14
private theorem box11133_6_gram2_checked : box11133_6_gram2.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box11133_6_gram2_run box11133_6_gram2_left_eq box11133_6_gram2_right_eq box11133_6_gram3_checked box11133_6_gram14_checked

private def box11133_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram1_right.bind (run row11133Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11133_6_gram27_run0 : Option (Grid 12) := box11133_6_gram27_run0Rows.map Grid.ofRows
private theorem box11133_6_gram27_run0_eq : (box11133_6_gram1_right.bind (run row11133Orientation.signs 1 0x3041)) = box11133_6_gram27_run0 := by decide +kernel

private theorem box11133_6_gram27_run : box11133_6_gram1_right.bind (run row11133Orientation.signs 1 0x3041) = box11133_6_gram27_run0 :=
  box11133_6_gram27_run0_eq

def box11133_6_gram27 : Tree 12 := .close 1 0x3041
private theorem box11133_6_gram27_checked : box11133_6_gram27.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box11133_6_gram27_run (by decide +kernel)

def box11133_6_gram1 : Tree 12 := .split 0 0x0 3 4 (101688156262597) box11133_6_gram2 box11133_6_gram27
private theorem box11133_6_gram1_checked : box11133_6_gram1.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11133_6_gram1_run box11133_6_gram1_left_eq box11133_6_gram1_right_eq box11133_6_gram2_checked box11133_6_gram27_checked

private def box11133_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram0_right.bind (run row11133Orientation.signs 2 0xa6434361))).map Grid.toRows)
private def box11133_6_gram28_run0 : Option (Grid 12) := box11133_6_gram28_run0Rows.map Grid.ofRows
private theorem box11133_6_gram28_run0_eq : (box11133_6_gram0_right.bind (run row11133Orientation.signs 2 0xa6434361)) = box11133_6_gram28_run0 := by decide +kernel

private theorem box11133_6_gram28_run : box11133_6_gram0_right.bind (run row11133Orientation.signs 2 0xa6434361) = box11133_6_gram28_run0 :=
  box11133_6_gram28_run0_eq

private def box11133_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram28_run0 0 0 3 4 (73746612632833) false).map Grid.toRows)
private def box11133_6_gram28_left : Option (Grid 12) := box11133_6_gram28_leftRows.map Grid.ofRows
private theorem box11133_6_gram28_left_eq : splitChild? row11133Orientation.signs box11133_6_gram28_run0 0 0 3 4 (73746612632833) false = box11133_6_gram28_left := by decide +kernel

private def box11133_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram28_run0 0 0 3 4 (73746612632833) true).map Grid.toRows)
private def box11133_6_gram28_right : Option (Grid 12) := box11133_6_gram28_rightRows.map Grid.ofRows
private theorem box11133_6_gram28_right_eq : splitChild? row11133Orientation.signs box11133_6_gram28_run0 0 0 3 4 (73746612632833) true = box11133_6_gram28_right := by decide +kernel

private def box11133_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram28_left.bind (run row11133Orientation.signs 5 0x21303210213032103264))).map Grid.toRows)
private def box11133_6_gram29_run0 : Option (Grid 12) := box11133_6_gram29_run0Rows.map Grid.ofRows
private theorem box11133_6_gram29_run0_eq : (box11133_6_gram28_left.bind (run row11133Orientation.signs 5 0x21303210213032103264)) = box11133_6_gram29_run0 := by decide +kernel

private theorem box11133_6_gram29_run : box11133_6_gram28_left.bind (run row11133Orientation.signs 5 0x21303210213032103264) = box11133_6_gram29_run0 :=
  box11133_6_gram29_run0_eq

private def box11133_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram29_run0 0 0 3 6 (143774275547885) false).map Grid.toRows)
private def box11133_6_gram29_left : Option (Grid 12) := box11133_6_gram29_leftRows.map Grid.ofRows
private theorem box11133_6_gram29_left_eq : splitChild? row11133Orientation.signs box11133_6_gram29_run0 0 0 3 6 (143774275547885) false = box11133_6_gram29_left := by decide +kernel

private def box11133_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram29_run0 0 0 3 6 (143774275547885) true).map Grid.toRows)
private def box11133_6_gram29_right : Option (Grid 12) := box11133_6_gram29_rightRows.map Grid.ofRows
private theorem box11133_6_gram29_right_eq : splitChild? row11133Orientation.signs box11133_6_gram29_run0 0 0 3 6 (143774275547885) true = box11133_6_gram29_right := by decide +kernel

private def box11133_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram29_left.bind (run row11133Orientation.signs 2 0xa3768163))).map Grid.toRows)
private def box11133_6_gram30_run0 : Option (Grid 12) := box11133_6_gram30_run0Rows.map Grid.ofRows
private theorem box11133_6_gram30_run0_eq : (box11133_6_gram29_left.bind (run row11133Orientation.signs 2 0xa3768163)) = box11133_6_gram30_run0 := by decide +kernel

private theorem box11133_6_gram30_run : box11133_6_gram29_left.bind (run row11133Orientation.signs 2 0xa3768163) = box11133_6_gram30_run0 :=
  box11133_6_gram30_run0_eq

private def box11133_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram30_run0 0 0 3 4 (46905360359405) false).map Grid.toRows)
private def box11133_6_gram30_left : Option (Grid 12) := box11133_6_gram30_leftRows.map Grid.ofRows
private theorem box11133_6_gram30_left_eq : splitChild? row11133Orientation.signs box11133_6_gram30_run0 0 0 3 4 (46905360359405) false = box11133_6_gram30_left := by decide +kernel

private def box11133_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram30_run0 0 0 3 4 (46905360359405) true).map Grid.toRows)
private def box11133_6_gram30_right : Option (Grid 12) := box11133_6_gram30_rightRows.map Grid.ofRows
private theorem box11133_6_gram30_right_eq : splitChild? row11133Orientation.signs box11133_6_gram30_run0 0 0 3 4 (46905360359405) true = box11133_6_gram30_right := by decide +kernel

private def box11133_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram30_left.bind (run row11133Orientation.signs 8 0xb1422130b183b143b342324032644031))).map Grid.toRows)
private def box11133_6_gram31_run0 : Option (Grid 12) := box11133_6_gram31_run0Rows.map Grid.ofRows
private theorem box11133_6_gram31_run0_eq : (box11133_6_gram30_left.bind (run row11133Orientation.signs 8 0xb1422130b183b143b342324032644031)) = box11133_6_gram31_run0 := by decide +kernel

private theorem box11133_6_gram31_run : box11133_6_gram30_left.bind (run row11133Orientation.signs 8 0xb1422130b183b143b342324032644031) = box11133_6_gram31_run0 :=
  box11133_6_gram31_run0_eq

private def box11133_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram31_run0 0 0 3 6 (128496648417197) false).map Grid.toRows)
private def box11133_6_gram31_left : Option (Grid 12) := box11133_6_gram31_leftRows.map Grid.ofRows
private theorem box11133_6_gram31_left_eq : splitChild? row11133Orientation.signs box11133_6_gram31_run0 0 0 3 6 (128496648417197) false = box11133_6_gram31_left := by decide +kernel

private def box11133_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram31_run0 0 0 3 6 (128496648417197) true).map Grid.toRows)
private def box11133_6_gram31_right : Option (Grid 12) := box11133_6_gram31_rightRows.map Grid.ofRows
private theorem box11133_6_gram31_right_eq : splitChild? row11133Orientation.signs box11133_6_gram31_run0 0 0 3 6 (128496648417197) true = box11133_6_gram31_right := by decide +kernel

private def box11133_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram31_left.bind (run row11133Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11133_6_gram32_run0 : Option (Grid 12) := box11133_6_gram32_run0Rows.map Grid.ofRows
private theorem box11133_6_gram32_run0_eq : (box11133_6_gram31_left.bind (run row11133Orientation.signs 1 0x9364)) = box11133_6_gram32_run0 := by decide +kernel

private theorem box11133_6_gram32_run : box11133_6_gram31_left.bind (run row11133Orientation.signs 1 0x9364) = box11133_6_gram32_run0 :=
  box11133_6_gram32_run0_eq

private def box11133_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram32_run0 0 0 3 4 (33484734222691) false).map Grid.toRows)
private def box11133_6_gram32_left : Option (Grid 12) := box11133_6_gram32_leftRows.map Grid.ofRows
private theorem box11133_6_gram32_left_eq : splitChild? row11133Orientation.signs box11133_6_gram32_run0 0 0 3 4 (33484734222691) false = box11133_6_gram32_left := by decide +kernel

private def box11133_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_6_gram32_run0 0 0 3 4 (33484734222691) true).map Grid.toRows)
private def box11133_6_gram32_right : Option (Grid 12) := box11133_6_gram32_rightRows.map Grid.ofRows
private theorem box11133_6_gram32_right_eq : splitChild? row11133Orientation.signs box11133_6_gram32_run0 0 0 3 4 (33484734222691) true = box11133_6_gram32_right := by decide +kernel

private def box11133_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram32_left.bind (run row11133Orientation.signs 21 0xb2a5b2a4b483b243b342b398a2b5b2a58493b943b243a2433240b398a397a2b59364b943b243b3424031))).map Grid.toRows)
private def box11133_6_gram33_run0 : Option (Grid 12) := box11133_6_gram33_run0Rows.map Grid.ofRows
private theorem box11133_6_gram33_run0_eq : (box11133_6_gram32_left.bind (run row11133Orientation.signs 21 0xb2a5b2a4b483b243b342b398a2b5b2a58493b943b243a2433240b398a397a2b59364b943b243b3424031)) = box11133_6_gram33_run0 := by decide +kernel

private theorem box11133_6_gram33_run : box11133_6_gram32_left.bind (run row11133Orientation.signs 21 0xb2a5b2a4b483b243b342b398a2b5b2a58493b943b243a2433240b398a397a2b59364b943b243b3424031) = box11133_6_gram33_run0 :=
  box11133_6_gram33_run0_eq

def box11133_6_gram33 : Tree 12 := .close 21 0xb2a5b2a4b483b243b342b398a2b5b2a58493b943b243a2433240b398a397a2b59364b943b243b3424031
private theorem box11133_6_gram33_checked : box11133_6_gram33.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box11133_6_gram33_run (by decide +kernel)

private def box11133_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram32_right.bind (run row11133Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11133_6_gram34_run0 : Option (Grid 12) := box11133_6_gram34_run0Rows.map Grid.ofRows
private theorem box11133_6_gram34_run0_eq : (box11133_6_gram32_right.bind (run row11133Orientation.signs 3 0x432032644031)) = box11133_6_gram34_run0 := by decide +kernel

private theorem box11133_6_gram34_run : box11133_6_gram32_right.bind (run row11133Orientation.signs 3 0x432032644031) = box11133_6_gram34_run0 :=
  box11133_6_gram34_run0_eq

def box11133_6_gram34 : Tree 12 := .close 3 0x432032644031
private theorem box11133_6_gram34_checked : box11133_6_gram34.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram32_right = true :=
  Tree.checkToFrom_close_eq box11133_6_gram34_run (by decide +kernel)

def box11133_6_gram32 : Tree 12 := .split 1 0x9364 3 4 (33484734222691) box11133_6_gram33 box11133_6_gram34
private theorem box11133_6_gram32_checked : box11133_6_gram32.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram31_left = true :=
  Tree.checkToFrom_split_eq box11133_6_gram32_run box11133_6_gram32_left_eq box11133_6_gram32_right_eq box11133_6_gram33_checked box11133_6_gram34_checked

private def box11133_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram31_right.bind (run row11133Orientation.signs 29 0x321021a5a243a1725172a1425142213051203210a2b5b2a572634263b271b72121303210a2b57263b142b271b7212130a3979364326472633261))).map Grid.toRows)
private def box11133_6_gram35_run0 : Option (Grid 12) := box11133_6_gram35_run0Rows.map Grid.ofRows
private theorem box11133_6_gram35_run0_eq : (box11133_6_gram31_right.bind (run row11133Orientation.signs 29 0x321021a5a243a1725172a1425142213051203210a2b5b2a572634263b271b72121303210a2b57263b142b271b7212130a3979364326472633261)) = box11133_6_gram35_run0 := by decide +kernel

private theorem box11133_6_gram35_run : box11133_6_gram31_right.bind (run row11133Orientation.signs 29 0x321021a5a243a1725172a1425142213051203210a2b5b2a572634263b271b72121303210a2b57263b142b271b7212130a3979364326472633261) = box11133_6_gram35_run0 :=
  box11133_6_gram35_run0_eq

def box11133_6_gram35 : Tree 12 := .close 29 0x321021a5a243a1725172a1425142213051203210a2b5b2a572634263b271b72121303210a2b57263b142b271b7212130a3979364326472633261
private theorem box11133_6_gram35_checked : box11133_6_gram35.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box11133_6_gram35_run (by decide +kernel)

def box11133_6_gram31 : Tree 12 := .split 8 0xb1422130b183b143b342324032644031 3 6 (128496648417197) box11133_6_gram32 box11133_6_gram35
private theorem box11133_6_gram31_checked : box11133_6_gram31.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram30_left = true :=
  Tree.checkToFrom_split_eq box11133_6_gram31_run box11133_6_gram31_left_eq box11133_6_gram31_right_eq box11133_6_gram32_checked box11133_6_gram35_checked

private def box11133_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram30_right.bind (run row11133Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11133_6_gram36_run0 : Option (Grid 12) := box11133_6_gram36_run0Rows.map Grid.ofRows
private theorem box11133_6_gram36_run0_eq : (box11133_6_gram30_right.bind (run row11133Orientation.signs 3 0x432032644031)) = box11133_6_gram36_run0 := by decide +kernel

private theorem box11133_6_gram36_run : box11133_6_gram30_right.bind (run row11133Orientation.signs 3 0x432032644031) = box11133_6_gram36_run0 :=
  box11133_6_gram36_run0_eq

def box11133_6_gram36 : Tree 12 := .close 3 0x432032644031
private theorem box11133_6_gram36_checked : box11133_6_gram36.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram30_right = true :=
  Tree.checkToFrom_close_eq box11133_6_gram36_run (by decide +kernel)

def box11133_6_gram30 : Tree 12 := .split 2 0xa3768163 3 4 (46905360359405) box11133_6_gram31 box11133_6_gram36
private theorem box11133_6_gram30_checked : box11133_6_gram30.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram29_left = true :=
  Tree.checkToFrom_split_eq box11133_6_gram30_run box11133_6_gram30_left_eq box11133_6_gram30_right_eq box11133_6_gram31_checked box11133_6_gram36_checked

private def box11133_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram29_right.bind (run row11133Orientation.signs 27 0x215353725172726161302130532032105097326470639043906250625142603292413241403143212130321063949364326460839163))).map Grid.toRows)
private def box11133_6_gram37_run0 : Option (Grid 12) := box11133_6_gram37_run0Rows.map Grid.ofRows
private theorem box11133_6_gram37_run0_eq : (box11133_6_gram29_right.bind (run row11133Orientation.signs 27 0x215353725172726161302130532032105097326470639043906250625142603292413241403143212130321063949364326460839163)) = box11133_6_gram37_run0 := by decide +kernel

private theorem box11133_6_gram37_run : box11133_6_gram29_right.bind (run row11133Orientation.signs 27 0x215353725172726161302130532032105097326470639043906250625142603292413241403143212130321063949364326460839163) = box11133_6_gram37_run0 :=
  box11133_6_gram37_run0_eq

def box11133_6_gram37 : Tree 12 := .close 27 0x215353725172726161302130532032105097326470639043906250625142603292413241403143212130321063949364326460839163
private theorem box11133_6_gram37_checked : box11133_6_gram37.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box11133_6_gram37_run (by decide +kernel)

def box11133_6_gram29 : Tree 12 := .split 5 0x21303210213032103264 3 6 (143774275547885) box11133_6_gram30 box11133_6_gram37
private theorem box11133_6_gram29_checked : box11133_6_gram29.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box11133_6_gram29_run box11133_6_gram29_left_eq box11133_6_gram29_right_eq box11133_6_gram30_checked box11133_6_gram37_checked

private def box11133_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_6_gram28_right.bind (run row11133Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11133_6_gram38_run0 : Option (Grid 12) := box11133_6_gram38_run0Rows.map Grid.ofRows
private theorem box11133_6_gram38_run0_eq : (box11133_6_gram28_right.bind (run row11133Orientation.signs 2 0x31203264)) = box11133_6_gram38_run0 := by decide +kernel

private theorem box11133_6_gram38_run : box11133_6_gram28_right.bind (run row11133Orientation.signs 2 0x31203264) = box11133_6_gram38_run0 :=
  box11133_6_gram38_run0_eq

def box11133_6_gram38 : Tree 12 := .close 2 0x31203264
private theorem box11133_6_gram38_checked : box11133_6_gram38.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box11133_6_gram38_run (by decide +kernel)

def box11133_6_gram28 : Tree 12 := .split 2 0xa6434361 3 4 (73746612632833) box11133_6_gram29 box11133_6_gram38
private theorem box11133_6_gram28_checked : box11133_6_gram28.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box11133_6_gram28_run box11133_6_gram28_left_eq box11133_6_gram28_right_eq box11133_6_gram29_checked box11133_6_gram38_checked

def box11133_6_gram0 : Tree 12 := .split 7 0xb2a5a2b5b2a5a2b5b2a5a2b595a7 3 6 (113219021286510) box11133_6_gram1 box11133_6_gram28
private theorem box11133_6_gram0_checked : box11133_6_gram0.checkToFrom row11133Orientation.signs (fun _ => false) box11133_6_start = true :=
  Tree.checkToFrom_split_eq box11133_6_gram0_run box11133_6_gram0_left_eq box11133_6_gram0_right_eq box11133_6_gram1_checked box11133_6_gram28_checked

def box11133_6 : CoherenceTree 12 := .box box11133_6_gram0

theorem box11133_6_checked : box11133_6.withAngles row11133Pattern row11133Orientation.signs row11133Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11133Pattern) (s := row11133Orientation.signs) (cuts := row11133Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11133_6_gram0)
    box11133_6_start_eq box11133_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
