module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11133 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11133_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11133Pattern row11133Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box11133_7_start : Option (Grid 12) := box11133_7_startRows.map Grid.ofRows
private theorem box11133_7_start_eq : (some (angleStart row11133Pattern row11133Cuts (206373934487043, 206743370393976))) = box11133_7_start := by decide +kernel

private def box11133_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_start.bind (run row11133Orientation.signs 11 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a595a7a2b5b2a5b042))).map Grid.toRows)
private def box11133_7_gram0_run0 : Option (Grid 12) := box11133_7_gram0_run0Rows.map Grid.ofRows
private theorem box11133_7_gram0_run0_eq : (box11133_7_start.bind (run row11133Orientation.signs 11 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a595a7a2b5b2a5b042)) = box11133_7_gram0_run0 := by decide +kernel

private theorem box11133_7_gram0_run : box11133_7_start.bind (run row11133Orientation.signs 11 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a595a7a2b5b2a5b042) = box11133_7_gram0_run0 :=
  box11133_7_gram0_run0_eq

private def box11133_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram0_run0 0 0 3 6 (113944985933378) false).map Grid.toRows)
private def box11133_7_gram0_left : Option (Grid 12) := box11133_7_gram0_leftRows.map Grid.ofRows
private theorem box11133_7_gram0_left_eq : splitChild? row11133Orientation.signs box11133_7_gram0_run0 0 0 3 6 (113944985933378) false = box11133_7_gram0_left := by decide +kernel

private def box11133_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram0_run0 0 0 3 6 (113944985933378) true).map Grid.toRows)
private def box11133_7_gram0_right : Option (Grid 12) := box11133_7_gram0_rightRows.map Grid.ofRows
private theorem box11133_7_gram0_right_eq : splitChild? row11133Orientation.signs box11133_7_gram0_run0 0 0 3 6 (113944985933378) true = box11133_7_gram0_right := by decide +kernel

private theorem box11133_7_gram1_run : box11133_7_gram0_left.bind (run row11133Orientation.signs 0 0x0) = box11133_7_gram0_left :=
  run_from_zero row11133Orientation.signs 0 box11133_7_gram0_left

private def box11133_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram0_left 0 0 3 4 (102186561241324) false).map Grid.toRows)
private def box11133_7_gram1_left : Option (Grid 12) := box11133_7_gram1_leftRows.map Grid.ofRows
private theorem box11133_7_gram1_left_eq : splitChild? row11133Orientation.signs box11133_7_gram0_left 0 0 3 4 (102186561241324) false = box11133_7_gram1_left := by decide +kernel

private def box11133_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram0_left 0 0 3 4 (102186561241324) true).map Grid.toRows)
private def box11133_7_gram1_right : Option (Grid 12) := box11133_7_gram1_rightRows.map Grid.ofRows
private theorem box11133_7_gram1_right_eq : splitChild? row11133Orientation.signs box11133_7_gram0_left 0 0 3 4 (102186561241324) true = box11133_7_gram1_right := by decide +kernel

private def box11133_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram1_left.bind (run row11133Orientation.signs 2 0x32102140))).map Grid.toRows)
private def box11133_7_gram2_run0 : Option (Grid 12) := box11133_7_gram2_run0Rows.map Grid.ofRows
private theorem box11133_7_gram2_run0_eq : (box11133_7_gram1_left.bind (run row11133Orientation.signs 2 0x32102140)) = box11133_7_gram2_run0 := by decide +kernel

private theorem box11133_7_gram2_run : box11133_7_gram1_left.bind (run row11133Orientation.signs 2 0x32102140) = box11133_7_gram2_run0 :=
  box11133_7_gram2_run0_eq

private def box11133_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram2_run0 0 0 3 6 (67545793703079) false).map Grid.toRows)
private def box11133_7_gram2_left : Option (Grid 12) := box11133_7_gram2_leftRows.map Grid.ofRows
private theorem box11133_7_gram2_left_eq : splitChild? row11133Orientation.signs box11133_7_gram2_run0 0 0 3 6 (67545793703079) false = box11133_7_gram2_left := by decide +kernel

private def box11133_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram2_run0 0 0 3 6 (67545793703079) true).map Grid.toRows)
private def box11133_7_gram2_right : Option (Grid 12) := box11133_7_gram2_rightRows.map Grid.ofRows
private theorem box11133_7_gram2_right_eq : splitChild? row11133Orientation.signs box11133_7_gram2_run0 0 0 3 6 (67545793703079) true = box11133_7_gram2_right := by decide +kernel

private theorem box11133_7_gram3_run : box11133_7_gram2_left.bind (run row11133Orientation.signs 0 0x0) = box11133_7_gram2_left :=
  run_from_zero row11133Orientation.signs 0 box11133_7_gram2_left

private def box11133_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram2_left 0 0 3 4 (61666581357052) false).map Grid.toRows)
private def box11133_7_gram3_left : Option (Grid 12) := box11133_7_gram3_leftRows.map Grid.ofRows
private theorem box11133_7_gram3_left_eq : splitChild? row11133Orientation.signs box11133_7_gram2_left 0 0 3 4 (61666581357052) false = box11133_7_gram3_left := by decide +kernel

private def box11133_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram2_left 0 0 3 4 (61666581357052) true).map Grid.toRows)
private def box11133_7_gram3_right : Option (Grid 12) := box11133_7_gram3_rightRows.map Grid.ofRows
private theorem box11133_7_gram3_right_eq : splitChild? row11133Orientation.signs box11133_7_gram2_left 0 0 3 4 (61666581357052) true = box11133_7_gram3_right := by decide +kernel

private theorem box11133_7_gram4_run : box11133_7_gram3_left.bind (run row11133Orientation.signs 0 0x0) = box11133_7_gram3_left :=
  run_from_zero row11133Orientation.signs 0 box11133_7_gram3_left

private def box11133_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram3_left 0 0 3 6 (44346197587929) false).map Grid.toRows)
private def box11133_7_gram4_left : Option (Grid 12) := box11133_7_gram4_leftRows.map Grid.ofRows
private theorem box11133_7_gram4_left_eq : splitChild? row11133Orientation.signs box11133_7_gram3_left 0 0 3 6 (44346197587929) false = box11133_7_gram4_left := by decide +kernel

private def box11133_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram3_left 0 0 3 6 (44346197587929) true).map Grid.toRows)
private def box11133_7_gram4_right : Option (Grid 12) := box11133_7_gram4_rightRows.map Grid.ofRows
private theorem box11133_7_gram4_right_eq : splitChild? row11133Orientation.signs box11133_7_gram3_left 0 0 3 6 (44346197587929) true = box11133_7_gram4_right := by decide +kernel

private def box11133_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram4_left.bind (run row11133Orientation.signs 17 0x439884b3b3423210b2a54263216321303210a2b52163b2433260b398936460326031))).map Grid.toRows)
private def box11133_7_gram5_run0 : Option (Grid 12) := box11133_7_gram5_run0Rows.map Grid.ofRows
private theorem box11133_7_gram5_run0_eq : (box11133_7_gram4_left.bind (run row11133Orientation.signs 17 0x439884b3b3423210b2a54263216321303210a2b52163b2433260b398936460326031)) = box11133_7_gram5_run0 := by decide +kernel

private theorem box11133_7_gram5_run : box11133_7_gram4_left.bind (run row11133Orientation.signs 17 0x439884b3b3423210b2a54263216321303210a2b52163b2433260b398936460326031) = box11133_7_gram5_run0 :=
  box11133_7_gram5_run0_eq

def box11133_7_gram5 : Tree 12 := .close 17 0x439884b3b3423210b2a54263216321303210a2b52163b2433260b398936460326031
private theorem box11133_7_gram5_checked : box11133_7_gram5.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box11133_7_gram5_run (by decide +kernel)

private theorem box11133_7_gram6_run : box11133_7_gram4_right.bind (run row11133Orientation.signs 0 0x0) = box11133_7_gram4_right :=
  run_from_zero row11133Orientation.signs 0 box11133_7_gram4_right

private def box11133_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram4_right 0 0 3 4 (41406591414916) false).map Grid.toRows)
private def box11133_7_gram6_left : Option (Grid 12) := box11133_7_gram6_leftRows.map Grid.ofRows
private theorem box11133_7_gram6_left_eq : splitChild? row11133Orientation.signs box11133_7_gram4_right 0 0 3 4 (41406591414916) false = box11133_7_gram6_left := by decide +kernel

private def box11133_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram4_right 0 0 3 4 (41406591414916) true).map Grid.toRows)
private def box11133_7_gram6_right : Option (Grid 12) := box11133_7_gram6_rightRows.map Grid.ofRows
private theorem box11133_7_gram6_right_eq : splitChild? row11133Orientation.signs box11133_7_gram4_right 0 0 3 4 (41406591414916) true = box11133_7_gram6_right := by decide +kernel

private def box11133_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram6_left.bind (run row11133Orientation.signs 7 0x632032b4b38484936031b3989364))).map Grid.toRows)
private def box11133_7_gram7_run0 : Option (Grid 12) := box11133_7_gram7_run0Rows.map Grid.ofRows
private theorem box11133_7_gram7_run0_eq : (box11133_7_gram6_left.bind (run row11133Orientation.signs 7 0x632032b4b38484936031b3989364)) = box11133_7_gram7_run0 := by decide +kernel

private theorem box11133_7_gram7_run : box11133_7_gram6_left.bind (run row11133Orientation.signs 7 0x632032b4b38484936031b3989364) = box11133_7_gram7_run0 :=
  box11133_7_gram7_run0_eq

def box11133_7_gram7 : Tree 12 := .close 7 0x632032b4b38484936031b3989364
private theorem box11133_7_gram7_checked : box11133_7_gram7.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box11133_7_gram7_run (by decide +kernel)

private def box11133_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram6_right.bind (run row11133Orientation.signs 12 0x90b4b0848493b983b0439043b3423240b398936490414031))).map Grid.toRows)
private def box11133_7_gram8_run0 : Option (Grid 12) := box11133_7_gram8_run0Rows.map Grid.ofRows
private theorem box11133_7_gram8_run0_eq : (box11133_7_gram6_right.bind (run row11133Orientation.signs 12 0x90b4b0848493b983b0439043b3423240b398936490414031)) = box11133_7_gram8_run0 := by decide +kernel

private theorem box11133_7_gram8_run : box11133_7_gram6_right.bind (run row11133Orientation.signs 12 0x90b4b0848493b983b0439043b3423240b398936490414031) = box11133_7_gram8_run0 :=
  box11133_7_gram8_run0_eq

def box11133_7_gram8 : Tree 12 := .close 12 0x90b4b0848493b983b0439043b3423240b398936490414031
private theorem box11133_7_gram8_checked : box11133_7_gram8.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box11133_7_gram8_run (by decide +kernel)

def box11133_7_gram6 : Tree 12 := .split 0 0x0 3 4 (41406591414916) box11133_7_gram7 box11133_7_gram8
private theorem box11133_7_gram6_checked : box11133_7_gram6.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box11133_7_gram6_run box11133_7_gram6_left_eq box11133_7_gram6_right_eq box11133_7_gram7_checked box11133_7_gram8_checked

def box11133_7_gram4 : Tree 12 := .split 0 0x0 3 6 (44346197587929) box11133_7_gram5 box11133_7_gram6
private theorem box11133_7_gram4_checked : box11133_7_gram4.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box11133_7_gram4_run box11133_7_gram4_left_eq box11133_7_gram4_right_eq box11133_7_gram5_checked box11133_7_gram6_checked

private def box11133_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram3_right.bind (run row11133Orientation.signs 5 0x2130b043b34232404031))).map Grid.toRows)
private def box11133_7_gram9_run0 : Option (Grid 12) := box11133_7_gram9_run0Rows.map Grid.ofRows
private theorem box11133_7_gram9_run0_eq : (box11133_7_gram3_right.bind (run row11133Orientation.signs 5 0x2130b043b34232404031)) = box11133_7_gram9_run0 := by decide +kernel

private theorem box11133_7_gram9_run : box11133_7_gram3_right.bind (run row11133Orientation.signs 5 0x2130b043b34232404031) = box11133_7_gram9_run0 :=
  box11133_7_gram9_run0_eq

private def box11133_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram9_run0 0 0 3 6 (44346197587929) false).map Grid.toRows)
private def box11133_7_gram9_left : Option (Grid 12) := box11133_7_gram9_leftRows.map Grid.ofRows
private theorem box11133_7_gram9_left_eq : splitChild? row11133Orientation.signs box11133_7_gram9_run0 0 0 3 6 (44346197587929) false = box11133_7_gram9_left := by decide +kernel

private def box11133_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram9_run0 0 0 3 6 (44346197587929) true).map Grid.toRows)
private def box11133_7_gram9_right : Option (Grid 12) := box11133_7_gram9_rightRows.map Grid.ofRows
private theorem box11133_7_gram9_right_eq : splitChild? row11133Orientation.signs box11133_7_gram9_run0 0 0 3 6 (44346197587929) true = box11133_7_gram9_right := by decide +kernel

private def box11133_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram9_left.bind (run row11133Orientation.signs 8 0x439884b0b043b073b042b39893647063))).map Grid.toRows)
private def box11133_7_gram10_run0 : Option (Grid 12) := box11133_7_gram10_run0Rows.map Grid.ofRows
private theorem box11133_7_gram10_run0_eq : (box11133_7_gram9_left.bind (run row11133Orientation.signs 8 0x439884b0b043b073b042b39893647063)) = box11133_7_gram10_run0 := by decide +kernel

private theorem box11133_7_gram10_run : box11133_7_gram9_left.bind (run row11133Orientation.signs 8 0x439884b0b043b073b042b39893647063) = box11133_7_gram10_run0 :=
  box11133_7_gram10_run0_eq

def box11133_7_gram10 : Tree 12 := .close 8 0x439884b0b043b073b042b39893647063
private theorem box11133_7_gram10_checked : box11133_7_gram10.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box11133_7_gram10_run (by decide +kernel)

private def box11133_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram9_right.bind (run row11133Orientation.signs 3 0x726370636031))).map Grid.toRows)
private def box11133_7_gram11_run0 : Option (Grid 12) := box11133_7_gram11_run0Rows.map Grid.ofRows
private theorem box11133_7_gram11_run0_eq : (box11133_7_gram9_right.bind (run row11133Orientation.signs 3 0x726370636031)) = box11133_7_gram11_run0 := by decide +kernel

private theorem box11133_7_gram11_run : box11133_7_gram9_right.bind (run row11133Orientation.signs 3 0x726370636031) = box11133_7_gram11_run0 :=
  box11133_7_gram11_run0_eq

private def box11133_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram11_run0 0 0 3 4 (81926571299188) false).map Grid.toRows)
private def box11133_7_gram11_left : Option (Grid 12) := box11133_7_gram11_leftRows.map Grid.ofRows
private theorem box11133_7_gram11_left_eq : splitChild? row11133Orientation.signs box11133_7_gram11_run0 0 0 3 4 (81926571299188) false = box11133_7_gram11_left := by decide +kernel

private def box11133_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram11_run0 0 0 3 4 (81926571299188) true).map Grid.toRows)
private def box11133_7_gram11_right : Option (Grid 12) := box11133_7_gram11_rightRows.map Grid.ofRows
private theorem box11133_7_gram11_right_eq : splitChild? row11133Orientation.signs box11133_7_gram11_run0 0 0 3 4 (81926571299188) true = box11133_7_gram11_right := by decide +kernel

private def box11133_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram11_left.bind (run row11133Orientation.signs 15 0x32bab398a2b5b2a5b943b243b342a3423240b398a2b59364b24340313240))).map Grid.toRows)
private def box11133_7_gram12_run0 : Option (Grid 12) := box11133_7_gram12_run0Rows.map Grid.ofRows
private theorem box11133_7_gram12_run0_eq : (box11133_7_gram11_left.bind (run row11133Orientation.signs 15 0x32bab398a2b5b2a5b943b243b342a3423240b398a2b59364b24340313240)) = box11133_7_gram12_run0 := by decide +kernel

private theorem box11133_7_gram12_run : box11133_7_gram11_left.bind (run row11133Orientation.signs 15 0x32bab398a2b5b2a5b943b243b342a3423240b398a2b59364b24340313240) = box11133_7_gram12_run0 :=
  box11133_7_gram12_run0_eq

def box11133_7_gram12 : Tree 12 := .close 15 0x32bab398a2b5b2a5b943b243b342a3423240b398a2b59364b24340313240
private theorem box11133_7_gram12_checked : box11133_7_gram12.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box11133_7_gram12_run (by decide +kernel)

private def box11133_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram11_right.bind (run row11133Orientation.signs 32 0xa253a243a3b253626532324053bab398b9a7a2b54263b2435362b742743232407430b398b9a7b2a59364a263726342637063a6436043b742a34274324231403132407430))).map Grid.toRows)
private def box11133_7_gram13_run0 : Option (Grid 12) := box11133_7_gram13_run0Rows.map Grid.ofRows
private theorem box11133_7_gram13_run0_eq : (box11133_7_gram11_right.bind (run row11133Orientation.signs 32 0xa253a243a3b253626532324053bab398b9a7a2b54263b2435362b742743232407430b398b9a7b2a59364a263726342637063a6436043b742a34274324231403132407430)) = box11133_7_gram13_run0 := by decide +kernel

private def box11133_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram13_run0.bind (run row11133Orientation.signs 2 0xa253a243))).map Grid.toRows)
private def box11133_7_gram13_run32 : Option (Grid 12) := box11133_7_gram13_run32Rows.map Grid.ofRows
private theorem box11133_7_gram13_run32_eq : (box11133_7_gram13_run0.bind (run row11133Orientation.signs 2 0xa253a243)) = box11133_7_gram13_run32 := by decide +kernel

private theorem box11133_7_gram13_run : box11133_7_gram11_right.bind (run row11133Orientation.signs 34 0xa253a243a3b253626532324053bab398b9a7a2b54263b2435362b742743232407430b398b9a7b2a59364a263726342637063a6436043b742a34274324231403132407430) = box11133_7_gram13_run32 :=
  run_from_eq row11133Orientation.signs 32 2 0xa253a243a3b253626532324053bab398b9a7a2b54263b2435362b742743232407430b398b9a7b2a59364a263726342637063a6436043b742a34274324231403132407430 box11133_7_gram13_run0_eq (box11133_7_gram13_run32_eq)

def box11133_7_gram13 : Tree 12 := .close 34 0xa253a243a3b253626532324053bab398b9a7a2b54263b2435362b742743232407430b398b9a7b2a59364a263726342637063a6436043b742a34274324231403132407430
private theorem box11133_7_gram13_checked : box11133_7_gram13.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box11133_7_gram13_run (by decide +kernel)

def box11133_7_gram11 : Tree 12 := .split 3 0x726370636031 3 4 (81926571299188) box11133_7_gram12 box11133_7_gram13
private theorem box11133_7_gram11_checked : box11133_7_gram11.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box11133_7_gram11_run box11133_7_gram11_left_eq box11133_7_gram11_right_eq box11133_7_gram12_checked box11133_7_gram13_checked

def box11133_7_gram9 : Tree 12 := .split 5 0x2130b043b34232404031 3 6 (44346197587929) box11133_7_gram10 box11133_7_gram11
private theorem box11133_7_gram9_checked : box11133_7_gram9.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box11133_7_gram9_run box11133_7_gram9_left_eq box11133_7_gram9_right_eq box11133_7_gram10_checked box11133_7_gram11_checked

def box11133_7_gram3 : Tree 12 := .split 0 0x0 3 4 (61666581357052) box11133_7_gram4 box11133_7_gram9
private theorem box11133_7_gram3_checked : box11133_7_gram3.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box11133_7_gram3_run box11133_7_gram3_left_eq box11133_7_gram3_right_eq box11133_7_gram4_checked box11133_7_gram9_checked

private theorem box11133_7_gram14_run : box11133_7_gram2_right.bind (run row11133Orientation.signs 0 0x0) = box11133_7_gram2_right :=
  run_from_zero row11133Orientation.signs 0 box11133_7_gram2_right

private def box11133_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram2_right 0 0 3 4 (61666581357052) false).map Grid.toRows)
private def box11133_7_gram14_left : Option (Grid 12) := box11133_7_gram14_leftRows.map Grid.ofRows
private theorem box11133_7_gram14_left_eq : splitChild? row11133Orientation.signs box11133_7_gram2_right 0 0 3 4 (61666581357052) false = box11133_7_gram14_left := by decide +kernel

private def box11133_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram2_right 0 0 3 4 (61666581357052) true).map Grid.toRows)
private def box11133_7_gram14_right : Option (Grid 12) := box11133_7_gram14_rightRows.map Grid.ofRows
private theorem box11133_7_gram14_right_eq : splitChild? row11133Orientation.signs box11133_7_gram2_right 0 0 3 4 (61666581357052) true = box11133_7_gram14_right := by decide +kernel

private theorem box11133_7_gram15_run : box11133_7_gram14_left.bind (run row11133Orientation.signs 0 0x0) = box11133_7_gram14_left :=
  run_from_zero row11133Orientation.signs 0 box11133_7_gram14_left

private def box11133_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram14_left 0 0 3 6 (90745389818228) false).map Grid.toRows)
private def box11133_7_gram15_left : Option (Grid 12) := box11133_7_gram15_leftRows.map Grid.ofRows
private theorem box11133_7_gram15_left_eq : splitChild? row11133Orientation.signs box11133_7_gram14_left 0 0 3 6 (90745389818228) false = box11133_7_gram15_left := by decide +kernel

private def box11133_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram14_left 0 0 3 6 (90745389818228) true).map Grid.toRows)
private def box11133_7_gram15_right : Option (Grid 12) := box11133_7_gram15_rightRows.map Grid.ofRows
private theorem box11133_7_gram15_right_eq : splitChild? row11133Orientation.signs box11133_7_gram14_left 0 0 3 6 (90745389818228) true = box11133_7_gram15_right := by decide +kernel

private theorem box11133_7_gram16_run : box11133_7_gram15_left.bind (run row11133Orientation.signs 0 0x0) = box11133_7_gram15_left :=
  run_from_zero row11133Orientation.signs 0 box11133_7_gram15_left

private def box11133_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram15_left 0 0 3 4 (41406591414916) false).map Grid.toRows)
private def box11133_7_gram16_left : Option (Grid 12) := box11133_7_gram16_leftRows.map Grid.ofRows
private theorem box11133_7_gram16_left_eq : splitChild? row11133Orientation.signs box11133_7_gram15_left 0 0 3 4 (41406591414916) false = box11133_7_gram16_left := by decide +kernel

private def box11133_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram15_left 0 0 3 4 (41406591414916) true).map Grid.toRows)
private def box11133_7_gram16_right : Option (Grid 12) := box11133_7_gram16_rightRows.map Grid.ofRows
private theorem box11133_7_gram16_right_eq : splitChild? row11133Orientation.signs box11133_7_gram15_left 0 0 3 4 (41406591414916) true = box11133_7_gram16_right := by decide +kernel

private def box11133_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram16_left.bind (run row11133Orientation.signs 16 0xb24343b232612130b39832b4b384b943b243b3988493b943b342324093644031))).map Grid.toRows)
private def box11133_7_gram17_run0 : Option (Grid 12) := box11133_7_gram17_run0Rows.map Grid.ofRows
private theorem box11133_7_gram17_run0_eq : (box11133_7_gram16_left.bind (run row11133Orientation.signs 16 0xb24343b232612130b39832b4b384b943b243b3988493b943b342324093644031)) = box11133_7_gram17_run0 := by decide +kernel

private theorem box11133_7_gram17_run : box11133_7_gram16_left.bind (run row11133Orientation.signs 16 0xb24343b232612130b39832b4b384b943b243b3988493b943b342324093644031) = box11133_7_gram17_run0 :=
  box11133_7_gram17_run0_eq

def box11133_7_gram17 : Tree 12 := .close 16 0xb24343b232612130b39832b4b384b943b243b3988493b943b342324093644031
private theorem box11133_7_gram17_checked : box11133_7_gram17.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box11133_7_gram17_run (by decide +kernel)

private def box11133_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram16_right.bind (run row11133Orientation.signs 9 0xb983b94393b8b398b943b342324093644031))).map Grid.toRows)
private def box11133_7_gram18_run0 : Option (Grid 12) := box11133_7_gram18_run0Rows.map Grid.ofRows
private theorem box11133_7_gram18_run0_eq : (box11133_7_gram16_right.bind (run row11133Orientation.signs 9 0xb983b94393b8b398b943b342324093644031)) = box11133_7_gram18_run0 := by decide +kernel

private theorem box11133_7_gram18_run : box11133_7_gram16_right.bind (run row11133Orientation.signs 9 0xb983b94393b8b398b943b342324093644031) = box11133_7_gram18_run0 :=
  box11133_7_gram18_run0_eq

def box11133_7_gram18 : Tree 12 := .close 9 0xb983b94393b8b398b943b342324093644031
private theorem box11133_7_gram18_checked : box11133_7_gram18.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box11133_7_gram18_run (by decide +kernel)

def box11133_7_gram16 : Tree 12 := .split 0 0x0 3 4 (41406591414916) box11133_7_gram17 box11133_7_gram18
private theorem box11133_7_gram16_checked : box11133_7_gram16.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box11133_7_gram16_run box11133_7_gram16_left_eq box11133_7_gram16_right_eq box11133_7_gram17_checked box11133_7_gram18_checked

private theorem box11133_7_gram19_run : box11133_7_gram15_right.bind (run row11133Orientation.signs 0 0x0) = box11133_7_gram15_right :=
  run_from_zero row11133Orientation.signs 0 box11133_7_gram15_right

private def box11133_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram15_right 0 0 3 4 (41406591414916) false).map Grid.toRows)
private def box11133_7_gram19_left : Option (Grid 12) := box11133_7_gram19_leftRows.map Grid.ofRows
private theorem box11133_7_gram19_left_eq : splitChild? row11133Orientation.signs box11133_7_gram15_right 0 0 3 4 (41406591414916) false = box11133_7_gram19_left := by decide +kernel

private def box11133_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram15_right 0 0 3 4 (41406591414916) true).map Grid.toRows)
private def box11133_7_gram19_right : Option (Grid 12) := box11133_7_gram19_rightRows.map Grid.ofRows
private theorem box11133_7_gram19_right_eq : splitChild? row11133Orientation.signs box11133_7_gram15_right 0 0 3 4 (41406591414916) true = box11133_7_gram19_right := by decide +kernel

private def box11133_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram19_left.bind (run row11133Orientation.signs 30 0xb1a2a142b132213032bab398a376a2b5b2a5b183b943a643b243b342a342b398a2b5b2a5b943b243b398a2b5b943b243b398b943b342324093644031))).map Grid.toRows)
private def box11133_7_gram20_run0 : Option (Grid 12) := box11133_7_gram20_run0Rows.map Grid.ofRows
private theorem box11133_7_gram20_run0_eq : (box11133_7_gram19_left.bind (run row11133Orientation.signs 30 0xb1a2a142b132213032bab398a376a2b5b2a5b183b943a643b243b342a342b398a2b5b2a5b943b243b398a2b5b943b243b398b943b342324093644031)) = box11133_7_gram20_run0 := by decide +kernel

private theorem box11133_7_gram20_run : box11133_7_gram19_left.bind (run row11133Orientation.signs 30 0xb1a2a142b132213032bab398a376a2b5b2a5b183b943a643b243b342a342b398a2b5b2a5b943b243b398a2b5b943b243b398b943b342324093644031) = box11133_7_gram20_run0 :=
  box11133_7_gram20_run0_eq

def box11133_7_gram20 : Tree 12 := .close 30 0xb1a2a142b132213032bab398a376a2b5b2a5b183b943a643b243b342a342b398a2b5b2a5b943b243b398a2b5b943b243b398b943b342324093644031
private theorem box11133_7_gram20_checked : box11133_7_gram20.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box11133_7_gram20_run (by decide +kernel)

private def box11133_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram19_right.bind (run row11133Orientation.signs 11 0xa764a67374a2a372a342a2b572634263b24332404031))).map Grid.toRows)
private def box11133_7_gram21_run0 : Option (Grid 12) := box11133_7_gram21_run0Rows.map Grid.ofRows
private theorem box11133_7_gram21_run0_eq : (box11133_7_gram19_right.bind (run row11133Orientation.signs 11 0xa764a67374a2a372a342a2b572634263b24332404031)) = box11133_7_gram21_run0 := by decide +kernel

private theorem box11133_7_gram21_run : box11133_7_gram19_right.bind (run row11133Orientation.signs 11 0xa764a67374a2a372a342a2b572634263b24332404031) = box11133_7_gram21_run0 :=
  box11133_7_gram21_run0_eq

def box11133_7_gram21 : Tree 12 := .close 11 0xa764a67374a2a372a342a2b572634263b24332404031
private theorem box11133_7_gram21_checked : box11133_7_gram21.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box11133_7_gram21_run (by decide +kernel)

def box11133_7_gram19 : Tree 12 := .split 0 0x0 3 4 (41406591414916) box11133_7_gram20 box11133_7_gram21
private theorem box11133_7_gram19_checked : box11133_7_gram19.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box11133_7_gram19_run box11133_7_gram19_left_eq box11133_7_gram19_right_eq box11133_7_gram20_checked box11133_7_gram21_checked

def box11133_7_gram15 : Tree 12 := .split 0 0x0 3 6 (90745389818228) box11133_7_gram16 box11133_7_gram19
private theorem box11133_7_gram15_checked : box11133_7_gram15.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box11133_7_gram15_run box11133_7_gram15_left_eq box11133_7_gram15_right_eq box11133_7_gram16_checked box11133_7_gram19_checked

private def box11133_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram14_right.bind (run row11133Orientation.signs 8 0x324042639243b043b342324093644031))).map Grid.toRows)
private def box11133_7_gram22_run0 : Option (Grid 12) := box11133_7_gram22_run0Rows.map Grid.ofRows
private theorem box11133_7_gram22_run0_eq : (box11133_7_gram14_right.bind (run row11133Orientation.signs 8 0x324042639243b043b342324093644031)) = box11133_7_gram22_run0 := by decide +kernel

private theorem box11133_7_gram22_run : box11133_7_gram14_right.bind (run row11133Orientation.signs 8 0x324042639243b043b342324093644031) = box11133_7_gram22_run0 :=
  box11133_7_gram22_run0_eq

private def box11133_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram22_run0 0 0 3 6 (90614418554116) false).map Grid.toRows)
private def box11133_7_gram22_left : Option (Grid 12) := box11133_7_gram22_leftRows.map Grid.ofRows
private theorem box11133_7_gram22_left_eq : splitChild? row11133Orientation.signs box11133_7_gram22_run0 0 0 3 6 (90614418554116) false = box11133_7_gram22_left := by decide +kernel

private def box11133_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram22_run0 0 0 3 6 (90614418554116) true).map Grid.toRows)
private def box11133_7_gram22_right : Option (Grid 12) := box11133_7_gram22_rightRows.map Grid.ofRows
private theorem box11133_7_gram22_right_eq : splitChild? row11133Orientation.signs box11133_7_gram22_run0 0 0 3 6 (90614418554116) true = box11133_7_gram22_right := by decide +kernel

private def box11133_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram22_left.bind (run row11133Orientation.signs 32 0xb386b3a563758694a3b253725362b652a342653284b08490b240b398b9a75376a2b5b2a5a253b243b04380435362b7426532849053bab398b9a790437462936253629062b742a342b0426042743260323240743092647263426370636031))).map Grid.toRows)
private def box11133_7_gram23_run0 : Option (Grid 12) := box11133_7_gram23_run0Rows.map Grid.ofRows
private theorem box11133_7_gram23_run0_eq : (box11133_7_gram22_left.bind (run row11133Orientation.signs 32 0xb386b3a563758694a3b253725362b652a342653284b08490b240b398b9a75376a2b5b2a5a253b243b04380435362b7426532849053bab398b9a790437462936253629062b742a342b0426042743260323240743092647263426370636031)) = box11133_7_gram23_run0 := by decide +kernel

private def box11133_7_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram23_run0.bind (run row11133Orientation.signs 15 0xb386b3a563758694a3b253725362b652a342653284b08490b240b398b9a7))).map Grid.toRows)
private def box11133_7_gram23_run32 : Option (Grid 12) := box11133_7_gram23_run32Rows.map Grid.ofRows
private theorem box11133_7_gram23_run32_eq : (box11133_7_gram23_run0.bind (run row11133Orientation.signs 15 0xb386b3a563758694a3b253725362b652a342653284b08490b240b398b9a7)) = box11133_7_gram23_run32 := by decide +kernel

private theorem box11133_7_gram23_run : box11133_7_gram22_left.bind (run row11133Orientation.signs 47 0xb386b3a563758694a3b253725362b652a342653284b08490b240b398b9a75376a2b5b2a5a253b243b04380435362b7426532849053bab398b9a790437462936253629062b742a342b0426042743260323240743092647263426370636031) = box11133_7_gram23_run32 :=
  run_from_eq row11133Orientation.signs 32 15 0xb386b3a563758694a3b253725362b652a342653284b08490b240b398b9a75376a2b5b2a5a253b243b04380435362b7426532849053bab398b9a790437462936253629062b742a342b0426042743260323240743092647263426370636031 box11133_7_gram23_run0_eq (box11133_7_gram23_run32_eq)

def box11133_7_gram23 : Tree 12 := .close 47 0xb386b3a563758694a3b253725362b652a342653284b08490b240b398b9a75376a2b5b2a5a253b243b04380435362b7426532849053bab398b9a790437462936253629062b742a342b0426042743260323240743092647263426370636031
private theorem box11133_7_gram23_checked : box11133_7_gram23.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box11133_7_gram23_run (by decide +kernel)

private def box11133_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram22_right.bind (run row11133Orientation.signs 4 0x3120326421434362))).map Grid.toRows)
private def box11133_7_gram24_run0 : Option (Grid 12) := box11133_7_gram24_run0Rows.map Grid.ofRows
private theorem box11133_7_gram24_run0_eq : (box11133_7_gram22_right.bind (run row11133Orientation.signs 4 0x3120326421434362)) = box11133_7_gram24_run0 := by decide +kernel

private theorem box11133_7_gram24_run : box11133_7_gram22_right.bind (run row11133Orientation.signs 4 0x3120326421434362) = box11133_7_gram24_run0 :=
  box11133_7_gram24_run0_eq

def box11133_7_gram24 : Tree 12 := .close 4 0x3120326421434362
private theorem box11133_7_gram24_checked : box11133_7_gram24.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box11133_7_gram24_run (by decide +kernel)

def box11133_7_gram22 : Tree 12 := .split 8 0x324042639243b043b342324093644031 3 6 (90614418554116) box11133_7_gram23 box11133_7_gram24
private theorem box11133_7_gram22_checked : box11133_7_gram22.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box11133_7_gram22_run box11133_7_gram22_left_eq box11133_7_gram22_right_eq box11133_7_gram23_checked box11133_7_gram24_checked

def box11133_7_gram14 : Tree 12 := .split 0 0x0 3 4 (61666581357052) box11133_7_gram15 box11133_7_gram22
private theorem box11133_7_gram14_checked : box11133_7_gram14.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box11133_7_gram14_run box11133_7_gram14_left_eq box11133_7_gram14_right_eq box11133_7_gram15_checked box11133_7_gram22_checked

def box11133_7_gram2 : Tree 12 := .split 2 0x32102140 3 6 (67545793703079) box11133_7_gram3 box11133_7_gram14
private theorem box11133_7_gram2_checked : box11133_7_gram2.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box11133_7_gram2_run box11133_7_gram2_left_eq box11133_7_gram2_right_eq box11133_7_gram3_checked box11133_7_gram14_checked

private def box11133_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram1_right.bind (run row11133Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11133_7_gram25_run0 : Option (Grid 12) := box11133_7_gram25_run0Rows.map Grid.ofRows
private theorem box11133_7_gram25_run0_eq : (box11133_7_gram1_right.bind (run row11133Orientation.signs 1 0x3041)) = box11133_7_gram25_run0 := by decide +kernel

private theorem box11133_7_gram25_run : box11133_7_gram1_right.bind (run row11133Orientation.signs 1 0x3041) = box11133_7_gram25_run0 :=
  box11133_7_gram25_run0_eq

def box11133_7_gram25 : Tree 12 := .close 1 0x3041
private theorem box11133_7_gram25_checked : box11133_7_gram25.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box11133_7_gram25_run (by decide +kernel)

def box11133_7_gram1 : Tree 12 := .split 0 0x0 3 4 (102186561241324) box11133_7_gram2 box11133_7_gram25
private theorem box11133_7_gram1_checked : box11133_7_gram1.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box11133_7_gram1_run box11133_7_gram1_left_eq box11133_7_gram1_right_eq box11133_7_gram2_checked box11133_7_gram25_checked

private def box11133_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram0_right.bind (run row11133Orientation.signs 2 0xa6434361))).map Grid.toRows)
private def box11133_7_gram26_run0 : Option (Grid 12) := box11133_7_gram26_run0Rows.map Grid.ofRows
private theorem box11133_7_gram26_run0_eq : (box11133_7_gram0_right.bind (run row11133Orientation.signs 2 0xa6434361)) = box11133_7_gram26_run0 := by decide +kernel

private theorem box11133_7_gram26_run : box11133_7_gram0_right.bind (run row11133Orientation.signs 2 0xa6434361) = box11133_7_gram26_run0 :=
  box11133_7_gram26_run0_eq

private def box11133_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram26_run0 0 0 3 4 (73810739464622) false).map Grid.toRows)
private def box11133_7_gram26_left : Option (Grid 12) := box11133_7_gram26_leftRows.map Grid.ofRows
private theorem box11133_7_gram26_left_eq : splitChild? row11133Orientation.signs box11133_7_gram26_run0 0 0 3 4 (73810739464622) false = box11133_7_gram26_left := by decide +kernel

private def box11133_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram26_run0 0 0 3 4 (73810739464622) true).map Grid.toRows)
private def box11133_7_gram26_right : Option (Grid 12) := box11133_7_gram26_rightRows.map Grid.ofRows
private theorem box11133_7_gram26_right_eq : splitChild? row11133Orientation.signs box11133_7_gram26_run0 0 0 3 4 (73810739464622) true = box11133_7_gram26_right := by decide +kernel

private def box11133_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram26_left.bind (run row11133Orientation.signs 6 0x321021303210213063943264))).map Grid.toRows)
private def box11133_7_gram27_run0 : Option (Grid 12) := box11133_7_gram27_run0Rows.map Grid.ofRows
private theorem box11133_7_gram27_run0_eq : (box11133_7_gram26_left.bind (run row11133Orientation.signs 6 0x321021303210213063943264)) = box11133_7_gram27_run0 := by decide +kernel

private theorem box11133_7_gram27_run : box11133_7_gram26_left.bind (run row11133Orientation.signs 6 0x321021303210213063943264) = box11133_7_gram27_run0 :=
  box11133_7_gram27_run0_eq

private def box11133_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram27_run0 0 0 3 6 (143312871756569) false).map Grid.toRows)
private def box11133_7_gram27_left : Option (Grid 12) := box11133_7_gram27_leftRows.map Grid.ofRows
private theorem box11133_7_gram27_left_eq : splitChild? row11133Orientation.signs box11133_7_gram27_run0 0 0 3 6 (143312871756569) false = box11133_7_gram27_left := by decide +kernel

private def box11133_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram27_run0 0 0 3 6 (143312871756569) true).map Grid.toRows)
private def box11133_7_gram27_right : Option (Grid 12) := box11133_7_gram27_rightRows.map Grid.ofRows
private theorem box11133_7_gram27_right_eq : splitChild? row11133Orientation.signs box11133_7_gram27_run0 0 0 3 6 (143312871756569) true = box11133_7_gram27_right := by decide +kernel

private def box11133_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram27_left.bind (run row11133Orientation.signs 2 0xa3768163))).map Grid.toRows)
private def box11133_7_gram28_run0 : Option (Grid 12) := box11133_7_gram28_run0Rows.map Grid.ofRows
private theorem box11133_7_gram28_run0_eq : (box11133_7_gram27_left.bind (run row11133Orientation.signs 2 0xa3768163)) = box11133_7_gram28_run0 := by decide +kernel

private theorem box11133_7_gram28_run : box11133_7_gram27_left.bind (run row11133Orientation.signs 2 0xa3768163) = box11133_7_gram28_run0 :=
  box11133_7_gram28_run0_eq

private def box11133_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram28_run0 0 0 3 4 (47478670468701) false).map Grid.toRows)
private def box11133_7_gram28_left : Option (Grid 12) := box11133_7_gram28_leftRows.map Grid.ofRows
private theorem box11133_7_gram28_left_eq : splitChild? row11133Orientation.signs box11133_7_gram28_run0 0 0 3 4 (47478670468701) false = box11133_7_gram28_left := by decide +kernel

private def box11133_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram28_run0 0 0 3 4 (47478670468701) true).map Grid.toRows)
private def box11133_7_gram28_right : Option (Grid 12) := box11133_7_gram28_rightRows.map Grid.ofRows
private theorem box11133_7_gram28_right_eq : splitChild? row11133Orientation.signs box11133_7_gram28_run0 0 0 3 4 (47478670468701) true = box11133_7_gram28_right := by decide +kernel

private def box11133_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram28_left.bind (run row11133Orientation.signs 7 0xb1839083b143b342324093644031))).map Grid.toRows)
private def box11133_7_gram29_run0 : Option (Grid 12) := box11133_7_gram29_run0Rows.map Grid.ofRows
private theorem box11133_7_gram29_run0_eq : (box11133_7_gram28_left.bind (run row11133Orientation.signs 7 0xb1839083b143b342324093644031)) = box11133_7_gram29_run0 := by decide +kernel

private theorem box11133_7_gram29_run : box11133_7_gram28_left.bind (run row11133Orientation.signs 7 0xb1839083b143b342324093644031) = box11133_7_gram29_run0 :=
  box11133_7_gram29_run0_eq

private def box11133_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram29_run0 0 0 3 6 (128628928844973) false).map Grid.toRows)
private def box11133_7_gram29_left : Option (Grid 12) := box11133_7_gram29_leftRows.map Grid.ofRows
private theorem box11133_7_gram29_left_eq : splitChild? row11133Orientation.signs box11133_7_gram29_run0 0 0 3 6 (128628928844973) false = box11133_7_gram29_left := by decide +kernel

private def box11133_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram29_run0 0 0 3 6 (128628928844973) true).map Grid.toRows)
private def box11133_7_gram29_right : Option (Grid 12) := box11133_7_gram29_rightRows.map Grid.ofRows
private theorem box11133_7_gram29_right_eq : splitChild? row11133Orientation.signs box11133_7_gram29_run0 0 0 3 6 (128628928844973) true = box11133_7_gram29_right := by decide +kernel

private theorem box11133_7_gram30_run : box11133_7_gram29_left.bind (run row11133Orientation.signs 0 0x0) = box11133_7_gram29_left :=
  run_from_zero row11133Orientation.signs 0 box11133_7_gram29_left

private def box11133_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram29_left 0 0 3 4 (34312635970740) false).map Grid.toRows)
private def box11133_7_gram30_left : Option (Grid 12) := box11133_7_gram30_leftRows.map Grid.ofRows
private theorem box11133_7_gram30_left_eq : splitChild? row11133Orientation.signs box11133_7_gram29_left 0 0 3 4 (34312635970740) false = box11133_7_gram30_left := by decide +kernel

private def box11133_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_7_gram29_left 0 0 3 4 (34312635970740) true).map Grid.toRows)
private def box11133_7_gram30_right : Option (Grid 12) := box11133_7_gram30_rightRows.map Grid.ofRows
private theorem box11133_7_gram30_right_eq : splitChild? row11133Orientation.signs box11133_7_gram29_left 0 0 3 4 (34312635970740) true = box11133_7_gram30_right := by decide +kernel

private def box11133_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram30_left.bind (run row11133Orientation.signs 20 0x32a6a2b5b2a5a673b243a342b398a397a2b5b2a5b943b243b398a2b5b943b243b342324093644031))).map Grid.toRows)
private def box11133_7_gram31_run0 : Option (Grid 12) := box11133_7_gram31_run0Rows.map Grid.ofRows
private theorem box11133_7_gram31_run0_eq : (box11133_7_gram30_left.bind (run row11133Orientation.signs 20 0x32a6a2b5b2a5a673b243a342b398a397a2b5b2a5b943b243b398a2b5b943b243b342324093644031)) = box11133_7_gram31_run0 := by decide +kernel

private theorem box11133_7_gram31_run : box11133_7_gram30_left.bind (run row11133Orientation.signs 20 0x32a6a2b5b2a5a673b243a342b398a397a2b5b2a5b943b243b398a2b5b943b243b342324093644031) = box11133_7_gram31_run0 :=
  box11133_7_gram31_run0_eq

def box11133_7_gram31 : Tree 12 := .close 20 0x32a6a2b5b2a5a673b243a342b398a397a2b5b2a5b943b243b398a2b5b943b243b342324093644031
private theorem box11133_7_gram31_checked : box11133_7_gram31.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box11133_7_gram31_run (by decide +kernel)

private def box11133_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram30_right.bind (run row11133Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11133_7_gram32_run0 : Option (Grid 12) := box11133_7_gram32_run0Rows.map Grid.ofRows
private theorem box11133_7_gram32_run0_eq : (box11133_7_gram30_right.bind (run row11133Orientation.signs 3 0x432032644031)) = box11133_7_gram32_run0 := by decide +kernel

private theorem box11133_7_gram32_run : box11133_7_gram30_right.bind (run row11133Orientation.signs 3 0x432032644031) = box11133_7_gram32_run0 :=
  box11133_7_gram32_run0_eq

def box11133_7_gram32 : Tree 12 := .close 3 0x432032644031
private theorem box11133_7_gram32_checked : box11133_7_gram32.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box11133_7_gram32_run (by decide +kernel)

def box11133_7_gram30 : Tree 12 := .split 0 0x0 3 4 (34312635970740) box11133_7_gram31 box11133_7_gram32
private theorem box11133_7_gram30_checked : box11133_7_gram30.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box11133_7_gram30_run box11133_7_gram30_left_eq box11133_7_gram30_right_eq box11133_7_gram31_checked box11133_7_gram32_checked

private def box11133_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram29_right.bind (run row11133Orientation.signs 32 0x7253724374a25372536265325320321072ba5376a2b5b2a57263504365324032b271b721213053203210a2b554a3b1835463726365435472b3427432b271b7212130532032105097726390439562b142213053a7a39793643264706392436031))).map Grid.toRows)
private def box11133_7_gram33_run0 : Option (Grid 12) := box11133_7_gram33_run0Rows.map Grid.ofRows
private theorem box11133_7_gram33_run0_eq : (box11133_7_gram29_right.bind (run row11133Orientation.signs 32 0x7253724374a25372536265325320321072ba5376a2b5b2a57263504365324032b271b721213053203210a2b554a3b1835463726365435472b3427432b271b7212130532032105097726390439562b142213053a7a39793643264706392436031)) = box11133_7_gram33_run0 := by decide +kernel

private def box11133_7_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram33_run0.bind (run row11133Orientation.signs 16 0x7253724374a25372536265325320321072ba5376a2b5b2a57263504365324032))).map Grid.toRows)
private def box11133_7_gram33_run32 : Option (Grid 12) := box11133_7_gram33_run32Rows.map Grid.ofRows
private theorem box11133_7_gram33_run32_eq : (box11133_7_gram33_run0.bind (run row11133Orientation.signs 16 0x7253724374a25372536265325320321072ba5376a2b5b2a57263504365324032)) = box11133_7_gram33_run32 := by decide +kernel

private theorem box11133_7_gram33_run : box11133_7_gram29_right.bind (run row11133Orientation.signs 48 0x7253724374a25372536265325320321072ba5376a2b5b2a57263504365324032b271b721213053203210a2b554a3b1835463726365435472b3427432b271b7212130532032105097726390439562b142213053a7a39793643264706392436031) = box11133_7_gram33_run32 :=
  run_from_eq row11133Orientation.signs 32 16 0x7253724374a25372536265325320321072ba5376a2b5b2a57263504365324032b271b721213053203210a2b554a3b1835463726365435472b3427432b271b7212130532032105097726390439562b142213053a7a39793643264706392436031 box11133_7_gram33_run0_eq (box11133_7_gram33_run32_eq)

def box11133_7_gram33 : Tree 12 := .close 48 0x7253724374a25372536265325320321072ba5376a2b5b2a57263504365324032b271b721213053203210a2b554a3b1835463726365435472b3427432b271b7212130532032105097726390439562b142213053a7a39793643264706392436031
private theorem box11133_7_gram33_checked : box11133_7_gram33.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram29_right = true :=
  Tree.checkToFrom_close_eq box11133_7_gram33_run (by decide +kernel)

def box11133_7_gram29 : Tree 12 := .split 7 0xb1839083b143b342324093644031 3 6 (128628928844973) box11133_7_gram30 box11133_7_gram33
private theorem box11133_7_gram29_checked : box11133_7_gram29.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram28_left = true :=
  Tree.checkToFrom_split_eq box11133_7_gram29_run box11133_7_gram29_left_eq box11133_7_gram29_right_eq box11133_7_gram30_checked box11133_7_gram33_checked

private def box11133_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram28_right.bind (run row11133Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11133_7_gram34_run0 : Option (Grid 12) := box11133_7_gram34_run0Rows.map Grid.ofRows
private theorem box11133_7_gram34_run0_eq : (box11133_7_gram28_right.bind (run row11133Orientation.signs 3 0x432032644031)) = box11133_7_gram34_run0 := by decide +kernel

private theorem box11133_7_gram34_run : box11133_7_gram28_right.bind (run row11133Orientation.signs 3 0x432032644031) = box11133_7_gram34_run0 :=
  box11133_7_gram34_run0_eq

def box11133_7_gram34 : Tree 12 := .close 3 0x432032644031
private theorem box11133_7_gram34_checked : box11133_7_gram34.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box11133_7_gram34_run (by decide +kernel)

def box11133_7_gram28 : Tree 12 := .split 2 0xa3768163 3 4 (47478670468701) box11133_7_gram29 box11133_7_gram34
private theorem box11133_7_gram28_checked : box11133_7_gram28.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram27_left = true :=
  Tree.checkToFrom_split_eq box11133_7_gram28_run box11133_7_gram28_left_eq box11133_7_gram28_right_eq box11133_7_gram29_checked box11133_7_gram34_checked

private def box11133_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram27_right.bind (run row11133Orientation.signs 32 0x10535372507250327261613021305320321053a7a3975097a96493643264a67370639043906250626032924132414031432121303210a397639493643264608391632163a64343623261))).map Grid.toRows)
private def box11133_7_gram35_run0 : Option (Grid 12) := box11133_7_gram35_run0Rows.map Grid.ofRows
private theorem box11133_7_gram35_run0_eq : (box11133_7_gram27_right.bind (run row11133Orientation.signs 32 0x10535372507250327261613021305320321053a7a3975097a96493643264a67370639043906250626032924132414031432121303210a397639493643264608391632163a64343623261)) = box11133_7_gram35_run0 := by decide +kernel

private def box11133_7_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram35_run0.bind (run row11133Orientation.signs 5 0x10535372507250327261))).map Grid.toRows)
private def box11133_7_gram35_run32 : Option (Grid 12) := box11133_7_gram35_run32Rows.map Grid.ofRows
private theorem box11133_7_gram35_run32_eq : (box11133_7_gram35_run0.bind (run row11133Orientation.signs 5 0x10535372507250327261)) = box11133_7_gram35_run32 := by decide +kernel

private theorem box11133_7_gram35_run : box11133_7_gram27_right.bind (run row11133Orientation.signs 37 0x10535372507250327261613021305320321053a7a3975097a96493643264a67370639043906250626032924132414031432121303210a397639493643264608391632163a64343623261) = box11133_7_gram35_run32 :=
  run_from_eq row11133Orientation.signs 32 5 0x10535372507250327261613021305320321053a7a3975097a96493643264a67370639043906250626032924132414031432121303210a397639493643264608391632163a64343623261 box11133_7_gram35_run0_eq (box11133_7_gram35_run32_eq)

def box11133_7_gram35 : Tree 12 := .close 37 0x10535372507250327261613021305320321053a7a3975097a96493643264a67370639043906250626032924132414031432121303210a397639493643264608391632163a64343623261
private theorem box11133_7_gram35_checked : box11133_7_gram35.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram27_right = true :=
  Tree.checkToFrom_close_eq box11133_7_gram35_run (by decide +kernel)

def box11133_7_gram27 : Tree 12 := .split 6 0x321021303210213063943264 3 6 (143312871756569) box11133_7_gram28 box11133_7_gram35
private theorem box11133_7_gram27_checked : box11133_7_gram27.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram26_left = true :=
  Tree.checkToFrom_split_eq box11133_7_gram27_run box11133_7_gram27_left_eq box11133_7_gram27_right_eq box11133_7_gram28_checked box11133_7_gram35_checked

private def box11133_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_7_gram26_right.bind (run row11133Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11133_7_gram36_run0 : Option (Grid 12) := box11133_7_gram36_run0Rows.map Grid.ofRows
private theorem box11133_7_gram36_run0_eq : (box11133_7_gram26_right.bind (run row11133Orientation.signs 2 0x31203264)) = box11133_7_gram36_run0 := by decide +kernel

private theorem box11133_7_gram36_run : box11133_7_gram26_right.bind (run row11133Orientation.signs 2 0x31203264) = box11133_7_gram36_run0 :=
  box11133_7_gram36_run0_eq

def box11133_7_gram36 : Tree 12 := .close 2 0x31203264
private theorem box11133_7_gram36_checked : box11133_7_gram36.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box11133_7_gram36_run (by decide +kernel)

def box11133_7_gram26 : Tree 12 := .split 2 0xa6434361 3 4 (73810739464622) box11133_7_gram27 box11133_7_gram36
private theorem box11133_7_gram26_checked : box11133_7_gram26.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box11133_7_gram26_run box11133_7_gram26_left_eq box11133_7_gram26_right_eq box11133_7_gram27_checked box11133_7_gram36_checked

def box11133_7_gram0 : Tree 12 := .split 11 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a595a7a2b5b2a5b042 3 6 (113944985933378) box11133_7_gram1 box11133_7_gram26
private theorem box11133_7_gram0_checked : box11133_7_gram0.checkToFrom row11133Orientation.signs (fun _ => false) box11133_7_start = true :=
  Tree.checkToFrom_split_eq box11133_7_gram0_run box11133_7_gram0_left_eq box11133_7_gram0_right_eq box11133_7_gram1_checked box11133_7_gram26_checked

def box11133_7 : CoherenceTree 12 := .box box11133_7_gram0

theorem box11133_7_checked : box11133_7.withAngles row11133Pattern row11133Orientation.signs row11133Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11133Pattern) (s := row11133Orientation.signs) (cuts := row11133Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11133_7_gram0)
    box11133_7_start_eq box11133_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
