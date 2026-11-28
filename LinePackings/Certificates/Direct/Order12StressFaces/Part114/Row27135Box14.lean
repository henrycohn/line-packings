module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27135 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27135_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27135Pattern row27135Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27135_14_start : Option (Grid 12) := box27135_14_startRows.map Grid.ofRows
private theorem box27135_14_start_eq : (some (angleStart row27135Pattern row27135Cuts (208959985835573, 209329421742506))) = box27135_14_start := by decide +kernel

private def box27135_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_start.bind (run row27135Orientation.signs 10 0x21303210213032102130321064a9a04390412130))).map Grid.toRows)
private def box27135_14_gram0_run0 : Option (Grid 12) := box27135_14_gram0_run0Rows.map Grid.ofRows
private theorem box27135_14_gram0_run0_eq : (box27135_14_start.bind (run row27135Orientation.signs 10 0x21303210213032102130321064a9a04390412130)) = box27135_14_gram0_run0 := by decide +kernel

private theorem box27135_14_gram0_run : box27135_14_start.bind (run row27135Orientation.signs 10 0x21303210213032102130321064a9a04390412130) = box27135_14_gram0_run0 :=
  box27135_14_gram0_run0_eq

private def box27135_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram0_run0 0 0 0 9 (-61407407992895) false).map Grid.toRows)
private def box27135_14_gram0_left : Option (Grid 12) := box27135_14_gram0_leftRows.map Grid.ofRows
private theorem box27135_14_gram0_left_eq : splitChild? row27135Orientation.signs box27135_14_gram0_run0 0 0 0 9 (-61407407992895) false = box27135_14_gram0_left := by decide +kernel

private def box27135_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram0_run0 0 0 0 9 (-61407407992895) true).map Grid.toRows)
private def box27135_14_gram0_right : Option (Grid 12) := box27135_14_gram0_rightRows.map Grid.ofRows
private theorem box27135_14_gram0_right_eq : splitChild? row27135Orientation.signs box27135_14_gram0_run0 0 0 0 9 (-61407407992895) true = box27135_14_gram0_right := by decide +kernel

private theorem box27135_14_gram1_run : box27135_14_gram0_left.bind (run row27135Orientation.signs 0 0x0) = box27135_14_gram0_left :=
  run_from_zero row27135Orientation.signs 0 box27135_14_gram0_left

private def box27135_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram0_left 0 0 4 6 (-103904103528703) false).map Grid.toRows)
private def box27135_14_gram1_left : Option (Grid 12) := box27135_14_gram1_leftRows.map Grid.ofRows
private theorem box27135_14_gram1_left_eq : splitChild? row27135Orientation.signs box27135_14_gram0_left 0 0 4 6 (-103904103528703) false = box27135_14_gram1_left := by decide +kernel

private def box27135_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram0_left 0 0 4 6 (-103904103528703) true).map Grid.toRows)
private def box27135_14_gram1_right : Option (Grid 12) := box27135_14_gram1_rightRows.map Grid.ofRows
private theorem box27135_14_gram1_right_eq : splitChild? row27135Orientation.signs box27135_14_gram0_left 0 0 4 6 (-103904103528703) true = box27135_14_gram1_right := by decide +kernel

private def box27135_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram1_left.bind (run row27135Orientation.signs 10 0x43213240214042a6429664a992a6a69464a9a694))).map Grid.toRows)
private def box27135_14_gram2_run0 : Option (Grid 12) := box27135_14_gram2_run0Rows.map Grid.ofRows
private theorem box27135_14_gram2_run0_eq : (box27135_14_gram1_left.bind (run row27135Orientation.signs 10 0x43213240214042a6429664a992a6a69464a9a694)) = box27135_14_gram2_run0 := by decide +kernel

private theorem box27135_14_gram2_run : box27135_14_gram1_left.bind (run row27135Orientation.signs 10 0x43213240214042a6429664a992a6a69464a9a694) = box27135_14_gram2_run0 :=
  box27135_14_gram2_run0_eq

def box27135_14_gram2 : Tree 12 := .close 10 0x43213240214042a6429664a992a6a69464a9a694
private theorem box27135_14_gram2_checked : box27135_14_gram2.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box27135_14_gram2_run (by decide +kernel)

private theorem box27135_14_gram3_run : box27135_14_gram1_right.bind (run row27135Orientation.signs 0 0x0) = box27135_14_gram1_right :=
  run_from_zero row27135Orientation.signs 0 box27135_14_gram1_right

private def box27135_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram1_right 0 0 0 9 (-110380082677177) false).map Grid.toRows)
private def box27135_14_gram3_left : Option (Grid 12) := box27135_14_gram3_leftRows.map Grid.ofRows
private theorem box27135_14_gram3_left_eq : splitChild? row27135Orientation.signs box27135_14_gram1_right 0 0 0 9 (-110380082677177) false = box27135_14_gram3_left := by decide +kernel

private def box27135_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram1_right 0 0 0 9 (-110380082677177) true).map Grid.toRows)
private def box27135_14_gram3_right : Option (Grid 12) := box27135_14_gram3_rightRows.map Grid.ofRows
private theorem box27135_14_gram3_right_eq : splitChild? row27135Orientation.signs box27135_14_gram1_right 0 0 0 9 (-110380082677177) true = box27135_14_gram3_right := by decide +kernel

private def box27135_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram3_left.bind (run row27135Orientation.signs 1 0x6094))).map Grid.toRows)
private def box27135_14_gram4_run0 : Option (Grid 12) := box27135_14_gram4_run0Rows.map Grid.ofRows
private theorem box27135_14_gram4_run0_eq : (box27135_14_gram3_left.bind (run row27135Orientation.signs 1 0x6094)) = box27135_14_gram4_run0 := by decide +kernel

private theorem box27135_14_gram4_run : box27135_14_gram3_left.bind (run row27135Orientation.signs 1 0x6094) = box27135_14_gram4_run0 :=
  box27135_14_gram4_run0_eq

private def box27135_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram4_run0 0 0 4 6 (-66341232893707) false).map Grid.toRows)
private def box27135_14_gram4_left : Option (Grid 12) := box27135_14_gram4_leftRows.map Grid.ofRows
private theorem box27135_14_gram4_left_eq : splitChild? row27135Orientation.signs box27135_14_gram4_run0 0 0 4 6 (-66341232893707) false = box27135_14_gram4_left := by decide +kernel

private def box27135_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram4_run0 0 0 4 6 (-66341232893707) true).map Grid.toRows)
private def box27135_14_gram4_right : Option (Grid 12) := box27135_14_gram4_rightRows.map Grid.ofRows
private theorem box27135_14_gram4_right_eq : splitChild? row27135Orientation.signs box27135_14_gram4_run0 0 0 4 6 (-66341232893707) true = box27135_14_gram4_right := by decide +kernel

private def box27135_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram4_left.bind (run row27135Orientation.signs 1 0xa694))).map Grid.toRows)
private def box27135_14_gram5_run0 : Option (Grid 12) := box27135_14_gram5_run0Rows.map Grid.ofRows
private theorem box27135_14_gram5_run0_eq : (box27135_14_gram4_left.bind (run row27135Orientation.signs 1 0xa694)) = box27135_14_gram5_run0 := by decide +kernel

private theorem box27135_14_gram5_run : box27135_14_gram4_left.bind (run row27135Orientation.signs 1 0xa694) = box27135_14_gram5_run0 :=
  box27135_14_gram5_run0_eq

private def box27135_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram5_run0 0 0 0 9 (-130584552864780) false).map Grid.toRows)
private def box27135_14_gram5_left : Option (Grid 12) := box27135_14_gram5_leftRows.map Grid.ofRows
private theorem box27135_14_gram5_left_eq : splitChild? row27135Orientation.signs box27135_14_gram5_run0 0 0 0 9 (-130584552864780) false = box27135_14_gram5_left := by decide +kernel

private def box27135_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram5_run0 0 0 0 9 (-130584552864780) true).map Grid.toRows)
private def box27135_14_gram5_right : Option (Grid 12) := box27135_14_gram5_rightRows.map Grid.ofRows
private theorem box27135_14_gram5_right_eq : splitChild? row27135Orientation.signs box27135_14_gram5_run0 0 0 0 9 (-130584552864780) true = box27135_14_gram5_right := by decide +kernel

private def box27135_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram5_left.bind (run row27135Orientation.signs 1 0x9140))).map Grid.toRows)
private def box27135_14_gram6_run0 : Option (Grid 12) := box27135_14_gram6_run0Rows.map Grid.ofRows
private theorem box27135_14_gram6_run0_eq : (box27135_14_gram5_left.bind (run row27135Orientation.signs 1 0x9140)) = box27135_14_gram6_run0 := by decide +kernel

private theorem box27135_14_gram6_run : box27135_14_gram5_left.bind (run row27135Orientation.signs 1 0x9140) = box27135_14_gram6_run0 :=
  box27135_14_gram6_run0_eq

def box27135_14_gram6 : Tree 12 := .close 1 0x9140
private theorem box27135_14_gram6_checked : box27135_14_gram6.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box27135_14_gram6_run (by decide +kernel)

private theorem box27135_14_gram7_run : box27135_14_gram5_right.bind (run row27135Orientation.signs 0 0x0) = box27135_14_gram5_right :=
  run_from_zero row27135Orientation.signs 0 box27135_14_gram5_right

private def box27135_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram5_right 0 0 4 6 (-85122668211205) false).map Grid.toRows)
private def box27135_14_gram7_left : Option (Grid 12) := box27135_14_gram7_leftRows.map Grid.ofRows
private theorem box27135_14_gram7_left_eq : splitChild? row27135Orientation.signs box27135_14_gram5_right 0 0 4 6 (-85122668211205) false = box27135_14_gram7_left := by decide +kernel

private def box27135_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram5_right 0 0 4 6 (-85122668211205) true).map Grid.toRows)
private def box27135_14_gram7_right : Option (Grid 12) := box27135_14_gram7_rightRows.map Grid.ofRows
private theorem box27135_14_gram7_right_eq : splitChild? row27135Orientation.signs box27135_14_gram5_right 0 0 4 6 (-85122668211205) true = box27135_14_gram7_right := by decide +kernel

private def box27135_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram7_left.bind (run row27135Orientation.signs 7 0x906260a4a062a264429692a6a694))).map Grid.toRows)
private def box27135_14_gram8_run0 : Option (Grid 12) := box27135_14_gram8_run0Rows.map Grid.ofRows
private theorem box27135_14_gram8_run0_eq : (box27135_14_gram7_left.bind (run row27135Orientation.signs 7 0x906260a4a062a264429692a6a694)) = box27135_14_gram8_run0 := by decide +kernel

private theorem box27135_14_gram8_run : box27135_14_gram7_left.bind (run row27135Orientation.signs 7 0x906260a4a062a264429692a6a694) = box27135_14_gram8_run0 :=
  box27135_14_gram8_run0_eq

def box27135_14_gram8 : Tree 12 := .close 7 0x906260a4a062a264429692a6a694
private theorem box27135_14_gram8_checked : box27135_14_gram8.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box27135_14_gram8_run (by decide +kernel)

private def box27135_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram7_right.bind (run row27135Orientation.signs 8 0x906260a4a094906292a6a6946094a064))).map Grid.toRows)
private def box27135_14_gram9_run0 : Option (Grid 12) := box27135_14_gram9_run0Rows.map Grid.ofRows
private theorem box27135_14_gram9_run0_eq : (box27135_14_gram7_right.bind (run row27135Orientation.signs 8 0x906260a4a094906292a6a6946094a064)) = box27135_14_gram9_run0 := by decide +kernel

private theorem box27135_14_gram9_run : box27135_14_gram7_right.bind (run row27135Orientation.signs 8 0x906260a4a094906292a6a6946094a064) = box27135_14_gram9_run0 :=
  box27135_14_gram9_run0_eq

def box27135_14_gram9 : Tree 12 := .close 8 0x906260a4a094906292a6a6946094a064
private theorem box27135_14_gram9_checked : box27135_14_gram9.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box27135_14_gram9_run (by decide +kernel)

def box27135_14_gram7 : Tree 12 := .split 0 0x0 4 6 (-85122668211205) box27135_14_gram8 box27135_14_gram9
private theorem box27135_14_gram7_checked : box27135_14_gram7.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box27135_14_gram7_run box27135_14_gram7_left_eq box27135_14_gram7_right_eq box27135_14_gram8_checked box27135_14_gram9_checked

def box27135_14_gram5 : Tree 12 := .split 1 0xa694 0 9 (-130584552864780) box27135_14_gram6 box27135_14_gram7
private theorem box27135_14_gram5_checked : box27135_14_gram5.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box27135_14_gram5_run box27135_14_gram5_left_eq box27135_14_gram5_right_eq box27135_14_gram6_checked box27135_14_gram7_checked

private def box27135_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram4_right.bind (run row27135Orientation.signs 2 0x61946094))).map Grid.toRows)
private def box27135_14_gram10_run0 : Option (Grid 12) := box27135_14_gram10_run0Rows.map Grid.ofRows
private theorem box27135_14_gram10_run0_eq : (box27135_14_gram4_right.bind (run row27135Orientation.signs 2 0x61946094)) = box27135_14_gram10_run0 := by decide +kernel

private theorem box27135_14_gram10_run : box27135_14_gram4_right.bind (run row27135Orientation.signs 2 0x61946094) = box27135_14_gram10_run0 :=
  box27135_14_gram10_run0_eq

private def box27135_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram10_run0 0 0 0 9 (-134866420019318) false).map Grid.toRows)
private def box27135_14_gram10_left : Option (Grid 12) := box27135_14_gram10_leftRows.map Grid.ofRows
private theorem box27135_14_gram10_left_eq : splitChild? row27135Orientation.signs box27135_14_gram10_run0 0 0 0 9 (-134866420019318) false = box27135_14_gram10_left := by decide +kernel

private def box27135_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram10_run0 0 0 0 9 (-134866420019318) true).map Grid.toRows)
private def box27135_14_gram10_right : Option (Grid 12) := box27135_14_gram10_rightRows.map Grid.ofRows
private theorem box27135_14_gram10_right_eq : splitChild? row27135Orientation.signs box27135_14_gram10_run0 0 0 0 9 (-134866420019318) true = box27135_14_gram10_right := by decide +kernel

private def box27135_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram10_left.bind (run row27135Orientation.signs 1 0x9140))).map Grid.toRows)
private def box27135_14_gram11_run0 : Option (Grid 12) := box27135_14_gram11_run0Rows.map Grid.ofRows
private theorem box27135_14_gram11_run0_eq : (box27135_14_gram10_left.bind (run row27135Orientation.signs 1 0x9140)) = box27135_14_gram11_run0 := by decide +kernel

private theorem box27135_14_gram11_run : box27135_14_gram10_left.bind (run row27135Orientation.signs 1 0x9140) = box27135_14_gram11_run0 :=
  box27135_14_gram11_run0_eq

def box27135_14_gram11 : Tree 12 := .close 1 0x9140
private theorem box27135_14_gram11_checked : box27135_14_gram11.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box27135_14_gram11_run (by decide +kernel)

private def box27135_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram10_right.bind (run row27135Orientation.signs 4 0x95a3a19353919340))).map Grid.toRows)
private def box27135_14_gram12_run0 : Option (Grid 12) := box27135_14_gram12_run0Rows.map Grid.ofRows
private theorem box27135_14_gram12_run0_eq : (box27135_14_gram10_right.bind (run row27135Orientation.signs 4 0x95a3a19353919340)) = box27135_14_gram12_run0 := by decide +kernel

private theorem box27135_14_gram12_run : box27135_14_gram10_right.bind (run row27135Orientation.signs 4 0x95a3a19353919340) = box27135_14_gram12_run0 :=
  box27135_14_gram12_run0_eq

private def box27135_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram12_run0 0 0 4 6 (-47559797576209) false).map Grid.toRows)
private def box27135_14_gram12_left : Option (Grid 12) := box27135_14_gram12_leftRows.map Grid.ofRows
private theorem box27135_14_gram12_left_eq : splitChild? row27135Orientation.signs box27135_14_gram12_run0 0 0 4 6 (-47559797576209) false = box27135_14_gram12_left := by decide +kernel

private def box27135_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram12_run0 0 0 4 6 (-47559797576209) true).map Grid.toRows)
private def box27135_14_gram12_right : Option (Grid 12) := box27135_14_gram12_rightRows.map Grid.ofRows
private theorem box27135_14_gram12_right_eq : splitChild? row27135Orientation.signs box27135_14_gram12_run0 0 0 4 6 (-47559797576209) true = box27135_14_gram12_right := by decide +kernel

private def box27135_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram12_left.bind (run row27135Orientation.signs 3 0xa06492a6a694))).map Grid.toRows)
private def box27135_14_gram13_run0 : Option (Grid 12) := box27135_14_gram13_run0Rows.map Grid.ofRows
private theorem box27135_14_gram13_run0_eq : (box27135_14_gram12_left.bind (run row27135Orientation.signs 3 0xa06492a6a694)) = box27135_14_gram13_run0 := by decide +kernel

private theorem box27135_14_gram13_run : box27135_14_gram12_left.bind (run row27135Orientation.signs 3 0xa06492a6a694) = box27135_14_gram13_run0 :=
  box27135_14_gram13_run0_eq

private def box27135_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram13_run0 0 0 0 9 (-122623251348248) false).map Grid.toRows)
private def box27135_14_gram13_left : Option (Grid 12) := box27135_14_gram13_leftRows.map Grid.ofRows
private theorem box27135_14_gram13_left_eq : splitChild? row27135Orientation.signs box27135_14_gram13_run0 0 0 0 9 (-122623251348248) false = box27135_14_gram13_left := by decide +kernel

private def box27135_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram13_run0 0 0 0 9 (-122623251348248) true).map Grid.toRows)
private def box27135_14_gram13_right : Option (Grid 12) := box27135_14_gram13_rightRows.map Grid.ofRows
private theorem box27135_14_gram13_right_eq : splitChild? row27135Orientation.signs box27135_14_gram13_run0 0 0 0 9 (-122623251348248) true = box27135_14_gram13_right := by decide +kernel

private def box27135_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram13_left.bind (run row27135Orientation.signs 2 0x20966094))).map Grid.toRows)
private def box27135_14_gram14_run0 : Option (Grid 12) := box27135_14_gram14_run0Rows.map Grid.ofRows
private theorem box27135_14_gram14_run0_eq : (box27135_14_gram13_left.bind (run row27135Orientation.signs 2 0x20966094)) = box27135_14_gram14_run0 := by decide +kernel

private theorem box27135_14_gram14_run : box27135_14_gram13_left.bind (run row27135Orientation.signs 2 0x20966094) = box27135_14_gram14_run0 :=
  box27135_14_gram14_run0_eq

def box27135_14_gram14 : Tree 12 := .close 2 0x20966094
private theorem box27135_14_gram14_checked : box27135_14_gram14.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box27135_14_gram14_run (by decide +kernel)

private def box27135_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram13_right.bind (run row27135Orientation.signs 32 0x2096609490626042423192a642a64296a260a263325052b665a35391509152615041543121609140631065a491a461a495a3a1935491539191a495a3a340a1406394a0949340))).map Grid.toRows)
private def box27135_14_gram15_run0 : Option (Grid 12) := box27135_14_gram15_run0Rows.map Grid.ofRows
private theorem box27135_14_gram15_run0_eq : (box27135_14_gram13_right.bind (run row27135Orientation.signs 32 0x2096609490626042423192a642a64296a260a263325052b665a35391509152615041543121609140631065a491a461a495a3a1935491539191a495a3a340a1406394a0949340)) = box27135_14_gram15_run0 := by decide +kernel

private def box27135_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram15_run0.bind (run row27135Orientation.signs 3 0x209660949062))).map Grid.toRows)
private def box27135_14_gram15_run32 : Option (Grid 12) := box27135_14_gram15_run32Rows.map Grid.ofRows
private theorem box27135_14_gram15_run32_eq : (box27135_14_gram15_run0.bind (run row27135Orientation.signs 3 0x209660949062)) = box27135_14_gram15_run32 := by decide +kernel

private theorem box27135_14_gram15_run : box27135_14_gram13_right.bind (run row27135Orientation.signs 35 0x2096609490626042423192a642a64296a260a263325052b665a35391509152615041543121609140631065a491a461a495a3a1935491539191a495a3a340a1406394a0949340) = box27135_14_gram15_run32 :=
  run_from_eq row27135Orientation.signs 32 3 0x2096609490626042423192a642a64296a260a263325052b665a35391509152615041543121609140631065a491a461a495a3a1935491539191a495a3a340a1406394a0949340 box27135_14_gram15_run0_eq (box27135_14_gram15_run32_eq)

def box27135_14_gram15 : Tree 12 := .close 35 0x2096609490626042423192a642a64296a260a263325052b665a35391509152615041543121609140631065a491a461a495a3a1935491539191a495a3a340a1406394a0949340
private theorem box27135_14_gram15_checked : box27135_14_gram15.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box27135_14_gram15_run (by decide +kernel)

def box27135_14_gram13 : Tree 12 := .split 3 0xa06492a6a694 0 9 (-122623251348248) box27135_14_gram14 box27135_14_gram15
private theorem box27135_14_gram13_checked : box27135_14_gram13.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box27135_14_gram13_run box27135_14_gram13_left_eq box27135_14_gram13_right_eq box27135_14_gram14_checked box27135_14_gram15_checked

private def box27135_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram12_right.bind (run row27135Orientation.signs 18 0x2096925353915261321052b665a4936465a3a693216063406140631061a4a69463946094))).map Grid.toRows)
private def box27135_14_gram16_run0 : Option (Grid 12) := box27135_14_gram16_run0Rows.map Grid.ofRows
private theorem box27135_14_gram16_run0_eq : (box27135_14_gram12_right.bind (run row27135Orientation.signs 18 0x2096925353915261321052b665a4936465a3a693216063406140631061a4a69463946094)) = box27135_14_gram16_run0 := by decide +kernel

private theorem box27135_14_gram16_run : box27135_14_gram12_right.bind (run row27135Orientation.signs 18 0x2096925353915261321052b665a4936465a3a693216063406140631061a4a69463946094) = box27135_14_gram16_run0 :=
  box27135_14_gram16_run0_eq

def box27135_14_gram16 : Tree 12 := .close 18 0x2096925353915261321052b665a4936465a3a693216063406140631061a4a69463946094
private theorem box27135_14_gram16_checked : box27135_14_gram16.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box27135_14_gram16_run (by decide +kernel)

def box27135_14_gram12 : Tree 12 := .split 4 0x95a3a19353919340 4 6 (-47559797576209) box27135_14_gram13 box27135_14_gram16
private theorem box27135_14_gram12_checked : box27135_14_gram12.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box27135_14_gram12_run box27135_14_gram12_left_eq box27135_14_gram12_right_eq box27135_14_gram13_checked box27135_14_gram16_checked

def box27135_14_gram10 : Tree 12 := .split 2 0x61946094 0 9 (-134866420019318) box27135_14_gram11 box27135_14_gram12
private theorem box27135_14_gram10_checked : box27135_14_gram10.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box27135_14_gram10_run box27135_14_gram10_left_eq box27135_14_gram10_right_eq box27135_14_gram11_checked box27135_14_gram12_checked

def box27135_14_gram4 : Tree 12 := .split 1 0x6094 4 6 (-66341232893707) box27135_14_gram5 box27135_14_gram10
private theorem box27135_14_gram4_checked : box27135_14_gram4.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box27135_14_gram4_run box27135_14_gram4_left_eq box27135_14_gram4_right_eq box27135_14_gram5_checked box27135_14_gram10_checked

private def box27135_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram3_right.bind (run row27135Orientation.signs 2 0x50a4a094))).map Grid.toRows)
private def box27135_14_gram17_run0 : Option (Grid 12) := box27135_14_gram17_run0Rows.map Grid.ofRows
private theorem box27135_14_gram17_run0_eq : (box27135_14_gram3_right.bind (run row27135Orientation.signs 2 0x50a4a094)) = box27135_14_gram17_run0 := by decide +kernel

private theorem box27135_14_gram17_run : box27135_14_gram3_right.bind (run row27135Orientation.signs 2 0x50a4a094) = box27135_14_gram17_run0 :=
  box27135_14_gram17_run0_eq

private def box27135_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram17_run0 0 0 4 6 (-66341232893707) false).map Grid.toRows)
private def box27135_14_gram17_left : Option (Grid 12) := box27135_14_gram17_leftRows.map Grid.ofRows
private theorem box27135_14_gram17_left_eq : splitChild? row27135Orientation.signs box27135_14_gram17_run0 0 0 4 6 (-66341232893707) false = box27135_14_gram17_left := by decide +kernel

private def box27135_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram17_run0 0 0 4 6 (-66341232893707) true).map Grid.toRows)
private def box27135_14_gram17_right : Option (Grid 12) := box27135_14_gram17_rightRows.map Grid.ofRows
private theorem box27135_14_gram17_right_eq : splitChild? row27135Orientation.signs box27135_14_gram17_run0 0 0 4 6 (-66341232893707) true = box27135_14_gram17_right := by decide +kernel

private def box27135_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram17_left.bind (run row27135Orientation.signs 2 0x92a6a694))).map Grid.toRows)
private def box27135_14_gram18_run0 : Option (Grid 12) := box27135_14_gram18_run0Rows.map Grid.ofRows
private theorem box27135_14_gram18_run0_eq : (box27135_14_gram17_left.bind (run row27135Orientation.signs 2 0x92a6a694)) = box27135_14_gram18_run0 := by decide +kernel

private theorem box27135_14_gram18_run : box27135_14_gram17_left.bind (run row27135Orientation.signs 2 0x92a6a694) = box27135_14_gram18_run0 :=
  box27135_14_gram18_run0_eq

private def box27135_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram18_run0 0 0 0 9 (-85893745335036) false).map Grid.toRows)
private def box27135_14_gram18_left : Option (Grid 12) := box27135_14_gram18_leftRows.map Grid.ofRows
private theorem box27135_14_gram18_left_eq : splitChild? row27135Orientation.signs box27135_14_gram18_run0 0 0 0 9 (-85893745335036) false = box27135_14_gram18_left := by decide +kernel

private def box27135_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram18_run0 0 0 0 9 (-85893745335036) true).map Grid.toRows)
private def box27135_14_gram18_right : Option (Grid 12) := box27135_14_gram18_rightRows.map Grid.ofRows
private theorem box27135_14_gram18_right_eq : splitChild? row27135Orientation.signs box27135_14_gram18_run0 0 0 0 9 (-85893745335036) true = box27135_14_gram18_right := by decide +kernel

private def box27135_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram18_left.bind (run row27135Orientation.signs 8 0x639454a0934093105210a09450919140))).map Grid.toRows)
private def box27135_14_gram19_run0 : Option (Grid 12) := box27135_14_gram19_run0Rows.map Grid.ofRows
private theorem box27135_14_gram19_run0_eq : (box27135_14_gram18_left.bind (run row27135Orientation.signs 8 0x639454a0934093105210a09450919140)) = box27135_14_gram19_run0 := by decide +kernel

private theorem box27135_14_gram19_run : box27135_14_gram18_left.bind (run row27135Orientation.signs 8 0x639454a0934093105210a09450919140) = box27135_14_gram19_run0 :=
  box27135_14_gram19_run0_eq

private def box27135_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram19_run0 0 0 4 6 (-85122668211205) false).map Grid.toRows)
private def box27135_14_gram19_left : Option (Grid 12) := box27135_14_gram19_leftRows.map Grid.ofRows
private theorem box27135_14_gram19_left_eq : splitChild? row27135Orientation.signs box27135_14_gram19_run0 0 0 4 6 (-85122668211205) false = box27135_14_gram19_left := by decide +kernel

private def box27135_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram19_run0 0 0 4 6 (-85122668211205) true).map Grid.toRows)
private def box27135_14_gram19_right : Option (Grid 12) := box27135_14_gram19_rightRows.map Grid.ofRows
private theorem box27135_14_gram19_right_eq : splitChild? row27135Orientation.signs box27135_14_gram19_run0 0 0 4 6 (-85122668211205) true = box27135_14_gram19_right := by decide +kernel

private def box27135_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram19_left.bind (run row27135Orientation.signs 12 0x60a776a460946074742070a997a642a6429676a460a4a694))).map Grid.toRows)
private def box27135_14_gram20_run0 : Option (Grid 12) := box27135_14_gram20_run0Rows.map Grid.ofRows
private theorem box27135_14_gram20_run0_eq : (box27135_14_gram19_left.bind (run row27135Orientation.signs 12 0x60a776a460946074742070a997a642a6429676a460a4a694)) = box27135_14_gram20_run0 := by decide +kernel

private theorem box27135_14_gram20_run : box27135_14_gram19_left.bind (run row27135Orientation.signs 12 0x60a776a460946074742070a997a642a6429676a460a4a694) = box27135_14_gram20_run0 :=
  box27135_14_gram20_run0_eq

def box27135_14_gram20 : Tree 12 := .close 12 0x60a776a460946074742070a997a642a6429676a460a4a694
private theorem box27135_14_gram20_checked : box27135_14_gram20.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box27135_14_gram20_run (by decide +kernel)

private def box27135_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram19_right.bind (run row27135Orientation.signs 11 0x906260424231325052b642a6429665a4a69460946043))).map Grid.toRows)
private def box27135_14_gram21_run0 : Option (Grid 12) := box27135_14_gram21_run0Rows.map Grid.ofRows
private theorem box27135_14_gram21_run0_eq : (box27135_14_gram19_right.bind (run row27135Orientation.signs 11 0x906260424231325052b642a6429665a4a69460946043)) = box27135_14_gram21_run0 := by decide +kernel

private theorem box27135_14_gram21_run : box27135_14_gram19_right.bind (run row27135Orientation.signs 11 0x906260424231325052b642a6429665a4a69460946043) = box27135_14_gram21_run0 :=
  box27135_14_gram21_run0_eq

def box27135_14_gram21 : Tree 12 := .close 11 0x906260424231325052b642a6429665a4a69460946043
private theorem box27135_14_gram21_checked : box27135_14_gram21.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box27135_14_gram21_run (by decide +kernel)

def box27135_14_gram19 : Tree 12 := .split 8 0x639454a0934093105210a09450919140 4 6 (-85122668211205) box27135_14_gram20 box27135_14_gram21
private theorem box27135_14_gram19_checked : box27135_14_gram19.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box27135_14_gram19_run box27135_14_gram19_left_eq box27135_14_gram19_right_eq box27135_14_gram20_checked box27135_14_gram21_checked

private def box27135_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram18_right.bind (run row27135Orientation.signs 23 0xa672a231216032507640a14061402130521052b632a665a460947064a15361436043504154a06394a09493409310))).map Grid.toRows)
private def box27135_14_gram22_run0 : Option (Grid 12) := box27135_14_gram22_run0Rows.map Grid.ofRows
private theorem box27135_14_gram22_run0_eq : (box27135_14_gram18_right.bind (run row27135Orientation.signs 23 0xa672a231216032507640a14061402130521052b632a665a460947064a15361436043504154a06394a09493409310)) = box27135_14_gram22_run0 := by decide +kernel

private theorem box27135_14_gram22_run : box27135_14_gram18_right.bind (run row27135Orientation.signs 23 0xa672a231216032507640a14061402130521052b632a665a460947064a15361436043504154a06394a09493409310) = box27135_14_gram22_run0 :=
  box27135_14_gram22_run0_eq

def box27135_14_gram22 : Tree 12 := .close 23 0xa672a231216032507640a14061402130521052b632a665a460947064a15361436043504154a06394a09493409310
private theorem box27135_14_gram22_checked : box27135_14_gram22.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box27135_14_gram22_run (by decide +kernel)

def box27135_14_gram18 : Tree 12 := .split 2 0x92a6a694 0 9 (-85893745335036) box27135_14_gram19 box27135_14_gram22
private theorem box27135_14_gram18_checked : box27135_14_gram18.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box27135_14_gram18_run box27135_14_gram18_left_eq box27135_14_gram18_right_eq box27135_14_gram19_checked box27135_14_gram22_checked

private theorem box27135_14_gram23_run : box27135_14_gram17_right.bind (run row27135Orientation.signs 0 0x0) = box27135_14_gram17_right :=
  run_from_zero row27135Orientation.signs 0 box27135_14_gram17_right

private def box27135_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram17_right 0 0 0 9 (-85893745335036) false).map Grid.toRows)
private def box27135_14_gram23_left : Option (Grid 12) := box27135_14_gram23_leftRows.map Grid.ofRows
private theorem box27135_14_gram23_left_eq : splitChild? row27135Orientation.signs box27135_14_gram17_right 0 0 0 9 (-85893745335036) false = box27135_14_gram23_left := by decide +kernel

private def box27135_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram17_right 0 0 0 9 (-85893745335036) true).map Grid.toRows)
private def box27135_14_gram23_right : Option (Grid 12) := box27135_14_gram23_rightRows.map Grid.ofRows
private theorem box27135_14_gram23_right_eq : splitChild? row27135Orientation.signs box27135_14_gram17_right 0 0 0 9 (-85893745335036) true = box27135_14_gram23_right := by decide +kernel

private def box27135_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram23_left.bind (run row27135Orientation.signs 5 0x93409310609450919140))).map Grid.toRows)
private def box27135_14_gram24_run0 : Option (Grid 12) := box27135_14_gram24_run0Rows.map Grid.ofRows
private theorem box27135_14_gram24_run0_eq : (box27135_14_gram23_left.bind (run row27135Orientation.signs 5 0x93409310609450919140)) = box27135_14_gram24_run0 := by decide +kernel

private theorem box27135_14_gram24_run : box27135_14_gram23_left.bind (run row27135Orientation.signs 5 0x93409310609450919140) = box27135_14_gram24_run0 :=
  box27135_14_gram24_run0_eq

private def box27135_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram24_run0 0 0 4 6 (-47559797576209) false).map Grid.toRows)
private def box27135_14_gram24_left : Option (Grid 12) := box27135_14_gram24_leftRows.map Grid.ofRows
private theorem box27135_14_gram24_left_eq : splitChild? row27135Orientation.signs box27135_14_gram24_run0 0 0 4 6 (-47559797576209) false = box27135_14_gram24_left := by decide +kernel

private def box27135_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram24_run0 0 0 4 6 (-47559797576209) true).map Grid.toRows)
private def box27135_14_gram24_right : Option (Grid 12) := box27135_14_gram24_rightRows.map Grid.ofRows
private theorem box27135_14_gram24_right_eq : splitChild? row27135Orientation.signs box27135_14_gram24_run0 0 0 4 6 (-47559797576209) true = box27135_14_gram24_right := by decide +kernel

private def box27135_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram24_left.bind (run row27135Orientation.signs 13 0x429692503250521021303250521052b665a3a36492a6a6946394))).map Grid.toRows)
private def box27135_14_gram25_run0 : Option (Grid 12) := box27135_14_gram25_run0Rows.map Grid.ofRows
private theorem box27135_14_gram25_run0_eq : (box27135_14_gram24_left.bind (run row27135Orientation.signs 13 0x429692503250521021303250521052b665a3a36492a6a6946394)) = box27135_14_gram25_run0 := by decide +kernel

private theorem box27135_14_gram25_run : box27135_14_gram24_left.bind (run row27135Orientation.signs 13 0x429692503250521021303250521052b665a3a36492a6a6946394) = box27135_14_gram25_run0 :=
  box27135_14_gram25_run0_eq

private def box27135_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram25_run0 0 0 0 9 (-98136914006107) false).map Grid.toRows)
private def box27135_14_gram25_left : Option (Grid 12) := box27135_14_gram25_leftRows.map Grid.ofRows
private theorem box27135_14_gram25_left_eq : splitChild? row27135Orientation.signs box27135_14_gram25_run0 0 0 0 9 (-98136914006107) false = box27135_14_gram25_left := by decide +kernel

private def box27135_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram25_run0 0 0 0 9 (-98136914006107) true).map Grid.toRows)
private def box27135_14_gram25_right : Option (Grid 12) := box27135_14_gram25_rightRows.map Grid.ofRows
private theorem box27135_14_gram25_right_eq : splitChild? row27135Orientation.signs box27135_14_gram25_run0 0 0 0 9 (-98136914006107) true = box27135_14_gram25_right := by decide +kernel

private def box27135_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram25_left.bind (run row27135Orientation.signs 11 0x6042423142909250325052b6609495a365a353919340))).map Grid.toRows)
private def box27135_14_gram26_run0 : Option (Grid 12) := box27135_14_gram26_run0Rows.map Grid.ofRows
private theorem box27135_14_gram26_run0_eq : (box27135_14_gram25_left.bind (run row27135Orientation.signs 11 0x6042423142909250325052b6609495a365a353919340)) = box27135_14_gram26_run0 := by decide +kernel

private theorem box27135_14_gram26_run : box27135_14_gram25_left.bind (run row27135Orientation.signs 11 0x6042423142909250325052b6609495a365a353919340) = box27135_14_gram26_run0 :=
  box27135_14_gram26_run0_eq

def box27135_14_gram26 : Tree 12 := .close 11 0x6042423142909250325052b6609495a365a353919340
private theorem box27135_14_gram26_checked : box27135_14_gram26.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box27135_14_gram26_run (by decide +kernel)

private def box27135_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram25_right.bind (run row27135Orientation.signs 6 0x604242312190914042302130))).map Grid.toRows)
private def box27135_14_gram27_run0 : Option (Grid 12) := box27135_14_gram27_run0Rows.map Grid.ofRows
private theorem box27135_14_gram27_run0_eq : (box27135_14_gram25_right.bind (run row27135Orientation.signs 6 0x604242312190914042302130)) = box27135_14_gram27_run0 := by decide +kernel

private theorem box27135_14_gram27_run : box27135_14_gram25_right.bind (run row27135Orientation.signs 6 0x604242312190914042302130) = box27135_14_gram27_run0 :=
  box27135_14_gram27_run0_eq

def box27135_14_gram27 : Tree 12 := .close 6 0x604242312190914042302130
private theorem box27135_14_gram27_checked : box27135_14_gram27.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box27135_14_gram27_run (by decide +kernel)

def box27135_14_gram25 : Tree 12 := .split 13 0x429692503250521021303250521052b665a3a36492a6a6946394 0 9 (-98136914006107) box27135_14_gram26 box27135_14_gram27
private theorem box27135_14_gram25_checked : box27135_14_gram25.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box27135_14_gram25_run box27135_14_gram25_left_eq box27135_14_gram25_right_eq box27135_14_gram26_checked box27135_14_gram27_checked

private def box27135_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram24_right.bind (run row27135Orientation.signs 3 0x7062a6946094))).map Grid.toRows)
private def box27135_14_gram28_run0 : Option (Grid 12) := box27135_14_gram28_run0Rows.map Grid.ofRows
private theorem box27135_14_gram28_run0_eq : (box27135_14_gram24_right.bind (run row27135Orientation.signs 3 0x7062a6946094)) = box27135_14_gram28_run0 := by decide +kernel

private theorem box27135_14_gram28_run : box27135_14_gram24_right.bind (run row27135Orientation.signs 3 0x7062a6946094) = box27135_14_gram28_run0 :=
  box27135_14_gram28_run0_eq

private def box27135_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram28_run0 0 0 0 9 (-98136914006107) false).map Grid.toRows)
private def box27135_14_gram28_left : Option (Grid 12) := box27135_14_gram28_leftRows.map Grid.ofRows
private theorem box27135_14_gram28_left_eq : splitChild? row27135Orientation.signs box27135_14_gram28_run0 0 0 0 9 (-98136914006107) false = box27135_14_gram28_left := by decide +kernel

private def box27135_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram28_run0 0 0 0 9 (-98136914006107) true).map Grid.toRows)
private def box27135_14_gram28_right : Option (Grid 12) := box27135_14_gram28_rightRows.map Grid.ofRows
private theorem box27135_14_gram28_right_eq : splitChild? row27135Orientation.signs box27135_14_gram28_run0 0 0 0 9 (-98136914006107) true = box27135_14_gram28_right := by decide +kernel

private def box27135_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram28_left.bind (run row27135Orientation.signs 32 0xb29673a5b06470a392537062b950b4507540762052b673a5b06470a370627540762073a570a370625091543154a0b4507540762073a570a35391754073a595a365a370a353917540521073a5b06495a370a353915091543154a0b450754073a595a370a353915091543154a0754073a595a370a353915091543173a595a35391754095a3b0a3b463b06270625091543154a0634070a4a3946394a0946094539193409140))).map Grid.toRows)
private def box27135_14_gram29_run0 : Option (Grid 12) := box27135_14_gram29_run0Rows.map Grid.ofRows
private theorem box27135_14_gram29_run0_eq : (box27135_14_gram28_left.bind (run row27135Orientation.signs 32 0xb29673a5b06470a392537062b950b4507540762052b673a5b06470a370627540762073a570a370625091543154a0b4507540762073a570a35391754073a595a365a370a353917540521073a5b06495a370a353915091543154a0b450754073a595a370a353915091543154a0754073a595a370a353915091543173a595a35391754095a3b0a3b463b06270625091543154a0634070a4a3946394a0946094539193409140)) = box27135_14_gram29_run0 := by decide +kernel

private def box27135_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram29_run0.bind (run row27135Orientation.signs 32 0xb29673a5b06470a392537062b950b4507540762052b673a5b06470a370627540762073a570a370625091543154a0b4507540762073a570a35391754073a595a365a370a353917540521073a5b06495a370a353915091543154a0b450754073a595a370a3))).map Grid.toRows)
private def box27135_14_gram29_run32 : Option (Grid 12) := box27135_14_gram29_run32Rows.map Grid.ofRows
private theorem box27135_14_gram29_run32_eq : (box27135_14_gram29_run0.bind (run row27135Orientation.signs 32 0xb29673a5b06470a392537062b950b4507540762052b673a5b06470a370627540762073a570a370625091543154a0b4507540762073a570a35391754073a595a365a370a353917540521073a5b06495a370a353915091543154a0b450754073a595a370a3)) = box27135_14_gram29_run32 := by decide +kernel

private def box27135_14_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram29_run32.bind (run row27135Orientation.signs 18 0xb29673a5b06470a392537062b950b4507540762052b673a5b06470a370627540762073a5))).map Grid.toRows)
private def box27135_14_gram29_run64 : Option (Grid 12) := box27135_14_gram29_run64Rows.map Grid.ofRows
private theorem box27135_14_gram29_run64_eq : (box27135_14_gram29_run32.bind (run row27135Orientation.signs 18 0xb29673a5b06470a392537062b950b4507540762052b673a5b06470a370627540762073a5)) = box27135_14_gram29_run64 := by decide +kernel

private theorem box27135_14_gram29_run : box27135_14_gram28_left.bind (run row27135Orientation.signs 82 0xb29673a5b06470a392537062b950b4507540762052b673a5b06470a370627540762073a570a370625091543154a0b4507540762073a570a35391754073a595a365a370a353917540521073a5b06495a370a353915091543154a0b450754073a595a370a353915091543154a0754073a595a370a353915091543173a595a35391754095a3b0a3b463b06270625091543154a0634070a4a3946394a0946094539193409140) = box27135_14_gram29_run64 :=
  run_from_eq row27135Orientation.signs 32 50 0xb29673a5b06470a392537062b950b4507540762052b673a5b06470a370627540762073a570a370625091543154a0b4507540762073a570a35391754073a595a365a370a353917540521073a5b06495a370a353915091543154a0b450754073a595a370a353915091543154a0754073a595a370a353915091543173a595a35391754095a3b0a3b463b06270625091543154a0634070a4a3946394a0946094539193409140 box27135_14_gram29_run0_eq (run_from_eq row27135Orientation.signs 32 18 0xb29673a5b06470a392537062b950b4507540762052b673a5b06470a370627540762073a570a370625091543154a0b4507540762073a570a35391754073a595a365a370a353917540521073a5b06495a370a353915091543154a0b450754073a595a370a3 box27135_14_gram29_run32_eq (box27135_14_gram29_run64_eq))

private def box27135_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram29_run64 0 0 4 6 (-38169079917460) false).map Grid.toRows)
private def box27135_14_gram29_left : Option (Grid 12) := box27135_14_gram29_leftRows.map Grid.ofRows
private theorem box27135_14_gram29_left_eq : splitChild? row27135Orientation.signs box27135_14_gram29_run64 0 0 4 6 (-38169079917460) false = box27135_14_gram29_left := by decide +kernel

private def box27135_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram29_run64 0 0 4 6 (-38169079917460) true).map Grid.toRows)
private def box27135_14_gram29_right : Option (Grid 12) := box27135_14_gram29_rightRows.map Grid.ofRows
private theorem box27135_14_gram29_right_eq : splitChild? row27135Orientation.signs box27135_14_gram29_run64 0 0 4 6 (-38169079917460) true = box27135_14_gram29_right := by decide +kernel

private def box27135_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram29_left.bind (run row27135Orientation.signs 11 0x905252a0a290a2609260925052b665a4a694609452b0))).map Grid.toRows)
private def box27135_14_gram30_run0 : Option (Grid 12) := box27135_14_gram30_run0Rows.map Grid.ofRows
private theorem box27135_14_gram30_run0_eq : (box27135_14_gram29_left.bind (run row27135Orientation.signs 11 0x905252a0a290a2609260925052b665a4a694609452b0)) = box27135_14_gram30_run0 := by decide +kernel

private theorem box27135_14_gram30_run : box27135_14_gram29_left.bind (run row27135Orientation.signs 11 0x905252a0a290a2609260925052b665a4a694609452b0) = box27135_14_gram30_run0 :=
  box27135_14_gram30_run0_eq

def box27135_14_gram30 : Tree 12 := .close 11 0x905252a0a290a2609260925052b665a4a694609452b0
private theorem box27135_14_gram30_checked : box27135_14_gram30.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box27135_14_gram30_run (by decide +kernel)

private def box27135_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram29_right.bind (run row27135Orientation.signs 8 0xa0727062a26076206094706470a37620))).map Grid.toRows)
private def box27135_14_gram31_run0 : Option (Grid 12) := box27135_14_gram31_run0Rows.map Grid.ofRows
private theorem box27135_14_gram31_run0_eq : (box27135_14_gram29_right.bind (run row27135Orientation.signs 8 0xa0727062a26076206094706470a37620)) = box27135_14_gram31_run0 := by decide +kernel

private theorem box27135_14_gram31_run : box27135_14_gram29_right.bind (run row27135Orientation.signs 8 0xa0727062a26076206094706470a37620) = box27135_14_gram31_run0 :=
  box27135_14_gram31_run0_eq

def box27135_14_gram31 : Tree 12 := .close 8 0xa0727062a26076206094706470a37620
private theorem box27135_14_gram31_checked : box27135_14_gram31.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box27135_14_gram31_run (by decide +kernel)

def box27135_14_gram29 : Tree 12 := .split 82 0xb29673a5b06470a392537062b950b4507540762052b673a5b06470a370627540762073a570a370625091543154a0b4507540762073a570a35391754073a595a365a370a353917540521073a5b06495a370a353915091543154a0b450754073a595a370a353915091543154a0754073a595a370a353915091543173a595a35391754095a3b0a3b463b06270625091543154a0634070a4a3946394a0946094539193409140 4 6 (-38169079917460) box27135_14_gram30 box27135_14_gram31
private theorem box27135_14_gram29_checked : box27135_14_gram29.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box27135_14_gram29_run box27135_14_gram29_left_eq box27135_14_gram29_right_eq box27135_14_gram30_checked box27135_14_gram31_checked

private def box27135_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram28_right.bind (run row27135Orientation.signs 12 0x70647620706476207064762052107064509154a070a4a094))).map Grid.toRows)
private def box27135_14_gram32_run0 : Option (Grid 12) := box27135_14_gram32_run0Rows.map Grid.ofRows
private theorem box27135_14_gram32_run0_eq : (box27135_14_gram28_right.bind (run row27135Orientation.signs 12 0x70647620706476207064762052107064509154a070a4a094)) = box27135_14_gram32_run0 := by decide +kernel

private theorem box27135_14_gram32_run : box27135_14_gram28_right.bind (run row27135Orientation.signs 12 0x70647620706476207064762052107064509154a070a4a094) = box27135_14_gram32_run0 :=
  box27135_14_gram32_run0_eq

private def box27135_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram32_run0 0 0 4 6 (-38169079917460) false).map Grid.toRows)
private def box27135_14_gram32_left : Option (Grid 12) := box27135_14_gram32_leftRows.map Grid.ofRows
private theorem box27135_14_gram32_left_eq : splitChild? row27135Orientation.signs box27135_14_gram32_run0 0 0 4 6 (-38169079917460) false = box27135_14_gram32_left := by decide +kernel

private def box27135_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram32_run0 0 0 4 6 (-38169079917460) true).map Grid.toRows)
private def box27135_14_gram32_right : Option (Grid 12) := box27135_14_gram32_rightRows.map Grid.ofRows
private theorem box27135_14_gram32_right_eq : splitChild? row27135Orientation.signs box27135_14_gram32_run0 0 0 4 6 (-38169079917460) true = box27135_14_gram32_right := by decide +kernel

private def box27135_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram32_left.bind (run row27135Orientation.signs 6 0x9062925052b665a4a6946094))).map Grid.toRows)
private def box27135_14_gram33_run0 : Option (Grid 12) := box27135_14_gram33_run0Rows.map Grid.ofRows
private theorem box27135_14_gram33_run0_eq : (box27135_14_gram32_left.bind (run row27135Orientation.signs 6 0x9062925052b665a4a6946094)) = box27135_14_gram33_run0 := by decide +kernel

private theorem box27135_14_gram33_run : box27135_14_gram32_left.bind (run row27135Orientation.signs 6 0x9062925052b665a4a6946094) = box27135_14_gram33_run0 :=
  box27135_14_gram33_run0_eq

def box27135_14_gram33 : Tree 12 := .close 6 0x9062925052b665a4a6946094
private theorem box27135_14_gram33_checked : box27135_14_gram33.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box27135_14_gram33_run (by decide +kernel)

private def box27135_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram32_right.bind (run row27135Orientation.signs 13 0x72a0a270a260607470646072706276407620a694609470647620))).map Grid.toRows)
private def box27135_14_gram34_run0 : Option (Grid 12) := box27135_14_gram34_run0Rows.map Grid.ofRows
private theorem box27135_14_gram34_run0_eq : (box27135_14_gram32_right.bind (run row27135Orientation.signs 13 0x72a0a270a260607470646072706276407620a694609470647620)) = box27135_14_gram34_run0 := by decide +kernel

private theorem box27135_14_gram34_run : box27135_14_gram32_right.bind (run row27135Orientation.signs 13 0x72a0a270a260607470646072706276407620a694609470647620) = box27135_14_gram34_run0 :=
  box27135_14_gram34_run0_eq

def box27135_14_gram34 : Tree 12 := .close 13 0x72a0a270a260607470646072706276407620a694609470647620
private theorem box27135_14_gram34_checked : box27135_14_gram34.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box27135_14_gram34_run (by decide +kernel)

def box27135_14_gram32 : Tree 12 := .split 12 0x70647620706476207064762052107064509154a070a4a094 4 6 (-38169079917460) box27135_14_gram33 box27135_14_gram34
private theorem box27135_14_gram32_checked : box27135_14_gram32.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box27135_14_gram32_run box27135_14_gram32_left_eq box27135_14_gram32_right_eq box27135_14_gram33_checked box27135_14_gram34_checked

def box27135_14_gram28 : Tree 12 := .split 3 0x7062a6946094 0 9 (-98136914006107) box27135_14_gram29 box27135_14_gram32
private theorem box27135_14_gram28_checked : box27135_14_gram28.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box27135_14_gram28_run box27135_14_gram28_left_eq box27135_14_gram28_right_eq box27135_14_gram29_checked box27135_14_gram32_checked

def box27135_14_gram24 : Tree 12 := .split 5 0x93409310609450919140 4 6 (-47559797576209) box27135_14_gram25 box27135_14_gram28
private theorem box27135_14_gram24_checked : box27135_14_gram24.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box27135_14_gram24_run box27135_14_gram24_left_eq box27135_14_gram24_right_eq box27135_14_gram25_checked box27135_14_gram28_checked

private def box27135_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram23_right.bind (run row27135Orientation.signs 5 0x5210504154a0a0949140))).map Grid.toRows)
private def box27135_14_gram35_run0 : Option (Grid 12) := box27135_14_gram35_run0Rows.map Grid.ofRows
private theorem box27135_14_gram35_run0_eq : (box27135_14_gram23_right.bind (run row27135Orientation.signs 5 0x5210504154a0a0949140)) = box27135_14_gram35_run0 := by decide +kernel

private theorem box27135_14_gram35_run : box27135_14_gram23_right.bind (run row27135Orientation.signs 5 0x5210504154a0a0949140) = box27135_14_gram35_run0 :=
  box27135_14_gram35_run0_eq

private def box27135_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram35_run0 0 0 4 6 (-47559797576209) false).map Grid.toRows)
private def box27135_14_gram35_left : Option (Grid 12) := box27135_14_gram35_leftRows.map Grid.ofRows
private theorem box27135_14_gram35_left_eq : splitChild? row27135Orientation.signs box27135_14_gram35_run0 0 0 4 6 (-47559797576209) false = box27135_14_gram35_left := by decide +kernel

private def box27135_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram35_run0 0 0 4 6 (-47559797576209) true).map Grid.toRows)
private def box27135_14_gram35_right : Option (Grid 12) := box27135_14_gram35_rightRows.map Grid.ofRows
private theorem box27135_14_gram35_right_eq : splitChild? row27135Orientation.signs box27135_14_gram35_run0 0 0 4 6 (-47559797576209) true = box27135_14_gram35_right := by decide +kernel

private def box27135_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram35_left.bind (run row27135Orientation.signs 14 0x704242312190214042302130429670649250325060a952b665a4a694))).map Grid.toRows)
private def box27135_14_gram36_run0 : Option (Grid 12) := box27135_14_gram36_run0Rows.map Grid.ofRows
private theorem box27135_14_gram36_run0_eq : (box27135_14_gram35_left.bind (run row27135Orientation.signs 14 0x704242312190214042302130429670649250325060a952b665a4a694)) = box27135_14_gram36_run0 := by decide +kernel

private theorem box27135_14_gram36_run : box27135_14_gram35_left.bind (run row27135Orientation.signs 14 0x704242312190214042302130429670649250325060a952b665a4a694) = box27135_14_gram36_run0 :=
  box27135_14_gram36_run0_eq

def box27135_14_gram36 : Tree 12 := .close 14 0x704242312190214042302130429670649250325060a952b665a4a694
private theorem box27135_14_gram36_checked : box27135_14_gram36.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram35_left = true :=
  Tree.checkToFrom_close_eq box27135_14_gram36_run (by decide +kernel)

private def box27135_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram35_right.bind (run row27135Orientation.signs 1 0xa694))).map Grid.toRows)
private def box27135_14_gram37_run0 : Option (Grid 12) := box27135_14_gram37_run0Rows.map Grid.ofRows
private theorem box27135_14_gram37_run0_eq : (box27135_14_gram35_right.bind (run row27135Orientation.signs 1 0xa694)) = box27135_14_gram37_run0 := by decide +kernel

private theorem box27135_14_gram37_run : box27135_14_gram35_right.bind (run row27135Orientation.signs 1 0xa694) = box27135_14_gram37_run0 :=
  box27135_14_gram37_run0_eq

private def box27135_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram37_run0 0 0 0 9 (-73650576663966) false).map Grid.toRows)
private def box27135_14_gram37_left : Option (Grid 12) := box27135_14_gram37_leftRows.map Grid.ofRows
private theorem box27135_14_gram37_left_eq : splitChild? row27135Orientation.signs box27135_14_gram37_run0 0 0 0 9 (-73650576663966) false = box27135_14_gram37_left := by decide +kernel

private def box27135_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram37_run0 0 0 0 9 (-73650576663966) true).map Grid.toRows)
private def box27135_14_gram37_right : Option (Grid 12) := box27135_14_gram37_rightRows.map Grid.ofRows
private theorem box27135_14_gram37_right_eq : splitChild? row27135Orientation.signs box27135_14_gram37_run0 0 0 0 9 (-73650576663966) true = box27135_14_gram37_right := by decide +kernel

private def box27135_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram37_left.bind (run row27135Orientation.signs 9 0x509154a070a4a394a0946094934091409310))).map Grid.toRows)
private def box27135_14_gram38_run0 : Option (Grid 12) := box27135_14_gram38_run0Rows.map Grid.ofRows
private theorem box27135_14_gram38_run0_eq : (box27135_14_gram37_left.bind (run row27135Orientation.signs 9 0x509154a070a4a394a0946094934091409310)) = box27135_14_gram38_run0 := by decide +kernel

private theorem box27135_14_gram38_run : box27135_14_gram37_left.bind (run row27135Orientation.signs 9 0x509154a070a4a394a0946094934091409310) = box27135_14_gram38_run0 :=
  box27135_14_gram38_run0_eq

private def box27135_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram38_run0 0 0 4 6 (-38169079917460) false).map Grid.toRows)
private def box27135_14_gram38_left : Option (Grid 12) := box27135_14_gram38_leftRows.map Grid.ofRows
private theorem box27135_14_gram38_left_eq : splitChild? row27135Orientation.signs box27135_14_gram38_run0 0 0 4 6 (-38169079917460) false = box27135_14_gram38_left := by decide +kernel

private def box27135_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram38_run0 0 0 4 6 (-38169079917460) true).map Grid.toRows)
private def box27135_14_gram38_right : Option (Grid 12) := box27135_14_gram38_rightRows.map Grid.ofRows
private theorem box27135_14_gram38_right_eq : splitChild? row27135Orientation.signs box27135_14_gram38_run0 0 0 4 6 (-38169079917460) true = box27135_14_gram38_right := by decide +kernel

private def box27135_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram38_left.bind (run row27135Orientation.signs 6 0x9062925060a952b665a4a694))).map Grid.toRows)
private def box27135_14_gram39_run0 : Option (Grid 12) := box27135_14_gram39_run0Rows.map Grid.ofRows
private theorem box27135_14_gram39_run0_eq : (box27135_14_gram38_left.bind (run row27135Orientation.signs 6 0x9062925060a952b665a4a694)) = box27135_14_gram39_run0 := by decide +kernel

private theorem box27135_14_gram39_run : box27135_14_gram38_left.bind (run row27135Orientation.signs 6 0x9062925060a952b665a4a694) = box27135_14_gram39_run0 :=
  box27135_14_gram39_run0_eq

def box27135_14_gram39 : Tree 12 := .close 6 0x9062925060a952b665a4a694
private theorem box27135_14_gram39_checked : box27135_14_gram39.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box27135_14_gram39_run (by decide +kernel)

private def box27135_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram38_right.bind (run row27135Orientation.signs 11 0xa0727064a26370623250762052b665a4a69463946094))).map Grid.toRows)
private def box27135_14_gram40_run0 : Option (Grid 12) := box27135_14_gram40_run0Rows.map Grid.ofRows
private theorem box27135_14_gram40_run0_eq : (box27135_14_gram38_right.bind (run row27135Orientation.signs 11 0xa0727064a26370623250762052b665a4a69463946094)) = box27135_14_gram40_run0 := by decide +kernel

private theorem box27135_14_gram40_run : box27135_14_gram38_right.bind (run row27135Orientation.signs 11 0xa0727064a26370623250762052b665a4a69463946094) = box27135_14_gram40_run0 :=
  box27135_14_gram40_run0_eq

def box27135_14_gram40 : Tree 12 := .close 11 0xa0727064a26370623250762052b665a4a69463946094
private theorem box27135_14_gram40_checked : box27135_14_gram40.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box27135_14_gram40_run (by decide +kernel)

def box27135_14_gram38 : Tree 12 := .split 9 0x509154a070a4a394a0946094934091409310 4 6 (-38169079917460) box27135_14_gram39 box27135_14_gram40
private theorem box27135_14_gram38_checked : box27135_14_gram38.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram37_left = true :=
  Tree.checkToFrom_split_eq box27135_14_gram38_run box27135_14_gram38_left_eq box27135_14_gram38_right_eq box27135_14_gram39_checked box27135_14_gram40_checked

private def box27135_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram37_right.bind (run row27135Orientation.signs 23 0x90a4a072a23132a03250a0725091a23195a021303250521052b665a4504154a0a14070a4a394a094934091409310))).map Grid.toRows)
private def box27135_14_gram41_run0 : Option (Grid 12) := box27135_14_gram41_run0Rows.map Grid.ofRows
private theorem box27135_14_gram41_run0_eq : (box27135_14_gram37_right.bind (run row27135Orientation.signs 23 0x90a4a072a23132a03250a0725091a23195a021303250521052b665a4504154a0a14070a4a394a094934091409310)) = box27135_14_gram41_run0 := by decide +kernel

private theorem box27135_14_gram41_run : box27135_14_gram37_right.bind (run row27135Orientation.signs 23 0x90a4a072a23132a03250a0725091a23195a021303250521052b665a4504154a0a14070a4a394a094934091409310) = box27135_14_gram41_run0 :=
  box27135_14_gram41_run0_eq

def box27135_14_gram41 : Tree 12 := .close 23 0x90a4a072a23132a03250a0725091a23195a021303250521052b665a4504154a0a14070a4a394a094934091409310
private theorem box27135_14_gram41_checked : box27135_14_gram41.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram37_right = true :=
  Tree.checkToFrom_close_eq box27135_14_gram41_run (by decide +kernel)

def box27135_14_gram37 : Tree 12 := .split 1 0xa694 0 9 (-73650576663966) box27135_14_gram38 box27135_14_gram41
private theorem box27135_14_gram37_checked : box27135_14_gram37.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram35_right = true :=
  Tree.checkToFrom_split_eq box27135_14_gram37_run box27135_14_gram37_left_eq box27135_14_gram37_right_eq box27135_14_gram38_checked box27135_14_gram41_checked

def box27135_14_gram35 : Tree 12 := .split 5 0x5210504154a0a0949140 4 6 (-47559797576209) box27135_14_gram36 box27135_14_gram37
private theorem box27135_14_gram35_checked : box27135_14_gram35.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box27135_14_gram35_run box27135_14_gram35_left_eq box27135_14_gram35_right_eq box27135_14_gram36_checked box27135_14_gram37_checked

def box27135_14_gram23 : Tree 12 := .split 0 0x0 0 9 (-85893745335036) box27135_14_gram24 box27135_14_gram35
private theorem box27135_14_gram23_checked : box27135_14_gram23.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box27135_14_gram23_run box27135_14_gram23_left_eq box27135_14_gram23_right_eq box27135_14_gram24_checked box27135_14_gram35_checked

def box27135_14_gram17 : Tree 12 := .split 2 0x50a4a094 4 6 (-66341232893707) box27135_14_gram18 box27135_14_gram23
private theorem box27135_14_gram17_checked : box27135_14_gram17.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box27135_14_gram17_run box27135_14_gram17_left_eq box27135_14_gram17_right_eq box27135_14_gram18_checked box27135_14_gram23_checked

def box27135_14_gram3 : Tree 12 := .split 0 0x0 0 9 (-110380082677177) box27135_14_gram4 box27135_14_gram17
private theorem box27135_14_gram3_checked : box27135_14_gram3.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box27135_14_gram3_run box27135_14_gram3_left_eq box27135_14_gram3_right_eq box27135_14_gram4_checked box27135_14_gram17_checked

def box27135_14_gram1 : Tree 12 := .split 0 0x0 4 6 (-103904103528703) box27135_14_gram2 box27135_14_gram3
private theorem box27135_14_gram1_checked : box27135_14_gram1.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27135_14_gram1_run box27135_14_gram1_left_eq box27135_14_gram1_right_eq box27135_14_gram2_checked box27135_14_gram3_checked

private def box27135_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram0_right.bind (run row27135Orientation.signs 32 0x90a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a0549090a5a094504195a05490934090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a05353415041549090a5a094931090a5a0945091))).map Grid.toRows)
private def box27135_14_gram42_run0 : Option (Grid 12) := box27135_14_gram42_run0Rows.map Grid.ofRows
private theorem box27135_14_gram42_run0_eq : (box27135_14_gram0_right.bind (run row27135Orientation.signs 32 0x90a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a0549090a5a094504195a05490934090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a05353415041549090a5a094931090a5a0945091)) = box27135_14_gram42_run0 := by decide +kernel

private def box27135_14_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram42_run0.bind (run row27135Orientation.signs 32 0x90a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a0549090a5a094504195a05490934090a5a094504195a0549090a5a094a0535341504195a05490))).map Grid.toRows)
private def box27135_14_gram42_run32 : Option (Grid 12) := box27135_14_gram42_run32Rows.map Grid.ofRows
private theorem box27135_14_gram42_run32_eq : (box27135_14_gram42_run0.bind (run row27135Orientation.signs 32 0x90a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a0549090a5a094504195a05490934090a5a094504195a0549090a5a094a0535341504195a05490)) = box27135_14_gram42_run32 := by decide +kernel

private def box27135_14_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram42_run32.bind (run row27135Orientation.signs 4 0x90a5a394a094a053))).map Grid.toRows)
private def box27135_14_gram42_run64 : Option (Grid 12) := box27135_14_gram42_run64Rows.map Grid.ofRows
private theorem box27135_14_gram42_run64_eq : (box27135_14_gram42_run32.bind (run row27135Orientation.signs 4 0x90a5a394a094a053)) = box27135_14_gram42_run64 := by decide +kernel

private theorem box27135_14_gram42_run : box27135_14_gram0_right.bind (run row27135Orientation.signs 68 0x90a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a0549090a5a094504195a05490934090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a05353415041549090a5a094931090a5a0945091) = box27135_14_gram42_run64 :=
  run_from_eq row27135Orientation.signs 32 36 0x90a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a0549090a5a094504195a05490934090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a05353415041549090a5a094931090a5a0945091 box27135_14_gram42_run0_eq (run_from_eq row27135Orientation.signs 32 4 0x90a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a0549090a5a094504195a05490934090a5a094504195a0549090a5a094a0535341504195a05490 box27135_14_gram42_run32_eq (box27135_14_gram42_run64_eq))

private def box27135_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram42_run64 0 0 4 6 (-103904103528703) false).map Grid.toRows)
private def box27135_14_gram42_left : Option (Grid 12) := box27135_14_gram42_leftRows.map Grid.ofRows
private theorem box27135_14_gram42_left_eq : splitChild? row27135Orientation.signs box27135_14_gram42_run64 0 0 4 6 (-103904103528703) false = box27135_14_gram42_left := by decide +kernel

private def box27135_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_14_gram42_run64 0 0 4 6 (-103904103528703) true).map Grid.toRows)
private def box27135_14_gram42_right : Option (Grid 12) := box27135_14_gram42_rightRows.map Grid.ofRows
private theorem box27135_14_gram42_right_eq : splitChild? row27135Orientation.signs box27135_14_gram42_run64 0 0 4 6 (-103904103528703) true = box27135_14_gram42_right := by decide +kernel

private def box27135_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram42_left.bind (run row27135Orientation.signs 3 0x60a4a6946094))).map Grid.toRows)
private def box27135_14_gram43_run0 : Option (Grid 12) := box27135_14_gram43_run0Rows.map Grid.ofRows
private theorem box27135_14_gram43_run0_eq : (box27135_14_gram42_left.bind (run row27135Orientation.signs 3 0x60a4a6946094)) = box27135_14_gram43_run0 := by decide +kernel

private theorem box27135_14_gram43_run : box27135_14_gram42_left.bind (run row27135Orientation.signs 3 0x60a4a6946094) = box27135_14_gram43_run0 :=
  box27135_14_gram43_run0_eq

def box27135_14_gram43 : Tree 12 := .close 3 0x60a4a6946094
private theorem box27135_14_gram43_checked : box27135_14_gram43.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram42_left = true :=
  Tree.checkToFrom_close_eq box27135_14_gram43_run (by decide +kernel)

private def box27135_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram42_right.bind (run row27135Orientation.signs 32 0xa095a09495a0954050a990a5a095a09495a0954050a990a5a095a094504195a05490954050a990a5a094a0535341504195a05490954090a5a094a0535341504195a054909540))).map Grid.toRows)
private def box27135_14_gram44_run0 : Option (Grid 12) := box27135_14_gram44_run0Rows.map Grid.ofRows
private theorem box27135_14_gram44_run0_eq : (box27135_14_gram42_right.bind (run row27135Orientation.signs 32 0xa095a09495a0954050a990a5a095a09495a0954050a990a5a095a094504195a05490954050a990a5a094a0535341504195a05490954090a5a094a0535341504195a054909540)) = box27135_14_gram44_run0 := by decide +kernel

private def box27135_14_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_14_gram44_run0.bind (run row27135Orientation.signs 3 0xa095a09495a0))).map Grid.toRows)
private def box27135_14_gram44_run32 : Option (Grid 12) := box27135_14_gram44_run32Rows.map Grid.ofRows
private theorem box27135_14_gram44_run32_eq : (box27135_14_gram44_run0.bind (run row27135Orientation.signs 3 0xa095a09495a0)) = box27135_14_gram44_run32 := by decide +kernel

private theorem box27135_14_gram44_run : box27135_14_gram42_right.bind (run row27135Orientation.signs 35 0xa095a09495a0954050a990a5a095a09495a0954050a990a5a095a094504195a05490954050a990a5a094a0535341504195a05490954090a5a094a0535341504195a054909540) = box27135_14_gram44_run32 :=
  run_from_eq row27135Orientation.signs 32 3 0xa095a09495a0954050a990a5a095a09495a0954050a990a5a095a094504195a05490954050a990a5a094a0535341504195a05490954090a5a094a0535341504195a054909540 box27135_14_gram44_run0_eq (box27135_14_gram44_run32_eq)

def box27135_14_gram44 : Tree 12 := .close 35 0xa095a09495a0954050a990a5a095a09495a0954050a990a5a095a094504195a05490954050a990a5a094a0535341504195a05490954090a5a094a0535341504195a054909540
private theorem box27135_14_gram44_checked : box27135_14_gram44.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box27135_14_gram44_run (by decide +kernel)

def box27135_14_gram42 : Tree 12 := .split 68 0x90a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a0549090a5a094504195a05490934090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a05353415041549090a5a094931090a5a0945091 4 6 (-103904103528703) box27135_14_gram43 box27135_14_gram44
private theorem box27135_14_gram42_checked : box27135_14_gram42.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27135_14_gram42_run box27135_14_gram42_left_eq box27135_14_gram42_right_eq box27135_14_gram43_checked box27135_14_gram44_checked

def box27135_14_gram0 : Tree 12 := .split 10 0x21303210213032102130321064a9a04390412130 0 9 (-61407407992895) box27135_14_gram1 box27135_14_gram42
private theorem box27135_14_gram0_checked : box27135_14_gram0.checkToFrom row27135Orientation.signs (fun _ => false) box27135_14_start = true :=
  Tree.checkToFrom_split_eq box27135_14_gram0_run box27135_14_gram0_left_eq box27135_14_gram0_right_eq box27135_14_gram1_checked box27135_14_gram42_checked

def box27135_14 : CoherenceTree 12 := .box box27135_14_gram0

theorem box27135_14_checked : box27135_14.withAngles row27135Pattern row27135Orientation.signs row27135Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27135Pattern) (s := row27135Orientation.signs) (cuts := row27135Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27135_14_gram0)
    box27135_14_start_eq box27135_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
