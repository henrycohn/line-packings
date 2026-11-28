module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11138 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11138_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11138Pattern row11138Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box11138_9_start : Option (Grid 12) := box11138_9_startRows.map Grid.ofRows
private theorem box11138_9_start_eq : (some (angleStart row11138Pattern row11138Cuts (207112806300908, 207482242207841))) = box11138_9_start := by decide +kernel

private def box11138_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_start.bind (run row11138Orientation.signs 4 0x74a9a04272613210))).map Grid.toRows)
private def box11138_9_gram0_run0 : Option (Grid 12) := box11138_9_gram0_run0Rows.map Grid.ofRows
private theorem box11138_9_gram0_run0_eq : (box11138_9_start.bind (run row11138Orientation.signs 4 0x74a9a04272613210)) = box11138_9_gram0_run0 := by decide +kernel

private theorem box11138_9_gram0_run : box11138_9_start.bind (run row11138Orientation.signs 4 0x74a9a04272613210) = box11138_9_gram0_run0 :=
  box11138_9_gram0_run0_eq

private def box11138_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram0_run0 0 0 4 7 (-127510025313596) false).map Grid.toRows)
private def box11138_9_gram0_left : Option (Grid 12) := box11138_9_gram0_leftRows.map Grid.ofRows
private theorem box11138_9_gram0_left_eq : splitChild? row11138Orientation.signs box11138_9_gram0_run0 0 0 4 7 (-127510025313596) false = box11138_9_gram0_left := by decide +kernel

private def box11138_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram0_run0 0 0 4 7 (-127510025313596) true).map Grid.toRows)
private def box11138_9_gram0_right : Option (Grid 12) := box11138_9_gram0_rightRows.map Grid.ofRows
private theorem box11138_9_gram0_right_eq : splitChild? row11138Orientation.signs box11138_9_gram0_run0 0 0 4 7 (-127510025313596) true = box11138_9_gram0_right := by decide +kernel

private theorem box11138_9_gram1_run : box11138_9_gram0_left.bind (run row11138Orientation.signs 0 0x0) = box11138_9_gram0_left :=
  run_from_zero row11138Orientation.signs 0 box11138_9_gram0_left

private def box11138_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram0_left 0 0 3 4 (72198795311850) false).map Grid.toRows)
private def box11138_9_gram1_left : Option (Grid 12) := box11138_9_gram1_leftRows.map Grid.ofRows
private theorem box11138_9_gram1_left_eq : splitChild? row11138Orientation.signs box11138_9_gram0_left 0 0 3 4 (72198795311850) false = box11138_9_gram1_left := by decide +kernel

private def box11138_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram0_left 0 0 3 4 (72198795311850) true).map Grid.toRows)
private def box11138_9_gram1_right : Option (Grid 12) := box11138_9_gram1_rightRows.map Grid.ofRows
private theorem box11138_9_gram1_right_eq : splitChild? row11138Orientation.signs box11138_9_gram0_left 0 0 3 4 (72198795311850) true = box11138_9_gram1_right := by decide +kernel

private theorem box11138_9_gram2_run : box11138_9_gram1_left.bind (run row11138Orientation.signs 0 0x0) = box11138_9_gram1_left :=
  run_from_zero row11138Orientation.signs 0 box11138_9_gram1_left

private def box11138_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram1_left 0 0 4 7 (-167496133760719) false).map Grid.toRows)
private def box11138_9_gram2_left : Option (Grid 12) := box11138_9_gram2_leftRows.map Grid.ofRows
private theorem box11138_9_gram2_left_eq : splitChild? row11138Orientation.signs box11138_9_gram1_left 0 0 4 7 (-167496133760719) false = box11138_9_gram2_left := by decide +kernel

private def box11138_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram1_left 0 0 4 7 (-167496133760719) true).map Grid.toRows)
private def box11138_9_gram2_right : Option (Grid 12) := box11138_9_gram2_rightRows.map Grid.ofRows
private theorem box11138_9_gram2_right_eq : splitChild? row11138Orientation.signs box11138_9_gram1_left 0 0 4 7 (-167496133760719) true = box11138_9_gram2_right := by decide +kernel

private def box11138_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram2_left.bind (run row11138Orientation.signs 9 0x823032404031437171648143619491748473))).map Grid.toRows)
private def box11138_9_gram3_run0 : Option (Grid 12) := box11138_9_gram3_run0Rows.map Grid.ofRows
private theorem box11138_9_gram3_run0_eq : (box11138_9_gram2_left.bind (run row11138Orientation.signs 9 0x823032404031437171648143619491748473)) = box11138_9_gram3_run0 := by decide +kernel

private theorem box11138_9_gram3_run : box11138_9_gram2_left.bind (run row11138Orientation.signs 9 0x823032404031437171648143619491748473) = box11138_9_gram3_run0 :=
  box11138_9_gram3_run0_eq

private def box11138_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram3_run0 0 0 4 7 (-187489187984280) false).map Grid.toRows)
private def box11138_9_gram3_left : Option (Grid 12) := box11138_9_gram3_leftRows.map Grid.ofRows
private theorem box11138_9_gram3_left_eq : splitChild? row11138Orientation.signs box11138_9_gram3_run0 0 0 4 7 (-187489187984280) false = box11138_9_gram3_left := by decide +kernel

private def box11138_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram3_run0 0 0 4 7 (-187489187984280) true).map Grid.toRows)
private def box11138_9_gram3_right : Option (Grid 12) := box11138_9_gram3_rightRows.map Grid.ofRows
private theorem box11138_9_gram3_right_eq : splitChild? row11138Orientation.signs box11138_9_gram3_run0 0 0 4 7 (-187489187984280) true = box11138_9_gram3_right := by decide +kernel

private def box11138_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram3_left.bind (run row11138Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11138_9_gram4_run0 : Option (Grid 12) := box11138_9_gram4_run0Rows.map Grid.ofRows
private theorem box11138_9_gram4_run0_eq : (box11138_9_gram3_left.bind (run row11138Orientation.signs 1 0x7041)) = box11138_9_gram4_run0 := by decide +kernel

private theorem box11138_9_gram4_run : box11138_9_gram3_left.bind (run row11138Orientation.signs 1 0x7041) = box11138_9_gram4_run0 :=
  box11138_9_gram4_run0_eq

def box11138_9_gram4 : Tree 12 := .close 1 0x7041
private theorem box11138_9_gram4_checked : box11138_9_gram4.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box11138_9_gram4_run (by decide +kernel)

private def box11138_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram3_right.bind (run row11138Orientation.signs 10 0x98a7a84384a7a964a86163a7a6749374a1749764))).map Grid.toRows)
private def box11138_9_gram5_run0 : Option (Grid 12) := box11138_9_gram5_run0Rows.map Grid.ofRows
private theorem box11138_9_gram5_run0_eq : (box11138_9_gram3_right.bind (run row11138Orientation.signs 10 0x98a7a84384a7a964a86163a7a6749374a1749764)) = box11138_9_gram5_run0 := by decide +kernel

private theorem box11138_9_gram5_run : box11138_9_gram3_right.bind (run row11138Orientation.signs 10 0x98a7a84384a7a964a86163a7a6749374a1749764) = box11138_9_gram5_run0 :=
  box11138_9_gram5_run0_eq

private def box11138_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram5_run0 0 0 3 4 (38521784714806) false).map Grid.toRows)
private def box11138_9_gram5_left : Option (Grid 12) := box11138_9_gram5_leftRows.map Grid.ofRows
private theorem box11138_9_gram5_left_eq : splitChild? row11138Orientation.signs box11138_9_gram5_run0 0 0 3 4 (38521784714806) false = box11138_9_gram5_left := by decide +kernel

private def box11138_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram5_run0 0 0 3 4 (38521784714806) true).map Grid.toRows)
private def box11138_9_gram5_right : Option (Grid 12) := box11138_9_gram5_rightRows.map Grid.ofRows
private theorem box11138_9_gram5_right_eq : splitChild? row11138Orientation.signs box11138_9_gram5_run0 0 0 3 4 (38521784714806) true = box11138_9_gram5_right := by decide +kernel

private def box11138_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram5_left.bind (run row11138Orientation.signs 6 0xa2433240b398936484734031))).map Grid.toRows)
private def box11138_9_gram6_run0 : Option (Grid 12) := box11138_9_gram6_run0Rows.map Grid.ofRows
private theorem box11138_9_gram6_run0_eq : (box11138_9_gram5_left.bind (run row11138Orientation.signs 6 0xa2433240b398936484734031)) = box11138_9_gram6_run0 := by decide +kernel

private theorem box11138_9_gram6_run : box11138_9_gram5_left.bind (run row11138Orientation.signs 6 0xa2433240b398936484734031) = box11138_9_gram6_run0 :=
  box11138_9_gram6_run0_eq

private def box11138_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram6_run0 0 0 4 7 (-177492660872500) false).map Grid.toRows)
private def box11138_9_gram6_left : Option (Grid 12) := box11138_9_gram6_leftRows.map Grid.ofRows
private theorem box11138_9_gram6_left_eq : splitChild? row11138Orientation.signs box11138_9_gram6_run0 0 0 4 7 (-177492660872500) false = box11138_9_gram6_left := by decide +kernel

private def box11138_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram6_run0 0 0 4 7 (-177492660872500) true).map Grid.toRows)
private def box11138_9_gram6_right : Option (Grid 12) := box11138_9_gram6_rightRows.map Grid.ofRows
private theorem box11138_9_gram6_right_eq : splitChild? row11138Orientation.signs box11138_9_gram6_run0 0 0 4 7 (-177492660872500) true = box11138_9_gram6_right := by decide +kernel

private def box11138_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram6_left.bind (run row11138Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11138_9_gram7_run0 : Option (Grid 12) := box11138_9_gram7_run0Rows.map Grid.ofRows
private theorem box11138_9_gram7_run0_eq : (box11138_9_gram6_left.bind (run row11138Orientation.signs 1 0x7041)) = box11138_9_gram7_run0 := by decide +kernel

private theorem box11138_9_gram7_run : box11138_9_gram6_left.bind (run row11138Orientation.signs 1 0x7041) = box11138_9_gram7_run0 :=
  box11138_9_gram7_run0_eq

def box11138_9_gram7 : Tree 12 := .close 1 0x7041
private theorem box11138_9_gram7_checked : box11138_9_gram7.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box11138_9_gram7_run (by decide +kernel)

private def box11138_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram6_right.bind (run row11138Orientation.signs 19 0x42b8b497b2a5b784ba93b493b783b243824384b9b39898a793a7b394a974a37493749764b493))).map Grid.toRows)
private def box11138_9_gram8_run0 : Option (Grid 12) := box11138_9_gram8_run0Rows.map Grid.ofRows
private theorem box11138_9_gram8_run0_eq : (box11138_9_gram6_right.bind (run row11138Orientation.signs 19 0x42b8b497b2a5b784ba93b493b783b243824384b9b39898a793a7b394a974a37493749764b493)) = box11138_9_gram8_run0 := by decide +kernel

private theorem box11138_9_gram8_run : box11138_9_gram6_right.bind (run row11138Orientation.signs 19 0x42b8b497b2a5b784ba93b493b783b243824384b9b39898a793a7b394a974a37493749764b493) = box11138_9_gram8_run0 :=
  box11138_9_gram8_run0_eq

def box11138_9_gram8 : Tree 12 := .close 19 0x42b8b497b2a5b784ba93b493b783b243824384b9b39898a793a7b394a974a37493749764b493
private theorem box11138_9_gram8_checked : box11138_9_gram8.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box11138_9_gram8_run (by decide +kernel)

def box11138_9_gram6 : Tree 12 := .split 6 0xa2433240b398936484734031 4 7 (-177492660872500) box11138_9_gram7 box11138_9_gram8
private theorem box11138_9_gram6_checked : box11138_9_gram6.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box11138_9_gram6_run box11138_9_gram6_left_eq box11138_9_gram6_right_eq box11138_9_gram7_checked box11138_9_gram8_checked

private def box11138_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram5_right.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_9_gram9_run0 : Option (Grid 12) := box11138_9_gram9_run0Rows.map Grid.ofRows
private theorem box11138_9_gram9_run0_eq : (box11138_9_gram5_right.bind (run row11138Orientation.signs 1 0x7043)) = box11138_9_gram9_run0 := by decide +kernel

private theorem box11138_9_gram9_run : box11138_9_gram5_right.bind (run row11138Orientation.signs 1 0x7043) = box11138_9_gram9_run0 :=
  box11138_9_gram9_run0_eq

def box11138_9_gram9 : Tree 12 := .close 1 0x7043
private theorem box11138_9_gram9_checked : box11138_9_gram9.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box11138_9_gram9_run (by decide +kernel)

def box11138_9_gram5 : Tree 12 := .split 10 0x98a7a84384a7a964a86163a7a6749374a1749764 3 4 (38521784714806) box11138_9_gram6 box11138_9_gram9
private theorem box11138_9_gram5_checked : box11138_9_gram5.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box11138_9_gram5_run box11138_9_gram5_left_eq box11138_9_gram5_right_eq box11138_9_gram6_checked box11138_9_gram9_checked

def box11138_9_gram3 : Tree 12 := .split 9 0x823032404031437171648143619491748473 4 7 (-187489187984280) box11138_9_gram4 box11138_9_gram5
private theorem box11138_9_gram3_checked : box11138_9_gram3.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box11138_9_gram3_run box11138_9_gram3_left_eq box11138_9_gram3_right_eq box11138_9_gram4_checked box11138_9_gram5_checked

private theorem box11138_9_gram10_run : box11138_9_gram2_right.bind (run row11138Orientation.signs 0 0x0) = box11138_9_gram2_right :=
  run_from_zero row11138Orientation.signs 0 box11138_9_gram2_right

private def box11138_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram2_right 0 0 3 4 (47758101086882) false).map Grid.toRows)
private def box11138_9_gram10_left : Option (Grid 12) := box11138_9_gram10_leftRows.map Grid.ofRows
private theorem box11138_9_gram10_left_eq : splitChild? row11138Orientation.signs box11138_9_gram2_right 0 0 3 4 (47758101086882) false = box11138_9_gram10_left := by decide +kernel

private def box11138_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram2_right 0 0 3 4 (47758101086882) true).map Grid.toRows)
private def box11138_9_gram10_right : Option (Grid 12) := box11138_9_gram10_rightRows.map Grid.ofRows
private theorem box11138_9_gram10_right_eq : splitChild? row11138Orientation.signs box11138_9_gram2_right 0 0 3 4 (47758101086882) true = box11138_9_gram10_right := by decide +kernel

private def box11138_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram10_left.bind (run row11138Orientation.signs 3 0x823032404031))).map Grid.toRows)
private def box11138_9_gram11_run0 : Option (Grid 12) := box11138_9_gram11_run0Rows.map Grid.ofRows
private theorem box11138_9_gram11_run0_eq : (box11138_9_gram10_left.bind (run row11138Orientation.signs 3 0x823032404031)) = box11138_9_gram11_run0 := by decide +kernel

private theorem box11138_9_gram11_run : box11138_9_gram10_left.bind (run row11138Orientation.signs 3 0x823032404031) = box11138_9_gram11_run0 :=
  box11138_9_gram11_run0_eq

private def box11138_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram11_run0 0 0 4 7 (-147503079537158) false).map Grid.toRows)
private def box11138_9_gram11_left : Option (Grid 12) := box11138_9_gram11_leftRows.map Grid.ofRows
private theorem box11138_9_gram11_left_eq : splitChild? row11138Orientation.signs box11138_9_gram11_run0 0 0 4 7 (-147503079537158) false = box11138_9_gram11_left := by decide +kernel

private def box11138_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram11_run0 0 0 4 7 (-147503079537158) true).map Grid.toRows)
private def box11138_9_gram11_right : Option (Grid 12) := box11138_9_gram11_rightRows.map Grid.ofRows
private theorem box11138_9_gram11_right_eq : splitChild? row11138Orientation.signs box11138_9_gram11_run0 0 0 4 7 (-147503079537158) true = box11138_9_gram11_right := by decide +kernel

private def box11138_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram11_left.bind (run row11138Orientation.signs 11 0x84b998a7a84384a7a964a86363a763a4a67497648473))).map Grid.toRows)
private def box11138_9_gram12_run0 : Option (Grid 12) := box11138_9_gram12_run0Rows.map Grid.ofRows
private theorem box11138_9_gram12_run0_eq : (box11138_9_gram11_left.bind (run row11138Orientation.signs 11 0x84b998a7a84384a7a964a86363a763a4a67497648473)) = box11138_9_gram12_run0 := by decide +kernel

private theorem box11138_9_gram12_run : box11138_9_gram11_left.bind (run row11138Orientation.signs 11 0x84b998a7a84384a7a964a86363a763a4a67497648473) = box11138_9_gram12_run0 :=
  box11138_9_gram12_run0_eq

private def box11138_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram12_run0 0 0 3 4 (35537753974398) false).map Grid.toRows)
private def box11138_9_gram12_left : Option (Grid 12) := box11138_9_gram12_leftRows.map Grid.ofRows
private theorem box11138_9_gram12_left_eq : splitChild? row11138Orientation.signs box11138_9_gram12_run0 0 0 3 4 (35537753974398) false = box11138_9_gram12_left := by decide +kernel

private def box11138_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram12_run0 0 0 3 4 (35537753974398) true).map Grid.toRows)
private def box11138_9_gram12_right : Option (Grid 12) := box11138_9_gram12_rightRows.map Grid.ofRows
private theorem box11138_9_gram12_right_eq : splitChild? row11138Orientation.signs box11138_9_gram12_run0 0 0 3 4 (35537753974398) true = box11138_9_gram12_right := by decide +kernel

private def box11138_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram12_left.bind (run row11138Orientation.signs 9 0x93646384a84384b998a7a843324084734031))).map Grid.toRows)
private def box11138_9_gram13_run0 : Option (Grid 12) := box11138_9_gram13_run0Rows.map Grid.ofRows
private theorem box11138_9_gram13_run0_eq : (box11138_9_gram12_left.bind (run row11138Orientation.signs 9 0x93646384a84384b998a7a843324084734031)) = box11138_9_gram13_run0 := by decide +kernel

private theorem box11138_9_gram13_run : box11138_9_gram12_left.bind (run row11138Orientation.signs 9 0x93646384a84384b998a7a843324084734031) = box11138_9_gram13_run0 :=
  box11138_9_gram13_run0_eq

private def box11138_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram13_run0 0 0 4 7 (-157499606648939) false).map Grid.toRows)
private def box11138_9_gram13_left : Option (Grid 12) := box11138_9_gram13_leftRows.map Grid.ofRows
private theorem box11138_9_gram13_left_eq : splitChild? row11138Orientation.signs box11138_9_gram13_run0 0 0 4 7 (-157499606648939) false = box11138_9_gram13_left := by decide +kernel

private def box11138_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram13_run0 0 0 4 7 (-157499606648939) true).map Grid.toRows)
private def box11138_9_gram13_right : Option (Grid 12) := box11138_9_gram13_rightRows.map Grid.ofRows
private theorem box11138_9_gram13_right_eq : splitChild? row11138Orientation.signs box11138_9_gram13_run0 0 0 4 7 (-157499606648939) true = box11138_9_gram13_right := by decide +kernel

private def box11138_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram13_left.bind (run row11138Orientation.signs 31 0x32a6a2b5b2a532b4b3846384b2848264ba93b493a243824384b998a786a793a7a387b384a964a864b493a84384b9b39898a76394a974a674937497648473))).map Grid.toRows)
private def box11138_9_gram14_run0 : Option (Grid 12) := box11138_9_gram14_run0Rows.map Grid.ofRows
private theorem box11138_9_gram14_run0_eq : (box11138_9_gram13_left.bind (run row11138Orientation.signs 31 0x32a6a2b5b2a532b4b3846384b2848264ba93b493a243824384b998a786a793a7a387b384a964a864b493a84384b9b39898a76394a974a674937497648473)) = box11138_9_gram14_run0 := by decide +kernel

private theorem box11138_9_gram14_run : box11138_9_gram13_left.bind (run row11138Orientation.signs 31 0x32a6a2b5b2a532b4b3846384b2848264ba93b493a243824384b998a786a793a7a387b384a964a864b493a84384b9b39898a76394a974a674937497648473) = box11138_9_gram14_run0 :=
  box11138_9_gram14_run0_eq

def box11138_9_gram14 : Tree 12 := .close 31 0x32a6a2b5b2a532b4b3846384b2848264ba93b493a243824384b998a786a793a7a387b384a964a864b493a84384b9b39898a76394a974a674937497648473
private theorem box11138_9_gram14_checked : box11138_9_gram14.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box11138_9_gram14_run (by decide +kernel)

private def box11138_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram13_right.bind (run row11138Orientation.signs 23 0x42b84286b2a582b4b2848264ba93b493a243824384b9b39898a793766374a964a864a8436384a674937497648473))).map Grid.toRows)
private def box11138_9_gram15_run0 : Option (Grid 12) := box11138_9_gram15_run0Rows.map Grid.ofRows
private theorem box11138_9_gram15_run0_eq : (box11138_9_gram13_right.bind (run row11138Orientation.signs 23 0x42b84286b2a582b4b2848264ba93b493a243824384b9b39898a793766374a964a864a8436384a674937497648473)) = box11138_9_gram15_run0 := by decide +kernel

private theorem box11138_9_gram15_run : box11138_9_gram13_right.bind (run row11138Orientation.signs 23 0x42b84286b2a582b4b2848264ba93b493a243824384b9b39898a793766374a964a864a8436384a674937497648473) = box11138_9_gram15_run0 :=
  box11138_9_gram15_run0_eq

def box11138_9_gram15 : Tree 12 := .close 23 0x42b84286b2a582b4b2848264ba93b493a243824384b9b39898a793766374a964a864a8436384a674937497648473
private theorem box11138_9_gram15_checked : box11138_9_gram15.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box11138_9_gram15_run (by decide +kernel)

def box11138_9_gram13 : Tree 12 := .split 9 0x93646384a84384b998a7a843324084734031 4 7 (-157499606648939) box11138_9_gram14 box11138_9_gram15
private theorem box11138_9_gram13_checked : box11138_9_gram13.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box11138_9_gram13_run box11138_9_gram13_left_eq box11138_9_gram13_right_eq box11138_9_gram14_checked box11138_9_gram15_checked

private def box11138_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram12_right.bind (run row11138Orientation.signs 32 0xb394b384b493b482b34282b9b4a993b892b8ba97b783b243b34292864286b493b243824384b9b39898a7b4938273a843324084b9b39898a7937493648473a8434031))).map Grid.toRows)
private def box11138_9_gram16_run0 : Option (Grid 12) := box11138_9_gram16_run0Rows.map Grid.ofRows
private theorem box11138_9_gram16_run0_eq : (box11138_9_gram12_right.bind (run row11138Orientation.signs 32 0xb394b384b493b482b34282b9b4a993b892b8ba97b783b243b34292864286b493b243824384b9b39898a7b4938273a843324084b9b39898a7937493648473a8434031)) = box11138_9_gram16_run0 := by decide +kernel

private def box11138_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram16_run0.bind (run row11138Orientation.signs 1 0xb394))).map Grid.toRows)
private def box11138_9_gram16_run32 : Option (Grid 12) := box11138_9_gram16_run32Rows.map Grid.ofRows
private theorem box11138_9_gram16_run32_eq : (box11138_9_gram16_run0.bind (run row11138Orientation.signs 1 0xb394)) = box11138_9_gram16_run32 := by decide +kernel

private theorem box11138_9_gram16_run : box11138_9_gram12_right.bind (run row11138Orientation.signs 33 0xb394b384b493b482b34282b9b4a993b892b8ba97b783b243b34292864286b493b243824384b9b39898a7b4938273a843324084b9b39898a7937493648473a8434031) = box11138_9_gram16_run32 :=
  run_from_eq row11138Orientation.signs 32 1 0xb394b384b493b482b34282b9b4a993b892b8ba97b783b243b34292864286b493b243824384b9b39898a7b4938273a843324084b9b39898a7937493648473a8434031 box11138_9_gram16_run0_eq (box11138_9_gram16_run32_eq)

def box11138_9_gram16 : Tree 12 := .close 33 0xb394b384b493b482b34282b9b4a993b892b8ba97b783b243b34292864286b493b243824384b9b39898a7b4938273a843324084b9b39898a7937493648473a8434031
private theorem box11138_9_gram16_checked : box11138_9_gram16.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box11138_9_gram16_run (by decide +kernel)

def box11138_9_gram12 : Tree 12 := .split 11 0x84b998a7a84384a7a964a86363a763a4a67497648473 3 4 (35537753974398) box11138_9_gram13 box11138_9_gram16
private theorem box11138_9_gram12_checked : box11138_9_gram12.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box11138_9_gram12_run box11138_9_gram12_left_eq box11138_9_gram12_right_eq box11138_9_gram13_checked box11138_9_gram16_checked

private def box11138_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram11_right.bind (run row11138Orientation.signs 5 0xb4a9a96463a4a6749764))).map Grid.toRows)
private def box11138_9_gram17_run0 : Option (Grid 12) := box11138_9_gram17_run0Rows.map Grid.ofRows
private theorem box11138_9_gram17_run0_eq : (box11138_9_gram11_right.bind (run row11138Orientation.signs 5 0xb4a9a96463a4a6749764)) = box11138_9_gram17_run0 := by decide +kernel

private theorem box11138_9_gram17_run : box11138_9_gram11_right.bind (run row11138Orientation.signs 5 0xb4a9a96463a4a6749764) = box11138_9_gram17_run0 :=
  box11138_9_gram17_run0_eq

private def box11138_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram17_run0 0 0 3 4 (35537753974398) false).map Grid.toRows)
private def box11138_9_gram17_left : Option (Grid 12) := box11138_9_gram17_leftRows.map Grid.ofRows
private theorem box11138_9_gram17_left_eq : splitChild? row11138Orientation.signs box11138_9_gram17_run0 0 0 3 4 (35537753974398) false = box11138_9_gram17_left := by decide +kernel

private def box11138_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram17_run0 0 0 3 4 (35537753974398) true).map Grid.toRows)
private def box11138_9_gram17_right : Option (Grid 12) := box11138_9_gram17_rightRows.map Grid.ofRows
private theorem box11138_9_gram17_right_eq : splitChild? row11138Orientation.signs box11138_9_gram17_run0 0 0 3 4 (35537753974398) true = box11138_9_gram17_right := by decide +kernel

private def box11138_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram17_left.bind (run row11138Orientation.signs 14 0xb2a5ba93b243b384b493b3848473a24384a7a39793749364a8636374))).map Grid.toRows)
private def box11138_9_gram18_run0 : Option (Grid 12) := box11138_9_gram18_run0Rows.map Grid.ofRows
private theorem box11138_9_gram18_run0_eq : (box11138_9_gram17_left.bind (run row11138Orientation.signs 14 0xb2a5ba93b243b384b493b3848473a24384a7a39793749364a8636374)) = box11138_9_gram18_run0 := by decide +kernel

private theorem box11138_9_gram18_run : box11138_9_gram17_left.bind (run row11138Orientation.signs 14 0xb2a5ba93b243b384b493b3848473a24384a7a39793749364a8636374) = box11138_9_gram18_run0 :=
  box11138_9_gram18_run0_eq

def box11138_9_gram18 : Tree 12 := .close 14 0xb2a5ba93b243b384b493b3848473a24384a7a39793749364a8636374
private theorem box11138_9_gram18_checked : box11138_9_gram18.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box11138_9_gram18_run (by decide +kernel)

private def box11138_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram17_right.bind (run row11138Orientation.signs 24 0x43b993b8b39898a7b394b482a8728462428682648473b243824384b9b39898a784a79364a863a2436342324093744031))).map Grid.toRows)
private def box11138_9_gram19_run0 : Option (Grid 12) := box11138_9_gram19_run0Rows.map Grid.ofRows
private theorem box11138_9_gram19_run0_eq : (box11138_9_gram17_right.bind (run row11138Orientation.signs 24 0x43b993b8b39898a7b394b482a8728462428682648473b243824384b9b39898a784a79364a863a2436342324093744031)) = box11138_9_gram19_run0 := by decide +kernel

private theorem box11138_9_gram19_run : box11138_9_gram17_right.bind (run row11138Orientation.signs 24 0x43b993b8b39898a7b394b482a8728462428682648473b243824384b9b39898a784a79364a863a2436342324093744031) = box11138_9_gram19_run0 :=
  box11138_9_gram19_run0_eq

def box11138_9_gram19 : Tree 12 := .close 24 0x43b993b8b39898a7b394b482a8728462428682648473b243824384b9b39898a784a79364a863a2436342324093744031
private theorem box11138_9_gram19_checked : box11138_9_gram19.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box11138_9_gram19_run (by decide +kernel)

def box11138_9_gram17 : Tree 12 := .split 5 0xb4a9a96463a4a6749764 3 4 (35537753974398) box11138_9_gram18 box11138_9_gram19
private theorem box11138_9_gram17_checked : box11138_9_gram17.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box11138_9_gram17_run box11138_9_gram17_left_eq box11138_9_gram17_right_eq box11138_9_gram18_checked box11138_9_gram19_checked

def box11138_9_gram11 : Tree 12 := .split 3 0x823032404031 4 7 (-147503079537158) box11138_9_gram12 box11138_9_gram17
private theorem box11138_9_gram11_checked : box11138_9_gram11.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box11138_9_gram11_run box11138_9_gram11_left_eq box11138_9_gram11_right_eq box11138_9_gram12_checked box11138_9_gram17_checked

private def box11138_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram10_right.bind (run row11138Orientation.signs 6 0x72a3a2436342324084734031))).map Grid.toRows)
private def box11138_9_gram20_run0 : Option (Grid 12) := box11138_9_gram20_run0Rows.map Grid.ofRows
private theorem box11138_9_gram20_run0_eq : (box11138_9_gram10_right.bind (run row11138Orientation.signs 6 0x72a3a2436342324084734031)) = box11138_9_gram20_run0 := by decide +kernel

private theorem box11138_9_gram20_run : box11138_9_gram10_right.bind (run row11138Orientation.signs 6 0x72a3a2436342324084734031) = box11138_9_gram20_run0 :=
  box11138_9_gram20_run0_eq

private def box11138_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram20_run0 0 0 4 7 (-147503079537158) false).map Grid.toRows)
private def box11138_9_gram20_left : Option (Grid 12) := box11138_9_gram20_leftRows.map Grid.ofRows
private theorem box11138_9_gram20_left_eq : splitChild? row11138Orientation.signs box11138_9_gram20_run0 0 0 4 7 (-147503079537158) false = box11138_9_gram20_left := by decide +kernel

private def box11138_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram20_run0 0 0 4 7 (-147503079537158) true).map Grid.toRows)
private def box11138_9_gram20_right : Option (Grid 12) := box11138_9_gram20_rightRows.map Grid.ofRows
private theorem box11138_9_gram20_right_eq : splitChild? row11138Orientation.signs box11138_9_gram20_run0 0 0 4 7 (-147503079537158) true = box11138_9_gram20_right := by decide +kernel

private def box11138_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram20_left.bind (run row11138Orientation.signs 25 0x42b8b497b2a5b493b783b342ba97b493b7834263b243b342b4938273b39898a784a7a9649364b254a86363a7a67493749764))).map Grid.toRows)
private def box11138_9_gram21_run0 : Option (Grid 12) := box11138_9_gram21_run0Rows.map Grid.ofRows
private theorem box11138_9_gram21_run0_eq : (box11138_9_gram20_left.bind (run row11138Orientation.signs 25 0x42b8b497b2a5b493b783b342ba97b493b7834263b243b342b4938273b39898a784a7a9649364b254a86363a7a67493749764)) = box11138_9_gram21_run0 := by decide +kernel

private theorem box11138_9_gram21_run : box11138_9_gram20_left.bind (run row11138Orientation.signs 25 0x42b8b497b2a5b493b783b342ba97b493b7834263b243b342b4938273b39898a784a7a9649364b254a86363a7a67493749764) = box11138_9_gram21_run0 :=
  box11138_9_gram21_run0_eq

def box11138_9_gram21 : Tree 12 := .close 25 0x42b8b497b2a5b493b783b342ba97b493b7834263b243b342b4938273b39898a784a7a9649364b254a86363a7a67493749764
private theorem box11138_9_gram21_checked : box11138_9_gram21.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box11138_9_gram21_run (by decide +kernel)

private def box11138_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram20_right.bind (run row11138Orientation.signs 32 0x43b993b8b39898a793a7a387b394a864a863b48263429340824084b98264b4828462906260428240928642866084b24384628240804384b9b4a9b39898a786a793a7a9648273a8639372634263a792764276a67493749764))).map Grid.toRows)
private def box11138_9_gram22_run0 : Option (Grid 12) := box11138_9_gram22_run0Rows.map Grid.ofRows
private theorem box11138_9_gram22_run0_eq : (box11138_9_gram20_right.bind (run row11138Orientation.signs 32 0x43b993b8b39898a793a7a387b394a864a863b48263429340824084b98264b4828462906260428240928642866084b24384628240804384b9b4a9b39898a786a793a7a9648273a8639372634263a792764276a67493749764)) = box11138_9_gram22_run0 := by decide +kernel

private def box11138_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram22_run0.bind (run row11138Orientation.signs 12 0x43b993b8b39898a793a7a387b394a864a863b48263429340))).map Grid.toRows)
private def box11138_9_gram22_run32 : Option (Grid 12) := box11138_9_gram22_run32Rows.map Grid.ofRows
private theorem box11138_9_gram22_run32_eq : (box11138_9_gram22_run0.bind (run row11138Orientation.signs 12 0x43b993b8b39898a793a7a387b394a864a863b48263429340)) = box11138_9_gram22_run32 := by decide +kernel

private theorem box11138_9_gram22_run : box11138_9_gram20_right.bind (run row11138Orientation.signs 44 0x43b993b8b39898a793a7a387b394a864a863b48263429340824084b98264b4828462906260428240928642866084b24384628240804384b9b4a9b39898a786a793a7a9648273a8639372634263a792764276a67493749764) = box11138_9_gram22_run32 :=
  run_from_eq row11138Orientation.signs 32 12 0x43b993b8b39898a793a7a387b394a864a863b48263429340824084b98264b4828462906260428240928642866084b24384628240804384b9b4a9b39898a786a793a7a9648273a8639372634263a792764276a67493749764 box11138_9_gram22_run0_eq (box11138_9_gram22_run32_eq)

def box11138_9_gram22 : Tree 12 := .close 44 0x43b993b8b39898a793a7a387b394a864a863b48263429340824084b98264b4828462906260428240928642866084b24384628240804384b9b4a9b39898a786a793a7a9648273a8639372634263a792764276a67493749764
private theorem box11138_9_gram22_checked : box11138_9_gram22.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box11138_9_gram22_run (by decide +kernel)

def box11138_9_gram20 : Tree 12 := .split 6 0x72a3a2436342324084734031 4 7 (-147503079537158) box11138_9_gram21 box11138_9_gram22
private theorem box11138_9_gram20_checked : box11138_9_gram20.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box11138_9_gram20_run box11138_9_gram20_left_eq box11138_9_gram20_right_eq box11138_9_gram21_checked box11138_9_gram22_checked

def box11138_9_gram10 : Tree 12 := .split 0 0x0 3 4 (47758101086882) box11138_9_gram11 box11138_9_gram20
private theorem box11138_9_gram10_checked : box11138_9_gram10.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box11138_9_gram10_run box11138_9_gram10_left_eq box11138_9_gram10_right_eq box11138_9_gram11_checked box11138_9_gram20_checked

def box11138_9_gram2 : Tree 12 := .split 0 0x0 4 7 (-167496133760719) box11138_9_gram3 box11138_9_gram10
private theorem box11138_9_gram2_checked : box11138_9_gram2.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box11138_9_gram2_run box11138_9_gram2_left_eq box11138_9_gram2_right_eq box11138_9_gram3_checked box11138_9_gram10_checked

private def box11138_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram1_right.bind (run row11138Orientation.signs 32 0x93a7928660849374a96440318240431084b998a7a674a964976484738273a86363424031324074304310a6747043403174304310403143107043403143104031))).map Grid.toRows)
private def box11138_9_gram23_run0 : Option (Grid 12) := box11138_9_gram23_run0Rows.map Grid.ofRows
private theorem box11138_9_gram23_run0_eq : (box11138_9_gram1_right.bind (run row11138Orientation.signs 32 0x93a7928660849374a96440318240431084b998a7a674a964976484738273a86363424031324074304310a6747043403174304310403143107043403143104031)) = box11138_9_gram23_run0 := by decide +kernel

private theorem box11138_9_gram23_run : box11138_9_gram1_right.bind (run row11138Orientation.signs 32 0x93a7928660849374a96440318240431084b998a7a674a964976484738273a86363424031324074304310a6747043403174304310403143107043403143104031) = box11138_9_gram23_run0 :=
  box11138_9_gram23_run0_eq

private def box11138_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram23_run0 0 0 3 4 (94619608242841) false).map Grid.toRows)
private def box11138_9_gram23_left : Option (Grid 12) := box11138_9_gram23_leftRows.map Grid.ofRows
private theorem box11138_9_gram23_left_eq : splitChild? row11138Orientation.signs box11138_9_gram23_run0 0 0 3 4 (94619608242841) false = box11138_9_gram23_left := by decide +kernel

private def box11138_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram23_run0 0 0 3 4 (94619608242841) true).map Grid.toRows)
private def box11138_9_gram23_right : Option (Grid 12) := box11138_9_gram23_rightRows.map Grid.ofRows
private theorem box11138_9_gram23_right_eq : splitChild? row11138Orientation.signs box11138_9_gram23_run0 0 0 3 4 (94619608242841) true = box11138_9_gram23_right := by decide +kernel

private def box11138_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram23_left.bind (run row11138Orientation.signs 32 0x7043438282403240842084b982b585634263b48253626342653253b8b39898a786a793a763a7a38782b54263b2435362b34263428540324065a3b4934263b2435362506263425042a8408240324084b9b4a953b8b39898a793a7a097a38754766084a96465a342635362634253427561a8403240514084b998a786a763a7a097a6749374a964976465a3a8407430a097a67484738073a043904370435362906240317430))).map Grid.toRows)
private def box11138_9_gram24_run0 : Option (Grid 12) := box11138_9_gram24_run0Rows.map Grid.ofRows
private theorem box11138_9_gram24_run0_eq : (box11138_9_gram23_left.bind (run row11138Orientation.signs 32 0x7043438282403240842084b982b585634263b48253626342653253b8b39898a786a793a763a7a38782b54263b2435362b34263428540324065a3b4934263b2435362506263425042a8408240324084b9b4a953b8b39898a793a7a097a38754766084a96465a342635362634253427561a8403240514084b998a786a763a7a097a6749374a964976465a3a8407430a097a67484738073a043904370435362906240317430)) = box11138_9_gram24_run0 := by decide +kernel

private def box11138_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram24_run0.bind (run row11138Orientation.signs 32 0x7043438282403240842084b982b585634263b48253626342653253b8b39898a786a793a763a7a38782b54263b2435362b34263428540324065a3b4934263b2435362506263425042a8408240324084b9b4a953b8b39898a793a7a097a38754766084a964))).map Grid.toRows)
private def box11138_9_gram24_run32 : Option (Grid 12) := box11138_9_gram24_run32Rows.map Grid.ofRows
private theorem box11138_9_gram24_run32_eq : (box11138_9_gram24_run0.bind (run row11138Orientation.signs 32 0x7043438282403240842084b982b585634263b48253626342653253b8b39898a786a793a763a7a38782b54263b2435362b34263428540324065a3b4934263b2435362506263425042a8408240324084b9b4a953b8b39898a793a7a097a38754766084a964)) = box11138_9_gram24_run32 := by decide +kernel

private def box11138_9_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram24_run32.bind (run row11138Orientation.signs 18 0x7043438282403240842084b982b585634263b48253626342653253b8b39898a786a793a7))).map Grid.toRows)
private def box11138_9_gram24_run64 : Option (Grid 12) := box11138_9_gram24_run64Rows.map Grid.ofRows
private theorem box11138_9_gram24_run64_eq : (box11138_9_gram24_run32.bind (run row11138Orientation.signs 18 0x7043438282403240842084b982b585634263b48253626342653253b8b39898a786a793a7)) = box11138_9_gram24_run64 := by decide +kernel

private theorem box11138_9_gram24_run : box11138_9_gram23_left.bind (run row11138Orientation.signs 82 0x7043438282403240842084b982b585634263b48253626342653253b8b39898a786a793a763a7a38782b54263b2435362b34263428540324065a3b4934263b2435362506263425042a8408240324084b9b4a953b8b39898a793a7a097a38754766084a96465a342635362634253427561a8403240514084b998a786a763a7a097a6749374a964976465a3a8407430a097a67484738073a043904370435362906240317430) = box11138_9_gram24_run64 :=
  run_from_eq row11138Orientation.signs 32 50 0x7043438282403240842084b982b585634263b48253626342653253b8b39898a786a793a763a7a38782b54263b2435362b34263428540324065a3b4934263b2435362506263425042a8408240324084b9b4a953b8b39898a793a7a097a38754766084a96465a342635362634253427561a8403240514084b998a786a763a7a097a6749374a964976465a3a8407430a097a67484738073a043904370435362906240317430 box11138_9_gram24_run0_eq (run_from_eq row11138Orientation.signs 32 18 0x7043438282403240842084b982b585634263b48253626342653253b8b39898a786a793a763a7a38782b54263b2435362b34263428540324065a3b4934263b2435362506263425042a8408240324084b9b4a953b8b39898a793a7a097a38754766084a964 box11138_9_gram24_run32_eq (box11138_9_gram24_run64_eq))

def box11138_9_gram24 : Tree 12 := .close 82 0x7043438282403240842084b982b585634263b48253626342653253b8b39898a786a793a763a7a38782b54263b2435362b34263428540324065a3b4934263b2435362506263425042a8408240324084b9b4a953b8b39898a793a7a097a38754766084a96465a342635362634253427561a8403240514084b998a786a763a7a097a6749374a964976465a3a8407430a097a67484738073a043904370435362906240317430
private theorem box11138_9_gram24_checked : box11138_9_gram24.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box11138_9_gram24_run (by decide +kernel)

private def box11138_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram23_right.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_9_gram25_run0 : Option (Grid 12) := box11138_9_gram25_run0Rows.map Grid.ofRows
private theorem box11138_9_gram25_run0_eq : (box11138_9_gram23_right.bind (run row11138Orientation.signs 1 0x7043)) = box11138_9_gram25_run0 := by decide +kernel

private theorem box11138_9_gram25_run : box11138_9_gram23_right.bind (run row11138Orientation.signs 1 0x7043) = box11138_9_gram25_run0 :=
  box11138_9_gram25_run0_eq

def box11138_9_gram25 : Tree 12 := .close 1 0x7043
private theorem box11138_9_gram25_checked : box11138_9_gram25.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box11138_9_gram25_run (by decide +kernel)

def box11138_9_gram23 : Tree 12 := .split 32 0x93a7928660849374a96440318240431084b998a7a674a964976484738273a86363424031324074304310a6747043403174304310403143107043403143104031 3 4 (94619608242841) box11138_9_gram24 box11138_9_gram25
private theorem box11138_9_gram23_checked : box11138_9_gram23.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box11138_9_gram23_run box11138_9_gram23_left_eq box11138_9_gram23_right_eq box11138_9_gram24_checked box11138_9_gram25_checked

def box11138_9_gram1 : Tree 12 := .split 0 0x0 3 4 (72198795311850) box11138_9_gram2 box11138_9_gram23
private theorem box11138_9_gram1_checked : box11138_9_gram1.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box11138_9_gram1_run box11138_9_gram1_left_eq box11138_9_gram1_right_eq box11138_9_gram2_checked box11138_9_gram23_checked

private def box11138_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram0_right.bind (run row11138Orientation.signs 1 0x72a4))).map Grid.toRows)
private def box11138_9_gram26_run0 : Option (Grid 12) := box11138_9_gram26_run0Rows.map Grid.ofRows
private theorem box11138_9_gram26_run0_eq : (box11138_9_gram0_right.bind (run row11138Orientation.signs 1 0x72a4)) = box11138_9_gram26_run0 := by decide +kernel

private theorem box11138_9_gram26_run : box11138_9_gram0_right.bind (run row11138Orientation.signs 1 0x72a4) = box11138_9_gram26_run0 :=
  box11138_9_gram26_run0_eq

private def box11138_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram26_run0 0 0 3 4 (103172542534525) false).map Grid.toRows)
private def box11138_9_gram26_left : Option (Grid 12) := box11138_9_gram26_leftRows.map Grid.ofRows
private theorem box11138_9_gram26_left_eq : splitChild? row11138Orientation.signs box11138_9_gram26_run0 0 0 3 4 (103172542534525) false = box11138_9_gram26_left := by decide +kernel

private def box11138_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram26_run0 0 0 3 4 (103172542534525) true).map Grid.toRows)
private def box11138_9_gram26_right : Option (Grid 12) := box11138_9_gram26_rightRows.map Grid.ofRows
private theorem box11138_9_gram26_right_eq : splitChild? row11138Orientation.signs box11138_9_gram26_run0 0 0 3 4 (103172542534525) true = box11138_9_gram26_right := by decide +kernel

private def box11138_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram26_left.bind (run row11138Orientation.signs 2 0x32102140))).map Grid.toRows)
private def box11138_9_gram27_run0 : Option (Grid 12) := box11138_9_gram27_run0Rows.map Grid.ofRows
private theorem box11138_9_gram27_run0_eq : (box11138_9_gram26_left.bind (run row11138Orientation.signs 2 0x32102140)) = box11138_9_gram27_run0 := by decide +kernel

private theorem box11138_9_gram27_run : box11138_9_gram26_left.bind (run row11138Orientation.signs 2 0x32102140) = box11138_9_gram27_run0 :=
  box11138_9_gram27_run0_eq

private def box11138_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram27_run0 0 0 4 7 (-87523916866473) false).map Grid.toRows)
private def box11138_9_gram27_left : Option (Grid 12) := box11138_9_gram27_leftRows.map Grid.ofRows
private theorem box11138_9_gram27_left_eq : splitChild? row11138Orientation.signs box11138_9_gram27_run0 0 0 4 7 (-87523916866473) false = box11138_9_gram27_left := by decide +kernel

private def box11138_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram27_run0 0 0 4 7 (-87523916866473) true).map Grid.toRows)
private def box11138_9_gram27_right : Option (Grid 12) := box11138_9_gram27_rightRows.map Grid.ofRows
private theorem box11138_9_gram27_right_eq : splitChild? row11138Orientation.signs box11138_9_gram27_run0 0 0 4 7 (-87523916866473) true = box11138_9_gram27_right := by decide +kernel

private theorem box11138_9_gram28_run : box11138_9_gram27_left.bind (run row11138Orientation.signs 0 0x0) = box11138_9_gram27_left :=
  run_from_zero row11138Orientation.signs 0 box11138_9_gram27_left

private def box11138_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram27_left 0 0 3 4 (63244974698219) false).map Grid.toRows)
private def box11138_9_gram28_left : Option (Grid 12) := box11138_9_gram28_leftRows.map Grid.ofRows
private theorem box11138_9_gram28_left_eq : splitChild? row11138Orientation.signs box11138_9_gram27_left 0 0 3 4 (63244974698219) false = box11138_9_gram28_left := by decide +kernel

private def box11138_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram27_left 0 0 3 4 (63244974698219) true).map Grid.toRows)
private def box11138_9_gram28_right : Option (Grid 12) := box11138_9_gram28_rightRows.map Grid.ofRows
private theorem box11138_9_gram28_right_eq : splitChild? row11138Orientation.signs box11138_9_gram27_left 0 0 3 4 (63244974698219) true = box11138_9_gram28_right := by decide +kernel

private theorem box11138_9_gram29_run : box11138_9_gram28_left.bind (run row11138Orientation.signs 0 0x0) = box11138_9_gram28_left :=
  run_from_zero row11138Orientation.signs 0 box11138_9_gram28_left

private def box11138_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram28_left 0 0 4 7 (-107516971090035) false).map Grid.toRows)
private def box11138_9_gram29_left : Option (Grid 12) := box11138_9_gram29_leftRows.map Grid.ofRows
private theorem box11138_9_gram29_left_eq : splitChild? row11138Orientation.signs box11138_9_gram28_left 0 0 4 7 (-107516971090035) false = box11138_9_gram29_left := by decide +kernel

private def box11138_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram28_left 0 0 4 7 (-107516971090035) true).map Grid.toRows)
private def box11138_9_gram29_right : Option (Grid 12) := box11138_9_gram29_rightRows.map Grid.ofRows
private theorem box11138_9_gram29_right_eq : splitChild? row11138Orientation.signs box11138_9_gram28_left 0 0 4 7 (-107516971090035) true = box11138_9_gram29_right := by decide +kernel

private def box11138_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram29_left.bind (run row11138Orientation.signs 3 0x63a4a6747264))).map Grid.toRows)
private def box11138_9_gram30_run0 : Option (Grid 12) := box11138_9_gram30_run0Rows.map Grid.ofRows
private theorem box11138_9_gram30_run0_eq : (box11138_9_gram29_left.bind (run row11138Orientation.signs 3 0x63a4a6747264)) = box11138_9_gram30_run0 := by decide +kernel

private theorem box11138_9_gram30_run : box11138_9_gram29_left.bind (run row11138Orientation.signs 3 0x63a4a6747264) = box11138_9_gram30_run0 :=
  box11138_9_gram30_run0_eq

private def box11138_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram30_run0 0 0 3 4 (43281190780066) false).map Grid.toRows)
private def box11138_9_gram30_left : Option (Grid 12) := box11138_9_gram30_leftRows.map Grid.ofRows
private theorem box11138_9_gram30_left_eq : splitChild? row11138Orientation.signs box11138_9_gram30_run0 0 0 3 4 (43281190780066) false = box11138_9_gram30_left := by decide +kernel

private def box11138_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram30_run0 0 0 3 4 (43281190780066) true).map Grid.toRows)
private def box11138_9_gram30_right : Option (Grid 12) := box11138_9_gram30_rightRows.map Grid.ofRows
private theorem box11138_9_gram30_right_eq : splitChild? row11138Orientation.signs box11138_9_gram30_run0 0 0 3 4 (43281190780066) true = box11138_9_gram30_right := by decide +kernel

private def box11138_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram30_left.bind (run row11138Orientation.signs 9 0x726442737243321032747261213032766374))).map Grid.toRows)
private def box11138_9_gram31_run0 : Option (Grid 12) := box11138_9_gram31_run0Rows.map Grid.ofRows
private theorem box11138_9_gram31_run0_eq : (box11138_9_gram30_left.bind (run row11138Orientation.signs 9 0x726442737243321032747261213032766374)) = box11138_9_gram31_run0 := by decide +kernel

private theorem box11138_9_gram31_run : box11138_9_gram30_left.bind (run row11138Orientation.signs 9 0x726442737243321032747261213032766374) = box11138_9_gram31_run0 :=
  box11138_9_gram31_run0_eq

def box11138_9_gram31 : Tree 12 := .close 9 0x726442737243321032747261213032766374
private theorem box11138_9_gram31_checked : box11138_9_gram31.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box11138_9_gram31_run (by decide +kernel)

private def box11138_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram30_right.bind (run row11138Orientation.signs 4 0x3276724332404031))).map Grid.toRows)
private def box11138_9_gram32_run0 : Option (Grid 12) := box11138_9_gram32_run0Rows.map Grid.ofRows
private theorem box11138_9_gram32_run0_eq : (box11138_9_gram30_right.bind (run row11138Orientation.signs 4 0x3276724332404031)) = box11138_9_gram32_run0 := by decide +kernel

private theorem box11138_9_gram32_run : box11138_9_gram30_right.bind (run row11138Orientation.signs 4 0x3276724332404031) = box11138_9_gram32_run0 :=
  box11138_9_gram32_run0_eq

def box11138_9_gram32 : Tree 12 := .close 4 0x3276724332404031
private theorem box11138_9_gram32_checked : box11138_9_gram32.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box11138_9_gram32_run (by decide +kernel)

def box11138_9_gram30 : Tree 12 := .split 3 0x63a4a6747264 3 4 (43281190780066) box11138_9_gram31 box11138_9_gram32
private theorem box11138_9_gram30_checked : box11138_9_gram30.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram29_left = true :=
  Tree.checkToFrom_split_eq box11138_9_gram30_run box11138_9_gram30_left_eq box11138_9_gram30_right_eq box11138_9_gram31_checked box11138_9_gram32_checked

private def box11138_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram29_right.bind (run row11138Orientation.signs 8 0x31202196327663a4a674927491747264))).map Grid.toRows)
private def box11138_9_gram33_run0 : Option (Grid 12) := box11138_9_gram33_run0Rows.map Grid.ofRows
private theorem box11138_9_gram33_run0_eq : (box11138_9_gram29_right.bind (run row11138Orientation.signs 8 0x31202196327663a4a674927491747264)) = box11138_9_gram33_run0 := by decide +kernel

private theorem box11138_9_gram33_run : box11138_9_gram29_right.bind (run row11138Orientation.signs 8 0x31202196327663a4a674927491747264) = box11138_9_gram33_run0 :=
  box11138_9_gram33_run0_eq

def box11138_9_gram33 : Tree 12 := .close 8 0x31202196327663a4a674927491747264
private theorem box11138_9_gram33_checked : box11138_9_gram33.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box11138_9_gram33_run (by decide +kernel)

def box11138_9_gram29 : Tree 12 := .split 0 0x0 4 7 (-107516971090035) box11138_9_gram30 box11138_9_gram33
private theorem box11138_9_gram29_checked : box11138_9_gram29.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram28_left = true :=
  Tree.checkToFrom_split_eq box11138_9_gram29_run box11138_9_gram29_left_eq box11138_9_gram29_right_eq box11138_9_gram30_checked box11138_9_gram33_checked

private def box11138_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram28_right.bind (run row11138Orientation.signs 12 0x427672a38273a8636342a0423240427672a33240a0434031))).map Grid.toRows)
private def box11138_9_gram34_run0 : Option (Grid 12) := box11138_9_gram34_run0Rows.map Grid.ofRows
private theorem box11138_9_gram34_run0_eq : (box11138_9_gram28_right.bind (run row11138Orientation.signs 12 0x427672a38273a8636342a0423240427672a33240a0434031)) = box11138_9_gram34_run0 := by decide +kernel

private theorem box11138_9_gram34_run : box11138_9_gram28_right.bind (run row11138Orientation.signs 12 0x427672a38273a8636342a0423240427672a33240a0434031) = box11138_9_gram34_run0 :=
  box11138_9_gram34_run0_eq

private def box11138_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram34_run0 0 0 4 7 (-107516971090035) false).map Grid.toRows)
private def box11138_9_gram34_left : Option (Grid 12) := box11138_9_gram34_leftRows.map Grid.ofRows
private theorem box11138_9_gram34_left_eq : splitChild? row11138Orientation.signs box11138_9_gram34_run0 0 0 4 7 (-107516971090035) false = box11138_9_gram34_left := by decide +kernel

private def box11138_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram34_run0 0 0 4 7 (-107516971090035) true).map Grid.toRows)
private def box11138_9_gram34_right : Option (Grid 12) := box11138_9_gram34_rightRows.map Grid.ofRows
private theorem box11138_9_gram34_right_eq : splitChild? row11138Orientation.signs box11138_9_gram34_run0 0 0 4 7 (-107516971090035) true = box11138_9_gram34_right := by decide +kernel

private def box11138_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram34_left.bind (run row11138Orientation.signs 32 0xb39884629340906260a49043a097928690749062824060a4a0438462824084b9b4a998a786a784a793a7a097a964a86393629062704263a760a4a674927497647264))).map Grid.toRows)
private def box11138_9_gram35_run0 : Option (Grid 12) := box11138_9_gram35_run0Rows.map Grid.ofRows
private theorem box11138_9_gram35_run0_eq : (box11138_9_gram34_left.bind (run row11138Orientation.signs 32 0xb39884629340906260a49043a097928690749062824060a4a0438462824084b9b4a998a786a784a793a7a097a964a86393629062704263a760a4a674927497647264)) = box11138_9_gram35_run0 := by decide +kernel

private def box11138_9_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram35_run0.bind (run row11138Orientation.signs 1 0xb398))).map Grid.toRows)
private def box11138_9_gram35_run32 : Option (Grid 12) := box11138_9_gram35_run32Rows.map Grid.ofRows
private theorem box11138_9_gram35_run32_eq : (box11138_9_gram35_run0.bind (run row11138Orientation.signs 1 0xb398)) = box11138_9_gram35_run32 := by decide +kernel

private theorem box11138_9_gram35_run : box11138_9_gram34_left.bind (run row11138Orientation.signs 33 0xb39884629340906260a49043a097928690749062824060a4a0438462824084b9b4a998a786a784a793a7a097a964a86393629062704263a760a4a674927497647264) = box11138_9_gram35_run32 :=
  run_from_eq row11138Orientation.signs 32 1 0xb39884629340906260a49043a097928690749062824060a4a0438462824084b9b4a998a786a784a793a7a097a964a86393629062704263a760a4a674927497647264 box11138_9_gram35_run0_eq (box11138_9_gram35_run32_eq)

private def box11138_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram35_run32 0 0 3 4 (83208758616372) false).map Grid.toRows)
private def box11138_9_gram35_left : Option (Grid 12) := box11138_9_gram35_leftRows.map Grid.ofRows
private theorem box11138_9_gram35_left_eq : splitChild? row11138Orientation.signs box11138_9_gram35_run32 0 0 3 4 (83208758616372) false = box11138_9_gram35_left := by decide +kernel

private def box11138_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram35_run32 0 0 3 4 (83208758616372) true).map Grid.toRows)
private def box11138_9_gram35_right : Option (Grid 12) := box11138_9_gram35_rightRows.map Grid.ofRows
private theorem box11138_9_gram35_right_eq : splitChild? row11138Orientation.signs box11138_9_gram35_run32 0 0 3 4 (83208758616372) true = box11138_9_gram35_right := by decide +kernel

private def box11138_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram35_left.bind (run row11138Orientation.signs 19 0x8462824084b98043b4828462824084b998a7427672a38273a863b243a2438043634240313240))).map Grid.toRows)
private def box11138_9_gram36_run0 : Option (Grid 12) := box11138_9_gram36_run0Rows.map Grid.ofRows
private theorem box11138_9_gram36_run0_eq : (box11138_9_gram35_left.bind (run row11138Orientation.signs 19 0x8462824084b98043b4828462824084b998a7427672a38273a863b243a2438043634240313240)) = box11138_9_gram36_run0 := by decide +kernel

private theorem box11138_9_gram36_run : box11138_9_gram35_left.bind (run row11138Orientation.signs 19 0x8462824084b98043b4828462824084b998a7427672a38273a863b243a2438043634240313240) = box11138_9_gram36_run0 :=
  box11138_9_gram36_run0_eq

def box11138_9_gram36 : Tree 12 := .close 19 0x8462824084b98043b4828462824084b998a7427672a38273a863b243a2438043634240313240
private theorem box11138_9_gram36_checked : box11138_9_gram36.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box11138_9_gram36_run (by decide +kernel)

private def box11138_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram35_right.bind (run row11138Orientation.signs 32 0xb284826442b3b493b243b4828462b34293408240324084b982b992b8b39898a74286b4938273a863b243b48284629062634293408240324084b9b39898a786a7427660a472a3b49384738273a863b2439243a0436342403193403240))).map Grid.toRows)
private def box11138_9_gram37_run0 : Option (Grid 12) := box11138_9_gram37_run0Rows.map Grid.ofRows
private theorem box11138_9_gram37_run0_eq : (box11138_9_gram35_right.bind (run row11138Orientation.signs 32 0xb284826442b3b493b243b4828462b34293408240324084b982b992b8b39898a74286b4938273a863b243b48284629062634293408240324084b9b39898a786a7427660a472a3b49384738273a863b2439243a0436342403193403240)) = box11138_9_gram37_run0 := by decide +kernel

private def box11138_9_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram37_run0.bind (run row11138Orientation.signs 14 0xb284826442b3b493b243b4828462b34293408240324084b982b992b8))).map Grid.toRows)
private def box11138_9_gram37_run32 : Option (Grid 12) := box11138_9_gram37_run32Rows.map Grid.ofRows
private theorem box11138_9_gram37_run32_eq : (box11138_9_gram37_run0.bind (run row11138Orientation.signs 14 0xb284826442b3b493b243b4828462b34293408240324084b982b992b8)) = box11138_9_gram37_run32 := by decide +kernel

private theorem box11138_9_gram37_run : box11138_9_gram35_right.bind (run row11138Orientation.signs 46 0xb284826442b3b493b243b4828462b34293408240324084b982b992b8b39898a74286b4938273a863b243b48284629062634293408240324084b9b39898a786a7427660a472a3b49384738273a863b2439243a0436342403193403240) = box11138_9_gram37_run32 :=
  run_from_eq row11138Orientation.signs 32 14 0xb284826442b3b493b243b4828462b34293408240324084b982b992b8b39898a74286b4938273a863b243b48284629062634293408240324084b9b39898a786a7427660a472a3b49384738273a863b2439243a0436342403193403240 box11138_9_gram37_run0_eq (box11138_9_gram37_run32_eq)

def box11138_9_gram37 : Tree 12 := .close 46 0xb284826442b3b493b243b4828462b34293408240324084b982b992b8b39898a74286b4938273a863b243b48284629062634293408240324084b9b39898a786a7427660a472a3b49384738273a863b2439243a0436342403193403240
private theorem box11138_9_gram37_checked : box11138_9_gram37.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box11138_9_gram37_run (by decide +kernel)

def box11138_9_gram35 : Tree 12 := .split 33 0xb39884629340906260a49043a097928690749062824060a4a0438462824084b9b4a998a786a784a793a7a097a964a86393629062704263a760a4a674927497647264 3 4 (83208758616372) box11138_9_gram36 box11138_9_gram37
private theorem box11138_9_gram35_checked : box11138_9_gram35.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram34_left = true :=
  Tree.checkToFrom_split_eq box11138_9_gram35_run box11138_9_gram35_left_eq box11138_9_gram35_right_eq box11138_9_gram36_checked box11138_9_gram37_checked

private def box11138_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram34_right.bind (run row11138Orientation.signs 32 0x8462824084b998a786a7a8728462824084b998a7a87284629062824084a760a48273807365a293a2a87284627042926182402130b4a984a7219661a49274a174a964a264726482738073a043a8728462a042704293418240324084a7a197a2764276a6749174976472648462))).map Grid.toRows)
private def box11138_9_gram38_run0 : Option (Grid 12) := box11138_9_gram38_run0Rows.map Grid.ofRows
private theorem box11138_9_gram38_run0_eq : (box11138_9_gram34_right.bind (run row11138Orientation.signs 32 0x8462824084b998a786a7a8728462824084b998a7a87284629062824084a760a48273807365a293a2a87284627042926182402130b4a984a7219661a49274a174a964a264726482738073a043a8728462a042704293418240324084a7a197a2764276a6749174976472648462)) = box11138_9_gram38_run0 := by decide +kernel

private def box11138_9_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram38_run0.bind (run row11138Orientation.signs 22 0x8462824084b998a786a7a8728462824084b998a7a87284629062824084a760a48273807365a293a2a8728462))).map Grid.toRows)
private def box11138_9_gram38_run32 : Option (Grid 12) := box11138_9_gram38_run32Rows.map Grid.ofRows
private theorem box11138_9_gram38_run32_eq : (box11138_9_gram38_run0.bind (run row11138Orientation.signs 22 0x8462824084b998a786a7a8728462824084b998a7a87284629062824084a760a48273807365a293a2a8728462)) = box11138_9_gram38_run32 := by decide +kernel

private theorem box11138_9_gram38_run : box11138_9_gram34_right.bind (run row11138Orientation.signs 54 0x8462824084b998a786a7a8728462824084b998a7a87284629062824084a760a48273807365a293a2a87284627042926182402130b4a984a7219661a49274a174a964a264726482738073a043a8728462a042704293418240324084a7a197a2764276a6749174976472648462) = box11138_9_gram38_run32 :=
  run_from_eq row11138Orientation.signs 32 22 0x8462824084b998a786a7a8728462824084b998a7a87284629062824084a760a48273807365a293a2a87284627042926182402130b4a984a7219661a49274a174a964a264726482738073a043a8728462a042704293418240324084a7a197a2764276a6749174976472648462 box11138_9_gram38_run0_eq (box11138_9_gram38_run32_eq)

private def box11138_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram38_run32 0 0 3 4 (83208758616372) false).map Grid.toRows)
private def box11138_9_gram38_left : Option (Grid 12) := box11138_9_gram38_leftRows.map Grid.ofRows
private theorem box11138_9_gram38_left_eq : splitChild? row11138Orientation.signs box11138_9_gram38_run32 0 0 3 4 (83208758616372) false = box11138_9_gram38_left := by decide +kernel

private def box11138_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_9_gram38_run32 0 0 3 4 (83208758616372) true).map Grid.toRows)
private def box11138_9_gram38_right : Option (Grid 12) := box11138_9_gram38_rightRows.map Grid.ofRows
private theorem box11138_9_gram38_right_eq : splitChild? row11138Orientation.signs box11138_9_gram38_run32 0 0 3 4 (83208758616372) true = box11138_9_gram38_right := by decide +kernel

private def box11138_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram38_left.bind (run row11138Orientation.signs 4 0x4083847380737043))).map Grid.toRows)
private def box11138_9_gram39_run0 : Option (Grid 12) := box11138_9_gram39_run0Rows.map Grid.ofRows
private theorem box11138_9_gram39_run0_eq : (box11138_9_gram38_left.bind (run row11138Orientation.signs 4 0x4083847380737043)) = box11138_9_gram39_run0 := by decide +kernel

private theorem box11138_9_gram39_run : box11138_9_gram38_left.bind (run row11138Orientation.signs 4 0x4083847380737043) = box11138_9_gram39_run0 :=
  box11138_9_gram39_run0_eq

def box11138_9_gram39 : Tree 12 := .close 4 0x4083847380737043
private theorem box11138_9_gram39_checked : box11138_9_gram39.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram38_left = true :=
  Tree.checkToFrom_close_eq box11138_9_gram39_run (by decide +kernel)

private def box11138_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram38_right.bind (run row11138Orientation.signs 32 0x843284b982b5b243b482854082403240b39898a750864276b49382738073b24354a2a8728462506270429340824072403240b39898a7427660a4907472a382738073a043a8728462a04270424031934082403240))).map Grid.toRows)
private def box11138_9_gram40_run0 : Option (Grid 12) := box11138_9_gram40_run0Rows.map Grid.ofRows
private theorem box11138_9_gram40_run0_eq : (box11138_9_gram38_right.bind (run row11138Orientation.signs 32 0x843284b982b5b243b482854082403240b39898a750864276b49382738073b24354a2a8728462506270429340824072403240b39898a7427660a4907472a382738073a043a8728462a04270424031934082403240)) = box11138_9_gram40_run0 := by decide +kernel

private def box11138_9_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram40_run0.bind (run row11138Orientation.signs 10 0x843284b982b5b243b482854082403240b39898a7))).map Grid.toRows)
private def box11138_9_gram40_run32 : Option (Grid 12) := box11138_9_gram40_run32Rows.map Grid.ofRows
private theorem box11138_9_gram40_run32_eq : (box11138_9_gram40_run0.bind (run row11138Orientation.signs 10 0x843284b982b5b243b482854082403240b39898a7)) = box11138_9_gram40_run32 := by decide +kernel

private theorem box11138_9_gram40_run : box11138_9_gram38_right.bind (run row11138Orientation.signs 42 0x843284b982b5b243b482854082403240b39898a750864276b49382738073b24354a2a8728462506270429340824072403240b39898a7427660a4907472a382738073a043a8728462a04270424031934082403240) = box11138_9_gram40_run32 :=
  run_from_eq row11138Orientation.signs 32 10 0x843284b982b5b243b482854082403240b39898a750864276b49382738073b24354a2a8728462506270429340824072403240b39898a7427660a4907472a382738073a043a8728462a04270424031934082403240 box11138_9_gram40_run0_eq (box11138_9_gram40_run32_eq)

def box11138_9_gram40 : Tree 12 := .close 42 0x843284b982b5b243b482854082403240b39898a750864276b49382738073b24354a2a8728462506270429340824072403240b39898a7427660a4907472a382738073a043a8728462a04270424031934082403240
private theorem box11138_9_gram40_checked : box11138_9_gram40.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box11138_9_gram40_run (by decide +kernel)

def box11138_9_gram38 : Tree 12 := .split 54 0x8462824084b998a786a7a8728462824084b998a7a87284629062824084a760a48273807365a293a2a87284627042926182402130b4a984a7219661a49274a174a964a264726482738073a043a8728462a042704293418240324084a7a197a2764276a6749174976472648462 3 4 (83208758616372) box11138_9_gram39 box11138_9_gram40
private theorem box11138_9_gram38_checked : box11138_9_gram38.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram34_right = true :=
  Tree.checkToFrom_split_eq box11138_9_gram38_run box11138_9_gram38_left_eq box11138_9_gram38_right_eq box11138_9_gram39_checked box11138_9_gram40_checked

def box11138_9_gram34 : Tree 12 := .split 12 0x427672a38273a8636342a0423240427672a33240a0434031 4 7 (-107516971090035) box11138_9_gram35 box11138_9_gram38
private theorem box11138_9_gram34_checked : box11138_9_gram34.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram28_right = true :=
  Tree.checkToFrom_split_eq box11138_9_gram34_run box11138_9_gram34_left_eq box11138_9_gram34_right_eq box11138_9_gram35_checked box11138_9_gram38_checked

def box11138_9_gram28 : Tree 12 := .split 0 0x0 3 4 (63244974698219) box11138_9_gram29 box11138_9_gram34
private theorem box11138_9_gram28_checked : box11138_9_gram28.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram27_left = true :=
  Tree.checkToFrom_split_eq box11138_9_gram28_run box11138_9_gram28_left_eq box11138_9_gram28_right_eq box11138_9_gram29_checked box11138_9_gram34_checked

private def box11138_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram27_right.bind (run row11138Orientation.signs 9 0x427374a2321072a6427672a4a67421747264))).map Grid.toRows)
private def box11138_9_gram41_run0 : Option (Grid 12) := box11138_9_gram41_run0Rows.map Grid.ofRows
private theorem box11138_9_gram41_run0_eq : (box11138_9_gram27_right.bind (run row11138Orientation.signs 9 0x427374a2321072a6427672a4a67421747264)) = box11138_9_gram41_run0 := by decide +kernel

private theorem box11138_9_gram41_run : box11138_9_gram27_right.bind (run row11138Orientation.signs 9 0x427374a2321072a6427672a4a67421747264) = box11138_9_gram41_run0 :=
  box11138_9_gram41_run0_eq

def box11138_9_gram41 : Tree 12 := .close 9 0x427374a2321072a6427672a4a67421747264
private theorem box11138_9_gram41_checked : box11138_9_gram41.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box11138_9_gram41_run (by decide +kernel)

def box11138_9_gram27 : Tree 12 := .split 2 0x32102140 4 7 (-87523916866473) box11138_9_gram28 box11138_9_gram41
private theorem box11138_9_gram27_checked : box11138_9_gram27.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box11138_9_gram27_run box11138_9_gram27_left_eq box11138_9_gram27_right_eq box11138_9_gram28_checked box11138_9_gram41_checked

private def box11138_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_9_gram26_right.bind (run row11138Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11138_9_gram42_run0 : Option (Grid 12) := box11138_9_gram42_run0Rows.map Grid.ofRows
private theorem box11138_9_gram42_run0_eq : (box11138_9_gram26_right.bind (run row11138Orientation.signs 1 0x3041)) = box11138_9_gram42_run0 := by decide +kernel

private theorem box11138_9_gram42_run : box11138_9_gram26_right.bind (run row11138Orientation.signs 1 0x3041) = box11138_9_gram42_run0 :=
  box11138_9_gram42_run0_eq

def box11138_9_gram42 : Tree 12 := .close 1 0x3041
private theorem box11138_9_gram42_checked : box11138_9_gram42.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box11138_9_gram42_run (by decide +kernel)

def box11138_9_gram26 : Tree 12 := .split 1 0x72a4 3 4 (103172542534525) box11138_9_gram27 box11138_9_gram42
private theorem box11138_9_gram26_checked : box11138_9_gram26.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box11138_9_gram26_run box11138_9_gram26_left_eq box11138_9_gram26_right_eq box11138_9_gram27_checked box11138_9_gram42_checked

def box11138_9_gram0 : Tree 12 := .split 4 0x74a9a04272613210 4 7 (-127510025313596) box11138_9_gram1 box11138_9_gram26
private theorem box11138_9_gram0_checked : box11138_9_gram0.checkToFrom row11138Orientation.signs (fun _ => false) box11138_9_start = true :=
  Tree.checkToFrom_split_eq box11138_9_gram0_run box11138_9_gram0_left_eq box11138_9_gram0_right_eq box11138_9_gram1_checked box11138_9_gram26_checked

def box11138_9 : CoherenceTree 12 := .box box11138_9_gram0

theorem box11138_9_checked : box11138_9.withAngles row11138Pattern row11138Orientation.signs row11138Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11138Pattern) (s := row11138Orientation.signs) (cuts := row11138Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box11138_9_gram0)
    box11138_9_start_eq box11138_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
