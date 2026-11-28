module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11138 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11138_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11138Pattern row11138Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box11138_7_start : Option (Grid 12) := box11138_7_startRows.map Grid.ofRows
private theorem box11138_7_start_eq : (some (angleStart row11138Pattern row11138Cuts (206373934487043, 206743370393976))) = box11138_7_start := by decide +kernel

private def box11138_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_start.bind (run row11138Orientation.signs 1 0x7261))).map Grid.toRows)
private def box11138_7_gram0_run0 : Option (Grid 12) := box11138_7_gram0_run0Rows.map Grid.ofRows
private theorem box11138_7_gram0_run0_eq : (box11138_7_start.bind (run row11138Orientation.signs 1 0x7261)) = box11138_7_gram0_run0 := by decide +kernel

private theorem box11138_7_gram0_run : box11138_7_start.bind (run row11138Orientation.signs 1 0x7261) = box11138_7_gram0_run0 :=
  box11138_7_gram0_run0_eq

private def box11138_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram0_run0 0 0 3 4 (102186561241324) false).map Grid.toRows)
private def box11138_7_gram0_left : Option (Grid 12) := box11138_7_gram0_leftRows.map Grid.ofRows
private theorem box11138_7_gram0_left_eq : splitChild? row11138Orientation.signs box11138_7_gram0_run0 0 0 3 4 (102186561241324) false = box11138_7_gram0_left := by decide +kernel

private def box11138_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram0_run0 0 0 3 4 (102186561241324) true).map Grid.toRows)
private def box11138_7_gram0_right : Option (Grid 12) := box11138_7_gram0_rightRows.map Grid.ofRows
private theorem box11138_7_gram0_right_eq : splitChild? row11138Orientation.signs box11138_7_gram0_run0 0 0 3 4 (102186561241324) true = box11138_7_gram0_right := by decide +kernel

private def box11138_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram0_left.bind (run row11138Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11138_7_gram1_run0 : Option (Grid 12) := box11138_7_gram1_run0Rows.map Grid.ofRows
private theorem box11138_7_gram1_run0_eq : (box11138_7_gram0_left.bind (run row11138Orientation.signs 1 0x3210)) = box11138_7_gram1_run0 := by decide +kernel

private theorem box11138_7_gram1_run : box11138_7_gram0_left.bind (run row11138Orientation.signs 1 0x3210) = box11138_7_gram1_run0 :=
  box11138_7_gram1_run0_eq

private def box11138_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram1_run0 0 0 4 7 (-126379104998198) false).map Grid.toRows)
private def box11138_7_gram1_left : Option (Grid 12) := box11138_7_gram1_leftRows.map Grid.ofRows
private theorem box11138_7_gram1_left_eq : splitChild? row11138Orientation.signs box11138_7_gram1_run0 0 0 4 7 (-126379104998198) false = box11138_7_gram1_left := by decide +kernel

private def box11138_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram1_run0 0 0 4 7 (-126379104998198) true).map Grid.toRows)
private def box11138_7_gram1_right : Option (Grid 12) := box11138_7_gram1_rightRows.map Grid.ofRows
private theorem box11138_7_gram1_right_eq : splitChild? row11138Orientation.signs box11138_7_gram1_run0 0 0 4 7 (-126379104998198) true = box11138_7_gram1_right := by decide +kernel

private theorem box11138_7_gram2_run : box11138_7_gram1_left.bind (run row11138Orientation.signs 0 0x0) = box11138_7_gram1_left :=
  run_from_zero row11138Orientation.signs 0 box11138_7_gram1_left

private def box11138_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram1_left 0 0 3 4 (61666581357052) false).map Grid.toRows)
private def box11138_7_gram2_left : Option (Grid 12) := box11138_7_gram2_leftRows.map Grid.ofRows
private theorem box11138_7_gram2_left_eq : splitChild? row11138Orientation.signs box11138_7_gram1_left 0 0 3 4 (61666581357052) false = box11138_7_gram2_left := by decide +kernel

private def box11138_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram1_left 0 0 3 4 (61666581357052) true).map Grid.toRows)
private def box11138_7_gram2_right : Option (Grid 12) := box11138_7_gram2_rightRows.map Grid.ofRows
private theorem box11138_7_gram2_right_eq : splitChild? row11138Orientation.signs box11138_7_gram1_left 0 0 3 4 (61666581357052) true = box11138_7_gram2_right := by decide +kernel

private theorem box11138_7_gram3_run : box11138_7_gram2_left.bind (run row11138Orientation.signs 0 0x0) = box11138_7_gram2_left :=
  run_from_zero row11138Orientation.signs 0 box11138_7_gram2_left

private def box11138_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram2_left 0 0 4 7 (-166561237696087) false).map Grid.toRows)
private def box11138_7_gram3_left : Option (Grid 12) := box11138_7_gram3_leftRows.map Grid.ofRows
private theorem box11138_7_gram3_left_eq : splitChild? row11138Orientation.signs box11138_7_gram2_left 0 0 4 7 (-166561237696087) false = box11138_7_gram3_left := by decide +kernel

private def box11138_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram2_left 0 0 4 7 (-166561237696087) true).map Grid.toRows)
private def box11138_7_gram3_right : Option (Grid 12) := box11138_7_gram3_rightRows.map Grid.ofRows
private theorem box11138_7_gram3_right_eq : splitChild? row11138Orientation.signs box11138_7_gram2_left 0 0 4 7 (-166561237696087) true = box11138_7_gram3_right := by decide +kernel

private def box11138_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram3_left.bind (run row11138Orientation.signs 2 0xa6749374))).map Grid.toRows)
private def box11138_7_gram4_run0 : Option (Grid 12) := box11138_7_gram4_run0Rows.map Grid.ofRows
private theorem box11138_7_gram4_run0_eq : (box11138_7_gram3_left.bind (run row11138Orientation.signs 2 0xa6749374)) = box11138_7_gram4_run0 := by decide +kernel

private theorem box11138_7_gram4_run : box11138_7_gram3_left.bind (run row11138Orientation.signs 2 0xa6749374) = box11138_7_gram4_run0 :=
  box11138_7_gram4_run0_eq

private def box11138_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram4_run0 0 0 3 4 (41406591414916) false).map Grid.toRows)
private def box11138_7_gram4_left : Option (Grid 12) := box11138_7_gram4_leftRows.map Grid.ofRows
private theorem box11138_7_gram4_left_eq : splitChild? row11138Orientation.signs box11138_7_gram4_run0 0 0 3 4 (41406591414916) false = box11138_7_gram4_left := by decide +kernel

private def box11138_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram4_run0 0 0 3 4 (41406591414916) true).map Grid.toRows)
private def box11138_7_gram4_right : Option (Grid 12) := box11138_7_gram4_rightRows.map Grid.ofRows
private theorem box11138_7_gram4_right_eq : splitChild? row11138Orientation.signs box11138_7_gram4_run0 0 0 3 4 (41406591414916) true = box11138_7_gram4_right := by decide +kernel

private def box11138_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram4_left.bind (run row11138Orientation.signs 6 0x8230a8633240639484734031))).map Grid.toRows)
private def box11138_7_gram5_run0 : Option (Grid 12) := box11138_7_gram5_run0Rows.map Grid.ofRows
private theorem box11138_7_gram5_run0_eq : (box11138_7_gram4_left.bind (run row11138Orientation.signs 6 0x8230a8633240639484734031)) = box11138_7_gram5_run0 := by decide +kernel

private theorem box11138_7_gram5_run : box11138_7_gram4_left.bind (run row11138Orientation.signs 6 0x8230a8633240639484734031) = box11138_7_gram5_run0 :=
  box11138_7_gram5_run0_eq

private def box11138_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram5_run0 0 0 4 7 (-186652304045032) false).map Grid.toRows)
private def box11138_7_gram5_left : Option (Grid 12) := box11138_7_gram5_leftRows.map Grid.ofRows
private theorem box11138_7_gram5_left_eq : splitChild? row11138Orientation.signs box11138_7_gram5_run0 0 0 4 7 (-186652304045032) false = box11138_7_gram5_left := by decide +kernel

private def box11138_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram5_run0 0 0 4 7 (-186652304045032) true).map Grid.toRows)
private def box11138_7_gram5_right : Option (Grid 12) := box11138_7_gram5_rightRows.map Grid.ofRows
private theorem box11138_7_gram5_right_eq : splitChild? row11138Orientation.signs box11138_7_gram5_run0 0 0 4 7 (-186652304045032) true = box11138_7_gram5_right := by decide +kernel

private def box11138_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram5_left.bind (run row11138Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11138_7_gram6_run0 : Option (Grid 12) := box11138_7_gram6_run0Rows.map Grid.ofRows
private theorem box11138_7_gram6_run0_eq : (box11138_7_gram5_left.bind (run row11138Orientation.signs 1 0x7041)) = box11138_7_gram6_run0 := by decide +kernel

private theorem box11138_7_gram6_run : box11138_7_gram5_left.bind (run row11138Orientation.signs 1 0x7041) = box11138_7_gram6_run0 :=
  box11138_7_gram6_run0_eq

def box11138_7_gram6 : Tree 12 := .close 1 0x7041
private theorem box11138_7_gram6_checked : box11138_7_gram6.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box11138_7_gram6_run (by decide +kernel)

private def box11138_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram5_right.bind (run row11138Orientation.signs 10 0x84b998a7a964a84384a763a7a697a67493749764))).map Grid.toRows)
private def box11138_7_gram7_run0 : Option (Grid 12) := box11138_7_gram7_run0Rows.map Grid.ofRows
private theorem box11138_7_gram7_run0_eq : (box11138_7_gram5_right.bind (run row11138Orientation.signs 10 0x84b998a7a964a84384a763a7a697a67493749764)) = box11138_7_gram7_run0 := by decide +kernel

private theorem box11138_7_gram7_run : box11138_7_gram5_right.bind (run row11138Orientation.signs 10 0x84b998a7a964a84384a763a7a697a67493749764) = box11138_7_gram7_run0 :=
  box11138_7_gram7_run0_eq

private def box11138_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram7_run0 0 0 3 4 (31276596443848) false).map Grid.toRows)
private def box11138_7_gram7_left : Option (Grid 12) := box11138_7_gram7_leftRows.map Grid.ofRows
private theorem box11138_7_gram7_left_eq : splitChild? row11138Orientation.signs box11138_7_gram7_run0 0 0 3 4 (31276596443848) false = box11138_7_gram7_left := by decide +kernel

private def box11138_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram7_run0 0 0 3 4 (31276596443848) true).map Grid.toRows)
private def box11138_7_gram7_right : Option (Grid 12) := box11138_7_gram7_rightRows.map Grid.ofRows
private theorem box11138_7_gram7_right_eq : splitChild? row11138Orientation.signs box11138_7_gram7_run0 0 0 3 4 (31276596443848) true = box11138_7_gram7_right := by decide +kernel

private def box11138_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram7_left.bind (run row11138Orientation.signs 19 0x42b8b2a5ba93b493b243b342b2a5b3849364ba93b493a24382433240b3986384936484734031))).map Grid.toRows)
private def box11138_7_gram8_run0 : Option (Grid 12) := box11138_7_gram8_run0Rows.map Grid.ofRows
private theorem box11138_7_gram8_run0_eq : (box11138_7_gram7_left.bind (run row11138Orientation.signs 19 0x42b8b2a5ba93b493b243b342b2a5b3849364ba93b493a24382433240b3986384936484734031)) = box11138_7_gram8_run0 := by decide +kernel

private theorem box11138_7_gram8_run : box11138_7_gram7_left.bind (run row11138Orientation.signs 19 0x42b8b2a5ba93b493b243b342b2a5b3849364ba93b493a24382433240b3986384936484734031) = box11138_7_gram8_run0 :=
  box11138_7_gram8_run0_eq

def box11138_7_gram8 : Tree 12 := .close 19 0x42b8b2a5ba93b493b243b342b2a5b3849364ba93b493a24382433240b3986384936484734031
private theorem box11138_7_gram8_checked : box11138_7_gram8.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box11138_7_gram8_run (by decide +kernel)

private def box11138_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram7_right.bind (run row11138Orientation.signs 11 0x43b9b498b39898a793a7a97493749864976474838473))).map Grid.toRows)
private def box11138_7_gram9_run0 : Option (Grid 12) := box11138_7_gram9_run0Rows.map Grid.ofRows
private theorem box11138_7_gram9_run0_eq : (box11138_7_gram7_right.bind (run row11138Orientation.signs 11 0x43b9b498b39898a793a7a97493749864976474838473)) = box11138_7_gram9_run0 := by decide +kernel

private theorem box11138_7_gram9_run : box11138_7_gram7_right.bind (run row11138Orientation.signs 11 0x43b9b498b39898a793a7a97493749864976474838473) = box11138_7_gram9_run0 :=
  box11138_7_gram9_run0_eq

def box11138_7_gram9 : Tree 12 := .close 11 0x43b9b498b39898a793a7a97493749864976474838473
private theorem box11138_7_gram9_checked : box11138_7_gram9.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box11138_7_gram9_run (by decide +kernel)

def box11138_7_gram7 : Tree 12 := .split 10 0x84b998a7a964a84384a763a7a697a67493749764 3 4 (31276596443848) box11138_7_gram8 box11138_7_gram9
private theorem box11138_7_gram7_checked : box11138_7_gram7.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box11138_7_gram7_run box11138_7_gram7_left_eq box11138_7_gram7_right_eq box11138_7_gram8_checked box11138_7_gram9_checked

def box11138_7_gram5 : Tree 12 := .split 6 0x8230a8633240639484734031 4 7 (-186652304045032) box11138_7_gram6 box11138_7_gram7
private theorem box11138_7_gram5_checked : box11138_7_gram5.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box11138_7_gram5_run box11138_7_gram5_left_eq box11138_7_gram5_right_eq box11138_7_gram6_checked box11138_7_gram7_checked

private def box11138_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram4_right.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_7_gram10_run0 : Option (Grid 12) := box11138_7_gram10_run0Rows.map Grid.ofRows
private theorem box11138_7_gram10_run0_eq : (box11138_7_gram4_right.bind (run row11138Orientation.signs 1 0x7043)) = box11138_7_gram10_run0 := by decide +kernel

private theorem box11138_7_gram10_run : box11138_7_gram4_right.bind (run row11138Orientation.signs 1 0x7043) = box11138_7_gram10_run0 :=
  box11138_7_gram10_run0_eq

def box11138_7_gram10 : Tree 12 := .close 1 0x7043
private theorem box11138_7_gram10_checked : box11138_7_gram10.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box11138_7_gram10_run (by decide +kernel)

def box11138_7_gram4 : Tree 12 := .split 2 0xa6749374 3 4 (41406591414916) box11138_7_gram5 box11138_7_gram10
private theorem box11138_7_gram4_checked : box11138_7_gram4.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box11138_7_gram4_run box11138_7_gram4_left_eq box11138_7_gram4_right_eq box11138_7_gram5_checked box11138_7_gram10_checked

private theorem box11138_7_gram11_run : box11138_7_gram3_right.bind (run row11138Orientation.signs 0 0x0) = box11138_7_gram3_right :=
  run_from_zero row11138Orientation.signs 0 box11138_7_gram3_right

private def box11138_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram3_right 0 0 3 4 (41406591414916) false).map Grid.toRows)
private def box11138_7_gram11_left : Option (Grid 12) := box11138_7_gram11_leftRows.map Grid.ofRows
private theorem box11138_7_gram11_left_eq : splitChild? row11138Orientation.signs box11138_7_gram3_right 0 0 3 4 (41406591414916) false = box11138_7_gram11_left := by decide +kernel

private def box11138_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram3_right 0 0 3 4 (41406591414916) true).map Grid.toRows)
private def box11138_7_gram11_right : Option (Grid 12) := box11138_7_gram11_rightRows.map Grid.ofRows
private theorem box11138_7_gram11_right_eq : splitChild? row11138Orientation.signs box11138_7_gram3_right 0 0 3 4 (41406591414916) true = box11138_7_gram11_right := by decide +kernel

private def box11138_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram11_left.bind (run row11138Orientation.signs 3 0x823032404031))).map Grid.toRows)
private def box11138_7_gram12_run0 : Option (Grid 12) := box11138_7_gram12_run0Rows.map Grid.ofRows
private theorem box11138_7_gram12_run0_eq : (box11138_7_gram11_left.bind (run row11138Orientation.signs 3 0x823032404031)) = box11138_7_gram12_run0 := by decide +kernel

private theorem box11138_7_gram12_run : box11138_7_gram11_left.bind (run row11138Orientation.signs 3 0x823032404031) = box11138_7_gram12_run0 :=
  box11138_7_gram12_run0_eq

private def box11138_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram12_run0 0 0 4 7 (-146470171347143) false).map Grid.toRows)
private def box11138_7_gram12_left : Option (Grid 12) := box11138_7_gram12_leftRows.map Grid.ofRows
private theorem box11138_7_gram12_left_eq : splitChild? row11138Orientation.signs box11138_7_gram12_run0 0 0 4 7 (-146470171347143) false = box11138_7_gram12_left := by decide +kernel

private def box11138_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram12_run0 0 0 4 7 (-146470171347143) true).map Grid.toRows)
private def box11138_7_gram12_right : Option (Grid 12) := box11138_7_gram12_rightRows.map Grid.ofRows
private theorem box11138_7_gram12_right_eq : splitChild? row11138Orientation.signs box11138_7_gram12_run0 0 0 4 7 (-146470171347143) true = box11138_7_gram12_right := by decide +kernel

private def box11138_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram12_left.bind (run row11138Orientation.signs 24 0x84b998a7a84384b998a7a84384b998a7a84384b998a7a84384b998a7a843b4a984a7a964a86363a763a4a67497648473))).map Grid.toRows)
private def box11138_7_gram13_run0 : Option (Grid 12) := box11138_7_gram13_run0Rows.map Grid.ofRows
private theorem box11138_7_gram13_run0_eq : (box11138_7_gram12_left.bind (run row11138Orientation.signs 24 0x84b998a7a84384b998a7a84384b998a7a84384b998a7a84384b998a7a843b4a984a7a964a86363a763a4a67497648473)) = box11138_7_gram13_run0 := by decide +kernel

private theorem box11138_7_gram13_run : box11138_7_gram12_left.bind (run row11138Orientation.signs 24 0x84b998a7a84384b998a7a84384b998a7a84384b998a7a84384b998a7a843b4a984a7a964a86363a763a4a67497648473) = box11138_7_gram13_run0 :=
  box11138_7_gram13_run0_eq

private def box11138_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram13_run0 0 0 3 4 (31276596443848) false).map Grid.toRows)
private def box11138_7_gram13_left : Option (Grid 12) := box11138_7_gram13_leftRows.map Grid.ofRows
private theorem box11138_7_gram13_left_eq : splitChild? row11138Orientation.signs box11138_7_gram13_run0 0 0 3 4 (31276596443848) false = box11138_7_gram13_left := by decide +kernel

private def box11138_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram13_run0 0 0 3 4 (31276596443848) true).map Grid.toRows)
private def box11138_7_gram13_right : Option (Grid 12) := box11138_7_gram13_rightRows.map Grid.ofRows
private theorem box11138_7_gram13_right_eq : splitChild? row11138Orientation.signs box11138_7_gram13_run0 0 0 3 4 (31276596443848) true = box11138_7_gram13_right := by decide +kernel

private def box11138_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram13_left.bind (run row11138Orientation.signs 10 0x93646384a84384b998a7a843a243324084734031))).map Grid.toRows)
private def box11138_7_gram14_run0 : Option (Grid 12) := box11138_7_gram14_run0Rows.map Grid.ofRows
private theorem box11138_7_gram14_run0_eq : (box11138_7_gram13_left.bind (run row11138Orientation.signs 10 0x93646384a84384b998a7a843a243324084734031)) = box11138_7_gram14_run0 := by decide +kernel

private theorem box11138_7_gram14_run : box11138_7_gram13_left.bind (run row11138Orientation.signs 10 0x93646384a84384b998a7a843a243324084734031) = box11138_7_gram14_run0 :=
  box11138_7_gram14_run0_eq

private def box11138_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram14_run0 0 0 4 7 (-156515704521615) false).map Grid.toRows)
private def box11138_7_gram14_left : Option (Grid 12) := box11138_7_gram14_leftRows.map Grid.ofRows
private theorem box11138_7_gram14_left_eq : splitChild? row11138Orientation.signs box11138_7_gram14_run0 0 0 4 7 (-156515704521615) false = box11138_7_gram14_left := by decide +kernel

private def box11138_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram14_run0 0 0 4 7 (-156515704521615) true).map Grid.toRows)
private def box11138_7_gram14_right : Option (Grid 12) := box11138_7_gram14_rightRows.map Grid.ofRows
private theorem box11138_7_gram14_right_eq : splitChild? row11138Orientation.signs box11138_7_gram14_run0 0 0 4 7 (-156515704521615) true = box11138_7_gram14_right := by decide +kernel

private def box11138_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram14_left.bind (run row11138Orientation.signs 14 0x42b8b2a5b2848264ba93b493b243824384b9b39898a7a97493749764))).map Grid.toRows)
private def box11138_7_gram15_run0 : Option (Grid 12) := box11138_7_gram15_run0Rows.map Grid.ofRows
private theorem box11138_7_gram15_run0_eq : (box11138_7_gram14_left.bind (run row11138Orientation.signs 14 0x42b8b2a5b2848264ba93b493b243824384b9b39898a7a97493749764)) = box11138_7_gram15_run0 := by decide +kernel

private theorem box11138_7_gram15_run : box11138_7_gram14_left.bind (run row11138Orientation.signs 14 0x42b8b2a5b2848264ba93b493b243824384b9b39898a7a97493749764) = box11138_7_gram15_run0 :=
  box11138_7_gram15_run0_eq

def box11138_7_gram15 : Tree 12 := .close 14 0x42b8b2a5b2848264ba93b493b243824384b9b39898a7a97493749764
private theorem box11138_7_gram15_checked : box11138_7_gram15.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box11138_7_gram15_run (by decide +kernel)

private def box11138_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram14_right.bind (run row11138Orientation.signs 14 0x82b4b284b4938243b39898a79376a97493746374a864976482648473))).map Grid.toRows)
private def box11138_7_gram16_run0 : Option (Grid 12) := box11138_7_gram16_run0Rows.map Grid.ofRows
private theorem box11138_7_gram16_run0_eq : (box11138_7_gram14_right.bind (run row11138Orientation.signs 14 0x82b4b284b4938243b39898a79376a97493746374a864976482648473)) = box11138_7_gram16_run0 := by decide +kernel

private theorem box11138_7_gram16_run : box11138_7_gram14_right.bind (run row11138Orientation.signs 14 0x82b4b284b4938243b39898a79376a97493746374a864976482648473) = box11138_7_gram16_run0 :=
  box11138_7_gram16_run0_eq

def box11138_7_gram16 : Tree 12 := .close 14 0x82b4b284b4938243b39898a79376a97493746374a864976482648473
private theorem box11138_7_gram16_checked : box11138_7_gram16.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box11138_7_gram16_run (by decide +kernel)

def box11138_7_gram14 : Tree 12 := .split 10 0x93646384a84384b998a7a843a243324084734031 4 7 (-156515704521615) box11138_7_gram15 box11138_7_gram16
private theorem box11138_7_gram14_checked : box11138_7_gram14.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box11138_7_gram14_run box11138_7_gram14_left_eq box11138_7_gram14_right_eq box11138_7_gram15_checked box11138_7_gram16_checked

private def box11138_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram13_right.bind (run row11138Orientation.signs 29 0x8462824084b982b992b88264b24382438043b48284b9b39898a792864286b4938273a843b2438243324084b9b39898a7937493648473a8434031))).map Grid.toRows)
private def box11138_7_gram17_run0 : Option (Grid 12) := box11138_7_gram17_run0Rows.map Grid.ofRows
private theorem box11138_7_gram17_run0_eq : (box11138_7_gram13_right.bind (run row11138Orientation.signs 29 0x8462824084b982b992b88264b24382438043b48284b9b39898a792864286b4938273a843b2438243324084b9b39898a7937493648473a8434031)) = box11138_7_gram17_run0 := by decide +kernel

private theorem box11138_7_gram17_run : box11138_7_gram13_right.bind (run row11138Orientation.signs 29 0x8462824084b982b992b88264b24382438043b48284b9b39898a792864286b4938273a843b2438243324084b9b39898a7937493648473a8434031) = box11138_7_gram17_run0 :=
  box11138_7_gram17_run0_eq

def box11138_7_gram17 : Tree 12 := .close 29 0x8462824084b982b992b88264b24382438043b48284b9b39898a792864286b4938273a843b2438243324084b9b39898a7937493648473a8434031
private theorem box11138_7_gram17_checked : box11138_7_gram17.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box11138_7_gram17_run (by decide +kernel)

def box11138_7_gram13 : Tree 12 := .split 24 0x84b998a7a84384b998a7a84384b998a7a84384b998a7a84384b998a7a843b4a984a7a964a86363a763a4a67497648473 3 4 (31276596443848) box11138_7_gram14 box11138_7_gram17
private theorem box11138_7_gram13_checked : box11138_7_gram13.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box11138_7_gram13_run box11138_7_gram13_left_eq box11138_7_gram13_right_eq box11138_7_gram14_checked box11138_7_gram17_checked

private def box11138_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram12_right.bind (run row11138Orientation.signs 8 0x84a7a863b4a96374a96463a4a6749764))).map Grid.toRows)
private def box11138_7_gram18_run0 : Option (Grid 12) := box11138_7_gram18_run0Rows.map Grid.ofRows
private theorem box11138_7_gram18_run0_eq : (box11138_7_gram12_right.bind (run row11138Orientation.signs 8 0x84a7a863b4a96374a96463a4a6749764)) = box11138_7_gram18_run0 := by decide +kernel

private theorem box11138_7_gram18_run : box11138_7_gram12_right.bind (run row11138Orientation.signs 8 0x84a7a863b4a96374a96463a4a6749764) = box11138_7_gram18_run0 :=
  box11138_7_gram18_run0_eq

private def box11138_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram18_run0 0 0 3 4 (31276596443848) false).map Grid.toRows)
private def box11138_7_gram18_left : Option (Grid 12) := box11138_7_gram18_leftRows.map Grid.ofRows
private theorem box11138_7_gram18_left_eq : splitChild? row11138Orientation.signs box11138_7_gram18_run0 0 0 3 4 (31276596443848) false = box11138_7_gram18_left := by decide +kernel

private def box11138_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram18_run0 0 0 3 4 (31276596443848) true).map Grid.toRows)
private def box11138_7_gram18_right : Option (Grid 12) := box11138_7_gram18_rightRows.map Grid.ofRows
private theorem box11138_7_gram18_right_eq : splitChild? row11138Orientation.signs box11138_7_gram18_run0 0 0 3 4 (31276596443848) true = box11138_7_gram18_right := by decide +kernel

private def box11138_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram18_left.bind (run row11138Orientation.signs 12 0xb2a5b284ba93b493a2438243a397b3849374936482648473))).map Grid.toRows)
private def box11138_7_gram19_run0 : Option (Grid 12) := box11138_7_gram19_run0Rows.map Grid.ofRows
private theorem box11138_7_gram19_run0_eq : (box11138_7_gram18_left.bind (run row11138Orientation.signs 12 0xb2a5b284ba93b493a2438243a397b3849374936482648473)) = box11138_7_gram19_run0 := by decide +kernel

private theorem box11138_7_gram19_run : box11138_7_gram18_left.bind (run row11138Orientation.signs 12 0xb2a5b284ba93b493a2438243a397b3849374936482648473) = box11138_7_gram19_run0 :=
  box11138_7_gram19_run0_eq

def box11138_7_gram19 : Tree 12 := .close 12 0xb2a5b284ba93b493a2438243a397b3849374936482648473
private theorem box11138_7_gram19_checked : box11138_7_gram19.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box11138_7_gram19_run (by decide +kernel)

private def box11138_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram18_right.bind (run row11138Orientation.signs 8 0x32747264427372634263634232404031))).map Grid.toRows)
private def box11138_7_gram20_run0 : Option (Grid 12) := box11138_7_gram20_run0Rows.map Grid.ofRows
private theorem box11138_7_gram20_run0_eq : (box11138_7_gram18_right.bind (run row11138Orientation.signs 8 0x32747264427372634263634232404031)) = box11138_7_gram20_run0 := by decide +kernel

private theorem box11138_7_gram20_run : box11138_7_gram18_right.bind (run row11138Orientation.signs 8 0x32747264427372634263634232404031) = box11138_7_gram20_run0 :=
  box11138_7_gram20_run0_eq

def box11138_7_gram20 : Tree 12 := .close 8 0x32747264427372634263634232404031
private theorem box11138_7_gram20_checked : box11138_7_gram20.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box11138_7_gram20_run (by decide +kernel)

def box11138_7_gram18 : Tree 12 := .split 8 0x84a7a863b4a96374a96463a4a6749764 3 4 (31276596443848) box11138_7_gram19 box11138_7_gram20
private theorem box11138_7_gram18_checked : box11138_7_gram18.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box11138_7_gram18_run box11138_7_gram18_left_eq box11138_7_gram18_right_eq box11138_7_gram19_checked box11138_7_gram20_checked

def box11138_7_gram12 : Tree 12 := .split 3 0x823032404031 4 7 (-146470171347143) box11138_7_gram13 box11138_7_gram18
private theorem box11138_7_gram12_checked : box11138_7_gram12.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box11138_7_gram12_run box11138_7_gram12_left_eq box11138_7_gram12_right_eq box11138_7_gram13_checked box11138_7_gram18_checked

private def box11138_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram11_right.bind (run row11138Orientation.signs 6 0x72a38273a243634232404031))).map Grid.toRows)
private def box11138_7_gram21_run0 : Option (Grid 12) := box11138_7_gram21_run0Rows.map Grid.ofRows
private theorem box11138_7_gram21_run0_eq : (box11138_7_gram11_right.bind (run row11138Orientation.signs 6 0x72a38273a243634232404031)) = box11138_7_gram21_run0 := by decide +kernel

private theorem box11138_7_gram21_run : box11138_7_gram11_right.bind (run row11138Orientation.signs 6 0x72a38273a243634232404031) = box11138_7_gram21_run0 :=
  box11138_7_gram21_run0_eq

private def box11138_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram21_run0 0 0 4 7 (-146470171347143) false).map Grid.toRows)
private def box11138_7_gram21_left : Option (Grid 12) := box11138_7_gram21_leftRows.map Grid.ofRows
private theorem box11138_7_gram21_left_eq : splitChild? row11138Orientation.signs box11138_7_gram21_run0 0 0 4 7 (-146470171347143) false = box11138_7_gram21_left := by decide +kernel

private def box11138_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram21_run0 0 0 4 7 (-146470171347143) true).map Grid.toRows)
private def box11138_7_gram21_right : Option (Grid 12) := box11138_7_gram21_rightRows.map Grid.ofRows
private theorem box11138_7_gram21_right_eq : splitChild? row11138Orientation.signs box11138_7_gram21_run0 0 0 4 7 (-146470171347143) true = box11138_7_gram21_right := by decide +kernel

private def box11138_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram21_left.bind (run row11138Orientation.signs 22 0x43b993b8b394b482824042868264b2438243804384b9b4a9b39898a7a9649364a86363a7a674937497648473))).map Grid.toRows)
private def box11138_7_gram22_run0 : Option (Grid 12) := box11138_7_gram22_run0Rows.map Grid.ofRows
private theorem box11138_7_gram22_run0_eq : (box11138_7_gram21_left.bind (run row11138Orientation.signs 22 0x43b993b8b394b482824042868264b2438243804384b9b4a9b39898a7a9649364a86363a7a674937497648473)) = box11138_7_gram22_run0 := by decide +kernel

private theorem box11138_7_gram22_run : box11138_7_gram21_left.bind (run row11138Orientation.signs 22 0x43b993b8b394b482824042868264b2438243804384b9b4a9b39898a7a9649364a86363a7a674937497648473) = box11138_7_gram22_run0 :=
  box11138_7_gram22_run0_eq

def box11138_7_gram22 : Tree 12 := .close 22 0x43b993b8b394b482824042868264b2438243804384b9b4a9b39898a7a9649364a86363a7a674937497648473
private theorem box11138_7_gram22_checked : box11138_7_gram22.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box11138_7_gram22_run (by decide +kernel)

private def box11138_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram21_right.bind (run row11138Orientation.signs 26 0x73b8b794b394b482846282b992864286b243824384b9b4a9b39898a784a793a7a964a8639372936263429276427663a4a6749764))).map Grid.toRows)
private def box11138_7_gram23_run0 : Option (Grid 12) := box11138_7_gram23_run0Rows.map Grid.ofRows
private theorem box11138_7_gram23_run0_eq : (box11138_7_gram21_right.bind (run row11138Orientation.signs 26 0x73b8b794b394b482846282b992864286b243824384b9b4a9b39898a784a793a7a964a8639372936263429276427663a4a6749764)) = box11138_7_gram23_run0 := by decide +kernel

private theorem box11138_7_gram23_run : box11138_7_gram21_right.bind (run row11138Orientation.signs 26 0x73b8b794b394b482846282b992864286b243824384b9b4a9b39898a784a793a7a964a8639372936263429276427663a4a6749764) = box11138_7_gram23_run0 :=
  box11138_7_gram23_run0_eq

def box11138_7_gram23 : Tree 12 := .close 26 0x73b8b794b394b482846282b992864286b243824384b9b4a9b39898a784a793a7a964a8639372936263429276427663a4a6749764
private theorem box11138_7_gram23_checked : box11138_7_gram23.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box11138_7_gram23_run (by decide +kernel)

def box11138_7_gram21 : Tree 12 := .split 6 0x72a38273a243634232404031 4 7 (-146470171347143) box11138_7_gram22 box11138_7_gram23
private theorem box11138_7_gram21_checked : box11138_7_gram21.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box11138_7_gram21_run box11138_7_gram21_left_eq box11138_7_gram21_right_eq box11138_7_gram22_checked box11138_7_gram23_checked

def box11138_7_gram11 : Tree 12 := .split 0 0x0 3 4 (41406591414916) box11138_7_gram12 box11138_7_gram21
private theorem box11138_7_gram11_checked : box11138_7_gram11.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box11138_7_gram11_run box11138_7_gram11_left_eq box11138_7_gram11_right_eq box11138_7_gram12_checked box11138_7_gram21_checked

def box11138_7_gram3 : Tree 12 := .split 0 0x0 4 7 (-166561237696087) box11138_7_gram4 box11138_7_gram11
private theorem box11138_7_gram3_checked : box11138_7_gram3.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box11138_7_gram3_run box11138_7_gram3_left_eq box11138_7_gram3_right_eq box11138_7_gram4_checked box11138_7_gram11_checked

private def box11138_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram2_right.bind (run row11138Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11138_7_gram24_run0 : Option (Grid 12) := box11138_7_gram24_run0Rows.map Grid.ofRows
private theorem box11138_7_gram24_run0_eq : (box11138_7_gram2_right.bind (run row11138Orientation.signs 1 0x4031)) = box11138_7_gram24_run0 := by decide +kernel

private theorem box11138_7_gram24_run : box11138_7_gram2_right.bind (run row11138Orientation.signs 1 0x4031) = box11138_7_gram24_run0 :=
  box11138_7_gram24_run0_eq

private def box11138_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram24_run0 0 0 4 7 (-147840939636861) false).map Grid.toRows)
private def box11138_7_gram24_left : Option (Grid 12) := box11138_7_gram24_leftRows.map Grid.ofRows
private theorem box11138_7_gram24_left_eq : splitChild? row11138Orientation.signs box11138_7_gram24_run0 0 0 4 7 (-147840939636861) false = box11138_7_gram24_left := by decide +kernel

private def box11138_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram24_run0 0 0 4 7 (-147840939636861) true).map Grid.toRows)
private def box11138_7_gram24_right : Option (Grid 12) := box11138_7_gram24_rightRows.map Grid.ofRows
private theorem box11138_7_gram24_right_eq : splitChild? row11138Orientation.signs box11138_7_gram24_run0 0 0 4 7 (-147840939636861) true = box11138_7_gram24_right := by decide +kernel

private def box11138_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram24_left.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_7_gram25_run0 : Option (Grid 12) := box11138_7_gram25_run0Rows.map Grid.ofRows
private theorem box11138_7_gram25_run0_eq : (box11138_7_gram24_left.bind (run row11138Orientation.signs 1 0x7043)) = box11138_7_gram25_run0 := by decide +kernel

private theorem box11138_7_gram25_run : box11138_7_gram24_left.bind (run row11138Orientation.signs 1 0x7043) = box11138_7_gram25_run0 :=
  box11138_7_gram25_run0_eq

def box11138_7_gram25 : Tree 12 := .close 1 0x7043
private theorem box11138_7_gram25_checked : box11138_7_gram25.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box11138_7_gram25_run (by decide +kernel)

private def box11138_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram24_right.bind (run row11138Orientation.signs 32 0x9286608460428240b39898a742868273a863846263427261824086a74286a8632143846263428240324042868462824084628240827384b9b4a998a786a793a7a96472a3a8636342324084a763a7a67493749764))).map Grid.toRows)
private def box11138_7_gram26_run0 : Option (Grid 12) := box11138_7_gram26_run0Rows.map Grid.ofRows
private theorem box11138_7_gram26_run0_eq : (box11138_7_gram24_right.bind (run row11138Orientation.signs 32 0x9286608460428240b39898a742868273a863846263427261824086a74286a8632143846263428240324042868462824084628240827384b9b4a998a786a793a7a96472a3a8636342324084a763a7a67493749764)) = box11138_7_gram26_run0 := by decide +kernel

private def box11138_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram26_run0.bind (run row11138Orientation.signs 10 0x9286608460428240b39898a742868273a8638462))).map Grid.toRows)
private def box11138_7_gram26_run32 : Option (Grid 12) := box11138_7_gram26_run32Rows.map Grid.ofRows
private theorem box11138_7_gram26_run32_eq : (box11138_7_gram26_run0.bind (run row11138Orientation.signs 10 0x9286608460428240b39898a742868273a8638462)) = box11138_7_gram26_run32 := by decide +kernel

private theorem box11138_7_gram26_run : box11138_7_gram24_right.bind (run row11138Orientation.signs 42 0x9286608460428240b39898a742868273a863846263427261824086a74286a8632143846263428240324042868462824084628240827384b9b4a998a786a793a7a96472a3a8636342324084a763a7a67493749764) = box11138_7_gram26_run32 :=
  run_from_eq row11138Orientation.signs 32 10 0x9286608460428240b39898a742868273a863846263427261824086a74286a8632143846263428240324042868462824084628240827384b9b4a998a786a793a7a96472a3a8636342324084a763a7a67493749764 box11138_7_gram26_run0_eq (box11138_7_gram26_run32_eq)

private def box11138_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram26_run32 0 0 3 4 (81926571299188) false).map Grid.toRows)
private def box11138_7_gram26_left : Option (Grid 12) := box11138_7_gram26_leftRows.map Grid.ofRows
private theorem box11138_7_gram26_left_eq : splitChild? row11138Orientation.signs box11138_7_gram26_run32 0 0 3 4 (81926571299188) false = box11138_7_gram26_left := by decide +kernel

private def box11138_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram26_run32 0 0 3 4 (81926571299188) true).map Grid.toRows)
private def box11138_7_gram26_right : Option (Grid 12) := box11138_7_gram26_rightRows.map Grid.ofRows
private theorem box11138_7_gram26_right_eq : splitChild? row11138Orientation.signs box11138_7_gram26_run32 0 0 3 4 (81926571299188) true = box11138_7_gram26_right := by decide +kernel

private def box11138_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram26_left.bind (run row11138Orientation.signs 24 0x73b8b794b394b493b482b342934082403240b39898a742868264b4938473a863b2438243904380439062634240313240))).map Grid.toRows)
private def box11138_7_gram27_run0 : Option (Grid 12) := box11138_7_gram27_run0Rows.map Grid.ofRows
private theorem box11138_7_gram27_run0_eq : (box11138_7_gram26_left.bind (run row11138Orientation.signs 24 0x73b8b794b394b493b482b342934082403240b39898a742868264b4938473a863b2438243904380439062634240313240)) = box11138_7_gram27_run0 := by decide +kernel

private theorem box11138_7_gram27_run : box11138_7_gram26_left.bind (run row11138Orientation.signs 24 0x73b8b794b394b493b482b342934082403240b39898a742868264b4938473a863b2438243904380439062634240313240) = box11138_7_gram27_run0 :=
  box11138_7_gram27_run0_eq

def box11138_7_gram27 : Tree 12 := .close 24 0x73b8b794b394b493b482b342934082403240b39898a742868264b4938473a863b2438243904380439062634240313240
private theorem box11138_7_gram27_checked : box11138_7_gram27.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box11138_7_gram27_run (by decide +kernel)

private def box11138_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram26_right.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_7_gram28_run0 : Option (Grid 12) := box11138_7_gram28_run0Rows.map Grid.ofRows
private theorem box11138_7_gram28_run0_eq : (box11138_7_gram26_right.bind (run row11138Orientation.signs 1 0x7043)) = box11138_7_gram28_run0 := by decide +kernel

private theorem box11138_7_gram28_run : box11138_7_gram26_right.bind (run row11138Orientation.signs 1 0x7043) = box11138_7_gram28_run0 :=
  box11138_7_gram28_run0_eq

def box11138_7_gram28 : Tree 12 := .close 1 0x7043
private theorem box11138_7_gram28_checked : box11138_7_gram28.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box11138_7_gram28_run (by decide +kernel)

def box11138_7_gram26 : Tree 12 := .split 42 0x9286608460428240b39898a742868273a863846263427261824086a74286a8632143846263428240324042868462824084628240827384b9b4a998a786a793a7a96472a3a8636342324084a763a7a67493749764 3 4 (81926571299188) box11138_7_gram27 box11138_7_gram28
private theorem box11138_7_gram26_checked : box11138_7_gram26.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box11138_7_gram26_run box11138_7_gram26_left_eq box11138_7_gram26_right_eq box11138_7_gram27_checked box11138_7_gram28_checked

def box11138_7_gram24 : Tree 12 := .split 1 0x4031 4 7 (-147840939636861) box11138_7_gram25 box11138_7_gram26
private theorem box11138_7_gram24_checked : box11138_7_gram24.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box11138_7_gram24_run box11138_7_gram24_left_eq box11138_7_gram24_right_eq box11138_7_gram25_checked box11138_7_gram26_checked

def box11138_7_gram2 : Tree 12 := .split 0 0x0 3 4 (61666581357052) box11138_7_gram3 box11138_7_gram24
private theorem box11138_7_gram2_checked : box11138_7_gram2.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box11138_7_gram2_run box11138_7_gram2_left_eq box11138_7_gram2_right_eq box11138_7_gram3_checked box11138_7_gram24_checked

private def box11138_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram1_right.bind (run row11138Orientation.signs 1 0x5476))).map Grid.toRows)
private def box11138_7_gram29_run0 : Option (Grid 12) := box11138_7_gram29_run0Rows.map Grid.ofRows
private theorem box11138_7_gram29_run0_eq : (box11138_7_gram1_right.bind (run row11138Orientation.signs 1 0x5476)) = box11138_7_gram29_run0 := by decide +kernel

private theorem box11138_7_gram29_run : box11138_7_gram1_right.bind (run row11138Orientation.signs 1 0x5476) = box11138_7_gram29_run0 :=
  box11138_7_gram29_run0_eq

private def box11138_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram29_run0 0 0 3 4 (61666581357052) false).map Grid.toRows)
private def box11138_7_gram29_left : Option (Grid 12) := box11138_7_gram29_leftRows.map Grid.ofRows
private theorem box11138_7_gram29_left_eq : splitChild? row11138Orientation.signs box11138_7_gram29_run0 0 0 3 4 (61666581357052) false = box11138_7_gram29_left := by decide +kernel

private def box11138_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram29_run0 0 0 3 4 (61666581357052) true).map Grid.toRows)
private def box11138_7_gram29_right : Option (Grid 12) := box11138_7_gram29_rightRows.map Grid.ofRows
private theorem box11138_7_gram29_right_eq : splitChild? row11138Orientation.signs box11138_7_gram29_run0 0 0 3 4 (61666581357052) true = box11138_7_gram29_right := by decide +kernel

private def box11138_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram29_left.bind (run row11138Orientation.signs 2 0x21404031))).map Grid.toRows)
private def box11138_7_gram30_run0 : Option (Grid 12) := box11138_7_gram30_run0Rows.map Grid.ofRows
private theorem box11138_7_gram30_run0_eq : (box11138_7_gram29_left.bind (run row11138Orientation.signs 2 0x21404031)) = box11138_7_gram30_run0 := by decide +kernel

private theorem box11138_7_gram30_run : box11138_7_gram29_left.bind (run row11138Orientation.signs 2 0x21404031) = box11138_7_gram30_run0 :=
  box11138_7_gram30_run0_eq

private def box11138_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram30_run0 0 0 4 7 (-86196972300309) false).map Grid.toRows)
private def box11138_7_gram30_left : Option (Grid 12) := box11138_7_gram30_leftRows.map Grid.ofRows
private theorem box11138_7_gram30_left_eq : splitChild? row11138Orientation.signs box11138_7_gram30_run0 0 0 4 7 (-86196972300309) false = box11138_7_gram30_left := by decide +kernel

private def box11138_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram30_run0 0 0 4 7 (-86196972300309) true).map Grid.toRows)
private def box11138_7_gram30_right : Option (Grid 12) := box11138_7_gram30_rightRows.map Grid.ofRows
private theorem box11138_7_gram30_right_eq : splitChild? row11138Orientation.signs box11138_7_gram30_run0 0 0 4 7 (-86196972300309) true = box11138_7_gram30_right := by decide +kernel

private def box11138_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram30_left.bind (run row11138Orientation.signs 2 0xa6747264))).map Grid.toRows)
private def box11138_7_gram31_run0 : Option (Grid 12) := box11138_7_gram31_run0Rows.map Grid.ofRows
private theorem box11138_7_gram31_run0_eq : (box11138_7_gram30_left.bind (run row11138Orientation.signs 2 0xa6747264)) = box11138_7_gram31_run0 := by decide +kernel

private theorem box11138_7_gram31_run : box11138_7_gram30_left.bind (run row11138Orientation.signs 2 0xa6747264) = box11138_7_gram31_run0 :=
  box11138_7_gram31_run0_eq

private def box11138_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram31_run0 0 0 3 4 (41406591414916) false).map Grid.toRows)
private def box11138_7_gram31_left : Option (Grid 12) := box11138_7_gram31_leftRows.map Grid.ofRows
private theorem box11138_7_gram31_left_eq : splitChild? row11138Orientation.signs box11138_7_gram31_run0 0 0 3 4 (41406591414916) false = box11138_7_gram31_left := by decide +kernel

private def box11138_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram31_run0 0 0 3 4 (41406591414916) true).map Grid.toRows)
private def box11138_7_gram31_right : Option (Grid 12) := box11138_7_gram31_rightRows.map Grid.ofRows
private theorem box11138_7_gram31_right_eq : splitChild? row11138Orientation.signs box11138_7_gram31_run0 0 0 3 4 (41406591414916) true = box11138_7_gram31_right := by decide +kernel

private def box11138_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram31_left.bind (run row11138Orientation.signs 7 0x7261213032766374324063a44031))).map Grid.toRows)
private def box11138_7_gram32_run0 : Option (Grid 12) := box11138_7_gram32_run0Rows.map Grid.ofRows
private theorem box11138_7_gram32_run0_eq : (box11138_7_gram31_left.bind (run row11138Orientation.signs 7 0x7261213032766374324063a44031)) = box11138_7_gram32_run0 := by decide +kernel

private theorem box11138_7_gram32_run : box11138_7_gram31_left.bind (run row11138Orientation.signs 7 0x7261213032766374324063a44031) = box11138_7_gram32_run0 :=
  box11138_7_gram32_run0_eq

private def box11138_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram32_run0 0 0 4 7 (-106288038649254) false).map Grid.toRows)
private def box11138_7_gram32_left : Option (Grid 12) := box11138_7_gram32_leftRows.map Grid.ofRows
private theorem box11138_7_gram32_left_eq : splitChild? row11138Orientation.signs box11138_7_gram32_run0 0 0 4 7 (-106288038649254) false = box11138_7_gram32_left := by decide +kernel

private def box11138_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram32_run0 0 0 4 7 (-106288038649254) true).map Grid.toRows)
private def box11138_7_gram32_right : Option (Grid 12) := box11138_7_gram32_rightRows.map Grid.ofRows
private theorem box11138_7_gram32_right_eq : splitChild? row11138Orientation.signs box11138_7_gram32_run0 0 0 4 7 (-106288038649254) true = box11138_7_gram32_right := by decide +kernel

private def box11138_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram32_left.bind (run row11138Orientation.signs 9 0x72644273724372612130327663a4a674a374))).map Grid.toRows)
private def box11138_7_gram33_run0 : Option (Grid 12) := box11138_7_gram33_run0Rows.map Grid.ofRows
private theorem box11138_7_gram33_run0_eq : (box11138_7_gram32_left.bind (run row11138Orientation.signs 9 0x72644273724372612130327663a4a674a374)) = box11138_7_gram33_run0 := by decide +kernel

private theorem box11138_7_gram33_run : box11138_7_gram32_left.bind (run row11138Orientation.signs 9 0x72644273724372612130327663a4a674a374) = box11138_7_gram33_run0 :=
  box11138_7_gram33_run0_eq

def box11138_7_gram33 : Tree 12 := .close 9 0x72644273724372612130327663a4a674a374
private theorem box11138_7_gram33_checked : box11138_7_gram33.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram32_left = true :=
  Tree.checkToFrom_close_eq box11138_7_gram33_run (by decide +kernel)

private def box11138_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram32_right.bind (run row11138Orientation.signs 2 0x42737243))).map Grid.toRows)
private def box11138_7_gram34_run0 : Option (Grid 12) := box11138_7_gram34_run0Rows.map Grid.ofRows
private theorem box11138_7_gram34_run0_eq : (box11138_7_gram32_right.bind (run row11138Orientation.signs 2 0x42737243)) = box11138_7_gram34_run0 := by decide +kernel

private theorem box11138_7_gram34_run : box11138_7_gram32_right.bind (run row11138Orientation.signs 2 0x42737243) = box11138_7_gram34_run0 :=
  box11138_7_gram34_run0_eq

def box11138_7_gram34 : Tree 12 := .close 2 0x42737243
private theorem box11138_7_gram34_checked : box11138_7_gram34.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram32_right = true :=
  Tree.checkToFrom_close_eq box11138_7_gram34_run (by decide +kernel)

def box11138_7_gram32 : Tree 12 := .split 7 0x7261213032766374324063a44031 4 7 (-106288038649254) box11138_7_gram33 box11138_7_gram34
private theorem box11138_7_gram32_checked : box11138_7_gram32.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram31_left = true :=
  Tree.checkToFrom_split_eq box11138_7_gram32_run box11138_7_gram32_left_eq box11138_7_gram32_right_eq box11138_7_gram33_checked box11138_7_gram34_checked

private def box11138_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram31_right.bind (run row11138Orientation.signs 8 0x327472a342a3a273a243724332404031))).map Grid.toRows)
private def box11138_7_gram35_run0 : Option (Grid 12) := box11138_7_gram35_run0Rows.map Grid.ofRows
private theorem box11138_7_gram35_run0_eq : (box11138_7_gram31_right.bind (run row11138Orientation.signs 8 0x327472a342a3a273a243724332404031)) = box11138_7_gram35_run0 := by decide +kernel

private theorem box11138_7_gram35_run : box11138_7_gram31_right.bind (run row11138Orientation.signs 8 0x327472a342a3a273a243724332404031) = box11138_7_gram35_run0 :=
  box11138_7_gram35_run0_eq

def box11138_7_gram35 : Tree 12 := .close 8 0x327472a342a3a273a243724332404031
private theorem box11138_7_gram35_checked : box11138_7_gram35.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram31_right = true :=
  Tree.checkToFrom_close_eq box11138_7_gram35_run (by decide +kernel)

def box11138_7_gram31 : Tree 12 := .split 2 0xa6747264 3 4 (41406591414916) box11138_7_gram32 box11138_7_gram35
private theorem box11138_7_gram31_checked : box11138_7_gram31.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram30_left = true :=
  Tree.checkToFrom_split_eq box11138_7_gram31_run box11138_7_gram31_left_eq box11138_7_gram31_right_eq box11138_7_gram32_checked box11138_7_gram35_checked

private def box11138_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram30_right.bind (run row11138Orientation.signs 6 0x3210327663a4a67421747264))).map Grid.toRows)
private def box11138_7_gram36_run0 : Option (Grid 12) := box11138_7_gram36_run0Rows.map Grid.ofRows
private theorem box11138_7_gram36_run0_eq : (box11138_7_gram30_right.bind (run row11138Orientation.signs 6 0x3210327663a4a67421747264)) = box11138_7_gram36_run0 := by decide +kernel

private theorem box11138_7_gram36_run : box11138_7_gram30_right.bind (run row11138Orientation.signs 6 0x3210327663a4a67421747264) = box11138_7_gram36_run0 :=
  box11138_7_gram36_run0_eq

def box11138_7_gram36 : Tree 12 := .close 6 0x3210327663a4a67421747264
private theorem box11138_7_gram36_checked : box11138_7_gram36.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box11138_7_gram36_run (by decide +kernel)

def box11138_7_gram30 : Tree 12 := .split 2 0x21404031 4 7 (-86196972300309) box11138_7_gram31 box11138_7_gram36
private theorem box11138_7_gram30_checked : box11138_7_gram30.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box11138_7_gram30_run box11138_7_gram30_left_eq box11138_7_gram30_right_eq box11138_7_gram31_checked box11138_7_gram36_checked

private def box11138_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram29_right.bind (run row11138Orientation.signs 5 0xa042704272a332404031))).map Grid.toRows)
private def box11138_7_gram37_run0 : Option (Grid 12) := box11138_7_gram37_run0Rows.map Grid.ofRows
private theorem box11138_7_gram37_run0_eq : (box11138_7_gram29_right.bind (run row11138Orientation.signs 5 0xa042704272a332404031)) = box11138_7_gram37_run0 := by decide +kernel

private theorem box11138_7_gram37_run : box11138_7_gram29_right.bind (run row11138Orientation.signs 5 0xa042704272a332404031) = box11138_7_gram37_run0 :=
  box11138_7_gram37_run0_eq

private def box11138_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram37_run0 0 0 4 7 (-86196972300309) false).map Grid.toRows)
private def box11138_7_gram37_left : Option (Grid 12) := box11138_7_gram37_leftRows.map Grid.ofRows
private theorem box11138_7_gram37_left_eq : splitChild? row11138Orientation.signs box11138_7_gram37_run0 0 0 4 7 (-86196972300309) false = box11138_7_gram37_left := by decide +kernel

private def box11138_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram37_run0 0 0 4 7 (-86196972300309) true).map Grid.toRows)
private def box11138_7_gram37_right : Option (Grid 12) := box11138_7_gram37_rightRows.map Grid.ofRows
private theorem box11138_7_gram37_right_eq : splitChild? row11138Orientation.signs box11138_7_gram37_run0 0 0 4 7 (-86196972300309) true = box11138_7_gram37_right := by decide +kernel

private def box11138_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram37_left.bind (run row11138Orientation.signs 1 0xa674))).map Grid.toRows)
private def box11138_7_gram38_run0 : Option (Grid 12) := box11138_7_gram38_run0Rows.map Grid.ofRows
private theorem box11138_7_gram38_run0_eq : (box11138_7_gram37_left.bind (run row11138Orientation.signs 1 0xa674)) = box11138_7_gram38_run0 := by decide +kernel

private theorem box11138_7_gram38_run : box11138_7_gram37_left.bind (run row11138Orientation.signs 1 0xa674) = box11138_7_gram38_run0 :=
  box11138_7_gram38_run0_eq

private def box11138_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram38_run0 0 0 3 4 (81926571299188) false).map Grid.toRows)
private def box11138_7_gram38_left : Option (Grid 12) := box11138_7_gram38_leftRows.map Grid.ofRows
private theorem box11138_7_gram38_left_eq : splitChild? row11138Orientation.signs box11138_7_gram38_run0 0 0 3 4 (81926571299188) false = box11138_7_gram38_left := by decide +kernel

private def box11138_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram38_run0 0 0 3 4 (81926571299188) true).map Grid.toRows)
private def box11138_7_gram38_right : Option (Grid 12) := box11138_7_gram38_rightRows.map Grid.ofRows
private theorem box11138_7_gram38_right_eq : splitChild? row11138Orientation.signs box11138_7_gram38_run0 0 0 3 4 (81926571299188) true = box11138_7_gram38_right := by decide +kernel

private def box11138_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram38_left.bind (run row11138Orientation.signs 26 0xa9649264b2548273a86390626342a6324276a2649264726472a3a2439362634260323240427660a4927472a3a243a04340313240))).map Grid.toRows)
private def box11138_7_gram39_run0 : Option (Grid 12) := box11138_7_gram39_run0Rows.map Grid.ofRows
private theorem box11138_7_gram39_run0_eq : (box11138_7_gram38_left.bind (run row11138Orientation.signs 26 0xa9649264b2548273a86390626342a6324276a2649264726472a3a2439362634260323240427660a4927472a3a243a04340313240)) = box11138_7_gram39_run0 := by decide +kernel

private theorem box11138_7_gram39_run : box11138_7_gram38_left.bind (run row11138Orientation.signs 26 0xa9649264b2548273a86390626342a6324276a2649264726472a3a2439362634260323240427660a4927472a3a243a04340313240) = box11138_7_gram39_run0 :=
  box11138_7_gram39_run0_eq

private def box11138_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram39_run0 0 0 4 7 (-106288038649254) false).map Grid.toRows)
private def box11138_7_gram39_left : Option (Grid 12) := box11138_7_gram39_leftRows.map Grid.ofRows
private theorem box11138_7_gram39_left_eq : splitChild? row11138Orientation.signs box11138_7_gram39_run0 0 0 4 7 (-106288038649254) false = box11138_7_gram39_left := by decide +kernel

private def box11138_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram39_run0 0 0 4 7 (-106288038649254) true).map Grid.toRows)
private def box11138_7_gram39_right : Option (Grid 12) := box11138_7_gram39_rightRows.map Grid.ofRows
private theorem box11138_7_gram39_right_eq : splitChild? row11138Orientation.signs box11138_7_gram39_run0 0 0 4 7 (-106288038649254) true = box11138_7_gram39_right := by decide +kernel

private def box11138_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram39_left.bind (run row11138Orientation.signs 28 0x73b8b794b394b493b48284629340824084b9b39898a793a79074a9648273a8638043846290629340824084b998a784a760a4a67497647264))).map Grid.toRows)
private def box11138_7_gram40_run0 : Option (Grid 12) := box11138_7_gram40_run0Rows.map Grid.ofRows
private theorem box11138_7_gram40_run0_eq : (box11138_7_gram39_left.bind (run row11138Orientation.signs 28 0x73b8b794b394b493b48284629340824084b9b39898a793a79074a9648273a8638043846290629340824084b998a784a760a4a67497647264)) = box11138_7_gram40_run0 := by decide +kernel

private theorem box11138_7_gram40_run : box11138_7_gram39_left.bind (run row11138Orientation.signs 28 0x73b8b794b394b493b48284629340824084b9b39898a793a79074a9648273a8638043846290629340824084b998a784a760a4a67497647264) = box11138_7_gram40_run0 :=
  box11138_7_gram40_run0_eq

def box11138_7_gram40 : Tree 12 := .close 28 0x73b8b794b394b493b48284629340824084b9b39898a793a79074a9648273a8638043846290629340824084b998a784a760a4a67497647264
private theorem box11138_7_gram40_checked : box11138_7_gram40.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram39_left = true :=
  Tree.checkToFrom_close_eq box11138_7_gram40_run (by decide +kernel)

private def box11138_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram39_right.bind (run row11138Orientation.signs 4 0x1073714370437042))).map Grid.toRows)
private def box11138_7_gram41_run0 : Option (Grid 12) := box11138_7_gram41_run0Rows.map Grid.ofRows
private theorem box11138_7_gram41_run0_eq : (box11138_7_gram39_right.bind (run row11138Orientation.signs 4 0x1073714370437042)) = box11138_7_gram41_run0 := by decide +kernel

private theorem box11138_7_gram41_run : box11138_7_gram39_right.bind (run row11138Orientation.signs 4 0x1073714370437042) = box11138_7_gram41_run0 :=
  box11138_7_gram41_run0_eq

def box11138_7_gram41 : Tree 12 := .close 4 0x1073714370437042
private theorem box11138_7_gram41_checked : box11138_7_gram41.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram39_right = true :=
  Tree.checkToFrom_close_eq box11138_7_gram41_run (by decide +kernel)

def box11138_7_gram39 : Tree 12 := .split 26 0xa9649264b2548273a86390626342a6324276a2649264726472a3a2439362634260323240427660a4927472a3a243a04340313240 4 7 (-106288038649254) box11138_7_gram40 box11138_7_gram41
private theorem box11138_7_gram39_checked : box11138_7_gram39.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram38_left = true :=
  Tree.checkToFrom_split_eq box11138_7_gram39_run box11138_7_gram39_left_eq box11138_7_gram39_right_eq box11138_7_gram40_checked box11138_7_gram41_checked

private def box11138_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram38_right.bind (run row11138Orientation.signs 21 0x60a47264846282403240846242318240213084628240324084629362634292748273a043843140313240))).map Grid.toRows)
private def box11138_7_gram42_run0 : Option (Grid 12) := box11138_7_gram42_run0Rows.map Grid.ofRows
private theorem box11138_7_gram42_run0_eq : (box11138_7_gram38_right.bind (run row11138Orientation.signs 21 0x60a47264846282403240846242318240213084628240324084629362634292748273a043843140313240)) = box11138_7_gram42_run0 := by decide +kernel

private theorem box11138_7_gram42_run : box11138_7_gram38_right.bind (run row11138Orientation.signs 21 0x60a47264846282403240846242318240213084628240324084629362634292748273a043843140313240) = box11138_7_gram42_run0 :=
  box11138_7_gram42_run0_eq

private def box11138_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram42_run0 0 0 4 7 (-106288038649254) false).map Grid.toRows)
private def box11138_7_gram42_left : Option (Grid 12) := box11138_7_gram42_leftRows.map Grid.ofRows
private theorem box11138_7_gram42_left_eq : splitChild? row11138Orientation.signs box11138_7_gram42_run0 0 0 4 7 (-106288038649254) false = box11138_7_gram42_left := by decide +kernel

private def box11138_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_7_gram42_run0 0 0 4 7 (-106288038649254) true).map Grid.toRows)
private def box11138_7_gram42_right : Option (Grid 12) := box11138_7_gram42_rightRows.map Grid.ofRows
private theorem box11138_7_gram42_right_eq : splitChild? row11138Orientation.signs box11138_7_gram42_run0 0 0 4 7 (-106288038649254) true = box11138_7_gram42_right := by decide +kernel

private def box11138_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram42_left.bind (run row11138Orientation.signs 32 0x32b8b29898a7b386928682b5b694b394b284a864b493b243b48284624231854093408240213084b9b39898a786a793a75086a964b25465a38273a863846253629062506263425342504293408240324084b998a786a763a760a4a974a674907497649264726465a38273536290624231a8402130))).map Grid.toRows)
private def box11138_7_gram43_run0 : Option (Grid 12) := box11138_7_gram43_run0Rows.map Grid.ofRows
private theorem box11138_7_gram43_run0_eq : (box11138_7_gram42_left.bind (run row11138Orientation.signs 32 0x32b8b29898a7b386928682b5b694b394b284a864b493b243b48284624231854093408240213084b9b39898a786a793a75086a964b25465a38273a863846253629062506263425342504293408240324084b998a786a763a760a4a974a674907497649264726465a38273536290624231a8402130)) = box11138_7_gram43_run0 := by decide +kernel

private def box11138_7_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram43_run0.bind (run row11138Orientation.signs 26 0x32b8b29898a7b386928682b5b694b394b284a864b493b243b48284624231854093408240213084b9b39898a786a793a75086a964))).map Grid.toRows)
private def box11138_7_gram43_run32 : Option (Grid 12) := box11138_7_gram43_run32Rows.map Grid.ofRows
private theorem box11138_7_gram43_run32_eq : (box11138_7_gram43_run0.bind (run row11138Orientation.signs 26 0x32b8b29898a7b386928682b5b694b394b284a864b493b243b48284624231854093408240213084b9b39898a786a793a75086a964)) = box11138_7_gram43_run32 := by decide +kernel

private theorem box11138_7_gram43_run : box11138_7_gram42_left.bind (run row11138Orientation.signs 58 0x32b8b29898a7b386928682b5b694b394b284a864b493b243b48284624231854093408240213084b9b39898a786a793a75086a964b25465a38273a863846253629062506263425342504293408240324084b998a786a763a760a4a974a674907497649264726465a38273536290624231a8402130) = box11138_7_gram43_run32 :=
  run_from_eq row11138Orientation.signs 32 26 0x32b8b29898a7b386928682b5b694b394b284a864b493b243b48284624231854093408240213084b9b39898a786a793a75086a964b25465a38273a863846253629062506263425342504293408240324084b998a786a763a760a4a974a674907497649264726465a38273536290624231a8402130 box11138_7_gram43_run0_eq (box11138_7_gram43_run32_eq)

def box11138_7_gram43 : Tree 12 := .close 58 0x32b8b29898a7b386928682b5b694b394b284a864b493b243b48284624231854093408240213084b9b39898a786a793a75086a964b25465a38273a863846253629062506263425342504293408240324084b998a786a763a760a4a974a674907497649264726465a38273536290624231a8402130
private theorem box11138_7_gram43_checked : box11138_7_gram43.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram42_left = true :=
  Tree.checkToFrom_close_eq box11138_7_gram43_run (by decide +kernel)

private def box11138_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram42_right.bind (run row11138Orientation.signs 32 0x21b8b18682b561a4b694b194b493b193b243b482854093408240a14084308130213084b9b4a9b39898a7a197a964b254827380738163a87291729062506293426342a042704260425042934132405476a276427665a4a67492749174976472647240))).map Grid.toRows)
private def box11138_7_gram44_run0 : Option (Grid 12) := box11138_7_gram44_run0Rows.map Grid.ofRows
private theorem box11138_7_gram44_run0_eq : (box11138_7_gram42_right.bind (run row11138Orientation.signs 32 0x21b8b18682b561a4b694b194b493b193b243b482854093408240a14084308130213084b9b4a9b39898a7a197a964b254827380738163a87291729062506293426342a042704260425042934132405476a276427665a4a67492749174976472647240)) = box11138_7_gram44_run0 := by decide +kernel

private def box11138_7_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram44_run0.bind (run row11138Orientation.signs 17 0x21b8b18682b561a4b694b194b493b193b243b482854093408240a140843081302130))).map Grid.toRows)
private def box11138_7_gram44_run32 : Option (Grid 12) := box11138_7_gram44_run32Rows.map Grid.ofRows
private theorem box11138_7_gram44_run32_eq : (box11138_7_gram44_run0.bind (run row11138Orientation.signs 17 0x21b8b18682b561a4b694b194b493b193b243b482854093408240a140843081302130)) = box11138_7_gram44_run32 := by decide +kernel

private theorem box11138_7_gram44_run : box11138_7_gram42_right.bind (run row11138Orientation.signs 49 0x21b8b18682b561a4b694b194b493b193b243b482854093408240a14084308130213084b9b4a9b39898a7a197a964b254827380738163a87291729062506293426342a042704260425042934132405476a276427665a4a67492749174976472647240) = box11138_7_gram44_run32 :=
  run_from_eq row11138Orientation.signs 32 17 0x21b8b18682b561a4b694b194b493b193b243b482854093408240a14084308130213084b9b4a9b39898a7a197a964b254827380738163a87291729062506293426342a042704260425042934132405476a276427665a4a67492749174976472647240 box11138_7_gram44_run0_eq (box11138_7_gram44_run32_eq)

def box11138_7_gram44 : Tree 12 := .close 49 0x21b8b18682b561a4b694b194b493b193b243b482854093408240a14084308130213084b9b4a9b39898a7a197a964b254827380738163a87291729062506293426342a042704260425042934132405476a276427665a4a67492749174976472647240
private theorem box11138_7_gram44_checked : box11138_7_gram44.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram42_right = true :=
  Tree.checkToFrom_close_eq box11138_7_gram44_run (by decide +kernel)

def box11138_7_gram42 : Tree 12 := .split 21 0x60a47264846282403240846242318240213084628240324084629362634292748273a043843140313240 4 7 (-106288038649254) box11138_7_gram43 box11138_7_gram44
private theorem box11138_7_gram42_checked : box11138_7_gram42.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram38_right = true :=
  Tree.checkToFrom_split_eq box11138_7_gram42_run box11138_7_gram42_left_eq box11138_7_gram42_right_eq box11138_7_gram43_checked box11138_7_gram44_checked

def box11138_7_gram38 : Tree 12 := .split 1 0xa674 3 4 (81926571299188) box11138_7_gram39 box11138_7_gram42
private theorem box11138_7_gram38_checked : box11138_7_gram38.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram37_left = true :=
  Tree.checkToFrom_split_eq box11138_7_gram38_run box11138_7_gram38_left_eq box11138_7_gram38_right_eq box11138_7_gram39_checked box11138_7_gram42_checked

private def box11138_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram37_right.bind (run row11138Orientation.signs 4 0x7264427372437240))).map Grid.toRows)
private def box11138_7_gram45_run0 : Option (Grid 12) := box11138_7_gram45_run0Rows.map Grid.ofRows
private theorem box11138_7_gram45_run0_eq : (box11138_7_gram37_right.bind (run row11138Orientation.signs 4 0x7264427372437240)) = box11138_7_gram45_run0 := by decide +kernel

private theorem box11138_7_gram45_run : box11138_7_gram37_right.bind (run row11138Orientation.signs 4 0x7264427372437240) = box11138_7_gram45_run0 :=
  box11138_7_gram45_run0_eq

def box11138_7_gram45 : Tree 12 := .close 4 0x7264427372437240
private theorem box11138_7_gram45_checked : box11138_7_gram45.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box11138_7_gram45_run (by decide +kernel)

def box11138_7_gram37 : Tree 12 := .split 5 0xa042704272a332404031 4 7 (-86196972300309) box11138_7_gram38 box11138_7_gram45
private theorem box11138_7_gram37_checked : box11138_7_gram37.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box11138_7_gram37_run box11138_7_gram37_left_eq box11138_7_gram37_right_eq box11138_7_gram38_checked box11138_7_gram45_checked

def box11138_7_gram29 : Tree 12 := .split 1 0x5476 3 4 (61666581357052) box11138_7_gram30 box11138_7_gram37
private theorem box11138_7_gram29_checked : box11138_7_gram29.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box11138_7_gram29_run box11138_7_gram29_left_eq box11138_7_gram29_right_eq box11138_7_gram30_checked box11138_7_gram37_checked

def box11138_7_gram1 : Tree 12 := .split 1 0x3210 4 7 (-126379104998198) box11138_7_gram2 box11138_7_gram29
private theorem box11138_7_gram1_checked : box11138_7_gram1.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box11138_7_gram1_run box11138_7_gram1_left_eq box11138_7_gram1_right_eq box11138_7_gram2_checked box11138_7_gram29_checked

private def box11138_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_7_gram0_right.bind (run row11138Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11138_7_gram46_run0 : Option (Grid 12) := box11138_7_gram46_run0Rows.map Grid.ofRows
private theorem box11138_7_gram46_run0_eq : (box11138_7_gram0_right.bind (run row11138Orientation.signs 1 0x3041)) = box11138_7_gram46_run0 := by decide +kernel

private theorem box11138_7_gram46_run : box11138_7_gram0_right.bind (run row11138Orientation.signs 1 0x3041) = box11138_7_gram46_run0 :=
  box11138_7_gram46_run0_eq

def box11138_7_gram46 : Tree 12 := .close 1 0x3041
private theorem box11138_7_gram46_checked : box11138_7_gram46.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box11138_7_gram46_run (by decide +kernel)

def box11138_7_gram0 : Tree 12 := .split 1 0x7261 3 4 (102186561241324) box11138_7_gram1 box11138_7_gram46
private theorem box11138_7_gram0_checked : box11138_7_gram0.checkToFrom row11138Orientation.signs (fun _ => false) box11138_7_start = true :=
  Tree.checkToFrom_split_eq box11138_7_gram0_run box11138_7_gram0_left_eq box11138_7_gram0_right_eq box11138_7_gram1_checked box11138_7_gram46_checked

def box11138_7 : CoherenceTree 12 := .box box11138_7_gram0

theorem box11138_7_checked : box11138_7.withAngles row11138Pattern row11138Orientation.signs row11138Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11138Pattern) (s := row11138Orientation.signs) (cuts := row11138Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11138_7_gram0)
    box11138_7_start_eq box11138_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
