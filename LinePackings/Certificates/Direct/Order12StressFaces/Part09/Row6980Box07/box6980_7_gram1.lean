module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box07.Bounds

/-! # Gram checks for row 6980 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box6980_7_gram1_run : box6980_7_gram0_left.bind (run row6980Orientation.signs 0 0x0) = box6980_7_gram0_left :=
  run_from_zero row6980Orientation.signs 0 box6980_7_gram0_left

private def box6980_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_7_gram0_left 0 0 3 4 (113381389767813) false).map Grid.toRows)
private def box6980_7_gram1_left : Option (Grid 12) := box6980_7_gram1_leftRows.map Grid.ofRows
private theorem box6980_7_gram1_left_eq : splitChild? row6980Orientation.signs box6980_7_gram0_left 0 0 3 4 (113381389767813) false = box6980_7_gram1_left := by decide +kernel

private def box6980_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_7_gram0_left 0 0 3 4 (113381389767813) true).map Grid.toRows)
private def box6980_7_gram1_right : Option (Grid 12) := box6980_7_gram1_rightRows.map Grid.ofRows
private theorem box6980_7_gram1_right_eq : splitChild? row6980Orientation.signs box6980_7_gram0_left 0 0 3 4 (113381389767813) true = box6980_7_gram1_right := by decide +kernel

private theorem box6980_7_gram2_run : box6980_7_gram1_left.bind (run row6980Orientation.signs 0 0x0) = box6980_7_gram1_left :=
  run_from_zero row6980Orientation.signs 0 box6980_7_gram1_left

private def box6980_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_7_gram1_left 0 0 3 5 (-126421540394122) false).map Grid.toRows)
private def box6980_7_gram2_left : Option (Grid 12) := box6980_7_gram2_leftRows.map Grid.ofRows
private theorem box6980_7_gram2_left_eq : splitChild? row6980Orientation.signs box6980_7_gram1_left 0 0 3 5 (-126421540394122) false = box6980_7_gram2_left := by decide +kernel

private def box6980_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_7_gram1_left 0 0 3 5 (-126421540394122) true).map Grid.toRows)
private def box6980_7_gram2_right : Option (Grid 12) := box6980_7_gram2_rightRows.map Grid.ofRows
private theorem box6980_7_gram2_right_eq : splitChild? row6980Orientation.signs box6980_7_gram1_left 0 0 3 5 (-126421540394122) true = box6980_7_gram2_right := by decide +kernel

private def box6980_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram2_left.bind (run row6980Orientation.signs 4 0x6185518365735163))).map Grid.toRows)
private def box6980_7_gram3_run0 : Option (Grid 12) := box6980_7_gram3_run0Rows.map Grid.ofRows
private theorem box6980_7_gram3_run0_eq : (box6980_7_gram2_left.bind (run row6980Orientation.signs 4 0x6185518365735163)) = box6980_7_gram3_run0 := by decide +kernel

private theorem box6980_7_gram3_run : box6980_7_gram2_left.bind (run row6980Orientation.signs 4 0x6185518365735163) = box6980_7_gram3_run0 :=
  box6980_7_gram3_run0_eq

def box6980_7_gram3 : Tree 12 := .close 4 0x6185518365735163
private theorem box6980_7_gram3_checked : box6980_7_gram3.checkToFrom row6980Orientation.signs (fun _ => false) box6980_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box6980_7_gram3_run (by decide +kernel)

private def box6980_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram2_right.bind (run row6980Orientation.signs 7 0x8175518353715183537151835371))).map Grid.toRows)
private def box6980_7_gram4_run0 : Option (Grid 12) := box6980_7_gram4_run0Rows.map Grid.ofRows
private theorem box6980_7_gram4_run0_eq : (box6980_7_gram2_right.bind (run row6980Orientation.signs 7 0x8175518353715183537151835371)) = box6980_7_gram4_run0 := by decide +kernel

private theorem box6980_7_gram4_run : box6980_7_gram2_right.bind (run row6980Orientation.signs 7 0x8175518353715183537151835371) = box6980_7_gram4_run0 :=
  box6980_7_gram4_run0_eq

private def box6980_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_7_gram4_run0 0 0 3 4 (67263995620296) false).map Grid.toRows)
private def box6980_7_gram4_left : Option (Grid 12) := box6980_7_gram4_leftRows.map Grid.ofRows
private theorem box6980_7_gram4_left_eq : splitChild? row6980Orientation.signs box6980_7_gram4_run0 0 0 3 4 (67263995620296) false = box6980_7_gram4_left := by decide +kernel

private def box6980_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_7_gram4_run0 0 0 3 4 (67263995620296) true).map Grid.toRows)
private def box6980_7_gram4_right : Option (Grid 12) := box6980_7_gram4_rightRows.map Grid.ofRows
private theorem box6980_7_gram4_right_eq : splitChild? row6980Orientation.signs box6980_7_gram4_run0 0 0 3 4 (67263995620296) true = box6980_7_gram4_right := by decide +kernel

private theorem box6980_7_gram5_run : box6980_7_gram4_left.bind (run row6980Orientation.signs 0 0x0) = box6980_7_gram4_left :=
  run_from_zero row6980Orientation.signs 0 box6980_7_gram4_left

private def box6980_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_7_gram4_left 0 0 3 5 (-91258567525256) false).map Grid.toRows)
private def box6980_7_gram5_left : Option (Grid 12) := box6980_7_gram5_leftRows.map Grid.ofRows
private theorem box6980_7_gram5_left_eq : splitChild? row6980Orientation.signs box6980_7_gram4_left 0 0 3 5 (-91258567525256) false = box6980_7_gram5_left := by decide +kernel

private def box6980_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_7_gram4_left 0 0 3 5 (-91258567525256) true).map Grid.toRows)
private def box6980_7_gram5_right : Option (Grid 12) := box6980_7_gram5_rightRows.map Grid.ofRows
private theorem box6980_7_gram5_right_eq : splitChild? row6980Orientation.signs box6980_7_gram4_left 0 0 3 5 (-91258567525256) true = box6980_7_gram5_right := by decide +kernel

private def box6980_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram5_left.bind (run row6980Orientation.signs 5 0x83518175718351838753))).map Grid.toRows)
private def box6980_7_gram6_run0 : Option (Grid 12) := box6980_7_gram6_run0Rows.map Grid.ofRows
private theorem box6980_7_gram6_run0_eq : (box6980_7_gram5_left.bind (run row6980Orientation.signs 5 0x83518175718351838753)) = box6980_7_gram6_run0 := by decide +kernel

private theorem box6980_7_gram6_run : box6980_7_gram5_left.bind (run row6980Orientation.signs 5 0x83518175718351838753) = box6980_7_gram6_run0 :=
  box6980_7_gram6_run0_eq

def box6980_7_gram6 : Tree 12 := .close 5 0x83518175718351838753
private theorem box6980_7_gram6_checked : box6980_7_gram6.checkToFrom row6980Orientation.signs (fun _ => false) box6980_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box6980_7_gram6_run (by decide +kernel)

private def box6980_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram5_right.bind (run row6980Orientation.signs 7 0x3185817551838753715353715183))).map Grid.toRows)
private def box6980_7_gram7_run0 : Option (Grid 12) := box6980_7_gram7_run0Rows.map Grid.ofRows
private theorem box6980_7_gram7_run0_eq : (box6980_7_gram5_right.bind (run row6980Orientation.signs 7 0x3185817551838753715353715183)) = box6980_7_gram7_run0 := by decide +kernel

private theorem box6980_7_gram7_run : box6980_7_gram5_right.bind (run row6980Orientation.signs 7 0x3185817551838753715353715183) = box6980_7_gram7_run0 :=
  box6980_7_gram7_run0_eq

def box6980_7_gram7 : Tree 12 := .close 7 0x3185817551838753715353715183
private theorem box6980_7_gram7_checked : box6980_7_gram7.checkToFrom row6980Orientation.signs (fun _ => false) box6980_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box6980_7_gram7_run (by decide +kernel)

def box6980_7_gram5 : Tree 12 := .split 0 0x0 3 5 (-91258567525256) box6980_7_gram6 box6980_7_gram7
private theorem box6980_7_gram5_checked : box6980_7_gram5.checkToFrom row6980Orientation.signs (fun _ => false) box6980_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box6980_7_gram5_run box6980_7_gram5_left_eq box6980_7_gram5_right_eq box6980_7_gram6_checked box6980_7_gram7_checked

private def box6980_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram4_right.bind (run row6980Orientation.signs 8 0x54989543953154315498548693849184648184316431))).map Grid.toRows)
private def box6980_7_gram8_run0 : Option (Grid 12) := box6980_7_gram8_run0Rows.map Grid.ofRows
private theorem box6980_7_gram8_run0_eq : (box6980_7_gram4_right.bind (run row6980Orientation.signs 8 0x54989543953154315498548693849184648184316431)) = box6980_7_gram8_run0 := by decide +kernel

private def box6980_7_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram8_run0.bind (run row6980Orientation.signs 3 0x549895439531))).map Grid.toRows)
private def box6980_7_gram8_run8 : Option (Grid 12) := box6980_7_gram8_run8Rows.map Grid.ofRows
private theorem box6980_7_gram8_run8_eq : (box6980_7_gram8_run0.bind (run row6980Orientation.signs 3 0x549895439531)) = box6980_7_gram8_run8 := by decide +kernel

private theorem box6980_7_gram8_run : box6980_7_gram4_right.bind (run row6980Orientation.signs 11 0x54989543953154315498548693849184648184316431) = box6980_7_gram8_run8 :=
  run_from_eq row6980Orientation.signs 8 3 0x54989543953154315498548693849184648184316431 box6980_7_gram8_run0_eq (box6980_7_gram8_run8_eq)

def box6980_7_gram8 : Tree 12 := .close 11 0x54989543953154315498548693849184648184316431
private theorem box6980_7_gram8_checked : box6980_7_gram8.checkToFrom row6980Orientation.signs (fun _ => false) box6980_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box6980_7_gram8_run (by decide +kernel)

def box6980_7_gram4 : Tree 12 := .split 7 0x8175518353715183537151835371 3 4 (67263995620296) box6980_7_gram5 box6980_7_gram8
private theorem box6980_7_gram4_checked : box6980_7_gram4.checkToFrom row6980Orientation.signs (fun _ => false) box6980_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box6980_7_gram4_run box6980_7_gram4_left_eq box6980_7_gram4_right_eq box6980_7_gram5_checked box6980_7_gram8_checked

def box6980_7_gram2 : Tree 12 := .split 0 0x0 3 5 (-126421540394122) box6980_7_gram3 box6980_7_gram4
private theorem box6980_7_gram2_checked : box6980_7_gram2.checkToFrom row6980Orientation.signs (fun _ => false) box6980_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box6980_7_gram2_run box6980_7_gram2_left_eq box6980_7_gram2_right_eq box6980_7_gram3_checked box6980_7_gram4_checked

private def box6980_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram1_right.bind (run row6980Orientation.signs 1 0x3041))).map Grid.toRows)
private def box6980_7_gram9_run0 : Option (Grid 12) := box6980_7_gram9_run0Rows.map Grid.ofRows
private theorem box6980_7_gram9_run0_eq : (box6980_7_gram1_right.bind (run row6980Orientation.signs 1 0x3041)) = box6980_7_gram9_run0 := by decide +kernel

private theorem box6980_7_gram9_run : box6980_7_gram1_right.bind (run row6980Orientation.signs 1 0x3041) = box6980_7_gram9_run0 :=
  box6980_7_gram9_run0_eq

def box6980_7_gram9 : Tree 12 := .close 1 0x3041
private theorem box6980_7_gram9_checked : box6980_7_gram9.checkToFrom row6980Orientation.signs (fun _ => false) box6980_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box6980_7_gram9_run (by decide +kernel)

def box6980_7_gram1 : Tree 12 := .split 0 0x0 3 4 (113381389767813) box6980_7_gram2 box6980_7_gram9
theorem box6980_7_gram1_checked : box6980_7_gram1.checkToFrom row6980Orientation.signs (fun _ => false) box6980_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box6980_7_gram1_run box6980_7_gram1_left_eq box6980_7_gram1_right_eq box6980_7_gram2_checked box6980_7_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
