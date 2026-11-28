module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10661Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10661Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10661 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10661_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10661Pattern row10661Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box10661_7_start : Option (Grid 12) := box10661_7_startRows.map Grid.ofRows
private theorem box10661_7_start_eq : (some (angleStart row10661Pattern row10661Cuts (207482242207841, 207851678114774))) = box10661_7_start := by decide +kernel

private def box10661_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_7_start.bind (run row10661Orientation.signs 1 0x9063))).map Grid.toRows)
private def box10661_7_gram0_run0 : Option (Grid 12) := box10661_7_gram0_run0Rows.map Grid.ofRows
private theorem box10661_7_gram0_run0_eq : (box10661_7_start.bind (run row10661Orientation.signs 1 0x9063)) = box10661_7_gram0_run0 := by decide +kernel

private theorem box10661_7_gram0_run : box10661_7_start.bind (run row10661Orientation.signs 1 0x9063) = box10661_7_gram0_run0 :=
  box10661_7_gram0_run0_eq

private def box10661_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_7_gram0_run0 0 0 3 9 (-116128698489512) false).map Grid.toRows)
private def box10661_7_gram0_left : Option (Grid 12) := box10661_7_gram0_leftRows.map Grid.ofRows
private theorem box10661_7_gram0_left_eq : splitChild? row10661Orientation.signs box10661_7_gram0_run0 0 0 3 9 (-116128698489512) false = box10661_7_gram0_left := by decide +kernel

private def box10661_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_7_gram0_run0 0 0 3 9 (-116128698489512) true).map Grid.toRows)
private def box10661_7_gram0_right : Option (Grid 12) := box10661_7_gram0_rightRows.map Grid.ofRows
private theorem box10661_7_gram0_right_eq : splitChild? row10661Orientation.signs box10661_7_gram0_run0 0 0 3 9 (-116128698489512) true = box10661_7_gram0_right := by decide +kernel

private def box10661_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_7_gram0_left.bind (run row10661Orientation.signs 1 0x6397))).map Grid.toRows)
private def box10661_7_gram1_run0 : Option (Grid 12) := box10661_7_gram1_run0Rows.map Grid.ofRows
private theorem box10661_7_gram1_run0_eq : (box10661_7_gram0_left.bind (run row10661Orientation.signs 1 0x6397)) = box10661_7_gram1_run0 := by decide +kernel

private theorem box10661_7_gram1_run : box10661_7_gram0_left.bind (run row10661Orientation.signs 1 0x6397) = box10661_7_gram1_run0 :=
  box10661_7_gram1_run0_eq

def box10661_7_gram1 : Tree 12 := .close 1 0x6397
private theorem box10661_7_gram1_checked : box10661_7_gram1.checkToFrom row10661Orientation.signs (fun _ => false) box10661_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box10661_7_gram1_run (by decide +kernel)

private def box10661_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_7_gram0_right.bind (run row10661Orientation.signs 14 0x40314380431040314380431040314380431040314380431040317693))).map Grid.toRows)
private def box10661_7_gram2_run0 : Option (Grid 12) := box10661_7_gram2_run0Rows.map Grid.ofRows
private theorem box10661_7_gram2_run0_eq : (box10661_7_gram0_right.bind (run row10661Orientation.signs 14 0x40314380431040314380431040314380431040314380431040317693)) = box10661_7_gram2_run0 := by decide +kernel

private theorem box10661_7_gram2_run : box10661_7_gram0_right.bind (run row10661Orientation.signs 14 0x40314380431040314380431040314380431040314380431040317693) = box10661_7_gram2_run0 :=
  box10661_7_gram2_run0_eq

private def box10661_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_7_gram2_run0 0 0 3 4 (96372400788563) false).map Grid.toRows)
private def box10661_7_gram2_left : Option (Grid 12) := box10661_7_gram2_leftRows.map Grid.ofRows
private theorem box10661_7_gram2_left_eq : splitChild? row10661Orientation.signs box10661_7_gram2_run0 0 0 3 4 (96372400788563) false = box10661_7_gram2_left := by decide +kernel

private def box10661_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_7_gram2_run0 0 0 3 4 (96372400788563) true).map Grid.toRows)
private def box10661_7_gram2_right : Option (Grid 12) := box10661_7_gram2_rightRows.map Grid.ofRows
private theorem box10661_7_gram2_right_eq : splitChild? row10661Orientation.signs box10661_7_gram2_run0 0 0 3 4 (96372400788563) true = box10661_7_gram2_right := by decide +kernel

private def box10661_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_7_gram2_left.bind (run row10661Orientation.signs 5 0x43808143403143804031))).map Grid.toRows)
private def box10661_7_gram3_run0 : Option (Grid 12) := box10661_7_gram3_run0Rows.map Grid.ofRows
private theorem box10661_7_gram3_run0_eq : (box10661_7_gram2_left.bind (run row10661Orientation.signs 5 0x43808143403143804031)) = box10661_7_gram3_run0 := by decide +kernel

private theorem box10661_7_gram3_run : box10661_7_gram2_left.bind (run row10661Orientation.signs 5 0x43808143403143804031) = box10661_7_gram3_run0 :=
  box10661_7_gram3_run0_eq

private def box10661_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_7_gram3_run0 0 0 3 9 (-70267208676881) false).map Grid.toRows)
private def box10661_7_gram3_left : Option (Grid 12) := box10661_7_gram3_leftRows.map Grid.ofRows
private theorem box10661_7_gram3_left_eq : splitChild? row10661Orientation.signs box10661_7_gram3_run0 0 0 3 9 (-70267208676881) false = box10661_7_gram3_left := by decide +kernel

private def box10661_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_7_gram3_run0 0 0 3 9 (-70267208676881) true).map Grid.toRows)
private def box10661_7_gram3_right : Option (Grid 12) := box10661_7_gram3_rightRows.map Grid.ofRows
private theorem box10661_7_gram3_right_eq : splitChild? row10661Orientation.signs box10661_7_gram3_run0 0 0 3 9 (-70267208676881) true = box10661_7_gram3_right := by decide +kernel

private def box10661_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_7_gram3_left.bind (run row10661Orientation.signs 18 0x63977643639764a376436397764364a3a397a7967691618464a3a397a796a39676936193))).map Grid.toRows)
private def box10661_7_gram4_run0 : Option (Grid 12) := box10661_7_gram4_run0Rows.map Grid.ofRows
private theorem box10661_7_gram4_run0_eq : (box10661_7_gram3_left.bind (run row10661Orientation.signs 18 0x63977643639764a376436397764364a3a397a7967691618464a3a397a796a39676936193)) = box10661_7_gram4_run0 := by decide +kernel

private theorem box10661_7_gram4_run : box10661_7_gram3_left.bind (run row10661Orientation.signs 18 0x63977643639764a376436397764364a3a397a7967691618464a3a397a796a39676936193) = box10661_7_gram4_run0 :=
  box10661_7_gram4_run0_eq

def box10661_7_gram4 : Tree 12 := .close 18 0x63977643639764a376436397764364a3a397a7967691618464a3a397a796a39676936193
private theorem box10661_7_gram4_checked : box10661_7_gram4.checkToFrom row10661Orientation.signs (fun _ => false) box10661_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box10661_7_gram4_run (by decide +kernel)

private def box10661_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_7_gram3_right.bind (run row10661Orientation.signs 6 0x409390737043407370939031))).map Grid.toRows)
private def box10661_7_gram5_run0 : Option (Grid 12) := box10661_7_gram5_run0Rows.map Grid.ofRows
private theorem box10661_7_gram5_run0_eq : (box10661_7_gram3_right.bind (run row10661Orientation.signs 6 0x409390737043407370939031)) = box10661_7_gram5_run0 := by decide +kernel

private theorem box10661_7_gram5_run : box10661_7_gram3_right.bind (run row10661Orientation.signs 6 0x409390737043407370939031) = box10661_7_gram5_run0 :=
  box10661_7_gram5_run0_eq

def box10661_7_gram5 : Tree 12 := .close 6 0x409390737043407370939031
private theorem box10661_7_gram5_checked : box10661_7_gram5.checkToFrom row10661Orientation.signs (fun _ => false) box10661_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box10661_7_gram5_run (by decide +kernel)

def box10661_7_gram3 : Tree 12 := .split 5 0x43808143403143804031 3 9 (-70267208676881) box10661_7_gram4 box10661_7_gram5
private theorem box10661_7_gram3_checked : box10661_7_gram3.checkToFrom row10661Orientation.signs (fun _ => false) box10661_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box10661_7_gram3_run box10661_7_gram3_left_eq box10661_7_gram3_right_eq box10661_7_gram4_checked box10661_7_gram5_checked

private def box10661_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_7_gram2_right.bind (run row10661Orientation.signs 32 0xa7b5a79474607640a5407540a5b7a796a076607464737043506260327691a041403161703260754065404310a1986487768461846084508498747183874365438143804370436032403164703260874043107043604360324031326043106084649340314310))).map Grid.toRows)
private def box10661_7_gram6_run0 : Option (Grid 12) := box10661_7_gram6_run0Rows.map Grid.ofRows
private theorem box10661_7_gram6_run0_eq : (box10661_7_gram2_right.bind (run row10661Orientation.signs 32 0xa7b5a79474607640a5407540a5b7a796a076607464737043506260327691a041403161703260754065404310a1986487768461846084508498747183874365438143804370436032403164703260874043107043604360324031326043106084649340314310)) = box10661_7_gram6_run0 := by decide +kernel

private def box10661_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_7_gram6_run0.bind (run row10661Orientation.signs 19 0xa7b5a79474607640a5407540a5b7a796a076607464737043506260327691a041403161703260))).map Grid.toRows)
private def box10661_7_gram6_run32 : Option (Grid 12) := box10661_7_gram6_run32Rows.map Grid.ofRows
private theorem box10661_7_gram6_run32_eq : (box10661_7_gram6_run0.bind (run row10661Orientation.signs 19 0xa7b5a79474607640a5407540a5b7a796a076607464737043506260327691a041403161703260)) = box10661_7_gram6_run32 := by decide +kernel

private theorem box10661_7_gram6_run : box10661_7_gram2_right.bind (run row10661Orientation.signs 51 0xa7b5a79474607640a5407540a5b7a796a076607464737043506260327691a041403161703260754065404310a1986487768461846084508498747183874365438143804370436032403164703260874043107043604360324031326043106084649340314310) = box10661_7_gram6_run32 :=
  run_from_eq row10661Orientation.signs 32 19 0xa7b5a79474607640a5407540a5b7a796a076607464737043506260327691a041403161703260754065404310a1986487768461846084508498747183874365438143804370436032403164703260874043107043604360324031326043106084649340314310 box10661_7_gram6_run0_eq (box10661_7_gram6_run32_eq)

def box10661_7_gram6 : Tree 12 := .close 51 0xa7b5a79474607640a5407540a5b7a796a076607464737043506260327691a041403161703260754065404310a1986487768461846084508498747183874365438143804370436032403164703260874043107043604360324031326043106084649340314310
private theorem box10661_7_gram6_checked : box10661_7_gram6.checkToFrom row10661Orientation.signs (fun _ => false) box10661_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box10661_7_gram6_run (by decide +kernel)

def box10661_7_gram2 : Tree 12 := .split 14 0x40314380431040314380431040314380431040314380431040317693 3 4 (96372400788563) box10661_7_gram3 box10661_7_gram6
private theorem box10661_7_gram2_checked : box10661_7_gram2.checkToFrom row10661Orientation.signs (fun _ => false) box10661_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box10661_7_gram2_run box10661_7_gram2_left_eq box10661_7_gram2_right_eq box10661_7_gram3_checked box10661_7_gram6_checked

def box10661_7_gram0 : Tree 12 := .split 1 0x9063 3 9 (-116128698489512) box10661_7_gram1 box10661_7_gram2
private theorem box10661_7_gram0_checked : box10661_7_gram0.checkToFrom row10661Orientation.signs (fun _ => false) box10661_7_start = true :=
  Tree.checkToFrom_split_eq box10661_7_gram0_run box10661_7_gram0_left_eq box10661_7_gram0_right_eq box10661_7_gram1_checked box10661_7_gram2_checked

def box10661_7 : CoherenceTree 12 := .box box10661_7_gram0

theorem box10661_7_checked : box10661_7.withAngles row10661Pattern row10661Orientation.signs row10661Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10661Pattern) (s := row10661Orientation.signs) (cuts := row10661Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box10661_7_gram0)
    box10661_7_start_eq box10661_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
