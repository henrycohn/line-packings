module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10530 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10530_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10530Pattern row10530Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box10530_1_start : Option (Grid 12) := box10530_1_startRows.map Grid.ofRows
private theorem box10530_1_start_eq : (some (angleStart row10530Pattern row10530Cuts (205265626766245, 206004498580110))) = box10530_1_start := by decide +kernel

private def box10530_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_1_start.bind (run row10530Orientation.signs 1 0x6032))).map Grid.toRows)
private def box10530_1_gram0_run0 : Option (Grid 12) := box10530_1_gram0_run0Rows.map Grid.ofRows
private theorem box10530_1_gram0_run0_eq : (box10530_1_start.bind (run row10530Orientation.signs 1 0x6032)) = box10530_1_gram0_run0 := by decide +kernel

private theorem box10530_1_gram0_run : box10530_1_start.bind (run row10530Orientation.signs 1 0x6032) = box10530_1_gram0_run0 :=
  box10530_1_gram0_run0_eq

private def box10530_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_1_gram0_run0 0 0 3 9 (-111954719254010) false).map Grid.toRows)
private def box10530_1_gram0_left : Option (Grid 12) := box10530_1_gram0_leftRows.map Grid.ofRows
private theorem box10530_1_gram0_left_eq : splitChild? row10530Orientation.signs box10530_1_gram0_run0 0 0 3 9 (-111954719254010) false = box10530_1_gram0_left := by decide +kernel

private def box10530_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_1_gram0_run0 0 0 3 9 (-111954719254010) true).map Grid.toRows)
private def box10530_1_gram0_right : Option (Grid 12) := box10530_1_gram0_rightRows.map Grid.ofRows
private theorem box10530_1_gram0_right_eq : splitChild? row10530Orientation.signs box10530_1_gram0_run0 0 0 3 9 (-111954719254010) true = box10530_1_gram0_right := by decide +kernel

private def box10530_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_1_gram0_left.bind (run row10530Orientation.signs 1 0x6397))).map Grid.toRows)
private def box10530_1_gram1_run0 : Option (Grid 12) := box10530_1_gram1_run0Rows.map Grid.ofRows
private theorem box10530_1_gram1_run0_eq : (box10530_1_gram0_left.bind (run row10530Orientation.signs 1 0x6397)) = box10530_1_gram1_run0 := by decide +kernel

private theorem box10530_1_gram1_run : box10530_1_gram0_left.bind (run row10530Orientation.signs 1 0x6397) = box10530_1_gram1_run0 :=
  box10530_1_gram1_run0_eq

def box10530_1_gram1 : Tree 12 := .close 1 0x6397
private theorem box10530_1_gram1_checked : box10530_1_gram1.checkToFrom row10530Orientation.signs (fun _ => false) box10530_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box10530_1_gram1_run (by decide +kernel)

private def box10530_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_1_gram0_right.bind (run row10530Orientation.signs 20 0x40314310403143804310403143804310403143804310403143804310403143804310769340314380))).map Grid.toRows)
private def box10530_1_gram2_run0 : Option (Grid 12) := box10530_1_gram2_run0Rows.map Grid.ofRows
private theorem box10530_1_gram2_run0_eq : (box10530_1_gram0_right.bind (run row10530Orientation.signs 20 0x40314310403143804310403143804310403143804310403143804310403143804310769340314380)) = box10530_1_gram2_run0 := by decide +kernel

private theorem box10530_1_gram2_run : box10530_1_gram0_right.bind (run row10530Orientation.signs 20 0x40314310403143804310403143804310403143804310403143804310403143804310769340314380) = box10530_1_gram2_run0 :=
  box10530_1_gram2_run0_eq

private def box10530_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_1_gram2_run0 0 0 3 4 (93869632944587) false).map Grid.toRows)
private def box10530_1_gram2_left : Option (Grid 12) := box10530_1_gram2_leftRows.map Grid.ofRows
private theorem box10530_1_gram2_left_eq : splitChild? row10530Orientation.signs box10530_1_gram2_run0 0 0 3 4 (93869632944587) false = box10530_1_gram2_left := by decide +kernel

private def box10530_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_1_gram2_run0 0 0 3 4 (93869632944587) true).map Grid.toRows)
private def box10530_1_gram2_right : Option (Grid 12) := box10530_1_gram2_rightRows.map Grid.ofRows
private theorem box10530_1_gram2_right_eq : splitChild? row10530Orientation.signs box10530_1_gram2_run0 0 0 3 4 (93869632944587) true = box10530_1_gram2_right := by decide +kernel

private def box10530_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_1_gram2_left.bind (run row10530Orientation.signs 31 0x7064647360737463764376916470617076b863b8b376b6737063b6437643704360436032403164703260874043b8b3846184b37464838143704340314380))).map Grid.toRows)
private def box10530_1_gram3_run0 : Option (Grid 12) := box10530_1_gram3_run0Rows.map Grid.ofRows
private theorem box10530_1_gram3_run0_eq : (box10530_1_gram2_left.bind (run row10530Orientation.signs 31 0x7064647360737463764376916470617076b863b8b376b6737063b6437643704360436032403164703260874043b8b3846184b37464838143704340314380)) = box10530_1_gram3_run0 := by decide +kernel

private theorem box10530_1_gram3_run : box10530_1_gram2_left.bind (run row10530Orientation.signs 31 0x7064647360737463764376916470617076b863b8b376b6737063b6437643704360436032403164703260874043b8b3846184b37464838143704340314380) = box10530_1_gram3_run0 :=
  box10530_1_gram3_run0_eq

def box10530_1_gram3 : Tree 12 := .close 31 0x7064647360737463764376916470617076b863b8b376b6737063b6437643704360436032403164703260874043b8b3846184b37464838143704340314380
private theorem box10530_1_gram3_checked : box10530_1_gram3.checkToFrom row10530Orientation.signs (fun _ => false) box10530_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box10530_1_gram3_run (by decide +kernel)

private def box10530_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_1_gram2_right.bind (run row10530Orientation.signs 30 0x4076607470436032403164806470746032607640431076b88743b643804370436043603240316470326087404310b374704360434031431040314310))).map Grid.toRows)
private def box10530_1_gram4_run0 : Option (Grid 12) := box10530_1_gram4_run0Rows.map Grid.ofRows
private theorem box10530_1_gram4_run0_eq : (box10530_1_gram2_right.bind (run row10530Orientation.signs 30 0x4076607470436032403164806470746032607640431076b88743b643804370436043603240316470326087404310b374704360434031431040314310)) = box10530_1_gram4_run0 := by decide +kernel

private theorem box10530_1_gram4_run : box10530_1_gram2_right.bind (run row10530Orientation.signs 30 0x4076607470436032403164806470746032607640431076b88743b643804370436043603240316470326087404310b374704360434031431040314310) = box10530_1_gram4_run0 :=
  box10530_1_gram4_run0_eq

def box10530_1_gram4 : Tree 12 := .close 30 0x4076607470436032403164806470746032607640431076b88743b643804370436043603240316470326087404310b374704360434031431040314310
private theorem box10530_1_gram4_checked : box10530_1_gram4.checkToFrom row10530Orientation.signs (fun _ => false) box10530_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box10530_1_gram4_run (by decide +kernel)

def box10530_1_gram2 : Tree 12 := .split 20 0x40314310403143804310403143804310403143804310403143804310403143804310769340314380 3 4 (93869632944587) box10530_1_gram3 box10530_1_gram4
private theorem box10530_1_gram2_checked : box10530_1_gram2.checkToFrom row10530Orientation.signs (fun _ => false) box10530_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box10530_1_gram2_run box10530_1_gram2_left_eq box10530_1_gram2_right_eq box10530_1_gram3_checked box10530_1_gram4_checked

def box10530_1_gram0 : Tree 12 := .split 1 0x6032 3 9 (-111954719254010) box10530_1_gram1 box10530_1_gram2
private theorem box10530_1_gram0_checked : box10530_1_gram0.checkToFrom row10530Orientation.signs (fun _ => false) box10530_1_start = true :=
  Tree.checkToFrom_split_eq box10530_1_gram0_run box10530_1_gram0_left_eq box10530_1_gram0_right_eq box10530_1_gram1_checked box10530_1_gram2_checked

def box10530_1 : CoherenceTree 12 := .box box10530_1_gram0

theorem box10530_1_checked : box10530_1.withAngles row10530Pattern row10530Orientation.signs row10530Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10530Pattern) (s := row10530Orientation.signs) (cuts := row10530Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box10530_1_gram0)
    box10530_1_start_eq box10530_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
