module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26394Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26394Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26394 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26394_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26394Pattern row26394Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box26394_0_start : Option (Grid 12) := box26394_0_startRows.map Grid.ofRows
private theorem box26394_0_start_eq : (some (angleStart row26394Pattern row26394Cuts (203787883138514, 205265626766245))) = box26394_0_start := by decide +kernel

private def box26394_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_0_start.bind (run row26394Orientation.signs 13 0x8073715370433210a39873987395b16595a38493904352612160))).map Grid.toRows)
private def box26394_0_gram0_run0 : Option (Grid 12) := box26394_0_gram0_run0Rows.map Grid.ofRows
private theorem box26394_0_gram0_run0_eq : (box26394_0_start.bind (run row26394Orientation.signs 13 0x8073715370433210a39873987395b16595a38493904352612160)) = box26394_0_gram0_run0 := by decide +kernel

private theorem box26394_0_gram0_run : box26394_0_start.bind (run row26394Orientation.signs 13 0x8073715370433210a39873987395b16595a38493904352612160) = box26394_0_gram0_run0 :=
  box26394_0_gram0_run0_eq

private def box26394_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_0_gram0_run0 0 0 4 8 (102099521458283) false).map Grid.toRows)
private def box26394_0_gram0_left : Option (Grid 12) := box26394_0_gram0_leftRows.map Grid.ofRows
private theorem box26394_0_gram0_left_eq : splitChild? row26394Orientation.signs box26394_0_gram0_run0 0 0 4 8 (102099521458283) false = box26394_0_gram0_left := by decide +kernel

private def box26394_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_0_gram0_run0 0 0 4 8 (102099521458283) true).map Grid.toRows)
private def box26394_0_gram0_right : Option (Grid 12) := box26394_0_gram0_rightRows.map Grid.ofRows
private theorem box26394_0_gram0_right_eq : splitChild? row26394Orientation.signs box26394_0_gram0_run0 0 0 4 8 (102099521458283) true = box26394_0_gram0_right := by decide +kernel

private def box26394_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_0_gram0_left.bind (run row26394Orientation.signs 14 0x3120329821988297918492a3827332a09140a098a087908470838043))).map Grid.toRows)
private def box26394_0_gram1_run0 : Option (Grid 12) := box26394_0_gram1_run0Rows.map Grid.ofRows
private theorem box26394_0_gram1_run0_eq : (box26394_0_gram0_left.bind (run row26394Orientation.signs 14 0x3120329821988297918492a3827332a09140a098a087908470838043)) = box26394_0_gram1_run0 := by decide +kernel

private theorem box26394_0_gram1_run : box26394_0_gram0_left.bind (run row26394Orientation.signs 14 0x3120329821988297918492a3827332a09140a098a087908470838043) = box26394_0_gram1_run0 :=
  box26394_0_gram1_run0_eq

def box26394_0_gram1 : Tree 12 := .close 14 0x3120329821988297918492a3827332a09140a098a087908470838043
private theorem box26394_0_gram1_checked : box26394_0_gram1.checkToFrom row26394Orientation.signs (fun _ => false) box26394_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box26394_0_gram1_run (by decide +kernel)

private theorem box26394_0_gram2_run : box26394_0_gram0_right.bind (run row26394Orientation.signs 0 0x0) = box26394_0_gram0_right :=
  run_from_zero row26394Orientation.signs 0 box26394_0_gram0_right

private def box26394_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_0_gram0_right 0 0 4 8 (143907239877681) false).map Grid.toRows)
private def box26394_0_gram2_left : Option (Grid 12) := box26394_0_gram2_leftRows.map Grid.ofRows
private theorem box26394_0_gram2_left_eq : splitChild? row26394Orientation.signs box26394_0_gram0_right 0 0 4 8 (143907239877681) false = box26394_0_gram2_left := by decide +kernel

private def box26394_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_0_gram0_right 0 0 4 8 (143907239877681) true).map Grid.toRows)
private def box26394_0_gram2_right : Option (Grid 12) := box26394_0_gram2_rightRows.map Grid.ofRows
private theorem box26394_0_gram2_right_eq : splitChild? row26394Orientation.signs box26394_0_gram0_right 0 0 4 8 (143907239877681) true = box26394_0_gram2_right := by decide +kernel

private def box26394_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_0_gram2_left.bind (run row26394Orientation.signs 23 0xa3525231213032103298a297829752979287928182612180829792a38230321086b121808230b175718481438043))).map Grid.toRows)
private def box26394_0_gram3_run0 : Option (Grid 12) := box26394_0_gram3_run0Rows.map Grid.ofRows
private theorem box26394_0_gram3_run0_eq : (box26394_0_gram2_left.bind (run row26394Orientation.signs 23 0xa3525231213032103298a297829752979287928182612180829792a38230321086b121808230b175718481438043)) = box26394_0_gram3_run0 := by decide +kernel

private theorem box26394_0_gram3_run : box26394_0_gram2_left.bind (run row26394Orientation.signs 23 0xa3525231213032103298a297829752979287928182612180829792a38230321086b121808230b175718481438043) = box26394_0_gram3_run0 :=
  box26394_0_gram3_run0_eq

def box26394_0_gram3 : Tree 12 := .close 23 0xa3525231213032103298a297829752979287928182612180829792a38230321086b121808230b175718481438043
private theorem box26394_0_gram3_checked : box26394_0_gram3.checkToFrom row26394Orientation.signs (fun _ => false) box26394_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box26394_0_gram3_run (by decide +kernel)

private def box26394_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_0_gram2_right.bind (run row26394Orientation.signs 19 0xa074a05454a3706276b15471a4987198a09884a7b17560949184718490849674748381438043))).map Grid.toRows)
private def box26394_0_gram4_run0 : Option (Grid 12) := box26394_0_gram4_run0Rows.map Grid.ofRows
private theorem box26394_0_gram4_run0_eq : (box26394_0_gram2_right.bind (run row26394Orientation.signs 19 0xa074a05454a3706276b15471a4987198a09884a7b17560949184718490849674748381438043)) = box26394_0_gram4_run0 := by decide +kernel

private theorem box26394_0_gram4_run : box26394_0_gram2_right.bind (run row26394Orientation.signs 19 0xa074a05454a3706276b15471a4987198a09884a7b17560949184718490849674748381438043) = box26394_0_gram4_run0 :=
  box26394_0_gram4_run0_eq

def box26394_0_gram4 : Tree 12 := .close 19 0xa074a05454a3706276b15471a4987198a09884a7b17560949184718490849674748381438043
private theorem box26394_0_gram4_checked : box26394_0_gram4.checkToFrom row26394Orientation.signs (fun _ => false) box26394_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box26394_0_gram4_run (by decide +kernel)

def box26394_0_gram2 : Tree 12 := .split 0 0x0 4 8 (143907239877681) box26394_0_gram3 box26394_0_gram4
private theorem box26394_0_gram2_checked : box26394_0_gram2.checkToFrom row26394Orientation.signs (fun _ => false) box26394_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box26394_0_gram2_run box26394_0_gram2_left_eq box26394_0_gram2_right_eq box26394_0_gram3_checked box26394_0_gram4_checked

def box26394_0_gram0 : Tree 12 := .split 13 0x8073715370433210a39873987395b16595a38493904352612160 4 8 (102099521458283) box26394_0_gram1 box26394_0_gram2
private theorem box26394_0_gram0_checked : box26394_0_gram0.checkToFrom row26394Orientation.signs (fun _ => false) box26394_0_start = true :=
  Tree.checkToFrom_split_eq box26394_0_gram0_run box26394_0_gram0_left_eq box26394_0_gram0_right_eq box26394_0_gram1_checked box26394_0_gram2_checked

def box26394_0 : CoherenceTree 12 := .box box26394_0_gram0

theorem box26394_0_checked : box26394_0.withAngles row26394Pattern row26394Orientation.signs row26394Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26394Pattern) (s := row26394Orientation.signs) (cuts := row26394Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box26394_0_gram0)
    box26394_0_start_eq box26394_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
