module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14472 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14472_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14472Pattern row14472Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box14472_12_start : Option (Grid 12) := box14472_12_startRows.map Grid.ofRows
private theorem box14472_12_start_eq : (some (angleStart row14472Pattern row14472Cuts (209329421742506, 209698857649439))) = box14472_12_start := by decide +kernel

private def box14472_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_12_start.bind (run row14472Orientation.signs 4 0x2130321021303210))).map Grid.toRows)
private def box14472_12_gram0_run0 : Option (Grid 12) := box14472_12_gram0_run0Rows.map Grid.ofRows
private theorem box14472_12_gram0_run0_eq : (box14472_12_start.bind (run row14472Orientation.signs 4 0x2130321021303210)) = box14472_12_gram0_run0 := by decide +kernel

private theorem box14472_12_gram0_run : box14472_12_start.bind (run row14472Orientation.signs 4 0x2130321021303210) = box14472_12_gram0_run0 :=
  box14472_12_gram0_run0_eq

private def box14472_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_12_gram0_run0 0 0 3 4 (88463526795713) false).map Grid.toRows)
private def box14472_12_gram0_left : Option (Grid 12) := box14472_12_gram0_leftRows.map Grid.ofRows
private theorem box14472_12_gram0_left_eq : splitChild? row14472Orientation.signs box14472_12_gram0_run0 0 0 3 4 (88463526795713) false = box14472_12_gram0_left := by decide +kernel

private def box14472_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_12_gram0_run0 0 0 3 4 (88463526795713) true).map Grid.toRows)
private def box14472_12_gram0_right : Option (Grid 12) := box14472_12_gram0_rightRows.map Grid.ofRows
private theorem box14472_12_gram0_right_eq : splitChild? row14472Orientation.signs box14472_12_gram0_run0 0 0 3 4 (88463526795713) true = box14472_12_gram0_right := by decide +kernel

private def box14472_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_12_gram0_left.bind (run row14472Orientation.signs 22 0xa194a0948490b840421086a9b0977483a843a0439043804343814081b0418490b1978193914380434081a341))).map Grid.toRows)
private def box14472_12_gram1_run0 : Option (Grid 12) := box14472_12_gram1_run0Rows.map Grid.ofRows
private theorem box14472_12_gram1_run0_eq : (box14472_12_gram0_left.bind (run row14472Orientation.signs 22 0xa194a0948490b840421086a9b0977483a843a0439043804343814081b0418490b1978193914380434081a341)) = box14472_12_gram1_run0 := by decide +kernel

private theorem box14472_12_gram1_run : box14472_12_gram0_left.bind (run row14472Orientation.signs 22 0xa194a0948490b840421086a9b0977483a843a0439043804343814081b0418490b1978193914380434081a341) = box14472_12_gram1_run0 :=
  box14472_12_gram1_run0_eq

private def box14472_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_12_gram1_run0 0 0 7 9 (55194638474759) false).map Grid.toRows)
private def box14472_12_gram1_left : Option (Grid 12) := box14472_12_gram1_leftRows.map Grid.ofRows
private theorem box14472_12_gram1_left_eq : splitChild? row14472Orientation.signs box14472_12_gram1_run0 0 0 7 9 (55194638474759) false = box14472_12_gram1_left := by decide +kernel

private def box14472_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_12_gram1_run0 0 0 7 9 (55194638474759) true).map Grid.toRows)
private def box14472_12_gram1_right : Option (Grid 12) := box14472_12_gram1_rightRows.map Grid.ofRows
private theorem box14472_12_gram1_right_eq : splitChild? row14472Orientation.signs box14472_12_gram1_run0 0 0 7 9 (55194638474759) true = box14472_12_gram1_right := by decide +kernel

private def box14472_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_12_gram1_left.bind (run row14472Orientation.signs 14 0xa062a231213021a3607272a6a783a231a840324042b0b09787937093))).map Grid.toRows)
private def box14472_12_gram2_run0 : Option (Grid 12) := box14472_12_gram2_run0Rows.map Grid.ofRows
private theorem box14472_12_gram2_run0_eq : (box14472_12_gram1_left.bind (run row14472Orientation.signs 14 0xa062a231213021a3607272a6a783a231a840324042b0b09787937093)) = box14472_12_gram2_run0 := by decide +kernel

private theorem box14472_12_gram2_run : box14472_12_gram1_left.bind (run row14472Orientation.signs 14 0xa062a231213021a3607272a6a783a231a840324042b0b09787937093) = box14472_12_gram2_run0 :=
  box14472_12_gram2_run0_eq

def box14472_12_gram2 : Tree 12 := .close 14 0xa062a231213021a3607272a6a783a231a840324042b0b09787937093
private theorem box14472_12_gram2_checked : box14472_12_gram2.checkToFrom row14472Orientation.signs (fun _ => false) box14472_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box14472_12_gram2_run (by decide +kernel)

private def box14472_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_12_gram1_right.bind (run row14472Orientation.signs 12 0x94a696a4648064a996a46084648086b7b697608486748793))).map Grid.toRows)
private def box14472_12_gram3_run0 : Option (Grid 12) := box14472_12_gram3_run0Rows.map Grid.ofRows
private theorem box14472_12_gram3_run0_eq : (box14472_12_gram1_right.bind (run row14472Orientation.signs 12 0x94a696a4648064a996a46084648086b7b697608486748793)) = box14472_12_gram3_run0 := by decide +kernel

private theorem box14472_12_gram3_run : box14472_12_gram1_right.bind (run row14472Orientation.signs 12 0x94a696a4648064a996a46084648086b7b697608486748793) = box14472_12_gram3_run0 :=
  box14472_12_gram3_run0_eq

def box14472_12_gram3 : Tree 12 := .close 12 0x94a696a4648064a996a46084648086b7b697608486748793
private theorem box14472_12_gram3_checked : box14472_12_gram3.checkToFrom row14472Orientation.signs (fun _ => false) box14472_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box14472_12_gram3_run (by decide +kernel)

def box14472_12_gram1 : Tree 12 := .split 22 0xa194a0948490b840421086a9b0977483a843a0439043804343814081b0418490b1978193914380434081a341 7 9 (55194638474759) box14472_12_gram2 box14472_12_gram3
private theorem box14472_12_gram1_checked : box14472_12_gram1.checkToFrom row14472Orientation.signs (fun _ => false) box14472_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box14472_12_gram1_run box14472_12_gram1_left_eq box14472_12_gram1_right_eq box14472_12_gram2_checked box14472_12_gram3_checked

private def box14472_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_12_gram0_right.bind (run row14472Orientation.signs 19 0xb197819391434310408184908193914380434310403143104031431040314310403143104031))).map Grid.toRows)
private def box14472_12_gram4_run0 : Option (Grid 12) := box14472_12_gram4_run0Rows.map Grid.ofRows
private theorem box14472_12_gram4_run0_eq : (box14472_12_gram0_right.bind (run row14472Orientation.signs 19 0xb197819391434310408184908193914380434310403143104031431040314310403143104031)) = box14472_12_gram4_run0 := by decide +kernel

private theorem box14472_12_gram4_run : box14472_12_gram0_right.bind (run row14472Orientation.signs 19 0xb197819391434310408184908193914380434310403143104031431040314310403143104031) = box14472_12_gram4_run0 :=
  box14472_12_gram4_run0_eq

private def box14472_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_12_gram4_run0 0 0 7 9 (55194638474759) false).map Grid.toRows)
private def box14472_12_gram4_left : Option (Grid 12) := box14472_12_gram4_leftRows.map Grid.ofRows
private theorem box14472_12_gram4_left_eq : splitChild? row14472Orientation.signs box14472_12_gram4_run0 0 0 7 9 (55194638474759) false = box14472_12_gram4_left := by decide +kernel

private def box14472_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_12_gram4_run0 0 0 7 9 (55194638474759) true).map Grid.toRows)
private def box14472_12_gram4_right : Option (Grid 12) := box14472_12_gram4_rightRows.map Grid.ofRows
private theorem box14472_12_gram4_right_eq : splitChild? row14472Orientation.signs box14472_12_gram4_run0 0 0 7 9 (55194638474759) true = box14472_12_gram4_right := by decide +kernel

private def box14472_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_12_gram4_left.bind (run row14472Orientation.signs 32 0xa062a23121303210a194a09421a391436072a062408121304310321072a6a794a394a19421a38193748391434081a2318490324043104210a394a19480739143408142b084904310b097879381937093917380434081b041))).map Grid.toRows)
private def box14472_12_gram5_run0 : Option (Grid 12) := box14472_12_gram5_run0Rows.map Grid.ofRows
private theorem box14472_12_gram5_run0_eq : (box14472_12_gram4_left.bind (run row14472Orientation.signs 32 0xa062a23121303210a194a09421a391436072a062408121304310321072a6a794a394a19421a38193748391434081a2318490324043104210a394a19480739143408142b084904310b097879381937093917380434081b041)) = box14472_12_gram5_run0 := by decide +kernel

private def box14472_12_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_12_gram5_run0.bind (run row14472Orientation.signs 12 0xa062a23121303210a194a09421a391436072a06240812130))).map Grid.toRows)
private def box14472_12_gram5_run32 : Option (Grid 12) := box14472_12_gram5_run32Rows.map Grid.ofRows
private theorem box14472_12_gram5_run32_eq : (box14472_12_gram5_run0.bind (run row14472Orientation.signs 12 0xa062a23121303210a194a09421a391436072a06240812130)) = box14472_12_gram5_run32 := by decide +kernel

private theorem box14472_12_gram5_run : box14472_12_gram4_left.bind (run row14472Orientation.signs 44 0xa062a23121303210a194a09421a391436072a062408121304310321072a6a794a394a19421a38193748391434081a2318490324043104210a394a19480739143408142b084904310b097879381937093917380434081b041) = box14472_12_gram5_run32 :=
  run_from_eq row14472Orientation.signs 32 12 0xa062a23121303210a194a09421a391436072a062408121304310321072a6a794a394a19421a38193748391434081a2318490324043104210a394a19480739143408142b084904310b097879381937093917380434081b041 box14472_12_gram5_run0_eq (box14472_12_gram5_run32_eq)

def box14472_12_gram5 : Tree 12 := .close 44 0xa062a23121303210a194a09421a391436072a062408121304310321072a6a794a394a19421a38193748391434081a2318490324043104210a394a19480739143408142b084904310b097879381937093917380434081b041
private theorem box14472_12_gram5_checked : box14472_12_gram5.checkToFrom row14472Orientation.signs (fun _ => false) box14472_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box14472_12_gram5_run (by decide +kernel)

private def box14472_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_12_gram4_right.bind (run row14472Orientation.signs 32 0x864064a996a4608480434081867184906480618086a964a98697619796a46184608461a3a8436480431064a986b796a4408184906480b84086a986b7b897b697b0978793a843b04380434081b041))).map Grid.toRows)
private def box14472_12_gram6_run0 : Option (Grid 12) := box14472_12_gram6_run0Rows.map Grid.ofRows
private theorem box14472_12_gram6_run0_eq : (box14472_12_gram4_right.bind (run row14472Orientation.signs 32 0x864064a996a4608480434081867184906480618086a964a98697619796a46184608461a3a8436480431064a986b796a4408184906480b84086a986b7b897b697b0978793a843b04380434081b041)) = box14472_12_gram6_run0 := by decide +kernel

private def box14472_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_12_gram6_run0.bind (run row14472Orientation.signs 7 0x864064a996a46084804340818671))).map Grid.toRows)
private def box14472_12_gram6_run32 : Option (Grid 12) := box14472_12_gram6_run32Rows.map Grid.ofRows
private theorem box14472_12_gram6_run32_eq : (box14472_12_gram6_run0.bind (run row14472Orientation.signs 7 0x864064a996a46084804340818671)) = box14472_12_gram6_run32 := by decide +kernel

private theorem box14472_12_gram6_run : box14472_12_gram4_right.bind (run row14472Orientation.signs 39 0x864064a996a4608480434081867184906480618086a964a98697619796a46184608461a3a8436480431064a986b796a4408184906480b84086a986b7b897b697b0978793a843b04380434081b041) = box14472_12_gram6_run32 :=
  run_from_eq row14472Orientation.signs 32 7 0x864064a996a4608480434081867184906480618086a964a98697619796a46184608461a3a8436480431064a986b796a4408184906480b84086a986b7b897b697b0978793a843b04380434081b041 box14472_12_gram6_run0_eq (box14472_12_gram6_run32_eq)

def box14472_12_gram6 : Tree 12 := .close 39 0x864064a996a4608480434081867184906480618086a964a98697619796a46184608461a3a8436480431064a986b796a4408184906480b84086a986b7b897b697b0978793a843b04380434081b041
private theorem box14472_12_gram6_checked : box14472_12_gram6.checkToFrom row14472Orientation.signs (fun _ => false) box14472_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box14472_12_gram6_run (by decide +kernel)

def box14472_12_gram4 : Tree 12 := .split 19 0xb197819391434310408184908193914380434310403143104031431040314310403143104031 7 9 (55194638474759) box14472_12_gram5 box14472_12_gram6
private theorem box14472_12_gram4_checked : box14472_12_gram4.checkToFrom row14472Orientation.signs (fun _ => false) box14472_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box14472_12_gram4_run box14472_12_gram4_left_eq box14472_12_gram4_right_eq box14472_12_gram5_checked box14472_12_gram6_checked

def box14472_12_gram0 : Tree 12 := .split 4 0x2130321021303210 3 4 (88463526795713) box14472_12_gram1 box14472_12_gram4
private theorem box14472_12_gram0_checked : box14472_12_gram0.checkToFrom row14472Orientation.signs (fun _ => false) box14472_12_start = true :=
  Tree.checkToFrom_split_eq box14472_12_gram0_run box14472_12_gram0_left_eq box14472_12_gram0_right_eq box14472_12_gram1_checked box14472_12_gram4_checked

def box14472_12 : CoherenceTree 12 := .box box14472_12_gram0

theorem box14472_12_checked : box14472_12.withAngles row14472Pattern row14472Orientation.signs row14472Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14472Pattern) (s := row14472Orientation.signs) (cuts := row14472Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box14472_12_gram0)
    box14472_12_start_eq box14472_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
