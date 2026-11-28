module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14472 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14472_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14472Pattern row14472Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box14472_11_start : Option (Grid 12) := box14472_11_startRows.map Grid.ofRows
private theorem box14472_11_start_eq : (some (angleStart row14472Pattern row14472Cuts (208959985835573, 209329421742506))) = box14472_11_start := by decide +kernel

private def box14472_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_11_start.bind (run row14472Orientation.signs 18 0x40818490213032108043213043103210408184904081849021303210a093867343814081))).map Grid.toRows)
private def box14472_11_gram0_run0 : Option (Grid 12) := box14472_11_gram0_run0Rows.map Grid.ofRows
private theorem box14472_11_gram0_run0_eq : (box14472_11_start.bind (run row14472Orientation.signs 18 0x40818490213032108043213043103210408184904081849021303210a093867343814081)) = box14472_11_gram0_run0 := by decide +kernel

private theorem box14472_11_gram0_run : box14472_11_start.bind (run row14472Orientation.signs 18 0x40818490213032108043213043103210408184904081849021303210a093867343814081) = box14472_11_gram0_run0 :=
  box14472_11_gram0_run0_eq

private def box14472_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_11_gram0_run0 0 0 3 4 (87426523054663) false).map Grid.toRows)
private def box14472_11_gram0_left : Option (Grid 12) := box14472_11_gram0_leftRows.map Grid.ofRows
private theorem box14472_11_gram0_left_eq : splitChild? row14472Orientation.signs box14472_11_gram0_run0 0 0 3 4 (87426523054663) false = box14472_11_gram0_left := by decide +kernel

private def box14472_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_11_gram0_run0 0 0 3 4 (87426523054663) true).map Grid.toRows)
private def box14472_11_gram0_right : Option (Grid 12) := box14472_11_gram0_rightRows.map Grid.ofRows
private theorem box14472_11_gram0_right_eq : splitChild? row14472Orientation.signs box14472_11_gram0_run0 0 0 3 4 (87426523054663) true = box14472_11_gram0_right := by decide +kernel

private def box14472_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_11_gram0_left.bind (run row14472Orientation.signs 24 0x40818490b840a8404210b097a194a094608481939043804343814081b041849086a9b197a8439143814390438043a341))).map Grid.toRows)
private def box14472_11_gram1_run0 : Option (Grid 12) := box14472_11_gram1_run0Rows.map Grid.ofRows
private theorem box14472_11_gram1_run0_eq : (box14472_11_gram0_left.bind (run row14472Orientation.signs 24 0x40818490b840a8404210b097a194a094608481939043804343814081b041849086a9b197a8439143814390438043a341)) = box14472_11_gram1_run0 := by decide +kernel

private theorem box14472_11_gram1_run : box14472_11_gram0_left.bind (run row14472Orientation.signs 24 0x40818490b840a8404210b097a194a094608481939043804343814081b041849086a9b197a8439143814390438043a341) = box14472_11_gram1_run0 :=
  box14472_11_gram1_run0_eq

private def box14472_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_11_gram1_run0 0 0 7 9 (54180415783051) false).map Grid.toRows)
private def box14472_11_gram1_left : Option (Grid 12) := box14472_11_gram1_leftRows.map Grid.ofRows
private theorem box14472_11_gram1_left_eq : splitChild? row14472Orientation.signs box14472_11_gram1_run0 0 0 7 9 (54180415783051) false = box14472_11_gram1_left := by decide +kernel

private def box14472_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_11_gram1_run0 0 0 7 9 (54180415783051) true).map Grid.toRows)
private def box14472_11_gram1_right : Option (Grid 12) := box14472_11_gram1_rightRows.map Grid.ofRows
private theorem box14472_11_gram1_right_eq : splitChild? row14472Orientation.signs box14472_11_gram1_run0 0 0 7 9 (54180415783051) true = box14472_11_gram1_right := by decide +kernel

private def box14472_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_11_gram1_left.bind (run row14472Orientation.signs 11 0x40a990a4a062a2312130321021a3324042b0b0977093))).map Grid.toRows)
private def box14472_11_gram2_run0 : Option (Grid 12) := box14472_11_gram2_run0Rows.map Grid.ofRows
private theorem box14472_11_gram2_run0_eq : (box14472_11_gram1_left.bind (run row14472Orientation.signs 11 0x40a990a4a062a2312130321021a3324042b0b0977093)) = box14472_11_gram2_run0 := by decide +kernel

private theorem box14472_11_gram2_run : box14472_11_gram1_left.bind (run row14472Orientation.signs 11 0x40a990a4a062a2312130321021a3324042b0b0977093) = box14472_11_gram2_run0 :=
  box14472_11_gram2_run0_eq

def box14472_11_gram2 : Tree 12 := .close 11 0x40a990a4a062a2312130321021a3324042b0b0977093
private theorem box14472_11_gram2_checked : box14472_11_gram2.checkToFrom row14472Orientation.signs (fun _ => false) box14472_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box14472_11_gram2_run (by decide +kernel)

private def box14472_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_11_gram1_right.bind (run row14472Orientation.signs 13 0x709696a460a4648064a996a486a460847083648086b7b6978793))).map Grid.toRows)
private def box14472_11_gram3_run0 : Option (Grid 12) := box14472_11_gram3_run0Rows.map Grid.ofRows
private theorem box14472_11_gram3_run0_eq : (box14472_11_gram1_right.bind (run row14472Orientation.signs 13 0x709696a460a4648064a996a486a460847083648086b7b6978793)) = box14472_11_gram3_run0 := by decide +kernel

private theorem box14472_11_gram3_run : box14472_11_gram1_right.bind (run row14472Orientation.signs 13 0x709696a460a4648064a996a486a460847083648086b7b6978793) = box14472_11_gram3_run0 :=
  box14472_11_gram3_run0_eq

def box14472_11_gram3 : Tree 12 := .close 13 0x709696a460a4648064a996a486a460847083648086b7b6978793
private theorem box14472_11_gram3_checked : box14472_11_gram3.checkToFrom row14472Orientation.signs (fun _ => false) box14472_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box14472_11_gram3_run (by decide +kernel)

def box14472_11_gram1 : Tree 12 := .split 24 0x40818490b840a8404210b097a194a094608481939043804343814081b041849086a9b197a8439143814390438043a341 7 9 (54180415783051) box14472_11_gram2 box14472_11_gram3
private theorem box14472_11_gram1_checked : box14472_11_gram1.checkToFrom row14472Orientation.signs (fun _ => false) box14472_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box14472_11_gram1_run box14472_11_gram1_left_eq box14472_11_gram1_right_eq box14472_11_gram2_checked box14472_11_gram3_checked

private def box14472_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_11_gram0_right.bind (run row14472Orientation.signs 32 0x86a98193a8439143b043804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143804340314310b097b04140314310b197914340314310))).map Grid.toRows)
private def box14472_11_gram4_run0 : Option (Grid 12) := box14472_11_gram4_run0Rows.map Grid.ofRows
private theorem box14472_11_gram4_run0_eq : (box14472_11_gram0_right.bind (run row14472Orientation.signs 32 0x86a98193a8439143b043804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143804340314310b097b04140314310b197914340314310)) = box14472_11_gram4_run0 := by decide +kernel

private def box14472_11_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_11_gram4_run0.bind (run row14472Orientation.signs 32 0x86a98193a8439143b043804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143804340818490))).map Grid.toRows)
private def box14472_11_gram4_run32 : Option (Grid 12) := box14472_11_gram4_run32Rows.map Grid.ofRows
private theorem box14472_11_gram4_run32_eq : (box14472_11_gram4_run0.bind (run row14472Orientation.signs 32 0x86a98193a8439143b043804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143804340818490)) = box14472_11_gram4_run32 := by decide +kernel

private theorem box14472_11_gram4_run : box14472_11_gram0_right.bind (run row14472Orientation.signs 64 0x86a98193a8439143b043804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143804340314310b097b04140314310b197914340314310) = box14472_11_gram4_run32 :=
  run_from_eq row14472Orientation.signs 32 32 0x86a98193a8439143b043804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143804340314310b097b04140314310b197914340314310 box14472_11_gram4_run0_eq (box14472_11_gram4_run32_eq)

private def box14472_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_11_gram4_run32 0 0 7 9 (54180415783051) false).map Grid.toRows)
private def box14472_11_gram4_left : Option (Grid 12) := box14472_11_gram4_leftRows.map Grid.ofRows
private theorem box14472_11_gram4_left_eq : splitChild? row14472Orientation.signs box14472_11_gram4_run32 0 0 7 9 (54180415783051) false = box14472_11_gram4_left := by decide +kernel

private def box14472_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_11_gram4_run32 0 0 7 9 (54180415783051) true).map Grid.toRows)
private def box14472_11_gram4_right : Option (Grid 12) := box14472_11_gram4_rightRows.map Grid.ofRows
private theorem box14472_11_gram4_right_eq : splitChild? row14472Orientation.signs box14472_11_gram4_run32 0 0 7 9 (54180415783051) true = box14472_11_gram4_right := by decide +kernel

private def box14472_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_11_gram4_left.bind (run row14472Orientation.signs 21 0xa062a23121303210a09421a36072321072a621a3a783a843a23132404210a394a19442b0b09787937093))).map Grid.toRows)
private def box14472_11_gram5_run0 : Option (Grid 12) := box14472_11_gram5_run0Rows.map Grid.ofRows
private theorem box14472_11_gram5_run0_eq : (box14472_11_gram4_left.bind (run row14472Orientation.signs 21 0xa062a23121303210a09421a36072321072a621a3a783a843a23132404210a394a19442b0b09787937093)) = box14472_11_gram5_run0 := by decide +kernel

private theorem box14472_11_gram5_run : box14472_11_gram4_left.bind (run row14472Orientation.signs 21 0xa062a23121303210a09421a36072321072a621a3a783a843a23132404210a394a19442b0b09787937093) = box14472_11_gram5_run0 :=
  box14472_11_gram5_run0_eq

def box14472_11_gram5 : Tree 12 := .close 21 0xa062a23121303210a09421a36072321072a621a3a783a843a23132404210a394a19442b0b09787937093
private theorem box14472_11_gram5_checked : box14472_11_gram5.checkToFrom row14472Orientation.signs (fun _ => false) box14472_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box14472_11_gram5_run (by decide +kernel)

private def box14472_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_11_gram4_right.bind (run row14472Orientation.signs 32 0x907696a460a470a3a06264818671a761a231869061803240421086a964a986976197609742a696a4a0946184608461a38193a783a84391438043a2316480431086a964a986b796a4a394a1946084a8438043408184906480b840431086a986b7b697b097608486748793749381937483a8439143804340818490b8404310))).map Grid.toRows)
private def box14472_11_gram6_run0 : Option (Grid 12) := box14472_11_gram6_run0Rows.map Grid.ofRows
private theorem box14472_11_gram6_run0_eq : (box14472_11_gram4_right.bind (run row14472Orientation.signs 32 0x907696a460a470a3a06264818671a761a231869061803240421086a964a986976197609742a696a4a0946184608461a38193a783a84391438043a2316480431086a964a986b796a4a394a1946084a8438043408184906480b840431086a986b7b697b097608486748793749381937483a8439143804340818490b8404310)) = box14472_11_gram6_run0 := by decide +kernel

private def box14472_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_11_gram6_run0.bind (run row14472Orientation.signs 31 0x907696a460a470a3a06264818671a761a231869061803240421086a964a986976197609742a696a4a0946184608461a38193a783a84391438043a2316480))).map Grid.toRows)
private def box14472_11_gram6_run32 : Option (Grid 12) := box14472_11_gram6_run32Rows.map Grid.ofRows
private theorem box14472_11_gram6_run32_eq : (box14472_11_gram6_run0.bind (run row14472Orientation.signs 31 0x907696a460a470a3a06264818671a761a231869061803240421086a964a986976197609742a696a4a0946184608461a38193a783a84391438043a2316480)) = box14472_11_gram6_run32 := by decide +kernel

private theorem box14472_11_gram6_run : box14472_11_gram4_right.bind (run row14472Orientation.signs 63 0x907696a460a470a3a06264818671a761a231869061803240421086a964a986976197609742a696a4a0946184608461a38193a783a84391438043a2316480431086a964a986b796a4a394a1946084a8438043408184906480b840431086a986b7b697b097608486748793749381937483a8439143804340818490b8404310) = box14472_11_gram6_run32 :=
  run_from_eq row14472Orientation.signs 32 31 0x907696a460a470a3a06264818671a761a231869061803240421086a964a986976197609742a696a4a0946184608461a38193a783a84391438043a2316480431086a964a986b796a4a394a1946084a8438043408184906480b840431086a986b7b697b097608486748793749381937483a8439143804340818490b8404310 box14472_11_gram6_run0_eq (box14472_11_gram6_run32_eq)

def box14472_11_gram6 : Tree 12 := .close 63 0x907696a460a470a3a06264818671a761a231869061803240421086a964a986976197609742a696a4a0946184608461a38193a783a84391438043a2316480431086a964a986b796a4a394a1946084a8438043408184906480b840431086a986b7b697b097608486748793749381937483a8439143804340818490b8404310
private theorem box14472_11_gram6_checked : box14472_11_gram6.checkToFrom row14472Orientation.signs (fun _ => false) box14472_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box14472_11_gram6_run (by decide +kernel)

def box14472_11_gram4 : Tree 12 := .split 64 0x86a98193a8439143b043804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143804340314310b097b04140314310b197914340314310 7 9 (54180415783051) box14472_11_gram5 box14472_11_gram6
private theorem box14472_11_gram4_checked : box14472_11_gram4.checkToFrom row14472Orientation.signs (fun _ => false) box14472_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box14472_11_gram4_run box14472_11_gram4_left_eq box14472_11_gram4_right_eq box14472_11_gram5_checked box14472_11_gram6_checked

def box14472_11_gram0 : Tree 12 := .split 18 0x40818490213032108043213043103210408184904081849021303210a093867343814081 3 4 (87426523054663) box14472_11_gram1 box14472_11_gram4
private theorem box14472_11_gram0_checked : box14472_11_gram0.checkToFrom row14472Orientation.signs (fun _ => false) box14472_11_start = true :=
  Tree.checkToFrom_split_eq box14472_11_gram0_run box14472_11_gram0_left_eq box14472_11_gram0_right_eq box14472_11_gram1_checked box14472_11_gram4_checked

def box14472_11 : CoherenceTree 12 := .box box14472_11_gram0

theorem box14472_11_checked : box14472_11.withAngles row14472Pattern row14472Orientation.signs row14472Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14472Pattern) (s := row14472Orientation.signs) (cuts := row14472Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box14472_11_gram0)
    box14472_11_start_eq box14472_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
