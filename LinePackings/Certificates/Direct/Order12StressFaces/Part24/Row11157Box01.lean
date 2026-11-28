module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11157 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11157_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11157Pattern row11157Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box11157_1_start : Option (Grid 12) := box11157_1_startRows.map Grid.ofRows
private theorem box11157_1_start_eq : (some (angleStart row11157Pattern row11157Cuts (204526754952379, 205265626766245))) = box11157_1_start := by decide +kernel

private def box11157_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_1_start.bind (run row11157Orientation.signs 12 0x4310937551a4402187a995a891a7a19795baa7b984a9b9a8))).map Grid.toRows)
private def box11157_1_gram0_run0 : Option (Grid 12) := box11157_1_gram0_run0Rows.map Grid.ofRows
private theorem box11157_1_gram0_run0_eq : (box11157_1_start.bind (run row11157Orientation.signs 12 0x4310937551a4402187a995a891a7a19795baa7b984a9b9a8)) = box11157_1_gram0_run0 := by decide +kernel

private theorem box11157_1_gram0_run : box11157_1_start.bind (run row11157Orientation.signs 12 0x4310937551a4402187a995a891a7a19795baa7b984a9b9a8) = box11157_1_gram0_run0 :=
  box11157_1_gram0_run0_eq

private def box11157_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_1_gram0_run0 0 0 4 8 (98250302825300) false).map Grid.toRows)
private def box11157_1_gram0_left : Option (Grid 12) := box11157_1_gram0_leftRows.map Grid.ofRows
private theorem box11157_1_gram0_left_eq : splitChild? row11157Orientation.signs box11157_1_gram0_run0 0 0 4 8 (98250302825300) false = box11157_1_gram0_left := by decide +kernel

private def box11157_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_1_gram0_run0 0 0 4 8 (98250302825300) true).map Grid.toRows)
private def box11157_1_gram0_right : Option (Grid 12) := box11157_1_gram0_rightRows.map Grid.ofRows
private theorem box11157_1_gram0_right_eq : splitChild? row11157Orientation.signs box11157_1_gram0_run0 0 0 4 8 (98250302825300) true = box11157_1_gram0_right := by decide +kernel

private theorem box11157_1_gram1_run : box11157_1_gram0_left.bind (run row11157Orientation.signs 0 0x0) = box11157_1_gram0_left :=
  run_from_zero row11157Orientation.signs 0 box11157_1_gram0_left

private def box11157_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_1_gram0_left 0 0 4 8 (57001916374593) false).map Grid.toRows)
private def box11157_1_gram1_left : Option (Grid 12) := box11157_1_gram1_leftRows.map Grid.ofRows
private theorem box11157_1_gram1_left_eq : splitChild? row11157Orientation.signs box11157_1_gram0_left 0 0 4 8 (57001916374593) false = box11157_1_gram1_left := by decide +kernel

private def box11157_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_1_gram0_left 0 0 4 8 (57001916374593) true).map Grid.toRows)
private def box11157_1_gram1_right : Option (Grid 12) := box11157_1_gram1_rightRows.map Grid.ofRows
private theorem box11157_1_gram1_right_eq : splitChild? row11157Orientation.signs box11157_1_gram0_left 0 0 4 8 (57001916374593) true = box11157_1_gram1_right := by decide +kernel

private def box11157_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_1_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498))).map Grid.toRows)
private def box11157_1_gram2_run0 : Option (Grid 12) := box11157_1_gram2_run0Rows.map Grid.ofRows
private theorem box11157_1_gram2_run0_eq : (box11157_1_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498)) = box11157_1_gram2_run0 := by decide +kernel

private theorem box11157_1_gram2_run : box11157_1_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498) = box11157_1_gram2_run0 :=
  box11157_1_gram2_run0_eq

def box11157_1_gram2 : Tree 12 := .close 5 0xb4a8b4a5b48554a85498
private theorem box11157_1_gram2_checked : box11157_1_gram2.checkToFrom row11157Orientation.signs (fun _ => false) box11157_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box11157_1_gram2_run (by decide +kernel)

private def box11157_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_1_gram1_right.bind (run row11157Orientation.signs 11 0x61b7b1a4b694a18484bab4a8b4a5b48554a8549881a4))).map Grid.toRows)
private def box11157_1_gram3_run0 : Option (Grid 12) := box11157_1_gram3_run0Rows.map Grid.ofRows
private theorem box11157_1_gram3_run0_eq : (box11157_1_gram1_right.bind (run row11157Orientation.signs 11 0x61b7b1a4b694a18484bab4a8b4a5b48554a8549881a4)) = box11157_1_gram3_run0 := by decide +kernel

private theorem box11157_1_gram3_run : box11157_1_gram1_right.bind (run row11157Orientation.signs 11 0x61b7b1a4b694a18484bab4a8b4a5b48554a8549881a4) = box11157_1_gram3_run0 :=
  box11157_1_gram3_run0_eq

def box11157_1_gram3 : Tree 12 := .close 11 0x61b7b1a4b694a18484bab4a8b4a5b48554a8549881a4
private theorem box11157_1_gram3_checked : box11157_1_gram3.checkToFrom row11157Orientation.signs (fun _ => false) box11157_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box11157_1_gram3_run (by decide +kernel)

def box11157_1_gram1 : Tree 12 := .split 0 0x0 4 8 (57001916374593) box11157_1_gram2 box11157_1_gram3
private theorem box11157_1_gram1_checked : box11157_1_gram1.checkToFrom row11157Orientation.signs (fun _ => false) box11157_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box11157_1_gram1_run box11157_1_gram1_left_eq box11157_1_gram1_right_eq box11157_1_gram2_checked box11157_1_gram3_checked

private def box11157_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_1_gram0_right.bind (run row11157Orientation.signs 25 0x312021767254325474514351431074a854a8549851a7a1975197849642865186869465849184403143988496869481948254))).map Grid.toRows)
private def box11157_1_gram4_run0 : Option (Grid 12) := box11157_1_gram4_run0Rows.map Grid.ofRows
private theorem box11157_1_gram4_run0_eq : (box11157_1_gram0_right.bind (run row11157Orientation.signs 25 0x312021767254325474514351431074a854a8549851a7a1975197849642865186869465849184403143988496869481948254)) = box11157_1_gram4_run0 := by decide +kernel

private theorem box11157_1_gram4_run : box11157_1_gram0_right.bind (run row11157Orientation.signs 25 0x312021767254325474514351431074a854a8549851a7a1975197849642865186869465849184403143988496869481948254) = box11157_1_gram4_run0 :=
  box11157_1_gram4_run0_eq

def box11157_1_gram4 : Tree 12 := .close 25 0x312021767254325474514351431074a854a8549851a7a1975197849642865186869465849184403143988496869481948254
private theorem box11157_1_gram4_checked : box11157_1_gram4.checkToFrom row11157Orientation.signs (fun _ => false) box11157_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box11157_1_gram4_run (by decide +kernel)

def box11157_1_gram0 : Tree 12 := .split 12 0x4310937551a4402187a995a891a7a19795baa7b984a9b9a8 4 8 (98250302825300) box11157_1_gram1 box11157_1_gram4
private theorem box11157_1_gram0_checked : box11157_1_gram0.checkToFrom row11157Orientation.signs (fun _ => false) box11157_1_start = true :=
  Tree.checkToFrom_split_eq box11157_1_gram0_run box11157_1_gram0_left_eq box11157_1_gram0_right_eq box11157_1_gram1_checked box11157_1_gram4_checked

def box11157_1 : CoherenceTree 12 := .box box11157_1_gram0

theorem box11157_1_checked : box11157_1.withAngles row11157Pattern row11157Orientation.signs row11157Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11157Pattern) (s := row11157Orientation.signs) (cuts := row11157Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box11157_1_gram0)
    box11157_1_start_eq box11157_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
