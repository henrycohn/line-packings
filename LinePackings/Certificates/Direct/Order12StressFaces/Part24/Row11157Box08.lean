module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11157 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11157_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11157Pattern row11157Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box11157_8_start : Option (Grid 12) := box11157_8_startRows.map Grid.ofRows
private theorem box11157_8_start_eq : (some (angleStart row11157Pattern row11157Cuts (207482242207841, 207851678114774))) = box11157_8_start := by decide +kernel

private def box11157_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_8_start.bind (run row11157Orientation.signs 4 0x95a895ba84a9a385))).map Grid.toRows)
private def box11157_8_gram0_run0 : Option (Grid 12) := box11157_8_gram0_run0Rows.map Grid.ofRows
private theorem box11157_8_gram0_run0_eq : (box11157_8_start.bind (run row11157Orientation.signs 4 0x95a895ba84a9a385)) = box11157_8_gram0_run0 := by decide +kernel

private theorem box11157_8_gram0_run : box11157_8_start.bind (run row11157Orientation.signs 4 0x95a895ba84a9a385) = box11157_8_gram0_run0 :=
  box11157_8_gram0_run0_eq

private def box11157_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_8_gram0_run0 0 0 4 8 (97787607416412) false).map Grid.toRows)
private def box11157_8_gram0_left : Option (Grid 12) := box11157_8_gram0_leftRows.map Grid.ofRows
private theorem box11157_8_gram0_left_eq : splitChild? row11157Orientation.signs box11157_8_gram0_run0 0 0 4 8 (97787607416412) false = box11157_8_gram0_left := by decide +kernel

private def box11157_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_8_gram0_run0 0 0 4 8 (97787607416412) true).map Grid.toRows)
private def box11157_8_gram0_right : Option (Grid 12) := box11157_8_gram0_rightRows.map Grid.ofRows
private theorem box11157_8_gram0_right_eq : splitChild? row11157Orientation.signs box11157_8_gram0_run0 0 0 4 8 (97787607416412) true = box11157_8_gram0_right := by decide +kernel

private theorem box11157_8_gram1_run : box11157_8_gram0_left.bind (run row11157Orientation.signs 0 0x0) = box11157_8_gram0_left :=
  run_from_zero row11157Orientation.signs 0 box11157_8_gram0_left

private def box11157_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_8_gram0_left 0 0 4 8 (61096663140331) false).map Grid.toRows)
private def box11157_8_gram1_left : Option (Grid 12) := box11157_8_gram1_leftRows.map Grid.ofRows
private theorem box11157_8_gram1_left_eq : splitChild? row11157Orientation.signs box11157_8_gram0_left 0 0 4 8 (61096663140331) false = box11157_8_gram1_left := by decide +kernel

private def box11157_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_8_gram0_left 0 0 4 8 (61096663140331) true).map Grid.toRows)
private def box11157_8_gram1_right : Option (Grid 12) := box11157_8_gram1_rightRows.map Grid.ofRows
private theorem box11157_8_gram1_right_eq : splitChild? row11157Orientation.signs box11157_8_gram0_left 0 0 4 8 (61096663140331) true = box11157_8_gram1_right := by decide +kernel

private def box11157_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_8_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498))).map Grid.toRows)
private def box11157_8_gram2_run0 : Option (Grid 12) := box11157_8_gram2_run0Rows.map Grid.ofRows
private theorem box11157_8_gram2_run0_eq : (box11157_8_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498)) = box11157_8_gram2_run0 := by decide +kernel

private theorem box11157_8_gram2_run : box11157_8_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498) = box11157_8_gram2_run0 :=
  box11157_8_gram2_run0_eq

def box11157_8_gram2 : Tree 12 := .close 5 0xb4a8b4a5b48554a85498
private theorem box11157_8_gram2_checked : box11157_8_gram2.checkToFrom row11157Orientation.signs (fun _ => false) box11157_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box11157_8_gram2_run (by decide +kernel)

private def box11157_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_8_gram1_right.bind (run row11157Orientation.signs 6 0xb6a881a6a684a7b9b9a88694))).map Grid.toRows)
private def box11157_8_gram3_run0 : Option (Grid 12) := box11157_8_gram3_run0Rows.map Grid.ofRows
private theorem box11157_8_gram3_run0_eq : (box11157_8_gram1_right.bind (run row11157Orientation.signs 6 0xb6a881a6a684a7b9b9a88694)) = box11157_8_gram3_run0 := by decide +kernel

private theorem box11157_8_gram3_run : box11157_8_gram1_right.bind (run row11157Orientation.signs 6 0xb6a881a6a684a7b9b9a88694) = box11157_8_gram3_run0 :=
  box11157_8_gram3_run0_eq

private def box11157_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_8_gram3_run0 0 0 4 8 (79442135278371) false).map Grid.toRows)
private def box11157_8_gram3_left : Option (Grid 12) := box11157_8_gram3_leftRows.map Grid.ofRows
private theorem box11157_8_gram3_left_eq : splitChild? row11157Orientation.signs box11157_8_gram3_run0 0 0 4 8 (79442135278371) false = box11157_8_gram3_left := by decide +kernel

private def box11157_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_8_gram3_run0 0 0 4 8 (79442135278371) true).map Grid.toRows)
private def box11157_8_gram3_right : Option (Grid 12) := box11157_8_gram3_rightRows.map Grid.ofRows
private theorem box11157_8_gram3_right_eq : splitChild? row11157Orientation.signs box11157_8_gram3_run0 0 0 4 8 (79442135278371) true = box11157_8_gram3_right := by decide +kernel

private def box11157_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_8_gram3_left.bind (run row11157Orientation.signs 5 0xb5a454bab4a8b4a6a684))).map Grid.toRows)
private def box11157_8_gram4_run0 : Option (Grid 12) := box11157_8_gram4_run0Rows.map Grid.ofRows
private theorem box11157_8_gram4_run0_eq : (box11157_8_gram3_left.bind (run row11157Orientation.signs 5 0xb5a454bab4a8b4a6a684)) = box11157_8_gram4_run0 := by decide +kernel

private theorem box11157_8_gram4_run : box11157_8_gram3_left.bind (run row11157Orientation.signs 5 0xb5a454bab4a8b4a6a684) = box11157_8_gram4_run0 :=
  box11157_8_gram4_run0_eq

def box11157_8_gram4 : Tree 12 := .close 5 0xb5a454bab4a8b4a6a684
private theorem box11157_8_gram4_checked : box11157_8_gram4.checkToFrom row11157Orientation.signs (fun _ => false) box11157_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box11157_8_gram4_run (by decide +kernel)

private def box11157_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_8_gram3_right.bind (run row11157Orientation.signs 31 0xb1a4b1747154745154ba74b9b4a851a7b19797a674a6b1a691a65186a1765176b4a581a4a68465845142a7b9b4a9b9a854a897a65486a1768694a984a684))).map Grid.toRows)
private def box11157_8_gram5_run0 : Option (Grid 12) := box11157_8_gram5_run0Rows.map Grid.ofRows
private theorem box11157_8_gram5_run0_eq : (box11157_8_gram3_right.bind (run row11157Orientation.signs 31 0xb1a4b1747154745154ba74b9b4a851a7b19797a674a6b1a691a65186a1765176b4a581a4a68465845142a7b9b4a9b9a854a897a65486a1768694a984a684)) = box11157_8_gram5_run0 := by decide +kernel

private theorem box11157_8_gram5_run : box11157_8_gram3_right.bind (run row11157Orientation.signs 31 0xb1a4b1747154745154ba74b9b4a851a7b19797a674a6b1a691a65186a1765176b4a581a4a68465845142a7b9b4a9b9a854a897a65486a1768694a984a684) = box11157_8_gram5_run0 :=
  box11157_8_gram5_run0_eq

def box11157_8_gram5 : Tree 12 := .close 31 0xb1a4b1747154745154ba74b9b4a851a7b19797a674a6b1a691a65186a1765176b4a581a4a68465845142a7b9b4a9b9a854a897a65486a1768694a984a684
private theorem box11157_8_gram5_checked : box11157_8_gram5.checkToFrom row11157Orientation.signs (fun _ => false) box11157_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box11157_8_gram5_run (by decide +kernel)

def box11157_8_gram3 : Tree 12 := .split 6 0xb6a881a6a684a7b9b9a88694 4 8 (79442135278371) box11157_8_gram4 box11157_8_gram5
private theorem box11157_8_gram3_checked : box11157_8_gram3.checkToFrom row11157Orientation.signs (fun _ => false) box11157_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box11157_8_gram3_run box11157_8_gram3_left_eq box11157_8_gram3_right_eq box11157_8_gram4_checked box11157_8_gram5_checked

def box11157_8_gram1 : Tree 12 := .split 0 0x0 4 8 (61096663140331) box11157_8_gram2 box11157_8_gram3
private theorem box11157_8_gram1_checked : box11157_8_gram1.checkToFrom row11157Orientation.signs (fun _ => false) box11157_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box11157_8_gram1_run box11157_8_gram1_left_eq box11157_8_gram1_right_eq box11157_8_gram2_checked box11157_8_gram3_checked

private def box11157_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_8_gram0_right.bind (run row11157Orientation.signs 30 0xb176b685b1a461a48694a6846584a1848163b4a881a68496a186b48563758694a6846584816354a8849663758694658463a884965486869484968694))).map Grid.toRows)
private def box11157_8_gram6_run0 : Option (Grid 12) := box11157_8_gram6_run0Rows.map Grid.ofRows
private theorem box11157_8_gram6_run0_eq : (box11157_8_gram0_right.bind (run row11157Orientation.signs 30 0xb176b685b1a461a48694a6846584a1848163b4a881a68496a186b48563758694a6846584816354a8849663758694658463a884965486869484968694)) = box11157_8_gram6_run0 := by decide +kernel

private theorem box11157_8_gram6_run : box11157_8_gram0_right.bind (run row11157Orientation.signs 30 0xb176b685b1a461a48694a6846584a1848163b4a881a68496a186b48563758694a6846584816354a8849663758694658463a884965486869484968694) = box11157_8_gram6_run0 :=
  box11157_8_gram6_run0_eq

def box11157_8_gram6 : Tree 12 := .close 30 0xb176b685b1a461a48694a6846584a1848163b4a881a68496a186b48563758694a6846584816354a8849663758694658463a884965486869484968694
private theorem box11157_8_gram6_checked : box11157_8_gram6.checkToFrom row11157Orientation.signs (fun _ => false) box11157_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box11157_8_gram6_run (by decide +kernel)

def box11157_8_gram0 : Tree 12 := .split 4 0x95a895ba84a9a385 4 8 (97787607416412) box11157_8_gram1 box11157_8_gram6
private theorem box11157_8_gram0_checked : box11157_8_gram0.checkToFrom row11157Orientation.signs (fun _ => false) box11157_8_start = true :=
  Tree.checkToFrom_split_eq box11157_8_gram0_run box11157_8_gram0_left_eq box11157_8_gram0_right_eq box11157_8_gram1_checked box11157_8_gram6_checked

def box11157_8 : CoherenceTree 12 := .box box11157_8_gram0

theorem box11157_8_checked : box11157_8.withAngles row11157Pattern row11157Orientation.signs row11157Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11157Pattern) (s := row11157Orientation.signs) (cuts := row11157Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box11157_8_gram0)
    box11157_8_start_eq box11157_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
