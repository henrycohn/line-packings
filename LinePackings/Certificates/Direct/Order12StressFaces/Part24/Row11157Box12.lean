module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11157 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11157_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11157Pattern row11157Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box11157_12_start : Option (Grid 12) := box11157_12_startRows.map Grid.ofRows
private theorem box11157_12_start_eq : (some (angleStart row11157Pattern row11157Cuts (208959985835573, 209329421742506))) = box11157_12_start := by decide +kernel

private def box11157_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_12_start.bind (run row11157Orientation.signs 3 0x95a895ba84a9))).map Grid.toRows)
private def box11157_12_gram0_run0 : Option (Grid 12) := box11157_12_gram0_run0Rows.map Grid.ofRows
private theorem box11157_12_gram0_run0_eq : (box11157_12_start.bind (run row11157Orientation.signs 3 0x95a895ba84a9)) = box11157_12_gram0_run0 := by decide +kernel

private theorem box11157_12_gram0_run : box11157_12_start.bind (run row11157Orientation.signs 3 0x95a895ba84a9) = box11157_12_gram0_run0 :=
  box11157_12_gram0_run0_eq

private def box11157_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_12_gram0_run0 0 0 4 8 (97777037998774) false).map Grid.toRows)
private def box11157_12_gram0_left : Option (Grid 12) := box11157_12_gram0_leftRows.map Grid.ofRows
private theorem box11157_12_gram0_left_eq : splitChild? row11157Orientation.signs box11157_12_gram0_run0 0 0 4 8 (97777037998774) false = box11157_12_gram0_left := by decide +kernel

private def box11157_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_12_gram0_run0 0 0 4 8 (97777037998774) true).map Grid.toRows)
private def box11157_12_gram0_right : Option (Grid 12) := box11157_12_gram0_rightRows.map Grid.ofRows
private theorem box11157_12_gram0_right_eq : splitChild? row11157Orientation.signs box11157_12_gram0_run0 0 0 4 8 (97777037998774) true = box11157_12_gram0_right := by decide +kernel

private theorem box11157_12_gram1_run : box11157_12_gram0_left.bind (run row11157Orientation.signs 0 0x0) = box11157_12_gram0_left :=
  run_from_zero row11157Orientation.signs 0 box11157_12_gram0_left

private def box11157_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_12_gram0_left 0 0 4 8 (63277700128742) false).map Grid.toRows)
private def box11157_12_gram1_left : Option (Grid 12) := box11157_12_gram1_leftRows.map Grid.ofRows
private theorem box11157_12_gram1_left_eq : splitChild? row11157Orientation.signs box11157_12_gram0_left 0 0 4 8 (63277700128742) false = box11157_12_gram1_left := by decide +kernel

private def box11157_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_12_gram0_left 0 0 4 8 (63277700128742) true).map Grid.toRows)
private def box11157_12_gram1_right : Option (Grid 12) := box11157_12_gram1_rightRows.map Grid.ofRows
private theorem box11157_12_gram1_right_eq : splitChild? row11157Orientation.signs box11157_12_gram0_left 0 0 4 8 (63277700128742) true = box11157_12_gram1_right := by decide +kernel

private def box11157_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_12_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498))).map Grid.toRows)
private def box11157_12_gram2_run0 : Option (Grid 12) := box11157_12_gram2_run0Rows.map Grid.ofRows
private theorem box11157_12_gram2_run0_eq : (box11157_12_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498)) = box11157_12_gram2_run0 := by decide +kernel

private theorem box11157_12_gram2_run : box11157_12_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498) = box11157_12_gram2_run0 :=
  box11157_12_gram2_run0_eq

def box11157_12_gram2 : Tree 12 := .close 5 0xb4a8b4a5b48554a85498
private theorem box11157_12_gram2_checked : box11157_12_gram2.checkToFrom row11157Orientation.signs (fun _ => false) box11157_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box11157_12_gram2_run (by decide +kernel)

private theorem box11157_12_gram3_run : box11157_12_gram1_right.bind (run row11157Orientation.signs 0 0x0) = box11157_12_gram1_right :=
  run_from_zero row11157Orientation.signs 0 box11157_12_gram1_right

private def box11157_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_12_gram1_right 0 0 4 8 (80527369063758) false).map Grid.toRows)
private def box11157_12_gram3_left : Option (Grid 12) := box11157_12_gram3_leftRows.map Grid.ofRows
private theorem box11157_12_gram3_left_eq : splitChild? row11157Orientation.signs box11157_12_gram1_right 0 0 4 8 (80527369063758) false = box11157_12_gram3_left := by decide +kernel

private def box11157_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_12_gram1_right 0 0 4 8 (80527369063758) true).map Grid.toRows)
private def box11157_12_gram3_right : Option (Grid 12) := box11157_12_gram3_rightRows.map Grid.ofRows
private theorem box11157_12_gram3_right_eq : splitChild? row11157Orientation.signs box11157_12_gram1_right 0 0 4 8 (80527369063758) true = box11157_12_gram3_right := by decide +kernel

private def box11157_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_12_gram3_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498))).map Grid.toRows)
private def box11157_12_gram4_run0 : Option (Grid 12) := box11157_12_gram4_run0Rows.map Grid.ofRows
private theorem box11157_12_gram4_run0_eq : (box11157_12_gram3_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498)) = box11157_12_gram4_run0 := by decide +kernel

private theorem box11157_12_gram4_run : box11157_12_gram3_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498) = box11157_12_gram4_run0 :=
  box11157_12_gram4_run0_eq

def box11157_12_gram4 : Tree 12 := .close 5 0xb4a8b4a5b48554a85498
private theorem box11157_12_gram4_checked : box11157_12_gram4.checkToFrom row11157Orientation.signs (fun _ => false) box11157_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box11157_12_gram4_run (by decide +kernel)

private def box11157_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_12_gram3_right.bind (run row11157Orientation.signs 23 0xb174b16474b174b961b7b176b4a5b1a4b69454bab4a897a674a6a176b4a5b485a684a7b9b9a854a854868694a984))).map Grid.toRows)
private def box11157_12_gram5_run0 : Option (Grid 12) := box11157_12_gram5_run0Rows.map Grid.ofRows
private theorem box11157_12_gram5_run0_eq : (box11157_12_gram3_right.bind (run row11157Orientation.signs 23 0xb174b16474b174b961b7b176b4a5b1a4b69454bab4a897a674a6a176b4a5b485a684a7b9b9a854a854868694a984)) = box11157_12_gram5_run0 := by decide +kernel

private theorem box11157_12_gram5_run : box11157_12_gram3_right.bind (run row11157Orientation.signs 23 0xb174b16474b174b961b7b176b4a5b1a4b69454bab4a897a674a6a176b4a5b485a684a7b9b9a854a854868694a984) = box11157_12_gram5_run0 :=
  box11157_12_gram5_run0_eq

def box11157_12_gram5 : Tree 12 := .close 23 0xb174b16474b174b961b7b176b4a5b1a4b69454bab4a897a674a6a176b4a5b485a684a7b9b9a854a854868694a984
private theorem box11157_12_gram5_checked : box11157_12_gram5.checkToFrom row11157Orientation.signs (fun _ => false) box11157_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box11157_12_gram5_run (by decide +kernel)

def box11157_12_gram3 : Tree 12 := .split 0 0x0 4 8 (80527369063758) box11157_12_gram4 box11157_12_gram5
private theorem box11157_12_gram3_checked : box11157_12_gram3.checkToFrom row11157Orientation.signs (fun _ => false) box11157_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box11157_12_gram3_run box11157_12_gram3_left_eq box11157_12_gram3_right_eq box11157_12_gram4_checked box11157_12_gram5_checked

def box11157_12_gram1 : Tree 12 := .split 0 0x0 4 8 (63277700128742) box11157_12_gram2 box11157_12_gram3
private theorem box11157_12_gram1_checked : box11157_12_gram1.checkToFrom row11157Orientation.signs (fun _ => false) box11157_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box11157_12_gram1_run box11157_12_gram1_left_eq box11157_12_gram1_right_eq box11157_12_gram2_checked box11157_12_gram3_checked

private def box11157_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_12_gram0_right.bind (run row11157Orientation.signs 32 0x312032b8b3a821b48264a34143108496a3864386b176b685a685b285637575b4b1a48694658461848264b35482548163a341403174b9b4a854a881a68496538643864286a176a685b4856375746543658694a6846584a7b9b9a854a8849654868694a96484968694a6848496a6858694849686948254))).map Grid.toRows)
private def box11157_12_gram6_run0 : Option (Grid 12) := box11157_12_gram6_run0Rows.map Grid.ofRows
private theorem box11157_12_gram6_run0_eq : (box11157_12_gram0_right.bind (run row11157Orientation.signs 32 0x312032b8b3a821b48264a34143108496a3864386b176b685a685b285637575b4b1a48694658461848264b35482548163a341403174b9b4a854a881a68496538643864286a176a685b4856375746543658694a6846584a7b9b9a854a8849654868694a96484968694a6848496a6858694849686948254)) = box11157_12_gram6_run0 := by decide +kernel

private def box11157_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_12_gram6_run0.bind (run row11157Orientation.signs 27 0x312032b8b3a821b48264a34143108496a3864386b176b685a685b285637575b4b1a48694658461848264b35482548163a341403174b9))).map Grid.toRows)
private def box11157_12_gram6_run32 : Option (Grid 12) := box11157_12_gram6_run32Rows.map Grid.ofRows
private theorem box11157_12_gram6_run32_eq : (box11157_12_gram6_run0.bind (run row11157Orientation.signs 27 0x312032b8b3a821b48264a34143108496a3864386b176b685a685b285637575b4b1a48694658461848264b35482548163a341403174b9)) = box11157_12_gram6_run32 := by decide +kernel

private theorem box11157_12_gram6_run : box11157_12_gram0_right.bind (run row11157Orientation.signs 59 0x312032b8b3a821b48264a34143108496a3864386b176b685a685b285637575b4b1a48694658461848264b35482548163a341403174b9b4a854a881a68496538643864286a176a685b4856375746543658694a6846584a7b9b9a854a8849654868694a96484968694a6848496a6858694849686948254) = box11157_12_gram6_run32 :=
  run_from_eq row11157Orientation.signs 32 27 0x312032b8b3a821b48264a34143108496a3864386b176b685a685b285637575b4b1a48694658461848264b35482548163a341403174b9b4a854a881a68496538643864286a176a685b4856375746543658694a6846584a7b9b9a854a8849654868694a96484968694a6848496a6858694849686948254 box11157_12_gram6_run0_eq (box11157_12_gram6_run32_eq)

def box11157_12_gram6 : Tree 12 := .close 59 0x312032b8b3a821b48264a34143108496a3864386b176b685a685b285637575b4b1a48694658461848264b35482548163a341403174b9b4a854a881a68496538643864286a176a685b4856375746543658694a6846584a7b9b9a854a8849654868694a96484968694a6848496a6858694849686948254
private theorem box11157_12_gram6_checked : box11157_12_gram6.checkToFrom row11157Orientation.signs (fun _ => false) box11157_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box11157_12_gram6_run (by decide +kernel)

def box11157_12_gram0 : Tree 12 := .split 3 0x95a895ba84a9 4 8 (97777037998774) box11157_12_gram1 box11157_12_gram6
private theorem box11157_12_gram0_checked : box11157_12_gram0.checkToFrom row11157Orientation.signs (fun _ => false) box11157_12_start = true :=
  Tree.checkToFrom_split_eq box11157_12_gram0_run box11157_12_gram0_left_eq box11157_12_gram0_right_eq box11157_12_gram1_checked box11157_12_gram6_checked

def box11157_12 : CoherenceTree 12 := .box box11157_12_gram0

theorem box11157_12_checked : box11157_12.withAngles row11157Pattern row11157Orientation.signs row11157Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11157Pattern) (s := row11157Orientation.signs) (cuts := row11157Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box11157_12_gram0)
    box11157_12_start_eq box11157_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
