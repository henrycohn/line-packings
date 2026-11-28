module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21924Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21924Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21924 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21924_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21924Pattern row21924Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box21924_6_start : Option (Grid 12) := box21924_6_startRows.map Grid.ofRows
private theorem box21924_6_start_eq : (some (angleStart row21924Pattern row21924Cuts (207851678114774, 208221114021707))) = box21924_6_start := by decide +kernel

private def box21924_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_6_start.bind (run row21924Orientation.signs 18 0x2130b4a153713210b17571a4a18421535371213032105487a1877184a064853121303210))).map Grid.toRows)
private def box21924_6_gram0_run0 : Option (Grid 12) := box21924_6_gram0_run0Rows.map Grid.ofRows
private theorem box21924_6_gram0_run0_eq : (box21924_6_start.bind (run row21924Orientation.signs 18 0x2130b4a153713210b17571a4a18421535371213032105487a1877184a064853121303210)) = box21924_6_gram0_run0 := by decide +kernel

private theorem box21924_6_gram0_run : box21924_6_start.bind (run row21924Orientation.signs 18 0x2130b4a153713210b17571a4a18421535371213032105487a1877184a064853121303210) = box21924_6_gram0_run0 :=
  box21924_6_gram0_run0_eq

private def box21924_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_6_gram0_run0 0 0 3 4 (117298682047849) false).map Grid.toRows)
private def box21924_6_gram0_left : Option (Grid 12) := box21924_6_gram0_leftRows.map Grid.ofRows
private theorem box21924_6_gram0_left_eq : splitChild? row21924Orientation.signs box21924_6_gram0_run0 0 0 3 4 (117298682047849) false = box21924_6_gram0_left := by decide +kernel

private def box21924_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_6_gram0_run0 0 0 3 4 (117298682047849) true).map Grid.toRows)
private def box21924_6_gram0_right : Option (Grid 12) := box21924_6_gram0_rightRows.map Grid.ofRows
private theorem box21924_6_gram0_right_eq : splitChild? row21924Orientation.signs box21924_6_gram0_run0 0 0 3 4 (117298682047849) true = box21924_6_gram0_right := by decide +kernel

private def box21924_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_6_gram0_left.bind (run row21924Orientation.signs 7 0x8574b4a85487b871b05185415431))).map Grid.toRows)
private def box21924_6_gram1_run0 : Option (Grid 12) := box21924_6_gram1_run0Rows.map Grid.ofRows
private theorem box21924_6_gram1_run0_eq : (box21924_6_gram0_left.bind (run row21924Orientation.signs 7 0x8574b4a85487b871b05185415431)) = box21924_6_gram1_run0 := by decide +kernel

private theorem box21924_6_gram1_run : box21924_6_gram0_left.bind (run row21924Orientation.signs 7 0x8574b4a85487b871b05185415431) = box21924_6_gram1_run0 :=
  box21924_6_gram1_run0_eq

private def box21924_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_6_gram1_run0 0 0 3 4 (94624949472894) false).map Grid.toRows)
private def box21924_6_gram1_left : Option (Grid 12) := box21924_6_gram1_leftRows.map Grid.ofRows
private theorem box21924_6_gram1_left_eq : splitChild? row21924Orientation.signs box21924_6_gram1_run0 0 0 3 4 (94624949472894) false = box21924_6_gram1_left := by decide +kernel

private def box21924_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_6_gram1_run0 0 0 3 4 (94624949472894) true).map Grid.toRows)
private def box21924_6_gram1_right : Option (Grid 12) := box21924_6_gram1_rightRows.map Grid.ofRows
private theorem box21924_6_gram1_right_eq : splitChild? row21924Orientation.signs box21924_6_gram1_run0 0 0 3 4 (94624949472894) true = box21924_6_gram1_right := by decide +kernel

private def box21924_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_6_gram1_left.bind (run row21924Orientation.signs 2 0x85435431))).map Grid.toRows)
private def box21924_6_gram2_run0 : Option (Grid 12) := box21924_6_gram2_run0Rows.map Grid.ofRows
private theorem box21924_6_gram2_run0_eq : (box21924_6_gram1_left.bind (run row21924Orientation.signs 2 0x85435431)) = box21924_6_gram2_run0 := by decide +kernel

private theorem box21924_6_gram2_run : box21924_6_gram1_left.bind (run row21924Orientation.signs 2 0x85435431) = box21924_6_gram2_run0 :=
  box21924_6_gram2_run0_eq

def box21924_6_gram2 : Tree 12 := .close 2 0x85435431
private theorem box21924_6_gram2_checked : box21924_6_gram2.checkToFrom row21924Orientation.signs (fun _ => false) box21924_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box21924_6_gram2_run (by decide +kernel)

private def box21924_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_6_gram1_right.bind (run row21924Orientation.signs 21 0xb094b05454839083984385435481805194b0b4a094609840b084a084b054508381439043804340319460))).map Grid.toRows)
private def box21924_6_gram3_run0 : Option (Grid 12) := box21924_6_gram3_run0Rows.map Grid.ofRows
private theorem box21924_6_gram3_run0_eq : (box21924_6_gram1_right.bind (run row21924Orientation.signs 21 0xb094b05454839083984385435481805194b0b4a094609840b084a084b054508381439043804340319460)) = box21924_6_gram3_run0 := by decide +kernel

private theorem box21924_6_gram3_run : box21924_6_gram1_right.bind (run row21924Orientation.signs 21 0xb094b05454839083984385435481805194b0b4a094609840b084a084b054508381439043804340319460) = box21924_6_gram3_run0 :=
  box21924_6_gram3_run0_eq

def box21924_6_gram3 : Tree 12 := .close 21 0xb094b05454839083984385435481805194b0b4a094609840b084a084b054508381439043804340319460
private theorem box21924_6_gram3_checked : box21924_6_gram3.checkToFrom row21924Orientation.signs (fun _ => false) box21924_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box21924_6_gram3_run (by decide +kernel)

def box21924_6_gram1 : Tree 12 := .split 7 0x8574b4a85487b871b05185415431 3 4 (94624949472894) box21924_6_gram2 box21924_6_gram3
private theorem box21924_6_gram1_checked : box21924_6_gram1.checkToFrom row21924Orientation.signs (fun _ => false) box21924_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box21924_6_gram1_run box21924_6_gram1_left_eq box21924_6_gram1_right_eq box21924_6_gram2_checked box21924_6_gram3_checked

private def box21924_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_6_gram0_right.bind (run row21924Orientation.signs 16 0x3210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box21924_6_gram4_run0 : Option (Grid 12) := box21924_6_gram4_run0Rows.map Grid.ofRows
private theorem box21924_6_gram4_run0_eq : (box21924_6_gram0_right.bind (run row21924Orientation.signs 16 0x3210215321303210215321303210215321303210215321303210215321303210)) = box21924_6_gram4_run0 := by decide +kernel

private theorem box21924_6_gram4_run : box21924_6_gram0_right.bind (run row21924Orientation.signs 16 0x3210215321303210215321303210215321303210215321303210215321303210) = box21924_6_gram4_run0 :=
  box21924_6_gram4_run0_eq

private def box21924_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_6_gram4_run0 0 0 3 4 (143698185898042) false).map Grid.toRows)
private def box21924_6_gram4_left : Option (Grid 12) := box21924_6_gram4_leftRows.map Grid.ofRows
private theorem box21924_6_gram4_left_eq : splitChild? row21924Orientation.signs box21924_6_gram4_run0 0 0 3 4 (143698185898042) false = box21924_6_gram4_left := by decide +kernel

private def box21924_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_6_gram4_run0 0 0 3 4 (143698185898042) true).map Grid.toRows)
private def box21924_6_gram4_right : Option (Grid 12) := box21924_6_gram4_rightRows.map Grid.ofRows
private theorem box21924_6_gram4_right_eq : splitChild? row21924Orientation.signs box21924_6_gram4_run0 0 0 3 4 (143698185898042) true = box21924_6_gram4_right := by decide +kernel

private def box21924_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_6_gram4_left.bind (run row21924Orientation.signs 32 0xb3a973a8a9b5a2739543a04360a2a532a5319460a3b995b797b5b3759784a27360a27532a940984073a89543a0439460a3b960a2a940a273a0439460a3b960a2a940a273a043a3b9a94097819460984097a8914360a2a9609460a9409840b375a27360a2753294607384a0848043a34154314031))).map Grid.toRows)
private def box21924_6_gram5_run0 : Option (Grid 12) := box21924_6_gram5_run0Rows.map Grid.ofRows
private theorem box21924_6_gram5_run0_eq : (box21924_6_gram4_left.bind (run row21924Orientation.signs 32 0xb3a973a8a9b5a2739543a04360a2a532a5319460a3b995b797b5b3759784a27360a27532a940984073a89543a0439460a3b960a2a940a273a0439460a3b960a2a940a273a043a3b9a94097819460984097a8914360a2a9609460a9409840b375a27360a2753294607384a0848043a34154314031)) = box21924_6_gram5_run0 := by decide +kernel

private def box21924_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_6_gram5_run0.bind (run row21924Orientation.signs 26 0xb3a973a8a9b5a2739543a04360a2a532a5319460a3b995b797b5b3759784a27360a27532a940984073a89543a0439460a3b960a2))).map Grid.toRows)
private def box21924_6_gram5_run32 : Option (Grid 12) := box21924_6_gram5_run32Rows.map Grid.ofRows
private theorem box21924_6_gram5_run32_eq : (box21924_6_gram5_run0.bind (run row21924Orientation.signs 26 0xb3a973a8a9b5a2739543a04360a2a532a5319460a3b995b797b5b3759784a27360a27532a940984073a89543a0439460a3b960a2)) = box21924_6_gram5_run32 := by decide +kernel

private theorem box21924_6_gram5_run : box21924_6_gram4_left.bind (run row21924Orientation.signs 58 0xb3a973a8a9b5a2739543a04360a2a532a5319460a3b995b797b5b3759784a27360a27532a940984073a89543a0439460a3b960a2a940a273a0439460a3b960a2a940a273a043a3b9a94097819460984097a8914360a2a9609460a9409840b375a27360a2753294607384a0848043a34154314031) = box21924_6_gram5_run32 :=
  run_from_eq row21924Orientation.signs 32 26 0xb3a973a8a9b5a2739543a04360a2a532a5319460a3b995b797b5b3759784a27360a27532a940984073a89543a0439460a3b960a2a940a273a0439460a3b960a2a940a273a043a3b9a94097819460984097a8914360a2a9609460a9409840b375a27360a2753294607384a0848043a34154314031 box21924_6_gram5_run0_eq (box21924_6_gram5_run32_eq)

private def box21924_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_6_gram5_run32 0 0 3 4 (130498433972945) false).map Grid.toRows)
private def box21924_6_gram5_left : Option (Grid 12) := box21924_6_gram5_leftRows.map Grid.ofRows
private theorem box21924_6_gram5_left_eq : splitChild? row21924Orientation.signs box21924_6_gram5_run32 0 0 3 4 (130498433972945) false = box21924_6_gram5_left := by decide +kernel

private def box21924_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_6_gram5_run32 0 0 3 4 (130498433972945) true).map Grid.toRows)
private def box21924_6_gram5_right : Option (Grid 12) := box21924_6_gram5_rightRows.map Grid.ofRows
private theorem box21924_6_gram5_right_eq : splitChild? row21924Orientation.signs box21924_6_gram5_run32 0 0 3 4 (130498433972945) true = box21924_6_gram5_right := by decide +kernel

private def box21924_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_6_gram5_left.bind (run row21924Orientation.signs 10 0xb175b1a471a4b7a3b493a1737532a34132a09460))).map Grid.toRows)
private def box21924_6_gram6_run0 : Option (Grid 12) := box21924_6_gram6_run0Rows.map Grid.ofRows
private theorem box21924_6_gram6_run0_eq : (box21924_6_gram5_left.bind (run row21924Orientation.signs 10 0xb175b1a471a4b7a3b493a1737532a34132a09460)) = box21924_6_gram6_run0 := by decide +kernel

private theorem box21924_6_gram6_run : box21924_6_gram5_left.bind (run row21924Orientation.signs 10 0xb175b1a471a4b7a3b493a1737532a34132a09460) = box21924_6_gram6_run0 :=
  box21924_6_gram6_run0_eq

def box21924_6_gram6 : Tree 12 := .close 10 0xb175b1a471a4b7a3b493a1737532a34132a09460
private theorem box21924_6_gram6_checked : box21924_6_gram6.checkToFrom row21924Orientation.signs (fun _ => false) box21924_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box21924_6_gram6_run (by decide +kernel)

private def box21924_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_6_gram5_right.bind (run row21924Orientation.signs 1 0xa843))).map Grid.toRows)
private def box21924_6_gram7_run0 : Option (Grid 12) := box21924_6_gram7_run0Rows.map Grid.ofRows
private theorem box21924_6_gram7_run0_eq : (box21924_6_gram5_right.bind (run row21924Orientation.signs 1 0xa843)) = box21924_6_gram7_run0 := by decide +kernel

private theorem box21924_6_gram7_run : box21924_6_gram5_right.bind (run row21924Orientation.signs 1 0xa843) = box21924_6_gram7_run0 :=
  box21924_6_gram7_run0_eq

def box21924_6_gram7 : Tree 12 := .close 1 0xa843
private theorem box21924_6_gram7_checked : box21924_6_gram7.checkToFrom row21924Orientation.signs (fun _ => false) box21924_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box21924_6_gram7_run (by decide +kernel)

def box21924_6_gram5 : Tree 12 := .split 58 0xb3a973a8a9b5a2739543a04360a2a532a5319460a3b995b797b5b3759784a27360a27532a940984073a89543a0439460a3b960a2a940a273a0439460a3b960a2a940a273a043a3b9a94097819460984097a8914360a2a9609460a9409840b375a27360a2753294607384a0848043a34154314031 3 4 (130498433972945) box21924_6_gram6 box21924_6_gram7
private theorem box21924_6_gram5_checked : box21924_6_gram5.checkToFrom row21924Orientation.signs (fun _ => false) box21924_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box21924_6_gram5_run box21924_6_gram5_left_eq box21924_6_gram5_right_eq box21924_6_gram6_checked box21924_6_gram7_checked

private def box21924_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_6_gram4_right.bind (run row21924Orientation.signs 1 0x8043))).map Grid.toRows)
private def box21924_6_gram8_run0 : Option (Grid 12) := box21924_6_gram8_run0Rows.map Grid.ofRows
private theorem box21924_6_gram8_run0_eq : (box21924_6_gram4_right.bind (run row21924Orientation.signs 1 0x8043)) = box21924_6_gram8_run0 := by decide +kernel

private theorem box21924_6_gram8_run : box21924_6_gram4_right.bind (run row21924Orientation.signs 1 0x8043) = box21924_6_gram8_run0 :=
  box21924_6_gram8_run0_eq

def box21924_6_gram8 : Tree 12 := .close 1 0x8043
private theorem box21924_6_gram8_checked : box21924_6_gram8.checkToFrom row21924Orientation.signs (fun _ => false) box21924_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box21924_6_gram8_run (by decide +kernel)

def box21924_6_gram4 : Tree 12 := .split 16 0x3210215321303210215321303210215321303210215321303210215321303210 3 4 (143698185898042) box21924_6_gram5 box21924_6_gram8
private theorem box21924_6_gram4_checked : box21924_6_gram4.checkToFrom row21924Orientation.signs (fun _ => false) box21924_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box21924_6_gram4_run box21924_6_gram4_left_eq box21924_6_gram4_right_eq box21924_6_gram5_checked box21924_6_gram8_checked

def box21924_6_gram0 : Tree 12 := .split 18 0x2130b4a153713210b17571a4a18421535371213032105487a1877184a064853121303210 3 4 (117298682047849) box21924_6_gram1 box21924_6_gram4
private theorem box21924_6_gram0_checked : box21924_6_gram0.checkToFrom row21924Orientation.signs (fun _ => false) box21924_6_start = true :=
  Tree.checkToFrom_split_eq box21924_6_gram0_run box21924_6_gram0_left_eq box21924_6_gram0_right_eq box21924_6_gram1_checked box21924_6_gram4_checked

def box21924_6 : CoherenceTree 12 := .box box21924_6_gram0

theorem box21924_6_checked : box21924_6.withAngles row21924Pattern row21924Orientation.signs row21924Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21924Pattern) (s := row21924Orientation.signs) (cuts := row21924Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box21924_6_gram0)
    box21924_6_start_eq box21924_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
