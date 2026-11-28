module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21924Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21924Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21924 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21924_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21924Pattern row21924Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box21924_7_start : Option (Grid 12) := box21924_7_startRows.map Grid.ofRows
private theorem box21924_7_start_eq : (some (angleStart row21924Pattern row21924Cuts (208221114021707, 208590549928640))) = box21924_7_start := by decide +kernel

private def box21924_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_7_start.bind (run row21924Orientation.signs 16 0xb4a153719510b17571a4a1845031502121303210a18721535371853121303210))).map Grid.toRows)
private def box21924_7_gram0_run0 : Option (Grid 12) := box21924_7_gram0_run0Rows.map Grid.ofRows
private theorem box21924_7_gram0_run0_eq : (box21924_7_start.bind (run row21924Orientation.signs 16 0xb4a153719510b17571a4a1845031502121303210a18721535371853121303210)) = box21924_7_gram0_run0 := by decide +kernel

private theorem box21924_7_gram0_run : box21924_7_start.bind (run row21924Orientation.signs 16 0xb4a153719510b17571a4a1845031502121303210a18721535371853121303210) = box21924_7_gram0_run0 :=
  box21924_7_gram0_run0_eq

private def box21924_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_7_gram0_run0 0 0 3 4 (117751248856929) false).map Grid.toRows)
private def box21924_7_gram0_left : Option (Grid 12) := box21924_7_gram0_leftRows.map Grid.ofRows
private theorem box21924_7_gram0_left_eq : splitChild? row21924Orientation.signs box21924_7_gram0_run0 0 0 3 4 (117751248856929) false = box21924_7_gram0_left := by decide +kernel

private def box21924_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_7_gram0_run0 0 0 3 4 (117751248856929) true).map Grid.toRows)
private def box21924_7_gram0_right : Option (Grid 12) := box21924_7_gram0_rightRows.map Grid.ofRows
private theorem box21924_7_gram0_right_eq : splitChild? row21924Orientation.signs box21924_7_gram0_run0 0 0 3 4 (117751248856929) true = box21924_7_gram0_right := by decide +kernel

private def box21924_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_7_gram0_left.bind (run row21924Orientation.signs 19 0x9043a5329460b4a8b8548051a3414031b4a88574b8544351b051b4a854878574b87185415431))).map Grid.toRows)
private def box21924_7_gram1_run0 : Option (Grid 12) := box21924_7_gram1_run0Rows.map Grid.ofRows
private theorem box21924_7_gram1_run0_eq : (box21924_7_gram0_left.bind (run row21924Orientation.signs 19 0x9043a5329460b4a8b8548051a3414031b4a88574b8544351b051b4a854878574b87185415431)) = box21924_7_gram1_run0 := by decide +kernel

private theorem box21924_7_gram1_run : box21924_7_gram0_left.bind (run row21924Orientation.signs 19 0x9043a5329460b4a8b8548051a3414031b4a88574b8544351b051b4a854878574b87185415431) = box21924_7_gram1_run0 :=
  box21924_7_gram1_run0_eq

private def box21924_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_7_gram1_run0 0 0 3 4 (95186239023842) false).map Grid.toRows)
private def box21924_7_gram1_left : Option (Grid 12) := box21924_7_gram1_leftRows.map Grid.ofRows
private theorem box21924_7_gram1_left_eq : splitChild? row21924Orientation.signs box21924_7_gram1_run0 0 0 3 4 (95186239023842) false = box21924_7_gram1_left := by decide +kernel

private def box21924_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_7_gram1_run0 0 0 3 4 (95186239023842) true).map Grid.toRows)
private def box21924_7_gram1_right : Option (Grid 12) := box21924_7_gram1_rightRows.map Grid.ofRows
private theorem box21924_7_gram1_right_eq : splitChild? row21924Orientation.signs box21924_7_gram1_run0 0 0 3 4 (95186239023842) true = box21924_7_gram1_right := by decide +kernel

private def box21924_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_7_gram1_left.bind (run row21924Orientation.signs 1 0x8543))).map Grid.toRows)
private def box21924_7_gram2_run0 : Option (Grid 12) := box21924_7_gram2_run0Rows.map Grid.ofRows
private theorem box21924_7_gram2_run0_eq : (box21924_7_gram1_left.bind (run row21924Orientation.signs 1 0x8543)) = box21924_7_gram2_run0 := by decide +kernel

private theorem box21924_7_gram2_run : box21924_7_gram1_left.bind (run row21924Orientation.signs 1 0x8543) = box21924_7_gram2_run0 :=
  box21924_7_gram2_run0_eq

def box21924_7_gram2 : Tree 12 := .close 1 0x8543
private theorem box21924_7_gram2_checked : box21924_7_gram2.checkToFrom row21924Orientation.signs (fun _ => false) box21924_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box21924_7_gram2_run (by decide +kernel)

private def box21924_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_7_gram1_right.bind (run row21924Orientation.signs 20 0xb094b054548390839843805194b0b4a0946098408540b084a084b054814390438043a05140319460))).map Grid.toRows)
private def box21924_7_gram3_run0 : Option (Grid 12) := box21924_7_gram3_run0Rows.map Grid.ofRows
private theorem box21924_7_gram3_run0_eq : (box21924_7_gram1_right.bind (run row21924Orientation.signs 20 0xb094b054548390839843805194b0b4a0946098408540b084a084b054814390438043a05140319460)) = box21924_7_gram3_run0 := by decide +kernel

private theorem box21924_7_gram3_run : box21924_7_gram1_right.bind (run row21924Orientation.signs 20 0xb094b054548390839843805194b0b4a0946098408540b084a084b054814390438043a05140319460) = box21924_7_gram3_run0 :=
  box21924_7_gram3_run0_eq

def box21924_7_gram3 : Tree 12 := .close 20 0xb094b054548390839843805194b0b4a0946098408540b084a084b054814390438043a05140319460
private theorem box21924_7_gram3_checked : box21924_7_gram3.checkToFrom row21924Orientation.signs (fun _ => false) box21924_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box21924_7_gram3_run (by decide +kernel)

def box21924_7_gram1 : Tree 12 := .split 19 0x9043a5329460b4a8b8548051a3414031b4a88574b8544351b051b4a854878574b87185415431 3 4 (95186239023842) box21924_7_gram2 box21924_7_gram3
private theorem box21924_7_gram1_checked : box21924_7_gram1.checkToFrom row21924Orientation.signs (fun _ => false) box21924_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box21924_7_gram1_run box21924_7_gram1_left_eq box21924_7_gram1_right_eq box21924_7_gram2_checked box21924_7_gram3_checked

private def box21924_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_7_gram0_right.bind (run row21924Orientation.signs 15 0x321021532130321073842153213032102153a051213032102153a532a341))).map Grid.toRows)
private def box21924_7_gram4_run0 : Option (Grid 12) := box21924_7_gram4_run0Rows.map Grid.ofRows
private theorem box21924_7_gram4_run0_eq : (box21924_7_gram0_right.bind (run row21924Orientation.signs 15 0x321021532130321073842153213032102153a051213032102153a532a341)) = box21924_7_gram4_run0 := by decide +kernel

private theorem box21924_7_gram4_run : box21924_7_gram0_right.bind (run row21924Orientation.signs 15 0x321021532130321073842153213032102153a051213032102153a532a341) = box21924_7_gram4_run0 :=
  box21924_7_gram4_run0_eq

private def box21924_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_7_gram4_run0 0 0 3 4 (142948400496783) false).map Grid.toRows)
private def box21924_7_gram4_left : Option (Grid 12) := box21924_7_gram4_leftRows.map Grid.ofRows
private theorem box21924_7_gram4_left_eq : splitChild? row21924Orientation.signs box21924_7_gram4_run0 0 0 3 4 (142948400496783) false = box21924_7_gram4_left := by decide +kernel

private def box21924_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_7_gram4_run0 0 0 3 4 (142948400496783) true).map Grid.toRows)
private def box21924_7_gram4_right : Option (Grid 12) := box21924_7_gram4_rightRows.map Grid.ofRows
private theorem box21924_7_gram4_right_eq : splitChild? row21924Orientation.signs box21924_7_gram4_run0 0 0 3 4 (142948400496783) true = box21924_7_gram4_right := by decide +kernel

private def box21924_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_7_gram4_left.bind (run row21924Orientation.signs 26 0x95b797b5978497819460984097a89543914360a2a9609460a9409840b375a27360a2753294607384a084a2738043a34154314031))).map Grid.toRows)
private def box21924_7_gram5_run0 : Option (Grid 12) := box21924_7_gram5_run0Rows.map Grid.ofRows
private theorem box21924_7_gram5_run0_eq : (box21924_7_gram4_left.bind (run row21924Orientation.signs 26 0x95b797b5978497819460984097a89543914360a2a9609460a9409840b375a27360a2753294607384a084a2738043a34154314031)) = box21924_7_gram5_run0 := by decide +kernel

private theorem box21924_7_gram5_run : box21924_7_gram4_left.bind (run row21924Orientation.signs 26 0x95b797b5978497819460984097a89543914360a2a9609460a9409840b375a27360a2753294607384a084a2738043a34154314031) = box21924_7_gram5_run0 :=
  box21924_7_gram5_run0_eq

private def box21924_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_7_gram5_run0 0 0 3 4 (130349824676856) false).map Grid.toRows)
private def box21924_7_gram5_left : Option (Grid 12) := box21924_7_gram5_leftRows.map Grid.ofRows
private theorem box21924_7_gram5_left_eq : splitChild? row21924Orientation.signs box21924_7_gram5_run0 0 0 3 4 (130349824676856) false = box21924_7_gram5_left := by decide +kernel

private def box21924_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_7_gram5_run0 0 0 3 4 (130349824676856) true).map Grid.toRows)
private def box21924_7_gram5_right : Option (Grid 12) := box21924_7_gram5_rightRows.map Grid.ofRows
private theorem box21924_7_gram5_right_eq : splitChild? row21924Orientation.signs box21924_7_gram5_run0 0 0 3 4 (130349824676856) true = box21924_7_gram5_right := by decide +kernel

private def box21924_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_7_gram5_left.bind (run row21924Orientation.signs 32 0x94535481946095ba85ba53baa5b9a3b9b3a995b7a9b5b8a49784b893b493954360a2b4a09460a9409840a640a5b9a3b9b3a995b7a9b5b3759784b054a273954360a2a5327532b4a09460a94098407384a084b054a273b04390438043a541a34154314031))).map Grid.toRows)
private def box21924_7_gram6_run0 : Option (Grid 12) := box21924_7_gram6_run0Rows.map Grid.ofRows
private theorem box21924_7_gram6_run0_eq : (box21924_7_gram5_left.bind (run row21924Orientation.signs 32 0x94535481946095ba85ba53baa5b9a3b9b3a995b7a9b5b8a49784b893b493954360a2b4a09460a9409840a640a5b9a3b9b3a995b7a9b5b3759784b054a273954360a2a5327532b4a09460a94098407384a084b054a273b04390438043a541a34154314031)) = box21924_7_gram6_run0 := by decide +kernel

private def box21924_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_7_gram6_run0.bind (run row21924Orientation.signs 18 0x94535481946095ba85ba53baa5b9a3b9b3a995b7a9b5b8a49784b893b493954360a2b4a0))).map Grid.toRows)
private def box21924_7_gram6_run32 : Option (Grid 12) := box21924_7_gram6_run32Rows.map Grid.ofRows
private theorem box21924_7_gram6_run32_eq : (box21924_7_gram6_run0.bind (run row21924Orientation.signs 18 0x94535481946095ba85ba53baa5b9a3b9b3a995b7a9b5b8a49784b893b493954360a2b4a0)) = box21924_7_gram6_run32 := by decide +kernel

private theorem box21924_7_gram6_run : box21924_7_gram5_left.bind (run row21924Orientation.signs 50 0x94535481946095ba85ba53baa5b9a3b9b3a995b7a9b5b8a49784b893b493954360a2b4a09460a9409840a640a5b9a3b9b3a995b7a9b5b3759784b054a273954360a2a5327532b4a09460a94098407384a084b054a273b04390438043a541a34154314031) = box21924_7_gram6_run32 :=
  run_from_eq row21924Orientation.signs 32 18 0x94535481946095ba85ba53baa5b9a3b9b3a995b7a9b5b8a49784b893b493954360a2b4a09460a9409840a640a5b9a3b9b3a995b7a9b5b3759784b054a273954360a2a5327532b4a09460a94098407384a084b054a273b04390438043a541a34154314031 box21924_7_gram6_run0_eq (box21924_7_gram6_run32_eq)

def box21924_7_gram6 : Tree 12 := .close 50 0x94535481946095ba85ba53baa5b9a3b9b3a995b7a9b5b8a49784b893b493954360a2b4a09460a9409840a640a5b9a3b9b3a995b7a9b5b3759784b054a273954360a2a5327532b4a09460a94098407384a084b054a273b04390438043a541a34154314031
private theorem box21924_7_gram6_checked : box21924_7_gram6.checkToFrom row21924Orientation.signs (fun _ => false) box21924_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box21924_7_gram6_run (by decide +kernel)

private def box21924_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_7_gram5_right.bind (run row21924Orientation.signs 1 0x8043))).map Grid.toRows)
private def box21924_7_gram7_run0 : Option (Grid 12) := box21924_7_gram7_run0Rows.map Grid.ofRows
private theorem box21924_7_gram7_run0_eq : (box21924_7_gram5_right.bind (run row21924Orientation.signs 1 0x8043)) = box21924_7_gram7_run0 := by decide +kernel

private theorem box21924_7_gram7_run : box21924_7_gram5_right.bind (run row21924Orientation.signs 1 0x8043) = box21924_7_gram7_run0 :=
  box21924_7_gram7_run0_eq

def box21924_7_gram7 : Tree 12 := .close 1 0x8043
private theorem box21924_7_gram7_checked : box21924_7_gram7.checkToFrom row21924Orientation.signs (fun _ => false) box21924_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box21924_7_gram7_run (by decide +kernel)

def box21924_7_gram5 : Tree 12 := .split 26 0x95b797b5978497819460984097a89543914360a2a9609460a9409840b375a27360a2753294607384a084a2738043a34154314031 3 4 (130349824676856) box21924_7_gram6 box21924_7_gram7
private theorem box21924_7_gram5_checked : box21924_7_gram5.checkToFrom row21924Orientation.signs (fun _ => false) box21924_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box21924_7_gram5_run box21924_7_gram5_left_eq box21924_7_gram5_right_eq box21924_7_gram6_checked box21924_7_gram7_checked

private def box21924_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_7_gram4_right.bind (run row21924Orientation.signs 1 0x8043))).map Grid.toRows)
private def box21924_7_gram8_run0 : Option (Grid 12) := box21924_7_gram8_run0Rows.map Grid.ofRows
private theorem box21924_7_gram8_run0_eq : (box21924_7_gram4_right.bind (run row21924Orientation.signs 1 0x8043)) = box21924_7_gram8_run0 := by decide +kernel

private theorem box21924_7_gram8_run : box21924_7_gram4_right.bind (run row21924Orientation.signs 1 0x8043) = box21924_7_gram8_run0 :=
  box21924_7_gram8_run0_eq

def box21924_7_gram8 : Tree 12 := .close 1 0x8043
private theorem box21924_7_gram8_checked : box21924_7_gram8.checkToFrom row21924Orientation.signs (fun _ => false) box21924_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box21924_7_gram8_run (by decide +kernel)

def box21924_7_gram4 : Tree 12 := .split 15 0x321021532130321073842153213032102153a051213032102153a532a341 3 4 (142948400496783) box21924_7_gram5 box21924_7_gram8
private theorem box21924_7_gram4_checked : box21924_7_gram4.checkToFrom row21924Orientation.signs (fun _ => false) box21924_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box21924_7_gram4_run box21924_7_gram4_left_eq box21924_7_gram4_right_eq box21924_7_gram5_checked box21924_7_gram8_checked

def box21924_7_gram0 : Tree 12 := .split 16 0xb4a153719510b17571a4a1845031502121303210a18721535371853121303210 3 4 (117751248856929) box21924_7_gram1 box21924_7_gram4
private theorem box21924_7_gram0_checked : box21924_7_gram0.checkToFrom row21924Orientation.signs (fun _ => false) box21924_7_start = true :=
  Tree.checkToFrom_split_eq box21924_7_gram0_run box21924_7_gram0_left_eq box21924_7_gram0_right_eq box21924_7_gram1_checked box21924_7_gram4_checked

def box21924_7 : CoherenceTree 12 := .box box21924_7_gram0

theorem box21924_7_checked : box21924_7.withAngles row21924Pattern row21924Orientation.signs row21924Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21924Pattern) (s := row21924Orientation.signs) (cuts := row21924Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box21924_7_gram0)
    box21924_7_start_eq box21924_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
