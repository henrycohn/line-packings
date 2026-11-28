module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12157 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12157_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12157Pattern row12157Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box12157_10_start : Option (Grid 12) := box12157_10_startRows.map Grid.ofRows
private theorem box12157_10_start_eq : (some (angleStart row12157Pattern row12157Cuts (207482242207841, 207851678114774))) = box12157_10_start := by decide +kernel

private def box12157_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_10_start.bind (run row12157Orientation.signs 15 0x60523210a7b964b9b5a997b69576506221303210b69797b6b4a6b2962130))).map Grid.toRows)
private def box12157_10_gram0_run0 : Option (Grid 12) := box12157_10_gram0_run0Rows.map Grid.ofRows
private theorem box12157_10_gram0_run0_eq : (box12157_10_start.bind (run row12157Orientation.signs 15 0x60523210a7b964b9b5a997b69576506221303210b69797b6b4a6b2962130)) = box12157_10_gram0_run0 := by decide +kernel

private theorem box12157_10_gram0_run : box12157_10_start.bind (run row12157Orientation.signs 15 0x60523210a7b964b9b5a997b69576506221303210b69797b6b4a6b2962130) = box12157_10_gram0_run0 :=
  box12157_10_gram0_run0_eq

private def box12157_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_10_gram0_run0 0 0 5 11 (-131203113459277) false).map Grid.toRows)
private def box12157_10_gram0_left : Option (Grid 12) := box12157_10_gram0_leftRows.map Grid.ofRows
private theorem box12157_10_gram0_left_eq : splitChild? row12157Orientation.signs box12157_10_gram0_run0 0 0 5 11 (-131203113459277) false = box12157_10_gram0_left := by decide +kernel

private def box12157_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_10_gram0_run0 0 0 5 11 (-131203113459277) true).map Grid.toRows)
private def box12157_10_gram0_right : Option (Grid 12) := box12157_10_gram0_rightRows.map Grid.ofRows
private theorem box12157_10_gram0_right_eq : splitChild? row12157Orientation.signs box12157_10_gram0_run0 0 0 5 11 (-131203113459277) true = box12157_10_gram0_right := by decide +kernel

private def box12157_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_10_gram0_left.bind (run row12157Orientation.signs 1 0xb375))).map Grid.toRows)
private def box12157_10_gram1_run0 : Option (Grid 12) := box12157_10_gram1_run0Rows.map Grid.ofRows
private theorem box12157_10_gram1_run0_eq : (box12157_10_gram0_left.bind (run row12157Orientation.signs 1 0xb375)) = box12157_10_gram1_run0 := by decide +kernel

private theorem box12157_10_gram1_run : box12157_10_gram0_left.bind (run row12157Orientation.signs 1 0xb375) = box12157_10_gram1_run0 :=
  box12157_10_gram1_run0_eq

private def box12157_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_10_gram1_run0 0 0 5 11 (-169527395787026) false).map Grid.toRows)
private def box12157_10_gram1_left : Option (Grid 12) := box12157_10_gram1_leftRows.map Grid.ofRows
private theorem box12157_10_gram1_left_eq : splitChild? row12157Orientation.signs box12157_10_gram1_run0 0 0 5 11 (-169527395787026) false = box12157_10_gram1_left := by decide +kernel

private def box12157_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_10_gram1_run0 0 0 5 11 (-169527395787026) true).map Grid.toRows)
private def box12157_10_gram1_right : Option (Grid 12) := box12157_10_gram1_rightRows.map Grid.ofRows
private theorem box12157_10_gram1_right_eq : splitChild? row12157Orientation.signs box12157_10_gram1_run0 0 0 5 11 (-169527395787026) true = box12157_10_gram1_right := by decide +kernel

private def box12157_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_10_gram1_left.bind (run row12157Orientation.signs 13 0x32412130431032b84086b2a5a29542958465608264a995b686b5))).map Grid.toRows)
private def box12157_10_gram2_run0 : Option (Grid 12) := box12157_10_gram2_run0Rows.map Grid.ofRows
private theorem box12157_10_gram2_run0_eq : (box12157_10_gram1_left.bind (run row12157Orientation.signs 13 0x32412130431032b84086b2a5a29542958465608264a995b686b5)) = box12157_10_gram2_run0 := by decide +kernel

private theorem box12157_10_gram2_run : box12157_10_gram1_left.bind (run row12157Orientation.signs 13 0x32412130431032b84086b2a5a29542958465608264a995b686b5) = box12157_10_gram2_run0 :=
  box12157_10_gram2_run0_eq

def box12157_10_gram2 : Tree 12 := .close 13 0x32412130431032b84086b2a5a29542958465608264a995b686b5
private theorem box12157_10_gram2_checked : box12157_10_gram2.checkToFrom row12157Orientation.signs (fun _ => false) box12157_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box12157_10_gram2_run (by decide +kernel)

private def box12157_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_10_gram1_right.bind (run row12157Orientation.signs 1 0x53b8))).map Grid.toRows)
private def box12157_10_gram3_run0 : Option (Grid 12) := box12157_10_gram3_run0Rows.map Grid.ofRows
private theorem box12157_10_gram3_run0_eq : (box12157_10_gram1_right.bind (run row12157Orientation.signs 1 0x53b8)) = box12157_10_gram3_run0 := by decide +kernel

private theorem box12157_10_gram3_run : box12157_10_gram1_right.bind (run row12157Orientation.signs 1 0x53b8) = box12157_10_gram3_run0 :=
  box12157_10_gram3_run0_eq

private def box12157_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_10_gram3_run0 0 0 6 11 (51883833058347) false).map Grid.toRows)
private def box12157_10_gram3_left : Option (Grid 12) := box12157_10_gram3_leftRows.map Grid.ofRows
private theorem box12157_10_gram3_left_eq : splitChild? row12157Orientation.signs box12157_10_gram3_run0 0 0 6 11 (51883833058347) false = box12157_10_gram3_left := by decide +kernel

private def box12157_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_10_gram3_run0 0 0 6 11 (51883833058347) true).map Grid.toRows)
private def box12157_10_gram3_right : Option (Grid 12) := box12157_10_gram3_rightRows.map Grid.ofRows
private theorem box12157_10_gram3_right_eq : splitChild? row12157Orientation.signs box12157_10_gram3_run0 0 0 6 11 (51883833058347) true = box12157_10_gram3_right := by decide +kernel

private def box12157_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_10_gram3_left.bind (run row12157Orientation.signs 4 0xb4a964a9a9b695b6))).map Grid.toRows)
private def box12157_10_gram4_run0 : Option (Grid 12) := box12157_10_gram4_run0Rows.map Grid.ofRows
private theorem box12157_10_gram4_run0_eq : (box12157_10_gram3_left.bind (run row12157Orientation.signs 4 0xb4a964a9a9b695b6)) = box12157_10_gram4_run0 := by decide +kernel

private theorem box12157_10_gram4_run : box12157_10_gram3_left.bind (run row12157Orientation.signs 4 0xb4a964a9a9b695b6) = box12157_10_gram4_run0 :=
  box12157_10_gram4_run0_eq

private def box12157_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_10_gram4_run0 0 0 5 11 (-150365254623152) false).map Grid.toRows)
private def box12157_10_gram4_left : Option (Grid 12) := box12157_10_gram4_leftRows.map Grid.ofRows
private theorem box12157_10_gram4_left_eq : splitChild? row12157Orientation.signs box12157_10_gram4_run0 0 0 5 11 (-150365254623152) false = box12157_10_gram4_left := by decide +kernel

private def box12157_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_10_gram4_run0 0 0 5 11 (-150365254623152) true).map Grid.toRows)
private def box12157_10_gram4_right : Option (Grid 12) := box12157_10_gram4_rightRows.map Grid.ofRows
private theorem box12157_10_gram4_right_eq : splitChild? row12157Orientation.signs box12157_10_gram4_run0 0 0 5 11 (-150365254623152) true = box12157_10_gram4_right := by decide +kernel

private def box12157_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_10_gram4_left.bind (run row12157Orientation.signs 32 0x219892b68265b293218381638653925393b291b261b293626352b13221306120321095ba32b8b2a58265b1838173865363522130321032b8a2b687a586a563a5b2a5a2852130a3b853b832b8a8b5b375b265))).map Grid.toRows)
private def box12157_10_gram5_run0 : Option (Grid 12) := box12157_10_gram5_run0Rows.map Grid.ofRows
private theorem box12157_10_gram5_run0_eq : (box12157_10_gram4_left.bind (run row12157Orientation.signs 32 0x219892b68265b293218381638653925393b291b261b293626352b13221306120321095ba32b8b2a58265b1838173865363522130321032b8a2b687a586a563a5b2a5a2852130a3b853b832b8a8b5b375b265)) = box12157_10_gram5_run0 := by decide +kernel

private def box12157_10_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_10_gram5_run0.bind (run row12157Orientation.signs 9 0x219892b68265b293218381638653925393b2))).map Grid.toRows)
private def box12157_10_gram5_run32 : Option (Grid 12) := box12157_10_gram5_run32Rows.map Grid.ofRows
private theorem box12157_10_gram5_run32_eq : (box12157_10_gram5_run0.bind (run row12157Orientation.signs 9 0x219892b68265b293218381638653925393b2)) = box12157_10_gram5_run32 := by decide +kernel

private theorem box12157_10_gram5_run : box12157_10_gram4_left.bind (run row12157Orientation.signs 41 0x219892b68265b293218381638653925393b291b261b293626352b13221306120321095ba32b8b2a58265b1838173865363522130321032b8a2b687a586a563a5b2a5a2852130a3b853b832b8a8b5b375b265) = box12157_10_gram5_run32 :=
  run_from_eq row12157Orientation.signs 32 9 0x219892b68265b293218381638653925393b291b261b293626352b13221306120321095ba32b8b2a58265b1838173865363522130321032b8a2b687a586a563a5b2a5a2852130a3b853b832b8a8b5b375b265 box12157_10_gram5_run0_eq (box12157_10_gram5_run32_eq)

def box12157_10_gram5 : Tree 12 := .close 41 0x219892b68265b293218381638653925393b291b261b293626352b13221306120321095ba32b8b2a58265b1838173865363522130321032b8a2b687a586a563a5b2a5a2852130a3b853b832b8a8b5b375b265
private theorem box12157_10_gram5_checked : box12157_10_gram5.checkToFrom row12157Orientation.signs (fun _ => false) box12157_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box12157_10_gram5_run (by decide +kernel)

private def box12157_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_10_gram4_right.bind (run row12157Orientation.signs 32 0x21b99265b164b293b1839563816361b2b3926392935263522130321053b8329593656194b173b362635221306120321091b2639221303210b18381732130329893b587a5b295936595ba86a9a8b5b265))).map Grid.toRows)
private def box12157_10_gram6_run0 : Option (Grid 12) := box12157_10_gram6_run0Rows.map Grid.ofRows
private theorem box12157_10_gram6_run0_eq : (box12157_10_gram4_right.bind (run row12157Orientation.signs 32 0x21b99265b164b293b1839563816361b2b3926392935263522130321053b8329593656194b173b362635221306120321091b2639221303210b18381732130329893b587a5b295936595ba86a9a8b5b265)) = box12157_10_gram6_run0 := by decide +kernel

private def box12157_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_10_gram6_run0.bind (run row12157Orientation.signs 8 0x21b99265b164b293b1839563816361b2))).map Grid.toRows)
private def box12157_10_gram6_run32 : Option (Grid 12) := box12157_10_gram6_run32Rows.map Grid.ofRows
private theorem box12157_10_gram6_run32_eq : (box12157_10_gram6_run0.bind (run row12157Orientation.signs 8 0x21b99265b164b293b1839563816361b2)) = box12157_10_gram6_run32 := by decide +kernel

private theorem box12157_10_gram6_run : box12157_10_gram4_right.bind (run row12157Orientation.signs 40 0x21b99265b164b293b1839563816361b2b3926392935263522130321053b8329593656194b173b362635221306120321091b2639221303210b18381732130329893b587a5b295936595ba86a9a8b5b265) = box12157_10_gram6_run32 :=
  run_from_eq row12157Orientation.signs 32 8 0x21b99265b164b293b1839563816361b2b3926392935263522130321053b8329593656194b173b362635221306120321091b2639221303210b18381732130329893b587a5b295936595ba86a9a8b5b265 box12157_10_gram6_run0_eq (box12157_10_gram6_run32_eq)

def box12157_10_gram6 : Tree 12 := .close 40 0x21b99265b164b293b1839563816361b2b3926392935263522130321053b8329593656194b173b362635221306120321091b2639221303210b18381732130329893b587a5b295936595ba86a9a8b5b265
private theorem box12157_10_gram6_checked : box12157_10_gram6.checkToFrom row12157Orientation.signs (fun _ => false) box12157_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box12157_10_gram6_run (by decide +kernel)

def box12157_10_gram4 : Tree 12 := .split 4 0xb4a964a9a9b695b6 5 11 (-150365254623152) box12157_10_gram5 box12157_10_gram6
private theorem box12157_10_gram4_checked : box12157_10_gram4.checkToFrom row12157Orientation.signs (fun _ => false) box12157_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box12157_10_gram4_run box12157_10_gram4_left_eq box12157_10_gram4_right_eq box12157_10_gram5_checked box12157_10_gram6_checked

private def box12157_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_10_gram3_right.bind (run row12157Orientation.signs 12 0x3120219797b672969265326595bab6a963b7a9b695b6b9a6))).map Grid.toRows)
private def box12157_10_gram7_run0 : Option (Grid 12) := box12157_10_gram7_run0Rows.map Grid.ofRows
private theorem box12157_10_gram7_run0_eq : (box12157_10_gram3_right.bind (run row12157Orientation.signs 12 0x3120219797b672969265326595bab6a963b7a9b695b6b9a6)) = box12157_10_gram7_run0 := by decide +kernel

private theorem box12157_10_gram7_run : box12157_10_gram3_right.bind (run row12157Orientation.signs 12 0x3120219797b672969265326595bab6a963b7a9b695b6b9a6) = box12157_10_gram7_run0 :=
  box12157_10_gram7_run0_eq

def box12157_10_gram7 : Tree 12 := .close 12 0x3120219797b672969265326595bab6a963b7a9b695b6b9a6
private theorem box12157_10_gram7_checked : box12157_10_gram7.checkToFrom row12157Orientation.signs (fun _ => false) box12157_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box12157_10_gram7_run (by decide +kernel)

def box12157_10_gram3 : Tree 12 := .split 1 0x53b8 6 11 (51883833058347) box12157_10_gram4 box12157_10_gram7
private theorem box12157_10_gram3_checked : box12157_10_gram3.checkToFrom row12157Orientation.signs (fun _ => false) box12157_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box12157_10_gram3_run box12157_10_gram3_left_eq box12157_10_gram3_right_eq box12157_10_gram4_checked box12157_10_gram7_checked

def box12157_10_gram1 : Tree 12 := .split 1 0xb375 5 11 (-169527395787026) box12157_10_gram2 box12157_10_gram3
private theorem box12157_10_gram1_checked : box12157_10_gram1.checkToFrom row12157Orientation.signs (fun _ => false) box12157_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box12157_10_gram1_run box12157_10_gram1_left_eq box12157_10_gram1_right_eq box12157_10_gram2_checked box12157_10_gram3_checked

private def box12157_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_10_gram0_right.bind (run row12157Orientation.signs 16 0x219393829362635293212130321091722130321072952130329893b5936595ba))).map Grid.toRows)
private def box12157_10_gram8_run0 : Option (Grid 12) := box12157_10_gram8_run0Rows.map Grid.ofRows
private theorem box12157_10_gram8_run0_eq : (box12157_10_gram0_right.bind (run row12157Orientation.signs 16 0x219393829362635293212130321091722130321072952130329893b5936595ba)) = box12157_10_gram8_run0 := by decide +kernel

private theorem box12157_10_gram8_run : box12157_10_gram0_right.bind (run row12157Orientation.signs 16 0x219393829362635293212130321091722130321072952130329893b5936595ba) = box12157_10_gram8_run0 :=
  box12157_10_gram8_run0_eq

def box12157_10_gram8 : Tree 12 := .close 16 0x219393829362635293212130321091722130321072952130329893b5936595ba
private theorem box12157_10_gram8_checked : box12157_10_gram8.checkToFrom row12157Orientation.signs (fun _ => false) box12157_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box12157_10_gram8_run (by decide +kernel)

def box12157_10_gram0 : Tree 12 := .split 15 0x60523210a7b964b9b5a997b69576506221303210b69797b6b4a6b2962130 5 11 (-131203113459277) box12157_10_gram1 box12157_10_gram8
private theorem box12157_10_gram0_checked : box12157_10_gram0.checkToFrom row12157Orientation.signs (fun _ => false) box12157_10_start = true :=
  Tree.checkToFrom_split_eq box12157_10_gram0_run box12157_10_gram0_left_eq box12157_10_gram0_right_eq box12157_10_gram1_checked box12157_10_gram8_checked

def box12157_10 : CoherenceTree 12 := .box box12157_10_gram0

theorem box12157_10_checked : box12157_10.withAngles row12157Pattern row12157Orientation.signs row12157Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12157Pattern) (s := row12157Orientation.signs) (cuts := row12157Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box12157_10_gram0)
    box12157_10_start_eq box12157_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
