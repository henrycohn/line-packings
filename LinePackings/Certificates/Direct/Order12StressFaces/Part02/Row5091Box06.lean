module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5091Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5091Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5091 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5091_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5091Pattern row5091Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box5091_6_start : Option (Grid 12) := box5091_6_startRows.map Grid.ofRows
private theorem box5091_6_start_eq : (some (angleStart row5091Pattern row5091Cuts (206004498580110, 206373934487043))) = box5091_6_start := by decide +kernel

private def box5091_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_start.bind (run row5091Orientation.signs 8 0x65b23261403121303210b5a974835163438132612130))).map Grid.toRows)
private def box5091_6_gram0_run0 : Option (Grid 12) := box5091_6_gram0_run0Rows.map Grid.ofRows
private theorem box5091_6_gram0_run0_eq : (box5091_6_start.bind (run row5091Orientation.signs 8 0x65b23261403121303210b5a974835163438132612130)) = box5091_6_gram0_run0 := by decide +kernel

private def box5091_6_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram0_run0.bind (run row5091Orientation.signs 3 0x65b232614031))).map Grid.toRows)
private def box5091_6_gram0_run8 : Option (Grid 12) := box5091_6_gram0_run8Rows.map Grid.ofRows
private theorem box5091_6_gram0_run8_eq : (box5091_6_gram0_run0.bind (run row5091Orientation.signs 3 0x65b232614031)) = box5091_6_gram0_run8 := by decide +kernel

private theorem box5091_6_gram0_run : box5091_6_start.bind (run row5091Orientation.signs 11 0x65b23261403121303210b5a974835163438132612130) = box5091_6_gram0_run8 :=
  run_from_eq row5091Orientation.signs 8 3 0x65b23261403121303210b5a974835163438132612130 box5091_6_gram0_run0_eq (box5091_6_gram0_run8_eq)

private def box5091_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_6_gram0_run8 0 0 6 7 (119159984888251) false).map Grid.toRows)
private def box5091_6_gram0_left : Option (Grid 12) := box5091_6_gram0_leftRows.map Grid.ofRows
private theorem box5091_6_gram0_left_eq : splitChild? row5091Orientation.signs box5091_6_gram0_run8 0 0 6 7 (119159984888251) false = box5091_6_gram0_left := by decide +kernel

private def box5091_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_6_gram0_run8 0 0 6 7 (119159984888251) true).map Grid.toRows)
private def box5091_6_gram0_right : Option (Grid 12) := box5091_6_gram0_rightRows.map Grid.ofRows
private theorem box5091_6_gram0_right_eq : splitChild? row5091Orientation.signs box5091_6_gram0_run8 0 0 6 7 (119159984888251) true = box5091_6_gram0_right := by decide +kernel

private def box5091_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram0_left.bind (run row5091Orientation.signs 7 0x213032102130321032b7b3762130))).map Grid.toRows)
private def box5091_6_gram1_run0 : Option (Grid 12) := box5091_6_gram1_run0Rows.map Grid.ofRows
private theorem box5091_6_gram1_run0_eq : (box5091_6_gram0_left.bind (run row5091Orientation.signs 7 0x213032102130321032b7b3762130)) = box5091_6_gram1_run0 := by decide +kernel

private theorem box5091_6_gram1_run : box5091_6_gram0_left.bind (run row5091Orientation.signs 7 0x213032102130321032b7b3762130) = box5091_6_gram1_run0 :=
  box5091_6_gram1_run0_eq

private def box5091_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_6_gram1_run0 0 0 5 6 (104125013520710) false).map Grid.toRows)
private def box5091_6_gram1_left : Option (Grid 12) := box5091_6_gram1_leftRows.map Grid.ofRows
private theorem box5091_6_gram1_left_eq : splitChild? row5091Orientation.signs box5091_6_gram1_run0 0 0 5 6 (104125013520710) false = box5091_6_gram1_left := by decide +kernel

private def box5091_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_6_gram1_run0 0 0 5 6 (104125013520710) true).map Grid.toRows)
private def box5091_6_gram1_right : Option (Grid 12) := box5091_6_gram1_rightRows.map Grid.ofRows
private theorem box5091_6_gram1_right_eq : splitChild? row5091Orientation.signs box5091_6_gram1_run0 0 0 5 6 (104125013520710) true = box5091_6_gram1_right := by decide +kernel

private theorem box5091_6_gram2_run : box5091_6_gram1_left.bind (run row5091Orientation.signs 0 0x0) = box5091_6_gram1_left :=
  run_from_zero row5091Orientation.signs 0 box5091_6_gram1_left

private def box5091_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_6_gram1_left 0 0 6 7 (76894797125870) false).map Grid.toRows)
private def box5091_6_gram2_left : Option (Grid 12) := box5091_6_gram2_leftRows.map Grid.ofRows
private theorem box5091_6_gram2_left_eq : splitChild? row5091Orientation.signs box5091_6_gram1_left 0 0 6 7 (76894797125870) false = box5091_6_gram2_left := by decide +kernel

private def box5091_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_6_gram1_left 0 0 6 7 (76894797125870) true).map Grid.toRows)
private def box5091_6_gram2_right : Option (Grid 12) := box5091_6_gram2_rightRows.map Grid.ofRows
private theorem box5091_6_gram2_right_eq : splitChild? row5091Orientation.signs box5091_6_gram1_left 0 0 6 7 (76894797125870) true = box5091_6_gram2_right := by decide +kernel

private def box5091_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram2_left.bind (run row5091Orientation.signs 2 0x20636072))).map Grid.toRows)
private def box5091_6_gram3_run0 : Option (Grid 12) := box5091_6_gram3_run0Rows.map Grid.ofRows
private theorem box5091_6_gram3_run0_eq : (box5091_6_gram2_left.bind (run row5091Orientation.signs 2 0x20636072)) = box5091_6_gram3_run0 := by decide +kernel

private theorem box5091_6_gram3_run : box5091_6_gram2_left.bind (run row5091Orientation.signs 2 0x20636072) = box5091_6_gram3_run0 :=
  box5091_6_gram3_run0_eq

def box5091_6_gram3 : Tree 12 := .close 2 0x20636072
private theorem box5091_6_gram3_checked : box5091_6_gram3.checkToFrom row5091Orientation.signs (fun _ => false) box5091_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box5091_6_gram3_run (by decide +kernel)

private def box5091_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram2_right.bind (run row5091Orientation.signs 8 0x3120217661736172716271323210726371b2b132213032107263213032b7b3723210b173213032b7b376))).map Grid.toRows)
private def box5091_6_gram4_run0 : Option (Grid 12) := box5091_6_gram4_run0Rows.map Grid.ofRows
private theorem box5091_6_gram4_run0_eq : (box5091_6_gram2_right.bind (run row5091Orientation.signs 8 0x3120217661736172716271323210726371b2b132213032107263213032b7b3723210b173213032b7b376)) = box5091_6_gram4_run0 := by decide +kernel

private def box5091_6_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram4_run0.bind (run row5091Orientation.signs 8 0x3120217661736172716271323210726371b2b132213032107263))).map Grid.toRows)
private def box5091_6_gram4_run8 : Option (Grid 12) := box5091_6_gram4_run8Rows.map Grid.ofRows
private theorem box5091_6_gram4_run8_eq : (box5091_6_gram4_run0.bind (run row5091Orientation.signs 8 0x3120217661736172716271323210726371b2b132213032107263)) = box5091_6_gram4_run8 := by decide +kernel

private def box5091_6_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram4_run8.bind (run row5091Orientation.signs 5 0x31202176617361727162))).map Grid.toRows)
private def box5091_6_gram4_run16 : Option (Grid 12) := box5091_6_gram4_run16Rows.map Grid.ofRows
private theorem box5091_6_gram4_run16_eq : (box5091_6_gram4_run8.bind (run row5091Orientation.signs 5 0x31202176617361727162)) = box5091_6_gram4_run16 := by decide +kernel

private theorem box5091_6_gram4_run : box5091_6_gram2_right.bind (run row5091Orientation.signs 21 0x3120217661736172716271323210726371b2b132213032107263213032b7b3723210b173213032b7b376) = box5091_6_gram4_run16 :=
  run_from_eq row5091Orientation.signs 8 13 0x3120217661736172716271323210726371b2b132213032107263213032b7b3723210b173213032b7b376 box5091_6_gram4_run0_eq (run_from_eq row5091Orientation.signs 8 5 0x3120217661736172716271323210726371b2b132213032107263 box5091_6_gram4_run8_eq (box5091_6_gram4_run16_eq))

def box5091_6_gram4 : Tree 12 := .close 21 0x3120217661736172716271323210726371b2b132213032107263213032b7b3723210b173213032b7b376
private theorem box5091_6_gram4_checked : box5091_6_gram4.checkToFrom row5091Orientation.signs (fun _ => false) box5091_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box5091_6_gram4_run (by decide +kernel)

def box5091_6_gram2 : Tree 12 := .split 0 0x0 6 7 (76894797125870) box5091_6_gram3 box5091_6_gram4
private theorem box5091_6_gram2_checked : box5091_6_gram2.checkToFrom row5091Orientation.signs (fun _ => false) box5091_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box5091_6_gram2_run box5091_6_gram2_left_eq box5091_6_gram2_right_eq box5091_6_gram3_checked box5091_6_gram4_checked

private def box5091_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram1_right.bind (run row5091Orientation.signs 8 0x743174b0b45043505410b075b563b0637153516250626052603221303210))).map Grid.toRows)
private def box5091_6_gram5_run0 : Option (Grid 12) := box5091_6_gram5_run0Rows.map Grid.ofRows
private theorem box5091_6_gram5_run0_eq : (box5091_6_gram1_right.bind (run row5091Orientation.signs 8 0x743174b0b45043505410b075b563b0637153516250626052603221303210)) = box5091_6_gram5_run0 := by decide +kernel

private def box5091_6_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram5_run0.bind (run row5091Orientation.signs 7 0x743174b0b45043505410b075b563))).map Grid.toRows)
private def box5091_6_gram5_run8 : Option (Grid 12) := box5091_6_gram5_run8Rows.map Grid.ofRows
private theorem box5091_6_gram5_run8_eq : (box5091_6_gram5_run0.bind (run row5091Orientation.signs 7 0x743174b0b45043505410b075b563)) = box5091_6_gram5_run8 := by decide +kernel

private theorem box5091_6_gram5_run : box5091_6_gram1_right.bind (run row5091Orientation.signs 15 0x743174b0b45043505410b075b563b0637153516250626052603221303210) = box5091_6_gram5_run8 :=
  run_from_eq row5091Orientation.signs 8 7 0x743174b0b45043505410b075b563b0637153516250626052603221303210 box5091_6_gram5_run0_eq (box5091_6_gram5_run8_eq)

def box5091_6_gram5 : Tree 12 := .close 15 0x743174b0b45043505410b075b563b0637153516250626052603221303210
private theorem box5091_6_gram5_checked : box5091_6_gram5.checkToFrom row5091Orientation.signs (fun _ => false) box5091_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box5091_6_gram5_run (by decide +kernel)

def box5091_6_gram1 : Tree 12 := .split 7 0x213032102130321032b7b3762130 5 6 (104125013520710) box5091_6_gram2 box5091_6_gram5
private theorem box5091_6_gram1_checked : box5091_6_gram1.checkToFrom row5091Orientation.signs (fun _ => false) box5091_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box5091_6_gram1_run box5091_6_gram1_left_eq box5091_6_gram1_right_eq box5091_6_gram2_checked box5091_6_gram5_checked

private def box5091_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram0_right.bind (run row5091Orientation.signs 8 0x60323210213032103261213032103261213032108062603232612130321085a7a38782766572876232612130))).map Grid.toRows)
private def box5091_6_gram6_run0 : Option (Grid 12) := box5091_6_gram6_run0Rows.map Grid.ofRows
private theorem box5091_6_gram6_run0_eq : (box5091_6_gram0_right.bind (run row5091Orientation.signs 8 0x60323210213032103261213032103261213032108062603232612130321085a7a38782766572876232612130)) = box5091_6_gram6_run0 := by decide +kernel

private def box5091_6_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram6_run0.bind (run row5091Orientation.signs 8 0x60323210213032103261213032103261213032108062603232612130))).map Grid.toRows)
private def box5091_6_gram6_run8 : Option (Grid 12) := box5091_6_gram6_run8Rows.map Grid.ofRows
private theorem box5091_6_gram6_run8_eq : (box5091_6_gram6_run0.bind (run row5091Orientation.signs 8 0x60323210213032103261213032103261213032108062603232612130)) = box5091_6_gram6_run8 := by decide +kernel

private def box5091_6_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram6_run8.bind (run row5091Orientation.signs 6 0x603232102130321032612130))).map Grid.toRows)
private def box5091_6_gram6_run16 : Option (Grid 12) := box5091_6_gram6_run16Rows.map Grid.ofRows
private theorem box5091_6_gram6_run16_eq : (box5091_6_gram6_run8.bind (run row5091Orientation.signs 6 0x603232102130321032612130)) = box5091_6_gram6_run16 := by decide +kernel

private theorem box5091_6_gram6_run : box5091_6_gram0_right.bind (run row5091Orientation.signs 22 0x60323210213032103261213032103261213032108062603232612130321085a7a38782766572876232612130) = box5091_6_gram6_run16 :=
  run_from_eq row5091Orientation.signs 8 14 0x60323210213032103261213032103261213032108062603232612130321085a7a38782766572876232612130 box5091_6_gram6_run0_eq (run_from_eq row5091Orientation.signs 8 6 0x60323210213032103261213032103261213032108062603232612130 box5091_6_gram6_run8_eq (box5091_6_gram6_run16_eq))

private def box5091_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_6_gram6_run16 0 0 5 6 (75241774608890) false).map Grid.toRows)
private def box5091_6_gram6_left : Option (Grid 12) := box5091_6_gram6_leftRows.map Grid.ofRows
private theorem box5091_6_gram6_left_eq : splitChild? row5091Orientation.signs box5091_6_gram6_run16 0 0 5 6 (75241774608890) false = box5091_6_gram6_left := by decide +kernel

private def box5091_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_6_gram6_run16 0 0 5 6 (75241774608890) true).map Grid.toRows)
private def box5091_6_gram6_right : Option (Grid 12) := box5091_6_gram6_rightRows.map Grid.ofRows
private theorem box5091_6_gram6_right_eq : splitChild? row5091Orientation.signs box5091_6_gram6_run16 0 0 5 6 (75241774608890) true = box5091_6_gram6_right := by decide +kernel

private def box5091_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram6_left.bind (run row5091Orientation.signs 8 0x40314381816293b7b37676a5a6755063))).map Grid.toRows)
private def box5091_6_gram7_run0 : Option (Grid 12) := box5091_6_gram7_run0Rows.map Grid.ofRows
private theorem box5091_6_gram7_run0_eq : (box5091_6_gram6_left.bind (run row5091Orientation.signs 8 0x40314381816293b7b37676a5a6755063)) = box5091_6_gram7_run0 := by decide +kernel

private theorem box5091_6_gram7_run : box5091_6_gram6_left.bind (run row5091Orientation.signs 8 0x40314381816293b7b37676a5a6755063) = box5091_6_gram7_run0 :=
  box5091_6_gram7_run0_eq

private def box5091_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_6_gram7_run0 0 0 6 7 (146978905581990) false).map Grid.toRows)
private def box5091_6_gram7_left : Option (Grid 12) := box5091_6_gram7_leftRows.map Grid.ofRows
private theorem box5091_6_gram7_left_eq : splitChild? row5091Orientation.signs box5091_6_gram7_run0 0 0 6 7 (146978905581990) false = box5091_6_gram7_left := by decide +kernel

private def box5091_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_6_gram7_run0 0 0 6 7 (146978905581990) true).map Grid.toRows)
private def box5091_6_gram7_right : Option (Grid 12) := box5091_6_gram7_rightRows.map Grid.ofRows
private theorem box5091_6_gram7_right_eq : splitChild? row5091Orientation.signs box5091_6_gram7_run0 0 0 6 7 (146978905581990) true = box5091_6_gram7_right := by decide +kernel

private def box5091_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram7_left.bind (run row5091Orientation.signs 8 0xa052b832b286a2b3b5a3b832a38787b6b286b832a3b7b876b3768276))).map Grid.toRows)
private def box5091_6_gram8_run0 : Option (Grid 12) := box5091_6_gram8_run0Rows.map Grid.ofRows
private theorem box5091_6_gram8_run0_eq : (box5091_6_gram7_left.bind (run row5091Orientation.signs 8 0xa052b832b286a2b3b5a3b832a38787b6b286b832a3b7b876b3768276)) = box5091_6_gram8_run0 := by decide +kernel

private def box5091_6_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram8_run0.bind (run row5091Orientation.signs 6 0xa052b832b286a2b3b5a3b832))).map Grid.toRows)
private def box5091_6_gram8_run8 : Option (Grid 12) := box5091_6_gram8_run8Rows.map Grid.ofRows
private theorem box5091_6_gram8_run8_eq : (box5091_6_gram8_run0.bind (run row5091Orientation.signs 6 0xa052b832b286a2b3b5a3b832)) = box5091_6_gram8_run8 := by decide +kernel

private theorem box5091_6_gram8_run : box5091_6_gram7_left.bind (run row5091Orientation.signs 14 0xa052b832b286a2b3b5a3b832a38787b6b286b832a3b7b876b3768276) = box5091_6_gram8_run8 :=
  run_from_eq row5091Orientation.signs 8 6 0xa052b832b286a2b3b5a3b832a38787b6b286b832a3b7b876b3768276 box5091_6_gram8_run0_eq (box5091_6_gram8_run8_eq)

private def box5091_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_6_gram8_run8 0 0 5 6 (47652941347434) false).map Grid.toRows)
private def box5091_6_gram8_left : Option (Grid 12) := box5091_6_gram8_leftRows.map Grid.ofRows
private theorem box5091_6_gram8_left_eq : splitChild? row5091Orientation.signs box5091_6_gram8_run8 0 0 5 6 (47652941347434) false = box5091_6_gram8_left := by decide +kernel

private def box5091_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_6_gram8_run8 0 0 5 6 (47652941347434) true).map Grid.toRows)
private def box5091_6_gram8_right : Option (Grid 12) := box5091_6_gram8_rightRows.map Grid.ofRows
private theorem box5091_6_gram8_right_eq : splitChild? row5091Orientation.signs box5091_6_gram8_run8 0 0 5 6 (47652941347434) true = box5091_6_gram8_right := by decide +kernel

private def box5091_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram8_left.bind (run row5091Orientation.signs 1 0x9365))).map Grid.toRows)
private def box5091_6_gram9_run0 : Option (Grid 12) := box5091_6_gram9_run0Rows.map Grid.ofRows
private theorem box5091_6_gram9_run0_eq : (box5091_6_gram8_left.bind (run row5091Orientation.signs 1 0x9365)) = box5091_6_gram9_run0 := by decide +kernel

private theorem box5091_6_gram9_run : box5091_6_gram8_left.bind (run row5091Orientation.signs 1 0x9365) = box5091_6_gram9_run0 :=
  box5091_6_gram9_run0_eq

private def box5091_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_6_gram9_run0 0 0 6 7 (133069445235120) false).map Grid.toRows)
private def box5091_6_gram9_left : Option (Grid 12) := box5091_6_gram9_leftRows.map Grid.ofRows
private theorem box5091_6_gram9_left_eq : splitChild? row5091Orientation.signs box5091_6_gram9_run0 0 0 6 7 (133069445235120) false = box5091_6_gram9_left := by decide +kernel

private def box5091_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_6_gram9_run0 0 0 6 7 (133069445235120) true).map Grid.toRows)
private def box5091_6_gram9_right : Option (Grid 12) := box5091_6_gram9_rightRows.map Grid.ofRows
private theorem box5091_6_gram9_right_eq : splitChild? row5091Orientation.signs box5091_6_gram9_run0 0 0 6 7 (133069445235120) true = box5091_6_gram9_right := by decide +kernel

private def box5091_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram9_left.bind (run row5091Orientation.signs 8 0x51b991849853816261528532b1329132513221305120321053b732b783b6b286827672a5b5635063a2539253b832213093baa3b753b732b785a7a38787b6b286b876b576b3768276))).map Grid.toRows)
private def box5091_6_gram10_run0 : Option (Grid 12) := box5091_6_gram10_run0Rows.map Grid.ofRows
private theorem box5091_6_gram10_run0_eq : (box5091_6_gram9_left.bind (run row5091Orientation.signs 8 0x51b991849853816261528532b1329132513221305120321053b732b783b6b286827672a5b5635063a2539253b832213093baa3b753b732b785a7a38787b6b286b876b576b3768276)) = box5091_6_gram10_run0 := by decide +kernel

private def box5091_6_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram10_run0.bind (run row5091Orientation.signs 8 0x51b991849853816261528532b1329132513221305120321053b732b783b6b286827672a5b5635063a2539253b832213093baa3b753b732b7))).map Grid.toRows)
private def box5091_6_gram10_run8 : Option (Grid 12) := box5091_6_gram10_run8Rows.map Grid.ofRows
private theorem box5091_6_gram10_run8_eq : (box5091_6_gram10_run0.bind (run row5091Orientation.signs 8 0x51b991849853816261528532b1329132513221305120321053b732b783b6b286827672a5b5635063a2539253b832213093baa3b753b732b7)) = box5091_6_gram10_run8 := by decide +kernel

private def box5091_6_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram10_run8.bind (run row5091Orientation.signs 8 0x51b991849853816261528532b1329132513221305120321053b732b783b6b286827672a5b5635063))).map Grid.toRows)
private def box5091_6_gram10_run16 : Option (Grid 12) := box5091_6_gram10_run16Rows.map Grid.ofRows
private theorem box5091_6_gram10_run16_eq : (box5091_6_gram10_run8.bind (run row5091Orientation.signs 8 0x51b991849853816261528532b1329132513221305120321053b732b783b6b286827672a5b5635063)) = box5091_6_gram10_run16 := by decide +kernel

private def box5091_6_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram10_run16.bind (run row5091Orientation.signs 8 0x51b991849853816261528532b13291325132213051203210))).map Grid.toRows)
private def box5091_6_gram10_run24 : Option (Grid 12) := box5091_6_gram10_run24Rows.map Grid.ofRows
private theorem box5091_6_gram10_run24_eq : (box5091_6_gram10_run16.bind (run row5091Orientation.signs 8 0x51b991849853816261528532b13291325132213051203210)) = box5091_6_gram10_run24 := by decide +kernel

private def box5091_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram10_run24.bind (run row5091Orientation.signs 4 0x51b9918498538162))).map Grid.toRows)
private def box5091_6_gram10_run32 : Option (Grid 12) := box5091_6_gram10_run32Rows.map Grid.ofRows
private theorem box5091_6_gram10_run32_eq : (box5091_6_gram10_run24.bind (run row5091Orientation.signs 4 0x51b9918498538162)) = box5091_6_gram10_run32 := by decide +kernel

private theorem box5091_6_gram10_run : box5091_6_gram9_left.bind (run row5091Orientation.signs 36 0x51b991849853816261528532b1329132513221305120321053b732b783b6b286827672a5b5635063a2539253b832213093baa3b753b732b785a7a38787b6b286b876b576b3768276) = box5091_6_gram10_run32 :=
  run_from_eq row5091Orientation.signs 8 28 0x51b991849853816261528532b1329132513221305120321053b732b783b6b286827672a5b5635063a2539253b832213093baa3b753b732b785a7a38787b6b286b876b576b3768276 box5091_6_gram10_run0_eq (run_from_eq row5091Orientation.signs 8 20 0x51b991849853816261528532b1329132513221305120321053b732b783b6b286827672a5b5635063a2539253b832213093baa3b753b732b7 box5091_6_gram10_run8_eq (run_from_eq row5091Orientation.signs 8 12 0x51b991849853816261528532b1329132513221305120321053b732b783b6b286827672a5b5635063 box5091_6_gram10_run16_eq (run_from_eq row5091Orientation.signs 8 4 0x51b991849853816261528532b13291325132213051203210 box5091_6_gram10_run24_eq (box5091_6_gram10_run32_eq))))

def box5091_6_gram10 : Tree 12 := .close 36 0x51b991849853816261528532b1329132513221305120321053b732b783b6b286827672a5b5635063a2539253b832213093baa3b753b732b785a7a38787b6b286b876b576b3768276
private theorem box5091_6_gram10_checked : box5091_6_gram10.checkToFrom row5091Orientation.signs (fun _ => false) box5091_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box5091_6_gram10_run (by decide +kernel)

private def box5091_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram9_right.bind (run row5091Orientation.signs 8 0x3041408774837063837280726052873260325032321053a7a387508787b683b632b6b2868276807672a5a265a2b370638072b8322130a3b785a7a38787b632b6b286b876b3768276a675))).map Grid.toRows)
private def box5091_6_gram11_run0 : Option (Grid 12) := box5091_6_gram11_run0Rows.map Grid.ofRows
private theorem box5091_6_gram11_run0_eq : (box5091_6_gram9_right.bind (run row5091Orientation.signs 8 0x3041408774837063837280726052873260325032321053a7a387508787b683b632b6b2868276807672a5a265a2b370638072b8322130a3b785a7a38787b632b6b286b876b3768276a675)) = box5091_6_gram11_run0 := by decide +kernel

private def box5091_6_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram11_run0.bind (run row5091Orientation.signs 8 0x3041408774837063837280726052873260325032321053a7a387508787b683b632b6b2868276807672a5a265a2b370638072b8322130a3b785a7))).map Grid.toRows)
private def box5091_6_gram11_run8 : Option (Grid 12) := box5091_6_gram11_run8Rows.map Grid.ofRows
private theorem box5091_6_gram11_run8_eq : (box5091_6_gram11_run0.bind (run row5091Orientation.signs 8 0x3041408774837063837280726052873260325032321053a7a387508787b683b632b6b2868276807672a5a265a2b370638072b8322130a3b785a7)) = box5091_6_gram11_run8 := by decide +kernel

private def box5091_6_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram11_run8.bind (run row5091Orientation.signs 8 0x3041408774837063837280726052873260325032321053a7a387508787b683b632b6b2868276807672a5))).map Grid.toRows)
private def box5091_6_gram11_run16 : Option (Grid 12) := box5091_6_gram11_run16Rows.map Grid.ofRows
private theorem box5091_6_gram11_run16_eq : (box5091_6_gram11_run8.bind (run row5091Orientation.signs 8 0x3041408774837063837280726052873260325032321053a7a387508787b683b632b6b2868276807672a5)) = box5091_6_gram11_run16 := by decide +kernel

private def box5091_6_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram11_run16.bind (run row5091Orientation.signs 8 0x3041408774837063837280726052873260325032321053a7a387))).map Grid.toRows)
private def box5091_6_gram11_run24 : Option (Grid 12) := box5091_6_gram11_run24Rows.map Grid.ofRows
private theorem box5091_6_gram11_run24_eq : (box5091_6_gram11_run16.bind (run row5091Orientation.signs 8 0x3041408774837063837280726052873260325032321053a7a387)) = box5091_6_gram11_run24 := by decide +kernel

private def box5091_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram11_run24.bind (run row5091Orientation.signs 5 0x30414087748370638372))).map Grid.toRows)
private def box5091_6_gram11_run32 : Option (Grid 12) := box5091_6_gram11_run32Rows.map Grid.ofRows
private theorem box5091_6_gram11_run32_eq : (box5091_6_gram11_run24.bind (run row5091Orientation.signs 5 0x30414087748370638372)) = box5091_6_gram11_run32 := by decide +kernel

private theorem box5091_6_gram11_run : box5091_6_gram9_right.bind (run row5091Orientation.signs 37 0x3041408774837063837280726052873260325032321053a7a387508787b683b632b6b2868276807672a5a265a2b370638072b8322130a3b785a7a38787b632b6b286b876b3768276a675) = box5091_6_gram11_run32 :=
  run_from_eq row5091Orientation.signs 8 29 0x3041408774837063837280726052873260325032321053a7a387508787b683b632b6b2868276807672a5a265a2b370638072b8322130a3b785a7a38787b632b6b286b876b3768276a675 box5091_6_gram11_run0_eq (run_from_eq row5091Orientation.signs 8 21 0x3041408774837063837280726052873260325032321053a7a387508787b683b632b6b2868276807672a5a265a2b370638072b8322130a3b785a7 box5091_6_gram11_run8_eq (run_from_eq row5091Orientation.signs 8 13 0x3041408774837063837280726052873260325032321053a7a387508787b683b632b6b2868276807672a5 box5091_6_gram11_run16_eq (run_from_eq row5091Orientation.signs 8 5 0x3041408774837063837280726052873260325032321053a7a387 box5091_6_gram11_run24_eq (box5091_6_gram11_run32_eq))))

def box5091_6_gram11 : Tree 12 := .close 37 0x3041408774837063837280726052873260325032321053a7a387508787b683b632b6b2868276807672a5a265a2b370638072b8322130a3b785a7a38787b632b6b286b876b3768276a675
private theorem box5091_6_gram11_checked : box5091_6_gram11.checkToFrom row5091Orientation.signs (fun _ => false) box5091_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box5091_6_gram11_run (by decide +kernel)

def box5091_6_gram9 : Tree 12 := .split 1 0x9365 6 7 (133069445235120) box5091_6_gram10 box5091_6_gram11
private theorem box5091_6_gram9_checked : box5091_6_gram9.checkToFrom row5091Orientation.signs (fun _ => false) box5091_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box5091_6_gram9_run box5091_6_gram9_left_eq box5091_6_gram9_right_eq box5091_6_gram10_checked box5091_6_gram11_checked

private def box5091_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram8_right.bind (run row5091Orientation.signs 8 0xa075a065a0737063506360535062a6526052))).map Grid.toRows)
private def box5091_6_gram12_run0 : Option (Grid 12) := box5091_6_gram12_run0Rows.map Grid.ofRows
private theorem box5091_6_gram12_run0_eq : (box5091_6_gram8_right.bind (run row5091Orientation.signs 8 0xa075a065a0737063506360535062a6526052)) = box5091_6_gram12_run0 := by decide +kernel

private def box5091_6_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram12_run0.bind (run row5091Orientation.signs 1 0xa075))).map Grid.toRows)
private def box5091_6_gram12_run8 : Option (Grid 12) := box5091_6_gram12_run8Rows.map Grid.ofRows
private theorem box5091_6_gram12_run8_eq : (box5091_6_gram12_run0.bind (run row5091Orientation.signs 1 0xa075)) = box5091_6_gram12_run8 := by decide +kernel

private theorem box5091_6_gram12_run : box5091_6_gram8_right.bind (run row5091Orientation.signs 9 0xa075a065a0737063506360535062a6526052) = box5091_6_gram12_run8 :=
  run_from_eq row5091Orientation.signs 8 1 0xa075a065a0737063506360535062a6526052 box5091_6_gram12_run0_eq (box5091_6_gram12_run8_eq)

def box5091_6_gram12 : Tree 12 := .close 9 0xa075a065a0737063506360535062a6526052
private theorem box5091_6_gram12_checked : box5091_6_gram12.checkToFrom row5091Orientation.signs (fun _ => false) box5091_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box5091_6_gram12_run (by decide +kernel)

def box5091_6_gram8 : Tree 12 := .split 14 0xa052b832b286a2b3b5a3b832a38787b6b286b832a3b7b876b3768276 5 6 (47652941347434) box5091_6_gram9 box5091_6_gram12
private theorem box5091_6_gram8_checked : box5091_6_gram8.checkToFrom row5091Orientation.signs (fun _ => false) box5091_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box5091_6_gram8_run box5091_6_gram8_left_eq box5091_6_gram8_right_eq box5091_6_gram9_checked box5091_6_gram12_checked

private def box5091_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram7_right.bind (run row5091Orientation.signs 8 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a3874287328787a572a54295a285a975976574659365a2b3978390738532213093baa3b793b785a7a38732b68576b376827670638762))).map Grid.toRows)
private def box5091_6_gram13_run0 : Option (Grid 12) := box5091_6_gram13_run0Rows.map Grid.ofRows
private theorem box5091_6_gram13_run0_eq : (box5091_6_gram7_right.bind (run row5091Orientation.signs 8 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a3874287328787a572a54295a285a975976574659365a2b3978390738532213093baa3b793b785a7a38732b68576b376827670638762)) = box5091_6_gram13_run0 := by decide +kernel

private def box5091_6_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram13_run0.bind (run row5091Orientation.signs 8 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a3874287328787a572a54295a285a975976574659365a2b3978390738532213093baa3b793b7))).map Grid.toRows)
private def box5091_6_gram13_run8 : Option (Grid 12) := box5091_6_gram13_run8Rows.map Grid.ofRows
private theorem box5091_6_gram13_run8_eq : (box5091_6_gram13_run0.bind (run row5091Orientation.signs 8 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a3874287328787a572a54295a285a975976574659365a2b3978390738532213093baa3b793b7)) = box5091_6_gram13_run8 := by decide +kernel

private def box5091_6_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram13_run8.bind (run row5091Orientation.signs 8 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a3874287328787a572a54295a285a975976574659365))).map Grid.toRows)
private def box5091_6_gram13_run16 : Option (Grid 12) := box5091_6_gram13_run16Rows.map Grid.ofRows
private theorem box5091_6_gram13_run16_eq : (box5091_6_gram13_run8.bind (run row5091Orientation.signs 8 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a3874287328787a572a54295a285a975976574659365)) = box5091_6_gram13_run16 := by decide +kernel

private def box5091_6_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram13_run16.bind (run row5091Orientation.signs 8 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a38742873287))).map Grid.toRows)
private def box5091_6_gram13_run24 : Option (Grid 12) := box5091_6_gram13_run24Rows.map Grid.ofRows
private theorem box5091_6_gram13_run24_eq : (box5091_6_gram13_run16.bind (run row5091Orientation.signs 8 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a38742873287)) = box5091_6_gram13_run24 := by decide +kernel

private def box5091_6_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram13_run24.bind (run row5091Orientation.signs 8 0x40959085509454935483908340839843804383728072506287328532603240314321))).map Grid.toRows)
private def box5091_6_gram13_run32 : Option (Grid 12) := box5091_6_gram13_run32Rows.map Grid.ofRows
private theorem box5091_6_gram13_run32_eq : (box5091_6_gram13_run24.bind (run row5091Orientation.signs 8 0x40959085509454935483908340839843804383728072506287328532603240314321)) = box5091_6_gram13_run32 := by decide +kernel

private def box5091_6_gram13_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram13_run32.bind (run row5091Orientation.signs 8 0x409590855094549354839083408398438043))).map Grid.toRows)
private def box5091_6_gram13_run40 : Option (Grid 12) := box5091_6_gram13_run40Rows.map Grid.ofRows
private theorem box5091_6_gram13_run40_eq : (box5091_6_gram13_run32.bind (run row5091Orientation.signs 8 0x409590855094549354839083408398438043)) = box5091_6_gram13_run40 := by decide +kernel

private def box5091_6_gram13_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram13_run40.bind (run row5091Orientation.signs 1 0x4095))).map Grid.toRows)
private def box5091_6_gram13_run48 : Option (Grid 12) := box5091_6_gram13_run48Rows.map Grid.ofRows
private theorem box5091_6_gram13_run48_eq : (box5091_6_gram13_run40.bind (run row5091Orientation.signs 1 0x4095)) = box5091_6_gram13_run48 := by decide +kernel

private theorem box5091_6_gram13_run : box5091_6_gram7_right.bind (run row5091Orientation.signs 49 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a3874287328787a572a54295a285a975976574659365a2b3978390738532213093baa3b793b785a7a38732b68576b376827670638762) = box5091_6_gram13_run48 :=
  run_from_eq row5091Orientation.signs 8 41 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a3874287328787a572a54295a285a975976574659365a2b3978390738532213093baa3b793b785a7a38732b68576b376827670638762 box5091_6_gram13_run0_eq (run_from_eq row5091Orientation.signs 8 33 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a3874287328787a572a54295a285a975976574659365a2b3978390738532213093baa3b793b7 box5091_6_gram13_run8_eq (run_from_eq row5091Orientation.signs 8 25 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a3874287328787a572a54295a285a975976574659365 box5091_6_gram13_run16_eq (run_from_eq row5091Orientation.signs 8 17 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a38742873287 box5091_6_gram13_run24_eq (run_from_eq row5091Orientation.signs 8 9 0x40959085509454935483908340839843804383728072506287328532603240314321 box5091_6_gram13_run32_eq (run_from_eq row5091Orientation.signs 8 1 0x409590855094549354839083408398438043 box5091_6_gram13_run40_eq (box5091_6_gram13_run48_eq))))))

def box5091_6_gram13 : Tree 12 := .close 49 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a3874287328787a572a54295a285a975976574659365a2b3978390738532213093baa3b793b785a7a38732b68576b376827670638762
private theorem box5091_6_gram13_checked : box5091_6_gram13.checkToFrom row5091Orientation.signs (fun _ => false) box5091_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box5091_6_gram13_run (by decide +kernel)

def box5091_6_gram7 : Tree 12 := .split 8 0x40314381816293b7b37676a5a6755063 6 7 (146978905581990) box5091_6_gram8 box5091_6_gram13
private theorem box5091_6_gram7_checked : box5091_6_gram7.checkToFrom row5091Orientation.signs (fun _ => false) box5091_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box5091_6_gram7_run box5091_6_gram7_left_eq box5091_6_gram7_right_eq box5091_6_gram8_checked box5091_6_gram13_checked

private def box5091_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram6_right.bind (run row5091Orientation.signs 8 0xa086a675a07580758765a0737063765380535062))).map Grid.toRows)
private def box5091_6_gram14_run0 : Option (Grid 12) := box5091_6_gram14_run0Rows.map Grid.ofRows
private theorem box5091_6_gram14_run0_eq : (box5091_6_gram6_right.bind (run row5091Orientation.signs 8 0xa086a675a07580758765a0737063765380535062)) = box5091_6_gram14_run0 := by decide +kernel

private def box5091_6_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_6_gram14_run0.bind (run row5091Orientation.signs 2 0xa086a675))).map Grid.toRows)
private def box5091_6_gram14_run8 : Option (Grid 12) := box5091_6_gram14_run8Rows.map Grid.ofRows
private theorem box5091_6_gram14_run8_eq : (box5091_6_gram14_run0.bind (run row5091Orientation.signs 2 0xa086a675)) = box5091_6_gram14_run8 := by decide +kernel

private theorem box5091_6_gram14_run : box5091_6_gram6_right.bind (run row5091Orientation.signs 10 0xa086a675a07580758765a0737063765380535062) = box5091_6_gram14_run8 :=
  run_from_eq row5091Orientation.signs 8 2 0xa086a675a07580758765a0737063765380535062 box5091_6_gram14_run0_eq (box5091_6_gram14_run8_eq)

def box5091_6_gram14 : Tree 12 := .close 10 0xa086a675a07580758765a0737063765380535062
private theorem box5091_6_gram14_checked : box5091_6_gram14.checkToFrom row5091Orientation.signs (fun _ => false) box5091_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box5091_6_gram14_run (by decide +kernel)

def box5091_6_gram6 : Tree 12 := .split 22 0x60323210213032103261213032103261213032108062603232612130321085a7a38782766572876232612130 5 6 (75241774608890) box5091_6_gram7 box5091_6_gram14
private theorem box5091_6_gram6_checked : box5091_6_gram6.checkToFrom row5091Orientation.signs (fun _ => false) box5091_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box5091_6_gram6_run box5091_6_gram6_left_eq box5091_6_gram6_right_eq box5091_6_gram7_checked box5091_6_gram14_checked

def box5091_6_gram0 : Tree 12 := .split 11 0x65b23261403121303210b5a974835163438132612130 6 7 (119159984888251) box5091_6_gram1 box5091_6_gram6
private theorem box5091_6_gram0_checked : box5091_6_gram0.checkToFrom row5091Orientation.signs (fun _ => false) box5091_6_start = true :=
  Tree.checkToFrom_split_eq box5091_6_gram0_run box5091_6_gram0_left_eq box5091_6_gram0_right_eq box5091_6_gram1_checked box5091_6_gram6_checked

def box5091_6 : CoherenceTree 12 := .box box5091_6_gram0

theorem box5091_6_checked : box5091_6.withAngles row5091Pattern row5091Orientation.signs row5091Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5091Pattern) (s := row5091Orientation.signs) (cuts := row5091Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box5091_6_gram0)
    box5091_6_start_eq box5091_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
