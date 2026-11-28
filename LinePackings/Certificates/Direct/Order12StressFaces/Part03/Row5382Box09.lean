module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5382Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5382Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5382 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5382_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5382Pattern row5382Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box5382_9_start : Option (Grid 12) := box5382_9_startRows.map Grid.ofRows
private theorem box5382_9_start_eq : (some (angleStart row5382Pattern row5382Cuts (207112806300908, 207482242207841))) = box5382_9_start := by decide +kernel

private def box5382_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_start.bind (run row5382Orientation.signs 8 0x326121303210a2953261213032103261213032105163657232612130))).map Grid.toRows)
private def box5382_9_gram0_run0 : Option (Grid 12) := box5382_9_gram0_run0Rows.map Grid.ofRows
private theorem box5382_9_gram0_run0_eq : (box5382_9_start.bind (run row5382Orientation.signs 8 0x326121303210a2953261213032103261213032105163657232612130)) = box5382_9_gram0_run0 := by decide +kernel

private def box5382_9_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram0_run0.bind (run row5382Orientation.signs 6 0x326121303210a29532612130))).map Grid.toRows)
private def box5382_9_gram0_run8 : Option (Grid 12) := box5382_9_gram0_run8Rows.map Grid.ofRows
private theorem box5382_9_gram0_run8_eq : (box5382_9_gram0_run0.bind (run row5382Orientation.signs 6 0x326121303210a29532612130)) = box5382_9_gram0_run8 := by decide +kernel

private theorem box5382_9_gram0_run : box5382_9_start.bind (run row5382Orientation.signs 14 0x326121303210a2953261213032103261213032105163657232612130) = box5382_9_gram0_run8 :=
  run_from_eq row5382Orientation.signs 8 6 0x326121303210a2953261213032103261213032105163657232612130 box5382_9_gram0_run0_eq (box5382_9_gram0_run8_eq)

private def box5382_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_9_gram0_run8 0 0 5 6 (113417175218204) false).map Grid.toRows)
private def box5382_9_gram0_left : Option (Grid 12) := box5382_9_gram0_leftRows.map Grid.ofRows
private theorem box5382_9_gram0_left_eq : splitChild? row5382Orientation.signs box5382_9_gram0_run8 0 0 5 6 (113417175218204) false = box5382_9_gram0_left := by decide +kernel

private def box5382_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_9_gram0_run8 0 0 5 6 (113417175218204) true).map Grid.toRows)
private def box5382_9_gram0_right : Option (Grid 12) := box5382_9_gram0_rightRows.map Grid.ofRows
private theorem box5382_9_gram0_right_eq : splitChild? row5382Orientation.signs box5382_9_gram0_run8 0 0 5 6 (113417175218204) true = box5382_9_gram0_right := by decide +kernel

private def box5382_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram0_left.bind (run row5382Orientation.signs 8 0x9362603232102130321032612130321032612130321032612130321076b5326121303210))).map Grid.toRows)
private def box5382_9_gram1_run0 : Option (Grid 12) := box5382_9_gram1_run0Rows.map Grid.ofRows
private theorem box5382_9_gram1_run0_eq : (box5382_9_gram0_left.bind (run row5382Orientation.signs 8 0x9362603232102130321032612130321032612130321032612130321076b5326121303210)) = box5382_9_gram1_run0 := by decide +kernel

private def box5382_9_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram1_run0.bind (run row5382Orientation.signs 8 0x9362603232102130321032612130321032612130))).map Grid.toRows)
private def box5382_9_gram1_run8 : Option (Grid 12) := box5382_9_gram1_run8Rows.map Grid.ofRows
private theorem box5382_9_gram1_run8_eq : (box5382_9_gram1_run0.bind (run row5382Orientation.signs 8 0x9362603232102130321032612130321032612130)) = box5382_9_gram1_run8 := by decide +kernel

private def box5382_9_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram1_run8.bind (run row5382Orientation.signs 2 0x93626032))).map Grid.toRows)
private def box5382_9_gram1_run16 : Option (Grid 12) := box5382_9_gram1_run16Rows.map Grid.ofRows
private theorem box5382_9_gram1_run16_eq : (box5382_9_gram1_run8.bind (run row5382Orientation.signs 2 0x93626032)) = box5382_9_gram1_run16 := by decide +kernel

private theorem box5382_9_gram1_run : box5382_9_gram0_left.bind (run row5382Orientation.signs 18 0x9362603232102130321032612130321032612130321032612130321076b5326121303210) = box5382_9_gram1_run16 :=
  run_from_eq row5382Orientation.signs 8 10 0x9362603232102130321032612130321032612130321032612130321076b5326121303210 box5382_9_gram1_run0_eq (run_from_eq row5382Orientation.signs 8 2 0x9362603232102130321032612130321032612130 box5382_9_gram1_run8_eq (box5382_9_gram1_run16_eq))

private def box5382_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_9_gram1_run16 0 0 6 7 (104700464499123) false).map Grid.toRows)
private def box5382_9_gram1_left : Option (Grid 12) := box5382_9_gram1_leftRows.map Grid.ofRows
private theorem box5382_9_gram1_left_eq : splitChild? row5382Orientation.signs box5382_9_gram1_run16 0 0 6 7 (104700464499123) false = box5382_9_gram1_left := by decide +kernel

private def box5382_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_9_gram1_run16 0 0 6 7 (104700464499123) true).map Grid.toRows)
private def box5382_9_gram1_right : Option (Grid 12) := box5382_9_gram1_rightRows.map Grid.ofRows
private theorem box5382_9_gram1_right_eq : splitChild? row5382Orientation.signs box5382_9_gram1_run16 0 0 6 7 (104700464499123) true = box5382_9_gram1_right := by decide +kernel

private theorem box5382_9_gram2_run : box5382_9_gram1_left.bind (run row5382Orientation.signs 0 0x0) = box5382_9_gram1_left :=
  run_from_zero row5382Orientation.signs 0 box5382_9_gram1_left

private def box5382_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_9_gram1_left 0 0 5 6 (68367291040059) false).map Grid.toRows)
private def box5382_9_gram2_left : Option (Grid 12) := box5382_9_gram2_leftRows.map Grid.ofRows
private theorem box5382_9_gram2_left_eq : splitChild? row5382Orientation.signs box5382_9_gram1_left 0 0 5 6 (68367291040059) false = box5382_9_gram2_left := by decide +kernel

private def box5382_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_9_gram1_left 0 0 5 6 (68367291040059) true).map Grid.toRows)
private def box5382_9_gram2_right : Option (Grid 12) := box5382_9_gram2_rightRows.map Grid.ofRows
private theorem box5382_9_gram2_right_eq : splitChild? row5382Orientation.signs box5382_9_gram1_left 0 0 5 6 (68367291040059) true = box5382_9_gram2_right := by decide +kernel

private def box5382_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram2_left.bind (run row5382Orientation.signs 3 0xa2b5b265b675))).map Grid.toRows)
private def box5382_9_gram3_run0 : Option (Grid 12) := box5382_9_gram3_run0Rows.map Grid.ofRows
private theorem box5382_9_gram3_run0_eq : (box5382_9_gram2_left.bind (run row5382Orientation.signs 3 0xa2b5b265b675)) = box5382_9_gram3_run0 := by decide +kernel

private theorem box5382_9_gram3_run : box5382_9_gram2_left.bind (run row5382Orientation.signs 3 0xa2b5b265b675) = box5382_9_gram3_run0 :=
  box5382_9_gram3_run0_eq

private def box5382_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_9_gram3_run0 0 0 6 7 (66137680225609) false).map Grid.toRows)
private def box5382_9_gram3_left : Option (Grid 12) := box5382_9_gram3_leftRows.map Grid.ofRows
private theorem box5382_9_gram3_left_eq : splitChild? row5382Orientation.signs box5382_9_gram3_run0 0 0 6 7 (66137680225609) false = box5382_9_gram3_left := by decide +kernel

private def box5382_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_9_gram3_run0 0 0 6 7 (66137680225609) true).map Grid.toRows)
private def box5382_9_gram3_right : Option (Grid 12) := box5382_9_gram3_rightRows.map Grid.ofRows
private theorem box5382_9_gram3_right_eq : splitChild? row5382Orientation.signs box5382_9_gram3_run0 0 0 6 7 (66137680225609) true = box5382_9_gram3_right := by decide +kernel

private def box5382_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram3_left.bind (run row5382Orientation.signs 2 0x20636072))).map Grid.toRows)
private def box5382_9_gram4_run0 : Option (Grid 12) := box5382_9_gram4_run0Rows.map Grid.ofRows
private theorem box5382_9_gram4_run0_eq : (box5382_9_gram3_left.bind (run row5382Orientation.signs 2 0x20636072)) = box5382_9_gram4_run0 := by decide +kernel

private theorem box5382_9_gram4_run : box5382_9_gram3_left.bind (run row5382Orientation.signs 2 0x20636072) = box5382_9_gram4_run0 :=
  box5382_9_gram4_run0_eq

def box5382_9_gram4 : Tree 12 := .close 2 0x20636072
private theorem box5382_9_gram4_checked : box5382_9_gram4.checkToFrom row5382Orientation.signs (fun _ => false) box5382_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box5382_9_gram4_run (by decide +kernel)

private def box5382_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram3_right.bind (run row5382Orientation.signs 8 0xb2a7a27572636032326161302130321060323261613021303210603232616130213032106032326161302130321060323261213032103261613021303210603232616130213060323261613032106032213032103261613021306032326161306072))).map Grid.toRows)
private def box5382_9_gram5_run0 : Option (Grid 12) := box5382_9_gram5_run0Rows.map Grid.ofRows
private theorem box5382_9_gram5_run0_eq : (box5382_9_gram3_right.bind (run row5382Orientation.signs 8 0xb2a7a27572636032326161302130321060323261613021303210603232616130213032106032326161302130321060323261213032103261613021303210603232616130213060323261613032106032213032103261613021306032326161306072)) = box5382_9_gram5_run0 := by decide +kernel

private def box5382_9_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram5_run0.bind (run row5382Orientation.signs 8 0xb2a7a275726360323261613021303210603232616130213032106032326161302130321060323261613021303210603232612130321032616130213032106032326161302130603232616130321060322130))).map Grid.toRows)
private def box5382_9_gram5_run8 : Option (Grid 12) := box5382_9_gram5_run8Rows.map Grid.ofRows
private theorem box5382_9_gram5_run8_eq : (box5382_9_gram5_run0.bind (run row5382Orientation.signs 8 0xb2a7a275726360323261613021303210603232616130213032106032326161302130321060323261613021303210603232612130321032616130213032106032326161302130603232616130321060322130)) = box5382_9_gram5_run8 := by decide +kernel

private def box5382_9_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram5_run8.bind (run row5382Orientation.signs 8 0xb2a7a2757263603232616130213032106032326161302130321060323261613021303210603232616130213032106032326121303210326161302130321060323261))).map Grid.toRows)
private def box5382_9_gram5_run16 : Option (Grid 12) := box5382_9_gram5_run16Rows.map Grid.ofRows
private theorem box5382_9_gram5_run16_eq : (box5382_9_gram5_run8.bind (run row5382Orientation.signs 8 0xb2a7a2757263603232616130213032106032326161302130321060323261613021303210603232616130213032106032326121303210326161302130321060323261)) = box5382_9_gram5_run16 := by decide +kernel

private def box5382_9_gram5_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram5_run16.bind (run row5382Orientation.signs 8 0xb2a7a27572636032326161302130321060323261613021303210603232616130213032106032326161302130321060323261))).map Grid.toRows)
private def box5382_9_gram5_run24 : Option (Grid 12) := box5382_9_gram5_run24Rows.map Grid.ofRows
private theorem box5382_9_gram5_run24_eq : (box5382_9_gram5_run16.bind (run row5382Orientation.signs 8 0xb2a7a27572636032326161302130321060323261613021303210603232616130213032106032326161302130321060323261)) = box5382_9_gram5_run24 := by decide +kernel

private def box5382_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram5_run24.bind (run row5382Orientation.signs 8 0xb2a7a275726360323261613021303210603232616130213032106032326161302130))).map Grid.toRows)
private def box5382_9_gram5_run32 : Option (Grid 12) := box5382_9_gram5_run32Rows.map Grid.ofRows
private theorem box5382_9_gram5_run32_eq : (box5382_9_gram5_run24.bind (run row5382Orientation.signs 8 0xb2a7a275726360323261613021303210603232616130213032106032326161302130)) = box5382_9_gram5_run32 := by decide +kernel

private def box5382_9_gram5_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram5_run32.bind (run row5382Orientation.signs 8 0xb2a7a2757263603232616130213032106032))).map Grid.toRows)
private def box5382_9_gram5_run40 : Option (Grid 12) := box5382_9_gram5_run40Rows.map Grid.ofRows
private theorem box5382_9_gram5_run40_eq : (box5382_9_gram5_run32.bind (run row5382Orientation.signs 8 0xb2a7a2757263603232616130213032106032)) = box5382_9_gram5_run40 := by decide +kernel

private def box5382_9_gram5_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram5_run40.bind (run row5382Orientation.signs 1 0xb2a7))).map Grid.toRows)
private def box5382_9_gram5_run48 : Option (Grid 12) := box5382_9_gram5_run48Rows.map Grid.ofRows
private theorem box5382_9_gram5_run48_eq : (box5382_9_gram5_run40.bind (run row5382Orientation.signs 1 0xb2a7)) = box5382_9_gram5_run48 := by decide +kernel

private theorem box5382_9_gram5_run : box5382_9_gram3_right.bind (run row5382Orientation.signs 49 0xb2a7a27572636032326161302130321060323261613021303210603232616130213032106032326161302130321060323261213032103261613021303210603232616130213060323261613032106032213032103261613021306032326161306072) = box5382_9_gram5_run48 :=
  run_from_eq row5382Orientation.signs 8 41 0xb2a7a27572636032326161302130321060323261613021303210603232616130213032106032326161302130321060323261213032103261613021303210603232616130213060323261613032106032213032103261613021306032326161306072 box5382_9_gram5_run0_eq (run_from_eq row5382Orientation.signs 8 33 0xb2a7a275726360323261613021303210603232616130213032106032326161302130321060323261613021303210603232612130321032616130213032106032326161302130603232616130321060322130 box5382_9_gram5_run8_eq (run_from_eq row5382Orientation.signs 8 25 0xb2a7a2757263603232616130213032106032326161302130321060323261613021303210603232616130213032106032326121303210326161302130321060323261 box5382_9_gram5_run16_eq (run_from_eq row5382Orientation.signs 8 17 0xb2a7a27572636032326161302130321060323261613021303210603232616130213032106032326161302130321060323261 box5382_9_gram5_run24_eq (run_from_eq row5382Orientation.signs 8 9 0xb2a7a275726360323261613021303210603232616130213032106032326161302130 box5382_9_gram5_run32_eq (run_from_eq row5382Orientation.signs 8 1 0xb2a7a2757263603232616130213032106032 box5382_9_gram5_run40_eq (box5382_9_gram5_run48_eq))))))

private def box5382_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_9_gram5_run48 0 0 5 6 (45842348950986) false).map Grid.toRows)
private def box5382_9_gram5_left : Option (Grid 12) := box5382_9_gram5_leftRows.map Grid.ofRows
private theorem box5382_9_gram5_left_eq : splitChild? row5382Orientation.signs box5382_9_gram5_run48 0 0 5 6 (45842348950986) false = box5382_9_gram5_left := by decide +kernel

private def box5382_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_9_gram5_run48 0 0 5 6 (45842348950986) true).map Grid.toRows)
private def box5382_9_gram5_right : Option (Grid 12) := box5382_9_gram5_rightRows.map Grid.ofRows
private theorem box5382_9_gram5_right_eq : splitChild? row5382Orientation.signs box5382_9_gram5_run48 0 0 5 6 (45842348950986) true = box5382_9_gram5_right := by decide +kernel

private def box5382_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram5_left.bind (run row5382Orientation.signs 8 0x90639372907297326032321032a7a39693769076a2b5b275726397a293622130321032a797a6a396a2b5a675b275726393623261613021303210))).map Grid.toRows)
private def box5382_9_gram6_run0 : Option (Grid 12) := box5382_9_gram6_run0Rows.map Grid.ofRows
private theorem box5382_9_gram6_run0_eq : (box5382_9_gram5_left.bind (run row5382Orientation.signs 8 0x90639372907297326032321032a7a39693769076a2b5b275726397a293622130321032a797a6a396a2b5a675b275726393623261613021303210)) = box5382_9_gram6_run0 := by decide +kernel

private def box5382_9_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram6_run0.bind (run row5382Orientation.signs 8 0x90639372907297326032321032a7a39693769076a2b5b275726397a293622130321032a797a6a396a2b5))).map Grid.toRows)
private def box5382_9_gram6_run8 : Option (Grid 12) := box5382_9_gram6_run8Rows.map Grid.ofRows
private theorem box5382_9_gram6_run8_eq : (box5382_9_gram6_run0.bind (run row5382Orientation.signs 8 0x90639372907297326032321032a7a39693769076a2b5b275726397a293622130321032a797a6a396a2b5)) = box5382_9_gram6_run8 := by decide +kernel

private def box5382_9_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram6_run8.bind (run row5382Orientation.signs 8 0x90639372907297326032321032a7a39693769076a2b5b2757263))).map Grid.toRows)
private def box5382_9_gram6_run16 : Option (Grid 12) := box5382_9_gram6_run16Rows.map Grid.ofRows
private theorem box5382_9_gram6_run16_eq : (box5382_9_gram6_run8.bind (run row5382Orientation.signs 8 0x90639372907297326032321032a7a39693769076a2b5b2757263)) = box5382_9_gram6_run16 := by decide +kernel

private def box5382_9_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram6_run16.bind (run row5382Orientation.signs 5 0x90639372907297326032))).map Grid.toRows)
private def box5382_9_gram6_run24 : Option (Grid 12) := box5382_9_gram6_run24Rows.map Grid.ofRows
private theorem box5382_9_gram6_run24_eq : (box5382_9_gram6_run16.bind (run row5382Orientation.signs 5 0x90639372907297326032)) = box5382_9_gram6_run24 := by decide +kernel

private theorem box5382_9_gram6_run : box5382_9_gram5_left.bind (run row5382Orientation.signs 29 0x90639372907297326032321032a7a39693769076a2b5b275726397a293622130321032a797a6a396a2b5a675b275726393623261613021303210) = box5382_9_gram6_run24 :=
  run_from_eq row5382Orientation.signs 8 21 0x90639372907297326032321032a7a39693769076a2b5b275726397a293622130321032a797a6a396a2b5a675b275726393623261613021303210 box5382_9_gram6_run0_eq (run_from_eq row5382Orientation.signs 8 13 0x90639372907297326032321032a7a39693769076a2b5b275726397a293622130321032a797a6a396a2b5 box5382_9_gram6_run8_eq (run_from_eq row5382Orientation.signs 8 5 0x90639372907297326032321032a7a39693769076a2b5b2757263 box5382_9_gram6_run16_eq (box5382_9_gram6_run24_eq)))

def box5382_9_gram6 : Tree 12 := .close 29 0x90639372907297326032321032a7a39693769076a2b5b275726397a293622130321032a797a6a396a2b5a675b275726393623261613021303210
private theorem box5382_9_gram6_checked : box5382_9_gram6.checkToFrom row5382Orientation.signs (fun _ => false) box5382_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box5382_9_gram6_run (by decide +kernel)

private def box5382_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram5_right.bind (run row5382Orientation.signs 3 0x657376535362))).map Grid.toRows)
private def box5382_9_gram7_run0 : Option (Grid 12) := box5382_9_gram7_run0Rows.map Grid.ofRows
private theorem box5382_9_gram7_run0_eq : (box5382_9_gram5_right.bind (run row5382Orientation.signs 3 0x657376535362)) = box5382_9_gram7_run0 := by decide +kernel

private theorem box5382_9_gram7_run : box5382_9_gram5_right.bind (run row5382Orientation.signs 3 0x657376535362) = box5382_9_gram7_run0 :=
  box5382_9_gram7_run0_eq

def box5382_9_gram7 : Tree 12 := .close 3 0x657376535362
private theorem box5382_9_gram7_checked : box5382_9_gram7.checkToFrom row5382Orientation.signs (fun _ => false) box5382_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box5382_9_gram7_run (by decide +kernel)

def box5382_9_gram5 : Tree 12 := .split 49 0xb2a7a27572636032326161302130321060323261613021303210603232616130213032106032326161302130321060323261213032103261613021303210603232616130213060323261613032106032213032103261613021306032326161306072 5 6 (45842348950986) box5382_9_gram6 box5382_9_gram7
private theorem box5382_9_gram5_checked : box5382_9_gram5.checkToFrom row5382Orientation.signs (fun _ => false) box5382_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box5382_9_gram5_run box5382_9_gram5_left_eq box5382_9_gram5_right_eq box5382_9_gram6_checked box5382_9_gram7_checked

def box5382_9_gram3 : Tree 12 := .split 3 0xa2b5b265b675 6 7 (66137680225609) box5382_9_gram4 box5382_9_gram5
private theorem box5382_9_gram3_checked : box5382_9_gram3.checkToFrom row5382Orientation.signs (fun _ => false) box5382_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box5382_9_gram3_run box5382_9_gram3_left_eq box5382_9_gram3_right_eq box5382_9_gram4_checked box5382_9_gram5_checked

private def box5382_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram2_right.bind (run row5382Orientation.signs 1 0x5162))).map Grid.toRows)
private def box5382_9_gram8_run0 : Option (Grid 12) := box5382_9_gram8_run0Rows.map Grid.ofRows
private theorem box5382_9_gram8_run0_eq : (box5382_9_gram2_right.bind (run row5382Orientation.signs 1 0x5162)) = box5382_9_gram8_run0 := by decide +kernel

private theorem box5382_9_gram8_run : box5382_9_gram2_right.bind (run row5382Orientation.signs 1 0x5162) = box5382_9_gram8_run0 :=
  box5382_9_gram8_run0_eq

private def box5382_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_9_gram8_run0 0 0 6 7 (66137680225609) false).map Grid.toRows)
private def box5382_9_gram8_left : Option (Grid 12) := box5382_9_gram8_leftRows.map Grid.ofRows
private theorem box5382_9_gram8_left_eq : splitChild? row5382Orientation.signs box5382_9_gram8_run0 0 0 6 7 (66137680225609) false = box5382_9_gram8_left := by decide +kernel

private def box5382_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_9_gram8_run0 0 0 6 7 (66137680225609) true).map Grid.toRows)
private def box5382_9_gram8_right : Option (Grid 12) := box5382_9_gram8_rightRows.map Grid.ofRows
private theorem box5382_9_gram8_right_eq : splitChild? row5382Orientation.signs box5382_9_gram8_run0 0 0 6 7 (66137680225609) true = box5382_9_gram8_right := by decide +kernel

private def box5382_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram8_left.bind (run row5382Orientation.signs 2 0x20636072))).map Grid.toRows)
private def box5382_9_gram9_run0 : Option (Grid 12) := box5382_9_gram9_run0Rows.map Grid.ofRows
private theorem box5382_9_gram9_run0_eq : (box5382_9_gram8_left.bind (run row5382Orientation.signs 2 0x20636072)) = box5382_9_gram9_run0 := by decide +kernel

private theorem box5382_9_gram9_run : box5382_9_gram8_left.bind (run row5382Orientation.signs 2 0x20636072) = box5382_9_gram9_run0 :=
  box5382_9_gram9_run0_eq

def box5382_9_gram9 : Tree 12 := .close 2 0x20636072
private theorem box5382_9_gram9_checked : box5382_9_gram9.checkToFrom row5382Orientation.signs (fun _ => false) box5382_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box5382_9_gram9_run (by decide +kernel)

private def box5382_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram8_right.bind (run row5382Orientation.signs 8 0xb031b370b130b120b075b06250626032326161303210b2a5a29560322130321095a797a5326197506130213032109052603295613261613051302130907697a5b26550626032956132616130b387b67590636072))).map Grid.toRows)
private def box5382_9_gram10_run0 : Option (Grid 12) := box5382_9_gram10_run0Rows.map Grid.ofRows
private theorem box5382_9_gram10_run0_eq : (box5382_9_gram8_right.bind (run row5382Orientation.signs 8 0xb031b370b130b120b075b06250626032326161303210b2a5a29560322130321095a797a5326197506130213032109052603295613261613051302130907697a5b26550626032956132616130b387b67590636072)) = box5382_9_gram10_run0 := by decide +kernel

private def box5382_9_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram10_run0.bind (run row5382Orientation.signs 8 0xb031b370b130b120b075b06250626032326161303210b2a5a29560322130321095a797a5326197506130213032109052603295613261613051302130907697a5b2655062))).map Grid.toRows)
private def box5382_9_gram10_run8 : Option (Grid 12) := box5382_9_gram10_run8Rows.map Grid.ofRows
private theorem box5382_9_gram10_run8_eq : (box5382_9_gram10_run0.bind (run row5382Orientation.signs 8 0xb031b370b130b120b075b06250626032326161303210b2a5a29560322130321095a797a5326197506130213032109052603295613261613051302130907697a5b2655062)) = box5382_9_gram10_run8 := by decide +kernel

private def box5382_9_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram10_run8.bind (run row5382Orientation.signs 8 0xb031b370b130b120b075b06250626032326161303210b2a5a29560322130321095a797a532619750613021303210905260329561))).map Grid.toRows)
private def box5382_9_gram10_run16 : Option (Grid 12) := box5382_9_gram10_run16Rows.map Grid.ofRows
private theorem box5382_9_gram10_run16_eq : (box5382_9_gram10_run8.bind (run row5382Orientation.signs 8 0xb031b370b130b120b075b06250626032326161303210b2a5a29560322130321095a797a532619750613021303210905260329561)) = box5382_9_gram10_run16 := by decide +kernel

private def box5382_9_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram10_run16.bind (run row5382Orientation.signs 8 0xb031b370b130b120b075b06250626032326161303210b2a5a29560322130321095a797a5))).map Grid.toRows)
private def box5382_9_gram10_run24 : Option (Grid 12) := box5382_9_gram10_run24Rows.map Grid.ofRows
private theorem box5382_9_gram10_run24_eq : (box5382_9_gram10_run16.bind (run row5382Orientation.signs 8 0xb031b370b130b120b075b06250626032326161303210b2a5a29560322130321095a797a5)) = box5382_9_gram10_run24 := by decide +kernel

private def box5382_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram10_run24.bind (run row5382Orientation.signs 8 0xb031b370b130b120b075b0625062603232616130))).map Grid.toRows)
private def box5382_9_gram10_run32 : Option (Grid 12) := box5382_9_gram10_run32Rows.map Grid.ofRows
private theorem box5382_9_gram10_run32_eq : (box5382_9_gram10_run24.bind (run row5382Orientation.signs 8 0xb031b370b130b120b075b0625062603232616130)) = box5382_9_gram10_run32 := by decide +kernel

private def box5382_9_gram10_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram10_run32.bind (run row5382Orientation.signs 2 0xb031b370))).map Grid.toRows)
private def box5382_9_gram10_run40 : Option (Grid 12) := box5382_9_gram10_run40Rows.map Grid.ofRows
private theorem box5382_9_gram10_run40_eq : (box5382_9_gram10_run32.bind (run row5382Orientation.signs 2 0xb031b370)) = box5382_9_gram10_run40 := by decide +kernel

private theorem box5382_9_gram10_run : box5382_9_gram8_right.bind (run row5382Orientation.signs 42 0xb031b370b130b120b075b06250626032326161303210b2a5a29560322130321095a797a5326197506130213032109052603295613261613051302130907697a5b26550626032956132616130b387b67590636072) = box5382_9_gram10_run40 :=
  run_from_eq row5382Orientation.signs 8 34 0xb031b370b130b120b075b06250626032326161303210b2a5a29560322130321095a797a5326197506130213032109052603295613261613051302130907697a5b26550626032956132616130b387b67590636072 box5382_9_gram10_run0_eq (run_from_eq row5382Orientation.signs 8 26 0xb031b370b130b120b075b06250626032326161303210b2a5a29560322130321095a797a5326197506130213032109052603295613261613051302130907697a5b2655062 box5382_9_gram10_run8_eq (run_from_eq row5382Orientation.signs 8 18 0xb031b370b130b120b075b06250626032326161303210b2a5a29560322130321095a797a532619750613021303210905260329561 box5382_9_gram10_run16_eq (run_from_eq row5382Orientation.signs 8 10 0xb031b370b130b120b075b06250626032326161303210b2a5a29560322130321095a797a5 box5382_9_gram10_run24_eq (run_from_eq row5382Orientation.signs 8 2 0xb031b370b130b120b075b0625062603232616130 box5382_9_gram10_run32_eq (box5382_9_gram10_run40_eq)))))

def box5382_9_gram10 : Tree 12 := .close 42 0xb031b370b130b120b075b06250626032326161303210b2a5a29560322130321095a797a5326197506130213032109052603295613261613051302130907697a5b26550626032956132616130b387b67590636072
private theorem box5382_9_gram10_checked : box5382_9_gram10.checkToFrom row5382Orientation.signs (fun _ => false) box5382_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box5382_9_gram10_run (by decide +kernel)

def box5382_9_gram8 : Tree 12 := .split 1 0x5162 6 7 (66137680225609) box5382_9_gram9 box5382_9_gram10
private theorem box5382_9_gram8_checked : box5382_9_gram8.checkToFrom row5382Orientation.signs (fun _ => false) box5382_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box5382_9_gram8_run box5382_9_gram8_left_eq box5382_9_gram8_right_eq box5382_9_gram9_checked box5382_9_gram10_checked

def box5382_9_gram2 : Tree 12 := .split 0 0x0 5 6 (68367291040059) box5382_9_gram3 box5382_9_gram8
private theorem box5382_9_gram2_checked : box5382_9_gram2.checkToFrom row5382Orientation.signs (fun _ => false) box5382_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box5382_9_gram2_run box5382_9_gram2_left_eq box5382_9_gram2_right_eq box5382_9_gram3_checked box5382_9_gram8_checked

private def box5382_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram1_right.bind (run row5382Orientation.signs 6 0xa673a3b7b6a7b38797638762))).map Grid.toRows)
private def box5382_9_gram11_run0 : Option (Grid 12) := box5382_9_gram11_run0Rows.map Grid.ofRows
private theorem box5382_9_gram11_run0_eq : (box5382_9_gram1_right.bind (run row5382Orientation.signs 6 0xa673a3b7b6a7b38797638762)) = box5382_9_gram11_run0 := by decide +kernel

private theorem box5382_9_gram11_run : box5382_9_gram1_right.bind (run row5382Orientation.signs 6 0xa673a3b7b6a7b38797638762) = box5382_9_gram11_run0 :=
  box5382_9_gram11_run0_eq

private def box5382_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_9_gram11_run0 0 0 5 6 (67946803121300) false).map Grid.toRows)
private def box5382_9_gram11_left : Option (Grid 12) := box5382_9_gram11_leftRows.map Grid.ofRows
private theorem box5382_9_gram11_left_eq : splitChild? row5382Orientation.signs box5382_9_gram11_run0 0 0 5 6 (67946803121300) false = box5382_9_gram11_left := by decide +kernel

private def box5382_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_9_gram11_run0 0 0 5 6 (67946803121300) true).map Grid.toRows)
private def box5382_9_gram11_right : Option (Grid 12) := box5382_9_gram11_rightRows.map Grid.ofRows
private theorem box5382_9_gram11_right_eq : splitChild? row5382Orientation.signs box5382_9_gram11_run0 0 0 5 6 (67946803121300) true = box5382_9_gram11_right := by decide +kernel

private def box5382_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram11_left.bind (run row5382Orientation.signs 8 0x95a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a776b55063))).map Grid.toRows)
private def box5382_9_gram12_run0 : Option (Grid 12) := box5382_9_gram12_run0Rows.map Grid.ofRows
private theorem box5382_9_gram12_run0_eq : (box5382_9_gram11_left.bind (run row5382Orientation.signs 8 0x95a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a776b55063)) = box5382_9_gram12_run0 := by decide +kernel

private def box5382_9_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram12_run0.bind (run row5382Orientation.signs 8 0x95a797a595a797a595a797a595a797a595a797a595a797a595a7))).map Grid.toRows)
private def box5382_9_gram12_run8 : Option (Grid 12) := box5382_9_gram12_run8Rows.map Grid.ofRows
private theorem box5382_9_gram12_run8_eq : (box5382_9_gram12_run0.bind (run row5382Orientation.signs 8 0x95a797a595a797a595a797a595a797a595a797a595a797a595a7)) = box5382_9_gram12_run8 := by decide +kernel

private def box5382_9_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram12_run8.bind (run row5382Orientation.signs 5 0x95a797a595a797a595a7))).map Grid.toRows)
private def box5382_9_gram12_run16 : Option (Grid 12) := box5382_9_gram12_run16Rows.map Grid.ofRows
private theorem box5382_9_gram12_run16_eq : (box5382_9_gram12_run8.bind (run row5382Orientation.signs 5 0x95a797a595a797a595a7)) = box5382_9_gram12_run16 := by decide +kernel

private theorem box5382_9_gram12_run : box5382_9_gram11_left.bind (run row5382Orientation.signs 21 0x95a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a776b55063) = box5382_9_gram12_run16 :=
  run_from_eq row5382Orientation.signs 8 13 0x95a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a776b55063 box5382_9_gram12_run0_eq (run_from_eq row5382Orientation.signs 8 5 0x95a797a595a797a595a797a595a797a595a797a595a797a595a7 box5382_9_gram12_run8_eq (box5382_9_gram12_run16_eq))

private def box5382_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_9_gram12_run16 0 0 6 7 (136080988477681) false).map Grid.toRows)
private def box5382_9_gram12_left : Option (Grid 12) := box5382_9_gram12_leftRows.map Grid.ofRows
private theorem box5382_9_gram12_left_eq : splitChild? row5382Orientation.signs box5382_9_gram12_run16 0 0 6 7 (136080988477681) false = box5382_9_gram12_left := by decide +kernel

private def box5382_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_9_gram12_run16 0 0 6 7 (136080988477681) true).map Grid.toRows)
private def box5382_9_gram12_right : Option (Grid 12) := box5382_9_gram12_rightRows.map Grid.ofRows
private theorem box5382_9_gram12_right_eq : splitChild? row5382Orientation.signs box5382_9_gram12_run16 0 0 6 7 (136080988477681) true = box5382_9_gram12_right := by decide +kernel

private def box5382_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram12_left.bind (run row5382Orientation.signs 5 0xb1838162827697a57163))).map Grid.toRows)
private def box5382_9_gram13_run0 : Option (Grid 12) := box5382_9_gram13_run0Rows.map Grid.ofRows
private theorem box5382_9_gram13_run0_eq : (box5382_9_gram12_left.bind (run row5382Orientation.signs 5 0xb1838162827697a57163)) = box5382_9_gram13_run0 := by decide +kernel

private theorem box5382_9_gram13_run : box5382_9_gram12_left.bind (run row5382Orientation.signs 5 0xb1838162827697a57163) = box5382_9_gram13_run0 :=
  box5382_9_gram13_run0_eq

private def box5382_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_9_gram13_run0 0 0 5 6 (45632104991607) false).map Grid.toRows)
private def box5382_9_gram13_left : Option (Grid 12) := box5382_9_gram13_leftRows.map Grid.ofRows
private theorem box5382_9_gram13_left_eq : splitChild? row5382Orientation.signs box5382_9_gram13_run0 0 0 5 6 (45632104991607) false = box5382_9_gram13_left := by decide +kernel

private def box5382_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_9_gram13_run0 0 0 5 6 (45632104991607) true).map Grid.toRows)
private def box5382_9_gram13_right : Option (Grid 12) := box5382_9_gram13_rightRows.map Grid.ofRows
private theorem box5382_9_gram13_right_eq : splitChild? row5382Orientation.signs box5382_9_gram13_run0 0 0 5 6 (45632104991607) true = box5382_9_gram13_right := by decide +kernel

private def box5382_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram13_left.bind (run row5382Orientation.signs 2 0xa2b5b265))).map Grid.toRows)
private def box5382_9_gram14_run0 : Option (Grid 12) := box5382_9_gram14_run0Rows.map Grid.ofRows
private theorem box5382_9_gram14_run0_eq : (box5382_9_gram13_left.bind (run row5382Orientation.signs 2 0xa2b5b265)) = box5382_9_gram14_run0 := by decide +kernel

private theorem box5382_9_gram14_run : box5382_9_gram13_left.bind (run row5382Orientation.signs 2 0xa2b5b265) = box5382_9_gram14_run0 :=
  box5382_9_gram14_run0_eq

private def box5382_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_9_gram14_run0 0 0 6 7 (120390726488402) false).map Grid.toRows)
private def box5382_9_gram14_left : Option (Grid 12) := box5382_9_gram14_leftRows.map Grid.ofRows
private theorem box5382_9_gram14_left_eq : splitChild? row5382Orientation.signs box5382_9_gram14_run0 0 0 6 7 (120390726488402) false = box5382_9_gram14_left := by decide +kernel

private def box5382_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_9_gram14_run0 0 0 6 7 (120390726488402) true).map Grid.toRows)
private def box5382_9_gram14_right : Option (Grid 12) := box5382_9_gram14_rightRows.map Grid.ofRows
private theorem box5382_9_gram14_right_eq : splitChild? row5382Orientation.signs box5382_9_gram14_run0 0 0 6 7 (120390726488402) true = box5382_9_gram14_right := by decide +kernel

private def box5382_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram14_left.bind (run row5382Orientation.signs 8 0x218681949832913221303296937697a297a6a675))).map Grid.toRows)
private def box5382_9_gram15_run0 : Option (Grid 12) := box5382_9_gram15_run0Rows.map Grid.ofRows
private theorem box5382_9_gram15_run0_eq : (box5382_9_gram14_left.bind (run row5382Orientation.signs 8 0x218681949832913221303296937697a297a6a675)) = box5382_9_gram15_run0 := by decide +kernel

private def box5382_9_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram15_run0.bind (run row5382Orientation.signs 2 0x21868194))).map Grid.toRows)
private def box5382_9_gram15_run8 : Option (Grid 12) := box5382_9_gram15_run8Rows.map Grid.ofRows
private theorem box5382_9_gram15_run8_eq : (box5382_9_gram15_run0.bind (run row5382Orientation.signs 2 0x21868194)) = box5382_9_gram15_run8 := by decide +kernel

private theorem box5382_9_gram15_run : box5382_9_gram14_left.bind (run row5382Orientation.signs 10 0x218681949832913221303296937697a297a6a675) = box5382_9_gram15_run8 :=
  run_from_eq row5382Orientation.signs 8 2 0x218681949832913221303296937697a297a6a675 box5382_9_gram15_run0_eq (box5382_9_gram15_run8_eq)

def box5382_9_gram15 : Tree 12 := .close 10 0x218681949832913221303296937697a297a6a675
private theorem box5382_9_gram15_checked : box5382_9_gram15.checkToFrom row5382Orientation.signs (fun _ => false) box5382_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box5382_9_gram15_run (by decide +kernel)

private def box5382_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram14_right.bind (run row5382Orientation.signs 8 0xa187a8968796a1967196917697a58194918461739763a17281629832953291327132932171302130321095a73296937697a59184a173976370639362816298326032213095a797a63296a376937653768276a6759763))).map Grid.toRows)
private def box5382_9_gram16_run0 : Option (Grid 12) := box5382_9_gram16_run0Rows.map Grid.ofRows
private theorem box5382_9_gram16_run0_eq : (box5382_9_gram14_right.bind (run row5382Orientation.signs 8 0xa187a8968796a1967196917697a58194918461739763a17281629832953291327132932171302130321095a73296937697a59184a173976370639362816298326032213095a797a63296a376937653768276a6759763)) = box5382_9_gram16_run0 := by decide +kernel

private def box5382_9_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram16_run0.bind (run row5382Orientation.signs 8 0xa187a8968796a1967196917697a58194918461739763a17281629832953291327132932171302130321095a73296937697a59184a173976370639362816298326032213095a7))).map Grid.toRows)
private def box5382_9_gram16_run8 : Option (Grid 12) := box5382_9_gram16_run8Rows.map Grid.ofRows
private theorem box5382_9_gram16_run8_eq : (box5382_9_gram16_run0.bind (run row5382Orientation.signs 8 0xa187a8968796a1967196917697a58194918461739763a17281629832953291327132932171302130321095a73296937697a59184a173976370639362816298326032213095a7)) = box5382_9_gram16_run8 := by decide +kernel

private def box5382_9_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram16_run8.bind (run row5382Orientation.signs 8 0xa187a8968796a1967196917697a58194918461739763a17281629832953291327132932171302130321095a73296937697a59184a173))).map Grid.toRows)
private def box5382_9_gram16_run16 : Option (Grid 12) := box5382_9_gram16_run16Rows.map Grid.ofRows
private theorem box5382_9_gram16_run16_eq : (box5382_9_gram16_run8.bind (run row5382Orientation.signs 8 0xa187a8968796a1967196917697a58194918461739763a17281629832953291327132932171302130321095a73296937697a59184a173)) = box5382_9_gram16_run16 := by decide +kernel

private def box5382_9_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram16_run16.bind (run row5382Orientation.signs 8 0xa187a8968796a1967196917697a58194918461739763a1728162983295329132713293217130))).map Grid.toRows)
private def box5382_9_gram16_run24 : Option (Grid 12) := box5382_9_gram16_run24Rows.map Grid.ofRows
private theorem box5382_9_gram16_run24_eq : (box5382_9_gram16_run16.bind (run row5382Orientation.signs 8 0xa187a8968796a1967196917697a58194918461739763a1728162983295329132713293217130)) = box5382_9_gram16_run24 := by decide +kernel

private def box5382_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram16_run24.bind (run row5382Orientation.signs 8 0xa187a8968796a1967196917697a58194918461739763))).map Grid.toRows)
private def box5382_9_gram16_run32 : Option (Grid 12) := box5382_9_gram16_run32Rows.map Grid.ofRows
private theorem box5382_9_gram16_run32_eq : (box5382_9_gram16_run24.bind (run row5382Orientation.signs 8 0xa187a8968796a1967196917697a58194918461739763)) = box5382_9_gram16_run32 := by decide +kernel

private def box5382_9_gram16_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram16_run32.bind (run row5382Orientation.signs 3 0xa187a8968796))).map Grid.toRows)
private def box5382_9_gram16_run40 : Option (Grid 12) := box5382_9_gram16_run40Rows.map Grid.ofRows
private theorem box5382_9_gram16_run40_eq : (box5382_9_gram16_run32.bind (run row5382Orientation.signs 3 0xa187a8968796)) = box5382_9_gram16_run40 := by decide +kernel

private theorem box5382_9_gram16_run : box5382_9_gram14_right.bind (run row5382Orientation.signs 43 0xa187a8968796a1967196917697a58194918461739763a17281629832953291327132932171302130321095a73296937697a59184a173976370639362816298326032213095a797a63296a376937653768276a6759763) = box5382_9_gram16_run40 :=
  run_from_eq row5382Orientation.signs 8 35 0xa187a8968796a1967196917697a58194918461739763a17281629832953291327132932171302130321095a73296937697a59184a173976370639362816298326032213095a797a63296a376937653768276a6759763 box5382_9_gram16_run0_eq (run_from_eq row5382Orientation.signs 8 27 0xa187a8968796a1967196917697a58194918461739763a17281629832953291327132932171302130321095a73296937697a59184a173976370639362816298326032213095a7 box5382_9_gram16_run8_eq (run_from_eq row5382Orientation.signs 8 19 0xa187a8968796a1967196917697a58194918461739763a17281629832953291327132932171302130321095a73296937697a59184a173 box5382_9_gram16_run16_eq (run_from_eq row5382Orientation.signs 8 11 0xa187a8968796a1967196917697a58194918461739763a1728162983295329132713293217130 box5382_9_gram16_run24_eq (run_from_eq row5382Orientation.signs 8 3 0xa187a8968796a1967196917697a58194918461739763 box5382_9_gram16_run32_eq (box5382_9_gram16_run40_eq)))))

def box5382_9_gram16 : Tree 12 := .close 43 0xa187a8968796a1967196917697a58194918461739763a17281629832953291327132932171302130321095a73296937697a59184a173976370639362816298326032213095a797a63296a376937653768276a6759763
private theorem box5382_9_gram16_checked : box5382_9_gram16.checkToFrom row5382Orientation.signs (fun _ => false) box5382_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box5382_9_gram16_run (by decide +kernel)

def box5382_9_gram14 : Tree 12 := .split 2 0xa2b5b265 6 7 (120390726488402) box5382_9_gram15 box5382_9_gram16
private theorem box5382_9_gram14_checked : box5382_9_gram14.checkToFrom row5382Orientation.signs (fun _ => false) box5382_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box5382_9_gram14_run box5382_9_gram14_left_eq box5382_9_gram14_right_eq box5382_9_gram15_checked box5382_9_gram16_checked

private def box5382_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram13_right.bind (run row5382Orientation.signs 8 0xb075706350626052b031b370b13050b7b3a7b387a376b0758765b073706350636053b1625062b05285b7a675b2656053536250626052))).map Grid.toRows)
private def box5382_9_gram17_run0 : Option (Grid 12) := box5382_9_gram17_run0Rows.map Grid.ofRows
private theorem box5382_9_gram17_run0_eq : (box5382_9_gram13_right.bind (run row5382Orientation.signs 8 0xb075706350626052b031b370b13050b7b3a7b387a376b0758765b073706350636053b1625062b05285b7a675b2656053536250626052)) = box5382_9_gram17_run0 := by decide +kernel

private def box5382_9_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram17_run0.bind (run row5382Orientation.signs 8 0xb075706350626052b031b370b13050b7b3a7b387a376b0758765b073706350636053b1625062))).map Grid.toRows)
private def box5382_9_gram17_run8 : Option (Grid 12) := box5382_9_gram17_run8Rows.map Grid.ofRows
private theorem box5382_9_gram17_run8_eq : (box5382_9_gram17_run0.bind (run row5382Orientation.signs 8 0xb075706350626052b031b370b13050b7b3a7b387a376b0758765b073706350636053b1625062)) = box5382_9_gram17_run8 := by decide +kernel

private def box5382_9_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram17_run8.bind (run row5382Orientation.signs 8 0xb075706350626052b031b370b13050b7b3a7b387a376))).map Grid.toRows)
private def box5382_9_gram17_run16 : Option (Grid 12) := box5382_9_gram17_run16Rows.map Grid.ofRows
private theorem box5382_9_gram17_run16_eq : (box5382_9_gram17_run8.bind (run row5382Orientation.signs 8 0xb075706350626052b031b370b13050b7b3a7b387a376)) = box5382_9_gram17_run16 := by decide +kernel

private def box5382_9_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram17_run16.bind (run row5382Orientation.signs 3 0xb07570635062))).map Grid.toRows)
private def box5382_9_gram17_run24 : Option (Grid 12) := box5382_9_gram17_run24Rows.map Grid.ofRows
private theorem box5382_9_gram17_run24_eq : (box5382_9_gram17_run16.bind (run row5382Orientation.signs 3 0xb07570635062)) = box5382_9_gram17_run24 := by decide +kernel

private theorem box5382_9_gram17_run : box5382_9_gram13_right.bind (run row5382Orientation.signs 27 0xb075706350626052b031b370b13050b7b3a7b387a376b0758765b073706350636053b1625062b05285b7a675b2656053536250626052) = box5382_9_gram17_run24 :=
  run_from_eq row5382Orientation.signs 8 19 0xb075706350626052b031b370b13050b7b3a7b387a376b0758765b073706350636053b1625062b05285b7a675b2656053536250626052 box5382_9_gram17_run0_eq (run_from_eq row5382Orientation.signs 8 11 0xb075706350626052b031b370b13050b7b3a7b387a376b0758765b073706350636053b1625062 box5382_9_gram17_run8_eq (run_from_eq row5382Orientation.signs 8 3 0xb075706350626052b031b370b13050b7b3a7b387a376 box5382_9_gram17_run16_eq (box5382_9_gram17_run24_eq)))

def box5382_9_gram17 : Tree 12 := .close 27 0xb075706350626052b031b370b13050b7b3a7b387a376b0758765b073706350636053b1625062b05285b7a675b2656053536250626052
private theorem box5382_9_gram17_checked : box5382_9_gram17.checkToFrom row5382Orientation.signs (fun _ => false) box5382_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box5382_9_gram17_run (by decide +kernel)

def box5382_9_gram13 : Tree 12 := .split 5 0xb1838162827697a57163 5 6 (45632104991607) box5382_9_gram14 box5382_9_gram17
private theorem box5382_9_gram13_checked : box5382_9_gram13.checkToFrom row5382Orientation.signs (fun _ => false) box5382_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box5382_9_gram13_run box5382_9_gram13_left_eq box5382_9_gram13_right_eq box5382_9_gram14_checked box5382_9_gram17_checked

private def box5382_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram12_right.bind (run row5382Orientation.signs 8 0x92313210937676b597a5918498538162213085b753b795a765a7b3a7b38797a63296a37693768276a6b5b675a67397638762))).map Grid.toRows)
private def box5382_9_gram18_run0 : Option (Grid 12) := box5382_9_gram18_run0Rows.map Grid.ofRows
private theorem box5382_9_gram18_run0_eq : (box5382_9_gram12_right.bind (run row5382Orientation.signs 8 0x92313210937676b597a5918498538162213085b753b795a765a7b3a7b38797a63296a37693768276a6b5b675a67397638762)) = box5382_9_gram18_run0 := by decide +kernel

private def box5382_9_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram18_run0.bind (run row5382Orientation.signs 8 0x92313210937676b597a5918498538162213085b753b795a765a7b3a7b38797a63296))).map Grid.toRows)
private def box5382_9_gram18_run8 : Option (Grid 12) := box5382_9_gram18_run8Rows.map Grid.ofRows
private theorem box5382_9_gram18_run8_eq : (box5382_9_gram18_run0.bind (run row5382Orientation.signs 8 0x92313210937676b597a5918498538162213085b753b795a765a7b3a7b38797a63296)) = box5382_9_gram18_run8 := by decide +kernel

private def box5382_9_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram18_run8.bind (run row5382Orientation.signs 8 0x92313210937676b597a59184985381622130))).map Grid.toRows)
private def box5382_9_gram18_run16 : Option (Grid 12) := box5382_9_gram18_run16Rows.map Grid.ofRows
private theorem box5382_9_gram18_run16_eq : (box5382_9_gram18_run8.bind (run row5382Orientation.signs 8 0x92313210937676b597a59184985381622130)) = box5382_9_gram18_run16 := by decide +kernel

private def box5382_9_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram18_run16.bind (run row5382Orientation.signs 1 0x9231))).map Grid.toRows)
private def box5382_9_gram18_run24 : Option (Grid 12) := box5382_9_gram18_run24Rows.map Grid.ofRows
private theorem box5382_9_gram18_run24_eq : (box5382_9_gram18_run16.bind (run row5382Orientation.signs 1 0x9231)) = box5382_9_gram18_run24 := by decide +kernel

private theorem box5382_9_gram18_run : box5382_9_gram12_right.bind (run row5382Orientation.signs 25 0x92313210937676b597a5918498538162213085b753b795a765a7b3a7b38797a63296a37693768276a6b5b675a67397638762) = box5382_9_gram18_run24 :=
  run_from_eq row5382Orientation.signs 8 17 0x92313210937676b597a5918498538162213085b753b795a765a7b3a7b38797a63296a37693768276a6b5b675a67397638762 box5382_9_gram18_run0_eq (run_from_eq row5382Orientation.signs 8 9 0x92313210937676b597a5918498538162213085b753b795a765a7b3a7b38797a63296 box5382_9_gram18_run8_eq (run_from_eq row5382Orientation.signs 8 1 0x92313210937676b597a59184985381622130 box5382_9_gram18_run16_eq (box5382_9_gram18_run24_eq)))

def box5382_9_gram18 : Tree 12 := .close 25 0x92313210937676b597a5918498538162213085b753b795a765a7b3a7b38797a63296a37693768276a6b5b675a67397638762
private theorem box5382_9_gram18_checked : box5382_9_gram18.checkToFrom row5382Orientation.signs (fun _ => false) box5382_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box5382_9_gram18_run (by decide +kernel)

def box5382_9_gram12 : Tree 12 := .split 21 0x95a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a776b55063 6 7 (136080988477681) box5382_9_gram13 box5382_9_gram18
private theorem box5382_9_gram12_checked : box5382_9_gram12.checkToFrom row5382Orientation.signs (fun _ => false) box5382_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box5382_9_gram12_run box5382_9_gram12_left_eq box5382_9_gram12_right_eq box5382_9_gram13_checked box5382_9_gram18_checked

private def box5382_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram11_right.bind (run row5382Orientation.signs 8 0x70b5b075b07370636053b06265a753a7a376a6b576b5b675b2655062))).map Grid.toRows)
private def box5382_9_gram19_run0 : Option (Grid 12) := box5382_9_gram19_run0Rows.map Grid.ofRows
private theorem box5382_9_gram19_run0_eq : (box5382_9_gram11_right.bind (run row5382Orientation.signs 8 0x70b5b075b07370636053b06265a753a7a376a6b576b5b675b2655062)) = box5382_9_gram19_run0 := by decide +kernel

private def box5382_9_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram19_run0.bind (run row5382Orientation.signs 6 0x70b5b075b07370636053b062))).map Grid.toRows)
private def box5382_9_gram19_run8 : Option (Grid 12) := box5382_9_gram19_run8Rows.map Grid.ofRows
private theorem box5382_9_gram19_run8_eq : (box5382_9_gram19_run0.bind (run row5382Orientation.signs 6 0x70b5b075b07370636053b062)) = box5382_9_gram19_run8 := by decide +kernel

private theorem box5382_9_gram19_run : box5382_9_gram11_right.bind (run row5382Orientation.signs 14 0x70b5b075b07370636053b06265a753a7a376a6b576b5b675b2655062) = box5382_9_gram19_run8 :=
  run_from_eq row5382Orientation.signs 8 6 0x70b5b075b07370636053b06265a753a7a376a6b576b5b675b2655062 box5382_9_gram19_run0_eq (box5382_9_gram19_run8_eq)

def box5382_9_gram19 : Tree 12 := .close 14 0x70b5b075b07370636053b06265a753a7a376a6b576b5b675b2655062
private theorem box5382_9_gram19_checked : box5382_9_gram19.checkToFrom row5382Orientation.signs (fun _ => false) box5382_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box5382_9_gram19_run (by decide +kernel)

def box5382_9_gram11 : Tree 12 := .split 6 0xa673a3b7b6a7b38797638762 5 6 (67946803121300) box5382_9_gram12 box5382_9_gram19
private theorem box5382_9_gram11_checked : box5382_9_gram11.checkToFrom row5382Orientation.signs (fun _ => false) box5382_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box5382_9_gram11_run box5382_9_gram11_left_eq box5382_9_gram11_right_eq box5382_9_gram12_checked box5382_9_gram19_checked

def box5382_9_gram1 : Tree 12 := .split 18 0x9362603232102130321032612130321032612130321032612130321076b5326121303210 6 7 (104700464499123) box5382_9_gram2 box5382_9_gram11
private theorem box5382_9_gram1_checked : box5382_9_gram1.checkToFrom row5382Orientation.signs (fun _ => false) box5382_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box5382_9_gram1_run box5382_9_gram1_left_eq box5382_9_gram1_right_eq box5382_9_gram2_checked box5382_9_gram11_checked

private def box5382_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram0_right.bind (run row5382Orientation.signs 8 0xa095a075907590635062a052603295615130321065a776b597a5a29593659563506260526032))).map Grid.toRows)
private def box5382_9_gram20_run0 : Option (Grid 12) := box5382_9_gram20_run0Rows.map Grid.ofRows
private theorem box5382_9_gram20_run0_eq : (box5382_9_gram0_right.bind (run row5382Orientation.signs 8 0xa095a075907590635062a052603295615130321065a776b597a5a29593659563506260526032)) = box5382_9_gram20_run0 := by decide +kernel

private def box5382_9_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram20_run0.bind (run row5382Orientation.signs 8 0xa095a075907590635062a052603295615130321065a7))).map Grid.toRows)
private def box5382_9_gram20_run8 : Option (Grid 12) := box5382_9_gram20_run8Rows.map Grid.ofRows
private theorem box5382_9_gram20_run8_eq : (box5382_9_gram20_run0.bind (run row5382Orientation.signs 8 0xa095a075907590635062a052603295615130321065a7)) = box5382_9_gram20_run8 := by decide +kernel

private def box5382_9_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_9_gram20_run8.bind (run row5382Orientation.signs 3 0xa095a0759075))).map Grid.toRows)
private def box5382_9_gram20_run16 : Option (Grid 12) := box5382_9_gram20_run16Rows.map Grid.ofRows
private theorem box5382_9_gram20_run16_eq : (box5382_9_gram20_run8.bind (run row5382Orientation.signs 3 0xa095a0759075)) = box5382_9_gram20_run16 := by decide +kernel

private theorem box5382_9_gram20_run : box5382_9_gram0_right.bind (run row5382Orientation.signs 19 0xa095a075907590635062a052603295615130321065a776b597a5a29593659563506260526032) = box5382_9_gram20_run16 :=
  run_from_eq row5382Orientation.signs 8 11 0xa095a075907590635062a052603295615130321065a776b597a5a29593659563506260526032 box5382_9_gram20_run0_eq (run_from_eq row5382Orientation.signs 8 3 0xa095a075907590635062a052603295615130321065a7 box5382_9_gram20_run8_eq (box5382_9_gram20_run16_eq))

def box5382_9_gram20 : Tree 12 := .close 19 0xa095a075907590635062a052603295615130321065a776b597a5a29593659563506260526032
private theorem box5382_9_gram20_checked : box5382_9_gram20.checkToFrom row5382Orientation.signs (fun _ => false) box5382_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box5382_9_gram20_run (by decide +kernel)

def box5382_9_gram0 : Tree 12 := .split 14 0x326121303210a2953261213032103261213032105163657232612130 5 6 (113417175218204) box5382_9_gram1 box5382_9_gram20
private theorem box5382_9_gram0_checked : box5382_9_gram0.checkToFrom row5382Orientation.signs (fun _ => false) box5382_9_start = true :=
  Tree.checkToFrom_split_eq box5382_9_gram0_run box5382_9_gram0_left_eq box5382_9_gram0_right_eq box5382_9_gram1_checked box5382_9_gram20_checked

def box5382_9 : CoherenceTree 12 := .box box5382_9_gram0

theorem box5382_9_checked : box5382_9.withAngles row5382Pattern row5382Orientation.signs row5382Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5382Pattern) (s := row5382Orientation.signs) (cuts := row5382Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box5382_9_gram0)
    box5382_9_start_eq box5382_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
