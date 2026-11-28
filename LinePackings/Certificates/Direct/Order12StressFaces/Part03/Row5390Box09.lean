module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5390Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5390Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5390 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5390_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5390Pattern row5390Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box5390_9_start : Option (Grid 12) := box5390_9_startRows.map Grid.ofRows
private theorem box5390_9_start_eq : (some (angleStart row5390Pattern row5390Cuts (208590549928640, 208959985835573))) = box5390_9_start := by decide +kernel

private def box5390_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_start.bind (run row5390Orientation.signs 8 0x32612130321032612130321032612130321032612130321032612130321032612130321065a776b332612130321085bab7a8b1635163326121303210))).map Grid.toRows)
private def box5390_9_gram0_run0 : Option (Grid 12) := box5390_9_gram0_run0Rows.map Grid.ofRows
private theorem box5390_9_gram0_run0_eq : (box5390_9_start.bind (run row5390Orientation.signs 8 0x32612130321032612130321032612130321032612130321032612130321032612130321065a776b332612130321085bab7a8b1635163326121303210)) = box5390_9_gram0_run0 := by decide +kernel

private def box5390_9_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram0_run0.bind (run row5390Orientation.signs 8 0x32612130321032612130321032612130321032612130321032612130321032612130321065a776b332612130))).map Grid.toRows)
private def box5390_9_gram0_run8 : Option (Grid 12) := box5390_9_gram0_run8Rows.map Grid.ofRows
private theorem box5390_9_gram0_run8_eq : (box5390_9_gram0_run0.bind (run row5390Orientation.signs 8 0x32612130321032612130321032612130321032612130321032612130321032612130321065a776b332612130)) = box5390_9_gram0_run8 := by decide +kernel

private def box5390_9_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram0_run8.bind (run row5390Orientation.signs 8 0x32612130321032612130321032612130321032612130321032612130))).map Grid.toRows)
private def box5390_9_gram0_run16 : Option (Grid 12) := box5390_9_gram0_run16Rows.map Grid.ofRows
private theorem box5390_9_gram0_run16_eq : (box5390_9_gram0_run8.bind (run row5390Orientation.signs 8 0x32612130321032612130321032612130321032612130321032612130)) = box5390_9_gram0_run16 := by decide +kernel

private def box5390_9_gram0_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram0_run16.bind (run row5390Orientation.signs 6 0x326121303210326121303210))).map Grid.toRows)
private def box5390_9_gram0_run24 : Option (Grid 12) := box5390_9_gram0_run24Rows.map Grid.ofRows
private theorem box5390_9_gram0_run24_eq : (box5390_9_gram0_run16.bind (run row5390Orientation.signs 6 0x326121303210326121303210)) = box5390_9_gram0_run24 := by decide +kernel

private theorem box5390_9_gram0_run : box5390_9_start.bind (run row5390Orientation.signs 30 0x32612130321032612130321032612130321032612130321032612130321032612130321065a776b332612130321085bab7a8b1635163326121303210) = box5390_9_gram0_run24 :=
  run_from_eq row5390Orientation.signs 8 22 0x32612130321032612130321032612130321032612130321032612130321032612130321065a776b332612130321085bab7a8b1635163326121303210 box5390_9_gram0_run0_eq (run_from_eq row5390Orientation.signs 8 14 0x32612130321032612130321032612130321032612130321032612130321032612130321065a776b332612130 box5390_9_gram0_run8_eq (run_from_eq row5390Orientation.signs 8 6 0x32612130321032612130321032612130321032612130321032612130 box5390_9_gram0_run16_eq (box5390_9_gram0_run24_eq)))

private def box5390_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_9_gram0_run24 0 0 5 6 (110724851058414) false).map Grid.toRows)
private def box5390_9_gram0_left : Option (Grid 12) := box5390_9_gram0_leftRows.map Grid.ofRows
private theorem box5390_9_gram0_left_eq : splitChild? row5390Orientation.signs box5390_9_gram0_run24 0 0 5 6 (110724851058414) false = box5390_9_gram0_left := by decide +kernel

private def box5390_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_9_gram0_run24 0 0 5 6 (110724851058414) true).map Grid.toRows)
private def box5390_9_gram0_right : Option (Grid 12) := box5390_9_gram0_rightRows.map Grid.ofRows
private theorem box5390_9_gram0_right_eq : splitChild? row5390Orientation.signs box5390_9_gram0_run24 0 0 5 6 (110724851058414) true = box5390_9_gram0_right := by decide +kernel

private def box5390_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram0_left.bind (run row5390Orientation.signs 2 0x82b5b265))).map Grid.toRows)
private def box5390_9_gram1_run0 : Option (Grid 12) := box5390_9_gram1_run0Rows.map Grid.ofRows
private theorem box5390_9_gram1_run0_eq : (box5390_9_gram0_left.bind (run row5390Orientation.signs 2 0x82b5b265)) = box5390_9_gram1_run0 := by decide +kernel

private theorem box5390_9_gram1_run : box5390_9_gram0_left.bind (run row5390Orientation.signs 2 0x82b5b265) = box5390_9_gram1_run0 :=
  box5390_9_gram1_run0_eq

private def box5390_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_9_gram1_run0 0 0 6 7 (106778247076468) false).map Grid.toRows)
private def box5390_9_gram1_left : Option (Grid 12) := box5390_9_gram1_leftRows.map Grid.ofRows
private theorem box5390_9_gram1_left_eq : splitChild? row5390Orientation.signs box5390_9_gram1_run0 0 0 6 7 (106778247076468) false = box5390_9_gram1_left := by decide +kernel

private def box5390_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_9_gram1_run0 0 0 6 7 (106778247076468) true).map Grid.toRows)
private def box5390_9_gram1_right : Option (Grid 12) := box5390_9_gram1_rightRows.map Grid.ofRows
private theorem box5390_9_gram1_right_eq : splitChild? row5390Orientation.signs box5390_9_gram1_run0 0 0 6 7 (106778247076468) true = box5390_9_gram1_right := by decide +kernel

private theorem box5390_9_gram2_run : box5390_9_gram1_left.bind (run row5390Orientation.signs 0 0x0) = box5390_9_gram1_left :=
  run_from_zero row5390Orientation.signs 0 box5390_9_gram1_left

private def box5390_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_9_gram1_left 0 0 5 6 (69203571580371) false).map Grid.toRows)
private def box5390_9_gram2_left : Option (Grid 12) := box5390_9_gram2_leftRows.map Grid.ofRows
private theorem box5390_9_gram2_left_eq : splitChild? row5390Orientation.signs box5390_9_gram1_left 0 0 5 6 (69203571580371) false = box5390_9_gram2_left := by decide +kernel

private def box5390_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_9_gram1_left 0 0 5 6 (69203571580371) true).map Grid.toRows)
private def box5390_9_gram2_right : Option (Grid 12) := box5390_9_gram2_rightRows.map Grid.ofRows
private theorem box5390_9_gram2_right_eq : splitChild? row5390Orientation.signs box5390_9_gram1_left 0 0 5 6 (69203571580371) true = box5390_9_gram2_right := by decide +kernel

private def box5390_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram2_left.bind (run row5390Orientation.signs 2 0xb652b265))).map Grid.toRows)
private def box5390_9_gram3_run0 : Option (Grid 12) := box5390_9_gram3_run0Rows.map Grid.ofRows
private theorem box5390_9_gram3_run0_eq : (box5390_9_gram2_left.bind (run row5390Orientation.signs 2 0xb652b265)) = box5390_9_gram3_run0 := by decide +kernel

private theorem box5390_9_gram3_run : box5390_9_gram2_left.bind (run row5390Orientation.signs 2 0xb652b265) = box5390_9_gram3_run0 :=
  box5390_9_gram3_run0_eq

def box5390_9_gram3 : Tree 12 := .close 2 0xb652b265
private theorem box5390_9_gram3_checked : box5390_9_gram3.checkToFrom row5390Orientation.signs (fun _ => false) box5390_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box5390_9_gram3_run (by decide +kernel)

private def box5390_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram2_right.bind (run row5390Orientation.signs 8 0x82ba321082b597a5a295916590635062603295612130857632b59365b2655162))).map Grid.toRows)
private def box5390_9_gram4_run0 : Option (Grid 12) := box5390_9_gram4_run0Rows.map Grid.ofRows
private theorem box5390_9_gram4_run0_eq : (box5390_9_gram2_right.bind (run row5390Orientation.signs 8 0x82ba321082b597a5a295916590635062603295612130857632b59365b2655162)) = box5390_9_gram4_run0 := by decide +kernel

private def box5390_9_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram4_run0.bind (run row5390Orientation.signs 8 0x82ba321082b597a5a295916590635062))).map Grid.toRows)
private def box5390_9_gram4_run8 : Option (Grid 12) := box5390_9_gram4_run8Rows.map Grid.ofRows
private theorem box5390_9_gram4_run8_eq : (box5390_9_gram4_run0.bind (run row5390Orientation.signs 8 0x82ba321082b597a5a295916590635062)) = box5390_9_gram4_run8 := by decide +kernel

private theorem box5390_9_gram4_run : box5390_9_gram2_right.bind (run row5390Orientation.signs 16 0x82ba321082b597a5a295916590635062603295612130857632b59365b2655162) = box5390_9_gram4_run8 :=
  run_from_eq row5390Orientation.signs 8 8 0x82ba321082b597a5a295916590635062603295612130857632b59365b2655162 box5390_9_gram4_run0_eq (box5390_9_gram4_run8_eq)

private def box5390_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_9_gram4_run8 0 0 6 7 (69231004609268) false).map Grid.toRows)
private def box5390_9_gram4_left : Option (Grid 12) := box5390_9_gram4_leftRows.map Grid.ofRows
private theorem box5390_9_gram4_left_eq : splitChild? row5390Orientation.signs box5390_9_gram4_run8 0 0 6 7 (69231004609268) false = box5390_9_gram4_left := by decide +kernel

private def box5390_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_9_gram4_run8 0 0 6 7 (69231004609268) true).map Grid.toRows)
private def box5390_9_gram4_right : Option (Grid 12) := box5390_9_gram4_rightRows.map Grid.ofRows
private theorem box5390_9_gram4_right_eq : splitChild? row5390Orientation.signs box5390_9_gram4_run8 0 0 6 7 (69231004609268) true = box5390_9_gram4_right := by decide +kernel

private def box5390_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram4_left.bind (run row5390Orientation.signs 8 0x70655073536270625062603265703270326076305076607370636072))).map Grid.toRows)
private def box5390_9_gram5_run0 : Option (Grid 12) := box5390_9_gram5_run0Rows.map Grid.ofRows
private theorem box5390_9_gram5_run0_eq : (box5390_9_gram4_left.bind (run row5390Orientation.signs 8 0x70655073536270625062603265703270326076305076607370636072)) = box5390_9_gram5_run0 := by decide +kernel

private def box5390_9_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram5_run0.bind (run row5390Orientation.signs 6 0x706550735362706250626032))).map Grid.toRows)
private def box5390_9_gram5_run8 : Option (Grid 12) := box5390_9_gram5_run8Rows.map Grid.ofRows
private theorem box5390_9_gram5_run8_eq : (box5390_9_gram5_run0.bind (run row5390Orientation.signs 6 0x706550735362706250626032)) = box5390_9_gram5_run8 := by decide +kernel

private theorem box5390_9_gram5_run : box5390_9_gram4_left.bind (run row5390Orientation.signs 14 0x70655073536270625062603265703270326076305076607370636072) = box5390_9_gram5_run8 :=
  run_from_eq row5390Orientation.signs 8 6 0x70655073536270625062603265703270326076305076607370636072 box5390_9_gram5_run0_eq (box5390_9_gram5_run8_eq)

def box5390_9_gram5 : Tree 12 := .close 14 0x70655073536270625062603265703270326076305076607370636072
private theorem box5390_9_gram5_checked : box5390_9_gram5.checkToFrom row5390Orientation.signs (fun _ => false) box5390_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box5390_9_gram5_run (by decide +kernel)

private def box5390_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram4_right.bind (run row5390Orientation.signs 3 0x819282769076))).map Grid.toRows)
private def box5390_9_gram6_run0 : Option (Grid 12) := box5390_9_gram6_run0Rows.map Grid.ofRows
private theorem box5390_9_gram6_run0_eq : (box5390_9_gram4_right.bind (run row5390Orientation.signs 3 0x819282769076)) = box5390_9_gram6_run0 := by decide +kernel

private theorem box5390_9_gram6_run : box5390_9_gram4_right.bind (run row5390Orientation.signs 3 0x819282769076) = box5390_9_gram6_run0 :=
  box5390_9_gram6_run0_eq

private def box5390_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_9_gram6_run0 0 0 5 6 (89964211319392) false).map Grid.toRows)
private def box5390_9_gram6_left : Option (Grid 12) := box5390_9_gram6_leftRows.map Grid.ofRows
private theorem box5390_9_gram6_left_eq : splitChild? row5390Orientation.signs box5390_9_gram6_run0 0 0 5 6 (89964211319392) false = box5390_9_gram6_left := by decide +kernel

private def box5390_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_9_gram6_run0 0 0 5 6 (89964211319392) true).map Grid.toRows)
private def box5390_9_gram6_right : Option (Grid 12) := box5390_9_gram6_rightRows.map Grid.ofRows
private theorem box5390_9_gram6_right_eq : splitChild? row5390Orientation.signs box5390_9_gram6_run0 0 0 5 6 (89964211319392) true = box5390_9_gram6_right := by decide +kernel

private def box5390_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram6_left.bind (run row5390Orientation.signs 8 0xa153a3b2a182536282a1a821a3b051302130a120321082baa2b7a0b732b5a295ba755063a1536053a3b253625162b062506260329561b75021303210a06360535162b062506260322130a37632b5a675b765b2656053))).map Grid.toRows)
private def box5390_9_gram7_run0 : Option (Grid 12) := box5390_9_gram7_run0Rows.map Grid.ofRows
private theorem box5390_9_gram7_run0_eq : (box5390_9_gram6_left.bind (run row5390Orientation.signs 8 0xa153a3b2a182536282a1a821a3b051302130a120321082baa2b7a0b732b5a295ba755063a1536053a3b253625162b062506260329561b75021303210a06360535162b062506260322130a37632b5a675b765b2656053)) = box5390_9_gram7_run0 := by decide +kernel

private def box5390_9_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram7_run0.bind (run row5390Orientation.signs 8 0xa153a3b2a182536282a1a821a3b051302130a120321082baa2b7a0b732b5a295ba755063a1536053a3b253625162b062506260329561b75021303210a06360535162b0625062))).map Grid.toRows)
private def box5390_9_gram7_run8 : Option (Grid 12) := box5390_9_gram7_run8Rows.map Grid.ofRows
private theorem box5390_9_gram7_run8_eq : (box5390_9_gram7_run0.bind (run row5390Orientation.signs 8 0xa153a3b2a182536282a1a821a3b051302130a120321082baa2b7a0b732b5a295ba755063a1536053a3b253625162b062506260329561b75021303210a06360535162b0625062)) = box5390_9_gram7_run8 := by decide +kernel

private def box5390_9_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram7_run8.bind (run row5390Orientation.signs 8 0xa153a3b2a182536282a1a821a3b051302130a120321082baa2b7a0b732b5a295ba755063a1536053a3b253625162b062506260329561))).map Grid.toRows)
private def box5390_9_gram7_run16 : Option (Grid 12) := box5390_9_gram7_run16Rows.map Grid.ofRows
private theorem box5390_9_gram7_run16_eq : (box5390_9_gram7_run8.bind (run row5390Orientation.signs 8 0xa153a3b2a182536282a1a821a3b051302130a120321082baa2b7a0b732b5a295ba755063a1536053a3b253625162b062506260329561)) = box5390_9_gram7_run16 := by decide +kernel

private def box5390_9_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram7_run16.bind (run row5390Orientation.signs 8 0xa153a3b2a182536282a1a821a3b051302130a120321082baa2b7a0b732b5a295ba755063a153))).map Grid.toRows)
private def box5390_9_gram7_run24 : Option (Grid 12) := box5390_9_gram7_run24Rows.map Grid.ofRows
private theorem box5390_9_gram7_run24_eq : (box5390_9_gram7_run16.bind (run row5390Orientation.signs 8 0xa153a3b2a182536282a1a821a3b051302130a120321082baa2b7a0b732b5a295ba755063a153)) = box5390_9_gram7_run24 := by decide +kernel

private def box5390_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram7_run24.bind (run row5390Orientation.signs 8 0xa153a3b2a182536282a1a821a3b051302130a1203210))).map Grid.toRows)
private def box5390_9_gram7_run32 : Option (Grid 12) := box5390_9_gram7_run32Rows.map Grid.ofRows
private theorem box5390_9_gram7_run32_eq : (box5390_9_gram7_run24.bind (run row5390Orientation.signs 8 0xa153a3b2a182536282a1a821a3b051302130a1203210)) = box5390_9_gram7_run32 := by decide +kernel

private def box5390_9_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram7_run32.bind (run row5390Orientation.signs 3 0xa153a3b2a182))).map Grid.toRows)
private def box5390_9_gram7_run40 : Option (Grid 12) := box5390_9_gram7_run40Rows.map Grid.ofRows
private theorem box5390_9_gram7_run40_eq : (box5390_9_gram7_run32.bind (run row5390Orientation.signs 3 0xa153a3b2a182)) = box5390_9_gram7_run40 := by decide +kernel

private theorem box5390_9_gram7_run : box5390_9_gram6_left.bind (run row5390Orientation.signs 43 0xa153a3b2a182536282a1a821a3b051302130a120321082baa2b7a0b732b5a295ba755063a1536053a3b253625162b062506260329561b75021303210a06360535162b062506260322130a37632b5a675b765b2656053) = box5390_9_gram7_run40 :=
  run_from_eq row5390Orientation.signs 8 35 0xa153a3b2a182536282a1a821a3b051302130a120321082baa2b7a0b732b5a295ba755063a1536053a3b253625162b062506260329561b75021303210a06360535162b062506260322130a37632b5a675b765b2656053 box5390_9_gram7_run0_eq (run_from_eq row5390Orientation.signs 8 27 0xa153a3b2a182536282a1a821a3b051302130a120321082baa2b7a0b732b5a295ba755063a1536053a3b253625162b062506260329561b75021303210a06360535162b0625062 box5390_9_gram7_run8_eq (run_from_eq row5390Orientation.signs 8 19 0xa153a3b2a182536282a1a821a3b051302130a120321082baa2b7a0b732b5a295ba755063a1536053a3b253625162b062506260329561 box5390_9_gram7_run16_eq (run_from_eq row5390Orientation.signs 8 11 0xa153a3b2a182536282a1a821a3b051302130a120321082baa2b7a0b732b5a295ba755063a153 box5390_9_gram7_run24_eq (run_from_eq row5390Orientation.signs 8 3 0xa153a3b2a182536282a1a821a3b051302130a1203210 box5390_9_gram7_run32_eq (box5390_9_gram7_run40_eq)))))

def box5390_9_gram7 : Tree 12 := .close 43 0xa153a3b2a182536282a1a821a3b051302130a120321082baa2b7a0b732b5a295ba755063a1536053a3b253625162b062506260329561b75021303210a06360535162b062506260322130a37632b5a675b765b2656053
private theorem box5390_9_gram7_checked : box5390_9_gram7.checkToFrom row5390Orientation.signs (fun _ => false) box5390_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box5390_9_gram7_run (by decide +kernel)

private def box5390_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram6_right.bind (run row5390Orientation.signs 8 0xb1a8a176719581949184a173a1537153a3b2819297829872b162516298219750213082baa2b732b5a295a675b765b26591659065516250629561))).map Grid.toRows)
private def box5390_9_gram8_run0 : Option (Grid 12) := box5390_9_gram8_run0Rows.map Grid.ofRows
private theorem box5390_9_gram8_run0_eq : (box5390_9_gram6_right.bind (run row5390Orientation.signs 8 0xb1a8a176719581949184a173a1537153a3b2819297829872b162516298219750213082baa2b732b5a295a675b765b26591659065516250629561)) = box5390_9_gram8_run0 := by decide +kernel

private def box5390_9_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram8_run0.bind (run row5390Orientation.signs 8 0xb1a8a176719581949184a173a1537153a3b2819297829872b162516298219750213082baa2b732b5a295))).map Grid.toRows)
private def box5390_9_gram8_run8 : Option (Grid 12) := box5390_9_gram8_run8Rows.map Grid.ofRows
private theorem box5390_9_gram8_run8_eq : (box5390_9_gram8_run0.bind (run row5390Orientation.signs 8 0xb1a8a176719581949184a173a1537153a3b2819297829872b162516298219750213082baa2b732b5a295)) = box5390_9_gram8_run8 := by decide +kernel

private def box5390_9_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram8_run8.bind (run row5390Orientation.signs 8 0xb1a8a176719581949184a173a1537153a3b2819297829872b162))).map Grid.toRows)
private def box5390_9_gram8_run16 : Option (Grid 12) := box5390_9_gram8_run16Rows.map Grid.ofRows
private theorem box5390_9_gram8_run16_eq : (box5390_9_gram8_run8.bind (run row5390Orientation.signs 8 0xb1a8a176719581949184a173a1537153a3b2819297829872b162)) = box5390_9_gram8_run16 := by decide +kernel

private def box5390_9_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram8_run16.bind (run row5390Orientation.signs 5 0xb1a8a176719581949184))).map Grid.toRows)
private def box5390_9_gram8_run24 : Option (Grid 12) := box5390_9_gram8_run24Rows.map Grid.ofRows
private theorem box5390_9_gram8_run24_eq : (box5390_9_gram8_run16.bind (run row5390Orientation.signs 5 0xb1a8a176719581949184)) = box5390_9_gram8_run24 := by decide +kernel

private theorem box5390_9_gram8_run : box5390_9_gram6_right.bind (run row5390Orientation.signs 29 0xb1a8a176719581949184a173a1537153a3b2819297829872b162516298219750213082baa2b732b5a295a675b765b26591659065516250629561) = box5390_9_gram8_run24 :=
  run_from_eq row5390Orientation.signs 8 21 0xb1a8a176719581949184a173a1537153a3b2819297829872b162516298219750213082baa2b732b5a295a675b765b26591659065516250629561 box5390_9_gram8_run0_eq (run_from_eq row5390Orientation.signs 8 13 0xb1a8a176719581949184a173a1537153a3b2819297829872b162516298219750213082baa2b732b5a295 box5390_9_gram8_run8_eq (run_from_eq row5390Orientation.signs 8 5 0xb1a8a176719581949184a173a1537153a3b2819297829872b162 box5390_9_gram8_run16_eq (box5390_9_gram8_run24_eq)))

def box5390_9_gram8 : Tree 12 := .close 29 0xb1a8a176719581949184a173a1537153a3b2819297829872b162516298219750213082baa2b732b5a295a675b765b26591659065516250629561
private theorem box5390_9_gram8_checked : box5390_9_gram8.checkToFrom row5390Orientation.signs (fun _ => false) box5390_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box5390_9_gram8_run (by decide +kernel)

def box5390_9_gram6 : Tree 12 := .split 3 0x819282769076 5 6 (89964211319392) box5390_9_gram7 box5390_9_gram8
private theorem box5390_9_gram6_checked : box5390_9_gram6.checkToFrom row5390Orientation.signs (fun _ => false) box5390_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box5390_9_gram6_run box5390_9_gram6_left_eq box5390_9_gram6_right_eq box5390_9_gram7_checked box5390_9_gram8_checked

def box5390_9_gram4 : Tree 12 := .split 16 0x82ba321082b597a5a295916590635062603295612130857632b59365b2655162 6 7 (69231004609268) box5390_9_gram5 box5390_9_gram6
private theorem box5390_9_gram4_checked : box5390_9_gram4.checkToFrom row5390Orientation.signs (fun _ => false) box5390_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box5390_9_gram4_run box5390_9_gram4_left_eq box5390_9_gram4_right_eq box5390_9_gram5_checked box5390_9_gram6_checked

def box5390_9_gram2 : Tree 12 := .split 0 0x0 5 6 (69203571580371) box5390_9_gram3 box5390_9_gram4
private theorem box5390_9_gram2_checked : box5390_9_gram2.checkToFrom row5390Orientation.signs (fun _ => false) box5390_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box5390_9_gram2_run box5390_9_gram2_left_eq box5390_9_gram2_right_eq box5390_9_gram3_checked box5390_9_gram4_checked

private def box5390_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram1_right.bind (run row5390Orientation.signs 8 0x3210328721b682b5b18485b3b47083108062b052408182614031748083702130508732b58062748143818261803140318370b2a8816243818261803183702130321032b5a29571b350b37063b072b1628162b0628062603280312130321095bab2767063768286728162b9326032213082b532b58576b27682768672b762))).map Grid.toRows)
private def box5390_9_gram9_run0 : Option (Grid 12) := box5390_9_gram9_run0Rows.map Grid.ofRows
private theorem box5390_9_gram9_run0_eq : (box5390_9_gram1_right.bind (run row5390Orientation.signs 8 0x3210328721b682b5b18485b3b47083108062b052408182614031748083702130508732b58062748143818261803140318370b2a8816243818261803183702130321032b5a29571b350b37063b072b1628162b0628062603280312130321095bab2767063768286728162b9326032213082b532b58576b27682768672b762)) = box5390_9_gram9_run0 := by decide +kernel

private def box5390_9_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram9_run0.bind (run row5390Orientation.signs 8 0x3210328721b682b5b18485b3b47083108062b052408182614031748083702130508732b58062748143818261803140318370b2a8816243818261803183702130321032b5a29571b350b37063b072b1628162b0628062603280312130321095bab2767063768286728162b9326032))).map Grid.toRows)
private def box5390_9_gram9_run8 : Option (Grid 12) := box5390_9_gram9_run8Rows.map Grid.ofRows
private theorem box5390_9_gram9_run8_eq : (box5390_9_gram9_run0.bind (run row5390Orientation.signs 8 0x3210328721b682b5b18485b3b47083108062b052408182614031748083702130508732b58062748143818261803140318370b2a8816243818261803183702130321032b5a29571b350b37063b072b1628162b0628062603280312130321095bab2767063768286728162b9326032)) = box5390_9_gram9_run8 := by decide +kernel

private def box5390_9_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram9_run8.bind (run row5390Orientation.signs 8 0x3210328721b682b5b18485b3b47083108062b052408182614031748083702130508732b58062748143818261803140318370b2a8816243818261803183702130321032b5a29571b350b37063b072b1628162b06280626032803121303210))).map Grid.toRows)
private def box5390_9_gram9_run16 : Option (Grid 12) := box5390_9_gram9_run16Rows.map Grid.ofRows
private theorem box5390_9_gram9_run16_eq : (box5390_9_gram9_run8.bind (run row5390Orientation.signs 8 0x3210328721b682b5b18485b3b47083108062b052408182614031748083702130508732b58062748143818261803140318370b2a8816243818261803183702130321032b5a29571b350b37063b072b1628162b06280626032803121303210)) = box5390_9_gram9_run16 := by decide +kernel

private def box5390_9_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram9_run16.bind (run row5390Orientation.signs 8 0x3210328721b682b5b18485b3b47083108062b052408182614031748083702130508732b58062748143818261803140318370b2a8816243818261803183702130321032b5a29571b350b37063b072))).map Grid.toRows)
private def box5390_9_gram9_run24 : Option (Grid 12) := box5390_9_gram9_run24Rows.map Grid.ofRows
private theorem box5390_9_gram9_run24_eq : (box5390_9_gram9_run16.bind (run row5390Orientation.signs 8 0x3210328721b682b5b18485b3b47083108062b052408182614031748083702130508732b58062748143818261803140318370b2a8816243818261803183702130321032b5a29571b350b37063b072)) = box5390_9_gram9_run24 := by decide +kernel

private def box5390_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram9_run24.bind (run row5390Orientation.signs 8 0x3210328721b682b5b18485b3b47083108062b052408182614031748083702130508732b58062748143818261803140318370b2a881624381826180318370))).map Grid.toRows)
private def box5390_9_gram9_run32 : Option (Grid 12) := box5390_9_gram9_run32Rows.map Grid.ofRows
private theorem box5390_9_gram9_run32_eq : (box5390_9_gram9_run24.bind (run row5390Orientation.signs 8 0x3210328721b682b5b18485b3b47083108062b052408182614031748083702130508732b58062748143818261803140318370b2a881624381826180318370)) = box5390_9_gram9_run32 := by decide +kernel

private def box5390_9_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram9_run32.bind (run row5390Orientation.signs 8 0x3210328721b682b5b18485b3b47083108062b052408182614031748083702130508732b580627481438182618031))).map Grid.toRows)
private def box5390_9_gram9_run40 : Option (Grid 12) := box5390_9_gram9_run40Rows.map Grid.ofRows
private theorem box5390_9_gram9_run40_eq : (box5390_9_gram9_run32.bind (run row5390Orientation.signs 8 0x3210328721b682b5b18485b3b47083108062b052408182614031748083702130508732b580627481438182618031)) = box5390_9_gram9_run40 := by decide +kernel

private def box5390_9_gram9_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram9_run40.bind (run row5390Orientation.signs 8 0x3210328721b682b5b18485b3b47083108062b05240818261403174808370))).map Grid.toRows)
private def box5390_9_gram9_run48 : Option (Grid 12) := box5390_9_gram9_run48Rows.map Grid.ofRows
private theorem box5390_9_gram9_run48_eq : (box5390_9_gram9_run40.bind (run row5390Orientation.signs 8 0x3210328721b682b5b18485b3b47083108062b05240818261403174808370)) = box5390_9_gram9_run48 := by decide +kernel

private def box5390_9_gram9_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram9_run48.bind (run row5390Orientation.signs 7 0x3210328721b682b5b18485b3b470))).map Grid.toRows)
private def box5390_9_gram9_run56 : Option (Grid 12) := box5390_9_gram9_run56Rows.map Grid.ofRows
private theorem box5390_9_gram9_run56_eq : (box5390_9_gram9_run48.bind (run row5390Orientation.signs 7 0x3210328721b682b5b18485b3b470)) = box5390_9_gram9_run56 := by decide +kernel

private theorem box5390_9_gram9_run : box5390_9_gram1_right.bind (run row5390Orientation.signs 63 0x3210328721b682b5b18485b3b47083108062b052408182614031748083702130508732b58062748143818261803140318370b2a8816243818261803183702130321032b5a29571b350b37063b072b1628162b0628062603280312130321095bab2767063768286728162b9326032213082b532b58576b27682768672b762) = box5390_9_gram9_run56 :=
  run_from_eq row5390Orientation.signs 8 55 0x3210328721b682b5b18485b3b47083108062b052408182614031748083702130508732b58062748143818261803140318370b2a8816243818261803183702130321032b5a29571b350b37063b072b1628162b0628062603280312130321095bab2767063768286728162b9326032213082b532b58576b27682768672b762 box5390_9_gram9_run0_eq (run_from_eq row5390Orientation.signs 8 47 0x3210328721b682b5b18485b3b47083108062b052408182614031748083702130508732b58062748143818261803140318370b2a8816243818261803183702130321032b5a29571b350b37063b072b1628162b0628062603280312130321095bab2767063768286728162b9326032 box5390_9_gram9_run8_eq (run_from_eq row5390Orientation.signs 8 39 0x3210328721b682b5b18485b3b47083108062b052408182614031748083702130508732b58062748143818261803140318370b2a8816243818261803183702130321032b5a29571b350b37063b072b1628162b06280626032803121303210 box5390_9_gram9_run16_eq (run_from_eq row5390Orientation.signs 8 31 0x3210328721b682b5b18485b3b47083108062b052408182614031748083702130508732b58062748143818261803140318370b2a8816243818261803183702130321032b5a29571b350b37063b072 box5390_9_gram9_run24_eq (run_from_eq row5390Orientation.signs 8 23 0x3210328721b682b5b18485b3b47083108062b052408182614031748083702130508732b58062748143818261803140318370b2a881624381826180318370 box5390_9_gram9_run32_eq (run_from_eq row5390Orientation.signs 8 15 0x3210328721b682b5b18485b3b47083108062b052408182614031748083702130508732b580627481438182618031 box5390_9_gram9_run40_eq (run_from_eq row5390Orientation.signs 8 7 0x3210328721b682b5b18485b3b47083108062b05240818261403174808370 box5390_9_gram9_run48_eq (box5390_9_gram9_run56_eq)))))))

def box5390_9_gram9 : Tree 12 := .close 63 0x3210328721b682b5b18485b3b47083108062b052408182614031748083702130508732b58062748143818261803140318370b2a8816243818261803183702130321032b5a29571b350b37063b072b1628162b0628062603280312130321095bab2767063768286728162b9326032213082b532b58576b27682768672b762
private theorem box5390_9_gram9_checked : box5390_9_gram9.checkToFrom row5390Orientation.signs (fun _ => false) box5390_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box5390_9_gram9_run (by decide +kernel)

def box5390_9_gram1 : Tree 12 := .split 2 0x82b5b265 6 7 (106778247076468) box5390_9_gram2 box5390_9_gram9
private theorem box5390_9_gram1_checked : box5390_9_gram1.checkToFrom row5390Orientation.signs (fun _ => false) box5390_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box5390_9_gram1_run box5390_9_gram1_left_eq box5390_9_gram1_right_eq box5390_9_gram2_checked box5390_9_gram9_checked

private def box5390_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram0_right.bind (run row5390Orientation.signs 8 0x509797a590635062603295615130321065a797659365506276526052603221303210))).map Grid.toRows)
private def box5390_9_gram10_run0 : Option (Grid 12) := box5390_9_gram10_run0Rows.map Grid.ofRows
private theorem box5390_9_gram10_run0_eq : (box5390_9_gram0_right.bind (run row5390Orientation.signs 8 0x509797a590635062603295615130321065a797659365506276526052603221303210)) = box5390_9_gram10_run0 := by decide +kernel

private def box5390_9_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram10_run0.bind (run row5390Orientation.signs 8 0x509797a590635062603295615130321065a7))).map Grid.toRows)
private def box5390_9_gram10_run8 : Option (Grid 12) := box5390_9_gram10_run8Rows.map Grid.ofRows
private theorem box5390_9_gram10_run8_eq : (box5390_9_gram10_run0.bind (run row5390Orientation.signs 8 0x509797a590635062603295615130321065a7)) = box5390_9_gram10_run8 := by decide +kernel

private def box5390_9_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_9_gram10_run8.bind (run row5390Orientation.signs 1 0x5097))).map Grid.toRows)
private def box5390_9_gram10_run16 : Option (Grid 12) := box5390_9_gram10_run16Rows.map Grid.ofRows
private theorem box5390_9_gram10_run16_eq : (box5390_9_gram10_run8.bind (run row5390Orientation.signs 1 0x5097)) = box5390_9_gram10_run16 := by decide +kernel

private theorem box5390_9_gram10_run : box5390_9_gram0_right.bind (run row5390Orientation.signs 17 0x509797a590635062603295615130321065a797659365506276526052603221303210) = box5390_9_gram10_run16 :=
  run_from_eq row5390Orientation.signs 8 9 0x509797a590635062603295615130321065a797659365506276526052603221303210 box5390_9_gram10_run0_eq (run_from_eq row5390Orientation.signs 8 1 0x509797a590635062603295615130321065a7 box5390_9_gram10_run8_eq (box5390_9_gram10_run16_eq))

def box5390_9_gram10 : Tree 12 := .close 17 0x509797a590635062603295615130321065a797659365506276526052603221303210
private theorem box5390_9_gram10_checked : box5390_9_gram10.checkToFrom row5390Orientation.signs (fun _ => false) box5390_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box5390_9_gram10_run (by decide +kernel)

def box5390_9_gram0 : Tree 12 := .split 30 0x32612130321032612130321032612130321032612130321032612130321032612130321065a776b332612130321085bab7a8b1635163326121303210 5 6 (110724851058414) box5390_9_gram1 box5390_9_gram10
private theorem box5390_9_gram0_checked : box5390_9_gram0.checkToFrom row5390Orientation.signs (fun _ => false) box5390_9_start = true :=
  Tree.checkToFrom_split_eq box5390_9_gram0_run box5390_9_gram0_left_eq box5390_9_gram0_right_eq box5390_9_gram1_checked box5390_9_gram10_checked

def box5390_9 : CoherenceTree 12 := .box box5390_9_gram0

theorem box5390_9_checked : box5390_9.withAngles row5390Pattern row5390Orientation.signs row5390Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5390Pattern) (s := row5390Orientation.signs) (cuts := row5390Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box5390_9_gram0)
    box5390_9_start_eq box5390_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
