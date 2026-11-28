module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5390Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5390Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5390 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5390_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5390Pattern row5390Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box5390_10_start : Option (Grid 12) := box5390_10_startRows.map Grid.ofRows
private theorem box5390_10_start_eq : (some (angleStart row5390Pattern row5390Cuts (208959985835573, 209329421742506))) = box5390_10_start := by decide +kernel

private def box5390_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_10_start.bind (run row5390Orientation.signs 8 0x32612130321032612130321065a776b332612130321085bab7a8b16351632130))).map Grid.toRows)
private def box5390_10_gram0_run0 : Option (Grid 12) := box5390_10_gram0_run0Rows.map Grid.ofRows
private theorem box5390_10_gram0_run0_eq : (box5390_10_start.bind (run row5390Orientation.signs 8 0x32612130321032612130321065a776b332612130321085bab7a8b16351632130)) = box5390_10_gram0_run0 := by decide +kernel

private def box5390_10_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_10_gram0_run0.bind (run row5390Orientation.signs 8 0x32612130321032612130321065a776b3))).map Grid.toRows)
private def box5390_10_gram0_run8 : Option (Grid 12) := box5390_10_gram0_run8Rows.map Grid.ofRows
private theorem box5390_10_gram0_run8_eq : (box5390_10_gram0_run0.bind (run row5390Orientation.signs 8 0x32612130321032612130321065a776b3)) = box5390_10_gram0_run8 := by decide +kernel

private theorem box5390_10_gram0_run : box5390_10_start.bind (run row5390Orientation.signs 16 0x32612130321032612130321065a776b332612130321085bab7a8b16351632130) = box5390_10_gram0_run8 :=
  run_from_eq row5390Orientation.signs 8 8 0x32612130321032612130321065a776b332612130321085bab7a8b16351632130 box5390_10_gram0_run0_eq (box5390_10_gram0_run8_eq)

private def box5390_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_10_gram0_run8 0 0 5 6 (110317800507142) false).map Grid.toRows)
private def box5390_10_gram0_left : Option (Grid 12) := box5390_10_gram0_leftRows.map Grid.ofRows
private theorem box5390_10_gram0_left_eq : splitChild? row5390Orientation.signs box5390_10_gram0_run8 0 0 5 6 (110317800507142) false = box5390_10_gram0_left := by decide +kernel

private def box5390_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_10_gram0_run8 0 0 5 6 (110317800507142) true).map Grid.toRows)
private def box5390_10_gram0_right : Option (Grid 12) := box5390_10_gram0_rightRows.map Grid.ofRows
private theorem box5390_10_gram0_right_eq : splitChild? row5390Orientation.signs box5390_10_gram0_run8 0 0 5 6 (110317800507142) true = box5390_10_gram0_right := by decide +kernel

private def box5390_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_10_gram0_left.bind (run row5390Orientation.signs 8 0x603232102130321082b5b265326121303210))).map Grid.toRows)
private def box5390_10_gram1_run0 : Option (Grid 12) := box5390_10_gram1_run0Rows.map Grid.ofRows
private theorem box5390_10_gram1_run0_eq : (box5390_10_gram0_left.bind (run row5390Orientation.signs 8 0x603232102130321082b5b265326121303210)) = box5390_10_gram1_run0 := by decide +kernel

private def box5390_10_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_10_gram1_run0.bind (run row5390Orientation.signs 1 0x6032))).map Grid.toRows)
private def box5390_10_gram1_run8 : Option (Grid 12) := box5390_10_gram1_run8Rows.map Grid.ofRows
private theorem box5390_10_gram1_run8_eq : (box5390_10_gram1_run0.bind (run row5390Orientation.signs 1 0x6032)) = box5390_10_gram1_run8 := by decide +kernel

private theorem box5390_10_gram1_run : box5390_10_gram0_left.bind (run row5390Orientation.signs 9 0x603232102130321082b5b265326121303210) = box5390_10_gram1_run8 :=
  run_from_eq row5390Orientation.signs 8 1 0x603232102130321082b5b265326121303210 box5390_10_gram1_run0_eq (box5390_10_gram1_run8_eq)

private def box5390_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_10_gram1_run8 0 0 6 7 (106815200534708) false).map Grid.toRows)
private def box5390_10_gram1_left : Option (Grid 12) := box5390_10_gram1_leftRows.map Grid.ofRows
private theorem box5390_10_gram1_left_eq : splitChild? row5390Orientation.signs box5390_10_gram1_run8 0 0 6 7 (106815200534708) false = box5390_10_gram1_left := by decide +kernel

private def box5390_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_10_gram1_run8 0 0 6 7 (106815200534708) true).map Grid.toRows)
private def box5390_10_gram1_right : Option (Grid 12) := box5390_10_gram1_rightRows.map Grid.ofRows
private theorem box5390_10_gram1_right_eq : splitChild? row5390Orientation.signs box5390_10_gram1_run8 0 0 6 7 (106815200534708) true = box5390_10_gram1_right := by decide +kernel

private def box5390_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_10_gram1_left.bind (run row5390Orientation.signs 1 0x7163))).map Grid.toRows)
private def box5390_10_gram2_run0 : Option (Grid 12) := box5390_10_gram2_run0Rows.map Grid.ofRows
private theorem box5390_10_gram2_run0_eq : (box5390_10_gram1_left.bind (run row5390Orientation.signs 1 0x7163)) = box5390_10_gram2_run0 := by decide +kernel

private theorem box5390_10_gram2_run : box5390_10_gram1_left.bind (run row5390Orientation.signs 1 0x7163) = box5390_10_gram2_run0 :=
  box5390_10_gram2_run0_eq

private def box5390_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_10_gram2_run0 0 0 5 6 (69548081382926) false).map Grid.toRows)
private def box5390_10_gram2_left : Option (Grid 12) := box5390_10_gram2_leftRows.map Grid.ofRows
private theorem box5390_10_gram2_left_eq : splitChild? row5390Orientation.signs box5390_10_gram2_run0 0 0 5 6 (69548081382926) false = box5390_10_gram2_left := by decide +kernel

private def box5390_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_10_gram2_run0 0 0 5 6 (69548081382926) true).map Grid.toRows)
private def box5390_10_gram2_right : Option (Grid 12) := box5390_10_gram2_rightRows.map Grid.ofRows
private theorem box5390_10_gram2_right_eq : splitChild? row5390Orientation.signs box5390_10_gram2_run0 0 0 5 6 (69548081382926) true = box5390_10_gram2_right := by decide +kernel

private def box5390_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_10_gram2_left.bind (run row5390Orientation.signs 2 0xb652b265))).map Grid.toRows)
private def box5390_10_gram3_run0 : Option (Grid 12) := box5390_10_gram3_run0Rows.map Grid.ofRows
private theorem box5390_10_gram3_run0_eq : (box5390_10_gram2_left.bind (run row5390Orientation.signs 2 0xb652b265)) = box5390_10_gram3_run0 := by decide +kernel

private theorem box5390_10_gram3_run : box5390_10_gram2_left.bind (run row5390Orientation.signs 2 0xb652b265) = box5390_10_gram3_run0 :=
  box5390_10_gram3_run0_eq

def box5390_10_gram3 : Tree 12 := .close 2 0xb652b265
private theorem box5390_10_gram3_checked : box5390_10_gram3.checkToFrom row5390Orientation.signs (fun _ => false) box5390_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box5390_10_gram3_run (by decide +kernel)

private def box5390_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_10_gram2_right.bind (run row5390Orientation.signs 2 0x51625062))).map Grid.toRows)
private def box5390_10_gram4_run0 : Option (Grid 12) := box5390_10_gram4_run0Rows.map Grid.ofRows
private theorem box5390_10_gram4_run0_eq : (box5390_10_gram2_right.bind (run row5390Orientation.signs 2 0x51625062)) = box5390_10_gram4_run0 := by decide +kernel

private theorem box5390_10_gram4_run : box5390_10_gram2_right.bind (run row5390Orientation.signs 2 0x51625062) = box5390_10_gram4_run0 :=
  box5390_10_gram4_run0_eq

private def box5390_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_10_gram4_run0 0 0 6 7 (69766359682691) false).map Grid.toRows)
private def box5390_10_gram4_left : Option (Grid 12) := box5390_10_gram4_leftRows.map Grid.ofRows
private theorem box5390_10_gram4_left_eq : splitChild? row5390Orientation.signs box5390_10_gram4_run0 0 0 6 7 (69766359682691) false = box5390_10_gram4_left := by decide +kernel

private def box5390_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_10_gram4_run0 0 0 6 7 (69766359682691) true).map Grid.toRows)
private def box5390_10_gram4_right : Option (Grid 12) := box5390_10_gram4_rightRows.map Grid.ofRows
private theorem box5390_10_gram4_right_eq : splitChild? row5390Orientation.signs box5390_10_gram4_run0 0 0 6 7 (69766359682691) true = box5390_10_gram4_right := by decide +kernel

private def box5390_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_10_gram4_left.bind (run row5390Orientation.signs 7 0x6075506276305076607370636072))).map Grid.toRows)
private def box5390_10_gram5_run0 : Option (Grid 12) := box5390_10_gram5_run0Rows.map Grid.ofRows
private theorem box5390_10_gram5_run0_eq : (box5390_10_gram4_left.bind (run row5390Orientation.signs 7 0x6075506276305076607370636072)) = box5390_10_gram5_run0 := by decide +kernel

private theorem box5390_10_gram5_run : box5390_10_gram4_left.bind (run row5390Orientation.signs 7 0x6075506276305076607370636072) = box5390_10_gram5_run0 :=
  box5390_10_gram5_run0_eq

def box5390_10_gram5 : Tree 12 := .close 7 0x6075506276305076607370636072
private theorem box5390_10_gram5_checked : box5390_10_gram5.checkToFrom row5390Orientation.signs (fun _ => false) box5390_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box5390_10_gram5_run (by decide +kernel)

private theorem box5390_10_gram6_run : box5390_10_gram4_right.bind (run row5390Orientation.signs 0 0x0) = box5390_10_gram4_right :=
  run_from_zero row5390Orientation.signs 0 box5390_10_gram4_right

private def box5390_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_10_gram4_right 0 0 5 6 (89932940945034) false).map Grid.toRows)
private def box5390_10_gram6_left : Option (Grid 12) := box5390_10_gram6_leftRows.map Grid.ofRows
private theorem box5390_10_gram6_left_eq : splitChild? row5390Orientation.signs box5390_10_gram4_right 0 0 5 6 (89932940945034) false = box5390_10_gram6_left := by decide +kernel

private def box5390_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_10_gram4_right 0 0 5 6 (89932940945034) true).map Grid.toRows)
private def box5390_10_gram6_right : Option (Grid 12) := box5390_10_gram6_rightRows.map Grid.ofRows
private theorem box5390_10_gram6_right_eq : splitChild? row5390Orientation.signs box5390_10_gram4_right 0 0 5 6 (89932940945034) true = box5390_10_gram6_right := by decide +kernel

private def box5390_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_10_gram6_left.bind (run row5390Orientation.signs 8 0xa1b8b1a8ba75a153a3b281a25362b1625162b75061302130a120321082baa2b7a0b732b5a295a063a153605353625162b062506260329561b7502130321060535162b062506260322130a37632b5a675b765b2656053))).map Grid.toRows)
private def box5390_10_gram7_run0 : Option (Grid 12) := box5390_10_gram7_run0Rows.map Grid.ofRows
private theorem box5390_10_gram7_run0_eq : (box5390_10_gram6_left.bind (run row5390Orientation.signs 8 0xa1b8b1a8ba75a153a3b281a25362b1625162b75061302130a120321082baa2b7a0b732b5a295a063a153605353625162b062506260329561b7502130321060535162b062506260322130a37632b5a675b765b2656053)) = box5390_10_gram7_run0 := by decide +kernel

private def box5390_10_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_10_gram7_run0.bind (run row5390Orientation.signs 8 0xa1b8b1a8ba75a153a3b281a25362b1625162b75061302130a120321082baa2b7a0b732b5a295a063a153605353625162b062506260329561b7502130321060535162b0625062))).map Grid.toRows)
private def box5390_10_gram7_run8 : Option (Grid 12) := box5390_10_gram7_run8Rows.map Grid.ofRows
private theorem box5390_10_gram7_run8_eq : (box5390_10_gram7_run0.bind (run row5390Orientation.signs 8 0xa1b8b1a8ba75a153a3b281a25362b1625162b75061302130a120321082baa2b7a0b732b5a295a063a153605353625162b062506260329561b7502130321060535162b0625062)) = box5390_10_gram7_run8 := by decide +kernel

private def box5390_10_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_10_gram7_run8.bind (run row5390Orientation.signs 8 0xa1b8b1a8ba75a153a3b281a25362b1625162b75061302130a120321082baa2b7a0b732b5a295a063a153605353625162b06250626032))).map Grid.toRows)
private def box5390_10_gram7_run16 : Option (Grid 12) := box5390_10_gram7_run16Rows.map Grid.ofRows
private theorem box5390_10_gram7_run16_eq : (box5390_10_gram7_run8.bind (run row5390Orientation.signs 8 0xa1b8b1a8ba75a153a3b281a25362b1625162b75061302130a120321082baa2b7a0b732b5a295a063a153605353625162b06250626032)) = box5390_10_gram7_run16 := by decide +kernel

private def box5390_10_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_10_gram7_run16.bind (run row5390Orientation.signs 8 0xa1b8b1a8ba75a153a3b281a25362b1625162b75061302130a120321082baa2b7a0b732b5a295))).map Grid.toRows)
private def box5390_10_gram7_run24 : Option (Grid 12) := box5390_10_gram7_run24Rows.map Grid.ofRows
private theorem box5390_10_gram7_run24_eq : (box5390_10_gram7_run16.bind (run row5390Orientation.signs 8 0xa1b8b1a8ba75a153a3b281a25362b1625162b75061302130a120321082baa2b7a0b732b5a295)) = box5390_10_gram7_run24 := by decide +kernel

private def box5390_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_10_gram7_run24.bind (run row5390Orientation.signs 8 0xa1b8b1a8ba75a153a3b281a25362b1625162b7506130))).map Grid.toRows)
private def box5390_10_gram7_run32 : Option (Grid 12) := box5390_10_gram7_run32Rows.map Grid.ofRows
private theorem box5390_10_gram7_run32_eq : (box5390_10_gram7_run24.bind (run row5390Orientation.signs 8 0xa1b8b1a8ba75a153a3b281a25362b1625162b7506130)) = box5390_10_gram7_run32 := by decide +kernel

private def box5390_10_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_10_gram7_run32.bind (run row5390Orientation.signs 3 0xa1b8b1a8ba75))).map Grid.toRows)
private def box5390_10_gram7_run40 : Option (Grid 12) := box5390_10_gram7_run40Rows.map Grid.ofRows
private theorem box5390_10_gram7_run40_eq : (box5390_10_gram7_run32.bind (run row5390Orientation.signs 3 0xa1b8b1a8ba75)) = box5390_10_gram7_run40 := by decide +kernel

private theorem box5390_10_gram7_run : box5390_10_gram6_left.bind (run row5390Orientation.signs 43 0xa1b8b1a8ba75a153a3b281a25362b1625162b75061302130a120321082baa2b7a0b732b5a295a063a153605353625162b062506260329561b7502130321060535162b062506260322130a37632b5a675b765b2656053) = box5390_10_gram7_run40 :=
  run_from_eq row5390Orientation.signs 8 35 0xa1b8b1a8ba75a153a3b281a25362b1625162b75061302130a120321082baa2b7a0b732b5a295a063a153605353625162b062506260329561b7502130321060535162b062506260322130a37632b5a675b765b2656053 box5390_10_gram7_run0_eq (run_from_eq row5390Orientation.signs 8 27 0xa1b8b1a8ba75a153a3b281a25362b1625162b75061302130a120321082baa2b7a0b732b5a295a063a153605353625162b062506260329561b7502130321060535162b0625062 box5390_10_gram7_run8_eq (run_from_eq row5390Orientation.signs 8 19 0xa1b8b1a8ba75a153a3b281a25362b1625162b75061302130a120321082baa2b7a0b732b5a295a063a153605353625162b06250626032 box5390_10_gram7_run16_eq (run_from_eq row5390Orientation.signs 8 11 0xa1b8b1a8ba75a153a3b281a25362b1625162b75061302130a120321082baa2b7a0b732b5a295 box5390_10_gram7_run24_eq (run_from_eq row5390Orientation.signs 8 3 0xa1b8b1a8ba75a153a3b281a25362b1625162b7506130 box5390_10_gram7_run32_eq (box5390_10_gram7_run40_eq)))))

def box5390_10_gram7 : Tree 12 := .close 43 0xa1b8b1a8ba75a153a3b281a25362b1625162b75061302130a120321082baa2b7a0b732b5a295a063a153605353625162b062506260329561b7502130321060535162b062506260322130a37632b5a675b765b2656053
private theorem box5390_10_gram7_checked : box5390_10_gram7.checkToFrom row5390Orientation.signs (fun _ => false) box5390_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box5390_10_gram7_run (by decide +kernel)

private def box5390_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_10_gram6_right.bind (run row5390Orientation.signs 8 0x51a9a1b8a1769165a173a3b281929872b1625162213082baa37632b5a295a6759765b265916551629561))).map Grid.toRows)
private def box5390_10_gram8_run0 : Option (Grid 12) := box5390_10_gram8_run0Rows.map Grid.ofRows
private theorem box5390_10_gram8_run0_eq : (box5390_10_gram6_right.bind (run row5390Orientation.signs 8 0x51a9a1b8a1769165a173a3b281929872b1625162213082baa37632b5a295a6759765b265916551629561)) = box5390_10_gram8_run0 := by decide +kernel

private def box5390_10_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_10_gram8_run0.bind (run row5390Orientation.signs 8 0x51a9a1b8a1769165a173a3b281929872b1625162213082baa376))).map Grid.toRows)
private def box5390_10_gram8_run8 : Option (Grid 12) := box5390_10_gram8_run8Rows.map Grid.ofRows
private theorem box5390_10_gram8_run8_eq : (box5390_10_gram8_run0.bind (run row5390Orientation.signs 8 0x51a9a1b8a1769165a173a3b281929872b1625162213082baa376)) = box5390_10_gram8_run8 := by decide +kernel

private def box5390_10_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_10_gram8_run8.bind (run row5390Orientation.signs 5 0x51a9a1b8a1769165a173))).map Grid.toRows)
private def box5390_10_gram8_run16 : Option (Grid 12) := box5390_10_gram8_run16Rows.map Grid.ofRows
private theorem box5390_10_gram8_run16_eq : (box5390_10_gram8_run8.bind (run row5390Orientation.signs 5 0x51a9a1b8a1769165a173)) = box5390_10_gram8_run16 := by decide +kernel

private theorem box5390_10_gram8_run : box5390_10_gram6_right.bind (run row5390Orientation.signs 21 0x51a9a1b8a1769165a173a3b281929872b1625162213082baa37632b5a295a6759765b265916551629561) = box5390_10_gram8_run16 :=
  run_from_eq row5390Orientation.signs 8 13 0x51a9a1b8a1769165a173a3b281929872b1625162213082baa37632b5a295a6759765b265916551629561 box5390_10_gram8_run0_eq (run_from_eq row5390Orientation.signs 8 5 0x51a9a1b8a1769165a173a3b281929872b1625162213082baa376 box5390_10_gram8_run8_eq (box5390_10_gram8_run16_eq))

def box5390_10_gram8 : Tree 12 := .close 21 0x51a9a1b8a1769165a173a3b281929872b1625162213082baa37632b5a295a6759765b265916551629561
private theorem box5390_10_gram8_checked : box5390_10_gram8.checkToFrom row5390Orientation.signs (fun _ => false) box5390_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box5390_10_gram8_run (by decide +kernel)

def box5390_10_gram6 : Tree 12 := .split 0 0x0 5 6 (89932940945034) box5390_10_gram7 box5390_10_gram8
private theorem box5390_10_gram6_checked : box5390_10_gram6.checkToFrom row5390Orientation.signs (fun _ => false) box5390_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box5390_10_gram6_run box5390_10_gram6_left_eq box5390_10_gram6_right_eq box5390_10_gram7_checked box5390_10_gram8_checked

def box5390_10_gram4 : Tree 12 := .split 2 0x51625062 6 7 (69766359682691) box5390_10_gram5 box5390_10_gram6
private theorem box5390_10_gram4_checked : box5390_10_gram4.checkToFrom row5390Orientation.signs (fun _ => false) box5390_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box5390_10_gram4_run box5390_10_gram4_left_eq box5390_10_gram4_right_eq box5390_10_gram5_checked box5390_10_gram6_checked

def box5390_10_gram2 : Tree 12 := .split 1 0x7163 5 6 (69548081382926) box5390_10_gram3 box5390_10_gram4
private theorem box5390_10_gram2_checked : box5390_10_gram2.checkToFrom row5390Orientation.signs (fun _ => false) box5390_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box5390_10_gram2_run box5390_10_gram2_left_eq box5390_10_gram2_right_eq box5390_10_gram3_checked box5390_10_gram4_checked

private def box5390_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_10_gram1_right.bind (run row5390Orientation.signs 8 0xb0a8a0b66082b05280414031431040b840b7508750b38062b05280314031b47050b3b05243817480508750b370638162b052a05260327481826180314031837021303210a2b85087816243818261803183702130321032b571b350b37063b072b1628162b06280626032803121303210b276768286728162213082b532b5a6878576b276827670638672b762))).map Grid.toRows)
private def box5390_10_gram9_run0 : Option (Grid 12) := box5390_10_gram9_run0Rows.map Grid.ofRows
private theorem box5390_10_gram9_run0_eq : (box5390_10_gram1_right.bind (run row5390Orientation.signs 8 0xb0a8a0b66082b05280414031431040b840b7508750b38062b05280314031b47050b3b05243817480508750b370638162b052a05260327481826180314031837021303210a2b85087816243818261803183702130321032b571b350b37063b072b1628162b06280626032803121303210b276768286728162213082b532b5a6878576b276827670638672b762)) = box5390_10_gram9_run0 := by decide +kernel

private def box5390_10_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_10_gram9_run0.bind (run row5390Orientation.signs 8 0xb0a8a0b66082b05280414031431040b840b7508750b38062b05280314031b47050b3b05243817480508750b370638162b052a05260327481826180314031837021303210a2b85087816243818261803183702130321032b571b350b37063b072b1628162b06280626032803121303210b276768286728162213082b5))).map Grid.toRows)
private def box5390_10_gram9_run8 : Option (Grid 12) := box5390_10_gram9_run8Rows.map Grid.ofRows
private theorem box5390_10_gram9_run8_eq : (box5390_10_gram9_run0.bind (run row5390Orientation.signs 8 0xb0a8a0b66082b05280414031431040b840b7508750b38062b05280314031b47050b3b05243817480508750b370638162b052a05260327481826180314031837021303210a2b85087816243818261803183702130321032b571b350b37063b072b1628162b06280626032803121303210b276768286728162213082b5)) = box5390_10_gram9_run8 := by decide +kernel

private def box5390_10_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_10_gram9_run8.bind (run row5390Orientation.signs 8 0xb0a8a0b66082b05280414031431040b840b7508750b38062b05280314031b47050b3b05243817480508750b370638162b052a05260327481826180314031837021303210a2b85087816243818261803183702130321032b571b350b37063b072b1628162b062806260328031))).map Grid.toRows)
private def box5390_10_gram9_run16 : Option (Grid 12) := box5390_10_gram9_run16Rows.map Grid.ofRows
private theorem box5390_10_gram9_run16_eq : (box5390_10_gram9_run8.bind (run row5390Orientation.signs 8 0xb0a8a0b66082b05280414031431040b840b7508750b38062b05280314031b47050b3b05243817480508750b370638162b052a05260327481826180314031837021303210a2b85087816243818261803183702130321032b571b350b37063b072b1628162b062806260328031)) = box5390_10_gram9_run16 := by decide +kernel

private def box5390_10_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_10_gram9_run16.bind (run row5390Orientation.signs 8 0xb0a8a0b66082b05280414031431040b840b7508750b38062b05280314031b47050b3b05243817480508750b370638162b052a05260327481826180314031837021303210a2b85087816243818261803183702130321032b571b350b3))).map Grid.toRows)
private def box5390_10_gram9_run24 : Option (Grid 12) := box5390_10_gram9_run24Rows.map Grid.ofRows
private theorem box5390_10_gram9_run24_eq : (box5390_10_gram9_run16.bind (run row5390Orientation.signs 8 0xb0a8a0b66082b05280414031431040b840b7508750b38062b05280314031b47050b3b05243817480508750b370638162b052a05260327481826180314031837021303210a2b85087816243818261803183702130321032b571b350b3)) = box5390_10_gram9_run24 := by decide +kernel

private def box5390_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_10_gram9_run24.bind (run row5390Orientation.signs 8 0xb0a8a0b66082b05280414031431040b840b7508750b38062b05280314031b47050b3b05243817480508750b370638162b052a05260327481826180314031837021303210a2b8508781624381))).map Grid.toRows)
private def box5390_10_gram9_run32 : Option (Grid 12) := box5390_10_gram9_run32Rows.map Grid.ofRows
private theorem box5390_10_gram9_run32_eq : (box5390_10_gram9_run24.bind (run row5390Orientation.signs 8 0xb0a8a0b66082b05280414031431040b840b7508750b38062b05280314031b47050b3b05243817480508750b370638162b052a05260327481826180314031837021303210a2b8508781624381)) = box5390_10_gram9_run32 := by decide +kernel

private def box5390_10_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_10_gram9_run32.bind (run row5390Orientation.signs 8 0xb0a8a0b66082b05280414031431040b840b7508750b38062b05280314031b47050b3b05243817480508750b370638162b052a0526032748182618031))).map Grid.toRows)
private def box5390_10_gram9_run40 : Option (Grid 12) := box5390_10_gram9_run40Rows.map Grid.ofRows
private theorem box5390_10_gram9_run40_eq : (box5390_10_gram9_run32.bind (run row5390Orientation.signs 8 0xb0a8a0b66082b05280414031431040b840b7508750b38062b05280314031b47050b3b05243817480508750b370638162b052a0526032748182618031)) = box5390_10_gram9_run40 := by decide +kernel

private def box5390_10_gram9_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_10_gram9_run40.bind (run row5390Orientation.signs 8 0xb0a8a0b66082b05280414031431040b840b7508750b38062b05280314031b47050b3b05243817480508750b3))).map Grid.toRows)
private def box5390_10_gram9_run48 : Option (Grid 12) := box5390_10_gram9_run48Rows.map Grid.ofRows
private theorem box5390_10_gram9_run48_eq : (box5390_10_gram9_run40.bind (run row5390Orientation.signs 8 0xb0a8a0b66082b05280414031431040b840b7508750b38062b05280314031b47050b3b05243817480508750b3)) = box5390_10_gram9_run48 := by decide +kernel

private def box5390_10_gram9_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_10_gram9_run48.bind (run row5390Orientation.signs 8 0xb0a8a0b66082b05280414031431040b840b7508750b38062b0528031))).map Grid.toRows)
private def box5390_10_gram9_run56 : Option (Grid 12) := box5390_10_gram9_run56Rows.map Grid.ofRows
private theorem box5390_10_gram9_run56_eq : (box5390_10_gram9_run48.bind (run row5390Orientation.signs 8 0xb0a8a0b66082b05280414031431040b840b7508750b38062b0528031)) = box5390_10_gram9_run56 := by decide +kernel

private def box5390_10_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_10_gram9_run56.bind (run row5390Orientation.signs 6 0xb0a8a0b66082b05280414031))).map Grid.toRows)
private def box5390_10_gram9_run64 : Option (Grid 12) := box5390_10_gram9_run64Rows.map Grid.ofRows
private theorem box5390_10_gram9_run64_eq : (box5390_10_gram9_run56.bind (run row5390Orientation.signs 6 0xb0a8a0b66082b05280414031)) = box5390_10_gram9_run64 := by decide +kernel

private theorem box5390_10_gram9_run : box5390_10_gram1_right.bind (run row5390Orientation.signs 70 0xb0a8a0b66082b05280414031431040b840b7508750b38062b05280314031b47050b3b05243817480508750b370638162b052a05260327481826180314031837021303210a2b85087816243818261803183702130321032b571b350b37063b072b1628162b06280626032803121303210b276768286728162213082b532b5a6878576b276827670638672b762) = box5390_10_gram9_run64 :=
  run_from_eq row5390Orientation.signs 8 62 0xb0a8a0b66082b05280414031431040b840b7508750b38062b05280314031b47050b3b05243817480508750b370638162b052a05260327481826180314031837021303210a2b85087816243818261803183702130321032b571b350b37063b072b1628162b06280626032803121303210b276768286728162213082b532b5a6878576b276827670638672b762 box5390_10_gram9_run0_eq (run_from_eq row5390Orientation.signs 8 54 0xb0a8a0b66082b05280414031431040b840b7508750b38062b05280314031b47050b3b05243817480508750b370638162b052a05260327481826180314031837021303210a2b85087816243818261803183702130321032b571b350b37063b072b1628162b06280626032803121303210b276768286728162213082b5 box5390_10_gram9_run8_eq (run_from_eq row5390Orientation.signs 8 46 0xb0a8a0b66082b05280414031431040b840b7508750b38062b05280314031b47050b3b05243817480508750b370638162b052a05260327481826180314031837021303210a2b85087816243818261803183702130321032b571b350b37063b072b1628162b062806260328031 box5390_10_gram9_run16_eq (run_from_eq row5390Orientation.signs 8 38 0xb0a8a0b66082b05280414031431040b840b7508750b38062b05280314031b47050b3b05243817480508750b370638162b052a05260327481826180314031837021303210a2b85087816243818261803183702130321032b571b350b3 box5390_10_gram9_run24_eq (run_from_eq row5390Orientation.signs 8 30 0xb0a8a0b66082b05280414031431040b840b7508750b38062b05280314031b47050b3b05243817480508750b370638162b052a05260327481826180314031837021303210a2b8508781624381 box5390_10_gram9_run32_eq (run_from_eq row5390Orientation.signs 8 22 0xb0a8a0b66082b05280414031431040b840b7508750b38062b05280314031b47050b3b05243817480508750b370638162b052a0526032748182618031 box5390_10_gram9_run40_eq (run_from_eq row5390Orientation.signs 8 14 0xb0a8a0b66082b05280414031431040b840b7508750b38062b05280314031b47050b3b05243817480508750b3 box5390_10_gram9_run48_eq (run_from_eq row5390Orientation.signs 8 6 0xb0a8a0b66082b05280414031431040b840b7508750b38062b0528031 box5390_10_gram9_run56_eq (box5390_10_gram9_run64_eq))))))))

def box5390_10_gram9 : Tree 12 := .close 70 0xb0a8a0b66082b05280414031431040b840b7508750b38062b05280314031b47050b3b05243817480508750b370638162b052a05260327481826180314031837021303210a2b85087816243818261803183702130321032b571b350b37063b072b1628162b06280626032803121303210b276768286728162213082b532b5a6878576b276827670638672b762
private theorem box5390_10_gram9_checked : box5390_10_gram9.checkToFrom row5390Orientation.signs (fun _ => false) box5390_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box5390_10_gram9_run (by decide +kernel)

def box5390_10_gram1 : Tree 12 := .split 9 0x603232102130321082b5b265326121303210 6 7 (106815200534708) box5390_10_gram2 box5390_10_gram9
private theorem box5390_10_gram1_checked : box5390_10_gram1.checkToFrom row5390Orientation.signs (fun _ => false) box5390_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box5390_10_gram1_run box5390_10_gram1_left_eq box5390_10_gram1_right_eq box5390_10_gram2_checked box5390_10_gram9_checked

private def box5390_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_10_gram0_right.bind (run row5390Orientation.signs 8 0x509797a59063506260526032956150315130321051969765936550626052603221303210))).map Grid.toRows)
private def box5390_10_gram10_run0 : Option (Grid 12) := box5390_10_gram10_run0Rows.map Grid.ofRows
private theorem box5390_10_gram10_run0_eq : (box5390_10_gram0_right.bind (run row5390Orientation.signs 8 0x509797a59063506260526032956150315130321051969765936550626052603221303210)) = box5390_10_gram10_run0 := by decide +kernel

private def box5390_10_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_10_gram10_run0.bind (run row5390Orientation.signs 8 0x509797a590635062605260329561503151303210))).map Grid.toRows)
private def box5390_10_gram10_run8 : Option (Grid 12) := box5390_10_gram10_run8Rows.map Grid.ofRows
private theorem box5390_10_gram10_run8_eq : (box5390_10_gram10_run0.bind (run row5390Orientation.signs 8 0x509797a590635062605260329561503151303210)) = box5390_10_gram10_run8 := by decide +kernel

private def box5390_10_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_10_gram10_run8.bind (run row5390Orientation.signs 2 0x509797a5))).map Grid.toRows)
private def box5390_10_gram10_run16 : Option (Grid 12) := box5390_10_gram10_run16Rows.map Grid.ofRows
private theorem box5390_10_gram10_run16_eq : (box5390_10_gram10_run8.bind (run row5390Orientation.signs 2 0x509797a5)) = box5390_10_gram10_run16 := by decide +kernel

private theorem box5390_10_gram10_run : box5390_10_gram0_right.bind (run row5390Orientation.signs 18 0x509797a59063506260526032956150315130321051969765936550626052603221303210) = box5390_10_gram10_run16 :=
  run_from_eq row5390Orientation.signs 8 10 0x509797a59063506260526032956150315130321051969765936550626052603221303210 box5390_10_gram10_run0_eq (run_from_eq row5390Orientation.signs 8 2 0x509797a590635062605260329561503151303210 box5390_10_gram10_run8_eq (box5390_10_gram10_run16_eq))

def box5390_10_gram10 : Tree 12 := .close 18 0x509797a59063506260526032956150315130321051969765936550626052603221303210
private theorem box5390_10_gram10_checked : box5390_10_gram10.checkToFrom row5390Orientation.signs (fun _ => false) box5390_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box5390_10_gram10_run (by decide +kernel)

def box5390_10_gram0 : Tree 12 := .split 16 0x32612130321032612130321065a776b332612130321085bab7a8b16351632130 5 6 (110317800507142) box5390_10_gram1 box5390_10_gram10
private theorem box5390_10_gram0_checked : box5390_10_gram0.checkToFrom row5390Orientation.signs (fun _ => false) box5390_10_start = true :=
  Tree.checkToFrom_split_eq box5390_10_gram0_run box5390_10_gram0_left_eq box5390_10_gram0_right_eq box5390_10_gram1_checked box5390_10_gram10_checked

def box5390_10 : CoherenceTree 12 := .box box5390_10_gram0

theorem box5390_10_checked : box5390_10.withAngles row5390Pattern row5390Orientation.signs row5390Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5390Pattern) (s := row5390Orientation.signs) (cuts := row5390Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box5390_10_gram0)
    box5390_10_start_eq box5390_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
