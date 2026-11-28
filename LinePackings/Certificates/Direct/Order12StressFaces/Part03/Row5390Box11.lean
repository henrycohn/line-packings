module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5390Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5390Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5390 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5390_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5390Pattern row5390Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box5390_11_start : Option (Grid 12) := box5390_11_startRows.map Grid.ofRows
private theorem box5390_11_start_eq : (some (angleStart row5390Pattern row5390Cuts (209329421742506, 209698857649439))) = box5390_11_start := by decide +kernel

private def box5390_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_start.bind (run row5390Orientation.signs 8 0x32612130321032612130321065a776b332612130321085bab7a8b1635163326121303210))).map Grid.toRows)
private def box5390_11_gram0_run0 : Option (Grid 12) := box5390_11_gram0_run0Rows.map Grid.ofRows
private theorem box5390_11_gram0_run0_eq : (box5390_11_start.bind (run row5390Orientation.signs 8 0x32612130321032612130321065a776b332612130321085bab7a8b1635163326121303210)) = box5390_11_gram0_run0 := by decide +kernel

private def box5390_11_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram0_run0.bind (run row5390Orientation.signs 8 0x32612130321032612130321065a776b332612130))).map Grid.toRows)
private def box5390_11_gram0_run8 : Option (Grid 12) := box5390_11_gram0_run8Rows.map Grid.ofRows
private theorem box5390_11_gram0_run8_eq : (box5390_11_gram0_run0.bind (run row5390Orientation.signs 8 0x32612130321032612130321065a776b332612130)) = box5390_11_gram0_run8 := by decide +kernel

private def box5390_11_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram0_run8.bind (run row5390Orientation.signs 2 0x32612130))).map Grid.toRows)
private def box5390_11_gram0_run16 : Option (Grid 12) := box5390_11_gram0_run16Rows.map Grid.ofRows
private theorem box5390_11_gram0_run16_eq : (box5390_11_gram0_run8.bind (run row5390Orientation.signs 2 0x32612130)) = box5390_11_gram0_run16 := by decide +kernel

private theorem box5390_11_gram0_run : box5390_11_start.bind (run row5390Orientation.signs 18 0x32612130321032612130321065a776b332612130321085bab7a8b1635163326121303210) = box5390_11_gram0_run16 :=
  run_from_eq row5390Orientation.signs 8 10 0x32612130321032612130321065a776b332612130321085bab7a8b1635163326121303210 box5390_11_gram0_run0_eq (run_from_eq row5390Orientation.signs 8 2 0x32612130321032612130321065a776b332612130 box5390_11_gram0_run8_eq (box5390_11_gram0_run16_eq))

private def box5390_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_11_gram0_run16 0 0 5 6 (109903443466994) false).map Grid.toRows)
private def box5390_11_gram0_left : Option (Grid 12) := box5390_11_gram0_leftRows.map Grid.ofRows
private theorem box5390_11_gram0_left_eq : splitChild? row5390Orientation.signs box5390_11_gram0_run16 0 0 5 6 (109903443466994) false = box5390_11_gram0_left := by decide +kernel

private def box5390_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_11_gram0_run16 0 0 5 6 (109903443466994) true).map Grid.toRows)
private def box5390_11_gram0_right : Option (Grid 12) := box5390_11_gram0_rightRows.map Grid.ofRows
private theorem box5390_11_gram0_right_eq : splitChild? row5390Orientation.signs box5390_11_gram0_run16 0 0 5 6 (109903443466994) true = box5390_11_gram0_right := by decide +kernel

private def box5390_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram0_left.bind (run row5390Orientation.signs 6 0x32102130321082b5b2652130))).map Grid.toRows)
private def box5390_11_gram1_run0 : Option (Grid 12) := box5390_11_gram1_run0Rows.map Grid.ofRows
private theorem box5390_11_gram1_run0_eq : (box5390_11_gram0_left.bind (run row5390Orientation.signs 6 0x32102130321082b5b2652130)) = box5390_11_gram1_run0 := by decide +kernel

private theorem box5390_11_gram1_run : box5390_11_gram0_left.bind (run row5390Orientation.signs 6 0x32102130321082b5b2652130) = box5390_11_gram1_run0 :=
  box5390_11_gram1_run0_eq

private def box5390_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_11_gram1_run0 0 0 6 7 (106845609087889) false).map Grid.toRows)
private def box5390_11_gram1_left : Option (Grid 12) := box5390_11_gram1_leftRows.map Grid.ofRows
private theorem box5390_11_gram1_left_eq : splitChild? row5390Orientation.signs box5390_11_gram1_run0 0 0 6 7 (106845609087889) false = box5390_11_gram1_left := by decide +kernel

private def box5390_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_11_gram1_run0 0 0 6 7 (106845609087889) true).map Grid.toRows)
private def box5390_11_gram1_right : Option (Grid 12) := box5390_11_gram1_rightRows.map Grid.ofRows
private theorem box5390_11_gram1_right_eq : splitChild? row5390Orientation.signs box5390_11_gram1_run0 0 0 6 7 (106845609087889) true = box5390_11_gram1_right := by decide +kernel

private def box5390_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram1_left.bind (run row5390Orientation.signs 1 0x7163))).map Grid.toRows)
private def box5390_11_gram2_run0 : Option (Grid 12) := box5390_11_gram2_run0Rows.map Grid.ofRows
private theorem box5390_11_gram2_run0_eq : (box5390_11_gram1_left.bind (run row5390Orientation.signs 1 0x7163)) = box5390_11_gram2_run0 := by decide +kernel

private theorem box5390_11_gram2_run : box5390_11_gram1_left.bind (run row5390Orientation.signs 1 0x7163) = box5390_11_gram2_run0 :=
  box5390_11_gram2_run0_eq

private def box5390_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_11_gram2_run0 0 0 5 6 (69889907710298) false).map Grid.toRows)
private def box5390_11_gram2_left : Option (Grid 12) := box5390_11_gram2_leftRows.map Grid.ofRows
private theorem box5390_11_gram2_left_eq : splitChild? row5390Orientation.signs box5390_11_gram2_run0 0 0 5 6 (69889907710298) false = box5390_11_gram2_left := by decide +kernel

private def box5390_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_11_gram2_run0 0 0 5 6 (69889907710298) true).map Grid.toRows)
private def box5390_11_gram2_right : Option (Grid 12) := box5390_11_gram2_rightRows.map Grid.ofRows
private theorem box5390_11_gram2_right_eq : splitChild? row5390Orientation.signs box5390_11_gram2_run0 0 0 5 6 (69889907710298) true = box5390_11_gram2_right := by decide +kernel

private def box5390_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram2_left.bind (run row5390Orientation.signs 2 0xb652b265))).map Grid.toRows)
private def box5390_11_gram3_run0 : Option (Grid 12) := box5390_11_gram3_run0Rows.map Grid.ofRows
private theorem box5390_11_gram3_run0_eq : (box5390_11_gram2_left.bind (run row5390Orientation.signs 2 0xb652b265)) = box5390_11_gram3_run0 := by decide +kernel

private theorem box5390_11_gram3_run : box5390_11_gram2_left.bind (run row5390Orientation.signs 2 0xb652b265) = box5390_11_gram3_run0 :=
  box5390_11_gram3_run0_eq

def box5390_11_gram3 : Tree 12 := .close 2 0xb652b265
private theorem box5390_11_gram3_checked : box5390_11_gram3.checkToFrom row5390Orientation.signs (fun _ => false) box5390_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box5390_11_gram3_run (by decide +kernel)

private def box5390_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram2_right.bind (run row5390Orientation.signs 3 0xa29595615162))).map Grid.toRows)
private def box5390_11_gram4_run0 : Option (Grid 12) := box5390_11_gram4_run0Rows.map Grid.ofRows
private theorem box5390_11_gram4_run0_eq : (box5390_11_gram2_right.bind (run row5390Orientation.signs 3 0xa29595615162)) = box5390_11_gram4_run0 := by decide +kernel

private theorem box5390_11_gram4_run : box5390_11_gram2_right.bind (run row5390Orientation.signs 3 0xa29595615162) = box5390_11_gram4_run0 :=
  box5390_11_gram4_run0_eq

private def box5390_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_11_gram4_run0 0 0 6 7 (70299746332390) false).map Grid.toRows)
private def box5390_11_gram4_left : Option (Grid 12) := box5390_11_gram4_leftRows.map Grid.ofRows
private theorem box5390_11_gram4_left_eq : splitChild? row5390Orientation.signs box5390_11_gram4_run0 0 0 6 7 (70299746332390) false = box5390_11_gram4_left := by decide +kernel

private def box5390_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_11_gram4_run0 0 0 6 7 (70299746332390) true).map Grid.toRows)
private def box5390_11_gram4_right : Option (Grid 12) := box5390_11_gram4_rightRows.map Grid.ofRows
private theorem box5390_11_gram4_right_eq : splitChild? row5390Orientation.signs box5390_11_gram4_run0 0 0 6 7 (70299746332390) true = box5390_11_gram4_right := by decide +kernel

private def box5390_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram4_left.bind (run row5390Orientation.signs 8 0x6521657051606130213051765076607550623270326076307130613051205076607370636072))).map Grid.toRows)
private def box5390_11_gram5_run0 : Option (Grid 12) := box5390_11_gram5_run0Rows.map Grid.ofRows
private theorem box5390_11_gram5_run0_eq : (box5390_11_gram4_left.bind (run row5390Orientation.signs 8 0x6521657051606130213051765076607550623270326076307130613051205076607370636072)) = box5390_11_gram5_run0 := by decide +kernel

private def box5390_11_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram5_run0.bind (run row5390Orientation.signs 8 0x65216570516061302130517650766075506232703260))).map Grid.toRows)
private def box5390_11_gram5_run8 : Option (Grid 12) := box5390_11_gram5_run8Rows.map Grid.ofRows
private theorem box5390_11_gram5_run8_eq : (box5390_11_gram5_run0.bind (run row5390Orientation.signs 8 0x65216570516061302130517650766075506232703260)) = box5390_11_gram5_run8 := by decide +kernel

private def box5390_11_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram5_run8.bind (run row5390Orientation.signs 3 0x652165705160))).map Grid.toRows)
private def box5390_11_gram5_run16 : Option (Grid 12) := box5390_11_gram5_run16Rows.map Grid.ofRows
private theorem box5390_11_gram5_run16_eq : (box5390_11_gram5_run8.bind (run row5390Orientation.signs 3 0x652165705160)) = box5390_11_gram5_run16 := by decide +kernel

private theorem box5390_11_gram5_run : box5390_11_gram4_left.bind (run row5390Orientation.signs 19 0x6521657051606130213051765076607550623270326076307130613051205076607370636072) = box5390_11_gram5_run16 :=
  run_from_eq row5390Orientation.signs 8 11 0x6521657051606130213051765076607550623270326076307130613051205076607370636072 box5390_11_gram5_run0_eq (run_from_eq row5390Orientation.signs 8 3 0x65216570516061302130517650766075506232703260 box5390_11_gram5_run8_eq (box5390_11_gram5_run16_eq))

def box5390_11_gram5 : Tree 12 := .close 19 0x6521657051606130213051765076607550623270326076307130613051205076607370636072
private theorem box5390_11_gram5_checked : box5390_11_gram5.checkToFrom row5390Orientation.signs (fun _ => false) box5390_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box5390_11_gram5_run (by decide +kernel)

private def box5390_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram4_right.bind (run row5390Orientation.signs 1 0x8576))).map Grid.toRows)
private def box5390_11_gram6_run0 : Option (Grid 12) := box5390_11_gram6_run0Rows.map Grid.ofRows
private theorem box5390_11_gram6_run0_eq : (box5390_11_gram4_right.bind (run row5390Orientation.signs 1 0x8576)) = box5390_11_gram6_run0 := by decide +kernel

private theorem box5390_11_gram6_run : box5390_11_gram4_right.bind (run row5390Orientation.signs 1 0x8576) = box5390_11_gram6_run0 :=
  box5390_11_gram6_run0_eq

private def box5390_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_11_gram6_run0 0 0 5 6 (89896675588646) false).map Grid.toRows)
private def box5390_11_gram6_left : Option (Grid 12) := box5390_11_gram6_leftRows.map Grid.ofRows
private theorem box5390_11_gram6_left_eq : splitChild? row5390Orientation.signs box5390_11_gram6_run0 0 0 5 6 (89896675588646) false = box5390_11_gram6_left := by decide +kernel

private def box5390_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_11_gram6_run0 0 0 5 6 (89896675588646) true).map Grid.toRows)
private def box5390_11_gram6_right : Option (Grid 12) := box5390_11_gram6_rightRows.map Grid.ofRows
private theorem box5390_11_gram6_right_eq : splitChild? row5390Orientation.signs box5390_11_gram6_run0 0 0 5 6 (89896675588646) true = box5390_11_gram6_right := by decide +kernel

private def box5390_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram6_left.bind (run row5390Orientation.signs 8 0x51a9a1b8ba75916581a2b1625162b7502130a120321082baa2b732b5a075a0b7a063a1536053a3b253625162b06250626032b75021303210b062506260322130a37632b5a675b765b265))).map Grid.toRows)
private def box5390_11_gram7_run0 : Option (Grid 12) := box5390_11_gram7_run0Rows.map Grid.ofRows
private theorem box5390_11_gram7_run0_eq : (box5390_11_gram6_left.bind (run row5390Orientation.signs 8 0x51a9a1b8ba75916581a2b1625162b7502130a120321082baa2b732b5a075a0b7a063a1536053a3b253625162b06250626032b75021303210b062506260322130a37632b5a675b765b265)) = box5390_11_gram7_run0 := by decide +kernel

private def box5390_11_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram7_run0.bind (run row5390Orientation.signs 8 0x51a9a1b8ba75916581a2b1625162b7502130a120321082baa2b732b5a075a0b7a063a1536053a3b253625162b06250626032b75021303210b062))).map Grid.toRows)
private def box5390_11_gram7_run8 : Option (Grid 12) := box5390_11_gram7_run8Rows.map Grid.ofRows
private theorem box5390_11_gram7_run8_eq : (box5390_11_gram7_run0.bind (run row5390Orientation.signs 8 0x51a9a1b8ba75916581a2b1625162b7502130a120321082baa2b732b5a075a0b7a063a1536053a3b253625162b06250626032b75021303210b062)) = box5390_11_gram7_run8 := by decide +kernel

private def box5390_11_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram7_run8.bind (run row5390Orientation.signs 8 0x51a9a1b8ba75916581a2b1625162b7502130a120321082baa2b732b5a075a0b7a063a1536053a3b25362))).map Grid.toRows)
private def box5390_11_gram7_run16 : Option (Grid 12) := box5390_11_gram7_run16Rows.map Grid.ofRows
private theorem box5390_11_gram7_run16_eq : (box5390_11_gram7_run8.bind (run row5390Orientation.signs 8 0x51a9a1b8ba75916581a2b1625162b7502130a120321082baa2b732b5a075a0b7a063a1536053a3b25362)) = box5390_11_gram7_run16 := by decide +kernel

private def box5390_11_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram7_run16.bind (run row5390Orientation.signs 8 0x51a9a1b8ba75916581a2b1625162b7502130a120321082baa2b7))).map Grid.toRows)
private def box5390_11_gram7_run24 : Option (Grid 12) := box5390_11_gram7_run24Rows.map Grid.ofRows
private theorem box5390_11_gram7_run24_eq : (box5390_11_gram7_run16.bind (run row5390Orientation.signs 8 0x51a9a1b8ba75916581a2b1625162b7502130a120321082baa2b7)) = box5390_11_gram7_run24 := by decide +kernel

private def box5390_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram7_run24.bind (run row5390Orientation.signs 5 0x51a9a1b8ba75916581a2))).map Grid.toRows)
private def box5390_11_gram7_run32 : Option (Grid 12) := box5390_11_gram7_run32Rows.map Grid.ofRows
private theorem box5390_11_gram7_run32_eq : (box5390_11_gram7_run24.bind (run row5390Orientation.signs 5 0x51a9a1b8ba75916581a2)) = box5390_11_gram7_run32 := by decide +kernel

private theorem box5390_11_gram7_run : box5390_11_gram6_left.bind (run row5390Orientation.signs 37 0x51a9a1b8ba75916581a2b1625162b7502130a120321082baa2b732b5a075a0b7a063a1536053a3b253625162b06250626032b75021303210b062506260322130a37632b5a675b765b265) = box5390_11_gram7_run32 :=
  run_from_eq row5390Orientation.signs 8 29 0x51a9a1b8ba75916581a2b1625162b7502130a120321082baa2b732b5a075a0b7a063a1536053a3b253625162b06250626032b75021303210b062506260322130a37632b5a675b765b265 box5390_11_gram7_run0_eq (run_from_eq row5390Orientation.signs 8 21 0x51a9a1b8ba75916581a2b1625162b7502130a120321082baa2b732b5a075a0b7a063a1536053a3b253625162b06250626032b75021303210b062 box5390_11_gram7_run8_eq (run_from_eq row5390Orientation.signs 8 13 0x51a9a1b8ba75916581a2b1625162b7502130a120321082baa2b732b5a075a0b7a063a1536053a3b25362 box5390_11_gram7_run16_eq (run_from_eq row5390Orientation.signs 8 5 0x51a9a1b8ba75916581a2b1625162b7502130a120321082baa2b7 box5390_11_gram7_run24_eq (box5390_11_gram7_run32_eq))))

def box5390_11_gram7 : Tree 12 := .close 37 0x51a9a1b8ba75916581a2b1625162b7502130a120321082baa2b732b5a075a0b7a063a1536053a3b253625162b06250626032b75021303210b062506260322130a37632b5a675b765b265
private theorem box5390_11_gram7_checked : box5390_11_gram7.checkToFrom row5390Orientation.signs (fun _ => false) box5390_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box5390_11_gram7_run (by decide +kernel)

private def box5390_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram6_right.bind (run row5390Orientation.signs 8 0x51a9a1b8a1769165a173a3b281929872b1625162213082baa37682b532b5a6759765b26591655162))).map Grid.toRows)
private def box5390_11_gram8_run0 : Option (Grid 12) := box5390_11_gram8_run0Rows.map Grid.ofRows
private theorem box5390_11_gram8_run0_eq : (box5390_11_gram6_right.bind (run row5390Orientation.signs 8 0x51a9a1b8a1769165a173a3b281929872b1625162213082baa37682b532b5a6759765b26591655162)) = box5390_11_gram8_run0 := by decide +kernel

private def box5390_11_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram8_run0.bind (run row5390Orientation.signs 8 0x51a9a1b8a1769165a173a3b281929872b1625162213082ba))).map Grid.toRows)
private def box5390_11_gram8_run8 : Option (Grid 12) := box5390_11_gram8_run8Rows.map Grid.ofRows
private theorem box5390_11_gram8_run8_eq : (box5390_11_gram8_run0.bind (run row5390Orientation.signs 8 0x51a9a1b8a1769165a173a3b281929872b1625162213082ba)) = box5390_11_gram8_run8 := by decide +kernel

private def box5390_11_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram8_run8.bind (run row5390Orientation.signs 4 0x51a9a1b8a1769165))).map Grid.toRows)
private def box5390_11_gram8_run16 : Option (Grid 12) := box5390_11_gram8_run16Rows.map Grid.ofRows
private theorem box5390_11_gram8_run16_eq : (box5390_11_gram8_run8.bind (run row5390Orientation.signs 4 0x51a9a1b8a1769165)) = box5390_11_gram8_run16 := by decide +kernel

private theorem box5390_11_gram8_run : box5390_11_gram6_right.bind (run row5390Orientation.signs 20 0x51a9a1b8a1769165a173a3b281929872b1625162213082baa37682b532b5a6759765b26591655162) = box5390_11_gram8_run16 :=
  run_from_eq row5390Orientation.signs 8 12 0x51a9a1b8a1769165a173a3b281929872b1625162213082baa37682b532b5a6759765b26591655162 box5390_11_gram8_run0_eq (run_from_eq row5390Orientation.signs 8 4 0x51a9a1b8a1769165a173a3b281929872b1625162213082ba box5390_11_gram8_run8_eq (box5390_11_gram8_run16_eq))

def box5390_11_gram8 : Tree 12 := .close 20 0x51a9a1b8a1769165a173a3b281929872b1625162213082baa37682b532b5a6759765b26591655162
private theorem box5390_11_gram8_checked : box5390_11_gram8.checkToFrom row5390Orientation.signs (fun _ => false) box5390_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box5390_11_gram8_run (by decide +kernel)

def box5390_11_gram6 : Tree 12 := .split 1 0x8576 5 6 (89896675588646) box5390_11_gram7 box5390_11_gram8
private theorem box5390_11_gram6_checked : box5390_11_gram6.checkToFrom row5390Orientation.signs (fun _ => false) box5390_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box5390_11_gram6_run box5390_11_gram6_left_eq box5390_11_gram6_right_eq box5390_11_gram7_checked box5390_11_gram8_checked

def box5390_11_gram4 : Tree 12 := .split 3 0xa29595615162 6 7 (70299746332390) box5390_11_gram5 box5390_11_gram6
private theorem box5390_11_gram4_checked : box5390_11_gram4.checkToFrom row5390Orientation.signs (fun _ => false) box5390_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box5390_11_gram4_run box5390_11_gram4_left_eq box5390_11_gram4_right_eq box5390_11_gram5_checked box5390_11_gram6_checked

def box5390_11_gram2 : Tree 12 := .split 1 0x7163 5 6 (69889907710298) box5390_11_gram3 box5390_11_gram4
private theorem box5390_11_gram2_checked : box5390_11_gram2.checkToFrom row5390Orientation.signs (fun _ => false) box5390_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box5390_11_gram2_run box5390_11_gram2_left_eq box5390_11_gram2_right_eq box5390_11_gram3_checked box5390_11_gram4_checked

private def box5390_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram1_right.bind (run row5390Orientation.signs 8 0xba32a3b1ba21b13021303210a1b821b6b184a1b3b481b031b470b130b052b0314031b18450b3b162b0527480b470508750b3b0524381803140317480a120a0b75087a29550b370638162b052a0526032748143818031403183702130321095ba508771b350b3438180318370213032107063b1628162b0628062b932603280412130321086728162213082b532b5a2b78576b27682768672b762))).map Grid.toRows)
private def box5390_11_gram9_run0 : Option (Grid 12) := box5390_11_gram9_run0Rows.map Grid.ofRows
private theorem box5390_11_gram9_run0_eq : (box5390_11_gram1_right.bind (run row5390Orientation.signs 8 0xba32a3b1ba21b13021303210a1b821b6b184a1b3b481b031b470b130b052b0314031b18450b3b162b0527480b470508750b3b0524381803140317480a120a0b75087a29550b370638162b052a0526032748143818031403183702130321095ba508771b350b3438180318370213032107063b1628162b0628062b932603280412130321086728162213082b532b5a2b78576b27682768672b762)) = box5390_11_gram9_run0 := by decide +kernel

private def box5390_11_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram9_run0.bind (run row5390Orientation.signs 8 0xba32a3b1ba21b13021303210a1b821b6b184a1b3b481b031b470b130b052b0314031b18450b3b162b0527480b470508750b3b0524381803140317480a120a0b75087a29550b370638162b052a0526032748143818031403183702130321095ba508771b350b3438180318370213032107063b1628162b0628062b9326032804121303210867281622130))).map Grid.toRows)
private def box5390_11_gram9_run8 : Option (Grid 12) := box5390_11_gram9_run8Rows.map Grid.ofRows
private theorem box5390_11_gram9_run8_eq : (box5390_11_gram9_run0.bind (run row5390Orientation.signs 8 0xba32a3b1ba21b13021303210a1b821b6b184a1b3b481b031b470b130b052b0314031b18450b3b162b0527480b470508750b3b0524381803140317480a120a0b75087a29550b370638162b052a0526032748143818031403183702130321095ba508771b350b3438180318370213032107063b1628162b0628062b9326032804121303210867281622130)) = box5390_11_gram9_run8 := by decide +kernel

private def box5390_11_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram9_run8.bind (run row5390Orientation.signs 8 0xba32a3b1ba21b13021303210a1b821b6b184a1b3b481b031b470b130b052b0314031b18450b3b162b0527480b470508750b3b0524381803140317480a120a0b75087a29550b370638162b052a0526032748143818031403183702130321095ba508771b350b3438180318370213032107063b1628162b0628062))).map Grid.toRows)
private def box5390_11_gram9_run16 : Option (Grid 12) := box5390_11_gram9_run16Rows.map Grid.ofRows
private theorem box5390_11_gram9_run16_eq : (box5390_11_gram9_run8.bind (run row5390Orientation.signs 8 0xba32a3b1ba21b13021303210a1b821b6b184a1b3b481b031b470b130b052b0314031b18450b3b162b0527480b470508750b3b0524381803140317480a120a0b75087a29550b370638162b052a0526032748143818031403183702130321095ba508771b350b3438180318370213032107063b1628162b0628062)) = box5390_11_gram9_run16 := by decide +kernel

private def box5390_11_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram9_run16.bind (run row5390Orientation.signs 8 0xba32a3b1ba21b13021303210a1b821b6b184a1b3b481b031b470b130b052b0314031b18450b3b162b0527480b470508750b3b0524381803140317480a120a0b75087a29550b370638162b052a0526032748143818031403183702130321095ba508771b350b343818031))).map Grid.toRows)
private def box5390_11_gram9_run24 : Option (Grid 12) := box5390_11_gram9_run24Rows.map Grid.ofRows
private theorem box5390_11_gram9_run24_eq : (box5390_11_gram9_run16.bind (run row5390Orientation.signs 8 0xba32a3b1ba21b13021303210a1b821b6b184a1b3b481b031b470b130b052b0314031b18450b3b162b0527480b470508750b3b0524381803140317480a120a0b75087a29550b370638162b052a0526032748143818031403183702130321095ba508771b350b343818031)) = box5390_11_gram9_run24 := by decide +kernel

private def box5390_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram9_run24.bind (run row5390Orientation.signs 8 0xba32a3b1ba21b13021303210a1b821b6b184a1b3b481b031b470b130b052b0314031b18450b3b162b0527480b470508750b3b0524381803140317480a120a0b75087a29550b370638162b052a052603274814381803140318370))).map Grid.toRows)
private def box5390_11_gram9_run32 : Option (Grid 12) := box5390_11_gram9_run32Rows.map Grid.ofRows
private theorem box5390_11_gram9_run32_eq : (box5390_11_gram9_run24.bind (run row5390Orientation.signs 8 0xba32a3b1ba21b13021303210a1b821b6b184a1b3b481b031b470b130b052b0314031b18450b3b162b0527480b470508750b3b0524381803140317480a120a0b75087a29550b370638162b052a052603274814381803140318370)) = box5390_11_gram9_run32 := by decide +kernel

private def box5390_11_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram9_run32.bind (run row5390Orientation.signs 8 0xba32a3b1ba21b13021303210a1b821b6b184a1b3b481b031b470b130b052b0314031b18450b3b162b0527480b470508750b3b0524381803140317480a120a0b75087a29550b370638162))).map Grid.toRows)
private def box5390_11_gram9_run40 : Option (Grid 12) := box5390_11_gram9_run40Rows.map Grid.ofRows
private theorem box5390_11_gram9_run40_eq : (box5390_11_gram9_run32.bind (run row5390Orientation.signs 8 0xba32a3b1ba21b13021303210a1b821b6b184a1b3b481b031b470b130b052b0314031b18450b3b162b0527480b470508750b3b0524381803140317480a120a0b75087a29550b370638162)) = box5390_11_gram9_run40 := by decide +kernel

private def box5390_11_gram9_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram9_run40.bind (run row5390Orientation.signs 8 0xba32a3b1ba21b13021303210a1b821b6b184a1b3b481b031b470b130b052b0314031b18450b3b162b0527480b470508750b3b052438180314031))).map Grid.toRows)
private def box5390_11_gram9_run48 : Option (Grid 12) := box5390_11_gram9_run48Rows.map Grid.ofRows
private theorem box5390_11_gram9_run48_eq : (box5390_11_gram9_run40.bind (run row5390Orientation.signs 8 0xba32a3b1ba21b13021303210a1b821b6b184a1b3b481b031b470b130b052b0314031b18450b3b162b0527480b470508750b3b052438180314031)) = box5390_11_gram9_run48 := by decide +kernel

private def box5390_11_gram9_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram9_run48.bind (run row5390Orientation.signs 8 0xba32a3b1ba21b13021303210a1b821b6b184a1b3b481b031b470b130b052b0314031b18450b3b162b052))).map Grid.toRows)
private def box5390_11_gram9_run56 : Option (Grid 12) := box5390_11_gram9_run56Rows.map Grid.ofRows
private theorem box5390_11_gram9_run56_eq : (box5390_11_gram9_run48.bind (run row5390Orientation.signs 8 0xba32a3b1ba21b13021303210a1b821b6b184a1b3b481b031b470b130b052b0314031b18450b3b162b052)) = box5390_11_gram9_run56 := by decide +kernel

private def box5390_11_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram9_run56.bind (run row5390Orientation.signs 8 0xba32a3b1ba21b13021303210a1b821b6b184a1b3b481b031b470))).map Grid.toRows)
private def box5390_11_gram9_run64 : Option (Grid 12) := box5390_11_gram9_run64Rows.map Grid.ofRows
private theorem box5390_11_gram9_run64_eq : (box5390_11_gram9_run56.bind (run row5390Orientation.signs 8 0xba32a3b1ba21b13021303210a1b821b6b184a1b3b481b031b470)) = box5390_11_gram9_run64 := by decide +kernel

private def box5390_11_gram9_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram9_run64.bind (run row5390Orientation.signs 5 0xba32a3b1ba21b1302130))).map Grid.toRows)
private def box5390_11_gram9_run72 : Option (Grid 12) := box5390_11_gram9_run72Rows.map Grid.ofRows
private theorem box5390_11_gram9_run72_eq : (box5390_11_gram9_run64.bind (run row5390Orientation.signs 5 0xba32a3b1ba21b1302130)) = box5390_11_gram9_run72 := by decide +kernel

private theorem box5390_11_gram9_run : box5390_11_gram1_right.bind (run row5390Orientation.signs 77 0xba32a3b1ba21b13021303210a1b821b6b184a1b3b481b031b470b130b052b0314031b18450b3b162b0527480b470508750b3b0524381803140317480a120a0b75087a29550b370638162b052a0526032748143818031403183702130321095ba508771b350b3438180318370213032107063b1628162b0628062b932603280412130321086728162213082b532b5a2b78576b27682768672b762) = box5390_11_gram9_run72 :=
  run_from_eq row5390Orientation.signs 8 69 0xba32a3b1ba21b13021303210a1b821b6b184a1b3b481b031b470b130b052b0314031b18450b3b162b0527480b470508750b3b0524381803140317480a120a0b75087a29550b370638162b052a0526032748143818031403183702130321095ba508771b350b3438180318370213032107063b1628162b0628062b932603280412130321086728162213082b532b5a2b78576b27682768672b762 box5390_11_gram9_run0_eq (run_from_eq row5390Orientation.signs 8 61 0xba32a3b1ba21b13021303210a1b821b6b184a1b3b481b031b470b130b052b0314031b18450b3b162b0527480b470508750b3b0524381803140317480a120a0b75087a29550b370638162b052a0526032748143818031403183702130321095ba508771b350b3438180318370213032107063b1628162b0628062b9326032804121303210867281622130 box5390_11_gram9_run8_eq (run_from_eq row5390Orientation.signs 8 53 0xba32a3b1ba21b13021303210a1b821b6b184a1b3b481b031b470b130b052b0314031b18450b3b162b0527480b470508750b3b0524381803140317480a120a0b75087a29550b370638162b052a0526032748143818031403183702130321095ba508771b350b3438180318370213032107063b1628162b0628062 box5390_11_gram9_run16_eq (run_from_eq row5390Orientation.signs 8 45 0xba32a3b1ba21b13021303210a1b821b6b184a1b3b481b031b470b130b052b0314031b18450b3b162b0527480b470508750b3b0524381803140317480a120a0b75087a29550b370638162b052a0526032748143818031403183702130321095ba508771b350b343818031 box5390_11_gram9_run24_eq (run_from_eq row5390Orientation.signs 8 37 0xba32a3b1ba21b13021303210a1b821b6b184a1b3b481b031b470b130b052b0314031b18450b3b162b0527480b470508750b3b0524381803140317480a120a0b75087a29550b370638162b052a052603274814381803140318370 box5390_11_gram9_run32_eq (run_from_eq row5390Orientation.signs 8 29 0xba32a3b1ba21b13021303210a1b821b6b184a1b3b481b031b470b130b052b0314031b18450b3b162b0527480b470508750b3b0524381803140317480a120a0b75087a29550b370638162 box5390_11_gram9_run40_eq (run_from_eq row5390Orientation.signs 8 21 0xba32a3b1ba21b13021303210a1b821b6b184a1b3b481b031b470b130b052b0314031b18450b3b162b0527480b470508750b3b052438180314031 box5390_11_gram9_run48_eq (run_from_eq row5390Orientation.signs 8 13 0xba32a3b1ba21b13021303210a1b821b6b184a1b3b481b031b470b130b052b0314031b18450b3b162b052 box5390_11_gram9_run56_eq (run_from_eq row5390Orientation.signs 8 5 0xba32a3b1ba21b13021303210a1b821b6b184a1b3b481b031b470 box5390_11_gram9_run64_eq (box5390_11_gram9_run72_eq)))))))))

def box5390_11_gram9 : Tree 12 := .close 77 0xba32a3b1ba21b13021303210a1b821b6b184a1b3b481b031b470b130b052b0314031b18450b3b162b0527480b470508750b3b0524381803140317480a120a0b75087a29550b370638162b052a0526032748143818031403183702130321095ba508771b350b3438180318370213032107063b1628162b0628062b932603280412130321086728162213082b532b5a2b78576b27682768672b762
private theorem box5390_11_gram9_checked : box5390_11_gram9.checkToFrom row5390Orientation.signs (fun _ => false) box5390_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box5390_11_gram9_run (by decide +kernel)

def box5390_11_gram1 : Tree 12 := .split 6 0x32102130321082b5b2652130 6 7 (106845609087889) box5390_11_gram2 box5390_11_gram9
private theorem box5390_11_gram1_checked : box5390_11_gram1.checkToFrom row5390Orientation.signs (fun _ => false) box5390_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box5390_11_gram1_run box5390_11_gram1_left_eq box5390_11_gram1_right_eq box5390_11_gram2_checked box5390_11_gram9_checked

private def box5390_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram0_right.bind (run row5390Orientation.signs 8 0xa095a07590635062a05260526032956150315130531032105196a29593659563516250626052603221303210))).map Grid.toRows)
private def box5390_11_gram10_run0 : Option (Grid 12) := box5390_11_gram10_run0Rows.map Grid.ofRows
private theorem box5390_11_gram10_run0_eq : (box5390_11_gram0_right.bind (run row5390Orientation.signs 8 0xa095a07590635062a05260526032956150315130531032105196a29593659563516250626052603221303210)) = box5390_11_gram10_run0 := by decide +kernel

private def box5390_11_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram10_run0.bind (run row5390Orientation.signs 8 0xa095a07590635062a05260526032956150315130531032105196a295))).map Grid.toRows)
private def box5390_11_gram10_run8 : Option (Grid 12) := box5390_11_gram10_run8Rows.map Grid.ofRows
private theorem box5390_11_gram10_run8_eq : (box5390_11_gram10_run0.bind (run row5390Orientation.signs 8 0xa095a07590635062a05260526032956150315130531032105196a295)) = box5390_11_gram10_run8 := by decide +kernel

private def box5390_11_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_11_gram10_run8.bind (run row5390Orientation.signs 6 0xa095a07590635062a0526052))).map Grid.toRows)
private def box5390_11_gram10_run16 : Option (Grid 12) := box5390_11_gram10_run16Rows.map Grid.ofRows
private theorem box5390_11_gram10_run16_eq : (box5390_11_gram10_run8.bind (run row5390Orientation.signs 6 0xa095a07590635062a0526052)) = box5390_11_gram10_run16 := by decide +kernel

private theorem box5390_11_gram10_run : box5390_11_gram0_right.bind (run row5390Orientation.signs 22 0xa095a07590635062a05260526032956150315130531032105196a29593659563516250626052603221303210) = box5390_11_gram10_run16 :=
  run_from_eq row5390Orientation.signs 8 14 0xa095a07590635062a05260526032956150315130531032105196a29593659563516250626052603221303210 box5390_11_gram10_run0_eq (run_from_eq row5390Orientation.signs 8 6 0xa095a07590635062a05260526032956150315130531032105196a295 box5390_11_gram10_run8_eq (box5390_11_gram10_run16_eq))

def box5390_11_gram10 : Tree 12 := .close 22 0xa095a07590635062a05260526032956150315130531032105196a29593659563516250626052603221303210
private theorem box5390_11_gram10_checked : box5390_11_gram10.checkToFrom row5390Orientation.signs (fun _ => false) box5390_11_gram0_right = true :=
  Tree.checkToFrom_close_eq box5390_11_gram10_run (by decide +kernel)

def box5390_11_gram0 : Tree 12 := .split 18 0x32612130321032612130321065a776b332612130321085bab7a8b1635163326121303210 5 6 (109903443466994) box5390_11_gram1 box5390_11_gram10
private theorem box5390_11_gram0_checked : box5390_11_gram0.checkToFrom row5390Orientation.signs (fun _ => false) box5390_11_start = true :=
  Tree.checkToFrom_split_eq box5390_11_gram0_run box5390_11_gram0_left_eq box5390_11_gram0_right_eq box5390_11_gram1_checked box5390_11_gram10_checked

def box5390_11 : CoherenceTree 12 := .box box5390_11_gram0

theorem box5390_11_checked : box5390_11.withAngles row5390Pattern row5390Orientation.signs row5390Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5390Pattern) (s := row5390Orientation.signs) (cuts := row5390Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box5390_11_gram0)
    box5390_11_start_eq box5390_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
