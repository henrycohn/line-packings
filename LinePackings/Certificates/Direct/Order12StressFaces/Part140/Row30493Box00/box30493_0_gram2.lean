module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box00.Bounds

/-! # Gram checks for row 30493 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram1_left.bind (run row30493Orientation.signs 2 0xb36131b5))).map Grid.toRows)
private def box30493_0_gram2_run0 : Option (Grid 12) := box30493_0_gram2_run0Rows.map Grid.ofRows
private theorem box30493_0_gram2_run0_eq : (box30493_0_gram1_left.bind (run row30493Orientation.signs 2 0xb36131b5)) = box30493_0_gram2_run0 := by decide +kernel

private theorem box30493_0_gram2_run : box30493_0_gram1_left.bind (run row30493Orientation.signs 2 0xb36131b5) = box30493_0_gram2_run0 :=
  box30493_0_gram2_run0_eq

private def box30493_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram2_run0 0 0 2 3 (61246738316794) false).map Grid.toRows)
private def box30493_0_gram2_left : Option (Grid 12) := box30493_0_gram2_leftRows.map Grid.ofRows
private theorem box30493_0_gram2_left_eq : splitChild? row30493Orientation.signs box30493_0_gram2_run0 0 0 2 3 (61246738316794) false = box30493_0_gram2_left := by decide +kernel

private def box30493_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram2_run0 0 0 2 3 (61246738316794) true).map Grid.toRows)
private def box30493_0_gram2_right : Option (Grid 12) := box30493_0_gram2_rightRows.map Grid.ofRows
private theorem box30493_0_gram2_right_eq : splitChild? row30493Orientation.signs box30493_0_gram2_run0 0 0 2 3 (61246738316794) true = box30493_0_gram2_right := by decide +kernel

private def box30493_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram2_left.bind (run row30493Orientation.signs 14 0x21507032503232707032327070323270703232707032327087207032))).map Grid.toRows)
private def box30493_0_gram3_run0 : Option (Grid 12) := box30493_0_gram3_run0Rows.map Grid.ofRows
private theorem box30493_0_gram3_run0_eq : (box30493_0_gram2_left.bind (run row30493Orientation.signs 14 0x21507032503232707032327070323270703232707032327087207032)) = box30493_0_gram3_run0 := by decide +kernel

private theorem box30493_0_gram3_run : box30493_0_gram2_left.bind (run row30493Orientation.signs 14 0x21507032503232707032327070323270703232707032327087207032) = box30493_0_gram3_run0 :=
  box30493_0_gram3_run0_eq

private def box30493_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram3_run0 0 0 3 5 (-132318978280528) false).map Grid.toRows)
private def box30493_0_gram3_left : Option (Grid 12) := box30493_0_gram3_leftRows.map Grid.ofRows
private theorem box30493_0_gram3_left_eq : splitChild? row30493Orientation.signs box30493_0_gram3_run0 0 0 3 5 (-132318978280528) false = box30493_0_gram3_left := by decide +kernel

private def box30493_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram3_run0 0 0 3 5 (-132318978280528) true).map Grid.toRows)
private def box30493_0_gram3_right : Option (Grid 12) := box30493_0_gram3_rightRows.map Grid.ofRows
private theorem box30493_0_gram3_right_eq : splitChild? row30493Orientation.signs box30493_0_gram3_run0 0 0 3 5 (-132318978280528) true = box30493_0_gram3_right := by decide +kernel

private def box30493_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram3_left.bind (run row30493Orientation.signs 32 0x98429832423184ba4392b450421092865471743142314031b860b5608650712054973175b0758073215360529832873295327032503253717531327071203120))).map Grid.toRows)
private def box30493_0_gram4_run0 : Option (Grid 12) := box30493_0_gram4_run0Rows.map Grid.ofRows
private theorem box30493_0_gram4_run0_eq : (box30493_0_gram3_left.bind (run row30493Orientation.signs 32 0x98429832423184ba4392b450421092865471743142314031b860b5608650712054973175b0758073215360529832873295327032503253717531327071203120)) = box30493_0_gram4_run0 := by decide +kernel

private theorem box30493_0_gram4_run : box30493_0_gram3_left.bind (run row30493Orientation.signs 32 0x98429832423184ba4392b450421092865471743142314031b860b5608650712054973175b0758073215360529832873295327032503253717531327071203120) = box30493_0_gram4_run0 :=
  box30493_0_gram4_run0_eq

def box30493_0_gram4 : Tree 12 := .close 32 0x98429832423184ba4392b450421092865471743142314031b860b5608650712054973175b0758073215360529832873295327032503253717531327071203120
private theorem box30493_0_gram4_checked : box30493_0_gram4.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram4_run (by decide +kernel)

private def box30493_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram3_right.bind (run row30493Orientation.signs 23 0x3270b86086507120b0758073605287327532703250323270b560b07595638253b362635260527532703250323270))).map Grid.toRows)
private def box30493_0_gram5_run0 : Option (Grid 12) := box30493_0_gram5_run0Rows.map Grid.ofRows
private theorem box30493_0_gram5_run0_eq : (box30493_0_gram3_right.bind (run row30493Orientation.signs 23 0x3270b86086507120b0758073605287327532703250323270b560b07595638253b362635260527532703250323270)) = box30493_0_gram5_run0 := by decide +kernel

private theorem box30493_0_gram5_run : box30493_0_gram3_right.bind (run row30493Orientation.signs 23 0x3270b86086507120b0758073605287327532703250323270b560b07595638253b362635260527532703250323270) = box30493_0_gram5_run0 :=
  box30493_0_gram5_run0_eq

private def box30493_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram5_run0 0 0 3 5 (-120601288420103) false).map Grid.toRows)
private def box30493_0_gram5_left : Option (Grid 12) := box30493_0_gram5_leftRows.map Grid.ofRows
private theorem box30493_0_gram5_left_eq : splitChild? row30493Orientation.signs box30493_0_gram5_run0 0 0 3 5 (-120601288420103) false = box30493_0_gram5_left := by decide +kernel

private def box30493_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram5_run0 0 0 3 5 (-120601288420103) true).map Grid.toRows)
private def box30493_0_gram5_right : Option (Grid 12) := box30493_0_gram5_rightRows.map Grid.ofRows
private theorem box30493_0_gram5_right_eq : splitChild? row30493Orientation.signs box30493_0_gram5_run0 0 0 3 5 (-120601288420103) true = box30493_0_gram5_right := by decide +kernel

private def box30493_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram5_left.bind (run row30493Orientation.signs 32 0x31baa3853185b375a194a5b3a583a95395329132a3b1a581b560b16081baa3b89286a185b375b175b075a5b381739832b860b5608160865061507120a3b89286b3753175b07580739853875386538253215363526052953275325032b560))).map Grid.toRows)
private def box30493_0_gram6_run0 : Option (Grid 12) := box30493_0_gram6_run0Rows.map Grid.ofRows
private theorem box30493_0_gram6_run0_eq : (box30493_0_gram5_left.bind (run row30493Orientation.signs 32 0x31baa3853185b375a194a5b3a583a95395329132a3b1a581b560b16081baa3b89286a185b375b175b075a5b381739832b860b5608160865061507120a3b89286b3753175b07580739853875386538253215363526052953275325032b560)) = box30493_0_gram6_run0 := by decide +kernel

private def box30493_0_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram6_run0.bind (run row30493Orientation.signs 15 0x31baa3853185b375a194a5b3a583a95395329132a3b1a581b560b16081ba))).map Grid.toRows)
private def box30493_0_gram6_run32 : Option (Grid 12) := box30493_0_gram6_run32Rows.map Grid.ofRows
private theorem box30493_0_gram6_run32_eq : (box30493_0_gram6_run0.bind (run row30493Orientation.signs 15 0x31baa3853185b375a194a5b3a583a95395329132a3b1a581b560b16081ba)) = box30493_0_gram6_run32 := by decide +kernel

private theorem box30493_0_gram6_run : box30493_0_gram5_left.bind (run row30493Orientation.signs 47 0x31baa3853185b375a194a5b3a583a95395329132a3b1a581b560b16081baa3b89286a185b375b175b075a5b381739832b860b5608160865061507120a3b89286b3753175b07580739853875386538253215363526052953275325032b560) = box30493_0_gram6_run32 :=
  run_from_eq row30493Orientation.signs 32 15 0x31baa3853185b375a194a5b3a583a95395329132a3b1a581b560b16081baa3b89286a185b375b175b075a5b381739832b860b5608160865061507120a3b89286b3753175b07580739853875386538253215363526052953275325032b560 box30493_0_gram6_run0_eq (box30493_0_gram6_run32_eq)

def box30493_0_gram6 : Tree 12 := .close 47 0x31baa3853185b375a194a5b3a583a95395329132a3b1a581b560b16081baa3b89286a185b375b175b075a5b381739832b860b5608160865061507120a3b89286b3753175b07580739853875386538253215363526052953275325032b560
private theorem box30493_0_gram6_checked : box30493_0_gram6.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram6_run (by decide +kernel)

private def box30493_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram5_right.bind (run row30493Orientation.signs 22 0xa194a1b3a982a382a2b3a283b2639832a3b8b8969286b975b375b17591759853865382536352983295327532))).map Grid.toRows)
private def box30493_0_gram7_run0 : Option (Grid 12) := box30493_0_gram7_run0Rows.map Grid.ofRows
private theorem box30493_0_gram7_run0_eq : (box30493_0_gram5_right.bind (run row30493Orientation.signs 22 0xa194a1b3a982a382a2b3a283b2639832a3b8b8969286b975b375b17591759853865382536352983295327532)) = box30493_0_gram7_run0 := by decide +kernel

private theorem box30493_0_gram7_run : box30493_0_gram5_right.bind (run row30493Orientation.signs 22 0xa194a1b3a982a382a2b3a283b2639832a3b8b8969286b975b375b17591759853865382536352983295327532) = box30493_0_gram7_run0 :=
  box30493_0_gram7_run0_eq

def box30493_0_gram7 : Tree 12 := .close 22 0xa194a1b3a982a382a2b3a283b2639832a3b8b8969286b975b375b17591759853865382536352983295327532
private theorem box30493_0_gram7_checked : box30493_0_gram7.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram7_run (by decide +kernel)

def box30493_0_gram5 : Tree 12 := .split 23 0x3270b86086507120b0758073605287327532703250323270b560b07595638253b362635260527532703250323270 3 5 (-120601288420103) box30493_0_gram6 box30493_0_gram7
private theorem box30493_0_gram5_checked : box30493_0_gram5.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram5_run box30493_0_gram5_left_eq box30493_0_gram5_right_eq box30493_0_gram6_checked box30493_0_gram7_checked

def box30493_0_gram3 : Tree 12 := .split 14 0x21507032503232707032327070323270703232707032327087207032 3 5 (-132318978280528) box30493_0_gram4 box30493_0_gram5
private theorem box30493_0_gram3_checked : box30493_0_gram3.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram3_run box30493_0_gram3_left_eq box30493_0_gram3_right_eq box30493_0_gram4_checked box30493_0_gram5_checked

private theorem box30493_0_gram8_run : box30493_0_gram2_right.bind (run row30493Orientation.signs 0 0x0) = box30493_0_gram2_right :=
  run_from_zero row30493Orientation.signs 0 box30493_0_gram2_right

private def box30493_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram2_right 0 0 3 5 (-143423695443797) false).map Grid.toRows)
private def box30493_0_gram8_left : Option (Grid 12) := box30493_0_gram8_leftRows.map Grid.ofRows
private theorem box30493_0_gram8_left_eq : splitChild? row30493Orientation.signs box30493_0_gram2_right 0 0 3 5 (-143423695443797) false = box30493_0_gram8_left := by decide +kernel

private def box30493_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram2_right 0 0 3 5 (-143423695443797) true).map Grid.toRows)
private def box30493_0_gram8_right : Option (Grid 12) := box30493_0_gram8_rightRows.map Grid.ofRows
private theorem box30493_0_gram8_right_eq : splitChild? row30493Orientation.signs box30493_0_gram2_right 0 0 3 5 (-143423695443797) true = box30493_0_gram8_right := by decide +kernel

private def box30493_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram8_left.bind (run row30493Orientation.signs 2 0x65326351))).map Grid.toRows)
private def box30493_0_gram9_run0 : Option (Grid 12) := box30493_0_gram9_run0Rows.map Grid.ofRows
private theorem box30493_0_gram9_run0_eq : (box30493_0_gram8_left.bind (run row30493Orientation.signs 2 0x65326351)) = box30493_0_gram9_run0 := by decide +kernel

private theorem box30493_0_gram9_run : box30493_0_gram8_left.bind (run row30493Orientation.signs 2 0x65326351) = box30493_0_gram9_run0 :=
  box30493_0_gram9_run0_eq

def box30493_0_gram9 : Tree 12 := .close 2 0x65326351
private theorem box30493_0_gram9_checked : box30493_0_gram9.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram9_run (by decide +kernel)

private theorem box30493_0_gram10_run : box30493_0_gram8_right.bind (run row30493Orientation.signs 0 0x0) = box30493_0_gram8_right :=
  run_from_zero row30493Orientation.signs 0 box30493_0_gram8_right

private def box30493_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram8_right 0 0 2 3 (85065168438236) false).map Grid.toRows)
private def box30493_0_gram10_left : Option (Grid 12) := box30493_0_gram10_leftRows.map Grid.ofRows
private theorem box30493_0_gram10_left_eq : splitChild? row30493Orientation.signs box30493_0_gram8_right 0 0 2 3 (85065168438236) false = box30493_0_gram10_left := by decide +kernel

private def box30493_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram8_right 0 0 2 3 (85065168438236) true).map Grid.toRows)
private def box30493_0_gram10_right : Option (Grid 12) := box30493_0_gram10_rightRows.map Grid.ofRows
private theorem box30493_0_gram10_right_eq : splitChild? row30493Orientation.signs box30493_0_gram8_right 0 0 2 3 (85065168438236) true = box30493_0_gram10_right := by decide +kernel

private def box30493_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram10_left.bind (run row30493Orientation.signs 4 0x8792907298327032))).map Grid.toRows)
private def box30493_0_gram11_run0 : Option (Grid 12) := box30493_0_gram11_run0Rows.map Grid.ofRows
private theorem box30493_0_gram11_run0_eq : (box30493_0_gram10_left.bind (run row30493Orientation.signs 4 0x8792907298327032)) = box30493_0_gram11_run0 := by decide +kernel

private theorem box30493_0_gram11_run : box30493_0_gram10_left.bind (run row30493Orientation.signs 4 0x8792907298327032) = box30493_0_gram11_run0 :=
  box30493_0_gram11_run0_eq

private def box30493_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram11_run0 0 0 3 5 (-126153647001738) false).map Grid.toRows)
private def box30493_0_gram11_left : Option (Grid 12) := box30493_0_gram11_leftRows.map Grid.ofRows
private theorem box30493_0_gram11_left_eq : splitChild? row30493Orientation.signs box30493_0_gram11_run0 0 0 3 5 (-126153647001738) false = box30493_0_gram11_left := by decide +kernel

private def box30493_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram11_run0 0 0 3 5 (-126153647001738) true).map Grid.toRows)
private def box30493_0_gram11_right : Option (Grid 12) := box30493_0_gram11_rightRows.map Grid.ofRows
private theorem box30493_0_gram11_right_eq : splitChild? row30493Orientation.signs box30493_0_gram11_run0 0 0 3 5 (-126153647001738) true = box30493_0_gram11_right := by decide +kernel

private def box30493_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram11_left.bind (run row30493Orientation.signs 11 0x76506410605250616152403131208753215395325032))).map Grid.toRows)
private def box30493_0_gram12_run0 : Option (Grid 12) := box30493_0_gram12_run0Rows.map Grid.ofRows
private theorem box30493_0_gram12_run0_eq : (box30493_0_gram11_left.bind (run row30493Orientation.signs 11 0x76506410605250616152403131208753215395325032)) = box30493_0_gram12_run0 := by decide +kernel

private theorem box30493_0_gram12_run : box30493_0_gram11_left.bind (run row30493Orientation.signs 11 0x76506410605250616152403131208753215395325032) = box30493_0_gram12_run0 :=
  box30493_0_gram12_run0_eq

private def box30493_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram12_run0 0 0 2 3 (73155953377515) false).map Grid.toRows)
private def box30493_0_gram12_left : Option (Grid 12) := box30493_0_gram12_leftRows.map Grid.ofRows
private theorem box30493_0_gram12_left_eq : splitChild? row30493Orientation.signs box30493_0_gram12_run0 0 0 2 3 (73155953377515) false = box30493_0_gram12_left := by decide +kernel

private def box30493_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram12_run0 0 0 2 3 (73155953377515) true).map Grid.toRows)
private def box30493_0_gram12_right : Option (Grid 12) := box30493_0_gram12_rightRows.map Grid.ofRows
private theorem box30493_0_gram12_right_eq : splitChild? row30493Orientation.signs box30493_0_gram12_run0 0 0 2 3 (73155953377515) true = box30493_0_gram12_right := by decide +kernel

private def box30493_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram12_left.bind (run row30493Orientation.signs 18 0xb860b560b0757562b560b3608650765071206410b0756052763270325032635140313120))).map Grid.toRows)
private def box30493_0_gram13_run0 : Option (Grid 12) := box30493_0_gram13_run0Rows.map Grid.ofRows
private theorem box30493_0_gram13_run0_eq : (box30493_0_gram12_left.bind (run row30493Orientation.signs 18 0xb860b560b0757562b560b3608650765071206410b0756052763270325032635140313120)) = box30493_0_gram13_run0 := by decide +kernel

private theorem box30493_0_gram13_run : box30493_0_gram12_left.bind (run row30493Orientation.signs 18 0xb860b560b0757562b560b3608650765071206410b0756052763270325032635140313120) = box30493_0_gram13_run0 :=
  box30493_0_gram13_run0_eq

private def box30493_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram13_run0 0 0 3 5 (-134788671222768) false).map Grid.toRows)
private def box30493_0_gram13_left : Option (Grid 12) := box30493_0_gram13_leftRows.map Grid.ofRows
private theorem box30493_0_gram13_left_eq : splitChild? row30493Orientation.signs box30493_0_gram13_run0 0 0 3 5 (-134788671222768) false = box30493_0_gram13_left := by decide +kernel

private def box30493_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram13_run0 0 0 3 5 (-134788671222768) true).map Grid.toRows)
private def box30493_0_gram13_right : Option (Grid 12) := box30493_0_gram13_rightRows.map Grid.ofRows
private theorem box30493_0_gram13_right_eq : splitChild? row30493Orientation.signs box30493_0_gram13_run0 0 0 3 5 (-134788671222768) true = box30493_0_gram13_right := by decide +kernel

private def box30493_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram13_left.bind (run row30493Orientation.signs 32 0x9842428084bab4a842989286985384924231b8608650b4503120431084bab49654969286b975b0753165807398639563875386532153635260529532503263517531))).map Grid.toRows)
private def box30493_0_gram14_run0 : Option (Grid 12) := box30493_0_gram14_run0Rows.map Grid.ofRows
private theorem box30493_0_gram14_run0_eq : (box30493_0_gram13_left.bind (run row30493Orientation.signs 32 0x9842428084bab4a842989286985384924231b8608650b4503120431084bab49654969286b975b0753165807398639563875386532153635260529532503263517531)) = box30493_0_gram14_run0 := by decide +kernel

private def box30493_0_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram14_run0.bind (run row30493Orientation.signs 1 0x9842))).map Grid.toRows)
private def box30493_0_gram14_run32 : Option (Grid 12) := box30493_0_gram14_run32Rows.map Grid.ofRows
private theorem box30493_0_gram14_run32_eq : (box30493_0_gram14_run0.bind (run row30493Orientation.signs 1 0x9842)) = box30493_0_gram14_run32 := by decide +kernel

private theorem box30493_0_gram14_run : box30493_0_gram13_left.bind (run row30493Orientation.signs 33 0x9842428084bab4a842989286985384924231b8608650b4503120431084bab49654969286b975b0753165807398639563875386532153635260529532503263517531) = box30493_0_gram14_run32 :=
  run_from_eq row30493Orientation.signs 32 1 0x9842428084bab4a842989286985384924231b8608650b4503120431084bab49654969286b975b0753165807398639563875386532153635260529532503263517531 box30493_0_gram14_run0_eq (box30493_0_gram14_run32_eq)

def box30493_0_gram14 : Tree 12 := .close 33 0x9842428084bab4a842989286985384924231b8608650b4503120431084bab49654969286b975b0753165807398639563875386532153635260529532503263517531
private theorem box30493_0_gram14_checked : box30493_0_gram14.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram14_run (by decide +kernel)

private def box30493_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram13_right.bind (run row30493Orientation.signs 4 0xb860865080738753))).map Grid.toRows)
private def box30493_0_gram15_run0 : Option (Grid 12) := box30493_0_gram15_run0Rows.map Grid.ofRows
private theorem box30493_0_gram15_run0_eq : (box30493_0_gram13_right.bind (run row30493Orientation.signs 4 0xb860865080738753)) = box30493_0_gram15_run0 := by decide +kernel

private theorem box30493_0_gram15_run : box30493_0_gram13_right.bind (run row30493Orientation.signs 4 0xb860865080738753) = box30493_0_gram15_run0 :=
  box30493_0_gram15_run0_eq

private def box30493_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram15_run0 0 0 2 3 (67201345847154) false).map Grid.toRows)
private def box30493_0_gram15_left : Option (Grid 12) := box30493_0_gram15_leftRows.map Grid.ofRows
private theorem box30493_0_gram15_left_eq : splitChild? row30493Orientation.signs box30493_0_gram15_run0 0 0 2 3 (67201345847154) false = box30493_0_gram15_left := by decide +kernel

private def box30493_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram15_run0 0 0 2 3 (67201345847154) true).map Grid.toRows)
private def box30493_0_gram15_right : Option (Grid 12) := box30493_0_gram15_rightRows.map Grid.ofRows
private theorem box30493_0_gram15_right_eq : splitChild? row30493Orientation.signs box30493_0_gram15_run0 0 0 2 3 (67201345847154) true = box30493_0_gram15_right := by decide +kernel

private def box30493_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram15_left.bind (run row30493Orientation.signs 31 0x849298324231428084bab4a89286849243829832b4804280b8608650421084bab4969286b975b07580739563875382536352605298327532703250324231))).map Grid.toRows)
private def box30493_0_gram16_run0 : Option (Grid 12) := box30493_0_gram16_run0Rows.map Grid.ofRows
private theorem box30493_0_gram16_run0_eq : (box30493_0_gram15_left.bind (run row30493Orientation.signs 31 0x849298324231428084bab4a89286849243829832b4804280b8608650421084bab4969286b975b07580739563875382536352605298327532703250324231)) = box30493_0_gram16_run0 := by decide +kernel

private theorem box30493_0_gram16_run : box30493_0_gram15_left.bind (run row30493Orientation.signs 31 0x849298324231428084bab4a89286849243829832b4804280b8608650421084bab4969286b975b07580739563875382536352605298327532703250324231) = box30493_0_gram16_run0 :=
  box30493_0_gram16_run0_eq

def box30493_0_gram16 : Tree 12 := .close 31 0x849298324231428084bab4a89286849243829832b4804280b8608650421084bab4969286b975b07580739563875382536352605298327532703250324231
private theorem box30493_0_gram16_checked : box30493_0_gram16.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram16_run (by decide +kernel)

private def box30493_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram15_right.bind (run row30493Orientation.signs 32 0xb0a5a085a5b3a583a3b1a041b560b160a3b8b1a8b375b075a1b381738753b153607275627632b860b560b1608160865071203120a3b8b375b075807361532153756263526052763270325032))).map Grid.toRows)
private def box30493_0_gram17_run0 : Option (Grid 12) := box30493_0_gram17_run0Rows.map Grid.ofRows
private theorem box30493_0_gram17_run0_eq : (box30493_0_gram15_right.bind (run row30493Orientation.signs 32 0xb0a5a085a5b3a583a3b1a041b560b160a3b8b1a8b375b075a1b381738753b153607275627632b860b560b1608160865071203120a3b8b375b075807361532153756263526052763270325032)) = box30493_0_gram17_run0 := by decide +kernel

private def box30493_0_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram17_run0.bind (run row30493Orientation.signs 6 0xb0a5a085a5b3a583a3b1a041))).map Grid.toRows)
private def box30493_0_gram17_run32 : Option (Grid 12) := box30493_0_gram17_run32Rows.map Grid.ofRows
private theorem box30493_0_gram17_run32_eq : (box30493_0_gram17_run0.bind (run row30493Orientation.signs 6 0xb0a5a085a5b3a583a3b1a041)) = box30493_0_gram17_run32 := by decide +kernel

private theorem box30493_0_gram17_run : box30493_0_gram15_right.bind (run row30493Orientation.signs 38 0xb0a5a085a5b3a583a3b1a041b560b160a3b8b1a8b375b075a1b381738753b153607275627632b860b560b1608160865071203120a3b8b375b075807361532153756263526052763270325032) = box30493_0_gram17_run32 :=
  run_from_eq row30493Orientation.signs 32 6 0xb0a5a085a5b3a583a3b1a041b560b160a3b8b1a8b375b075a1b381738753b153607275627632b860b560b1608160865071203120a3b8b375b075807361532153756263526052763270325032 box30493_0_gram17_run0_eq (box30493_0_gram17_run32_eq)

def box30493_0_gram17 : Tree 12 := .close 38 0xb0a5a085a5b3a583a3b1a041b560b160a3b8b1a8b375b075a1b381738753b153607275627632b860b560b1608160865071203120a3b8b375b075807361532153756263526052763270325032
private theorem box30493_0_gram17_checked : box30493_0_gram17.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram17_run (by decide +kernel)

def box30493_0_gram15 : Tree 12 := .split 4 0xb860865080738753 2 3 (67201345847154) box30493_0_gram16 box30493_0_gram17
private theorem box30493_0_gram15_checked : box30493_0_gram15.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram13_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram15_run box30493_0_gram15_left_eq box30493_0_gram15_right_eq box30493_0_gram16_checked box30493_0_gram17_checked

def box30493_0_gram13 : Tree 12 := .split 18 0xb860b560b0757562b560b3608650765071206410b0756052763270325032635140313120 3 5 (-134788671222768) box30493_0_gram14 box30493_0_gram15
private theorem box30493_0_gram13_checked : box30493_0_gram13.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram12_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram13_run box30493_0_gram13_left_eq box30493_0_gram13_right_eq box30493_0_gram14_checked box30493_0_gram15_checked

private def box30493_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram12_right.bind (run row30493Orientation.signs 32 0x84bab4a8b475b8a474538492438254804280b8608650b4508450745084ba9286b075986354715061635175317431423140317421b860b5608650b4507120312042105496b075807361532153756263526052983287327632953270325032635140313120))).map Grid.toRows)
private def box30493_0_gram18_run0 : Option (Grid 12) := box30493_0_gram18_run0Rows.map Grid.ofRows
private theorem box30493_0_gram18_run0_eq : (box30493_0_gram12_right.bind (run row30493Orientation.signs 32 0x84bab4a8b475b8a474538492438254804280b8608650b4508450745084ba9286b075986354715061635175317431423140317421b860b5608650b4507120312042105496b075807361532153756263526052983287327632953270325032635140313120)) = box30493_0_gram18_run0 := by decide +kernel

private def box30493_0_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram18_run0.bind (run row30493Orientation.signs 18 0x84bab4a8b475b8a474538492438254804280b8608650b4508450745084ba9286b0759863))).map Grid.toRows)
private def box30493_0_gram18_run32 : Option (Grid 12) := box30493_0_gram18_run32Rows.map Grid.ofRows
private theorem box30493_0_gram18_run32_eq : (box30493_0_gram18_run0.bind (run row30493Orientation.signs 18 0x84bab4a8b475b8a474538492438254804280b8608650b4508450745084ba9286b0759863)) = box30493_0_gram18_run32 := by decide +kernel

private theorem box30493_0_gram18_run : box30493_0_gram12_right.bind (run row30493Orientation.signs 50 0x84bab4a8b475b8a474538492438254804280b8608650b4508450745084ba9286b075986354715061635175317431423140317421b860b5608650b4507120312042105496b075807361532153756263526052983287327632953270325032635140313120) = box30493_0_gram18_run32 :=
  run_from_eq row30493Orientation.signs 32 18 0x84bab4a8b475b8a474538492438254804280b8608650b4508450745084ba9286b075986354715061635175317431423140317421b860b5608650b4507120312042105496b075807361532153756263526052983287327632953270325032635140313120 box30493_0_gram18_run0_eq (box30493_0_gram18_run32_eq)

def box30493_0_gram18 : Tree 12 := .close 50 0x84bab4a8b475b8a474538492438254804280b8608650b4508450745084ba9286b075986354715061635175317431423140317421b860b5608650b4507120312042105496b075807361532153756263526052983287327632953270325032635140313120
private theorem box30493_0_gram18_checked : box30493_0_gram18.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram18_run (by decide +kernel)

def box30493_0_gram12 : Tree 12 := .split 11 0x76506410605250616152403131208753215395325032 2 3 (73155953377515) box30493_0_gram13 box30493_0_gram18
private theorem box30493_0_gram12_checked : box30493_0_gram12.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram11_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram12_run box30493_0_gram12_left_eq box30493_0_gram12_right_eq box30493_0_gram13_checked box30493_0_gram18_checked

private theorem box30493_0_gram19_run : box30493_0_gram11_right.bind (run row30493Orientation.signs 0 0x0) = box30493_0_gram11_right :=
  run_from_zero row30493Orientation.signs 0 box30493_0_gram11_right

private def box30493_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram11_right 0 0 2 3 (73155953377515) false).map Grid.toRows)
private def box30493_0_gram19_left : Option (Grid 12) := box30493_0_gram19_leftRows.map Grid.ofRows
private theorem box30493_0_gram19_left_eq : splitChild? row30493Orientation.signs box30493_0_gram11_right 0 0 2 3 (73155953377515) false = box30493_0_gram19_left := by decide +kernel

private def box30493_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram11_right 0 0 2 3 (73155953377515) true).map Grid.toRows)
private def box30493_0_gram19_right : Option (Grid 12) := box30493_0_gram19_rightRows.map Grid.ofRows
private theorem box30493_0_gram19_right_eq : splitChild? row30493Orientation.signs box30493_0_gram11_right 0 0 2 3 (73155953377515) true = box30493_0_gram19_right := by decide +kernel

private def box30493_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram19_left.bind (run row30493Orientation.signs 3 0xb36263527032))).map Grid.toRows)
private def box30493_0_gram20_run0 : Option (Grid 12) := box30493_0_gram20_run0Rows.map Grid.ofRows
private theorem box30493_0_gram20_run0_eq : (box30493_0_gram19_left.bind (run row30493Orientation.signs 3 0xb36263527032)) = box30493_0_gram20_run0 := by decide +kernel

private theorem box30493_0_gram20_run : box30493_0_gram19_left.bind (run row30493Orientation.signs 3 0xb36263527032) = box30493_0_gram20_run0 :=
  box30493_0_gram20_run0_eq

private def box30493_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram20_run0 0 0 3 5 (-117518622780708) false).map Grid.toRows)
private def box30493_0_gram20_left : Option (Grid 12) := box30493_0_gram20_leftRows.map Grid.ofRows
private theorem box30493_0_gram20_left_eq : splitChild? row30493Orientation.signs box30493_0_gram20_run0 0 0 3 5 (-117518622780708) false = box30493_0_gram20_left := by decide +kernel

private def box30493_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram20_run0 0 0 3 5 (-117518622780708) true).map Grid.toRows)
private def box30493_0_gram20_right : Option (Grid 12) := box30493_0_gram20_rightRows.map Grid.ofRows
private theorem box30493_0_gram20_right_eq : splitChild? row30493Orientation.signs box30493_0_gram20_run0 0 0 3 5 (-117518622780708) true = box30493_0_gram20_right := by decide +kernel

private def box30493_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram20_left.bind (run row30493Orientation.signs 22 0xa1b3a3b8b375b860b560b1608650b175b0758073875375324210756276324031765031207153215360525032))).map Grid.toRows)
private def box30493_0_gram21_run0 : Option (Grid 12) := box30493_0_gram21_run0Rows.map Grid.ofRows
private theorem box30493_0_gram21_run0_eq : (box30493_0_gram20_left.bind (run row30493Orientation.signs 22 0xa1b3a3b8b375b860b560b1608650b175b0758073875375324210756276324031765031207153215360525032)) = box30493_0_gram21_run0 := by decide +kernel

private theorem box30493_0_gram21_run : box30493_0_gram20_left.bind (run row30493Orientation.signs 22 0xa1b3a3b8b375b860b560b1608650b175b0758073875375324210756276324031765031207153215360525032) = box30493_0_gram21_run0 :=
  box30493_0_gram21_run0_eq

private def box30493_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram21_run0 0 0 2 3 (67201345847154) false).map Grid.toRows)
private def box30493_0_gram21_left : Option (Grid 12) := box30493_0_gram21_leftRows.map Grid.ofRows
private theorem box30493_0_gram21_left_eq : splitChild? row30493Orientation.signs box30493_0_gram21_run0 0 0 2 3 (67201345847154) false = box30493_0_gram21_left := by decide +kernel

private def box30493_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram21_run0 0 0 2 3 (67201345847154) true).map Grid.toRows)
private def box30493_0_gram21_right : Option (Grid 12) := box30493_0_gram21_rightRows.map Grid.ofRows
private theorem box30493_0_gram21_right_eq : splitChild? row30493Orientation.signs box30493_0_gram21_run0 0 0 2 3 (67201345847154) true = box30493_0_gram21_right := by decide +kernel

private def box30493_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram21_left.bind (run row30493Orientation.signs 30 0x8094908440938492438298329032423184bab4969286b975983297329532b860b560865064109286b075956386538253635260529832753270325032))).map Grid.toRows)
private def box30493_0_gram22_run0 : Option (Grid 12) := box30493_0_gram22_run0Rows.map Grid.ofRows
private theorem box30493_0_gram22_run0_eq : (box30493_0_gram21_left.bind (run row30493Orientation.signs 30 0x8094908440938492438298329032423184bab4969286b975983297329532b860b560865064109286b075956386538253635260529832753270325032)) = box30493_0_gram22_run0 := by decide +kernel

private theorem box30493_0_gram22_run : box30493_0_gram21_left.bind (run row30493Orientation.signs 30 0x8094908440938492438298329032423184bab4969286b975983297329532b860b560865064109286b075956386538253635260529832753270325032) = box30493_0_gram22_run0 :=
  box30493_0_gram22_run0_eq

def box30493_0_gram22 : Tree 12 := .close 30 0x8094908440938492438298329032423184bab4969286b975983297329532b860b560865064109286b075956386538253635260529832753270325032
private theorem box30493_0_gram22_checked : box30493_0_gram22.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram22_run (by decide +kernel)

private def box30493_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram21_right.bind (run row30493Orientation.signs 17 0xb0a8a061a6b0a680b860b075a0838073865363526052753270325032a04140313120))).map Grid.toRows)
private def box30493_0_gram23_run0 : Option (Grid 12) := box30493_0_gram23_run0Rows.map Grid.ofRows
private theorem box30493_0_gram23_run0_eq : (box30493_0_gram21_right.bind (run row30493Orientation.signs 17 0xb0a8a061a6b0a680b860b075a0838073865363526052753270325032a04140313120)) = box30493_0_gram23_run0 := by decide +kernel

private theorem box30493_0_gram23_run : box30493_0_gram21_right.bind (run row30493Orientation.signs 17 0xb0a8a061a6b0a680b860b075a0838073865363526052753270325032a04140313120) = box30493_0_gram23_run0 :=
  box30493_0_gram23_run0_eq

def box30493_0_gram23 : Tree 12 := .close 17 0xb0a8a061a6b0a680b860b075a0838073865363526052753270325032a04140313120
private theorem box30493_0_gram23_checked : box30493_0_gram23.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram21_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram23_run (by decide +kernel)

def box30493_0_gram21 : Tree 12 := .split 22 0xa1b3a3b8b375b860b560b1608650b175b0758073875375324210756276324031765031207153215360525032 2 3 (67201345847154) box30493_0_gram22 box30493_0_gram23
private theorem box30493_0_gram21_checked : box30493_0_gram21.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram20_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram21_run box30493_0_gram21_left_eq box30493_0_gram21_right_eq box30493_0_gram22_checked box30493_0_gram23_checked

private def box30493_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram20_right.bind (run row30493Orientation.signs 12 0xa5b3a3b8b860b375b0758073875386536352605275325032))).map Grid.toRows)
private def box30493_0_gram24_run0 : Option (Grid 12) := box30493_0_gram24_run0Rows.map Grid.ofRows
private theorem box30493_0_gram24_run0_eq : (box30493_0_gram20_right.bind (run row30493Orientation.signs 12 0xa5b3a3b8b860b375b0758073875386536352605275325032)) = box30493_0_gram24_run0 := by decide +kernel

private theorem box30493_0_gram24_run : box30493_0_gram20_right.bind (run row30493Orientation.signs 12 0xa5b3a3b8b860b375b0758073875386536352605275325032) = box30493_0_gram24_run0 :=
  box30493_0_gram24_run0_eq

private def box30493_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram24_run0 0 0 2 3 (67201345847154) false).map Grid.toRows)
private def box30493_0_gram24_left : Option (Grid 12) := box30493_0_gram24_leftRows.map Grid.ofRows
private theorem box30493_0_gram24_left_eq : splitChild? row30493Orientation.signs box30493_0_gram24_run0 0 0 2 3 (67201345847154) false = box30493_0_gram24_left := by decide +kernel

private def box30493_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram24_run0 0 0 2 3 (67201345847154) true).map Grid.toRows)
private def box30493_0_gram24_right : Option (Grid 12) := box30493_0_gram24_rightRows.map Grid.ofRows
private theorem box30493_0_gram24_right_eq : splitChild? row30493Orientation.signs box30493_0_gram24_run0 0 0 2 3 (67201345847154) true = box30493_0_gram24_right := by decide +kernel

private def box30493_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram24_left.bind (run row30493Orientation.signs 28 0xa194a1b3a982a3829832b1759175a2b3b253a253b56071507120a3b8b8969286b975b375b075956386538253635298329532753270325032))).map Grid.toRows)
private def box30493_0_gram25_run0 : Option (Grid 12) := box30493_0_gram25_run0Rows.map Grid.ofRows
private theorem box30493_0_gram25_run0_eq : (box30493_0_gram24_left.bind (run row30493Orientation.signs 28 0xa194a1b3a982a3829832b1759175a2b3b253a253b56071507120a3b8b8969286b975b375b075956386538253635298329532753270325032)) = box30493_0_gram25_run0 := by decide +kernel

private theorem box30493_0_gram25_run : box30493_0_gram24_left.bind (run row30493Orientation.signs 28 0xa194a1b3a982a3829832b1759175a2b3b253a253b56071507120a3b8b8969286b975b375b075956386538253635298329532753270325032) = box30493_0_gram25_run0 :=
  box30493_0_gram25_run0_eq

def box30493_0_gram25 : Tree 12 := .close 28 0xa194a1b3a982a3829832b1759175a2b3b253a253b56071507120a3b8b8969286b975b375b075956386538253635298329532753270325032
private theorem box30493_0_gram25_checked : box30493_0_gram25.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram24_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram25_run (by decide +kernel)

private def box30493_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram24_right.bind (run row30493Orientation.signs 31 0xa194a1b3b1a3a953a581b160312081baa3b8a185b375b1759175b075a5b3b860b560b16081607120b375b075807395638653215363526052753270325032))).map Grid.toRows)
private def box30493_0_gram26_run0 : Option (Grid 12) := box30493_0_gram26_run0Rows.map Grid.ofRows
private theorem box30493_0_gram26_run0_eq : (box30493_0_gram24_right.bind (run row30493Orientation.signs 31 0xa194a1b3b1a3a953a581b160312081baa3b8a185b375b1759175b075a5b3b860b560b16081607120b375b075807395638653215363526052753270325032)) = box30493_0_gram26_run0 := by decide +kernel

private theorem box30493_0_gram26_run : box30493_0_gram24_right.bind (run row30493Orientation.signs 31 0xa194a1b3b1a3a953a581b160312081baa3b8a185b375b1759175b075a5b3b860b560b16081607120b375b075807395638653215363526052753270325032) = box30493_0_gram26_run0 :=
  box30493_0_gram26_run0_eq

def box30493_0_gram26 : Tree 12 := .close 31 0xa194a1b3b1a3a953a581b160312081baa3b8a185b375b1759175b075a5b3b860b560b16081607120b375b075807395638653215363526052753270325032
private theorem box30493_0_gram26_checked : box30493_0_gram26.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram24_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram26_run (by decide +kernel)

def box30493_0_gram24 : Tree 12 := .split 12 0xa5b3a3b8b860b375b0758073875386536352605275325032 2 3 (67201345847154) box30493_0_gram25 box30493_0_gram26
private theorem box30493_0_gram24_checked : box30493_0_gram24.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram20_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram24_run box30493_0_gram24_left_eq box30493_0_gram24_right_eq box30493_0_gram25_checked box30493_0_gram26_checked

def box30493_0_gram20 : Tree 12 := .split 3 0xb36263527032 3 5 (-117518622780708) box30493_0_gram21 box30493_0_gram24
private theorem box30493_0_gram20_checked : box30493_0_gram20.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram19_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram20_run box30493_0_gram20_left_eq box30493_0_gram20_right_eq box30493_0_gram21_checked box30493_0_gram24_checked

private def box30493_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram19_right.bind (run row30493Orientation.signs 10 0x42104031b36071203120b0752153953270325032))).map Grid.toRows)
private def box30493_0_gram27_run0 : Option (Grid 12) := box30493_0_gram27_run0Rows.map Grid.ofRows
private theorem box30493_0_gram27_run0_eq : (box30493_0_gram19_right.bind (run row30493Orientation.signs 10 0x42104031b36071203120b0752153953270325032)) = box30493_0_gram27_run0 := by decide +kernel

private theorem box30493_0_gram27_run : box30493_0_gram19_right.bind (run row30493Orientation.signs 10 0x42104031b36071203120b0752153953270325032) = box30493_0_gram27_run0 :=
  box30493_0_gram27_run0_eq

private def box30493_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram27_run0 0 0 3 5 (-117518622780708) false).map Grid.toRows)
private def box30493_0_gram27_left : Option (Grid 12) := box30493_0_gram27_leftRows.map Grid.ofRows
private theorem box30493_0_gram27_left_eq : splitChild? row30493Orientation.signs box30493_0_gram27_run0 0 0 3 5 (-117518622780708) false = box30493_0_gram27_left := by decide +kernel

private def box30493_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram27_run0 0 0 3 5 (-117518622780708) true).map Grid.toRows)
private def box30493_0_gram27_right : Option (Grid 12) := box30493_0_gram27_rightRows.map Grid.ofRows
private theorem box30493_0_gram27_right_eq : splitChild? row30493Orientation.signs box30493_0_gram27_run0 0 0 3 5 (-117518622780708) true = box30493_0_gram27_right := by decide +kernel

private def box30493_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram27_left.bind (run row30493Orientation.signs 32 0xb8a0b860b0756072756276b1b061a0414085b1a4a184b41084ba4085b1a4a1845481b48084bab450548184bab431b860b16081608650b4505496b075b15343925061641043104210b375817387536072756261527632635142314031765031208073875371532153635295325032))).map Grid.toRows)
private def box30493_0_gram28_run0 : Option (Grid 12) := box30493_0_gram28_run0Rows.map Grid.ofRows
private theorem box30493_0_gram28_run0_eq : (box30493_0_gram27_left.bind (run row30493Orientation.signs 32 0xb8a0b860b0756072756276b1b061a0414085b1a4a184b41084ba4085b1a4a1845481b48084bab450548184bab431b860b16081608650b4505496b075b15343925061641043104210b375817387536072756261527632635142314031765031208073875371532153635295325032)) = box30493_0_gram28_run0 := by decide +kernel

private def box30493_0_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram28_run0.bind (run row30493Orientation.signs 23 0xb8a0b860b0756072756276b1b061a0414085b1a4a184b41084ba4085b1a4a1845481b48084bab450548184bab431))).map Grid.toRows)
private def box30493_0_gram28_run32 : Option (Grid 12) := box30493_0_gram28_run32Rows.map Grid.ofRows
private theorem box30493_0_gram28_run32_eq : (box30493_0_gram28_run0.bind (run row30493Orientation.signs 23 0xb8a0b860b0756072756276b1b061a0414085b1a4a184b41084ba4085b1a4a1845481b48084bab450548184bab431)) = box30493_0_gram28_run32 := by decide +kernel

private theorem box30493_0_gram28_run : box30493_0_gram27_left.bind (run row30493Orientation.signs 55 0xb8a0b860b0756072756276b1b061a0414085b1a4a184b41084ba4085b1a4a1845481b48084bab450548184bab431b860b16081608650b4505496b075b15343925061641043104210b375817387536072756261527632635142314031765031208073875371532153635295325032) = box30493_0_gram28_run32 :=
  run_from_eq row30493Orientation.signs 32 23 0xb8a0b860b0756072756276b1b061a0414085b1a4a184b41084ba4085b1a4a1845481b48084bab450548184bab431b860b16081608650b4505496b075b15343925061641043104210b375817387536072756261527632635142314031765031208073875371532153635295325032 box30493_0_gram28_run0_eq (box30493_0_gram28_run32_eq)

def box30493_0_gram28 : Tree 12 := .close 55 0xb8a0b860b0756072756276b1b061a0414085b1a4a184b41084ba4085b1a4a1845481b48084bab450548184bab431b860b16081608650b4505496b075b15343925061641043104210b375817387536072756261527632635142314031765031208073875371532153635295325032
private theorem box30493_0_gram28_checked : box30493_0_gram28.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram27_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram28_run (by decide +kernel)

private def box30493_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram27_right.bind (run row30493Orientation.signs 13 0xb860b07575327562763276506410807387538653635260525032))).map Grid.toRows)
private def box30493_0_gram29_run0 : Option (Grid 12) := box30493_0_gram29_run0Rows.map Grid.ofRows
private theorem box30493_0_gram29_run0_eq : (box30493_0_gram27_right.bind (run row30493Orientation.signs 13 0xb860b07575327562763276506410807387538653635260525032)) = box30493_0_gram29_run0 := by decide +kernel

private theorem box30493_0_gram29_run : box30493_0_gram27_right.bind (run row30493Orientation.signs 13 0xb860b07575327562763276506410807387538653635260525032) = box30493_0_gram29_run0 :=
  box30493_0_gram29_run0_eq

private def box30493_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram29_run0 0 0 2 3 (79110560907875) false).map Grid.toRows)
private def box30493_0_gram29_left : Option (Grid 12) := box30493_0_gram29_leftRows.map Grid.ofRows
private theorem box30493_0_gram29_left_eq : splitChild? row30493Orientation.signs box30493_0_gram29_run0 0 0 2 3 (79110560907875) false = box30493_0_gram29_left := by decide +kernel

private def box30493_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram29_run0 0 0 2 3 (79110560907875) true).map Grid.toRows)
private def box30493_0_gram29_right : Option (Grid 12) := box30493_0_gram29_rightRows.map Grid.ofRows
private theorem box30493_0_gram29_right_eq : splitChild? row30493Orientation.signs box30493_0_gram29_run0 0 0 2 3 (79110560907875) true = box30493_0_gram29_right := by decide +kernel

private def box30493_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram29_left.bind (run row30493Orientation.signs 32 0x54b0b4805480541084ba40b8b4a8b496b975b0758492983264804280b860b560865084bab4969286b975b0758073986395638753865382536352605297327532703250324231))).map Grid.toRows)
private def box30493_0_gram30_run0 : Option (Grid 12) := box30493_0_gram30_run0Rows.map Grid.ofRows
private theorem box30493_0_gram30_run0_eq : (box30493_0_gram29_left.bind (run row30493Orientation.signs 32 0x54b0b4805480541084ba40b8b4a8b496b975b0758492983264804280b860b560865084bab4969286b975b0758073986395638753865382536352605297327532703250324231)) = box30493_0_gram30_run0 := by decide +kernel

private def box30493_0_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram30_run0.bind (run row30493Orientation.signs 3 0x54b0b4805480))).map Grid.toRows)
private def box30493_0_gram30_run32 : Option (Grid 12) := box30493_0_gram30_run32Rows.map Grid.ofRows
private theorem box30493_0_gram30_run32_eq : (box30493_0_gram30_run0.bind (run row30493Orientation.signs 3 0x54b0b4805480)) = box30493_0_gram30_run32 := by decide +kernel

private theorem box30493_0_gram30_run : box30493_0_gram29_left.bind (run row30493Orientation.signs 35 0x54b0b4805480541084ba40b8b4a8b496b975b0758492983264804280b860b560865084bab4969286b975b0758073986395638753865382536352605297327532703250324231) = box30493_0_gram30_run32 :=
  run_from_eq row30493Orientation.signs 32 3 0x54b0b4805480541084ba40b8b4a8b496b975b0758492983264804280b860b560865084bab4969286b975b0758073986395638753865382536352605297327532703250324231 box30493_0_gram30_run0_eq (box30493_0_gram30_run32_eq)

def box30493_0_gram30 : Tree 12 := .close 35 0x54b0b4805480541084ba40b8b4a8b496b975b0758492983264804280b860b560865084bab4969286b975b0758073986395638753865382536352605297327532703250324231
private theorem box30493_0_gram30_checked : box30493_0_gram30.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram29_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram30_run (by decide +kernel)

private def box30493_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram29_right.bind (run row30493Orientation.signs 28 0x9284428343924382428084bab4969286b95398534231b860b56086506410b375b07580739563825363526052953275327032503240313120))).map Grid.toRows)
private def box30493_0_gram31_run0 : Option (Grid 12) := box30493_0_gram31_run0Rows.map Grid.ofRows
private theorem box30493_0_gram31_run0_eq : (box30493_0_gram29_right.bind (run row30493Orientation.signs 28 0x9284428343924382428084bab4969286b95398534231b860b56086506410b375b07580739563825363526052953275327032503240313120)) = box30493_0_gram31_run0 := by decide +kernel

private theorem box30493_0_gram31_run : box30493_0_gram29_right.bind (run row30493Orientation.signs 28 0x9284428343924382428084bab4969286b95398534231b860b56086506410b375b07580739563825363526052953275327032503240313120) = box30493_0_gram31_run0 :=
  box30493_0_gram31_run0_eq

def box30493_0_gram31 : Tree 12 := .close 28 0x9284428343924382428084bab4969286b95398534231b860b56086506410b375b07580739563825363526052953275327032503240313120
private theorem box30493_0_gram31_checked : box30493_0_gram31.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram29_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram31_run (by decide +kernel)

def box30493_0_gram29 : Tree 12 := .split 13 0xb860b07575327562763276506410807387538653635260525032 2 3 (79110560907875) box30493_0_gram30 box30493_0_gram31
private theorem box30493_0_gram29_checked : box30493_0_gram29.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram27_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram29_run box30493_0_gram29_left_eq box30493_0_gram29_right_eq box30493_0_gram30_checked box30493_0_gram31_checked

def box30493_0_gram27 : Tree 12 := .split 10 0x42104031b36071203120b0752153953270325032 3 5 (-117518622780708) box30493_0_gram28 box30493_0_gram29
private theorem box30493_0_gram27_checked : box30493_0_gram27.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram19_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram27_run box30493_0_gram27_left_eq box30493_0_gram27_right_eq box30493_0_gram28_checked box30493_0_gram29_checked

def box30493_0_gram19 : Tree 12 := .split 0 0x0 2 3 (73155953377515) box30493_0_gram20 box30493_0_gram27
private theorem box30493_0_gram19_checked : box30493_0_gram19.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram19_run box30493_0_gram19_left_eq box30493_0_gram19_right_eq box30493_0_gram20_checked box30493_0_gram27_checked

def box30493_0_gram11 : Tree 12 := .split 4 0x8792907298327032 3 5 (-126153647001738) box30493_0_gram12 box30493_0_gram19
private theorem box30493_0_gram11_checked : box30493_0_gram11.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram10_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram11_run box30493_0_gram11_left_eq box30493_0_gram11_right_eq box30493_0_gram12_checked box30493_0_gram19_checked

private def box30493_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram10_right.bind (run row30493Orientation.signs 9 0x615263514031872071203120215395327032))).map Grid.toRows)
private def box30493_0_gram32_run0 : Option (Grid 12) := box30493_0_gram32_run0Rows.map Grid.ofRows
private theorem box30493_0_gram32_run0_eq : (box30493_0_gram10_right.bind (run row30493Orientation.signs 9 0x615263514031872071203120215395327032)) = box30493_0_gram32_run0 := by decide +kernel

private theorem box30493_0_gram32_run : box30493_0_gram10_right.bind (run row30493Orientation.signs 9 0x615263514031872071203120215395327032) = box30493_0_gram32_run0 :=
  box30493_0_gram32_run0_eq

private def box30493_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram32_run0 0 0 3 5 (-126153647001738) false).map Grid.toRows)
private def box30493_0_gram32_left : Option (Grid 12) := box30493_0_gram32_leftRows.map Grid.ofRows
private theorem box30493_0_gram32_left_eq : splitChild? row30493Orientation.signs box30493_0_gram32_run0 0 0 3 5 (-126153647001738) false = box30493_0_gram32_left := by decide +kernel

private def box30493_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram32_run0 0 0 3 5 (-126153647001738) true).map Grid.toRows)
private def box30493_0_gram32_right : Option (Grid 12) := box30493_0_gram32_rightRows.map Grid.ofRows
private theorem box30493_0_gram32_right_eq : splitChild? row30493Orientation.signs box30493_0_gram32_run0 0 0 3 5 (-126153647001738) true = box30493_0_gram32_right := by decide +kernel

private def box30493_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram32_left.bind (run row30493Orientation.signs 1 0x5032))).map Grid.toRows)
private def box30493_0_gram33_run0 : Option (Grid 12) := box30493_0_gram33_run0Rows.map Grid.ofRows
private theorem box30493_0_gram33_run0_eq : (box30493_0_gram32_left.bind (run row30493Orientation.signs 1 0x5032)) = box30493_0_gram33_run0 := by decide +kernel

private theorem box30493_0_gram33_run : box30493_0_gram32_left.bind (run row30493Orientation.signs 1 0x5032) = box30493_0_gram33_run0 :=
  box30493_0_gram33_run0_eq

def box30493_0_gram33 : Tree 12 := .close 1 0x5032
private theorem box30493_0_gram33_checked : box30493_0_gram33.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram32_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram33_run (by decide +kernel)

private def box30493_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram32_right.bind (run row30493Orientation.signs 7 0x5496641087536072763171536352))).map Grid.toRows)
private def box30493_0_gram34_run0 : Option (Grid 12) := box30493_0_gram34_run0Rows.map Grid.ofRows
private theorem box30493_0_gram34_run0_eq : (box30493_0_gram32_right.bind (run row30493Orientation.signs 7 0x5496641087536072763171536352)) = box30493_0_gram34_run0 := by decide +kernel

private theorem box30493_0_gram34_run : box30493_0_gram32_right.bind (run row30493Orientation.signs 7 0x5496641087536072763171536352) = box30493_0_gram34_run0 :=
  box30493_0_gram34_run0_eq

private def box30493_0_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram34_run0 0 0 2 3 (96974383498957) false).map Grid.toRows)
private def box30493_0_gram34_left : Option (Grid 12) := box30493_0_gram34_leftRows.map Grid.ofRows
private theorem box30493_0_gram34_left_eq : splitChild? row30493Orientation.signs box30493_0_gram34_run0 0 0 2 3 (96974383498957) false = box30493_0_gram34_left := by decide +kernel

private def box30493_0_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram34_run0 0 0 2 3 (96974383498957) true).map Grid.toRows)
private def box30493_0_gram34_right : Option (Grid 12) := box30493_0_gram34_rightRows.map Grid.ofRows
private theorem box30493_0_gram34_right_eq : splitChild? row30493Orientation.signs box30493_0_gram34_run0 0 0 2 3 (96974383498957) true = box30493_0_gram34_right := by decide +kernel

private def box30493_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram34_left.bind (run row30493Orientation.signs 32 0xb5a4a583a3b1b371b3615480b560b160b41084baa3b84085b075b1a4a1846072756276b15481b371b061b41084bab1a4a184b480b860b160816084bab07560727562b86086507650b4507120b075817380736072756263528732763270325032635140313120))).map Grid.toRows)
private def box30493_0_gram35_run0 : Option (Grid 12) := box30493_0_gram35_run0Rows.map Grid.ofRows
private theorem box30493_0_gram35_run0_eq : (box30493_0_gram34_left.bind (run row30493Orientation.signs 32 0xb5a4a583a3b1b371b3615480b560b160b41084baa3b84085b075b1a4a1846072756276b15481b371b061b41084bab1a4a184b480b860b160816084bab07560727562b86086507650b4507120b075817380736072756263528732763270325032635140313120)) = box30493_0_gram35_run0 := by decide +kernel

private def box30493_0_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram35_run0.bind (run row30493Orientation.signs 19 0xb5a4a583a3b1b371b3615480b560b160b41084baa3b84085b075b1a4a1846072756276b15481))).map Grid.toRows)
private def box30493_0_gram35_run32 : Option (Grid 12) := box30493_0_gram35_run32Rows.map Grid.ofRows
private theorem box30493_0_gram35_run32_eq : (box30493_0_gram35_run0.bind (run row30493Orientation.signs 19 0xb5a4a583a3b1b371b3615480b560b160b41084baa3b84085b075b1a4a1846072756276b15481)) = box30493_0_gram35_run32 := by decide +kernel

private theorem box30493_0_gram35_run : box30493_0_gram34_left.bind (run row30493Orientation.signs 51 0xb5a4a583a3b1b371b3615480b560b160b41084baa3b84085b075b1a4a1846072756276b15481b371b061b41084bab1a4a184b480b860b160816084bab07560727562b86086507650b4507120b075817380736072756263528732763270325032635140313120) = box30493_0_gram35_run32 :=
  run_from_eq row30493Orientation.signs 32 19 0xb5a4a583a3b1b371b3615480b560b160b41084baa3b84085b075b1a4a1846072756276b15481b371b061b41084bab1a4a184b480b860b160816084bab07560727562b86086507650b4507120b075817380736072756263528732763270325032635140313120 box30493_0_gram35_run0_eq (box30493_0_gram35_run32_eq)

def box30493_0_gram35 : Tree 12 := .close 51 0xb5a4a583a3b1b371b3615480b560b160b41084baa3b84085b075b1a4a1846072756276b15481b371b061b41084bab1a4a184b480b860b160816084bab07560727562b86086507650b4507120b075817380736072756263528732763270325032635140313120
private theorem box30493_0_gram35_checked : box30493_0_gram35.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram34_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram35_run (by decide +kernel)

private def box30493_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram34_right.bind (run row30493Orientation.signs 23 0x84bab4a8b8608650b450845084965496b07580738753865360727562635298327632953275327032503263513120))).map Grid.toRows)
private def box30493_0_gram36_run0 : Option (Grid 12) := box30493_0_gram36_run0Rows.map Grid.ofRows
private theorem box30493_0_gram36_run0_eq : (box30493_0_gram34_right.bind (run row30493Orientation.signs 23 0x84bab4a8b8608650b450845084965496b07580738753865360727562635298327632953275327032503263513120)) = box30493_0_gram36_run0 := by decide +kernel

private theorem box30493_0_gram36_run : box30493_0_gram34_right.bind (run row30493Orientation.signs 23 0x84bab4a8b8608650b450845084965496b07580738753865360727562635298327632953275327032503263513120) = box30493_0_gram36_run0 :=
  box30493_0_gram36_run0_eq

def box30493_0_gram36 : Tree 12 := .close 23 0x84bab4a8b8608650b450845084965496b07580738753865360727562635298327632953275327032503263513120
private theorem box30493_0_gram36_checked : box30493_0_gram36.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram34_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram36_run (by decide +kernel)

def box30493_0_gram34 : Tree 12 := .split 7 0x5496641087536072763171536352 2 3 (96974383498957) box30493_0_gram35 box30493_0_gram36
private theorem box30493_0_gram34_checked : box30493_0_gram34.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram32_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram34_run box30493_0_gram34_left_eq box30493_0_gram34_right_eq box30493_0_gram35_checked box30493_0_gram36_checked

def box30493_0_gram32 : Tree 12 := .split 9 0x615263514031872071203120215395327032 3 5 (-126153647001738) box30493_0_gram33 box30493_0_gram34
private theorem box30493_0_gram32_checked : box30493_0_gram32.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram10_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram32_run box30493_0_gram32_left_eq box30493_0_gram32_right_eq box30493_0_gram33_checked box30493_0_gram34_checked

def box30493_0_gram10 : Tree 12 := .split 0 0x0 2 3 (85065168438236) box30493_0_gram11 box30493_0_gram32
private theorem box30493_0_gram10_checked : box30493_0_gram10.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram10_run box30493_0_gram10_left_eq box30493_0_gram10_right_eq box30493_0_gram11_checked box30493_0_gram32_checked

def box30493_0_gram8 : Tree 12 := .split 0 0x0 3 5 (-143423695443797) box30493_0_gram9 box30493_0_gram10
private theorem box30493_0_gram8_checked : box30493_0_gram8.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram8_run box30493_0_gram8_left_eq box30493_0_gram8_right_eq box30493_0_gram9_checked box30493_0_gram10_checked

def box30493_0_gram2 : Tree 12 := .split 2 0xb36131b5 2 3 (61246738316794) box30493_0_gram3 box30493_0_gram8
theorem box30493_0_gram2_checked : box30493_0_gram2.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram2_run box30493_0_gram2_left_eq box30493_0_gram2_right_eq box30493_0_gram3_checked box30493_0_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
