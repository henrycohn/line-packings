module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box10.Bounds

/-! # Gram checks for row 5498 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5498_10_gram2_run : box5498_10_gram1_left.bind (run row5498Orientation.signs 0 0x0) = box5498_10_gram1_left :=
  run_from_zero row5498Orientation.signs 0 box5498_10_gram1_left

private def box5498_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram1_left 0 0 2 8 (-161990188302143) false).map Grid.toRows)
private def box5498_10_gram2_left : Option (Grid 12) := box5498_10_gram2_leftRows.map Grid.ofRows
private theorem box5498_10_gram2_left_eq : splitChild? row5498Orientation.signs box5498_10_gram1_left 0 0 2 8 (-161990188302143) false = box5498_10_gram2_left := by decide +kernel

private def box5498_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram1_left 0 0 2 8 (-161990188302143) true).map Grid.toRows)
private def box5498_10_gram2_right : Option (Grid 12) := box5498_10_gram2_rightRows.map Grid.ofRows
private theorem box5498_10_gram2_right_eq : splitChild? row5498Orientation.signs box5498_10_gram1_left 0 0 2 8 (-161990188302143) true = box5498_10_gram2_right := by decide +kernel

private def box5498_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram2_left.bind (run row5498Orientation.signs 1 0x8652))).map Grid.toRows)
private def box5498_10_gram3_run0 : Option (Grid 12) := box5498_10_gram3_run0Rows.map Grid.ofRows
private theorem box5498_10_gram3_run0_eq : (box5498_10_gram2_left.bind (run row5498Orientation.signs 1 0x8652)) = box5498_10_gram3_run0 := by decide +kernel

private theorem box5498_10_gram3_run : box5498_10_gram2_left.bind (run row5498Orientation.signs 1 0x8652) = box5498_10_gram3_run0 :=
  box5498_10_gram3_run0_eq

private def box5498_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram3_run0 0 0 3 8 (69685450903131) false).map Grid.toRows)
private def box5498_10_gram3_left : Option (Grid 12) := box5498_10_gram3_leftRows.map Grid.ofRows
private theorem box5498_10_gram3_left_eq : splitChild? row5498Orientation.signs box5498_10_gram3_run0 0 0 3 8 (69685450903131) false = box5498_10_gram3_left := by decide +kernel

private def box5498_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram3_run0 0 0 3 8 (69685450903131) true).map Grid.toRows)
private def box5498_10_gram3_right : Option (Grid 12) := box5498_10_gram3_rightRows.map Grid.ofRows
private theorem box5498_10_gram3_right_eq : splitChild? row5498Orientation.signs box5498_10_gram3_run0 0 0 3 8 (69685450903131) true = box5498_10_gram3_right := by decide +kernel

private def box5498_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram3_left.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_10_gram4_run0 : Option (Grid 12) := box5498_10_gram4_run0Rows.map Grid.ofRows
private theorem box5498_10_gram4_run0_eq : (box5498_10_gram3_left.bind (run row5498Orientation.signs 1 0x5387)) = box5498_10_gram4_run0 := by decide +kernel

private theorem box5498_10_gram4_run : box5498_10_gram3_left.bind (run row5498Orientation.signs 1 0x5387) = box5498_10_gram4_run0 :=
  box5498_10_gram4_run0_eq

private def box5498_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram4_run0 0 0 2 3 (84284520455914) false).map Grid.toRows)
private def box5498_10_gram4_left : Option (Grid 12) := box5498_10_gram4_leftRows.map Grid.ofRows
private theorem box5498_10_gram4_left_eq : splitChild? row5498Orientation.signs box5498_10_gram4_run0 0 0 2 3 (84284520455914) false = box5498_10_gram4_left := by decide +kernel

private def box5498_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram4_run0 0 0 2 3 (84284520455914) true).map Grid.toRows)
private def box5498_10_gram4_right : Option (Grid 12) := box5498_10_gram4_rightRows.map Grid.ofRows
private theorem box5498_10_gram4_right_eq : splitChild? row5498Orientation.signs box5498_10_gram4_run0 0 0 2 3 (84284520455914) true = box5498_10_gram4_right := by decide +kernel

private def box5498_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram4_left.bind (run row5498Orientation.signs 6 0x326161302130603232612130))).map Grid.toRows)
private def box5498_10_gram5_run0 : Option (Grid 12) := box5498_10_gram5_run0Rows.map Grid.ofRows
private theorem box5498_10_gram5_run0_eq : (box5498_10_gram4_left.bind (run row5498Orientation.signs 6 0x326161302130603232612130)) = box5498_10_gram5_run0 := by decide +kernel

private theorem box5498_10_gram5_run : box5498_10_gram4_left.bind (run row5498Orientation.signs 6 0x326161302130603232612130) = box5498_10_gram5_run0 :=
  box5498_10_gram5_run0_eq

private def box5498_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram5_run0 0 0 2 8 (-184920933208459) false).map Grid.toRows)
private def box5498_10_gram5_left : Option (Grid 12) := box5498_10_gram5_leftRows.map Grid.ofRows
private theorem box5498_10_gram5_left_eq : splitChild? row5498Orientation.signs box5498_10_gram5_run0 0 0 2 8 (-184920933208459) false = box5498_10_gram5_left := by decide +kernel

private def box5498_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram5_run0 0 0 2 8 (-184920933208459) true).map Grid.toRows)
private def box5498_10_gram5_right : Option (Grid 12) := box5498_10_gram5_rightRows.map Grid.ofRows
private theorem box5498_10_gram5_right_eq : splitChild? row5498Orientation.signs box5498_10_gram5_run0 0 0 2 8 (-184920933208459) true = box5498_10_gram5_right := by decide +kernel

private def box5498_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram5_left.bind (run row5498Orientation.signs 3 0x536265828652))).map Grid.toRows)
private def box5498_10_gram6_run0 : Option (Grid 12) := box5498_10_gram6_run0Rows.map Grid.ofRows
private theorem box5498_10_gram6_run0_eq : (box5498_10_gram5_left.bind (run row5498Orientation.signs 3 0x536265828652)) = box5498_10_gram6_run0 := by decide +kernel

private theorem box5498_10_gram6_run : box5498_10_gram5_left.bind (run row5498Orientation.signs 3 0x536265828652) = box5498_10_gram6_run0 :=
  box5498_10_gram6_run0_eq

private def box5498_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram6_run0 0 0 3 8 (47045584883690) false).map Grid.toRows)
private def box5498_10_gram6_left : Option (Grid 12) := box5498_10_gram6_leftRows.map Grid.ofRows
private theorem box5498_10_gram6_left_eq : splitChild? row5498Orientation.signs box5498_10_gram6_run0 0 0 3 8 (47045584883690) false = box5498_10_gram6_left := by decide +kernel

private def box5498_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram6_run0 0 0 3 8 (47045584883690) true).map Grid.toRows)
private def box5498_10_gram6_right : Option (Grid 12) := box5498_10_gram6_rightRows.map Grid.ofRows
private theorem box5498_10_gram6_right_eq : splitChild? row5498Orientation.signs box5498_10_gram6_run0 0 0 3 8 (47045584883690) true = box5498_10_gram6_right := by decide +kernel

private def box5498_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram6_left.bind (run row5498Orientation.signs 8 0x723121307285328521737582835271327231538772857583718353828132))).map Grid.toRows)
private def box5498_10_gram7_run0 : Option (Grid 12) := box5498_10_gram7_run0Rows.map Grid.ofRows
private theorem box5498_10_gram7_run0_eq : (box5498_10_gram6_left.bind (run row5498Orientation.signs 8 0x723121307285328521737582835271327231538772857583718353828132)) = box5498_10_gram7_run0 := by decide +kernel

private def box5498_10_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram7_run0.bind (run row5498Orientation.signs 7 0x7231213072853285217375828352))).map Grid.toRows)
private def box5498_10_gram7_run8 : Option (Grid 12) := box5498_10_gram7_run8Rows.map Grid.ofRows
private theorem box5498_10_gram7_run8_eq : (box5498_10_gram7_run0.bind (run row5498Orientation.signs 7 0x7231213072853285217375828352)) = box5498_10_gram7_run8 := by decide +kernel

private theorem box5498_10_gram7_run : box5498_10_gram6_left.bind (run row5498Orientation.signs 15 0x723121307285328521737582835271327231538772857583718353828132) = box5498_10_gram7_run8 :=
  run_from_eq row5498Orientation.signs 8 7 0x723121307285328521737582835271327231538772857583718353828132 box5498_10_gram7_run0_eq (box5498_10_gram7_run8_eq)

def box5498_10_gram7 : Tree 12 := .close 15 0x723121307285328521737582835271327231538772857583718353828132
private theorem box5498_10_gram7_checked : box5498_10_gram7.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box5498_10_gram7_run (by decide +kernel)

private def box5498_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram6_right.bind (run row5498Orientation.signs 3 0x853253875382))).map Grid.toRows)
private def box5498_10_gram8_run0 : Option (Grid 12) := box5498_10_gram8_run0Rows.map Grid.ofRows
private theorem box5498_10_gram8_run0_eq : (box5498_10_gram6_right.bind (run row5498Orientation.signs 3 0x853253875382)) = box5498_10_gram8_run0 := by decide +kernel

private theorem box5498_10_gram8_run : box5498_10_gram6_right.bind (run row5498Orientation.signs 3 0x853253875382) = box5498_10_gram8_run0 :=
  box5498_10_gram8_run0_eq

def box5498_10_gram8 : Tree 12 := .close 3 0x853253875382
private theorem box5498_10_gram8_checked : box5498_10_gram8.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box5498_10_gram8_run (by decide +kernel)

def box5498_10_gram6 : Tree 12 := .split 3 0x536265828652 3 8 (47045584883690) box5498_10_gram7 box5498_10_gram8
private theorem box5498_10_gram6_checked : box5498_10_gram6.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box5498_10_gram6_run box5498_10_gram6_left_eq box5498_10_gram6_right_eq box5498_10_gram7_checked box5498_10_gram8_checked

private def box5498_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram5_right.bind (run row5498Orientation.signs 8 0x42b8b497b28574834381813221303285b58253825362b28565828062))).map Grid.toRows)
private def box5498_10_gram9_run0 : Option (Grid 12) := box5498_10_gram9_run0Rows.map Grid.ofRows
private theorem box5498_10_gram9_run0_eq : (box5498_10_gram5_right.bind (run row5498Orientation.signs 8 0x42b8b497b28574834381813221303285b58253825362b28565828062)) = box5498_10_gram9_run0 := by decide +kernel

private def box5498_10_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram9_run0.bind (run row5498Orientation.signs 6 0x42b8b497b285748343818132))).map Grid.toRows)
private def box5498_10_gram9_run8 : Option (Grid 12) := box5498_10_gram9_run8Rows.map Grid.ofRows
private theorem box5498_10_gram9_run8_eq : (box5498_10_gram9_run0.bind (run row5498Orientation.signs 6 0x42b8b497b285748343818132)) = box5498_10_gram9_run8 := by decide +kernel

private theorem box5498_10_gram9_run : box5498_10_gram5_right.bind (run row5498Orientation.signs 14 0x42b8b497b28574834381813221303285b58253825362b28565828062) = box5498_10_gram9_run8 :=
  run_from_eq row5498Orientation.signs 8 6 0x42b8b497b28574834381813221303285b58253825362b28565828062 box5498_10_gram9_run0_eq (box5498_10_gram9_run8_eq)

private def box5498_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram9_run8 0 0 3 8 (47045584883690) false).map Grid.toRows)
private def box5498_10_gram9_left : Option (Grid 12) := box5498_10_gram9_leftRows.map Grid.ofRows
private theorem box5498_10_gram9_left_eq : splitChild? row5498Orientation.signs box5498_10_gram9_run8 0 0 3 8 (47045584883690) false = box5498_10_gram9_left := by decide +kernel

private def box5498_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram9_run8 0 0 3 8 (47045584883690) true).map Grid.toRows)
private def box5498_10_gram9_right : Option (Grid 12) := box5498_10_gram9_rightRows.map Grid.ofRows
private theorem box5498_10_gram9_right_eq : splitChild? row5498Orientation.signs box5498_10_gram9_run8 0 0 3 8 (47045584883690) true = box5498_10_gram9_right := by decide +kernel

private def box5498_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram9_left.bind (run row5498Orientation.signs 8 0x54212130512050873285758342835183807380324381))).map Grid.toRows)
private def box5498_10_gram10_run0 : Option (Grid 12) := box5498_10_gram10_run0Rows.map Grid.ofRows
private theorem box5498_10_gram10_run0_eq : (box5498_10_gram9_left.bind (run row5498Orientation.signs 8 0x54212130512050873285758342835183807380324381)) = box5498_10_gram10_run0 := by decide +kernel

private def box5498_10_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram10_run0.bind (run row5498Orientation.signs 3 0x542121305120))).map Grid.toRows)
private def box5498_10_gram10_run8 : Option (Grid 12) := box5498_10_gram10_run8Rows.map Grid.ofRows
private theorem box5498_10_gram10_run8_eq : (box5498_10_gram10_run0.bind (run row5498Orientation.signs 3 0x542121305120)) = box5498_10_gram10_run8 := by decide +kernel

private theorem box5498_10_gram10_run : box5498_10_gram9_left.bind (run row5498Orientation.signs 11 0x54212130512050873285758342835183807380324381) = box5498_10_gram10_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0x54212130512050873285758342835183807380324381 box5498_10_gram10_run0_eq (box5498_10_gram10_run8_eq)

def box5498_10_gram10 : Tree 12 := .close 11 0x54212130512050873285758342835183807380324381
private theorem box5498_10_gram10_checked : box5498_10_gram10.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box5498_10_gram10_run (by decide +kernel)

private def box5498_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram9_right.bind (run row5498Orientation.signs 3 0x538775835382))).map Grid.toRows)
private def box5498_10_gram11_run0 : Option (Grid 12) := box5498_10_gram11_run0Rows.map Grid.ofRows
private theorem box5498_10_gram11_run0_eq : (box5498_10_gram9_right.bind (run row5498Orientation.signs 3 0x538775835382)) = box5498_10_gram11_run0 := by decide +kernel

private theorem box5498_10_gram11_run : box5498_10_gram9_right.bind (run row5498Orientation.signs 3 0x538775835382) = box5498_10_gram11_run0 :=
  box5498_10_gram11_run0_eq

def box5498_10_gram11 : Tree 12 := .close 3 0x538775835382
private theorem box5498_10_gram11_checked : box5498_10_gram11.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box5498_10_gram11_run (by decide +kernel)

def box5498_10_gram9 : Tree 12 := .split 14 0x42b8b497b28574834381813221303285b58253825362b28565828062 3 8 (47045584883690) box5498_10_gram10 box5498_10_gram11
private theorem box5498_10_gram9_checked : box5498_10_gram9.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box5498_10_gram9_run box5498_10_gram9_left_eq box5498_10_gram9_right_eq box5498_10_gram10_checked box5498_10_gram11_checked

def box5498_10_gram5 : Tree 12 := .split 6 0x326161302130603232612130 2 8 (-184920933208459) box5498_10_gram6 box5498_10_gram9
private theorem box5498_10_gram5_checked : box5498_10_gram5.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box5498_10_gram5_run box5498_10_gram5_left_eq box5498_10_gram5_right_eq box5498_10_gram6_checked box5498_10_gram9_checked

private def box5498_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram4_right.bind (run row5498Orientation.signs 8 0x21303210603221303210213032102130))).map Grid.toRows)
private def box5498_10_gram12_run0 : Option (Grid 12) := box5498_10_gram12_run0Rows.map Grid.ofRows
private theorem box5498_10_gram12_run0_eq : (box5498_10_gram4_right.bind (run row5498Orientation.signs 8 0x21303210603221303210213032102130)) = box5498_10_gram12_run0 := by decide +kernel

private theorem box5498_10_gram12_run : box5498_10_gram4_right.bind (run row5498Orientation.signs 8 0x21303210603221303210213032102130) = box5498_10_gram12_run0 :=
  box5498_10_gram12_run0_eq

private def box5498_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram12_run0 0 0 2 8 (-184920933208459) false).map Grid.toRows)
private def box5498_10_gram12_left : Option (Grid 12) := box5498_10_gram12_leftRows.map Grid.ofRows
private theorem box5498_10_gram12_left_eq : splitChild? row5498Orientation.signs box5498_10_gram12_run0 0 0 2 8 (-184920933208459) false = box5498_10_gram12_left := by decide +kernel

private def box5498_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram12_run0 0 0 2 8 (-184920933208459) true).map Grid.toRows)
private def box5498_10_gram12_right : Option (Grid 12) := box5498_10_gram12_rightRows.map Grid.ofRows
private theorem box5498_10_gram12_right_eq : splitChild? row5498Orientation.signs box5498_10_gram12_run0 0 0 2 8 (-184920933208459) true = box5498_10_gram12_right := by decide +kernel

private def box5498_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram12_left.bind (run row5498Orientation.signs 8 0xb582b162b285b582b285b582b285b582b285b582536250628132b2856582816280628652))).map Grid.toRows)
private def box5498_10_gram13_run0 : Option (Grid 12) := box5498_10_gram13_run0Rows.map Grid.ofRows
private theorem box5498_10_gram13_run0_eq : (box5498_10_gram12_left.bind (run row5498Orientation.signs 8 0xb582b162b285b582b285b582b285b582b285b582536250628132b2856582816280628652)) = box5498_10_gram13_run0 := by decide +kernel

private def box5498_10_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram13_run0.bind (run row5498Orientation.signs 8 0xb582b162b285b582b285b582b285b582b285b582))).map Grid.toRows)
private def box5498_10_gram13_run8 : Option (Grid 12) := box5498_10_gram13_run8Rows.map Grid.ofRows
private theorem box5498_10_gram13_run8_eq : (box5498_10_gram13_run0.bind (run row5498Orientation.signs 8 0xb582b162b285b582b285b582b285b582b285b582)) = box5498_10_gram13_run8 := by decide +kernel

private def box5498_10_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram13_run8.bind (run row5498Orientation.signs 2 0xb582b162))).map Grid.toRows)
private def box5498_10_gram13_run16 : Option (Grid 12) := box5498_10_gram13_run16Rows.map Grid.ofRows
private theorem box5498_10_gram13_run16_eq : (box5498_10_gram13_run8.bind (run row5498Orientation.signs 2 0xb582b162)) = box5498_10_gram13_run16 := by decide +kernel

private theorem box5498_10_gram13_run : box5498_10_gram12_left.bind (run row5498Orientation.signs 18 0xb582b162b285b582b285b582b285b582b285b582536250628132b2856582816280628652) = box5498_10_gram13_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0xb582b162b285b582b285b582b285b582b285b582536250628132b2856582816280628652 box5498_10_gram13_run0_eq (run_from_eq row5498Orientation.signs 8 2 0xb582b162b285b582b285b582b285b582b285b582 box5498_10_gram13_run8_eq (box5498_10_gram13_run16_eq))

private def box5498_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram13_run16 0 0 3 8 (47045584883690) false).map Grid.toRows)
private def box5498_10_gram13_left : Option (Grid 12) := box5498_10_gram13_leftRows.map Grid.ofRows
private theorem box5498_10_gram13_left_eq : splitChild? row5498Orientation.signs box5498_10_gram13_run16 0 0 3 8 (47045584883690) false = box5498_10_gram13_left := by decide +kernel

private def box5498_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram13_run16 0 0 3 8 (47045584883690) true).map Grid.toRows)
private def box5498_10_gram13_right : Option (Grid 12) := box5498_10_gram13_rightRows.map Grid.ofRows
private theorem box5498_10_gram13_right_eq : splitChild? row5498Orientation.signs box5498_10_gram13_run16 0 0 3 8 (47045584883690) true = box5498_10_gram13_right := by decide +kernel

private def box5498_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram13_left.bind (run row5498Orientation.signs 8 0xb184b4838143b462b162815251426451b251425164314321512064b85087b376b1847683758342835183708380528632438142518630512042b8b497538750877583748351837083817380735382813280324381))).map Grid.toRows)
private def box5498_10_gram14_run0 : Option (Grid 12) := box5498_10_gram14_run0Rows.map Grid.ofRows
private theorem box5498_10_gram14_run0_eq : (box5498_10_gram13_left.bind (run row5498Orientation.signs 8 0xb184b4838143b462b162815251426451b251425164314321512064b85087b376b1847683758342835183708380528632438142518630512042b8b497538750877583748351837083817380735382813280324381)) = box5498_10_gram14_run0 := by decide +kernel

private def box5498_10_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram14_run0.bind (run row5498Orientation.signs 8 0xb184b4838143b462b162815251426451b251425164314321512064b85087b376b1847683758342835183708380528632438142518630512042b8b4975387508775837483))).map Grid.toRows)
private def box5498_10_gram14_run8 : Option (Grid 12) := box5498_10_gram14_run8Rows.map Grid.ofRows
private theorem box5498_10_gram14_run8_eq : (box5498_10_gram14_run0.bind (run row5498Orientation.signs 8 0xb184b4838143b462b162815251426451b251425164314321512064b85087b376b1847683758342835183708380528632438142518630512042b8b4975387508775837483)) = box5498_10_gram14_run8 := by decide +kernel

private def box5498_10_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram14_run8.bind (run row5498Orientation.signs 8 0xb184b4838143b462b162815251426451b251425164314321512064b85087b376b184768375834283518370838052863243814251))).map Grid.toRows)
private def box5498_10_gram14_run16 : Option (Grid 12) := box5498_10_gram14_run16Rows.map Grid.ofRows
private theorem box5498_10_gram14_run16_eq : (box5498_10_gram14_run8.bind (run row5498Orientation.signs 8 0xb184b4838143b462b162815251426451b251425164314321512064b85087b376b184768375834283518370838052863243814251)) = box5498_10_gram14_run16 := by decide +kernel

private def box5498_10_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram14_run16.bind (run row5498Orientation.signs 8 0xb184b4838143b462b162815251426451b251425164314321512064b85087b376b1847683))).map Grid.toRows)
private def box5498_10_gram14_run24 : Option (Grid 12) := box5498_10_gram14_run24Rows.map Grid.ofRows
private theorem box5498_10_gram14_run24_eq : (box5498_10_gram14_run16.bind (run row5498Orientation.signs 8 0xb184b4838143b462b162815251426451b251425164314321512064b85087b376b1847683)) = box5498_10_gram14_run24 := by decide +kernel

private def box5498_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram14_run24.bind (run row5498Orientation.signs 8 0xb184b4838143b462b162815251426451b2514251))).map Grid.toRows)
private def box5498_10_gram14_run32 : Option (Grid 12) := box5498_10_gram14_run32Rows.map Grid.ofRows
private theorem box5498_10_gram14_run32_eq : (box5498_10_gram14_run24.bind (run row5498Orientation.signs 8 0xb184b4838143b462b162815251426451b2514251)) = box5498_10_gram14_run32 := by decide +kernel

private def box5498_10_gram14_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram14_run32.bind (run row5498Orientation.signs 2 0xb184b483))).map Grid.toRows)
private def box5498_10_gram14_run40 : Option (Grid 12) := box5498_10_gram14_run40Rows.map Grid.ofRows
private theorem box5498_10_gram14_run40_eq : (box5498_10_gram14_run32.bind (run row5498Orientation.signs 2 0xb184b483)) = box5498_10_gram14_run40 := by decide +kernel

private theorem box5498_10_gram14_run : box5498_10_gram13_left.bind (run row5498Orientation.signs 42 0xb184b4838143b462b162815251426451b251425164314321512064b85087b376b1847683758342835183708380528632438142518630512042b8b497538750877583748351837083817380735382813280324381) = box5498_10_gram14_run40 :=
  run_from_eq row5498Orientation.signs 8 34 0xb184b4838143b462b162815251426451b251425164314321512064b85087b376b1847683758342835183708380528632438142518630512042b8b497538750877583748351837083817380735382813280324381 box5498_10_gram14_run0_eq (run_from_eq row5498Orientation.signs 8 26 0xb184b4838143b462b162815251426451b251425164314321512064b85087b376b1847683758342835183708380528632438142518630512042b8b4975387508775837483 box5498_10_gram14_run8_eq (run_from_eq row5498Orientation.signs 8 18 0xb184b4838143b462b162815251426451b251425164314321512064b85087b376b184768375834283518370838052863243814251 box5498_10_gram14_run16_eq (run_from_eq row5498Orientation.signs 8 10 0xb184b4838143b462b162815251426451b251425164314321512064b85087b376b1847683 box5498_10_gram14_run24_eq (run_from_eq row5498Orientation.signs 8 2 0xb184b4838143b462b162815251426451b2514251 box5498_10_gram14_run32_eq (box5498_10_gram14_run40_eq)))))

def box5498_10_gram14 : Tree 12 := .close 42 0xb184b4838143b462b162815251426451b251425164314321512064b85087b376b1847683758342835183708380528632438142518630512042b8b497538750877583748351837083817380735382813280324381
private theorem box5498_10_gram14_checked : box5498_10_gram14.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box5498_10_gram14_run (by decide +kernel)

private def box5498_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram13_right.bind (run row5498Orientation.signs 4 0x5387758353875382))).map Grid.toRows)
private def box5498_10_gram15_run0 : Option (Grid 12) := box5498_10_gram15_run0Rows.map Grid.ofRows
private theorem box5498_10_gram15_run0_eq : (box5498_10_gram13_right.bind (run row5498Orientation.signs 4 0x5387758353875382)) = box5498_10_gram15_run0 := by decide +kernel

private theorem box5498_10_gram15_run : box5498_10_gram13_right.bind (run row5498Orientation.signs 4 0x5387758353875382) = box5498_10_gram15_run0 :=
  box5498_10_gram15_run0_eq

private def box5498_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram15_run0 0 0 2 8 (-196386305661617) false).map Grid.toRows)
private def box5498_10_gram15_left : Option (Grid 12) := box5498_10_gram15_leftRows.map Grid.ofRows
private theorem box5498_10_gram15_left_eq : splitChild? row5498Orientation.signs box5498_10_gram15_run0 0 0 2 8 (-196386305661617) false = box5498_10_gram15_left := by decide +kernel

private def box5498_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram15_run0 0 0 2 8 (-196386305661617) true).map Grid.toRows)
private def box5498_10_gram15_right : Option (Grid 12) := box5498_10_gram15_rightRows.map Grid.ofRows
private theorem box5498_10_gram15_right_eq : splitChild? row5498Orientation.signs box5498_10_gram15_run0 0 0 2 8 (-196386305661617) true = box5498_10_gram15_right := by decide +kernel

private def box5498_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram15_left.bind (run row5498Orientation.signs 4 0x8532538775835382))).map Grid.toRows)
private def box5498_10_gram16_run0 : Option (Grid 12) := box5498_10_gram16_run0Rows.map Grid.ofRows
private theorem box5498_10_gram16_run0_eq : (box5498_10_gram15_left.bind (run row5498Orientation.signs 4 0x8532538775835382)) = box5498_10_gram16_run0 := by decide +kernel

private theorem box5498_10_gram16_run : box5498_10_gram15_left.bind (run row5498Orientation.signs 4 0x8532538775835382) = box5498_10_gram16_run0 :=
  box5498_10_gram16_run0_eq

def box5498_10_gram16 : Tree 12 := .close 4 0x8532538775835382
private theorem box5498_10_gram16_checked : box5498_10_gram16.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box5498_10_gram16_run (by decide +kernel)

private def box5498_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram15_right.bind (run row5498Orientation.signs 1 0x8532))).map Grid.toRows)
private def box5498_10_gram17_run0 : Option (Grid 12) := box5498_10_gram17_run0Rows.map Grid.ofRows
private theorem box5498_10_gram17_run0_eq : (box5498_10_gram15_right.bind (run row5498Orientation.signs 1 0x8532)) = box5498_10_gram17_run0 := by decide +kernel

private theorem box5498_10_gram17_run : box5498_10_gram15_right.bind (run row5498Orientation.signs 1 0x8532) = box5498_10_gram17_run0 :=
  box5498_10_gram17_run0_eq

def box5498_10_gram17 : Tree 12 := .close 1 0x8532
private theorem box5498_10_gram17_checked : box5498_10_gram17.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box5498_10_gram17_run (by decide +kernel)

def box5498_10_gram15 : Tree 12 := .split 4 0x5387758353875382 2 8 (-196386305661617) box5498_10_gram16 box5498_10_gram17
private theorem box5498_10_gram15_checked : box5498_10_gram15.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box5498_10_gram15_run box5498_10_gram15_left_eq box5498_10_gram15_right_eq box5498_10_gram16_checked box5498_10_gram17_checked

def box5498_10_gram13 : Tree 12 := .split 18 0xb582b162b285b582b285b582b285b582b285b582536250628132b2856582816280628652 3 8 (47045584883690) box5498_10_gram14 box5498_10_gram15
private theorem box5498_10_gram13_checked : box5498_10_gram13.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box5498_10_gram13_run box5498_10_gram13_left_eq box5498_10_gram13_right_eq box5498_10_gram14_checked box5498_10_gram15_checked

private def box5498_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram12_right.bind (run row5498Orientation.signs 3 0x536265828062))).map Grid.toRows)
private def box5498_10_gram18_run0 : Option (Grid 12) := box5498_10_gram18_run0Rows.map Grid.ofRows
private theorem box5498_10_gram18_run0_eq : (box5498_10_gram12_right.bind (run row5498Orientation.signs 3 0x536265828062)) = box5498_10_gram18_run0 := by decide +kernel

private theorem box5498_10_gram18_run : box5498_10_gram12_right.bind (run row5498Orientation.signs 3 0x536265828062) = box5498_10_gram18_run0 :=
  box5498_10_gram18_run0_eq

private def box5498_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram18_run0 0 0 3 8 (47045584883690) false).map Grid.toRows)
private def box5498_10_gram18_left : Option (Grid 12) := box5498_10_gram18_leftRows.map Grid.ofRows
private theorem box5498_10_gram18_left_eq : splitChild? row5498Orientation.signs box5498_10_gram18_run0 0 0 3 8 (47045584883690) false = box5498_10_gram18_left := by decide +kernel

private def box5498_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram18_run0 0 0 3 8 (47045584883690) true).map Grid.toRows)
private def box5498_10_gram18_right : Option (Grid 12) := box5498_10_gram18_rightRows.map Grid.ofRows
private theorem box5498_10_gram18_right_eq : splitChild? row5498Orientation.signs box5498_10_gram18_run0 0 0 3 8 (47045584883690) true = box5498_10_gram18_right := by decide +kernel

private def box5498_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram18_left.bind (run row5498Orientation.signs 3 0x832080738032))).map Grid.toRows)
private def box5498_10_gram19_run0 : Option (Grid 12) := box5498_10_gram19_run0Rows.map Grid.ofRows
private theorem box5498_10_gram19_run0_eq : (box5498_10_gram18_left.bind (run row5498Orientation.signs 3 0x832080738032)) = box5498_10_gram19_run0 := by decide +kernel

private theorem box5498_10_gram19_run : box5498_10_gram18_left.bind (run row5498Orientation.signs 3 0x832080738032) = box5498_10_gram19_run0 :=
  box5498_10_gram19_run0_eq

def box5498_10_gram19 : Tree 12 := .close 3 0x832080738032
private theorem box5498_10_gram19_checked : box5498_10_gram19.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box5498_10_gram19_run (by decide +kernel)

private def box5498_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram18_right.bind (run row5498Orientation.signs 4 0x8532538775835382))).map Grid.toRows)
private def box5498_10_gram20_run0 : Option (Grid 12) := box5498_10_gram20_run0Rows.map Grid.ofRows
private theorem box5498_10_gram20_run0_eq : (box5498_10_gram18_right.bind (run row5498Orientation.signs 4 0x8532538775835382)) = box5498_10_gram20_run0 := by decide +kernel

private theorem box5498_10_gram20_run : box5498_10_gram18_right.bind (run row5498Orientation.signs 4 0x8532538775835382) = box5498_10_gram20_run0 :=
  box5498_10_gram20_run0_eq

def box5498_10_gram20 : Tree 12 := .close 4 0x8532538775835382
private theorem box5498_10_gram20_checked : box5498_10_gram20.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box5498_10_gram20_run (by decide +kernel)

def box5498_10_gram18 : Tree 12 := .split 3 0x536265828062 3 8 (47045584883690) box5498_10_gram19 box5498_10_gram20
private theorem box5498_10_gram18_checked : box5498_10_gram18.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box5498_10_gram18_run box5498_10_gram18_left_eq box5498_10_gram18_right_eq box5498_10_gram19_checked box5498_10_gram20_checked

def box5498_10_gram12 : Tree 12 := .split 8 0x21303210603221303210213032102130 2 8 (-184920933208459) box5498_10_gram13 box5498_10_gram18
private theorem box5498_10_gram12_checked : box5498_10_gram12.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box5498_10_gram12_run box5498_10_gram12_left_eq box5498_10_gram12_right_eq box5498_10_gram13_checked box5498_10_gram18_checked

def box5498_10_gram4 : Tree 12 := .split 1 0x5387 2 3 (84284520455914) box5498_10_gram5 box5498_10_gram12
private theorem box5498_10_gram4_checked : box5498_10_gram4.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box5498_10_gram4_run box5498_10_gram4_left_eq box5498_10_gram4_right_eq box5498_10_gram5_checked box5498_10_gram12_checked

private def box5498_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram3_right.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_10_gram21_run0 : Option (Grid 12) := box5498_10_gram21_run0Rows.map Grid.ofRows
private theorem box5498_10_gram21_run0_eq : (box5498_10_gram3_right.bind (run row5498Orientation.signs 1 0x5387)) = box5498_10_gram21_run0 := by decide +kernel

private theorem box5498_10_gram21_run : box5498_10_gram3_right.bind (run row5498Orientation.signs 1 0x5387) = box5498_10_gram21_run0 :=
  box5498_10_gram21_run0_eq

private def box5498_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram21_run0 0 0 2 3 (84284520455914) false).map Grid.toRows)
private def box5498_10_gram21_left : Option (Grid 12) := box5498_10_gram21_leftRows.map Grid.ofRows
private theorem box5498_10_gram21_left_eq : splitChild? row5498Orientation.signs box5498_10_gram21_run0 0 0 2 3 (84284520455914) false = box5498_10_gram21_left := by decide +kernel

private def box5498_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram21_run0 0 0 2 3 (84284520455914) true).map Grid.toRows)
private def box5498_10_gram21_right : Option (Grid 12) := box5498_10_gram21_rightRows.map Grid.ofRows
private theorem box5498_10_gram21_right_eq : splitChild? row5498Orientation.signs box5498_10_gram21_run0 0 0 2 3 (84284520455914) true = box5498_10_gram21_right := by decide +kernel

private def box5498_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram21_left.bind (run row5498Orientation.signs 4 0x3261613021306032))).map Grid.toRows)
private def box5498_10_gram22_run0 : Option (Grid 12) := box5498_10_gram22_run0Rows.map Grid.ofRows
private theorem box5498_10_gram22_run0_eq : (box5498_10_gram21_left.bind (run row5498Orientation.signs 4 0x3261613021306032)) = box5498_10_gram22_run0 := by decide +kernel

private theorem box5498_10_gram22_run : box5498_10_gram21_left.bind (run row5498Orientation.signs 4 0x3261613021306032) = box5498_10_gram22_run0 :=
  box5498_10_gram22_run0_eq

private def box5498_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram22_run0 0 0 2 8 (-184920933208459) false).map Grid.toRows)
private def box5498_10_gram22_left : Option (Grid 12) := box5498_10_gram22_leftRows.map Grid.ofRows
private theorem box5498_10_gram22_left_eq : splitChild? row5498Orientation.signs box5498_10_gram22_run0 0 0 2 8 (-184920933208459) false = box5498_10_gram22_left := by decide +kernel

private def box5498_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram22_run0 0 0 2 8 (-184920933208459) true).map Grid.toRows)
private def box5498_10_gram22_right : Option (Grid 12) := box5498_10_gram22_rightRows.map Grid.ofRows
private theorem box5498_10_gram22_right_eq : splitChild? row5498Orientation.signs box5498_10_gram22_run0 0 0 2 8 (-184920933208459) true = box5498_10_gram22_right := by decide +kernel

private def box5498_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram22_left.bind (run row5498Orientation.signs 3 0x536265828652))).map Grid.toRows)
private def box5498_10_gram23_run0 : Option (Grid 12) := box5498_10_gram23_run0Rows.map Grid.ofRows
private theorem box5498_10_gram23_run0_eq : (box5498_10_gram22_left.bind (run row5498Orientation.signs 3 0x536265828652)) = box5498_10_gram23_run0 := by decide +kernel

private theorem box5498_10_gram23_run : box5498_10_gram22_left.bind (run row5498Orientation.signs 3 0x536265828652) = box5498_10_gram23_run0 :=
  box5498_10_gram23_run0_eq

private def box5498_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram23_run0 0 0 3 8 (92325316922571) false).map Grid.toRows)
private def box5498_10_gram23_left : Option (Grid 12) := box5498_10_gram23_leftRows.map Grid.ofRows
private theorem box5498_10_gram23_left_eq : splitChild? row5498Orientation.signs box5498_10_gram23_run0 0 0 3 8 (92325316922571) false = box5498_10_gram23_left := by decide +kernel

private def box5498_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram23_run0 0 0 3 8 (92325316922571) true).map Grid.toRows)
private def box5498_10_gram23_right : Option (Grid 12) := box5498_10_gram23_rightRows.map Grid.ofRows
private theorem box5498_10_gram23_right_eq : splitChild? row5498Orientation.signs box5498_10_gram23_run0 0 0 3 8 (92325316922571) true = box5498_10_gram23_right := by decide +kernel

private def box5498_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram23_left.bind (run row5498Orientation.signs 4 0x8532328553825387))).map Grid.toRows)
private def box5498_10_gram24_run0 : Option (Grid 12) := box5498_10_gram24_run0Rows.map Grid.ofRows
private theorem box5498_10_gram24_run0_eq : (box5498_10_gram23_left.bind (run row5498Orientation.signs 4 0x8532328553825387)) = box5498_10_gram24_run0 := by decide +kernel

private theorem box5498_10_gram24_run : box5498_10_gram23_left.bind (run row5498Orientation.signs 4 0x8532328553825387) = box5498_10_gram24_run0 :=
  box5498_10_gram24_run0_eq

def box5498_10_gram24 : Tree 12 := .close 4 0x8532328553825387
private theorem box5498_10_gram24_checked : box5498_10_gram24.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box5498_10_gram24_run (by decide +kernel)

private def box5498_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram23_right.bind (run row5498Orientation.signs 7 0x538775b8b5825362b28365828632))).map Grid.toRows)
private def box5498_10_gram25_run0 : Option (Grid 12) := box5498_10_gram25_run0Rows.map Grid.ofRows
private theorem box5498_10_gram25_run0_eq : (box5498_10_gram23_right.bind (run row5498Orientation.signs 7 0x538775b8b5825362b28365828632)) = box5498_10_gram25_run0 := by decide +kernel

private theorem box5498_10_gram25_run : box5498_10_gram23_right.bind (run row5498Orientation.signs 7 0x538775b8b5825362b28365828632) = box5498_10_gram25_run0 :=
  box5498_10_gram25_run0_eq

private def box5498_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram25_run0 0 0 2 3 (68870579886036) false).map Grid.toRows)
private def box5498_10_gram25_left : Option (Grid 12) := box5498_10_gram25_leftRows.map Grid.ofRows
private theorem box5498_10_gram25_left_eq : splitChild? row5498Orientation.signs box5498_10_gram25_run0 0 0 2 3 (68870579886036) false = box5498_10_gram25_left := by decide +kernel

private def box5498_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram25_run0 0 0 2 3 (68870579886036) true).map Grid.toRows)
private def box5498_10_gram25_right : Option (Grid 12) := box5498_10_gram25_rightRows.map Grid.ofRows
private theorem box5498_10_gram25_right_eq : splitChild? row5498Orientation.signs box5498_10_gram25_run0 0 0 2 3 (68870579886036) true = box5498_10_gram25_right := by decide +kernel

private def box5498_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram25_left.bind (run row5498Orientation.signs 2 0x32102163))).map Grid.toRows)
private def box5498_10_gram26_run0 : Option (Grid 12) := box5498_10_gram26_run0Rows.map Grid.ofRows
private theorem box5498_10_gram26_run0_eq : (box5498_10_gram25_left.bind (run row5498Orientation.signs 2 0x32102163)) = box5498_10_gram26_run0 := by decide +kernel

private theorem box5498_10_gram26_run : box5498_10_gram25_left.bind (run row5498Orientation.signs 2 0x32102163) = box5498_10_gram26_run0 :=
  box5498_10_gram26_run0_eq

def box5498_10_gram26 : Tree 12 := .close 2 0x32102163
private theorem box5498_10_gram26_checked : box5498_10_gram26.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box5498_10_gram26_run (by decide +kernel)

private def box5498_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram25_right.bind (run row5498Orientation.signs 8 0x605250325320538750636532756050635362506265326032))).map Grid.toRows)
private def box5498_10_gram27_run0 : Option (Grid 12) := box5498_10_gram27_run0Rows.map Grid.ofRows
private theorem box5498_10_gram27_run0_eq : (box5498_10_gram25_right.bind (run row5498Orientation.signs 8 0x605250325320538750636532756050635362506265326032)) = box5498_10_gram27_run0 := by decide +kernel

private def box5498_10_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram27_run0.bind (run row5498Orientation.signs 4 0x6052503253205387))).map Grid.toRows)
private def box5498_10_gram27_run8 : Option (Grid 12) := box5498_10_gram27_run8Rows.map Grid.ofRows
private theorem box5498_10_gram27_run8_eq : (box5498_10_gram27_run0.bind (run row5498Orientation.signs 4 0x6052503253205387)) = box5498_10_gram27_run8 := by decide +kernel

private theorem box5498_10_gram27_run : box5498_10_gram25_right.bind (run row5498Orientation.signs 12 0x605250325320538750636532756050635362506265326032) = box5498_10_gram27_run8 :=
  run_from_eq row5498Orientation.signs 8 4 0x605250325320538750636532756050635362506265326032 box5498_10_gram27_run0_eq (box5498_10_gram27_run8_eq)

def box5498_10_gram27 : Tree 12 := .close 12 0x605250325320538750636532756050635362506265326032
private theorem box5498_10_gram27_checked : box5498_10_gram27.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box5498_10_gram27_run (by decide +kernel)

def box5498_10_gram25 : Tree 12 := .split 7 0x538775b8b5825362b28365828632 2 3 (68870579886036) box5498_10_gram26 box5498_10_gram27
private theorem box5498_10_gram25_checked : box5498_10_gram25.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box5498_10_gram25_run box5498_10_gram25_left_eq box5498_10_gram25_right_eq box5498_10_gram26_checked box5498_10_gram27_checked

def box5498_10_gram23 : Tree 12 := .split 3 0x536265828652 3 8 (92325316922571) box5498_10_gram24 box5498_10_gram25
private theorem box5498_10_gram23_checked : box5498_10_gram23.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box5498_10_gram23_run box5498_10_gram23_left_eq box5498_10_gram23_right_eq box5498_10_gram24_checked box5498_10_gram25_checked

private def box5498_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram22_right.bind (run row5498Orientation.signs 2 0x53626582))).map Grid.toRows)
private def box5498_10_gram28_run0 : Option (Grid 12) := box5498_10_gram28_run0Rows.map Grid.ofRows
private theorem box5498_10_gram28_run0_eq : (box5498_10_gram22_right.bind (run row5498Orientation.signs 2 0x53626582)) = box5498_10_gram28_run0 := by decide +kernel

private theorem box5498_10_gram28_run : box5498_10_gram22_right.bind (run row5498Orientation.signs 2 0x53626582) = box5498_10_gram28_run0 :=
  box5498_10_gram28_run0_eq

private def box5498_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram28_run0 0 0 3 8 (92325316922571) false).map Grid.toRows)
private def box5498_10_gram28_left : Option (Grid 12) := box5498_10_gram28_leftRows.map Grid.ofRows
private theorem box5498_10_gram28_left_eq : splitChild? row5498Orientation.signs box5498_10_gram28_run0 0 0 3 8 (92325316922571) false = box5498_10_gram28_left := by decide +kernel

private def box5498_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram28_run0 0 0 3 8 (92325316922571) true).map Grid.toRows)
private def box5498_10_gram28_right : Option (Grid 12) := box5498_10_gram28_rightRows.map Grid.ofRows
private theorem box5498_10_gram28_right_eq : splitChild? row5498Orientation.signs box5498_10_gram28_run0 0 0 3 8 (92325316922571) true = box5498_10_gram28_right := by decide +kernel

private def box5498_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram28_left.bind (run row5498Orientation.signs 2 0x32855382))).map Grid.toRows)
private def box5498_10_gram29_run0 : Option (Grid 12) := box5498_10_gram29_run0Rows.map Grid.ofRows
private theorem box5498_10_gram29_run0_eq : (box5498_10_gram28_left.bind (run row5498Orientation.signs 2 0x32855382)) = box5498_10_gram29_run0 := by decide +kernel

private theorem box5498_10_gram29_run : box5498_10_gram28_left.bind (run row5498Orientation.signs 2 0x32855382) = box5498_10_gram29_run0 :=
  box5498_10_gram29_run0_eq

def box5498_10_gram29 : Tree 12 := .close 2 0x32855382
private theorem box5498_10_gram29_checked : box5498_10_gram29.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box5498_10_gram29_run (by decide +kernel)

private def box5498_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram28_right.bind (run row5498Orientation.signs 6 0x853232855382536265828632))).map Grid.toRows)
private def box5498_10_gram30_run0 : Option (Grid 12) := box5498_10_gram30_run0Rows.map Grid.ofRows
private theorem box5498_10_gram30_run0_eq : (box5498_10_gram28_right.bind (run row5498Orientation.signs 6 0x853232855382536265828632)) = box5498_10_gram30_run0 := by decide +kernel

private theorem box5498_10_gram30_run : box5498_10_gram28_right.bind (run row5498Orientation.signs 6 0x853232855382536265828632) = box5498_10_gram30_run0 :=
  box5498_10_gram30_run0_eq

def box5498_10_gram30 : Tree 12 := .close 6 0x853232855382536265828632
private theorem box5498_10_gram30_checked : box5498_10_gram30.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box5498_10_gram30_run (by decide +kernel)

def box5498_10_gram28 : Tree 12 := .split 2 0x53626582 3 8 (92325316922571) box5498_10_gram29 box5498_10_gram30
private theorem box5498_10_gram28_checked : box5498_10_gram28.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box5498_10_gram28_run box5498_10_gram28_left_eq box5498_10_gram28_right_eq box5498_10_gram29_checked box5498_10_gram30_checked

def box5498_10_gram22 : Tree 12 := .split 4 0x3261613021306032 2 8 (-184920933208459) box5498_10_gram23 box5498_10_gram28
private theorem box5498_10_gram22_checked : box5498_10_gram22.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box5498_10_gram22_run box5498_10_gram22_left_eq box5498_10_gram22_right_eq box5498_10_gram23_checked box5498_10_gram28_checked

private def box5498_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram21_right.bind (run row5498Orientation.signs 7 0x3210603221303210213032102130))).map Grid.toRows)
private def box5498_10_gram31_run0 : Option (Grid 12) := box5498_10_gram31_run0Rows.map Grid.ofRows
private theorem box5498_10_gram31_run0_eq : (box5498_10_gram21_right.bind (run row5498Orientation.signs 7 0x3210603221303210213032102130)) = box5498_10_gram31_run0 := by decide +kernel

private theorem box5498_10_gram31_run : box5498_10_gram21_right.bind (run row5498Orientation.signs 7 0x3210603221303210213032102130) = box5498_10_gram31_run0 :=
  box5498_10_gram31_run0_eq

private def box5498_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram31_run0 0 0 2 8 (-184920933208459) false).map Grid.toRows)
private def box5498_10_gram31_left : Option (Grid 12) := box5498_10_gram31_leftRows.map Grid.ofRows
private theorem box5498_10_gram31_left_eq : splitChild? row5498Orientation.signs box5498_10_gram31_run0 0 0 2 8 (-184920933208459) false = box5498_10_gram31_left := by decide +kernel

private def box5498_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram31_run0 0 0 2 8 (-184920933208459) true).map Grid.toRows)
private def box5498_10_gram31_right : Option (Grid 12) := box5498_10_gram31_rightRows.map Grid.ofRows
private theorem box5498_10_gram31_right_eq : splitChild? row5498Orientation.signs box5498_10_gram31_run0 0 0 2 8 (-184920933208459) true = box5498_10_gram31_right := by decide +kernel

private def box5498_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram31_left.bind (run row5498Orientation.signs 6 0x75b8b5825362b28365828652))).map Grid.toRows)
private def box5498_10_gram32_run0 : Option (Grid 12) := box5498_10_gram32_run0Rows.map Grid.ofRows
private theorem box5498_10_gram32_run0_eq : (box5498_10_gram31_left.bind (run row5498Orientation.signs 6 0x75b8b5825362b28365828652)) = box5498_10_gram32_run0 := by decide +kernel

private theorem box5498_10_gram32_run : box5498_10_gram31_left.bind (run row5498Orientation.signs 6 0x75b8b5825362b28365828652) = box5498_10_gram32_run0 :=
  box5498_10_gram32_run0_eq

private def box5498_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram32_run0 0 0 3 8 (92325316922571) false).map Grid.toRows)
private def box5498_10_gram32_left : Option (Grid 12) := box5498_10_gram32_leftRows.map Grid.ofRows
private theorem box5498_10_gram32_left_eq : splitChild? row5498Orientation.signs box5498_10_gram32_run0 0 0 3 8 (92325316922571) false = box5498_10_gram32_left := by decide +kernel

private def box5498_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram32_run0 0 0 3 8 (92325316922571) true).map Grid.toRows)
private def box5498_10_gram32_right : Option (Grid 12) := box5498_10_gram32_rightRows.map Grid.ofRows
private theorem box5498_10_gram32_right_eq : splitChild? row5498Orientation.signs box5498_10_gram32_run0 0 0 3 8 (92325316922571) true = box5498_10_gram32_right := by decide +kernel

private def box5498_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram32_left.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_10_gram33_run0 : Option (Grid 12) := box5498_10_gram33_run0Rows.map Grid.ofRows
private theorem box5498_10_gram33_run0_eq : (box5498_10_gram32_left.bind (run row5498Orientation.signs 1 0x5387)) = box5498_10_gram33_run0 := by decide +kernel

private theorem box5498_10_gram33_run : box5498_10_gram32_left.bind (run row5498Orientation.signs 1 0x5387) = box5498_10_gram33_run0 :=
  box5498_10_gram33_run0_eq

private def box5498_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram33_run0 0 0 2 8 (-196386305661617) false).map Grid.toRows)
private def box5498_10_gram33_left : Option (Grid 12) := box5498_10_gram33_leftRows.map Grid.ofRows
private theorem box5498_10_gram33_left_eq : splitChild? row5498Orientation.signs box5498_10_gram33_run0 0 0 2 8 (-196386305661617) false = box5498_10_gram33_left := by decide +kernel

private def box5498_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram33_run0 0 0 2 8 (-196386305661617) true).map Grid.toRows)
private def box5498_10_gram33_right : Option (Grid 12) := box5498_10_gram33_rightRows.map Grid.ofRows
private theorem box5498_10_gram33_right_eq : splitChild? row5498Orientation.signs box5498_10_gram33_run0 0 0 2 8 (-196386305661617) true = box5498_10_gram33_right := by decide +kernel

private def box5498_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram33_left.bind (run row5498Orientation.signs 8 0x21b6b285b184b5747483b453432142b8b3654283b453b58253624381b2836582816286528632))).map Grid.toRows)
private def box5498_10_gram34_run0 : Option (Grid 12) := box5498_10_gram34_run0Rows.map Grid.ofRows
private theorem box5498_10_gram34_run0_eq : (box5498_10_gram33_left.bind (run row5498Orientation.signs 8 0x21b6b285b184b5747483b453432142b8b3654283b453b58253624381b2836582816286528632)) = box5498_10_gram34_run0 := by decide +kernel

private def box5498_10_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram34_run0.bind (run row5498Orientation.signs 8 0x21b6b285b184b5747483b453432142b8b3654283b453))).map Grid.toRows)
private def box5498_10_gram34_run8 : Option (Grid 12) := box5498_10_gram34_run8Rows.map Grid.ofRows
private theorem box5498_10_gram34_run8_eq : (box5498_10_gram34_run0.bind (run row5498Orientation.signs 8 0x21b6b285b184b5747483b453432142b8b3654283b453)) = box5498_10_gram34_run8 := by decide +kernel

private def box5498_10_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram34_run8.bind (run row5498Orientation.signs 3 0x21b6b285b184))).map Grid.toRows)
private def box5498_10_gram34_run16 : Option (Grid 12) := box5498_10_gram34_run16Rows.map Grid.ofRows
private theorem box5498_10_gram34_run16_eq : (box5498_10_gram34_run8.bind (run row5498Orientation.signs 3 0x21b6b285b184)) = box5498_10_gram34_run16 := by decide +kernel

private theorem box5498_10_gram34_run : box5498_10_gram33_left.bind (run row5498Orientation.signs 19 0x21b6b285b184b5747483b453432142b8b3654283b453b58253624381b2836582816286528632) = box5498_10_gram34_run16 :=
  run_from_eq row5498Orientation.signs 8 11 0x21b6b285b184b5747483b453432142b8b3654283b453b58253624381b2836582816286528632 box5498_10_gram34_run0_eq (run_from_eq row5498Orientation.signs 8 3 0x21b6b285b184b5747483b453432142b8b3654283b453 box5498_10_gram34_run8_eq (box5498_10_gram34_run16_eq))

def box5498_10_gram34 : Tree 12 := .close 19 0x21b6b285b184b5747483b453432142b8b3654283b453b58253624381b2836582816286528632
private theorem box5498_10_gram34_checked : box5498_10_gram34.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram33_left = true :=
  Tree.checkToFrom_close_eq box5498_10_gram34_run (by decide +kernel)

private def box5498_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram33_right.bind (run row5498Orientation.signs 8 0x5432432142b85387b2834283b453438175b83285b365b5826582538281628632))).map Grid.toRows)
private def box5498_10_gram35_run0 : Option (Grid 12) := box5498_10_gram35_run0Rows.map Grid.ofRows
private theorem box5498_10_gram35_run0_eq : (box5498_10_gram33_right.bind (run row5498Orientation.signs 8 0x5432432142b85387b2834283b453438175b83285b365b5826582538281628632)) = box5498_10_gram35_run0 := by decide +kernel

private def box5498_10_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram35_run0.bind (run row5498Orientation.signs 8 0x5432432142b85387b2834283b4534381))).map Grid.toRows)
private def box5498_10_gram35_run8 : Option (Grid 12) := box5498_10_gram35_run8Rows.map Grid.ofRows
private theorem box5498_10_gram35_run8_eq : (box5498_10_gram35_run0.bind (run row5498Orientation.signs 8 0x5432432142b85387b2834283b4534381)) = box5498_10_gram35_run8 := by decide +kernel

private theorem box5498_10_gram35_run : box5498_10_gram33_right.bind (run row5498Orientation.signs 16 0x5432432142b85387b2834283b453438175b83285b365b5826582538281628632) = box5498_10_gram35_run8 :=
  run_from_eq row5498Orientation.signs 8 8 0x5432432142b85387b2834283b453438175b83285b365b5826582538281628632 box5498_10_gram35_run0_eq (box5498_10_gram35_run8_eq)

def box5498_10_gram35 : Tree 12 := .close 16 0x5432432142b85387b2834283b453438175b83285b365b5826582538281628632
private theorem box5498_10_gram35_checked : box5498_10_gram35.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram33_right = true :=
  Tree.checkToFrom_close_eq box5498_10_gram35_run (by decide +kernel)

def box5498_10_gram33 : Tree 12 := .split 1 0x5387 2 8 (-196386305661617) box5498_10_gram34 box5498_10_gram35
private theorem box5498_10_gram33_checked : box5498_10_gram33.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram32_left = true :=
  Tree.checkToFrom_split_eq box5498_10_gram33_run box5498_10_gram33_left_eq box5498_10_gram33_right_eq box5498_10_gram34_checked box5498_10_gram35_checked

private def box5498_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram32_right.bind (run row5498Orientation.signs 8 0xb184b453b162815261525132435153205120b36550636532538775b0b5825362b06250624381b283658281628632))).map Grid.toRows)
private def box5498_10_gram36_run0 : Option (Grid 12) := box5498_10_gram36_run0Rows.map Grid.ofRows
private theorem box5498_10_gram36_run0_eq : (box5498_10_gram32_right.bind (run row5498Orientation.signs 8 0xb184b453b162815261525132435153205120b36550636532538775b0b5825362b06250624381b283658281628632)) = box5498_10_gram36_run0 := by decide +kernel

private def box5498_10_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram36_run0.bind (run row5498Orientation.signs 8 0xb184b453b162815261525132435153205120b36550636532538775b0b582))).map Grid.toRows)
private def box5498_10_gram36_run8 : Option (Grid 12) := box5498_10_gram36_run8Rows.map Grid.ofRows
private theorem box5498_10_gram36_run8_eq : (box5498_10_gram36_run0.bind (run row5498Orientation.signs 8 0xb184b453b162815261525132435153205120b36550636532538775b0b582)) = box5498_10_gram36_run8 := by decide +kernel

private def box5498_10_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram36_run8.bind (run row5498Orientation.signs 7 0xb184b453b1628152615251324351))).map Grid.toRows)
private def box5498_10_gram36_run16 : Option (Grid 12) := box5498_10_gram36_run16Rows.map Grid.ofRows
private theorem box5498_10_gram36_run16_eq : (box5498_10_gram36_run8.bind (run row5498Orientation.signs 7 0xb184b453b1628152615251324351)) = box5498_10_gram36_run16 := by decide +kernel

private theorem box5498_10_gram36_run : box5498_10_gram32_right.bind (run row5498Orientation.signs 23 0xb184b453b162815261525132435153205120b36550636532538775b0b5825362b06250624381b283658281628632) = box5498_10_gram36_run16 :=
  run_from_eq row5498Orientation.signs 8 15 0xb184b453b162815261525132435153205120b36550636532538775b0b5825362b06250624381b283658281628632 box5498_10_gram36_run0_eq (run_from_eq row5498Orientation.signs 8 7 0xb184b453b162815261525132435153205120b36550636532538775b0b582 box5498_10_gram36_run8_eq (box5498_10_gram36_run16_eq))

def box5498_10_gram36 : Tree 12 := .close 23 0xb184b453b162815261525132435153205120b36550636532538775b0b5825362b06250624381b283658281628632
private theorem box5498_10_gram36_checked : box5498_10_gram36.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box5498_10_gram36_run (by decide +kernel)

def box5498_10_gram32 : Tree 12 := .split 6 0x75b8b5825362b28365828652 3 8 (92325316922571) box5498_10_gram33 box5498_10_gram36
private theorem box5498_10_gram32_checked : box5498_10_gram32.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box5498_10_gram32_run box5498_10_gram32_left_eq box5498_10_gram32_right_eq box5498_10_gram33_checked box5498_10_gram36_checked

private def box5498_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram31_right.bind (run row5498Orientation.signs 5 0x53628132658281628632))).map Grid.toRows)
private def box5498_10_gram37_run0 : Option (Grid 12) := box5498_10_gram37_run0Rows.map Grid.ofRows
private theorem box5498_10_gram37_run0_eq : (box5498_10_gram31_right.bind (run row5498Orientation.signs 5 0x53628132658281628632)) = box5498_10_gram37_run0 := by decide +kernel

private theorem box5498_10_gram37_run : box5498_10_gram31_right.bind (run row5498Orientation.signs 5 0x53628132658281628632) = box5498_10_gram37_run0 :=
  box5498_10_gram37_run0_eq

private def box5498_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram37_run0 0 0 3 8 (92325316922571) false).map Grid.toRows)
private def box5498_10_gram37_left : Option (Grid 12) := box5498_10_gram37_leftRows.map Grid.ofRows
private theorem box5498_10_gram37_left_eq : splitChild? row5498Orientation.signs box5498_10_gram37_run0 0 0 3 8 (92325316922571) false = box5498_10_gram37_left := by decide +kernel

private def box5498_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram37_run0 0 0 3 8 (92325316922571) true).map Grid.toRows)
private def box5498_10_gram37_right : Option (Grid 12) := box5498_10_gram37_rightRows.map Grid.ofRows
private theorem box5498_10_gram37_right_eq : splitChild? row5498Orientation.signs box5498_10_gram37_run0 0 0 3 8 (92325316922571) true = box5498_10_gram37_right := by decide +kernel

private def box5498_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram37_left.bind (run row5498Orientation.signs 7 0x8532538775435382748343818132))).map Grid.toRows)
private def box5498_10_gram38_run0 : Option (Grid 12) := box5498_10_gram38_run0Rows.map Grid.ofRows
private theorem box5498_10_gram38_run0_eq : (box5498_10_gram37_left.bind (run row5498Orientation.signs 7 0x8532538775435382748343818132)) = box5498_10_gram38_run0 := by decide +kernel

private theorem box5498_10_gram38_run : box5498_10_gram37_left.bind (run row5498Orientation.signs 7 0x8532538775435382748343818132) = box5498_10_gram38_run0 :=
  box5498_10_gram38_run0_eq

def box5498_10_gram38 : Tree 12 := .close 7 0x8532538775435382748343818132
private theorem box5498_10_gram38_checked : box5498_10_gram38.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram37_left = true :=
  Tree.checkToFrom_close_eq box5498_10_gram38_run (by decide +kernel)

private def box5498_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram37_right.bind (run row5498Orientation.signs 8 0x54324321423042b85387754353424321b47042b84031b4707483b06243814031b28381324381))).map Grid.toRows)
private def box5498_10_gram39_run0 : Option (Grid 12) := box5498_10_gram39_run0Rows.map Grid.ofRows
private theorem box5498_10_gram39_run0_eq : (box5498_10_gram37_right.bind (run row5498Orientation.signs 8 0x54324321423042b85387754353424321b47042b84031b4707483b06243814031b28381324381)) = box5498_10_gram39_run0 := by decide +kernel

private def box5498_10_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram39_run0.bind (run row5498Orientation.signs 8 0x54324321423042b85387754353424321b47042b84031))).map Grid.toRows)
private def box5498_10_gram39_run8 : Option (Grid 12) := box5498_10_gram39_run8Rows.map Grid.ofRows
private theorem box5498_10_gram39_run8_eq : (box5498_10_gram39_run0.bind (run row5498Orientation.signs 8 0x54324321423042b85387754353424321b47042b84031)) = box5498_10_gram39_run8 := by decide +kernel

private def box5498_10_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram39_run8.bind (run row5498Orientation.signs 3 0x543243214230))).map Grid.toRows)
private def box5498_10_gram39_run16 : Option (Grid 12) := box5498_10_gram39_run16Rows.map Grid.ofRows
private theorem box5498_10_gram39_run16_eq : (box5498_10_gram39_run8.bind (run row5498Orientation.signs 3 0x543243214230)) = box5498_10_gram39_run16 := by decide +kernel

private theorem box5498_10_gram39_run : box5498_10_gram37_right.bind (run row5498Orientation.signs 19 0x54324321423042b85387754353424321b47042b84031b4707483b06243814031b28381324381) = box5498_10_gram39_run16 :=
  run_from_eq row5498Orientation.signs 8 11 0x54324321423042b85387754353424321b47042b84031b4707483b06243814031b28381324381 box5498_10_gram39_run0_eq (run_from_eq row5498Orientation.signs 8 3 0x54324321423042b85387754353424321b47042b84031 box5498_10_gram39_run8_eq (box5498_10_gram39_run16_eq))

def box5498_10_gram39 : Tree 12 := .close 19 0x54324321423042b85387754353424321b47042b84031b4707483b06243814031b28381324381
private theorem box5498_10_gram39_checked : box5498_10_gram39.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box5498_10_gram39_run (by decide +kernel)

def box5498_10_gram37 : Tree 12 := .split 5 0x53628132658281628632 3 8 (92325316922571) box5498_10_gram38 box5498_10_gram39
private theorem box5498_10_gram37_checked : box5498_10_gram37.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box5498_10_gram37_run box5498_10_gram37_left_eq box5498_10_gram37_right_eq box5498_10_gram38_checked box5498_10_gram39_checked

def box5498_10_gram31 : Tree 12 := .split 7 0x3210603221303210213032102130 2 8 (-184920933208459) box5498_10_gram32 box5498_10_gram37
private theorem box5498_10_gram31_checked : box5498_10_gram31.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box5498_10_gram31_run box5498_10_gram31_left_eq box5498_10_gram31_right_eq box5498_10_gram32_checked box5498_10_gram37_checked

def box5498_10_gram21 : Tree 12 := .split 1 0x5387 2 3 (84284520455914) box5498_10_gram22 box5498_10_gram31
private theorem box5498_10_gram21_checked : box5498_10_gram21.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box5498_10_gram21_run box5498_10_gram21_left_eq box5498_10_gram21_right_eq box5498_10_gram22_checked box5498_10_gram31_checked

def box5498_10_gram3 : Tree 12 := .split 1 0x8652 3 8 (69685450903131) box5498_10_gram4 box5498_10_gram21
private theorem box5498_10_gram3_checked : box5498_10_gram3.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box5498_10_gram3_run box5498_10_gram3_left_eq box5498_10_gram3_right_eq box5498_10_gram4_checked box5498_10_gram21_checked

private theorem box5498_10_gram40_run : box5498_10_gram2_right.bind (run row5498Orientation.signs 0 0x0) = box5498_10_gram2_right :=
  run_from_zero row5498Orientation.signs 0 box5498_10_gram2_right

private def box5498_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram2_right 0 0 3 8 (69685450903131) false).map Grid.toRows)
private def box5498_10_gram40_left : Option (Grid 12) := box5498_10_gram40_leftRows.map Grid.ofRows
private theorem box5498_10_gram40_left_eq : splitChild? row5498Orientation.signs box5498_10_gram2_right 0 0 3 8 (69685450903131) false = box5498_10_gram40_left := by decide +kernel

private def box5498_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram2_right 0 0 3 8 (69685450903131) true).map Grid.toRows)
private def box5498_10_gram40_right : Option (Grid 12) := box5498_10_gram40_rightRows.map Grid.ofRows
private theorem box5498_10_gram40_right_eq : splitChild? row5498Orientation.signs box5498_10_gram2_right 0 0 3 8 (69685450903131) true = box5498_10_gram40_right := by decide +kernel

private def box5498_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram40_left.bind (run row5498Orientation.signs 2 0x53878073))).map Grid.toRows)
private def box5498_10_gram41_run0 : Option (Grid 12) := box5498_10_gram41_run0Rows.map Grid.ofRows
private theorem box5498_10_gram41_run0_eq : (box5498_10_gram40_left.bind (run row5498Orientation.signs 2 0x53878073)) = box5498_10_gram41_run0 := by decide +kernel

private theorem box5498_10_gram41_run : box5498_10_gram40_left.bind (run row5498Orientation.signs 2 0x53878073) = box5498_10_gram41_run0 :=
  box5498_10_gram41_run0_eq

private def box5498_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram41_run0 0 0 2 3 (84284520455914) false).map Grid.toRows)
private def box5498_10_gram41_left : Option (Grid 12) := box5498_10_gram41_leftRows.map Grid.ofRows
private theorem box5498_10_gram41_left_eq : splitChild? row5498Orientation.signs box5498_10_gram41_run0 0 0 2 3 (84284520455914) false = box5498_10_gram41_left := by decide +kernel

private def box5498_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram41_run0 0 0 2 3 (84284520455914) true).map Grid.toRows)
private def box5498_10_gram41_right : Option (Grid 12) := box5498_10_gram41_rightRows.map Grid.ofRows
private theorem box5498_10_gram41_right_eq : splitChild? row5498Orientation.signs box5498_10_gram41_run0 0 0 2 3 (84284520455914) true = box5498_10_gram41_right := by decide +kernel

private def box5498_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram41_left.bind (run row5498Orientation.signs 8 0x5062326172316130213071836582813260323261613021306032))).map Grid.toRows)
private def box5498_10_gram42_run0 : Option (Grid 12) := box5498_10_gram42_run0Rows.map Grid.ofRows
private theorem box5498_10_gram42_run0_eq : (box5498_10_gram41_left.bind (run row5498Orientation.signs 8 0x5062326172316130213071836582813260323261613021306032)) = box5498_10_gram42_run0 := by decide +kernel

private def box5498_10_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram42_run0.bind (run row5498Orientation.signs 5 0x50623261723161302130))).map Grid.toRows)
private def box5498_10_gram42_run8 : Option (Grid 12) := box5498_10_gram42_run8Rows.map Grid.ofRows
private theorem box5498_10_gram42_run8_eq : (box5498_10_gram42_run0.bind (run row5498Orientation.signs 5 0x50623261723161302130)) = box5498_10_gram42_run8 := by decide +kernel

private theorem box5498_10_gram42_run : box5498_10_gram41_left.bind (run row5498Orientation.signs 13 0x5062326172316130213071836582813260323261613021306032) = box5498_10_gram42_run8 :=
  run_from_eq row5498Orientation.signs 8 5 0x5062326172316130213071836582813260323261613021306032 box5498_10_gram42_run0_eq (box5498_10_gram42_run8_eq)

private def box5498_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram42_run8 0 0 2 8 (-139059443395828) false).map Grid.toRows)
private def box5498_10_gram42_left : Option (Grid 12) := box5498_10_gram42_leftRows.map Grid.ofRows
private theorem box5498_10_gram42_left_eq : splitChild? row5498Orientation.signs box5498_10_gram42_run8 0 0 2 8 (-139059443395828) false = box5498_10_gram42_left := by decide +kernel

private def box5498_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram42_run8 0 0 2 8 (-139059443395828) true).map Grid.toRows)
private def box5498_10_gram42_right : Option (Grid 12) := box5498_10_gram42_rightRows.map Grid.ofRows
private theorem box5498_10_gram42_right_eq : splitChild? row5498Orientation.signs box5498_10_gram42_run8 0 0 2 8 (-139059443395828) true = box5498_10_gram42_right := by decide +kernel

private def box5498_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram42_left.bind (run row5498Orientation.signs 5 0x71327285758353825320))).map Grid.toRows)
private def box5498_10_gram43_run0 : Option (Grid 12) := box5498_10_gram43_run0Rows.map Grid.ofRows
private theorem box5498_10_gram43_run0_eq : (box5498_10_gram42_left.bind (run row5498Orientation.signs 5 0x71327285758353825320)) = box5498_10_gram43_run0 := by decide +kernel

private theorem box5498_10_gram43_run : box5498_10_gram42_left.bind (run row5498Orientation.signs 5 0x71327285758353825320) = box5498_10_gram43_run0 :=
  box5498_10_gram43_run0_eq

def box5498_10_gram43 : Tree 12 := .close 5 0x71327285758353825320
private theorem box5498_10_gram43_checked : box5498_10_gram43.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram42_left = true :=
  Tree.checkToFrom_close_eq box5498_10_gram43_run (by decide +kernel)

private def box5498_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram42_right.bind (run row5498Orientation.signs 4 0x7285758353825320))).map Grid.toRows)
private def box5498_10_gram44_run0 : Option (Grid 12) := box5498_10_gram44_run0Rows.map Grid.ofRows
private theorem box5498_10_gram44_run0_eq : (box5498_10_gram42_right.bind (run row5498Orientation.signs 4 0x7285758353825320)) = box5498_10_gram44_run0 := by decide +kernel

private theorem box5498_10_gram44_run : box5498_10_gram42_right.bind (run row5498Orientation.signs 4 0x7285758353825320) = box5498_10_gram44_run0 :=
  box5498_10_gram44_run0_eq

def box5498_10_gram44 : Tree 12 := .close 4 0x7285758353825320
private theorem box5498_10_gram44_checked : box5498_10_gram44.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram42_right = true :=
  Tree.checkToFrom_close_eq box5498_10_gram44_run (by decide +kernel)

def box5498_10_gram42 : Tree 12 := .split 13 0x5062326172316130213071836582813260323261613021306032 2 8 (-139059443395828) box5498_10_gram43 box5498_10_gram44
private theorem box5498_10_gram42_checked : box5498_10_gram42.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram41_left = true :=
  Tree.checkToFrom_split_eq box5498_10_gram42_run box5498_10_gram42_left_eq box5498_10_gram42_right_eq box5498_10_gram43_checked box5498_10_gram44_checked

private def box5498_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram41_right.bind (run row5498Orientation.signs 8 0x42b8b4977483803243818230321080328021813221303210213032102130))).map Grid.toRows)
private def box5498_10_gram45_run0 : Option (Grid 12) := box5498_10_gram45_run0Rows.map Grid.ofRows
private theorem box5498_10_gram45_run0_eq : (box5498_10_gram41_right.bind (run row5498Orientation.signs 8 0x42b8b4977483803243818230321080328021813221303210213032102130)) = box5498_10_gram45_run0 := by decide +kernel

private def box5498_10_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram45_run0.bind (run row5498Orientation.signs 7 0x42b8b49774838032438182303210))).map Grid.toRows)
private def box5498_10_gram45_run8 : Option (Grid 12) := box5498_10_gram45_run8Rows.map Grid.ofRows
private theorem box5498_10_gram45_run8_eq : (box5498_10_gram45_run0.bind (run row5498Orientation.signs 7 0x42b8b49774838032438182303210)) = box5498_10_gram45_run8 := by decide +kernel

private theorem box5498_10_gram45_run : box5498_10_gram41_right.bind (run row5498Orientation.signs 15 0x42b8b4977483803243818230321080328021813221303210213032102130) = box5498_10_gram45_run8 :=
  run_from_eq row5498Orientation.signs 8 7 0x42b8b4977483803243818230321080328021813221303210213032102130 box5498_10_gram45_run0_eq (box5498_10_gram45_run8_eq)

private def box5498_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram45_run8 0 0 3 8 (47045584883690) false).map Grid.toRows)
private def box5498_10_gram45_left : Option (Grid 12) := box5498_10_gram45_leftRows.map Grid.ofRows
private theorem box5498_10_gram45_left_eq : splitChild? row5498Orientation.signs box5498_10_gram45_run8 0 0 3 8 (47045584883690) false = box5498_10_gram45_left := by decide +kernel

private def box5498_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram45_run8 0 0 3 8 (47045584883690) true).map Grid.toRows)
private def box5498_10_gram45_right : Option (Grid 12) := box5498_10_gram45_rightRows.map Grid.ofRows
private theorem box5498_10_gram45_right_eq : splitChild? row5498Orientation.signs box5498_10_gram45_run8 0 0 3 8 (47045584883690) true = box5498_10_gram45_right := by decide +kernel

private def box5498_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram45_left.bind (run row5498Orientation.signs 2 0x80738032))).map Grid.toRows)
private def box5498_10_gram46_run0 : Option (Grid 12) := box5498_10_gram46_run0Rows.map Grid.ofRows
private theorem box5498_10_gram46_run0_eq : (box5498_10_gram45_left.bind (run row5498Orientation.signs 2 0x80738032)) = box5498_10_gram46_run0 := by decide +kernel

private theorem box5498_10_gram46_run : box5498_10_gram45_left.bind (run row5498Orientation.signs 2 0x80738032) = box5498_10_gram46_run0 :=
  box5498_10_gram46_run0_eq

def box5498_10_gram46 : Tree 12 := .close 2 0x80738032
private theorem box5498_10_gram46_checked : box5498_10_gram46.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram45_left = true :=
  Tree.checkToFrom_close_eq box5498_10_gram46_run (by decide +kernel)

private def box5498_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram45_right.bind (run row5498Orientation.signs 8 0x713232417231728575a4748342837183438182308130))).map Grid.toRows)
private def box5498_10_gram47_run0 : Option (Grid 12) := box5498_10_gram47_run0Rows.map Grid.ofRows
private theorem box5498_10_gram47_run0_eq : (box5498_10_gram45_right.bind (run row5498Orientation.signs 8 0x713232417231728575a4748342837183438182308130)) = box5498_10_gram47_run0 := by decide +kernel

private def box5498_10_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram47_run0.bind (run row5498Orientation.signs 3 0x713232417231))).map Grid.toRows)
private def box5498_10_gram47_run8 : Option (Grid 12) := box5498_10_gram47_run8Rows.map Grid.ofRows
private theorem box5498_10_gram47_run8_eq : (box5498_10_gram47_run0.bind (run row5498Orientation.signs 3 0x713232417231)) = box5498_10_gram47_run8 := by decide +kernel

private theorem box5498_10_gram47_run : box5498_10_gram45_right.bind (run row5498Orientation.signs 11 0x713232417231728575a4748342837183438182308130) = box5498_10_gram47_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0x713232417231728575a4748342837183438182308130 box5498_10_gram47_run0_eq (box5498_10_gram47_run8_eq)

def box5498_10_gram47 : Tree 12 := .close 11 0x713232417231728575a4748342837183438182308130
private theorem box5498_10_gram47_checked : box5498_10_gram47.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram45_right = true :=
  Tree.checkToFrom_close_eq box5498_10_gram47_run (by decide +kernel)

def box5498_10_gram45 : Tree 12 := .split 15 0x42b8b4977483803243818230321080328021813221303210213032102130 3 8 (47045584883690) box5498_10_gram46 box5498_10_gram47
private theorem box5498_10_gram45_checked : box5498_10_gram45.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram41_right = true :=
  Tree.checkToFrom_split_eq box5498_10_gram45_run box5498_10_gram45_left_eq box5498_10_gram45_right_eq box5498_10_gram46_checked box5498_10_gram47_checked

def box5498_10_gram41 : Tree 12 := .split 2 0x53878073 2 3 (84284520455914) box5498_10_gram42 box5498_10_gram45
private theorem box5498_10_gram41_checked : box5498_10_gram41.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram40_left = true :=
  Tree.checkToFrom_split_eq box5498_10_gram41_run box5498_10_gram41_left_eq box5498_10_gram41_right_eq box5498_10_gram42_checked box5498_10_gram45_checked

private def box5498_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram40_right.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_10_gram48_run0 : Option (Grid 12) := box5498_10_gram48_run0Rows.map Grid.ofRows
private theorem box5498_10_gram48_run0_eq : (box5498_10_gram40_right.bind (run row5498Orientation.signs 1 0x5387)) = box5498_10_gram48_run0 := by decide +kernel

private theorem box5498_10_gram48_run : box5498_10_gram40_right.bind (run row5498Orientation.signs 1 0x5387) = box5498_10_gram48_run0 :=
  box5498_10_gram48_run0_eq

private def box5498_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram48_run0 0 0 2 3 (84284520455914) false).map Grid.toRows)
private def box5498_10_gram48_left : Option (Grid 12) := box5498_10_gram48_leftRows.map Grid.ofRows
private theorem box5498_10_gram48_left_eq : splitChild? row5498Orientation.signs box5498_10_gram48_run0 0 0 2 3 (84284520455914) false = box5498_10_gram48_left := by decide +kernel

private def box5498_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram48_run0 0 0 2 3 (84284520455914) true).map Grid.toRows)
private def box5498_10_gram48_right : Option (Grid 12) := box5498_10_gram48_rightRows.map Grid.ofRows
private theorem box5498_10_gram48_right_eq : splitChild? row5498Orientation.signs box5498_10_gram48_run0 0 0 2 3 (84284520455914) true = box5498_10_gram48_right := by decide +kernel

private theorem box5498_10_gram49_run : box5498_10_gram48_left.bind (run row5498Orientation.signs 0 0x0) = box5498_10_gram48_left :=
  run_from_zero row5498Orientation.signs 0 box5498_10_gram48_left

private def box5498_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram48_left 0 0 2 8 (-139059443395828) false).map Grid.toRows)
private def box5498_10_gram49_left : Option (Grid 12) := box5498_10_gram49_leftRows.map Grid.ofRows
private theorem box5498_10_gram49_left_eq : splitChild? row5498Orientation.signs box5498_10_gram48_left 0 0 2 8 (-139059443395828) false = box5498_10_gram49_left := by decide +kernel

private def box5498_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram48_left 0 0 2 8 (-139059443395828) true).map Grid.toRows)
private def box5498_10_gram49_right : Option (Grid 12) := box5498_10_gram49_rightRows.map Grid.ofRows
private theorem box5498_10_gram49_right_eq : splitChild? row5498Orientation.signs box5498_10_gram48_left 0 0 2 8 (-139059443395828) true = box5498_10_gram49_right := by decide +kernel

private def box5498_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram49_left.bind (run row5498Orientation.signs 5 0x32855382536265828632))).map Grid.toRows)
private def box5498_10_gram50_run0 : Option (Grid 12) := box5498_10_gram50_run0Rows.map Grid.ofRows
private theorem box5498_10_gram50_run0_eq : (box5498_10_gram49_left.bind (run row5498Orientation.signs 5 0x32855382536265828632)) = box5498_10_gram50_run0 := by decide +kernel

private theorem box5498_10_gram50_run : box5498_10_gram49_left.bind (run row5498Orientation.signs 5 0x32855382536265828632) = box5498_10_gram50_run0 :=
  box5498_10_gram50_run0_eq

def box5498_10_gram50 : Tree 12 := .close 5 0x32855382536265828632
private theorem box5498_10_gram50_checked : box5498_10_gram50.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram49_left = true :=
  Tree.checkToFrom_close_eq box5498_10_gram50_run (by decide +kernel)

private def box5498_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram49_right.bind (run row5498Orientation.signs 5 0x82535382536265828632))).map Grid.toRows)
private def box5498_10_gram51_run0 : Option (Grid 12) := box5498_10_gram51_run0Rows.map Grid.ofRows
private theorem box5498_10_gram51_run0_eq : (box5498_10_gram49_right.bind (run row5498Orientation.signs 5 0x82535382536265828632)) = box5498_10_gram51_run0 := by decide +kernel

private theorem box5498_10_gram51_run : box5498_10_gram49_right.bind (run row5498Orientation.signs 5 0x82535382536265828632) = box5498_10_gram51_run0 :=
  box5498_10_gram51_run0_eq

def box5498_10_gram51 : Tree 12 := .close 5 0x82535382536265828632
private theorem box5498_10_gram51_checked : box5498_10_gram51.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram49_right = true :=
  Tree.checkToFrom_close_eq box5498_10_gram51_run (by decide +kernel)

def box5498_10_gram49 : Tree 12 := .split 0 0x0 2 8 (-139059443395828) box5498_10_gram50 box5498_10_gram51
private theorem box5498_10_gram49_checked : box5498_10_gram49.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram48_left = true :=
  Tree.checkToFrom_split_eq box5498_10_gram49_run box5498_10_gram49_left_eq box5498_10_gram49_right_eq box5498_10_gram50_checked box5498_10_gram51_checked

private def box5498_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram48_right.bind (run row5498Orientation.signs 8 0x32107483403121303210506260324381658280628632813221303210803121303210813260322130321081622130))).map Grid.toRows)
private def box5498_10_gram52_run0 : Option (Grid 12) := box5498_10_gram52_run0Rows.map Grid.ofRows
private theorem box5498_10_gram52_run0_eq : (box5498_10_gram48_right.bind (run row5498Orientation.signs 8 0x32107483403121303210506260324381658280628632813221303210803121303210813260322130321081622130)) = box5498_10_gram52_run0 := by decide +kernel

private def box5498_10_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram52_run0.bind (run row5498Orientation.signs 8 0x321074834031213032105062603243816582806286328132213032108031))).map Grid.toRows)
private def box5498_10_gram52_run8 : Option (Grid 12) := box5498_10_gram52_run8Rows.map Grid.ofRows
private theorem box5498_10_gram52_run8_eq : (box5498_10_gram52_run0.bind (run row5498Orientation.signs 8 0x321074834031213032105062603243816582806286328132213032108031)) = box5498_10_gram52_run8 := by decide +kernel

private def box5498_10_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram52_run8.bind (run row5498Orientation.signs 7 0x3210748340312130321050626032))).map Grid.toRows)
private def box5498_10_gram52_run16 : Option (Grid 12) := box5498_10_gram52_run16Rows.map Grid.ofRows
private theorem box5498_10_gram52_run16_eq : (box5498_10_gram52_run8.bind (run row5498Orientation.signs 7 0x3210748340312130321050626032)) = box5498_10_gram52_run16 := by decide +kernel

private theorem box5498_10_gram52_run : box5498_10_gram48_right.bind (run row5498Orientation.signs 23 0x32107483403121303210506260324381658280628632813221303210803121303210813260322130321081622130) = box5498_10_gram52_run16 :=
  run_from_eq row5498Orientation.signs 8 15 0x32107483403121303210506260324381658280628632813221303210803121303210813260322130321081622130 box5498_10_gram52_run0_eq (run_from_eq row5498Orientation.signs 8 7 0x321074834031213032105062603243816582806286328132213032108031 box5498_10_gram52_run8_eq (box5498_10_gram52_run16_eq))

private def box5498_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram52_run16 0 0 2 8 (-139059443395828) false).map Grid.toRows)
private def box5498_10_gram52_left : Option (Grid 12) := box5498_10_gram52_leftRows.map Grid.ofRows
private theorem box5498_10_gram52_left_eq : splitChild? row5498Orientation.signs box5498_10_gram52_run16 0 0 2 8 (-139059443395828) false = box5498_10_gram52_left := by decide +kernel

private def box5498_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram52_run16 0 0 2 8 (-139059443395828) true).map Grid.toRows)
private def box5498_10_gram52_right : Option (Grid 12) := box5498_10_gram52_rightRows.map Grid.ofRows
private theorem box5498_10_gram52_right_eq : splitChild? row5498Orientation.signs box5498_10_gram52_run16 0 0 2 8 (-139059443395828) true = box5498_10_gram52_right := by decide +kernel

private def box5498_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram52_left.bind (run row5498Orientation.signs 8 0x713272312130321072853285718375435382816286326132432174804230213032857483538253624381803142b85387b285658281628632803275404210))).map Grid.toRows)
private def box5498_10_gram53_run0 : Option (Grid 12) := box5498_10_gram53_run0Rows.map Grid.ofRows
private theorem box5498_10_gram53_run0_eq : (box5498_10_gram52_left.bind (run row5498Orientation.signs 8 0x713272312130321072853285718375435382816286326132432174804230213032857483538253624381803142b85387b285658281628632803275404210)) = box5498_10_gram53_run0 := by decide +kernel

private def box5498_10_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram53_run0.bind (run row5498Orientation.signs 8 0x713272312130321072853285718375435382816286326132432174804230213032857483538253624381803142b8))).map Grid.toRows)
private def box5498_10_gram53_run8 : Option (Grid 12) := box5498_10_gram53_run8Rows.map Grid.ofRows
private theorem box5498_10_gram53_run8_eq : (box5498_10_gram53_run0.bind (run row5498Orientation.signs 8 0x713272312130321072853285718375435382816286326132432174804230213032857483538253624381803142b8)) = box5498_10_gram53_run8 := by decide +kernel

private def box5498_10_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram53_run8.bind (run row5498Orientation.signs 8 0x713272312130321072853285718375435382816286326132432174804230))).map Grid.toRows)
private def box5498_10_gram53_run16 : Option (Grid 12) := box5498_10_gram53_run16Rows.map Grid.ofRows
private theorem box5498_10_gram53_run16_eq : (box5498_10_gram53_run8.bind (run row5498Orientation.signs 8 0x713272312130321072853285718375435382816286326132432174804230)) = box5498_10_gram53_run16 := by decide +kernel

private def box5498_10_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram53_run16.bind (run row5498Orientation.signs 7 0x7132723121303210728532857183))).map Grid.toRows)
private def box5498_10_gram53_run24 : Option (Grid 12) := box5498_10_gram53_run24Rows.map Grid.ofRows
private theorem box5498_10_gram53_run24_eq : (box5498_10_gram53_run16.bind (run row5498Orientation.signs 7 0x7132723121303210728532857183)) = box5498_10_gram53_run24 := by decide +kernel

private theorem box5498_10_gram53_run : box5498_10_gram52_left.bind (run row5498Orientation.signs 31 0x713272312130321072853285718375435382816286326132432174804230213032857483538253624381803142b85387b285658281628632803275404210) = box5498_10_gram53_run24 :=
  run_from_eq row5498Orientation.signs 8 23 0x713272312130321072853285718375435382816286326132432174804230213032857483538253624381803142b85387b285658281628632803275404210 box5498_10_gram53_run0_eq (run_from_eq row5498Orientation.signs 8 15 0x713272312130321072853285718375435382816286326132432174804230213032857483538253624381803142b8 box5498_10_gram53_run8_eq (run_from_eq row5498Orientation.signs 8 7 0x713272312130321072853285718375435382816286326132432174804230 box5498_10_gram53_run16_eq (box5498_10_gram53_run24_eq)))

def box5498_10_gram53 : Tree 12 := .close 31 0x713272312130321072853285718375435382816286326132432174804230213032857483538253624381803142b85387b285658281628632803275404210
private theorem box5498_10_gram53_checked : box5498_10_gram53.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram52_left = true :=
  Tree.checkToFrom_close_eq box5498_10_gram53_run (by decide +kernel)

private def box5498_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram52_right.bind (run row5498Orientation.signs 8 0x8043438280323281403183214321423042b84083813280324210))).map Grid.toRows)
private def box5498_10_gram54_run0 : Option (Grid 12) := box5498_10_gram54_run0Rows.map Grid.ofRows
private theorem box5498_10_gram54_run0_eq : (box5498_10_gram52_right.bind (run row5498Orientation.signs 8 0x8043438280323281403183214321423042b84083813280324210)) = box5498_10_gram54_run0 := by decide +kernel

private def box5498_10_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram54_run0.bind (run row5498Orientation.signs 5 0x80434382803232814031))).map Grid.toRows)
private def box5498_10_gram54_run8 : Option (Grid 12) := box5498_10_gram54_run8Rows.map Grid.ofRows
private theorem box5498_10_gram54_run8_eq : (box5498_10_gram54_run0.bind (run row5498Orientation.signs 5 0x80434382803232814031)) = box5498_10_gram54_run8 := by decide +kernel

private theorem box5498_10_gram54_run : box5498_10_gram52_right.bind (run row5498Orientation.signs 13 0x8043438280323281403183214321423042b84083813280324210) = box5498_10_gram54_run8 :=
  run_from_eq row5498Orientation.signs 8 5 0x8043438280323281403183214321423042b84083813280324210 box5498_10_gram54_run0_eq (box5498_10_gram54_run8_eq)

def box5498_10_gram54 : Tree 12 := .close 13 0x8043438280323281403183214321423042b84083813280324210
private theorem box5498_10_gram54_checked : box5498_10_gram54.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram52_right = true :=
  Tree.checkToFrom_close_eq box5498_10_gram54_run (by decide +kernel)

def box5498_10_gram52 : Tree 12 := .split 23 0x32107483403121303210506260324381658280628632813221303210803121303210813260322130321081622130 2 8 (-139059443395828) box5498_10_gram53 box5498_10_gram54
private theorem box5498_10_gram52_checked : box5498_10_gram52.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram48_right = true :=
  Tree.checkToFrom_split_eq box5498_10_gram52_run box5498_10_gram52_left_eq box5498_10_gram52_right_eq box5498_10_gram53_checked box5498_10_gram54_checked

def box5498_10_gram48 : Tree 12 := .split 1 0x5387 2 3 (84284520455914) box5498_10_gram49 box5498_10_gram52
private theorem box5498_10_gram48_checked : box5498_10_gram48.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram40_right = true :=
  Tree.checkToFrom_split_eq box5498_10_gram48_run box5498_10_gram48_left_eq box5498_10_gram48_right_eq box5498_10_gram49_checked box5498_10_gram52_checked

def box5498_10_gram40 : Tree 12 := .split 0 0x0 3 8 (69685450903131) box5498_10_gram41 box5498_10_gram48
private theorem box5498_10_gram40_checked : box5498_10_gram40.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box5498_10_gram40_run box5498_10_gram40_left_eq box5498_10_gram40_right_eq box5498_10_gram41_checked box5498_10_gram48_checked

def box5498_10_gram2 : Tree 12 := .split 0 0x0 2 8 (-161990188302143) box5498_10_gram3 box5498_10_gram40
theorem box5498_10_gram2_checked : box5498_10_gram2.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box5498_10_gram2_run box5498_10_gram2_left_eq box5498_10_gram2_right_eq box5498_10_gram3_checked box5498_10_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
