module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5498 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5498_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5498Pattern row5498Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box5498_1_start : Option (Grid 12) := box5498_1_startRows.map Grid.ofRows
private theorem box5498_1_start_eq : (some (angleStart row5498Pattern row5498Cuts (204157319045446, 204526754952379))) = box5498_1_start := by decide +kernel

private def box5498_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_start.bind (run row5498Orientation.signs 8 0x21303210b163716332612130321076b3326121303210b3763261213075a476b3326140312130))).map Grid.toRows)
private def box5498_1_gram0_run0 : Option (Grid 12) := box5498_1_gram0_run0Rows.map Grid.ofRows
private theorem box5498_1_gram0_run0_eq : (box5498_1_start.bind (run row5498Orientation.signs 8 0x21303210b163716332612130321076b3326121303210b3763261213075a476b3326140312130)) = box5498_1_gram0_run0 := by decide +kernel

private def box5498_1_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram0_run0.bind (run row5498Orientation.signs 8 0x21303210b163716332612130321076b3326121303210))).map Grid.toRows)
private def box5498_1_gram0_run8 : Option (Grid 12) := box5498_1_gram0_run8Rows.map Grid.ofRows
private theorem box5498_1_gram0_run8_eq : (box5498_1_gram0_run0.bind (run row5498Orientation.signs 8 0x21303210b163716332612130321076b3326121303210)) = box5498_1_gram0_run8 := by decide +kernel

private def box5498_1_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram0_run8.bind (run row5498Orientation.signs 3 0x21303210b163))).map Grid.toRows)
private def box5498_1_gram0_run16 : Option (Grid 12) := box5498_1_gram0_run16Rows.map Grid.ofRows
private theorem box5498_1_gram0_run16_eq : (box5498_1_gram0_run8.bind (run row5498Orientation.signs 3 0x21303210b163)) = box5498_1_gram0_run16 := by decide +kernel

private theorem box5498_1_gram0_run : box5498_1_start.bind (run row5498Orientation.signs 19 0x21303210b163716332612130321076b3326121303210b3763261213075a476b3326140312130) = box5498_1_gram0_run16 :=
  run_from_eq row5498Orientation.signs 8 11 0x21303210b163716332612130321076b3326121303210b3763261213075a476b3326140312130 box5498_1_gram0_run0_eq (run_from_eq row5498Orientation.signs 8 3 0x21303210b163716332612130321076b3326121303210 box5498_1_gram0_run8_eq (box5498_1_gram0_run16_eq))

private def box5498_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram0_run16 0 0 2 8 (-109603744591010) false).map Grid.toRows)
private def box5498_1_gram0_left : Option (Grid 12) := box5498_1_gram0_leftRows.map Grid.ofRows
private theorem box5498_1_gram0_left_eq : splitChild? row5498Orientation.signs box5498_1_gram0_run16 0 0 2 8 (-109603744591010) false = box5498_1_gram0_left := by decide +kernel

private def box5498_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram0_run16 0 0 2 8 (-109603744591010) true).map Grid.toRows)
private def box5498_1_gram0_right : Option (Grid 12) := box5498_1_gram0_rightRows.map Grid.ofRows
private theorem box5498_1_gram0_right_eq : splitChild? row5498Orientation.signs box5498_1_gram0_run16 0 0 2 8 (-109603744591010) true = box5498_1_gram0_right := by decide +kernel

private def box5498_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram0_left.bind (run row5498Orientation.signs 3 0x726350626032))).map Grid.toRows)
private def box5498_1_gram1_run0 : Option (Grid 12) := box5498_1_gram1_run0Rows.map Grid.ofRows
private theorem box5498_1_gram1_run0_eq : (box5498_1_gram0_left.bind (run row5498Orientation.signs 3 0x726350626032)) = box5498_1_gram1_run0 := by decide +kernel

private theorem box5498_1_gram1_run : box5498_1_gram0_left.bind (run row5498Orientation.signs 3 0x726350626032) = box5498_1_gram1_run0 :=
  box5498_1_gram1_run0_eq

private def box5498_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram1_run0 0 0 3 8 (109603744591009) false).map Grid.toRows)
private def box5498_1_gram1_left : Option (Grid 12) := box5498_1_gram1_leftRows.map Grid.ofRows
private theorem box5498_1_gram1_left_eq : splitChild? row5498Orientation.signs box5498_1_gram1_run0 0 0 3 8 (109603744591009) false = box5498_1_gram1_left := by decide +kernel

private def box5498_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram1_run0 0 0 3 8 (109603744591009) true).map Grid.toRows)
private def box5498_1_gram1_right : Option (Grid 12) := box5498_1_gram1_rightRows.map Grid.ofRows
private theorem box5498_1_gram1_right_eq : splitChild? row5498Orientation.signs box5498_1_gram1_run0 0 0 3 8 (109603744591009) true = box5498_1_gram1_right := by decide +kernel

private theorem box5498_1_gram2_run : box5498_1_gram1_left.bind (run row5498Orientation.signs 0 0x0) = box5498_1_gram1_left :=
  run_from_zero row5498Orientation.signs 0 box5498_1_gram1_left

private def box5498_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram1_left 0 0 2 8 (-157065249771695) false).map Grid.toRows)
private def box5498_1_gram2_left : Option (Grid 12) := box5498_1_gram2_leftRows.map Grid.ofRows
private theorem box5498_1_gram2_left_eq : splitChild? row5498Orientation.signs box5498_1_gram1_left 0 0 2 8 (-157065249771695) false = box5498_1_gram2_left := by decide +kernel

private def box5498_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram1_left 0 0 2 8 (-157065249771695) true).map Grid.toRows)
private def box5498_1_gram2_right : Option (Grid 12) := box5498_1_gram2_rightRows.map Grid.ofRows
private theorem box5498_1_gram2_right_eq : splitChild? row5498Orientation.signs box5498_1_gram1_left 0 0 2 8 (-157065249771695) true = box5498_1_gram2_right := by decide +kernel

private def box5498_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram2_left.bind (run row5498Orientation.signs 3 0xb28565828652))).map Grid.toRows)
private def box5498_1_gram3_run0 : Option (Grid 12) := box5498_1_gram3_run0Rows.map Grid.ofRows
private theorem box5498_1_gram3_run0_eq : (box5498_1_gram2_left.bind (run row5498Orientation.signs 3 0xb28565828652)) = box5498_1_gram3_run0 := by decide +kernel

private theorem box5498_1_gram3_run : box5498_1_gram2_left.bind (run row5498Orientation.signs 3 0xb28565828652) = box5498_1_gram3_run0 :=
  box5498_1_gram3_run0_eq

private def box5498_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram3_run0 0 0 3 8 (62142239410324) false).map Grid.toRows)
private def box5498_1_gram3_left : Option (Grid 12) := box5498_1_gram3_leftRows.map Grid.ofRows
private theorem box5498_1_gram3_left_eq : splitChild? row5498Orientation.signs box5498_1_gram3_run0 0 0 3 8 (62142239410324) false = box5498_1_gram3_left := by decide +kernel

private def box5498_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram3_run0 0 0 3 8 (62142239410324) true).map Grid.toRows)
private def box5498_1_gram3_right : Option (Grid 12) := box5498_1_gram3_rightRows.map Grid.ofRows
private theorem box5498_1_gram3_right_eq : splitChild? row5498Orientation.signs box5498_1_gram3_run0 0 0 3 8 (62142239410324) true = box5498_1_gram3_right := by decide +kernel

private def box5498_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram3_left.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_1_gram4_run0 : Option (Grid 12) := box5498_1_gram4_run0Rows.map Grid.ofRows
private theorem box5498_1_gram4_run0_eq : (box5498_1_gram3_left.bind (run row5498Orientation.signs 1 0x5387)) = box5498_1_gram4_run0 := by decide +kernel

private theorem box5498_1_gram4_run : box5498_1_gram3_left.bind (run row5498Orientation.signs 1 0x5387) = box5498_1_gram4_run0 :=
  box5498_1_gram4_run0_eq

private def box5498_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram4_run0 0 0 2 3 (77388515816919) false).map Grid.toRows)
private def box5498_1_gram4_left : Option (Grid 12) := box5498_1_gram4_leftRows.map Grid.ofRows
private theorem box5498_1_gram4_left_eq : splitChild? row5498Orientation.signs box5498_1_gram4_run0 0 0 2 3 (77388515816919) false = box5498_1_gram4_left := by decide +kernel

private def box5498_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram4_run0 0 0 2 3 (77388515816919) true).map Grid.toRows)
private def box5498_1_gram4_right : Option (Grid 12) := box5498_1_gram4_rightRows.map Grid.ofRows
private theorem box5498_1_gram4_right_eq : splitChild? row5498Orientation.signs box5498_1_gram4_run0 0 0 2 3 (77388515816919) true = box5498_1_gram4_right := by decide +kernel

private def box5498_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram4_left.bind (run row5498Orientation.signs 3 0x532050626032))).map Grid.toRows)
private def box5498_1_gram5_run0 : Option (Grid 12) := box5498_1_gram5_run0Rows.map Grid.ofRows
private theorem box5498_1_gram5_run0_eq : (box5498_1_gram4_left.bind (run row5498Orientation.signs 3 0x532050626032)) = box5498_1_gram5_run0 := by decide +kernel

private theorem box5498_1_gram5_run : box5498_1_gram4_left.bind (run row5498Orientation.signs 3 0x532050626032) = box5498_1_gram5_run0 :=
  box5498_1_gram5_run0_eq

private def box5498_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram5_run0 0 0 2 8 (-180796002362037) false).map Grid.toRows)
private def box5498_1_gram5_left : Option (Grid 12) := box5498_1_gram5_leftRows.map Grid.ofRows
private theorem box5498_1_gram5_left_eq : splitChild? row5498Orientation.signs box5498_1_gram5_run0 0 0 2 8 (-180796002362037) false = box5498_1_gram5_left := by decide +kernel

private def box5498_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram5_run0 0 0 2 8 (-180796002362037) true).map Grid.toRows)
private def box5498_1_gram5_right : Option (Grid 12) := box5498_1_gram5_rightRows.map Grid.ofRows
private theorem box5498_1_gram5_right_eq : splitChild? row5498Orientation.signs box5498_1_gram5_run0 0 0 2 8 (-180796002362037) true = box5498_1_gram5_right := by decide +kernel

private def box5498_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram5_left.bind (run row5498Orientation.signs 8 0x7285758353828352723121303285718353828132))).map Grid.toRows)
private def box5498_1_gram6_run0 : Option (Grid 12) := box5498_1_gram6_run0Rows.map Grid.ofRows
private theorem box5498_1_gram6_run0_eq : (box5498_1_gram5_left.bind (run row5498Orientation.signs 8 0x7285758353828352723121303285718353828132)) = box5498_1_gram6_run0 := by decide +kernel

private def box5498_1_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram6_run0.bind (run row5498Orientation.signs 2 0x72857583))).map Grid.toRows)
private def box5498_1_gram6_run8 : Option (Grid 12) := box5498_1_gram6_run8Rows.map Grid.ofRows
private theorem box5498_1_gram6_run8_eq : (box5498_1_gram6_run0.bind (run row5498Orientation.signs 2 0x72857583)) = box5498_1_gram6_run8 := by decide +kernel

private theorem box5498_1_gram6_run : box5498_1_gram5_left.bind (run row5498Orientation.signs 10 0x7285758353828352723121303285718353828132) = box5498_1_gram6_run8 :=
  run_from_eq row5498Orientation.signs 8 2 0x7285758353828352723121303285718353828132 box5498_1_gram6_run0_eq (box5498_1_gram6_run8_eq)

def box5498_1_gram6 : Tree 12 := .close 10 0x7285758353828352723121303285718353828132
private theorem box5498_1_gram6_checked : box5498_1_gram6.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box5498_1_gram6_run (by decide +kernel)

private def box5498_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram5_right.bind (run row5498Orientation.signs 8 0x72312130728532857583718353828132))).map Grid.toRows)
private def box5498_1_gram7_run0 : Option (Grid 12) := box5498_1_gram7_run0Rows.map Grid.ofRows
private theorem box5498_1_gram7_run0_eq : (box5498_1_gram5_right.bind (run row5498Orientation.signs 8 0x72312130728532857583718353828132)) = box5498_1_gram7_run0 := by decide +kernel

private theorem box5498_1_gram7_run : box5498_1_gram5_right.bind (run row5498Orientation.signs 8 0x72312130728532857583718353828132) = box5498_1_gram7_run0 :=
  box5498_1_gram7_run0_eq

def box5498_1_gram7 : Tree 12 := .close 8 0x72312130728532857583718353828132
private theorem box5498_1_gram7_checked : box5498_1_gram7.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box5498_1_gram7_run (by decide +kernel)

def box5498_1_gram5 : Tree 12 := .split 3 0x532050626032 2 8 (-180796002362037) box5498_1_gram6 box5498_1_gram7
private theorem box5498_1_gram5_checked : box5498_1_gram5.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box5498_1_gram5_run box5498_1_gram5_left_eq box5498_1_gram5_right_eq box5498_1_gram6_checked box5498_1_gram7_checked

private def box5498_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram4_right.bind (run row5498Orientation.signs 8 0x532032105062603221303210213032102130))).map Grid.toRows)
private def box5498_1_gram8_run0 : Option (Grid 12) := box5498_1_gram8_run0Rows.map Grid.ofRows
private theorem box5498_1_gram8_run0_eq : (box5498_1_gram4_right.bind (run row5498Orientation.signs 8 0x532032105062603221303210213032102130)) = box5498_1_gram8_run0 := by decide +kernel

private def box5498_1_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram8_run0.bind (run row5498Orientation.signs 1 0x5320))).map Grid.toRows)
private def box5498_1_gram8_run8 : Option (Grid 12) := box5498_1_gram8_run8Rows.map Grid.ofRows
private theorem box5498_1_gram8_run8_eq : (box5498_1_gram8_run0.bind (run row5498Orientation.signs 1 0x5320)) = box5498_1_gram8_run8 := by decide +kernel

private theorem box5498_1_gram8_run : box5498_1_gram4_right.bind (run row5498Orientation.signs 9 0x532032105062603221303210213032102130) = box5498_1_gram8_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x532032105062603221303210213032102130 box5498_1_gram8_run0_eq (box5498_1_gram8_run8_eq)

private def box5498_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram8_run8 0 0 2 8 (-180796002362037) false).map Grid.toRows)
private def box5498_1_gram8_left : Option (Grid 12) := box5498_1_gram8_leftRows.map Grid.ofRows
private theorem box5498_1_gram8_left_eq : splitChild? row5498Orientation.signs box5498_1_gram8_run8 0 0 2 8 (-180796002362037) false = box5498_1_gram8_left := by decide +kernel

private def box5498_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram8_run8 0 0 2 8 (-180796002362037) true).map Grid.toRows)
private def box5498_1_gram8_right : Option (Grid 12) := box5498_1_gram8_rightRows.map Grid.ofRows
private theorem box5498_1_gram8_right_eq : splitChild? row5498Orientation.signs box5498_1_gram8_run8 0 0 2 8 (-180796002362037) true = box5498_1_gram8_right := by decide +kernel

private def box5498_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram8_left.bind (run row5498Orientation.signs 8 0xb1848143b162b432b2414321b4704230b184748342834083b16240314321b470423042b8b06240314321b47042b8b285b582b062b470b285b582b0624031b2857483b58280324381b2854285b582806286528132))).map Grid.toRows)
private def box5498_1_gram9_run0 : Option (Grid 12) := box5498_1_gram9_run0Rows.map Grid.ofRows
private theorem box5498_1_gram9_run0_eq : (box5498_1_gram8_left.bind (run row5498Orientation.signs 8 0xb1848143b162b432b2414321b4704230b184748342834083b16240314321b470423042b8b06240314321b47042b8b285b582b062b470b285b582b0624031b2857483b58280324381b2854285b582806286528132)) = box5498_1_gram9_run0 := by decide +kernel

private def box5498_1_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram9_run0.bind (run row5498Orientation.signs 8 0xb1848143b162b432b2414321b4704230b184748342834083b16240314321b470423042b8b06240314321b47042b8b285b582b062b470b285b582b0624031b2857483b582))).map Grid.toRows)
private def box5498_1_gram9_run8 : Option (Grid 12) := box5498_1_gram9_run8Rows.map Grid.ofRows
private theorem box5498_1_gram9_run8_eq : (box5498_1_gram9_run0.bind (run row5498Orientation.signs 8 0xb1848143b162b432b2414321b4704230b184748342834083b16240314321b470423042b8b06240314321b47042b8b285b582b062b470b285b582b0624031b2857483b582)) = box5498_1_gram9_run8 := by decide +kernel

private def box5498_1_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram9_run8.bind (run row5498Orientation.signs 8 0xb1848143b162b432b2414321b4704230b184748342834083b16240314321b470423042b8b06240314321b47042b8b285b582b062))).map Grid.toRows)
private def box5498_1_gram9_run16 : Option (Grid 12) := box5498_1_gram9_run16Rows.map Grid.ofRows
private theorem box5498_1_gram9_run16_eq : (box5498_1_gram9_run8.bind (run row5498Orientation.signs 8 0xb1848143b162b432b2414321b4704230b184748342834083b16240314321b470423042b8b06240314321b47042b8b285b582b062)) = box5498_1_gram9_run16 := by decide +kernel

private def box5498_1_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram9_run16.bind (run row5498Orientation.signs 8 0xb1848143b162b432b2414321b4704230b184748342834083b16240314321b470423042b8))).map Grid.toRows)
private def box5498_1_gram9_run24 : Option (Grid 12) := box5498_1_gram9_run24Rows.map Grid.ofRows
private theorem box5498_1_gram9_run24_eq : (box5498_1_gram9_run16.bind (run row5498Orientation.signs 8 0xb1848143b162b432b2414321b4704230b184748342834083b16240314321b470423042b8)) = box5498_1_gram9_run24 := by decide +kernel

private def box5498_1_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram9_run24.bind (run row5498Orientation.signs 8 0xb1848143b162b432b2414321b4704230b1847483))).map Grid.toRows)
private def box5498_1_gram9_run32 : Option (Grid 12) := box5498_1_gram9_run32Rows.map Grid.ofRows
private theorem box5498_1_gram9_run32_eq : (box5498_1_gram9_run24.bind (run row5498Orientation.signs 8 0xb1848143b162b432b2414321b4704230b1847483)) = box5498_1_gram9_run32 := by decide +kernel

private def box5498_1_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram9_run32.bind (run row5498Orientation.signs 2 0xb1848143))).map Grid.toRows)
private def box5498_1_gram9_run40 : Option (Grid 12) := box5498_1_gram9_run40Rows.map Grid.ofRows
private theorem box5498_1_gram9_run40_eq : (box5498_1_gram9_run32.bind (run row5498Orientation.signs 2 0xb1848143)) = box5498_1_gram9_run40 := by decide +kernel

private theorem box5498_1_gram9_run : box5498_1_gram8_left.bind (run row5498Orientation.signs 42 0xb1848143b162b432b2414321b4704230b184748342834083b16240314321b470423042b8b06240314321b47042b8b285b582b062b470b285b582b0624031b2857483b58280324381b2854285b582806286528132) = box5498_1_gram9_run40 :=
  run_from_eq row5498Orientation.signs 8 34 0xb1848143b162b432b2414321b4704230b184748342834083b16240314321b470423042b8b06240314321b47042b8b285b582b062b470b285b582b0624031b2857483b58280324381b2854285b582806286528132 box5498_1_gram9_run0_eq (run_from_eq row5498Orientation.signs 8 26 0xb1848143b162b432b2414321b4704230b184748342834083b16240314321b470423042b8b06240314321b47042b8b285b582b062b470b285b582b0624031b2857483b582 box5498_1_gram9_run8_eq (run_from_eq row5498Orientation.signs 8 18 0xb1848143b162b432b2414321b4704230b184748342834083b16240314321b470423042b8b06240314321b47042b8b285b582b062 box5498_1_gram9_run16_eq (run_from_eq row5498Orientation.signs 8 10 0xb1848143b162b432b2414321b4704230b184748342834083b16240314321b470423042b8 box5498_1_gram9_run24_eq (run_from_eq row5498Orientation.signs 8 2 0xb1848143b162b432b2414321b4704230b1847483 box5498_1_gram9_run32_eq (box5498_1_gram9_run40_eq)))))

def box5498_1_gram9 : Tree 12 := .close 42 0xb1848143b162b432b2414321b4704230b184748342834083b16240314321b470423042b8b06240314321b47042b8b285b582b062b470b285b582b0624031b2857483b58280324381b2854285b582806286528132
private theorem box5498_1_gram9_checked : box5498_1_gram9.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box5498_1_gram9_run (by decide +kernel)

private def box5498_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram8_right.bind (run row5498Orientation.signs 8 0x817381727132723172857583718353828132))).map Grid.toRows)
private def box5498_1_gram10_run0 : Option (Grid 12) := box5498_1_gram10_run0Rows.map Grid.ofRows
private theorem box5498_1_gram10_run0_eq : (box5498_1_gram8_right.bind (run row5498Orientation.signs 8 0x817381727132723172857583718353828132)) = box5498_1_gram10_run0 := by decide +kernel

private def box5498_1_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram10_run0.bind (run row5498Orientation.signs 1 0x8173))).map Grid.toRows)
private def box5498_1_gram10_run8 : Option (Grid 12) := box5498_1_gram10_run8Rows.map Grid.ofRows
private theorem box5498_1_gram10_run8_eq : (box5498_1_gram10_run0.bind (run row5498Orientation.signs 1 0x8173)) = box5498_1_gram10_run8 := by decide +kernel

private theorem box5498_1_gram10_run : box5498_1_gram8_right.bind (run row5498Orientation.signs 9 0x817381727132723172857583718353828132) = box5498_1_gram10_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x817381727132723172857583718353828132 box5498_1_gram10_run0_eq (box5498_1_gram10_run8_eq)

def box5498_1_gram10 : Tree 12 := .close 9 0x817381727132723172857583718353828132
private theorem box5498_1_gram10_checked : box5498_1_gram10.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box5498_1_gram10_run (by decide +kernel)

def box5498_1_gram8 : Tree 12 := .split 9 0x532032105062603221303210213032102130 2 8 (-180796002362037) box5498_1_gram9 box5498_1_gram10
private theorem box5498_1_gram8_checked : box5498_1_gram8.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box5498_1_gram8_run box5498_1_gram8_left_eq box5498_1_gram8_right_eq box5498_1_gram9_checked box5498_1_gram10_checked

def box5498_1_gram4 : Tree 12 := .split 1 0x5387 2 3 (77388515816919) box5498_1_gram5 box5498_1_gram8
private theorem box5498_1_gram4_checked : box5498_1_gram4.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box5498_1_gram4_run box5498_1_gram4_left_eq box5498_1_gram4_right_eq box5498_1_gram5_checked box5498_1_gram8_checked

private theorem box5498_1_gram11_run : box5498_1_gram3_right.bind (run row5498Orientation.signs 0 0x0) = box5498_1_gram3_right :=
  run_from_zero row5498Orientation.signs 0 box5498_1_gram3_right

private def box5498_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram3_right 0 0 2 3 (77388515816919) false).map Grid.toRows)
private def box5498_1_gram11_left : Option (Grid 12) := box5498_1_gram11_leftRows.map Grid.ofRows
private theorem box5498_1_gram11_left_eq : splitChild? row5498Orientation.signs box5498_1_gram3_right 0 0 2 3 (77388515816919) false = box5498_1_gram11_left := by decide +kernel

private def box5498_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram3_right 0 0 2 3 (77388515816919) true).map Grid.toRows)
private def box5498_1_gram11_right : Option (Grid 12) := box5498_1_gram11_rightRows.map Grid.ofRows
private theorem box5498_1_gram11_right_eq : splitChild? row5498Orientation.signs box5498_1_gram3_right 0 0 2 3 (77388515816919) true = box5498_1_gram11_right := by decide +kernel

private def box5498_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram11_left.bind (run row5498Orientation.signs 5 0x32616130603232612130))).map Grid.toRows)
private def box5498_1_gram12_run0 : Option (Grid 12) := box5498_1_gram12_run0Rows.map Grid.ofRows
private theorem box5498_1_gram12_run0_eq : (box5498_1_gram11_left.bind (run row5498Orientation.signs 5 0x32616130603232612130)) = box5498_1_gram12_run0 := by decide +kernel

private theorem box5498_1_gram12_run : box5498_1_gram11_left.bind (run row5498Orientation.signs 5 0x32616130603232612130) = box5498_1_gram12_run0 :=
  box5498_1_gram12_run0_eq

private def box5498_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram12_run0 0 0 3 8 (85872992000666) false).map Grid.toRows)
private def box5498_1_gram12_left : Option (Grid 12) := box5498_1_gram12_leftRows.map Grid.ofRows
private theorem box5498_1_gram12_left_eq : splitChild? row5498Orientation.signs box5498_1_gram12_run0 0 0 3 8 (85872992000666) false = box5498_1_gram12_left := by decide +kernel

private def box5498_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram12_run0 0 0 3 8 (85872992000666) true).map Grid.toRows)
private def box5498_1_gram12_right : Option (Grid 12) := box5498_1_gram12_rightRows.map Grid.ofRows
private theorem box5498_1_gram12_right_eq : splitChild? row5498Orientation.signs box5498_1_gram12_run0 0 0 3 8 (85872992000666) true = box5498_1_gram12_right := by decide +kernel

private def box5498_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram12_left.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_1_gram13_run0 : Option (Grid 12) := box5498_1_gram13_run0Rows.map Grid.ofRows
private theorem box5498_1_gram13_run0_eq : (box5498_1_gram12_left.bind (run row5498Orientation.signs 1 0x5387)) = box5498_1_gram13_run0 := by decide +kernel

private theorem box5498_1_gram13_run : box5498_1_gram12_left.bind (run row5498Orientation.signs 1 0x5387) = box5498_1_gram13_run0 :=
  box5498_1_gram13_run0_eq

private def box5498_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram13_run0 0 0 2 8 (-180796002362037) false).map Grid.toRows)
private def box5498_1_gram13_left : Option (Grid 12) := box5498_1_gram13_leftRows.map Grid.ofRows
private theorem box5498_1_gram13_left_eq : splitChild? row5498Orientation.signs box5498_1_gram13_run0 0 0 2 8 (-180796002362037) false = box5498_1_gram13_left := by decide +kernel

private def box5498_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram13_run0 0 0 2 8 (-180796002362037) true).map Grid.toRows)
private def box5498_1_gram13_right : Option (Grid 12) := box5498_1_gram13_rightRows.map Grid.ofRows
private theorem box5498_1_gram13_right_eq : splitChild? row5498Orientation.signs box5498_1_gram13_run0 0 0 2 8 (-180796002362037) true = box5498_1_gram13_right := by decide +kernel

private def box5498_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram13_left.bind (run row5498Orientation.signs 5 0x85325382536265828652))).map Grid.toRows)
private def box5498_1_gram14_run0 : Option (Grid 12) := box5498_1_gram14_run0Rows.map Grid.ofRows
private theorem box5498_1_gram14_run0_eq : (box5498_1_gram13_left.bind (run row5498Orientation.signs 5 0x85325382536265828652)) = box5498_1_gram14_run0 := by decide +kernel

private theorem box5498_1_gram14_run : box5498_1_gram13_left.bind (run row5498Orientation.signs 5 0x85325382536265828652) = box5498_1_gram14_run0 :=
  box5498_1_gram14_run0_eq

def box5498_1_gram14 : Tree 12 := .close 5 0x85325382536265828652
private theorem box5498_1_gram14_checked : box5498_1_gram14.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box5498_1_gram14_run (by decide +kernel)

private def box5498_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram13_right.bind (run row5498Orientation.signs 4 0x8253538253626582))).map Grid.toRows)
private def box5498_1_gram15_run0 : Option (Grid 12) := box5498_1_gram15_run0Rows.map Grid.ofRows
private theorem box5498_1_gram15_run0_eq : (box5498_1_gram13_right.bind (run row5498Orientation.signs 4 0x8253538253626582)) = box5498_1_gram15_run0 := by decide +kernel

private theorem box5498_1_gram15_run : box5498_1_gram13_right.bind (run row5498Orientation.signs 4 0x8253538253626582) = box5498_1_gram15_run0 :=
  box5498_1_gram15_run0_eq

def box5498_1_gram15 : Tree 12 := .close 4 0x8253538253626582
private theorem box5498_1_gram15_checked : box5498_1_gram15.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box5498_1_gram15_run (by decide +kernel)

def box5498_1_gram13 : Tree 12 := .split 1 0x5387 2 8 (-180796002362037) box5498_1_gram14 box5498_1_gram15
private theorem box5498_1_gram13_checked : box5498_1_gram13.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box5498_1_gram13_run box5498_1_gram13_left_eq box5498_1_gram13_right_eq box5498_1_gram14_checked box5498_1_gram15_checked

private def box5498_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram12_right.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_1_gram16_run0 : Option (Grid 12) := box5498_1_gram16_run0Rows.map Grid.ofRows
private theorem box5498_1_gram16_run0_eq : (box5498_1_gram12_right.bind (run row5498Orientation.signs 1 0x5387)) = box5498_1_gram16_run0 := by decide +kernel

private theorem box5498_1_gram16_run : box5498_1_gram12_right.bind (run row5498Orientation.signs 1 0x5387) = box5498_1_gram16_run0 :=
  box5498_1_gram16_run0_eq

private def box5498_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram16_run0 0 0 2 8 (-180796002362037) false).map Grid.toRows)
private def box5498_1_gram16_left : Option (Grid 12) := box5498_1_gram16_leftRows.map Grid.ofRows
private theorem box5498_1_gram16_left_eq : splitChild? row5498Orientation.signs box5498_1_gram16_run0 0 0 2 8 (-180796002362037) false = box5498_1_gram16_left := by decide +kernel

private def box5498_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram16_run0 0 0 2 8 (-180796002362037) true).map Grid.toRows)
private def box5498_1_gram16_right : Option (Grid 12) := box5498_1_gram16_rightRows.map Grid.ofRows
private theorem box5498_1_gram16_right_eq : splitChild? row5498Orientation.signs box5498_1_gram16_run0 0 0 2 8 (-180796002362037) true = box5498_1_gram16_right := by decide +kernel

private def box5498_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram16_left.bind (run row5498Orientation.signs 8 0x853253873285538275b03285b58253825362b0625062b285b582658286528632))).map Grid.toRows)
private def box5498_1_gram17_run0 : Option (Grid 12) := box5498_1_gram17_run0Rows.map Grid.ofRows
private theorem box5498_1_gram17_run0_eq : (box5498_1_gram16_left.bind (run row5498Orientation.signs 8 0x853253873285538275b03285b58253825362b0625062b285b582658286528632)) = box5498_1_gram17_run0 := by decide +kernel

private def box5498_1_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram17_run0.bind (run row5498Orientation.signs 8 0x853253873285538275b03285b5825382))).map Grid.toRows)
private def box5498_1_gram17_run8 : Option (Grid 12) := box5498_1_gram17_run8Rows.map Grid.ofRows
private theorem box5498_1_gram17_run8_eq : (box5498_1_gram17_run0.bind (run row5498Orientation.signs 8 0x853253873285538275b03285b5825382)) = box5498_1_gram17_run8 := by decide +kernel

private theorem box5498_1_gram17_run : box5498_1_gram16_left.bind (run row5498Orientation.signs 16 0x853253873285538275b03285b58253825362b0625062b285b582658286528632) = box5498_1_gram17_run8 :=
  run_from_eq row5498Orientation.signs 8 8 0x853253873285538275b03285b58253825362b0625062b285b582658286528632 box5498_1_gram17_run0_eq (box5498_1_gram17_run8_eq)

def box5498_1_gram17 : Tree 12 := .close 16 0x853253873285538275b03285b58253825362b0625062b285b582658286528632
private theorem box5498_1_gram17_checked : box5498_1_gram17.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box5498_1_gram17_run (by decide +kernel)

private def box5498_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram16_right.bind (run row5498Orientation.signs 4 0x3285538253626582))).map Grid.toRows)
private def box5498_1_gram18_run0 : Option (Grid 12) := box5498_1_gram18_run0Rows.map Grid.ofRows
private theorem box5498_1_gram18_run0_eq : (box5498_1_gram16_right.bind (run row5498Orientation.signs 4 0x3285538253626582)) = box5498_1_gram18_run0 := by decide +kernel

private theorem box5498_1_gram18_run : box5498_1_gram16_right.bind (run row5498Orientation.signs 4 0x3285538253626582) = box5498_1_gram18_run0 :=
  box5498_1_gram18_run0_eq

def box5498_1_gram18 : Tree 12 := .close 4 0x3285538253626582
private theorem box5498_1_gram18_checked : box5498_1_gram18.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box5498_1_gram18_run (by decide +kernel)

def box5498_1_gram16 : Tree 12 := .split 1 0x5387 2 8 (-180796002362037) box5498_1_gram17 box5498_1_gram18
private theorem box5498_1_gram16_checked : box5498_1_gram16.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box5498_1_gram16_run box5498_1_gram16_left_eq box5498_1_gram16_right_eq box5498_1_gram17_checked box5498_1_gram18_checked

def box5498_1_gram12 : Tree 12 := .split 5 0x32616130603232612130 3 8 (85872992000666) box5498_1_gram13 box5498_1_gram16
private theorem box5498_1_gram12_checked : box5498_1_gram12.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box5498_1_gram12_run box5498_1_gram12_left_eq box5498_1_gram12_right_eq box5498_1_gram13_checked box5498_1_gram16_checked

private def box5498_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram11_right.bind (run row5498Orientation.signs 7 0x3210213032106032213032102130))).map Grid.toRows)
private def box5498_1_gram19_run0 : Option (Grid 12) := box5498_1_gram19_run0Rows.map Grid.ofRows
private theorem box5498_1_gram19_run0_eq : (box5498_1_gram11_right.bind (run row5498Orientation.signs 7 0x3210213032106032213032102130)) = box5498_1_gram19_run0 := by decide +kernel

private theorem box5498_1_gram19_run : box5498_1_gram11_right.bind (run row5498Orientation.signs 7 0x3210213032106032213032102130) = box5498_1_gram19_run0 :=
  box5498_1_gram19_run0_eq

private def box5498_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram19_run0 0 0 3 8 (85872992000666) false).map Grid.toRows)
private def box5498_1_gram19_left : Option (Grid 12) := box5498_1_gram19_leftRows.map Grid.ofRows
private theorem box5498_1_gram19_left_eq : splitChild? row5498Orientation.signs box5498_1_gram19_run0 0 0 3 8 (85872992000666) false = box5498_1_gram19_left := by decide +kernel

private def box5498_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram19_run0 0 0 3 8 (85872992000666) true).map Grid.toRows)
private def box5498_1_gram19_right : Option (Grid 12) := box5498_1_gram19_rightRows.map Grid.ofRows
private theorem box5498_1_gram19_right_eq : splitChild? row5498Orientation.signs box5498_1_gram19_run0 0 0 3 8 (85872992000666) true = box5498_1_gram19_right := by decide +kernel

private theorem box5498_1_gram20_run : box5498_1_gram19_left.bind (run row5498Orientation.signs 0 0x0) = box5498_1_gram19_left :=
  run_from_zero row5498Orientation.signs 0 box5498_1_gram19_left

private def box5498_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram19_left 0 0 2 8 (-180796002362037) false).map Grid.toRows)
private def box5498_1_gram20_left : Option (Grid 12) := box5498_1_gram20_leftRows.map Grid.ofRows
private theorem box5498_1_gram20_left_eq : splitChild? row5498Orientation.signs box5498_1_gram19_left 0 0 2 8 (-180796002362037) false = box5498_1_gram20_left := by decide +kernel

private def box5498_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram19_left 0 0 2 8 (-180796002362037) true).map Grid.toRows)
private def box5498_1_gram20_right : Option (Grid 12) := box5498_1_gram20_rightRows.map Grid.ofRows
private theorem box5498_1_gram20_right_eq : splitChild? row5498Orientation.signs box5498_1_gram19_left 0 0 2 8 (-180796002362037) true = box5498_1_gram20_right := by decide +kernel

private def box5498_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram20_left.bind (run row5498Orientation.signs 8 0x8532538775b8b58253825362b285b58265828652))).map Grid.toRows)
private def box5498_1_gram21_run0 : Option (Grid 12) := box5498_1_gram21_run0Rows.map Grid.ofRows
private theorem box5498_1_gram21_run0_eq : (box5498_1_gram20_left.bind (run row5498Orientation.signs 8 0x8532538775b8b58253825362b285b58265828652)) = box5498_1_gram21_run0 := by decide +kernel

private def box5498_1_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram21_run0.bind (run row5498Orientation.signs 2 0x85325387))).map Grid.toRows)
private def box5498_1_gram21_run8 : Option (Grid 12) := box5498_1_gram21_run8Rows.map Grid.ofRows
private theorem box5498_1_gram21_run8_eq : (box5498_1_gram21_run0.bind (run row5498Orientation.signs 2 0x85325387)) = box5498_1_gram21_run8 := by decide +kernel

private theorem box5498_1_gram21_run : box5498_1_gram20_left.bind (run row5498Orientation.signs 10 0x8532538775b8b58253825362b285b58265828652) = box5498_1_gram21_run8 :=
  run_from_eq row5498Orientation.signs 8 2 0x8532538775b8b58253825362b285b58265828652 box5498_1_gram21_run0_eq (box5498_1_gram21_run8_eq)

def box5498_1_gram21 : Tree 12 := .close 10 0x8532538775b8b58253825362b285b58265828652
private theorem box5498_1_gram21_checked : box5498_1_gram21.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box5498_1_gram21_run (by decide +kernel)

private def box5498_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram20_right.bind (run row5498Orientation.signs 7 0x853253875382536275b8b5826582))).map Grid.toRows)
private def box5498_1_gram22_run0 : Option (Grid 12) := box5498_1_gram22_run0Rows.map Grid.ofRows
private theorem box5498_1_gram22_run0_eq : (box5498_1_gram20_right.bind (run row5498Orientation.signs 7 0x853253875382536275b8b5826582)) = box5498_1_gram22_run0 := by decide +kernel

private theorem box5498_1_gram22_run : box5498_1_gram20_right.bind (run row5498Orientation.signs 7 0x853253875382536275b8b5826582) = box5498_1_gram22_run0 :=
  box5498_1_gram22_run0_eq

def box5498_1_gram22 : Tree 12 := .close 7 0x853253875382536275b8b5826582
private theorem box5498_1_gram22_checked : box5498_1_gram22.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box5498_1_gram22_run (by decide +kernel)

def box5498_1_gram20 : Tree 12 := .split 0 0x0 2 8 (-180796002362037) box5498_1_gram21 box5498_1_gram22
private theorem box5498_1_gram20_checked : box5498_1_gram20.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram19_left = true :=
  Tree.checkToFrom_split_eq box5498_1_gram20_run box5498_1_gram20_left_eq box5498_1_gram20_right_eq box5498_1_gram21_checked box5498_1_gram22_checked

private theorem box5498_1_gram23_run : box5498_1_gram19_right.bind (run row5498Orientation.signs 0 0x0) = box5498_1_gram19_right :=
  run_from_zero row5498Orientation.signs 0 box5498_1_gram19_right

private def box5498_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram19_right 0 0 2 8 (-180796002362037) false).map Grid.toRows)
private def box5498_1_gram23_left : Option (Grid 12) := box5498_1_gram23_leftRows.map Grid.ofRows
private theorem box5498_1_gram23_left_eq : splitChild? row5498Orientation.signs box5498_1_gram19_right 0 0 2 8 (-180796002362037) false = box5498_1_gram23_left := by decide +kernel

private def box5498_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram19_right 0 0 2 8 (-180796002362037) true).map Grid.toRows)
private def box5498_1_gram23_right : Option (Grid 12) := box5498_1_gram23_rightRows.map Grid.ofRows
private theorem box5498_1_gram23_right_eq : splitChild? row5498Orientation.signs box5498_1_gram19_right 0 0 2 8 (-180796002362037) true = box5498_1_gram23_right := by decide +kernel

private def box5498_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram23_left.bind (run row5498Orientation.signs 8 0x21b6b184b2747483b45342535362432142b853877285b47075b87483b582b06243814285b2836582816286528632))).map Grid.toRows)
private def box5498_1_gram24_run0 : Option (Grid 12) := box5498_1_gram24_run0Rows.map Grid.ofRows
private theorem box5498_1_gram24_run0_eq : (box5498_1_gram23_left.bind (run row5498Orientation.signs 8 0x21b6b184b2747483b45342535362432142b853877285b47075b87483b582b06243814285b2836582816286528632)) = box5498_1_gram24_run0 := by decide +kernel

private def box5498_1_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram24_run0.bind (run row5498Orientation.signs 8 0x21b6b184b2747483b45342535362432142b853877285b47075b87483b582))).map Grid.toRows)
private def box5498_1_gram24_run8 : Option (Grid 12) := box5498_1_gram24_run8Rows.map Grid.ofRows
private theorem box5498_1_gram24_run8_eq : (box5498_1_gram24_run0.bind (run row5498Orientation.signs 8 0x21b6b184b2747483b45342535362432142b853877285b47075b87483b582)) = box5498_1_gram24_run8 := by decide +kernel

private def box5498_1_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram24_run8.bind (run row5498Orientation.signs 7 0x21b6b184b2747483b45342535362))).map Grid.toRows)
private def box5498_1_gram24_run16 : Option (Grid 12) := box5498_1_gram24_run16Rows.map Grid.ofRows
private theorem box5498_1_gram24_run16_eq : (box5498_1_gram24_run8.bind (run row5498Orientation.signs 7 0x21b6b184b2747483b45342535362)) = box5498_1_gram24_run16 := by decide +kernel

private theorem box5498_1_gram24_run : box5498_1_gram23_left.bind (run row5498Orientation.signs 23 0x21b6b184b2747483b45342535362432142b853877285b47075b87483b582b06243814285b2836582816286528632) = box5498_1_gram24_run16 :=
  run_from_eq row5498Orientation.signs 8 15 0x21b6b184b2747483b45342535362432142b853877285b47075b87483b582b06243814285b2836582816286528632 box5498_1_gram24_run0_eq (run_from_eq row5498Orientation.signs 8 7 0x21b6b184b2747483b45342535362432142b853877285b47075b87483b582 box5498_1_gram24_run8_eq (box5498_1_gram24_run16_eq))

def box5498_1_gram24 : Tree 12 := .close 23 0x21b6b184b2747483b45342535362432142b853877285b47075b87483b582b06243814285b2836582816286528632
private theorem box5498_1_gram24_checked : box5498_1_gram24.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box5498_1_gram24_run (by decide +kernel)

private def box5498_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram23_right.bind (run row5498Orientation.signs 8 0x827575837283754343817231538774837183538253628132438175b8b582658281628632))).map Grid.toRows)
private def box5498_1_gram25_run0 : Option (Grid 12) := box5498_1_gram25_run0Rows.map Grid.ofRows
private theorem box5498_1_gram25_run0_eq : (box5498_1_gram23_right.bind (run row5498Orientation.signs 8 0x827575837283754343817231538774837183538253628132438175b8b582658281628632)) = box5498_1_gram25_run0 := by decide +kernel

private def box5498_1_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram25_run0.bind (run row5498Orientation.signs 8 0x8275758372837543438172315387748371835382))).map Grid.toRows)
private def box5498_1_gram25_run8 : Option (Grid 12) := box5498_1_gram25_run8Rows.map Grid.ofRows
private theorem box5498_1_gram25_run8_eq : (box5498_1_gram25_run0.bind (run row5498Orientation.signs 8 0x8275758372837543438172315387748371835382)) = box5498_1_gram25_run8 := by decide +kernel

private def box5498_1_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram25_run8.bind (run row5498Orientation.signs 2 0x82757583))).map Grid.toRows)
private def box5498_1_gram25_run16 : Option (Grid 12) := box5498_1_gram25_run16Rows.map Grid.ofRows
private theorem box5498_1_gram25_run16_eq : (box5498_1_gram25_run8.bind (run row5498Orientation.signs 2 0x82757583)) = box5498_1_gram25_run16 := by decide +kernel

private theorem box5498_1_gram25_run : box5498_1_gram23_right.bind (run row5498Orientation.signs 18 0x827575837283754343817231538774837183538253628132438175b8b582658281628632) = box5498_1_gram25_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0x827575837283754343817231538774837183538253628132438175b8b582658281628632 box5498_1_gram25_run0_eq (run_from_eq row5498Orientation.signs 8 2 0x8275758372837543438172315387748371835382 box5498_1_gram25_run8_eq (box5498_1_gram25_run16_eq))

def box5498_1_gram25 : Tree 12 := .close 18 0x827575837283754343817231538774837183538253628132438175b8b582658281628632
private theorem box5498_1_gram25_checked : box5498_1_gram25.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box5498_1_gram25_run (by decide +kernel)

def box5498_1_gram23 : Tree 12 := .split 0 0x0 2 8 (-180796002362037) box5498_1_gram24 box5498_1_gram25
private theorem box5498_1_gram23_checked : box5498_1_gram23.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram19_right = true :=
  Tree.checkToFrom_split_eq box5498_1_gram23_run box5498_1_gram23_left_eq box5498_1_gram23_right_eq box5498_1_gram24_checked box5498_1_gram25_checked

def box5498_1_gram19 : Tree 12 := .split 7 0x3210213032106032213032102130 3 8 (85872992000666) box5498_1_gram20 box5498_1_gram23
private theorem box5498_1_gram19_checked : box5498_1_gram19.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box5498_1_gram19_run box5498_1_gram19_left_eq box5498_1_gram19_right_eq box5498_1_gram20_checked box5498_1_gram23_checked

def box5498_1_gram11 : Tree 12 := .split 0 0x0 2 3 (77388515816919) box5498_1_gram12 box5498_1_gram19
private theorem box5498_1_gram11_checked : box5498_1_gram11.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box5498_1_gram11_run box5498_1_gram11_left_eq box5498_1_gram11_right_eq box5498_1_gram12_checked box5498_1_gram19_checked

def box5498_1_gram3 : Tree 12 := .split 3 0xb28565828652 3 8 (62142239410324) box5498_1_gram4 box5498_1_gram11
private theorem box5498_1_gram3_checked : box5498_1_gram3.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box5498_1_gram3_run box5498_1_gram3_left_eq box5498_1_gram3_right_eq box5498_1_gram4_checked box5498_1_gram11_checked

private theorem box5498_1_gram26_run : box5498_1_gram2_right.bind (run row5498Orientation.signs 0 0x0) = box5498_1_gram2_right :=
  run_from_zero row5498Orientation.signs 0 box5498_1_gram2_right

private def box5498_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram2_right 0 0 3 8 (62142239410324) false).map Grid.toRows)
private def box5498_1_gram26_left : Option (Grid 12) := box5498_1_gram26_leftRows.map Grid.ofRows
private theorem box5498_1_gram26_left_eq : splitChild? row5498Orientation.signs box5498_1_gram2_right 0 0 3 8 (62142239410324) false = box5498_1_gram26_left := by decide +kernel

private def box5498_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram2_right 0 0 3 8 (62142239410324) true).map Grid.toRows)
private def box5498_1_gram26_right : Option (Grid 12) := box5498_1_gram26_rightRows.map Grid.ofRows
private theorem box5498_1_gram26_right_eq : splitChild? row5498Orientation.signs box5498_1_gram2_right 0 0 3 8 (62142239410324) true = box5498_1_gram26_right := by decide +kernel

private def box5498_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram26_left.bind (run row5498Orientation.signs 1 0x8073))).map Grid.toRows)
private def box5498_1_gram27_run0 : Option (Grid 12) := box5498_1_gram27_run0Rows.map Grid.ofRows
private theorem box5498_1_gram27_run0_eq : (box5498_1_gram26_left.bind (run row5498Orientation.signs 1 0x8073)) = box5498_1_gram27_run0 := by decide +kernel

private theorem box5498_1_gram27_run : box5498_1_gram26_left.bind (run row5498Orientation.signs 1 0x8073) = box5498_1_gram27_run0 :=
  box5498_1_gram27_run0_eq

private def box5498_1_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram27_run0 0 0 2 3 (77388515816919) false).map Grid.toRows)
private def box5498_1_gram27_left : Option (Grid 12) := box5498_1_gram27_leftRows.map Grid.ofRows
private theorem box5498_1_gram27_left_eq : splitChild? row5498Orientation.signs box5498_1_gram27_run0 0 0 2 3 (77388515816919) false = box5498_1_gram27_left := by decide +kernel

private def box5498_1_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram27_run0 0 0 2 3 (77388515816919) true).map Grid.toRows)
private def box5498_1_gram27_right : Option (Grid 12) := box5498_1_gram27_rightRows.map Grid.ofRows
private theorem box5498_1_gram27_right_eq : splitChild? row5498Orientation.signs box5498_1_gram27_run0 0 0 2 3 (77388515816919) true = box5498_1_gram27_right := by decide +kernel

private def box5498_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram27_left.bind (run row5498Orientation.signs 8 0x72313261213053207183506281326032))).map Grid.toRows)
private def box5498_1_gram28_run0 : Option (Grid 12) := box5498_1_gram28_run0Rows.map Grid.ofRows
private theorem box5498_1_gram28_run0_eq : (box5498_1_gram27_left.bind (run row5498Orientation.signs 8 0x72313261213053207183506281326032)) = box5498_1_gram28_run0 := by decide +kernel

private theorem box5498_1_gram28_run : box5498_1_gram27_left.bind (run row5498Orientation.signs 8 0x72313261213053207183506281326032) = box5498_1_gram28_run0 :=
  box5498_1_gram28_run0_eq

private def box5498_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram28_run0 0 0 2 8 (-133334497181353) false).map Grid.toRows)
private def box5498_1_gram28_left : Option (Grid 12) := box5498_1_gram28_leftRows.map Grid.ofRows
private theorem box5498_1_gram28_left_eq : splitChild? row5498Orientation.signs box5498_1_gram28_run0 0 0 2 8 (-133334497181353) false = box5498_1_gram28_left := by decide +kernel

private def box5498_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram28_run0 0 0 2 8 (-133334497181353) true).map Grid.toRows)
private def box5498_1_gram28_right : Option (Grid 12) := box5498_1_gram28_rightRows.map Grid.ofRows
private theorem box5498_1_gram28_right_eq : splitChild? row5498Orientation.signs box5498_1_gram28_run0 0 0 2 8 (-133334497181353) true = box5498_1_gram28_right := by decide +kernel

private def box5498_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram28_left.bind (run row5498Orientation.signs 3 0x728575835382))).map Grid.toRows)
private def box5498_1_gram29_run0 : Option (Grid 12) := box5498_1_gram29_run0Rows.map Grid.ofRows
private theorem box5498_1_gram29_run0_eq : (box5498_1_gram28_left.bind (run row5498Orientation.signs 3 0x728575835382)) = box5498_1_gram29_run0 := by decide +kernel

private theorem box5498_1_gram29_run : box5498_1_gram28_left.bind (run row5498Orientation.signs 3 0x728575835382) = box5498_1_gram29_run0 :=
  box5498_1_gram29_run0_eq

def box5498_1_gram29 : Tree 12 := .close 3 0x728575835382
private theorem box5498_1_gram29_checked : box5498_1_gram29.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram28_left = true :=
  Tree.checkToFrom_close_eq box5498_1_gram29_run (by decide +kernel)

private def box5498_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram28_right.bind (run row5498Orientation.signs 3 0x728575835382))).map Grid.toRows)
private def box5498_1_gram30_run0 : Option (Grid 12) := box5498_1_gram30_run0Rows.map Grid.ofRows
private theorem box5498_1_gram30_run0_eq : (box5498_1_gram28_right.bind (run row5498Orientation.signs 3 0x728575835382)) = box5498_1_gram30_run0 := by decide +kernel

private theorem box5498_1_gram30_run : box5498_1_gram28_right.bind (run row5498Orientation.signs 3 0x728575835382) = box5498_1_gram30_run0 :=
  box5498_1_gram30_run0_eq

def box5498_1_gram30 : Tree 12 := .close 3 0x728575835382
private theorem box5498_1_gram30_checked : box5498_1_gram30.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram28_right = true :=
  Tree.checkToFrom_close_eq box5498_1_gram30_run (by decide +kernel)

def box5498_1_gram28 : Tree 12 := .split 8 0x72313261213053207183506281326032 2 8 (-133334497181353) box5498_1_gram29 box5498_1_gram30
private theorem box5498_1_gram28_checked : box5498_1_gram28.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram27_left = true :=
  Tree.checkToFrom_split_eq box5498_1_gram28_run box5498_1_gram28_left_eq box5498_1_gram28_right_eq box5498_1_gram29_checked box5498_1_gram30_checked

private def box5498_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram27_right.bind (run row5498Orientation.signs 6 0x807383208032321080622130))).map Grid.toRows)
private def box5498_1_gram31_run0 : Option (Grid 12) := box5498_1_gram31_run0Rows.map Grid.ofRows
private theorem box5498_1_gram31_run0_eq : (box5498_1_gram27_right.bind (run row5498Orientation.signs 6 0x807383208032321080622130)) = box5498_1_gram31_run0 := by decide +kernel

private theorem box5498_1_gram31_run : box5498_1_gram27_right.bind (run row5498Orientation.signs 6 0x807383208032321080622130) = box5498_1_gram31_run0 :=
  box5498_1_gram31_run0_eq

def box5498_1_gram31 : Tree 12 := .close 6 0x807383208032321080622130
private theorem box5498_1_gram31_checked : box5498_1_gram31.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram27_right = true :=
  Tree.checkToFrom_close_eq box5498_1_gram31_run (by decide +kernel)

def box5498_1_gram27 : Tree 12 := .split 1 0x8073 2 3 (77388515816919) box5498_1_gram28 box5498_1_gram31
private theorem box5498_1_gram27_checked : box5498_1_gram27.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram26_left = true :=
  Tree.checkToFrom_split_eq box5498_1_gram27_run box5498_1_gram27_left_eq box5498_1_gram27_right_eq box5498_1_gram28_checked box5498_1_gram31_checked

private def box5498_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram26_right.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_1_gram32_run0 : Option (Grid 12) := box5498_1_gram32_run0Rows.map Grid.ofRows
private theorem box5498_1_gram32_run0_eq : (box5498_1_gram26_right.bind (run row5498Orientation.signs 1 0x5387)) = box5498_1_gram32_run0 := by decide +kernel

private theorem box5498_1_gram32_run : box5498_1_gram26_right.bind (run row5498Orientation.signs 1 0x5387) = box5498_1_gram32_run0 :=
  box5498_1_gram32_run0_eq

private def box5498_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram32_run0 0 0 2 3 (77388515816919) false).map Grid.toRows)
private def box5498_1_gram32_left : Option (Grid 12) := box5498_1_gram32_leftRows.map Grid.ofRows
private theorem box5498_1_gram32_left_eq : splitChild? row5498Orientation.signs box5498_1_gram32_run0 0 0 2 3 (77388515816919) false = box5498_1_gram32_left := by decide +kernel

private def box5498_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram32_run0 0 0 2 3 (77388515816919) true).map Grid.toRows)
private def box5498_1_gram32_right : Option (Grid 12) := box5498_1_gram32_rightRows.map Grid.ofRows
private theorem box5498_1_gram32_right_eq : splitChild? row5498Orientation.signs box5498_1_gram32_run0 0 0 2 3 (77388515816919) true = box5498_1_gram32_right := by decide +kernel

private def box5498_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram32_left.bind (run row5498Orientation.signs 8 0x328772857540748350626032438172314031213071836582863281324381326121308132))).map Grid.toRows)
private def box5498_1_gram33_run0 : Option (Grid 12) := box5498_1_gram33_run0Rows.map Grid.ofRows
private theorem box5498_1_gram33_run0_eq : (box5498_1_gram32_left.bind (run row5498Orientation.signs 8 0x328772857540748350626032438172314031213071836582863281324381326121308132)) = box5498_1_gram33_run0 := by decide +kernel

private def box5498_1_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram33_run0.bind (run row5498Orientation.signs 8 0x3287728575407483506260324381723140312130))).map Grid.toRows)
private def box5498_1_gram33_run8 : Option (Grid 12) := box5498_1_gram33_run8Rows.map Grid.ofRows
private theorem box5498_1_gram33_run8_eq : (box5498_1_gram33_run0.bind (run row5498Orientation.signs 8 0x3287728575407483506260324381723140312130)) = box5498_1_gram33_run8 := by decide +kernel

private def box5498_1_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram33_run8.bind (run row5498Orientation.signs 2 0x32877285))).map Grid.toRows)
private def box5498_1_gram33_run16 : Option (Grid 12) := box5498_1_gram33_run16Rows.map Grid.ofRows
private theorem box5498_1_gram33_run16_eq : (box5498_1_gram33_run8.bind (run row5498Orientation.signs 2 0x32877285)) = box5498_1_gram33_run16 := by decide +kernel

private theorem box5498_1_gram33_run : box5498_1_gram32_left.bind (run row5498Orientation.signs 18 0x328772857540748350626032438172314031213071836582863281324381326121308132) = box5498_1_gram33_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0x328772857540748350626032438172314031213071836582863281324381326121308132 box5498_1_gram33_run0_eq (run_from_eq row5498Orientation.signs 8 2 0x3287728575407483506260324381723140312130 box5498_1_gram33_run8_eq (box5498_1_gram33_run16_eq))

def box5498_1_gram33 : Tree 12 := .close 18 0x328772857540748350626032438172314031213071836582863281324381326121308132
private theorem box5498_1_gram33_checked : box5498_1_gram33.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram32_left = true :=
  Tree.checkToFrom_close_eq box5498_1_gram33_run (by decide +kernel)

private def box5498_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram32_right.bind (run row5498Orientation.signs 8 0x3120328772857543534272314321748042305320421032107483718340835062813280328031403180628632603243812130321081322130321081622130))).map Grid.toRows)
private def box5498_1_gram34_run0 : Option (Grid 12) := box5498_1_gram34_run0Rows.map Grid.ofRows
private theorem box5498_1_gram34_run0_eq : (box5498_1_gram32_right.bind (run row5498Orientation.signs 8 0x3120328772857543534272314321748042305320421032107483718340835062813280328031403180628632603243812130321081322130321081622130)) = box5498_1_gram34_run0 := by decide +kernel

private def box5498_1_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram34_run0.bind (run row5498Orientation.signs 8 0x31203287728575435342723143217480423053204210321074837183408350628132803280314031806286326032))).map Grid.toRows)
private def box5498_1_gram34_run8 : Option (Grid 12) := box5498_1_gram34_run8Rows.map Grid.ofRows
private theorem box5498_1_gram34_run8_eq : (box5498_1_gram34_run0.bind (run row5498Orientation.signs 8 0x31203287728575435342723143217480423053204210321074837183408350628132803280314031806286326032)) = box5498_1_gram34_run8 := by decide +kernel

private def box5498_1_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram34_run8.bind (run row5498Orientation.signs 8 0x312032877285754353427231432174804230532042103210748371834083))).map Grid.toRows)
private def box5498_1_gram34_run16 : Option (Grid 12) := box5498_1_gram34_run16Rows.map Grid.ofRows
private theorem box5498_1_gram34_run16_eq : (box5498_1_gram34_run8.bind (run row5498Orientation.signs 8 0x312032877285754353427231432174804230532042103210748371834083)) = box5498_1_gram34_run16 := by decide +kernel

private def box5498_1_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram34_run16.bind (run row5498Orientation.signs 7 0x3120328772857543534272314321))).map Grid.toRows)
private def box5498_1_gram34_run24 : Option (Grid 12) := box5498_1_gram34_run24Rows.map Grid.ofRows
private theorem box5498_1_gram34_run24_eq : (box5498_1_gram34_run16.bind (run row5498Orientation.signs 7 0x3120328772857543534272314321)) = box5498_1_gram34_run24 := by decide +kernel

private theorem box5498_1_gram34_run : box5498_1_gram32_right.bind (run row5498Orientation.signs 31 0x3120328772857543534272314321748042305320421032107483718340835062813280328031403180628632603243812130321081322130321081622130) = box5498_1_gram34_run24 :=
  run_from_eq row5498Orientation.signs 8 23 0x3120328772857543534272314321748042305320421032107483718340835062813280328031403180628632603243812130321081322130321081622130 box5498_1_gram34_run0_eq (run_from_eq row5498Orientation.signs 8 15 0x31203287728575435342723143217480423053204210321074837183408350628132803280314031806286326032 box5498_1_gram34_run8_eq (run_from_eq row5498Orientation.signs 8 7 0x312032877285754353427231432174804230532042103210748371834083 box5498_1_gram34_run16_eq (box5498_1_gram34_run24_eq)))

def box5498_1_gram34 : Tree 12 := .close 31 0x3120328772857543534272314321748042305320421032107483718340835062813280328031403180628632603243812130321081322130321081622130
private theorem box5498_1_gram34_checked : box5498_1_gram34.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram32_right = true :=
  Tree.checkToFrom_close_eq box5498_1_gram34_run (by decide +kernel)

def box5498_1_gram32 : Tree 12 := .split 1 0x5387 2 3 (77388515816919) box5498_1_gram33 box5498_1_gram34
private theorem box5498_1_gram32_checked : box5498_1_gram32.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram26_right = true :=
  Tree.checkToFrom_split_eq box5498_1_gram32_run box5498_1_gram32_left_eq box5498_1_gram32_right_eq box5498_1_gram33_checked box5498_1_gram34_checked

def box5498_1_gram26 : Tree 12 := .split 0 0x0 3 8 (62142239410324) box5498_1_gram27 box5498_1_gram32
private theorem box5498_1_gram26_checked : box5498_1_gram26.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box5498_1_gram26_run box5498_1_gram26_left_eq box5498_1_gram26_right_eq box5498_1_gram27_checked box5498_1_gram32_checked

def box5498_1_gram2 : Tree 12 := .split 0 0x0 2 8 (-157065249771695) box5498_1_gram3 box5498_1_gram26
private theorem box5498_1_gram2_checked : box5498_1_gram2.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box5498_1_gram2_run box5498_1_gram2_left_eq box5498_1_gram2_right_eq box5498_1_gram3_checked box5498_1_gram26_checked

private def box5498_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram1_right.bind (run row5498Orientation.signs 1 0x8673))).map Grid.toRows)
private def box5498_1_gram35_run0 : Option (Grid 12) := box5498_1_gram35_run0Rows.map Grid.ofRows
private theorem box5498_1_gram35_run0_eq : (box5498_1_gram1_right.bind (run row5498Orientation.signs 1 0x8673)) = box5498_1_gram35_run0 := by decide +kernel

private theorem box5498_1_gram35_run : box5498_1_gram1_right.bind (run row5498Orientation.signs 1 0x8673) = box5498_1_gram35_run0 :=
  box5498_1_gram35_run0_eq

private def box5498_1_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram35_run0 0 0 3 8 (157065249771694) false).map Grid.toRows)
private def box5498_1_gram35_left : Option (Grid 12) := box5498_1_gram35_leftRows.map Grid.ofRows
private theorem box5498_1_gram35_left_eq : splitChild? row5498Orientation.signs box5498_1_gram35_run0 0 0 3 8 (157065249771694) false = box5498_1_gram35_left := by decide +kernel

private def box5498_1_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram35_run0 0 0 3 8 (157065249771694) true).map Grid.toRows)
private def box5498_1_gram35_right : Option (Grid 12) := box5498_1_gram35_rightRows.map Grid.ofRows
private theorem box5498_1_gram35_right_eq : splitChild? row5498Orientation.signs box5498_1_gram35_run0 0 0 3 8 (157065249771694) true = box5498_1_gram35_right := by decide +kernel

private def box5498_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram35_left.bind (run row5498Orientation.signs 2 0x71838173))).map Grid.toRows)
private def box5498_1_gram36_run0 : Option (Grid 12) := box5498_1_gram36_run0Rows.map Grid.ofRows
private theorem box5498_1_gram36_run0_eq : (box5498_1_gram35_left.bind (run row5498Orientation.signs 2 0x71838173)) = box5498_1_gram36_run0 := by decide +kernel

private theorem box5498_1_gram36_run : box5498_1_gram35_left.bind (run row5498Orientation.signs 2 0x71838173) = box5498_1_gram36_run0 :=
  box5498_1_gram36_run0_eq

private def box5498_1_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram36_run0 0 0 2 8 (-157065249771695) false).map Grid.toRows)
private def box5498_1_gram36_left : Option (Grid 12) := box5498_1_gram36_leftRows.map Grid.ofRows
private theorem box5498_1_gram36_left_eq : splitChild? row5498Orientation.signs box5498_1_gram36_run0 0 0 2 8 (-157065249771695) false = box5498_1_gram36_left := by decide +kernel

private def box5498_1_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram36_run0 0 0 2 8 (-157065249771695) true).map Grid.toRows)
private def box5498_1_gram36_right : Option (Grid 12) := box5498_1_gram36_rightRows.map Grid.ofRows
private theorem box5498_1_gram36_right_eq : splitChild? row5498Orientation.signs box5498_1_gram36_run0 0 0 2 8 (-157065249771695) true = box5498_1_gram36_right := by decide +kernel

private def box5498_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram36_left.bind (run row5498Orientation.signs 1 0x8652))).map Grid.toRows)
private def box5498_1_gram37_run0 : Option (Grid 12) := box5498_1_gram37_run0Rows.map Grid.ofRows
private theorem box5498_1_gram37_run0_eq : (box5498_1_gram36_left.bind (run row5498Orientation.signs 1 0x8652)) = box5498_1_gram37_run0 := by decide +kernel

private theorem box5498_1_gram37_run : box5498_1_gram36_left.bind (run row5498Orientation.signs 1 0x8652) = box5498_1_gram37_run0 :=
  box5498_1_gram37_run0_eq

private def box5498_1_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram37_run0 0 0 2 3 (77388515816919) false).map Grid.toRows)
private def box5498_1_gram37_left : Option (Grid 12) := box5498_1_gram37_leftRows.map Grid.ofRows
private theorem box5498_1_gram37_left_eq : splitChild? row5498Orientation.signs box5498_1_gram37_run0 0 0 2 3 (77388515816919) false = box5498_1_gram37_left := by decide +kernel

private def box5498_1_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram37_run0 0 0 2 3 (77388515816919) true).map Grid.toRows)
private def box5498_1_gram37_right : Option (Grid 12) := box5498_1_gram37_rightRows.map Grid.ofRows
private theorem box5498_1_gram37_right_eq : splitChild? row5498Orientation.signs box5498_1_gram37_run0 0 0 2 3 (77388515816919) true = box5498_1_gram37_right := by decide +kernel

private def box5498_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram37_left.bind (run row5498Orientation.signs 8 0x32612130326161302130603232612130))).map Grid.toRows)
private def box5498_1_gram38_run0 : Option (Grid 12) := box5498_1_gram38_run0Rows.map Grid.ofRows
private theorem box5498_1_gram38_run0_eq : (box5498_1_gram37_left.bind (run row5498Orientation.signs 8 0x32612130326161302130603232612130)) = box5498_1_gram38_run0 := by decide +kernel

private theorem box5498_1_gram38_run : box5498_1_gram37_left.bind (run row5498Orientation.signs 8 0x32612130326161302130603232612130) = box5498_1_gram38_run0 :=
  box5498_1_gram38_run0_eq

private def box5498_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram38_run0 0 0 3 8 (133334497181351) false).map Grid.toRows)
private def box5498_1_gram38_left : Option (Grid 12) := box5498_1_gram38_leftRows.map Grid.ofRows
private theorem box5498_1_gram38_left_eq : splitChild? row5498Orientation.signs box5498_1_gram38_run0 0 0 3 8 (133334497181351) false = box5498_1_gram38_left := by decide +kernel

private def box5498_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram38_run0 0 0 3 8 (133334497181351) true).map Grid.toRows)
private def box5498_1_gram38_right : Option (Grid 12) := box5498_1_gram38_rightRows.map Grid.ofRows
private theorem box5498_1_gram38_right_eq : splitChild? row5498Orientation.signs box5498_1_gram38_run0 0 0 3 8 (133334497181351) true = box5498_1_gram38_right := by decide +kernel

private theorem box5498_1_gram39_run : box5498_1_gram38_left.bind (run row5498Orientation.signs 0 0x0) = box5498_1_gram38_left :=
  run_from_zero row5498Orientation.signs 0 box5498_1_gram38_left

private def box5498_1_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram38_left 0 0 2 8 (-180796002362037) false).map Grid.toRows)
private def box5498_1_gram39_left : Option (Grid 12) := box5498_1_gram39_leftRows.map Grid.ofRows
private theorem box5498_1_gram39_left_eq : splitChild? row5498Orientation.signs box5498_1_gram38_left 0 0 2 8 (-180796002362037) false = box5498_1_gram39_left := by decide +kernel

private def box5498_1_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram38_left 0 0 2 8 (-180796002362037) true).map Grid.toRows)
private def box5498_1_gram39_right : Option (Grid 12) := box5498_1_gram39_rightRows.map Grid.ofRows
private theorem box5498_1_gram39_right_eq : splitChild? row5498Orientation.signs box5498_1_gram38_left 0 0 2 8 (-180796002362037) true = box5498_1_gram39_right := by decide +kernel

private def box5498_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram39_left.bind (run row5498Orientation.signs 8 0x536265326530538775b050b7b5825362b0625062b283658286528632))).map Grid.toRows)
private def box5498_1_gram40_run0 : Option (Grid 12) := box5498_1_gram40_run0Rows.map Grid.ofRows
private theorem box5498_1_gram40_run0_eq : (box5498_1_gram39_left.bind (run row5498Orientation.signs 8 0x536265326530538775b050b7b5825362b0625062b283658286528632)) = box5498_1_gram40_run0 := by decide +kernel

private def box5498_1_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram40_run0.bind (run row5498Orientation.signs 6 0x536265326530538775b050b7))).map Grid.toRows)
private def box5498_1_gram40_run8 : Option (Grid 12) := box5498_1_gram40_run8Rows.map Grid.ofRows
private theorem box5498_1_gram40_run8_eq : (box5498_1_gram40_run0.bind (run row5498Orientation.signs 6 0x536265326530538775b050b7)) = box5498_1_gram40_run8 := by decide +kernel

private theorem box5498_1_gram40_run : box5498_1_gram39_left.bind (run row5498Orientation.signs 14 0x536265326530538775b050b7b5825362b0625062b283658286528632) = box5498_1_gram40_run8 :=
  run_from_eq row5498Orientation.signs 8 6 0x536265326530538775b050b7b5825362b0625062b283658286528632 box5498_1_gram40_run0_eq (box5498_1_gram40_run8_eq)

def box5498_1_gram40 : Tree 12 := .close 14 0x536265326530538775b050b7b5825362b0625062b283658286528632
private theorem box5498_1_gram40_checked : box5498_1_gram40.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram39_left = true :=
  Tree.checkToFrom_close_eq box5498_1_gram40_run (by decide +kernel)

private def box5498_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram39_right.bind (run row5498Orientation.signs 8 0x87537543538243525342432142b8b4875387b2857584b574748342835362438165828132))).map Grid.toRows)
private def box5498_1_gram41_run0 : Option (Grid 12) := box5498_1_gram41_run0Rows.map Grid.ofRows
private theorem box5498_1_gram41_run0_eq : (box5498_1_gram39_right.bind (run row5498Orientation.signs 8 0x87537543538243525342432142b8b4875387b2857584b574748342835362438165828132)) = box5498_1_gram41_run0 := by decide +kernel

private def box5498_1_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram41_run0.bind (run row5498Orientation.signs 8 0x87537543538243525342432142b8b4875387b285))).map Grid.toRows)
private def box5498_1_gram41_run8 : Option (Grid 12) := box5498_1_gram41_run8Rows.map Grid.ofRows
private theorem box5498_1_gram41_run8_eq : (box5498_1_gram41_run0.bind (run row5498Orientation.signs 8 0x87537543538243525342432142b8b4875387b285)) = box5498_1_gram41_run8 := by decide +kernel

private def box5498_1_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram41_run8.bind (run row5498Orientation.signs 2 0x87537543))).map Grid.toRows)
private def box5498_1_gram41_run16 : Option (Grid 12) := box5498_1_gram41_run16Rows.map Grid.ofRows
private theorem box5498_1_gram41_run16_eq : (box5498_1_gram41_run8.bind (run row5498Orientation.signs 2 0x87537543)) = box5498_1_gram41_run16 := by decide +kernel

private theorem box5498_1_gram41_run : box5498_1_gram39_right.bind (run row5498Orientation.signs 18 0x87537543538243525342432142b8b4875387b2857584b574748342835362438165828132) = box5498_1_gram41_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0x87537543538243525342432142b8b4875387b2857584b574748342835362438165828132 box5498_1_gram41_run0_eq (run_from_eq row5498Orientation.signs 8 2 0x87537543538243525342432142b8b4875387b285 box5498_1_gram41_run8_eq (box5498_1_gram41_run16_eq))

def box5498_1_gram41 : Tree 12 := .close 18 0x87537543538243525342432142b8b4875387b2857584b574748342835362438165828132
private theorem box5498_1_gram41_checked : box5498_1_gram41.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram39_right = true :=
  Tree.checkToFrom_close_eq box5498_1_gram41_run (by decide +kernel)

def box5498_1_gram39 : Tree 12 := .split 0 0x0 2 8 (-180796002362037) box5498_1_gram40 box5498_1_gram41
private theorem box5498_1_gram39_checked : box5498_1_gram39.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram38_left = true :=
  Tree.checkToFrom_split_eq box5498_1_gram39_run box5498_1_gram39_left_eq box5498_1_gram39_right_eq box5498_1_gram40_checked box5498_1_gram41_checked

private def box5498_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram38_right.bind (run row5498Orientation.signs 8 0xb261b241421042b821b6b184b4707483b162b06243814071403143877483b28371838173))).map Grid.toRows)
private def box5498_1_gram42_run0 : Option (Grid 12) := box5498_1_gram42_run0Rows.map Grid.ofRows
private theorem box5498_1_gram42_run0_eq : (box5498_1_gram38_right.bind (run row5498Orientation.signs 8 0xb261b241421042b821b6b184b4707483b162b06243814071403143877483b28371838173)) = box5498_1_gram42_run0 := by decide +kernel

private def box5498_1_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram42_run0.bind (run row5498Orientation.signs 8 0xb261b241421042b821b6b184b4707483b162b062))).map Grid.toRows)
private def box5498_1_gram42_run8 : Option (Grid 12) := box5498_1_gram42_run8Rows.map Grid.ofRows
private theorem box5498_1_gram42_run8_eq : (box5498_1_gram42_run0.bind (run row5498Orientation.signs 8 0xb261b241421042b821b6b184b4707483b162b062)) = box5498_1_gram42_run8 := by decide +kernel

private def box5498_1_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram42_run8.bind (run row5498Orientation.signs 2 0xb261b241))).map Grid.toRows)
private def box5498_1_gram42_run16 : Option (Grid 12) := box5498_1_gram42_run16Rows.map Grid.ofRows
private theorem box5498_1_gram42_run16_eq : (box5498_1_gram42_run8.bind (run row5498Orientation.signs 2 0xb261b241)) = box5498_1_gram42_run16 := by decide +kernel

private theorem box5498_1_gram42_run : box5498_1_gram38_right.bind (run row5498Orientation.signs 18 0xb261b241421042b821b6b184b4707483b162b06243814071403143877483b28371838173) = box5498_1_gram42_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0xb261b241421042b821b6b184b4707483b162b06243814071403143877483b28371838173 box5498_1_gram42_run0_eq (run_from_eq row5498Orientation.signs 8 2 0xb261b241421042b821b6b184b4707483b162b062 box5498_1_gram42_run8_eq (box5498_1_gram42_run16_eq))

def box5498_1_gram42 : Tree 12 := .close 18 0xb261b241421042b821b6b184b4707483b162b06243814071403143877483b28371838173
private theorem box5498_1_gram42_checked : box5498_1_gram42.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram38_right = true :=
  Tree.checkToFrom_close_eq box5498_1_gram42_run (by decide +kernel)

def box5498_1_gram38 : Tree 12 := .split 8 0x32612130326161302130603232612130 3 8 (133334497181351) box5498_1_gram39 box5498_1_gram42
private theorem box5498_1_gram38_checked : box5498_1_gram38.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram37_left = true :=
  Tree.checkToFrom_split_eq box5498_1_gram38_run box5498_1_gram38_left_eq box5498_1_gram38_right_eq box5498_1_gram39_checked box5498_1_gram42_checked

private def box5498_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram37_right.bind (run row5498Orientation.signs 7 0x3210b062603221303210b2832130))).map Grid.toRows)
private def box5498_1_gram43_run0 : Option (Grid 12) := box5498_1_gram43_run0Rows.map Grid.ofRows
private theorem box5498_1_gram43_run0_eq : (box5498_1_gram37_right.bind (run row5498Orientation.signs 7 0x3210b062603221303210b2832130)) = box5498_1_gram43_run0 := by decide +kernel

private theorem box5498_1_gram43_run : box5498_1_gram37_right.bind (run row5498Orientation.signs 7 0x3210b062603221303210b2832130) = box5498_1_gram43_run0 :=
  box5498_1_gram43_run0_eq

private def box5498_1_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram43_run0 0 0 3 8 (133334497181351) false).map Grid.toRows)
private def box5498_1_gram43_left : Option (Grid 12) := box5498_1_gram43_leftRows.map Grid.ofRows
private theorem box5498_1_gram43_left_eq : splitChild? row5498Orientation.signs box5498_1_gram43_run0 0 0 3 8 (133334497181351) false = box5498_1_gram43_left := by decide +kernel

private def box5498_1_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram43_run0 0 0 3 8 (133334497181351) true).map Grid.toRows)
private def box5498_1_gram43_right : Option (Grid 12) := box5498_1_gram43_rightRows.map Grid.ofRows
private theorem box5498_1_gram43_right_eq : splitChild? row5498Orientation.signs box5498_1_gram43_run0 0 0 3 8 (133334497181351) true = box5498_1_gram43_right := by decide +kernel

private theorem box5498_1_gram44_run : box5498_1_gram43_left.bind (run row5498Orientation.signs 0 0x0) = box5498_1_gram43_left :=
  run_from_zero row5498Orientation.signs 0 box5498_1_gram43_left

private def box5498_1_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram43_left 0 0 2 8 (-180796002362037) false).map Grid.toRows)
private def box5498_1_gram44_left : Option (Grid 12) := box5498_1_gram44_leftRows.map Grid.ofRows
private theorem box5498_1_gram44_left_eq : splitChild? row5498Orientation.signs box5498_1_gram43_left 0 0 2 8 (-180796002362037) false = box5498_1_gram44_left := by decide +kernel

private def box5498_1_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram43_left 0 0 2 8 (-180796002362037) true).map Grid.toRows)
private def box5498_1_gram44_right : Option (Grid 12) := box5498_1_gram44_rightRows.map Grid.ofRows
private theorem box5498_1_gram44_right_eq : splitChild? row5498Orientation.signs box5498_1_gram43_left 0 0 2 8 (-180796002362037) true = box5498_1_gram44_right := by decide +kernel

private def box5498_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram44_left.bind (run row5498Orientation.signs 8 0xb184b453432142b85387b4757483b582b3625362b162438175b8b283b5826582816286528632))).map Grid.toRows)
private def box5498_1_gram45_run0 : Option (Grid 12) := box5498_1_gram45_run0Rows.map Grid.ofRows
private theorem box5498_1_gram45_run0_eq : (box5498_1_gram44_left.bind (run row5498Orientation.signs 8 0xb184b453432142b85387b4757483b582b3625362b162438175b8b283b5826582816286528632)) = box5498_1_gram45_run0 := by decide +kernel

private def box5498_1_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram45_run0.bind (run row5498Orientation.signs 8 0xb184b453432142b85387b4757483b582b3625362b162))).map Grid.toRows)
private def box5498_1_gram45_run8 : Option (Grid 12) := box5498_1_gram45_run8Rows.map Grid.ofRows
private theorem box5498_1_gram45_run8_eq : (box5498_1_gram45_run0.bind (run row5498Orientation.signs 8 0xb184b453432142b85387b4757483b582b3625362b162)) = box5498_1_gram45_run8 := by decide +kernel

private def box5498_1_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram45_run8.bind (run row5498Orientation.signs 3 0xb184b4534321))).map Grid.toRows)
private def box5498_1_gram45_run16 : Option (Grid 12) := box5498_1_gram45_run16Rows.map Grid.ofRows
private theorem box5498_1_gram45_run16_eq : (box5498_1_gram45_run8.bind (run row5498Orientation.signs 3 0xb184b4534321)) = box5498_1_gram45_run16 := by decide +kernel

private theorem box5498_1_gram45_run : box5498_1_gram44_left.bind (run row5498Orientation.signs 19 0xb184b453432142b85387b4757483b582b3625362b162438175b8b283b5826582816286528632) = box5498_1_gram45_run16 :=
  run_from_eq row5498Orientation.signs 8 11 0xb184b453432142b85387b4757483b582b3625362b162438175b8b283b5826582816286528632 box5498_1_gram45_run0_eq (run_from_eq row5498Orientation.signs 8 3 0xb184b453432142b85387b4757483b582b3625362b162 box5498_1_gram45_run8_eq (box5498_1_gram45_run16_eq))

def box5498_1_gram45 : Tree 12 := .close 19 0xb184b453432142b85387b4757483b582b3625362b162438175b8b283b5826582816286528632
private theorem box5498_1_gram45_checked : box5498_1_gram45.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram44_left = true :=
  Tree.checkToFrom_close_eq box5498_1_gram45_run (by decide +kernel)

private def box5498_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram44_right.bind (run row5498Orientation.signs 8 0x543242514321512042b8538750637543536250626532b470538774835362438175b8b582658281628632))).map Grid.toRows)
private def box5498_1_gram46_run0 : Option (Grid 12) := box5498_1_gram46_run0Rows.map Grid.ofRows
private theorem box5498_1_gram46_run0_eq : (box5498_1_gram44_right.bind (run row5498Orientation.signs 8 0x543242514321512042b8538750637543536250626532b470538774835362438175b8b582658281628632)) = box5498_1_gram46_run0 := by decide +kernel

private def box5498_1_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram46_run0.bind (run row5498Orientation.signs 8 0x543242514321512042b8538750637543536250626532b4705387))).map Grid.toRows)
private def box5498_1_gram46_run8 : Option (Grid 12) := box5498_1_gram46_run8Rows.map Grid.ofRows
private theorem box5498_1_gram46_run8_eq : (box5498_1_gram46_run0.bind (run row5498Orientation.signs 8 0x543242514321512042b8538750637543536250626532b4705387)) = box5498_1_gram46_run8 := by decide +kernel

private def box5498_1_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram46_run8.bind (run row5498Orientation.signs 5 0x543242514321512042b8))).map Grid.toRows)
private def box5498_1_gram46_run16 : Option (Grid 12) := box5498_1_gram46_run16Rows.map Grid.ofRows
private theorem box5498_1_gram46_run16_eq : (box5498_1_gram46_run8.bind (run row5498Orientation.signs 5 0x543242514321512042b8)) = box5498_1_gram46_run16 := by decide +kernel

private theorem box5498_1_gram46_run : box5498_1_gram44_right.bind (run row5498Orientation.signs 21 0x543242514321512042b8538750637543536250626532b470538774835362438175b8b582658281628632) = box5498_1_gram46_run16 :=
  run_from_eq row5498Orientation.signs 8 13 0x543242514321512042b8538750637543536250626532b470538774835362438175b8b582658281628632 box5498_1_gram46_run0_eq (run_from_eq row5498Orientation.signs 8 5 0x543242514321512042b8538750637543536250626532b4705387 box5498_1_gram46_run8_eq (box5498_1_gram46_run16_eq))

def box5498_1_gram46 : Tree 12 := .close 21 0x543242514321512042b8538750637543536250626532b470538774835362438175b8b582658281628632
private theorem box5498_1_gram46_checked : box5498_1_gram46.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram44_right = true :=
  Tree.checkToFrom_close_eq box5498_1_gram46_run (by decide +kernel)

def box5498_1_gram44 : Tree 12 := .split 0 0x0 2 8 (-180796002362037) box5498_1_gram45 box5498_1_gram46
private theorem box5498_1_gram44_checked : box5498_1_gram44.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram43_left = true :=
  Tree.checkToFrom_split_eq box5498_1_gram44_run box5498_1_gram44_left_eq box5498_1_gram44_right_eq box5498_1_gram45_checked box5498_1_gram46_checked

private def box5498_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram43_right.bind (run row5498Orientation.signs 8 0xb1848173b470b162b062403143877483b283))).map Grid.toRows)
private def box5498_1_gram47_run0 : Option (Grid 12) := box5498_1_gram47_run0Rows.map Grid.ofRows
private theorem box5498_1_gram47_run0_eq : (box5498_1_gram43_right.bind (run row5498Orientation.signs 8 0xb1848173b470b162b062403143877483b283)) = box5498_1_gram47_run0 := by decide +kernel

private def box5498_1_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram47_run0.bind (run row5498Orientation.signs 1 0xb184))).map Grid.toRows)
private def box5498_1_gram47_run8 : Option (Grid 12) := box5498_1_gram47_run8Rows.map Grid.ofRows
private theorem box5498_1_gram47_run8_eq : (box5498_1_gram47_run0.bind (run row5498Orientation.signs 1 0xb184)) = box5498_1_gram47_run8 := by decide +kernel

private theorem box5498_1_gram47_run : box5498_1_gram43_right.bind (run row5498Orientation.signs 9 0xb1848173b470b162b062403143877483b283) = box5498_1_gram47_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0xb1848173b470b162b062403143877483b283 box5498_1_gram47_run0_eq (box5498_1_gram47_run8_eq)

def box5498_1_gram47 : Tree 12 := .close 9 0xb1848173b470b162b062403143877483b283
private theorem box5498_1_gram47_checked : box5498_1_gram47.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram43_right = true :=
  Tree.checkToFrom_close_eq box5498_1_gram47_run (by decide +kernel)

def box5498_1_gram43 : Tree 12 := .split 7 0x3210b062603221303210b2832130 3 8 (133334497181351) box5498_1_gram44 box5498_1_gram47
private theorem box5498_1_gram43_checked : box5498_1_gram43.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram37_right = true :=
  Tree.checkToFrom_split_eq box5498_1_gram43_run box5498_1_gram43_left_eq box5498_1_gram43_right_eq box5498_1_gram44_checked box5498_1_gram47_checked

def box5498_1_gram37 : Tree 12 := .split 1 0x8652 2 3 (77388515816919) box5498_1_gram38 box5498_1_gram43
private theorem box5498_1_gram37_checked : box5498_1_gram37.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram36_left = true :=
  Tree.checkToFrom_split_eq box5498_1_gram37_run box5498_1_gram37_left_eq box5498_1_gram37_right_eq box5498_1_gram38_checked box5498_1_gram43_checked

private def box5498_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram36_right.bind (run row5498Orientation.signs 1 0x8162))).map Grid.toRows)
private def box5498_1_gram48_run0 : Option (Grid 12) := box5498_1_gram48_run0Rows.map Grid.ofRows
private theorem box5498_1_gram48_run0_eq : (box5498_1_gram36_right.bind (run row5498Orientation.signs 1 0x8162)) = box5498_1_gram48_run0 := by decide +kernel

private theorem box5498_1_gram48_run : box5498_1_gram36_right.bind (run row5498Orientation.signs 1 0x8162) = box5498_1_gram48_run0 :=
  box5498_1_gram48_run0_eq

private def box5498_1_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram48_run0 0 0 2 3 (77388515816919) false).map Grid.toRows)
private def box5498_1_gram48_left : Option (Grid 12) := box5498_1_gram48_leftRows.map Grid.ofRows
private theorem box5498_1_gram48_left_eq : splitChild? row5498Orientation.signs box5498_1_gram48_run0 0 0 2 3 (77388515816919) false = box5498_1_gram48_left := by decide +kernel

private def box5498_1_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram48_run0 0 0 2 3 (77388515816919) true).map Grid.toRows)
private def box5498_1_gram48_right : Option (Grid 12) := box5498_1_gram48_rightRows.map Grid.ofRows
private theorem box5498_1_gram48_right_eq : splitChild? row5498Orientation.signs box5498_1_gram48_run0 0 0 2 3 (77388515816919) true = box5498_1_gram48_right := by decide +kernel

private def box5498_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram48_left.bind (run row5498Orientation.signs 8 0xb763b372723121307620328772857231754050626032403174836582438181322130))).map Grid.toRows)
private def box5498_1_gram49_run0 : Option (Grid 12) := box5498_1_gram49_run0Rows.map Grid.ofRows
private theorem box5498_1_gram49_run0_eq : (box5498_1_gram48_left.bind (run row5498Orientation.signs 8 0xb763b372723121307620328772857231754050626032403174836582438181322130)) = box5498_1_gram49_run0 := by decide +kernel

private def box5498_1_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram49_run0.bind (run row5498Orientation.signs 8 0xb763b3727231213076203287728572317540))).map Grid.toRows)
private def box5498_1_gram49_run8 : Option (Grid 12) := box5498_1_gram49_run8Rows.map Grid.ofRows
private theorem box5498_1_gram49_run8_eq : (box5498_1_gram49_run0.bind (run row5498Orientation.signs 8 0xb763b3727231213076203287728572317540)) = box5498_1_gram49_run8 := by decide +kernel

private def box5498_1_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram49_run8.bind (run row5498Orientation.signs 1 0xb763))).map Grid.toRows)
private def box5498_1_gram49_run16 : Option (Grid 12) := box5498_1_gram49_run16Rows.map Grid.ofRows
private theorem box5498_1_gram49_run16_eq : (box5498_1_gram49_run8.bind (run row5498Orientation.signs 1 0xb763)) = box5498_1_gram49_run16 := by decide +kernel

private theorem box5498_1_gram49_run : box5498_1_gram48_left.bind (run row5498Orientation.signs 17 0xb763b372723121307620328772857231754050626032403174836582438181322130) = box5498_1_gram49_run16 :=
  run_from_eq row5498Orientation.signs 8 9 0xb763b372723121307620328772857231754050626032403174836582438181322130 box5498_1_gram49_run0_eq (run_from_eq row5498Orientation.signs 8 1 0xb763b3727231213076203287728572317540 box5498_1_gram49_run8_eq (box5498_1_gram49_run16_eq))

def box5498_1_gram49 : Tree 12 := .close 17 0xb763b372723121307620328772857231754050626032403174836582438181322130
private theorem box5498_1_gram49_checked : box5498_1_gram49.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram48_left = true :=
  Tree.checkToFrom_close_eq box5498_1_gram49_run (by decide +kernel)

private def box5498_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram48_right.bind (run row5498Orientation.signs 8 0x742174804270421042b8728570637132b27176217480b47075402130728572614031748075407483b0638062506260324381803140313210b1949184816286324381213032106582816286322130))).map Grid.toRows)
private def box5498_1_gram50_run0 : Option (Grid 12) := box5498_1_gram50_run0Rows.map Grid.ofRows
private theorem box5498_1_gram50_run0_eq : (box5498_1_gram48_right.bind (run row5498Orientation.signs 8 0x742174804270421042b8728570637132b27176217480b47075402130728572614031748075407483b0638062506260324381803140313210b1949184816286324381213032106582816286322130)) = box5498_1_gram50_run0 := by decide +kernel

private def box5498_1_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram50_run0.bind (run row5498Orientation.signs 8 0x742174804270421042b8728570637132b27176217480b47075402130728572614031748075407483b0638062506260324381803140313210b19491848162))).map Grid.toRows)
private def box5498_1_gram50_run8 : Option (Grid 12) := box5498_1_gram50_run8Rows.map Grid.ofRows
private theorem box5498_1_gram50_run8_eq : (box5498_1_gram50_run0.bind (run row5498Orientation.signs 8 0x742174804270421042b8728570637132b27176217480b47075402130728572614031748075407483b0638062506260324381803140313210b19491848162)) = box5498_1_gram50_run8 := by decide +kernel

private def box5498_1_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram50_run8.bind (run row5498Orientation.signs 8 0x742174804270421042b8728570637132b27176217480b47075402130728572614031748075407483b06380625062))).map Grid.toRows)
private def box5498_1_gram50_run16 : Option (Grid 12) := box5498_1_gram50_run16Rows.map Grid.ofRows
private theorem box5498_1_gram50_run16_eq : (box5498_1_gram50_run8.bind (run row5498Orientation.signs 8 0x742174804270421042b8728570637132b27176217480b47075402130728572614031748075407483b06380625062)) = box5498_1_gram50_run16 := by decide +kernel

private def box5498_1_gram50_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram50_run16.bind (run row5498Orientation.signs 8 0x742174804270421042b8728570637132b27176217480b470754021307285))).map Grid.toRows)
private def box5498_1_gram50_run24 : Option (Grid 12) := box5498_1_gram50_run24Rows.map Grid.ofRows
private theorem box5498_1_gram50_run24_eq : (box5498_1_gram50_run16.bind (run row5498Orientation.signs 8 0x742174804270421042b8728570637132b27176217480b470754021307285)) = box5498_1_gram50_run24 := by decide +kernel

private def box5498_1_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram50_run24.bind (run row5498Orientation.signs 7 0x742174804270421042b872857063))).map Grid.toRows)
private def box5498_1_gram50_run32 : Option (Grid 12) := box5498_1_gram50_run32Rows.map Grid.ofRows
private theorem box5498_1_gram50_run32_eq : (box5498_1_gram50_run24.bind (run row5498Orientation.signs 7 0x742174804270421042b872857063)) = box5498_1_gram50_run32 := by decide +kernel

private theorem box5498_1_gram50_run : box5498_1_gram48_right.bind (run row5498Orientation.signs 39 0x742174804270421042b8728570637132b27176217480b47075402130728572614031748075407483b0638062506260324381803140313210b1949184816286324381213032106582816286322130) = box5498_1_gram50_run32 :=
  run_from_eq row5498Orientation.signs 8 31 0x742174804270421042b8728570637132b27176217480b47075402130728572614031748075407483b0638062506260324381803140313210b1949184816286324381213032106582816286322130 box5498_1_gram50_run0_eq (run_from_eq row5498Orientation.signs 8 23 0x742174804270421042b8728570637132b27176217480b47075402130728572614031748075407483b0638062506260324381803140313210b19491848162 box5498_1_gram50_run8_eq (run_from_eq row5498Orientation.signs 8 15 0x742174804270421042b8728570637132b27176217480b47075402130728572614031748075407483b06380625062 box5498_1_gram50_run16_eq (run_from_eq row5498Orientation.signs 8 7 0x742174804270421042b8728570637132b27176217480b470754021307285 box5498_1_gram50_run24_eq (box5498_1_gram50_run32_eq))))

def box5498_1_gram50 : Tree 12 := .close 39 0x742174804270421042b8728570637132b27176217480b47075402130728572614031748075407483b0638062506260324381803140313210b1949184816286324381213032106582816286322130
private theorem box5498_1_gram50_checked : box5498_1_gram50.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram48_right = true :=
  Tree.checkToFrom_close_eq box5498_1_gram50_run (by decide +kernel)

def box5498_1_gram48 : Tree 12 := .split 1 0x8162 2 3 (77388515816919) box5498_1_gram49 box5498_1_gram50
private theorem box5498_1_gram48_checked : box5498_1_gram48.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram36_right = true :=
  Tree.checkToFrom_split_eq box5498_1_gram48_run box5498_1_gram48_left_eq box5498_1_gram48_right_eq box5498_1_gram49_checked box5498_1_gram50_checked

def box5498_1_gram36 : Tree 12 := .split 2 0x71838173 2 8 (-157065249771695) box5498_1_gram37 box5498_1_gram48
private theorem box5498_1_gram36_checked : box5498_1_gram36.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram35_left = true :=
  Tree.checkToFrom_split_eq box5498_1_gram36_run box5498_1_gram36_left_eq box5498_1_gram36_right_eq box5498_1_gram37_checked box5498_1_gram48_checked

private def box5498_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram35_right.bind (run row5498Orientation.signs 8 0x21b6b184b271b47021307285b18474836173b16232614031b47075404310b083b173b06280314031b3874387b28371838173))).map Grid.toRows)
private def box5498_1_gram51_run0 : Option (Grid 12) := box5498_1_gram51_run0Rows.map Grid.ofRows
private theorem box5498_1_gram51_run0_eq : (box5498_1_gram35_right.bind (run row5498Orientation.signs 8 0x21b6b184b271b47021307285b18474836173b16232614031b47075404310b083b173b06280314031b3874387b28371838173)) = box5498_1_gram51_run0 := by decide +kernel

private def box5498_1_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram51_run0.bind (run row5498Orientation.signs 8 0x21b6b184b271b47021307285b18474836173b16232614031b47075404310b083b173))).map Grid.toRows)
private def box5498_1_gram51_run8 : Option (Grid 12) := box5498_1_gram51_run8Rows.map Grid.ofRows
private theorem box5498_1_gram51_run8_eq : (box5498_1_gram51_run0.bind (run row5498Orientation.signs 8 0x21b6b184b271b47021307285b18474836173b16232614031b47075404310b083b173)) = box5498_1_gram51_run8 := by decide +kernel

private def box5498_1_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram51_run8.bind (run row5498Orientation.signs 8 0x21b6b184b271b47021307285b18474836173))).map Grid.toRows)
private def box5498_1_gram51_run16 : Option (Grid 12) := box5498_1_gram51_run16Rows.map Grid.ofRows
private theorem box5498_1_gram51_run16_eq : (box5498_1_gram51_run8.bind (run row5498Orientation.signs 8 0x21b6b184b271b47021307285b18474836173)) = box5498_1_gram51_run16 := by decide +kernel

private def box5498_1_gram51_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram51_run16.bind (run row5498Orientation.signs 1 0x21b6))).map Grid.toRows)
private def box5498_1_gram51_run24 : Option (Grid 12) := box5498_1_gram51_run24Rows.map Grid.ofRows
private theorem box5498_1_gram51_run24_eq : (box5498_1_gram51_run16.bind (run row5498Orientation.signs 1 0x21b6)) = box5498_1_gram51_run24 := by decide +kernel

private theorem box5498_1_gram51_run : box5498_1_gram35_right.bind (run row5498Orientation.signs 25 0x21b6b184b271b47021307285b18474836173b16232614031b47075404310b083b173b06280314031b3874387b28371838173) = box5498_1_gram51_run24 :=
  run_from_eq row5498Orientation.signs 8 17 0x21b6b184b271b47021307285b18474836173b16232614031b47075404310b083b173b06280314031b3874387b28371838173 box5498_1_gram51_run0_eq (run_from_eq row5498Orientation.signs 8 9 0x21b6b184b271b47021307285b18474836173b16232614031b47075404310b083b173 box5498_1_gram51_run8_eq (run_from_eq row5498Orientation.signs 8 1 0x21b6b184b271b47021307285b18474836173 box5498_1_gram51_run16_eq (box5498_1_gram51_run24_eq)))

def box5498_1_gram51 : Tree 12 := .close 25 0x21b6b184b271b47021307285b18474836173b16232614031b47075404310b083b173b06280314031b3874387b28371838173
private theorem box5498_1_gram51_checked : box5498_1_gram51.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram35_right = true :=
  Tree.checkToFrom_close_eq box5498_1_gram51_run (by decide +kernel)

def box5498_1_gram35 : Tree 12 := .split 1 0x8673 3 8 (157065249771694) box5498_1_gram36 box5498_1_gram51
private theorem box5498_1_gram35_checked : box5498_1_gram35.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box5498_1_gram35_run box5498_1_gram35_left_eq box5498_1_gram35_right_eq box5498_1_gram36_checked box5498_1_gram51_checked

def box5498_1_gram1 : Tree 12 := .split 3 0x726350626032 3 8 (109603744591009) box5498_1_gram2 box5498_1_gram35
private theorem box5498_1_gram1_checked : box5498_1_gram1.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box5498_1_gram1_run box5498_1_gram1_left_eq box5498_1_gram1_right_eq box5498_1_gram2_checked box5498_1_gram35_checked

private def box5498_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram0_right.bind (run row5498Orientation.signs 8 0x21303210726350626032213032103261213032103261213032104285326121303210))).map Grid.toRows)
private def box5498_1_gram52_run0 : Option (Grid 12) := box5498_1_gram52_run0Rows.map Grid.ofRows
private theorem box5498_1_gram52_run0_eq : (box5498_1_gram0_right.bind (run row5498Orientation.signs 8 0x21303210726350626032213032103261213032103261213032104285326121303210)) = box5498_1_gram52_run0 := by decide +kernel

private def box5498_1_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram52_run0.bind (run row5498Orientation.signs 8 0x213032107263506260322130321032612130))).map Grid.toRows)
private def box5498_1_gram52_run8 : Option (Grid 12) := box5498_1_gram52_run8Rows.map Grid.ofRows
private theorem box5498_1_gram52_run8_eq : (box5498_1_gram52_run0.bind (run row5498Orientation.signs 8 0x213032107263506260322130321032612130)) = box5498_1_gram52_run8 := by decide +kernel

private def box5498_1_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram52_run8.bind (run row5498Orientation.signs 1 0x2130))).map Grid.toRows)
private def box5498_1_gram52_run16 : Option (Grid 12) := box5498_1_gram52_run16Rows.map Grid.ofRows
private theorem box5498_1_gram52_run16_eq : (box5498_1_gram52_run8.bind (run row5498Orientation.signs 1 0x2130)) = box5498_1_gram52_run16 := by decide +kernel

private theorem box5498_1_gram52_run : box5498_1_gram0_right.bind (run row5498Orientation.signs 17 0x21303210726350626032213032103261213032103261213032104285326121303210) = box5498_1_gram52_run16 :=
  run_from_eq row5498Orientation.signs 8 9 0x21303210726350626032213032103261213032103261213032104285326121303210 box5498_1_gram52_run0_eq (run_from_eq row5498Orientation.signs 8 1 0x213032107263506260322130321032612130 box5498_1_gram52_run8_eq (box5498_1_gram52_run16_eq))

private def box5498_1_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram52_run16 0 0 3 8 (109603744591009) false).map Grid.toRows)
private def box5498_1_gram52_left : Option (Grid 12) := box5498_1_gram52_leftRows.map Grid.ofRows
private theorem box5498_1_gram52_left_eq : splitChild? row5498Orientation.signs box5498_1_gram52_run16 0 0 3 8 (109603744591009) false = box5498_1_gram52_left := by decide +kernel

private def box5498_1_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram52_run16 0 0 3 8 (109603744591009) true).map Grid.toRows)
private def box5498_1_gram52_right : Option (Grid 12) := box5498_1_gram52_rightRows.map Grid.ofRows
private theorem box5498_1_gram52_right_eq : splitChild? row5498Orientation.signs box5498_1_gram52_run16 0 0 3 8 (109603744591009) true = box5498_1_gram52_right := by decide +kernel

private def box5498_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram52_left.bind (run row5498Orientation.signs 1 0x8132))).map Grid.toRows)
private def box5498_1_gram53_run0 : Option (Grid 12) := box5498_1_gram53_run0Rows.map Grid.ofRows
private theorem box5498_1_gram53_run0_eq : (box5498_1_gram52_left.bind (run row5498Orientation.signs 1 0x8132)) = box5498_1_gram53_run0 := by decide +kernel

private theorem box5498_1_gram53_run : box5498_1_gram52_left.bind (run row5498Orientation.signs 1 0x8132) = box5498_1_gram53_run0 :=
  box5498_1_gram53_run0_eq

private def box5498_1_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram53_run0 0 0 2 8 (-62142239410325) false).map Grid.toRows)
private def box5498_1_gram53_left : Option (Grid 12) := box5498_1_gram53_leftRows.map Grid.ofRows
private theorem box5498_1_gram53_left_eq : splitChild? row5498Orientation.signs box5498_1_gram53_run0 0 0 2 8 (-62142239410325) false = box5498_1_gram53_left := by decide +kernel

private def box5498_1_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram53_run0 0 0 2 8 (-62142239410325) true).map Grid.toRows)
private def box5498_1_gram53_right : Option (Grid 12) := box5498_1_gram53_rightRows.map Grid.ofRows
private theorem box5498_1_gram53_right_eq : splitChild? row5498Orientation.signs box5498_1_gram53_run0 0 0 2 8 (-62142239410325) true = box5498_1_gram53_right := by decide +kernel

private def box5498_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram53_left.bind (run row5498Orientation.signs 1 0x8062))).map Grid.toRows)
private def box5498_1_gram54_run0 : Option (Grid 12) := box5498_1_gram54_run0Rows.map Grid.ofRows
private theorem box5498_1_gram54_run0_eq : (box5498_1_gram53_left.bind (run row5498Orientation.signs 1 0x8062)) = box5498_1_gram54_run0 := by decide +kernel

private theorem box5498_1_gram54_run : box5498_1_gram53_left.bind (run row5498Orientation.signs 1 0x8062) = box5498_1_gram54_run0 :=
  box5498_1_gram54_run0_eq

private def box5498_1_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram54_run0 0 0 3 8 (62142239410324) false).map Grid.toRows)
private def box5498_1_gram54_left : Option (Grid 12) := box5498_1_gram54_leftRows.map Grid.ofRows
private theorem box5498_1_gram54_left_eq : splitChild? row5498Orientation.signs box5498_1_gram54_run0 0 0 3 8 (62142239410324) false = box5498_1_gram54_left := by decide +kernel

private def box5498_1_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram54_run0 0 0 3 8 (62142239410324) true).map Grid.toRows)
private def box5498_1_gram54_right : Option (Grid 12) := box5498_1_gram54_rightRows.map Grid.ofRows
private theorem box5498_1_gram54_right_eq : splitChild? row5498Orientation.signs box5498_1_gram54_run0 0 0 3 8 (62142239410324) true = box5498_1_gram54_right := by decide +kernel

private def box5498_1_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram54_left.bind (run row5498Orientation.signs 8 0x807280628632723132808230728575a47483718380734381))).map Grid.toRows)
private def box5498_1_gram55_run0 : Option (Grid 12) := box5498_1_gram55_run0Rows.map Grid.ofRows
private theorem box5498_1_gram55_run0_eq : (box5498_1_gram54_left.bind (run row5498Orientation.signs 8 0x807280628632723132808230728575a47483718380734381)) = box5498_1_gram55_run0 := by decide +kernel

private def box5498_1_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram55_run0.bind (run row5498Orientation.signs 4 0x8072806286327231))).map Grid.toRows)
private def box5498_1_gram55_run8 : Option (Grid 12) := box5498_1_gram55_run8Rows.map Grid.ofRows
private theorem box5498_1_gram55_run8_eq : (box5498_1_gram55_run0.bind (run row5498Orientation.signs 4 0x8072806286327231)) = box5498_1_gram55_run8 := by decide +kernel

private theorem box5498_1_gram55_run : box5498_1_gram54_left.bind (run row5498Orientation.signs 12 0x807280628632723132808230728575a47483718380734381) = box5498_1_gram55_run8 :=
  run_from_eq row5498Orientation.signs 8 4 0x807280628632723132808230728575a47483718380734381 box5498_1_gram55_run0_eq (box5498_1_gram55_run8_eq)

def box5498_1_gram55 : Tree 12 := .close 12 0x807280628632723132808230728575a47483718380734381
private theorem box5498_1_gram55_checked : box5498_1_gram55.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram54_left = true :=
  Tree.checkToFrom_close_eq box5498_1_gram55_run (by decide +kernel)

private def box5498_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram54_right.bind (run row5498Orientation.signs 8 0x728572833241823172318321754021307483428371835062603232414031428343818132))).map Grid.toRows)
private def box5498_1_gram56_run0 : Option (Grid 12) := box5498_1_gram56_run0Rows.map Grid.ofRows
private theorem box5498_1_gram56_run0_eq : (box5498_1_gram54_right.bind (run row5498Orientation.signs 8 0x728572833241823172318321754021307483428371835062603232414031428343818132)) = box5498_1_gram56_run0 := by decide +kernel

private def box5498_1_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram56_run0.bind (run row5498Orientation.signs 8 0x7285728332418231723183217540213074834283))).map Grid.toRows)
private def box5498_1_gram56_run8 : Option (Grid 12) := box5498_1_gram56_run8Rows.map Grid.ofRows
private theorem box5498_1_gram56_run8_eq : (box5498_1_gram56_run0.bind (run row5498Orientation.signs 8 0x7285728332418231723183217540213074834283)) = box5498_1_gram56_run8 := by decide +kernel

private def box5498_1_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram56_run8.bind (run row5498Orientation.signs 2 0x72857283))).map Grid.toRows)
private def box5498_1_gram56_run16 : Option (Grid 12) := box5498_1_gram56_run16Rows.map Grid.ofRows
private theorem box5498_1_gram56_run16_eq : (box5498_1_gram56_run8.bind (run row5498Orientation.signs 2 0x72857283)) = box5498_1_gram56_run16 := by decide +kernel

private theorem box5498_1_gram56_run : box5498_1_gram54_right.bind (run row5498Orientation.signs 18 0x728572833241823172318321754021307483428371835062603232414031428343818132) = box5498_1_gram56_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0x728572833241823172318321754021307483428371835062603232414031428343818132 box5498_1_gram56_run0_eq (run_from_eq row5498Orientation.signs 8 2 0x7285728332418231723183217540213074834283 box5498_1_gram56_run8_eq (box5498_1_gram56_run16_eq))

def box5498_1_gram56 : Tree 12 := .close 18 0x728572833241823172318321754021307483428371835062603232414031428343818132
private theorem box5498_1_gram56_checked : box5498_1_gram56.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram54_right = true :=
  Tree.checkToFrom_close_eq box5498_1_gram56_run (by decide +kernel)

def box5498_1_gram54 : Tree 12 := .split 1 0x8062 3 8 (62142239410324) box5498_1_gram55 box5498_1_gram56
private theorem box5498_1_gram54_checked : box5498_1_gram54.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram53_left = true :=
  Tree.checkToFrom_split_eq box5498_1_gram54_run box5498_1_gram54_left_eq box5498_1_gram54_right_eq box5498_1_gram55_checked box5498_1_gram56_checked

private def box5498_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram53_right.bind (run row5498Orientation.signs 8 0x5420421050874283807375828062863243817231832132807285428571838073805281328321))).map Grid.toRows)
private def box5498_1_gram57_run0 : Option (Grid 12) := box5498_1_gram57_run0Rows.map Grid.ofRows
private theorem box5498_1_gram57_run0_eq : (box5498_1_gram53_right.bind (run row5498Orientation.signs 8 0x5420421050874283807375828062863243817231832132807285428571838073805281328321)) = box5498_1_gram57_run0 := by decide +kernel

private def box5498_1_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram57_run0.bind (run row5498Orientation.signs 8 0x54204210508742838073758280628632438172318321))).map Grid.toRows)
private def box5498_1_gram57_run8 : Option (Grid 12) := box5498_1_gram57_run8Rows.map Grid.ofRows
private theorem box5498_1_gram57_run8_eq : (box5498_1_gram57_run0.bind (run row5498Orientation.signs 8 0x54204210508742838073758280628632438172318321)) = box5498_1_gram57_run8 := by decide +kernel

private def box5498_1_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram57_run8.bind (run row5498Orientation.signs 3 0x542042105087))).map Grid.toRows)
private def box5498_1_gram57_run16 : Option (Grid 12) := box5498_1_gram57_run16Rows.map Grid.ofRows
private theorem box5498_1_gram57_run16_eq : (box5498_1_gram57_run8.bind (run row5498Orientation.signs 3 0x542042105087)) = box5498_1_gram57_run16 := by decide +kernel

private theorem box5498_1_gram57_run : box5498_1_gram53_right.bind (run row5498Orientation.signs 19 0x5420421050874283807375828062863243817231832132807285428571838073805281328321) = box5498_1_gram57_run16 :=
  run_from_eq row5498Orientation.signs 8 11 0x5420421050874283807375828062863243817231832132807285428571838073805281328321 box5498_1_gram57_run0_eq (run_from_eq row5498Orientation.signs 8 3 0x54204210508742838073758280628632438172318321 box5498_1_gram57_run8_eq (box5498_1_gram57_run16_eq))

def box5498_1_gram57 : Tree 12 := .close 19 0x5420421050874283807375828062863243817231832132807285428571838073805281328321
private theorem box5498_1_gram57_checked : box5498_1_gram57.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram53_right = true :=
  Tree.checkToFrom_close_eq box5498_1_gram57_run (by decide +kernel)

def box5498_1_gram53 : Tree 12 := .split 1 0x8132 2 8 (-62142239410325) box5498_1_gram54 box5498_1_gram57
private theorem box5498_1_gram53_checked : box5498_1_gram53.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram52_left = true :=
  Tree.checkToFrom_split_eq box5498_1_gram53_run box5498_1_gram53_left_eq box5498_1_gram53_right_eq box5498_1_gram54_checked box5498_1_gram57_checked

private def box5498_1_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram52_right.bind (run row5498Orientation.signs 1 0x8173))).map Grid.toRows)
private def box5498_1_gram58_run0 : Option (Grid 12) := box5498_1_gram58_run0Rows.map Grid.ofRows
private theorem box5498_1_gram58_run0_eq : (box5498_1_gram52_right.bind (run row5498Orientation.signs 1 0x8173)) = box5498_1_gram58_run0 := by decide +kernel

private theorem box5498_1_gram58_run : box5498_1_gram52_right.bind (run row5498Orientation.signs 1 0x8173) = box5498_1_gram58_run0 :=
  box5498_1_gram58_run0_eq

private def box5498_1_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram58_run0 0 0 2 8 (-62142239410325) false).map Grid.toRows)
private def box5498_1_gram58_left : Option (Grid 12) := box5498_1_gram58_leftRows.map Grid.ofRows
private theorem box5498_1_gram58_left_eq : splitChild? row5498Orientation.signs box5498_1_gram58_run0 0 0 2 8 (-62142239410325) false = box5498_1_gram58_left := by decide +kernel

private def box5498_1_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram58_run0 0 0 2 8 (-62142239410325) true).map Grid.toRows)
private def box5498_1_gram58_right : Option (Grid 12) := box5498_1_gram58_rightRows.map Grid.ofRows
private theorem box5498_1_gram58_right_eq : splitChild? row5498Orientation.signs box5498_1_gram58_run0 0 0 2 8 (-62142239410325) true = box5498_1_gram58_right := by decide +kernel

private def box5498_1_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram58_left.bind (run row5498Orientation.signs 4 0x7285816280628632))).map Grid.toRows)
private def box5498_1_gram59_run0 : Option (Grid 12) := box5498_1_gram59_run0Rows.map Grid.ofRows
private theorem box5498_1_gram59_run0_eq : (box5498_1_gram58_left.bind (run row5498Orientation.signs 4 0x7285816280628632)) = box5498_1_gram59_run0 := by decide +kernel

private theorem box5498_1_gram59_run : box5498_1_gram58_left.bind (run row5498Orientation.signs 4 0x7285816280628632) = box5498_1_gram59_run0 :=
  box5498_1_gram59_run0_eq

private def box5498_1_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram59_run0 0 0 3 8 (157065249771694) false).map Grid.toRows)
private def box5498_1_gram59_left : Option (Grid 12) := box5498_1_gram59_leftRows.map Grid.ofRows
private theorem box5498_1_gram59_left_eq : splitChild? row5498Orientation.signs box5498_1_gram59_run0 0 0 3 8 (157065249771694) false = box5498_1_gram59_left := by decide +kernel

private def box5498_1_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_1_gram59_run0 0 0 3 8 (157065249771694) true).map Grid.toRows)
private def box5498_1_gram59_right : Option (Grid 12) := box5498_1_gram59_rightRows.map Grid.ofRows
private theorem box5498_1_gram59_right_eq : splitChild? row5498Orientation.signs box5498_1_gram59_run0 0 0 3 8 (157065249771694) true = box5498_1_gram59_right := by decide +kernel

private def box5498_1_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram59_left.bind (run row5498Orientation.signs 8 0x714271324281427142517241823174217480213051204210321032877285507471838062514286328132726182318321748075402130321032877285758450628132603272614031432174802130421032103287806272614031863021303287748343817261803171838132))).map Grid.toRows)
private def box5498_1_gram60_run0 : Option (Grid 12) := box5498_1_gram60_run0Rows.map Grid.ofRows
private theorem box5498_1_gram60_run0_eq : (box5498_1_gram59_left.bind (run row5498Orientation.signs 8 0x714271324281427142517241823174217480213051204210321032877285507471838062514286328132726182318321748075402130321032877285758450628132603272614031432174802130421032103287806272614031863021303287748343817261803171838132)) = box5498_1_gram60_run0 := by decide +kernel

private def box5498_1_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram60_run0.bind (run row5498Orientation.signs 8 0x7142713242814271425172418231742174802130512042103210328772855074718380625142863281327261823183217480754021303210328772857584506281326032726140314321748021304210321032878062726140318630))).map Grid.toRows)
private def box5498_1_gram60_run8 : Option (Grid 12) := box5498_1_gram60_run8Rows.map Grid.ofRows
private theorem box5498_1_gram60_run8_eq : (box5498_1_gram60_run0.bind (run row5498Orientation.signs 8 0x7142713242814271425172418231742174802130512042103210328772855074718380625142863281327261823183217480754021303210328772857584506281326032726140314321748021304210321032878062726140318630)) = box5498_1_gram60_run8 := by decide +kernel

private def box5498_1_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram60_run8.bind (run row5498Orientation.signs 8 0x71427132428142714251724182317421748021305120421032103287728550747183806251428632813272618231832174807540213032103287728575845062813260327261403143217480))).map Grid.toRows)
private def box5498_1_gram60_run16 : Option (Grid 12) := box5498_1_gram60_run16Rows.map Grid.ofRows
private theorem box5498_1_gram60_run16_eq : (box5498_1_gram60_run8.bind (run row5498Orientation.signs 8 0x71427132428142714251724182317421748021305120421032103287728550747183806251428632813272618231832174807540213032103287728575845062813260327261403143217480)) = box5498_1_gram60_run16 := by decide +kernel

private def box5498_1_gram60_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram60_run16.bind (run row5498Orientation.signs 8 0x714271324281427142517241823174217480213051204210321032877285507471838062514286328132726182318321748075402130321032877285))).map Grid.toRows)
private def box5498_1_gram60_run24 : Option (Grid 12) := box5498_1_gram60_run24Rows.map Grid.ofRows
private theorem box5498_1_gram60_run24_eq : (box5498_1_gram60_run16.bind (run row5498Orientation.signs 8 0x714271324281427142517241823174217480213051204210321032877285507471838062514286328132726182318321748075402130321032877285)) = box5498_1_gram60_run24 := by decide +kernel

private def box5498_1_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram60_run24.bind (run row5498Orientation.signs 8 0x7142713242814271425172418231742174802130512042103210328772855074718380625142863281327261))).map Grid.toRows)
private def box5498_1_gram60_run32 : Option (Grid 12) := box5498_1_gram60_run32Rows.map Grid.ofRows
private theorem box5498_1_gram60_run32_eq : (box5498_1_gram60_run24.bind (run row5498Orientation.signs 8 0x7142713242814271425172418231742174802130512042103210328772855074718380625142863281327261)) = box5498_1_gram60_run32 := by decide +kernel

private def box5498_1_gram60_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram60_run32.bind (run row5498Orientation.signs 8 0x71427132428142714251724182317421748021305120421032103287))).map Grid.toRows)
private def box5498_1_gram60_run40 : Option (Grid 12) := box5498_1_gram60_run40Rows.map Grid.ofRows
private theorem box5498_1_gram60_run40_eq : (box5498_1_gram60_run32.bind (run row5498Orientation.signs 8 0x71427132428142714251724182317421748021305120421032103287)) = box5498_1_gram60_run40 := by decide +kernel

private def box5498_1_gram60_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram60_run40.bind (run row5498Orientation.signs 6 0x714271324281427142517241))).map Grid.toRows)
private def box5498_1_gram60_run48 : Option (Grid 12) := box5498_1_gram60_run48Rows.map Grid.ofRows
private theorem box5498_1_gram60_run48_eq : (box5498_1_gram60_run40.bind (run row5498Orientation.signs 6 0x714271324281427142517241)) = box5498_1_gram60_run48 := by decide +kernel

private theorem box5498_1_gram60_run : box5498_1_gram59_left.bind (run row5498Orientation.signs 54 0x714271324281427142517241823174217480213051204210321032877285507471838062514286328132726182318321748075402130321032877285758450628132603272614031432174802130421032103287806272614031863021303287748343817261803171838132) = box5498_1_gram60_run48 :=
  run_from_eq row5498Orientation.signs 8 46 0x714271324281427142517241823174217480213051204210321032877285507471838062514286328132726182318321748075402130321032877285758450628132603272614031432174802130421032103287806272614031863021303287748343817261803171838132 box5498_1_gram60_run0_eq (run_from_eq row5498Orientation.signs 8 38 0x7142713242814271425172418231742174802130512042103210328772855074718380625142863281327261823183217480754021303210328772857584506281326032726140314321748021304210321032878062726140318630 box5498_1_gram60_run8_eq (run_from_eq row5498Orientation.signs 8 30 0x71427132428142714251724182317421748021305120421032103287728550747183806251428632813272618231832174807540213032103287728575845062813260327261403143217480 box5498_1_gram60_run16_eq (run_from_eq row5498Orientation.signs 8 22 0x714271324281427142517241823174217480213051204210321032877285507471838062514286328132726182318321748075402130321032877285 box5498_1_gram60_run24_eq (run_from_eq row5498Orientation.signs 8 14 0x7142713242814271425172418231742174802130512042103210328772855074718380625142863281327261 box5498_1_gram60_run32_eq (run_from_eq row5498Orientation.signs 8 6 0x71427132428142714251724182317421748021305120421032103287 box5498_1_gram60_run40_eq (box5498_1_gram60_run48_eq))))))

def box5498_1_gram60 : Tree 12 := .close 54 0x714271324281427142517241823174217480213051204210321032877285507471838062514286328132726182318321748075402130321032877285758450628132603272614031432174802130421032103287806272614031863021303287748343817261803171838132
private theorem box5498_1_gram60_checked : box5498_1_gram60.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram59_left = true :=
  Tree.checkToFrom_close_eq box5498_1_gram60_run (by decide +kernel)

private def box5498_1_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram59_right.bind (run row5498Orientation.signs 8 0x74807420421042b872857584b473748143814081b27180314031b3874387b187b194918471847183816280628631))).map Grid.toRows)
private def box5498_1_gram61_run0 : Option (Grid 12) := box5498_1_gram61_run0Rows.map Grid.ofRows
private theorem box5498_1_gram61_run0_eq : (box5498_1_gram59_right.bind (run row5498Orientation.signs 8 0x74807420421042b872857584b473748143814081b27180314031b3874387b187b194918471847183816280628631)) = box5498_1_gram61_run0 := by decide +kernel

private def box5498_1_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram61_run0.bind (run row5498Orientation.signs 8 0x74807420421042b872857584b473748143814081b27180314031b3874387))).map Grid.toRows)
private def box5498_1_gram61_run8 : Option (Grid 12) := box5498_1_gram61_run8Rows.map Grid.ofRows
private theorem box5498_1_gram61_run8_eq : (box5498_1_gram61_run0.bind (run row5498Orientation.signs 8 0x74807420421042b872857584b473748143814081b27180314031b3874387)) = box5498_1_gram61_run8 := by decide +kernel

private def box5498_1_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram61_run8.bind (run row5498Orientation.signs 7 0x74807420421042b872857584b473))).map Grid.toRows)
private def box5498_1_gram61_run16 : Option (Grid 12) := box5498_1_gram61_run16Rows.map Grid.ofRows
private theorem box5498_1_gram61_run16_eq : (box5498_1_gram61_run8.bind (run row5498Orientation.signs 7 0x74807420421042b872857584b473)) = box5498_1_gram61_run16 := by decide +kernel

private theorem box5498_1_gram61_run : box5498_1_gram59_right.bind (run row5498Orientation.signs 23 0x74807420421042b872857584b473748143814081b27180314031b3874387b187b194918471847183816280628631) = box5498_1_gram61_run16 :=
  run_from_eq row5498Orientation.signs 8 15 0x74807420421042b872857584b473748143814081b27180314031b3874387b187b194918471847183816280628631 box5498_1_gram61_run0_eq (run_from_eq row5498Orientation.signs 8 7 0x74807420421042b872857584b473748143814081b27180314031b3874387 box5498_1_gram61_run8_eq (box5498_1_gram61_run16_eq))

def box5498_1_gram61 : Tree 12 := .close 23 0x74807420421042b872857584b473748143814081b27180314031b3874387b187b194918471847183816280628631
private theorem box5498_1_gram61_checked : box5498_1_gram61.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram59_right = true :=
  Tree.checkToFrom_close_eq box5498_1_gram61_run (by decide +kernel)

def box5498_1_gram59 : Tree 12 := .split 4 0x7285816280628632 3 8 (157065249771694) box5498_1_gram60 box5498_1_gram61
private theorem box5498_1_gram59_checked : box5498_1_gram59.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram58_left = true :=
  Tree.checkToFrom_split_eq box5498_1_gram59_run box5498_1_gram59_left_eq box5498_1_gram59_right_eq box5498_1_gram60_checked box5498_1_gram61_checked

private def box5498_1_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_1_gram58_right.bind (run row5498Orientation.signs 8 0x31203287728521838362816286328621))).map Grid.toRows)
private def box5498_1_gram62_run0 : Option (Grid 12) := box5498_1_gram62_run0Rows.map Grid.ofRows
private theorem box5498_1_gram62_run0_eq : (box5498_1_gram58_right.bind (run row5498Orientation.signs 8 0x31203287728521838362816286328621)) = box5498_1_gram62_run0 := by decide +kernel

private theorem box5498_1_gram62_run : box5498_1_gram58_right.bind (run row5498Orientation.signs 8 0x31203287728521838362816286328621) = box5498_1_gram62_run0 :=
  box5498_1_gram62_run0_eq

def box5498_1_gram62 : Tree 12 := .close 8 0x31203287728521838362816286328621
private theorem box5498_1_gram62_checked : box5498_1_gram62.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram58_right = true :=
  Tree.checkToFrom_close_eq box5498_1_gram62_run (by decide +kernel)

def box5498_1_gram58 : Tree 12 := .split 1 0x8173 2 8 (-62142239410325) box5498_1_gram59 box5498_1_gram62
private theorem box5498_1_gram58_checked : box5498_1_gram58.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram52_right = true :=
  Tree.checkToFrom_split_eq box5498_1_gram58_run box5498_1_gram58_left_eq box5498_1_gram58_right_eq box5498_1_gram59_checked box5498_1_gram62_checked

def box5498_1_gram52 : Tree 12 := .split 17 0x21303210726350626032213032103261213032103261213032104285326121303210 3 8 (109603744591009) box5498_1_gram53 box5498_1_gram58
private theorem box5498_1_gram52_checked : box5498_1_gram52.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box5498_1_gram52_run box5498_1_gram52_left_eq box5498_1_gram52_right_eq box5498_1_gram53_checked box5498_1_gram58_checked

def box5498_1_gram0 : Tree 12 := .split 19 0x21303210b163716332612130321076b3326121303210b3763261213075a476b3326140312130 2 8 (-109603744591010) box5498_1_gram1 box5498_1_gram52
private theorem box5498_1_gram0_checked : box5498_1_gram0.checkToFrom row5498Orientation.signs (fun _ => false) box5498_1_start = true :=
  Tree.checkToFrom_split_eq box5498_1_gram0_run box5498_1_gram0_left_eq box5498_1_gram0_right_eq box5498_1_gram1_checked box5498_1_gram52_checked

def box5498_1 : CoherenceTree 12 := .box box5498_1_gram0

theorem box5498_1_checked : box5498_1.withAngles row5498Pattern row5498Orientation.signs row5498Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5498Pattern) (s := row5498Orientation.signs) (cuts := row5498Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box5498_1_gram0)
    box5498_1_start_eq box5498_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
