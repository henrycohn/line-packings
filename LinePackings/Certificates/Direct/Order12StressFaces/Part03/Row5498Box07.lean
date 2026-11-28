module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5498 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5498_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5498Pattern row5498Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box5498_7_start : Option (Grid 12) := box5498_7_startRows.map Grid.ofRows
private theorem box5498_7_start_eq : (some (angleStart row5498Pattern row5498Cuts (206373934487043, 206743370393976))) = box5498_7_start := by decide +kernel

private def box5498_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_start.bind (run row5498Orientation.signs 8 0xb163716332612130321076b3326121303210b376b49575a476b3))).map Grid.toRows)
private def box5498_7_gram0_run0 : Option (Grid 12) := box5498_7_gram0_run0Rows.map Grid.ofRows
private theorem box5498_7_gram0_run0_eq : (box5498_7_start.bind (run row5498Orientation.signs 8 0xb163716332612130321076b3326121303210b376b49575a476b3)) = box5498_7_gram0_run0 := by decide +kernel

private def box5498_7_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram0_run0.bind (run row5498Orientation.signs 5 0xb1637163326121303210))).map Grid.toRows)
private def box5498_7_gram0_run8 : Option (Grid 12) := box5498_7_gram0_run8Rows.map Grid.ofRows
private theorem box5498_7_gram0_run8_eq : (box5498_7_gram0_run0.bind (run row5498Orientation.signs 5 0xb1637163326121303210)) = box5498_7_gram0_run8 := by decide +kernel

private theorem box5498_7_gram0_run : box5498_7_start.bind (run row5498Orientation.signs 13 0xb163716332612130321076b3326121303210b376b49575a476b3) = box5498_7_gram0_run8 :=
  run_from_eq row5498Orientation.signs 8 5 0xb163716332612130321076b3326121303210b376b49575a476b3 box5498_7_gram0_run0_eq (box5498_7_gram0_run8_eq)

private def box5498_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram0_run8 0 0 2 8 (-113944985933378) false).map Grid.toRows)
private def box5498_7_gram0_left : Option (Grid 12) := box5498_7_gram0_leftRows.map Grid.ofRows
private theorem box5498_7_gram0_left_eq : splitChild? row5498Orientation.signs box5498_7_gram0_run8 0 0 2 8 (-113944985933378) false = box5498_7_gram0_left := by decide +kernel

private def box5498_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram0_run8 0 0 2 8 (-113944985933378) true).map Grid.toRows)
private def box5498_7_gram0_right : Option (Grid 12) := box5498_7_gram0_rightRows.map Grid.ofRows
private theorem box5498_7_gram0_right_eq : splitChild? row5498Orientation.signs box5498_7_gram0_run8 0 0 2 8 (-113944985933378) true = box5498_7_gram0_right := by decide +kernel

private def box5498_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram0_left.bind (run row5498Orientation.signs 8 0x6032326121303210726332612130321032612130))).map Grid.toRows)
private def box5498_7_gram1_run0 : Option (Grid 12) := box5498_7_gram1_run0Rows.map Grid.ofRows
private theorem box5498_7_gram1_run0_eq : (box5498_7_gram0_left.bind (run row5498Orientation.signs 8 0x6032326121303210726332612130321032612130)) = box5498_7_gram1_run0 := by decide +kernel

private def box5498_7_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram1_run0.bind (run row5498Orientation.signs 2 0x60323261))).map Grid.toRows)
private def box5498_7_gram1_run8 : Option (Grid 12) := box5498_7_gram1_run8Rows.map Grid.ofRows
private theorem box5498_7_gram1_run8_eq : (box5498_7_gram1_run0.bind (run row5498Orientation.signs 2 0x60323261)) = box5498_7_gram1_run8 := by decide +kernel

private theorem box5498_7_gram1_run : box5498_7_gram0_left.bind (run row5498Orientation.signs 10 0x6032326121303210726332612130321032612130) = box5498_7_gram1_run8 :=
  run_from_eq row5498Orientation.signs 8 2 0x6032326121303210726332612130321032612130 box5498_7_gram1_run0_eq (box5498_7_gram1_run8_eq)

private def box5498_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram1_run8 0 0 3 8 (113944985933378) false).map Grid.toRows)
private def box5498_7_gram1_left : Option (Grid 12) := box5498_7_gram1_leftRows.map Grid.ofRows
private theorem box5498_7_gram1_left_eq : splitChild? row5498Orientation.signs box5498_7_gram1_run8 0 0 3 8 (113944985933378) false = box5498_7_gram1_left := by decide +kernel

private def box5498_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram1_run8 0 0 3 8 (113944985933378) true).map Grid.toRows)
private def box5498_7_gram1_right : Option (Grid 12) := box5498_7_gram1_rightRows.map Grid.ofRows
private theorem box5498_7_gram1_right_eq : splitChild? row5498Orientation.signs box5498_7_gram1_run8 0 0 3 8 (113944985933378) true = box5498_7_gram1_right := by decide +kernel

private theorem box5498_7_gram2_run : box5498_7_gram1_left.bind (run row5498Orientation.signs 0 0x0) = box5498_7_gram1_left :=
  run_from_zero row5498Orientation.signs 0 box5498_7_gram1_left

private def box5498_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram1_left 0 0 2 8 (-160344178163677) false).map Grid.toRows)
private def box5498_7_gram2_left : Option (Grid 12) := box5498_7_gram2_leftRows.map Grid.ofRows
private theorem box5498_7_gram2_left_eq : splitChild? row5498Orientation.signs box5498_7_gram1_left 0 0 2 8 (-160344178163677) false = box5498_7_gram2_left := by decide +kernel

private def box5498_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram1_left 0 0 2 8 (-160344178163677) true).map Grid.toRows)
private def box5498_7_gram2_right : Option (Grid 12) := box5498_7_gram2_rightRows.map Grid.ofRows
private theorem box5498_7_gram2_right_eq : splitChild? row5498Orientation.signs box5498_7_gram1_left 0 0 2 8 (-160344178163677) true = box5498_7_gram2_right := by decide +kernel

private def box5498_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram2_left.bind (run row5498Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box5498_7_gram3_run0 : Option (Grid 12) := box5498_7_gram3_run0Rows.map Grid.ofRows
private theorem box5498_7_gram3_run0_eq : (box5498_7_gram2_left.bind (run row5498Orientation.signs 2 0x65828652)) = box5498_7_gram3_run0 := by decide +kernel

private theorem box5498_7_gram3_run : box5498_7_gram2_left.bind (run row5498Orientation.signs 2 0x65828652) = box5498_7_gram3_run0 :=
  box5498_7_gram3_run0_eq

private def box5498_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram3_run0 0 0 3 8 (67545793703079) false).map Grid.toRows)
private def box5498_7_gram3_left : Option (Grid 12) := box5498_7_gram3_leftRows.map Grid.ofRows
private theorem box5498_7_gram3_left_eq : splitChild? row5498Orientation.signs box5498_7_gram3_run0 0 0 3 8 (67545793703079) false = box5498_7_gram3_left := by decide +kernel

private def box5498_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram3_run0 0 0 3 8 (67545793703079) true).map Grid.toRows)
private def box5498_7_gram3_right : Option (Grid 12) := box5498_7_gram3_rightRows.map Grid.ofRows
private theorem box5498_7_gram3_right_eq : splitChild? row5498Orientation.signs box5498_7_gram3_run0 0 0 3 8 (67545793703079) true = box5498_7_gram3_right := by decide +kernel

private def box5498_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram3_left.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_7_gram4_run0 : Option (Grid 12) := box5498_7_gram4_run0Rows.map Grid.ofRows
private theorem box5498_7_gram4_run0_eq : (box5498_7_gram3_left.bind (run row5498Orientation.signs 1 0x5387)) = box5498_7_gram4_run0 := by decide +kernel

private theorem box5498_7_gram4_run : box5498_7_gram3_left.bind (run row5498Orientation.signs 1 0x5387) = box5498_7_gram4_run0 :=
  box5498_7_gram4_run0_eq

private def box5498_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram4_run0 0 0 2 3 (81964125010849) false).map Grid.toRows)
private def box5498_7_gram4_left : Option (Grid 12) := box5498_7_gram4_leftRows.map Grid.ofRows
private theorem box5498_7_gram4_left_eq : splitChild? row5498Orientation.signs box5498_7_gram4_run0 0 0 2 3 (81964125010849) false = box5498_7_gram4_left := by decide +kernel

private def box5498_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram4_run0 0 0 2 3 (81964125010849) true).map Grid.toRows)
private def box5498_7_gram4_right : Option (Grid 12) := box5498_7_gram4_rightRows.map Grid.ofRows
private theorem box5498_7_gram4_right_eq : splitChild? row5498Orientation.signs box5498_7_gram4_run0 0 0 2 3 (81964125010849) true = box5498_7_gram4_right := by decide +kernel

private def box5498_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram4_left.bind (run row5498Orientation.signs 8 0x32612130326161305320216350626032))).map Grid.toRows)
private def box5498_7_gram5_run0 : Option (Grid 12) := box5498_7_gram5_run0Rows.map Grid.ofRows
private theorem box5498_7_gram5_run0_eq : (box5498_7_gram4_left.bind (run row5498Orientation.signs 8 0x32612130326161305320216350626032)) = box5498_7_gram5_run0 := by decide +kernel

private theorem box5498_7_gram5_run : box5498_7_gram4_left.bind (run row5498Orientation.signs 8 0x32612130326161305320216350626032) = box5498_7_gram5_run0 :=
  box5498_7_gram5_run0_eq

private def box5498_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram5_run0 0 0 2 8 (-183543774278827) false).map Grid.toRows)
private def box5498_7_gram5_left : Option (Grid 12) := box5498_7_gram5_leftRows.map Grid.ofRows
private theorem box5498_7_gram5_left_eq : splitChild? row5498Orientation.signs box5498_7_gram5_run0 0 0 2 8 (-183543774278827) false = box5498_7_gram5_left := by decide +kernel

private def box5498_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram5_run0 0 0 2 8 (-183543774278827) true).map Grid.toRows)
private def box5498_7_gram5_right : Option (Grid 12) := box5498_7_gram5_rightRows.map Grid.ofRows
private theorem box5498_7_gram5_right_eq : splitChild? row5498Orientation.signs box5498_7_gram5_run0 0 0 2 8 (-183543774278827) true = box5498_7_gram5_right := by decide +kernel

private def box5498_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram5_left.bind (run row5498Orientation.signs 3 0x536265828652))).map Grid.toRows)
private def box5498_7_gram6_run0 : Option (Grid 12) := box5498_7_gram6_run0Rows.map Grid.ofRows
private theorem box5498_7_gram6_run0_eq : (box5498_7_gram5_left.bind (run row5498Orientation.signs 3 0x536265828652)) = box5498_7_gram6_run0 := by decide +kernel

private theorem box5498_7_gram6_run : box5498_7_gram5_left.bind (run row5498Orientation.signs 3 0x536265828652) = box5498_7_gram6_run0 :=
  box5498_7_gram6_run0_eq

private def box5498_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram6_run0 0 0 3 8 (44346197587929) false).map Grid.toRows)
private def box5498_7_gram6_left : Option (Grid 12) := box5498_7_gram6_leftRows.map Grid.ofRows
private theorem box5498_7_gram6_left_eq : splitChild? row5498Orientation.signs box5498_7_gram6_run0 0 0 3 8 (44346197587929) false = box5498_7_gram6_left := by decide +kernel

private def box5498_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram6_run0 0 0 3 8 (44346197587929) true).map Grid.toRows)
private def box5498_7_gram6_right : Option (Grid 12) := box5498_7_gram6_rightRows.map Grid.ofRows
private theorem box5498_7_gram6_right_eq : splitChild? row5498Orientation.signs box5498_7_gram6_run0 0 0 3 8 (44346197587929) true = box5498_7_gram6_right := by decide +kernel

private def box5498_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram6_left.bind (run row5498Orientation.signs 3 0x835253875382))).map Grid.toRows)
private def box5498_7_gram7_run0 : Option (Grid 12) := box5498_7_gram7_run0Rows.map Grid.ofRows
private theorem box5498_7_gram7_run0_eq : (box5498_7_gram6_left.bind (run row5498Orientation.signs 3 0x835253875382)) = box5498_7_gram7_run0 := by decide +kernel

private theorem box5498_7_gram7_run : box5498_7_gram6_left.bind (run row5498Orientation.signs 3 0x835253875382) = box5498_7_gram7_run0 :=
  box5498_7_gram7_run0_eq

def box5498_7_gram7 : Tree 12 := .close 3 0x835253875382
private theorem box5498_7_gram7_checked : box5498_7_gram7.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box5498_7_gram7_run (by decide +kernel)

private def box5498_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram6_right.bind (run row5498Orientation.signs 3 0x853253875382))).map Grid.toRows)
private def box5498_7_gram8_run0 : Option (Grid 12) := box5498_7_gram8_run0Rows.map Grid.ofRows
private theorem box5498_7_gram8_run0_eq : (box5498_7_gram6_right.bind (run row5498Orientation.signs 3 0x853253875382)) = box5498_7_gram8_run0 := by decide +kernel

private theorem box5498_7_gram8_run : box5498_7_gram6_right.bind (run row5498Orientation.signs 3 0x853253875382) = box5498_7_gram8_run0 :=
  box5498_7_gram8_run0_eq

def box5498_7_gram8 : Tree 12 := .close 3 0x853253875382
private theorem box5498_7_gram8_checked : box5498_7_gram8.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box5498_7_gram8_run (by decide +kernel)

def box5498_7_gram6 : Tree 12 := .split 3 0x536265828652 3 8 (44346197587929) box5498_7_gram7 box5498_7_gram8
private theorem box5498_7_gram6_checked : box5498_7_gram6.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box5498_7_gram6_run box5498_7_gram6_left_eq box5498_7_gram6_right_eq box5498_7_gram7_checked box5498_7_gram8_checked

private def box5498_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram5_right.bind (run row5498Orientation.signs 8 0x713272312130728532857583718353828132))).map Grid.toRows)
private def box5498_7_gram9_run0 : Option (Grid 12) := box5498_7_gram9_run0Rows.map Grid.ofRows
private theorem box5498_7_gram9_run0_eq : (box5498_7_gram5_right.bind (run row5498Orientation.signs 8 0x713272312130728532857583718353828132)) = box5498_7_gram9_run0 := by decide +kernel

private def box5498_7_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram9_run0.bind (run row5498Orientation.signs 1 0x7132))).map Grid.toRows)
private def box5498_7_gram9_run8 : Option (Grid 12) := box5498_7_gram9_run8Rows.map Grid.ofRows
private theorem box5498_7_gram9_run8_eq : (box5498_7_gram9_run0.bind (run row5498Orientation.signs 1 0x7132)) = box5498_7_gram9_run8 := by decide +kernel

private theorem box5498_7_gram9_run : box5498_7_gram5_right.bind (run row5498Orientation.signs 9 0x713272312130728532857583718353828132) = box5498_7_gram9_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x713272312130728532857583718353828132 box5498_7_gram9_run0_eq (box5498_7_gram9_run8_eq)

def box5498_7_gram9 : Tree 12 := .close 9 0x713272312130728532857583718353828132
private theorem box5498_7_gram9_checked : box5498_7_gram9.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box5498_7_gram9_run (by decide +kernel)

def box5498_7_gram5 : Tree 12 := .split 8 0x32612130326161305320216350626032 2 8 (-183543774278827) box5498_7_gram6 box5498_7_gram9
private theorem box5498_7_gram5_checked : box5498_7_gram5.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box5498_7_gram5_run box5498_7_gram5_left_eq box5498_7_gram5_right_eq box5498_7_gram6_checked box5498_7_gram9_checked

private def box5498_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram4_right.bind (run row5498Orientation.signs 5 0x60323210213032102130))).map Grid.toRows)
private def box5498_7_gram10_run0 : Option (Grid 12) := box5498_7_gram10_run0Rows.map Grid.ofRows
private theorem box5498_7_gram10_run0_eq : (box5498_7_gram4_right.bind (run row5498Orientation.signs 5 0x60323210213032102130)) = box5498_7_gram10_run0 := by decide +kernel

private theorem box5498_7_gram10_run : box5498_7_gram4_right.bind (run row5498Orientation.signs 5 0x60323210213032102130) = box5498_7_gram10_run0 :=
  box5498_7_gram10_run0_eq

private def box5498_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram10_run0 0 0 2 8 (-183543774278827) false).map Grid.toRows)
private def box5498_7_gram10_left : Option (Grid 12) := box5498_7_gram10_leftRows.map Grid.ofRows
private theorem box5498_7_gram10_left_eq : splitChild? row5498Orientation.signs box5498_7_gram10_run0 0 0 2 8 (-183543774278827) false = box5498_7_gram10_left := by decide +kernel

private def box5498_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram10_run0 0 0 2 8 (-183543774278827) true).map Grid.toRows)
private def box5498_7_gram10_right : Option (Grid 12) := box5498_7_gram10_rightRows.map Grid.ofRows
private theorem box5498_7_gram10_right_eq : splitChild? row5498Orientation.signs box5498_7_gram10_run0 0 0 2 8 (-183543774278827) true = box5498_7_gram10_right := by decide +kernel

private def box5498_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram10_left.bind (run row5498Orientation.signs 8 0xb285b58253625062b2856582816280628652))).map Grid.toRows)
private def box5498_7_gram11_run0 : Option (Grid 12) := box5498_7_gram11_run0Rows.map Grid.ofRows
private theorem box5498_7_gram11_run0_eq : (box5498_7_gram10_left.bind (run row5498Orientation.signs 8 0xb285b58253625062b2856582816280628652)) = box5498_7_gram11_run0 := by decide +kernel

private def box5498_7_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram11_run0.bind (run row5498Orientation.signs 1 0xb285))).map Grid.toRows)
private def box5498_7_gram11_run8 : Option (Grid 12) := box5498_7_gram11_run8Rows.map Grid.ofRows
private theorem box5498_7_gram11_run8_eq : (box5498_7_gram11_run0.bind (run row5498Orientation.signs 1 0xb285)) = box5498_7_gram11_run8 := by decide +kernel

private theorem box5498_7_gram11_run : box5498_7_gram10_left.bind (run row5498Orientation.signs 9 0xb285b58253625062b2856582816280628652) = box5498_7_gram11_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0xb285b58253625062b2856582816280628652 box5498_7_gram11_run0_eq (box5498_7_gram11_run8_eq)

private def box5498_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram11_run8 0 0 3 8 (44346197587929) false).map Grid.toRows)
private def box5498_7_gram11_left : Option (Grid 12) := box5498_7_gram11_leftRows.map Grid.ofRows
private theorem box5498_7_gram11_left_eq : splitChild? row5498Orientation.signs box5498_7_gram11_run8 0 0 3 8 (44346197587929) false = box5498_7_gram11_left := by decide +kernel

private def box5498_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram11_run8 0 0 3 8 (44346197587929) true).map Grid.toRows)
private def box5498_7_gram11_right : Option (Grid 12) := box5498_7_gram11_rightRows.map Grid.ofRows
private theorem box5498_7_gram11_right_eq : splitChild? row5498Orientation.signs box5498_7_gram11_run8 0 0 3 8 (44346197587929) true = box5498_7_gram11_right := by decide +kernel

private def box5498_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram11_left.bind (run row5498Orientation.signs 8 0x5421512050874283708380524381758042b8b497508775837483817380735382813280324381))).map Grid.toRows)
private def box5498_7_gram12_run0 : Option (Grid 12) := box5498_7_gram12_run0Rows.map Grid.ofRows
private theorem box5498_7_gram12_run0_eq : (box5498_7_gram11_left.bind (run row5498Orientation.signs 8 0x5421512050874283708380524381758042b8b497508775837483817380735382813280324381)) = box5498_7_gram12_run0 := by decide +kernel

private def box5498_7_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram12_run0.bind (run row5498Orientation.signs 8 0x5421512050874283708380524381758042b8b4975087))).map Grid.toRows)
private def box5498_7_gram12_run8 : Option (Grid 12) := box5498_7_gram12_run8Rows.map Grid.ofRows
private theorem box5498_7_gram12_run8_eq : (box5498_7_gram12_run0.bind (run row5498Orientation.signs 8 0x5421512050874283708380524381758042b8b4975087)) = box5498_7_gram12_run8 := by decide +kernel

private def box5498_7_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram12_run8.bind (run row5498Orientation.signs 3 0x542151205087))).map Grid.toRows)
private def box5498_7_gram12_run16 : Option (Grid 12) := box5498_7_gram12_run16Rows.map Grid.ofRows
private theorem box5498_7_gram12_run16_eq : (box5498_7_gram12_run8.bind (run row5498Orientation.signs 3 0x542151205087)) = box5498_7_gram12_run16 := by decide +kernel

private theorem box5498_7_gram12_run : box5498_7_gram11_left.bind (run row5498Orientation.signs 19 0x5421512050874283708380524381758042b8b497508775837483817380735382813280324381) = box5498_7_gram12_run16 :=
  run_from_eq row5498Orientation.signs 8 11 0x5421512050874283708380524381758042b8b497508775837483817380735382813280324381 box5498_7_gram12_run0_eq (run_from_eq row5498Orientation.signs 8 3 0x5421512050874283708380524381758042b8b4975087 box5498_7_gram12_run8_eq (box5498_7_gram12_run16_eq))

def box5498_7_gram12 : Tree 12 := .close 19 0x5421512050874283708380524381758042b8b497508775837483817380735382813280324381
private theorem box5498_7_gram12_checked : box5498_7_gram12.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box5498_7_gram12_run (by decide +kernel)

private def box5498_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram11_right.bind (run row5498Orientation.signs 4 0x8532538775835382))).map Grid.toRows)
private def box5498_7_gram13_run0 : Option (Grid 12) := box5498_7_gram13_run0Rows.map Grid.ofRows
private theorem box5498_7_gram13_run0_eq : (box5498_7_gram11_right.bind (run row5498Orientation.signs 4 0x8532538775835382)) = box5498_7_gram13_run0 := by decide +kernel

private theorem box5498_7_gram13_run : box5498_7_gram11_right.bind (run row5498Orientation.signs 4 0x8532538775835382) = box5498_7_gram13_run0 :=
  box5498_7_gram13_run0_eq

def box5498_7_gram13 : Tree 12 := .close 4 0x8532538775835382
private theorem box5498_7_gram13_checked : box5498_7_gram13.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box5498_7_gram13_run (by decide +kernel)

def box5498_7_gram11 : Tree 12 := .split 9 0xb285b58253625062b2856582816280628652 3 8 (44346197587929) box5498_7_gram12 box5498_7_gram13
private theorem box5498_7_gram11_checked : box5498_7_gram11.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box5498_7_gram11_run box5498_7_gram11_left_eq box5498_7_gram11_right_eq box5498_7_gram12_checked box5498_7_gram13_checked

private def box5498_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram10_right.bind (run row5498Orientation.signs 3 0x536265828062))).map Grid.toRows)
private def box5498_7_gram14_run0 : Option (Grid 12) := box5498_7_gram14_run0Rows.map Grid.ofRows
private theorem box5498_7_gram14_run0_eq : (box5498_7_gram10_right.bind (run row5498Orientation.signs 3 0x536265828062)) = box5498_7_gram14_run0 := by decide +kernel

private theorem box5498_7_gram14_run : box5498_7_gram10_right.bind (run row5498Orientation.signs 3 0x536265828062) = box5498_7_gram14_run0 :=
  box5498_7_gram14_run0_eq

private def box5498_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram14_run0 0 0 3 8 (44346197587929) false).map Grid.toRows)
private def box5498_7_gram14_left : Option (Grid 12) := box5498_7_gram14_leftRows.map Grid.ofRows
private theorem box5498_7_gram14_left_eq : splitChild? row5498Orientation.signs box5498_7_gram14_run0 0 0 3 8 (44346197587929) false = box5498_7_gram14_left := by decide +kernel

private def box5498_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram14_run0 0 0 3 8 (44346197587929) true).map Grid.toRows)
private def box5498_7_gram14_right : Option (Grid 12) := box5498_7_gram14_rightRows.map Grid.ofRows
private theorem box5498_7_gram14_right_eq : splitChild? row5498Orientation.signs box5498_7_gram14_run0 0 0 3 8 (44346197587929) true = box5498_7_gram14_right := by decide +kernel

private def box5498_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram14_left.bind (run row5498Orientation.signs 2 0x83208073))).map Grid.toRows)
private def box5498_7_gram15_run0 : Option (Grid 12) := box5498_7_gram15_run0Rows.map Grid.ofRows
private theorem box5498_7_gram15_run0_eq : (box5498_7_gram14_left.bind (run row5498Orientation.signs 2 0x83208073)) = box5498_7_gram15_run0 := by decide +kernel

private theorem box5498_7_gram15_run : box5498_7_gram14_left.bind (run row5498Orientation.signs 2 0x83208073) = box5498_7_gram15_run0 :=
  box5498_7_gram15_run0_eq

def box5498_7_gram15 : Tree 12 := .close 2 0x83208073
private theorem box5498_7_gram15_checked : box5498_7_gram15.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box5498_7_gram15_run (by decide +kernel)

private def box5498_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram14_right.bind (run row5498Orientation.signs 4 0x8532538775835382))).map Grid.toRows)
private def box5498_7_gram16_run0 : Option (Grid 12) := box5498_7_gram16_run0Rows.map Grid.ofRows
private theorem box5498_7_gram16_run0_eq : (box5498_7_gram14_right.bind (run row5498Orientation.signs 4 0x8532538775835382)) = box5498_7_gram16_run0 := by decide +kernel

private theorem box5498_7_gram16_run : box5498_7_gram14_right.bind (run row5498Orientation.signs 4 0x8532538775835382) = box5498_7_gram16_run0 :=
  box5498_7_gram16_run0_eq

def box5498_7_gram16 : Tree 12 := .close 4 0x8532538775835382
private theorem box5498_7_gram16_checked : box5498_7_gram16.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box5498_7_gram16_run (by decide +kernel)

def box5498_7_gram14 : Tree 12 := .split 3 0x536265828062 3 8 (44346197587929) box5498_7_gram15 box5498_7_gram16
private theorem box5498_7_gram14_checked : box5498_7_gram14.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box5498_7_gram14_run box5498_7_gram14_left_eq box5498_7_gram14_right_eq box5498_7_gram15_checked box5498_7_gram16_checked

def box5498_7_gram10 : Tree 12 := .split 5 0x60323210213032102130 2 8 (-183543774278827) box5498_7_gram11 box5498_7_gram14
private theorem box5498_7_gram10_checked : box5498_7_gram10.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box5498_7_gram10_run box5498_7_gram10_left_eq box5498_7_gram10_right_eq box5498_7_gram11_checked box5498_7_gram14_checked

def box5498_7_gram4 : Tree 12 := .split 1 0x5387 2 3 (81964125010849) box5498_7_gram5 box5498_7_gram10
private theorem box5498_7_gram4_checked : box5498_7_gram4.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box5498_7_gram4_run box5498_7_gram4_left_eq box5498_7_gram4_right_eq box5498_7_gram5_checked box5498_7_gram10_checked

private def box5498_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram3_right.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_7_gram17_run0 : Option (Grid 12) := box5498_7_gram17_run0Rows.map Grid.ofRows
private theorem box5498_7_gram17_run0_eq : (box5498_7_gram3_right.bind (run row5498Orientation.signs 1 0x5387)) = box5498_7_gram17_run0 := by decide +kernel

private theorem box5498_7_gram17_run : box5498_7_gram3_right.bind (run row5498Orientation.signs 1 0x5387) = box5498_7_gram17_run0 :=
  box5498_7_gram17_run0_eq

private def box5498_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram17_run0 0 0 2 3 (81964125010849) false).map Grid.toRows)
private def box5498_7_gram17_left : Option (Grid 12) := box5498_7_gram17_leftRows.map Grid.ofRows
private theorem box5498_7_gram17_left_eq : splitChild? row5498Orientation.signs box5498_7_gram17_run0 0 0 2 3 (81964125010849) false = box5498_7_gram17_left := by decide +kernel

private def box5498_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram17_run0 0 0 2 3 (81964125010849) true).map Grid.toRows)
private def box5498_7_gram17_right : Option (Grid 12) := box5498_7_gram17_rightRows.map Grid.ofRows
private theorem box5498_7_gram17_right_eq : splitChild? row5498Orientation.signs box5498_7_gram17_run0 0 0 2 3 (81964125010849) true = box5498_7_gram17_right := by decide +kernel

private def box5498_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram17_left.bind (run row5498Orientation.signs 4 0x3261613021306032))).map Grid.toRows)
private def box5498_7_gram18_run0 : Option (Grid 12) := box5498_7_gram18_run0Rows.map Grid.ofRows
private theorem box5498_7_gram18_run0_eq : (box5498_7_gram17_left.bind (run row5498Orientation.signs 4 0x3261613021306032)) = box5498_7_gram18_run0 := by decide +kernel

private theorem box5498_7_gram18_run : box5498_7_gram17_left.bind (run row5498Orientation.signs 4 0x3261613021306032) = box5498_7_gram18_run0 :=
  box5498_7_gram18_run0_eq

private def box5498_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram18_run0 0 0 2 8 (-183543774278827) false).map Grid.toRows)
private def box5498_7_gram18_left : Option (Grid 12) := box5498_7_gram18_leftRows.map Grid.ofRows
private theorem box5498_7_gram18_left_eq : splitChild? row5498Orientation.signs box5498_7_gram18_run0 0 0 2 8 (-183543774278827) false = box5498_7_gram18_left := by decide +kernel

private def box5498_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram18_run0 0 0 2 8 (-183543774278827) true).map Grid.toRows)
private def box5498_7_gram18_right : Option (Grid 12) := box5498_7_gram18_rightRows.map Grid.ofRows
private theorem box5498_7_gram18_right_eq : splitChild? row5498Orientation.signs box5498_7_gram18_run0 0 0 2 8 (-183543774278827) true = box5498_7_gram18_right := by decide +kernel

private def box5498_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram18_left.bind (run row5498Orientation.signs 3 0x536265828652))).map Grid.toRows)
private def box5498_7_gram19_run0 : Option (Grid 12) := box5498_7_gram19_run0Rows.map Grid.ofRows
private theorem box5498_7_gram19_run0_eq : (box5498_7_gram18_left.bind (run row5498Orientation.signs 3 0x536265828652)) = box5498_7_gram19_run0 := by decide +kernel

private theorem box5498_7_gram19_run : box5498_7_gram18_left.bind (run row5498Orientation.signs 3 0x536265828652) = box5498_7_gram19_run0 :=
  box5498_7_gram19_run0_eq

private def box5498_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram19_run0 0 0 3 8 (90745389818228) false).map Grid.toRows)
private def box5498_7_gram19_left : Option (Grid 12) := box5498_7_gram19_leftRows.map Grid.ofRows
private theorem box5498_7_gram19_left_eq : splitChild? row5498Orientation.signs box5498_7_gram19_run0 0 0 3 8 (90745389818228) false = box5498_7_gram19_left := by decide +kernel

private def box5498_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram19_run0 0 0 3 8 (90745389818228) true).map Grid.toRows)
private def box5498_7_gram19_right : Option (Grid 12) := box5498_7_gram19_rightRows.map Grid.ofRows
private theorem box5498_7_gram19_right_eq : splitChild? row5498Orientation.signs box5498_7_gram19_run0 0 0 3 8 (90745389818228) true = box5498_7_gram19_right := by decide +kernel

private def box5498_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram19_left.bind (run row5498Orientation.signs 4 0x8532538732855382))).map Grid.toRows)
private def box5498_7_gram20_run0 : Option (Grid 12) := box5498_7_gram20_run0Rows.map Grid.ofRows
private theorem box5498_7_gram20_run0_eq : (box5498_7_gram19_left.bind (run row5498Orientation.signs 4 0x8532538732855382)) = box5498_7_gram20_run0 := by decide +kernel

private theorem box5498_7_gram20_run : box5498_7_gram19_left.bind (run row5498Orientation.signs 4 0x8532538732855382) = box5498_7_gram20_run0 :=
  box5498_7_gram20_run0_eq

def box5498_7_gram20 : Tree 12 := .close 4 0x8532538732855382
private theorem box5498_7_gram20_checked : box5498_7_gram20.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box5498_7_gram20_run (by decide +kernel)

private def box5498_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram19_right.bind (run row5498Orientation.signs 7 0x538775b8b5825362b28365828632))).map Grid.toRows)
private def box5498_7_gram21_run0 : Option (Grid 12) := box5498_7_gram21_run0Rows.map Grid.ofRows
private theorem box5498_7_gram21_run0_eq : (box5498_7_gram19_right.bind (run row5498Orientation.signs 7 0x538775b8b5825362b28365828632)) = box5498_7_gram21_run0 := by decide +kernel

private theorem box5498_7_gram21_run : box5498_7_gram19_right.bind (run row5498Orientation.signs 7 0x538775b8b5825362b28365828632) = box5498_7_gram21_run0 :=
  box5498_7_gram21_run0_eq

private def box5498_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram21_run0 0 0 2 3 (66392217546069) false).map Grid.toRows)
private def box5498_7_gram21_left : Option (Grid 12) := box5498_7_gram21_leftRows.map Grid.ofRows
private theorem box5498_7_gram21_left_eq : splitChild? row5498Orientation.signs box5498_7_gram21_run0 0 0 2 3 (66392217546069) false = box5498_7_gram21_left := by decide +kernel

private def box5498_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram21_run0 0 0 2 3 (66392217546069) true).map Grid.toRows)
private def box5498_7_gram21_right : Option (Grid 12) := box5498_7_gram21_rightRows.map Grid.ofRows
private theorem box5498_7_gram21_right_eq : splitChild? row5498Orientation.signs box5498_7_gram21_run0 0 0 2 3 (66392217546069) true = box5498_7_gram21_right := by decide +kernel

private def box5498_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram21_left.bind (run row5498Orientation.signs 2 0x32102163))).map Grid.toRows)
private def box5498_7_gram22_run0 : Option (Grid 12) := box5498_7_gram22_run0Rows.map Grid.ofRows
private theorem box5498_7_gram22_run0_eq : (box5498_7_gram21_left.bind (run row5498Orientation.signs 2 0x32102163)) = box5498_7_gram22_run0 := by decide +kernel

private theorem box5498_7_gram22_run : box5498_7_gram21_left.bind (run row5498Orientation.signs 2 0x32102163) = box5498_7_gram22_run0 :=
  box5498_7_gram22_run0_eq

def box5498_7_gram22 : Tree 12 := .close 2 0x32102163
private theorem box5498_7_gram22_checked : box5498_7_gram22.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box5498_7_gram22_run (by decide +kernel)

private def box5498_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram21_right.bind (run row5498Orientation.signs 8 0x6052503253875063536265327560506353825362506265326032))).map Grid.toRows)
private def box5498_7_gram23_run0 : Option (Grid 12) := box5498_7_gram23_run0Rows.map Grid.ofRows
private theorem box5498_7_gram23_run0_eq : (box5498_7_gram21_right.bind (run row5498Orientation.signs 8 0x6052503253875063536265327560506353825362506265326032)) = box5498_7_gram23_run0 := by decide +kernel

private def box5498_7_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram23_run0.bind (run row5498Orientation.signs 5 0x60525032538750635362))).map Grid.toRows)
private def box5498_7_gram23_run8 : Option (Grid 12) := box5498_7_gram23_run8Rows.map Grid.ofRows
private theorem box5498_7_gram23_run8_eq : (box5498_7_gram23_run0.bind (run row5498Orientation.signs 5 0x60525032538750635362)) = box5498_7_gram23_run8 := by decide +kernel

private theorem box5498_7_gram23_run : box5498_7_gram21_right.bind (run row5498Orientation.signs 13 0x6052503253875063536265327560506353825362506265326032) = box5498_7_gram23_run8 :=
  run_from_eq row5498Orientation.signs 8 5 0x6052503253875063536265327560506353825362506265326032 box5498_7_gram23_run0_eq (box5498_7_gram23_run8_eq)

def box5498_7_gram23 : Tree 12 := .close 13 0x6052503253875063536265327560506353825362506265326032
private theorem box5498_7_gram23_checked : box5498_7_gram23.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box5498_7_gram23_run (by decide +kernel)

def box5498_7_gram21 : Tree 12 := .split 7 0x538775b8b5825362b28365828632 2 3 (66392217546069) box5498_7_gram22 box5498_7_gram23
private theorem box5498_7_gram21_checked : box5498_7_gram21.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box5498_7_gram21_run box5498_7_gram21_left_eq box5498_7_gram21_right_eq box5498_7_gram22_checked box5498_7_gram23_checked

def box5498_7_gram19 : Tree 12 := .split 3 0x536265828652 3 8 (90745389818228) box5498_7_gram20 box5498_7_gram21
private theorem box5498_7_gram19_checked : box5498_7_gram19.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram18_left = true :=
  Tree.checkToFrom_split_eq box5498_7_gram19_run box5498_7_gram19_left_eq box5498_7_gram19_right_eq box5498_7_gram20_checked box5498_7_gram21_checked

private def box5498_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram18_right.bind (run row5498Orientation.signs 8 0x853253873285835232855382536265828632))).map Grid.toRows)
private def box5498_7_gram24_run0 : Option (Grid 12) := box5498_7_gram24_run0Rows.map Grid.ofRows
private theorem box5498_7_gram24_run0_eq : (box5498_7_gram18_right.bind (run row5498Orientation.signs 8 0x853253873285835232855382536265828632)) = box5498_7_gram24_run0 := by decide +kernel

private def box5498_7_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram24_run0.bind (run row5498Orientation.signs 1 0x8532))).map Grid.toRows)
private def box5498_7_gram24_run8 : Option (Grid 12) := box5498_7_gram24_run8Rows.map Grid.ofRows
private theorem box5498_7_gram24_run8_eq : (box5498_7_gram24_run0.bind (run row5498Orientation.signs 1 0x8532)) = box5498_7_gram24_run8 := by decide +kernel

private theorem box5498_7_gram24_run : box5498_7_gram18_right.bind (run row5498Orientation.signs 9 0x853253873285835232855382536265828632) = box5498_7_gram24_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x853253873285835232855382536265828632 box5498_7_gram24_run0_eq (box5498_7_gram24_run8_eq)

def box5498_7_gram24 : Tree 12 := .close 9 0x853253873285835232855382536265828632
private theorem box5498_7_gram24_checked : box5498_7_gram24.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box5498_7_gram24_run (by decide +kernel)

def box5498_7_gram18 : Tree 12 := .split 4 0x3261613021306032 2 8 (-183543774278827) box5498_7_gram19 box5498_7_gram24
private theorem box5498_7_gram18_checked : box5498_7_gram18.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram17_left = true :=
  Tree.checkToFrom_split_eq box5498_7_gram18_run box5498_7_gram18_left_eq box5498_7_gram18_right_eq box5498_7_gram19_checked box5498_7_gram24_checked

private def box5498_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram17_right.bind (run row5498Orientation.signs 8 0x603232102130321021303210213032102130))).map Grid.toRows)
private def box5498_7_gram25_run0 : Option (Grid 12) := box5498_7_gram25_run0Rows.map Grid.ofRows
private theorem box5498_7_gram25_run0_eq : (box5498_7_gram17_right.bind (run row5498Orientation.signs 8 0x603232102130321021303210213032102130)) = box5498_7_gram25_run0 := by decide +kernel

private def box5498_7_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram25_run0.bind (run row5498Orientation.signs 1 0x6032))).map Grid.toRows)
private def box5498_7_gram25_run8 : Option (Grid 12) := box5498_7_gram25_run8Rows.map Grid.ofRows
private theorem box5498_7_gram25_run8_eq : (box5498_7_gram25_run0.bind (run row5498Orientation.signs 1 0x6032)) = box5498_7_gram25_run8 := by decide +kernel

private theorem box5498_7_gram25_run : box5498_7_gram17_right.bind (run row5498Orientation.signs 9 0x603232102130321021303210213032102130) = box5498_7_gram25_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x603232102130321021303210213032102130 box5498_7_gram25_run0_eq (box5498_7_gram25_run8_eq)

private def box5498_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram25_run8 0 0 2 8 (-183543774278827) false).map Grid.toRows)
private def box5498_7_gram25_left : Option (Grid 12) := box5498_7_gram25_leftRows.map Grid.ofRows
private theorem box5498_7_gram25_left_eq : splitChild? row5498Orientation.signs box5498_7_gram25_run8 0 0 2 8 (-183543774278827) false = box5498_7_gram25_left := by decide +kernel

private def box5498_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram25_run8 0 0 2 8 (-183543774278827) true).map Grid.toRows)
private def box5498_7_gram25_right : Option (Grid 12) := box5498_7_gram25_rightRows.map Grid.ofRows
private theorem box5498_7_gram25_right_eq : splitChild? row5498Orientation.signs box5498_7_gram25_run8 0 0 2 8 (-183543774278827) true = box5498_7_gram25_right := by decide +kernel

private def box5498_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram25_left.bind (run row5498Orientation.signs 8 0xb06275b8b285b582b285b5825362b2856582816286528632))).map Grid.toRows)
private def box5498_7_gram26_run0 : Option (Grid 12) := box5498_7_gram26_run0Rows.map Grid.ofRows
private theorem box5498_7_gram26_run0_eq : (box5498_7_gram25_left.bind (run row5498Orientation.signs 8 0xb06275b8b285b582b285b5825362b2856582816286528632)) = box5498_7_gram26_run0 := by decide +kernel

private def box5498_7_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram26_run0.bind (run row5498Orientation.signs 4 0xb06275b8b285b582))).map Grid.toRows)
private def box5498_7_gram26_run8 : Option (Grid 12) := box5498_7_gram26_run8Rows.map Grid.ofRows
private theorem box5498_7_gram26_run8_eq : (box5498_7_gram26_run0.bind (run row5498Orientation.signs 4 0xb06275b8b285b582)) = box5498_7_gram26_run8 := by decide +kernel

private theorem box5498_7_gram26_run : box5498_7_gram25_left.bind (run row5498Orientation.signs 12 0xb06275b8b285b582b285b5825362b2856582816286528632) = box5498_7_gram26_run8 :=
  run_from_eq row5498Orientation.signs 8 4 0xb06275b8b285b582b285b5825362b2856582816286528632 box5498_7_gram26_run0_eq (box5498_7_gram26_run8_eq)

private def box5498_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram26_run8 0 0 3 8 (90745389818228) false).map Grid.toRows)
private def box5498_7_gram26_left : Option (Grid 12) := box5498_7_gram26_leftRows.map Grid.ofRows
private theorem box5498_7_gram26_left_eq : splitChild? row5498Orientation.signs box5498_7_gram26_run8 0 0 3 8 (90745389818228) false = box5498_7_gram26_left := by decide +kernel

private def box5498_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram26_run8 0 0 3 8 (90745389818228) true).map Grid.toRows)
private def box5498_7_gram26_right : Option (Grid 12) := box5498_7_gram26_rightRows.map Grid.ofRows
private theorem box5498_7_gram26_right_eq : splitChild? row5498Orientation.signs box5498_7_gram26_run8 0 0 3 8 (90745389818228) true = box5498_7_gram26_right := by decide +kernel

private def box5498_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram26_left.bind (run row5498Orientation.signs 6 0xb47040317483438153878132))).map Grid.toRows)
private def box5498_7_gram27_run0 : Option (Grid 12) := box5498_7_gram27_run0Rows.map Grid.ofRows
private theorem box5498_7_gram27_run0_eq : (box5498_7_gram26_left.bind (run row5498Orientation.signs 6 0xb47040317483438153878132)) = box5498_7_gram27_run0 := by decide +kernel

private theorem box5498_7_gram27_run : box5498_7_gram26_left.bind (run row5498Orientation.signs 6 0xb47040317483438153878132) = box5498_7_gram27_run0 :=
  box5498_7_gram27_run0_eq

private def box5498_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram27_run0 0 0 2 8 (-195143572336402) false).map Grid.toRows)
private def box5498_7_gram27_left : Option (Grid 12) := box5498_7_gram27_leftRows.map Grid.ofRows
private theorem box5498_7_gram27_left_eq : splitChild? row5498Orientation.signs box5498_7_gram27_run0 0 0 2 8 (-195143572336402) false = box5498_7_gram27_left := by decide +kernel

private def box5498_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram27_run0 0 0 2 8 (-195143572336402) true).map Grid.toRows)
private def box5498_7_gram27_right : Option (Grid 12) := box5498_7_gram27_rightRows.map Grid.ofRows
private theorem box5498_7_gram27_right_eq : splitChild? row5498Orientation.signs box5498_7_gram27_run0 0 0 2 8 (-195143572336402) true = box5498_7_gram27_right := by decide +kernel

private def box5498_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram27_left.bind (run row5498Orientation.signs 8 0x21b6b285b184b5747483b453b582432142b84285b2835382))).map Grid.toRows)
private def box5498_7_gram28_run0 : Option (Grid 12) := box5498_7_gram28_run0Rows.map Grid.ofRows
private theorem box5498_7_gram28_run0_eq : (box5498_7_gram27_left.bind (run row5498Orientation.signs 8 0x21b6b285b184b5747483b453b582432142b84285b2835382)) = box5498_7_gram28_run0 := by decide +kernel

private def box5498_7_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram28_run0.bind (run row5498Orientation.signs 4 0x21b6b285b184b574))).map Grid.toRows)
private def box5498_7_gram28_run8 : Option (Grid 12) := box5498_7_gram28_run8Rows.map Grid.ofRows
private theorem box5498_7_gram28_run8_eq : (box5498_7_gram28_run0.bind (run row5498Orientation.signs 4 0x21b6b285b184b574)) = box5498_7_gram28_run8 := by decide +kernel

private theorem box5498_7_gram28_run : box5498_7_gram27_left.bind (run row5498Orientation.signs 12 0x21b6b285b184b5747483b453b582432142b84285b2835382) = box5498_7_gram28_run8 :=
  run_from_eq row5498Orientation.signs 8 4 0x21b6b285b184b5747483b453b582432142b84285b2835382 box5498_7_gram28_run0_eq (box5498_7_gram28_run8_eq)

def box5498_7_gram28 : Tree 12 := .close 12 0x21b6b285b184b5747483b453b582432142b84285b2835382
private theorem box5498_7_gram28_checked : box5498_7_gram28.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram27_left = true :=
  Tree.checkToFrom_close_eq box5498_7_gram28_run (by decide +kernel)

private def box5498_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram27_right.bind (run row5498Orientation.signs 4 0x8532538775835382))).map Grid.toRows)
private def box5498_7_gram29_run0 : Option (Grid 12) := box5498_7_gram29_run0Rows.map Grid.ofRows
private theorem box5498_7_gram29_run0_eq : (box5498_7_gram27_right.bind (run row5498Orientation.signs 4 0x8532538775835382)) = box5498_7_gram29_run0 := by decide +kernel

private theorem box5498_7_gram29_run : box5498_7_gram27_right.bind (run row5498Orientation.signs 4 0x8532538775835382) = box5498_7_gram29_run0 :=
  box5498_7_gram29_run0_eq

def box5498_7_gram29 : Tree 12 := .close 4 0x8532538775835382
private theorem box5498_7_gram29_checked : box5498_7_gram29.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram27_right = true :=
  Tree.checkToFrom_close_eq box5498_7_gram29_run (by decide +kernel)

def box5498_7_gram27 : Tree 12 := .split 6 0xb47040317483438153878132 2 8 (-195143572336402) box5498_7_gram28 box5498_7_gram29
private theorem box5498_7_gram27_checked : box5498_7_gram27.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram26_left = true :=
  Tree.checkToFrom_split_eq box5498_7_gram27_run box5498_7_gram27_left_eq box5498_7_gram27_right_eq box5498_7_gram28_checked box5498_7_gram29_checked

private def box5498_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram26_right.bind (run row5498Orientation.signs 8 0xb184b45381525132435153205120b36550636532538775b0b582b162b0625062b283))).map Grid.toRows)
private def box5498_7_gram30_run0 : Option (Grid 12) := box5498_7_gram30_run0Rows.map Grid.ofRows
private theorem box5498_7_gram30_run0_eq : (box5498_7_gram26_right.bind (run row5498Orientation.signs 8 0xb184b45381525132435153205120b36550636532538775b0b582b162b0625062b283)) = box5498_7_gram30_run0 := by decide +kernel

private def box5498_7_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram30_run0.bind (run row5498Orientation.signs 8 0xb184b45381525132435153205120b3655063))).map Grid.toRows)
private def box5498_7_gram30_run8 : Option (Grid 12) := box5498_7_gram30_run8Rows.map Grid.ofRows
private theorem box5498_7_gram30_run8_eq : (box5498_7_gram30_run0.bind (run row5498Orientation.signs 8 0xb184b45381525132435153205120b3655063)) = box5498_7_gram30_run8 := by decide +kernel

private def box5498_7_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram30_run8.bind (run row5498Orientation.signs 1 0xb184))).map Grid.toRows)
private def box5498_7_gram30_run16 : Option (Grid 12) := box5498_7_gram30_run16Rows.map Grid.ofRows
private theorem box5498_7_gram30_run16_eq : (box5498_7_gram30_run8.bind (run row5498Orientation.signs 1 0xb184)) = box5498_7_gram30_run16 := by decide +kernel

private theorem box5498_7_gram30_run : box5498_7_gram26_right.bind (run row5498Orientation.signs 17 0xb184b45381525132435153205120b36550636532538775b0b582b162b0625062b283) = box5498_7_gram30_run16 :=
  run_from_eq row5498Orientation.signs 8 9 0xb184b45381525132435153205120b36550636532538775b0b582b162b0625062b283 box5498_7_gram30_run0_eq (run_from_eq row5498Orientation.signs 8 1 0xb184b45381525132435153205120b3655063 box5498_7_gram30_run8_eq (box5498_7_gram30_run16_eq))

def box5498_7_gram30 : Tree 12 := .close 17 0xb184b45381525132435153205120b36550636532538775b0b582b162b0625062b283
private theorem box5498_7_gram30_checked : box5498_7_gram30.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box5498_7_gram30_run (by decide +kernel)

def box5498_7_gram26 : Tree 12 := .split 12 0xb06275b8b285b582b285b5825362b2856582816286528632 3 8 (90745389818228) box5498_7_gram27 box5498_7_gram30
private theorem box5498_7_gram26_checked : box5498_7_gram26.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram25_left = true :=
  Tree.checkToFrom_split_eq box5498_7_gram26_run box5498_7_gram26_left_eq box5498_7_gram26_right_eq box5498_7_gram27_checked box5498_7_gram30_checked

private def box5498_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram25_right.bind (run row5498Orientation.signs 8 0xb0624031b285b5824381b285b582536250628132658281628632))).map Grid.toRows)
private def box5498_7_gram31_run0 : Option (Grid 12) := box5498_7_gram31_run0Rows.map Grid.ofRows
private theorem box5498_7_gram31_run0_eq : (box5498_7_gram25_right.bind (run row5498Orientation.signs 8 0xb0624031b285b5824381b285b582536250628132658281628632)) = box5498_7_gram31_run0 := by decide +kernel

private def box5498_7_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram31_run0.bind (run row5498Orientation.signs 5 0xb0624031b285b5824381))).map Grid.toRows)
private def box5498_7_gram31_run8 : Option (Grid 12) := box5498_7_gram31_run8Rows.map Grid.ofRows
private theorem box5498_7_gram31_run8_eq : (box5498_7_gram31_run0.bind (run row5498Orientation.signs 5 0xb0624031b285b5824381)) = box5498_7_gram31_run8 := by decide +kernel

private theorem box5498_7_gram31_run : box5498_7_gram25_right.bind (run row5498Orientation.signs 13 0xb0624031b285b5824381b285b582536250628132658281628632) = box5498_7_gram31_run8 :=
  run_from_eq row5498Orientation.signs 8 5 0xb0624031b285b5824381b285b582536250628132658281628632 box5498_7_gram31_run0_eq (box5498_7_gram31_run8_eq)

private def box5498_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram31_run8 0 0 3 8 (90745389818228) false).map Grid.toRows)
private def box5498_7_gram31_left : Option (Grid 12) := box5498_7_gram31_leftRows.map Grid.ofRows
private theorem box5498_7_gram31_left_eq : splitChild? row5498Orientation.signs box5498_7_gram31_run8 0 0 3 8 (90745389818228) false = box5498_7_gram31_left := by decide +kernel

private def box5498_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram31_run8 0 0 3 8 (90745389818228) true).map Grid.toRows)
private def box5498_7_gram31_right : Option (Grid 12) := box5498_7_gram31_rightRows.map Grid.ofRows
private theorem box5498_7_gram31_right_eq : splitChild? row5498Orientation.signs box5498_7_gram31_run8 0 0 3 8 (90745389818228) true = box5498_7_gram31_right := by decide +kernel

private def box5498_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram31_left.bind (run row5498Orientation.signs 7 0x5387754353824381748381324381))).map Grid.toRows)
private def box5498_7_gram32_run0 : Option (Grid 12) := box5498_7_gram32_run0Rows.map Grid.ofRows
private theorem box5498_7_gram32_run0_eq : (box5498_7_gram31_left.bind (run row5498Orientation.signs 7 0x5387754353824381748381324381)) = box5498_7_gram32_run0 := by decide +kernel

private theorem box5498_7_gram32_run : box5498_7_gram31_left.bind (run row5498Orientation.signs 7 0x5387754353824381748381324381) = box5498_7_gram32_run0 :=
  box5498_7_gram32_run0_eq

def box5498_7_gram32 : Tree 12 := .close 7 0x5387754353824381748381324381
private theorem box5498_7_gram32_checked : box5498_7_gram32.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box5498_7_gram32_run (by decide +kernel)

private def box5498_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram31_right.bind (run row5498Orientation.signs 8 0x42314321213042b772853285b284b274725475837483b453425375435382435253424321423042b85387b285b57474834283b582438172314031b47075407483b283718381324381))).map Grid.toRows)
private def box5498_7_gram33_run0 : Option (Grid 12) := box5498_7_gram33_run0Rows.map Grid.ofRows
private theorem box5498_7_gram33_run0_eq : (box5498_7_gram31_right.bind (run row5498Orientation.signs 8 0x42314321213042b772853285b284b274725475837483b453425375435382435253424321423042b85387b285b57474834283b582438172314031b47075407483b283718381324381)) = box5498_7_gram33_run0 := by decide +kernel

private def box5498_7_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram33_run0.bind (run row5498Orientation.signs 8 0x42314321213042b772853285b284b274725475837483b453425375435382435253424321423042b85387b285b57474834283b58243817231))).map Grid.toRows)
private def box5498_7_gram33_run8 : Option (Grid 12) := box5498_7_gram33_run8Rows.map Grid.ofRows
private theorem box5498_7_gram33_run8_eq : (box5498_7_gram33_run0.bind (run row5498Orientation.signs 8 0x42314321213042b772853285b284b274725475837483b453425375435382435253424321423042b85387b285b57474834283b58243817231)) = box5498_7_gram33_run8 := by decide +kernel

private def box5498_7_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram33_run8.bind (run row5498Orientation.signs 8 0x42314321213042b772853285b284b274725475837483b453425375435382435253424321423042b8))).map Grid.toRows)
private def box5498_7_gram33_run16 : Option (Grid 12) := box5498_7_gram33_run16Rows.map Grid.ofRows
private theorem box5498_7_gram33_run16_eq : (box5498_7_gram33_run8.bind (run row5498Orientation.signs 8 0x42314321213042b772853285b284b274725475837483b453425375435382435253424321423042b8)) = box5498_7_gram33_run16 := by decide +kernel

private def box5498_7_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram33_run16.bind (run row5498Orientation.signs 8 0x42314321213042b772853285b284b274725475837483b453))).map Grid.toRows)
private def box5498_7_gram33_run24 : Option (Grid 12) := box5498_7_gram33_run24Rows.map Grid.ofRows
private theorem box5498_7_gram33_run24_eq : (box5498_7_gram33_run16.bind (run row5498Orientation.signs 8 0x42314321213042b772853285b284b274725475837483b453)) = box5498_7_gram33_run24 := by decide +kernel

private def box5498_7_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram33_run24.bind (run row5498Orientation.signs 4 0x42314321213042b7))).map Grid.toRows)
private def box5498_7_gram33_run32 : Option (Grid 12) := box5498_7_gram33_run32Rows.map Grid.ofRows
private theorem box5498_7_gram33_run32_eq : (box5498_7_gram33_run24.bind (run row5498Orientation.signs 4 0x42314321213042b7)) = box5498_7_gram33_run32 := by decide +kernel

private theorem box5498_7_gram33_run : box5498_7_gram31_right.bind (run row5498Orientation.signs 36 0x42314321213042b772853285b284b274725475837483b453425375435382435253424321423042b85387b285b57474834283b582438172314031b47075407483b283718381324381) = box5498_7_gram33_run32 :=
  run_from_eq row5498Orientation.signs 8 28 0x42314321213042b772853285b284b274725475837483b453425375435382435253424321423042b85387b285b57474834283b582438172314031b47075407483b283718381324381 box5498_7_gram33_run0_eq (run_from_eq row5498Orientation.signs 8 20 0x42314321213042b772853285b284b274725475837483b453425375435382435253424321423042b85387b285b57474834283b58243817231 box5498_7_gram33_run8_eq (run_from_eq row5498Orientation.signs 8 12 0x42314321213042b772853285b284b274725475837483b453425375435382435253424321423042b8 box5498_7_gram33_run16_eq (run_from_eq row5498Orientation.signs 8 4 0x42314321213042b772853285b284b274725475837483b453 box5498_7_gram33_run24_eq (box5498_7_gram33_run32_eq))))

def box5498_7_gram33 : Tree 12 := .close 36 0x42314321213042b772853285b284b274725475837483b453425375435382435253424321423042b85387b285b57474834283b582438172314031b47075407483b283718381324381
private theorem box5498_7_gram33_checked : box5498_7_gram33.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram31_right = true :=
  Tree.checkToFrom_close_eq box5498_7_gram33_run (by decide +kernel)

def box5498_7_gram31 : Tree 12 := .split 13 0xb0624031b285b5824381b285b582536250628132658281628632 3 8 (90745389818228) box5498_7_gram32 box5498_7_gram33
private theorem box5498_7_gram31_checked : box5498_7_gram31.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram25_right = true :=
  Tree.checkToFrom_split_eq box5498_7_gram31_run box5498_7_gram31_left_eq box5498_7_gram31_right_eq box5498_7_gram32_checked box5498_7_gram33_checked

def box5498_7_gram25 : Tree 12 := .split 9 0x603232102130321021303210213032102130 2 8 (-183543774278827) box5498_7_gram26 box5498_7_gram31
private theorem box5498_7_gram25_checked : box5498_7_gram25.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram17_right = true :=
  Tree.checkToFrom_split_eq box5498_7_gram25_run box5498_7_gram25_left_eq box5498_7_gram25_right_eq box5498_7_gram26_checked box5498_7_gram31_checked

def box5498_7_gram17 : Tree 12 := .split 1 0x5387 2 3 (81964125010849) box5498_7_gram18 box5498_7_gram25
private theorem box5498_7_gram17_checked : box5498_7_gram17.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box5498_7_gram17_run box5498_7_gram17_left_eq box5498_7_gram17_right_eq box5498_7_gram18_checked box5498_7_gram25_checked

def box5498_7_gram3 : Tree 12 := .split 2 0x65828652 3 8 (67545793703079) box5498_7_gram4 box5498_7_gram17
private theorem box5498_7_gram3_checked : box5498_7_gram3.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box5498_7_gram3_run box5498_7_gram3_left_eq box5498_7_gram3_right_eq box5498_7_gram4_checked box5498_7_gram17_checked

private theorem box5498_7_gram34_run : box5498_7_gram2_right.bind (run row5498Orientation.signs 0 0x0) = box5498_7_gram2_right :=
  run_from_zero row5498Orientation.signs 0 box5498_7_gram2_right

private def box5498_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram2_right 0 0 3 8 (67545793703079) false).map Grid.toRows)
private def box5498_7_gram34_left : Option (Grid 12) := box5498_7_gram34_leftRows.map Grid.ofRows
private theorem box5498_7_gram34_left_eq : splitChild? row5498Orientation.signs box5498_7_gram2_right 0 0 3 8 (67545793703079) false = box5498_7_gram34_left := by decide +kernel

private def box5498_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram2_right 0 0 3 8 (67545793703079) true).map Grid.toRows)
private def box5498_7_gram34_right : Option (Grid 12) := box5498_7_gram34_rightRows.map Grid.ofRows
private theorem box5498_7_gram34_right_eq : splitChild? row5498Orientation.signs box5498_7_gram2_right 0 0 3 8 (67545793703079) true = box5498_7_gram34_right := by decide +kernel

private def box5498_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram34_left.bind (run row5498Orientation.signs 2 0x53878073))).map Grid.toRows)
private def box5498_7_gram35_run0 : Option (Grid 12) := box5498_7_gram35_run0Rows.map Grid.ofRows
private theorem box5498_7_gram35_run0_eq : (box5498_7_gram34_left.bind (run row5498Orientation.signs 2 0x53878073)) = box5498_7_gram35_run0 := by decide +kernel

private theorem box5498_7_gram35_run : box5498_7_gram34_left.bind (run row5498Orientation.signs 2 0x53878073) = box5498_7_gram35_run0 :=
  box5498_7_gram35_run0_eq

private def box5498_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram35_run0 0 0 2 3 (81964125010849) false).map Grid.toRows)
private def box5498_7_gram35_left : Option (Grid 12) := box5498_7_gram35_leftRows.map Grid.ofRows
private theorem box5498_7_gram35_left_eq : splitChild? row5498Orientation.signs box5498_7_gram35_run0 0 0 2 3 (81964125010849) false = box5498_7_gram35_left := by decide +kernel

private def box5498_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram35_run0 0 0 2 3 (81964125010849) true).map Grid.toRows)
private def box5498_7_gram35_right : Option (Grid 12) := box5498_7_gram35_rightRows.map Grid.ofRows
private theorem box5498_7_gram35_right_eq : splitChild? row5498Orientation.signs box5498_7_gram35_run0 0 0 2 3 (81964125010849) true = box5498_7_gram35_right := by decide +kernel

private def box5498_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram35_left.bind (run row5498Orientation.signs 8 0x506272312130718365828132326161302130603232612130))).map Grid.toRows)
private def box5498_7_gram36_run0 : Option (Grid 12) := box5498_7_gram36_run0Rows.map Grid.ofRows
private theorem box5498_7_gram36_run0_eq : (box5498_7_gram35_left.bind (run row5498Orientation.signs 8 0x506272312130718365828132326161302130603232612130)) = box5498_7_gram36_run0 := by decide +kernel

private def box5498_7_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram36_run0.bind (run row5498Orientation.signs 4 0x5062723121307183))).map Grid.toRows)
private def box5498_7_gram36_run8 : Option (Grid 12) := box5498_7_gram36_run8Rows.map Grid.ofRows
private theorem box5498_7_gram36_run8_eq : (box5498_7_gram36_run0.bind (run row5498Orientation.signs 4 0x5062723121307183)) = box5498_7_gram36_run8 := by decide +kernel

private theorem box5498_7_gram36_run : box5498_7_gram35_left.bind (run row5498Orientation.signs 12 0x506272312130718365828132326161302130603232612130) = box5498_7_gram36_run8 :=
  run_from_eq row5498Orientation.signs 8 4 0x506272312130718365828132326161302130603232612130 box5498_7_gram36_run0_eq (box5498_7_gram36_run8_eq)

private def box5498_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram36_run8 0 0 2 8 (-137144582048528) false).map Grid.toRows)
private def box5498_7_gram36_left : Option (Grid 12) := box5498_7_gram36_leftRows.map Grid.ofRows
private theorem box5498_7_gram36_left_eq : splitChild? row5498Orientation.signs box5498_7_gram36_run8 0 0 2 8 (-137144582048528) false = box5498_7_gram36_left := by decide +kernel

private def box5498_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram36_run8 0 0 2 8 (-137144582048528) true).map Grid.toRows)
private def box5498_7_gram36_right : Option (Grid 12) := box5498_7_gram36_rightRows.map Grid.ofRows
private theorem box5498_7_gram36_right_eq : splitChild? row5498Orientation.signs box5498_7_gram36_run8 0 0 2 8 (-137144582048528) true = box5498_7_gram36_right := by decide +kernel

private def box5498_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram36_left.bind (run row5498Orientation.signs 4 0x7285758353825320))).map Grid.toRows)
private def box5498_7_gram37_run0 : Option (Grid 12) := box5498_7_gram37_run0Rows.map Grid.ofRows
private theorem box5498_7_gram37_run0_eq : (box5498_7_gram36_left.bind (run row5498Orientation.signs 4 0x7285758353825320)) = box5498_7_gram37_run0 := by decide +kernel

private theorem box5498_7_gram37_run : box5498_7_gram36_left.bind (run row5498Orientation.signs 4 0x7285758353825320) = box5498_7_gram37_run0 :=
  box5498_7_gram37_run0_eq

def box5498_7_gram37 : Tree 12 := .close 4 0x7285758353825320
private theorem box5498_7_gram37_checked : box5498_7_gram37.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram36_left = true :=
  Tree.checkToFrom_close_eq box5498_7_gram37_run (by decide +kernel)

private def box5498_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram36_right.bind (run row5498Orientation.signs 4 0x7285758353825320))).map Grid.toRows)
private def box5498_7_gram38_run0 : Option (Grid 12) := box5498_7_gram38_run0Rows.map Grid.ofRows
private theorem box5498_7_gram38_run0_eq : (box5498_7_gram36_right.bind (run row5498Orientation.signs 4 0x7285758353825320)) = box5498_7_gram38_run0 := by decide +kernel

private theorem box5498_7_gram38_run : box5498_7_gram36_right.bind (run row5498Orientation.signs 4 0x7285758353825320) = box5498_7_gram38_run0 :=
  box5498_7_gram38_run0_eq

def box5498_7_gram38 : Tree 12 := .close 4 0x7285758353825320
private theorem box5498_7_gram38_checked : box5498_7_gram38.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram36_right = true :=
  Tree.checkToFrom_close_eq box5498_7_gram38_run (by decide +kernel)

def box5498_7_gram36 : Tree 12 := .split 12 0x506272312130718365828132326161302130603232612130 2 8 (-137144582048528) box5498_7_gram37 box5498_7_gram38
private theorem box5498_7_gram36_checked : box5498_7_gram36.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram35_left = true :=
  Tree.checkToFrom_split_eq box5498_7_gram36_run box5498_7_gram36_left_eq box5498_7_gram36_right_eq box5498_7_gram37_checked box5498_7_gram38_checked

private def box5498_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram35_right.bind (run row5498Orientation.signs 8 0x873083207083807380328320807383203210803221308062603232102130))).map Grid.toRows)
private def box5498_7_gram39_run0 : Option (Grid 12) := box5498_7_gram39_run0Rows.map Grid.ofRows
private theorem box5498_7_gram39_run0_eq : (box5498_7_gram35_right.bind (run row5498Orientation.signs 8 0x873083207083807380328320807383203210803221308062603232102130)) = box5498_7_gram39_run0 := by decide +kernel

private def box5498_7_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram39_run0.bind (run row5498Orientation.signs 7 0x8730832070838073803283208073))).map Grid.toRows)
private def box5498_7_gram39_run8 : Option (Grid 12) := box5498_7_gram39_run8Rows.map Grid.ofRows
private theorem box5498_7_gram39_run8_eq : (box5498_7_gram39_run0.bind (run row5498Orientation.signs 7 0x8730832070838073803283208073)) = box5498_7_gram39_run8 := by decide +kernel

private theorem box5498_7_gram39_run : box5498_7_gram35_right.bind (run row5498Orientation.signs 15 0x873083207083807380328320807383203210803221308062603232102130) = box5498_7_gram39_run8 :=
  run_from_eq row5498Orientation.signs 8 7 0x873083207083807380328320807383203210803221308062603232102130 box5498_7_gram39_run0_eq (box5498_7_gram39_run8_eq)

def box5498_7_gram39 : Tree 12 := .close 15 0x873083207083807380328320807383203210803221308062603232102130
private theorem box5498_7_gram39_checked : box5498_7_gram39.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram35_right = true :=
  Tree.checkToFrom_close_eq box5498_7_gram39_run (by decide +kernel)

def box5498_7_gram35 : Tree 12 := .split 2 0x53878073 2 3 (81964125010849) box5498_7_gram36 box5498_7_gram39
private theorem box5498_7_gram35_checked : box5498_7_gram35.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram34_left = true :=
  Tree.checkToFrom_split_eq box5498_7_gram35_run box5498_7_gram35_left_eq box5498_7_gram35_right_eq box5498_7_gram36_checked box5498_7_gram39_checked

private theorem box5498_7_gram40_run : box5498_7_gram34_right.bind (run row5498Orientation.signs 0 0x0) = box5498_7_gram34_right :=
  run_from_zero row5498Orientation.signs 0 box5498_7_gram34_right

private def box5498_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram34_right 0 0 2 3 (81964125010849) false).map Grid.toRows)
private def box5498_7_gram40_left : Option (Grid 12) := box5498_7_gram40_leftRows.map Grid.ofRows
private theorem box5498_7_gram40_left_eq : splitChild? row5498Orientation.signs box5498_7_gram34_right 0 0 2 3 (81964125010849) false = box5498_7_gram40_left := by decide +kernel

private def box5498_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram34_right 0 0 2 3 (81964125010849) true).map Grid.toRows)
private def box5498_7_gram40_right : Option (Grid 12) := box5498_7_gram40_rightRows.map Grid.ofRows
private theorem box5498_7_gram40_right_eq : splitChild? row5498Orientation.signs box5498_7_gram34_right 0 0 2 3 (81964125010849) true = box5498_7_gram40_right := by decide +kernel

private def box5498_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram40_left.bind (run row5498Orientation.signs 8 0x748343814031813243817231213071838132326161302130506260323261213065828632))).map Grid.toRows)
private def box5498_7_gram41_run0 : Option (Grid 12) := box5498_7_gram41_run0Rows.map Grid.ofRows
private theorem box5498_7_gram41_run0_eq : (box5498_7_gram40_left.bind (run row5498Orientation.signs 8 0x748343814031813243817231213071838132326161302130506260323261213065828632)) = box5498_7_gram41_run0 := by decide +kernel

private def box5498_7_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram41_run0.bind (run row5498Orientation.signs 8 0x7483438140318132438172312130718381323261))).map Grid.toRows)
private def box5498_7_gram41_run8 : Option (Grid 12) := box5498_7_gram41_run8Rows.map Grid.ofRows
private theorem box5498_7_gram41_run8_eq : (box5498_7_gram41_run0.bind (run row5498Orientation.signs 8 0x7483438140318132438172312130718381323261)) = box5498_7_gram41_run8 := by decide +kernel

private def box5498_7_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram41_run8.bind (run row5498Orientation.signs 2 0x74834381))).map Grid.toRows)
private def box5498_7_gram41_run16 : Option (Grid 12) := box5498_7_gram41_run16Rows.map Grid.ofRows
private theorem box5498_7_gram41_run16_eq : (box5498_7_gram41_run8.bind (run row5498Orientation.signs 2 0x74834381)) = box5498_7_gram41_run16 := by decide +kernel

private theorem box5498_7_gram41_run : box5498_7_gram40_left.bind (run row5498Orientation.signs 18 0x748343814031813243817231213071838132326161302130506260323261213065828632) = box5498_7_gram41_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0x748343814031813243817231213071838132326161302130506260323261213065828632 box5498_7_gram41_run0_eq (run_from_eq row5498Orientation.signs 8 2 0x7483438140318132438172312130718381323261 box5498_7_gram41_run8_eq (box5498_7_gram41_run16_eq))

private def box5498_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram41_run16 0 0 2 8 (-137144582048528) false).map Grid.toRows)
private def box5498_7_gram41_left : Option (Grid 12) := box5498_7_gram41_leftRows.map Grid.ofRows
private theorem box5498_7_gram41_left_eq : splitChild? row5498Orientation.signs box5498_7_gram41_run16 0 0 2 8 (-137144582048528) false = box5498_7_gram41_left := by decide +kernel

private def box5498_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram41_run16 0 0 2 8 (-137144582048528) true).map Grid.toRows)
private def box5498_7_gram41_right : Option (Grid 12) := box5498_7_gram41_rightRows.map Grid.ofRows
private theorem box5498_7_gram41_right_eq : splitChild? row5498Orientation.signs box5498_7_gram41_run16 0 0 2 8 (-137144582048528) true = box5498_7_gram41_right := by decide +kernel

private def box5498_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram41_left.bind (run row5498Orientation.signs 6 0x825353825362538765827540))).map Grid.toRows)
private def box5498_7_gram42_run0 : Option (Grid 12) := box5498_7_gram42_run0Rows.map Grid.ofRows
private theorem box5498_7_gram42_run0_eq : (box5498_7_gram41_left.bind (run row5498Orientation.signs 6 0x825353825362538765827540)) = box5498_7_gram42_run0 := by decide +kernel

private theorem box5498_7_gram42_run : box5498_7_gram41_left.bind (run row5498Orientation.signs 6 0x825353825362538765827540) = box5498_7_gram42_run0 :=
  box5498_7_gram42_run0_eq

def box5498_7_gram42 : Tree 12 := .close 6 0x825353825362538765827540
private theorem box5498_7_gram42_checked : box5498_7_gram42.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram41_left = true :=
  Tree.checkToFrom_close_eq box5498_7_gram42_run (by decide +kernel)

private def box5498_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram41_right.bind (run row5498Orientation.signs 4 0x3287728572837540))).map Grid.toRows)
private def box5498_7_gram43_run0 : Option (Grid 12) := box5498_7_gram43_run0Rows.map Grid.ofRows
private theorem box5498_7_gram43_run0_eq : (box5498_7_gram41_right.bind (run row5498Orientation.signs 4 0x3287728572837540)) = box5498_7_gram43_run0 := by decide +kernel

private theorem box5498_7_gram43_run : box5498_7_gram41_right.bind (run row5498Orientation.signs 4 0x3287728572837540) = box5498_7_gram43_run0 :=
  box5498_7_gram43_run0_eq

def box5498_7_gram43 : Tree 12 := .close 4 0x3287728572837540
private theorem box5498_7_gram43_checked : box5498_7_gram43.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram41_right = true :=
  Tree.checkToFrom_close_eq box5498_7_gram43_run (by decide +kernel)

def box5498_7_gram41 : Tree 12 := .split 18 0x748343814031813243817231213071838132326161302130506260323261213065828632 2 8 (-137144582048528) box5498_7_gram42 box5498_7_gram43
private theorem box5498_7_gram41_checked : box5498_7_gram41.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram40_left = true :=
  Tree.checkToFrom_split_eq box5498_7_gram41_run box5498_7_gram41_left_eq box5498_7_gram41_right_eq box5498_7_gram42_checked box5498_7_gram43_checked

private def box5498_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram40_right.bind (run row5498Orientation.signs 8 0x21308132403132107483506243812130321065828632813260322130321081622130))).map Grid.toRows)
private def box5498_7_gram44_run0 : Option (Grid 12) := box5498_7_gram44_run0Rows.map Grid.ofRows
private theorem box5498_7_gram44_run0_eq : (box5498_7_gram40_right.bind (run row5498Orientation.signs 8 0x21308132403132107483506243812130321065828632813260322130321081622130)) = box5498_7_gram44_run0 := by decide +kernel

private def box5498_7_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram44_run0.bind (run row5498Orientation.signs 8 0x213081324031321074835062438121303210))).map Grid.toRows)
private def box5498_7_gram44_run8 : Option (Grid 12) := box5498_7_gram44_run8Rows.map Grid.ofRows
private theorem box5498_7_gram44_run8_eq : (box5498_7_gram44_run0.bind (run row5498Orientation.signs 8 0x213081324031321074835062438121303210)) = box5498_7_gram44_run8 := by decide +kernel

private def box5498_7_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram44_run8.bind (run row5498Orientation.signs 1 0x2130))).map Grid.toRows)
private def box5498_7_gram44_run16 : Option (Grid 12) := box5498_7_gram44_run16Rows.map Grid.ofRows
private theorem box5498_7_gram44_run16_eq : (box5498_7_gram44_run8.bind (run row5498Orientation.signs 1 0x2130)) = box5498_7_gram44_run16 := by decide +kernel

private theorem box5498_7_gram44_run : box5498_7_gram40_right.bind (run row5498Orientation.signs 17 0x21308132403132107483506243812130321065828632813260322130321081622130) = box5498_7_gram44_run16 :=
  run_from_eq row5498Orientation.signs 8 9 0x21308132403132107483506243812130321065828632813260322130321081622130 box5498_7_gram44_run0_eq (run_from_eq row5498Orientation.signs 8 1 0x213081324031321074835062438121303210 box5498_7_gram44_run8_eq (box5498_7_gram44_run16_eq))

private def box5498_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram44_run16 0 0 2 8 (-137144582048528) false).map Grid.toRows)
private def box5498_7_gram44_left : Option (Grid 12) := box5498_7_gram44_leftRows.map Grid.ofRows
private theorem box5498_7_gram44_left_eq : splitChild? row5498Orientation.signs box5498_7_gram44_run16 0 0 2 8 (-137144582048528) false = box5498_7_gram44_left := by decide +kernel

private def box5498_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram44_run16 0 0 2 8 (-137144582048528) true).map Grid.toRows)
private def box5498_7_gram44_right : Option (Grid 12) := box5498_7_gram44_rightRows.map Grid.ofRows
private theorem box5498_7_gram44_right_eq : splitChild? row5498Orientation.signs box5498_7_gram44_run16 0 0 2 8 (-137144582048528) true = box5498_7_gram44_right := by decide +kernel

private def box5498_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram44_left.bind (run row5498Orientation.signs 7 0x3285538253625387658286327540))).map Grid.toRows)
private def box5498_7_gram45_run0 : Option (Grid 12) := box5498_7_gram45_run0Rows.map Grid.ofRows
private theorem box5498_7_gram45_run0_eq : (box5498_7_gram44_left.bind (run row5498Orientation.signs 7 0x3285538253625387658286327540)) = box5498_7_gram45_run0 := by decide +kernel

private theorem box5498_7_gram45_run : box5498_7_gram44_left.bind (run row5498Orientation.signs 7 0x3285538253625387658286327540) = box5498_7_gram45_run0 :=
  box5498_7_gram45_run0_eq

def box5498_7_gram45 : Tree 12 := .close 7 0x3285538253625387658286327540
private theorem box5498_7_gram45_checked : box5498_7_gram45.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram44_left = true :=
  Tree.checkToFrom_close_eq box5498_7_gram45_run (by decide +kernel)

private def box5498_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram44_right.bind (run row5498Orientation.signs 1 0x8321))).map Grid.toRows)
private def box5498_7_gram46_run0 : Option (Grid 12) := box5498_7_gram46_run0Rows.map Grid.ofRows
private theorem box5498_7_gram46_run0_eq : (box5498_7_gram44_right.bind (run row5498Orientation.signs 1 0x8321)) = box5498_7_gram46_run0 := by decide +kernel

private theorem box5498_7_gram46_run : box5498_7_gram44_right.bind (run row5498Orientation.signs 1 0x8321) = box5498_7_gram46_run0 :=
  box5498_7_gram46_run0_eq

def box5498_7_gram46 : Tree 12 := .close 1 0x8321
private theorem box5498_7_gram46_checked : box5498_7_gram46.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram44_right = true :=
  Tree.checkToFrom_close_eq box5498_7_gram46_run (by decide +kernel)

def box5498_7_gram44 : Tree 12 := .split 17 0x21308132403132107483506243812130321065828632813260322130321081622130 2 8 (-137144582048528) box5498_7_gram45 box5498_7_gram46
private theorem box5498_7_gram44_checked : box5498_7_gram44.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram40_right = true :=
  Tree.checkToFrom_split_eq box5498_7_gram44_run box5498_7_gram44_left_eq box5498_7_gram44_right_eq box5498_7_gram45_checked box5498_7_gram46_checked

def box5498_7_gram40 : Tree 12 := .split 0 0x0 2 3 (81964125010849) box5498_7_gram41 box5498_7_gram44
private theorem box5498_7_gram40_checked : box5498_7_gram40.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram34_right = true :=
  Tree.checkToFrom_split_eq box5498_7_gram40_run box5498_7_gram40_left_eq box5498_7_gram40_right_eq box5498_7_gram41_checked box5498_7_gram44_checked

def box5498_7_gram34 : Tree 12 := .split 0 0x0 3 8 (67545793703079) box5498_7_gram35 box5498_7_gram40
private theorem box5498_7_gram34_checked : box5498_7_gram34.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box5498_7_gram34_run box5498_7_gram34_left_eq box5498_7_gram34_right_eq box5498_7_gram35_checked box5498_7_gram40_checked

def box5498_7_gram2 : Tree 12 := .split 0 0x0 2 8 (-160344178163677) box5498_7_gram3 box5498_7_gram34
private theorem box5498_7_gram2_checked : box5498_7_gram2.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box5498_7_gram2_run box5498_7_gram2_left_eq box5498_7_gram2_right_eq box5498_7_gram3_checked box5498_7_gram34_checked

private theorem box5498_7_gram47_run : box5498_7_gram1_right.bind (run row5498Orientation.signs 0 0x0) = box5498_7_gram1_right :=
  run_from_zero row5498Orientation.signs 0 box5498_7_gram1_right

private def box5498_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram1_right 0 0 2 8 (-160344178163677) false).map Grid.toRows)
private def box5498_7_gram47_left : Option (Grid 12) := box5498_7_gram47_leftRows.map Grid.ofRows
private theorem box5498_7_gram47_left_eq : splitChild? row5498Orientation.signs box5498_7_gram1_right 0 0 2 8 (-160344178163677) false = box5498_7_gram47_left := by decide +kernel

private def box5498_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram1_right 0 0 2 8 (-160344178163677) true).map Grid.toRows)
private def box5498_7_gram47_right : Option (Grid 12) := box5498_7_gram47_rightRows.map Grid.ofRows
private theorem box5498_7_gram47_right_eq : splitChild? row5498Orientation.signs box5498_7_gram1_right 0 0 2 8 (-160344178163677) true = box5498_7_gram47_right := by decide +kernel

private def box5498_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram47_left.bind (run row5498Orientation.signs 2 0x42858652))).map Grid.toRows)
private def box5498_7_gram48_run0 : Option (Grid 12) := box5498_7_gram48_run0Rows.map Grid.ofRows
private theorem box5498_7_gram48_run0_eq : (box5498_7_gram47_left.bind (run row5498Orientation.signs 2 0x42858652)) = box5498_7_gram48_run0 := by decide +kernel

private theorem box5498_7_gram48_run : box5498_7_gram47_left.bind (run row5498Orientation.signs 2 0x42858652) = box5498_7_gram48_run0 :=
  box5498_7_gram48_run0_eq

private def box5498_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram48_run0 0 0 3 8 (160344178163677) false).map Grid.toRows)
private def box5498_7_gram48_left : Option (Grid 12) := box5498_7_gram48_leftRows.map Grid.ofRows
private theorem box5498_7_gram48_left_eq : splitChild? row5498Orientation.signs box5498_7_gram48_run0 0 0 3 8 (160344178163677) false = box5498_7_gram48_left := by decide +kernel

private def box5498_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram48_run0 0 0 3 8 (160344178163677) true).map Grid.toRows)
private def box5498_7_gram48_right : Option (Grid 12) := box5498_7_gram48_rightRows.map Grid.ofRows
private theorem box5498_7_gram48_right_eq : splitChild? row5498Orientation.signs box5498_7_gram48_run0 0 0 3 8 (160344178163677) true = box5498_7_gram48_right := by decide +kernel

private theorem box5498_7_gram49_run : box5498_7_gram48_left.bind (run row5498Orientation.signs 0 0x0) = box5498_7_gram48_left :=
  run_from_zero row5498Orientation.signs 0 box5498_7_gram48_left

private def box5498_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram48_left 0 0 2 3 (81964125010849) false).map Grid.toRows)
private def box5498_7_gram49_left : Option (Grid 12) := box5498_7_gram49_leftRows.map Grid.ofRows
private theorem box5498_7_gram49_left_eq : splitChild? row5498Orientation.signs box5498_7_gram48_left 0 0 2 3 (81964125010849) false = box5498_7_gram49_left := by decide +kernel

private def box5498_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram48_left 0 0 2 3 (81964125010849) true).map Grid.toRows)
private def box5498_7_gram49_right : Option (Grid 12) := box5498_7_gram49_rightRows.map Grid.ofRows
private theorem box5498_7_gram49_right_eq : splitChild? row5498Orientation.signs box5498_7_gram48_left 0 0 2 3 (81964125010849) true = box5498_7_gram49_right := by decide +kernel

private def box5498_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram49_left.bind (run row5498Orientation.signs 8 0xb062213032612130b2833261613021306032))).map Grid.toRows)
private def box5498_7_gram50_run0 : Option (Grid 12) := box5498_7_gram50_run0Rows.map Grid.ofRows
private theorem box5498_7_gram50_run0_eq : (box5498_7_gram49_left.bind (run row5498Orientation.signs 8 0xb062213032612130b2833261613021306032)) = box5498_7_gram50_run0 := by decide +kernel

private def box5498_7_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram50_run0.bind (run row5498Orientation.signs 1 0xb062))).map Grid.toRows)
private def box5498_7_gram50_run8 : Option (Grid 12) := box5498_7_gram50_run8Rows.map Grid.ofRows
private theorem box5498_7_gram50_run8_eq : (box5498_7_gram50_run0.bind (run row5498Orientation.signs 1 0xb062)) = box5498_7_gram50_run8 := by decide +kernel

private theorem box5498_7_gram50_run : box5498_7_gram49_left.bind (run row5498Orientation.signs 9 0xb062213032612130b2833261613021306032) = box5498_7_gram50_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0xb062213032612130b2833261613021306032 box5498_7_gram50_run0_eq (box5498_7_gram50_run8_eq)

private def box5498_7_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram50_run8 0 0 2 8 (-183543774278827) false).map Grid.toRows)
private def box5498_7_gram50_left : Option (Grid 12) := box5498_7_gram50_leftRows.map Grid.ofRows
private theorem box5498_7_gram50_left_eq : splitChild? row5498Orientation.signs box5498_7_gram50_run8 0 0 2 8 (-183543774278827) false = box5498_7_gram50_left := by decide +kernel

private def box5498_7_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram50_run8 0 0 2 8 (-183543774278827) true).map Grid.toRows)
private def box5498_7_gram50_right : Option (Grid 12) := box5498_7_gram50_rightRows.map Grid.ofRows
private theorem box5498_7_gram50_right_eq : splitChild? row5498Orientation.signs box5498_7_gram50_run8 0 0 2 8 (-183543774278827) true = box5498_7_gram50_right := by decide +kernel

private def box5498_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram50_left.bind (run row5498Orientation.signs 8 0x21636152513251205063538775b0b5825362b0625062b283658286528632))).map Grid.toRows)
private def box5498_7_gram51_run0 : Option (Grid 12) := box5498_7_gram51_run0Rows.map Grid.ofRows
private theorem box5498_7_gram51_run0_eq : (box5498_7_gram50_left.bind (run row5498Orientation.signs 8 0x21636152513251205063538775b0b5825362b0625062b283658286528632)) = box5498_7_gram51_run0 := by decide +kernel

private def box5498_7_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram51_run0.bind (run row5498Orientation.signs 7 0x21636152513251205063538775b0))).map Grid.toRows)
private def box5498_7_gram51_run8 : Option (Grid 12) := box5498_7_gram51_run8Rows.map Grid.ofRows
private theorem box5498_7_gram51_run8_eq : (box5498_7_gram51_run0.bind (run row5498Orientation.signs 7 0x21636152513251205063538775b0)) = box5498_7_gram51_run8 := by decide +kernel

private theorem box5498_7_gram51_run : box5498_7_gram50_left.bind (run row5498Orientation.signs 15 0x21636152513251205063538775b0b5825362b0625062b283658286528632) = box5498_7_gram51_run8 :=
  run_from_eq row5498Orientation.signs 8 7 0x21636152513251205063538775b0b5825362b0625062b283658286528632 box5498_7_gram51_run0_eq (box5498_7_gram51_run8_eq)

def box5498_7_gram51 : Tree 12 := .close 15 0x21636152513251205063538775b0b5825362b0625062b283658286528632
private theorem box5498_7_gram51_checked : box5498_7_gram51.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram50_left = true :=
  Tree.checkToFrom_close_eq box5498_7_gram51_run (by decide +kernel)

private def box5498_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram50_right.bind (run row5498Orientation.signs 5 0x53625062658281628632))).map Grid.toRows)
private def box5498_7_gram52_run0 : Option (Grid 12) := box5498_7_gram52_run0Rows.map Grid.ofRows
private theorem box5498_7_gram52_run0_eq : (box5498_7_gram50_right.bind (run row5498Orientation.signs 5 0x53625062658281628632)) = box5498_7_gram52_run0 := by decide +kernel

private theorem box5498_7_gram52_run : box5498_7_gram50_right.bind (run row5498Orientation.signs 5 0x53625062658281628632) = box5498_7_gram52_run0 :=
  box5498_7_gram52_run0_eq

private def box5498_7_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram52_run0 0 0 3 8 (137144582048527) false).map Grid.toRows)
private def box5498_7_gram52_left : Option (Grid 12) := box5498_7_gram52_leftRows.map Grid.ofRows
private theorem box5498_7_gram52_left_eq : splitChild? row5498Orientation.signs box5498_7_gram52_run0 0 0 3 8 (137144582048527) false = box5498_7_gram52_left := by decide +kernel

private def box5498_7_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram52_run0 0 0 3 8 (137144582048527) true).map Grid.toRows)
private def box5498_7_gram52_right : Option (Grid 12) := box5498_7_gram52_rightRows.map Grid.ofRows
private theorem box5498_7_gram52_right_eq : splitChild? row5498Orientation.signs box5498_7_gram52_run0 0 0 3 8 (137144582048527) true = box5498_7_gram52_right := by decide +kernel

private def box5498_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram52_left.bind (run row5498Orientation.signs 8 0x5432432142b85387b4707540407140317483438171838132))).map Grid.toRows)
private def box5498_7_gram53_run0 : Option (Grid 12) := box5498_7_gram53_run0Rows.map Grid.ofRows
private theorem box5498_7_gram53_run0_eq : (box5498_7_gram52_left.bind (run row5498Orientation.signs 8 0x5432432142b85387b4707540407140317483438171838132)) = box5498_7_gram53_run0 := by decide +kernel

private def box5498_7_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram53_run0.bind (run row5498Orientation.signs 4 0x5432432142b85387))).map Grid.toRows)
private def box5498_7_gram53_run8 : Option (Grid 12) := box5498_7_gram53_run8Rows.map Grid.ofRows
private theorem box5498_7_gram53_run8_eq : (box5498_7_gram53_run0.bind (run row5498Orientation.signs 4 0x5432432142b85387)) = box5498_7_gram53_run8 := by decide +kernel

private theorem box5498_7_gram53_run : box5498_7_gram52_left.bind (run row5498Orientation.signs 12 0x5432432142b85387b4707540407140317483438171838132) = box5498_7_gram53_run8 :=
  run_from_eq row5498Orientation.signs 8 4 0x5432432142b85387b4707540407140317483438171838132 box5498_7_gram53_run0_eq (box5498_7_gram53_run8_eq)

def box5498_7_gram53 : Tree 12 := .close 12 0x5432432142b85387b4707540407140317483438171838132
private theorem box5498_7_gram53_checked : box5498_7_gram53.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram52_left = true :=
  Tree.checkToFrom_close_eq box5498_7_gram53_run (by decide +kernel)

private def box5498_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram52_right.bind (run row5498Orientation.signs 8 0x21b6b184b471b4707483b173b162b062438140314387b28371838173))).map Grid.toRows)
private def box5498_7_gram54_run0 : Option (Grid 12) := box5498_7_gram54_run0Rows.map Grid.ofRows
private theorem box5498_7_gram54_run0_eq : (box5498_7_gram52_right.bind (run row5498Orientation.signs 8 0x21b6b184b471b4707483b173b162b062438140314387b28371838173)) = box5498_7_gram54_run0 := by decide +kernel

private def box5498_7_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram54_run0.bind (run row5498Orientation.signs 6 0x21b6b184b471b4707483b173))).map Grid.toRows)
private def box5498_7_gram54_run8 : Option (Grid 12) := box5498_7_gram54_run8Rows.map Grid.ofRows
private theorem box5498_7_gram54_run8_eq : (box5498_7_gram54_run0.bind (run row5498Orientation.signs 6 0x21b6b184b471b4707483b173)) = box5498_7_gram54_run8 := by decide +kernel

private theorem box5498_7_gram54_run : box5498_7_gram52_right.bind (run row5498Orientation.signs 14 0x21b6b184b471b4707483b173b162b062438140314387b28371838173) = box5498_7_gram54_run8 :=
  run_from_eq row5498Orientation.signs 8 6 0x21b6b184b471b4707483b173b162b062438140314387b28371838173 box5498_7_gram54_run0_eq (box5498_7_gram54_run8_eq)

def box5498_7_gram54 : Tree 12 := .close 14 0x21b6b184b471b4707483b173b162b062438140314387b28371838173
private theorem box5498_7_gram54_checked : box5498_7_gram54.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram52_right = true :=
  Tree.checkToFrom_close_eq box5498_7_gram54_run (by decide +kernel)

def box5498_7_gram52 : Tree 12 := .split 5 0x53625062658281628632 3 8 (137144582048527) box5498_7_gram53 box5498_7_gram54
private theorem box5498_7_gram52_checked : box5498_7_gram52.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram50_right = true :=
  Tree.checkToFrom_split_eq box5498_7_gram52_run box5498_7_gram52_left_eq box5498_7_gram52_right_eq box5498_7_gram53_checked box5498_7_gram54_checked

def box5498_7_gram50 : Tree 12 := .split 9 0xb062213032612130b2833261613021306032 2 8 (-183543774278827) box5498_7_gram51 box5498_7_gram52
private theorem box5498_7_gram50_checked : box5498_7_gram50.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram49_left = true :=
  Tree.checkToFrom_split_eq box5498_7_gram50_run box5498_7_gram50_left_eq box5498_7_gram50_right_eq box5498_7_gram51_checked box5498_7_gram52_checked

private def box5498_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram49_right.bind (run row5498Orientation.signs 8 0xb062506260323210658286326132213032102130321021303210b2832130))).map Grid.toRows)
private def box5498_7_gram55_run0 : Option (Grid 12) := box5498_7_gram55_run0Rows.map Grid.ofRows
private theorem box5498_7_gram55_run0_eq : (box5498_7_gram49_right.bind (run row5498Orientation.signs 8 0xb062506260323210658286326132213032102130321021303210b2832130)) = box5498_7_gram55_run0 := by decide +kernel

private def box5498_7_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram55_run0.bind (run row5498Orientation.signs 7 0xb062506260323210658286326132))).map Grid.toRows)
private def box5498_7_gram55_run8 : Option (Grid 12) := box5498_7_gram55_run8Rows.map Grid.ofRows
private theorem box5498_7_gram55_run8_eq : (box5498_7_gram55_run0.bind (run row5498Orientation.signs 7 0xb062506260323210658286326132)) = box5498_7_gram55_run8 := by decide +kernel

private theorem box5498_7_gram55_run : box5498_7_gram49_right.bind (run row5498Orientation.signs 15 0xb062506260323210658286326132213032102130321021303210b2832130) = box5498_7_gram55_run8 :=
  run_from_eq row5498Orientation.signs 8 7 0xb062506260323210658286326132213032102130321021303210b2832130 box5498_7_gram55_run0_eq (box5498_7_gram55_run8_eq)

private def box5498_7_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram55_run8 0 0 2 8 (-183543774278827) false).map Grid.toRows)
private def box5498_7_gram55_left : Option (Grid 12) := box5498_7_gram55_leftRows.map Grid.ofRows
private theorem box5498_7_gram55_left_eq : splitChild? row5498Orientation.signs box5498_7_gram55_run8 0 0 2 8 (-183543774278827) false = box5498_7_gram55_left := by decide +kernel

private def box5498_7_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram55_run8 0 0 2 8 (-183543774278827) true).map Grid.toRows)
private def box5498_7_gram55_right : Option (Grid 12) := box5498_7_gram55_rightRows.map Grid.ofRows
private theorem box5498_7_gram55_right_eq : splitChild? row5498Orientation.signs box5498_7_gram55_run8 0 0 2 8 (-183543774278827) true = box5498_7_gram55_right := by decide +kernel

private def box5498_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram55_left.bind (run row5498Orientation.signs 8 0x3241438774b5b53242b85387b582b36275b0b283b582))).map Grid.toRows)
private def box5498_7_gram56_run0 : Option (Grid 12) := box5498_7_gram56_run0Rows.map Grid.ofRows
private theorem box5498_7_gram56_run0_eq : (box5498_7_gram55_left.bind (run row5498Orientation.signs 8 0x3241438774b5b53242b85387b582b36275b0b283b582)) = box5498_7_gram56_run0 := by decide +kernel

private def box5498_7_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram56_run0.bind (run row5498Orientation.signs 3 0x3241438774b5))).map Grid.toRows)
private def box5498_7_gram56_run8 : Option (Grid 12) := box5498_7_gram56_run8Rows.map Grid.ofRows
private theorem box5498_7_gram56_run8_eq : (box5498_7_gram56_run0.bind (run row5498Orientation.signs 3 0x3241438774b5)) = box5498_7_gram56_run8 := by decide +kernel

private theorem box5498_7_gram56_run : box5498_7_gram55_left.bind (run row5498Orientation.signs 11 0x3241438774b5b53242b85387b582b36275b0b283b582) = box5498_7_gram56_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0x3241438774b5b53242b85387b582b36275b0b283b582 box5498_7_gram56_run0_eq (box5498_7_gram56_run8_eq)

def box5498_7_gram56 : Tree 12 := .close 11 0x3241438774b5b53242b85387b582b36275b0b283b582
private theorem box5498_7_gram56_checked : box5498_7_gram56.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram55_left = true :=
  Tree.checkToFrom_close_eq box5498_7_gram56_run (by decide +kernel)

private def box5498_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram55_right.bind (run row5498Orientation.signs 8 0x403175b0536250624381b582658281628632))).map Grid.toRows)
private def box5498_7_gram57_run0 : Option (Grid 12) := box5498_7_gram57_run0Rows.map Grid.ofRows
private theorem box5498_7_gram57_run0_eq : (box5498_7_gram55_right.bind (run row5498Orientation.signs 8 0x403175b0536250624381b582658281628632)) = box5498_7_gram57_run0 := by decide +kernel

private def box5498_7_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram57_run0.bind (run row5498Orientation.signs 1 0x4031))).map Grid.toRows)
private def box5498_7_gram57_run8 : Option (Grid 12) := box5498_7_gram57_run8Rows.map Grid.ofRows
private theorem box5498_7_gram57_run8_eq : (box5498_7_gram57_run0.bind (run row5498Orientation.signs 1 0x4031)) = box5498_7_gram57_run8 := by decide +kernel

private theorem box5498_7_gram57_run : box5498_7_gram55_right.bind (run row5498Orientation.signs 9 0x403175b0536250624381b582658281628632) = box5498_7_gram57_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x403175b0536250624381b582658281628632 box5498_7_gram57_run0_eq (box5498_7_gram57_run8_eq)

private def box5498_7_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram57_run8 0 0 3 8 (137144582048527) false).map Grid.toRows)
private def box5498_7_gram57_left : Option (Grid 12) := box5498_7_gram57_leftRows.map Grid.ofRows
private theorem box5498_7_gram57_left_eq : splitChild? row5498Orientation.signs box5498_7_gram57_run8 0 0 3 8 (137144582048527) false = box5498_7_gram57_left := by decide +kernel

private def box5498_7_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram57_run8 0 0 3 8 (137144582048527) true).map Grid.toRows)
private def box5498_7_gram57_right : Option (Grid 12) := box5498_7_gram57_rightRows.map Grid.ofRows
private theorem box5498_7_gram57_right_eq : splitChild? row5498Orientation.signs box5498_7_gram57_run8 0 0 3 8 (137144582048527) true = box5498_7_gram57_right := by decide +kernel

private def box5498_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram57_left.bind (run row5498Orientation.signs 8 0x4152514254325132425143215320512042b850636532b470538774834381))).map Grid.toRows)
private def box5498_7_gram58_run0 : Option (Grid 12) := box5498_7_gram58_run0Rows.map Grid.ofRows
private theorem box5498_7_gram58_run0_eq : (box5498_7_gram57_left.bind (run row5498Orientation.signs 8 0x4152514254325132425143215320512042b850636532b470538774834381)) = box5498_7_gram58_run0 := by decide +kernel

private def box5498_7_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram58_run0.bind (run row5498Orientation.signs 7 0x4152514254325132425143215320))).map Grid.toRows)
private def box5498_7_gram58_run8 : Option (Grid 12) := box5498_7_gram58_run8Rows.map Grid.ofRows
private theorem box5498_7_gram58_run8_eq : (box5498_7_gram58_run0.bind (run row5498Orientation.signs 7 0x4152514254325132425143215320)) = box5498_7_gram58_run8 := by decide +kernel

private theorem box5498_7_gram58_run : box5498_7_gram57_left.bind (run row5498Orientation.signs 15 0x4152514254325132425143215320512042b850636532b470538774834381) = box5498_7_gram58_run8 :=
  run_from_eq row5498Orientation.signs 8 7 0x4152514254325132425143215320512042b850636532b470538774834381 box5498_7_gram58_run0_eq (box5498_7_gram58_run8_eq)

def box5498_7_gram58 : Tree 12 := .close 15 0x4152514254325132425143215320512042b850636532b470538774834381
private theorem box5498_7_gram58_checked : box5498_7_gram58.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram57_left = true :=
  Tree.checkToFrom_close_eq box5498_7_gram58_run (by decide +kernel)

private def box5498_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram57_right.bind (run row5498Orientation.signs 8 0x214343524271425174314321512042b85387728575b35063b453b582b362536243815387b2837183658281628632))).map Grid.toRows)
private def box5498_7_gram59_run0 : Option (Grid 12) := box5498_7_gram59_run0Rows.map Grid.ofRows
private theorem box5498_7_gram59_run0_eq : (box5498_7_gram57_right.bind (run row5498Orientation.signs 8 0x214343524271425174314321512042b85387728575b35063b453b582b362536243815387b2837183658281628632)) = box5498_7_gram59_run0 := by decide +kernel

private def box5498_7_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram59_run0.bind (run row5498Orientation.signs 8 0x214343524271425174314321512042b85387728575b35063b453b582b362))).map Grid.toRows)
private def box5498_7_gram59_run8 : Option (Grid 12) := box5498_7_gram59_run8Rows.map Grid.ofRows
private theorem box5498_7_gram59_run8_eq : (box5498_7_gram59_run0.bind (run row5498Orientation.signs 8 0x214343524271425174314321512042b85387728575b35063b453b582b362)) = box5498_7_gram59_run8 := by decide +kernel

private def box5498_7_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram59_run8.bind (run row5498Orientation.signs 7 0x2143435242714251743143215120))).map Grid.toRows)
private def box5498_7_gram59_run16 : Option (Grid 12) := box5498_7_gram59_run16Rows.map Grid.ofRows
private theorem box5498_7_gram59_run16_eq : (box5498_7_gram59_run8.bind (run row5498Orientation.signs 7 0x2143435242714251743143215120)) = box5498_7_gram59_run16 := by decide +kernel

private theorem box5498_7_gram59_run : box5498_7_gram57_right.bind (run row5498Orientation.signs 23 0x214343524271425174314321512042b85387728575b35063b453b582b362536243815387b2837183658281628632) = box5498_7_gram59_run16 :=
  run_from_eq row5498Orientation.signs 8 15 0x214343524271425174314321512042b85387728575b35063b453b582b362536243815387b2837183658281628632 box5498_7_gram59_run0_eq (run_from_eq row5498Orientation.signs 8 7 0x214343524271425174314321512042b85387728575b35063b453b582b362 box5498_7_gram59_run8_eq (box5498_7_gram59_run16_eq))

def box5498_7_gram59 : Tree 12 := .close 23 0x214343524271425174314321512042b85387728575b35063b453b582b362536243815387b2837183658281628632
private theorem box5498_7_gram59_checked : box5498_7_gram59.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram57_right = true :=
  Tree.checkToFrom_close_eq box5498_7_gram59_run (by decide +kernel)

def box5498_7_gram57 : Tree 12 := .split 9 0x403175b0536250624381b582658281628632 3 8 (137144582048527) box5498_7_gram58 box5498_7_gram59
private theorem box5498_7_gram57_checked : box5498_7_gram57.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram55_right = true :=
  Tree.checkToFrom_split_eq box5498_7_gram57_run box5498_7_gram57_left_eq box5498_7_gram57_right_eq box5498_7_gram58_checked box5498_7_gram59_checked

def box5498_7_gram55 : Tree 12 := .split 15 0xb062506260323210658286326132213032102130321021303210b2832130 2 8 (-183543774278827) box5498_7_gram56 box5498_7_gram57
private theorem box5498_7_gram55_checked : box5498_7_gram55.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram49_right = true :=
  Tree.checkToFrom_split_eq box5498_7_gram55_run box5498_7_gram55_left_eq box5498_7_gram55_right_eq box5498_7_gram56_checked box5498_7_gram57_checked

def box5498_7_gram49 : Tree 12 := .split 0 0x0 2 3 (81964125010849) box5498_7_gram50 box5498_7_gram55
private theorem box5498_7_gram49_checked : box5498_7_gram49.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram48_left = true :=
  Tree.checkToFrom_split_eq box5498_7_gram49_run box5498_7_gram49_left_eq box5498_7_gram49_right_eq box5498_7_gram50_checked box5498_7_gram55_checked

private def box5498_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram48_right.bind (run row5498Orientation.signs 8 0x321021b6b184b470b062748140314387b28371838163))).map Grid.toRows)
private def box5498_7_gram60_run0 : Option (Grid 12) := box5498_7_gram60_run0Rows.map Grid.ofRows
private theorem box5498_7_gram60_run0_eq : (box5498_7_gram48_right.bind (run row5498Orientation.signs 8 0x321021b6b184b470b062748140314387b28371838163)) = box5498_7_gram60_run0 := by decide +kernel

private def box5498_7_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram60_run0.bind (run row5498Orientation.signs 3 0x321021b6b184))).map Grid.toRows)
private def box5498_7_gram60_run8 : Option (Grid 12) := box5498_7_gram60_run8Rows.map Grid.ofRows
private theorem box5498_7_gram60_run8_eq : (box5498_7_gram60_run0.bind (run row5498Orientation.signs 3 0x321021b6b184)) = box5498_7_gram60_run8 := by decide +kernel

private theorem box5498_7_gram60_run : box5498_7_gram48_right.bind (run row5498Orientation.signs 11 0x321021b6b184b470b062748140314387b28371838163) = box5498_7_gram60_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0x321021b6b184b470b062748140314387b28371838163 box5498_7_gram60_run0_eq (box5498_7_gram60_run8_eq)

def box5498_7_gram60 : Tree 12 := .close 11 0x321021b6b184b470b062748140314387b28371838163
private theorem box5498_7_gram60_checked : box5498_7_gram60.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram48_right = true :=
  Tree.checkToFrom_close_eq box5498_7_gram60_run (by decide +kernel)

def box5498_7_gram48 : Tree 12 := .split 2 0x42858652 3 8 (160344178163677) box5498_7_gram49 box5498_7_gram60
private theorem box5498_7_gram48_checked : box5498_7_gram48.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram47_left = true :=
  Tree.checkToFrom_split_eq box5498_7_gram48_run box5498_7_gram48_left_eq box5498_7_gram48_right_eq box5498_7_gram49_checked box5498_7_gram60_checked

private theorem box5498_7_gram61_run : box5498_7_gram47_right.bind (run row5498Orientation.signs 0 0x0) = box5498_7_gram47_right :=
  run_from_zero row5498Orientation.signs 0 box5498_7_gram47_right

private def box5498_7_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram47_right 0 0 3 8 (160344178163677) false).map Grid.toRows)
private def box5498_7_gram61_left : Option (Grid 12) := box5498_7_gram61_leftRows.map Grid.ofRows
private theorem box5498_7_gram61_left_eq : splitChild? row5498Orientation.signs box5498_7_gram47_right 0 0 3 8 (160344178163677) false = box5498_7_gram61_left := by decide +kernel

private def box5498_7_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram47_right 0 0 3 8 (160344178163677) true).map Grid.toRows)
private def box5498_7_gram61_right : Option (Grid 12) := box5498_7_gram61_rightRows.map Grid.ofRows
private theorem box5498_7_gram61_right_eq : splitChild? row5498Orientation.signs box5498_7_gram47_right 0 0 3 8 (160344178163677) true = box5498_7_gram61_right := by decide +kernel

private def box5498_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram61_left.bind (run row5498Orientation.signs 1 0x7183))).map Grid.toRows)
private def box5498_7_gram62_run0 : Option (Grid 12) := box5498_7_gram62_run0Rows.map Grid.ofRows
private theorem box5498_7_gram62_run0_eq : (box5498_7_gram61_left.bind (run row5498Orientation.signs 1 0x7183)) = box5498_7_gram62_run0 := by decide +kernel

private theorem box5498_7_gram62_run : box5498_7_gram61_left.bind (run row5498Orientation.signs 1 0x7183) = box5498_7_gram62_run0 :=
  box5498_7_gram62_run0_eq

private def box5498_7_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram62_run0 0 0 2 3 (81964125010849) false).map Grid.toRows)
private def box5498_7_gram62_left : Option (Grid 12) := box5498_7_gram62_leftRows.map Grid.ofRows
private theorem box5498_7_gram62_left_eq : splitChild? row5498Orientation.signs box5498_7_gram62_run0 0 0 2 3 (81964125010849) false = box5498_7_gram62_left := by decide +kernel

private def box5498_7_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram62_run0 0 0 2 3 (81964125010849) true).map Grid.toRows)
private def box5498_7_gram62_right : Option (Grid 12) := box5498_7_gram62_rightRows.map Grid.ofRows
private theorem box5498_7_gram62_right_eq : splitChild? row5498Orientation.signs box5498_7_gram62_run0 0 0 2 3 (81964125010849) true = box5498_7_gram62_right := by decide +kernel

private def box5498_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram62_left.bind (run row5498Orientation.signs 8 0x438181627231213086323261613021306032326161302130603232612130))).map Grid.toRows)
private def box5498_7_gram63_run0 : Option (Grid 12) := box5498_7_gram63_run0Rows.map Grid.ofRows
private theorem box5498_7_gram63_run0_eq : (box5498_7_gram62_left.bind (run row5498Orientation.signs 8 0x438181627231213086323261613021306032326161302130603232612130)) = box5498_7_gram63_run0 := by decide +kernel

private def box5498_7_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram63_run0.bind (run row5498Orientation.signs 7 0x4381816272312130863232616130))).map Grid.toRows)
private def box5498_7_gram63_run8 : Option (Grid 12) := box5498_7_gram63_run8Rows.map Grid.ofRows
private theorem box5498_7_gram63_run8_eq : (box5498_7_gram63_run0.bind (run row5498Orientation.signs 7 0x4381816272312130863232616130)) = box5498_7_gram63_run8 := by decide +kernel

private theorem box5498_7_gram63_run : box5498_7_gram62_left.bind (run row5498Orientation.signs 15 0x438181627231213086323261613021306032326161302130603232612130) = box5498_7_gram63_run8 :=
  run_from_eq row5498Orientation.signs 8 7 0x438181627231213086323261613021306032326161302130603232612130 box5498_7_gram63_run0_eq (box5498_7_gram63_run8_eq)

private def box5498_7_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram63_run8 0 0 2 8 (-137144582048528) false).map Grid.toRows)
private def box5498_7_gram63_left : Option (Grid 12) := box5498_7_gram63_leftRows.map Grid.ofRows
private theorem box5498_7_gram63_left_eq : splitChild? row5498Orientation.signs box5498_7_gram63_run8 0 0 2 8 (-137144582048528) false = box5498_7_gram63_left := by decide +kernel

private def box5498_7_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram63_run8 0 0 2 8 (-137144582048528) true).map Grid.toRows)
private def box5498_7_gram63_right : Option (Grid 12) := box5498_7_gram63_rightRows.map Grid.ofRows
private theorem box5498_7_gram63_right_eq : splitChild? row5498Orientation.signs box5498_7_gram63_run8 0 0 2 8 (-137144582048528) true = box5498_7_gram63_right := by decide +kernel

private def box5498_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram63_left.bind (run row5498Orientation.signs 8 0xb7417480b4707063b172b162b0627132b271407176217285b1737132754072854031754074835062438165828162806286324031))).map Grid.toRows)
private def box5498_7_gram64_run0 : Option (Grid 12) := box5498_7_gram64_run0Rows.map Grid.ofRows
private theorem box5498_7_gram64_run0_eq : (box5498_7_gram63_left.bind (run row5498Orientation.signs 8 0xb7417480b4707063b172b162b0627132b271407176217285b1737132754072854031754074835062438165828162806286324031)) = box5498_7_gram64_run0 := by decide +kernel

private def box5498_7_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram64_run0.bind (run row5498Orientation.signs 8 0xb7417480b4707063b172b162b0627132b271407176217285b17371327540728540317540))).map Grid.toRows)
private def box5498_7_gram64_run8 : Option (Grid 12) := box5498_7_gram64_run8Rows.map Grid.ofRows
private theorem box5498_7_gram64_run8_eq : (box5498_7_gram64_run0.bind (run row5498Orientation.signs 8 0xb7417480b4707063b172b162b0627132b271407176217285b17371327540728540317540)) = box5498_7_gram64_run8 := by decide +kernel

private def box5498_7_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram64_run8.bind (run row5498Orientation.signs 8 0xb7417480b4707063b172b162b0627132b2714071))).map Grid.toRows)
private def box5498_7_gram64_run16 : Option (Grid 12) := box5498_7_gram64_run16Rows.map Grid.ofRows
private theorem box5498_7_gram64_run16_eq : (box5498_7_gram64_run8.bind (run row5498Orientation.signs 8 0xb7417480b4707063b172b162b0627132b2714071)) = box5498_7_gram64_run16 := by decide +kernel

private def box5498_7_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram64_run16.bind (run row5498Orientation.signs 2 0xb7417480))).map Grid.toRows)
private def box5498_7_gram64_run24 : Option (Grid 12) := box5498_7_gram64_run24Rows.map Grid.ofRows
private theorem box5498_7_gram64_run24_eq : (box5498_7_gram64_run16.bind (run row5498Orientation.signs 2 0xb7417480)) = box5498_7_gram64_run24 := by decide +kernel

private theorem box5498_7_gram64_run : box5498_7_gram63_left.bind (run row5498Orientation.signs 26 0xb7417480b4707063b172b162b0627132b271407176217285b1737132754072854031754074835062438165828162806286324031) = box5498_7_gram64_run24 :=
  run_from_eq row5498Orientation.signs 8 18 0xb7417480b4707063b172b162b0627132b271407176217285b1737132754072854031754074835062438165828162806286324031 box5498_7_gram64_run0_eq (run_from_eq row5498Orientation.signs 8 10 0xb7417480b4707063b172b162b0627132b271407176217285b17371327540728540317540 box5498_7_gram64_run8_eq (run_from_eq row5498Orientation.signs 8 2 0xb7417480b4707063b172b162b0627132b2714071 box5498_7_gram64_run16_eq (box5498_7_gram64_run24_eq)))

def box5498_7_gram64 : Tree 12 := .close 26 0xb7417480b4707063b172b162b0627132b271407176217285b1737132754072854031754074835062438165828162806286324031
private theorem box5498_7_gram64_checked : box5498_7_gram64.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram63_left = true :=
  Tree.checkToFrom_close_eq box5498_7_gram64_run (by decide +kernel)

private def box5498_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram63_right.bind (run row5498Orientation.signs 8 0x328772857584748372834381832181628632))).map Grid.toRows)
private def box5498_7_gram65_run0 : Option (Grid 12) := box5498_7_gram65_run0Rows.map Grid.ofRows
private theorem box5498_7_gram65_run0_eq : (box5498_7_gram63_right.bind (run row5498Orientation.signs 8 0x328772857584748372834381832181628632)) = box5498_7_gram65_run0 := by decide +kernel

private def box5498_7_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram65_run0.bind (run row5498Orientation.signs 1 0x3287))).map Grid.toRows)
private def box5498_7_gram65_run8 : Option (Grid 12) := box5498_7_gram65_run8Rows.map Grid.ofRows
private theorem box5498_7_gram65_run8_eq : (box5498_7_gram65_run0.bind (run row5498Orientation.signs 1 0x3287)) = box5498_7_gram65_run8 := by decide +kernel

private theorem box5498_7_gram65_run : box5498_7_gram63_right.bind (run row5498Orientation.signs 9 0x328772857584748372834381832181628632) = box5498_7_gram65_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x328772857584748372834381832181628632 box5498_7_gram65_run0_eq (box5498_7_gram65_run8_eq)

def box5498_7_gram65 : Tree 12 := .close 9 0x328772857584748372834381832181628632
private theorem box5498_7_gram65_checked : box5498_7_gram65.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram63_right = true :=
  Tree.checkToFrom_close_eq box5498_7_gram65_run (by decide +kernel)

def box5498_7_gram63 : Tree 12 := .split 15 0x438181627231213086323261613021306032326161302130603232612130 2 8 (-137144582048528) box5498_7_gram64 box5498_7_gram65
private theorem box5498_7_gram63_checked : box5498_7_gram63.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram62_left = true :=
  Tree.checkToFrom_split_eq box5498_7_gram63_run box5498_7_gram63_left_eq box5498_7_gram63_right_eq box5498_7_gram64_checked box5498_7_gram65_checked

private def box5498_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram62_right.bind (run row5498Orientation.signs 8 0x403174835362603243818031321065828162863221303210213032102130))).map Grid.toRows)
private def box5498_7_gram66_run0 : Option (Grid 12) := box5498_7_gram66_run0Rows.map Grid.ofRows
private theorem box5498_7_gram66_run0_eq : (box5498_7_gram62_right.bind (run row5498Orientation.signs 8 0x403174835362603243818031321065828162863221303210213032102130)) = box5498_7_gram66_run0 := by decide +kernel

private def box5498_7_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram66_run0.bind (run row5498Orientation.signs 7 0x4031748353626032438180313210))).map Grid.toRows)
private def box5498_7_gram66_run8 : Option (Grid 12) := box5498_7_gram66_run8Rows.map Grid.ofRows
private theorem box5498_7_gram66_run8_eq : (box5498_7_gram66_run0.bind (run row5498Orientation.signs 7 0x4031748353626032438180313210)) = box5498_7_gram66_run8 := by decide +kernel

private theorem box5498_7_gram66_run : box5498_7_gram62_right.bind (run row5498Orientation.signs 15 0x403174835362603243818031321065828162863221303210213032102130) = box5498_7_gram66_run8 :=
  run_from_eq row5498Orientation.signs 8 7 0x403174835362603243818031321065828162863221303210213032102130 box5498_7_gram66_run0_eq (box5498_7_gram66_run8_eq)

private def box5498_7_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram66_run8 0 0 2 8 (-137144582048528) false).map Grid.toRows)
private def box5498_7_gram66_left : Option (Grid 12) := box5498_7_gram66_leftRows.map Grid.ofRows
private theorem box5498_7_gram66_left_eq : splitChild? row5498Orientation.signs box5498_7_gram66_run8 0 0 2 8 (-137144582048528) false = box5498_7_gram66_left := by decide +kernel

private def box5498_7_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram66_run8 0 0 2 8 (-137144582048528) true).map Grid.toRows)
private def box5498_7_gram66_right : Option (Grid 12) := box5498_7_gram66_rightRows.map Grid.ofRows
private theorem box5498_7_gram66_right_eq : splitChild? row5498Orientation.signs box5498_7_gram66_run8 0 0 2 8 (-137144582048528) true = box5498_7_gram66_right := by decide +kernel

private def box5498_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram66_left.bind (run row5498Orientation.signs 8 0x54324321423042b85387754353427480b4704283b0624031432142b85387b283806286324210))).map Grid.toRows)
private def box5498_7_gram67_run0 : Option (Grid 12) := box5498_7_gram67_run0Rows.map Grid.ofRows
private theorem box5498_7_gram67_run0_eq : (box5498_7_gram66_left.bind (run row5498Orientation.signs 8 0x54324321423042b85387754353427480b4704283b0624031432142b85387b283806286324210)) = box5498_7_gram67_run0 := by decide +kernel

private def box5498_7_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram67_run0.bind (run row5498Orientation.signs 8 0x54324321423042b85387754353427480b4704283b062))).map Grid.toRows)
private def box5498_7_gram67_run8 : Option (Grid 12) := box5498_7_gram67_run8Rows.map Grid.ofRows
private theorem box5498_7_gram67_run8_eq : (box5498_7_gram67_run0.bind (run row5498Orientation.signs 8 0x54324321423042b85387754353427480b4704283b062)) = box5498_7_gram67_run8 := by decide +kernel

private def box5498_7_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram67_run8.bind (run row5498Orientation.signs 3 0x543243214230))).map Grid.toRows)
private def box5498_7_gram67_run16 : Option (Grid 12) := box5498_7_gram67_run16Rows.map Grid.ofRows
private theorem box5498_7_gram67_run16_eq : (box5498_7_gram67_run8.bind (run row5498Orientation.signs 3 0x543243214230)) = box5498_7_gram67_run16 := by decide +kernel

private theorem box5498_7_gram67_run : box5498_7_gram66_left.bind (run row5498Orientation.signs 19 0x54324321423042b85387754353427480b4704283b0624031432142b85387b283806286324210) = box5498_7_gram67_run16 :=
  run_from_eq row5498Orientation.signs 8 11 0x54324321423042b85387754353427480b4704283b0624031432142b85387b283806286324210 box5498_7_gram67_run0_eq (run_from_eq row5498Orientation.signs 8 3 0x54324321423042b85387754353427480b4704283b062 box5498_7_gram67_run8_eq (box5498_7_gram67_run16_eq))

def box5498_7_gram67 : Tree 12 := .close 19 0x54324321423042b85387754353427480b4704283b0624031432142b85387b283806286324210
private theorem box5498_7_gram67_checked : box5498_7_gram67.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram66_left = true :=
  Tree.checkToFrom_close_eq box5498_7_gram67_run (by decide +kernel)

private def box5498_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram66_right.bind (run row5498Orientation.signs 8 0x72857283754372435342438182318321748042b85387b2868162806286324210))).map Grid.toRows)
private def box5498_7_gram68_run0 : Option (Grid 12) := box5498_7_gram68_run0Rows.map Grid.ofRows
private theorem box5498_7_gram68_run0_eq : (box5498_7_gram66_right.bind (run row5498Orientation.signs 8 0x72857283754372435342438182318321748042b85387b2868162806286324210)) = box5498_7_gram68_run0 := by decide +kernel

private def box5498_7_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram68_run0.bind (run row5498Orientation.signs 8 0x72857283754372435342438182318321))).map Grid.toRows)
private def box5498_7_gram68_run8 : Option (Grid 12) := box5498_7_gram68_run8Rows.map Grid.ofRows
private theorem box5498_7_gram68_run8_eq : (box5498_7_gram68_run0.bind (run row5498Orientation.signs 8 0x72857283754372435342438182318321)) = box5498_7_gram68_run8 := by decide +kernel

private theorem box5498_7_gram68_run : box5498_7_gram66_right.bind (run row5498Orientation.signs 16 0x72857283754372435342438182318321748042b85387b2868162806286324210) = box5498_7_gram68_run8 :=
  run_from_eq row5498Orientation.signs 8 8 0x72857283754372435342438182318321748042b85387b2868162806286324210 box5498_7_gram68_run0_eq (box5498_7_gram68_run8_eq)

def box5498_7_gram68 : Tree 12 := .close 16 0x72857283754372435342438182318321748042b85387b2868162806286324210
private theorem box5498_7_gram68_checked : box5498_7_gram68.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram66_right = true :=
  Tree.checkToFrom_close_eq box5498_7_gram68_run (by decide +kernel)

def box5498_7_gram66 : Tree 12 := .split 15 0x403174835362603243818031321065828162863221303210213032102130 2 8 (-137144582048528) box5498_7_gram67 box5498_7_gram68
private theorem box5498_7_gram66_checked : box5498_7_gram66.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram62_right = true :=
  Tree.checkToFrom_split_eq box5498_7_gram66_run box5498_7_gram66_left_eq box5498_7_gram66_right_eq box5498_7_gram67_checked box5498_7_gram68_checked

def box5498_7_gram62 : Tree 12 := .split 1 0x7183 2 3 (81964125010849) box5498_7_gram63 box5498_7_gram66
private theorem box5498_7_gram62_checked : box5498_7_gram62.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram61_left = true :=
  Tree.checkToFrom_split_eq box5498_7_gram62_run box5498_7_gram62_left_eq box5498_7_gram62_right_eq box5498_7_gram63_checked box5498_7_gram66_checked

private def box5498_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram61_right.bind (run row5498Orientation.signs 8 0x312021b6b184b470b083b0627481803140314387b28371838163))).map Grid.toRows)
private def box5498_7_gram69_run0 : Option (Grid 12) := box5498_7_gram69_run0Rows.map Grid.ofRows
private theorem box5498_7_gram69_run0_eq : (box5498_7_gram61_right.bind (run row5498Orientation.signs 8 0x312021b6b184b470b083b0627481803140314387b28371838163)) = box5498_7_gram69_run0 := by decide +kernel

private def box5498_7_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram69_run0.bind (run row5498Orientation.signs 5 0x312021b6b184b470b083))).map Grid.toRows)
private def box5498_7_gram69_run8 : Option (Grid 12) := box5498_7_gram69_run8Rows.map Grid.ofRows
private theorem box5498_7_gram69_run8_eq : (box5498_7_gram69_run0.bind (run row5498Orientation.signs 5 0x312021b6b184b470b083)) = box5498_7_gram69_run8 := by decide +kernel

private theorem box5498_7_gram69_run : box5498_7_gram61_right.bind (run row5498Orientation.signs 13 0x312021b6b184b470b083b0627481803140314387b28371838163) = box5498_7_gram69_run8 :=
  run_from_eq row5498Orientation.signs 8 5 0x312021b6b184b470b083b0627481803140314387b28371838163 box5498_7_gram69_run0_eq (box5498_7_gram69_run8_eq)

def box5498_7_gram69 : Tree 12 := .close 13 0x312021b6b184b470b083b0627481803140314387b28371838163
private theorem box5498_7_gram69_checked : box5498_7_gram69.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram61_right = true :=
  Tree.checkToFrom_close_eq box5498_7_gram69_run (by decide +kernel)

def box5498_7_gram61 : Tree 12 := .split 0 0x0 3 8 (160344178163677) box5498_7_gram62 box5498_7_gram69
private theorem box5498_7_gram61_checked : box5498_7_gram61.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram47_right = true :=
  Tree.checkToFrom_split_eq box5498_7_gram61_run box5498_7_gram61_left_eq box5498_7_gram61_right_eq box5498_7_gram62_checked box5498_7_gram69_checked

def box5498_7_gram47 : Tree 12 := .split 0 0x0 2 8 (-160344178163677) box5498_7_gram48 box5498_7_gram61
private theorem box5498_7_gram47_checked : box5498_7_gram47.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box5498_7_gram47_run box5498_7_gram47_left_eq box5498_7_gram47_right_eq box5498_7_gram48_checked box5498_7_gram61_checked

def box5498_7_gram1 : Tree 12 := .split 10 0x6032326121303210726332612130321032612130 3 8 (113944985933378) box5498_7_gram2 box5498_7_gram47
private theorem box5498_7_gram1_checked : box5498_7_gram1.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box5498_7_gram1_run box5498_7_gram1_left_eq box5498_7_gram1_right_eq box5498_7_gram2_checked box5498_7_gram47_checked

private def box5498_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram0_right.bind (run row5498Orientation.signs 8 0x321021303210726350626032326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5498_7_gram70_run0 : Option (Grid 12) := box5498_7_gram70_run0Rows.map Grid.ofRows
private theorem box5498_7_gram70_run0_eq : (box5498_7_gram0_right.bind (run row5498Orientation.signs 8 0x321021303210726350626032326121303210326121303210326121303210326121303210)) = box5498_7_gram70_run0 := by decide +kernel

private def box5498_7_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram70_run0.bind (run row5498Orientation.signs 8 0x3210213032107263506260323261213032103261))).map Grid.toRows)
private def box5498_7_gram70_run8 : Option (Grid 12) := box5498_7_gram70_run8Rows.map Grid.ofRows
private theorem box5498_7_gram70_run8_eq : (box5498_7_gram70_run0.bind (run row5498Orientation.signs 8 0x3210213032107263506260323261213032103261)) = box5498_7_gram70_run8 := by decide +kernel

private def box5498_7_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram70_run8.bind (run row5498Orientation.signs 2 0x32102130))).map Grid.toRows)
private def box5498_7_gram70_run16 : Option (Grid 12) := box5498_7_gram70_run16Rows.map Grid.ofRows
private theorem box5498_7_gram70_run16_eq : (box5498_7_gram70_run8.bind (run row5498Orientation.signs 2 0x32102130)) = box5498_7_gram70_run16 := by decide +kernel

private theorem box5498_7_gram70_run : box5498_7_gram0_right.bind (run row5498Orientation.signs 18 0x321021303210726350626032326121303210326121303210326121303210326121303210) = box5498_7_gram70_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0x321021303210726350626032326121303210326121303210326121303210326121303210 box5498_7_gram70_run0_eq (run_from_eq row5498Orientation.signs 8 2 0x3210213032107263506260323261213032103261 box5498_7_gram70_run8_eq (box5498_7_gram70_run16_eq))

private def box5498_7_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram70_run16 0 0 3 8 (113944985933378) false).map Grid.toRows)
private def box5498_7_gram70_left : Option (Grid 12) := box5498_7_gram70_leftRows.map Grid.ofRows
private theorem box5498_7_gram70_left_eq : splitChild? row5498Orientation.signs box5498_7_gram70_run16 0 0 3 8 (113944985933378) false = box5498_7_gram70_left := by decide +kernel

private def box5498_7_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram70_run16 0 0 3 8 (113944985933378) true).map Grid.toRows)
private def box5498_7_gram70_right : Option (Grid 12) := box5498_7_gram70_rightRows.map Grid.ofRows
private theorem box5498_7_gram70_right_eq : splitChild? row5498Orientation.signs box5498_7_gram70_run16 0 0 3 8 (113944985933378) true = box5498_7_gram70_right := by decide +kernel

private theorem box5498_7_gram71_run : box5498_7_gram70_left.bind (run row5498Orientation.signs 0 0x0) = box5498_7_gram70_left :=
  run_from_zero row5498Orientation.signs 0 box5498_7_gram70_left

private def box5498_7_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram70_left 0 0 2 8 (-67545793703079) false).map Grid.toRows)
private def box5498_7_gram71_left : Option (Grid 12) := box5498_7_gram71_leftRows.map Grid.ofRows
private theorem box5498_7_gram71_left_eq : splitChild? row5498Orientation.signs box5498_7_gram70_left 0 0 2 8 (-67545793703079) false = box5498_7_gram71_left := by decide +kernel

private def box5498_7_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram70_left 0 0 2 8 (-67545793703079) true).map Grid.toRows)
private def box5498_7_gram71_right : Option (Grid 12) := box5498_7_gram71_rightRows.map Grid.ofRows
private theorem box5498_7_gram71_right_eq : splitChild? row5498Orientation.signs box5498_7_gram70_left 0 0 2 8 (-67545793703079) true = box5498_7_gram71_right := by decide +kernel

private def box5498_7_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram71_left.bind (run row5498Orientation.signs 1 0x8062))).map Grid.toRows)
private def box5498_7_gram72_run0 : Option (Grid 12) := box5498_7_gram72_run0Rows.map Grid.ofRows
private theorem box5498_7_gram72_run0_eq : (box5498_7_gram71_left.bind (run row5498Orientation.signs 1 0x8062)) = box5498_7_gram72_run0 := by decide +kernel

private theorem box5498_7_gram72_run : box5498_7_gram71_left.bind (run row5498Orientation.signs 1 0x8062) = box5498_7_gram72_run0 :=
  box5498_7_gram72_run0_eq

private def box5498_7_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram72_run0 0 0 3 8 (67545793703079) false).map Grid.toRows)
private def box5498_7_gram72_left : Option (Grid 12) := box5498_7_gram72_leftRows.map Grid.ofRows
private theorem box5498_7_gram72_left_eq : splitChild? row5498Orientation.signs box5498_7_gram72_run0 0 0 3 8 (67545793703079) false = box5498_7_gram72_left := by decide +kernel

private def box5498_7_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram72_run0 0 0 3 8 (67545793703079) true).map Grid.toRows)
private def box5498_7_gram72_right : Option (Grid 12) := box5498_7_gram72_rightRows.map Grid.ofRows
private theorem box5498_7_gram72_right_eq : splitChild? row5498Orientation.signs box5498_7_gram72_run0 0 0 3 8 (67545793703079) true = box5498_7_gram72_right := by decide +kernel

private def box5498_7_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram72_left.bind (run row5498Orientation.signs 8 0x32102173326132802130728575a47483718380628632813232808073))).map Grid.toRows)
private def box5498_7_gram73_run0 : Option (Grid 12) := box5498_7_gram73_run0Rows.map Grid.ofRows
private theorem box5498_7_gram73_run0_eq : (box5498_7_gram72_left.bind (run row5498Orientation.signs 8 0x32102173326132802130728575a47483718380628632813232808073)) = box5498_7_gram73_run0 := by decide +kernel

private def box5498_7_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram73_run0.bind (run row5498Orientation.signs 6 0x321021733261328021307285))).map Grid.toRows)
private def box5498_7_gram73_run8 : Option (Grid 12) := box5498_7_gram73_run8Rows.map Grid.ofRows
private theorem box5498_7_gram73_run8_eq : (box5498_7_gram73_run0.bind (run row5498Orientation.signs 6 0x321021733261328021307285)) = box5498_7_gram73_run8 := by decide +kernel

private theorem box5498_7_gram73_run : box5498_7_gram72_left.bind (run row5498Orientation.signs 14 0x32102173326132802130728575a47483718380628632813232808073) = box5498_7_gram73_run8 :=
  run_from_eq row5498Orientation.signs 8 6 0x32102173326132802130728575a47483718380628632813232808073 box5498_7_gram73_run0_eq (box5498_7_gram73_run8_eq)

def box5498_7_gram73 : Tree 12 := .close 14 0x32102173326132802130728575a47483718380628632813232808073
private theorem box5498_7_gram73_checked : box5498_7_gram73.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram72_left = true :=
  Tree.checkToFrom_close_eq box5498_7_gram73_run (by decide +kernel)

private def box5498_7_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram72_right.bind (run row5498Orientation.signs 1 0x8132))).map Grid.toRows)
private def box5498_7_gram74_run0 : Option (Grid 12) := box5498_7_gram74_run0Rows.map Grid.ofRows
private theorem box5498_7_gram74_run0_eq : (box5498_7_gram72_right.bind (run row5498Orientation.signs 1 0x8132)) = box5498_7_gram74_run0 := by decide +kernel

private theorem box5498_7_gram74_run : box5498_7_gram72_right.bind (run row5498Orientation.signs 1 0x8132) = box5498_7_gram74_run0 :=
  box5498_7_gram74_run0_eq

private def box5498_7_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram74_run0 0 0 2 3 (81964125010849) false).map Grid.toRows)
private def box5498_7_gram74_left : Option (Grid 12) := box5498_7_gram74_leftRows.map Grid.ofRows
private theorem box5498_7_gram74_left_eq : splitChild? row5498Orientation.signs box5498_7_gram74_run0 0 0 2 3 (81964125010849) false = box5498_7_gram74_left := by decide +kernel

private def box5498_7_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram74_run0 0 0 2 3 (81964125010849) true).map Grid.toRows)
private def box5498_7_gram74_right : Option (Grid 12) := box5498_7_gram74_rightRows.map Grid.ofRows
private theorem box5498_7_gram74_right_eq : splitChild? row5498Orientation.signs box5498_7_gram74_run0 0 0 2 3 (81964125010849) true = box5498_7_gram74_right := by decide +kernel

private def box5498_7_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram74_left.bind (run row5498Orientation.signs 8 0x208772857283708380738062863232618231723183212130))).map Grid.toRows)
private def box5498_7_gram75_run0 : Option (Grid 12) := box5498_7_gram75_run0Rows.map Grid.ofRows
private theorem box5498_7_gram75_run0_eq : (box5498_7_gram74_left.bind (run row5498Orientation.signs 8 0x208772857283708380738062863232618231723183212130)) = box5498_7_gram75_run0 := by decide +kernel

private def box5498_7_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram75_run0.bind (run row5498Orientation.signs 4 0x2087728572837083))).map Grid.toRows)
private def box5498_7_gram75_run8 : Option (Grid 12) := box5498_7_gram75_run8Rows.map Grid.ofRows
private theorem box5498_7_gram75_run8_eq : (box5498_7_gram75_run0.bind (run row5498Orientation.signs 4 0x2087728572837083)) = box5498_7_gram75_run8 := by decide +kernel

private theorem box5498_7_gram75_run : box5498_7_gram74_left.bind (run row5498Orientation.signs 12 0x208772857283708380738062863232618231723183212130) = box5498_7_gram75_run8 :=
  run_from_eq row5498Orientation.signs 8 4 0x208772857283708380738062863232618231723183212130 box5498_7_gram75_run0_eq (box5498_7_gram75_run8_eq)

def box5498_7_gram75 : Tree 12 := .close 12 0x208772857283708380738062863232618231723183212130
private theorem box5498_7_gram75_checked : box5498_7_gram75.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram74_left = true :=
  Tree.checkToFrom_close_eq box5498_7_gram75_run (by decide +kernel)

private def box5498_7_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram74_right.bind (run row5498Orientation.signs 3 0x218383212130))).map Grid.toRows)
private def box5498_7_gram76_run0 : Option (Grid 12) := box5498_7_gram76_run0Rows.map Grid.ofRows
private theorem box5498_7_gram76_run0_eq : (box5498_7_gram74_right.bind (run row5498Orientation.signs 3 0x218383212130)) = box5498_7_gram76_run0 := by decide +kernel

private theorem box5498_7_gram76_run : box5498_7_gram74_right.bind (run row5498Orientation.signs 3 0x218383212130) = box5498_7_gram76_run0 :=
  box5498_7_gram76_run0_eq

def box5498_7_gram76 : Tree 12 := .close 3 0x218383212130
private theorem box5498_7_gram76_checked : box5498_7_gram76.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram74_right = true :=
  Tree.checkToFrom_close_eq box5498_7_gram76_run (by decide +kernel)

def box5498_7_gram74 : Tree 12 := .split 1 0x8132 2 3 (81964125010849) box5498_7_gram75 box5498_7_gram76
private theorem box5498_7_gram74_checked : box5498_7_gram74.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram72_right = true :=
  Tree.checkToFrom_split_eq box5498_7_gram74_run box5498_7_gram74_left_eq box5498_7_gram74_right_eq box5498_7_gram75_checked box5498_7_gram76_checked

def box5498_7_gram72 : Tree 12 := .split 1 0x8062 3 8 (67545793703079) box5498_7_gram73 box5498_7_gram74
private theorem box5498_7_gram72_checked : box5498_7_gram72.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram71_left = true :=
  Tree.checkToFrom_split_eq box5498_7_gram72_run box5498_7_gram72_left_eq box5498_7_gram72_right_eq box5498_7_gram73_checked box5498_7_gram74_checked

private def box5498_7_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram71_right.bind (run row5498Orientation.signs 8 0x87308320805280735062832165828132))).map Grid.toRows)
private def box5498_7_gram77_run0 : Option (Grid 12) := box5498_7_gram77_run0Rows.map Grid.ofRows
private theorem box5498_7_gram77_run0_eq : (box5498_7_gram71_right.bind (run row5498Orientation.signs 8 0x87308320805280735062832165828132)) = box5498_7_gram77_run0 := by decide +kernel

private theorem box5498_7_gram77_run : box5498_7_gram71_right.bind (run row5498Orientation.signs 8 0x87308320805280735062832165828132) = box5498_7_gram77_run0 :=
  box5498_7_gram77_run0_eq

def box5498_7_gram77 : Tree 12 := .close 8 0x87308320805280735062832165828132
private theorem box5498_7_gram77_checked : box5498_7_gram77.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram71_right = true :=
  Tree.checkToFrom_close_eq box5498_7_gram77_run (by decide +kernel)

def box5498_7_gram71 : Tree 12 := .split 0 0x0 2 8 (-67545793703079) box5498_7_gram72 box5498_7_gram77
private theorem box5498_7_gram71_checked : box5498_7_gram71.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram70_left = true :=
  Tree.checkToFrom_split_eq box5498_7_gram71_run box5498_7_gram71_left_eq box5498_7_gram71_right_eq box5498_7_gram72_checked box5498_7_gram77_checked

private def box5498_7_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram70_right.bind (run row5498Orientation.signs 1 0x8173))).map Grid.toRows)
private def box5498_7_gram78_run0 : Option (Grid 12) := box5498_7_gram78_run0Rows.map Grid.ofRows
private theorem box5498_7_gram78_run0_eq : (box5498_7_gram70_right.bind (run row5498Orientation.signs 1 0x8173)) = box5498_7_gram78_run0 := by decide +kernel

private theorem box5498_7_gram78_run : box5498_7_gram70_right.bind (run row5498Orientation.signs 1 0x8173) = box5498_7_gram78_run0 :=
  box5498_7_gram78_run0_eq

private def box5498_7_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram78_run0 0 0 2 8 (-67545793703079) false).map Grid.toRows)
private def box5498_7_gram78_left : Option (Grid 12) := box5498_7_gram78_leftRows.map Grid.ofRows
private theorem box5498_7_gram78_left_eq : splitChild? row5498Orientation.signs box5498_7_gram78_run0 0 0 2 8 (-67545793703079) false = box5498_7_gram78_left := by decide +kernel

private def box5498_7_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram78_run0 0 0 2 8 (-67545793703079) true).map Grid.toRows)
private def box5498_7_gram78_right : Option (Grid 12) := box5498_7_gram78_rightRows.map Grid.ofRows
private theorem box5498_7_gram78_right_eq : splitChild? row5498Orientation.signs box5498_7_gram78_run0 0 0 2 8 (-67545793703079) true = box5498_7_gram78_right := by decide +kernel

private def box5498_7_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram78_left.bind (run row5498Orientation.signs 1 0x7285))).map Grid.toRows)
private def box5498_7_gram79_run0 : Option (Grid 12) := box5498_7_gram79_run0Rows.map Grid.ofRows
private theorem box5498_7_gram79_run0_eq : (box5498_7_gram78_left.bind (run row5498Orientation.signs 1 0x7285)) = box5498_7_gram79_run0 := by decide +kernel

private theorem box5498_7_gram79_run : box5498_7_gram78_left.bind (run row5498Orientation.signs 1 0x7285) = box5498_7_gram79_run0 :=
  box5498_7_gram79_run0_eq

private def box5498_7_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram79_run0 0 0 3 8 (160344178163677) false).map Grid.toRows)
private def box5498_7_gram79_left : Option (Grid 12) := box5498_7_gram79_leftRows.map Grid.ofRows
private theorem box5498_7_gram79_left_eq : splitChild? row5498Orientation.signs box5498_7_gram79_run0 0 0 3 8 (160344178163677) false = box5498_7_gram79_left := by decide +kernel

private def box5498_7_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram79_run0 0 0 3 8 (160344178163677) true).map Grid.toRows)
private def box5498_7_gram79_right : Option (Grid 12) := box5498_7_gram79_rightRows.map Grid.ofRows
private theorem box5498_7_gram79_right_eq : splitChild? row5498Orientation.signs box5498_7_gram79_run0 0 0 3 8 (160344178163677) true = box5498_7_gram79_right := by decide +kernel

private theorem box5498_7_gram80_run : box5498_7_gram79_left.bind (run row5498Orientation.signs 0 0x0) = box5498_7_gram79_left :=
  run_from_zero row5498Orientation.signs 0 box5498_7_gram79_left

private def box5498_7_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram79_left 0 0 2 3 (81964125010849) false).map Grid.toRows)
private def box5498_7_gram80_left : Option (Grid 12) := box5498_7_gram80_leftRows.map Grid.ofRows
private theorem box5498_7_gram80_left_eq : splitChild? row5498Orientation.signs box5498_7_gram79_left 0 0 2 3 (81964125010849) false = box5498_7_gram80_left := by decide +kernel

private def box5498_7_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_7_gram79_left 0 0 2 3 (81964125010849) true).map Grid.toRows)
private def box5498_7_gram80_right : Option (Grid 12) := box5498_7_gram80_rightRows.map Grid.ofRows
private theorem box5498_7_gram80_right_eq : splitChild? row5498Orientation.signs box5498_7_gram79_left 0 0 2 3 (81964125010849) true = box5498_7_gram80_right := by decide +kernel

private def box5498_7_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram80_left.bind (run row5498Orientation.signs 6 0x832121303287813272312130))).map Grid.toRows)
private def box5498_7_gram81_run0 : Option (Grid 12) := box5498_7_gram81_run0Rows.map Grid.ofRows
private theorem box5498_7_gram81_run0_eq : (box5498_7_gram80_left.bind (run row5498Orientation.signs 6 0x832121303287813272312130)) = box5498_7_gram81_run0 := by decide +kernel

private theorem box5498_7_gram81_run : box5498_7_gram80_left.bind (run row5498Orientation.signs 6 0x832121303287813272312130) = box5498_7_gram81_run0 :=
  box5498_7_gram81_run0_eq

def box5498_7_gram81 : Tree 12 := .close 6 0x832121303287813272312130
private theorem box5498_7_gram81_checked : box5498_7_gram81.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram80_left = true :=
  Tree.checkToFrom_close_eq box5498_7_gram81_run (by decide +kernel)

private def box5498_7_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram80_right.bind (run row5498Orientation.signs 8 0x8632823186218321213032108162863286212130))).map Grid.toRows)
private def box5498_7_gram82_run0 : Option (Grid 12) := box5498_7_gram82_run0Rows.map Grid.ofRows
private theorem box5498_7_gram82_run0_eq : (box5498_7_gram80_right.bind (run row5498Orientation.signs 8 0x8632823186218321213032108162863286212130)) = box5498_7_gram82_run0 := by decide +kernel

private def box5498_7_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram82_run0.bind (run row5498Orientation.signs 2 0x86328231))).map Grid.toRows)
private def box5498_7_gram82_run8 : Option (Grid 12) := box5498_7_gram82_run8Rows.map Grid.ofRows
private theorem box5498_7_gram82_run8_eq : (box5498_7_gram82_run0.bind (run row5498Orientation.signs 2 0x86328231)) = box5498_7_gram82_run8 := by decide +kernel

private theorem box5498_7_gram82_run : box5498_7_gram80_right.bind (run row5498Orientation.signs 10 0x8632823186218321213032108162863286212130) = box5498_7_gram82_run8 :=
  run_from_eq row5498Orientation.signs 8 2 0x8632823186218321213032108162863286212130 box5498_7_gram82_run0_eq (box5498_7_gram82_run8_eq)

def box5498_7_gram82 : Tree 12 := .close 10 0x8632823186218321213032108162863286212130
private theorem box5498_7_gram82_checked : box5498_7_gram82.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram80_right = true :=
  Tree.checkToFrom_close_eq box5498_7_gram82_run (by decide +kernel)

def box5498_7_gram80 : Tree 12 := .split 0 0x0 2 3 (81964125010849) box5498_7_gram81 box5498_7_gram82
private theorem box5498_7_gram80_checked : box5498_7_gram80.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram79_left = true :=
  Tree.checkToFrom_split_eq box5498_7_gram80_run box5498_7_gram80_left_eq box5498_7_gram80_right_eq box5498_7_gram81_checked box5498_7_gram82_checked

private def box5498_7_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram79_right.bind (run row5498Orientation.signs 8 0x321032b721b67285b184b274427172617480b47075404210b28676b3b083b063748180314031b387438771838673816280628631))).map Grid.toRows)
private def box5498_7_gram83_run0 : Option (Grid 12) := box5498_7_gram83_run0Rows.map Grid.ofRows
private theorem box5498_7_gram83_run0_eq : (box5498_7_gram79_right.bind (run row5498Orientation.signs 8 0x321032b721b67285b184b274427172617480b47075404210b28676b3b083b063748180314031b387438771838673816280628631)) = box5498_7_gram83_run0 := by decide +kernel

private def box5498_7_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram83_run0.bind (run row5498Orientation.signs 8 0x321032b721b67285b184b274427172617480b47075404210b28676b3b083b06374818031))).map Grid.toRows)
private def box5498_7_gram83_run8 : Option (Grid 12) := box5498_7_gram83_run8Rows.map Grid.ofRows
private theorem box5498_7_gram83_run8_eq : (box5498_7_gram83_run0.bind (run row5498Orientation.signs 8 0x321032b721b67285b184b274427172617480b47075404210b28676b3b083b06374818031)) = box5498_7_gram83_run8 := by decide +kernel

private def box5498_7_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram83_run8.bind (run row5498Orientation.signs 8 0x321032b721b67285b184b274427172617480b470))).map Grid.toRows)
private def box5498_7_gram83_run16 : Option (Grid 12) := box5498_7_gram83_run16Rows.map Grid.ofRows
private theorem box5498_7_gram83_run16_eq : (box5498_7_gram83_run8.bind (run row5498Orientation.signs 8 0x321032b721b67285b184b274427172617480b470)) = box5498_7_gram83_run16 := by decide +kernel

private def box5498_7_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram83_run16.bind (run row5498Orientation.signs 2 0x321032b7))).map Grid.toRows)
private def box5498_7_gram83_run24 : Option (Grid 12) := box5498_7_gram83_run24Rows.map Grid.ofRows
private theorem box5498_7_gram83_run24_eq : (box5498_7_gram83_run16.bind (run row5498Orientation.signs 2 0x321032b7)) = box5498_7_gram83_run24 := by decide +kernel

private theorem box5498_7_gram83_run : box5498_7_gram79_right.bind (run row5498Orientation.signs 26 0x321032b721b67285b184b274427172617480b47075404210b28676b3b083b063748180314031b387438771838673816280628631) = box5498_7_gram83_run24 :=
  run_from_eq row5498Orientation.signs 8 18 0x321032b721b67285b184b274427172617480b47075404210b28676b3b083b063748180314031b387438771838673816280628631 box5498_7_gram83_run0_eq (run_from_eq row5498Orientation.signs 8 10 0x321032b721b67285b184b274427172617480b47075404210b28676b3b083b06374818031 box5498_7_gram83_run8_eq (run_from_eq row5498Orientation.signs 8 2 0x321032b721b67285b184b274427172617480b470 box5498_7_gram83_run16_eq (box5498_7_gram83_run24_eq)))

def box5498_7_gram83 : Tree 12 := .close 26 0x321032b721b67285b184b274427172617480b47075404210b28676b3b083b063748180314031b387438771838673816280628631
private theorem box5498_7_gram83_checked : box5498_7_gram83.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram79_right = true :=
  Tree.checkToFrom_close_eq box5498_7_gram83_run (by decide +kernel)

def box5498_7_gram79 : Tree 12 := .split 1 0x7285 3 8 (160344178163677) box5498_7_gram80 box5498_7_gram83
private theorem box5498_7_gram79_checked : box5498_7_gram79.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram78_left = true :=
  Tree.checkToFrom_split_eq box5498_7_gram79_run box5498_7_gram79_left_eq box5498_7_gram79_right_eq box5498_7_gram80_checked box5498_7_gram83_checked

private def box5498_7_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram78_right.bind (run row5498Orientation.signs 8 0x208772857283708382638362806286323281823180318621832183628132862183218362816286328621))).map Grid.toRows)
private def box5498_7_gram84_run0 : Option (Grid 12) := box5498_7_gram84_run0Rows.map Grid.ofRows
private theorem box5498_7_gram84_run0_eq : (box5498_7_gram78_right.bind (run row5498Orientation.signs 8 0x208772857283708382638362806286323281823180318621832183628132862183218362816286328621)) = box5498_7_gram84_run0 := by decide +kernel

private def box5498_7_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram84_run0.bind (run row5498Orientation.signs 8 0x2087728572837083826383628062863232818231803186218321))).map Grid.toRows)
private def box5498_7_gram84_run8 : Option (Grid 12) := box5498_7_gram84_run8Rows.map Grid.ofRows
private theorem box5498_7_gram84_run8_eq : (box5498_7_gram84_run0.bind (run row5498Orientation.signs 8 0x2087728572837083826383628062863232818231803186218321)) = box5498_7_gram84_run8 := by decide +kernel

private def box5498_7_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_7_gram84_run8.bind (run row5498Orientation.signs 5 0x20877285728370838263))).map Grid.toRows)
private def box5498_7_gram84_run16 : Option (Grid 12) := box5498_7_gram84_run16Rows.map Grid.ofRows
private theorem box5498_7_gram84_run16_eq : (box5498_7_gram84_run8.bind (run row5498Orientation.signs 5 0x20877285728370838263)) = box5498_7_gram84_run16 := by decide +kernel

private theorem box5498_7_gram84_run : box5498_7_gram78_right.bind (run row5498Orientation.signs 21 0x208772857283708382638362806286323281823180318621832183628132862183218362816286328621) = box5498_7_gram84_run16 :=
  run_from_eq row5498Orientation.signs 8 13 0x208772857283708382638362806286323281823180318621832183628132862183218362816286328621 box5498_7_gram84_run0_eq (run_from_eq row5498Orientation.signs 8 5 0x2087728572837083826383628062863232818231803186218321 box5498_7_gram84_run8_eq (box5498_7_gram84_run16_eq))

def box5498_7_gram84 : Tree 12 := .close 21 0x208772857283708382638362806286323281823180318621832183628132862183218362816286328621
private theorem box5498_7_gram84_checked : box5498_7_gram84.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram78_right = true :=
  Tree.checkToFrom_close_eq box5498_7_gram84_run (by decide +kernel)

def box5498_7_gram78 : Tree 12 := .split 1 0x8173 2 8 (-67545793703079) box5498_7_gram79 box5498_7_gram84
private theorem box5498_7_gram78_checked : box5498_7_gram78.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram70_right = true :=
  Tree.checkToFrom_split_eq box5498_7_gram78_run box5498_7_gram78_left_eq box5498_7_gram78_right_eq box5498_7_gram79_checked box5498_7_gram84_checked

def box5498_7_gram70 : Tree 12 := .split 18 0x321021303210726350626032326121303210326121303210326121303210326121303210 3 8 (113944985933378) box5498_7_gram71 box5498_7_gram78
private theorem box5498_7_gram70_checked : box5498_7_gram70.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box5498_7_gram70_run box5498_7_gram70_left_eq box5498_7_gram70_right_eq box5498_7_gram71_checked box5498_7_gram78_checked

def box5498_7_gram0 : Tree 12 := .split 13 0xb163716332612130321076b3326121303210b376b49575a476b3 2 8 (-113944985933378) box5498_7_gram1 box5498_7_gram70
private theorem box5498_7_gram0_checked : box5498_7_gram0.checkToFrom row5498Orientation.signs (fun _ => false) box5498_7_start = true :=
  Tree.checkToFrom_split_eq box5498_7_gram0_run box5498_7_gram0_left_eq box5498_7_gram0_right_eq box5498_7_gram1_checked box5498_7_gram70_checked

def box5498_7 : CoherenceTree 12 := .box box5498_7_gram0

theorem box5498_7_checked : box5498_7.withAngles row5498Pattern row5498Orientation.signs row5498Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5498Pattern) (s := row5498Orientation.signs) (cuts := row5498Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box5498_7_gram0)
    box5498_7_start_eq box5498_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
