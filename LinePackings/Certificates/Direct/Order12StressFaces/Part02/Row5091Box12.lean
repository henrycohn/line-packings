module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5091Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5091Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5091 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5091_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5091Pattern row5091Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box5091_12_start : Option (Grid 12) := box5091_12_startRows.map Grid.ofRows
private theorem box5091_12_start_eq : (some (angleStart row5091Pattern row5091Cuts (208221114021707, 208590549928640))) = box5091_12_start := by decide +kernel

private def box5091_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_start.bind (run row5091Orientation.signs 8 0x326140312130321074835163657243813261213051203210))).map Grid.toRows)
private def box5091_12_gram0_run0 : Option (Grid 12) := box5091_12_gram0_run0Rows.map Grid.ofRows
private theorem box5091_12_gram0_run0_eq : (box5091_12_start.bind (run row5091Orientation.signs 8 0x326140312130321074835163657243813261213051203210)) = box5091_12_gram0_run0 := by decide +kernel

private def box5091_12_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram0_run0.bind (run row5091Orientation.signs 4 0x3261403121303210))).map Grid.toRows)
private def box5091_12_gram0_run8 : Option (Grid 12) := box5091_12_gram0_run8Rows.map Grid.ofRows
private theorem box5091_12_gram0_run8_eq : (box5091_12_gram0_run0.bind (run row5091Orientation.signs 4 0x3261403121303210)) = box5091_12_gram0_run8 := by decide +kernel

private theorem box5091_12_gram0_run : box5091_12_start.bind (run row5091Orientation.signs 12 0x326140312130321074835163657243813261213051203210) = box5091_12_gram0_run8 :=
  run_from_eq row5091Orientation.signs 8 4 0x326140312130321074835163657243813261213051203210 box5091_12_gram0_run0_eq (box5091_12_gram0_run8_eq)

private def box5091_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_12_gram0_run8 0 0 6 7 (114787596648495) false).map Grid.toRows)
private def box5091_12_gram0_left : Option (Grid 12) := box5091_12_gram0_leftRows.map Grid.ofRows
private theorem box5091_12_gram0_left_eq : splitChild? row5091Orientation.signs box5091_12_gram0_run8 0 0 6 7 (114787596648495) false = box5091_12_gram0_left := by decide +kernel

private def box5091_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_12_gram0_run8 0 0 6 7 (114787596648495) true).map Grid.toRows)
private def box5091_12_gram0_right : Option (Grid 12) := box5091_12_gram0_rightRows.map Grid.ofRows
private theorem box5091_12_gram0_right_eq : splitChild? row5091Orientation.signs box5091_12_gram0_run8 0 0 6 7 (114787596648495) true = box5091_12_gram0_right := by decide +kernel

private def box5091_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram0_left.bind (run row5091Orientation.signs 8 0x60323210426121303210326121303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5091_12_gram1_run0 : Option (Grid 12) := box5091_12_gram1_run0Rows.map Grid.ofRows
private theorem box5091_12_gram1_run0_eq : (box5091_12_gram0_left.bind (run row5091Orientation.signs 8 0x60323210426121303210326121303210326121303210326121303210326121303210326121303210)) = box5091_12_gram1_run0 := by decide +kernel

private def box5091_12_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram1_run0.bind (run row5091Orientation.signs 8 0x603232104261213032103261213032103261213032103261))).map Grid.toRows)
private def box5091_12_gram1_run8 : Option (Grid 12) := box5091_12_gram1_run8Rows.map Grid.ofRows
private theorem box5091_12_gram1_run8_eq : (box5091_12_gram1_run0.bind (run row5091Orientation.signs 8 0x603232104261213032103261213032103261213032103261)) = box5091_12_gram1_run8 := by decide +kernel

private def box5091_12_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram1_run8.bind (run row5091Orientation.signs 4 0x6032321042612130))).map Grid.toRows)
private def box5091_12_gram1_run16 : Option (Grid 12) := box5091_12_gram1_run16Rows.map Grid.ofRows
private theorem box5091_12_gram1_run16_eq : (box5091_12_gram1_run8.bind (run row5091Orientation.signs 4 0x6032321042612130)) = box5091_12_gram1_run16 := by decide +kernel

private theorem box5091_12_gram1_run : box5091_12_gram0_left.bind (run row5091Orientation.signs 20 0x60323210426121303210326121303210326121303210326121303210326121303210326121303210) = box5091_12_gram1_run16 :=
  run_from_eq row5091Orientation.signs 8 12 0x60323210426121303210326121303210326121303210326121303210326121303210326121303210 box5091_12_gram1_run0_eq (run_from_eq row5091Orientation.signs 8 4 0x603232104261213032103261213032103261213032103261 box5091_12_gram1_run8_eq (box5091_12_gram1_run16_eq))

private def box5091_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_12_gram1_run16 0 0 5 6 (104702738867982) false).map Grid.toRows)
private def box5091_12_gram1_left : Option (Grid 12) := box5091_12_gram1_leftRows.map Grid.ofRows
private theorem box5091_12_gram1_left_eq : splitChild? row5091Orientation.signs box5091_12_gram1_run16 0 0 5 6 (104702738867982) false = box5091_12_gram1_left := by decide +kernel

private def box5091_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_12_gram1_run16 0 0 5 6 (104702738867982) true).map Grid.toRows)
private def box5091_12_gram1_right : Option (Grid 12) := box5091_12_gram1_rightRows.map Grid.ofRows
private theorem box5091_12_gram1_right_eq : splitChild? row5091Orientation.signs box5091_12_gram1_run16 0 0 5 6 (104702738867982) true = box5091_12_gram1_right := by decide +kernel

private theorem box5091_12_gram2_run : box5091_12_gram1_left.bind (run row5091Orientation.signs 0 0x0) = box5091_12_gram1_left :=
  run_from_zero row5091Orientation.signs 0 box5091_12_gram1_left

private def box5091_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_12_gram1_left 0 0 6 7 (72720107077131) false).map Grid.toRows)
private def box5091_12_gram2_left : Option (Grid 12) := box5091_12_gram2_leftRows.map Grid.ofRows
private theorem box5091_12_gram2_left_eq : splitChild? row5091Orientation.signs box5091_12_gram1_left 0 0 6 7 (72720107077131) false = box5091_12_gram2_left := by decide +kernel

private def box5091_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_12_gram1_left 0 0 6 7 (72720107077131) true).map Grid.toRows)
private def box5091_12_gram2_right : Option (Grid 12) := box5091_12_gram2_rightRows.map Grid.ofRows
private theorem box5091_12_gram2_right_eq : splitChild? row5091Orientation.signs box5091_12_gram1_left 0 0 6 7 (72720107077131) true = box5091_12_gram2_right := by decide +kernel

private def box5091_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram2_left.bind (run row5091Orientation.signs 6 0x32b6b2733260b37660736072))).map Grid.toRows)
private def box5091_12_gram3_run0 : Option (Grid 12) := box5091_12_gram3_run0Rows.map Grid.ofRows
private theorem box5091_12_gram3_run0_eq : (box5091_12_gram2_left.bind (run row5091Orientation.signs 6 0x32b6b2733260b37660736072)) = box5091_12_gram3_run0 := by decide +kernel

private theorem box5091_12_gram3_run : box5091_12_gram2_left.bind (run row5091Orientation.signs 6 0x32b6b2733260b37660736072) = box5091_12_gram3_run0 :=
  box5091_12_gram3_run0_eq

def box5091_12_gram3 : Tree 12 := .close 6 0x32b6b2733260b37660736072
private theorem box5091_12_gram3_checked : box5091_12_gram3.checkToFrom row5091Orientation.signs (fun _ => false) box5091_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box5091_12_gram3_run (by decide +kernel)

private def box5091_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram2_right.bind (run row5091Orientation.signs 3 0xa387b3768762))).map Grid.toRows)
private def box5091_12_gram4_run0 : Option (Grid 12) := box5091_12_gram4_run0Rows.map Grid.ofRows
private theorem box5091_12_gram4_run0_eq : (box5091_12_gram2_right.bind (run row5091Orientation.signs 3 0xa387b3768762)) = box5091_12_gram4_run0 := by decide +kernel

private theorem box5091_12_gram4_run : box5091_12_gram2_right.bind (run row5091Orientation.signs 3 0xa387b3768762) = box5091_12_gram4_run0 :=
  box5091_12_gram4_run0_eq

private def box5091_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_12_gram4_run0 0 0 5 6 (65645450176220) false).map Grid.toRows)
private def box5091_12_gram4_left : Option (Grid 12) := box5091_12_gram4_leftRows.map Grid.ofRows
private theorem box5091_12_gram4_left_eq : splitChild? row5091Orientation.signs box5091_12_gram4_run0 0 0 5 6 (65645450176220) false = box5091_12_gram4_left := by decide +kernel

private def box5091_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_12_gram4_run0 0 0 5 6 (65645450176220) true).map Grid.toRows)
private def box5091_12_gram4_right : Option (Grid 12) := box5091_12_gram4_rightRows.map Grid.ofRows
private theorem box5091_12_gram4_right_eq : splitChild? row5091Orientation.signs box5091_12_gram4_run0 0 0 5 6 (65645450176220) true = box5091_12_gram4_right := by decide +kernel

private theorem box5091_12_gram5_run : box5091_12_gram4_left.bind (run row5091Orientation.signs 0 0x0) = box5091_12_gram4_left :=
  run_from_zero row5091Orientation.signs 0 box5091_12_gram4_left

private def box5091_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_12_gram4_left 0 0 6 7 (93753851862813) false).map Grid.toRows)
private def box5091_12_gram5_left : Option (Grid 12) := box5091_12_gram5_leftRows.map Grid.ofRows
private theorem box5091_12_gram5_left_eq : splitChild? row5091Orientation.signs box5091_12_gram4_left 0 0 6 7 (93753851862813) false = box5091_12_gram5_left := by decide +kernel

private def box5091_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_12_gram4_left 0 0 6 7 (93753851862813) true).map Grid.toRows)
private def box5091_12_gram5_right : Option (Grid 12) := box5091_12_gram5_rightRows.map Grid.ofRows
private theorem box5091_12_gram5_right_eq : splitChild? row5091Orientation.signs box5091_12_gram4_left 0 0 6 7 (93753851862813) true = box5091_12_gram5_right := by decide +kernel

private def box5091_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram5_left.bind (run row5091Orientation.signs 7 0x3120327672633210213032b7b376))).map Grid.toRows)
private def box5091_12_gram6_run0 : Option (Grid 12) := box5091_12_gram6_run0Rows.map Grid.ofRows
private theorem box5091_12_gram6_run0_eq : (box5091_12_gram5_left.bind (run row5091Orientation.signs 7 0x3120327672633210213032b7b376)) = box5091_12_gram6_run0 := by decide +kernel

private theorem box5091_12_gram6_run : box5091_12_gram5_left.bind (run row5091Orientation.signs 7 0x3120327672633210213032b7b376) = box5091_12_gram6_run0 :=
  box5091_12_gram6_run0_eq

def box5091_12_gram6 : Tree 12 := .close 7 0x3120327672633210213032b7b376
private theorem box5091_12_gram6_checked : box5091_12_gram6.checkToFrom row5091Orientation.signs (fun _ => false) box5091_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box5091_12_gram6_run (by decide +kernel)

private def box5091_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram5_right.bind (run row5091Orientation.signs 8 0xa05260323210a2b350635062603221303210213032b7a387b376a6758762))).map Grid.toRows)
private def box5091_12_gram7_run0 : Option (Grid 12) := box5091_12_gram7_run0Rows.map Grid.ofRows
private theorem box5091_12_gram7_run0_eq : (box5091_12_gram5_right.bind (run row5091Orientation.signs 8 0xa05260323210a2b350635062603221303210213032b7a387b376a6758762)) = box5091_12_gram7_run0 := by decide +kernel

private def box5091_12_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram7_run0.bind (run row5091Orientation.signs 7 0xa05260323210a2b3506350626032))).map Grid.toRows)
private def box5091_12_gram7_run8 : Option (Grid 12) := box5091_12_gram7_run8Rows.map Grid.ofRows
private theorem box5091_12_gram7_run8_eq : (box5091_12_gram7_run0.bind (run row5091Orientation.signs 7 0xa05260323210a2b3506350626032)) = box5091_12_gram7_run8 := by decide +kernel

private theorem box5091_12_gram7_run : box5091_12_gram5_right.bind (run row5091Orientation.signs 15 0xa05260323210a2b350635062603221303210213032b7a387b376a6758762) = box5091_12_gram7_run8 :=
  run_from_eq row5091Orientation.signs 8 7 0xa05260323210a2b350635062603221303210213032b7a387b376a6758762 box5091_12_gram7_run0_eq (box5091_12_gram7_run8_eq)

private def box5091_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_12_gram7_run8 0 0 5 6 (46116805830339) false).map Grid.toRows)
private def box5091_12_gram7_left : Option (Grid 12) := box5091_12_gram7_leftRows.map Grid.ofRows
private theorem box5091_12_gram7_left_eq : splitChild? row5091Orientation.signs box5091_12_gram7_run8 0 0 5 6 (46116805830339) false = box5091_12_gram7_left := by decide +kernel

private def box5091_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_12_gram7_run8 0 0 5 6 (46116805830339) true).map Grid.toRows)
private def box5091_12_gram7_right : Option (Grid 12) := box5091_12_gram7_rightRows.map Grid.ofRows
private theorem box5091_12_gram7_right_eq : splitChild? row5091Orientation.signs box5091_12_gram7_run8 0 0 5 6 (46116805830339) true = box5091_12_gram7_right := by decide +kernel

private theorem box5091_12_gram8_run : box5091_12_gram7_left.bind (run row5091Orientation.signs 0 0x0) = box5091_12_gram7_left :=
  run_from_zero row5091Orientation.signs 0 box5091_12_gram7_left

private def box5091_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_12_gram7_left 0 0 6 7 (104270724255654) false).map Grid.toRows)
private def box5091_12_gram8_left : Option (Grid 12) := box5091_12_gram8_leftRows.map Grid.ofRows
private theorem box5091_12_gram8_left_eq : splitChild? row5091Orientation.signs box5091_12_gram7_left 0 0 6 7 (104270724255654) false = box5091_12_gram8_left := by decide +kernel

private def box5091_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_12_gram7_left 0 0 6 7 (104270724255654) true).map Grid.toRows)
private def box5091_12_gram8_right : Option (Grid 12) := box5091_12_gram8_rightRows.map Grid.ofRows
private theorem box5091_12_gram8_right_eq : splitChild? row5091Orientation.signs box5091_12_gram7_left 0 0 6 7 (104270724255654) true = box5091_12_gram8_right := by decide +kernel

private def box5091_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram8_left.bind (run row5091Orientation.signs 3 0x312032767263))).map Grid.toRows)
private def box5091_12_gram9_run0 : Option (Grid 12) := box5091_12_gram9_run0Rows.map Grid.ofRows
private theorem box5091_12_gram9_run0_eq : (box5091_12_gram8_left.bind (run row5091Orientation.signs 3 0x312032767263)) = box5091_12_gram9_run0 := by decide +kernel

private theorem box5091_12_gram9_run : box5091_12_gram8_left.bind (run row5091Orientation.signs 3 0x312032767263) = box5091_12_gram9_run0 :=
  box5091_12_gram9_run0_eq

def box5091_12_gram9 : Tree 12 := .close 3 0x312032767263
private theorem box5091_12_gram9_checked : box5091_12_gram9.checkToFrom row5091Orientation.signs (fun _ => false) box5091_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box5091_12_gram9_run (by decide +kernel)

private def box5091_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram8_right.bind (run row5091Orientation.signs 8 0x2053506260325032321053b73276b563213053b732b7b576b376b276b5637263))).map Grid.toRows)
private def box5091_12_gram10_run0 : Option (Grid 12) := box5091_12_gram10_run0Rows.map Grid.ofRows
private theorem box5091_12_gram10_run0_eq : (box5091_12_gram8_right.bind (run row5091Orientation.signs 8 0x2053506260325032321053b73276b563213053b732b7b576b376b276b5637263)) = box5091_12_gram10_run0 := by decide +kernel

private def box5091_12_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram10_run0.bind (run row5091Orientation.signs 8 0x2053506260325032321053b73276b563))).map Grid.toRows)
private def box5091_12_gram10_run8 : Option (Grid 12) := box5091_12_gram10_run8Rows.map Grid.ofRows
private theorem box5091_12_gram10_run8_eq : (box5091_12_gram10_run0.bind (run row5091Orientation.signs 8 0x2053506260325032321053b73276b563)) = box5091_12_gram10_run8 := by decide +kernel

private theorem box5091_12_gram10_run : box5091_12_gram8_right.bind (run row5091Orientation.signs 16 0x2053506260325032321053b73276b563213053b732b7b576b376b276b5637263) = box5091_12_gram10_run8 :=
  run_from_eq row5091Orientation.signs 8 8 0x2053506260325032321053b73276b563213053b732b7b576b376b276b5637263 box5091_12_gram10_run0_eq (box5091_12_gram10_run8_eq)

def box5091_12_gram10 : Tree 12 := .close 16 0x2053506260325032321053b73276b563213053b732b7b576b376b276b5637263
private theorem box5091_12_gram10_checked : box5091_12_gram10.checkToFrom row5091Orientation.signs (fun _ => false) box5091_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box5091_12_gram10_run (by decide +kernel)

def box5091_12_gram8 : Tree 12 := .split 0 0x0 6 7 (104270724255654) box5091_12_gram9 box5091_12_gram10
private theorem box5091_12_gram8_checked : box5091_12_gram8.checkToFrom row5091Orientation.signs (fun _ => false) box5091_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box5091_12_gram8_run box5091_12_gram8_left_eq box5091_12_gram8_right_eq box5091_12_gram9_checked box5091_12_gram10_checked

private def box5091_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram7_right.bind (run row5091Orientation.signs 8 0x30a7a375a075a06570635063605353625062))).map Grid.toRows)
private def box5091_12_gram11_run0 : Option (Grid 12) := box5091_12_gram11_run0Rows.map Grid.ofRows
private theorem box5091_12_gram11_run0_eq : (box5091_12_gram7_right.bind (run row5091Orientation.signs 8 0x30a7a375a075a06570635063605353625062)) = box5091_12_gram11_run0 := by decide +kernel

private def box5091_12_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram11_run0.bind (run row5091Orientation.signs 1 0x30a7))).map Grid.toRows)
private def box5091_12_gram11_run8 : Option (Grid 12) := box5091_12_gram11_run8Rows.map Grid.ofRows
private theorem box5091_12_gram11_run8_eq : (box5091_12_gram11_run0.bind (run row5091Orientation.signs 1 0x30a7)) = box5091_12_gram11_run8 := by decide +kernel

private theorem box5091_12_gram11_run : box5091_12_gram7_right.bind (run row5091Orientation.signs 9 0x30a7a375a075a06570635063605353625062) = box5091_12_gram11_run8 :=
  run_from_eq row5091Orientation.signs 8 1 0x30a7a375a075a06570635063605353625062 box5091_12_gram11_run0_eq (box5091_12_gram11_run8_eq)

def box5091_12_gram11 : Tree 12 := .close 9 0x30a7a375a075a06570635063605353625062
private theorem box5091_12_gram11_checked : box5091_12_gram11.checkToFrom row5091Orientation.signs (fun _ => false) box5091_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box5091_12_gram11_run (by decide +kernel)

def box5091_12_gram7 : Tree 12 := .split 15 0xa05260323210a2b350635062603221303210213032b7a387b376a6758762 5 6 (46116805830339) box5091_12_gram8 box5091_12_gram11
private theorem box5091_12_gram7_checked : box5091_12_gram7.checkToFrom row5091Orientation.signs (fun _ => false) box5091_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box5091_12_gram7_run box5091_12_gram7_left_eq box5091_12_gram7_right_eq box5091_12_gram8_checked box5091_12_gram11_checked

def box5091_12_gram5 : Tree 12 := .split 0 0x0 6 7 (93753851862813) box5091_12_gram6 box5091_12_gram7
private theorem box5091_12_gram5_checked : box5091_12_gram5.checkToFrom row5091Orientation.signs (fun _ => false) box5091_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box5091_12_gram5_run box5091_12_gram5_left_eq box5091_12_gram5_right_eq box5091_12_gram6_checked box5091_12_gram7_checked

private def box5091_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram4_right.bind (run row5091Orientation.signs 8 0x5341432151304210321053b7b5a3213032baa375b563534143215130425153415130a2655341a67551625062))).map Grid.toRows)
private def box5091_12_gram12_run0 : Option (Grid 12) := box5091_12_gram12_run0Rows.map Grid.ofRows
private theorem box5091_12_gram12_run0_eq : (box5091_12_gram4_right.bind (run row5091Orientation.signs 8 0x5341432151304210321053b7b5a3213032baa375b563534143215130425153415130a2655341a67551625062)) = box5091_12_gram12_run0 := by decide +kernel

private def box5091_12_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram12_run0.bind (run row5091Orientation.signs 8 0x5341432151304210321053b7b5a3213032baa375b563534143215130))).map Grid.toRows)
private def box5091_12_gram12_run8 : Option (Grid 12) := box5091_12_gram12_run8Rows.map Grid.ofRows
private theorem box5091_12_gram12_run8_eq : (box5091_12_gram12_run0.bind (run row5091Orientation.signs 8 0x5341432151304210321053b7b5a3213032baa375b563534143215130)) = box5091_12_gram12_run8 := by decide +kernel

private def box5091_12_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram12_run8.bind (run row5091Orientation.signs 6 0x5341432151304210321053b7))).map Grid.toRows)
private def box5091_12_gram12_run16 : Option (Grid 12) := box5091_12_gram12_run16Rows.map Grid.ofRows
private theorem box5091_12_gram12_run16_eq : (box5091_12_gram12_run8.bind (run row5091Orientation.signs 6 0x5341432151304210321053b7)) = box5091_12_gram12_run16 := by decide +kernel

private theorem box5091_12_gram12_run : box5091_12_gram4_right.bind (run row5091Orientation.signs 22 0x5341432151304210321053b7b5a3213032baa375b563534143215130425153415130a2655341a67551625062) = box5091_12_gram12_run16 :=
  run_from_eq row5091Orientation.signs 8 14 0x5341432151304210321053b7b5a3213032baa375b563534143215130425153415130a2655341a67551625062 box5091_12_gram12_run0_eq (run_from_eq row5091Orientation.signs 8 6 0x5341432151304210321053b7b5a3213032baa375b563534143215130 box5091_12_gram12_run8_eq (box5091_12_gram12_run16_eq))

def box5091_12_gram12 : Tree 12 := .close 22 0x5341432151304210321053b7b5a3213032baa375b563534143215130425153415130a2655341a67551625062
private theorem box5091_12_gram12_checked : box5091_12_gram12.checkToFrom row5091Orientation.signs (fun _ => false) box5091_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box5091_12_gram12_run (by decide +kernel)

def box5091_12_gram4 : Tree 12 := .split 3 0xa387b3768762 5 6 (65645450176220) box5091_12_gram5 box5091_12_gram12
private theorem box5091_12_gram4_checked : box5091_12_gram4.checkToFrom row5091Orientation.signs (fun _ => false) box5091_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box5091_12_gram4_run box5091_12_gram4_left_eq box5091_12_gram4_right_eq box5091_12_gram5_checked box5091_12_gram12_checked

def box5091_12_gram2 : Tree 12 := .split 0 0x0 6 7 (72720107077131) box5091_12_gram3 box5091_12_gram4
private theorem box5091_12_gram2_checked : box5091_12_gram2.checkToFrom row5091Orientation.signs (fun _ => false) box5091_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box5091_12_gram2_run box5091_12_gram2_left_eq box5091_12_gram2_right_eq box5091_12_gram3_checked box5091_12_gram4_checked

private def box5091_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram1_right.bind (run row5091Orientation.signs 6 0x504140314350541051625062))).map Grid.toRows)
private def box5091_12_gram13_run0 : Option (Grid 12) := box5091_12_gram13_run0Rows.map Grid.ofRows
private theorem box5091_12_gram13_run0_eq : (box5091_12_gram1_right.bind (run row5091Orientation.signs 6 0x504140314350541051625062)) = box5091_12_gram13_run0 := by decide +kernel

private theorem box5091_12_gram13_run : box5091_12_gram1_right.bind (run row5091Orientation.signs 6 0x504140314350541051625062) = box5091_12_gram13_run0 :=
  box5091_12_gram13_run0_eq

def box5091_12_gram13 : Tree 12 := .close 6 0x504140314350541051625062
private theorem box5091_12_gram13_checked : box5091_12_gram13.checkToFrom row5091Orientation.signs (fun _ => false) box5091_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box5091_12_gram13_run (by decide +kernel)

def box5091_12_gram1 : Tree 12 := .split 20 0x60323210426121303210326121303210326121303210326121303210326121303210326121303210 5 6 (104702738867982) box5091_12_gram2 box5091_12_gram13
private theorem box5091_12_gram1_checked : box5091_12_gram1.checkToFrom row5091Orientation.signs (fun _ => false) box5091_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box5091_12_gram1_run box5091_12_gram1_left_eq box5091_12_gram1_right_eq box5091_12_gram2_checked box5091_12_gram13_checked

private def box5091_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram0_right.bind (run row5091Orientation.signs 8 0x3210213032612130321060322130321085a7827676a58762326121303210))).map Grid.toRows)
private def box5091_12_gram14_run0 : Option (Grid 12) := box5091_12_gram14_run0Rows.map Grid.ofRows
private theorem box5091_12_gram14_run0_eq : (box5091_12_gram0_right.bind (run row5091Orientation.signs 8 0x3210213032612130321060322130321085a7827676a58762326121303210)) = box5091_12_gram14_run0 := by decide +kernel

private def box5091_12_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram14_run0.bind (run row5091Orientation.signs 7 0x3210213032612130321060322130))).map Grid.toRows)
private def box5091_12_gram14_run8 : Option (Grid 12) := box5091_12_gram14_run8Rows.map Grid.ofRows
private theorem box5091_12_gram14_run8_eq : (box5091_12_gram14_run0.bind (run row5091Orientation.signs 7 0x3210213032612130321060322130)) = box5091_12_gram14_run8 := by decide +kernel

private theorem box5091_12_gram14_run : box5091_12_gram0_right.bind (run row5091Orientation.signs 15 0x3210213032612130321060322130321085a7827676a58762326121303210) = box5091_12_gram14_run8 :=
  run_from_eq row5091Orientation.signs 8 7 0x3210213032612130321060322130321085a7827676a58762326121303210 box5091_12_gram14_run0_eq (box5091_12_gram14_run8_eq)

private def box5091_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_12_gram14_run8 0 0 5 6 (79457483922756) false).map Grid.toRows)
private def box5091_12_gram14_left : Option (Grid 12) := box5091_12_gram14_leftRows.map Grid.ofRows
private theorem box5091_12_gram14_left_eq : splitChild? row5091Orientation.signs box5091_12_gram14_run8 0 0 5 6 (79457483922756) false = box5091_12_gram14_left := by decide +kernel

private def box5091_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_12_gram14_run8 0 0 5 6 (79457483922756) true).map Grid.toRows)
private def box5091_12_gram14_right : Option (Grid 12) := box5091_12_gram14_rightRows.map Grid.ofRows
private theorem box5091_12_gram14_right_eq : splitChild? row5091Orientation.signs box5091_12_gram14_run8 0 0 5 6 (79457483922756) true = box5091_12_gram14_right := by decide +kernel

private def box5091_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram14_left.bind (run row5091Orientation.signs 3 0x706376a5a675))).map Grid.toRows)
private def box5091_12_gram15_run0 : Option (Grid 12) := box5091_12_gram15_run0Rows.map Grid.ofRows
private theorem box5091_12_gram15_run0_eq : (box5091_12_gram14_left.bind (run row5091Orientation.signs 3 0x706376a5a675)) = box5091_12_gram15_run0 := by decide +kernel

private theorem box5091_12_gram15_run : box5091_12_gram14_left.bind (run row5091Orientation.signs 3 0x706376a5a675) = box5091_12_gram15_run0 :=
  box5091_12_gram15_run0_eq

private def box5091_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_12_gram15_run0 0 0 5 6 (53022822703607) false).map Grid.toRows)
private def box5091_12_gram15_left : Option (Grid 12) := box5091_12_gram15_leftRows.map Grid.ofRows
private theorem box5091_12_gram15_left_eq : splitChild? row5091Orientation.signs box5091_12_gram15_run0 0 0 5 6 (53022822703607) false = box5091_12_gram15_left := by decide +kernel

private def box5091_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_12_gram15_run0 0 0 5 6 (53022822703607) true).map Grid.toRows)
private def box5091_12_gram15_right : Option (Grid 12) := box5091_12_gram15_rightRows.map Grid.ofRows
private theorem box5091_12_gram15_right_eq : splitChild? row5091Orientation.signs box5091_12_gram15_run0 0 0 5 6 (53022822703607) true = box5091_12_gram15_right := by decide +kernel

private def box5091_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram15_left.bind (run row5091Orientation.signs 8 0x4031a4834381a365816276a5a6759365))).map Grid.toRows)
private def box5091_12_gram16_run0 : Option (Grid 12) := box5091_12_gram16_run0Rows.map Grid.ofRows
private theorem box5091_12_gram16_run0_eq : (box5091_12_gram15_left.bind (run row5091Orientation.signs 8 0x4031a4834381a365816276a5a6759365)) = box5091_12_gram16_run0 := by decide +kernel

private theorem box5091_12_gram16_run : box5091_12_gram15_left.bind (run row5091Orientation.signs 8 0x4031a4834381a365816276a5a6759365) = box5091_12_gram16_run0 :=
  box5091_12_gram16_run0_eq

private def box5091_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_12_gram16_run0 0 0 6 7 (136177575496568) false).map Grid.toRows)
private def box5091_12_gram16_left : Option (Grid 12) := box5091_12_gram16_leftRows.map Grid.ofRows
private theorem box5091_12_gram16_left_eq : splitChild? row5091Orientation.signs box5091_12_gram16_run0 0 0 6 7 (136177575496568) false = box5091_12_gram16_left := by decide +kernel

private def box5091_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_12_gram16_run0 0 0 6 7 (136177575496568) true).map Grid.toRows)
private def box5091_12_gram16_right : Option (Grid 12) := box5091_12_gram16_rightRows.map Grid.ofRows
private theorem box5091_12_gram16_right_eq : splitChild? row5091Orientation.signs box5091_12_gram16_run0 0 0 6 7 (136177575496568) true = box5091_12_gram16_right := by decide +kernel

private def box5091_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram16_left.bind (run row5091Orientation.signs 8 0xa2b3b5a3a38787b6b286b832b876b3768276))).map Grid.toRows)
private def box5091_12_gram17_run0 : Option (Grid 12) := box5091_12_gram17_run0Rows.map Grid.ofRows
private theorem box5091_12_gram17_run0_eq : (box5091_12_gram16_left.bind (run row5091Orientation.signs 8 0xa2b3b5a3a38787b6b286b832b876b3768276)) = box5091_12_gram17_run0 := by decide +kernel

private def box5091_12_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram17_run0.bind (run row5091Orientation.signs 1 0xa2b3))).map Grid.toRows)
private def box5091_12_gram17_run8 : Option (Grid 12) := box5091_12_gram17_run8Rows.map Grid.ofRows
private theorem box5091_12_gram17_run8_eq : (box5091_12_gram17_run0.bind (run row5091Orientation.signs 1 0xa2b3)) = box5091_12_gram17_run8 := by decide +kernel

private theorem box5091_12_gram17_run : box5091_12_gram16_left.bind (run row5091Orientation.signs 9 0xa2b3b5a3a38787b6b286b832b876b3768276) = box5091_12_gram17_run8 :=
  run_from_eq row5091Orientation.signs 8 1 0xa2b3b5a3a38787b6b286b832b876b3768276 box5091_12_gram17_run0_eq (box5091_12_gram17_run8_eq)

private def box5091_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_12_gram17_run8 0 0 5 6 (39805492094032) false).map Grid.toRows)
private def box5091_12_gram17_left : Option (Grid 12) := box5091_12_gram17_leftRows.map Grid.ofRows
private theorem box5091_12_gram17_left_eq : splitChild? row5091Orientation.signs box5091_12_gram17_run8 0 0 5 6 (39805492094032) false = box5091_12_gram17_left := by decide +kernel

private def box5091_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_12_gram17_run8 0 0 5 6 (39805492094032) true).map Grid.toRows)
private def box5091_12_gram17_right : Option (Grid 12) := box5091_12_gram17_rightRows.map Grid.ofRows
private theorem box5091_12_gram17_right_eq : splitChild? row5091Orientation.signs box5091_12_gram17_run8 0 0 5 6 (39805492094032) true = box5091_12_gram17_right := by decide +kernel

private def box5091_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram17_left.bind (run row5091Orientation.signs 8 0xb832321072a5a253213032102130a265326553b7b576a675))).map Grid.toRows)
private def box5091_12_gram18_run0 : Option (Grid 12) := box5091_12_gram18_run0Rows.map Grid.ofRows
private theorem box5091_12_gram18_run0_eq : (box5091_12_gram17_left.bind (run row5091Orientation.signs 8 0xb832321072a5a253213032102130a265326553b7b576a675)) = box5091_12_gram18_run0 := by decide +kernel

private def box5091_12_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram18_run0.bind (run row5091Orientation.signs 4 0xb832321072a5a253))).map Grid.toRows)
private def box5091_12_gram18_run8 : Option (Grid 12) := box5091_12_gram18_run8Rows.map Grid.ofRows
private theorem box5091_12_gram18_run8_eq : (box5091_12_gram18_run0.bind (run row5091Orientation.signs 4 0xb832321072a5a253)) = box5091_12_gram18_run8 := by decide +kernel

private theorem box5091_12_gram18_run : box5091_12_gram17_left.bind (run row5091Orientation.signs 12 0xb832321072a5a253213032102130a265326553b7b576a675) = box5091_12_gram18_run8 :=
  run_from_eq row5091Orientation.signs 8 4 0xb832321072a5a253213032102130a265326553b7b576a675 box5091_12_gram18_run0_eq (box5091_12_gram18_run8_eq)

private def box5091_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_12_gram18_run8 0 0 6 7 (125482586072531) false).map Grid.toRows)
private def box5091_12_gram18_left : Option (Grid 12) := box5091_12_gram18_leftRows.map Grid.ofRows
private theorem box5091_12_gram18_left_eq : splitChild? row5091Orientation.signs box5091_12_gram18_run8 0 0 6 7 (125482586072531) false = box5091_12_gram18_left := by decide +kernel

private def box5091_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_12_gram18_run8 0 0 6 7 (125482586072531) true).map Grid.toRows)
private def box5091_12_gram18_right : Option (Grid 12) := box5091_12_gram18_rightRows.map Grid.ofRows
private theorem box5091_12_gram18_right_eq : splitChild? row5091Orientation.signs box5091_12_gram18_run8 0 0 6 7 (125482586072531) true = box5091_12_gram18_right := by decide +kernel

private def box5091_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram18_left.bind (run row5091Orientation.signs 8 0x20656573506376535362506260526032321053b732b7b286b5635063b8326032213053b732b7b286b876b576b3768276))).map Grid.toRows)
private def box5091_12_gram19_run0 : Option (Grid 12) := box5091_12_gram19_run0Rows.map Grid.ofRows
private theorem box5091_12_gram19_run0_eq : (box5091_12_gram18_left.bind (run row5091Orientation.signs 8 0x20656573506376535362506260526032321053b732b7b286b5635063b8326032213053b732b7b286b876b576b3768276)) = box5091_12_gram19_run0 := by decide +kernel

private def box5091_12_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram19_run0.bind (run row5091Orientation.signs 8 0x20656573506376535362506260526032321053b732b7b286b5635063b8326032))).map Grid.toRows)
private def box5091_12_gram19_run8 : Option (Grid 12) := box5091_12_gram19_run8Rows.map Grid.ofRows
private theorem box5091_12_gram19_run8_eq : (box5091_12_gram19_run0.bind (run row5091Orientation.signs 8 0x20656573506376535362506260526032321053b732b7b286b5635063b8326032)) = box5091_12_gram19_run8 := by decide +kernel

private def box5091_12_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram19_run8.bind (run row5091Orientation.signs 8 0x20656573506376535362506260526032))).map Grid.toRows)
private def box5091_12_gram19_run16 : Option (Grid 12) := box5091_12_gram19_run16Rows.map Grid.ofRows
private theorem box5091_12_gram19_run16_eq : (box5091_12_gram19_run8.bind (run row5091Orientation.signs 8 0x20656573506376535362506260526032)) = box5091_12_gram19_run16 := by decide +kernel

private theorem box5091_12_gram19_run : box5091_12_gram18_left.bind (run row5091Orientation.signs 24 0x20656573506376535362506260526032321053b732b7b286b5635063b8326032213053b732b7b286b876b576b3768276) = box5091_12_gram19_run16 :=
  run_from_eq row5091Orientation.signs 8 16 0x20656573506376535362506260526032321053b732b7b286b5635063b8326032213053b732b7b286b876b576b3768276 box5091_12_gram19_run0_eq (run_from_eq row5091Orientation.signs 8 8 0x20656573506376535362506260526032321053b732b7b286b5635063b8326032 box5091_12_gram19_run8_eq (box5091_12_gram19_run16_eq))

def box5091_12_gram19 : Tree 12 := .close 24 0x20656573506376535362506260526032321053b732b7b286b5635063b8326032213053b732b7b286b876b576b3768276
private theorem box5091_12_gram19_checked : box5091_12_gram19.checkToFrom row5091Orientation.signs (fun _ => false) box5091_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box5091_12_gram19_run (by decide +kernel)

private def box5091_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram18_right.bind (run row5091Orientation.signs 8 0x408774959785549374835483984383728072873285324031432142702130321093ba32b7a3874287b28672a5ba75a97597658765a3658365a2657483b5637063b83285326032213096ba42a896b793b753b785a783b632b6b286b876b5768576b3768276a67597657465))).map Grid.toRows)
private def box5091_12_gram20_run0 : Option (Grid 12) := box5091_12_gram20_run0Rows.map Grid.ofRows
private theorem box5091_12_gram20_run0_eq : (box5091_12_gram18_right.bind (run row5091Orientation.signs 8 0x408774959785549374835483984383728072873285324031432142702130321093ba32b7a3874287b28672a5ba75a97597658765a3658365a2657483b5637063b83285326032213096ba42a896b793b753b785a783b632b6b286b876b5768576b3768276a67597657465)) = box5091_12_gram20_run0 := by decide +kernel

private def box5091_12_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram20_run0.bind (run row5091Orientation.signs 8 0x408774959785549374835483984383728072873285324031432142702130321093ba32b7a3874287b28672a5ba75a97597658765a3658365a2657483b5637063b83285326032213096ba42a896b793b753b785a783b632b6b286))).map Grid.toRows)
private def box5091_12_gram20_run8 : Option (Grid 12) := box5091_12_gram20_run8Rows.map Grid.ofRows
private theorem box5091_12_gram20_run8_eq : (box5091_12_gram20_run0.bind (run row5091Orientation.signs 8 0x408774959785549374835483984383728072873285324031432142702130321093ba32b7a3874287b28672a5ba75a97597658765a3658365a2657483b5637063b83285326032213096ba42a896b793b753b785a783b632b6b286)) = box5091_12_gram20_run8 := by decide +kernel

private def box5091_12_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram20_run8.bind (run row5091Orientation.signs 8 0x408774959785549374835483984383728072873285324031432142702130321093ba32b7a3874287b28672a5ba75a97597658765a3658365a2657483b5637063b83285326032213096ba))).map Grid.toRows)
private def box5091_12_gram20_run16 : Option (Grid 12) := box5091_12_gram20_run16Rows.map Grid.ofRows
private theorem box5091_12_gram20_run16_eq : (box5091_12_gram20_run8.bind (run row5091Orientation.signs 8 0x408774959785549374835483984383728072873285324031432142702130321093ba32b7a3874287b28672a5ba75a97597658765a3658365a2657483b5637063b83285326032213096ba)) = box5091_12_gram20_run16 := by decide +kernel

private def box5091_12_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram20_run16.bind (run row5091Orientation.signs 8 0x408774959785549374835483984383728072873285324031432142702130321093ba32b7a3874287b28672a5ba75a97597658765a3658365a265))).map Grid.toRows)
private def box5091_12_gram20_run24 : Option (Grid 12) := box5091_12_gram20_run24Rows.map Grid.ofRows
private theorem box5091_12_gram20_run24_eq : (box5091_12_gram20_run16.bind (run row5091Orientation.signs 8 0x408774959785549374835483984383728072873285324031432142702130321093ba32b7a3874287b28672a5ba75a97597658765a3658365a265)) = box5091_12_gram20_run24 := by decide +kernel

private def box5091_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram20_run24.bind (run row5091Orientation.signs 8 0x408774959785549374835483984383728072873285324031432142702130321093ba32b7a3874287b286))).map Grid.toRows)
private def box5091_12_gram20_run32 : Option (Grid 12) := box5091_12_gram20_run32Rows.map Grid.ofRows
private theorem box5091_12_gram20_run32_eq : (box5091_12_gram20_run24.bind (run row5091Orientation.signs 8 0x408774959785549374835483984383728072873285324031432142702130321093ba32b7a3874287b286)) = box5091_12_gram20_run32 := by decide +kernel

private def box5091_12_gram20_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram20_run32.bind (run row5091Orientation.signs 8 0x4087749597855493748354839843837280728732853240314321))).map Grid.toRows)
private def box5091_12_gram20_run40 : Option (Grid 12) := box5091_12_gram20_run40Rows.map Grid.ofRows
private theorem box5091_12_gram20_run40_eq : (box5091_12_gram20_run32.bind (run row5091Orientation.signs 8 0x4087749597855493748354839843837280728732853240314321)) = box5091_12_gram20_run40 := by decide +kernel

private def box5091_12_gram20_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram20_run40.bind (run row5091Orientation.signs 5 0x40877495978554937483))).map Grid.toRows)
private def box5091_12_gram20_run48 : Option (Grid 12) := box5091_12_gram20_run48Rows.map Grid.ofRows
private theorem box5091_12_gram20_run48_eq : (box5091_12_gram20_run40.bind (run row5091Orientation.signs 5 0x40877495978554937483)) = box5091_12_gram20_run48 := by decide +kernel

private theorem box5091_12_gram20_run : box5091_12_gram18_right.bind (run row5091Orientation.signs 53 0x408774959785549374835483984383728072873285324031432142702130321093ba32b7a3874287b28672a5ba75a97597658765a3658365a2657483b5637063b83285326032213096ba42a896b793b753b785a783b632b6b286b876b5768576b3768276a67597657465) = box5091_12_gram20_run48 :=
  run_from_eq row5091Orientation.signs 8 45 0x408774959785549374835483984383728072873285324031432142702130321093ba32b7a3874287b28672a5ba75a97597658765a3658365a2657483b5637063b83285326032213096ba42a896b793b753b785a783b632b6b286b876b5768576b3768276a67597657465 box5091_12_gram20_run0_eq (run_from_eq row5091Orientation.signs 8 37 0x408774959785549374835483984383728072873285324031432142702130321093ba32b7a3874287b28672a5ba75a97597658765a3658365a2657483b5637063b83285326032213096ba42a896b793b753b785a783b632b6b286 box5091_12_gram20_run8_eq (run_from_eq row5091Orientation.signs 8 29 0x408774959785549374835483984383728072873285324031432142702130321093ba32b7a3874287b28672a5ba75a97597658765a3658365a2657483b5637063b83285326032213096ba box5091_12_gram20_run16_eq (run_from_eq row5091Orientation.signs 8 21 0x408774959785549374835483984383728072873285324031432142702130321093ba32b7a3874287b28672a5ba75a97597658765a3658365a265 box5091_12_gram20_run24_eq (run_from_eq row5091Orientation.signs 8 13 0x408774959785549374835483984383728072873285324031432142702130321093ba32b7a3874287b286 box5091_12_gram20_run32_eq (run_from_eq row5091Orientation.signs 8 5 0x4087749597855493748354839843837280728732853240314321 box5091_12_gram20_run40_eq (box5091_12_gram20_run48_eq))))))

def box5091_12_gram20 : Tree 12 := .close 53 0x408774959785549374835483984383728072873285324031432142702130321093ba32b7a3874287b28672a5ba75a97597658765a3658365a2657483b5637063b83285326032213096ba42a896b793b753b785a783b632b6b286b876b5768576b3768276a67597657465
private theorem box5091_12_gram20_checked : box5091_12_gram20.checkToFrom row5091Orientation.signs (fun _ => false) box5091_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box5091_12_gram20_run (by decide +kernel)

def box5091_12_gram18 : Tree 12 := .split 12 0xb832321072a5a253213032102130a265326553b7b576a675 6 7 (125482586072531) box5091_12_gram19 box5091_12_gram20
private theorem box5091_12_gram18_checked : box5091_12_gram18.checkToFrom row5091Orientation.signs (fun _ => false) box5091_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box5091_12_gram18_run box5091_12_gram18_left_eq box5091_12_gram18_right_eq box5091_12_gram19_checked box5091_12_gram20_checked

private def box5091_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram17_right.bind (run row5091Orientation.signs 8 0xa375a365536253b7b57632a5a675a2655362))).map Grid.toRows)
private def box5091_12_gram21_run0 : Option (Grid 12) := box5091_12_gram21_run0Rows.map Grid.ofRows
private theorem box5091_12_gram21_run0_eq : (box5091_12_gram17_right.bind (run row5091Orientation.signs 8 0xa375a365536253b7b57632a5a675a2655362)) = box5091_12_gram21_run0 := by decide +kernel

private def box5091_12_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram21_run0.bind (run row5091Orientation.signs 1 0xa375))).map Grid.toRows)
private def box5091_12_gram21_run8 : Option (Grid 12) := box5091_12_gram21_run8Rows.map Grid.ofRows
private theorem box5091_12_gram21_run8_eq : (box5091_12_gram21_run0.bind (run row5091Orientation.signs 1 0xa375)) = box5091_12_gram21_run8 := by decide +kernel

private theorem box5091_12_gram21_run : box5091_12_gram17_right.bind (run row5091Orientation.signs 9 0xa375a365536253b7b57632a5a675a2655362) = box5091_12_gram21_run8 :=
  run_from_eq row5091Orientation.signs 8 1 0xa375a365536253b7b57632a5a675a2655362 box5091_12_gram21_run0_eq (box5091_12_gram21_run8_eq)

def box5091_12_gram21 : Tree 12 := .close 9 0xa375a365536253b7b57632a5a675a2655362
private theorem box5091_12_gram21_checked : box5091_12_gram21.checkToFrom row5091Orientation.signs (fun _ => false) box5091_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box5091_12_gram21_run (by decide +kernel)

def box5091_12_gram17 : Tree 12 := .split 9 0xa2b3b5a3a38787b6b286b832b876b3768276 5 6 (39805492094032) box5091_12_gram18 box5091_12_gram21
private theorem box5091_12_gram17_checked : box5091_12_gram17.checkToFrom row5091Orientation.signs (fun _ => false) box5091_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box5091_12_gram17_run box5091_12_gram17_left_eq box5091_12_gram17_right_eq box5091_12_gram18_checked box5091_12_gram21_checked

private def box5091_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram16_right.bind (run row5091Orientation.signs 8 0x9254549354839283428382539843837287328532432142702130321093ba53a7a38742873287827687a572a5a9757465a3658365978374837063a2538352853260324031432142702130321093ba53a76487a387428732b6b28687a572a5a9757465a365a265a2b397837063b8326032213093ba42a8a3b793b785a76487a38732b6b8768576b376a2768276a675976574658762))).map Grid.toRows)
private def box5091_12_gram22_run0 : Option (Grid 12) := box5091_12_gram22_run0Rows.map Grid.ofRows
private theorem box5091_12_gram22_run0_eq : (box5091_12_gram16_right.bind (run row5091Orientation.signs 8 0x9254549354839283428382539843837287328532432142702130321093ba53a7a38742873287827687a572a5a9757465a3658365978374837063a2538352853260324031432142702130321093ba53a76487a387428732b6b28687a572a5a9757465a365a265a2b397837063b8326032213093ba42a8a3b793b785a76487a38732b6b8768576b376a2768276a675976574658762)) = box5091_12_gram22_run0 := by decide +kernel

private def box5091_12_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram22_run0.bind (run row5091Orientation.signs 8 0x9254549354839283428382539843837287328532432142702130321093ba53a7a38742873287827687a572a5a9757465a3658365978374837063a2538352853260324031432142702130321093ba53a76487a387428732b6b28687a572a5a9757465a365a265a2b397837063b8326032213093ba42a8a3b793b785a76487a38732b6b876))).map Grid.toRows)
private def box5091_12_gram22_run8 : Option (Grid 12) := box5091_12_gram22_run8Rows.map Grid.ofRows
private theorem box5091_12_gram22_run8_eq : (box5091_12_gram22_run0.bind (run row5091Orientation.signs 8 0x9254549354839283428382539843837287328532432142702130321093ba53a7a38742873287827687a572a5a9757465a3658365978374837063a2538352853260324031432142702130321093ba53a76487a387428732b6b28687a572a5a9757465a365a265a2b397837063b8326032213093ba42a8a3b793b785a76487a38732b6b876)) = box5091_12_gram22_run8 := by decide +kernel

private def box5091_12_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram22_run8.bind (run row5091Orientation.signs 8 0x9254549354839283428382539843837287328532432142702130321093ba53a7a38742873287827687a572a5a9757465a3658365978374837063a2538352853260324031432142702130321093ba53a76487a387428732b6b28687a572a5a9757465a365a265a2b397837063b8326032213093ba))).map Grid.toRows)
private def box5091_12_gram22_run16 : Option (Grid 12) := box5091_12_gram22_run16Rows.map Grid.ofRows
private theorem box5091_12_gram22_run16_eq : (box5091_12_gram22_run8.bind (run row5091Orientation.signs 8 0x9254549354839283428382539843837287328532432142702130321093ba53a7a38742873287827687a572a5a9757465a3658365978374837063a2538352853260324031432142702130321093ba53a76487a387428732b6b28687a572a5a9757465a365a265a2b397837063b8326032213093ba)) = box5091_12_gram22_run16 := by decide +kernel

private def box5091_12_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram22_run16.bind (run row5091Orientation.signs 8 0x9254549354839283428382539843837287328532432142702130321093ba53a7a38742873287827687a572a5a9757465a3658365978374837063a2538352853260324031432142702130321093ba53a76487a387428732b6b28687a572a5a9757465a365))).map Grid.toRows)
private def box5091_12_gram22_run24 : Option (Grid 12) := box5091_12_gram22_run24Rows.map Grid.ofRows
private theorem box5091_12_gram22_run24_eq : (box5091_12_gram22_run16.bind (run row5091Orientation.signs 8 0x9254549354839283428382539843837287328532432142702130321093ba53a7a38742873287827687a572a5a9757465a3658365978374837063a2538352853260324031432142702130321093ba53a76487a387428732b6b28687a572a5a9757465a365)) = box5091_12_gram22_run24 := by decide +kernel

private def box5091_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram22_run24.bind (run row5091Orientation.signs 8 0x9254549354839283428382539843837287328532432142702130321093ba53a7a38742873287827687a572a5a9757465a3658365978374837063a2538352853260324031432142702130321093ba53a76487a387))).map Grid.toRows)
private def box5091_12_gram22_run32 : Option (Grid 12) := box5091_12_gram22_run32Rows.map Grid.ofRows
private theorem box5091_12_gram22_run32_eq : (box5091_12_gram22_run24.bind (run row5091Orientation.signs 8 0x9254549354839283428382539843837287328532432142702130321093ba53a7a38742873287827687a572a5a9757465a3658365978374837063a2538352853260324031432142702130321093ba53a76487a387)) = box5091_12_gram22_run32 := by decide +kernel

private def box5091_12_gram22_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram22_run32.bind (run row5091Orientation.signs 8 0x9254549354839283428382539843837287328532432142702130321093ba53a7a38742873287827687a572a5a9757465a3658365978374837063a2538352853260324031))).map Grid.toRows)
private def box5091_12_gram22_run40 : Option (Grid 12) := box5091_12_gram22_run40Rows.map Grid.ofRows
private theorem box5091_12_gram22_run40_eq : (box5091_12_gram22_run32.bind (run row5091Orientation.signs 8 0x9254549354839283428382539843837287328532432142702130321093ba53a7a38742873287827687a572a5a9757465a3658365978374837063a2538352853260324031)) = box5091_12_gram22_run40 := by decide +kernel

private def box5091_12_gram22_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram22_run40.bind (run row5091Orientation.signs 8 0x9254549354839283428382539843837287328532432142702130321093ba53a7a38742873287827687a572a5a9757465a3658365))).map Grid.toRows)
private def box5091_12_gram22_run48 : Option (Grid 12) := box5091_12_gram22_run48Rows.map Grid.ofRows
private theorem box5091_12_gram22_run48_eq : (box5091_12_gram22_run40.bind (run row5091Orientation.signs 8 0x9254549354839283428382539843837287328532432142702130321093ba53a7a38742873287827687a572a5a9757465a3658365)) = box5091_12_gram22_run48 := by decide +kernel

private def box5091_12_gram22_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram22_run48.bind (run row5091Orientation.signs 8 0x9254549354839283428382539843837287328532432142702130321093ba53a7a3874287))).map Grid.toRows)
private def box5091_12_gram22_run56 : Option (Grid 12) := box5091_12_gram22_run56Rows.map Grid.ofRows
private theorem box5091_12_gram22_run56_eq : (box5091_12_gram22_run48.bind (run row5091Orientation.signs 8 0x9254549354839283428382539843837287328532432142702130321093ba53a7a3874287)) = box5091_12_gram22_run56 := by decide +kernel

private def box5091_12_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram22_run56.bind (run row5091Orientation.signs 8 0x9254549354839283428382539843837287328532))).map Grid.toRows)
private def box5091_12_gram22_run64 : Option (Grid 12) := box5091_12_gram22_run64Rows.map Grid.ofRows
private theorem box5091_12_gram22_run64_eq : (box5091_12_gram22_run56.bind (run row5091Orientation.signs 8 0x9254549354839283428382539843837287328532)) = box5091_12_gram22_run64 := by decide +kernel

private def box5091_12_gram22_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram22_run64.bind (run row5091Orientation.signs 2 0x92545493))).map Grid.toRows)
private def box5091_12_gram22_run72 : Option (Grid 12) := box5091_12_gram22_run72Rows.map Grid.ofRows
private theorem box5091_12_gram22_run72_eq : (box5091_12_gram22_run64.bind (run row5091Orientation.signs 2 0x92545493)) = box5091_12_gram22_run72 := by decide +kernel

private theorem box5091_12_gram22_run : box5091_12_gram16_right.bind (run row5091Orientation.signs 74 0x9254549354839283428382539843837287328532432142702130321093ba53a7a38742873287827687a572a5a9757465a3658365978374837063a2538352853260324031432142702130321093ba53a76487a387428732b6b28687a572a5a9757465a365a265a2b397837063b8326032213093ba42a8a3b793b785a76487a38732b6b8768576b376a2768276a675976574658762) = box5091_12_gram22_run72 :=
  run_from_eq row5091Orientation.signs 8 66 0x9254549354839283428382539843837287328532432142702130321093ba53a7a38742873287827687a572a5a9757465a3658365978374837063a2538352853260324031432142702130321093ba53a76487a387428732b6b28687a572a5a9757465a365a265a2b397837063b8326032213093ba42a8a3b793b785a76487a38732b6b8768576b376a2768276a675976574658762 box5091_12_gram22_run0_eq (run_from_eq row5091Orientation.signs 8 58 0x9254549354839283428382539843837287328532432142702130321093ba53a7a38742873287827687a572a5a9757465a3658365978374837063a2538352853260324031432142702130321093ba53a76487a387428732b6b28687a572a5a9757465a365a265a2b397837063b8326032213093ba42a8a3b793b785a76487a38732b6b876 box5091_12_gram22_run8_eq (run_from_eq row5091Orientation.signs 8 50 0x9254549354839283428382539843837287328532432142702130321093ba53a7a38742873287827687a572a5a9757465a3658365978374837063a2538352853260324031432142702130321093ba53a76487a387428732b6b28687a572a5a9757465a365a265a2b397837063b8326032213093ba box5091_12_gram22_run16_eq (run_from_eq row5091Orientation.signs 8 42 0x9254549354839283428382539843837287328532432142702130321093ba53a7a38742873287827687a572a5a9757465a3658365978374837063a2538352853260324031432142702130321093ba53a76487a387428732b6b28687a572a5a9757465a365 box5091_12_gram22_run24_eq (run_from_eq row5091Orientation.signs 8 34 0x9254549354839283428382539843837287328532432142702130321093ba53a7a38742873287827687a572a5a9757465a3658365978374837063a2538352853260324031432142702130321093ba53a76487a387 box5091_12_gram22_run32_eq (run_from_eq row5091Orientation.signs 8 26 0x9254549354839283428382539843837287328532432142702130321093ba53a7a38742873287827687a572a5a9757465a3658365978374837063a2538352853260324031 box5091_12_gram22_run40_eq (run_from_eq row5091Orientation.signs 8 18 0x9254549354839283428382539843837287328532432142702130321093ba53a7a38742873287827687a572a5a9757465a3658365 box5091_12_gram22_run48_eq (run_from_eq row5091Orientation.signs 8 10 0x9254549354839283428382539843837287328532432142702130321093ba53a7a3874287 box5091_12_gram22_run56_eq (run_from_eq row5091Orientation.signs 8 2 0x9254549354839283428382539843837287328532 box5091_12_gram22_run64_eq (box5091_12_gram22_run72_eq)))))))))

def box5091_12_gram22 : Tree 12 := .close 74 0x9254549354839283428382539843837287328532432142702130321093ba53a7a38742873287827687a572a5a9757465a3658365978374837063a2538352853260324031432142702130321093ba53a76487a387428732b6b28687a572a5a9757465a365a265a2b397837063b8326032213093ba42a8a3b793b785a76487a38732b6b8768576b376a2768276a675976574658762
private theorem box5091_12_gram22_checked : box5091_12_gram22.checkToFrom row5091Orientation.signs (fun _ => false) box5091_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box5091_12_gram22_run (by decide +kernel)

def box5091_12_gram16 : Tree 12 := .split 8 0x4031a4834381a365816276a5a6759365 6 7 (136177575496568) box5091_12_gram17 box5091_12_gram22
private theorem box5091_12_gram16_checked : box5091_12_gram16.checkToFrom row5091Orientation.signs (fun _ => false) box5091_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box5091_12_gram16_run box5091_12_gram16_left_eq box5091_12_gram16_right_eq box5091_12_gram17_checked box5091_12_gram22_checked

private def box5091_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram15_right.bind (run row5091Orientation.signs 8 0xa075a073706350626052603232ba50a7a38787a5a265a073a06285a7a3878576b37676a5a6758765a265))).map Grid.toRows)
private def box5091_12_gram23_run0 : Option (Grid 12) := box5091_12_gram23_run0Rows.map Grid.ofRows
private theorem box5091_12_gram23_run0_eq : (box5091_12_gram15_right.bind (run row5091Orientation.signs 8 0xa075a073706350626052603232ba50a7a38787a5a265a073a06285a7a3878576b37676a5a6758765a265)) = box5091_12_gram23_run0 := by decide +kernel

private def box5091_12_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram23_run0.bind (run row5091Orientation.signs 8 0xa075a073706350626052603232ba50a7a38787a5a265a073a062))).map Grid.toRows)
private def box5091_12_gram23_run8 : Option (Grid 12) := box5091_12_gram23_run8Rows.map Grid.ofRows
private theorem box5091_12_gram23_run8_eq : (box5091_12_gram23_run0.bind (run row5091Orientation.signs 8 0xa075a073706350626052603232ba50a7a38787a5a265a073a062)) = box5091_12_gram23_run8 := by decide +kernel

private def box5091_12_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram23_run8.bind (run row5091Orientation.signs 5 0xa075a073706350626052))).map Grid.toRows)
private def box5091_12_gram23_run16 : Option (Grid 12) := box5091_12_gram23_run16Rows.map Grid.ofRows
private theorem box5091_12_gram23_run16_eq : (box5091_12_gram23_run8.bind (run row5091Orientation.signs 5 0xa075a073706350626052)) = box5091_12_gram23_run16 := by decide +kernel

private theorem box5091_12_gram23_run : box5091_12_gram15_right.bind (run row5091Orientation.signs 21 0xa075a073706350626052603232ba50a7a38787a5a265a073a06285a7a3878576b37676a5a6758765a265) = box5091_12_gram23_run16 :=
  run_from_eq row5091Orientation.signs 8 13 0xa075a073706350626052603232ba50a7a38787a5a265a073a06285a7a3878576b37676a5a6758765a265 box5091_12_gram23_run0_eq (run_from_eq row5091Orientation.signs 8 5 0xa075a073706350626052603232ba50a7a38787a5a265a073a062 box5091_12_gram23_run8_eq (box5091_12_gram23_run16_eq))

def box5091_12_gram23 : Tree 12 := .close 21 0xa075a073706350626052603232ba50a7a38787a5a265a073a06285a7a3878576b37676a5a6758765a265
private theorem box5091_12_gram23_checked : box5091_12_gram23.checkToFrom row5091Orientation.signs (fun _ => false) box5091_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box5091_12_gram23_run (by decide +kernel)

def box5091_12_gram15 : Tree 12 := .split 3 0x706376a5a675 5 6 (53022822703607) box5091_12_gram16 box5091_12_gram23
private theorem box5091_12_gram15_checked : box5091_12_gram15.checkToFrom row5091Orientation.signs (fun _ => false) box5091_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box5091_12_gram15_run box5091_12_gram15_left_eq box5091_12_gram15_right_eq box5091_12_gram16_checked box5091_12_gram23_checked

private def box5091_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_12_gram14_right.bind (run row5091Orientation.signs 4 0x85a7857687a58562))).map Grid.toRows)
private def box5091_12_gram24_run0 : Option (Grid 12) := box5091_12_gram24_run0Rows.map Grid.ofRows
private theorem box5091_12_gram24_run0_eq : (box5091_12_gram14_right.bind (run row5091Orientation.signs 4 0x85a7857687a58562)) = box5091_12_gram24_run0 := by decide +kernel

private theorem box5091_12_gram24_run : box5091_12_gram14_right.bind (run row5091Orientation.signs 4 0x85a7857687a58562) = box5091_12_gram24_run0 :=
  box5091_12_gram24_run0_eq

def box5091_12_gram24 : Tree 12 := .close 4 0x85a7857687a58562
private theorem box5091_12_gram24_checked : box5091_12_gram24.checkToFrom row5091Orientation.signs (fun _ => false) box5091_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box5091_12_gram24_run (by decide +kernel)

def box5091_12_gram14 : Tree 12 := .split 15 0x3210213032612130321060322130321085a7827676a58762326121303210 5 6 (79457483922756) box5091_12_gram15 box5091_12_gram24
private theorem box5091_12_gram14_checked : box5091_12_gram14.checkToFrom row5091Orientation.signs (fun _ => false) box5091_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box5091_12_gram14_run box5091_12_gram14_left_eq box5091_12_gram14_right_eq box5091_12_gram15_checked box5091_12_gram24_checked

def box5091_12_gram0 : Tree 12 := .split 12 0x326140312130321074835163657243813261213051203210 6 7 (114787596648495) box5091_12_gram1 box5091_12_gram14
private theorem box5091_12_gram0_checked : box5091_12_gram0.checkToFrom row5091Orientation.signs (fun _ => false) box5091_12_start = true :=
  Tree.checkToFrom_split_eq box5091_12_gram0_run box5091_12_gram0_left_eq box5091_12_gram0_right_eq box5091_12_gram1_checked box5091_12_gram14_checked

def box5091_12 : CoherenceTree 12 := .box box5091_12_gram0

theorem box5091_12_checked : box5091_12.withAngles row5091Pattern row5091Orientation.signs row5091Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5091Pattern) (s := row5091Orientation.signs) (cuts := row5091Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box5091_12_gram0)
    box5091_12_start_eq box5091_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
