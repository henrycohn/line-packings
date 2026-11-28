module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5382Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5382Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5382 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5382_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5382Pattern row5382Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box5382_2_start : Option (Grid 12) := box5382_2_startRows.map Grid.ofRows
private theorem box5382_2_start_eq : (some (angleStart row5382Pattern row5382Cuts (204526754952379, 204896190859312))) = box5382_2_start := by decide +kernel

private def box5382_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_2_start.bind (run row5382Orientation.signs 8 0x65723261213076206032321021303210b073326121303210b387b2a5a2955163213051203210))).map Grid.toRows)
private def box5382_2_gram0_run0 : Option (Grid 12) := box5382_2_gram0_run0Rows.map Grid.ofRows
private theorem box5382_2_gram0_run0_eq : (box5382_2_start.bind (run row5382Orientation.signs 8 0x65723261213076206032321021303210b073326121303210b387b2a5a2955163213051203210)) = box5382_2_gram0_run0 := by decide +kernel

private def box5382_2_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_2_gram0_run0.bind (run row5382Orientation.signs 8 0x65723261213076206032321021303210b07332612130))).map Grid.toRows)
private def box5382_2_gram0_run8 : Option (Grid 12) := box5382_2_gram0_run8Rows.map Grid.ofRows
private theorem box5382_2_gram0_run8_eq : (box5382_2_gram0_run0.bind (run row5382Orientation.signs 8 0x65723261213076206032321021303210b07332612130)) = box5382_2_gram0_run8 := by decide +kernel

private def box5382_2_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_2_gram0_run8.bind (run row5382Orientation.signs 3 0x657232612130))).map Grid.toRows)
private def box5382_2_gram0_run16 : Option (Grid 12) := box5382_2_gram0_run16Rows.map Grid.ofRows
private theorem box5382_2_gram0_run16_eq : (box5382_2_gram0_run8.bind (run row5382Orientation.signs 3 0x657232612130)) = box5382_2_gram0_run16 := by decide +kernel

private theorem box5382_2_gram0_run : box5382_2_start.bind (run row5382Orientation.signs 19 0x65723261213076206032321021303210b073326121303210b387b2a5a2955163213051203210) = box5382_2_gram0_run16 :=
  run_from_eq row5382Orientation.signs 8 11 0x65723261213076206032321021303210b073326121303210b387b2a5a2955163213051203210 box5382_2_gram0_run0_eq (run_from_eq row5382Orientation.signs 8 3 0x65723261213076206032321021303210b07332612130 box5382_2_gram0_run8_eq (box5382_2_gram0_run16_eq))

private def box5382_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_2_gram0_run16 0 0 5 6 (103942370881879) false).map Grid.toRows)
private def box5382_2_gram0_left : Option (Grid 12) := box5382_2_gram0_leftRows.map Grid.ofRows
private theorem box5382_2_gram0_left_eq : splitChild? row5382Orientation.signs box5382_2_gram0_run16 0 0 5 6 (103942370881879) false = box5382_2_gram0_left := by decide +kernel

private def box5382_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_2_gram0_run16 0 0 5 6 (103942370881879) true).map Grid.toRows)
private def box5382_2_gram0_right : Option (Grid 12) := box5382_2_gram0_rightRows.map Grid.ofRows
private theorem box5382_2_gram0_right_eq : splitChild? row5382Orientation.signs box5382_2_gram0_run16 0 0 5 6 (103942370881879) true = box5382_2_gram0_right := by decide +kernel

private def box5382_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_2_gram0_left.bind (run row5382Orientation.signs 8 0x3210936260322130321076b5326121303210))).map Grid.toRows)
private def box5382_2_gram1_run0 : Option (Grid 12) := box5382_2_gram1_run0Rows.map Grid.ofRows
private theorem box5382_2_gram1_run0_eq : (box5382_2_gram0_left.bind (run row5382Orientation.signs 8 0x3210936260322130321076b5326121303210)) = box5382_2_gram1_run0 := by decide +kernel

private def box5382_2_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_2_gram1_run0.bind (run row5382Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5382_2_gram1_run8 : Option (Grid 12) := box5382_2_gram1_run8Rows.map Grid.ofRows
private theorem box5382_2_gram1_run8_eq : (box5382_2_gram1_run0.bind (run row5382Orientation.signs 1 0x3210)) = box5382_2_gram1_run8 := by decide +kernel

private theorem box5382_2_gram1_run : box5382_2_gram0_left.bind (run row5382Orientation.signs 9 0x3210936260322130321076b5326121303210) = box5382_2_gram1_run8 :=
  run_from_eq row5382Orientation.signs 8 1 0x3210936260322130321076b5326121303210 box5382_2_gram1_run0_eq (box5382_2_gram1_run8_eq)

private def box5382_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_2_gram1_run8 0 0 6 7 (117807964049150) false).map Grid.toRows)
private def box5382_2_gram1_left : Option (Grid 12) := box5382_2_gram1_leftRows.map Grid.ofRows
private theorem box5382_2_gram1_left_eq : splitChild? row5382Orientation.signs box5382_2_gram1_run8 0 0 6 7 (117807964049150) false = box5382_2_gram1_left := by decide +kernel

private def box5382_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_2_gram1_run8 0 0 6 7 (117807964049150) true).map Grid.toRows)
private def box5382_2_gram1_right : Option (Grid 12) := box5382_2_gram1_rightRows.map Grid.ofRows
private theorem box5382_2_gram1_right_eq : splitChild? row5382Orientation.signs box5382_2_gram1_run8 0 0 6 7 (117807964049150) true = box5382_2_gram1_right := by decide +kernel

private theorem box5382_2_gram2_run : box5382_2_gram1_left.bind (run row5382Orientation.signs 0 0x0) = box5382_2_gram1_left :=
  run_from_zero row5382Orientation.signs 0 box5382_2_gram1_left

private def box5382_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_2_gram1_left 0 0 5 6 (59847950402882) false).map Grid.toRows)
private def box5382_2_gram2_left : Option (Grid 12) := box5382_2_gram2_leftRows.map Grid.ofRows
private theorem box5382_2_gram2_left_eq : splitChild? row5382Orientation.signs box5382_2_gram1_left 0 0 5 6 (59847950402882) false = box5382_2_gram2_left := by decide +kernel

private def box5382_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_2_gram1_left 0 0 5 6 (59847950402882) true).map Grid.toRows)
private def box5382_2_gram2_right : Option (Grid 12) := box5382_2_gram2_rightRows.map Grid.ofRows
private theorem box5382_2_gram2_right_eq : splitChild? row5382Orientation.signs box5382_2_gram1_left 0 0 5 6 (59847950402882) true = box5382_2_gram2_right := by decide +kernel

private def box5382_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_2_gram2_left.bind (run row5382Orientation.signs 3 0xa2b5b265b675))).map Grid.toRows)
private def box5382_2_gram3_run0 : Option (Grid 12) := box5382_2_gram3_run0Rows.map Grid.ofRows
private theorem box5382_2_gram3_run0_eq : (box5382_2_gram2_left.bind (run row5382Orientation.signs 3 0xa2b5b265b675)) = box5382_2_gram3_run0 := by decide +kernel

private theorem box5382_2_gram3_run : box5382_2_gram2_left.bind (run row5382Orientation.signs 3 0xa2b5b265b675) = box5382_2_gram3_run0 :=
  box5382_2_gram3_run0_eq

private def box5382_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_2_gram3_run0 0 0 6 7 (81583047040953) false).map Grid.toRows)
private def box5382_2_gram3_left : Option (Grid 12) := box5382_2_gram3_leftRows.map Grid.ofRows
private theorem box5382_2_gram3_left_eq : splitChild? row5382Orientation.signs box5382_2_gram3_run0 0 0 6 7 (81583047040953) false = box5382_2_gram3_left := by decide +kernel

private def box5382_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_2_gram3_run0 0 0 6 7 (81583047040953) true).map Grid.toRows)
private def box5382_2_gram3_right : Option (Grid 12) := box5382_2_gram3_rightRows.map Grid.ofRows
private theorem box5382_2_gram3_right_eq : splitChild? row5382Orientation.signs box5382_2_gram3_run0 0 0 6 7 (81583047040953) true = box5382_2_gram3_right := by decide +kernel

private def box5382_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_2_gram3_left.bind (run row5382Orientation.signs 2 0x20636072))).map Grid.toRows)
private def box5382_2_gram4_run0 : Option (Grid 12) := box5382_2_gram4_run0Rows.map Grid.ofRows
private theorem box5382_2_gram4_run0_eq : (box5382_2_gram3_left.bind (run row5382Orientation.signs 2 0x20636072)) = box5382_2_gram4_run0 := by decide +kernel

private theorem box5382_2_gram4_run : box5382_2_gram3_left.bind (run row5382Orientation.signs 2 0x20636072) = box5382_2_gram4_run0 :=
  box5382_2_gram4_run0_eq

def box5382_2_gram4 : Tree 12 := .close 2 0x20636072
private theorem box5382_2_gram4_checked : box5382_2_gram4.checkToFrom row5382Orientation.signs (fun _ => false) box5382_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box5382_2_gram4_run (by decide +kernel)

private def box5382_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_2_gram3_right.bind (run row5382Orientation.signs 8 0x32103297937697a293622130a2759763726332606072))).map Grid.toRows)
private def box5382_2_gram5_run0 : Option (Grid 12) := box5382_2_gram5_run0Rows.map Grid.ofRows
private theorem box5382_2_gram5_run0_eq : (box5382_2_gram3_right.bind (run row5382Orientation.signs 8 0x32103297937697a293622130a2759763726332606072)) = box5382_2_gram5_run0 := by decide +kernel

private def box5382_2_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_2_gram5_run0.bind (run row5382Orientation.signs 3 0x321032979376))).map Grid.toRows)
private def box5382_2_gram5_run8 : Option (Grid 12) := box5382_2_gram5_run8Rows.map Grid.ofRows
private theorem box5382_2_gram5_run8_eq : (box5382_2_gram5_run0.bind (run row5382Orientation.signs 3 0x321032979376)) = box5382_2_gram5_run8 := by decide +kernel

private theorem box5382_2_gram5_run : box5382_2_gram3_right.bind (run row5382Orientation.signs 11 0x32103297937697a293622130a2759763726332606072) = box5382_2_gram5_run8 :=
  run_from_eq row5382Orientation.signs 8 3 0x32103297937697a293622130a2759763726332606072 box5382_2_gram5_run0_eq (box5382_2_gram5_run8_eq)

def box5382_2_gram5 : Tree 12 := .close 11 0x32103297937697a293622130a2759763726332606072
private theorem box5382_2_gram5_checked : box5382_2_gram5.checkToFrom row5382Orientation.signs (fun _ => false) box5382_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box5382_2_gram5_run (by decide +kernel)

def box5382_2_gram3 : Tree 12 := .split 3 0xa2b5b265b675 6 7 (81583047040953) box5382_2_gram4 box5382_2_gram5
private theorem box5382_2_gram3_checked : box5382_2_gram3.checkToFrom row5382Orientation.signs (fun _ => false) box5382_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box5382_2_gram3_run box5382_2_gram3_left_eq box5382_2_gram3_right_eq box5382_2_gram4_checked box5382_2_gram5_checked

private def box5382_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_2_gram2_right.bind (run row5382Orientation.signs 8 0xb031b370b130b120b0755062b052506360535062))).map Grid.toRows)
private def box5382_2_gram6_run0 : Option (Grid 12) := box5382_2_gram6_run0Rows.map Grid.ofRows
private theorem box5382_2_gram6_run0_eq : (box5382_2_gram2_right.bind (run row5382Orientation.signs 8 0xb031b370b130b120b0755062b052506360535062)) = box5382_2_gram6_run0 := by decide +kernel

private def box5382_2_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_2_gram6_run0.bind (run row5382Orientation.signs 2 0xb031b370))).map Grid.toRows)
private def box5382_2_gram6_run8 : Option (Grid 12) := box5382_2_gram6_run8Rows.map Grid.ofRows
private theorem box5382_2_gram6_run8_eq : (box5382_2_gram6_run0.bind (run row5382Orientation.signs 2 0xb031b370)) = box5382_2_gram6_run8 := by decide +kernel

private theorem box5382_2_gram6_run : box5382_2_gram2_right.bind (run row5382Orientation.signs 10 0xb031b370b130b120b0755062b052506360535062) = box5382_2_gram6_run8 :=
  run_from_eq row5382Orientation.signs 8 2 0xb031b370b130b120b0755062b052506360535062 box5382_2_gram6_run0_eq (box5382_2_gram6_run8_eq)

def box5382_2_gram6 : Tree 12 := .close 10 0xb031b370b130b120b0755062b052506360535062
private theorem box5382_2_gram6_checked : box5382_2_gram6.checkToFrom row5382Orientation.signs (fun _ => false) box5382_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box5382_2_gram6_run (by decide +kernel)

def box5382_2_gram2 : Tree 12 := .split 0 0x0 5 6 (59847950402882) box5382_2_gram3 box5382_2_gram6
private theorem box5382_2_gram2_checked : box5382_2_gram2.checkToFrom row5382Orientation.signs (fun _ => false) box5382_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box5382_2_gram2_run box5382_2_gram2_left_eq box5382_2_gram2_right_eq box5382_2_gram3_checked box5382_2_gram6_checked

private def box5382_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_2_gram1_right.bind (run row5382Orientation.signs 8 0x32977296937697a5953295a7937697a595a79763))).map Grid.toRows)
private def box5382_2_gram7_run0 : Option (Grid 12) := box5382_2_gram7_run0Rows.map Grid.ofRows
private theorem box5382_2_gram7_run0_eq : (box5382_2_gram1_right.bind (run row5382Orientation.signs 8 0x32977296937697a5953295a7937697a595a79763)) = box5382_2_gram7_run0 := by decide +kernel

private def box5382_2_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_2_gram7_run0.bind (run row5382Orientation.signs 2 0x32977296))).map Grid.toRows)
private def box5382_2_gram7_run8 : Option (Grid 12) := box5382_2_gram7_run8Rows.map Grid.ofRows
private theorem box5382_2_gram7_run8_eq : (box5382_2_gram7_run0.bind (run row5382Orientation.signs 2 0x32977296)) = box5382_2_gram7_run8 := by decide +kernel

private theorem box5382_2_gram7_run : box5382_2_gram1_right.bind (run row5382Orientation.signs 10 0x32977296937697a5953295a7937697a595a79763) = box5382_2_gram7_run8 :=
  run_from_eq row5382Orientation.signs 8 2 0x32977296937697a5953295a7937697a595a79763 box5382_2_gram7_run0_eq (box5382_2_gram7_run8_eq)

def box5382_2_gram7 : Tree 12 := .close 10 0x32977296937697a5953295a7937697a595a79763
private theorem box5382_2_gram7_checked : box5382_2_gram7.checkToFrom row5382Orientation.signs (fun _ => false) box5382_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box5382_2_gram7_run (by decide +kernel)

def box5382_2_gram1 : Tree 12 := .split 9 0x3210936260322130321076b5326121303210 6 7 (117807964049150) box5382_2_gram2 box5382_2_gram7
private theorem box5382_2_gram1_checked : box5382_2_gram1.checkToFrom row5382Orientation.signs (fun _ => false) box5382_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box5382_2_gram1_run box5382_2_gram1_left_eq box5382_2_gram1_right_eq box5382_2_gram2_checked box5382_2_gram7_checked

private def box5382_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_2_gram0_right.bind (run row5382Orientation.signs 8 0x10a5a175a075a17371535062a0526032326151303210a3b765a776b5a295956351625062b65260522130))).map Grid.toRows)
private def box5382_2_gram8_run0 : Option (Grid 12) := box5382_2_gram8_run0Rows.map Grid.ofRows
private theorem box5382_2_gram8_run0_eq : (box5382_2_gram0_right.bind (run row5382Orientation.signs 8 0x10a5a175a075a17371535062a0526032326151303210a3b765a776b5a295956351625062b65260522130)) = box5382_2_gram8_run0 := by decide +kernel

private def box5382_2_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_2_gram8_run0.bind (run row5382Orientation.signs 8 0x10a5a175a075a17371535062a0526032326151303210a3b765a7))).map Grid.toRows)
private def box5382_2_gram8_run8 : Option (Grid 12) := box5382_2_gram8_run8Rows.map Grid.ofRows
private theorem box5382_2_gram8_run8_eq : (box5382_2_gram8_run0.bind (run row5382Orientation.signs 8 0x10a5a175a075a17371535062a0526032326151303210a3b765a7)) = box5382_2_gram8_run8 := by decide +kernel

private def box5382_2_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_2_gram8_run8.bind (run row5382Orientation.signs 5 0x10a5a175a075a1737153))).map Grid.toRows)
private def box5382_2_gram8_run16 : Option (Grid 12) := box5382_2_gram8_run16Rows.map Grid.ofRows
private theorem box5382_2_gram8_run16_eq : (box5382_2_gram8_run8.bind (run row5382Orientation.signs 5 0x10a5a175a075a1737153)) = box5382_2_gram8_run16 := by decide +kernel

private theorem box5382_2_gram8_run : box5382_2_gram0_right.bind (run row5382Orientation.signs 21 0x10a5a175a075a17371535062a0526032326151303210a3b765a776b5a295956351625062b65260522130) = box5382_2_gram8_run16 :=
  run_from_eq row5382Orientation.signs 8 13 0x10a5a175a075a17371535062a0526032326151303210a3b765a776b5a295956351625062b65260522130 box5382_2_gram8_run0_eq (run_from_eq row5382Orientation.signs 8 5 0x10a5a175a075a17371535062a0526032326151303210a3b765a7 box5382_2_gram8_run8_eq (box5382_2_gram8_run16_eq))

def box5382_2_gram8 : Tree 12 := .close 21 0x10a5a175a075a17371535062a0526032326151303210a3b765a776b5a295956351625062b65260522130
private theorem box5382_2_gram8_checked : box5382_2_gram8.checkToFrom row5382Orientation.signs (fun _ => false) box5382_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box5382_2_gram8_run (by decide +kernel)

def box5382_2_gram0 : Tree 12 := .split 19 0x65723261213076206032321021303210b073326121303210b387b2a5a2955163213051203210 5 6 (103942370881879) box5382_2_gram1 box5382_2_gram8
private theorem box5382_2_gram0_checked : box5382_2_gram0.checkToFrom row5382Orientation.signs (fun _ => false) box5382_2_start = true :=
  Tree.checkToFrom_split_eq box5382_2_gram0_run box5382_2_gram0_left_eq box5382_2_gram0_right_eq box5382_2_gram1_checked box5382_2_gram8_checked

def box5382_2 : CoherenceTree 12 := .box box5382_2_gram0

theorem box5382_2_checked : box5382_2.withAngles row5382Pattern row5382Orientation.signs row5382Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5382Pattern) (s := row5382Orientation.signs) (cuts := row5382Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box5382_2_gram0)
    box5382_2_start_eq box5382_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
