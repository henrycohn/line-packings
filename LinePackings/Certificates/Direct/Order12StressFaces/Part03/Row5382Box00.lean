module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5382Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5382Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5382 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5382_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5382Pattern row5382Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box5382_0_start : Option (Grid 12) := box5382_0_startRows.map Grid.ofRows
private theorem box5382_0_start_eq : (some (angleStart row5382Pattern row5382Cuts (203787883138514, 204157319045446))) = box5382_0_start := by decide +kernel

private def box5382_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_0_start.bind (run row5382Orientation.signs 8 0x657232612130762032106032326121303210326121303210326121303210a295516332612130))).map Grid.toRows)
private def box5382_0_gram0_run0 : Option (Grid 12) := box5382_0_gram0_run0Rows.map Grid.ofRows
private theorem box5382_0_gram0_run0_eq : (box5382_0_start.bind (run row5382Orientation.signs 8 0x657232612130762032106032326121303210326121303210326121303210a295516332612130)) = box5382_0_gram0_run0 := by decide +kernel

private def box5382_0_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_0_gram0_run0.bind (run row5382Orientation.signs 8 0x65723261213076203210603232612130321032612130))).map Grid.toRows)
private def box5382_0_gram0_run8 : Option (Grid 12) := box5382_0_gram0_run8Rows.map Grid.ofRows
private theorem box5382_0_gram0_run8_eq : (box5382_0_gram0_run0.bind (run row5382Orientation.signs 8 0x65723261213076203210603232612130321032612130)) = box5382_0_gram0_run8 := by decide +kernel

private def box5382_0_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_0_gram0_run8.bind (run row5382Orientation.signs 3 0x657232612130))).map Grid.toRows)
private def box5382_0_gram0_run16 : Option (Grid 12) := box5382_0_gram0_run16Rows.map Grid.ofRows
private theorem box5382_0_gram0_run16_eq : (box5382_0_gram0_run8.bind (run row5382Orientation.signs 3 0x657232612130)) = box5382_0_gram0_run16 := by decide +kernel

private theorem box5382_0_gram0_run : box5382_0_start.bind (run row5382Orientation.signs 19 0x657232612130762032106032326121303210326121303210326121303210a295516332612130) = box5382_0_gram0_run16 :=
  run_from_eq row5382Orientation.signs 8 11 0x657232612130762032106032326121303210326121303210326121303210a295516332612130 box5382_0_gram0_run0_eq (run_from_eq row5382Orientation.signs 8 3 0x65723261213076203210603232612130321032612130 box5382_0_gram0_run8_eq (box5382_0_gram0_run16_eq))

private def box5382_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_0_gram0_run16 0 0 5 6 (100731734555483) false).map Grid.toRows)
private def box5382_0_gram0_left : Option (Grid 12) := box5382_0_gram0_leftRows.map Grid.ofRows
private theorem box5382_0_gram0_left_eq : splitChild? row5382Orientation.signs box5382_0_gram0_run16 0 0 5 6 (100731734555483) false = box5382_0_gram0_left := by decide +kernel

private def box5382_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_0_gram0_run16 0 0 5 6 (100731734555483) true).map Grid.toRows)
private def box5382_0_gram0_right : Option (Grid 12) := box5382_0_gram0_rightRows.map Grid.ofRows
private theorem box5382_0_gram0_right_eq : splitChild? row5382Orientation.signs box5382_0_gram0_run16 0 0 5 6 (100731734555483) true = box5382_0_gram0_right := by decide +kernel

private def box5382_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_0_gram0_left.bind (run row5382Orientation.signs 8 0xa3b760323210b38776b5936221303210))).map Grid.toRows)
private def box5382_0_gram1_run0 : Option (Grid 12) := box5382_0_gram1_run0Rows.map Grid.ofRows
private theorem box5382_0_gram1_run0_eq : (box5382_0_gram0_left.bind (run row5382Orientation.signs 8 0xa3b760323210b38776b5936221303210)) = box5382_0_gram1_run0 := by decide +kernel

private theorem box5382_0_gram1_run : box5382_0_gram0_left.bind (run row5382Orientation.signs 8 0xa3b760323210b38776b5936221303210) = box5382_0_gram1_run0 :=
  box5382_0_gram1_run0_eq

private def box5382_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_0_gram1_run0 0 0 6 7 (122067601350596) false).map Grid.toRows)
private def box5382_0_gram1_left : Option (Grid 12) := box5382_0_gram1_leftRows.map Grid.ofRows
private theorem box5382_0_gram1_left_eq : splitChild? row5382Orientation.signs box5382_0_gram1_run0 0 0 6 7 (122067601350596) false = box5382_0_gram1_left := by decide +kernel

private def box5382_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_0_gram1_run0 0 0 6 7 (122067601350596) true).map Grid.toRows)
private def box5382_0_gram1_right : Option (Grid 12) := box5382_0_gram1_rightRows.map Grid.ofRows
private theorem box5382_0_gram1_right_eq : splitChild? row5382Orientation.signs box5382_0_gram1_run0 0 0 6 7 (122067601350596) true = box5382_0_gram1_right := by decide +kernel

private theorem box5382_0_gram2_run : box5382_0_gram1_left.bind (run row5382Orientation.signs 0 0x0) = box5382_0_gram1_left :=
  run_from_zero row5382Orientation.signs 0 box5382_0_gram1_left

private def box5382_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_0_gram1_left 0 0 5 6 (57170806314696) false).map Grid.toRows)
private def box5382_0_gram2_left : Option (Grid 12) := box5382_0_gram2_leftRows.map Grid.ofRows
private theorem box5382_0_gram2_left_eq : splitChild? row5382Orientation.signs box5382_0_gram1_left 0 0 5 6 (57170806314696) false = box5382_0_gram2_left := by decide +kernel

private def box5382_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_0_gram1_left 0 0 5 6 (57170806314696) true).map Grid.toRows)
private def box5382_0_gram2_right : Option (Grid 12) := box5382_0_gram2_rightRows.map Grid.ofRows
private theorem box5382_0_gram2_right_eq : splitChild? row5382Orientation.signs box5382_0_gram1_left 0 0 5 6 (57170806314696) true = box5382_0_gram2_right := by decide +kernel

private def box5382_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_0_gram2_left.bind (run row5382Orientation.signs 2 0xb265b675))).map Grid.toRows)
private def box5382_0_gram3_run0 : Option (Grid 12) := box5382_0_gram3_run0Rows.map Grid.ofRows
private theorem box5382_0_gram3_run0_eq : (box5382_0_gram2_left.bind (run row5382Orientation.signs 2 0xb265b675)) = box5382_0_gram3_run0 := by decide +kernel

private theorem box5382_0_gram3_run : box5382_0_gram2_left.bind (run row5382Orientation.signs 2 0xb265b675) = box5382_0_gram3_run0 :=
  box5382_0_gram3_run0_eq

private def box5382_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_0_gram3_run0 0 0 6 7 (86877778234039) false).map Grid.toRows)
private def box5382_0_gram3_left : Option (Grid 12) := box5382_0_gram3_leftRows.map Grid.ofRows
private theorem box5382_0_gram3_left_eq : splitChild? row5382Orientation.signs box5382_0_gram3_run0 0 0 6 7 (86877778234039) false = box5382_0_gram3_left := by decide +kernel

private def box5382_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_0_gram3_run0 0 0 6 7 (86877778234039) true).map Grid.toRows)
private def box5382_0_gram3_right : Option (Grid 12) := box5382_0_gram3_rightRows.map Grid.ofRows
private theorem box5382_0_gram3_right_eq : splitChild? row5382Orientation.signs box5382_0_gram3_run0 0 0 6 7 (86877778234039) true = box5382_0_gram3_right := by decide +kernel

private def box5382_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_0_gram3_left.bind (run row5382Orientation.signs 2 0x20636072))).map Grid.toRows)
private def box5382_0_gram4_run0 : Option (Grid 12) := box5382_0_gram4_run0Rows.map Grid.ofRows
private theorem box5382_0_gram4_run0_eq : (box5382_0_gram3_left.bind (run row5382Orientation.signs 2 0x20636072)) = box5382_0_gram4_run0 := by decide +kernel

private theorem box5382_0_gram4_run : box5382_0_gram3_left.bind (run row5382Orientation.signs 2 0x20636072) = box5382_0_gram4_run0 :=
  box5382_0_gram4_run0_eq

def box5382_0_gram4 : Tree 12 := .close 2 0x20636072
private theorem box5382_0_gram4_checked : box5382_0_gram4.checkToFrom row5382Orientation.signs (fun _ => false) box5382_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box5382_0_gram4_run (by decide +kernel)

private def box5382_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_0_gram3_right.bind (run row5382Orientation.signs 8 0x7632326072a9a2b5b27597637263607293626032326070636072))).map Grid.toRows)
private def box5382_0_gram5_run0 : Option (Grid 12) := box5382_0_gram5_run0Rows.map Grid.ofRows
private theorem box5382_0_gram5_run0_eq : (box5382_0_gram3_right.bind (run row5382Orientation.signs 8 0x7632326072a9a2b5b27597637263607293626032326070636072)) = box5382_0_gram5_run0 := by decide +kernel

private def box5382_0_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_0_gram5_run0.bind (run row5382Orientation.signs 5 0x7632326072a9a2b5b275))).map Grid.toRows)
private def box5382_0_gram5_run8 : Option (Grid 12) := box5382_0_gram5_run8Rows.map Grid.ofRows
private theorem box5382_0_gram5_run8_eq : (box5382_0_gram5_run0.bind (run row5382Orientation.signs 5 0x7632326072a9a2b5b275)) = box5382_0_gram5_run8 := by decide +kernel

private theorem box5382_0_gram5_run : box5382_0_gram3_right.bind (run row5382Orientation.signs 13 0x7632326072a9a2b5b27597637263607293626032326070636072) = box5382_0_gram5_run8 :=
  run_from_eq row5382Orientation.signs 8 5 0x7632326072a9a2b5b27597637263607293626032326070636072 box5382_0_gram5_run0_eq (box5382_0_gram5_run8_eq)

def box5382_0_gram5 : Tree 12 := .close 13 0x7632326072a9a2b5b27597637263607293626032326070636072
private theorem box5382_0_gram5_checked : box5382_0_gram5.checkToFrom row5382Orientation.signs (fun _ => false) box5382_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box5382_0_gram5_run (by decide +kernel)

def box5382_0_gram3 : Tree 12 := .split 2 0xb265b675 6 7 (86877778234039) box5382_0_gram4 box5382_0_gram5
private theorem box5382_0_gram3_checked : box5382_0_gram3.checkToFrom row5382Orientation.signs (fun _ => false) box5382_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box5382_0_gram3_run box5382_0_gram3_left_eq box5382_0_gram3_right_eq box5382_0_gram4_checked box5382_0_gram5_checked

private def box5382_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_0_gram2_right.bind (run row5382Orientation.signs 5 0x53626532326060535062))).map Grid.toRows)
private def box5382_0_gram6_run0 : Option (Grid 12) := box5382_0_gram6_run0Rows.map Grid.ofRows
private theorem box5382_0_gram6_run0_eq : (box5382_0_gram2_right.bind (run row5382Orientation.signs 5 0x53626532326060535062)) = box5382_0_gram6_run0 := by decide +kernel

private theorem box5382_0_gram6_run : box5382_0_gram2_right.bind (run row5382Orientation.signs 5 0x53626532326060535062) = box5382_0_gram6_run0 :=
  box5382_0_gram6_run0_eq

def box5382_0_gram6 : Tree 12 := .close 5 0x53626532326060535062
private theorem box5382_0_gram6_checked : box5382_0_gram6.checkToFrom row5382Orientation.signs (fun _ => false) box5382_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box5382_0_gram6_run (by decide +kernel)

def box5382_0_gram2 : Tree 12 := .split 0 0x0 5 6 (57170806314696) box5382_0_gram3 box5382_0_gram6
private theorem box5382_0_gram2_checked : box5382_0_gram2.checkToFrom row5382Orientation.signs (fun _ => false) box5382_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box5382_0_gram2_run box5382_0_gram2_left_eq box5382_0_gram2_right_eq box5382_0_gram3_checked box5382_0_gram6_checked

private def box5382_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_0_gram1_right.bind (run row5382Orientation.signs 8 0x9352953295a73296937676b597a595a765a7a6739763))).map Grid.toRows)
private def box5382_0_gram7_run0 : Option (Grid 12) := box5382_0_gram7_run0Rows.map Grid.ofRows
private theorem box5382_0_gram7_run0_eq : (box5382_0_gram1_right.bind (run row5382Orientation.signs 8 0x9352953295a73296937676b597a595a765a7a6739763)) = box5382_0_gram7_run0 := by decide +kernel

private def box5382_0_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_0_gram7_run0.bind (run row5382Orientation.signs 3 0x9352953295a7))).map Grid.toRows)
private def box5382_0_gram7_run8 : Option (Grid 12) := box5382_0_gram7_run8Rows.map Grid.ofRows
private theorem box5382_0_gram7_run8_eq : (box5382_0_gram7_run0.bind (run row5382Orientation.signs 3 0x9352953295a7)) = box5382_0_gram7_run8 := by decide +kernel

private theorem box5382_0_gram7_run : box5382_0_gram1_right.bind (run row5382Orientation.signs 11 0x9352953295a73296937676b597a595a765a7a6739763) = box5382_0_gram7_run8 :=
  run_from_eq row5382Orientation.signs 8 3 0x9352953295a73296937676b597a595a765a7a6739763 box5382_0_gram7_run0_eq (box5382_0_gram7_run8_eq)

def box5382_0_gram7 : Tree 12 := .close 11 0x9352953295a73296937676b597a595a765a7a6739763
private theorem box5382_0_gram7_checked : box5382_0_gram7.checkToFrom row5382Orientation.signs (fun _ => false) box5382_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box5382_0_gram7_run (by decide +kernel)

def box5382_0_gram1 : Tree 12 := .split 8 0xa3b760323210b38776b5936221303210 6 7 (122067601350596) box5382_0_gram2 box5382_0_gram7
private theorem box5382_0_gram1_checked : box5382_0_gram1.checkToFrom row5382Orientation.signs (fun _ => false) box5382_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box5382_0_gram1_run box5382_0_gram1_left_eq box5382_0_gram1_right_eq box5382_0_gram2_checked box5382_0_gram7_checked

private def box5382_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_0_gram0_right.bind (run row5382Orientation.signs 7 0x7132321021737153516221303210))).map Grid.toRows)
private def box5382_0_gram8_run0 : Option (Grid 12) := box5382_0_gram8_run0Rows.map Grid.ofRows
private theorem box5382_0_gram8_run0_eq : (box5382_0_gram0_right.bind (run row5382Orientation.signs 7 0x7132321021737153516221303210)) = box5382_0_gram8_run0 := by decide +kernel

private theorem box5382_0_gram8_run : box5382_0_gram0_right.bind (run row5382Orientation.signs 7 0x7132321021737153516221303210) = box5382_0_gram8_run0 :=
  box5382_0_gram8_run0_eq

def box5382_0_gram8 : Tree 12 := .close 7 0x7132321021737153516221303210
private theorem box5382_0_gram8_checked : box5382_0_gram8.checkToFrom row5382Orientation.signs (fun _ => false) box5382_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box5382_0_gram8_run (by decide +kernel)

def box5382_0_gram0 : Tree 12 := .split 19 0x657232612130762032106032326121303210326121303210326121303210a295516332612130 5 6 (100731734555483) box5382_0_gram1 box5382_0_gram8
private theorem box5382_0_gram0_checked : box5382_0_gram0.checkToFrom row5382Orientation.signs (fun _ => false) box5382_0_start = true :=
  Tree.checkToFrom_split_eq box5382_0_gram0_run box5382_0_gram0_left_eq box5382_0_gram0_right_eq box5382_0_gram1_checked box5382_0_gram8_checked

def box5382_0 : CoherenceTree 12 := .box box5382_0_gram0

theorem box5382_0_checked : box5382_0.withAngles row5382Pattern row5382Orientation.signs row5382Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5382Pattern) (s := row5382Orientation.signs) (cuts := row5382Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box5382_0_gram0)
    box5382_0_start_eq box5382_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
