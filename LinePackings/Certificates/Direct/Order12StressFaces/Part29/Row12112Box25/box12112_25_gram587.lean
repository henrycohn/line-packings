module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

/-! # Gram checks for row 12112 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_25_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram379_right.bind (run row12112Orientation.signs 11 0x32102130421032102130321021303210213032102130))).map Grid.toRows)
private def box12112_25_gram587_run0 : Option (Grid 12) := box12112_25_gram587_run0Rows.map Grid.ofRows
private theorem box12112_25_gram587_run0_eq : (box12112_25_gram379_right.bind (run row12112Orientation.signs 11 0x32102130421032102130321021303210213032102130)) = box12112_25_gram587_run0 := by decide +kernel

private theorem box12112_25_gram587_run : box12112_25_gram379_right.bind (run row12112Orientation.signs 11 0x32102130421032102130321021303210213032102130) = box12112_25_gram587_run0 :=
  box12112_25_gram587_run0_eq

private def box12112_25_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram587_run0 0 0 3 6 (-27491362420078) false).map Grid.toRows)
private def box12112_25_gram587_left : Option (Grid 12) := box12112_25_gram587_leftRows.map Grid.ofRows
private theorem box12112_25_gram587_left_eq : splitChild? row12112Orientation.signs box12112_25_gram587_run0 0 0 3 6 (-27491362420078) false = box12112_25_gram587_left := by decide +kernel

private def box12112_25_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram587_run0 0 0 3 6 (-27491362420078) true).map Grid.toRows)
private def box12112_25_gram587_right : Option (Grid 12) := box12112_25_gram587_rightRows.map Grid.ofRows
private theorem box12112_25_gram587_right_eq : splitChild? row12112Orientation.signs box12112_25_gram587_run0 0 0 3 6 (-27491362420078) true = box12112_25_gram587_right := by decide +kernel

private theorem box12112_25_gram588_run : box12112_25_gram587_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram587_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram587_left

private def box12112_25_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram587_left 0 0 2 8 (-72498875745469) false).map Grid.toRows)
private def box12112_25_gram588_left : Option (Grid 12) := box12112_25_gram588_leftRows.map Grid.ofRows
private theorem box12112_25_gram588_left_eq : splitChild? row12112Orientation.signs box12112_25_gram587_left 0 0 2 8 (-72498875745469) false = box12112_25_gram588_left := by decide +kernel

private def box12112_25_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram587_left 0 0 2 8 (-72498875745469) true).map Grid.toRows)
private def box12112_25_gram588_right : Option (Grid 12) := box12112_25_gram588_rightRows.map Grid.ofRows
private theorem box12112_25_gram588_right_eq : splitChild? row12112Orientation.signs box12112_25_gram587_left 0 0 2 8 (-72498875745469) true = box12112_25_gram588_right := by decide +kernel

private def box12112_25_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram588_left.bind (run row12112Orientation.signs 3 0x927172838632))).map Grid.toRows)
private def box12112_25_gram589_run0 : Option (Grid 12) := box12112_25_gram589_run0Rows.map Grid.ofRows
private theorem box12112_25_gram589_run0_eq : (box12112_25_gram588_left.bind (run row12112Orientation.signs 3 0x927172838632)) = box12112_25_gram589_run0 := by decide +kernel

private theorem box12112_25_gram589_run : box12112_25_gram588_left.bind (run row12112Orientation.signs 3 0x927172838632) = box12112_25_gram589_run0 :=
  box12112_25_gram589_run0_eq

private def box12112_25_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram589_run0 0 0 3 6 (-51079248477946) false).map Grid.toRows)
private def box12112_25_gram589_left : Option (Grid 12) := box12112_25_gram589_leftRows.map Grid.ofRows
private theorem box12112_25_gram589_left_eq : splitChild? row12112Orientation.signs box12112_25_gram589_run0 0 0 3 6 (-51079248477946) false = box12112_25_gram589_left := by decide +kernel

private def box12112_25_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram589_run0 0 0 3 6 (-51079248477946) true).map Grid.toRows)
private def box12112_25_gram589_right : Option (Grid 12) := box12112_25_gram589_rightRows.map Grid.ofRows
private theorem box12112_25_gram589_right_eq : splitChild? row12112Orientation.signs box12112_25_gram589_run0 0 0 3 6 (-51079248477946) true = box12112_25_gram589_right := by decide +kernel

private def box12112_25_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram589_left.bind (run row12112Orientation.signs 5 0x82969285956286326532))).map Grid.toRows)
private def box12112_25_gram590_run0 : Option (Grid 12) := box12112_25_gram590_run0Rows.map Grid.ofRows
private theorem box12112_25_gram590_run0_eq : (box12112_25_gram589_left.bind (run row12112Orientation.signs 5 0x82969285956286326532)) = box12112_25_gram590_run0 := by decide +kernel

private theorem box12112_25_gram590_run : box12112_25_gram589_left.bind (run row12112Orientation.signs 5 0x82969285956286326532) = box12112_25_gram590_run0 :=
  box12112_25_gram590_run0_eq

def box12112_25_gram590 : Tree 12 := .close 5 0x82969285956286326532
private theorem box12112_25_gram590_checked : box12112_25_gram590.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram589_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram590_run (by decide +kernel)

private def box12112_25_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram589_right.bind (run row12112Orientation.signs 3 0x867372639362))).map Grid.toRows)
private def box12112_25_gram591_run0 : Option (Grid 12) := box12112_25_gram591_run0Rows.map Grid.ofRows
private theorem box12112_25_gram591_run0_eq : (box12112_25_gram589_right.bind (run row12112Orientation.signs 3 0x867372639362)) = box12112_25_gram591_run0 := by decide +kernel

private theorem box12112_25_gram591_run : box12112_25_gram589_right.bind (run row12112Orientation.signs 3 0x867372639362) = box12112_25_gram591_run0 :=
  box12112_25_gram591_run0_eq

private def box12112_25_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram591_run0 0 0 2 8 (-95180821442664) false).map Grid.toRows)
private def box12112_25_gram591_left : Option (Grid 12) := box12112_25_gram591_leftRows.map Grid.ofRows
private theorem box12112_25_gram591_left_eq : splitChild? row12112Orientation.signs box12112_25_gram591_run0 0 0 2 8 (-95180821442664) false = box12112_25_gram591_left := by decide +kernel

private def box12112_25_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram591_run0 0 0 2 8 (-95180821442664) true).map Grid.toRows)
private def box12112_25_gram591_right : Option (Grid 12) := box12112_25_gram591_rightRows.map Grid.ofRows
private theorem box12112_25_gram591_right_eq : splitChild? row12112Orientation.signs box12112_25_gram591_run0 0 0 2 8 (-95180821442664) true = box12112_25_gram591_right := by decide +kernel

private def box12112_25_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram591_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_25_gram592_run0 : Option (Grid 12) := box12112_25_gram592_run0Rows.map Grid.ofRows
private theorem box12112_25_gram592_run0_eq : (box12112_25_gram591_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_25_gram592_run0 := by decide +kernel

private theorem box12112_25_gram592_run : box12112_25_gram591_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_25_gram592_run0 :=
  box12112_25_gram592_run0_eq

def box12112_25_gram592 : Tree 12 := .close 2 0x82968632
private theorem box12112_25_gram592_checked : box12112_25_gram592.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram591_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram592_run (by decide +kernel)

private def box12112_25_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram591_right.bind (run row12112Orientation.signs 19 0x8296863292718296728386329271829691829271918381739362713292719286728391838132))).map Grid.toRows)
private def box12112_25_gram593_run0 : Option (Grid 12) := box12112_25_gram593_run0Rows.map Grid.ofRows
private theorem box12112_25_gram593_run0_eq : (box12112_25_gram591_right.bind (run row12112Orientation.signs 19 0x8296863292718296728386329271829691829271918381739362713292719286728391838132)) = box12112_25_gram593_run0 := by decide +kernel

private theorem box12112_25_gram593_run : box12112_25_gram591_right.bind (run row12112Orientation.signs 19 0x8296863292718296728386329271829691829271918381739362713292719286728391838132) = box12112_25_gram593_run0 :=
  box12112_25_gram593_run0_eq

def box12112_25_gram593 : Tree 12 := .close 19 0x8296863292718296728386329271829691829271918381739362713292719286728391838132
private theorem box12112_25_gram593_checked : box12112_25_gram593.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram591_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram593_run (by decide +kernel)

def box12112_25_gram591 : Tree 12 := .split 3 0x867372639362 2 8 (-95180821442664) box12112_25_gram592 box12112_25_gram593
private theorem box12112_25_gram591_checked : box12112_25_gram591.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram589_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram591_run box12112_25_gram591_left_eq box12112_25_gram591_right_eq box12112_25_gram592_checked box12112_25_gram593_checked

def box12112_25_gram589 : Tree 12 := .split 3 0x927172838632 3 6 (-51079248477946) box12112_25_gram590 box12112_25_gram591
private theorem box12112_25_gram589_checked : box12112_25_gram589.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram588_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram589_run box12112_25_gram589_left_eq box12112_25_gram589_right_eq box12112_25_gram590_checked box12112_25_gram591_checked

private def box12112_25_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram588_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12112_25_gram594_run0 : Option (Grid 12) := box12112_25_gram594_run0Rows.map Grid.ofRows
private theorem box12112_25_gram594_run0_eq : (box12112_25_gram588_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132)) = box12112_25_gram594_run0 := by decide +kernel

private theorem box12112_25_gram594_run : box12112_25_gram588_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132) = box12112_25_gram594_run0 :=
  box12112_25_gram594_run0_eq

def box12112_25_gram594 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12112_25_gram594_checked : box12112_25_gram594.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram588_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram594_run (by decide +kernel)

def box12112_25_gram588 : Tree 12 := .split 0 0x0 2 8 (-72498875745469) box12112_25_gram589 box12112_25_gram594
private theorem box12112_25_gram588_checked : box12112_25_gram588.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram587_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram588_run box12112_25_gram588_left_eq box12112_25_gram588_right_eq box12112_25_gram589_checked box12112_25_gram594_checked

private def box12112_25_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram587_right.bind (run row12112Orientation.signs 5 0x51325120506365326032))).map Grid.toRows)
private def box12112_25_gram595_run0 : Option (Grid 12) := box12112_25_gram595_run0Rows.map Grid.ofRows
private theorem box12112_25_gram595_run0_eq : (box12112_25_gram587_right.bind (run row12112Orientation.signs 5 0x51325120506365326032)) = box12112_25_gram595_run0 := by decide +kernel

private theorem box12112_25_gram595_run : box12112_25_gram587_right.bind (run row12112Orientation.signs 5 0x51325120506365326032) = box12112_25_gram595_run0 :=
  box12112_25_gram595_run0_eq

private def box12112_25_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram595_run0 0 0 2 8 (-72498875745469) false).map Grid.toRows)
private def box12112_25_gram595_left : Option (Grid 12) := box12112_25_gram595_leftRows.map Grid.ofRows
private theorem box12112_25_gram595_left_eq : splitChild? row12112Orientation.signs box12112_25_gram595_run0 0 0 2 8 (-72498875745469) false = box12112_25_gram595_left := by decide +kernel

private def box12112_25_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram595_run0 0 0 2 8 (-72498875745469) true).map Grid.toRows)
private def box12112_25_gram595_right : Option (Grid 12) := box12112_25_gram595_rightRows.map Grid.ofRows
private theorem box12112_25_gram595_right_eq : splitChild? row12112Orientation.signs box12112_25_gram595_run0 0 0 2 8 (-72498875745469) true = box12112_25_gram595_right := by decide +kernel

private def box12112_25_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram595_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_25_gram596_run0 : Option (Grid 12) := box12112_25_gram596_run0Rows.map Grid.ofRows
private theorem box12112_25_gram596_run0_eq : (box12112_25_gram595_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_25_gram596_run0 := by decide +kernel

private theorem box12112_25_gram596_run : box12112_25_gram595_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_25_gram596_run0 :=
  box12112_25_gram596_run0_eq

private def box12112_25_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram596_run0 0 0 3 6 (-3903476362210) false).map Grid.toRows)
private def box12112_25_gram596_left : Option (Grid 12) := box12112_25_gram596_leftRows.map Grid.ofRows
private theorem box12112_25_gram596_left_eq : splitChild? row12112Orientation.signs box12112_25_gram596_run0 0 0 3 6 (-3903476362210) false = box12112_25_gram596_left := by decide +kernel

private def box12112_25_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram596_run0 0 0 3 6 (-3903476362210) true).map Grid.toRows)
private def box12112_25_gram596_right : Option (Grid 12) := box12112_25_gram596_rightRows.map Grid.ofRows
private theorem box12112_25_gram596_right_eq : splitChild? row12112Orientation.signs box12112_25_gram596_run0 0 0 3 6 (-3903476362210) true = box12112_25_gram596_right := by decide +kernel

private def box12112_25_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram596_left.bind (run row12112Orientation.signs 3 0x936292718673))).map Grid.toRows)
private def box12112_25_gram597_run0 : Option (Grid 12) := box12112_25_gram597_run0Rows.map Grid.ofRows
private theorem box12112_25_gram597_run0_eq : (box12112_25_gram596_left.bind (run row12112Orientation.signs 3 0x936292718673)) = box12112_25_gram597_run0 := by decide +kernel

private theorem box12112_25_gram597_run : box12112_25_gram596_left.bind (run row12112Orientation.signs 3 0x936292718673) = box12112_25_gram597_run0 :=
  box12112_25_gram597_run0_eq

private def box12112_25_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram597_run0 0 0 2 8 (-95180821442664) false).map Grid.toRows)
private def box12112_25_gram597_left : Option (Grid 12) := box12112_25_gram597_leftRows.map Grid.ofRows
private theorem box12112_25_gram597_left_eq : splitChild? row12112Orientation.signs box12112_25_gram597_run0 0 0 2 8 (-95180821442664) false = box12112_25_gram597_left := by decide +kernel

private def box12112_25_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram597_run0 0 0 2 8 (-95180821442664) true).map Grid.toRows)
private def box12112_25_gram597_right : Option (Grid 12) := box12112_25_gram597_rightRows.map Grid.ofRows
private theorem box12112_25_gram597_right_eq : splitChild? row12112Orientation.signs box12112_25_gram597_run0 0 0 2 8 (-95180821442664) true = box12112_25_gram597_right := by decide +kernel

private def box12112_25_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram597_left.bind (run row12112Orientation.signs 7 0x8296927192867283918386328132))).map Grid.toRows)
private def box12112_25_gram598_run0 : Option (Grid 12) := box12112_25_gram598_run0Rows.map Grid.ofRows
private theorem box12112_25_gram598_run0_eq : (box12112_25_gram597_left.bind (run row12112Orientation.signs 7 0x8296927192867283918386328132)) = box12112_25_gram598_run0 := by decide +kernel

private theorem box12112_25_gram598_run : box12112_25_gram597_left.bind (run row12112Orientation.signs 7 0x8296927192867283918386328132) = box12112_25_gram598_run0 :=
  box12112_25_gram598_run0_eq

def box12112_25_gram598 : Tree 12 := .close 7 0x8296927192867283918386328132
private theorem box12112_25_gram598_checked : box12112_25_gram598.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram597_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram598_run (by decide +kernel)

private def box12112_25_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram597_right.bind (run row12112Orientation.signs 1 0x8132))).map Grid.toRows)
private def box12112_25_gram599_run0 : Option (Grid 12) := box12112_25_gram599_run0Rows.map Grid.ofRows
private theorem box12112_25_gram599_run0_eq : (box12112_25_gram597_right.bind (run row12112Orientation.signs 1 0x8132)) = box12112_25_gram599_run0 := by decide +kernel

private theorem box12112_25_gram599_run : box12112_25_gram597_right.bind (run row12112Orientation.signs 1 0x8132) = box12112_25_gram599_run0 :=
  box12112_25_gram599_run0_eq

private def box12112_25_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram599_run0 0 0 3 6 (-15697419391144) false).map Grid.toRows)
private def box12112_25_gram599_left : Option (Grid 12) := box12112_25_gram599_leftRows.map Grid.ofRows
private theorem box12112_25_gram599_left_eq : splitChild? row12112Orientation.signs box12112_25_gram599_run0 0 0 3 6 (-15697419391144) false = box12112_25_gram599_left := by decide +kernel

private def box12112_25_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram599_run0 0 0 3 6 (-15697419391144) true).map Grid.toRows)
private def box12112_25_gram599_right : Option (Grid 12) := box12112_25_gram599_rightRows.map Grid.ofRows
private theorem box12112_25_gram599_right_eq : splitChild? row12112Orientation.signs box12112_25_gram599_run0 0 0 3 6 (-15697419391144) true = box12112_25_gram599_right := by decide +kernel

private def box12112_25_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram599_left.bind (run row12112Orientation.signs 15 0x907190219183867393629062763271327032928672838673726386326032))).map Grid.toRows)
private def box12112_25_gram600_run0 : Option (Grid 12) := box12112_25_gram600_run0Rows.map Grid.ofRows
private theorem box12112_25_gram600_run0_eq : (box12112_25_gram599_left.bind (run row12112Orientation.signs 15 0x907190219183867393629062763271327032928672838673726386326032)) = box12112_25_gram600_run0 := by decide +kernel

private theorem box12112_25_gram600_run : box12112_25_gram599_left.bind (run row12112Orientation.signs 15 0x907190219183867393629062763271327032928672838673726386326032) = box12112_25_gram600_run0 :=
  box12112_25_gram600_run0_eq

private def box12112_25_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram600_run0 0 0 2 8 (-83839848594067) false).map Grid.toRows)
private def box12112_25_gram600_left : Option (Grid 12) := box12112_25_gram600_leftRows.map Grid.ofRows
private theorem box12112_25_gram600_left_eq : splitChild? row12112Orientation.signs box12112_25_gram600_run0 0 0 2 8 (-83839848594067) false = box12112_25_gram600_left := by decide +kernel

private def box12112_25_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram600_run0 0 0 2 8 (-83839848594067) true).map Grid.toRows)
private def box12112_25_gram600_right : Option (Grid 12) := box12112_25_gram600_rightRows.map Grid.ofRows
private theorem box12112_25_gram600_right_eq : splitChild? row12112Orientation.signs box12112_25_gram600_run0 0 0 2 8 (-83839848594067) true = box12112_25_gram600_right := by decide +kernel

private def box12112_25_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram600_left.bind (run row12112Orientation.signs 4 0x8296863292717283))).map Grid.toRows)
private def box12112_25_gram601_run0 : Option (Grid 12) := box12112_25_gram601_run0Rows.map Grid.ofRows
private theorem box12112_25_gram601_run0_eq : (box12112_25_gram600_left.bind (run row12112Orientation.signs 4 0x8296863292717283)) = box12112_25_gram601_run0 := by decide +kernel

private theorem box12112_25_gram601_run : box12112_25_gram600_left.bind (run row12112Orientation.signs 4 0x8296863292717283) = box12112_25_gram601_run0 :=
  box12112_25_gram601_run0_eq

def box12112_25_gram601 : Tree 12 := .close 4 0x8296863292717283
private theorem box12112_25_gram601_checked : box12112_25_gram601.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram600_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram601_run (by decide +kernel)

private def box12112_25_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram600_right.bind (run row12112Orientation.signs 22 0x8462845264324281425184314321431054966582956286326532927140218690428571839182518281328032))).map Grid.toRows)
private def box12112_25_gram602_run0 : Option (Grid 12) := box12112_25_gram602_run0Rows.map Grid.ofRows
private theorem box12112_25_gram602_run0_eq : (box12112_25_gram600_right.bind (run row12112Orientation.signs 22 0x8462845264324281425184314321431054966582956286326532927140218690428571839182518281328032)) = box12112_25_gram602_run0 := by decide +kernel

private theorem box12112_25_gram602_run : box12112_25_gram600_right.bind (run row12112Orientation.signs 22 0x8462845264324281425184314321431054966582956286326532927140218690428571839182518281328032) = box12112_25_gram602_run0 :=
  box12112_25_gram602_run0_eq

def box12112_25_gram602 : Tree 12 := .close 22 0x8462845264324281425184314321431054966582956286326532927140218690428571839182518281328032
private theorem box12112_25_gram602_checked : box12112_25_gram602.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram600_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram602_run (by decide +kernel)

def box12112_25_gram600 : Tree 12 := .split 15 0x907190219183867393629062763271327032928672838673726386326032 2 8 (-83839848594067) box12112_25_gram601 box12112_25_gram602
private theorem box12112_25_gram600_checked : box12112_25_gram600.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram599_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram600_run box12112_25_gram600_left_eq box12112_25_gram600_right_eq box12112_25_gram601_checked box12112_25_gram602_checked

private def box12112_25_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram599_right.bind (run row12112Orientation.signs 7 0x9362927186737263613260326130))).map Grid.toRows)
private def box12112_25_gram603_run0 : Option (Grid 12) := box12112_25_gram603_run0Rows.map Grid.ofRows
private theorem box12112_25_gram603_run0_eq : (box12112_25_gram599_right.bind (run row12112Orientation.signs 7 0x9362927186737263613260326130)) = box12112_25_gram603_run0 := by decide +kernel

private theorem box12112_25_gram603_run : box12112_25_gram599_right.bind (run row12112Orientation.signs 7 0x9362927186737263613260326130) = box12112_25_gram603_run0 :=
  box12112_25_gram603_run0_eq

private def box12112_25_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram603_run0 0 0 2 8 (-83839848594067) false).map Grid.toRows)
private def box12112_25_gram603_left : Option (Grid 12) := box12112_25_gram603_leftRows.map Grid.ofRows
private theorem box12112_25_gram603_left_eq : splitChild? row12112Orientation.signs box12112_25_gram603_run0 0 0 2 8 (-83839848594067) false = box12112_25_gram603_left := by decide +kernel

private def box12112_25_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram603_run0 0 0 2 8 (-83839848594067) true).map Grid.toRows)
private def box12112_25_gram603_right : Option (Grid 12) := box12112_25_gram603_rightRows.map Grid.ofRows
private theorem box12112_25_gram603_right_eq : splitChild? row12112Orientation.signs box12112_25_gram603_run0 0 0 2 8 (-83839848594067) true = box12112_25_gram603_right := by decide +kernel

private def box12112_25_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram603_left.bind (run row12112Orientation.signs 32 0x2196928691866194648361838192918281328491439192718690813060988096928690869183718381638063869293829082936290529271907192869183718381638063936292718690907190319183706395829382936292719286768372839183508286328132))).map Grid.toRows)
private def box12112_25_gram604_run0 : Option (Grid 12) := box12112_25_gram604_run0Rows.map Grid.ofRows
private theorem box12112_25_gram604_run0_eq : (box12112_25_gram603_left.bind (run row12112Orientation.signs 32 0x2196928691866194648361838192918281328491439192718690813060988096928690869183718381638063869293829082936290529271907192869183718381638063936292718690907190319183706395829382936292719286768372839183508286328132)) = box12112_25_gram604_run0 := by decide +kernel

private def box12112_25_gram604_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram604_run0.bind (run row12112Orientation.signs 20 0x21969286918661946483618381929182813284914391927186908130609880969286908691837183))).map Grid.toRows)
private def box12112_25_gram604_run32 : Option (Grid 12) := box12112_25_gram604_run32Rows.map Grid.ofRows
private theorem box12112_25_gram604_run32_eq : (box12112_25_gram604_run0.bind (run row12112Orientation.signs 20 0x21969286918661946483618381929182813284914391927186908130609880969286908691837183)) = box12112_25_gram604_run32 := by decide +kernel

private theorem box12112_25_gram604_run : box12112_25_gram603_left.bind (run row12112Orientation.signs 52 0x2196928691866194648361838192918281328491439192718690813060988096928690869183718381638063869293829082936290529271907192869183718381638063936292718690907190319183706395829382936292719286768372839183508286328132) = box12112_25_gram604_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x2196928691866194648361838192918281328491439192718690813060988096928690869183718381638063869293829082936290529271907192869183718381638063936292718690907190319183706395829382936292719286768372839183508286328132 box12112_25_gram604_run0_eq (box12112_25_gram604_run32_eq)

def box12112_25_gram604 : Tree 12 := .close 52 0x2196928691866194648361838192918281328491439192718690813060988096928690869183718381638063869293829082936290529271907192869183718381638063936292718690907190319183706395829382936292719286768372839183508286328132
private theorem box12112_25_gram604_checked : box12112_25_gram604.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram603_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram604_run (by decide +kernel)

private def box12112_25_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram603_right.bind (run row12112Orientation.signs 12 0x619464838453432143108652653240214285538291828132))).map Grid.toRows)
private def box12112_25_gram605_run0 : Option (Grid 12) := box12112_25_gram605_run0Rows.map Grid.ofRows
private theorem box12112_25_gram605_run0_eq : (box12112_25_gram603_right.bind (run row12112Orientation.signs 12 0x619464838453432143108652653240214285538291828132)) = box12112_25_gram605_run0 := by decide +kernel

private theorem box12112_25_gram605_run : box12112_25_gram603_right.bind (run row12112Orientation.signs 12 0x619464838453432143108652653240214285538291828132) = box12112_25_gram605_run0 :=
  box12112_25_gram605_run0_eq

def box12112_25_gram605 : Tree 12 := .close 12 0x619464838453432143108652653240214285538291828132
private theorem box12112_25_gram605_checked : box12112_25_gram605.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram603_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram605_run (by decide +kernel)

def box12112_25_gram603 : Tree 12 := .split 7 0x9362927186737263613260326130 2 8 (-83839848594067) box12112_25_gram604 box12112_25_gram605
private theorem box12112_25_gram603_checked : box12112_25_gram603.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram599_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram603_run box12112_25_gram603_left_eq box12112_25_gram603_right_eq box12112_25_gram604_checked box12112_25_gram605_checked

def box12112_25_gram599 : Tree 12 := .split 1 0x8132 3 6 (-15697419391144) box12112_25_gram600 box12112_25_gram603
private theorem box12112_25_gram599_checked : box12112_25_gram599.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram597_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram599_run box12112_25_gram599_left_eq box12112_25_gram599_right_eq box12112_25_gram600_checked box12112_25_gram603_checked

def box12112_25_gram597 : Tree 12 := .split 3 0x936292718673 2 8 (-95180821442664) box12112_25_gram598 box12112_25_gram599
private theorem box12112_25_gram597_checked : box12112_25_gram597.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram596_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram597_run box12112_25_gram597_left_eq box12112_25_gram597_right_eq box12112_25_gram598_checked box12112_25_gram599_checked

private def box12112_25_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram596_right.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_25_gram606_run0 : Option (Grid 12) := box12112_25_gram606_run0Rows.map Grid.ofRows
private theorem box12112_25_gram606_run0_eq : (box12112_25_gram596_right.bind (run row12112Orientation.signs 1 0x7263)) = box12112_25_gram606_run0 := by decide +kernel

private theorem box12112_25_gram606_run : box12112_25_gram596_right.bind (run row12112Orientation.signs 1 0x7263) = box12112_25_gram606_run0 :=
  box12112_25_gram606_run0_eq

private def box12112_25_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram606_run0 0 0 2 8 (-95180821442664) false).map Grid.toRows)
private def box12112_25_gram606_left : Option (Grid 12) := box12112_25_gram606_leftRows.map Grid.ofRows
private theorem box12112_25_gram606_left_eq : splitChild? row12112Orientation.signs box12112_25_gram606_run0 0 0 2 8 (-95180821442664) false = box12112_25_gram606_left := by decide +kernel

private def box12112_25_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram606_run0 0 0 2 8 (-95180821442664) true).map Grid.toRows)
private def box12112_25_gram606_right : Option (Grid 12) := box12112_25_gram606_rightRows.map Grid.ofRows
private theorem box12112_25_gram606_right_eq : splitChild? row12112Orientation.signs box12112_25_gram606_run0 0 0 2 8 (-95180821442664) true = box12112_25_gram606_right := by decide +kernel

private def box12112_25_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram606_left.bind (run row12112Orientation.signs 9 0x927190319183936276329271728386328132))).map Grid.toRows)
private def box12112_25_gram607_run0 : Option (Grid 12) := box12112_25_gram607_run0Rows.map Grid.ofRows
private theorem box12112_25_gram607_run0_eq : (box12112_25_gram606_left.bind (run row12112Orientation.signs 9 0x927190319183936276329271728386328132)) = box12112_25_gram607_run0 := by decide +kernel

private theorem box12112_25_gram607_run : box12112_25_gram606_left.bind (run row12112Orientation.signs 9 0x927190319183936276329271728386328132) = box12112_25_gram607_run0 :=
  box12112_25_gram607_run0_eq

private def box12112_25_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram607_run0 0 0 3 6 (7890466666724) false).map Grid.toRows)
private def box12112_25_gram607_left : Option (Grid 12) := box12112_25_gram607_leftRows.map Grid.ofRows
private theorem box12112_25_gram607_left_eq : splitChild? row12112Orientation.signs box12112_25_gram607_run0 0 0 3 6 (7890466666724) false = box12112_25_gram607_left := by decide +kernel

private def box12112_25_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram607_run0 0 0 3 6 (7890466666724) true).map Grid.toRows)
private def box12112_25_gram607_right : Option (Grid 12) := box12112_25_gram607_rightRows.map Grid.ofRows
private theorem box12112_25_gram607_right_eq : splitChild? row12112Orientation.signs box12112_25_gram607_run0 0 0 3 6 (7890466666724) true = box12112_25_gram607_right := by decide +kernel

private def box12112_25_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram607_left.bind (run row12112Orientation.signs 9 0x928692859562863282969286867386326532))).map Grid.toRows)
private def box12112_25_gram608_run0 : Option (Grid 12) := box12112_25_gram608_run0Rows.map Grid.ofRows
private theorem box12112_25_gram608_run0_eq : (box12112_25_gram607_left.bind (run row12112Orientation.signs 9 0x928692859562863282969286867386326532)) = box12112_25_gram608_run0 := by decide +kernel

private theorem box12112_25_gram608_run : box12112_25_gram607_left.bind (run row12112Orientation.signs 9 0x928692859562863282969286867386326532) = box12112_25_gram608_run0 :=
  box12112_25_gram608_run0_eq

def box12112_25_gram608 : Tree 12 := .close 9 0x928692859562863282969286867386326532
private theorem box12112_25_gram608_checked : box12112_25_gram608.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram607_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram608_run (by decide +kernel)

private def box12112_25_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram607_right.bind (run row12112Orientation.signs 32 0x81646483816343818461869084908130613060988096908680638491907190318690918381639063806393629271869092869071903186909183906393629286869090637063907176839183867370639362613260326130))).map Grid.toRows)
private def box12112_25_gram609_run0 : Option (Grid 12) := box12112_25_gram609_run0Rows.map Grid.ofRows
private theorem box12112_25_gram609_run0_eq : (box12112_25_gram607_right.bind (run row12112Orientation.signs 32 0x81646483816343818461869084908130613060988096908680638491907190318690918381639063806393629271869092869071903186909183906393629286869090637063907176839183867370639362613260326130)) = box12112_25_gram609_run0 := by decide +kernel

private def box12112_25_gram609_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram609_run0.bind (run row12112Orientation.signs 12 0x816464838163438184618690849081306130609880969086))).map Grid.toRows)
private def box12112_25_gram609_run32 : Option (Grid 12) := box12112_25_gram609_run32Rows.map Grid.ofRows
private theorem box12112_25_gram609_run32_eq : (box12112_25_gram609_run0.bind (run row12112Orientation.signs 12 0x816464838163438184618690849081306130609880969086)) = box12112_25_gram609_run32 := by decide +kernel

private theorem box12112_25_gram609_run : box12112_25_gram607_right.bind (run row12112Orientation.signs 44 0x81646483816343818461869084908130613060988096908680638491907190318690918381639063806393629271869092869071903186909183906393629286869090637063907176839183867370639362613260326130) = box12112_25_gram609_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x81646483816343818461869084908130613060988096908680638491907190318690918381639063806393629271869092869071903186909183906393629286869090637063907176839183867370639362613260326130 box12112_25_gram609_run0_eq (box12112_25_gram609_run32_eq)

def box12112_25_gram609 : Tree 12 := .close 44 0x81646483816343818461869084908130613060988096908680638491907190318690918381639063806393629271869092869071903186909183906393629286869090637063907176839183867370639362613260326130
private theorem box12112_25_gram609_checked : box12112_25_gram609.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram607_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram609_run (by decide +kernel)

def box12112_25_gram607 : Tree 12 := .split 9 0x927190319183936276329271728386328132 3 6 (7890466666724) box12112_25_gram608 box12112_25_gram609
private theorem box12112_25_gram607_checked : box12112_25_gram607.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram606_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram607_run box12112_25_gram607_left_eq box12112_25_gram607_right_eq box12112_25_gram608_checked box12112_25_gram609_checked

private def box12112_25_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram606_right.bind (run row12112Orientation.signs 3 0x927142858132))).map Grid.toRows)
private def box12112_25_gram610_run0 : Option (Grid 12) := box12112_25_gram610_run0Rows.map Grid.ofRows
private theorem box12112_25_gram610_run0_eq : (box12112_25_gram606_right.bind (run row12112Orientation.signs 3 0x927142858132)) = box12112_25_gram610_run0 := by decide +kernel

private theorem box12112_25_gram610_run : box12112_25_gram606_right.bind (run row12112Orientation.signs 3 0x927142858132) = box12112_25_gram610_run0 :=
  box12112_25_gram610_run0_eq

private def box12112_25_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram610_run0 0 0 3 6 (7890466666724) false).map Grid.toRows)
private def box12112_25_gram610_left : Option (Grid 12) := box12112_25_gram610_leftRows.map Grid.ofRows
private theorem box12112_25_gram610_left_eq : splitChild? row12112Orientation.signs box12112_25_gram610_run0 0 0 3 6 (7890466666724) false = box12112_25_gram610_left := by decide +kernel

private def box12112_25_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram610_run0 0 0 3 6 (7890466666724) true).map Grid.toRows)
private def box12112_25_gram610_right : Option (Grid 12) := box12112_25_gram610_rightRows.map Grid.ofRows
private theorem box12112_25_gram610_right_eq : splitChild? row12112Orientation.signs box12112_25_gram610_run0 0 0 3 6 (7890466666724) true = box12112_25_gram610_right := by decide +kernel

private def box12112_25_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram610_left.bind (run row12112Orientation.signs 12 0x907190637063936292719021768391838673936260326130))).map Grid.toRows)
private def box12112_25_gram611_run0 : Option (Grid 12) := box12112_25_gram611_run0Rows.map Grid.ofRows
private theorem box12112_25_gram611_run0_eq : (box12112_25_gram610_left.bind (run row12112Orientation.signs 12 0x907190637063936292719021768391838673936260326130)) = box12112_25_gram611_run0 := by decide +kernel

private theorem box12112_25_gram611_run : box12112_25_gram610_left.bind (run row12112Orientation.signs 12 0x907190637063936292719021768391838673936260326130) = box12112_25_gram611_run0 :=
  box12112_25_gram611_run0_eq

private def box12112_25_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram611_run0 0 0 2 8 (-83839848594067) false).map Grid.toRows)
private def box12112_25_gram611_left : Option (Grid 12) := box12112_25_gram611_leftRows.map Grid.ofRows
private theorem box12112_25_gram611_left_eq : splitChild? row12112Orientation.signs box12112_25_gram611_run0 0 0 2 8 (-83839848594067) false = box12112_25_gram611_left := by decide +kernel

private def box12112_25_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram611_run0 0 0 2 8 (-83839848594067) true).map Grid.toRows)
private def box12112_25_gram611_right : Option (Grid 12) := box12112_25_gram611_rightRows.map Grid.ofRows
private theorem box12112_25_gram611_right_eq : splitChild? row12112Orientation.signs box12112_25_gram611_run0 0 0 2 8 (-83839848594067) true = box12112_25_gram611_right := by decide +kernel

private def box12112_25_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram611_left.bind (run row12112Orientation.signs 3 0x928672838632))).map Grid.toRows)
private def box12112_25_gram612_run0 : Option (Grid 12) := box12112_25_gram612_run0Rows.map Grid.ofRows
private theorem box12112_25_gram612_run0_eq : (box12112_25_gram611_left.bind (run row12112Orientation.signs 3 0x928672838632)) = box12112_25_gram612_run0 := by decide +kernel

private theorem box12112_25_gram612_run : box12112_25_gram611_left.bind (run row12112Orientation.signs 3 0x928672838632) = box12112_25_gram612_run0 :=
  box12112_25_gram612_run0_eq

private def box12112_25_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram612_run0 0 0 2 3 (97274750833566) false).map Grid.toRows)
private def box12112_25_gram612_left : Option (Grid 12) := box12112_25_gram612_leftRows.map Grid.ofRows
private theorem box12112_25_gram612_left_eq : splitChild? row12112Orientation.signs box12112_25_gram612_run0 0 0 2 3 (97274750833566) false = box12112_25_gram612_left := by decide +kernel

private def box12112_25_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram612_run0 0 0 2 3 (97274750833566) true).map Grid.toRows)
private def box12112_25_gram612_right : Option (Grid 12) := box12112_25_gram612_rightRows.map Grid.ofRows
private theorem box12112_25_gram612_right_eq : splitChild? row12112Orientation.signs box12112_25_gram612_run0 0 0 2 3 (97274750833566) true = box12112_25_gram612_right := by decide +kernel

private def box12112_25_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram612_left.bind (run row12112Orientation.signs 12 0x619464839183845386324321869043106132803240212130))).map Grid.toRows)
private def box12112_25_gram613_run0 : Option (Grid 12) := box12112_25_gram613_run0Rows.map Grid.ofRows
private theorem box12112_25_gram613_run0_eq : (box12112_25_gram612_left.bind (run row12112Orientation.signs 12 0x619464839183845386324321869043106132803240212130)) = box12112_25_gram613_run0 := by decide +kernel

private theorem box12112_25_gram613_run : box12112_25_gram612_left.bind (run row12112Orientation.signs 12 0x619464839183845386324321869043106132803240212130) = box12112_25_gram613_run0 :=
  box12112_25_gram613_run0_eq

def box12112_25_gram613 : Tree 12 := .close 12 0x619464839183845386324321869043106132803240212130
private theorem box12112_25_gram613_checked : box12112_25_gram613.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram612_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram613_run (by decide +kernel)

private def box12112_25_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram612_right.bind (run row12112Orientation.signs 30 0x219881969286619464839183816384539382936286326432813261329271432186902130431042103210928672839063936286326032927140212130))).map Grid.toRows)
private def box12112_25_gram614_run0 : Option (Grid 12) := box12112_25_gram614_run0Rows.map Grid.ofRows
private theorem box12112_25_gram614_run0_eq : (box12112_25_gram612_right.bind (run row12112Orientation.signs 30 0x219881969286619464839183816384539382936286326432813261329271432186902130431042103210928672839063936286326032927140212130)) = box12112_25_gram614_run0 := by decide +kernel

private theorem box12112_25_gram614_run : box12112_25_gram612_right.bind (run row12112Orientation.signs 30 0x219881969286619464839183816384539382936286326432813261329271432186902130431042103210928672839063936286326032927140212130) = box12112_25_gram614_run0 :=
  box12112_25_gram614_run0_eq

def box12112_25_gram614 : Tree 12 := .close 30 0x219881969286619464839183816384539382936286326432813261329271432186902130431042103210928672839063936286326032927140212130
private theorem box12112_25_gram614_checked : box12112_25_gram614.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram612_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram614_run (by decide +kernel)

def box12112_25_gram612 : Tree 12 := .split 3 0x928672838632 2 3 (97274750833566) box12112_25_gram613 box12112_25_gram614
private theorem box12112_25_gram612_checked : box12112_25_gram612.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram611_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram612_run box12112_25_gram612_left_eq box12112_25_gram612_right_eq box12112_25_gram613_checked box12112_25_gram614_checked

private def box12112_25_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram611_right.bind (run row12112Orientation.signs 12 0x619464838453918243214310863240218690428581328032))).map Grid.toRows)
private def box12112_25_gram615_run0 : Option (Grid 12) := box12112_25_gram615_run0Rows.map Grid.ofRows
private theorem box12112_25_gram615_run0_eq : (box12112_25_gram611_right.bind (run row12112Orientation.signs 12 0x619464838453918243214310863240218690428581328032)) = box12112_25_gram615_run0 := by decide +kernel

private theorem box12112_25_gram615_run : box12112_25_gram611_right.bind (run row12112Orientation.signs 12 0x619464838453918243214310863240218690428581328032) = box12112_25_gram615_run0 :=
  box12112_25_gram615_run0_eq

def box12112_25_gram615 : Tree 12 := .close 12 0x619464838453918243214310863240218690428581328032
private theorem box12112_25_gram615_checked : box12112_25_gram615.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram611_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram615_run (by decide +kernel)

def box12112_25_gram611 : Tree 12 := .split 12 0x907190637063936292719021768391838673936260326130 2 8 (-83839848594067) box12112_25_gram612 box12112_25_gram615
private theorem box12112_25_gram611_checked : box12112_25_gram611.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram610_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram611_run box12112_25_gram611_left_eq box12112_25_gram611_right_eq box12112_25_gram612_checked box12112_25_gram615_checked

private def box12112_25_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram610_right.bind (run row12112Orientation.signs 15 0x906393629271907191839362927191837063936290217683867360326130))).map Grid.toRows)
private def box12112_25_gram616_run0 : Option (Grid 12) := box12112_25_gram616_run0Rows.map Grid.ofRows
private theorem box12112_25_gram616_run0_eq : (box12112_25_gram610_right.bind (run row12112Orientation.signs 15 0x906393629271907191839362927191837063936290217683867360326130)) = box12112_25_gram616_run0 := by decide +kernel

private theorem box12112_25_gram616_run : box12112_25_gram610_right.bind (run row12112Orientation.signs 15 0x906393629271907191839362927191837063936290217683867360326130) = box12112_25_gram616_run0 :=
  box12112_25_gram616_run0_eq

private def box12112_25_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram616_run0 0 0 2 8 (-83839848594067) false).map Grid.toRows)
private def box12112_25_gram616_left : Option (Grid 12) := box12112_25_gram616_leftRows.map Grid.ofRows
private theorem box12112_25_gram616_left_eq : splitChild? row12112Orientation.signs box12112_25_gram616_run0 0 0 2 8 (-83839848594067) false = box12112_25_gram616_left := by decide +kernel

private def box12112_25_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram616_run0 0 0 2 8 (-83839848594067) true).map Grid.toRows)
private def box12112_25_gram616_right : Option (Grid 12) := box12112_25_gram616_rightRows.map Grid.ofRows
private theorem box12112_25_gram616_right_eq : splitChild? row12112Orientation.signs box12112_25_gram616_run0 0 0 2 8 (-83839848594067) true = box12112_25_gram616_right := by decide +kernel

private def box12112_25_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram616_left.bind (run row12112Orientation.signs 6 0x907191839362927172838132))).map Grid.toRows)
private def box12112_25_gram617_run0 : Option (Grid 12) := box12112_25_gram617_run0Rows.map Grid.ofRows
private theorem box12112_25_gram617_run0_eq : (box12112_25_gram616_left.bind (run row12112Orientation.signs 6 0x907191839362927172838132)) = box12112_25_gram617_run0 := by decide +kernel

private theorem box12112_25_gram617_run : box12112_25_gram616_left.bind (run row12112Orientation.signs 6 0x907191839362927172838132) = box12112_25_gram617_run0 :=
  box12112_25_gram617_run0_eq

private def box12112_25_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram617_run0 0 0 2 3 (97274750833566) false).map Grid.toRows)
private def box12112_25_gram617_left : Option (Grid 12) := box12112_25_gram617_leftRows.map Grid.ofRows
private theorem box12112_25_gram617_left_eq : splitChild? row12112Orientation.signs box12112_25_gram617_run0 0 0 2 3 (97274750833566) false = box12112_25_gram617_left := by decide +kernel

private def box12112_25_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram617_run0 0 0 2 3 (97274750833566) true).map Grid.toRows)
private def box12112_25_gram617_right : Option (Grid 12) := box12112_25_gram617_rightRows.map Grid.ofRows
private theorem box12112_25_gram617_right_eq : splitChild? row12112Orientation.signs box12112_25_gram617_run0 0 0 2 3 (97274750833566) true = box12112_25_gram617_right := by decide +kernel

private def box12112_25_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram617_left.bind (run row12112Orientation.signs 11 0x61946483845386324321869043106132803240212130))).map Grid.toRows)
private def box12112_25_gram618_run0 : Option (Grid 12) := box12112_25_gram618_run0Rows.map Grid.ofRows
private theorem box12112_25_gram618_run0_eq : (box12112_25_gram617_left.bind (run row12112Orientation.signs 11 0x61946483845386324321869043106132803240212130)) = box12112_25_gram618_run0 := by decide +kernel

private theorem box12112_25_gram618_run : box12112_25_gram617_left.bind (run row12112Orientation.signs 11 0x61946483845386324321869043106132803240212130) = box12112_25_gram618_run0 :=
  box12112_25_gram618_run0_eq

def box12112_25_gram618 : Tree 12 := .close 11 0x61946483845386324321869043106132803240212130
private theorem box12112_25_gram618_checked : box12112_25_gram618.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram617_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram618_run (by decide +kernel)

private def box12112_25_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram617_right.bind (run row12112Orientation.signs 25 0x9641643061946483918381634063845393628632813261324031432186904310421032109286906393628632603240212130))).map Grid.toRows)
private def box12112_25_gram619_run0 : Option (Grid 12) := box12112_25_gram619_run0Rows.map Grid.ofRows
private theorem box12112_25_gram619_run0_eq : (box12112_25_gram617_right.bind (run row12112Orientation.signs 25 0x9641643061946483918381634063845393628632813261324031432186904310421032109286906393628632603240212130)) = box12112_25_gram619_run0 := by decide +kernel

private theorem box12112_25_gram619_run : box12112_25_gram617_right.bind (run row12112Orientation.signs 25 0x9641643061946483918381634063845393628632813261324031432186904310421032109286906393628632603240212130) = box12112_25_gram619_run0 :=
  box12112_25_gram619_run0_eq

def box12112_25_gram619 : Tree 12 := .close 25 0x9641643061946483918381634063845393628632813261324031432186904310421032109286906393628632603240212130
private theorem box12112_25_gram619_checked : box12112_25_gram619.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram617_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram619_run (by decide +kernel)

def box12112_25_gram617 : Tree 12 := .split 6 0x907191839362927172838132 2 3 (97274750833566) box12112_25_gram618 box12112_25_gram619
private theorem box12112_25_gram617_checked : box12112_25_gram617.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram616_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram617_run box12112_25_gram617_left_eq box12112_25_gram617_right_eq box12112_25_gram618_checked box12112_25_gram619_checked

private def box12112_25_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram616_right.bind (run row12112Orientation.signs 11 0x61946483845343214310863240218690428553828032))).map Grid.toRows)
private def box12112_25_gram620_run0 : Option (Grid 12) := box12112_25_gram620_run0Rows.map Grid.ofRows
private theorem box12112_25_gram620_run0_eq : (box12112_25_gram616_right.bind (run row12112Orientation.signs 11 0x61946483845343214310863240218690428553828032)) = box12112_25_gram620_run0 := by decide +kernel

private theorem box12112_25_gram620_run : box12112_25_gram616_right.bind (run row12112Orientation.signs 11 0x61946483845343214310863240218690428553828032) = box12112_25_gram620_run0 :=
  box12112_25_gram620_run0_eq

def box12112_25_gram620 : Tree 12 := .close 11 0x61946483845343214310863240218690428553828032
private theorem box12112_25_gram620_checked : box12112_25_gram620.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram616_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram620_run (by decide +kernel)

def box12112_25_gram616 : Tree 12 := .split 15 0x906393629271907191839362927191837063936290217683867360326130 2 8 (-83839848594067) box12112_25_gram617 box12112_25_gram620
private theorem box12112_25_gram616_checked : box12112_25_gram616.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram610_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram616_run box12112_25_gram616_left_eq box12112_25_gram616_right_eq box12112_25_gram617_checked box12112_25_gram620_checked

def box12112_25_gram610 : Tree 12 := .split 3 0x927142858132 3 6 (7890466666724) box12112_25_gram611 box12112_25_gram616
private theorem box12112_25_gram610_checked : box12112_25_gram610.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram606_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram610_run box12112_25_gram610_left_eq box12112_25_gram610_right_eq box12112_25_gram611_checked box12112_25_gram616_checked

def box12112_25_gram606 : Tree 12 := .split 1 0x7263 2 8 (-95180821442664) box12112_25_gram607 box12112_25_gram610
private theorem box12112_25_gram606_checked : box12112_25_gram606.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram596_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram606_run box12112_25_gram606_left_eq box12112_25_gram606_right_eq box12112_25_gram607_checked box12112_25_gram610_checked

def box12112_25_gram596 : Tree 12 := .split 1 0x7283 3 6 (-3903476362210) box12112_25_gram597 box12112_25_gram606
private theorem box12112_25_gram596_checked : box12112_25_gram596.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram595_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram596_run box12112_25_gram596_left_eq box12112_25_gram596_right_eq box12112_25_gram597_checked box12112_25_gram606_checked

private def box12112_25_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram595_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12112_25_gram621_run0 : Option (Grid 12) := box12112_25_gram621_run0Rows.map Grid.ofRows
private theorem box12112_25_gram621_run0_eq : (box12112_25_gram595_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132)) = box12112_25_gram621_run0 := by decide +kernel

private theorem box12112_25_gram621_run : box12112_25_gram595_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132) = box12112_25_gram621_run0 :=
  box12112_25_gram621_run0_eq

def box12112_25_gram621 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12112_25_gram621_checked : box12112_25_gram621.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram595_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram621_run (by decide +kernel)

def box12112_25_gram595 : Tree 12 := .split 5 0x51325120506365326032 2 8 (-72498875745469) box12112_25_gram596 box12112_25_gram621
private theorem box12112_25_gram595_checked : box12112_25_gram595.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram587_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram595_run box12112_25_gram595_left_eq box12112_25_gram595_right_eq box12112_25_gram596_checked box12112_25_gram621_checked

def box12112_25_gram587 : Tree 12 := .split 11 0x32102130421032102130321021303210213032102130 3 6 (-27491362420078) box12112_25_gram588 box12112_25_gram595
theorem box12112_25_gram587_checked : box12112_25_gram587.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram379_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram587_run box12112_25_gram587_left_eq box12112_25_gram587_right_eq box12112_25_gram588_checked box12112_25_gram595_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
