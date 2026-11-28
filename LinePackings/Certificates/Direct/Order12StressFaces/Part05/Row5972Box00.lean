module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part05.Row5972Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part05.Row5972Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5972 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5972_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5972Pattern row5972Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box5972_0_start : Option (Grid 12) := box5972_0_startRows.map Grid.ofRows
private theorem box5972_0_start_eq : (some (angleStart row5972Pattern row5972Cuts (203787883138514, 205265626766245))) = box5972_0_start := by decide +kernel

private def box5972_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5972_0_start.bind (run row5972Orientation.signs 8 0xb19221702130321095bab6a8b1637143))).map Grid.toRows)
private def box5972_0_gram0_run0 : Option (Grid 12) := box5972_0_gram0_run0Rows.map Grid.ofRows
private theorem box5972_0_gram0_run0_eq : (box5972_0_start.bind (run row5972Orientation.signs 8 0xb19221702130321095bab6a8b1637143)) = box5972_0_gram0_run0 := by decide +kernel

private theorem box5972_0_gram0_run : box5972_0_start.bind (run row5972Orientation.signs 8 0xb19221702130321095bab6a8b1637143) = box5972_0_gram0_run0 :=
  box5972_0_gram0_run0_eq

private def box5972_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5972Orientation.signs box5972_0_gram0_run0 0 0 5 9 (120726841801685) false).map Grid.toRows)
private def box5972_0_gram0_left : Option (Grid 12) := box5972_0_gram0_leftRows.map Grid.ofRows
private theorem box5972_0_gram0_left_eq : splitChild? row5972Orientation.signs box5972_0_gram0_run0 0 0 5 9 (120726841801685) false = box5972_0_gram0_left := by decide +kernel

private def box5972_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5972Orientation.signs box5972_0_gram0_run0 0 0 5 9 (120726841801685) true).map Grid.toRows)
private def box5972_0_gram0_right : Option (Grid 12) := box5972_0_gram0_rightRows.map Grid.ofRows
private theorem box5972_0_gram0_right_eq : splitChild? row5972Orientation.signs box5972_0_gram0_run0 0 0 5 9 (120726841801685) true = box5972_0_gram0_right := by decide +kernel

private def box5972_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5972_0_gram0_left.bind (run row5972Orientation.signs 8 0x3210b3878743437121303210329793b5b387874371924371))).map Grid.toRows)
private def box5972_0_gram1_run0 : Option (Grid 12) := box5972_0_gram1_run0Rows.map Grid.ofRows
private theorem box5972_0_gram1_run0_eq : (box5972_0_gram0_left.bind (run row5972Orientation.signs 8 0x3210b3878743437121303210329793b5b387874371924371)) = box5972_0_gram1_run0 := by decide +kernel

private def box5972_0_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5972_0_gram1_run0.bind (run row5972Orientation.signs 4 0x3210b38787434371))).map Grid.toRows)
private def box5972_0_gram1_run8 : Option (Grid 12) := box5972_0_gram1_run8Rows.map Grid.ofRows
private theorem box5972_0_gram1_run8_eq : (box5972_0_gram1_run0.bind (run row5972Orientation.signs 4 0x3210b38787434371)) = box5972_0_gram1_run8 := by decide +kernel

private theorem box5972_0_gram1_run : box5972_0_gram0_left.bind (run row5972Orientation.signs 12 0x3210b3878743437121303210329793b5b387874371924371) = box5972_0_gram1_run8 :=
  run_from_eq row5972Orientation.signs 8 4 0x3210b3878743437121303210329793b5b387874371924371 box5972_0_gram1_run0_eq (box5972_0_gram1_run8_eq)

private def box5972_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5972Orientation.signs box5972_0_gram1_run8 0 0 5 9 (80168047680566) false).map Grid.toRows)
private def box5972_0_gram1_left : Option (Grid 12) := box5972_0_gram1_leftRows.map Grid.ofRows
private theorem box5972_0_gram1_left_eq : splitChild? row5972Orientation.signs box5972_0_gram1_run8 0 0 5 9 (80168047680566) false = box5972_0_gram1_left := by decide +kernel

private def box5972_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5972Orientation.signs box5972_0_gram1_run8 0 0 5 9 (80168047680566) true).map Grid.toRows)
private def box5972_0_gram1_right : Option (Grid 12) := box5972_0_gram1_rightRows.map Grid.ofRows
private theorem box5972_0_gram1_right_eq : splitChild? row5972Orientation.signs box5972_0_gram1_run8 0 0 5 9 (80168047680566) true = box5972_0_gram1_right := by decide +kernel

private def box5972_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5972_0_gram1_left.bind (run row5972Orientation.signs 6 0x32b772b5b395b295b2612130))).map Grid.toRows)
private def box5972_0_gram2_run0 : Option (Grid 12) := box5972_0_gram2_run0Rows.map Grid.ofRows
private theorem box5972_0_gram2_run0_eq : (box5972_0_gram1_left.bind (run row5972Orientation.signs 6 0x32b772b5b395b295b2612130)) = box5972_0_gram2_run0 := by decide +kernel

private theorem box5972_0_gram2_run : box5972_0_gram1_left.bind (run row5972Orientation.signs 6 0x32b772b5b395b295b2612130) = box5972_0_gram2_run0 :=
  box5972_0_gram2_run0_eq

def box5972_0_gram2 : Tree 12 := .close 6 0x32b772b5b395b295b2612130
private theorem box5972_0_gram2_checked : box5972_0_gram2.checkToFrom row5972Orientation.signs (fun _ => false) box5972_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box5972_0_gram2_run (by decide +kernel)

private def box5972_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5972_0_gram1_right.bind (run row5972Orientation.signs 8 0x92b3b3929372926192512130321072b532b591a4a15451925142b2912130321042b882b632b5b295b265b2914251652121303210a1b951b9b4a954a951b73297b19693b5b395b975659271922130))).map Grid.toRows)
private def box5972_0_gram3_run0 : Option (Grid 12) := box5972_0_gram3_run0Rows.map Grid.ofRows
private theorem box5972_0_gram3_run0_eq : (box5972_0_gram1_right.bind (run row5972Orientation.signs 8 0x92b3b3929372926192512130321072b532b591a4a15451925142b2912130321042b882b632b5b295b265b2914251652121303210a1b951b9b4a954a951b73297b19693b5b395b975659271922130)) = box5972_0_gram3_run0 := by decide +kernel

private def box5972_0_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5972_0_gram3_run0.bind (run row5972Orientation.signs 8 0x92b3b3929372926192512130321072b532b591a4a15451925142b2912130321042b882b632b5b295b265b2914251652121303210a1b951b9b4a954a951b7))).map Grid.toRows)
private def box5972_0_gram3_run8 : Option (Grid 12) := box5972_0_gram3_run8Rows.map Grid.ofRows
private theorem box5972_0_gram3_run8_eq : (box5972_0_gram3_run0.bind (run row5972Orientation.signs 8 0x92b3b3929372926192512130321072b532b591a4a15451925142b2912130321042b882b632b5b295b265b2914251652121303210a1b951b9b4a954a951b7)) = box5972_0_gram3_run8 := by decide +kernel

private def box5972_0_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5972_0_gram3_run8.bind (run row5972Orientation.signs 8 0x92b3b3929372926192512130321072b532b591a4a15451925142b2912130321042b882b632b5b295b265b2914251))).map Grid.toRows)
private def box5972_0_gram3_run16 : Option (Grid 12) := box5972_0_gram3_run16Rows.map Grid.ofRows
private theorem box5972_0_gram3_run16_eq : (box5972_0_gram3_run8.bind (run row5972Orientation.signs 8 0x92b3b3929372926192512130321072b532b591a4a15451925142b2912130321042b882b632b5b295b265b2914251)) = box5972_0_gram3_run16 := by decide +kernel

private def box5972_0_gram3_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5972_0_gram3_run16.bind (run row5972Orientation.signs 8 0x92b3b3929372926192512130321072b532b591a4a15451925142b2912130))).map Grid.toRows)
private def box5972_0_gram3_run24 : Option (Grid 12) := box5972_0_gram3_run24Rows.map Grid.ofRows
private theorem box5972_0_gram3_run24_eq : (box5972_0_gram3_run16.bind (run row5972Orientation.signs 8 0x92b3b3929372926192512130321072b532b591a4a15451925142b2912130)) = box5972_0_gram3_run24 := by decide +kernel

private def box5972_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5972_0_gram3_run24.bind (run row5972Orientation.signs 7 0x92b3b39293729261925121303210))).map Grid.toRows)
private def box5972_0_gram3_run32 : Option (Grid 12) := box5972_0_gram3_run32Rows.map Grid.ofRows
private theorem box5972_0_gram3_run32_eq : (box5972_0_gram3_run24.bind (run row5972Orientation.signs 7 0x92b3b39293729261925121303210)) = box5972_0_gram3_run32 := by decide +kernel

private theorem box5972_0_gram3_run : box5972_0_gram1_right.bind (run row5972Orientation.signs 39 0x92b3b3929372926192512130321072b532b591a4a15451925142b2912130321042b882b632b5b295b265b2914251652121303210a1b951b9b4a954a951b73297b19693b5b395b975659271922130) = box5972_0_gram3_run32 :=
  run_from_eq row5972Orientation.signs 8 31 0x92b3b3929372926192512130321072b532b591a4a15451925142b2912130321042b882b632b5b295b265b2914251652121303210a1b951b9b4a954a951b73297b19693b5b395b975659271922130 box5972_0_gram3_run0_eq (run_from_eq row5972Orientation.signs 8 23 0x92b3b3929372926192512130321072b532b591a4a15451925142b2912130321042b882b632b5b295b265b2914251652121303210a1b951b9b4a954a951b7 box5972_0_gram3_run8_eq (run_from_eq row5972Orientation.signs 8 15 0x92b3b3929372926192512130321072b532b591a4a15451925142b2912130321042b882b632b5b295b265b2914251 box5972_0_gram3_run16_eq (run_from_eq row5972Orientation.signs 8 7 0x92b3b3929372926192512130321072b532b591a4a15451925142b2912130 box5972_0_gram3_run24_eq (box5972_0_gram3_run32_eq))))

def box5972_0_gram3 : Tree 12 := .close 39 0x92b3b3929372926192512130321072b532b591a4a15451925142b2912130321042b882b632b5b295b265b2914251652121303210a1b951b9b4a954a951b73297b19693b5b395b975659271922130
private theorem box5972_0_gram3_checked : box5972_0_gram3.checkToFrom row5972Orientation.signs (fun _ => false) box5972_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box5972_0_gram3_run (by decide +kernel)

def box5972_0_gram1 : Tree 12 := .split 12 0x3210b3878743437121303210329793b5b387874371924371 5 9 (80168047680566) box5972_0_gram2 box5972_0_gram3
private theorem box5972_0_gram1_checked : box5972_0_gram1.checkToFrom row5972Orientation.signs (fun _ => false) box5972_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box5972_0_gram1_run box5972_0_gram1_left_eq box5972_0_gram1_right_eq box5972_0_gram2_checked box5972_0_gram3_checked

private def box5972_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5972_0_gram0_right.bind (run row5972Orientation.signs 4 0x94a554a995a454a9))).map Grid.toRows)
private def box5972_0_gram4_run0 : Option (Grid 12) := box5972_0_gram4_run0Rows.map Grid.ofRows
private theorem box5972_0_gram4_run0_eq : (box5972_0_gram0_right.bind (run row5972Orientation.signs 4 0x94a554a995a454a9)) = box5972_0_gram4_run0 := by decide +kernel

private theorem box5972_0_gram4_run : box5972_0_gram0_right.bind (run row5972Orientation.signs 4 0x94a554a995a454a9) = box5972_0_gram4_run0 :=
  box5972_0_gram4_run0_eq

def box5972_0_gram4 : Tree 12 := .close 4 0x94a554a995a454a9
private theorem box5972_0_gram4_checked : box5972_0_gram4.checkToFrom row5972Orientation.signs (fun _ => false) box5972_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box5972_0_gram4_run (by decide +kernel)

def box5972_0_gram0 : Tree 12 := .split 8 0xb19221702130321095bab6a8b1637143 5 9 (120726841801685) box5972_0_gram1 box5972_0_gram4
private theorem box5972_0_gram0_checked : box5972_0_gram0.checkToFrom row5972Orientation.signs (fun _ => false) box5972_0_start = true :=
  Tree.checkToFrom_split_eq box5972_0_gram0_run box5972_0_gram0_left_eq box5972_0_gram0_right_eq box5972_0_gram1_checked box5972_0_gram4_checked

def box5972_0 : CoherenceTree 12 := .box box5972_0_gram0

theorem box5972_0_checked : box5972_0.withAngles row5972Pattern row5972Orientation.signs row5972Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5972Pattern) (s := row5972Orientation.signs) (cuts := row5972Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box5972_0_gram0)
    box5972_0_start_eq box5972_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
