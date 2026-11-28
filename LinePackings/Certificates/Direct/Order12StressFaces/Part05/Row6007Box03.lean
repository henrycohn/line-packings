module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part05.Row6007Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part05.Row6007Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 6007 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box6007_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row6007Pattern row6007Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box6007_3_start : Option (Grid 12) := box6007_3_startRows.map Grid.ofRows
private theorem box6007_3_start_eq : (some (angleStart row6007Pattern row6007Cuts (204896190859312, 205265626766245))) = box6007_3_start := by decide +kernel

private def box6007_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_3_start.bind (run row6007Orientation.signs 8 0x2130321050626032326121303210326121303210b387326140312130321043a8a384b374b48387434371326121303210))).map Grid.toRows)
private def box6007_3_gram0_run0 : Option (Grid 12) := box6007_3_gram0_run0Rows.map Grid.ofRows
private theorem box6007_3_gram0_run0_eq : (box6007_3_start.bind (run row6007Orientation.signs 8 0x2130321050626032326121303210326121303210b387326140312130321043a8a384b374b48387434371326121303210)) = box6007_3_gram0_run0 := by decide +kernel

private def box6007_3_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_3_gram0_run0.bind (run row6007Orientation.signs 8 0x2130321050626032326121303210326121303210b387326140312130321043a8))).map Grid.toRows)
private def box6007_3_gram0_run8 : Option (Grid 12) := box6007_3_gram0_run8Rows.map Grid.ofRows
private theorem box6007_3_gram0_run8_eq : (box6007_3_gram0_run0.bind (run row6007Orientation.signs 8 0x2130321050626032326121303210326121303210b387326140312130321043a8)) = box6007_3_gram0_run8 := by decide +kernel

private def box6007_3_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_3_gram0_run8.bind (run row6007Orientation.signs 8 0x21303210506260323261213032103261))).map Grid.toRows)
private def box6007_3_gram0_run16 : Option (Grid 12) := box6007_3_gram0_run16Rows.map Grid.ofRows
private theorem box6007_3_gram0_run16_eq : (box6007_3_gram0_run8.bind (run row6007Orientation.signs 8 0x21303210506260323261213032103261)) = box6007_3_gram0_run16 := by decide +kernel

private theorem box6007_3_gram0_run : box6007_3_start.bind (run row6007Orientation.signs 24 0x2130321050626032326121303210326121303210b387326140312130321043a8a384b374b48387434371326121303210) = box6007_3_gram0_run16 :=
  run_from_eq row6007Orientation.signs 8 16 0x2130321050626032326121303210326121303210b387326140312130321043a8a384b374b48387434371326121303210 box6007_3_gram0_run0_eq (run_from_eq row6007Orientation.signs 8 8 0x2130321050626032326121303210326121303210b387326140312130321043a8 box6007_3_gram0_run8_eq (box6007_3_gram0_run16_eq))

private def box6007_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6007Orientation.signs box6007_3_gram0_run16 0 0 1 5 (47038783011695) false).map Grid.toRows)
private def box6007_3_gram0_left : Option (Grid 12) := box6007_3_gram0_leftRows.map Grid.ofRows
private theorem box6007_3_gram0_left_eq : splitChild? row6007Orientation.signs box6007_3_gram0_run16 0 0 1 5 (47038783011695) false = box6007_3_gram0_left := by decide +kernel

private def box6007_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6007Orientation.signs box6007_3_gram0_run16 0 0 1 5 (47038783011695) true).map Grid.toRows)
private def box6007_3_gram0_right : Option (Grid 12) := box6007_3_gram0_rightRows.map Grid.ofRows
private theorem box6007_3_gram0_right_eq : splitChild? row6007Orientation.signs box6007_3_gram0_run16 0 0 1 5 (47038783011695) true = box6007_3_gram0_right := by decide +kernel

private def box6007_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_3_gram0_left.bind (run row6007Orientation.signs 8 0x754054835341321085a3519253b7754021303210546132615341504121305192326121303210))).map Grid.toRows)
private def box6007_3_gram1_run0 : Option (Grid 12) := box6007_3_gram1_run0Rows.map Grid.ofRows
private theorem box6007_3_gram1_run0_eq : (box6007_3_gram0_left.bind (run row6007Orientation.signs 8 0x754054835341321085a3519253b7754021303210546132615341504121305192326121303210)) = box6007_3_gram1_run0 := by decide +kernel

private def box6007_3_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_3_gram1_run0.bind (run row6007Orientation.signs 8 0x754054835341321085a3519253b77540213032105461))).map Grid.toRows)
private def box6007_3_gram1_run8 : Option (Grid 12) := box6007_3_gram1_run8Rows.map Grid.ofRows
private theorem box6007_3_gram1_run8_eq : (box6007_3_gram1_run0.bind (run row6007Orientation.signs 8 0x754054835341321085a3519253b77540213032105461)) = box6007_3_gram1_run8 := by decide +kernel

private def box6007_3_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_3_gram1_run8.bind (run row6007Orientation.signs 3 0x754054835341))).map Grid.toRows)
private def box6007_3_gram1_run16 : Option (Grid 12) := box6007_3_gram1_run16Rows.map Grid.ofRows
private theorem box6007_3_gram1_run16_eq : (box6007_3_gram1_run8.bind (run row6007Orientation.signs 3 0x754054835341)) = box6007_3_gram1_run16 := by decide +kernel

private theorem box6007_3_gram1_run : box6007_3_gram0_left.bind (run row6007Orientation.signs 19 0x754054835341321085a3519253b7754021303210546132615341504121305192326121303210) = box6007_3_gram1_run16 :=
  run_from_eq row6007Orientation.signs 8 11 0x754054835341321085a3519253b7754021303210546132615341504121305192326121303210 box6007_3_gram1_run0_eq (run_from_eq row6007Orientation.signs 8 3 0x754054835341321085a3519253b77540213032105461 box6007_3_gram1_run8_eq (box6007_3_gram1_run16_eq))

private def box6007_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6007Orientation.signs box6007_3_gram1_run16 0 0 10 11 (153330923313838) false).map Grid.toRows)
private def box6007_3_gram1_left : Option (Grid 12) := box6007_3_gram1_leftRows.map Grid.ofRows
private theorem box6007_3_gram1_left_eq : splitChild? row6007Orientation.signs box6007_3_gram1_run16 0 0 10 11 (153330923313838) false = box6007_3_gram1_left := by decide +kernel

private def box6007_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6007Orientation.signs box6007_3_gram1_run16 0 0 10 11 (153330923313838) true).map Grid.toRows)
private def box6007_3_gram1_right : Option (Grid 12) := box6007_3_gram1_rightRows.map Grid.ofRows
private theorem box6007_3_gram1_right_eq : splitChild? row6007Orientation.signs box6007_3_gram1_run16 0 0 10 11 (153330923313838) true = box6007_3_gram1_right := by decide +kernel

private def box6007_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_3_gram1_left.bind (run row6007Orientation.signs 8 0x53b7b38787435341b3a843a8a3b7b387ba53a8438743519253412130b3a843a8a3b753b7b3a7b387ba53a8438743534143a8a3b753b7b3a7ba53))).map Grid.toRows)
private def box6007_3_gram2_run0 : Option (Grid 12) := box6007_3_gram2_run0Rows.map Grid.ofRows
private theorem box6007_3_gram2_run0_eq : (box6007_3_gram1_left.bind (run row6007Orientation.signs 8 0x53b7b38787435341b3a843a8a3b7b387ba53a8438743519253412130b3a843a8a3b753b7b3a7b387ba53a8438743534143a8a3b753b7b3a7ba53)) = box6007_3_gram2_run0 := by decide +kernel

private def box6007_3_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_3_gram2_run0.bind (run row6007Orientation.signs 8 0x53b7b38787435341b3a843a8a3b7b387ba53a8438743519253412130b3a843a8a3b753b7b3a7b387ba53))).map Grid.toRows)
private def box6007_3_gram2_run8 : Option (Grid 12) := box6007_3_gram2_run8Rows.map Grid.ofRows
private theorem box6007_3_gram2_run8_eq : (box6007_3_gram2_run0.bind (run row6007Orientation.signs 8 0x53b7b38787435341b3a843a8a3b7b387ba53a8438743519253412130b3a843a8a3b753b7b3a7b387ba53)) = box6007_3_gram2_run8 := by decide +kernel

private def box6007_3_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_3_gram2_run8.bind (run row6007Orientation.signs 8 0x53b7b38787435341b3a843a8a3b7b387ba53a843874351925341))).map Grid.toRows)
private def box6007_3_gram2_run16 : Option (Grid 12) := box6007_3_gram2_run16Rows.map Grid.ofRows
private theorem box6007_3_gram2_run16_eq : (box6007_3_gram2_run8.bind (run row6007Orientation.signs 8 0x53b7b38787435341b3a843a8a3b7b387ba53a843874351925341)) = box6007_3_gram2_run16 := by decide +kernel

private def box6007_3_gram2_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_3_gram2_run16.bind (run row6007Orientation.signs 5 0x53b7b38787435341b3a8))).map Grid.toRows)
private def box6007_3_gram2_run24 : Option (Grid 12) := box6007_3_gram2_run24Rows.map Grid.ofRows
private theorem box6007_3_gram2_run24_eq : (box6007_3_gram2_run16.bind (run row6007Orientation.signs 5 0x53b7b38787435341b3a8)) = box6007_3_gram2_run24 := by decide +kernel

private theorem box6007_3_gram2_run : box6007_3_gram1_left.bind (run row6007Orientation.signs 29 0x53b7b38787435341b3a843a8a3b7b387ba53a8438743519253412130b3a843a8a3b753b7b3a7b387ba53a8438743534143a8a3b753b7b3a7ba53) = box6007_3_gram2_run24 :=
  run_from_eq row6007Orientation.signs 8 21 0x53b7b38787435341b3a843a8a3b7b387ba53a8438743519253412130b3a843a8a3b753b7b3a7b387ba53a8438743534143a8a3b753b7b3a7ba53 box6007_3_gram2_run0_eq (run_from_eq row6007Orientation.signs 8 13 0x53b7b38787435341b3a843a8a3b7b387ba53a8438743519253412130b3a843a8a3b753b7b3a7b387ba53 box6007_3_gram2_run8_eq (run_from_eq row6007Orientation.signs 8 5 0x53b7b38787435341b3a843a8a3b7b387ba53a843874351925341 box6007_3_gram2_run16_eq (box6007_3_gram2_run24_eq)))

def box6007_3_gram2 : Tree 12 := .close 29 0x53b7b38787435341b3a843a8a3b7b387ba53a8438743519253412130b3a843a8a3b753b7b3a7b387ba53a8438743534143a8a3b753b7b3a7ba53
private theorem box6007_3_gram2_checked : box6007_3_gram2.checkToFrom row6007Orientation.signs (fun _ => false) box6007_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box6007_3_gram2_run (by decide +kernel)

private def box6007_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_3_gram1_right.bind (run row6007Orientation.signs 2 0xb0a4ba53))).map Grid.toRows)
private def box6007_3_gram3_run0 : Option (Grid 12) := box6007_3_gram3_run0Rows.map Grid.ofRows
private theorem box6007_3_gram3_run0_eq : (box6007_3_gram1_right.bind (run row6007Orientation.signs 2 0xb0a4ba53)) = box6007_3_gram3_run0 := by decide +kernel

private theorem box6007_3_gram3_run : box6007_3_gram1_right.bind (run row6007Orientation.signs 2 0xb0a4ba53) = box6007_3_gram3_run0 :=
  box6007_3_gram3_run0_eq

def box6007_3_gram3 : Tree 12 := .close 2 0xb0a4ba53
private theorem box6007_3_gram3_checked : box6007_3_gram3.checkToFrom row6007Orientation.signs (fun _ => false) box6007_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box6007_3_gram3_run (by decide +kernel)

def box6007_3_gram1 : Tree 12 := .split 19 0x754054835341321085a3519253b7754021303210546132615341504121305192326121303210 10 11 (153330923313838) box6007_3_gram2 box6007_3_gram3
private theorem box6007_3_gram1_checked : box6007_3_gram1.checkToFrom row6007Orientation.signs (fun _ => false) box6007_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box6007_3_gram1_run box6007_3_gram1_left_eq box6007_3_gram1_right_eq box6007_3_gram2_checked box6007_3_gram3_checked

private def box6007_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_3_gram0_right.bind (run row6007Orientation.signs 5 0x21a52195a28351925120))).map Grid.toRows)
private def box6007_3_gram4_run0 : Option (Grid 12) := box6007_3_gram4_run0Rows.map Grid.ofRows
private theorem box6007_3_gram4_run0_eq : (box6007_3_gram0_right.bind (run row6007Orientation.signs 5 0x21a52195a28351925120)) = box6007_3_gram4_run0 := by decide +kernel

private theorem box6007_3_gram4_run : box6007_3_gram0_right.bind (run row6007Orientation.signs 5 0x21a52195a28351925120) = box6007_3_gram4_run0 :=
  box6007_3_gram4_run0_eq

def box6007_3_gram4 : Tree 12 := .close 5 0x21a52195a28351925120
private theorem box6007_3_gram4_checked : box6007_3_gram4.checkToFrom row6007Orientation.signs (fun _ => false) box6007_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box6007_3_gram4_run (by decide +kernel)

def box6007_3_gram0 : Tree 12 := .split 24 0x2130321050626032326121303210326121303210b387326140312130321043a8a384b374b48387434371326121303210 1 5 (47038783011695) box6007_3_gram1 box6007_3_gram4
private theorem box6007_3_gram0_checked : box6007_3_gram0.checkToFrom row6007Orientation.signs (fun _ => false) box6007_3_start = true :=
  Tree.checkToFrom_split_eq box6007_3_gram0_run box6007_3_gram0_left_eq box6007_3_gram0_right_eq box6007_3_gram1_checked box6007_3_gram4_checked

def box6007_3 : CoherenceTree 12 := .box box6007_3_gram0

theorem box6007_3_checked : box6007_3.withAngles row6007Pattern row6007Orientation.signs row6007Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row6007Pattern) (s := row6007Orientation.signs) (cuts := row6007Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box6007_3_gram0)
    box6007_3_start_eq box6007_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
