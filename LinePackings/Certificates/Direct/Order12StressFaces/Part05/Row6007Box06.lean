module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part05.Row6007Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part05.Row6007Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 6007 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box6007_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row6007Pattern row6007Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box6007_6_start : Option (Grid 12) := box6007_6_startRows.map Grid.ofRows
private theorem box6007_6_start_eq : (some (angleStart row6007Pattern row6007Cuts (206004498580110, 206373934487043))) = box6007_6_start := by decide +kernel

private def box6007_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_6_start.bind (run row6007Orientation.signs 8 0x50626032326121303210b374a174b4837183326121303210819698a4986432612130321064a9b387a69487438143326140312130321064a964a843a8a384a184b3748173a8437143437132612130))).map Grid.toRows)
private def box6007_6_gram0_run0 : Option (Grid 12) := box6007_6_gram0_run0Rows.map Grid.ofRows
private theorem box6007_6_gram0_run0_eq : (box6007_6_start.bind (run row6007Orientation.signs 8 0x50626032326121303210b374a174b4837183326121303210819698a4986432612130321064a9b387a69487438143326140312130321064a964a843a8a384a184b3748173a8437143437132612130)) = box6007_6_gram0_run0 := by decide +kernel

private def box6007_6_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_6_gram0_run0.bind (run row6007Orientation.signs 8 0x50626032326121303210b374a174b4837183326121303210819698a4986432612130321064a9b387a69487438143326140312130321064a964a843a8a384))).map Grid.toRows)
private def box6007_6_gram0_run8 : Option (Grid 12) := box6007_6_gram0_run8Rows.map Grid.ofRows
private theorem box6007_6_gram0_run8_eq : (box6007_6_gram0_run0.bind (run row6007Orientation.signs 8 0x50626032326121303210b374a174b4837183326121303210819698a4986432612130321064a9b387a69487438143326140312130321064a964a843a8a384)) = box6007_6_gram0_run8 := by decide +kernel

private def box6007_6_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_6_gram0_run8.bind (run row6007Orientation.signs 8 0x50626032326121303210b374a174b4837183326121303210819698a4986432612130321064a9b387a69487438143))).map Grid.toRows)
private def box6007_6_gram0_run16 : Option (Grid 12) := box6007_6_gram0_run16Rows.map Grid.ofRows
private theorem box6007_6_gram0_run16_eq : (box6007_6_gram0_run8.bind (run row6007Orientation.signs 8 0x50626032326121303210b374a174b4837183326121303210819698a4986432612130321064a9b387a69487438143)) = box6007_6_gram0_run16 := by decide +kernel

private def box6007_6_gram0_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_6_gram0_run16.bind (run row6007Orientation.signs 8 0x50626032326121303210b374a174b4837183326121303210819698a49864))).map Grid.toRows)
private def box6007_6_gram0_run24 : Option (Grid 12) := box6007_6_gram0_run24Rows.map Grid.ofRows
private theorem box6007_6_gram0_run24_eq : (box6007_6_gram0_run16.bind (run row6007Orientation.signs 8 0x50626032326121303210b374a174b4837183326121303210819698a49864)) = box6007_6_gram0_run24 := by decide +kernel

private def box6007_6_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_6_gram0_run24.bind (run row6007Orientation.signs 7 0x50626032326121303210b374a174))).map Grid.toRows)
private def box6007_6_gram0_run32 : Option (Grid 12) := box6007_6_gram0_run32Rows.map Grid.ofRows
private theorem box6007_6_gram0_run32_eq : (box6007_6_gram0_run24.bind (run row6007Orientation.signs 7 0x50626032326121303210b374a174)) = box6007_6_gram0_run32 := by decide +kernel

private theorem box6007_6_gram0_run : box6007_6_start.bind (run row6007Orientation.signs 39 0x50626032326121303210b374a174b4837183326121303210819698a4986432612130321064a9b387a69487438143326140312130321064a964a843a8a384a184b3748173a8437143437132612130) = box6007_6_gram0_run32 :=
  run_from_eq row6007Orientation.signs 8 31 0x50626032326121303210b374a174b4837183326121303210819698a4986432612130321064a9b387a69487438143326140312130321064a964a843a8a384a184b3748173a8437143437132612130 box6007_6_gram0_run0_eq (run_from_eq row6007Orientation.signs 8 23 0x50626032326121303210b374a174b4837183326121303210819698a4986432612130321064a9b387a69487438143326140312130321064a964a843a8a384 box6007_6_gram0_run8_eq (run_from_eq row6007Orientation.signs 8 15 0x50626032326121303210b374a174b4837183326121303210819698a4986432612130321064a9b387a69487438143 box6007_6_gram0_run16_eq (run_from_eq row6007Orientation.signs 8 7 0x50626032326121303210b374a174b4837183326121303210819698a49864 box6007_6_gram0_run24_eq (box6007_6_gram0_run32_eq))))

private def box6007_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6007Orientation.signs box6007_6_gram0_run32 0 0 1 5 (51955801705730) false).map Grid.toRows)
private def box6007_6_gram0_left : Option (Grid 12) := box6007_6_gram0_leftRows.map Grid.ofRows
private theorem box6007_6_gram0_left_eq : splitChild? row6007Orientation.signs box6007_6_gram0_run32 0 0 1 5 (51955801705730) false = box6007_6_gram0_left := by decide +kernel

private def box6007_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6007Orientation.signs box6007_6_gram0_run32 0 0 1 5 (51955801705730) true).map Grid.toRows)
private def box6007_6_gram0_right : Option (Grid 12) := box6007_6_gram0_rightRows.map Grid.ofRows
private theorem box6007_6_gram0_right_eq : splitChild? row6007Orientation.signs box6007_6_gram0_run32 0 0 1 5 (51955801705730) true = box6007_6_gram0_right := by decide +kernel

private def box6007_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_6_gram0_left.bind (run row6007Orientation.signs 8 0x754053b750745483534175403210507485a354835192534150412130321053b785a35192326175402130321053b754613261534150417540213032105192546132615041213032105192))).map Grid.toRows)
private def box6007_6_gram1_run0 : Option (Grid 12) := box6007_6_gram1_run0Rows.map Grid.ofRows
private theorem box6007_6_gram1_run0_eq : (box6007_6_gram0_left.bind (run row6007Orientation.signs 8 0x754053b750745483534175403210507485a354835192534150412130321053b785a35192326175402130321053b754613261534150417540213032105192546132615041213032105192)) = box6007_6_gram1_run0 := by decide +kernel

private def box6007_6_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_6_gram1_run0.bind (run row6007Orientation.signs 8 0x754053b750745483534175403210507485a354835192534150412130321053b785a35192326175402130321053b7546132615341504175402130))).map Grid.toRows)
private def box6007_6_gram1_run8 : Option (Grid 12) := box6007_6_gram1_run8Rows.map Grid.ofRows
private theorem box6007_6_gram1_run8_eq : (box6007_6_gram1_run0.bind (run row6007Orientation.signs 8 0x754053b750745483534175403210507485a354835192534150412130321053b785a35192326175402130321053b7546132615341504175402130)) = box6007_6_gram1_run8 := by decide +kernel

private def box6007_6_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_6_gram1_run8.bind (run row6007Orientation.signs 8 0x754053b750745483534175403210507485a354835192534150412130321053b785a35192326175402130))).map Grid.toRows)
private def box6007_6_gram1_run16 : Option (Grid 12) := box6007_6_gram1_run16Rows.map Grid.ofRows
private theorem box6007_6_gram1_run16_eq : (box6007_6_gram1_run8.bind (run row6007Orientation.signs 8 0x754053b750745483534175403210507485a354835192534150412130321053b785a35192326175402130)) = box6007_6_gram1_run16 := by decide +kernel

private def box6007_6_gram1_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_6_gram1_run16.bind (run row6007Orientation.signs 8 0x754053b750745483534175403210507485a35483519253415041))).map Grid.toRows)
private def box6007_6_gram1_run24 : Option (Grid 12) := box6007_6_gram1_run24Rows.map Grid.ofRows
private theorem box6007_6_gram1_run24_eq : (box6007_6_gram1_run16.bind (run row6007Orientation.signs 8 0x754053b750745483534175403210507485a35483519253415041)) = box6007_6_gram1_run24 := by decide +kernel

private def box6007_6_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_6_gram1_run24.bind (run row6007Orientation.signs 5 0x754053b7507454835341))).map Grid.toRows)
private def box6007_6_gram1_run32 : Option (Grid 12) := box6007_6_gram1_run32Rows.map Grid.ofRows
private theorem box6007_6_gram1_run32_eq : (box6007_6_gram1_run24.bind (run row6007Orientation.signs 5 0x754053b7507454835341)) = box6007_6_gram1_run32 := by decide +kernel

private theorem box6007_6_gram1_run : box6007_6_gram0_left.bind (run row6007Orientation.signs 37 0x754053b750745483534175403210507485a354835192534150412130321053b785a35192326175402130321053b754613261534150417540213032105192546132615041213032105192) = box6007_6_gram1_run32 :=
  run_from_eq row6007Orientation.signs 8 29 0x754053b750745483534175403210507485a354835192534150412130321053b785a35192326175402130321053b754613261534150417540213032105192546132615041213032105192 box6007_6_gram1_run0_eq (run_from_eq row6007Orientation.signs 8 21 0x754053b750745483534175403210507485a354835192534150412130321053b785a35192326175402130321053b7546132615341504175402130 box6007_6_gram1_run8_eq (run_from_eq row6007Orientation.signs 8 13 0x754053b750745483534175403210507485a354835192534150412130321053b785a35192326175402130 box6007_6_gram1_run16_eq (run_from_eq row6007Orientation.signs 8 5 0x754053b750745483534175403210507485a35483519253415041 box6007_6_gram1_run24_eq (box6007_6_gram1_run32_eq))))

private def box6007_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6007Orientation.signs box6007_6_gram1_run32 0 0 10 11 (154042354658972) false).map Grid.toRows)
private def box6007_6_gram1_left : Option (Grid 12) := box6007_6_gram1_leftRows.map Grid.ofRows
private theorem box6007_6_gram1_left_eq : splitChild? row6007Orientation.signs box6007_6_gram1_run32 0 0 10 11 (154042354658972) false = box6007_6_gram1_left := by decide +kernel

private def box6007_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6007Orientation.signs box6007_6_gram1_run32 0 0 10 11 (154042354658972) true).map Grid.toRows)
private def box6007_6_gram1_right : Option (Grid 12) := box6007_6_gram1_rightRows.map Grid.ofRows
private theorem box6007_6_gram1_right_eq : splitChild? row6007Orientation.signs box6007_6_gram1_run32 0 0 10 11 (154042354658972) true = box6007_6_gram1_right := by decide +kernel

private def box6007_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_6_gram1_left.bind (run row6007Orientation.signs 8 0x405350929052405143a8a3b753b7b3a75074905454839063ba53935240319321213075baa3b753b7b3a7b38751a4a18485a3ba538743534175ba43a8a3b753b7b3a7ba53))).map Grid.toRows)
private def box6007_6_gram2_run0 : Option (Grid 12) := box6007_6_gram2_run0Rows.map Grid.ofRows
private theorem box6007_6_gram2_run0_eq : (box6007_6_gram1_left.bind (run row6007Orientation.signs 8 0x405350929052405143a8a3b753b7b3a75074905454839063ba53935240319321213075baa3b753b7b3a7b38751a4a18485a3ba538743534175ba43a8a3b753b7b3a7ba53)) = box6007_6_gram2_run0 := by decide +kernel

private def box6007_6_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_6_gram2_run0.bind (run row6007Orientation.signs 8 0x405350929052405143a8a3b753b7b3a75074905454839063ba53935240319321213075baa3b753b7b3a7b38751a4a18485a3ba53))).map Grid.toRows)
private def box6007_6_gram2_run8 : Option (Grid 12) := box6007_6_gram2_run8Rows.map Grid.ofRows
private theorem box6007_6_gram2_run8_eq : (box6007_6_gram2_run0.bind (run row6007Orientation.signs 8 0x405350929052405143a8a3b753b7b3a75074905454839063ba53935240319321213075baa3b753b7b3a7b38751a4a18485a3ba53)) = box6007_6_gram2_run8 := by decide +kernel

private def box6007_6_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_6_gram2_run8.bind (run row6007Orientation.signs 8 0x405350929052405143a8a3b753b7b3a75074905454839063ba53935240319321213075ba))).map Grid.toRows)
private def box6007_6_gram2_run16 : Option (Grid 12) := box6007_6_gram2_run16Rows.map Grid.ofRows
private theorem box6007_6_gram2_run16_eq : (box6007_6_gram2_run8.bind (run row6007Orientation.signs 8 0x405350929052405143a8a3b753b7b3a75074905454839063ba53935240319321213075ba)) = box6007_6_gram2_run16 := by decide +kernel

private def box6007_6_gram2_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_6_gram2_run16.bind (run row6007Orientation.signs 8 0x405350929052405143a8a3b753b7b3a750749054))).map Grid.toRows)
private def box6007_6_gram2_run24 : Option (Grid 12) := box6007_6_gram2_run24Rows.map Grid.ofRows
private theorem box6007_6_gram2_run24_eq : (box6007_6_gram2_run16.bind (run row6007Orientation.signs 8 0x405350929052405143a8a3b753b7b3a750749054)) = box6007_6_gram2_run24 := by decide +kernel

private def box6007_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_6_gram2_run24.bind (run row6007Orientation.signs 2 0x40535092))).map Grid.toRows)
private def box6007_6_gram2_run32 : Option (Grid 12) := box6007_6_gram2_run32Rows.map Grid.ofRows
private theorem box6007_6_gram2_run32_eq : (box6007_6_gram2_run24.bind (run row6007Orientation.signs 2 0x40535092)) = box6007_6_gram2_run32 := by decide +kernel

private theorem box6007_6_gram2_run : box6007_6_gram1_left.bind (run row6007Orientation.signs 34 0x405350929052405143a8a3b753b7b3a75074905454839063ba53935240319321213075baa3b753b7b3a7b38751a4a18485a3ba538743534175ba43a8a3b753b7b3a7ba53) = box6007_6_gram2_run32 :=
  run_from_eq row6007Orientation.signs 8 26 0x405350929052405143a8a3b753b7b3a75074905454839063ba53935240319321213075baa3b753b7b3a7b38751a4a18485a3ba538743534175ba43a8a3b753b7b3a7ba53 box6007_6_gram2_run0_eq (run_from_eq row6007Orientation.signs 8 18 0x405350929052405143a8a3b753b7b3a75074905454839063ba53935240319321213075baa3b753b7b3a7b38751a4a18485a3ba53 box6007_6_gram2_run8_eq (run_from_eq row6007Orientation.signs 8 10 0x405350929052405143a8a3b753b7b3a75074905454839063ba53935240319321213075ba box6007_6_gram2_run16_eq (run_from_eq row6007Orientation.signs 8 2 0x405350929052405143a8a3b753b7b3a750749054 box6007_6_gram2_run24_eq (box6007_6_gram2_run32_eq))))

def box6007_6_gram2 : Tree 12 := .close 34 0x405350929052405143a8a3b753b7b3a75074905454839063ba53935240319321213075baa3b753b7b3a7b38751a4a18485a3ba538743534175ba43a8a3b753b7b3a7ba53
private theorem box6007_6_gram2_checked : box6007_6_gram2.checkToFrom row6007Orientation.signs (fun _ => false) box6007_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box6007_6_gram2_run (by decide +kernel)

private def box6007_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_6_gram1_right.bind (run row6007Orientation.signs 2 0xb0a4ba53))).map Grid.toRows)
private def box6007_6_gram3_run0 : Option (Grid 12) := box6007_6_gram3_run0Rows.map Grid.ofRows
private theorem box6007_6_gram3_run0_eq : (box6007_6_gram1_right.bind (run row6007Orientation.signs 2 0xb0a4ba53)) = box6007_6_gram3_run0 := by decide +kernel

private theorem box6007_6_gram3_run : box6007_6_gram1_right.bind (run row6007Orientation.signs 2 0xb0a4ba53) = box6007_6_gram3_run0 :=
  box6007_6_gram3_run0_eq

def box6007_6_gram3 : Tree 12 := .close 2 0xb0a4ba53
private theorem box6007_6_gram3_checked : box6007_6_gram3.checkToFrom row6007Orientation.signs (fun _ => false) box6007_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box6007_6_gram3_run (by decide +kernel)

def box6007_6_gram1 : Tree 12 := .split 37 0x754053b750745483534175403210507485a354835192534150412130321053b785a35192326175402130321053b754613261534150417540213032105192546132615041213032105192 10 11 (154042354658972) box6007_6_gram2 box6007_6_gram3
private theorem box6007_6_gram1_checked : box6007_6_gram1.checkToFrom row6007Orientation.signs (fun _ => false) box6007_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box6007_6_gram1_run box6007_6_gram1_left_eq box6007_6_gram1_right_eq box6007_6_gram2_checked box6007_6_gram3_checked

private def box6007_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_6_gram0_right.bind (run row6007Orientation.signs 8 0x21a52195a28351928291213051203210))).map Grid.toRows)
private def box6007_6_gram4_run0 : Option (Grid 12) := box6007_6_gram4_run0Rows.map Grid.ofRows
private theorem box6007_6_gram4_run0_eq : (box6007_6_gram0_right.bind (run row6007Orientation.signs 8 0x21a52195a28351928291213051203210)) = box6007_6_gram4_run0 := by decide +kernel

private theorem box6007_6_gram4_run : box6007_6_gram0_right.bind (run row6007Orientation.signs 8 0x21a52195a28351928291213051203210) = box6007_6_gram4_run0 :=
  box6007_6_gram4_run0_eq

def box6007_6_gram4 : Tree 12 := .close 8 0x21a52195a28351928291213051203210
private theorem box6007_6_gram4_checked : box6007_6_gram4.checkToFrom row6007Orientation.signs (fun _ => false) box6007_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box6007_6_gram4_run (by decide +kernel)

def box6007_6_gram0 : Tree 12 := .split 39 0x50626032326121303210b374a174b4837183326121303210819698a4986432612130321064a9b387a69487438143326140312130321064a964a843a8a384a184b3748173a8437143437132612130 1 5 (51955801705730) box6007_6_gram1 box6007_6_gram4
private theorem box6007_6_gram0_checked : box6007_6_gram0.checkToFrom row6007Orientation.signs (fun _ => false) box6007_6_start = true :=
  Tree.checkToFrom_split_eq box6007_6_gram0_run box6007_6_gram0_left_eq box6007_6_gram0_right_eq box6007_6_gram1_checked box6007_6_gram4_checked

def box6007_6 : CoherenceTree 12 := .box box6007_6_gram0

theorem box6007_6_checked : box6007_6.withAngles row6007Pattern row6007Orientation.signs row6007Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row6007Pattern) (s := row6007Orientation.signs) (cuts := row6007Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box6007_6_gram0)
    box6007_6_start_eq box6007_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
