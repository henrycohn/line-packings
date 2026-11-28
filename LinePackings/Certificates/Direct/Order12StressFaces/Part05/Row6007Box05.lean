module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part05.Row6007Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part05.Row6007Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 6007 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box6007_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row6007Pattern row6007Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box6007_5_start : Option (Grid 12) := box6007_5_startRows.map Grid.ofRows
private theorem box6007_5_start_eq : (some (angleStart row6007Pattern row6007Cuts (205635062673177, 206004498580110))) = box6007_5_start := by decide +kernel

private def box6007_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_5_start.bind (run row6007Orientation.signs 8 0x5062603221303210326121303210326121303210b387a184b374b48387438143326140312130321043a8a384b374a84332612130))).map Grid.toRows)
private def box6007_5_gram0_run0 : Option (Grid 12) := box6007_5_gram0_run0Rows.map Grid.ofRows
private theorem box6007_5_gram0_run0_eq : (box6007_5_start.bind (run row6007Orientation.signs 8 0x5062603221303210326121303210326121303210b387a184b374b48387438143326140312130321043a8a384b374a84332612130)) = box6007_5_gram0_run0 := by decide +kernel

private def box6007_5_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_5_gram0_run0.bind (run row6007Orientation.signs 8 0x5062603221303210326121303210326121303210b387a184b374b4838743814332614031))).map Grid.toRows)
private def box6007_5_gram0_run8 : Option (Grid 12) := box6007_5_gram0_run8Rows.map Grid.ofRows
private theorem box6007_5_gram0_run8_eq : (box6007_5_gram0_run0.bind (run row6007Orientation.signs 8 0x5062603221303210326121303210326121303210b387a184b374b4838743814332614031)) = box6007_5_gram0_run8 := by decide +kernel

private def box6007_5_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_5_gram0_run8.bind (run row6007Orientation.signs 8 0x5062603221303210326121303210326121303210))).map Grid.toRows)
private def box6007_5_gram0_run16 : Option (Grid 12) := box6007_5_gram0_run16Rows.map Grid.ofRows
private theorem box6007_5_gram0_run16_eq : (box6007_5_gram0_run8.bind (run row6007Orientation.signs 8 0x5062603221303210326121303210326121303210)) = box6007_5_gram0_run16 := by decide +kernel

private def box6007_5_gram0_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_5_gram0_run16.bind (run row6007Orientation.signs 2 0x50626032))).map Grid.toRows)
private def box6007_5_gram0_run24 : Option (Grid 12) := box6007_5_gram0_run24Rows.map Grid.ofRows
private theorem box6007_5_gram0_run24_eq : (box6007_5_gram0_run16.bind (run row6007Orientation.signs 2 0x50626032)) = box6007_5_gram0_run24 := by decide +kernel

private theorem box6007_5_gram0_run : box6007_5_start.bind (run row6007Orientation.signs 26 0x5062603221303210326121303210326121303210b387a184b374b48387438143326140312130321043a8a384b374a84332612130) = box6007_5_gram0_run24 :=
  run_from_eq row6007Orientation.signs 8 18 0x5062603221303210326121303210326121303210b387a184b374b48387438143326140312130321043a8a384b374a84332612130 box6007_5_gram0_run0_eq (run_from_eq row6007Orientation.signs 8 10 0x5062603221303210326121303210326121303210b387a184b374b4838743814332614031 box6007_5_gram0_run8_eq (run_from_eq row6007Orientation.signs 8 2 0x5062603221303210326121303210326121303210 box6007_5_gram0_run16_eq (box6007_5_gram0_run24_eq)))

private def box6007_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6007Orientation.signs box6007_5_gram0_run24 0 0 1 5 (50287622075491) false).map Grid.toRows)
private def box6007_5_gram0_left : Option (Grid 12) := box6007_5_gram0_leftRows.map Grid.ofRows
private theorem box6007_5_gram0_left_eq : splitChild? row6007Orientation.signs box6007_5_gram0_run24 0 0 1 5 (50287622075491) false = box6007_5_gram0_left := by decide +kernel

private def box6007_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6007Orientation.signs box6007_5_gram0_run24 0 0 1 5 (50287622075491) true).map Grid.toRows)
private def box6007_5_gram0_right : Option (Grid 12) := box6007_5_gram0_rightRows.map Grid.ofRows
private theorem box6007_5_gram0_right_eq : splitChild? row6007Orientation.signs box6007_5_gram0_run24 0 0 1 5 (50287622075491) true = box6007_5_gram0_right := by decide +kernel

private def box6007_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_5_gram0_left.bind (run row6007Orientation.signs 8 0xa29153b775405074a154548385a353415041321053b7519275402130548332612130321085a32130321053b73261534175402130546132615041519221303210))).map Grid.toRows)
private def box6007_5_gram1_run0 : Option (Grid 12) := box6007_5_gram1_run0Rows.map Grid.ofRows
private theorem box6007_5_gram1_run0_eq : (box6007_5_gram0_left.bind (run row6007Orientation.signs 8 0xa29153b775405074a154548385a353415041321053b7519275402130548332612130321085a32130321053b73261534175402130546132615041519221303210)) = box6007_5_gram1_run0 := by decide +kernel

private def box6007_5_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_5_gram1_run0.bind (run row6007Orientation.signs 8 0xa29153b775405074a154548385a353415041321053b7519275402130548332612130321085a32130321053b732615341))).map Grid.toRows)
private def box6007_5_gram1_run8 : Option (Grid 12) := box6007_5_gram1_run8Rows.map Grid.ofRows
private theorem box6007_5_gram1_run8_eq : (box6007_5_gram1_run0.bind (run row6007Orientation.signs 8 0xa29153b775405074a154548385a353415041321053b7519275402130548332612130321085a32130321053b732615341)) = box6007_5_gram1_run8 := by decide +kernel

private def box6007_5_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_5_gram1_run8.bind (run row6007Orientation.signs 8 0xa29153b775405074a154548385a353415041321053b751927540213054833261))).map Grid.toRows)
private def box6007_5_gram1_run16 : Option (Grid 12) := box6007_5_gram1_run16Rows.map Grid.ofRows
private theorem box6007_5_gram1_run16_eq : (box6007_5_gram1_run8.bind (run row6007Orientation.signs 8 0xa29153b775405074a154548385a353415041321053b751927540213054833261)) = box6007_5_gram1_run16 := by decide +kernel

private def box6007_5_gram1_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_5_gram1_run16.bind (run row6007Orientation.signs 8 0xa29153b775405074a154548385a35341))).map Grid.toRows)
private def box6007_5_gram1_run24 : Option (Grid 12) := box6007_5_gram1_run24Rows.map Grid.ofRows
private theorem box6007_5_gram1_run24_eq : (box6007_5_gram1_run16.bind (run row6007Orientation.signs 8 0xa29153b775405074a154548385a35341)) = box6007_5_gram1_run24 := by decide +kernel

private theorem box6007_5_gram1_run : box6007_5_gram0_left.bind (run row6007Orientation.signs 32 0xa29153b775405074a154548385a353415041321053b7519275402130548332612130321085a32130321053b73261534175402130546132615041519221303210) = box6007_5_gram1_run24 :=
  run_from_eq row6007Orientation.signs 8 24 0xa29153b775405074a154548385a353415041321053b7519275402130548332612130321085a32130321053b73261534175402130546132615041519221303210 box6007_5_gram1_run0_eq (run_from_eq row6007Orientation.signs 8 16 0xa29153b775405074a154548385a353415041321053b7519275402130548332612130321085a32130321053b732615341 box6007_5_gram1_run8_eq (run_from_eq row6007Orientation.signs 8 8 0xa29153b775405074a154548385a353415041321053b751927540213054833261 box6007_5_gram1_run16_eq (box6007_5_gram1_run24_eq)))

private def box6007_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6007Orientation.signs box6007_5_gram1_run24 0 0 10 11 (153744203760493) false).map Grid.toRows)
private def box6007_5_gram1_left : Option (Grid 12) := box6007_5_gram1_leftRows.map Grid.ofRows
private theorem box6007_5_gram1_left_eq : splitChild? row6007Orientation.signs box6007_5_gram1_run24 0 0 10 11 (153744203760493) false = box6007_5_gram1_left := by decide +kernel

private def box6007_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6007Orientation.signs box6007_5_gram1_run24 0 0 10 11 (153744203760493) true).map Grid.toRows)
private def box6007_5_gram1_right : Option (Grid 12) := box6007_5_gram1_rightRows.map Grid.ofRows
private theorem box6007_5_gram1_right_eq : splitChild? row6007Orientation.signs box6007_5_gram1_run24 0 0 10 11 (153744203760493) true = box6007_5_gram1_right := by decide +kernel

private def box6007_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_5_gram1_left.bind (run row6007Orientation.signs 8 0x405350929052405143a8a3b753b7b3a751a45074905454839063ba53519293526032504140319321213043a8a3b753b7b3a7b38732a585a3ba53a8438743534175ba43a8a3b753b7b3a7ba53))).map Grid.toRows)
private def box6007_5_gram2_run0 : Option (Grid 12) := box6007_5_gram2_run0Rows.map Grid.ofRows
private theorem box6007_5_gram2_run0_eq : (box6007_5_gram1_left.bind (run row6007Orientation.signs 8 0x405350929052405143a8a3b753b7b3a751a45074905454839063ba53519293526032504140319321213043a8a3b753b7b3a7b38732a585a3ba53a8438743534175ba43a8a3b753b7b3a7ba53)) = box6007_5_gram2_run0 := by decide +kernel

private def box6007_5_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_5_gram2_run0.bind (run row6007Orientation.signs 8 0x405350929052405143a8a3b753b7b3a751a45074905454839063ba53519293526032504140319321213043a8a3b753b7b3a7b38732a585a3ba53a843))).map Grid.toRows)
private def box6007_5_gram2_run8 : Option (Grid 12) := box6007_5_gram2_run8Rows.map Grid.ofRows
private theorem box6007_5_gram2_run8_eq : (box6007_5_gram2_run0.bind (run row6007Orientation.signs 8 0x405350929052405143a8a3b753b7b3a751a45074905454839063ba53519293526032504140319321213043a8a3b753b7b3a7b38732a585a3ba53a843)) = box6007_5_gram2_run8 := by decide +kernel

private def box6007_5_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_5_gram2_run8.bind (run row6007Orientation.signs 8 0x405350929052405143a8a3b753b7b3a751a45074905454839063ba53519293526032504140319321213043a8))).map Grid.toRows)
private def box6007_5_gram2_run16 : Option (Grid 12) := box6007_5_gram2_run16Rows.map Grid.ofRows
private theorem box6007_5_gram2_run16_eq : (box6007_5_gram2_run8.bind (run row6007Orientation.signs 8 0x405350929052405143a8a3b753b7b3a751a45074905454839063ba53519293526032504140319321213043a8)) = box6007_5_gram2_run16 := by decide +kernel

private def box6007_5_gram2_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_5_gram2_run16.bind (run row6007Orientation.signs 8 0x405350929052405143a8a3b753b7b3a751a45074905454839063ba53))).map Grid.toRows)
private def box6007_5_gram2_run24 : Option (Grid 12) := box6007_5_gram2_run24Rows.map Grid.ofRows
private theorem box6007_5_gram2_run24_eq : (box6007_5_gram2_run16.bind (run row6007Orientation.signs 8 0x405350929052405143a8a3b753b7b3a751a45074905454839063ba53)) = box6007_5_gram2_run24 := by decide +kernel

private def box6007_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_5_gram2_run24.bind (run row6007Orientation.signs 6 0x405350929052405143a8a3b7))).map Grid.toRows)
private def box6007_5_gram2_run32 : Option (Grid 12) := box6007_5_gram2_run32Rows.map Grid.ofRows
private theorem box6007_5_gram2_run32_eq : (box6007_5_gram2_run24.bind (run row6007Orientation.signs 6 0x405350929052405143a8a3b7)) = box6007_5_gram2_run32 := by decide +kernel

private theorem box6007_5_gram2_run : box6007_5_gram1_left.bind (run row6007Orientation.signs 38 0x405350929052405143a8a3b753b7b3a751a45074905454839063ba53519293526032504140319321213043a8a3b753b7b3a7b38732a585a3ba53a8438743534175ba43a8a3b753b7b3a7ba53) = box6007_5_gram2_run32 :=
  run_from_eq row6007Orientation.signs 8 30 0x405350929052405143a8a3b753b7b3a751a45074905454839063ba53519293526032504140319321213043a8a3b753b7b3a7b38732a585a3ba53a8438743534175ba43a8a3b753b7b3a7ba53 box6007_5_gram2_run0_eq (run_from_eq row6007Orientation.signs 8 22 0x405350929052405143a8a3b753b7b3a751a45074905454839063ba53519293526032504140319321213043a8a3b753b7b3a7b38732a585a3ba53a843 box6007_5_gram2_run8_eq (run_from_eq row6007Orientation.signs 8 14 0x405350929052405143a8a3b753b7b3a751a45074905454839063ba53519293526032504140319321213043a8 box6007_5_gram2_run16_eq (run_from_eq row6007Orientation.signs 8 6 0x405350929052405143a8a3b753b7b3a751a45074905454839063ba53 box6007_5_gram2_run24_eq (box6007_5_gram2_run32_eq))))

def box6007_5_gram2 : Tree 12 := .close 38 0x405350929052405143a8a3b753b7b3a751a45074905454839063ba53519293526032504140319321213043a8a3b753b7b3a7b38732a585a3ba53a8438743534175ba43a8a3b753b7b3a7ba53
private theorem box6007_5_gram2_checked : box6007_5_gram2.checkToFrom row6007Orientation.signs (fun _ => false) box6007_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box6007_5_gram2_run (by decide +kernel)

private def box6007_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_5_gram1_right.bind (run row6007Orientation.signs 2 0xb0a4ba53))).map Grid.toRows)
private def box6007_5_gram3_run0 : Option (Grid 12) := box6007_5_gram3_run0Rows.map Grid.ofRows
private theorem box6007_5_gram3_run0_eq : (box6007_5_gram1_right.bind (run row6007Orientation.signs 2 0xb0a4ba53)) = box6007_5_gram3_run0 := by decide +kernel

private theorem box6007_5_gram3_run : box6007_5_gram1_right.bind (run row6007Orientation.signs 2 0xb0a4ba53) = box6007_5_gram3_run0 :=
  box6007_5_gram3_run0_eq

def box6007_5_gram3 : Tree 12 := .close 2 0xb0a4ba53
private theorem box6007_5_gram3_checked : box6007_5_gram3.checkToFrom row6007Orientation.signs (fun _ => false) box6007_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box6007_5_gram3_run (by decide +kernel)

def box6007_5_gram1 : Tree 12 := .split 32 0xa29153b775405074a154548385a353415041321053b7519275402130548332612130321085a32130321053b73261534175402130546132615041519221303210 10 11 (153744203760493) box6007_5_gram2 box6007_5_gram3
private theorem box6007_5_gram1_checked : box6007_5_gram1.checkToFrom row6007Orientation.signs (fun _ => false) box6007_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box6007_5_gram1_run box6007_5_gram1_left_eq box6007_5_gram1_right_eq box6007_5_gram2_checked box6007_5_gram3_checked

private def box6007_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_5_gram0_right.bind (run row6007Orientation.signs 8 0x21a52195a28351928291213051203210))).map Grid.toRows)
private def box6007_5_gram4_run0 : Option (Grid 12) := box6007_5_gram4_run0Rows.map Grid.ofRows
private theorem box6007_5_gram4_run0_eq : (box6007_5_gram0_right.bind (run row6007Orientation.signs 8 0x21a52195a28351928291213051203210)) = box6007_5_gram4_run0 := by decide +kernel

private theorem box6007_5_gram4_run : box6007_5_gram0_right.bind (run row6007Orientation.signs 8 0x21a52195a28351928291213051203210) = box6007_5_gram4_run0 :=
  box6007_5_gram4_run0_eq

def box6007_5_gram4 : Tree 12 := .close 8 0x21a52195a28351928291213051203210
private theorem box6007_5_gram4_checked : box6007_5_gram4.checkToFrom row6007Orientation.signs (fun _ => false) box6007_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box6007_5_gram4_run (by decide +kernel)

def box6007_5_gram0 : Tree 12 := .split 26 0x5062603221303210326121303210326121303210b387a184b374b48387438143326140312130321043a8a384b374a84332612130 1 5 (50287622075491) box6007_5_gram1 box6007_5_gram4
private theorem box6007_5_gram0_checked : box6007_5_gram0.checkToFrom row6007Orientation.signs (fun _ => false) box6007_5_start = true :=
  Tree.checkToFrom_split_eq box6007_5_gram0_run box6007_5_gram0_left_eq box6007_5_gram0_right_eq box6007_5_gram1_checked box6007_5_gram4_checked

def box6007_5 : CoherenceTree 12 := .box box6007_5_gram0

theorem box6007_5_checked : box6007_5.withAngles row6007Pattern row6007Orientation.signs row6007Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row6007Pattern) (s := row6007Orientation.signs) (cuts := row6007Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box6007_5_gram0)
    box6007_5_start_eq box6007_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
