module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23634Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23634Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23634 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23634_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23634Pattern row23634Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box23634_2_start : Option (Grid 12) := box23634_2_startRows.map Grid.ofRows
private theorem box23634_2_start_eq : (some (angleStart row23634Pattern row23634Cuts (205265626766245, 206004498580110))) = box23634_2_start := by decide +kernel

private def box23634_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_2_start.bind (run row23634Orientation.signs 32 0x64902130321094a77395917597a4615294602130321094a797a4649094602130321094a797a4649094602130321094a797a464902130321094a797a494602130321094a7975373826481735121606420))).map Grid.toRows)
private def box23634_2_gram0_run0 : Option (Grid 12) := box23634_2_gram0_run0Rows.map Grid.ofRows
private theorem box23634_2_gram0_run0_eq : (box23634_2_start.bind (run row23634Orientation.signs 32 0x64902130321094a77395917597a4615294602130321094a797a4649094602130321094a797a4649094602130321094a797a464902130321094a797a494602130321094a7975373826481735121606420)) = box23634_2_gram0_run0 := by decide +kernel

private def box23634_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_2_gram0_run0.bind (run row23634Orientation.signs 8 0x64902130321094a77395917597a46152))).map Grid.toRows)
private def box23634_2_gram0_run32 : Option (Grid 12) := box23634_2_gram0_run32Rows.map Grid.ofRows
private theorem box23634_2_gram0_run32_eq : (box23634_2_gram0_run0.bind (run row23634Orientation.signs 8 0x64902130321094a77395917597a46152)) = box23634_2_gram0_run32 := by decide +kernel

private theorem box23634_2_gram0_run : box23634_2_start.bind (run row23634Orientation.signs 40 0x64902130321094a77395917597a4615294602130321094a797a4649094602130321094a797a4649094602130321094a797a464902130321094a797a494602130321094a7975373826481735121606420) = box23634_2_gram0_run32 :=
  run_from_eq row23634Orientation.signs 32 8 0x64902130321094a77395917597a4615294602130321094a797a4649094602130321094a797a4649094602130321094a797a464902130321094a797a494602130321094a7975373826481735121606420 box23634_2_gram0_run0_eq (box23634_2_gram0_run32_eq)

private def box23634_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_2_gram0_run32 0 0 3 10 (111954719254010) false).map Grid.toRows)
private def box23634_2_gram0_left : Option (Grid 12) := box23634_2_gram0_leftRows.map Grid.ofRows
private theorem box23634_2_gram0_left_eq : splitChild? row23634Orientation.signs box23634_2_gram0_run32 0 0 3 10 (111954719254010) false = box23634_2_gram0_left := by decide +kernel

private def box23634_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_2_gram0_run32 0 0 3 10 (111954719254010) true).map Grid.toRows)
private def box23634_2_gram0_right : Option (Grid 12) := box23634_2_gram0_rightRows.map Grid.ofRows
private theorem box23634_2_gram0_right_eq : splitChild? row23634Orientation.signs box23634_2_gram0_run32 0 0 3 10 (111954719254010) true = box23634_2_gram0_right := by decide +kernel

private def box23634_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_2_gram0_left.bind (run row23634Orientation.signs 32 0x32baa2b8b3a8b2a8a874b2a3a89387b284b2a3b2b3a2b38298403210b2a7a8b4a2b384b2b3a2b382216021303210b2a7a2b3b3a2b3826042649021602130321094a7b2a797a4a2b39753b3a2b382604284328032649094602160321094a7b2a7b287739597a49753a2436042432164902130321043ba94a7739597a49753946021303210))).map Grid.toRows)
private def box23634_2_gram1_run0 : Option (Grid 12) := box23634_2_gram1_run0Rows.map Grid.ofRows
private theorem box23634_2_gram1_run0_eq : (box23634_2_gram0_left.bind (run row23634Orientation.signs 32 0x32baa2b8b3a8b2a8a874b2a3a89387b284b2a3b2b3a2b38298403210b2a7a8b4a2b384b2b3a2b382216021303210b2a7a2b3b3a2b3826042649021602130321094a7b2a797a4a2b39753b3a2b382604284328032649094602160321094a7b2a7b287739597a49753a2436042432164902130321043ba94a7739597a49753946021303210)) = box23634_2_gram1_run0 := by decide +kernel

private def box23634_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_2_gram1_run0.bind (run row23634Orientation.signs 32 0x32baa2b8b3a8b2a8a874b2a3a89387b284b2a3b2b3a2b38298403210b2a7a8b4a2b384b2b3a2b382216021303210b2a7a2b3b3a2b3826042649021602130321094a7b2a7))).map Grid.toRows)
private def box23634_2_gram1_run32 : Option (Grid 12) := box23634_2_gram1_run32Rows.map Grid.ofRows
private theorem box23634_2_gram1_run32_eq : (box23634_2_gram1_run0.bind (run row23634Orientation.signs 32 0x32baa2b8b3a8b2a8a874b2a3a89387b284b2a3b2b3a2b38298403210b2a7a8b4a2b384b2b3a2b382216021303210b2a7a2b3b3a2b3826042649021602130321094a7b2a7)) = box23634_2_gram1_run32 := by decide +kernel

private def box23634_2_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_2_gram1_run32.bind (run row23634Orientation.signs 2 0x32baa2b8))).map Grid.toRows)
private def box23634_2_gram1_run64 : Option (Grid 12) := box23634_2_gram1_run64Rows.map Grid.ofRows
private theorem box23634_2_gram1_run64_eq : (box23634_2_gram1_run32.bind (run row23634Orientation.signs 2 0x32baa2b8)) = box23634_2_gram1_run64 := by decide +kernel

private theorem box23634_2_gram1_run : box23634_2_gram0_left.bind (run row23634Orientation.signs 66 0x32baa2b8b3a8b2a8a874b2a3a89387b284b2a3b2b3a2b38298403210b2a7a8b4a2b384b2b3a2b382216021303210b2a7a2b3b3a2b3826042649021602130321094a7b2a797a4a2b39753b3a2b382604284328032649094602160321094a7b2a7b287739597a49753a2436042432164902130321043ba94a7739597a49753946021303210) = box23634_2_gram1_run64 :=
  run_from_eq row23634Orientation.signs 32 34 0x32baa2b8b3a8b2a8a874b2a3a89387b284b2a3b2b3a2b38298403210b2a7a8b4a2b384b2b3a2b382216021303210b2a7a2b3b3a2b3826042649021602130321094a7b2a797a4a2b39753b3a2b382604284328032649094602160321094a7b2a7b287739597a49753a2436042432164902130321043ba94a7739597a49753946021303210 box23634_2_gram1_run0_eq (run_from_eq row23634Orientation.signs 32 2 0x32baa2b8b3a8b2a8a874b2a3a89387b284b2a3b2b3a2b38298403210b2a7a8b4a2b384b2b3a2b382216021303210b2a7a2b3b3a2b3826042649021602130321094a7b2a7 box23634_2_gram1_run32_eq (box23634_2_gram1_run64_eq))

def box23634_2_gram1 : Tree 12 := .close 66 0x32baa2b8b3a8b2a8a874b2a3a89387b284b2a3b2b3a2b38298403210b2a7a8b4a2b384b2b3a2b382216021303210b2a7a2b3b3a2b3826042649021602130321094a7b2a797a4a2b39753b3a2b382604284328032649094602160321094a7b2a7b287739597a49753a2436042432164902130321043ba94a7739597a49753946021303210
private theorem box23634_2_gram1_checked : box23634_2_gram1.checkToFrom row23634Orientation.signs (fun _ => false) box23634_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box23634_2_gram1_run (by decide +kernel)

private def box23634_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_2_gram0_right.bind (run row23634Orientation.signs 32 0x94a7917597a4b1a4a193975360426490946021602130321094a77395917597a460426490946021602130321094a797a49753604264909460216094a7739597a494a797a4975360426490946094a7739597a497536042b5326490946094a7739597a49753b3826042b581b271649094a7b287739597a4b1a4b184a193975387619460))).map Grid.toRows)
private def box23634_2_gram2_run0 : Option (Grid 12) := box23634_2_gram2_run0Rows.map Grid.ofRows
private theorem box23634_2_gram2_run0_eq : (box23634_2_gram0_right.bind (run row23634Orientation.signs 32 0x94a7917597a4b1a4a193975360426490946021602130321094a77395917597a460426490946021602130321094a797a49753604264909460216094a7739597a494a797a4975360426490946094a7739597a497536042b5326490946094a7739597a49753b3826042b581b271649094a7b287739597a4b1a4b184a193975387619460)) = box23634_2_gram2_run0 := by decide +kernel

private def box23634_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_2_gram2_run0.bind (run row23634Orientation.signs 32 0x94a7917597a4b1a4a193975360426490946021602130321094a77395917597a460426490946021602130321094a797a49753604264909460216094a7739597a494a7))).map Grid.toRows)
private def box23634_2_gram2_run32 : Option (Grid 12) := box23634_2_gram2_run32Rows.map Grid.ofRows
private theorem box23634_2_gram2_run32_eq : (box23634_2_gram2_run0.bind (run row23634Orientation.signs 32 0x94a7917597a4b1a4a193975360426490946021602130321094a77395917597a460426490946021602130321094a797a49753604264909460216094a7739597a494a7)) = box23634_2_gram2_run32 := by decide +kernel

private def box23634_2_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_2_gram2_run32.bind (run row23634Orientation.signs 1 0x94a7))).map Grid.toRows)
private def box23634_2_gram2_run64 : Option (Grid 12) := box23634_2_gram2_run64Rows.map Grid.ofRows
private theorem box23634_2_gram2_run64_eq : (box23634_2_gram2_run32.bind (run row23634Orientation.signs 1 0x94a7)) = box23634_2_gram2_run64 := by decide +kernel

private theorem box23634_2_gram2_run : box23634_2_gram0_right.bind (run row23634Orientation.signs 65 0x94a7917597a4b1a4a193975360426490946021602130321094a77395917597a460426490946021602130321094a797a49753604264909460216094a7739597a494a797a4975360426490946094a7739597a497536042b5326490946094a7739597a49753b3826042b581b271649094a7b287739597a4b1a4b184a193975387619460) = box23634_2_gram2_run64 :=
  run_from_eq row23634Orientation.signs 32 33 0x94a7917597a4b1a4a193975360426490946021602130321094a77395917597a460426490946021602130321094a797a49753604264909460216094a7739597a494a797a4975360426490946094a7739597a497536042b5326490946094a7739597a49753b3826042b581b271649094a7b287739597a4b1a4b184a193975387619460 box23634_2_gram2_run0_eq (run_from_eq row23634Orientation.signs 32 1 0x94a7917597a4b1a4a193975360426490946021602130321094a77395917597a460426490946021602130321094a797a49753604264909460216094a7739597a494a7 box23634_2_gram2_run32_eq (box23634_2_gram2_run64_eq))

private def box23634_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_2_gram2_run64 0 0 3 11 (-104907443970282) false).map Grid.toRows)
private def box23634_2_gram2_left : Option (Grid 12) := box23634_2_gram2_leftRows.map Grid.ofRows
private theorem box23634_2_gram2_left_eq : splitChild? row23634Orientation.signs box23634_2_gram2_run64 0 0 3 11 (-104907443970282) false = box23634_2_gram2_left := by decide +kernel

private def box23634_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_2_gram2_run64 0 0 3 11 (-104907443970282) true).map Grid.toRows)
private def box23634_2_gram2_right : Option (Grid 12) := box23634_2_gram2_rightRows.map Grid.ofRows
private theorem box23634_2_gram2_right_eq : splitChild? row23634Orientation.signs box23634_2_gram2_run64 0 0 3 11 (-104907443970282) true = box23634_2_gram2_right := by decide +kernel

private def box23634_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_2_gram2_left.bind (run row23634Orientation.signs 32 0x621061baa6b9a1b62165b164b983b68398636152216061baa6b963a9a396b974a693b983b6839863b3826352a6b1b2712130321063a994a797a4b1a4a193b6839753a6b1946021602130321063b894a77395917597a4b1a4a193b683b953b382635261526042b681b571b271649094602160213063103210))).map Grid.toRows)
private def box23634_2_gram3_run0 : Option (Grid 12) := box23634_2_gram3_run0Rows.map Grid.ofRows
private theorem box23634_2_gram3_run0_eq : (box23634_2_gram2_left.bind (run row23634Orientation.signs 32 0x621061baa6b9a1b62165b164b983b68398636152216061baa6b963a9a396b974a693b983b6839863b3826352a6b1b2712130321063a994a797a4b1a4a193b6839753a6b1946021602130321063b894a77395917597a4b1a4a193b683b953b382635261526042b681b571b271649094602160213063103210)) = box23634_2_gram3_run0 := by decide +kernel

private def box23634_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_2_gram3_run0.bind (run row23634Orientation.signs 28 0x621061baa6b9a1b62165b164b983b68398636152216061baa6b963a9a396b974a693b983b6839863b3826352a6b1b2712130321063a994a7))).map Grid.toRows)
private def box23634_2_gram3_run32 : Option (Grid 12) := box23634_2_gram3_run32Rows.map Grid.ofRows
private theorem box23634_2_gram3_run32_eq : (box23634_2_gram3_run0.bind (run row23634Orientation.signs 28 0x621061baa6b9a1b62165b164b983b68398636152216061baa6b963a9a396b974a693b983b6839863b3826352a6b1b2712130321063a994a7)) = box23634_2_gram3_run32 := by decide +kernel

private theorem box23634_2_gram3_run : box23634_2_gram2_left.bind (run row23634Orientation.signs 60 0x621061baa6b9a1b62165b164b983b68398636152216061baa6b963a9a396b974a693b983b6839863b3826352a6b1b2712130321063a994a797a4b1a4a193b6839753a6b1946021602130321063b894a77395917597a4b1a4a193b683b953b382635261526042b681b571b271649094602160213063103210) = box23634_2_gram3_run32 :=
  run_from_eq row23634Orientation.signs 32 28 0x621061baa6b9a1b62165b164b983b68398636152216061baa6b963a9a396b974a693b983b6839863b3826352a6b1b2712130321063a994a797a4b1a4a193b6839753a6b1946021602130321063b894a77395917597a4b1a4a193b683b953b382635261526042b681b571b271649094602160213063103210 box23634_2_gram3_run0_eq (box23634_2_gram3_run32_eq)

def box23634_2_gram3 : Tree 12 := .close 60 0x621061baa6b9a1b62165b164b983b68398636152216061baa6b963a9a396b974a693b983b6839863b3826352a6b1b2712130321063a994a797a4b1a4a193b6839753a6b1946021602130321063b894a77395917597a4b1a4a193b683b953b382635261526042b681b571b271649094602160213063103210
private theorem box23634_2_gram3_checked : box23634_2_gram3.checkToFrom row23634Orientation.signs (fun _ => false) box23634_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box23634_2_gram3_run (by decide +kernel)

private def box23634_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_2_gram2_right.bind (run row23634Orientation.signs 31 0xb3a8b3a5a395b5a3a893a593a8b1b571a5415490a1b8a5b7a3b794a7739597a4a893a8b15021984094a7a874b573975384b2a83273ba84b7b273803287b1))).map Grid.toRows)
private def box23634_2_gram4_run0 : Option (Grid 12) := box23634_2_gram4_run0Rows.map Grid.ofRows
private theorem box23634_2_gram4_run0_eq : (box23634_2_gram2_right.bind (run row23634Orientation.signs 31 0xb3a8b3a5a395b5a3a893a593a8b1b571a5415490a1b8a5b7a3b794a7739597a4a893a8b15021984094a7a874b573975384b2a83273ba84b7b273803287b1)) = box23634_2_gram4_run0 := by decide +kernel

private theorem box23634_2_gram4_run : box23634_2_gram2_right.bind (run row23634Orientation.signs 31 0xb3a8b3a5a395b5a3a893a593a8b1b571a5415490a1b8a5b7a3b794a7739597a4a893a8b15021984094a7a874b573975384b2a83273ba84b7b273803287b1) = box23634_2_gram4_run0 :=
  box23634_2_gram4_run0_eq

def box23634_2_gram4 : Tree 12 := .close 31 0xb3a8b3a5a395b5a3a893a593a8b1b571a5415490a1b8a5b7a3b794a7739597a4a893a8b15021984094a7a874b573975384b2a83273ba84b7b273803287b1
private theorem box23634_2_gram4_checked : box23634_2_gram4.checkToFrom row23634Orientation.signs (fun _ => false) box23634_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box23634_2_gram4_run (by decide +kernel)

def box23634_2_gram2 : Tree 12 := .split 65 0x94a7917597a4b1a4a193975360426490946021602130321094a77395917597a460426490946021602130321094a797a49753604264909460216094a7739597a494a797a4975360426490946094a7739597a497536042b5326490946094a7739597a49753b3826042b581b271649094a7b287739597a4b1a4b184a193975387619460 3 11 (-104907443970282) box23634_2_gram3 box23634_2_gram4
private theorem box23634_2_gram2_checked : box23634_2_gram2.checkToFrom row23634Orientation.signs (fun _ => false) box23634_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box23634_2_gram2_run box23634_2_gram2_left_eq box23634_2_gram2_right_eq box23634_2_gram3_checked box23634_2_gram4_checked

def box23634_2_gram0 : Tree 12 := .split 40 0x64902130321094a77395917597a4615294602130321094a797a4649094602130321094a797a4649094602130321094a797a464902130321094a797a494602130321094a7975373826481735121606420 3 10 (111954719254010) box23634_2_gram1 box23634_2_gram2
private theorem box23634_2_gram0_checked : box23634_2_gram0.checkToFrom row23634Orientation.signs (fun _ => false) box23634_2_start = true :=
  Tree.checkToFrom_split_eq box23634_2_gram0_run box23634_2_gram0_left_eq box23634_2_gram0_right_eq box23634_2_gram1_checked box23634_2_gram2_checked

def box23634_2 : CoherenceTree 12 := .box box23634_2_gram0

theorem box23634_2_checked : box23634_2.withAngles row23634Pattern row23634Orientation.signs row23634Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23634Pattern) (s := row23634Orientation.signs) (cuts := row23634Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box23634_2_gram0)
    box23634_2_start_eq box23634_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
