module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26378 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26378_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26378Pattern row26378Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box26378_6_start : Option (Grid 12) := box26378_6_startRows.map Grid.ofRows
private theorem box26378_6_start_eq : (some (angleStart row26378Pattern row26378Cuts (207482242207841, 207851678114774))) = box26378_6_start := by decide +kernel

private def box26378_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_6_start.bind (run row26378Orientation.signs 13 0xa297321092a7a29750a1a0412160b39892a773a571a5a0439043))).map Grid.toRows)
private def box26378_6_gram0_run0 : Option (Grid 12) := box26378_6_gram0_run0Rows.map Grid.ofRows
private theorem box26378_6_gram0_run0_eq : (box26378_6_start.bind (run row26378Orientation.signs 13 0xa297321092a7a29750a1a0412160b39892a773a571a5a0439043)) = box26378_6_gram0_run0 := by decide +kernel

private theorem box26378_6_gram0_run : box26378_6_start.bind (run row26378Orientation.signs 13 0xa297321092a7a29750a1a0412160b39892a773a571a5a0439043) = box26378_6_gram0_run0 :=
  box26378_6_gram0_run0_eq

private def box26378_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_6_gram0_run0 0 0 4 5 (129477731668083) false).map Grid.toRows)
private def box26378_6_gram0_left : Option (Grid 12) := box26378_6_gram0_leftRows.map Grid.ofRows
private theorem box26378_6_gram0_left_eq : splitChild? row26378Orientation.signs box26378_6_gram0_run0 0 0 4 5 (129477731668083) false = box26378_6_gram0_left := by decide +kernel

private def box26378_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_6_gram0_run0 0 0 4 5 (129477731668083) true).map Grid.toRows)
private def box26378_6_gram0_right : Option (Grid 12) := box26378_6_gram0_rightRows.map Grid.ofRows
private theorem box26378_6_gram0_right_eq : splitChild? row26378Orientation.signs box26378_6_gram0_run0 0 0 4 5 (129477731668083) true = box26378_6_gram0_right := by decide +kernel

private theorem box26378_6_gram1_run : box26378_6_gram0_left.bind (run row26378Orientation.signs 0 0x0) = box26378_6_gram0_left :=
  run_from_zero row26378Orientation.signs 0 box26378_6_gram0_left

private def box26378_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_6_gram0_left 0 0 4 5 (91454273992237) false).map Grid.toRows)
private def box26378_6_gram1_left : Option (Grid 12) := box26378_6_gram1_leftRows.map Grid.ofRows
private theorem box26378_6_gram1_left_eq : splitChild? row26378Orientation.signs box26378_6_gram0_left 0 0 4 5 (91454273992237) false = box26378_6_gram1_left := by decide +kernel

private def box26378_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_6_gram0_left 0 0 4 5 (91454273992237) true).map Grid.toRows)
private def box26378_6_gram1_right : Option (Grid 12) := box26378_6_gram1_rightRows.map Grid.ofRows
private theorem box26378_6_gram1_right_eq : splitChild? row26378Orientation.signs box26378_6_gram0_left 0 0 4 5 (91454273992237) true = box26378_6_gram1_right := by decide +kernel

private def box26378_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_6_gram1_left.bind (run row26378Orientation.signs 32 0xb398b09892a75273b95360727681a271869096402130b3988093b953607287a17681705153415041329092a77395719593547354915487a154a18671a271b26153412160a4957495a19571956094965491549054b05387a154a15210a195719591545041))).map Grid.toRows)
private def box26378_6_gram2_run0 : Option (Grid 12) := box26378_6_gram2_run0Rows.map Grid.ofRows
private theorem box26378_6_gram2_run0_eq : (box26378_6_gram1_left.bind (run row26378Orientation.signs 32 0xb398b09892a75273b95360727681a271869096402130b3988093b953607287a17681705153415041329092a77395719593547354915487a154a18671a271b26153412160a4957495a19571956094965491549054b05387a154a15210a195719591545041)) = box26378_6_gram2_run0 := by decide +kernel

private def box26378_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_6_gram2_run0.bind (run row26378Orientation.signs 18 0xb398b09892a75273b95360727681a271869096402130b3988093b953607287a176817051))).map Grid.toRows)
private def box26378_6_gram2_run32 : Option (Grid 12) := box26378_6_gram2_run32Rows.map Grid.ofRows
private theorem box26378_6_gram2_run32_eq : (box26378_6_gram2_run0.bind (run row26378Orientation.signs 18 0xb398b09892a75273b95360727681a271869096402130b3988093b953607287a176817051)) = box26378_6_gram2_run32 := by decide +kernel

private theorem box26378_6_gram2_run : box26378_6_gram1_left.bind (run row26378Orientation.signs 50 0xb398b09892a75273b95360727681a271869096402130b3988093b953607287a17681705153415041329092a77395719593547354915487a154a18671a271b26153412160a4957495a19571956094965491549054b05387a154a15210a195719591545041) = box26378_6_gram2_run32 :=
  run_from_eq row26378Orientation.signs 32 18 0xb398b09892a75273b95360727681a271869096402130b3988093b953607287a17681705153415041329092a77395719593547354915487a154a18671a271b26153412160a4957495a19571956094965491549054b05387a154a15210a195719591545041 box26378_6_gram2_run0_eq (box26378_6_gram2_run32_eq)

private def box26378_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_6_gram2_run32 0 0 4 5 (74514273869720) false).map Grid.toRows)
private def box26378_6_gram2_left : Option (Grid 12) := box26378_6_gram2_leftRows.map Grid.ofRows
private theorem box26378_6_gram2_left_eq : splitChild? row26378Orientation.signs box26378_6_gram2_run32 0 0 4 5 (74514273869720) false = box26378_6_gram2_left := by decide +kernel

private def box26378_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_6_gram2_run32 0 0 4 5 (74514273869720) true).map Grid.toRows)
private def box26378_6_gram2_right : Option (Grid 12) := box26378_6_gram2_rightRows.map Grid.ofRows
private theorem box26378_6_gram2_right_eq : splitChild? row26378Orientation.signs box26378_6_gram2_run32 0 0 4 5 (74514273869720) true = box26378_6_gram2_right := by decide +kernel

private def box26378_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_6_gram2_left.bind (run row26378Orientation.signs 7 0xa42042b6a054b453b25353415041))).map Grid.toRows)
private def box26378_6_gram3_run0 : Option (Grid 12) := box26378_6_gram3_run0Rows.map Grid.ofRows
private theorem box26378_6_gram3_run0_eq : (box26378_6_gram2_left.bind (run row26378Orientation.signs 7 0xa42042b6a054b453b25353415041)) = box26378_6_gram3_run0 := by decide +kernel

private theorem box26378_6_gram3_run : box26378_6_gram2_left.bind (run row26378Orientation.signs 7 0xa42042b6a054b453b25353415041) = box26378_6_gram3_run0 :=
  box26378_6_gram3_run0_eq

def box26378_6_gram3 : Tree 12 := .close 7 0xa42042b6a054b453b25353415041
private theorem box26378_6_gram3_checked : box26378_6_gram3.checkToFrom row26378Orientation.signs (fun _ => false) box26378_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box26378_6_gram3_run (by decide +kernel)

private def box26378_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_6_gram2_right.bind (run row26378Orientation.signs 31 0x7062704276a142a1a6818671a62121602150a24052406140762042b660b5a4957495a19571959154a054b093b953b453b253b05370515341504132906540))).map Grid.toRows)
private def box26378_6_gram4_run0 : Option (Grid 12) := box26378_6_gram4_run0Rows.map Grid.ofRows
private theorem box26378_6_gram4_run0_eq : (box26378_6_gram2_right.bind (run row26378Orientation.signs 31 0x7062704276a142a1a6818671a62121602150a24052406140762042b660b5a4957495a19571959154a054b093b953b453b253b05370515341504132906540)) = box26378_6_gram4_run0 := by decide +kernel

private theorem box26378_6_gram4_run : box26378_6_gram2_right.bind (run row26378Orientation.signs 31 0x7062704276a142a1a6818671a62121602150a24052406140762042b660b5a4957495a19571959154a054b093b953b453b253b05370515341504132906540) = box26378_6_gram4_run0 :=
  box26378_6_gram4_run0_eq

def box26378_6_gram4 : Tree 12 := .close 31 0x7062704276a142a1a6818671a62121602150a24052406140762042b660b5a4957495a19571959154a054b093b953b453b253b05370515341504132906540
private theorem box26378_6_gram4_checked : box26378_6_gram4.checkToFrom row26378Orientation.signs (fun _ => false) box26378_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box26378_6_gram4_run (by decide +kernel)

def box26378_6_gram2 : Tree 12 := .split 50 0xb398b09892a75273b95360727681a271869096402130b3988093b953607287a17681705153415041329092a77395719593547354915487a154a18671a271b26153412160a4957495a19571956094965491549054b05387a154a15210a195719591545041 4 5 (74514273869720) box26378_6_gram3 box26378_6_gram4
private theorem box26378_6_gram2_checked : box26378_6_gram2.checkToFrom row26378Orientation.signs (fun _ => false) box26378_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box26378_6_gram2_run box26378_6_gram2_left_eq box26378_6_gram2_right_eq box26378_6_gram3_checked box26378_6_gram4_checked

private def box26378_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_6_gram1_right.bind (run row26378Orientation.signs 32 0x327552b33250b3a8ba7552b3b732325052b3b753b25332505210b398b95321303250b398527332505273b9537350325070545273ba535210b7957495a395739553415041))).map Grid.toRows)
private def box26378_6_gram5_run0 : Option (Grid 12) := box26378_6_gram5_run0Rows.map Grid.ofRows
private theorem box26378_6_gram5_run0_eq : (box26378_6_gram1_right.bind (run row26378Orientation.signs 32 0x327552b33250b3a8ba7552b3b732325052b3b753b25332505210b398b95321303250b398527332505273b9537350325070545273ba535210b7957495a395739553415041)) = box26378_6_gram5_run0 := by decide +kernel

private def box26378_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_6_gram5_run0.bind (run row26378Orientation.signs 2 0x327552b3))).map Grid.toRows)
private def box26378_6_gram5_run32 : Option (Grid 12) := box26378_6_gram5_run32Rows.map Grid.ofRows
private theorem box26378_6_gram5_run32_eq : (box26378_6_gram5_run0.bind (run row26378Orientation.signs 2 0x327552b3)) = box26378_6_gram5_run32 := by decide +kernel

private theorem box26378_6_gram5_run : box26378_6_gram1_right.bind (run row26378Orientation.signs 34 0x327552b33250b3a8ba7552b3b732325052b3b753b25332505210b398b95321303250b398527332505273b9537350325070545273ba535210b7957495a395739553415041) = box26378_6_gram5_run32 :=
  run_from_eq row26378Orientation.signs 32 2 0x327552b33250b3a8ba7552b3b732325052b3b753b25332505210b398b95321303250b398527332505273b9537350325070545273ba535210b7957495a395739553415041 box26378_6_gram5_run0_eq (box26378_6_gram5_run32_eq)

def box26378_6_gram5 : Tree 12 := .close 34 0x327552b33250b3a8ba7552b3b732325052b3b753b25332505210b398b95321303250b398527332505273b9537350325070545273ba535210b7957495a395739553415041
private theorem box26378_6_gram5_checked : box26378_6_gram5.checkToFrom row26378Orientation.signs (fun _ => false) box26378_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box26378_6_gram5_run (by decide +kernel)

def box26378_6_gram1 : Tree 12 := .split 0 0x0 4 5 (91454273992237) box26378_6_gram2 box26378_6_gram5
private theorem box26378_6_gram1_checked : box26378_6_gram1.checkToFrom row26378Orientation.signs (fun _ => false) box26378_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box26378_6_gram1_run box26378_6_gram1_left_eq box26378_6_gram1_right_eq box26378_6_gram2_checked box26378_6_gram5_checked

private def box26378_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_6_gram0_right.bind (run row26378Orientation.signs 8 0x50745041745054977495745074a55041))).map Grid.toRows)
private def box26378_6_gram6_run0 : Option (Grid 12) := box26378_6_gram6_run0Rows.map Grid.ofRows
private theorem box26378_6_gram6_run0_eq : (box26378_6_gram0_right.bind (run row26378Orientation.signs 8 0x50745041745054977495745074a55041)) = box26378_6_gram6_run0 := by decide +kernel

private theorem box26378_6_gram6_run : box26378_6_gram0_right.bind (run row26378Orientation.signs 8 0x50745041745054977495745074a55041) = box26378_6_gram6_run0 :=
  box26378_6_gram6_run0_eq

def box26378_6_gram6 : Tree 12 := .close 8 0x50745041745054977495745074a55041
private theorem box26378_6_gram6_checked : box26378_6_gram6.checkToFrom row26378Orientation.signs (fun _ => false) box26378_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box26378_6_gram6_run (by decide +kernel)

def box26378_6_gram0 : Tree 12 := .split 13 0xa297321092a7a29750a1a0412160b39892a773a571a5a0439043 4 5 (129477731668083) box26378_6_gram1 box26378_6_gram6
private theorem box26378_6_gram0_checked : box26378_6_gram0.checkToFrom row26378Orientation.signs (fun _ => false) box26378_6_start = true :=
  Tree.checkToFrom_split_eq box26378_6_gram0_run box26378_6_gram0_left_eq box26378_6_gram0_right_eq box26378_6_gram1_checked box26378_6_gram6_checked

def box26378_6 : CoherenceTree 12 := .box box26378_6_gram0

theorem box26378_6_checked : box26378_6.withAngles row26378Pattern row26378Orientation.signs row26378Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26378Pattern) (s := row26378Orientation.signs) (cuts := row26378Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box26378_6_gram0)
    box26378_6_start_eq box26378_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
