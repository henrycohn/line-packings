module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17151Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17151Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17151 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17151_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17151Pattern row17151Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box17151_3_start : Option (Grid 12) := box17151_3_startRows.map Grid.ofRows
private theorem box17151_3_start_eq : (some (angleStart row17151Pattern row17151Cuts (206004498580110, 206373934487043))) = box17151_3_start := by decide +kernel

private def box17151_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_3_start.bind (run row17151Orientation.signs 25 0x74a6428676a4321074a676a4928384b2a28140212140321074a6b786428684b284627642402182b6b286428684b294602140))).map Grid.toRows)
private def box17151_3_gram0_run0 : Option (Grid 12) := box17151_3_gram0_run0Rows.map Grid.ofRows
private theorem box17151_3_gram0_run0_eq : (box17151_3_start.bind (run row17151Orientation.signs 25 0x74a6428676a4321074a676a4928384b2a28140212140321074a6b786428684b284627642402182b6b286428684b294602140)) = box17151_3_gram0_run0 := by decide +kernel

private theorem box17151_3_gram0_run : box17151_3_start.bind (run row17151Orientation.signs 25 0x74a6428676a4321074a676a4928384b2a28140212140321074a6b786428684b284627642402182b6b286428684b294602140) = box17151_3_gram0_run0 :=
  box17151_3_gram0_run0_eq

private def box17151_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_3_gram0_run0 0 0 2 9 (-114504324687328) false).map Grid.toRows)
private def box17151_3_gram0_left : Option (Grid 12) := box17151_3_gram0_leftRows.map Grid.ofRows
private theorem box17151_3_gram0_left_eq : splitChild? row17151Orientation.signs box17151_3_gram0_run0 0 0 2 9 (-114504324687328) false = box17151_3_gram0_left := by decide +kernel

private def box17151_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_3_gram0_run0 0 0 2 9 (-114504324687328) true).map Grid.toRows)
private def box17151_3_gram0_right : Option (Grid 12) := box17151_3_gram0_rightRows.map Grid.ofRows
private theorem box17151_3_gram0_right_eq : splitChild? row17151Orientation.signs box17151_3_gram0_run0 0 0 2 9 (-114504324687328) true = box17151_3_gram0_right := by decide +kernel

private def box17151_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_3_gram0_left.bind (run row17151Orientation.signs 32 0x40969476907676a460a4a064745340317690431074a970a940a6a09454b39453403194604310a097a0b44072ba62b042a28140312140431074a9b295945340724031431074a9407240319460431054b27092a072407274a994b692837092b9823290))).map Grid.toRows)
private def box17151_3_gram1_run0 : Option (Grid 12) := box17151_3_gram1_run0Rows.map Grid.ofRows
private theorem box17151_3_gram1_run0_eq : (box17151_3_gram0_left.bind (run row17151Orientation.signs 32 0x40969476907676a460a4a064745340317690431074a970a940a6a09454b39453403194604310a097a0b44072ba62b042a28140312140431074a9b295945340724031431074a9407240319460431054b27092a072407274a994b692837092b9823290)) = box17151_3_gram1_run0 := by decide +kernel

private def box17151_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_3_gram1_run0.bind (run row17151Orientation.signs 17 0x40969476907676a460a4a064745340317690431074a970a940a6a09454b394534031))).map Grid.toRows)
private def box17151_3_gram1_run32 : Option (Grid 12) := box17151_3_gram1_run32Rows.map Grid.ofRows
private theorem box17151_3_gram1_run32_eq : (box17151_3_gram1_run0.bind (run row17151Orientation.signs 17 0x40969476907676a460a4a064745340317690431074a970a940a6a09454b394534031)) = box17151_3_gram1_run32 := by decide +kernel

private theorem box17151_3_gram1_run : box17151_3_gram0_left.bind (run row17151Orientation.signs 49 0x40969476907676a460a4a064745340317690431074a970a940a6a09454b39453403194604310a097a0b44072ba62b042a28140312140431074a9b295945340724031431074a9407240319460431054b27092a072407274a994b692837092b9823290) = box17151_3_gram1_run32 :=
  run_from_eq row17151Orientation.signs 32 17 0x40969476907676a460a4a064745340317690431074a970a940a6a09454b39453403194604310a097a0b44072ba62b042a28140312140431074a9b295945340724031431074a9407240319460431054b27092a072407274a994b692837092b9823290 box17151_3_gram1_run0_eq (box17151_3_gram1_run32_eq)

def box17151_3_gram1 : Tree 12 := .close 49 0x40969476907676a460a4a064745340317690431074a970a940a6a09454b39453403194604310a097a0b44072ba62b042a28140312140431074a9b295945340724031431074a9407240319460431054b27092a072407274a994b692837092b9823290
private theorem box17151_3_gram1_checked : box17151_3_gram1.checkToFrom row17151Orientation.signs (fun _ => false) box17151_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box17151_3_gram1_run (by decide +kernel)

private def box17151_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_3_gram0_right.bind (run row17151Orientation.signs 8 0x74a9946274a6a29676a4925494629452))).map Grid.toRows)
private def box17151_3_gram2_run0 : Option (Grid 12) := box17151_3_gram2_run0Rows.map Grid.ofRows
private theorem box17151_3_gram2_run0_eq : (box17151_3_gram0_right.bind (run row17151Orientation.signs 8 0x74a9946274a6a29676a4925494629452)) = box17151_3_gram2_run0 := by decide +kernel

private theorem box17151_3_gram2_run : box17151_3_gram0_right.bind (run row17151Orientation.signs 8 0x74a9946274a6a29676a4925494629452) = box17151_3_gram2_run0 :=
  box17151_3_gram2_run0_eq

private def box17151_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_3_gram2_run0 0 0 2 3 (82691065199626) false).map Grid.toRows)
private def box17151_3_gram2_left : Option (Grid 12) := box17151_3_gram2_leftRows.map Grid.ofRows
private theorem box17151_3_gram2_left_eq : splitChild? row17151Orientation.signs box17151_3_gram2_run0 0 0 2 3 (82691065199626) false = box17151_3_gram2_left := by decide +kernel

private def box17151_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_3_gram2_run0 0 0 2 3 (82691065199626) true).map Grid.toRows)
private def box17151_3_gram2_right : Option (Grid 12) := box17151_3_gram2_rightRows.map Grid.ofRows
private theorem box17151_3_gram2_right_eq : splitChild? row17151Orientation.signs box17151_3_gram2_run0 0 0 2 3 (82691065199626) true = box17151_3_gram2_right := by decide +kernel

private def box17151_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_3_gram2_left.bind (run row17151Orientation.signs 2 0x9283b253))).map Grid.toRows)
private def box17151_3_gram3_run0 : Option (Grid 12) := box17151_3_gram3_run0Rows.map Grid.ofRows
private theorem box17151_3_gram3_run0_eq : (box17151_3_gram2_left.bind (run row17151Orientation.signs 2 0x9283b253)) = box17151_3_gram3_run0 := by decide +kernel

private theorem box17151_3_gram3_run : box17151_3_gram2_left.bind (run row17151Orientation.signs 2 0x9283b253) = box17151_3_gram3_run0 :=
  box17151_3_gram3_run0_eq

private def box17151_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_3_gram3_run0 0 0 2 3 (51377586642802) false).map Grid.toRows)
private def box17151_3_gram3_left : Option (Grid 12) := box17151_3_gram3_leftRows.map Grid.ofRows
private theorem box17151_3_gram3_left_eq : splitChild? row17151Orientation.signs box17151_3_gram3_run0 0 0 2 3 (51377586642802) false = box17151_3_gram3_left := by decide +kernel

private def box17151_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_3_gram3_run0 0 0 2 3 (51377586642802) true).map Grid.toRows)
private def box17151_3_gram3_right : Option (Grid 12) := box17151_3_gram3_rightRows.map Grid.ofRows
private theorem box17151_3_gram3_right_eq : splitChild? row17151Orientation.signs box17151_3_gram3_run0 0 0 2 3 (51377586642802) true = box17151_3_gram3_right := by decide +kernel

private def box17151_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_3_gram3_left.bind (run row17151Orientation.signs 11 0x43b2b39243929452b942b93294325432432121304310))).map Grid.toRows)
private def box17151_3_gram4_run0 : Option (Grid 12) := box17151_3_gram4_run0Rows.map Grid.ofRows
private theorem box17151_3_gram4_run0_eq : (box17151_3_gram3_left.bind (run row17151Orientation.signs 11 0x43b2b39243929452b942b93294325432432121304310)) = box17151_3_gram4_run0 := by decide +kernel

private theorem box17151_3_gram4_run : box17151_3_gram3_left.bind (run row17151Orientation.signs 11 0x43b2b39243929452b942b93294325432432121304310) = box17151_3_gram4_run0 :=
  box17151_3_gram4_run0_eq

def box17151_3_gram4 : Tree 12 := .close 11 0x43b2b39243929452b942b93294325432432121304310
private theorem box17151_3_gram4_checked : box17151_3_gram4.checkToFrom row17151Orientation.signs (fun _ => false) box17151_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box17151_3_gram4_run (by decide +kernel)

private def box17151_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_3_gram3_right.bind (run row17151Orientation.signs 6 0x824384628241842143212130))).map Grid.toRows)
private def box17151_3_gram5_run0 : Option (Grid 12) := box17151_3_gram5_run0Rows.map Grid.ofRows
private theorem box17151_3_gram5_run0_eq : (box17151_3_gram3_right.bind (run row17151Orientation.signs 6 0x824384628241842143212130)) = box17151_3_gram5_run0 := by decide +kernel

private theorem box17151_3_gram5_run : box17151_3_gram3_right.bind (run row17151Orientation.signs 6 0x824384628241842143212130) = box17151_3_gram5_run0 :=
  box17151_3_gram5_run0_eq

def box17151_3_gram5 : Tree 12 := .close 6 0x824384628241842143212130
private theorem box17151_3_gram5_checked : box17151_3_gram5.checkToFrom row17151Orientation.signs (fun _ => false) box17151_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box17151_3_gram5_run (by decide +kernel)

def box17151_3_gram3 : Tree 12 := .split 2 0x9283b253 2 3 (51377586642802) box17151_3_gram4 box17151_3_gram5
private theorem box17151_3_gram3_checked : box17151_3_gram3.checkToFrom row17151Orientation.signs (fun _ => false) box17151_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box17151_3_gram3_run box17151_3_gram3_left_eq box17151_3_gram3_right_eq box17151_3_gram4_checked box17151_3_gram5_checked

private def box17151_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_3_gram2_right.bind (run row17151Orientation.signs 19 0xa231a32121303210a387a28773b6b7847684a864a36463b243828462a2818241a82184212130))).map Grid.toRows)
private def box17151_3_gram6_run0 : Option (Grid 12) := box17151_3_gram6_run0Rows.map Grid.ofRows
private theorem box17151_3_gram6_run0_eq : (box17151_3_gram2_right.bind (run row17151Orientation.signs 19 0xa231a32121303210a387a28773b6b7847684a864a36463b243828462a2818241a82184212130)) = box17151_3_gram6_run0 := by decide +kernel

private theorem box17151_3_gram6_run : box17151_3_gram2_right.bind (run row17151Orientation.signs 19 0xa231a32121303210a387a28773b6b7847684a864a36463b243828462a2818241a82184212130) = box17151_3_gram6_run0 :=
  box17151_3_gram6_run0_eq

def box17151_3_gram6 : Tree 12 := .close 19 0xa231a32121303210a387a28773b6b7847684a864a36463b243828462a2818241a82184212130
private theorem box17151_3_gram6_checked : box17151_3_gram6.checkToFrom row17151Orientation.signs (fun _ => false) box17151_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box17151_3_gram6_run (by decide +kernel)

def box17151_3_gram2 : Tree 12 := .split 8 0x74a9946274a6a29676a4925494629452 2 3 (82691065199626) box17151_3_gram3 box17151_3_gram6
private theorem box17151_3_gram2_checked : box17151_3_gram2.checkToFrom row17151Orientation.signs (fun _ => false) box17151_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box17151_3_gram2_run box17151_3_gram2_left_eq box17151_3_gram2_right_eq box17151_3_gram3_checked box17151_3_gram6_checked

def box17151_3_gram0 : Tree 12 := .split 25 0x74a6428676a4321074a676a4928384b2a28140212140321074a6b786428684b284627642402182b6b286428684b294602140 2 9 (-114504324687328) box17151_3_gram1 box17151_3_gram2
private theorem box17151_3_gram0_checked : box17151_3_gram0.checkToFrom row17151Orientation.signs (fun _ => false) box17151_3_start = true :=
  Tree.checkToFrom_split_eq box17151_3_gram0_run box17151_3_gram0_left_eq box17151_3_gram0_right_eq box17151_3_gram1_checked box17151_3_gram2_checked

def box17151_3 : CoherenceTree 12 := .box box17151_3_gram0

theorem box17151_3_checked : box17151_3.withAngles row17151Pattern row17151Orientation.signs row17151Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17151Pattern) (s := row17151Orientation.signs) (cuts := row17151Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box17151_3_gram0)
    box17151_3_start_eq box17151_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
