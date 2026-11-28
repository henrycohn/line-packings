module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11137 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11137_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11137Pattern row11137Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box11137_2_start : Option (Grid 12) := box11137_2_startRows.map Grid.ofRows
private theorem box11137_2_start_eq : (some (angleStart row11137Pattern row11137Cuts (204526754952379, 204896190859312))) = box11137_2_start := by decide +kernel

private def box11137_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_2_start.bind (run row11137Orientation.signs 17 0x82a540215197a187a2b5b29551a3b3a895b7b3a793a753a7ba9782a49384b184a083))).map Grid.toRows)
private def box11137_2_gram0_run0 : Option (Grid 12) := box11137_2_gram0_run0Rows.map Grid.ofRows
private theorem box11137_2_gram0_run0_eq : (box11137_2_start.bind (run row11137Orientation.signs 17 0x82a540215197a187a2b5b29551a3b3a895b7b3a793a753a7ba9782a49384b184a083)) = box11137_2_gram0_run0 := by decide +kernel

private theorem box11137_2_gram0_run : box11137_2_start.bind (run row11137Orientation.signs 17 0x82a540215197a187a2b5b29551a3b3a895b7b3a793a753a7ba9782a49384b184a083) = box11137_2_gram0_run0 :=
  box11137_2_gram0_run0_eq

private def box11137_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_2_gram0_run0 0 0 1 10 (102643234189745) false).map Grid.toRows)
private def box11137_2_gram0_left : Option (Grid 12) := box11137_2_gram0_leftRows.map Grid.ofRows
private theorem box11137_2_gram0_left_eq : splitChild? row11137Orientation.signs box11137_2_gram0_run0 0 0 1 10 (102643234189745) false = box11137_2_gram0_left := by decide +kernel

private def box11137_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_2_gram0_run0 0 0 1 10 (102643234189745) true).map Grid.toRows)
private def box11137_2_gram0_right : Option (Grid 12) := box11137_2_gram0_rightRows.map Grid.ofRows
private theorem box11137_2_gram0_right_eq : splitChild? row11137Orientation.signs box11137_2_gram0_run0 0 0 1 10 (102643234189745) true = box11137_2_gram0_right := by decide +kernel

private def box11137_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_2_gram0_left.bind (run row11137Orientation.signs 10 0x64b9b671b197b175b19491a371a391a7a164a671))).map Grid.toRows)
private def box11137_2_gram1_run0 : Option (Grid 12) := box11137_2_gram1_run0Rows.map Grid.ofRows
private theorem box11137_2_gram1_run0_eq : (box11137_2_gram0_left.bind (run row11137Orientation.signs 10 0x64b9b671b197b175b19491a371a391a7a164a671)) = box11137_2_gram1_run0 := by decide +kernel

private theorem box11137_2_gram1_run : box11137_2_gram0_left.bind (run row11137Orientation.signs 10 0x64b9b671b197b175b19491a371a391a7a164a671) = box11137_2_gram1_run0 :=
  box11137_2_gram1_run0_eq

def box11137_2_gram1 : Tree 12 := .close 10 0x64b9b671b197b175b19491a371a391a7a164a671
private theorem box11137_2_gram1_checked : box11137_2_gram1.checkToFrom row11137Orientation.signs (fun _ => false) box11137_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box11137_2_gram1_run (by decide +kernel)

private def box11137_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_2_gram0_right.bind (run row11137Orientation.signs 3 0x9041408181a3))).map Grid.toRows)
private def box11137_2_gram2_run0 : Option (Grid 12) := box11137_2_gram2_run0Rows.map Grid.ofRows
private theorem box11137_2_gram2_run0_eq : (box11137_2_gram0_right.bind (run row11137Orientation.signs 3 0x9041408181a3)) = box11137_2_gram2_run0 := by decide +kernel

private theorem box11137_2_gram2_run : box11137_2_gram0_right.bind (run row11137Orientation.signs 3 0x9041408181a3) = box11137_2_gram2_run0 :=
  box11137_2_gram2_run0_eq

private def box11137_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_2_gram2_run0 0 0 1 10 (139133377179221) false).map Grid.toRows)
private def box11137_2_gram2_left : Option (Grid 12) := box11137_2_gram2_leftRows.map Grid.ofRows
private theorem box11137_2_gram2_left_eq : splitChild? row11137Orientation.signs box11137_2_gram2_run0 0 0 1 10 (139133377179221) false = box11137_2_gram2_left := by decide +kernel

private def box11137_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_2_gram2_run0 0 0 1 10 (139133377179221) true).map Grid.toRows)
private def box11137_2_gram2_right : Option (Grid 12) := box11137_2_gram2_rightRows.map Grid.ofRows
private theorem box11137_2_gram2_right_eq : splitChild? row11137Orientation.signs box11137_2_gram2_run0 0 0 1 10 (139133377179221) true = box11137_2_gram2_right := by decide +kernel

private def box11137_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_2_gram2_left.bind (run row11137Orientation.signs 1 0xb175))).map Grid.toRows)
private def box11137_2_gram3_run0 : Option (Grid 12) := box11137_2_gram3_run0Rows.map Grid.ofRows
private theorem box11137_2_gram3_run0_eq : (box11137_2_gram2_left.bind (run row11137Orientation.signs 1 0xb175)) = box11137_2_gram3_run0 := by decide +kernel

private theorem box11137_2_gram3_run : box11137_2_gram2_left.bind (run row11137Orientation.signs 1 0xb175) = box11137_2_gram3_run0 :=
  box11137_2_gram3_run0_eq

private def box11137_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_2_gram3_run0 0 0 1 10 (120888305684483) false).map Grid.toRows)
private def box11137_2_gram3_left : Option (Grid 12) := box11137_2_gram3_leftRows.map Grid.ofRows
private theorem box11137_2_gram3_left_eq : splitChild? row11137Orientation.signs box11137_2_gram3_run0 0 0 1 10 (120888305684483) false = box11137_2_gram3_left := by decide +kernel

private def box11137_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_2_gram3_run0 0 0 1 10 (120888305684483) true).map Grid.toRows)
private def box11137_2_gram3_right : Option (Grid 12) := box11137_2_gram3_rightRows.map Grid.ofRows
private theorem box11137_2_gram3_right_eq : splitChild? row11137Orientation.signs box11137_2_gram3_run0 0 0 1 10 (120888305684483) true = box11137_2_gram3_right := by decide +kernel

private def box11137_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_2_gram3_left.bind (run row11137Orientation.signs 11 0xa091a051903191a051a0519790a571a390a350a1a031))).map Grid.toRows)
private def box11137_2_gram4_run0 : Option (Grid 12) := box11137_2_gram4_run0Rows.map Grid.ofRows
private theorem box11137_2_gram4_run0_eq : (box11137_2_gram3_left.bind (run row11137Orientation.signs 11 0xa091a051903191a051a0519790a571a390a350a1a031)) = box11137_2_gram4_run0 := by decide +kernel

private theorem box11137_2_gram4_run : box11137_2_gram3_left.bind (run row11137Orientation.signs 11 0xa091a051903191a051a0519790a571a390a350a1a031) = box11137_2_gram4_run0 :=
  box11137_2_gram4_run0_eq

def box11137_2_gram4 : Tree 12 := .close 11 0xa091a051903191a051a0519790a571a390a350a1a031
private theorem box11137_2_gram4_checked : box11137_2_gram4.checkToFrom row11137Orientation.signs (fun _ => false) box11137_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box11137_2_gram4_run (by decide +kernel)

private def box11137_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_2_gram3_right.bind (run row11137Orientation.signs 32 0xa2b8a2b582a5b2a382a3ba83b342ba32432121303210b2a8b4962176a2b572b582a5b69421303210b2a8b4962176a2b572b582a5b694b2a8b496a2b5b694b2a3b6718240324021403210b496b18343814081b6712140b1a381a3))).map Grid.toRows)
private def box11137_2_gram5_run0 : Option (Grid 12) := box11137_2_gram5_run0Rows.map Grid.ofRows
private theorem box11137_2_gram5_run0_eq : (box11137_2_gram3_right.bind (run row11137Orientation.signs 32 0xa2b8a2b582a5b2a382a3ba83b342ba32432121303210b2a8b4962176a2b572b582a5b69421303210b2a8b4962176a2b572b582a5b694b2a8b496a2b5b694b2a3b6718240324021403210b496b18343814081b6712140b1a381a3)) = box11137_2_gram5_run0 := by decide +kernel

private def box11137_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_2_gram5_run0.bind (run row11137Orientation.signs 13 0xa2b8a2b582a5b2a382a3ba83b342ba32432121303210b2a8b496))).map Grid.toRows)
private def box11137_2_gram5_run32 : Option (Grid 12) := box11137_2_gram5_run32Rows.map Grid.ofRows
private theorem box11137_2_gram5_run32_eq : (box11137_2_gram5_run0.bind (run row11137Orientation.signs 13 0xa2b8a2b582a5b2a382a3ba83b342ba32432121303210b2a8b496)) = box11137_2_gram5_run32 := by decide +kernel

private theorem box11137_2_gram5_run : box11137_2_gram3_right.bind (run row11137Orientation.signs 45 0xa2b8a2b582a5b2a382a3ba83b342ba32432121303210b2a8b4962176a2b572b582a5b69421303210b2a8b4962176a2b572b582a5b694b2a8b496a2b5b694b2a3b6718240324021403210b496b18343814081b6712140b1a381a3) = box11137_2_gram5_run32 :=
  run_from_eq row11137Orientation.signs 32 13 0xa2b8a2b582a5b2a382a3ba83b342ba32432121303210b2a8b4962176a2b572b582a5b69421303210b2a8b4962176a2b572b582a5b694b2a8b496a2b5b694b2a3b6718240324021403210b496b18343814081b6712140b1a381a3 box11137_2_gram5_run0_eq (box11137_2_gram5_run32_eq)

def box11137_2_gram5 : Tree 12 := .close 45 0xa2b8a2b582a5b2a382a3ba83b342ba32432121303210b2a8b4962176a2b572b582a5b69421303210b2a8b4962176a2b572b582a5b694b2a8b496a2b5b694b2a3b6718240324021403210b496b18343814081b6712140b1a381a3
private theorem box11137_2_gram5_checked : box11137_2_gram5.checkToFrom row11137Orientation.signs (fun _ => false) box11137_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box11137_2_gram5_run (by decide +kernel)

def box11137_2_gram3 : Tree 12 := .split 1 0xb175 1 10 (120888305684483) box11137_2_gram4 box11137_2_gram5
private theorem box11137_2_gram3_checked : box11137_2_gram3.checkToFrom row11137Orientation.signs (fun _ => false) box11137_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box11137_2_gram3_run box11137_2_gram3_left_eq box11137_2_gram3_right_eq box11137_2_gram4_checked box11137_2_gram5_checked

private def box11137_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_2_gram2_right.bind (run row11137Orientation.signs 9 0x64b9b6818671b17561a4b1a381a371a3a671))).map Grid.toRows)
private def box11137_2_gram6_run0 : Option (Grid 12) := box11137_2_gram6_run0Rows.map Grid.ofRows
private theorem box11137_2_gram6_run0_eq : (box11137_2_gram2_right.bind (run row11137Orientation.signs 9 0x64b9b6818671b17561a4b1a381a371a3a671)) = box11137_2_gram6_run0 := by decide +kernel

private theorem box11137_2_gram6_run : box11137_2_gram2_right.bind (run row11137Orientation.signs 9 0x64b9b6818671b17561a4b1a381a371a3a671) = box11137_2_gram6_run0 :=
  box11137_2_gram6_run0_eq

def box11137_2_gram6 : Tree 12 := .close 9 0x64b9b6818671b17561a4b1a381a371a3a671
private theorem box11137_2_gram6_checked : box11137_2_gram6.checkToFrom row11137Orientation.signs (fun _ => false) box11137_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box11137_2_gram6_run (by decide +kernel)

def box11137_2_gram2 : Tree 12 := .split 3 0x9041408181a3 1 10 (139133377179221) box11137_2_gram3 box11137_2_gram6
private theorem box11137_2_gram2_checked : box11137_2_gram2.checkToFrom row11137Orientation.signs (fun _ => false) box11137_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box11137_2_gram2_run box11137_2_gram2_left_eq box11137_2_gram2_right_eq box11137_2_gram3_checked box11137_2_gram6_checked

def box11137_2_gram0 : Tree 12 := .split 17 0x82a540215197a187a2b5b29551a3b3a895b7b3a793a753a7ba9782a49384b184a083 1 10 (102643234189745) box11137_2_gram1 box11137_2_gram2
private theorem box11137_2_gram0_checked : box11137_2_gram0.checkToFrom row11137Orientation.signs (fun _ => false) box11137_2_start = true :=
  Tree.checkToFrom_split_eq box11137_2_gram0_run box11137_2_gram0_left_eq box11137_2_gram0_right_eq box11137_2_gram1_checked box11137_2_gram2_checked

def box11137_2 : CoherenceTree 12 := .box box11137_2_gram0

theorem box11137_2_checked : box11137_2.withAngles row11137Pattern row11137Orientation.signs row11137Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11137Pattern) (s := row11137Orientation.signs) (cuts := row11137Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box11137_2_gram0)
    box11137_2_start_eq box11137_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
