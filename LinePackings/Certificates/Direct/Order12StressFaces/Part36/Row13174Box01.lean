module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13174 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13174_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13174Pattern row13174Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box13174_1_start : Option (Grid 12) := box13174_1_startRows.map Grid.ofRows
private theorem box13174_1_start_eq : (some (angleStart row13174Pattern row13174Cuts (205265626766245, 206004498580110))) = box13174_1_start := by decide +kernel

private def box13174_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_1_start.bind (run row13174Orientation.signs 32 0x92b692a6b9a4b253a962a971a2719271b341432121303210b1a742972197a296728582534372917292714271b74121303210b1a7429721977285827382532130321021979172a9719271b741213042103210b1972197b385917421303210))).map Grid.toRows)
private def box13174_1_gram0_run0 : Option (Grid 12) := box13174_1_gram0_run0Rows.map Grid.ofRows
private theorem box13174_1_gram0_run0_eq : (box13174_1_start.bind (run row13174Orientation.signs 32 0x92b692a6b9a4b253a962a971a2719271b341432121303210b1a742972197a296728582534372917292714271b74121303210b1a7429721977285827382532130321021979172a9719271b741213042103210b1972197b385917421303210)) = box13174_1_gram0_run0 := by decide +kernel

private def box13174_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_1_gram0_run0.bind (run row13174Orientation.signs 15 0x92b692a6b9a4b253a962a971a2719271b341432121303210b1a742972197))).map Grid.toRows)
private def box13174_1_gram0_run32 : Option (Grid 12) := box13174_1_gram0_run32Rows.map Grid.ofRows
private theorem box13174_1_gram0_run32_eq : (box13174_1_gram0_run0.bind (run row13174Orientation.signs 15 0x92b692a6b9a4b253a962a971a2719271b341432121303210b1a742972197)) = box13174_1_gram0_run32 := by decide +kernel

private theorem box13174_1_gram0_run : box13174_1_start.bind (run row13174Orientation.signs 47 0x92b692a6b9a4b253a962a971a2719271b341432121303210b1a742972197a296728582534372917292714271b74121303210b1a7429721977285827382532130321021979172a9719271b741213042103210b1972197b385917421303210) = box13174_1_gram0_run32 :=
  run_from_eq row13174Orientation.signs 32 15 0x92b692a6b9a4b253a962a971a2719271b341432121303210b1a742972197a296728582534372917292714271b74121303210b1a7429721977285827382532130321021979172a9719271b741213042103210b1972197b385917421303210 box13174_1_gram0_run0_eq (box13174_1_gram0_run32_eq)

def box13174_1_gram0 : Tree 12 := .close 47 0x92b692a6b9a4b253a962a971a2719271b341432121303210b1a742972197a296728582534372917292714271b74121303210b1a7429721977285827382532130321021979172a9719271b741213042103210b1972197b385917421303210
private theorem box13174_1_gram0_checked : box13174_1_gram0.checkToFrom row13174Orientation.signs (fun _ => false) box13174_1_start = true :=
  Tree.checkToFrom_close_eq box13174_1_gram0_run (by decide +kernel)

def box13174_1 : CoherenceTree 12 := .box box13174_1_gram0

theorem box13174_1_checked : box13174_1.withAngles row13174Pattern row13174Orientation.signs row13174Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13174Pattern) (s := row13174Orientation.signs) (cuts := row13174Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box13174_1_gram0)
    box13174_1_start_eq box13174_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
