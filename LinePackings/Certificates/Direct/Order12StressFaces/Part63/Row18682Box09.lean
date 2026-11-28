module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18682Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18682Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18682 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18682_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18682Pattern row18682Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box18682_9_start : Option (Grid 12) := box18682_9_startRows.map Grid.ofRows
private theorem box18682_9_start_eq : (some (angleStart row18682Pattern row18682Cuts (208590549928640, 208959985835573))) = box18682_9_start := by decide +kernel

private def box18682_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_9_start.bind (run row18682Orientation.signs 32 0xb78070b880b7b087b062b271726121303210b098b18790877083b0612130321087b9b79898b7b987b187b18381739073b1632153605265326031503150212130321087b9b798b39893b7b397b98793878793215353616351325121303210))).map Grid.toRows)
private def box18682_9_gram0_run0 : Option (Grid 12) := box18682_9_gram0_run0Rows.map Grid.ofRows
private theorem box18682_9_gram0_run0_eq : (box18682_9_start.bind (run row18682Orientation.signs 32 0xb78070b880b7b087b062b271726121303210b098b18790877083b0612130321087b9b79898b7b987b187b18381739073b1632153605265326031503150212130321087b9b798b39893b7b397b98793878793215353616351325121303210)) = box18682_9_gram0_run0 := by decide +kernel

private def box18682_9_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_9_gram0_run0.bind (run row18682Orientation.signs 15 0xb78070b880b7b087b062b271726121303210b098b18790877083b0612130))).map Grid.toRows)
private def box18682_9_gram0_run32 : Option (Grid 12) := box18682_9_gram0_run32Rows.map Grid.ofRows
private theorem box18682_9_gram0_run32_eq : (box18682_9_gram0_run0.bind (run row18682Orientation.signs 15 0xb78070b880b7b087b062b271726121303210b098b18790877083b0612130)) = box18682_9_gram0_run32 := by decide +kernel

private theorem box18682_9_gram0_run : box18682_9_start.bind (run row18682Orientation.signs 47 0xb78070b880b7b087b062b271726121303210b098b18790877083b0612130321087b9b79898b7b987b187b18381739073b1632153605265326031503150212130321087b9b798b39893b7b397b98793878793215353616351325121303210) = box18682_9_gram0_run32 :=
  run_from_eq row18682Orientation.signs 32 15 0xb78070b880b7b087b062b271726121303210b098b18790877083b0612130321087b9b79898b7b987b187b18381739073b1632153605265326031503150212130321087b9b798b39893b7b397b98793878793215353616351325121303210 box18682_9_gram0_run0_eq (box18682_9_gram0_run32_eq)

def box18682_9_gram0 : Tree 12 := .close 47 0xb78070b880b7b087b062b271726121303210b098b18790877083b0612130321087b9b79898b7b987b187b18381739073b1632153605265326031503150212130321087b9b798b39893b7b397b98793878793215353616351325121303210
private theorem box18682_9_gram0_checked : box18682_9_gram0.checkToFrom row18682Orientation.signs (fun _ => false) box18682_9_start = true :=
  Tree.checkToFrom_close_eq box18682_9_gram0_run (by decide +kernel)

def box18682_9 : CoherenceTree 12 := .box box18682_9_gram0

theorem box18682_9_checked : box18682_9.withAngles row18682Pattern row18682Orientation.signs row18682Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18682Pattern) (s := row18682Orientation.signs) (cuts := row18682Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box18682_9_gram0)
    box18682_9_start_eq box18682_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
