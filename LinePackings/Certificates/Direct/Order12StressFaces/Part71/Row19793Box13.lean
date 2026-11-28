module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19793Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19793Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19793 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19793_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19793Pattern row19793Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box19793_13_start : Option (Grid 12) := box19793_13_startRows.map Grid.ofRows
private theorem box19793_13_start_eq : (some (angleStart row19793Pattern row19793Cuts (208590549928640, 208959985835573))) = box19793_13_start := by decide +kernel

private def box19793_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_13_start.bind (run row19793Orientation.signs 32 0x60526532603263513251502121303210215353622130612032102153536221303210215353626571213061203210215353626052657150212130612032102153605260322130321021532130321021535021213032102153213032106375215321303210))).map Grid.toRows)
private def box19793_13_gram0_run0 : Option (Grid 12) := box19793_13_gram0_run0Rows.map Grid.ofRows
private theorem box19793_13_gram0_run0_eq : (box19793_13_start.bind (run row19793Orientation.signs 32 0x60526532603263513251502121303210215353622130612032102153536221303210215353626571213061203210215353626052657150212130612032102153605260322130321021532130321021535021213032102153213032106375215321303210)) = box19793_13_gram0_run0 := by decide +kernel

private def box19793_13_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_13_gram0_run0.bind (run row19793Orientation.signs 18 0x605265326032635132515021213032102153536221306120321021535362213032102153))).map Grid.toRows)
private def box19793_13_gram0_run32 : Option (Grid 12) := box19793_13_gram0_run32Rows.map Grid.ofRows
private theorem box19793_13_gram0_run32_eq : (box19793_13_gram0_run0.bind (run row19793Orientation.signs 18 0x605265326032635132515021213032102153536221306120321021535362213032102153)) = box19793_13_gram0_run32 := by decide +kernel

private theorem box19793_13_gram0_run : box19793_13_start.bind (run row19793Orientation.signs 50 0x60526532603263513251502121303210215353622130612032102153536221303210215353626571213061203210215353626052657150212130612032102153605260322130321021532130321021535021213032102153213032106375215321303210) = box19793_13_gram0_run32 :=
  run_from_eq row19793Orientation.signs 32 18 0x60526532603263513251502121303210215353622130612032102153536221303210215353626571213061203210215353626052657150212130612032102153605260322130321021532130321021535021213032102153213032106375215321303210 box19793_13_gram0_run0_eq (box19793_13_gram0_run32_eq)

def box19793_13_gram0 : Tree 12 := .close 50 0x60526532603263513251502121303210215353622130612032102153536221303210215353626571213061203210215353626052657150212130612032102153605260322130321021532130321021535021213032102153213032106375215321303210
private theorem box19793_13_gram0_checked : box19793_13_gram0.checkToFrom row19793Orientation.signs (fun _ => false) box19793_13_start = true :=
  Tree.checkToFrom_close_eq box19793_13_gram0_run (by decide +kernel)

def box19793_13 : CoherenceTree 12 := .box box19793_13_gram0

theorem box19793_13_checked : box19793_13.withAngles row19793Pattern row19793Orientation.signs row19793Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19793Pattern) (s := row19793Orientation.signs) (cuts := row19793Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box19793_13_gram0)
    box19793_13_start_eq box19793_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
