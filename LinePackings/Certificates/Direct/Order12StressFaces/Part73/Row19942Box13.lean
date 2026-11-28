module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row19942Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row19942Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19942 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19942_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19942Pattern row19942Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box19942_13_start : Option (Grid 12) := box19942_13_startRows.map Grid.ofRows
private theorem box19942_13_start_eq : (some (angleStart row19942Pattern row19942Cuts (208590549928640, 208959985835573))) = box19942_13_start := by decide +kernel

private def box19942_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19942_13_start.bind (run row19942Orientation.signs 32 0x536265326320321021535362605250212130321021535362213032102153536232102153536221303210215321303210215365b2213032102153213032102153213032106375217521303210))).map Grid.toRows)
private def box19942_13_gram0_run0 : Option (Grid 12) := box19942_13_gram0_run0Rows.map Grid.ofRows
private theorem box19942_13_gram0_run0_eq : (box19942_13_start.bind (run row19942Orientation.signs 32 0x536265326320321021535362605250212130321021535362213032102153536232102153536221303210215321303210215365b2213032102153213032102153213032106375217521303210)) = box19942_13_gram0_run0 := by decide +kernel

private def box19942_13_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19942_13_gram0_run0.bind (run row19942Orientation.signs 6 0x536265326320321021535362))).map Grid.toRows)
private def box19942_13_gram0_run32 : Option (Grid 12) := box19942_13_gram0_run32Rows.map Grid.ofRows
private theorem box19942_13_gram0_run32_eq : (box19942_13_gram0_run0.bind (run row19942Orientation.signs 6 0x536265326320321021535362)) = box19942_13_gram0_run32 := by decide +kernel

private theorem box19942_13_gram0_run : box19942_13_start.bind (run row19942Orientation.signs 38 0x536265326320321021535362605250212130321021535362213032102153536232102153536221303210215321303210215365b2213032102153213032102153213032106375217521303210) = box19942_13_gram0_run32 :=
  run_from_eq row19942Orientation.signs 32 6 0x536265326320321021535362605250212130321021535362213032102153536232102153536221303210215321303210215365b2213032102153213032102153213032106375217521303210 box19942_13_gram0_run0_eq (box19942_13_gram0_run32_eq)

def box19942_13_gram0 : Tree 12 := .close 38 0x536265326320321021535362605250212130321021535362213032102153536232102153536221303210215321303210215365b2213032102153213032102153213032106375217521303210
private theorem box19942_13_gram0_checked : box19942_13_gram0.checkToFrom row19942Orientation.signs (fun _ => false) box19942_13_start = true :=
  Tree.checkToFrom_close_eq box19942_13_gram0_run (by decide +kernel)

def box19942_13 : CoherenceTree 12 := .box box19942_13_gram0

theorem box19942_13_checked : box19942_13.withAngles row19942Pattern row19942Orientation.signs row19942Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19942Pattern) (s := row19942Orientation.signs) (cuts := row19942Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box19942_13_gram0)
    box19942_13_start_eq box19942_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
