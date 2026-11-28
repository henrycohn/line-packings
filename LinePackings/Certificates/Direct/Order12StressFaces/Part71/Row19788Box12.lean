module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19788 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19788_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19788Pattern row19788Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box19788_12_start : Option (Grid 12) := box19788_12_startRows.map Grid.ofRows
private theorem box19788_12_start_eq : (some (angleStart row19788Pattern row19788Cuts (208221114021707, 208590549928640))) = box19788_12_start := by decide +kernel

private def box19788_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_12_start.bind (run row19788Orientation.signs 32 0x21535362653221306320321021535362213032102153536221303210215353622130321021535362213032102153536265712130612032102153605260325021213032102153213032102153213032102153213032102153213032106375215321303210))).map Grid.toRows)
private def box19788_12_gram0_run0 : Option (Grid 12) := box19788_12_gram0_run0Rows.map Grid.ofRows
private theorem box19788_12_gram0_run0_eq : (box19788_12_start.bind (run row19788Orientation.signs 32 0x21535362653221306320321021535362213032102153536221303210215353622130321021535362213032102153536265712130612032102153605260325021213032102153213032102153213032102153213032102153213032106375215321303210)) = box19788_12_gram0_run0 := by decide +kernel

private def box19788_12_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_12_gram0_run0.bind (run row19788Orientation.signs 18 0x215353626532213063203210215353622130321021535362213032102153536221303210))).map Grid.toRows)
private def box19788_12_gram0_run32 : Option (Grid 12) := box19788_12_gram0_run32Rows.map Grid.ofRows
private theorem box19788_12_gram0_run32_eq : (box19788_12_gram0_run0.bind (run row19788Orientation.signs 18 0x215353626532213063203210215353622130321021535362213032102153536221303210)) = box19788_12_gram0_run32 := by decide +kernel

private theorem box19788_12_gram0_run : box19788_12_start.bind (run row19788Orientation.signs 50 0x21535362653221306320321021535362213032102153536221303210215353622130321021535362213032102153536265712130612032102153605260325021213032102153213032102153213032102153213032102153213032106375215321303210) = box19788_12_gram0_run32 :=
  run_from_eq row19788Orientation.signs 32 18 0x21535362653221306320321021535362213032102153536221303210215353622130321021535362213032102153536265712130612032102153605260325021213032102153213032102153213032102153213032102153213032106375215321303210 box19788_12_gram0_run0_eq (box19788_12_gram0_run32_eq)

def box19788_12_gram0 : Tree 12 := .close 50 0x21535362653221306320321021535362213032102153536221303210215353622130321021535362213032102153536265712130612032102153605260325021213032102153213032102153213032102153213032102153213032106375215321303210
private theorem box19788_12_gram0_checked : box19788_12_gram0.checkToFrom row19788Orientation.signs (fun _ => false) box19788_12_start = true :=
  Tree.checkToFrom_close_eq box19788_12_gram0_run (by decide +kernel)

def box19788_12 : CoherenceTree 12 := .box box19788_12_gram0

theorem box19788_12_checked : box19788_12.withAngles row19788Pattern row19788Orientation.signs row19788Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19788Pattern) (s := row19788Orientation.signs) (cuts := row19788Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box19788_12_gram0)
    box19788_12_start_eq box19788_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
