module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23979Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23979Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23979 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23979_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23979Pattern row23979Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box23979_0_start : Option (Grid 12) := box23979_0_startRows.map Grid.ofRows
private theorem box23979_0_start_eq : (some (angleStart row23979Pattern row23979Cuts (203787883138514, 205265626766245))) = box23979_0_start := by decide +kernel

private def box23979_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_0_start.bind (run row23979Orientation.signs 32 0x218682b4b2734253b3827382b3428432813287b14321324021307120b2a74253a24387b2ba4281327132432132402130b2a77095a2534253ba424321502132402130a2534253b281432132402130321043212130321097a573a5a3957382214021303210))).map Grid.toRows)
private def box23979_0_gram0_run0 : Option (Grid 12) := box23979_0_gram0_run0Rows.map Grid.ofRows
private theorem box23979_0_gram0_run0_eq : (box23979_0_start.bind (run row23979Orientation.signs 32 0x218682b4b2734253b3827382b3428432813287b14321324021307120b2a74253a24387b2ba4281327132432132402130b2a77095a2534253ba424321502132402130a2534253b281432132402130321043212130321097a573a5a3957382214021303210)) = box23979_0_gram0_run0 := by decide +kernel

private def box23979_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_0_gram0_run0.bind (run row23979Orientation.signs 18 0x218682b4b2734253b3827382b3428432813287b14321324021307120b2a74253a24387b2))).map Grid.toRows)
private def box23979_0_gram0_run32 : Option (Grid 12) := box23979_0_gram0_run32Rows.map Grid.ofRows
private theorem box23979_0_gram0_run32_eq : (box23979_0_gram0_run0.bind (run row23979Orientation.signs 18 0x218682b4b2734253b3827382b3428432813287b14321324021307120b2a74253a24387b2)) = box23979_0_gram0_run32 := by decide +kernel

private theorem box23979_0_gram0_run : box23979_0_start.bind (run row23979Orientation.signs 50 0x218682b4b2734253b3827382b3428432813287b14321324021307120b2a74253a24387b2ba4281327132432132402130b2a77095a2534253ba424321502132402130a2534253b281432132402130321043212130321097a573a5a3957382214021303210) = box23979_0_gram0_run32 :=
  run_from_eq row23979Orientation.signs 32 18 0x218682b4b2734253b3827382b3428432813287b14321324021307120b2a74253a24387b2ba4281327132432132402130b2a77095a2534253ba424321502132402130a2534253b281432132402130321043212130321097a573a5a3957382214021303210 box23979_0_gram0_run0_eq (box23979_0_gram0_run32_eq)

def box23979_0_gram0 : Tree 12 := .close 50 0x218682b4b2734253b3827382b3428432813287b14321324021307120b2a74253a24387b2ba4281327132432132402130b2a77095a2534253ba424321502132402130a2534253b281432132402130321043212130321097a573a5a3957382214021303210
private theorem box23979_0_gram0_checked : box23979_0_gram0.checkToFrom row23979Orientation.signs (fun _ => false) box23979_0_start = true :=
  Tree.checkToFrom_close_eq box23979_0_gram0_run (by decide +kernel)

def box23979_0 : CoherenceTree 12 := .box box23979_0_gram0

theorem box23979_0_checked : box23979_0.withAngles row23979Pattern row23979Orientation.signs row23979Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23979Pattern) (s := row23979Orientation.signs) (cuts := row23979Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box23979_0_gram0)
    box23979_0_start_eq box23979_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
