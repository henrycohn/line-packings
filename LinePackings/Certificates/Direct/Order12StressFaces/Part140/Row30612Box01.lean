module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30612 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30612_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30612Pattern row30612Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box30612_1_start : Option (Grid 12) := box30612_1_startRows.map Grid.ofRows
private theorem box30612_1_start_eq : (some (angleStart row30612Pattern row30612Cuts (206743370393976, 207112806300908))) = box30612_1_start := by decide +kernel

private def box30612_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_1_start.bind (run row30612Orientation.signs 22 0x5062605250615021216021656143604340613160216061436043436140613160614360434061316061433160))).map Grid.toRows)
private def box30612_1_gram0_run0 : Option (Grid 12) := box30612_1_gram0_run0Rows.map Grid.ofRows
private theorem box30612_1_gram0_run0_eq : (box30612_1_start.bind (run row30612Orientation.signs 22 0x5062605250615021216021656143604340613160216061436043436140613160614360434061316061433160)) = box30612_1_gram0_run0 := by decide +kernel

private theorem box30612_1_gram0_run : box30612_1_start.bind (run row30612Orientation.signs 22 0x5062605250615021216021656143604340613160216061436043436140613160614360434061316061433160) = box30612_1_gram0_run0 :=
  box30612_1_gram0_run0_eq

def box30612_1_gram0 : Tree 12 := .close 22 0x5062605250615021216021656143604340613160216061436043436140613160614360434061316061433160
private theorem box30612_1_gram0_checked : box30612_1_gram0.checkToFrom row30612Orientation.signs (fun _ => false) box30612_1_start = true :=
  Tree.checkToFrom_close_eq box30612_1_gram0_run (by decide +kernel)

def box30612_1 : CoherenceTree 12 := .box box30612_1_gram0

theorem box30612_1_checked : box30612_1.withAngles row30612Pattern row30612Orientation.signs row30612Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30612Pattern) (s := row30612Orientation.signs) (cuts := row30612Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box30612_1_gram0)
    box30612_1_start_eq box30612_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
