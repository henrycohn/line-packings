module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22837Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22837Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22837 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22837_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22837Pattern row22837Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box22837_1_start : Option (Grid 12) := box22837_1_startRows.map Grid.ofRows
private theorem box22837_1_start_eq : (some (angleStart row22837Pattern row22837Cuts (205265626766245, 206004498580110))) = box22837_1_start := by decide +kernel

private def box22837_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_1_start.bind (run row22837Orientation.signs 32 0x71b6b17676846184867476b186ba61baa6846184a674867476b1b871618461a261baa6742153b17571a47684a18486403210a187869486742153649021303210))).map Grid.toRows)
private def box22837_1_gram0_run0 : Option (Grid 12) := box22837_1_gram0_run0Rows.map Grid.ofRows
private theorem box22837_1_gram0_run0_eq : (box22837_1_start.bind (run row22837Orientation.signs 32 0x71b6b17676846184867476b186ba61baa6846184a674867476b1b871618461a261baa6742153b17571a47684a18486403210a187869486742153649021303210)) = box22837_1_gram0_run0 := by decide +kernel

private theorem box22837_1_gram0_run : box22837_1_start.bind (run row22837Orientation.signs 32 0x71b6b17676846184867476b186ba61baa6846184a674867476b1b871618461a261baa6742153b17571a47684a18486403210a187869486742153649021303210) = box22837_1_gram0_run0 :=
  box22837_1_gram0_run0_eq

def box22837_1_gram0 : Tree 12 := .close 32 0x71b6b17676846184867476b186ba61baa6846184a674867476b1b871618461a261baa6742153b17571a47684a18486403210a187869486742153649021303210
private theorem box22837_1_gram0_checked : box22837_1_gram0.checkToFrom row22837Orientation.signs (fun _ => false) box22837_1_start = true :=
  Tree.checkToFrom_close_eq box22837_1_gram0_run (by decide +kernel)

def box22837_1 : CoherenceTree 12 := .box box22837_1_gram0

theorem box22837_1_checked : box22837_1.withAngles row22837Pattern row22837Orientation.signs row22837Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22837Pattern) (s := row22837Orientation.signs) (cuts := row22837Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box22837_1_gram0)
    box22837_1_start_eq box22837_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
