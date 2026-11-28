module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27938 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27938_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27938Pattern row27938Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box27938_0_start : Option (Grid 12) := box27938_0_startRows.map Grid.ofRows
private theorem box27938_0_start_eq : (some (angleStart row27938Pattern row27938Cuts (203787883138514, 204526754952379))) = box27938_0_start := by decide +kernel

private def box27938_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_0_start.bind (run row27938Orientation.signs 17 0x92409420429792a6a294947292409230321021303210927494602160964060422130))).map Grid.toRows)
private def box27938_0_gram0_run0 : Option (Grid 12) := box27938_0_gram0_run0Rows.map Grid.ofRows
private theorem box27938_0_gram0_run0_eq : (box27938_0_start.bind (run row27938Orientation.signs 17 0x92409420429792a6a294947292409230321021303210927494602160964060422130)) = box27938_0_gram0_run0 := by decide +kernel

private theorem box27938_0_gram0_run : box27938_0_start.bind (run row27938Orientation.signs 17 0x92409420429792a6a294947292409230321021303210927494602160964060422130) = box27938_0_gram0_run0 :=
  box27938_0_gram0_run0_eq

def box27938_0_gram0 : Tree 12 := .close 17 0x92409420429792a6a294947292409230321021303210927494602160964060422130
private theorem box27938_0_gram0_checked : box27938_0_gram0.checkToFrom row27938Orientation.signs (fun _ => false) box27938_0_start = true :=
  Tree.checkToFrom_close_eq box27938_0_gram0_run (by decide +kernel)

def box27938_0 : CoherenceTree 12 := .box box27938_0_gram0

theorem box27938_0_checked : box27938_0.withAngles row27938Pattern row27938Orientation.signs row27938Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27938Pattern) (s := row27938Orientation.signs) (cuts := row27938Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box27938_0_gram0)
    box27938_0_start_eq box27938_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
