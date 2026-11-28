module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13255Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13255Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13255 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13255_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13255Pattern row13255Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box13255_0_start : Option (Grid 12) := box13255_0_startRows.map Grid.ofRows
private theorem box13255_0_start_eq : (some (angleStart row13255Pattern row13255Cuts (203787883138514, 204526754952379))) = box13255_0_start := by decide +kernel

private def box13255_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_0_start.bind (run row13255Orientation.signs 28 0x10a3a062a032603232a1a23121303210a27621a3a27172616120213032102130321072a6a276213032102130321061a772a661a421303210))).map Grid.toRows)
private def box13255_0_gram0_run0 : Option (Grid 12) := box13255_0_gram0_run0Rows.map Grid.ofRows
private theorem box13255_0_gram0_run0_eq : (box13255_0_start.bind (run row13255Orientation.signs 28 0x10a3a062a032603232a1a23121303210a27621a3a27172616120213032102130321072a6a276213032102130321061a772a661a421303210)) = box13255_0_gram0_run0 := by decide +kernel

private theorem box13255_0_gram0_run : box13255_0_start.bind (run row13255Orientation.signs 28 0x10a3a062a032603232a1a23121303210a27621a3a27172616120213032102130321072a6a276213032102130321061a772a661a421303210) = box13255_0_gram0_run0 :=
  box13255_0_gram0_run0_eq

def box13255_0_gram0 : Tree 12 := .close 28 0x10a3a062a032603232a1a23121303210a27621a3a27172616120213032102130321072a6a276213032102130321061a772a661a421303210
private theorem box13255_0_gram0_checked : box13255_0_gram0.checkToFrom row13255Orientation.signs (fun _ => false) box13255_0_start = true :=
  Tree.checkToFrom_close_eq box13255_0_gram0_run (by decide +kernel)

def box13255_0 : CoherenceTree 12 := .box box13255_0_gram0

theorem box13255_0_checked : box13255_0.withAngles row13255Pattern row13255Orientation.signs row13255Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13255Pattern) (s := row13255Orientation.signs) (cuts := row13255Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box13255_0_gram0)
    box13255_0_start_eq box13255_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
