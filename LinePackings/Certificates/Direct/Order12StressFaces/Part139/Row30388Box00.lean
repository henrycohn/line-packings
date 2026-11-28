module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30388Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30388Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30388 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30388_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30388Pattern row30388Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box30388_0_start : Option (Grid 12) := box30388_0_startRows.map Grid.ofRows
private theorem box30388_0_start_eq : (some (angleStart row30388Pattern row30388Cuts (203787883138514, 205265626766245))) = box30388_0_start := by decide +kernel

private def box30388_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_0_start.bind (run row30388Orientation.signs 26 0xa32132a021a0a120a210a2762195a043a762a231a2979276a19491843184215376b943a943a891a85397a793a083927340813270))).map Grid.toRows)
private def box30388_0_gram0_run0 : Option (Grid 12) := box30388_0_gram0_run0Rows.map Grid.ofRows
private theorem box30388_0_gram0_run0_eq : (box30388_0_start.bind (run row30388Orientation.signs 26 0xa32132a021a0a120a210a2762195a043a762a231a2979276a19491843184215376b943a943a891a85397a793a083927340813270)) = box30388_0_gram0_run0 := by decide +kernel

private theorem box30388_0_gram0_run : box30388_0_start.bind (run row30388Orientation.signs 26 0xa32132a021a0a120a210a2762195a043a762a231a2979276a19491843184215376b943a943a891a85397a793a083927340813270) = box30388_0_gram0_run0 :=
  box30388_0_gram0_run0_eq

def box30388_0_gram0 : Tree 12 := .close 26 0xa32132a021a0a120a210a2762195a043a762a231a2979276a19491843184215376b943a943a891a85397a793a083927340813270
private theorem box30388_0_gram0_checked : box30388_0_gram0.checkToFrom row30388Orientation.signs (fun _ => false) box30388_0_start = true :=
  Tree.checkToFrom_close_eq box30388_0_gram0_run (by decide +kernel)

def box30388_0 : CoherenceTree 12 := .box box30388_0_gram0

theorem box30388_0_checked : box30388_0.withAngles row30388Pattern row30388Orientation.signs row30388Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30388Pattern) (s := row30388Orientation.signs) (cuts := row30388Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box30388_0_gram0)
    box30388_0_start_eq box30388_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
