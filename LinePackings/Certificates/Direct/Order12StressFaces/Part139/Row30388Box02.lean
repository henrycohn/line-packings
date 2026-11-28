module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30388Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30388Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30388 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30388_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30388Pattern row30388Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box30388_2_start : Option (Grid 12) := box30388_2_startRows.map Grid.ofRows
private theorem box30388_2_start_eq : (some (angleStart row30388Pattern row30388Cuts (206743370393976, 207482242207841))) = box30388_2_start := by decide +kernel

private def box30388_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_2_start.bind (run row30388Orientation.signs 32 0x218582a442a38243814331a242a132a1a231423132a021a0327021a7a276a762a2102195a0434081a2979276a19491843184a0939043804376b943a943a891a8a793a08392734081))).map Grid.toRows)
private def box30388_2_gram0_run0 : Option (Grid 12) := box30388_2_gram0_run0Rows.map Grid.ofRows
private theorem box30388_2_gram0_run0_eq : (box30388_2_start.bind (run row30388Orientation.signs 32 0x218582a442a38243814331a242a132a1a231423132a021a0327021a7a276a762a2102195a0434081a2979276a19491843184a0939043804376b943a943a891a8a793a08392734081)) = box30388_2_gram0_run0 := by decide +kernel

private def box30388_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_2_gram0_run0.bind (run row30388Orientation.signs 4 0x218582a442a38243))).map Grid.toRows)
private def box30388_2_gram0_run32 : Option (Grid 12) := box30388_2_gram0_run32Rows.map Grid.ofRows
private theorem box30388_2_gram0_run32_eq : (box30388_2_gram0_run0.bind (run row30388Orientation.signs 4 0x218582a442a38243)) = box30388_2_gram0_run32 := by decide +kernel

private theorem box30388_2_gram0_run : box30388_2_start.bind (run row30388Orientation.signs 36 0x218582a442a38243814331a242a132a1a231423132a021a0327021a7a276a762a2102195a0434081a2979276a19491843184a0939043804376b943a943a891a8a793a08392734081) = box30388_2_gram0_run32 :=
  run_from_eq row30388Orientation.signs 32 4 0x218582a442a38243814331a242a132a1a231423132a021a0327021a7a276a762a2102195a0434081a2979276a19491843184a0939043804376b943a943a891a8a793a08392734081 box30388_2_gram0_run0_eq (box30388_2_gram0_run32_eq)

def box30388_2_gram0 : Tree 12 := .close 36 0x218582a442a38243814331a242a132a1a231423132a021a0327021a7a276a762a2102195a0434081a2979276a19491843184a0939043804376b943a943a891a8a793a08392734081
private theorem box30388_2_gram0_checked : box30388_2_gram0.checkToFrom row30388Orientation.signs (fun _ => false) box30388_2_start = true :=
  Tree.checkToFrom_close_eq box30388_2_gram0_run (by decide +kernel)

def box30388_2 : CoherenceTree 12 := .box box30388_2_gram0

theorem box30388_2_checked : box30388_2.withAngles row30388Pattern row30388Orientation.signs row30388Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30388Pattern) (s := row30388Orientation.signs) (cuts := row30388Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box30388_2_gram0)
    box30388_2_start_eq box30388_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
