module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28709Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28709Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28709 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28709_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28709Pattern row28709Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box28709_0_start : Option (Grid 12) := box28709_0_startRows.map Grid.ofRows
private theorem box28709_0_start_eq : (some (angleStart row28709Pattern row28709Cuts (203787883138514, 205265626766245))) = box28709_0_start := by decide +kernel

private def box28709_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_0_start.bind (run row28709Orientation.signs 32 0x40636072706264977694709464b3b653978194a0762064a943a9b398649771947094769260724091978194a060a9b9a8927671947094a6b3b9a3b6534391409194a0))).map Grid.toRows)
private def box28709_0_gram0_run0 : Option (Grid 12) := box28709_0_gram0_run0Rows.map Grid.ofRows
private theorem box28709_0_gram0_run0_eq : (box28709_0_start.bind (run row28709Orientation.signs 32 0x40636072706264977694709464b3b653978194a0762064a943a9b398649771947094769260724091978194a060a9b9a8927671947094a6b3b9a3b6534391409194a0)) = box28709_0_gram0_run0 := by decide +kernel

private def box28709_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_0_gram0_run0.bind (run row28709Orientation.signs 1 0x4063))).map Grid.toRows)
private def box28709_0_gram0_run32 : Option (Grid 12) := box28709_0_gram0_run32Rows.map Grid.ofRows
private theorem box28709_0_gram0_run32_eq : (box28709_0_gram0_run0.bind (run row28709Orientation.signs 1 0x4063)) = box28709_0_gram0_run32 := by decide +kernel

private theorem box28709_0_gram0_run : box28709_0_start.bind (run row28709Orientation.signs 33 0x40636072706264977694709464b3b653978194a0762064a943a9b398649771947094769260724091978194a060a9b9a8927671947094a6b3b9a3b6534391409194a0) = box28709_0_gram0_run32 :=
  run_from_eq row28709Orientation.signs 32 1 0x40636072706264977694709464b3b653978194a0762064a943a9b398649771947094769260724091978194a060a9b9a8927671947094a6b3b9a3b6534391409194a0 box28709_0_gram0_run0_eq (box28709_0_gram0_run32_eq)

def box28709_0_gram0 : Tree 12 := .close 33 0x40636072706264977694709464b3b653978194a0762064a943a9b398649771947094769260724091978194a060a9b9a8927671947094a6b3b9a3b6534391409194a0
private theorem box28709_0_gram0_checked : box28709_0_gram0.checkToFrom row28709Orientation.signs (fun _ => false) box28709_0_start = true :=
  Tree.checkToFrom_close_eq box28709_0_gram0_run (by decide +kernel)

def box28709_0 : CoherenceTree 12 := .box box28709_0_gram0

theorem box28709_0_checked : box28709_0.withAngles row28709Pattern row28709Orientation.signs row28709Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28709Pattern) (s := row28709Orientation.signs) (cuts := row28709Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box28709_0_gram0)
    box28709_0_start_eq box28709_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
