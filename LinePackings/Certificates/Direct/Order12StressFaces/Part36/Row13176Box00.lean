module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13176 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13176_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13176Pattern row13176Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box13176_0_start : Option (Grid 12) := box13176_0_startRows.map Grid.ofRows
private theorem box13176_0_start_eq : (some (angleStart row13176Pattern row13176Cuts (203787883138514, 204526754952379))) = box13176_0_start := by decide +kernel

private def box13176_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_0_start.bind (run row13176Orientation.signs 32 0xa06360a2a362a062a251213060b832a6a276a374b074a372a2514031a0b8b0864375a1b4b1745174b054213051ba86b963b943b993b853b854a7b1a7a8b563723270))).map Grid.toRows)
private def box13176_0_gram0_run0 : Option (Grid 12) := box13176_0_gram0_run0Rows.map Grid.ofRows
private theorem box13176_0_gram0_run0_eq : (box13176_0_start.bind (run row13176Orientation.signs 32 0xa06360a2a362a062a251213060b832a6a276a374b074a372a2514031a0b8b0864375a1b4b1745174b054213051ba86b963b943b993b853b854a7b1a7a8b563723270)) = box13176_0_gram0_run0 := by decide +kernel

private def box13176_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_0_gram0_run0.bind (run row13176Orientation.signs 1 0xa063))).map Grid.toRows)
private def box13176_0_gram0_run32 : Option (Grid 12) := box13176_0_gram0_run32Rows.map Grid.ofRows
private theorem box13176_0_gram0_run32_eq : (box13176_0_gram0_run0.bind (run row13176Orientation.signs 1 0xa063)) = box13176_0_gram0_run32 := by decide +kernel

private theorem box13176_0_gram0_run : box13176_0_start.bind (run row13176Orientation.signs 33 0xa06360a2a362a062a251213060b832a6a276a374b074a372a2514031a0b8b0864375a1b4b1745174b054213051ba86b963b943b993b853b854a7b1a7a8b563723270) = box13176_0_gram0_run32 :=
  run_from_eq row13176Orientation.signs 32 1 0xa06360a2a362a062a251213060b832a6a276a374b074a372a2514031a0b8b0864375a1b4b1745174b054213051ba86b963b943b993b853b854a7b1a7a8b563723270 box13176_0_gram0_run0_eq (box13176_0_gram0_run32_eq)

def box13176_0_gram0 : Tree 12 := .close 33 0xa06360a2a362a062a251213060b832a6a276a374b074a372a2514031a0b8b0864375a1b4b1745174b054213051ba86b963b943b993b853b854a7b1a7a8b563723270
private theorem box13176_0_gram0_checked : box13176_0_gram0.checkToFrom row13176Orientation.signs (fun _ => false) box13176_0_start = true :=
  Tree.checkToFrom_close_eq box13176_0_gram0_run (by decide +kernel)

def box13176_0 : CoherenceTree 12 := .box box13176_0_gram0

theorem box13176_0_checked : box13176_0.withAngles row13176Pattern row13176Orientation.signs row13176Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13176Pattern) (s := row13176Orientation.signs) (cuts := row13176Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box13176_0_gram0)
    box13176_0_start_eq box13176_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
