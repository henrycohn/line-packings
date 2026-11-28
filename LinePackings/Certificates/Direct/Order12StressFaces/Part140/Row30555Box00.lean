module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30555Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30555Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30555 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30555_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30555Pattern row30555Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box30555_0_start : Option (Grid 12) := box30555_0_startRows.map Grid.ofRows
private theorem box30555_0_start_eq : (some (angleStart row30555Pattern row30555Cuts (203787883138514, 205265626766245))) = box30555_0_start := by decide +kernel

private def box30555_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_0_start.bind (run row30555Orientation.signs 32 0x8594985484b25471845142518120712094a754a721a7a597a286a1749783a280a086a8959485a1759874a57484b24251547171202175719470b2b07242b794a754a7a597549770b67193806387b2b0828762b062a091))).map Grid.toRows)
private def box30555_0_gram0_run0 : Option (Grid 12) := box30555_0_gram0_run0Rows.map Grid.ofRows
private theorem box30555_0_gram0_run0_eq : (box30555_0_start.bind (run row30555Orientation.signs 32 0x8594985484b25471845142518120712094a754a721a7a597a286a1749783a280a086a8959485a1759874a57484b24251547171202175719470b2b07242b794a754a7a597549770b67193806387b2b0828762b062a091)) = box30555_0_gram0_run0 := by decide +kernel

private def box30555_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_0_gram0_run0.bind (run row30555Orientation.signs 11 0x8594985484b25471845142518120712094a754a721a7))).map Grid.toRows)
private def box30555_0_gram0_run32 : Option (Grid 12) := box30555_0_gram0_run32Rows.map Grid.ofRows
private theorem box30555_0_gram0_run32_eq : (box30555_0_gram0_run0.bind (run row30555Orientation.signs 11 0x8594985484b25471845142518120712094a754a721a7)) = box30555_0_gram0_run32 := by decide +kernel

private theorem box30555_0_gram0_run : box30555_0_start.bind (run row30555Orientation.signs 43 0x8594985484b25471845142518120712094a754a721a7a597a286a1749783a280a086a8959485a1759874a57484b24251547171202175719470b2b07242b794a754a7a597549770b67193806387b2b0828762b062a091) = box30555_0_gram0_run32 :=
  run_from_eq row30555Orientation.signs 32 11 0x8594985484b25471845142518120712094a754a721a7a597a286a1749783a280a086a8959485a1759874a57484b24251547171202175719470b2b07242b794a754a7a597549770b67193806387b2b0828762b062a091 box30555_0_gram0_run0_eq (box30555_0_gram0_run32_eq)

def box30555_0_gram0 : Tree 12 := .close 43 0x8594985484b25471845142518120712094a754a721a7a597a286a1749783a280a086a8959485a1759874a57484b24251547171202175719470b2b07242b794a754a7a597549770b67193806387b2b0828762b062a091
private theorem box30555_0_gram0_checked : box30555_0_gram0.checkToFrom row30555Orientation.signs (fun _ => false) box30555_0_start = true :=
  Tree.checkToFrom_close_eq box30555_0_gram0_run (by decide +kernel)

def box30555_0 : CoherenceTree 12 := .box box30555_0_gram0

theorem box30555_0_checked : box30555_0.withAngles row30555Pattern row30555Orientation.signs row30555Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30555Pattern) (s := row30555Orientation.signs) (cuts := row30555Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box30555_0_gram0)
    box30555_0_start_eq box30555_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
