module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box12.Bounds

/-! # Gram checks for row 27141 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27141_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram26_right.bind (run row27141Orientation.signs 32 0xa670706276a076407064a072706274a0764074a6a2767064a653a0727062763270325321732074a673a6a276a2635263a653706276325321325073202165526370627632504132505043546152615061a041216073406340614064106310a16470626041))).map Grid.toRows)
private def box27141_12_gram78_run0 : Option (Grid 12) := box27141_12_gram78_run0Rows.map Grid.ofRows
private theorem box27141_12_gram78_run0_eq : (box27141_12_gram26_right.bind (run row27141Orientation.signs 32 0xa670706276a076407064a072706274a0764074a6a2767064a653a0727062763270325321732074a673a6a276a2635263a653706276325321325073202165526370627632504132505043546152615061a041216073406340614064106310a16470626041)) = box27141_12_gram78_run0 := by decide +kernel

private def box27141_12_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram78_run0.bind (run row27141Orientation.signs 18 0xa670706276a076407064a072706274a0764074a6a2767064a653a0727062763270325321))).map Grid.toRows)
private def box27141_12_gram78_run32 : Option (Grid 12) := box27141_12_gram78_run32Rows.map Grid.ofRows
private theorem box27141_12_gram78_run32_eq : (box27141_12_gram78_run0.bind (run row27141Orientation.signs 18 0xa670706276a076407064a072706274a0764074a6a2767064a653a0727062763270325321)) = box27141_12_gram78_run32 := by decide +kernel

private theorem box27141_12_gram78_run : box27141_12_gram26_right.bind (run row27141Orientation.signs 50 0xa670706276a076407064a072706274a0764074a6a2767064a653a0727062763270325321732074a673a6a276a2635263a653706276325321325073202165526370627632504132505043546152615061a041216073406340614064106310a16470626041) = box27141_12_gram78_run32 :=
  run_from_eq row27141Orientation.signs 32 18 0xa670706276a076407064a072706274a0764074a6a2767064a653a0727062763270325321732074a673a6a276a2635263a653706276325321325073202165526370627632504132505043546152615061a041216073406340614064106310a16470626041 box27141_12_gram78_run0_eq (box27141_12_gram78_run32_eq)

def box27141_12_gram78 : Tree 12 := .close 50 0xa670706276a076407064a072706274a0764074a6a2767064a653a0727062763270325321732074a673a6a276a2635263a653706276325321325073202165526370627632504132505043546152615061a041216073406340614064106310a16470626041
theorem box27141_12_gram78_checked : box27141_12_gram78.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box27141_12_gram78_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
