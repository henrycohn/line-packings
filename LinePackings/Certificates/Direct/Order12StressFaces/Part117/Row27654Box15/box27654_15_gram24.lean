module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box15.Bounds

/-! # Gram checks for row 27654 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27654_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram23_left.bind (run row27654Orientation.signs 15 0x807440818071849084708720807198308720871084b77082807287208710))).map Grid.toRows)
private def box27654_15_gram24_run0 : Option (Grid 12) := box27654_15_gram24_run0Rows.map Grid.ofRows
private theorem box27654_15_gram24_run0_eq : (box27654_15_gram23_left.bind (run row27654Orientation.signs 15 0x807440818071849084708720807198308720871084b77082807287208710)) = box27654_15_gram24_run0 := by decide +kernel

private theorem box27654_15_gram24_run : box27654_15_gram23_left.bind (run row27654Orientation.signs 15 0x807440818071849084708720807198308720871084b77082807287208710) = box27654_15_gram24_run0 :=
  box27654_15_gram24_run0_eq

def box27654_15_gram24 : Tree 12 := .close 15 0x807440818071849084708720807198308720871084b77082807287208710
theorem box27654_15_gram24_checked : box27654_15_gram24.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box27654_15_gram24_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
