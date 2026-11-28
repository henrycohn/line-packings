module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram793_left.bind (run row27686Orientation.signs 23 0x81a7718481748193874184909180984084a7917497838173807387a140818490983084a78173807387a1a4717031))).map Grid.toRows)
private def box27686_16_gram794_run0 : Option (Grid 12) := box27686_16_gram794_run0Rows.map Grid.ofRows
private theorem box27686_16_gram794_run0_eq : (box27686_16_gram793_left.bind (run row27686Orientation.signs 23 0x81a7718481748193874184909180984084a7917497838173807387a140818490983084a78173807387a1a4717031)) = box27686_16_gram794_run0 := by decide +kernel

private theorem box27686_16_gram794_run : box27686_16_gram793_left.bind (run row27686Orientation.signs 23 0x81a7718481748193874184909180984084a7917497838173807387a140818490983084a78173807387a1a4717031) = box27686_16_gram794_run0 :=
  box27686_16_gram794_run0_eq

def box27686_16_gram794 : Tree 12 := .close 23 0x81a7718481748193874184909180984084a7917497838173807387a140818490983084a78173807387a1a4717031
theorem box27686_16_gram794_checked : box27686_16_gram794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram793_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram794_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
