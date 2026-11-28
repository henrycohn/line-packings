module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box232.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box232.Bounds

/-! # Motion replay on coherence interval 232
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box232_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram57_right.bind (run (encodedSigns sides) 3 0x985353989853))).map Grid.toRows)
private def box232_gram111_run0 : Option (Grid 12) := box232_gram111_run0Rows.map Grid.ofRows
private theorem box232_gram111_run0_eq : (box232_gram57_right.bind (run (encodedSigns sides) 3 0x985353989853)) = box232_gram111_run0 := by decide +kernel

private theorem box232_gram111_run : box232_gram57_right.bind (run (encodedSigns sides) 3 0x985353989853) = box232_gram111_run0 :=
  box232_gram111_run0_eq

def box232_gram111 : Tree 12 := .close 3 0x985353989853
theorem box232_gram111_checked : box232_gram111.checkToFrom (encodedSigns sides) (finish box232Bounds) box232_gram57_right = true :=
  Tree.checkToFrom_close_eq box232_gram111_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
