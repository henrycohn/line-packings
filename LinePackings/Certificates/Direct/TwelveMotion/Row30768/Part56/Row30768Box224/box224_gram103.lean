module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part56.Row30768Box224.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part56.Row30768Box224.Bounds

/-! # Motion replay on coherence interval 224
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box224_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram53_right.bind (run (encodedSigns sides) 3 0x985353989853))).map Grid.toRows)
private def box224_gram103_run0 : Option (Grid 12) := box224_gram103_run0Rows.map Grid.ofRows
private theorem box224_gram103_run0_eq : (box224_gram53_right.bind (run (encodedSigns sides) 3 0x985353989853)) = box224_gram103_run0 := by decide +kernel

private theorem box224_gram103_run : box224_gram53_right.bind (run (encodedSigns sides) 3 0x985353989853) = box224_gram103_run0 :=
  box224_gram103_run0_eq

def box224_gram103 : Tree 12 := .close 3 0x985353989853
theorem box224_gram103_checked : box224_gram103.checkToFrom (encodedSigns sides) (finish box224Bounds) box224_gram53_right = true :=
  Tree.checkToFrom_close_eq box224_gram103_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
