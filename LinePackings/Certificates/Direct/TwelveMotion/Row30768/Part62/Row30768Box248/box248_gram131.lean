module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box248.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box248.Bounds

/-! # Motion replay on coherence interval 248
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box248_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram69_right.bind (run (encodedSigns sides) 3 0x985353989853))).map Grid.toRows)
private def box248_gram131_run0 : Option (Grid 12) := box248_gram131_run0Rows.map Grid.ofRows
private theorem box248_gram131_run0_eq : (box248_gram69_right.bind (run (encodedSigns sides) 3 0x985353989853)) = box248_gram131_run0 := by decide +kernel

private theorem box248_gram131_run : box248_gram69_right.bind (run (encodedSigns sides) 3 0x985353989853) = box248_gram131_run0 :=
  box248_gram131_run0_eq

def box248_gram131 : Tree 12 := .close 3 0x985353989853
theorem box248_gram131_checked : box248_gram131.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram69_right = true :=
  Tree.checkToFrom_close_eq box248_gram131_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
