module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.Bounds

/-! # Motion replay on coherence interval 250
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box250_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram0_right.bind (run (encodedSigns sides) 4 0x6210602121303281))).map Grid.toRows)
private def box250_gram144_run0 : Option (Grid 12) := box250_gram144_run0Rows.map Grid.ofRows
private theorem box250_gram144_run0_eq : (box250_gram0_right.bind (run (encodedSigns sides) 4 0x6210602121303281)) = box250_gram144_run0 := by decide +kernel

private theorem box250_gram144_run : box250_gram0_right.bind (run (encodedSigns sides) 4 0x6210602121303281) = box250_gram144_run0 :=
  box250_gram144_run0_eq

def box250_gram144 : Tree 12 := .close 4 0x6210602121303281
theorem box250_gram144_checked : box250_gram144.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram0_right = true :=
  Tree.checkToFrom_close_eq box250_gram144_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
