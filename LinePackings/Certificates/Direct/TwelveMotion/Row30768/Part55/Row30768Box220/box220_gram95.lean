module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box220.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box220.Bounds

/-! # Motion replay on coherence interval 220
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box220_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram47_right.bind (run (encodedSigns sides) 3 0x985353989853))).map Grid.toRows)
private def box220_gram95_run0 : Option (Grid 12) := box220_gram95_run0Rows.map Grid.ofRows
private theorem box220_gram95_run0_eq : (box220_gram47_right.bind (run (encodedSigns sides) 3 0x985353989853)) = box220_gram95_run0 := by decide +kernel

private theorem box220_gram95_run : box220_gram47_right.bind (run (encodedSigns sides) 3 0x985353989853) = box220_gram95_run0 :=
  box220_gram95_run0_eq

def box220_gram95 : Tree 12 := .close 3 0x985353989853
theorem box220_gram95_checked : box220_gram95.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram47_right = true :=
  Tree.checkToFrom_close_eq box220_gram95_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
