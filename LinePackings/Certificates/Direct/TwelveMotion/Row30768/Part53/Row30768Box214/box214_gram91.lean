module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box214.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box214.Bounds

/-! # Motion replay on coherence interval 214
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box214_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram47_right.bind (run (encodedSigns sides) 3 0x985353989853))).map Grid.toRows)
private def box214_gram91_run0 : Option (Grid 12) := box214_gram91_run0Rows.map Grid.ofRows
private theorem box214_gram91_run0_eq : (box214_gram47_right.bind (run (encodedSigns sides) 3 0x985353989853)) = box214_gram91_run0 := by decide +kernel

private theorem box214_gram91_run : box214_gram47_right.bind (run (encodedSigns sides) 3 0x985353989853) = box214_gram91_run0 :=
  box214_gram91_run0_eq

def box214_gram91 : Tree 12 := .close 3 0x985353989853
theorem box214_gram91_checked : box214_gram91.checkToFrom (encodedSigns sides) (finish box214Bounds) box214_gram47_right = true :=
  Tree.checkToFrom_close_eq box214_gram91_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
