module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box223.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box223.Bounds

/-! # Motion replay on coherence interval 223
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box223_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram47_right.bind (run (encodedSigns sides) 3 0x985353989853))).map Grid.toRows)
private def box223_gram97_run0 : Option (Grid 12) := box223_gram97_run0Rows.map Grid.ofRows
private theorem box223_gram97_run0_eq : (box223_gram47_right.bind (run (encodedSigns sides) 3 0x985353989853)) = box223_gram97_run0 := by decide +kernel

private theorem box223_gram97_run : box223_gram47_right.bind (run (encodedSigns sides) 3 0x985353989853) = box223_gram97_run0 :=
  box223_gram97_run0_eq

def box223_gram97 : Tree 12 := .close 3 0x985353989853
theorem box223_gram97_checked : box223_gram97.checkToFrom (encodedSigns sides) (finish box223Bounds) box223_gram47_right = true :=
  Tree.checkToFrom_close_eq box223_gram97_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
