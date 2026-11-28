module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box237.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box237.Bounds

/-! # Motion replay on coherence interval 237
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box237_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram18_left.bind (run (encodedSigns sides) 16 0x3186819563b4b3a4b4a39183b4638672b3a16381b371435176316431a1307130))).map Grid.toRows)
private def box237_gram19_run0 : Option (Grid 12) := box237_gram19_run0Rows.map Grid.ofRows
private theorem box237_gram19_run0_eq : (box237_gram18_left.bind (run (encodedSigns sides) 16 0x3186819563b4b3a4b4a39183b4638672b3a16381b371435176316431a1307130)) = box237_gram19_run0 := by decide +kernel

private theorem box237_gram19_run : box237_gram18_left.bind (run (encodedSigns sides) 16 0x3186819563b4b3a4b4a39183b4638672b3a16381b371435176316431a1307130) = box237_gram19_run0 :=
  box237_gram19_run0_eq

def box237_gram19 : Tree 12 := .close 16 0x3186819563b4b3a4b4a39183b4638672b3a16381b371435176316431a1307130
theorem box237_gram19_checked : box237_gram19.checkToFrom (encodedSigns sides) (finish box237Bounds) box237_gram18_left = true :=
  Tree.checkToFrom_close_eq box237_gram19_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
