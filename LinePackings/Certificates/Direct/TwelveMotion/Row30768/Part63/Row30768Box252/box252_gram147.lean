module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part63.Row30768Box252.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part63.Row30768Box252.Bounds

/-! # Motion replay on coherence interval 252
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box252_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram117_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box252_gram147_run0 : Option (Grid 12) := box252_gram147_run0Rows.map Grid.ofRows
private theorem box252_gram147_run0_eq : (box252_gram117_right.bind (run (encodedSigns sides) 1 0x9853)) = box252_gram147_run0 := by decide +kernel

private theorem box252_gram147_run : box252_gram117_right.bind (run (encodedSigns sides) 1 0x9853) = box252_gram147_run0 :=
  box252_gram147_run0_eq

def box252_gram147 : Tree 12 := .close 1 0x9853
theorem box252_gram147_checked : box252_gram147.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram117_right = true :=
  Tree.checkToFrom_close_eq box252_gram147_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
