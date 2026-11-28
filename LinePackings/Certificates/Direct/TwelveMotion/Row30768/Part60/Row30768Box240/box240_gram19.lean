module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part60.Row30768Box240.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part60.Row30768Box240.Bounds

/-! # Motion replay on coherence interval 240
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box240_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram18_left.bind (run (encodedSigns sides) 18 0x21b6b2a6b1a32183a643a143b3a1b3816381b871b27143516431a230a130713021303210))).map Grid.toRows)
private def box240_gram19_run0 : Option (Grid 12) := box240_gram19_run0Rows.map Grid.ofRows
private theorem box240_gram19_run0_eq : (box240_gram18_left.bind (run (encodedSigns sides) 18 0x21b6b2a6b1a32183a643a143b3a1b3816381b871b27143516431a230a130713021303210)) = box240_gram19_run0 := by decide +kernel

private theorem box240_gram19_run : box240_gram18_left.bind (run (encodedSigns sides) 18 0x21b6b2a6b1a32183a643a143b3a1b3816381b871b27143516431a230a130713021303210) = box240_gram19_run0 :=
  box240_gram19_run0_eq

def box240_gram19 : Tree 12 := .close 18 0x21b6b2a6b1a32183a643a143b3a1b3816381b871b27143516431a230a130713021303210
theorem box240_gram19_checked : box240_gram19.checkToFrom (encodedSigns sides) (finish box240Bounds) box240_gram18_left = true :=
  Tree.checkToFrom_close_eq box240_gram19_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
