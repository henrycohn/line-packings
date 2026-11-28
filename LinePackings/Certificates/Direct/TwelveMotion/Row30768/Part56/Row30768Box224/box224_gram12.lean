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

private def box224_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram11_left.bind (run (encodedSigns sides) 10 0xb1868195b1a3b8939183b3a1b871b371a1307130))).map Grid.toRows)
private def box224_gram12_run0 : Option (Grid 12) := box224_gram12_run0Rows.map Grid.ofRows
private theorem box224_gram12_run0_eq : (box224_gram11_left.bind (run (encodedSigns sides) 10 0xb1868195b1a3b8939183b3a1b871b371a1307130)) = box224_gram12_run0 := by decide +kernel

private theorem box224_gram12_run : box224_gram11_left.bind (run (encodedSigns sides) 10 0xb1868195b1a3b8939183b3a1b871b371a1307130) = box224_gram12_run0 :=
  box224_gram12_run0_eq

def box224_gram12 : Tree 12 := .close 10 0xb1868195b1a3b8939183b3a1b871b371a1307130
theorem box224_gram12_checked : box224_gram12.checkToFrom (encodedSigns sides) (finish box224Bounds) box224_gram11_left = true :=
  Tree.checkToFrom_close_eq box224_gram12_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
