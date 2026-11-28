module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box230.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box230.Bounds

/-! # Motion replay on coherence interval 230
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box230_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram18_right.bind (run (encodedSigns sides) 13 0x7054759370627631403197b07310739471437062435160317310))).map Grid.toRows)
private def box230_gram20_run0 : Option (Grid 12) := box230_gram20_run0Rows.map Grid.ofRows
private theorem box230_gram20_run0_eq : (box230_gram18_right.bind (run (encodedSigns sides) 13 0x7054759370627631403197b07310739471437062435160317310)) = box230_gram20_run0 := by decide +kernel

private theorem box230_gram20_run : box230_gram18_right.bind (run (encodedSigns sides) 13 0x7054759370627631403197b07310739471437062435160317310) = box230_gram20_run0 :=
  box230_gram20_run0_eq

def box230_gram20 : Tree 12 := .close 13 0x7054759370627631403197b07310739471437062435160317310
theorem box230_gram20_checked : box230_gram20.checkToFrom (encodedSigns sides) (finish box230Bounds) box230_gram18_right = true :=
  Tree.checkToFrom_close_eq box230_gram20_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
