module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box231.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box231.Bounds

/-! # Motion replay on coherence interval 231
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box231_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram18_right.bind (run (encodedSigns sides) 19 0x70547593706276316031403197b07310b0a573946394a57471437062435176316031a7307310))).map Grid.toRows)
private def box231_gram20_run0 : Option (Grid 12) := box231_gram20_run0Rows.map Grid.ofRows
private theorem box231_gram20_run0_eq : (box231_gram18_right.bind (run (encodedSigns sides) 19 0x70547593706276316031403197b07310b0a573946394a57471437062435176316031a7307310)) = box231_gram20_run0 := by decide +kernel

private theorem box231_gram20_run : box231_gram18_right.bind (run (encodedSigns sides) 19 0x70547593706276316031403197b07310b0a573946394a57471437062435176316031a7307310) = box231_gram20_run0 :=
  box231_gram20_run0_eq

def box231_gram20 : Tree 12 := .close 19 0x70547593706276316031403197b07310b0a573946394a57471437062435176316031a7307310
theorem box231_gram20_checked : box231_gram20.checkToFrom (encodedSigns sides) (finish box231Bounds) box231_gram18_right = true :=
  Tree.checkToFrom_close_eq box231_gram20_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
