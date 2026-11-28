module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box229.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box229.Bounds

/-! # Motion replay on coherence interval 229
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box229_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram18_right.bind (run (encodedSigns sides) 20 0x70627041763160314031317071307310409773946394709471437062435176316031403197b07310))).map Grid.toRows)
private def box229_gram20_run0 : Option (Grid 12) := box229_gram20_run0Rows.map Grid.ofRows
private theorem box229_gram20_run0_eq : (box229_gram18_right.bind (run (encodedSigns sides) 20 0x70627041763160314031317071307310409773946394709471437062435176316031403197b07310)) = box229_gram20_run0 := by decide +kernel

private theorem box229_gram20_run : box229_gram18_right.bind (run (encodedSigns sides) 20 0x70627041763160314031317071307310409773946394709471437062435176316031403197b07310) = box229_gram20_run0 :=
  box229_gram20_run0_eq

def box229_gram20 : Tree 12 := .close 20 0x70627041763160314031317071307310409773946394709471437062435176316031403197b07310
theorem box229_gram20_checked : box229_gram20.checkToFrom (encodedSigns sides) (finish box229Bounds) box229_gram18_right = true :=
  Tree.checkToFrom_close_eq box229_gram20_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
