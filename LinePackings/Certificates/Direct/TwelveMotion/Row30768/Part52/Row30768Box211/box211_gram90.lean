module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box211.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box211.Bounds

/-! # Motion replay on coherence interval 211
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box211_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box211_gram46_right.bind (run (encodedSigns sides) 8 0x6321326031602160631031866021213063106381328160212130))).map Grid.toRows)
private def box211_gram90_run0 : Option (Grid 12) := box211_gram90_run0Rows.map Grid.ofRows
private theorem box211_gram90_run0_eq : (box211_gram46_right.bind (run (encodedSigns sides) 8 0x6321326031602160631031866021213063106381328160212130)) = box211_gram90_run0 := by decide +kernel

private def box211_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box211_gram90_run0.bind (run (encodedSigns sides) 5 0x63213260316021606310))).map Grid.toRows)
private def box211_gram90_run8 : Option (Grid 12) := box211_gram90_run8Rows.map Grid.ofRows
private theorem box211_gram90_run8_eq : (box211_gram90_run0.bind (run (encodedSigns sides) 5 0x63213260316021606310)) = box211_gram90_run8 := by decide +kernel

private theorem box211_gram90_run : box211_gram46_right.bind (run (encodedSigns sides) 13 0x6321326031602160631031866021213063106381328160212130) = box211_gram90_run8 :=
  run_from_eq (encodedSigns sides) 8 5 0x6321326031602160631031866021213063106381328160212130 box211_gram90_run0_eq (box211_gram90_run8_eq)

def box211_gram90 : Tree 12 := .close 13 0x6321326031602160631031866021213063106381328160212130
theorem box211_gram90_checked : box211_gram90.checkToFrom (encodedSigns sides) (finish box211Bounds) box211_gram46_right = true :=
  Tree.checkToFrom_close_eq box211_gram90_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
