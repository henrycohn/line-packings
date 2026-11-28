module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box212.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box212.Bounds

/-! # Motion replay on coherence interval 212
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box212_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box212_gram46_right.bind (run (encodedSigns sides) 8 0x6321326031602160631031866021213063106381328160212130))).map Grid.toRows)
private def box212_gram90_run0 : Option (Grid 12) := box212_gram90_run0Rows.map Grid.ofRows
private theorem box212_gram90_run0_eq : (box212_gram46_right.bind (run (encodedSigns sides) 8 0x6321326031602160631031866021213063106381328160212130)) = box212_gram90_run0 := by decide +kernel

private def box212_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box212_gram90_run0.bind (run (encodedSigns sides) 5 0x63213260316021606310))).map Grid.toRows)
private def box212_gram90_run8 : Option (Grid 12) := box212_gram90_run8Rows.map Grid.ofRows
private theorem box212_gram90_run8_eq : (box212_gram90_run0.bind (run (encodedSigns sides) 5 0x63213260316021606310)) = box212_gram90_run8 := by decide +kernel

private theorem box212_gram90_run : box212_gram46_right.bind (run (encodedSigns sides) 13 0x6321326031602160631031866021213063106381328160212130) = box212_gram90_run8 :=
  run_from_eq (encodedSigns sides) 8 5 0x6321326031602160631031866021213063106381328160212130 box212_gram90_run0_eq (box212_gram90_run8_eq)

def box212_gram90 : Tree 12 := .close 13 0x6321326031602160631031866021213063106381328160212130
theorem box212_gram90_checked : box212_gram90.checkToFrom (encodedSigns sides) (finish box212Bounds) box212_gram46_right = true :=
  Tree.checkToFrom_close_eq box212_gram90_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
