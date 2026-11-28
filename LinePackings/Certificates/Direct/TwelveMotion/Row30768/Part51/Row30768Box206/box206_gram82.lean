module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box206.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box206.Bounds

/-! # Motion replay on coherence interval 206
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box206_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box206_gram42_right.bind (run (encodedSigns sides) 8 0x603263813281326131602160631031866021213063106381328160212130))).map Grid.toRows)
private def box206_gram82_run0 : Option (Grid 12) := box206_gram82_run0Rows.map Grid.ofRows
private theorem box206_gram82_run0_eq : (box206_gram42_right.bind (run (encodedSigns sides) 8 0x603263813281326131602160631031866021213063106381328160212130)) = box206_gram82_run0 := by decide +kernel

private def box206_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box206_gram82_run0.bind (run (encodedSigns sides) 7 0x6032638132813261316021606310))).map Grid.toRows)
private def box206_gram82_run8 : Option (Grid 12) := box206_gram82_run8Rows.map Grid.ofRows
private theorem box206_gram82_run8_eq : (box206_gram82_run0.bind (run (encodedSigns sides) 7 0x6032638132813261316021606310)) = box206_gram82_run8 := by decide +kernel

private theorem box206_gram82_run : box206_gram42_right.bind (run (encodedSigns sides) 15 0x603263813281326131602160631031866021213063106381328160212130) = box206_gram82_run8 :=
  run_from_eq (encodedSigns sides) 8 7 0x603263813281326131602160631031866021213063106381328160212130 box206_gram82_run0_eq (box206_gram82_run8_eq)

def box206_gram82 : Tree 12 := .close 15 0x603263813281326131602160631031866021213063106381328160212130
theorem box206_gram82_checked : box206_gram82.checkToFrom (encodedSigns sides) (finish box206Bounds) box206_gram42_right = true :=
  Tree.checkToFrom_close_eq box206_gram82_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
