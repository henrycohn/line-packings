module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box210.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box210.Bounds

/-! # Motion replay on coherence interval 210
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box210_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram46_right.bind (run (encodedSigns sides) 8 0x3281326131602160631031866021213063106381328160212130))).map Grid.toRows)
private def box210_gram88_run0 : Option (Grid 12) := box210_gram88_run0Rows.map Grid.ofRows
private theorem box210_gram88_run0_eq : (box210_gram46_right.bind (run (encodedSigns sides) 8 0x3281326131602160631031866021213063106381328160212130)) = box210_gram88_run0 := by decide +kernel

private def box210_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram88_run0.bind (run (encodedSigns sides) 5 0x32813261316021606310))).map Grid.toRows)
private def box210_gram88_run8 : Option (Grid 12) := box210_gram88_run8Rows.map Grid.ofRows
private theorem box210_gram88_run8_eq : (box210_gram88_run0.bind (run (encodedSigns sides) 5 0x32813261316021606310)) = box210_gram88_run8 := by decide +kernel

private theorem box210_gram88_run : box210_gram46_right.bind (run (encodedSigns sides) 13 0x3281326131602160631031866021213063106381328160212130) = box210_gram88_run8 :=
  run_from_eq (encodedSigns sides) 8 5 0x3281326131602160631031866021213063106381328160212130 box210_gram88_run0_eq (box210_gram88_run8_eq)

def box210_gram88 : Tree 12 := .close 13 0x3281326131602160631031866021213063106381328160212130
theorem box210_gram88_checked : box210_gram88.checkToFrom (encodedSigns sides) (finish box210Bounds) box210_gram46_right = true :=
  Tree.checkToFrom_close_eq box210_gram88_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
