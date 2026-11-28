module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box208.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box208.Bounds

/-! # Motion replay on coherence interval 208
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box208_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram44_right.bind (run (encodedSigns sides) 8 0x32813261316021602130631031866021213063106381328160212130))).map Grid.toRows)
private def box208_gram84_run0 : Option (Grid 12) := box208_gram84_run0Rows.map Grid.ofRows
private theorem box208_gram84_run0_eq : (box208_gram44_right.bind (run (encodedSigns sides) 8 0x32813261316021602130631031866021213063106381328160212130)) = box208_gram84_run0 := by decide +kernel

private def box208_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram84_run0.bind (run (encodedSigns sides) 6 0x328132613160216021306310))).map Grid.toRows)
private def box208_gram84_run8 : Option (Grid 12) := box208_gram84_run8Rows.map Grid.ofRows
private theorem box208_gram84_run8_eq : (box208_gram84_run0.bind (run (encodedSigns sides) 6 0x328132613160216021306310)) = box208_gram84_run8 := by decide +kernel

private theorem box208_gram84_run : box208_gram44_right.bind (run (encodedSigns sides) 14 0x32813261316021602130631031866021213063106381328160212130) = box208_gram84_run8 :=
  run_from_eq (encodedSigns sides) 8 6 0x32813261316021602130631031866021213063106381328160212130 box208_gram84_run0_eq (box208_gram84_run8_eq)

def box208_gram84 : Tree 12 := .close 14 0x32813261316021602130631031866021213063106381328160212130
theorem box208_gram84_checked : box208_gram84.checkToFrom (encodedSigns sides) (finish box208Bounds) box208_gram44_right = true :=
  Tree.checkToFrom_close_eq box208_gram84_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
