module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box204.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box204.Bounds

/-! # Motion replay on coherence interval 204
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box204_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box204_gram40_right.bind (run (encodedSigns sides) 8 0x3062638132813261316021602130631031866021213063106381328160212130))).map Grid.toRows)
private def box204_gram80_run0 : Option (Grid 12) := box204_gram80_run0Rows.map Grid.ofRows
private theorem box204_gram80_run0_eq : (box204_gram40_right.bind (run (encodedSigns sides) 8 0x3062638132813261316021602130631031866021213063106381328160212130)) = box204_gram80_run0 := by decide +kernel

private def box204_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box204_gram80_run0.bind (run (encodedSigns sides) 8 0x30626381328132613160216021306310))).map Grid.toRows)
private def box204_gram80_run8 : Option (Grid 12) := box204_gram80_run8Rows.map Grid.ofRows
private theorem box204_gram80_run8_eq : (box204_gram80_run0.bind (run (encodedSigns sides) 8 0x30626381328132613160216021306310)) = box204_gram80_run8 := by decide +kernel

private theorem box204_gram80_run : box204_gram40_right.bind (run (encodedSigns sides) 16 0x3062638132813261316021602130631031866021213063106381328160212130) = box204_gram80_run8 :=
  run_from_eq (encodedSigns sides) 8 8 0x3062638132813261316021602130631031866021213063106381328160212130 box204_gram80_run0_eq (box204_gram80_run8_eq)

def box204_gram80 : Tree 12 := .close 16 0x3062638132813261316021602130631031866021213063106381328160212130
theorem box204_gram80_checked : box204_gram80.checkToFrom (encodedSigns sides) (finish box204Bounds) box204_gram40_right = true :=
  Tree.checkToFrom_close_eq box204_gram80_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
