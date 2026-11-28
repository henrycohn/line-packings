module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box200.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box200.Bounds

/-! # Motion replay on coherence interval 200
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box200_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box200_gram36_right.bind (run (encodedSigns sides) 8 0x10633162638132813261316021602130631031866021213063106381328160212130))).map Grid.toRows)
private def box200_gram76_run0 : Option (Grid 12) := box200_gram76_run0Rows.map Grid.ofRows
private theorem box200_gram76_run0_eq : (box200_gram36_right.bind (run (encodedSigns sides) 8 0x10633162638132813261316021602130631031866021213063106381328160212130)) = box200_gram76_run0 := by decide +kernel

private def box200_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box200_gram76_run0.bind (run (encodedSigns sides) 8 0x106331626381328132613160216021306310))).map Grid.toRows)
private def box200_gram76_run8 : Option (Grid 12) := box200_gram76_run8Rows.map Grid.ofRows
private theorem box200_gram76_run8_eq : (box200_gram76_run0.bind (run (encodedSigns sides) 8 0x106331626381328132613160216021306310)) = box200_gram76_run8 := by decide +kernel

private def box200_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box200_gram76_run8.bind (run (encodedSigns sides) 1 0x1063))).map Grid.toRows)
private def box200_gram76_run16 : Option (Grid 12) := box200_gram76_run16Rows.map Grid.ofRows
private theorem box200_gram76_run16_eq : (box200_gram76_run8.bind (run (encodedSigns sides) 1 0x1063)) = box200_gram76_run16 := by decide +kernel

private theorem box200_gram76_run : box200_gram36_right.bind (run (encodedSigns sides) 17 0x10633162638132813261316021602130631031866021213063106381328160212130) = box200_gram76_run16 :=
  run_from_eq (encodedSigns sides) 8 9 0x10633162638132813261316021602130631031866021213063106381328160212130 box200_gram76_run0_eq (run_from_eq (encodedSigns sides) 8 1 0x106331626381328132613160216021306310 box200_gram76_run8_eq (box200_gram76_run16_eq))

def box200_gram76 : Tree 12 := .close 17 0x10633162638132813261316021602130631031866021213063106381328160212130
theorem box200_gram76_checked : box200_gram76.checkToFrom (encodedSigns sides) (finish box200Bounds) box200_gram36_right = true :=
  Tree.checkToFrom_close_eq box200_gram76_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
