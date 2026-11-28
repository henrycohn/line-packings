module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box203.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box203.Bounds

/-! # Motion replay on coherence interval 203
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box203_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box203_gram38_right.bind (run (encodedSigns sides) 8 0x10633162638132813261316021602130631031866021213063106381328160212130))).map Grid.toRows)
private def box203_gram78_run0 : Option (Grid 12) := box203_gram78_run0Rows.map Grid.ofRows
private theorem box203_gram78_run0_eq : (box203_gram38_right.bind (run (encodedSigns sides) 8 0x10633162638132813261316021602130631031866021213063106381328160212130)) = box203_gram78_run0 := by decide +kernel

private def box203_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box203_gram78_run0.bind (run (encodedSigns sides) 8 0x106331626381328132613160216021306310))).map Grid.toRows)
private def box203_gram78_run8 : Option (Grid 12) := box203_gram78_run8Rows.map Grid.ofRows
private theorem box203_gram78_run8_eq : (box203_gram78_run0.bind (run (encodedSigns sides) 8 0x106331626381328132613160216021306310)) = box203_gram78_run8 := by decide +kernel

private def box203_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box203_gram78_run8.bind (run (encodedSigns sides) 1 0x1063))).map Grid.toRows)
private def box203_gram78_run16 : Option (Grid 12) := box203_gram78_run16Rows.map Grid.ofRows
private theorem box203_gram78_run16_eq : (box203_gram78_run8.bind (run (encodedSigns sides) 1 0x1063)) = box203_gram78_run16 := by decide +kernel

private theorem box203_gram78_run : box203_gram38_right.bind (run (encodedSigns sides) 17 0x10633162638132813261316021602130631031866021213063106381328160212130) = box203_gram78_run16 :=
  run_from_eq (encodedSigns sides) 8 9 0x10633162638132813261316021602130631031866021213063106381328160212130 box203_gram78_run0_eq (run_from_eq (encodedSigns sides) 8 1 0x106331626381328132613160216021306310 box203_gram78_run8_eq (box203_gram78_run16_eq))

def box203_gram78 : Tree 12 := .close 17 0x10633162638132813261316021602130631031866021213063106381328160212130
theorem box203_gram78_checked : box203_gram78.checkToFrom (encodedSigns sides) (finish box203Bounds) box203_gram38_right = true :=
  Tree.checkToFrom_close_eq box203_gram78_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
