module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box201.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box201.Bounds

/-! # Motion replay on coherence interval 201
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box201_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box201_gram38_right.bind (run (encodedSigns sides) 8 0x1063316263813281326131602160631031866021213063106381328160212130))).map Grid.toRows)
private def box201_gram78_run0 : Option (Grid 12) := box201_gram78_run0Rows.map Grid.ofRows
private theorem box201_gram78_run0_eq : (box201_gram38_right.bind (run (encodedSigns sides) 8 0x1063316263813281326131602160631031866021213063106381328160212130)) = box201_gram78_run0 := by decide +kernel

private def box201_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box201_gram78_run0.bind (run (encodedSigns sides) 8 0x10633162638132813261316021606310))).map Grid.toRows)
private def box201_gram78_run8 : Option (Grid 12) := box201_gram78_run8Rows.map Grid.ofRows
private theorem box201_gram78_run8_eq : (box201_gram78_run0.bind (run (encodedSigns sides) 8 0x10633162638132813261316021606310)) = box201_gram78_run8 := by decide +kernel

private theorem box201_gram78_run : box201_gram38_right.bind (run (encodedSigns sides) 16 0x1063316263813281326131602160631031866021213063106381328160212130) = box201_gram78_run8 :=
  run_from_eq (encodedSigns sides) 8 8 0x1063316263813281326131602160631031866021213063106381328160212130 box201_gram78_run0_eq (box201_gram78_run8_eq)

def box201_gram78 : Tree 12 := .close 16 0x1063316263813281326131602160631031866021213063106381328160212130
theorem box201_gram78_checked : box201_gram78.checkToFrom (encodedSigns sides) (finish box201Bounds) box201_gram38_right = true :=
  Tree.checkToFrom_close_eq box201_gram78_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
