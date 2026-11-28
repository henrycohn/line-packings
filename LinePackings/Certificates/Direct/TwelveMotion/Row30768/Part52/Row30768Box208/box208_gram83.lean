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

private def box208_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram45_right.bind (run (encodedSigns sides) 3 0x985353989853))).map Grid.toRows)
private def box208_gram83_run0 : Option (Grid 12) := box208_gram83_run0Rows.map Grid.ofRows
private theorem box208_gram83_run0_eq : (box208_gram45_right.bind (run (encodedSigns sides) 3 0x985353989853)) = box208_gram83_run0 := by decide +kernel

private theorem box208_gram83_run : box208_gram45_right.bind (run (encodedSigns sides) 3 0x985353989853) = box208_gram83_run0 :=
  box208_gram83_run0_eq

def box208_gram83 : Tree 12 := .close 3 0x985353989853
theorem box208_gram83_checked : box208_gram83.checkToFrom (encodedSigns sides) (finish box208Bounds) box208_gram45_right = true :=
  Tree.checkToFrom_close_eq box208_gram83_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
