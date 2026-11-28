module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box202.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box202.Bounds

/-! # Motion replay on coherence interval 202
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box202_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box202_gram39_right.bind (run (encodedSigns sides) 3 0x985353989853))).map Grid.toRows)
private def box202_gram77_run0 : Option (Grid 12) := box202_gram77_run0Rows.map Grid.ofRows
private theorem box202_gram77_run0_eq : (box202_gram39_right.bind (run (encodedSigns sides) 3 0x985353989853)) = box202_gram77_run0 := by decide +kernel

private theorem box202_gram77_run : box202_gram39_right.bind (run (encodedSigns sides) 3 0x985353989853) = box202_gram77_run0 :=
  box202_gram77_run0_eq

def box202_gram77 : Tree 12 := .close 3 0x985353989853
theorem box202_gram77_checked : box202_gram77.checkToFrom (encodedSigns sides) (finish box202Bounds) box202_gram39_right = true :=
  Tree.checkToFrom_close_eq box202_gram77_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
