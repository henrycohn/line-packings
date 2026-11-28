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

private def box203_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box203_gram39_right.bind (run (encodedSigns sides) 3 0x985353989853))).map Grid.toRows)
private def box203_gram77_run0 : Option (Grid 12) := box203_gram77_run0Rows.map Grid.ofRows
private theorem box203_gram77_run0_eq : (box203_gram39_right.bind (run (encodedSigns sides) 3 0x985353989853)) = box203_gram77_run0 := by decide +kernel

private theorem box203_gram77_run : box203_gram39_right.bind (run (encodedSigns sides) 3 0x985353989853) = box203_gram77_run0 :=
  box203_gram77_run0_eq

def box203_gram77 : Tree 12 := .close 3 0x985353989853
theorem box203_gram77_checked : box203_gram77.checkToFrom (encodedSigns sides) (finish box203Bounds) box203_gram39_right = true :=
  Tree.checkToFrom_close_eq box203_gram77_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
