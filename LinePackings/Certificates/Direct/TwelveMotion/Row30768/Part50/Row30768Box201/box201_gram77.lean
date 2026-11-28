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

private def box201_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box201_gram39_right.bind (run (encodedSigns sides) 3 0x985353989853))).map Grid.toRows)
private def box201_gram77_run0 : Option (Grid 12) := box201_gram77_run0Rows.map Grid.ofRows
private theorem box201_gram77_run0_eq : (box201_gram39_right.bind (run (encodedSigns sides) 3 0x985353989853)) = box201_gram77_run0 := by decide +kernel

private theorem box201_gram77_run : box201_gram39_right.bind (run (encodedSigns sides) 3 0x985353989853) = box201_gram77_run0 :=
  box201_gram77_run0_eq

def box201_gram77 : Tree 12 := .close 3 0x985353989853
theorem box201_gram77_checked : box201_gram77.checkToFrom (encodedSigns sides) (finish box201Bounds) box201_gram39_right = true :=
  Tree.checkToFrom_close_eq box201_gram77_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
