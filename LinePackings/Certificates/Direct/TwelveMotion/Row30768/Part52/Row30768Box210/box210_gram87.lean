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

private def box210_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram47_right.bind (run (encodedSigns sides) 3 0x985353989853))).map Grid.toRows)
private def box210_gram87_run0 : Option (Grid 12) := box210_gram87_run0Rows.map Grid.ofRows
private theorem box210_gram87_run0_eq : (box210_gram47_right.bind (run (encodedSigns sides) 3 0x985353989853)) = box210_gram87_run0 := by decide +kernel

private theorem box210_gram87_run : box210_gram47_right.bind (run (encodedSigns sides) 3 0x985353989853) = box210_gram87_run0 :=
  box210_gram87_run0_eq

def box210_gram87 : Tree 12 := .close 3 0x985353989853
theorem box210_gram87_checked : box210_gram87.checkToFrom (encodedSigns sides) (finish box210Bounds) box210_gram47_right = true :=
  Tree.checkToFrom_close_eq box210_gram87_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
