module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box213.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box213.Bounds

/-! # Motion replay on coherence interval 213
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box213_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram47_right.bind (run (encodedSigns sides) 3 0x985353989853))).map Grid.toRows)
private def box213_gram89_run0 : Option (Grid 12) := box213_gram89_run0Rows.map Grid.ofRows
private theorem box213_gram89_run0_eq : (box213_gram47_right.bind (run (encodedSigns sides) 3 0x985353989853)) = box213_gram89_run0 := by decide +kernel

private theorem box213_gram89_run : box213_gram47_right.bind (run (encodedSigns sides) 3 0x985353989853) = box213_gram89_run0 :=
  box213_gram89_run0_eq

def box213_gram89 : Tree 12 := .close 3 0x985353989853
theorem box213_gram89_checked : box213_gram89.checkToFrom (encodedSigns sides) (finish box213Bounds) box213_gram47_right = true :=
  Tree.checkToFrom_close_eq box213_gram89_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
