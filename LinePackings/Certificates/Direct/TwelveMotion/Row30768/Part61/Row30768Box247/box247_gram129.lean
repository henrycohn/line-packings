module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box247.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box247.Bounds

/-! # Motion replay on coherence interval 247
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box247_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram67_right.bind (run (encodedSigns sides) 3 0x985353989853))).map Grid.toRows)
private def box247_gram129_run0 : Option (Grid 12) := box247_gram129_run0Rows.map Grid.ofRows
private theorem box247_gram129_run0_eq : (box247_gram67_right.bind (run (encodedSigns sides) 3 0x985353989853)) = box247_gram129_run0 := by decide +kernel

private theorem box247_gram129_run : box247_gram67_right.bind (run (encodedSigns sides) 3 0x985353989853) = box247_gram129_run0 :=
  box247_gram129_run0_eq

def box247_gram129 : Tree 12 := .close 3 0x985353989853
theorem box247_gram129_checked : box247_gram129.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram67_right = true :=
  Tree.checkToFrom_close_eq box247_gram129_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
