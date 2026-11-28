module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box238.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box238.Bounds

/-! # Motion replay on coherence interval 238
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box238_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram62_right.bind (run (encodedSigns sides) 4 0x6210602121303281))).map Grid.toRows)
private def box238_gram124_run0 : Option (Grid 12) := box238_gram124_run0Rows.map Grid.ofRows
private theorem box238_gram124_run0_eq : (box238_gram62_right.bind (run (encodedSigns sides) 4 0x6210602121303281)) = box238_gram124_run0 := by decide +kernel

private theorem box238_gram124_run : box238_gram62_right.bind (run (encodedSigns sides) 4 0x6210602121303281) = box238_gram124_run0 :=
  box238_gram124_run0_eq

def box238_gram124 : Tree 12 := .close 4 0x6210602121303281
theorem box238_gram124_checked : box238_gram124.checkToFrom (encodedSigns sides) (finish box238Bounds) box238_gram62_right = true :=
  Tree.checkToFrom_close_eq box238_gram124_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
