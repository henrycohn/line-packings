module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box236.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box236.Bounds

/-! # Motion replay on coherence interval 236
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box236_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram1_right.bind (run (encodedSigns sides) 4 0x415343a663515341))).map Grid.toRows)
private def box236_gram59_run0 : Option (Grid 12) := box236_gram59_run0Rows.map Grid.ofRows
private theorem box236_gram59_run0_eq : (box236_gram1_right.bind (run (encodedSigns sides) 4 0x415343a663515341)) = box236_gram59_run0 := by decide +kernel

private theorem box236_gram59_run : box236_gram1_right.bind (run (encodedSigns sides) 4 0x415343a663515341) = box236_gram59_run0 :=
  box236_gram59_run0_eq

def box236_gram59 : Tree 12 := .close 4 0x415343a663515341
theorem box236_gram59_checked : box236_gram59.checkToFrom (encodedSigns sides) (finish box236Bounds) box236_gram1_right = true :=
  Tree.checkToFrom_close_eq box236_gram59_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
