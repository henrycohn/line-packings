module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part290.Row30205Box290.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part290.Row30205Box290.Bounds

/-! # Gram and frame checks on coherence interval 290
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box290_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box290_gram45_right.bind (run signs 32 0x605260516531312061b92196b165316561a49184325454935083645391536153658254313120821065b964b943b898b695b685b681b6b49621a4b45364539543))).map Grid.toRows)
private def box290_gram47_run0 : Option (Grid 12) := box290_gram47_run0Rows.map Grid.ofRows
private theorem box290_gram47_run0_eq : (box290_gram45_right.bind (run signs 32 0x605260516531312061b92196b165316561a49184325454935083645391536153658254313120821065b964b943b898b695b685b681b6b49621a4b45364539543)) = box290_gram47_run0 := by decide +kernel

private theorem box290_gram47_run : box290_gram45_right.bind (run signs 32 0x605260516531312061b92196b165316561a49184325454935083645391536153658254313120821065b964b943b898b695b685b681b6b49621a4b45364539543) = box290_gram47_run0 :=
  box290_gram47_run0_eq

def box290_gram47 : Tree 12 := .close 32 0x605260516531312061b92196b165316561a49184325454935083645391536153658254313120821065b964b943b898b695b685b681b6b49621a4b45364539543
theorem box290_gram47_checked : box290_gram47.checkToFrom signs ((TwelveFrame.finish placements) bounds290) box290_gram45_right = true :=
  Tree.checkToFrom_close_eq box290_gram47_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
