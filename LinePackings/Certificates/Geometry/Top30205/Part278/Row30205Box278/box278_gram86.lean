module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part278.Row30205Box278.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part278.Row30205Box278.Bounds

/-! # Gram and frame checks on coherence interval 278
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box278_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box278_gram76_right.bind (run signs 4 0x62b565b365828230))).map Grid.toRows)
private def box278_gram86_run0 : Option (Grid 12) := box278_gram86_run0Rows.map Grid.ofRows
private theorem box278_gram86_run0_eq : (box278_gram76_right.bind (run signs 4 0x62b565b365828230)) = box278_gram86_run0 := by decide +kernel

private theorem box278_gram86_run : box278_gram76_right.bind (run signs 4 0x62b565b365828230) = box278_gram86_run0 :=
  box278_gram86_run0_eq

def box278_gram86 : Tree 12 := .close 4 0x62b565b365828230
theorem box278_gram86_checked : box278_gram86.checkToFrom signs ((TwelveFrame.finish placements) bounds278) box278_gram76_right = true :=
  Tree.checkToFrom_close_eq box278_gram86_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
