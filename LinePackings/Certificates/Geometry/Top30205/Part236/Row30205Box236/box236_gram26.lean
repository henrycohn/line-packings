module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part236.Row30205Box236.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part236.Row30205Box236.Bounds

/-! # Gram and frame checks on coherence interval 236
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box236_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram25_left.bind (run signs 14 0x821081b68265b165216585b365b361b3865361536582319082303120))).map Grid.toRows)
private def box236_gram26_run0 : Option (Grid 12) := box236_gram26_run0Rows.map Grid.ofRows
private theorem box236_gram26_run0_eq : (box236_gram25_left.bind (run signs 14 0x821081b68265b165216585b365b361b3865361536582319082303120)) = box236_gram26_run0 := by decide +kernel

private theorem box236_gram26_run : box236_gram25_left.bind (run signs 14 0x821081b68265b165216585b365b361b3865361536582319082303120) = box236_gram26_run0 :=
  box236_gram26_run0_eq

def box236_gram26 : Tree 12 := .close 14 0x821081b68265b165216585b365b361b3865361536582319082303120
theorem box236_gram26_checked : box236_gram26.checkToFrom signs ((TwelveFrame.finish placements) bounds236) box236_gram25_left = true :=
  Tree.checkToFrom_close_eq box236_gram26_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
