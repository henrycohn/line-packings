module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part242.Row30205Box242.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part242.Row30205Box242.Bounds

/-! # Gram and frame checks on coherence interval 242
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box242_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram33_left.bind (run signs 6 0x821081b68265b165216565b3))).map Grid.toRows)
private def box242_gram34_run0 : Option (Grid 12) := box242_gram34_run0Rows.map Grid.ofRows
private theorem box242_gram34_run0_eq : (box242_gram33_left.bind (run signs 6 0x821081b68265b165216565b3)) = box242_gram34_run0 := by decide +kernel

private theorem box242_gram34_run : box242_gram33_left.bind (run signs 6 0x821081b68265b165216565b3) = box242_gram34_run0 :=
  box242_gram34_run0_eq

def box242_gram34 : Tree 12 := .close 6 0x821081b68265b165216565b3
theorem box242_gram34_checked : box242_gram34.checkToFrom signs ((TwelveFrame.finish placements) bounds242) box242_gram33_left = true :=
  Tree.checkToFrom_close_eq box242_gram34_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
