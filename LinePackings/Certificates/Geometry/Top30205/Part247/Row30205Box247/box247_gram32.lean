module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part247.Row30205Box247.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part247.Row30205Box247.Bounds

/-! # Gram and frame checks on coherence interval 247
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box247_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram31_left.bind (run signs 14 0x821081b68265b165216585b365b361b3865361536582319082303120))).map Grid.toRows)
private def box247_gram32_run0 : Option (Grid 12) := box247_gram32_run0Rows.map Grid.ofRows
private theorem box247_gram32_run0_eq : (box247_gram31_left.bind (run signs 14 0x821081b68265b165216585b365b361b3865361536582319082303120)) = box247_gram32_run0 := by decide +kernel

private theorem box247_gram32_run : box247_gram31_left.bind (run signs 14 0x821081b68265b165216585b365b361b3865361536582319082303120) = box247_gram32_run0 :=
  box247_gram32_run0_eq

def box247_gram32 : Tree 12 := .close 14 0x821081b68265b165216585b365b361b3865361536582319082303120
theorem box247_gram32_checked : box247_gram32.checkToFrom signs ((TwelveFrame.finish placements) bounds247) box247_gram31_left = true :=
  Tree.checkToFrom_close_eq box247_gram32_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
