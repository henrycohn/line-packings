module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part292.Row30205Box292.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part292.Row30205Box292.Bounds

/-! # Gram and frame checks on coherence interval 292
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box292_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box292_gram45_right.bind (run signs 26 0x605260516531312061b92196b1653165918432545493508361536582821061b995b685b681b62196b16561a4918465b964b998b6))).map Grid.toRows)
private def box292_gram47_run0 : Option (Grid 12) := box292_gram47_run0Rows.map Grid.ofRows
private theorem box292_gram47_run0_eq : (box292_gram45_right.bind (run signs 26 0x605260516531312061b92196b1653165918432545493508361536582821061b995b685b681b62196b16561a4918465b964b998b6)) = box292_gram47_run0 := by decide +kernel

private theorem box292_gram47_run : box292_gram45_right.bind (run signs 26 0x605260516531312061b92196b1653165918432545493508361536582821061b995b685b681b62196b16561a4918465b964b998b6) = box292_gram47_run0 :=
  box292_gram47_run0_eq

def box292_gram47 : Tree 12 := .close 26 0x605260516531312061b92196b1653165918432545493508361536582821061b995b685b681b62196b16561a4918465b964b998b6
theorem box292_gram47_checked : box292_gram47.checkToFrom signs ((TwelveFrame.finish placements) bounds292) box292_gram45_right = true :=
  Tree.checkToFrom_close_eq box292_gram47_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
