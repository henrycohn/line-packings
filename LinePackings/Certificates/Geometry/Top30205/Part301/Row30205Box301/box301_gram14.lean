module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part301.Row30205Box301.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part301.Row30205Box301.Bounds

/-! # Gram and frame checks on coherence interval 301
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box301_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box301_gram13_left.bind (run signs 21 0x821082b998b692b681b621b6b296b196b286b17591848653815371539143658293b13190983082303120))).map Grid.toRows)
private def box301_gram14_run0 : Option (Grid 12) := box301_gram14_run0Rows.map Grid.ofRows
private theorem box301_gram14_run0_eq : (box301_gram13_left.bind (run signs 21 0x821082b998b692b681b621b6b296b196b286b17591848653815371539143658293b13190983082303120)) = box301_gram14_run0 := by decide +kernel

private theorem box301_gram14_run : box301_gram13_left.bind (run signs 21 0x821082b998b692b681b621b6b296b196b286b17591848653815371539143658293b13190983082303120) = box301_gram14_run0 :=
  box301_gram14_run0_eq

def box301_gram14 : Tree 12 := .close 21 0x821082b998b692b681b621b6b296b196b286b17591848653815371539143658293b13190983082303120
theorem box301_gram14_checked : box301_gram14.checkToFrom signs ((TwelveFrame.finish placements) bounds301) box301_gram13_left = true :=
  Tree.checkToFrom_close_eq box301_gram14_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
