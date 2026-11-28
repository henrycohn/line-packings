module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part238.Row30205Box238.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part238.Row30205Box238.Bounds

/-! # Gram and frame checks on coherence interval 238
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box238_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram10_left.bind (run signs 16 0x821082b681b621b6b296b196b175918486538153715365823190b27082303120))).map Grid.toRows)
private def box238_gram11_run0 : Option (Grid 12) := box238_gram11_run0Rows.map Grid.ofRows
private theorem box238_gram11_run0_eq : (box238_gram10_left.bind (run signs 16 0x821082b681b621b6b296b196b175918486538153715365823190b27082303120)) = box238_gram11_run0 := by decide +kernel

private theorem box238_gram11_run : box238_gram10_left.bind (run signs 16 0x821082b681b621b6b296b196b175918486538153715365823190b27082303120) = box238_gram11_run0 :=
  box238_gram11_run0_eq

def box238_gram11 : Tree 12 := .close 16 0x821082b681b621b6b296b196b175918486538153715365823190b27082303120
theorem box238_gram11_checked : box238_gram11.checkToFrom signs ((TwelveFrame.finish placements) bounds238) box238_gram10_left = true :=
  Tree.checkToFrom_close_eq box238_gram11_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
