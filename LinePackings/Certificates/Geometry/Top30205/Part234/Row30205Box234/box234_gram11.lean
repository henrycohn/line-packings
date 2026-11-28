module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part234.Row30205Box234.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part234.Row30205Box234.Bounds

/-! # Gram and frame checks on coherence interval 234
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box234_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box234_gram10_left.bind (run signs 17 0x821082b681b621b6b296b196b175918461b386538153715365823190b27082303120))).map Grid.toRows)
private def box234_gram11_run0 : Option (Grid 12) := box234_gram11_run0Rows.map Grid.ofRows
private theorem box234_gram11_run0_eq : (box234_gram10_left.bind (run signs 17 0x821082b681b621b6b296b196b175918461b386538153715365823190b27082303120)) = box234_gram11_run0 := by decide +kernel

private theorem box234_gram11_run : box234_gram10_left.bind (run signs 17 0x821082b681b621b6b296b196b175918461b386538153715365823190b27082303120) = box234_gram11_run0 :=
  box234_gram11_run0_eq

def box234_gram11 : Tree 12 := .close 17 0x821082b681b621b6b296b196b175918461b386538153715365823190b27082303120
theorem box234_gram11_checked : box234_gram11.checkToFrom signs ((TwelveFrame.finish placements) bounds234) box234_gram10_left = true :=
  Tree.checkToFrom_close_eq box234_gram11_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
