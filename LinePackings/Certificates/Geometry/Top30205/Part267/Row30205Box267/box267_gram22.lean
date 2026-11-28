module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part267.Row30205Box267.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part267.Row30205Box267.Bounds

/-! # Gram and frame checks on coherence interval 267
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box267_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box267_gram21_left.bind (run signs 32 0xb196b16591a461a49184a964a164645365825431319082308120312064b961b943b898b685b693b682b632b691b621b690b6b496b296b096b286b17591848653b45364538153715361536582905293b15431319082303120))).map Grid.toRows)
private def box267_gram22_run0 : Option (Grid 12) := box267_gram22_run0Rows.map Grid.ofRows
private theorem box267_gram22_run0_eq : (box267_gram21_left.bind (run signs 32 0xb196b16591a461a49184a964a164645365825431319082308120312064b961b943b898b685b693b682b632b691b621b690b6b496b296b096b286b17591848653b45364538153715361536582905293b15431319082303120)) = box267_gram22_run0 := by decide +kernel

private def box267_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box267_gram22_run0.bind (run signs 12 0xb196b16591a461a49184a964a16464536582543131908230))).map Grid.toRows)
private def box267_gram22_run32 : Option (Grid 12) := box267_gram22_run32Rows.map Grid.ofRows
private theorem box267_gram22_run32_eq : (box267_gram22_run0.bind (run signs 12 0xb196b16591a461a49184a964a16464536582543131908230)) = box267_gram22_run32 := by decide +kernel

private theorem box267_gram22_run : box267_gram21_left.bind (run signs 44 0xb196b16591a461a49184a964a164645365825431319082308120312064b961b943b898b685b693b682b632b691b621b690b6b496b296b096b286b17591848653b45364538153715361536582905293b15431319082303120) = box267_gram22_run32 :=
  run_from_eq signs 32 12 0xb196b16591a461a49184a964a164645365825431319082308120312064b961b943b898b685b693b682b632b691b621b690b6b496b296b096b286b17591848653b45364538153715361536582905293b15431319082303120 box267_gram22_run0_eq (box267_gram22_run32_eq)

def box267_gram22 : Tree 12 := .close 44 0xb196b16591a461a49184a964a164645365825431319082308120312064b961b943b898b685b693b682b632b691b621b690b6b496b296b096b286b17591848653b45364538153715361536582905293b15431319082303120
theorem box267_gram22_checked : box267_gram22.checkToFrom signs ((TwelveFrame.finish placements) bounds267) box267_gram21_left = true :=
  Tree.checkToFrom_close_eq box267_gram22_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
