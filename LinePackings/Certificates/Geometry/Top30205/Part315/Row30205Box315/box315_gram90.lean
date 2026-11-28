module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part315.Row30205Box315.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part315.Row30205Box315.Bounds

/-! # Gram and frame checks on coherence interval 315
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box315_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box315_gram84_right.bind (run signs 32 0x651061b9b1659184815454935083615365436582605293b1605154318230312065b964b961b943b898b695b685b693b632b6b496b286b17521a491848254325465b386737653b45364537153954365825431215031208210))).map Grid.toRows)
private def box315_gram90_run0 : Option (Grid 12) := box315_gram90_run0Rows.map Grid.ofRows
private theorem box315_gram90_run0_eq : (box315_gram84_right.bind (run signs 32 0x651061b9b1659184815454935083615365436582605293b1605154318230312065b964b961b943b898b695b685b693b632b6b496b286b17521a491848254325465b386737653b45364537153954365825431215031208210)) = box315_gram90_run0 := by decide +kernel

private def box315_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box315_gram90_run0.bind (run signs 12 0x651061b9b1659184815454935083615365436582605293b1))).map Grid.toRows)
private def box315_gram90_run32 : Option (Grid 12) := box315_gram90_run32Rows.map Grid.ofRows
private theorem box315_gram90_run32_eq : (box315_gram90_run0.bind (run signs 12 0x651061b9b1659184815454935083615365436582605293b1)) = box315_gram90_run32 := by decide +kernel

private theorem box315_gram90_run : box315_gram84_right.bind (run signs 44 0x651061b9b1659184815454935083615365436582605293b1605154318230312065b964b961b943b898b695b685b693b632b6b496b286b17521a491848254325465b386737653b45364537153954365825431215031208210) = box315_gram90_run32 :=
  run_from_eq signs 32 12 0x651061b9b1659184815454935083615365436582605293b1605154318230312065b964b961b943b898b695b685b693b632b6b496b286b17521a491848254325465b386737653b45364537153954365825431215031208210 box315_gram90_run0_eq (box315_gram90_run32_eq)

def box315_gram90 : Tree 12 := .close 44 0x651061b9b1659184815454935083615365436582605293b1605154318230312065b964b961b943b898b695b685b693b632b6b496b286b17521a491848254325465b386737653b45364537153954365825431215031208210
theorem box315_gram90_checked : box315_gram90.checkToFrom signs ((TwelveFrame.finish placements) bounds315) box315_gram84_right = true :=
  Tree.checkToFrom_close_eq box315_gram90_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
