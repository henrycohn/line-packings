module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part317.Row30205Box317.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part317.Row30205Box317.Bounds

/-! # Gram and frame checks on coherence interval 317
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box317_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box317_gram94_right.bind (run signs 32 0x651061b9b1659184815454935083615365436582605293b1605154318230312065b964b961b943b898b695b685b693b632b6b496b286b17521a491848254325465b3b45364537153954365825431215031208210))).map Grid.toRows)
private def box317_gram98_run0 : Option (Grid 12) := box317_gram98_run0Rows.map Grid.ofRows
private theorem box317_gram98_run0_eq : (box317_gram94_right.bind (run signs 32 0x651061b9b1659184815454935083615365436582605293b1605154318230312065b964b961b943b898b695b685b693b632b6b496b286b17521a491848254325465b3b45364537153954365825431215031208210)) = box317_gram98_run0 := by decide +kernel

private def box317_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box317_gram98_run0.bind (run signs 10 0x651061b9b1659184815454935083615365436582))).map Grid.toRows)
private def box317_gram98_run32 : Option (Grid 12) := box317_gram98_run32Rows.map Grid.ofRows
private theorem box317_gram98_run32_eq : (box317_gram98_run0.bind (run signs 10 0x651061b9b1659184815454935083615365436582)) = box317_gram98_run32 := by decide +kernel

private theorem box317_gram98_run : box317_gram94_right.bind (run signs 42 0x651061b9b1659184815454935083615365436582605293b1605154318230312065b964b961b943b898b695b685b693b632b6b496b286b17521a491848254325465b3b45364537153954365825431215031208210) = box317_gram98_run32 :=
  run_from_eq signs 32 10 0x651061b9b1659184815454935083615365436582605293b1605154318230312065b964b961b943b898b695b685b693b632b6b496b286b17521a491848254325465b3b45364537153954365825431215031208210 box317_gram98_run0_eq (box317_gram98_run32_eq)

def box317_gram98 : Tree 12 := .close 42 0x651061b9b1659184815454935083615365436582605293b1605154318230312065b964b961b943b898b695b685b693b632b6b496b286b17521a491848254325465b3b45364537153954365825431215031208210
theorem box317_gram98_checked : box317_gram98.checkToFrom signs ((TwelveFrame.finish placements) bounds317) box317_gram94_right = true :=
  Tree.checkToFrom_close_eq box317_gram98_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
