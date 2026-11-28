module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part297.Row30205Box297.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part297.Row30205Box297.Bounds

/-! # Gram and frame checks on coherence interval 297
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box297_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box297_gram102_right.bind (run signs 32 0x10b990b6b165b0659184815454935083654365825062605293b1605154318230312065b964b961b943b898b695b685b693b632b6b4962196b28661a491848254325465b364539543))).map Grid.toRows)
private def box297_gram106_run0 : Option (Grid 12) := box297_gram106_run0Rows.map Grid.ofRows
private theorem box297_gram106_run0_eq : (box297_gram102_right.bind (run signs 32 0x10b990b6b165b0659184815454935083654365825062605293b1605154318230312065b964b961b943b898b695b685b693b632b6b4962196b28661a491848254325465b364539543)) = box297_gram106_run0 := by decide +kernel

private def box297_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box297_gram106_run0.bind (run signs 4 0x10b990b6b165b065))).map Grid.toRows)
private def box297_gram106_run32 : Option (Grid 12) := box297_gram106_run32Rows.map Grid.ofRows
private theorem box297_gram106_run32_eq : (box297_gram106_run0.bind (run signs 4 0x10b990b6b165b065)) = box297_gram106_run32 := by decide +kernel

private theorem box297_gram106_run : box297_gram102_right.bind (run signs 36 0x10b990b6b165b0659184815454935083654365825062605293b1605154318230312065b964b961b943b898b695b685b693b632b6b4962196b28661a491848254325465b364539543) = box297_gram106_run32 :=
  run_from_eq signs 32 4 0x10b990b6b165b0659184815454935083654365825062605293b1605154318230312065b964b961b943b898b695b685b693b632b6b4962196b28661a491848254325465b364539543 box297_gram106_run0_eq (box297_gram106_run32_eq)

def box297_gram106 : Tree 12 := .close 36 0x10b990b6b165b0659184815454935083654365825062605293b1605154318230312065b964b961b943b898b695b685b693b632b6b4962196b28661a491848254325465b364539543
theorem box297_gram106_checked : box297_gram106.checkToFrom signs ((TwelveFrame.finish placements) bounds297) box297_gram102_right = true :=
  Tree.checkToFrom_close_eq box297_gram106_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
