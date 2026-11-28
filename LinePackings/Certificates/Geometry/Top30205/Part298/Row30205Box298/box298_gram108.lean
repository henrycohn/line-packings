module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part298.Row30205Box298.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part298.Row30205Box298.Bounds

/-! # Gram and frame checks on coherence interval 298
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box298_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box298_gram104_right.bind (run signs 32 0x10b990b6b165b065918481545493508361536543604365825062605293b16051405154318230312065b964b954b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b45364537153615395439143658293b1543182303120))).map Grid.toRows)
private def box298_gram108_run0 : Option (Grid 12) := box298_gram108_run0Rows.map Grid.ofRows
private theorem box298_gram108_run0_eq : (box298_gram104_right.bind (run signs 32 0x10b990b6b165b065918481545493508361536543604365825062605293b16051405154318230312065b964b954b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b45364537153615395439143658293b1543182303120)) = box298_gram108_run0 := by decide +kernel

private def box298_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box298_gram108_run0.bind (run signs 18 0x10b990b6b165b065918481545493508361536543604365825062605293b1605140515431))).map Grid.toRows)
private def box298_gram108_run32 : Option (Grid 12) := box298_gram108_run32Rows.map Grid.ofRows
private theorem box298_gram108_run32_eq : (box298_gram108_run0.bind (run signs 18 0x10b990b6b165b065918481545493508361536543604365825062605293b1605140515431)) = box298_gram108_run32 := by decide +kernel

private theorem box298_gram108_run : box298_gram104_right.bind (run signs 50 0x10b990b6b165b065918481545493508361536543604365825062605293b16051405154318230312065b964b954b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b45364537153615395439143658293b1543182303120) = box298_gram108_run32 :=
  run_from_eq signs 32 18 0x10b990b6b165b065918481545493508361536543604365825062605293b16051405154318230312065b964b954b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b45364537153615395439143658293b1543182303120 box298_gram108_run0_eq (box298_gram108_run32_eq)

def box298_gram108 : Tree 12 := .close 50 0x10b990b6b165b065918481545493508361536543604365825062605293b16051405154318230312065b964b954b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b45364537153615395439143658293b1543182303120
theorem box298_gram108_checked : box298_gram108.checkToFrom signs ((TwelveFrame.finish placements) bounds298) box298_gram104_right = true :=
  Tree.checkToFrom_close_eq box298_gram108_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
