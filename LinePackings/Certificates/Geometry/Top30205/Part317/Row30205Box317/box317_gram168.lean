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

private def box317_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box317_gram164_right.bind (run signs 32 0x4061405161b064b954b961b995b6b496b165b0659184815454935083b45364536153954365825062605293b1605154318230312065b964b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b45364537153615395439143658293b1543182303120))).map Grid.toRows)
private def box317_gram168_run0 : Option (Grid 12) := box317_gram168_run0Rows.map Grid.ofRows
private theorem box317_gram168_run0_eq : (box317_gram164_right.bind (run signs 32 0x4061405161b064b954b961b995b6b496b165b0659184815454935083b45364536153954365825062605293b1605154318230312065b964b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b45364537153615395439143658293b1543182303120)) = box317_gram168_run0 := by decide +kernel

private def box317_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box317_gram168_run0.bind (run signs 23 0x4061405161b064b954b961b995b6b496b165b0659184815454935083b45364536153954365825062605293b16051))).map Grid.toRows)
private def box317_gram168_run32 : Option (Grid 12) := box317_gram168_run32Rows.map Grid.ofRows
private theorem box317_gram168_run32_eq : (box317_gram168_run0.bind (run signs 23 0x4061405161b064b954b961b995b6b496b165b0659184815454935083b45364536153954365825062605293b16051)) = box317_gram168_run32 := by decide +kernel

private theorem box317_gram168_run : box317_gram164_right.bind (run signs 55 0x4061405161b064b954b961b995b6b496b165b0659184815454935083b45364536153954365825062605293b1605154318230312065b964b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b45364537153615395439143658293b1543182303120) = box317_gram168_run32 :=
  run_from_eq signs 32 23 0x4061405161b064b954b961b995b6b496b165b0659184815454935083b45364536153954365825062605293b1605154318230312065b964b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b45364537153615395439143658293b1543182303120 box317_gram168_run0_eq (box317_gram168_run32_eq)

def box317_gram168 : Tree 12 := .close 55 0x4061405161b064b954b961b995b6b496b165b0659184815454935083b45364536153954365825062605293b1605154318230312065b964b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b45364537153615395439143658293b1543182303120
theorem box317_gram168_checked : box317_gram168.checkToFrom signs ((TwelveFrame.finish placements) bounds317) box317_gram164_right = true :=
  Tree.checkToFrom_close_eq box317_gram168_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
