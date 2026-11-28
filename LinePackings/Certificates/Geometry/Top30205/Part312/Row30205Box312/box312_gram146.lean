module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part312.Row30205Box312.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part312.Row30205Box312.Bounds

/-! # Gram and frame checks on coherence interval 312
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box312_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box312_gram142_right.bind (run signs 32 0xb61061b9b16591848154549361536582605293b154318230312065b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b45364537153615395439143658293b15431215082303120))).map Grid.toRows)
private def box312_gram146_run0 : Option (Grid 12) := box312_gram146_run0Rows.map Grid.ofRows
private theorem box312_gram146_run0_eq : (box312_gram142_right.bind (run signs 32 0xb61061b9b16591848154549361536582605293b154318230312065b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b45364537153615395439143658293b15431215082303120)) = box312_gram146_run0 := by decide +kernel

private def box312_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box312_gram146_run0.bind (run signs 10 0xb61061b9b16591848154549361536582605293b1))).map Grid.toRows)
private def box312_gram146_run32 : Option (Grid 12) := box312_gram146_run32Rows.map Grid.ofRows
private theorem box312_gram146_run32_eq : (box312_gram146_run0.bind (run signs 10 0xb61061b9b16591848154549361536582605293b1)) = box312_gram146_run32 := by decide +kernel

private theorem box312_gram146_run : box312_gram142_right.bind (run signs 42 0xb61061b9b16591848154549361536582605293b154318230312065b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b45364537153615395439143658293b15431215082303120) = box312_gram146_run32 :=
  run_from_eq signs 32 10 0xb61061b9b16591848154549361536582605293b154318230312065b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b45364537153615395439143658293b15431215082303120 box312_gram146_run0_eq (box312_gram146_run32_eq)

def box312_gram146 : Tree 12 := .close 42 0xb61061b9b16591848154549361536582605293b154318230312065b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b45364537153615395439143658293b15431215082303120
theorem box312_gram146_checked : box312_gram146.checkToFrom signs ((TwelveFrame.finish placements) bounds312) box312_gram142_right = true :=
  Tree.checkToFrom_close_eq box312_gram146_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
