module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part299.Row30205Box299.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part299.Row30205Box299.Bounds

/-! # Gram and frame checks on coherence interval 299
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box299_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box299_gram106_right.bind (run signs 32 0x631061b93195b1659184815454936153954365436582605293b154318230312065b964b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b45364537153615395439143658293b15431215082303120))).map Grid.toRows)
private def box299_gram110_run0 : Option (Grid 12) := box299_gram110_run0Rows.map Grid.ofRows
private theorem box299_gram110_run0_eq : (box299_gram106_right.bind (run signs 32 0x631061b93195b1659184815454936153954365436582605293b154318230312065b964b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b45364537153615395439143658293b15431215082303120)) = box299_gram110_run0 := by decide +kernel

private def box299_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box299_gram110_run0.bind (run signs 14 0x631061b93195b1659184815454936153954365436582605293b15431))).map Grid.toRows)
private def box299_gram110_run32 : Option (Grid 12) := box299_gram110_run32Rows.map Grid.ofRows
private theorem box299_gram110_run32_eq : (box299_gram110_run0.bind (run signs 14 0x631061b93195b1659184815454936153954365436582605293b15431)) = box299_gram110_run32 := by decide +kernel

private theorem box299_gram110_run : box299_gram106_right.bind (run signs 46 0x631061b93195b1659184815454936153954365436582605293b154318230312065b964b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b45364537153615395439143658293b15431215082303120) = box299_gram110_run32 :=
  run_from_eq signs 32 14 0x631061b93195b1659184815454936153954365436582605293b154318230312065b964b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b45364537153615395439143658293b15431215082303120 box299_gram110_run0_eq (box299_gram110_run32_eq)

def box299_gram110 : Tree 12 := .close 46 0x631061b93195b1659184815454936153954365436582605293b154318230312065b964b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b45364537153615395439143658293b15431215082303120
theorem box299_gram110_checked : box299_gram110.checkToFrom signs ((TwelveFrame.finish placements) bounds299) box299_gram106_right = true :=
  Tree.checkToFrom_close_eq box299_gram110_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
