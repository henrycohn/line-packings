module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part311.Row30205Box311.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part311.Row30205Box311.Bounds

/-! # Gram and frame checks on coherence interval 311
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box311_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box311_gram134_right.bind (run signs 32 0x651061b9b1659184815454935083615365436582605293b1605154318230312065b964b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b45364537153615395439143658293b15431215082303120))).map Grid.toRows)
private def box311_gram138_run0 : Option (Grid 12) := box311_gram138_run0Rows.map Grid.ofRows
private theorem box311_gram138_run0_eq : (box311_gram134_right.bind (run signs 32 0x651061b9b1659184815454935083615365436582605293b1605154318230312065b964b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b45364537153615395439143658293b15431215082303120)) = box311_gram138_run0 := by decide +kernel

private def box311_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box311_gram138_run0.bind (run signs 14 0x651061b9b1659184815454935083615365436582605293b160515431))).map Grid.toRows)
private def box311_gram138_run32 : Option (Grid 12) := box311_gram138_run32Rows.map Grid.ofRows
private theorem box311_gram138_run32_eq : (box311_gram138_run0.bind (run signs 14 0x651061b9b1659184815454935083615365436582605293b160515431)) = box311_gram138_run32 := by decide +kernel

private theorem box311_gram138_run : box311_gram134_right.bind (run signs 46 0x651061b9b1659184815454935083615365436582605293b1605154318230312065b964b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b45364537153615395439143658293b15431215082303120) = box311_gram138_run32 :=
  run_from_eq signs 32 14 0x651061b9b1659184815454935083615365436582605293b1605154318230312065b964b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b45364537153615395439143658293b15431215082303120 box311_gram138_run0_eq (box311_gram138_run32_eq)

def box311_gram138 : Tree 12 := .close 46 0x651061b9b1659184815454935083615365436582605293b1605154318230312065b964b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b45364537153615395439143658293b15431215082303120
theorem box311_gram138_checked : box311_gram138.checkToFrom signs ((TwelveFrame.finish placements) bounds311) box311_gram134_right = true :=
  Tree.checkToFrom_close_eq box311_gram138_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
