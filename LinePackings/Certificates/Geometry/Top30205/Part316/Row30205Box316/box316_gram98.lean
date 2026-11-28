module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part316.Row30205Box316.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part316.Row30205Box316.Bounds

/-! # Gram and frame checks on coherence interval 316
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box316_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box316_gram90_right.bind (run signs 32 0x6052605165b961b9b165918461539543658254318230312061b943b898b685b693b632b681b6b496b286b17561a421a491848254325465b38673b4536453815371536582543121503120))).map Grid.toRows)
private def box316_gram98_run0 : Option (Grid 12) := box316_gram98_run0Rows.map Grid.ofRows
private theorem box316_gram98_run0_eq : (box316_gram90_right.bind (run signs 32 0x6052605165b961b9b165918461539543658254318230312061b943b898b685b693b632b681b6b496b286b17561a421a491848254325465b38673b4536453815371536582543121503120)) = box316_gram98_run0 := by decide +kernel

private def box316_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box316_gram98_run0.bind (run signs 5 0x6052605165b961b9b165))).map Grid.toRows)
private def box316_gram98_run32 : Option (Grid 12) := box316_gram98_run32Rows.map Grid.ofRows
private theorem box316_gram98_run32_eq : (box316_gram98_run0.bind (run signs 5 0x6052605165b961b9b165)) = box316_gram98_run32 := by decide +kernel

private theorem box316_gram98_run : box316_gram90_right.bind (run signs 37 0x6052605165b961b9b165918461539543658254318230312061b943b898b685b693b632b681b6b496b286b17561a421a491848254325465b38673b4536453815371536582543121503120) = box316_gram98_run32 :=
  run_from_eq signs 32 5 0x6052605165b961b9b165918461539543658254318230312061b943b898b685b693b632b681b6b496b286b17561a421a491848254325465b38673b4536453815371536582543121503120 box316_gram98_run0_eq (box316_gram98_run32_eq)

def box316_gram98 : Tree 12 := .close 37 0x6052605165b961b9b165918461539543658254318230312061b943b898b685b693b632b681b6b496b286b17561a421a491848254325465b38673b4536453815371536582543121503120
theorem box316_gram98_checked : box316_gram98.checkToFrom signs ((TwelveFrame.finish placements) bounds316) box316_gram90_right = true :=
  Tree.checkToFrom_close_eq box316_gram98_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
