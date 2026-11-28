module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part251.Row30205Box251.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part251.Row30205Box251.Bounds

/-! # Gram and frame checks on coherence interval 251
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box251_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram76_right.bind (run signs 32 0x6052605165b961b9b165918450838153615395436582543131908230312065b961b943b898b685b693b632b693a6b496b286b17591848254325465b39853b4536453815371539543658290525431319082303120))).map Grid.toRows)
private def box251_gram82_run0 : Option (Grid 12) := box251_gram82_run0Rows.map Grid.ofRows
private theorem box251_gram82_run0_eq : (box251_gram76_right.bind (run signs 32 0x6052605165b961b9b165918450838153615395436582543131908230312065b961b943b898b685b693b632b693a6b496b286b17591848254325465b39853b4536453815371539543658290525431319082303120)) = box251_gram82_run0 := by decide +kernel

private def box251_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram82_run0.bind (run signs 10 0x6052605165b961b9b16591845083815361539543))).map Grid.toRows)
private def box251_gram82_run32 : Option (Grid 12) := box251_gram82_run32Rows.map Grid.ofRows
private theorem box251_gram82_run32_eq : (box251_gram82_run0.bind (run signs 10 0x6052605165b961b9b16591845083815361539543)) = box251_gram82_run32 := by decide +kernel

private theorem box251_gram82_run : box251_gram76_right.bind (run signs 42 0x6052605165b961b9b165918450838153615395436582543131908230312065b961b943b898b685b693b632b693a6b496b286b17591848254325465b39853b4536453815371539543658290525431319082303120) = box251_gram82_run32 :=
  run_from_eq signs 32 10 0x6052605165b961b9b165918450838153615395436582543131908230312065b961b943b898b685b693b632b693a6b496b286b17591848254325465b39853b4536453815371539543658290525431319082303120 box251_gram82_run0_eq (box251_gram82_run32_eq)

def box251_gram82 : Tree 12 := .close 42 0x6052605165b961b9b165918450838153615395436582543131908230312065b961b943b898b685b693b632b693a6b496b286b17591848254325465b39853b4536453815371539543658290525431319082303120
theorem box251_gram82_checked : box251_gram82.checkToFrom signs ((TwelveFrame.finish placements) bounds251) box251_gram76_right = true :=
  Tree.checkToFrom_close_eq box251_gram82_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
