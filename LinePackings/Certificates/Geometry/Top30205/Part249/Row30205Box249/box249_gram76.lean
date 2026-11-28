module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part249.Row30205Box249.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part249.Row30205Box249.Bounds

/-! # Gram and frame checks on coherence interval 249
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box249_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram70_right.bind (run signs 32 0x6052605165b961b9b165918450838153615395436582543131908230312065b961b943b898b685b693b632b693a6b496b286b17591848254325465b39853b45364538153715395436582905290b154313190215082303120))).map Grid.toRows)
private def box249_gram76_run0 : Option (Grid 12) := box249_gram76_run0Rows.map Grid.ofRows
private theorem box249_gram76_run0_eq : (box249_gram70_right.bind (run signs 32 0x6052605165b961b9b165918450838153615395436582543131908230312065b961b943b898b685b693b632b693a6b496b286b17591848254325465b39853b45364538153715395436582905290b154313190215082303120)) = box249_gram76_run0 := by decide +kernel

private def box249_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram76_run0.bind (run signs 12 0x6052605165b961b9b1659184508381536153954365825431))).map Grid.toRows)
private def box249_gram76_run32 : Option (Grid 12) := box249_gram76_run32Rows.map Grid.ofRows
private theorem box249_gram76_run32_eq : (box249_gram76_run0.bind (run signs 12 0x6052605165b961b9b1659184508381536153954365825431)) = box249_gram76_run32 := by decide +kernel

private theorem box249_gram76_run : box249_gram70_right.bind (run signs 44 0x6052605165b961b9b165918450838153615395436582543131908230312065b961b943b898b685b693b632b693a6b496b286b17591848254325465b39853b45364538153715395436582905290b154313190215082303120) = box249_gram76_run32 :=
  run_from_eq signs 32 12 0x6052605165b961b9b165918450838153615395436582543131908230312065b961b943b898b685b693b632b693a6b496b286b17591848254325465b39853b45364538153715395436582905290b154313190215082303120 box249_gram76_run0_eq (box249_gram76_run32_eq)

def box249_gram76 : Tree 12 := .close 44 0x6052605165b961b9b165918450838153615395436582543131908230312065b961b943b898b685b693b632b693a6b496b286b17591848254325465b39853b45364538153715395436582905290b154313190215082303120
theorem box249_gram76_checked : box249_gram76.checkToFrom signs ((TwelveFrame.finish placements) bounds249) box249_gram70_right = true :=
  Tree.checkToFrom_close_eq box249_gram76_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
