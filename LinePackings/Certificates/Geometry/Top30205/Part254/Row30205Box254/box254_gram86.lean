module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part254.Row30205Box254.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part254.Row30205Box254.Bounds

/-! # Gram and frame checks on coherence interval 254
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box254_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram80_right.bind (run signs 32 0x6052605165b961b9b165918450838153615395436582543131908230312065b961b943b898b685b693b632b693a6b496b286b1759184a9648254325465b39853b45364538153715395436582905290b154313190215082303120))).map Grid.toRows)
private def box254_gram86_run0 : Option (Grid 12) := box254_gram86_run0Rows.map Grid.ofRows
private theorem box254_gram86_run0_eq : (box254_gram80_right.bind (run signs 32 0x6052605165b961b9b165918450838153615395436582543131908230312065b961b943b898b685b693b632b693a6b496b286b1759184a9648254325465b39853b45364538153715395436582905290b154313190215082303120)) = box254_gram86_run0 := by decide +kernel

private def box254_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram86_run0.bind (run signs 13 0x6052605165b961b9b16591845083815361539543658254313190))).map Grid.toRows)
private def box254_gram86_run32 : Option (Grid 12) := box254_gram86_run32Rows.map Grid.ofRows
private theorem box254_gram86_run32_eq : (box254_gram86_run0.bind (run signs 13 0x6052605165b961b9b16591845083815361539543658254313190)) = box254_gram86_run32 := by decide +kernel

private theorem box254_gram86_run : box254_gram80_right.bind (run signs 45 0x6052605165b961b9b165918450838153615395436582543131908230312065b961b943b898b685b693b632b693a6b496b286b1759184a9648254325465b39853b45364538153715395436582905290b154313190215082303120) = box254_gram86_run32 :=
  run_from_eq signs 32 13 0x6052605165b961b9b165918450838153615395436582543131908230312065b961b943b898b685b693b632b693a6b496b286b1759184a9648254325465b39853b45364538153715395436582905290b154313190215082303120 box254_gram86_run0_eq (box254_gram86_run32_eq)

def box254_gram86 : Tree 12 := .close 45 0x6052605165b961b9b165918450838153615395436582543131908230312065b961b943b898b685b693b632b693a6b496b286b1759184a9648254325465b39853b45364538153715395436582905290b154313190215082303120
theorem box254_gram86_checked : box254_gram86.checkToFrom signs ((TwelveFrame.finish placements) bounds254) box254_gram80_right = true :=
  Tree.checkToFrom_close_eq box254_gram86_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
