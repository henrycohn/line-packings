module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part245.Row30205Box245.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part245.Row30205Box245.Bounds

/-! # Gram and frame checks on coherence interval 245
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box245_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram62_right.bind (run signs 32 0x6052605165b961b9b165918450838153615395436582543131908230312065b961b943b898b685b693b632b6b496b286b17591848254325465b3b45364538153715395436582905290b15431319082303120))).map Grid.toRows)
private def box245_gram66_run0 : Option (Grid 12) := box245_gram66_run0Rows.map Grid.ofRows
private theorem box245_gram66_run0_eq : (box245_gram62_right.bind (run signs 32 0x6052605165b961b9b165918450838153615395436582543131908230312065b961b943b898b685b693b632b6b496b286b17591848254325465b3b45364538153715395436582905290b15431319082303120)) = box245_gram66_run0 := by decide +kernel

private def box245_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram66_run0.bind (run signs 9 0x6052605165b961b9b1659184508381536153))).map Grid.toRows)
private def box245_gram66_run32 : Option (Grid 12) := box245_gram66_run32Rows.map Grid.ofRows
private theorem box245_gram66_run32_eq : (box245_gram66_run0.bind (run signs 9 0x6052605165b961b9b1659184508381536153)) = box245_gram66_run32 := by decide +kernel

private theorem box245_gram66_run : box245_gram62_right.bind (run signs 41 0x6052605165b961b9b165918450838153615395436582543131908230312065b961b943b898b685b693b632b6b496b286b17591848254325465b3b45364538153715395436582905290b15431319082303120) = box245_gram66_run32 :=
  run_from_eq signs 32 9 0x6052605165b961b9b165918450838153615395436582543131908230312065b961b943b898b685b693b632b6b496b286b17591848254325465b3b45364538153715395436582905290b15431319082303120 box245_gram66_run0_eq (box245_gram66_run32_eq)

def box245_gram66 : Tree 12 := .close 41 0x6052605165b961b9b165918450838153615395436582543131908230312065b961b943b898b685b693b632b6b496b286b17591848254325465b3b45364538153715395436582905290b15431319082303120
theorem box245_gram66_checked : box245_gram66.checkToFrom signs ((TwelveFrame.finish placements) bounds245) box245_gram62_right = true :=
  Tree.checkToFrom_close_eq box245_gram66_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
