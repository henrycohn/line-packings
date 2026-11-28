module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part240.Row30205Box240.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part240.Row30205Box240.Bounds

/-! # Gram and frame checks on coherence interval 240
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box240_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram58_right.bind (run signs 32 0x651061b9b16591848154549350836153658260526051543131908230312065b961b943b898b695b685b693b632b691b693a6b496b286b1759184a9648254325465b38653b45364537153615395436582905290b154313190215082303120))).map Grid.toRows)
private def box240_gram62_run0 : Option (Grid 12) := box240_gram62_run0Rows.map Grid.ofRows
private theorem box240_gram62_run0_eq : (box240_gram58_right.bind (run signs 32 0x651061b9b16591848154549350836153658260526051543131908230312065b961b943b898b695b685b693b632b691b693a6b496b286b1759184a9648254325465b38653b45364537153615395436582905290b154313190215082303120)) = box240_gram62_run0 := by decide +kernel

private def box240_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram62_run0.bind (run signs 15 0x651061b9b165918481545493508361536582605260515431319082303120))).map Grid.toRows)
private def box240_gram62_run32 : Option (Grid 12) := box240_gram62_run32Rows.map Grid.ofRows
private theorem box240_gram62_run32_eq : (box240_gram62_run0.bind (run signs 15 0x651061b9b165918481545493508361536582605260515431319082303120)) = box240_gram62_run32 := by decide +kernel

private theorem box240_gram62_run : box240_gram58_right.bind (run signs 47 0x651061b9b16591848154549350836153658260526051543131908230312065b961b943b898b695b685b693b632b691b693a6b496b286b1759184a9648254325465b38653b45364537153615395436582905290b154313190215082303120) = box240_gram62_run32 :=
  run_from_eq signs 32 15 0x651061b9b16591848154549350836153658260526051543131908230312065b961b943b898b695b685b693b632b691b693a6b496b286b1759184a9648254325465b38653b45364537153615395436582905290b154313190215082303120 box240_gram62_run0_eq (box240_gram62_run32_eq)

def box240_gram62 : Tree 12 := .close 47 0x651061b9b16591848154549350836153658260526051543131908230312065b961b943b898b695b685b693b632b691b693a6b496b286b1759184a9648254325465b38653b45364537153615395436582905290b154313190215082303120
theorem box240_gram62_checked : box240_gram62.checkToFrom signs ((TwelveFrame.finish placements) bounds240) box240_gram58_right = true :=
  Tree.checkToFrom_close_eq box240_gram62_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
