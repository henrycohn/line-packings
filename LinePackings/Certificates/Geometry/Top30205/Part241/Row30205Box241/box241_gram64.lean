module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part241.Row30205Box241.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part241.Row30205Box241.Bounds

/-! # Gram and frame checks on coherence interval 241
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box241_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram60_right.bind (run signs 32 0x651061b9b16591848154549350836153658260526051543131908230312065b961b943b898b695b685b693b632b691b693a6b496b286b17561a49184a9648254325465b38653b45364537153615395436582905290b154313190215082303120))).map Grid.toRows)
private def box241_gram64_run0 : Option (Grid 12) := box241_gram64_run0Rows.map Grid.ofRows
private theorem box241_gram64_run0_eq : (box241_gram60_right.bind (run signs 32 0x651061b9b16591848154549350836153658260526051543131908230312065b961b943b898b695b685b693b632b691b693a6b496b286b17561a49184a9648254325465b38653b45364537153615395436582905290b154313190215082303120)) = box241_gram64_run0 := by decide +kernel

private def box241_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram64_run0.bind (run signs 16 0x651061b9b16591848154549350836153658260526051543131908230312065b9))).map Grid.toRows)
private def box241_gram64_run32 : Option (Grid 12) := box241_gram64_run32Rows.map Grid.ofRows
private theorem box241_gram64_run32_eq : (box241_gram64_run0.bind (run signs 16 0x651061b9b16591848154549350836153658260526051543131908230312065b9)) = box241_gram64_run32 := by decide +kernel

private theorem box241_gram64_run : box241_gram60_right.bind (run signs 48 0x651061b9b16591848154549350836153658260526051543131908230312065b961b943b898b695b685b693b632b691b693a6b496b286b17561a49184a9648254325465b38653b45364537153615395436582905290b154313190215082303120) = box241_gram64_run32 :=
  run_from_eq signs 32 16 0x651061b9b16591848154549350836153658260526051543131908230312065b961b943b898b695b685b693b632b691b693a6b496b286b17561a49184a9648254325465b38653b45364537153615395436582905290b154313190215082303120 box241_gram64_run0_eq (box241_gram64_run32_eq)

def box241_gram64 : Tree 12 := .close 48 0x651061b9b16591848154549350836153658260526051543131908230312065b961b943b898b695b685b693b632b691b693a6b496b286b17561a49184a9648254325465b38653b45364537153615395436582905290b154313190215082303120
theorem box241_gram64_checked : box241_gram64.checkToFrom signs ((TwelveFrame.finish placements) bounds241) box241_gram60_right = true :=
  Tree.checkToFrom_close_eq box241_gram64_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
