module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part239.Row30205Box239.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part239.Row30205Box239.Bounds

/-! # Gram and frame checks on coherence interval 239
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box239_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram58_right.bind (run signs 32 0x631061b93195b16591848154549361539543654365826052543131908230312065b964b961b943b898b695b685b693b632b691b693a6b496b286b1759184a9648254325465b38653b45364537153615395436582905290b15431215082303120))).map Grid.toRows)
private def box239_gram62_run0 : Option (Grid 12) := box239_gram62_run0Rows.map Grid.ofRows
private theorem box239_gram62_run0_eq : (box239_gram58_right.bind (run signs 32 0x631061b93195b16591848154549361539543654365826052543131908230312065b964b961b943b898b695b685b693b632b691b693a6b496b286b1759184a9648254325465b38653b45364537153615395436582905290b15431215082303120)) = box239_gram62_run0 := by decide +kernel

private def box239_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram62_run0.bind (run signs 16 0x631061b93195b165918481545493615395436543658260525431319082303120))).map Grid.toRows)
private def box239_gram62_run32 : Option (Grid 12) := box239_gram62_run32Rows.map Grid.ofRows
private theorem box239_gram62_run32_eq : (box239_gram62_run0.bind (run signs 16 0x631061b93195b165918481545493615395436543658260525431319082303120)) = box239_gram62_run32 := by decide +kernel

private theorem box239_gram62_run : box239_gram58_right.bind (run signs 48 0x631061b93195b16591848154549361539543654365826052543131908230312065b964b961b943b898b695b685b693b632b691b693a6b496b286b1759184a9648254325465b38653b45364537153615395436582905290b15431215082303120) = box239_gram62_run32 :=
  run_from_eq signs 32 16 0x631061b93195b16591848154549361539543654365826052543131908230312065b964b961b943b898b695b685b693b632b691b693a6b496b286b1759184a9648254325465b38653b45364537153615395436582905290b15431215082303120 box239_gram62_run0_eq (box239_gram62_run32_eq)

def box239_gram62 : Tree 12 := .close 48 0x631061b93195b16591848154549361539543654365826052543131908230312065b964b961b943b898b695b685b693b632b691b693a6b496b286b1759184a9648254325465b38653b45364537153615395436582905290b15431215082303120
theorem box239_gram62_checked : box239_gram62.checkToFrom signs ((TwelveFrame.finish placements) bounds239) box239_gram58_right = true :=
  Tree.checkToFrom_close_eq box239_gram62_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
