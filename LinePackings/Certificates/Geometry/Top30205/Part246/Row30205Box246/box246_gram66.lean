module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part246.Row30205Box246.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part246.Row30205Box246.Bounds

/-! # Gram and frame checks on coherence interval 246
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box246_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram62_right.bind (run signs 27 0x6052605165b961b9b16591848153615395436582543131908230312065b961b943b898b693b632b6b496b286b4536453905254313190))).map Grid.toRows)
private def box246_gram66_run0 : Option (Grid 12) := box246_gram66_run0Rows.map Grid.ofRows
private theorem box246_gram66_run0_eq : (box246_gram62_right.bind (run signs 27 0x6052605165b961b9b16591848153615395436582543131908230312065b961b943b898b693b632b6b496b286b4536453905254313190)) = box246_gram66_run0 := by decide +kernel

private theorem box246_gram66_run : box246_gram62_right.bind (run signs 27 0x6052605165b961b9b16591848153615395436582543131908230312065b961b943b898b693b632b6b496b286b4536453905254313190) = box246_gram66_run0 :=
  box246_gram66_run0_eq

def box246_gram66 : Tree 12 := .close 27 0x6052605165b961b9b16591848153615395436582543131908230312065b961b943b898b693b632b6b496b286b4536453905254313190
theorem box246_gram66_checked : box246_gram66.checkToFrom signs ((TwelveFrame.finish placements) bounds246) box246_gram62_right = true :=
  Tree.checkToFrom_close_eq box246_gram66_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
