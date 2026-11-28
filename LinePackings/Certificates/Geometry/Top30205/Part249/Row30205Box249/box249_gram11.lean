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

private def box249_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram10_left.bind (run signs 11 0x61ba61b9a1b6b196b1759184815371533190ba703120))).map Grid.toRows)
private def box249_gram11_run0 : Option (Grid 12) := box249_gram11_run0Rows.map Grid.ofRows
private theorem box249_gram11_run0_eq : (box249_gram10_left.bind (run signs 11 0x61ba61b9a1b6b196b1759184815371533190ba703120)) = box249_gram11_run0 := by decide +kernel

private theorem box249_gram11_run : box249_gram10_left.bind (run signs 11 0x61ba61b9a1b6b196b1759184815371533190ba703120) = box249_gram11_run0 :=
  box249_gram11_run0_eq

def box249_gram11 : Tree 12 := .close 11 0x61ba61b9a1b6b196b1759184815371533190ba703120
theorem box249_gram11_checked : box249_gram11.checkToFrom signs ((TwelveFrame.finish placements) bounds249) box249_gram10_left = true :=
  Tree.checkToFrom_close_eq box249_gram11_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
