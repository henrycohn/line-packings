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

private def box249_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram16_left.bind (run signs 26 0x605360b250b26582857272b0823085b682b632b6b296b096b28672b5325465b360b3b09370837063658260b15431319082303120))).map Grid.toRows)
private def box249_gram17_run0 : Option (Grid 12) := box249_gram17_run0Rows.map Grid.ofRows
private theorem box249_gram17_run0_eq : (box249_gram16_left.bind (run signs 26 0x605360b250b26582857272b0823085b682b632b6b296b096b28672b5325465b360b3b09370837063658260b15431319082303120)) = box249_gram17_run0 := by decide +kernel

private theorem box249_gram17_run : box249_gram16_left.bind (run signs 26 0x605360b250b26582857272b0823085b682b632b6b296b096b28672b5325465b360b3b09370837063658260b15431319082303120) = box249_gram17_run0 :=
  box249_gram17_run0_eq

def box249_gram17 : Tree 12 := .close 26 0x605360b250b26582857272b0823085b682b632b6b296b096b28672b5325465b360b3b09370837063658260b15431319082303120
theorem box249_gram17_checked : box249_gram17.checkToFrom signs ((TwelveFrame.finish placements) bounds249) box249_gram16_left = true :=
  Tree.checkToFrom_close_eq box249_gram17_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
