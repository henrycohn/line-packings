module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part250.Row30205Box250.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part250.Row30205Box250.Bounds

/-! # Gram and frame checks on coherence interval 250
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box250_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram16_left.bind (run signs 26 0x605360b250b26582857272b0823085b682b632b6b296b096b28672b5325465b360b3b09370837063658260b15431319082303120))).map Grid.toRows)
private def box250_gram17_run0 : Option (Grid 12) := box250_gram17_run0Rows.map Grid.ofRows
private theorem box250_gram17_run0_eq : (box250_gram16_left.bind (run signs 26 0x605360b250b26582857272b0823085b682b632b6b296b096b28672b5325465b360b3b09370837063658260b15431319082303120)) = box250_gram17_run0 := by decide +kernel

private theorem box250_gram17_run : box250_gram16_left.bind (run signs 26 0x605360b250b26582857272b0823085b682b632b6b296b096b28672b5325465b360b3b09370837063658260b15431319082303120) = box250_gram17_run0 :=
  box250_gram17_run0_eq

def box250_gram17 : Tree 12 := .close 26 0x605360b250b26582857272b0823085b682b632b6b296b096b28672b5325465b360b3b09370837063658260b15431319082303120
theorem box250_gram17_checked : box250_gram17.checkToFrom signs ((TwelveFrame.finish placements) bounds250) box250_gram16_left = true :=
  Tree.checkToFrom_close_eq box250_gram17_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
