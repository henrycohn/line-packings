module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part319.Row30205Box319.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part319.Row30205Box319.Bounds

/-! # Gram and frame checks on coherence interval 319
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box319_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box319_gram53_left.bind (run signs 20 0x7063765370b260b26582821085b682b681b621b6b296b28672b5b17565b371536153658282303120))).map Grid.toRows)
private def box319_gram54_run0 : Option (Grid 12) := box319_gram54_run0Rows.map Grid.ofRows
private theorem box319_gram54_run0_eq : (box319_gram53_left.bind (run signs 20 0x7063765370b260b26582821085b682b681b621b6b296b28672b5b17565b371536153658282303120)) = box319_gram54_run0 := by decide +kernel

private theorem box319_gram54_run : box319_gram53_left.bind (run signs 20 0x7063765370b260b26582821085b682b681b621b6b296b28672b5b17565b371536153658282303120) = box319_gram54_run0 :=
  box319_gram54_run0_eq

def box319_gram54 : Tree 12 := .close 20 0x7063765370b260b26582821085b682b681b621b6b296b28672b5b17565b371536153658282303120
theorem box319_gram54_checked : box319_gram54.checkToFrom signs ((TwelveFrame.finish placements) bounds319) box319_gram53_left = true :=
  Tree.checkToFrom_close_eq box319_gram54_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
