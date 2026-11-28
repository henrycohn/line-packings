module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part236.Row30205Box236.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part236.Row30205Box236.Bounds

/-! # Gram and frame checks on coherence interval 236
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box236_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram16_left.bind (run signs 21 0x7063765370b260b26582b210821085b682b681b621b6b296b28672b5b17565b361b37153658231903120))).map Grid.toRows)
private def box236_gram17_run0 : Option (Grid 12) := box236_gram17_run0Rows.map Grid.ofRows
private theorem box236_gram17_run0_eq : (box236_gram16_left.bind (run signs 21 0x7063765370b260b26582b210821085b682b681b621b6b296b28672b5b17565b361b37153658231903120)) = box236_gram17_run0 := by decide +kernel

private theorem box236_gram17_run : box236_gram16_left.bind (run signs 21 0x7063765370b260b26582b210821085b682b681b621b6b296b28672b5b17565b361b37153658231903120) = box236_gram17_run0 :=
  box236_gram17_run0_eq

def box236_gram17 : Tree 12 := .close 21 0x7063765370b260b26582b210821085b682b681b621b6b296b28672b5b17565b361b37153658231903120
theorem box236_gram17_checked : box236_gram17.checkToFrom signs ((TwelveFrame.finish placements) bounds236) box236_gram16_left = true :=
  Tree.checkToFrom_close_eq box236_gram17_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
