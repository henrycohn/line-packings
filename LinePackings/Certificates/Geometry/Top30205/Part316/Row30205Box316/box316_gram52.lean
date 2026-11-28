module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part316.Row30205Box316.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part316.Row30205Box316.Bounds

/-! # Gram and frame checks on coherence interval 316
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box316_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box316_gram51_left.bind (run signs 23 0xb0966073765370b260b265829052821095b685b682b681b621b6b296b28672b5b17565b361b37153658231208210))).map Grid.toRows)
private def box316_gram52_run0 : Option (Grid 12) := box316_gram52_run0Rows.map Grid.ofRows
private theorem box316_gram52_run0_eq : (box316_gram51_left.bind (run signs 23 0xb0966073765370b260b265829052821095b685b682b681b621b6b296b28672b5b17565b361b37153658231208210)) = box316_gram52_run0 := by decide +kernel

private theorem box316_gram52_run : box316_gram51_left.bind (run signs 23 0xb0966073765370b260b265829052821095b685b682b681b621b6b296b28672b5b17565b361b37153658231208210) = box316_gram52_run0 :=
  box316_gram52_run0_eq

def box316_gram52 : Tree 12 := .close 23 0xb0966073765370b260b265829052821095b685b682b681b621b6b296b28672b5b17565b361b37153658231208210
theorem box316_gram52_checked : box316_gram52.checkToFrom signs ((TwelveFrame.finish placements) bounds316) box316_gram51_left = true :=
  Tree.checkToFrom_close_eq box316_gram52_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
