module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part272.Row30205Box272.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part272.Row30205Box272.Bounds

/-! # Gram and frame checks on coherence interval 272
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box272_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box272_gram10_left.bind (run signs 11 0x20b7b296b09672b560b3b0937083905293b1b2703120))).map Grid.toRows)
private def box272_gram11_run0 : Option (Grid 12) := box272_gram11_run0Rows.map Grid.ofRows
private theorem box272_gram11_run0_eq : (box272_gram10_left.bind (run signs 11 0x20b7b296b09672b560b3b0937083905293b1b2703120)) = box272_gram11_run0 := by decide +kernel

private theorem box272_gram11_run : box272_gram10_left.bind (run signs 11 0x20b7b296b09672b560b3b0937083905293b1b2703120) = box272_gram11_run0 :=
  box272_gram11_run0_eq

def box272_gram11 : Tree 12 := .close 11 0x20b7b296b09672b560b3b0937083905293b1b2703120
theorem box272_gram11_checked : box272_gram11.checkToFrom signs ((TwelveFrame.finish placements) bounds272) box272_gram10_left = true :=
  Tree.checkToFrom_close_eq box272_gram11_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
