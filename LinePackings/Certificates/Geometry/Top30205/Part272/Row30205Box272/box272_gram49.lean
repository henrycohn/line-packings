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

private def box272_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box272_gram48_left.bind (run signs 7 0x6320326565b360b3b08365828230))).map Grid.toRows)
private def box272_gram49_run0 : Option (Grid 12) := box272_gram49_run0Rows.map Grid.ofRows
private theorem box272_gram49_run0_eq : (box272_gram48_left.bind (run signs 7 0x6320326565b360b3b08365828230)) = box272_gram49_run0 := by decide +kernel

private theorem box272_gram49_run : box272_gram48_left.bind (run signs 7 0x6320326565b360b3b08365828230) = box272_gram49_run0 :=
  box272_gram49_run0_eq

def box272_gram49 : Tree 12 := .close 7 0x6320326565b360b3b08365828230
theorem box272_gram49_checked : box272_gram49.checkToFrom signs ((TwelveFrame.finish placements) bounds272) box272_gram48_left = true :=
  Tree.checkToFrom_close_eq box272_gram49_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
