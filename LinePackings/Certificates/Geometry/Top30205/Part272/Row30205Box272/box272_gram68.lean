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

private def box272_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box272_gram67_left.bind (run signs 2 0x926565b3))).map Grid.toRows)
private def box272_gram68_run0 : Option (Grid 12) := box272_gram68_run0Rows.map Grid.ofRows
private theorem box272_gram68_run0_eq : (box272_gram67_left.bind (run signs 2 0x926565b3)) = box272_gram68_run0 := by decide +kernel

private theorem box272_gram68_run : box272_gram67_left.bind (run signs 2 0x926565b3) = box272_gram68_run0 :=
  box272_gram68_run0_eq

def box272_gram68 : Tree 12 := .close 2 0x926565b3
theorem box272_gram68_checked : box272_gram68.checkToFrom signs ((TwelveFrame.finish placements) bounds272) box272_gram67_left = true :=
  Tree.checkToFrom_close_eq box272_gram68_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
