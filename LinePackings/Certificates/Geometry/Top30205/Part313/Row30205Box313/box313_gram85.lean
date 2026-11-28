module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part313.Row30205Box313.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part313.Row30205Box313.Bounds

/-! # Gram and frame checks on coherence interval 313
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box313_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box313_gram84_left.bind (run signs 8 0x926565b3954365829562543131208210))).map Grid.toRows)
private def box313_gram85_run0 : Option (Grid 12) := box313_gram85_run0Rows.map Grid.ofRows
private theorem box313_gram85_run0_eq : (box313_gram84_left.bind (run signs 8 0x926565b3954365829562543131208210)) = box313_gram85_run0 := by decide +kernel

private theorem box313_gram85_run : box313_gram84_left.bind (run signs 8 0x926565b3954365829562543131208210) = box313_gram85_run0 :=
  box313_gram85_run0_eq

def box313_gram85 : Tree 12 := .close 8 0x926565b3954365829562543131208210
theorem box313_gram85_checked : box313_gram85.checkToFrom signs ((TwelveFrame.finish placements) bounds313) box313_gram84_left = true :=
  Tree.checkToFrom_close_eq box313_gram85_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
