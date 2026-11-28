module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part276.Row30205Box276.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part276.Row30205Box276.Bounds

/-! # Gram and frame checks on coherence interval 276
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box276_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box276_gram36_left.bind (run signs 10 0x65b365b2b652b296b265926565b3954365828210))).map Grid.toRows)
private def box276_gram37_run0 : Option (Grid 12) := box276_gram37_run0Rows.map Grid.ofRows
private theorem box276_gram37_run0_eq : (box276_gram36_left.bind (run signs 10 0x65b365b2b652b296b265926565b3954365828210)) = box276_gram37_run0 := by decide +kernel

private theorem box276_gram37_run : box276_gram36_left.bind (run signs 10 0x65b365b2b652b296b265926565b3954365828210) = box276_gram37_run0 :=
  box276_gram37_run0_eq

def box276_gram37 : Tree 12 := .close 10 0x65b365b2b652b296b265926565b3954365828210
theorem box276_gram37_checked : box276_gram37.checkToFrom signs ((TwelveFrame.finish placements) bounds276) box276_gram36_left = true :=
  Tree.checkToFrom_close_eq box276_gram37_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
