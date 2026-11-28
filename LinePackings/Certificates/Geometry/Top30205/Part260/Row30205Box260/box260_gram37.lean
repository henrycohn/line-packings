module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part260.Row30205Box260.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part260.Row30205Box260.Bounds

/-! # Gram and frame checks on coherence interval 260
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box260_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box260_gram36_left.bind (run signs 18 0x926565b395b265829562b65285b692b682b6b296b265926565b395436582543131208210))).map Grid.toRows)
private def box260_gram37_run0 : Option (Grid 12) := box260_gram37_run0Rows.map Grid.ofRows
private theorem box260_gram37_run0_eq : (box260_gram36_left.bind (run signs 18 0x926565b395b265829562b65285b692b682b6b296b265926565b395436582543131208210)) = box260_gram37_run0 := by decide +kernel

private theorem box260_gram37_run : box260_gram36_left.bind (run signs 18 0x926565b395b265829562b65285b692b682b6b296b265926565b395436582543131208210) = box260_gram37_run0 :=
  box260_gram37_run0_eq

def box260_gram37 : Tree 12 := .close 18 0x926565b395b265829562b65285b692b682b6b296b265926565b395436582543131208210
theorem box260_gram37_checked : box260_gram37.checkToFrom signs ((TwelveFrame.finish placements) bounds260) box260_gram36_left = true :=
  Tree.checkToFrom_close_eq box260_gram37_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
