module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part281.Row30205Box281.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part281.Row30205Box281.Bounds

/-! # Gram and frame checks on coherence interval 281
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box281_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box281_gram36_left.bind (run signs 12 0xb65365b2b652b296b265926565b395436582543131208210))).map Grid.toRows)
private def box281_gram37_run0 : Option (Grid 12) := box281_gram37_run0Rows.map Grid.ofRows
private theorem box281_gram37_run0_eq : (box281_gram36_left.bind (run signs 12 0xb65365b2b652b296b265926565b395436582543131208210)) = box281_gram37_run0 := by decide +kernel

private theorem box281_gram37_run : box281_gram36_left.bind (run signs 12 0xb65365b2b652b296b265926565b395436582543131208210) = box281_gram37_run0 :=
  box281_gram37_run0_eq

def box281_gram37 : Tree 12 := .close 12 0xb65365b2b652b296b265926565b395436582543131208210
theorem box281_gram37_checked : box281_gram37.checkToFrom signs ((TwelveFrame.finish placements) bounds281) box281_gram36_left = true :=
  Tree.checkToFrom_close_eq box281_gram37_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
