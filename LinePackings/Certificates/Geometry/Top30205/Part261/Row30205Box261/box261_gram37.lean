module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part261.Row30205Box261.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part261.Row30205Box261.Bounds

/-! # Gram and frame checks on coherence interval 261
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box261_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box261_gram36_left.bind (run signs 23 0x926565b395b265829562b652823085b692b682b632b6b296b2659265326565b38673765395436582543131208210))).map Grid.toRows)
private def box261_gram37_run0 : Option (Grid 12) := box261_gram37_run0Rows.map Grid.ofRows
private theorem box261_gram37_run0_eq : (box261_gram36_left.bind (run signs 23 0x926565b395b265829562b652823085b692b682b632b6b296b2659265326565b38673765395436582543131208210)) = box261_gram37_run0 := by decide +kernel

private theorem box261_gram37_run : box261_gram36_left.bind (run signs 23 0x926565b395b265829562b652823085b692b682b632b6b296b2659265326565b38673765395436582543131208210) = box261_gram37_run0 :=
  box261_gram37_run0_eq

def box261_gram37 : Tree 12 := .close 23 0x926565b395b265829562b652823085b692b682b632b6b296b2659265326565b38673765395436582543131208210
theorem box261_gram37_checked : box261_gram37.checkToFrom signs ((TwelveFrame.finish placements) bounds261) box261_gram36_left = true :=
  Tree.checkToFrom_close_eq box261_gram37_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
