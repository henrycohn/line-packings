module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part268.Row30205Box268.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part268.Row30205Box268.Bounds

/-! # Gram and frame checks on coherence interval 268
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box268_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box268_gram36_left.bind (run signs 24 0x206565b35063605360b250b26582b652823085b682b632b6b296b2659265326565b38673765395436582543131208210))).map Grid.toRows)
private def box268_gram37_run0 : Option (Grid 12) := box268_gram37_run0Rows.map Grid.ofRows
private theorem box268_gram37_run0_eq : (box268_gram36_left.bind (run signs 24 0x206565b35063605360b250b26582b652823085b682b632b6b296b2659265326565b38673765395436582543131208210)) = box268_gram37_run0 := by decide +kernel

private theorem box268_gram37_run : box268_gram36_left.bind (run signs 24 0x206565b35063605360b250b26582b652823085b682b632b6b296b2659265326565b38673765395436582543131208210) = box268_gram37_run0 :=
  box268_gram37_run0_eq

def box268_gram37 : Tree 12 := .close 24 0x206565b35063605360b250b26582b652823085b682b632b6b296b2659265326565b38673765395436582543131208210
theorem box268_gram37_checked : box268_gram37.checkToFrom signs ((TwelveFrame.finish placements) bounds268) box268_gram36_left = true :=
  Tree.checkToFrom_close_eq box268_gram37_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
