module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part269.Row30205Box269.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part269.Row30205Box269.Bounds

/-! # Gram and frame checks on coherence interval 269
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box269_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box269_gram36_left.bind (run signs 24 0x206565b35063605360b250b26582b652823085b682b632b6b296b2659265326565b38673765395436582543131208210))).map Grid.toRows)
private def box269_gram37_run0 : Option (Grid 12) := box269_gram37_run0Rows.map Grid.ofRows
private theorem box269_gram37_run0_eq : (box269_gram36_left.bind (run signs 24 0x206565b35063605360b250b26582b652823085b682b632b6b296b2659265326565b38673765395436582543131208210)) = box269_gram37_run0 := by decide +kernel

private theorem box269_gram37_run : box269_gram36_left.bind (run signs 24 0x206565b35063605360b250b26582b652823085b682b632b6b296b2659265326565b38673765395436582543131208210) = box269_gram37_run0 :=
  box269_gram37_run0_eq

def box269_gram37 : Tree 12 := .close 24 0x206565b35063605360b250b26582b652823085b682b632b6b296b2659265326565b38673765395436582543131208210
theorem box269_gram37_checked : box269_gram37.checkToFrom signs ((TwelveFrame.finish placements) bounds269) box269_gram36_left = true :=
  Tree.checkToFrom_close_eq box269_gram37_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
