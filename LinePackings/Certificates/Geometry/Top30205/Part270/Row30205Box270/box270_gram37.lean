module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part270.Row30205Box270.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part270.Row30205Box270.Bounds

/-! # Gram and frame checks on coherence interval 270
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box270_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box270_gram36_left.bind (run signs 10 0x206565b3506360b26582b65282b6b296926565b3))).map Grid.toRows)
private def box270_gram37_run0 : Option (Grid 12) := box270_gram37_run0Rows.map Grid.ofRows
private theorem box270_gram37_run0_eq : (box270_gram36_left.bind (run signs 10 0x206565b3506360b26582b65282b6b296926565b3)) = box270_gram37_run0 := by decide +kernel

private theorem box270_gram37_run : box270_gram36_left.bind (run signs 10 0x206565b3506360b26582b65282b6b296926565b3) = box270_gram37_run0 :=
  box270_gram37_run0_eq

def box270_gram37 : Tree 12 := .close 10 0x206565b3506360b26582b65282b6b296926565b3
theorem box270_gram37_checked : box270_gram37.checkToFrom signs ((TwelveFrame.finish placements) bounds270) box270_gram36_left = true :=
  Tree.checkToFrom_close_eq box270_gram37_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
