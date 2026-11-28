module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part258.Row30205Box258.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part258.Row30205Box258.Bounds

/-! # Gram and frame checks on coherence interval 258
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box258_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box258_gram36_left.bind (run signs 15 0xb26565b36582b652821085b682b681b621b6b296926565b3954354313120))).map Grid.toRows)
private def box258_gram37_run0 : Option (Grid 12) := box258_gram37_run0Rows.map Grid.ofRows
private theorem box258_gram37_run0_eq : (box258_gram36_left.bind (run signs 15 0xb26565b36582b652821085b682b681b621b6b296926565b3954354313120)) = box258_gram37_run0 := by decide +kernel

private theorem box258_gram37_run : box258_gram36_left.bind (run signs 15 0xb26565b36582b652821085b682b681b621b6b296926565b3954354313120) = box258_gram37_run0 :=
  box258_gram37_run0_eq

def box258_gram37 : Tree 12 := .close 15 0xb26565b36582b652821085b682b681b621b6b296926565b3954354313120
theorem box258_gram37_checked : box258_gram37.checkToFrom signs ((TwelveFrame.finish placements) bounds258) box258_gram36_left = true :=
  Tree.checkToFrom_close_eq box258_gram37_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
