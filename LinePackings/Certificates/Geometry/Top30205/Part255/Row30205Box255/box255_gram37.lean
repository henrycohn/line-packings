module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part255.Row30205Box255.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part255.Row30205Box255.Bounds

/-! # Gram and frame checks on coherence interval 255
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box255_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram36_left.bind (run signs 8 0x635265b932b6b296956292b6b26565b3))).map Grid.toRows)
private def box255_gram37_run0 : Option (Grid 12) := box255_gram37_run0Rows.map Grid.ofRows
private theorem box255_gram37_run0_eq : (box255_gram36_left.bind (run signs 8 0x635265b932b6b296956292b6b26565b3)) = box255_gram37_run0 := by decide +kernel

private theorem box255_gram37_run : box255_gram36_left.bind (run signs 8 0x635265b932b6b296956292b6b26565b3) = box255_gram37_run0 :=
  box255_gram37_run0_eq

def box255_gram37 : Tree 12 := .close 8 0x635265b932b6b296956292b6b26565b3
theorem box255_gram37_checked : box255_gram37.checkToFrom signs ((TwelveFrame.finish placements) bounds255) box255_gram36_left = true :=
  Tree.checkToFrom_close_eq box255_gram37_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
