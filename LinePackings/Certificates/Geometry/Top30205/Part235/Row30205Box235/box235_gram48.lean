module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part235.Row30205Box235.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part235.Row30205Box235.Bounds

/-! # Gram and frame checks on coherence interval 235
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box235_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box235_gram36_right.bind (run signs 7 0x206565b360b350939543b07260b1))).map Grid.toRows)
private def box235_gram48_run0 : Option (Grid 12) := box235_gram48_run0Rows.map Grid.ofRows
private theorem box235_gram48_run0_eq : (box235_gram36_right.bind (run signs 7 0x206565b360b350939543b07260b1)) = box235_gram48_run0 := by decide +kernel

private theorem box235_gram48_run : box235_gram36_right.bind (run signs 7 0x206565b360b350939543b07260b1) = box235_gram48_run0 :=
  box235_gram48_run0_eq

def box235_gram48 : Tree 12 := .close 7 0x206565b360b350939543b07260b1
theorem box235_gram48_checked : box235_gram48.checkToFrom signs ((TwelveFrame.finish placements) bounds235) box235_gram36_right = true :=
  Tree.checkToFrom_close_eq box235_gram48_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
