module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part307.Row30205Box307.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part307.Row30205Box307.Bounds

/-! # Gram and frame checks on coherence interval 307
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box307_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box307_gram10_left.bind (run signs 6 0x20b7b296b09672b59052b270))).map Grid.toRows)
private def box307_gram11_run0 : Option (Grid 12) := box307_gram11_run0Rows.map Grid.ofRows
private theorem box307_gram11_run0_eq : (box307_gram10_left.bind (run signs 6 0x20b7b296b09672b59052b270)) = box307_gram11_run0 := by decide +kernel

private theorem box307_gram11_run : box307_gram10_left.bind (run signs 6 0x20b7b296b09672b59052b270) = box307_gram11_run0 :=
  box307_gram11_run0_eq

def box307_gram11 : Tree 12 := .close 6 0x20b7b296b09672b59052b270
theorem box307_gram11_checked : box307_gram11.checkToFrom signs ((TwelveFrame.finish placements) bounds307) box307_gram10_left = true :=
  Tree.checkToFrom_close_eq box307_gram11_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
