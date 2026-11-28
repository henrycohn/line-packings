module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part309.Row30205Box309.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part309.Row30205Box309.Bounds

/-! # Gram and frame checks on coherence interval 309
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box309_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box309_gram10_left.bind (run signs 5 0x20b7b296b09672b5b270))).map Grid.toRows)
private def box309_gram11_run0 : Option (Grid 12) := box309_gram11_run0Rows.map Grid.ofRows
private theorem box309_gram11_run0_eq : (box309_gram10_left.bind (run signs 5 0x20b7b296b09672b5b270)) = box309_gram11_run0 := by decide +kernel

private theorem box309_gram11_run : box309_gram10_left.bind (run signs 5 0x20b7b296b09672b5b270) = box309_gram11_run0 :=
  box309_gram11_run0_eq

def box309_gram11 : Tree 12 := .close 5 0x20b7b296b09672b5b270
theorem box309_gram11_checked : box309_gram11.checkToFrom signs ((TwelveFrame.finish placements) bounds309) box309_gram10_left = true :=
  Tree.checkToFrom_close_eq box309_gram11_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
