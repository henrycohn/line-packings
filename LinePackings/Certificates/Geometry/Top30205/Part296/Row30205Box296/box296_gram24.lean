module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part296.Row30205Box296.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part296.Row30205Box296.Bounds

/-! # Gram and frame checks on coherence interval 296
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box296_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box296_gram23_left.bind (run signs 4 0x206565b360b3b083))).map Grid.toRows)
private def box296_gram24_run0 : Option (Grid 12) := box296_gram24_run0Rows.map Grid.ofRows
private theorem box296_gram24_run0_eq : (box296_gram23_left.bind (run signs 4 0x206565b360b3b083)) = box296_gram24_run0 := by decide +kernel

private theorem box296_gram24_run : box296_gram23_left.bind (run signs 4 0x206565b360b3b083) = box296_gram24_run0 :=
  box296_gram24_run0_eq

def box296_gram24 : Tree 12 := .close 4 0x206565b360b3b083
theorem box296_gram24_checked : box296_gram24.checkToFrom signs ((TwelveFrame.finish placements) bounds296) box296_gram23_left = true :=
  Tree.checkToFrom_close_eq box296_gram24_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
