module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part306.Row30205Box306.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part306.Row30205Box306.Bounds

/-! # Gram and frame checks on coherence interval 306
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box306_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box306_gram72_left.bind (run signs 7 0x6320326565b360b3b08365828230))).map Grid.toRows)
private def box306_gram73_run0 : Option (Grid 12) := box306_gram73_run0Rows.map Grid.ofRows
private theorem box306_gram73_run0_eq : (box306_gram72_left.bind (run signs 7 0x6320326565b360b3b08365828230)) = box306_gram73_run0 := by decide +kernel

private theorem box306_gram73_run : box306_gram72_left.bind (run signs 7 0x6320326565b360b3b08365828230) = box306_gram73_run0 :=
  box306_gram73_run0_eq

def box306_gram73 : Tree 12 := .close 7 0x6320326565b360b3b08365828230
theorem box306_gram73_checked : box306_gram73.checkToFrom signs ((TwelveFrame.finish placements) bounds306) box306_gram72_left = true :=
  Tree.checkToFrom_close_eq box306_gram73_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
