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

private def box307_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box307_gram76_left.bind (run signs 7 0x6320326565b360b3b08365828230))).map Grid.toRows)
private def box307_gram77_run0 : Option (Grid 12) := box307_gram77_run0Rows.map Grid.ofRows
private theorem box307_gram77_run0_eq : (box307_gram76_left.bind (run signs 7 0x6320326565b360b3b08365828230)) = box307_gram77_run0 := by decide +kernel

private theorem box307_gram77_run : box307_gram76_left.bind (run signs 7 0x6320326565b360b3b08365828230) = box307_gram77_run0 :=
  box307_gram77_run0_eq

def box307_gram77 : Tree 12 := .close 7 0x6320326565b360b3b08365828230
theorem box307_gram77_checked : box307_gram77.checkToFrom signs ((TwelveFrame.finish placements) bounds307) box307_gram76_left = true :=
  Tree.checkToFrom_close_eq box307_gram77_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
