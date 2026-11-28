module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part294.Row30205Box294.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part294.Row30205Box294.Bounds

/-! # Gram and frame checks on coherence interval 294
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box294_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box294_gram58_left.bind (run signs 7 0x6320326565b360b3b08365828230))).map Grid.toRows)
private def box294_gram59_run0 : Option (Grid 12) := box294_gram59_run0Rows.map Grid.ofRows
private theorem box294_gram59_run0_eq : (box294_gram58_left.bind (run signs 7 0x6320326565b360b3b08365828230)) = box294_gram59_run0 := by decide +kernel

private theorem box294_gram59_run : box294_gram58_left.bind (run signs 7 0x6320326565b360b3b08365828230) = box294_gram59_run0 :=
  box294_gram59_run0_eq

def box294_gram59 : Tree 12 := .close 7 0x6320326565b360b3b08365828230
theorem box294_gram59_checked : box294_gram59.checkToFrom signs ((TwelveFrame.finish placements) bounds294) box294_gram58_left = true :=
  Tree.checkToFrom_close_eq box294_gram59_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
