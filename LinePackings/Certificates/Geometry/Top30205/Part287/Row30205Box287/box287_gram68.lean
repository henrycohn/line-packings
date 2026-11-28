module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part287.Row30205Box287.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part287.Row30205Box287.Bounds

/-! # Gram and frame checks on coherence interval 287
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box287_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box287_gram56_right.bind (run signs 6 0x6320326565b360b365828230))).map Grid.toRows)
private def box287_gram68_run0 : Option (Grid 12) := box287_gram68_run0Rows.map Grid.ofRows
private theorem box287_gram68_run0_eq : (box287_gram56_right.bind (run signs 6 0x6320326565b360b365828230)) = box287_gram68_run0 := by decide +kernel

private theorem box287_gram68_run : box287_gram56_right.bind (run signs 6 0x6320326565b360b365828230) = box287_gram68_run0 :=
  box287_gram68_run0_eq

def box287_gram68 : Tree 12 := .close 6 0x6320326565b360b365828230
theorem box287_gram68_checked : box287_gram68.checkToFrom signs ((TwelveFrame.finish placements) bounds287) box287_gram56_right = true :=
  Tree.checkToFrom_close_eq box287_gram68_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
