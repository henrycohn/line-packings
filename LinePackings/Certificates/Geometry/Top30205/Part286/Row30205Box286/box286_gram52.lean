module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part286.Row30205Box286.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part286.Row30205Box286.Bounds

/-! # Gram and frame checks on coherence interval 286
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box286_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box286_gram51_left.bind (run signs 10 0x6320326565b360b3b093b0836582905293b18230))).map Grid.toRows)
private def box286_gram52_run0 : Option (Grid 12) := box286_gram52_run0Rows.map Grid.ofRows
private theorem box286_gram52_run0_eq : (box286_gram51_left.bind (run signs 10 0x6320326565b360b3b093b0836582905293b18230)) = box286_gram52_run0 := by decide +kernel

private theorem box286_gram52_run : box286_gram51_left.bind (run signs 10 0x6320326565b360b3b093b0836582905293b18230) = box286_gram52_run0 :=
  box286_gram52_run0_eq

def box286_gram52 : Tree 12 := .close 10 0x6320326565b360b3b093b0836582905293b18230
theorem box286_gram52_checked : box286_gram52.checkToFrom signs ((TwelveFrame.finish placements) bounds286) box286_gram51_left = true :=
  Tree.checkToFrom_close_eq box286_gram52_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
