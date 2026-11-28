module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part275.Row30205Box275.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part275.Row30205Box275.Bounds

/-! # Gram and frame checks on coherence interval 275
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box275_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box275_gram47_left.bind (run signs 10 0x6320326565b360b3b093b0836582905293b18230))).map Grid.toRows)
private def box275_gram48_run0 : Option (Grid 12) := box275_gram48_run0Rows.map Grid.ofRows
private theorem box275_gram48_run0_eq : (box275_gram47_left.bind (run signs 10 0x6320326565b360b3b093b0836582905293b18230)) = box275_gram48_run0 := by decide +kernel

private theorem box275_gram48_run : box275_gram47_left.bind (run signs 10 0x6320326565b360b3b093b0836582905293b18230) = box275_gram48_run0 :=
  box275_gram48_run0_eq

def box275_gram48 : Tree 12 := .close 10 0x6320326565b360b3b093b0836582905293b18230
theorem box275_gram48_checked : box275_gram48.checkToFrom signs ((TwelveFrame.finish placements) bounds275) box275_gram47_left = true :=
  Tree.checkToFrom_close_eq box275_gram48_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
