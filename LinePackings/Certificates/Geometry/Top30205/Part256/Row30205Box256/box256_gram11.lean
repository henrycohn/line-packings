module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part256.Row30205Box256.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part256.Row30205Box256.Bounds

/-! # Gram and frame checks on coherence interval 256
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box256_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box256_gram10_left.bind (run signs 13 0x20b7b296b09672b560b3b09370837063905293b160b1b2703120))).map Grid.toRows)
private def box256_gram11_run0 : Option (Grid 12) := box256_gram11_run0Rows.map Grid.ofRows
private theorem box256_gram11_run0_eq : (box256_gram10_left.bind (run signs 13 0x20b7b296b09672b560b3b09370837063905293b160b1b2703120)) = box256_gram11_run0 := by decide +kernel

private theorem box256_gram11_run : box256_gram10_left.bind (run signs 13 0x20b7b296b09672b560b3b09370837063905293b160b1b2703120) = box256_gram11_run0 :=
  box256_gram11_run0_eq

def box256_gram11 : Tree 12 := .close 13 0x20b7b296b09672b560b3b09370837063905293b160b1b2703120
theorem box256_gram11_checked : box256_gram11.checkToFrom signs ((TwelveFrame.finish placements) bounds256) box256_gram10_left = true :=
  Tree.checkToFrom_close_eq box256_gram11_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
