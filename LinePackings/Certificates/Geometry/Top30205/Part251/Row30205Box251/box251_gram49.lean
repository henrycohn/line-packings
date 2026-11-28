module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part251.Row30205Box251.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part251.Row30205Box251.Bounds

/-! # Gram and frame checks on coherence interval 251
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box251_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram45_right.bind (run signs 13 0x42b992b6b2864285b465b26565b3865364536582543182303120))).map Grid.toRows)
private def box251_gram49_run0 : Option (Grid 12) := box251_gram49_run0Rows.map Grid.ofRows
private theorem box251_gram49_run0_eq : (box251_gram45_right.bind (run signs 13 0x42b992b6b2864285b465b26565b3865364536582543182303120)) = box251_gram49_run0 := by decide +kernel

private theorem box251_gram49_run : box251_gram45_right.bind (run signs 13 0x42b992b6b2864285b465b26565b3865364536582543182303120) = box251_gram49_run0 :=
  box251_gram49_run0_eq

def box251_gram49 : Tree 12 := .close 13 0x42b992b6b2864285b465b26565b3865364536582543182303120
theorem box251_gram49_checked : box251_gram49.checkToFrom signs ((TwelveFrame.finish placements) bounds251) box251_gram45_right = true :=
  Tree.checkToFrom_close_eq box251_gram49_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
