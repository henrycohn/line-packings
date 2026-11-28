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

private def box251_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram2_right.bind (run signs 10 0xb083b0535062605253b7b3a665b360b3b093b083))).map Grid.toRows)
private def box251_gram52_run0 : Option (Grid 12) := box251_gram52_run0Rows.map Grid.ofRows
private theorem box251_gram52_run0_eq : (box251_gram2_right.bind (run signs 10 0xb083b0535062605253b7b3a665b360b3b093b083)) = box251_gram52_run0 := by decide +kernel

private theorem box251_gram52_run : box251_gram2_right.bind (run signs 10 0xb083b0535062605253b7b3a665b360b3b093b083) = box251_gram52_run0 :=
  box251_gram52_run0_eq

def box251_gram52 : Tree 12 := .close 10 0xb083b0535062605253b7b3a665b360b3b093b083
theorem box251_gram52_checked : box251_gram52.checkToFrom signs ((TwelveFrame.finish placements) bounds251) box251_gram2_right = true :=
  Tree.checkToFrom_close_eq box251_gram52_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
