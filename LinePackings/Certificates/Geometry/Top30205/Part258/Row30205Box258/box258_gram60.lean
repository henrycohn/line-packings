module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part258.Row30205Box258.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part258.Row30205Box258.Bounds

/-! # Gram and frame checks on coherence interval 258
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box258_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box258_gram2_right.bind (run signs 11 0xb083b0535062605253b7b3a665b360b3b093b083b391))).map Grid.toRows)
private def box258_gram60_run0 : Option (Grid 12) := box258_gram60_run0Rows.map Grid.ofRows
private theorem box258_gram60_run0_eq : (box258_gram2_right.bind (run signs 11 0xb083b0535062605253b7b3a665b360b3b093b083b391)) = box258_gram60_run0 := by decide +kernel

private theorem box258_gram60_run : box258_gram2_right.bind (run signs 11 0xb083b0535062605253b7b3a665b360b3b093b083b391) = box258_gram60_run0 :=
  box258_gram60_run0_eq

def box258_gram60 : Tree 12 := .close 11 0xb083b0535062605253b7b3a665b360b3b093b083b391
theorem box258_gram60_checked : box258_gram60.checkToFrom signs ((TwelveFrame.finish placements) bounds258) box258_gram2_right = true :=
  Tree.checkToFrom_close_eq box258_gram60_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
