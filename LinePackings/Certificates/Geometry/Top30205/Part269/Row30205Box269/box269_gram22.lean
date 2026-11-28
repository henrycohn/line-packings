module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part269.Row30205Box269.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part269.Row30205Box269.Bounds

/-! # Gram and frame checks on coherence interval 269
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box269_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box269_gram21_left.bind (run signs 12 0xb09660b2906260b990b6b296b096b2868653658290528230))).map Grid.toRows)
private def box269_gram22_run0 : Option (Grid 12) := box269_gram22_run0Rows.map Grid.ofRows
private theorem box269_gram22_run0_eq : (box269_gram21_left.bind (run signs 12 0xb09660b2906260b990b6b296b096b2868653658290528230)) = box269_gram22_run0 := by decide +kernel

private theorem box269_gram22_run : box269_gram21_left.bind (run signs 12 0xb09660b2906260b990b6b296b096b2868653658290528230) = box269_gram22_run0 :=
  box269_gram22_run0_eq

def box269_gram22 : Tree 12 := .close 12 0xb09660b2906260b990b6b296b096b2868653658290528230
theorem box269_gram22_checked : box269_gram22.checkToFrom signs ((TwelveFrame.finish placements) bounds269) box269_gram21_left = true :=
  Tree.checkToFrom_close_eq box269_gram22_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
