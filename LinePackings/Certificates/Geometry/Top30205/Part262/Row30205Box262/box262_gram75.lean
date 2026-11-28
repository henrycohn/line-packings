module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part262.Row30205Box262.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part262.Row30205Box262.Bounds

/-! # Gram and frame checks on coherence interval 262
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box262_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box262_gram74_left.bind (run signs 5 0x635232b6b296926565b3))).map Grid.toRows)
private def box262_gram75_run0 : Option (Grid 12) := box262_gram75_run0Rows.map Grid.ofRows
private theorem box262_gram75_run0_eq : (box262_gram74_left.bind (run signs 5 0x635232b6b296926565b3)) = box262_gram75_run0 := by decide +kernel

private theorem box262_gram75_run : box262_gram74_left.bind (run signs 5 0x635232b6b296926565b3) = box262_gram75_run0 :=
  box262_gram75_run0_eq

def box262_gram75 : Tree 12 := .close 5 0x635232b6b296926565b3
theorem box262_gram75_checked : box262_gram75.checkToFrom signs ((TwelveFrame.finish placements) bounds262) box262_gram74_left = true :=
  Tree.checkToFrom_close_eq box262_gram75_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
