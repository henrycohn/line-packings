module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part293.Row30205Box293.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part293.Row30205Box293.Bounds

/-! # Gram and frame checks on coherence interval 293
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box293_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box293_gram61_right.bind (run signs 24 0x1042405121b054b942b995b692b6b496b2866485b265b16565b361b38653b4536453615395436582b091543182303120))).map Grid.toRows)
private def box293_gram69_run0 : Option (Grid 12) := box293_gram69_run0Rows.map Grid.ofRows
private theorem box293_gram69_run0_eq : (box293_gram61_right.bind (run signs 24 0x1042405121b054b942b995b692b6b496b2866485b265b16565b361b38653b4536453615395436582b091543182303120)) = box293_gram69_run0 := by decide +kernel

private theorem box293_gram69_run : box293_gram61_right.bind (run signs 24 0x1042405121b054b942b995b692b6b496b2866485b265b16565b361b38653b4536453615395436582b091543182303120) = box293_gram69_run0 :=
  box293_gram69_run0_eq

def box293_gram69 : Tree 12 := .close 24 0x1042405121b054b942b995b692b6b496b2866485b265b16565b361b38653b4536453615395436582b091543182303120
theorem box293_gram69_checked : box293_gram69.checkToFrom signs ((TwelveFrame.finish placements) bounds293) box293_gram61_right = true :=
  Tree.checkToFrom_close_eq box293_gram69_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
