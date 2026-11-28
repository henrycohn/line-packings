module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part279.Row30205Box279.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part279.Row30205Box279.Bounds

/-! # Gram and frame checks on coherence interval 279
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box279_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box279_gram18_left.bind (run signs 16 0x715272b021b0b296b09672b5b175708370637653715365829052319082303120))).map Grid.toRows)
private def box279_gram19_run0 : Option (Grid 12) := box279_gram19_run0Rows.map Grid.ofRows
private theorem box279_gram19_run0_eq : (box279_gram18_left.bind (run signs 16 0x715272b021b0b296b09672b5b175708370637653715365829052319082303120)) = box279_gram19_run0 := by decide +kernel

private theorem box279_gram19_run : box279_gram18_left.bind (run signs 16 0x715272b021b0b296b09672b5b175708370637653715365829052319082303120) = box279_gram19_run0 :=
  box279_gram19_run0_eq

def box279_gram19 : Tree 12 := .close 16 0x715272b021b0b296b09672b5b175708370637653715365829052319082303120
theorem box279_gram19_checked : box279_gram19.checkToFrom signs ((TwelveFrame.finish placements) bounds279) box279_gram18_left = true :=
  Tree.checkToFrom_close_eq box279_gram19_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
