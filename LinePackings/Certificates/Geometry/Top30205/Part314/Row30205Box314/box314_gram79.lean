module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part314.Row30205Box314.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part314.Row30205Box314.Bounds

/-! # Gram and frame checks on coherence interval 314
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box314_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box314_gram75_right.bind (run signs 5 0x635232b6b296926565b3))).map Grid.toRows)
private def box314_gram79_run0 : Option (Grid 12) := box314_gram79_run0Rows.map Grid.ofRows
private theorem box314_gram79_run0_eq : (box314_gram75_right.bind (run signs 5 0x635232b6b296926565b3)) = box314_gram79_run0 := by decide +kernel

private theorem box314_gram79_run : box314_gram75_right.bind (run signs 5 0x635232b6b296926565b3) = box314_gram79_run0 :=
  box314_gram79_run0_eq

def box314_gram79 : Tree 12 := .close 5 0x635232b6b296926565b3
theorem box314_gram79_checked : box314_gram79.checkToFrom signs ((TwelveFrame.finish placements) bounds314) box314_gram75_right = true :=
  Tree.checkToFrom_close_eq box314_gram79_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
