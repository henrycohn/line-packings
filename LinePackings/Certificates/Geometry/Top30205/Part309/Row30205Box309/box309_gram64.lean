module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part309.Row30205Box309.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part309.Row30205Box309.Bounds

/-! # Gram and frame checks on coherence interval 309
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box309_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box309_gram60_right.bind (run signs 5 0x635232b6b296926565b3))).map Grid.toRows)
private def box309_gram64_run0 : Option (Grid 12) := box309_gram64_run0Rows.map Grid.ofRows
private theorem box309_gram64_run0_eq : (box309_gram60_right.bind (run signs 5 0x635232b6b296926565b3)) = box309_gram64_run0 := by decide +kernel

private theorem box309_gram64_run : box309_gram60_right.bind (run signs 5 0x635232b6b296926565b3) = box309_gram64_run0 :=
  box309_gram64_run0_eq

def box309_gram64 : Tree 12 := .close 5 0x635232b6b296926565b3
theorem box309_gram64_checked : box309_gram64.checkToFrom signs ((TwelveFrame.finish placements) bounds309) box309_gram60_right = true :=
  Tree.checkToFrom_close_eq box309_gram64_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
