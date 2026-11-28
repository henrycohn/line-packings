module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part307.Row30205Box307.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part307.Row30205Box307.Bounds

/-! # Gram and frame checks on coherence interval 307
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box307_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box307_gram60_right.bind (run signs 17 0x645265315431312061ba42b921b943b853b792b632b631b66485b265b16565b361b3))).map Grid.toRows)
private def box307_gram64_run0 : Option (Grid 12) := box307_gram64_run0Rows.map Grid.ofRows
private theorem box307_gram64_run0_eq : (box307_gram60_right.bind (run signs 17 0x645265315431312061ba42b921b943b853b792b632b631b66485b265b16565b361b3)) = box307_gram64_run0 := by decide +kernel

private theorem box307_gram64_run : box307_gram60_right.bind (run signs 17 0x645265315431312061ba42b921b943b853b792b632b631b66485b265b16565b361b3) = box307_gram64_run0 :=
  box307_gram64_run0_eq

def box307_gram64 : Tree 12 := .close 17 0x645265315431312061ba42b921b943b853b792b632b631b66485b265b16565b361b3
theorem box307_gram64_checked : box307_gram64.checkToFrom signs ((TwelveFrame.finish placements) bounds307) box307_gram60_right = true :=
  Tree.checkToFrom_close_eq box307_gram64_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
