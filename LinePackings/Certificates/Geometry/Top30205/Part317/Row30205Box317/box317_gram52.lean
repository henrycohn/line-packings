module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part317.Row30205Box317.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part317.Row30205Box317.Bounds

/-! # Gram and frame checks on coherence interval 317
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box317_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box317_gram51_left.bind (run signs 20 0x7063765370b260b26582821085b682b681b621b6b296b28672b5b17565b361b37153658282303120))).map Grid.toRows)
private def box317_gram52_run0 : Option (Grid 12) := box317_gram52_run0Rows.map Grid.ofRows
private theorem box317_gram52_run0_eq : (box317_gram51_left.bind (run signs 20 0x7063765370b260b26582821085b682b681b621b6b296b28672b5b17565b361b37153658282303120)) = box317_gram52_run0 := by decide +kernel

private theorem box317_gram52_run : box317_gram51_left.bind (run signs 20 0x7063765370b260b26582821085b682b681b621b6b296b28672b5b17565b361b37153658282303120) = box317_gram52_run0 :=
  box317_gram52_run0_eq

def box317_gram52 : Tree 12 := .close 20 0x7063765370b260b26582821085b682b681b621b6b296b28672b5b17565b361b37153658282303120
theorem box317_gram52_checked : box317_gram52.checkToFrom signs ((TwelveFrame.finish placements) bounds317) box317_gram51_left = true :=
  Tree.checkToFrom_close_eq box317_gram52_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
