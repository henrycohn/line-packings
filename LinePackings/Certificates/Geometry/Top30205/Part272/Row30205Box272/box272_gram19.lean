module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part272.Row30205Box272.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part272.Row30205Box272.Bounds

/-! # Gram and frame checks on coherence interval 272
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box272_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box272_gram18_left.bind (run signs 20 0x715272b021b021b6b296b096b28672b5b17561b37083706376537153658290523190b27082303120))).map Grid.toRows)
private def box272_gram19_run0 : Option (Grid 12) := box272_gram19_run0Rows.map Grid.ofRows
private theorem box272_gram19_run0_eq : (box272_gram18_left.bind (run signs 20 0x715272b021b021b6b296b096b28672b5b17561b37083706376537153658290523190b27082303120)) = box272_gram19_run0 := by decide +kernel

private theorem box272_gram19_run : box272_gram18_left.bind (run signs 20 0x715272b021b021b6b296b096b28672b5b17561b37083706376537153658290523190b27082303120) = box272_gram19_run0 :=
  box272_gram19_run0_eq

def box272_gram19 : Tree 12 := .close 20 0x715272b021b021b6b296b096b28672b5b17561b37083706376537153658290523190b27082303120
theorem box272_gram19_checked : box272_gram19.checkToFrom signs ((TwelveFrame.finish placements) bounds272) box272_gram18_left = true :=
  Tree.checkToFrom_close_eq box272_gram19_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
