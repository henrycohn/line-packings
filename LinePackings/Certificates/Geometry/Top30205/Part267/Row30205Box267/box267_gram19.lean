module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part267.Row30205Box267.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part267.Row30205Box267.Bounds

/-! # Gram and frame checks on coherence interval 267
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box267_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box267_gram18_left.bind (run signs 19 0x715272b021b021b6b296b096b28672b5b17561b3706376537153658290523190b27082303120))).map Grid.toRows)
private def box267_gram19_run0 : Option (Grid 12) := box267_gram19_run0Rows.map Grid.ofRows
private theorem box267_gram19_run0_eq : (box267_gram18_left.bind (run signs 19 0x715272b021b021b6b296b096b28672b5b17561b3706376537153658290523190b27082303120)) = box267_gram19_run0 := by decide +kernel

private theorem box267_gram19_run : box267_gram18_left.bind (run signs 19 0x715272b021b021b6b296b096b28672b5b17561b3706376537153658290523190b27082303120) = box267_gram19_run0 :=
  box267_gram19_run0_eq

def box267_gram19 : Tree 12 := .close 19 0x715272b021b021b6b296b096b28672b5b17561b3706376537153658290523190b27082303120
theorem box267_gram19_checked : box267_gram19.checkToFrom signs ((TwelveFrame.finish placements) bounds267) box267_gram18_left = true :=
  Tree.checkToFrom_close_eq box267_gram19_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
