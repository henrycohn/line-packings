module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part286.Row30205Box286.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part286.Row30205Box286.Bounds

/-! # Gram and frame checks on coherence interval 286
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box286_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box286_gram59_right.bind (run signs 28 0x53415431312054b921b943b895b692b632b6b496b2866485b2653265b165918465b361b38653b45364538153615395436582543182303120))).map Grid.toRows)
private def box286_gram67_run0 : Option (Grid 12) := box286_gram67_run0Rows.map Grid.ofRows
private theorem box286_gram67_run0_eq : (box286_gram59_right.bind (run signs 28 0x53415431312054b921b943b895b692b632b6b496b2866485b2653265b165918465b361b38653b45364538153615395436582543182303120)) = box286_gram67_run0 := by decide +kernel

private theorem box286_gram67_run : box286_gram59_right.bind (run signs 28 0x53415431312054b921b943b895b692b632b6b496b2866485b2653265b165918465b361b38653b45364538153615395436582543182303120) = box286_gram67_run0 :=
  box286_gram67_run0_eq

def box286_gram67 : Tree 12 := .close 28 0x53415431312054b921b943b895b692b632b6b496b2866485b2653265b165918465b361b38653b45364538153615395436582543182303120
theorem box286_gram67_checked : box286_gram67.checkToFrom signs ((TwelveFrame.finish placements) bounds286) box286_gram59_right = true :=
  Tree.checkToFrom_close_eq box286_gram67_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
