module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part305.Row30205Box305.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part305.Row30205Box305.Bounds

/-! # Gram and frame checks on coherence interval 305
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box305_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box305_gram114_right.bind (run signs 25 0x651061b9b165918481545493508365826052605154318230312065b961b943b898b695b685b693b632b6b496b28665b39543))).map Grid.toRows)
private def box305_gram118_run0 : Option (Grid 12) := box305_gram118_run0Rows.map Grid.ofRows
private theorem box305_gram118_run0_eq : (box305_gram114_right.bind (run signs 25 0x651061b9b165918481545493508365826052605154318230312065b961b943b898b695b685b693b632b6b496b28665b39543)) = box305_gram118_run0 := by decide +kernel

private theorem box305_gram118_run : box305_gram114_right.bind (run signs 25 0x651061b9b165918481545493508365826052605154318230312065b961b943b898b695b685b693b632b6b496b28665b39543) = box305_gram118_run0 :=
  box305_gram118_run0_eq

def box305_gram118 : Tree 12 := .close 25 0x651061b9b165918481545493508365826052605154318230312065b961b943b898b695b685b693b632b6b496b28665b39543
theorem box305_gram118_checked : box305_gram118.checkToFrom signs ((TwelveFrame.finish placements) bounds305) box305_gram114_right = true :=
  Tree.checkToFrom_close_eq box305_gram118_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
