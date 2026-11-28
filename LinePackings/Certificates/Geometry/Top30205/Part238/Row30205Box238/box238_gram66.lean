module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part238.Row30205Box238.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part238.Row30205Box238.Bounds

/-! # Gram and frame checks on coherence interval 238
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box238_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram38_right.bind (run signs 31 0x745343525431312042b921b943b853b753b632b6b296927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453b153815354313190))).map Grid.toRows)
private def box238_gram66_run0 : Option (Grid 12) := box238_gram66_run0Rows.map Grid.ofRows
private theorem box238_gram66_run0_eq : (box238_gram38_right.bind (run signs 31 0x745343525431312042b921b943b853b753b632b6b296927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453b153815354313190)) = box238_gram66_run0 := by decide +kernel

private theorem box238_gram66_run : box238_gram38_right.bind (run signs 31 0x745343525431312042b921b943b853b753b632b6b296927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453b153815354313190) = box238_gram66_run0 :=
  box238_gram66_run0_eq

def box238_gram66 : Tree 12 := .close 31 0x745343525431312042b921b943b853b753b632b6b296927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453b153815354313190
theorem box238_gram66_checked : box238_gram66.checkToFrom signs ((TwelveFrame.finish placements) bounds238) box238_gram38_right = true :=
  Tree.checkToFrom_close_eq box238_gram66_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
