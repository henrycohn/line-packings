module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part244.Row30205Box244.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part244.Row30205Box244.Bounds

/-! # Gram and frame checks on coherence interval 244
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box244_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram40_right.bind (run signs 32 0x745374a2546243525431312042b921b943b853b7649753b632b6b296a296a986a976927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453b153815354313190))).map Grid.toRows)
private def box244_gram70_run0 : Option (Grid 12) := box244_gram70_run0Rows.map Grid.ofRows
private theorem box244_gram70_run0_eq : (box244_gram40_right.bind (run signs 32 0x745374a2546243525431312042b921b943b853b7649753b632b6b296a296a986a976927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453b153815354313190)) = box244_gram70_run0 := by decide +kernel

private def box244_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram70_run0.bind (run signs 5 0x745374a2546243525431))).map Grid.toRows)
private def box244_gram70_run32 : Option (Grid 12) := box244_gram70_run32Rows.map Grid.ofRows
private theorem box244_gram70_run32_eq : (box244_gram70_run0.bind (run signs 5 0x745374a2546243525431)) = box244_gram70_run32 := by decide +kernel

private theorem box244_gram70_run : box244_gram40_right.bind (run signs 37 0x745374a2546243525431312042b921b943b853b7649753b632b6b296a296a986a976927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453b153815354313190) = box244_gram70_run32 :=
  run_from_eq signs 32 5 0x745374a2546243525431312042b921b943b853b7649753b632b6b296a296a986a976927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453b153815354313190 box244_gram70_run0_eq (box244_gram70_run32_eq)

def box244_gram70 : Tree 12 := .close 37 0x745374a2546243525431312042b921b943b853b7649753b632b6b296a296a986a976927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453b153815354313190
theorem box244_gram70_checked : box244_gram70.checkToFrom signs ((TwelveFrame.finish placements) bounds244) box244_gram40_right = true :=
  Tree.checkToFrom_close_eq box244_gram70_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
