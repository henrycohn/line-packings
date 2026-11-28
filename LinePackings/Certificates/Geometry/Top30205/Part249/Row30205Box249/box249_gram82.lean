module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part249.Row30205Box249.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part249.Row30205Box249.Bounds

/-! # Gram and frame checks on coherence interval 249
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box249_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram48_right.bind (run signs 32 0x745374a2546243525431312042b921b943b853b7649753b692b632b6b296a296a986a976927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453b153815354313190))).map Grid.toRows)
private def box249_gram82_run0 : Option (Grid 12) := box249_gram82_run0Rows.map Grid.ofRows
private theorem box249_gram82_run0_eq : (box249_gram48_right.bind (run signs 32 0x745374a2546243525431312042b921b943b853b7649753b692b632b6b296a296a986a976927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453b153815354313190)) = box249_gram82_run0 := by decide +kernel

private def box249_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram82_run0.bind (run signs 6 0x745374a25462435254313120))).map Grid.toRows)
private def box249_gram82_run32 : Option (Grid 12) := box249_gram82_run32Rows.map Grid.ofRows
private theorem box249_gram82_run32_eq : (box249_gram82_run0.bind (run signs 6 0x745374a25462435254313120)) = box249_gram82_run32 := by decide +kernel

private theorem box249_gram82_run : box249_gram48_right.bind (run signs 38 0x745374a2546243525431312042b921b943b853b7649753b692b632b6b296a296a986a976927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453b153815354313190) = box249_gram82_run32 :=
  run_from_eq signs 32 6 0x745374a2546243525431312042b921b943b853b7649753b692b632b6b296a296a986a976927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453b153815354313190 box249_gram82_run0_eq (box249_gram82_run32_eq)

def box249_gram82 : Tree 12 := .close 38 0x745374a2546243525431312042b921b943b853b7649753b692b632b6b296a296a986a976927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453b153815354313190
theorem box249_gram82_checked : box249_gram82.checkToFrom signs ((TwelveFrame.finish placements) bounds249) box249_gram48_right = true :=
  Tree.checkToFrom_close_eq box249_gram82_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
