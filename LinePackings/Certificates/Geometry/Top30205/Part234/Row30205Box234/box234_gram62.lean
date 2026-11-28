module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part234.Row30205Box234.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part234.Row30205Box234.Bounds

/-! # Gram and frame checks on coherence interval 234
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box234_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box234_gram34_right.bind (run signs 32 0x745374a2546243525431312042b921b943b853b7649753b632b6b296a296a986a976927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453b153815354313190))).map Grid.toRows)
private def box234_gram62_run0 : Option (Grid 12) := box234_gram62_run0Rows.map Grid.ofRows
private theorem box234_gram62_run0_eq : (box234_gram34_right.bind (run signs 32 0x745374a2546243525431312042b921b943b853b7649753b632b6b296a296a986a976927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453b153815354313190)) = box234_gram62_run0 := by decide +kernel

private def box234_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box234_gram62_run0.bind (run signs 5 0x745374a2546243525431))).map Grid.toRows)
private def box234_gram62_run32 : Option (Grid 12) := box234_gram62_run32Rows.map Grid.ofRows
private theorem box234_gram62_run32_eq : (box234_gram62_run0.bind (run signs 5 0x745374a2546243525431)) = box234_gram62_run32 := by decide +kernel

private theorem box234_gram62_run : box234_gram34_right.bind (run signs 37 0x745374a2546243525431312042b921b943b853b7649753b632b6b296a296a986a976927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453b153815354313190) = box234_gram62_run32 :=
  run_from_eq signs 32 5 0x745374a2546243525431312042b921b943b853b7649753b632b6b296a296a986a976927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453b153815354313190 box234_gram62_run0_eq (box234_gram62_run32_eq)

def box234_gram62 : Tree 12 := .close 37 0x745374a2546243525431312042b921b943b853b7649753b632b6b296a296a986a976927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453b153815354313190
theorem box234_gram62_checked : box234_gram62.checkToFrom signs ((TwelveFrame.finish placements) bounds234) box234_gram34_right = true :=
  Tree.checkToFrom_close_eq box234_gram62_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
