module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part251.Row30205Box251.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part251.Row30205Box251.Bounds

/-! # Gram and frame checks on coherence interval 251
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box251_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram54_right.bind (run signs 32 0x745374a2546243525431312042b921b943b853b7649753b692b632b6b296a296a986a286a976a876927676b572b5b365b26582653265b16521659184987487b365b361b3b473b6538653b453b153815354313190))).map Grid.toRows)
private def box251_gram88_run0 : Option (Grid 12) := box251_gram88_run0Rows.map Grid.ofRows
private theorem box251_gram88_run0_eq : (box251_gram54_right.bind (run signs 32 0x745374a2546243525431312042b921b943b853b7649753b692b632b6b296a296a986a286a976a876927676b572b5b365b26582653265b16521659184987487b365b361b3b473b6538653b453b153815354313190)) = box251_gram88_run0 := by decide +kernel

private def box251_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram88_run0.bind (run signs 10 0x745374a2546243525431312042b921b943b853b7))).map Grid.toRows)
private def box251_gram88_run32 : Option (Grid 12) := box251_gram88_run32Rows.map Grid.ofRows
private theorem box251_gram88_run32_eq : (box251_gram88_run0.bind (run signs 10 0x745374a2546243525431312042b921b943b853b7)) = box251_gram88_run32 := by decide +kernel

private theorem box251_gram88_run : box251_gram54_right.bind (run signs 42 0x745374a2546243525431312042b921b943b853b7649753b692b632b6b296a296a986a286a976a876927676b572b5b365b26582653265b16521659184987487b365b361b3b473b6538653b453b153815354313190) = box251_gram88_run32 :=
  run_from_eq signs 32 10 0x745374a2546243525431312042b921b943b853b7649753b692b632b6b296a296a986a286a976a876927676b572b5b365b26582653265b16521659184987487b365b361b3b473b6538653b453b153815354313190 box251_gram88_run0_eq (box251_gram88_run32_eq)

def box251_gram88 : Tree 12 := .close 42 0x745374a2546243525431312042b921b943b853b7649753b692b632b6b296a296a986a286a976a876927676b572b5b365b26582653265b16521659184987487b365b361b3b473b6538653b453b153815354313190
theorem box251_gram88_checked : box251_gram88.checkToFrom signs ((TwelveFrame.finish placements) bounds251) box251_gram54_right = true :=
  Tree.checkToFrom_close_eq box251_gram88_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
