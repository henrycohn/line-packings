module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part250.Row30205Box250.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part250.Row30205Box250.Bounds

/-! # Gram and frame checks on coherence interval 250
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box250_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram50_right.bind (run signs 32 0x745374a254625431312042b921b943b853b7649753b692b632b6b296a296a986a976927676b572b5b365b2653265b16521659184987487b365b361b3b473b6538653b453b153815354313190))).map Grid.toRows)
private def box250_gram84_run0 : Option (Grid 12) := box250_gram84_run0Rows.map Grid.ofRows
private theorem box250_gram84_run0_eq : (box250_gram50_right.bind (run signs 32 0x745374a254625431312042b921b943b853b7649753b692b632b6b296a296a986a976927676b572b5b365b2653265b16521659184987487b365b361b3b473b6538653b453b153815354313190)) = box250_gram84_run0 := by decide +kernel

private def box250_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram84_run0.bind (run signs 6 0x745374a254625431312042b9))).map Grid.toRows)
private def box250_gram84_run32 : Option (Grid 12) := box250_gram84_run32Rows.map Grid.ofRows
private theorem box250_gram84_run32_eq : (box250_gram84_run0.bind (run signs 6 0x745374a254625431312042b9)) = box250_gram84_run32 := by decide +kernel

private theorem box250_gram84_run : box250_gram50_right.bind (run signs 38 0x745374a254625431312042b921b943b853b7649753b692b632b6b296a296a986a976927676b572b5b365b2653265b16521659184987487b365b361b3b473b6538653b453b153815354313190) = box250_gram84_run32 :=
  run_from_eq signs 32 6 0x745374a254625431312042b921b943b853b7649753b692b632b6b296a296a986a976927676b572b5b365b2653265b16521659184987487b365b361b3b473b6538653b453b153815354313190 box250_gram84_run0_eq (box250_gram84_run32_eq)

def box250_gram84 : Tree 12 := .close 38 0x745374a254625431312042b921b943b853b7649753b692b632b6b296a296a986a976927676b572b5b365b2653265b16521659184987487b365b361b3b473b6538653b453b153815354313190
theorem box250_gram84_checked : box250_gram84.checkToFrom signs ((TwelveFrame.finish placements) bounds250) box250_gram50_right = true :=
  Tree.checkToFrom_close_eq box250_gram84_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
