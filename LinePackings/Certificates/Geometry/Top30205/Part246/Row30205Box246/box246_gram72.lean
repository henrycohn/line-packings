module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part246.Row30205Box246.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part246.Row30205Box246.Bounds

/-! # Gram and frame checks on coherence interval 246
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box246_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram42_right.bind (run signs 32 0x745374a2546243525431312042b921b943b853b7649753b632b6b296a296a986a976927676b572b5b365b2653265b16521659184987487b365b361b37493b473b6538653b453b153815354313190))).map Grid.toRows)
private def box246_gram72_run0 : Option (Grid 12) := box246_gram72_run0Rows.map Grid.ofRows
private theorem box246_gram72_run0_eq : (box246_gram42_right.bind (run signs 32 0x745374a2546243525431312042b921b943b853b7649753b632b6b296a296a986a976927676b572b5b365b2653265b16521659184987487b365b361b37493b473b6538653b453b153815354313190)) = box246_gram72_run0 := by decide +kernel

private def box246_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram72_run0.bind (run signs 7 0x745374a2546243525431312042b9))).map Grid.toRows)
private def box246_gram72_run32 : Option (Grid 12) := box246_gram72_run32Rows.map Grid.ofRows
private theorem box246_gram72_run32_eq : (box246_gram72_run0.bind (run signs 7 0x745374a2546243525431312042b9)) = box246_gram72_run32 := by decide +kernel

private theorem box246_gram72_run : box246_gram42_right.bind (run signs 39 0x745374a2546243525431312042b921b943b853b7649753b632b6b296a296a986a976927676b572b5b365b2653265b16521659184987487b365b361b37493b473b6538653b453b153815354313190) = box246_gram72_run32 :=
  run_from_eq signs 32 7 0x745374a2546243525431312042b921b943b853b7649753b632b6b296a296a986a976927676b572b5b365b2653265b16521659184987487b365b361b37493b473b6538653b453b153815354313190 box246_gram72_run0_eq (box246_gram72_run32_eq)

def box246_gram72 : Tree 12 := .close 39 0x745374a2546243525431312042b921b943b853b7649753b632b6b296a296a986a976927676b572b5b365b2653265b16521659184987487b365b361b37493b473b6538653b453b153815354313190
theorem box246_gram72_checked : box246_gram72.checkToFrom signs ((TwelveFrame.finish placements) bounds246) box246_gram42_right = true :=
  Tree.checkToFrom_close_eq box246_gram72_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
