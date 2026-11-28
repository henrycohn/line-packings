module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part252.Row30205Box252.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part252.Row30205Box252.Bounds

/-! # Gram and frame checks on coherence interval 252
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box252_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram18_left.bind (run signs 20 0x605360b250b26582857272b0823085b682b632b6b296b096b28672b565b370837063658290528230))).map Grid.toRows)
private def box252_gram19_run0 : Option (Grid 12) := box252_gram19_run0Rows.map Grid.ofRows
private theorem box252_gram19_run0_eq : (box252_gram18_left.bind (run signs 20 0x605360b250b26582857272b0823085b682b632b6b296b096b28672b565b370837063658290528230)) = box252_gram19_run0 := by decide +kernel

private theorem box252_gram19_run : box252_gram18_left.bind (run signs 20 0x605360b250b26582857272b0823085b682b632b6b296b096b28672b565b370837063658290528230) = box252_gram19_run0 :=
  box252_gram19_run0_eq

def box252_gram19 : Tree 12 := .close 20 0x605360b250b26582857272b0823085b682b632b6b296b096b28672b565b370837063658290528230
theorem box252_gram19_checked : box252_gram19.checkToFrom signs ((TwelveFrame.finish placements) bounds252) box252_gram18_left = true :=
  Tree.checkToFrom_close_eq box252_gram19_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
