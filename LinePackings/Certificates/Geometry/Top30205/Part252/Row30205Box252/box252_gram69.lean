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

private def box252_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram68_left.bind (run signs 32 0x91539143956293b19361312061ba21b943b892b632b631b6b296a196ba86b2659265b165a894918465b361b3b4939873b45395439143658293b1543197b0ba703120))).map Grid.toRows)
private def box252_gram69_run0 : Option (Grid 12) := box252_gram69_run0Rows.map Grid.ofRows
private theorem box252_gram69_run0_eq : (box252_gram68_left.bind (run signs 32 0x91539143956293b19361312061ba21b943b892b632b631b6b296a196ba86b2659265b165a894918465b361b3b4939873b45395439143658293b1543197b0ba703120)) = box252_gram69_run0 := by decide +kernel

private def box252_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram69_run0.bind (run signs 1 0x9153))).map Grid.toRows)
private def box252_gram69_run32 : Option (Grid 12) := box252_gram69_run32Rows.map Grid.ofRows
private theorem box252_gram69_run32_eq : (box252_gram69_run0.bind (run signs 1 0x9153)) = box252_gram69_run32 := by decide +kernel

private theorem box252_gram69_run : box252_gram68_left.bind (run signs 33 0x91539143956293b19361312061ba21b943b892b632b631b6b296a196ba86b2659265b165a894918465b361b3b4939873b45395439143658293b1543197b0ba703120) = box252_gram69_run32 :=
  run_from_eq signs 32 1 0x91539143956293b19361312061ba21b943b892b632b631b6b296a196ba86b2659265b165a894918465b361b3b4939873b45395439143658293b1543197b0ba703120 box252_gram69_run0_eq (box252_gram69_run32_eq)

def box252_gram69 : Tree 12 := .close 33 0x91539143956293b19361312061ba21b943b892b632b631b6b296a196ba86b2659265b165a894918465b361b3b4939873b45395439143658293b1543197b0ba703120
theorem box252_gram69_checked : box252_gram69.checkToFrom signs ((TwelveFrame.finish placements) bounds252) box252_gram68_left = true :=
  Tree.checkToFrom_close_eq box252_gram69_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
