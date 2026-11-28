module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box07.Bounds

/-! # Gram checks for row 21109 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21109_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_7_gram0_left.bind (run row21109Orientation.signs 17 0xb970b73070b9b097b096b093964090b7b087b0838043b37590547054845354707540))).map Grid.toRows)
private def box21109_7_gram1_run0 : Option (Grid 12) := box21109_7_gram1_run0Rows.map Grid.ofRows
private theorem box21109_7_gram1_run0_eq : (box21109_7_gram0_left.bind (run row21109Orientation.signs 17 0xb970b73070b9b097b096b093964090b7b087b0838043b37590547054845354707540)) = box21109_7_gram1_run0 := by decide +kernel

private theorem box21109_7_gram1_run : box21109_7_gram0_left.bind (run row21109Orientation.signs 17 0xb970b73070b9b097b096b093964090b7b087b0838043b37590547054845354707540) = box21109_7_gram1_run0 :=
  box21109_7_gram1_run0_eq

def box21109_7_gram1 : Tree 12 := .close 17 0xb970b73070b9b097b096b093964090b7b087b0838043b37590547054845354707540
theorem box21109_7_gram1_checked : box21109_7_gram1.checkToFrom row21109Orientation.signs (fun _ => false) box21109_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box21109_7_gram1_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
