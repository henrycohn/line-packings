module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box13.Bounds

/-! # Gram checks for row 23830 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram109_left.bind (run row23830Orientation.signs 18 0x502121502130321021533251532150212150213053203210215350212130532032102150))).map Grid.toRows)
private def box23830_13_gram110_run0 : Option (Grid 12) := box23830_13_gram110_run0Rows.map Grid.ofRows
private theorem box23830_13_gram110_run0_eq : (box23830_13_gram109_left.bind (run row23830Orientation.signs 18 0x502121502130321021533251532150212150213053203210215350212130532032102150)) = box23830_13_gram110_run0 := by decide +kernel

private theorem box23830_13_gram110_run : box23830_13_gram109_left.bind (run row23830Orientation.signs 18 0x502121502130321021533251532150212150213053203210215350212130532032102150) = box23830_13_gram110_run0 :=
  box23830_13_gram110_run0_eq

def box23830_13_gram110 : Tree 12 := .close 18 0x502121502130321021533251532150212150213053203210215350212130532032102150
theorem box23830_13_gram110_checked : box23830_13_gram110.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram109_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram110_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
