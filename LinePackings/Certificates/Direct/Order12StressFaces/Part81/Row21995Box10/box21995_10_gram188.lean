module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds

/-! # Gram checks for row 21995 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_10_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram187_left.bind (run row21995Orientation.signs 20 0x31202153325153212150213053203210502121502130321021535021215021305320321050212150))).map Grid.toRows)
private def box21995_10_gram188_run0 : Option (Grid 12) := box21995_10_gram188_run0Rows.map Grid.ofRows
private theorem box21995_10_gram188_run0_eq : (box21995_10_gram187_left.bind (run row21995Orientation.signs 20 0x31202153325153212150213053203210502121502130321021535021215021305320321050212150)) = box21995_10_gram188_run0 := by decide +kernel

private theorem box21995_10_gram188_run : box21995_10_gram187_left.bind (run row21995Orientation.signs 20 0x31202153325153212150213053203210502121502130321021535021215021305320321050212150) = box21995_10_gram188_run0 :=
  box21995_10_gram188_run0_eq

def box21995_10_gram188 : Tree 12 := .close 20 0x31202153325153212150213053203210502121502130321021535021215021305320321050212150
theorem box21995_10_gram188_checked : box21995_10_gram188.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram187_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram188_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
