module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box02.Bounds

/-! # Gram checks for row 21995 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram9_left.bind (run row21995Orientation.signs 27 0x502121502130325150212150213053203210502121502130321050212150213032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box21995_2_gram10_run0 : Option (Grid 12) := box21995_2_gram10_run0Rows.map Grid.ofRows
private theorem box21995_2_gram10_run0_eq : (box21995_2_gram9_left.bind (run row21995Orientation.signs 27 0x502121502130325150212150213053203210502121502130321050212150213032105021215021303210502121502130321050212150)) = box21995_2_gram10_run0 := by decide +kernel

private theorem box21995_2_gram10_run : box21995_2_gram9_left.bind (run row21995Orientation.signs 27 0x502121502130325150212150213053203210502121502130321050212150213032105021215021303210502121502130321050212150) = box21995_2_gram10_run0 :=
  box21995_2_gram10_run0_eq

def box21995_2_gram10 : Tree 12 := .close 27 0x502121502130325150212150213053203210502121502130321050212150213032105021215021303210502121502130321050212150
theorem box21995_2_gram10_checked : box21995_2_gram10.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box21995_2_gram10_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
