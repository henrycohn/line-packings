module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box17.Bounds

/-! # Gram checks for row 23860 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_17_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram3_left.bind (run row23860Orientation.signs 24 0x503150212150213053203210215332515321502121502130532032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box23860_17_gram4_run0 : Option (Grid 12) := box23860_17_gram4_run0Rows.map Grid.ofRows
private theorem box23860_17_gram4_run0_eq : (box23860_17_gram3_left.bind (run row23860Orientation.signs 24 0x503150212150213053203210215332515321502121502130532032105021215021303210502121502130321050212150)) = box23860_17_gram4_run0 := by decide +kernel

private theorem box23860_17_gram4_run : box23860_17_gram3_left.bind (run row23860Orientation.signs 24 0x503150212150213053203210215332515321502121502130532032105021215021303210502121502130321050212150) = box23860_17_gram4_run0 :=
  box23860_17_gram4_run0_eq

def box23860_17_gram4 : Tree 12 := .close 24 0x503150212150213053203210215332515321502121502130532032105021215021303210502121502130321050212150
theorem box23860_17_gram4_checked : box23860_17_gram4.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram3_left = true :=
  Tree.checkToFrom_close_eq box23860_17_gram4_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
