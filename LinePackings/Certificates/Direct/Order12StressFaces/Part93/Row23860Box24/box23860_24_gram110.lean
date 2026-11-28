module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box24.Bounds

/-! # Gram checks for row 23860 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_24_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram109_left.bind (run row23860Orientation.signs 25 0x2051502121502130321021b5b2615021b160215021306120321021536052b051502121506540213053203210502154602150))).map Grid.toRows)
private def box23860_24_gram110_run0 : Option (Grid 12) := box23860_24_gram110_run0Rows.map Grid.ofRows
private theorem box23860_24_gram110_run0_eq : (box23860_24_gram109_left.bind (run row23860Orientation.signs 25 0x2051502121502130321021b5b2615021b160215021306120321021536052b051502121506540213053203210502154602150)) = box23860_24_gram110_run0 := by decide +kernel

private theorem box23860_24_gram110_run : box23860_24_gram109_left.bind (run row23860Orientation.signs 25 0x2051502121502130321021b5b2615021b160215021306120321021536052b051502121506540213053203210502154602150) = box23860_24_gram110_run0 :=
  box23860_24_gram110_run0_eq

def box23860_24_gram110 : Tree 12 := .close 25 0x2051502121502130321021b5b2615021b160215021306120321021536052b051502121506540213053203210502154602150
theorem box23860_24_gram110_checked : box23860_24_gram110.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram109_left = true :=
  Tree.checkToFrom_close_eq box23860_24_gram110_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
