module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box10.Bounds

/-! # Gram checks for row 21997 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21997_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram3_left.bind (run row21997Orientation.signs 14 0xb152b251b2312130321021b5b2312130321021b5b25353b121303210))).map Grid.toRows)
private def box21997_10_gram4_run0 : Option (Grid 12) := box21997_10_gram4_run0Rows.map Grid.ofRows
private theorem box21997_10_gram4_run0_eq : (box21997_10_gram3_left.bind (run row21997Orientation.signs 14 0xb152b251b2312130321021b5b2312130321021b5b25353b121303210)) = box21997_10_gram4_run0 := by decide +kernel

private theorem box21997_10_gram4_run : box21997_10_gram3_left.bind (run row21997Orientation.signs 14 0xb152b251b2312130321021b5b2312130321021b5b25353b121303210) = box21997_10_gram4_run0 :=
  box21997_10_gram4_run0_eq

def box21997_10_gram4 : Tree 12 := .close 14 0xb152b251b2312130321021b5b2312130321021b5b25353b121303210
theorem box21997_10_gram4_checked : box21997_10_gram4.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box21997_10_gram4_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
