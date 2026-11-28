module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box19.Bounds

/-! # Gram checks for row 23860 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_19_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram67_left.bind (run row23860Orientation.signs 32 0xb532b261b351b25132515321b1602150213053206120321021b5b052b261b2515021b16021502130612032106052b05150212150654021303210502154602150))).map Grid.toRows)
private def box23860_19_gram68_run0 : Option (Grid 12) := box23860_19_gram68_run0Rows.map Grid.ofRows
private theorem box23860_19_gram68_run0_eq : (box23860_19_gram67_left.bind (run row23860Orientation.signs 32 0xb532b261b351b25132515321b1602150213053206120321021b5b052b261b2515021b16021502130612032106052b05150212150654021303210502154602150)) = box23860_19_gram68_run0 := by decide +kernel

private theorem box23860_19_gram68_run : box23860_19_gram67_left.bind (run row23860Orientation.signs 32 0xb532b261b351b25132515321b1602150213053206120321021b5b052b261b2515021b16021502130612032106052b05150212150654021303210502154602150) = box23860_19_gram68_run0 :=
  box23860_19_gram68_run0_eq

def box23860_19_gram68 : Tree 12 := .close 32 0xb532b261b351b25132515321b1602150213053206120321021b5b052b261b2515021b16021502130612032106052b05150212150654021303210502154602150
theorem box23860_19_gram68_checked : box23860_19_gram68.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram67_left = true :=
  Tree.checkToFrom_close_eq box23860_19_gram68_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
