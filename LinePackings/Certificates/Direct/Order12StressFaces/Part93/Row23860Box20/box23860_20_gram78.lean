module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box20.Bounds

/-! # Gram checks for row 23860 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_20_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram77_left.bind (run row23860Orientation.signs 30 0xb532b261b351b25132515321b1602150213053206120321021b5b052b261b25150212150213061203210605250212150654021303210502154602150))).map Grid.toRows)
private def box23860_20_gram78_run0 : Option (Grid 12) := box23860_20_gram78_run0Rows.map Grid.ofRows
private theorem box23860_20_gram78_run0_eq : (box23860_20_gram77_left.bind (run row23860Orientation.signs 30 0xb532b261b351b25132515321b1602150213053206120321021b5b052b261b25150212150213061203210605250212150654021303210502154602150)) = box23860_20_gram78_run0 := by decide +kernel

private theorem box23860_20_gram78_run : box23860_20_gram77_left.bind (run row23860Orientation.signs 30 0xb532b261b351b25132515321b1602150213053206120321021b5b052b261b25150212150213061203210605250212150654021303210502154602150) = box23860_20_gram78_run0 :=
  box23860_20_gram78_run0_eq

def box23860_20_gram78 : Tree 12 := .close 30 0xb532b261b351b25132515321b1602150213053206120321021b5b052b261b25150212150213061203210605250212150654021303210502154602150
theorem box23860_20_gram78_checked : box23860_20_gram78.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram77_left = true :=
  Tree.checkToFrom_close_eq box23860_20_gram78_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
