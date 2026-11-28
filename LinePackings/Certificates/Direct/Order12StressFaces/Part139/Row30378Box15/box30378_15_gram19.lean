module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box15.Bounds

/-! # Gram checks for row 30378 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30378_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_15_gram11_right.bind (run row30378Orientation.signs 20 0x652065ba65a960a9a5b890b850b8b098a9b798b7a6b796b7ba97b0768093708370636082a0b1a1b0))).map Grid.toRows)
private def box30378_15_gram19_run0 : Option (Grid 12) := box30378_15_gram19_run0Rows.map Grid.ofRows
private theorem box30378_15_gram19_run0_eq : (box30378_15_gram11_right.bind (run row30378Orientation.signs 20 0x652065ba65a960a9a5b890b850b8b098a9b798b7a6b796b7ba97b0768093708370636082a0b1a1b0)) = box30378_15_gram19_run0 := by decide +kernel

private theorem box30378_15_gram19_run : box30378_15_gram11_right.bind (run row30378Orientation.signs 20 0x652065ba65a960a9a5b890b850b8b098a9b798b7a6b796b7ba97b0768093708370636082a0b1a1b0) = box30378_15_gram19_run0 :=
  box30378_15_gram19_run0_eq

def box30378_15_gram19 : Tree 12 := .close 20 0x652065ba65a960a9a5b890b850b8b098a9b798b7a6b796b7ba97b0768093708370636082a0b1a1b0
theorem box30378_15_gram19_checked : box30378_15_gram19.checkToFrom row30378Orientation.signs (fun _ => false) box30378_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box30378_15_gram19_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
