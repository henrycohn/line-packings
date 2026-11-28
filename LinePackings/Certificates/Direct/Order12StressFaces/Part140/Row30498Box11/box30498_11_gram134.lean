module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11.Bounds

/-! # Gram checks for row 30498 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_11_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram86_right.bind (run row30498Orientation.signs 5 0x76a2a27676a2a27676a2))).map Grid.toRows)
private def box30498_11_gram134_run0 : Option (Grid 12) := box30498_11_gram134_run0Rows.map Grid.ofRows
private theorem box30498_11_gram134_run0_eq : (box30498_11_gram86_right.bind (run row30498Orientation.signs 5 0x76a2a27676a2a27676a2)) = box30498_11_gram134_run0 := by decide +kernel

private theorem box30498_11_gram134_run : box30498_11_gram86_right.bind (run row30498Orientation.signs 5 0x76a2a27676a2a27676a2) = box30498_11_gram134_run0 :=
  box30498_11_gram134_run0_eq

def box30498_11_gram134 : Tree 12 := .close 5 0x76a2a27676a2a27676a2
theorem box30498_11_gram134_checked : box30498_11_gram134.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram86_right = true :=
  Tree.checkToFrom_close_eq box30498_11_gram134_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
