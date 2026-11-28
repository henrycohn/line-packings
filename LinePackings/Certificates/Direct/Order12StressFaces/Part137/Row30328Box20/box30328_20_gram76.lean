module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

/-! # Gram checks for row 30328 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_20_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram75_left.bind (run row30328Orientation.signs 9 0x215050212150502121505021215050212150))).map Grid.toRows)
private def box30328_20_gram76_run0 : Option (Grid 12) := box30328_20_gram76_run0Rows.map Grid.ofRows
private theorem box30328_20_gram76_run0_eq : (box30328_20_gram75_left.bind (run row30328Orientation.signs 9 0x215050212150502121505021215050212150)) = box30328_20_gram76_run0 := by decide +kernel

private theorem box30328_20_gram76_run : box30328_20_gram75_left.bind (run row30328Orientation.signs 9 0x215050212150502121505021215050212150) = box30328_20_gram76_run0 :=
  box30328_20_gram76_run0_eq

def box30328_20_gram76 : Tree 12 := .close 9 0x215050212150502121505021215050212150
theorem box30328_20_gram76_checked : box30328_20_gram76.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram75_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram76_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
