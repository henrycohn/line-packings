module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box15.Bounds

/-! # Gram checks for row 29424 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram47_left.bind (run row29424Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29424_15_gram48_run0 : Option (Grid 12) := box29424_15_gram48_run0Rows.map Grid.ofRows
private theorem box29424_15_gram48_run0_eq : (box29424_15_gram47_left.bind (run row29424Orientation.signs 1 0x4120)) = box29424_15_gram48_run0 := by decide +kernel

private theorem box29424_15_gram48_run : box29424_15_gram47_left.bind (run row29424Orientation.signs 1 0x4120) = box29424_15_gram48_run0 :=
  box29424_15_gram48_run0_eq

def box29424_15_gram48 : Tree 12 := .close 1 0x4120
theorem box29424_15_gram48_checked : box29424_15_gram48.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram47_left = true :=
  Tree.checkToFrom_close_eq box29424_15_gram48_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
