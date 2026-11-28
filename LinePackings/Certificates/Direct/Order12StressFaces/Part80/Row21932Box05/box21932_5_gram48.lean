module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box05.Bounds

/-! # Gram checks for row 21932 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram14_right.bind (run row21932Orientation.signs 3 0x764242767642))).map Grid.toRows)
private def box21932_5_gram48_run0 : Option (Grid 12) := box21932_5_gram48_run0Rows.map Grid.ofRows
private theorem box21932_5_gram48_run0_eq : (box21932_5_gram14_right.bind (run row21932Orientation.signs 3 0x764242767642)) = box21932_5_gram48_run0 := by decide +kernel

private theorem box21932_5_gram48_run : box21932_5_gram14_right.bind (run row21932Orientation.signs 3 0x764242767642) = box21932_5_gram48_run0 :=
  box21932_5_gram48_run0_eq

def box21932_5_gram48 : Tree 12 := .close 3 0x764242767642
theorem box21932_5_gram48_checked : box21932_5_gram48.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box21932_5_gram48_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
