module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box10.Bounds

/-! # Gram checks for row 21891 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram10_right.bind (run row21891Orientation.signs 2 0x42767642))).map Grid.toRows)
private def box21891_10_gram48_run0 : Option (Grid 12) := box21891_10_gram48_run0Rows.map Grid.ofRows
private theorem box21891_10_gram48_run0_eq : (box21891_10_gram10_right.bind (run row21891Orientation.signs 2 0x42767642)) = box21891_10_gram48_run0 := by decide +kernel

private theorem box21891_10_gram48_run : box21891_10_gram10_right.bind (run row21891Orientation.signs 2 0x42767642) = box21891_10_gram48_run0 :=
  box21891_10_gram48_run0_eq

def box21891_10_gram48 : Tree 12 := .close 2 0x42767642
theorem box21891_10_gram48_checked : box21891_10_gram48.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box21891_10_gram48_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
