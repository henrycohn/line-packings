module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box14.Bounds

/-! # Gram checks for row 12898 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12898_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram0_right.bind (run row12898Orientation.signs 13 0xb196b683b18391836183b673816363a761a793b6b376b6736173))).map Grid.toRows)
private def box12898_14_gram114_run0 : Option (Grid 12) := box12898_14_gram114_run0Rows.map Grid.ofRows
private theorem box12898_14_gram114_run0_eq : (box12898_14_gram0_right.bind (run row12898Orientation.signs 13 0xb196b683b18391836183b673816363a761a793b6b376b6736173)) = box12898_14_gram114_run0 := by decide +kernel

private theorem box12898_14_gram114_run : box12898_14_gram0_right.bind (run row12898Orientation.signs 13 0xb196b683b18391836183b673816363a761a793b6b376b6736173) = box12898_14_gram114_run0 :=
  box12898_14_gram114_run0_eq

def box12898_14_gram114 : Tree 12 := .close 13 0xb196b683b18391836183b673816363a761a793b6b376b6736173
theorem box12898_14_gram114_checked : box12898_14_gram114.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram0_right = true :=
  Tree.checkToFrom_close_eq box12898_14_gram114_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
