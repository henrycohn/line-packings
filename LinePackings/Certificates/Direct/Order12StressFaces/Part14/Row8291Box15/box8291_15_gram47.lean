module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box15.Bounds

/-! # Gram checks for row 8291 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8291_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram21_right.bind (run row8291Orientation.signs 19 0x2064406242a5a28682948290928642a5a2868290928690848290926080a690a48094a0649062))).map Grid.toRows)
private def box8291_15_gram47_run0 : Option (Grid 12) := box8291_15_gram47_run0Rows.map Grid.ofRows
private theorem box8291_15_gram47_run0_eq : (box8291_15_gram21_right.bind (run row8291Orientation.signs 19 0x2064406242a5a28682948290928642a5a2868290928690848290926080a690a48094a0649062)) = box8291_15_gram47_run0 := by decide +kernel

private theorem box8291_15_gram47_run : box8291_15_gram21_right.bind (run row8291Orientation.signs 19 0x2064406242a5a28682948290928642a5a2868290928690848290926080a690a48094a0649062) = box8291_15_gram47_run0 :=
  box8291_15_gram47_run0_eq

def box8291_15_gram47 : Tree 12 := .close 19 0x2064406242a5a28682948290928642a5a2868290928690848290926080a690a48094a0649062
theorem box8291_15_gram47_checked : box8291_15_gram47.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box8291_15_gram47_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
