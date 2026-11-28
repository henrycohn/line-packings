module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box14.Bounds

/-! # Gram checks for row 7225 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box7225_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram2_left.bind (run row7225Orientation.signs 29 0x806464a3a6736082a361403186a984a9a69843a682a5a98464a3a673a16396a1a361a261648084a964a996a891a8a698a985a285a183a873a673))).map Grid.toRows)
private def box7225_14_gram3_run0 : Option (Grid 12) := box7225_14_gram3_run0Rows.map Grid.ofRows
private theorem box7225_14_gram3_run0_eq : (box7225_14_gram2_left.bind (run row7225Orientation.signs 29 0x806464a3a6736082a361403186a984a9a69843a682a5a98464a3a673a16396a1a361a261648084a964a996a891a8a698a985a285a183a873a673)) = box7225_14_gram3_run0 := by decide +kernel

private theorem box7225_14_gram3_run : box7225_14_gram2_left.bind (run row7225Orientation.signs 29 0x806464a3a6736082a361403186a984a9a69843a682a5a98464a3a673a16396a1a361a261648084a964a996a891a8a698a985a285a183a873a673) = box7225_14_gram3_run0 :=
  box7225_14_gram3_run0_eq

def box7225_14_gram3 : Tree 12 := .close 29 0x806464a3a6736082a361403186a984a9a69843a682a5a98464a3a673a16396a1a361a261648084a964a996a891a8a698a985a285a183a873a673
theorem box7225_14_gram3_checked : box7225_14_gram3.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box7225_14_gram3_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
