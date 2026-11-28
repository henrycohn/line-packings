module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.Bounds

/-! # Gram checks for row 8141 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram41_left.bind (run row8141Orientation.signs 32 0x915292619251519021909210519896b76194986491648164964192419041903140312190431076b996b761949164512076b9509896b780749241904180414031431087b976b998645042409196419031))).map Grid.toRows)
private def box8141_14_gram42_run0 : Option (Grid 12) := box8141_14_gram42_run0Rows.map Grid.ofRows
private theorem box8141_14_gram42_run0_eq : (box8141_14_gram41_left.bind (run row8141Orientation.signs 32 0x915292619251519021909210519896b76194986491648164964192419041903140312190431076b996b761949164512076b9509896b780749241904180414031431087b976b998645042409196419031)) = box8141_14_gram42_run0 := by decide +kernel

private def box8141_14_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram42_run0.bind (run row8141Orientation.signs 8 0x915292619251519021909210519896b7))).map Grid.toRows)
private def box8141_14_gram42_run32 : Option (Grid 12) := box8141_14_gram42_run32Rows.map Grid.ofRows
private theorem box8141_14_gram42_run32_eq : (box8141_14_gram42_run0.bind (run row8141Orientation.signs 8 0x915292619251519021909210519896b7)) = box8141_14_gram42_run32 := by decide +kernel

private theorem box8141_14_gram42_run : box8141_14_gram41_left.bind (run row8141Orientation.signs 40 0x915292619251519021909210519896b76194986491648164964192419041903140312190431076b996b761949164512076b9509896b780749241904180414031431087b976b998645042409196419031) = box8141_14_gram42_run32 :=
  run_from_eq row8141Orientation.signs 32 8 0x915292619251519021909210519896b76194986491648164964192419041903140312190431076b996b761949164512076b9509896b780749241904180414031431087b976b998645042409196419031 box8141_14_gram42_run0_eq (box8141_14_gram42_run32_eq)

def box8141_14_gram42 : Tree 12 := .close 40 0x915292619251519021909210519896b76194986491648164964192419041903140312190431076b996b761949164512076b9509896b780749241904180414031431087b976b998645042409196419031
theorem box8141_14_gram42_checked : box8141_14_gram42.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram41_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram42_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
