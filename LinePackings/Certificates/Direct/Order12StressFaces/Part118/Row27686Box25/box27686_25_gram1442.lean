module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_25_gram1442_run : box27686_25_gram1441_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1441_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1441_left

private def box27686_25_gram1442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1441_left 0 0 3 7 (102330846047587) false).map Grid.toRows)
private def box27686_25_gram1442_left : Option (Grid 12) := box27686_25_gram1442_leftRows.map Grid.ofRows
private theorem box27686_25_gram1442_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1441_left 0 0 3 7 (102330846047587) false = box27686_25_gram1442_left := by decide +kernel

private def box27686_25_gram1442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1441_left 0 0 3 7 (102330846047587) true).map Grid.toRows)
private def box27686_25_gram1442_right : Option (Grid 12) := box27686_25_gram1442_rightRows.map Grid.ofRows
private theorem box27686_25_gram1442_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1441_left 0 0 3 7 (102330846047587) true = box27686_25_gram1442_right := by decide +kernel

private def box27686_25_gram1443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1442_left.bind (run row27686Orientation.signs 19 0x917497839183817387a1873181939173817387a19174978398308173807387a187a3a3717031))).map Grid.toRows)
private def box27686_25_gram1443_run0 : Option (Grid 12) := box27686_25_gram1443_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1443_run0_eq : (box27686_25_gram1442_left.bind (run row27686Orientation.signs 19 0x917497839183817387a1873181939173817387a19174978398308173807387a187a3a3717031)) = box27686_25_gram1443_run0 := by decide +kernel

private theorem box27686_25_gram1443_run : box27686_25_gram1442_left.bind (run row27686Orientation.signs 19 0x917497839183817387a1873181939173817387a19174978398308173807387a187a3a3717031) = box27686_25_gram1443_run0 :=
  box27686_25_gram1443_run0_eq

def box27686_25_gram1443 : Tree 12 := .close 19 0x917497839183817387a1873181939173817387a19174978398308173807387a187a3a3717031
private theorem box27686_25_gram1443_checked : box27686_25_gram1443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1442_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1443_run (by decide +kernel)

private def box27686_25_gram1444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1442_right.bind (run row27686Orientation.signs 27 0x7183817387a1819391749783917387a198308173807387a187a282a1a2712130321082732130321021303210a273a371327187317031))).map Grid.toRows)
private def box27686_25_gram1444_run0 : Option (Grid 12) := box27686_25_gram1444_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1444_run0_eq : (box27686_25_gram1442_right.bind (run row27686Orientation.signs 27 0x7183817387a1819391749783917387a198308173807387a187a282a1a2712130321082732130321021303210a273a371327187317031)) = box27686_25_gram1444_run0 := by decide +kernel

private theorem box27686_25_gram1444_run : box27686_25_gram1442_right.bind (run row27686Orientation.signs 27 0x7183817387a1819391749783917387a198308173807387a187a282a1a2712130321082732130321021303210a273a371327187317031) = box27686_25_gram1444_run0 :=
  box27686_25_gram1444_run0_eq

def box27686_25_gram1444 : Tree 12 := .close 27 0x7183817387a1819391749783917387a198308173807387a187a282a1a2712130321082732130321021303210a273a371327187317031
private theorem box27686_25_gram1444_checked : box27686_25_gram1444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1442_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1444_run (by decide +kernel)

def box27686_25_gram1442 : Tree 12 := .split 0 0x0 3 7 (102330846047587) box27686_25_gram1443 box27686_25_gram1444
theorem box27686_25_gram1442_checked : box27686_25_gram1442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1441_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1442_run box27686_25_gram1442_left_eq box27686_25_gram1442_right_eq box27686_25_gram1443_checked box27686_25_gram1444_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
