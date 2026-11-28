module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds

/-! # Gram checks for row 8141 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram2_left.bind (run row8141Orientation.signs 27 0x90727291709192719071726192419041219091407140723076b996b732919671407192417041219076b9409196719641924190419031))).map Grid.toRows)
private def box8141_15_gram3_run0 : Option (Grid 12) := box8141_15_gram3_run0Rows.map Grid.ofRows
private theorem box8141_15_gram3_run0_eq : (box8141_15_gram2_left.bind (run row8141Orientation.signs 27 0x90727291709192719071726192419041219091407140723076b996b732919671407192417041219076b9409196719641924190419031)) = box8141_15_gram3_run0 := by decide +kernel

private theorem box8141_15_gram3_run : box8141_15_gram2_left.bind (run row8141Orientation.signs 27 0x90727291709192719071726192419041219091407140723076b996b732919671407192417041219076b9409196719641924190419031) = box8141_15_gram3_run0 :=
  box8141_15_gram3_run0_eq

def box8141_15_gram3 : Tree 12 := .close 27 0x90727291709192719071726192419041219091407140723076b996b732919671407192417041219076b9409196719641924190419031
theorem box8141_15_gram3_checked : box8141_15_gram3.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram3_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
