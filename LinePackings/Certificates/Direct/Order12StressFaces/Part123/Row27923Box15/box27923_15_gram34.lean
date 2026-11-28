module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box15.Bounds

/-! # Gram checks for row 27923 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27923_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_15_gram0_right.bind (run row27923Orientation.signs 32 0x3271321071545473435021303210504332715021213032104375715454733271534143502130321043757154547350435021435021303210504350212130437532755473))).map Grid.toRows)
private def box27923_15_gram34_run0 : Option (Grid 12) := box27923_15_gram34_run0Rows.map Grid.ofRows
private theorem box27923_15_gram34_run0_eq : (box27923_15_gram0_right.bind (run row27923Orientation.signs 32 0x3271321071545473435021303210504332715021213032104375715454733271534143502130321043757154547350435021435021303210504350212130437532755473)) = box27923_15_gram34_run0 := by decide +kernel

private def box27923_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_15_gram34_run0.bind (run row27923Orientation.signs 2 0x32713210))).map Grid.toRows)
private def box27923_15_gram34_run32 : Option (Grid 12) := box27923_15_gram34_run32Rows.map Grid.ofRows
private theorem box27923_15_gram34_run32_eq : (box27923_15_gram34_run0.bind (run row27923Orientation.signs 2 0x32713210)) = box27923_15_gram34_run32 := by decide +kernel

private theorem box27923_15_gram34_run : box27923_15_gram0_right.bind (run row27923Orientation.signs 34 0x3271321071545473435021303210504332715021213032104375715454733271534143502130321043757154547350435021435021303210504350212130437532755473) = box27923_15_gram34_run32 :=
  run_from_eq row27923Orientation.signs 32 2 0x3271321071545473435021303210504332715021213032104375715454733271534143502130321043757154547350435021435021303210504350212130437532755473 box27923_15_gram34_run0_eq (box27923_15_gram34_run32_eq)

def box27923_15_gram34 : Tree 12 := .close 34 0x3271321071545473435021303210504332715021213032104375715454733271534143502130321043757154547350435021435021303210504350212130437532755473
theorem box27923_15_gram34_checked : box27923_15_gram34.checkToFrom row27923Orientation.signs (fun _ => false) box27923_15_gram0_right = true :=
  Tree.checkToFrom_close_eq box27923_15_gram34_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
