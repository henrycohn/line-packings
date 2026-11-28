module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram1166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1165_left.bind (run row17503Orientation.signs 3 0xa19491a8a981))).map Grid.toRows)
private def box17503_13_gram1166_run0 : Option (Grid 11) := box17503_13_gram1166_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1166_run0_eq : (box17503_13_gram1165_left.bind (run row17503Orientation.signs 3 0xa19491a8a981)) = box17503_13_gram1166_run0 := by decide +kernel

private theorem box17503_13_gram1166_run : box17503_13_gram1165_left.bind (run row17503Orientation.signs 3 0xa19491a8a981) = box17503_13_gram1166_run0 :=
  box17503_13_gram1166_run0_eq

def box17503_13_gram1166 : Tree 11 := .close 3 0xa19491a8a981
theorem box17503_13_gram1166_checked : box17503_13_gram1166.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1165_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1166_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order11StressFaces
