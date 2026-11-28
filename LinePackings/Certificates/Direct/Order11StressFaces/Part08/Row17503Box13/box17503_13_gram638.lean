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
private def box17503_13_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram637_left.bind (run row17503Orientation.signs 8 0x81a3a87387a1a381a831a38787a3a183a38787a1))).map Grid.toRows)
private def box17503_13_gram638_run0 : Option (Grid 11) := box17503_13_gram638_run0Rows.map Grid.ofRows
private theorem box17503_13_gram638_run0_eq : (box17503_13_gram637_left.bind (run row17503Orientation.signs 8 0x81a3a87387a1a381a831a38787a3a183a38787a1)) = box17503_13_gram638_run0 := by decide +kernel

private def box17503_13_gram638_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram638_run0.bind (run row17503Orientation.signs 2 0x81a3a873))).map Grid.toRows)
private def box17503_13_gram638_run8 : Option (Grid 11) := box17503_13_gram638_run8Rows.map Grid.ofRows
private theorem box17503_13_gram638_run8_eq : (box17503_13_gram638_run0.bind (run row17503Orientation.signs 2 0x81a3a873)) = box17503_13_gram638_run8 := by decide +kernel

private theorem box17503_13_gram638_run : box17503_13_gram637_left.bind (run row17503Orientation.signs 10 0x81a3a87387a1a381a831a38787a3a183a38787a1) = box17503_13_gram638_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x81a3a87387a1a381a831a38787a3a183a38787a1 box17503_13_gram638_run0_eq (box17503_13_gram638_run8_eq)

def box17503_13_gram638 : Tree 11 := .close 10 0x81a3a87387a1a381a831a38787a3a183a38787a1
theorem box17503_13_gram638_checked : box17503_13_gram638.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram637_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram638_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order11StressFaces
