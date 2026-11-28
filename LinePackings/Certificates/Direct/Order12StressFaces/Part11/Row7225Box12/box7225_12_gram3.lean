module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box12.Bounds

/-! # Gram checks for row 7225 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box7225_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram2_left.bind (run row7225Orientation.signs 32 0x208682a5a28560a4806464a340a3a673a0636082a071a361a26140316480431084a9a698a086408682a5a98464a3a673a163a06396a1a361a261a6314031a02184a991a8649884a543a5a985a285a183a873a673))).map Grid.toRows)
private def box7225_12_gram3_run0 : Option (Grid 12) := box7225_12_gram3_run0Rows.map Grid.ofRows
private theorem box7225_12_gram3_run0_eq : (box7225_12_gram2_left.bind (run row7225Orientation.signs 32 0x208682a5a28560a4806464a340a3a673a0636082a071a361a26140316480431084a9a698a086408682a5a98464a3a673a163a06396a1a361a261a6314031a02184a991a8649884a543a5a985a285a183a873a673)) = box7225_12_gram3_run0 := by decide +kernel

private def box7225_12_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram3_run0.bind (run row7225Orientation.signs 10 0x208682a5a28560a4806464a340a3a673a0636082))).map Grid.toRows)
private def box7225_12_gram3_run32 : Option (Grid 12) := box7225_12_gram3_run32Rows.map Grid.ofRows
private theorem box7225_12_gram3_run32_eq : (box7225_12_gram3_run0.bind (run row7225Orientation.signs 10 0x208682a5a28560a4806464a340a3a673a0636082)) = box7225_12_gram3_run32 := by decide +kernel

private theorem box7225_12_gram3_run : box7225_12_gram2_left.bind (run row7225Orientation.signs 42 0x208682a5a28560a4806464a340a3a673a0636082a071a361a26140316480431084a9a698a086408682a5a98464a3a673a163a06396a1a361a261a6314031a02184a991a8649884a543a5a985a285a183a873a673) = box7225_12_gram3_run32 :=
  run_from_eq row7225Orientation.signs 32 10 0x208682a5a28560a4806464a340a3a673a0636082a071a361a26140316480431084a9a698a086408682a5a98464a3a673a163a06396a1a361a261a6314031a02184a991a8649884a543a5a985a285a183a873a673 box7225_12_gram3_run0_eq (box7225_12_gram3_run32_eq)

def box7225_12_gram3 : Tree 12 := .close 42 0x208682a5a28560a4806464a340a3a673a0636082a071a361a26140316480431084a9a698a086408682a5a98464a3a673a163a06396a1a361a261a6314031a02184a991a8649884a543a5a985a285a183a873a673
theorem box7225_12_gram3_checked : box7225_12_gram3.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box7225_12_gram3_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
