module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box12.Bounds

/-! # Gram checks for row 27029 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram64_right.bind (run row27029Orientation.signs 29 0xb143b4a2a472b352a48142818271b4317431742142b0b430b31042103210a1b8a2b782b773b521b5ba75b27584b381b3b781b351b051b431b031))).map Grid.toRows)
private def box27029_12_gram92_run0 : Option (Grid 12) := box27029_12_gram92_run0Rows.map Grid.ofRows
private theorem box27029_12_gram92_run0_eq : (box27029_12_gram64_right.bind (run row27029Orientation.signs 29 0xb143b4a2a472b352a48142818271b4317431742142b0b430b31042103210a1b8a2b782b773b521b5ba75b27584b381b3b781b351b051b431b031)) = box27029_12_gram92_run0 := by decide +kernel

private theorem box27029_12_gram92_run : box27029_12_gram64_right.bind (run row27029Orientation.signs 29 0xb143b4a2a472b352a48142818271b4317431742142b0b430b31042103210a1b8a2b782b773b521b5ba75b27584b381b3b781b351b051b431b031) = box27029_12_gram92_run0 :=
  box27029_12_gram92_run0_eq

def box27029_12_gram92 : Tree 12 := .close 29 0xb143b4a2a472b352a48142818271b4317431742142b0b430b31042103210a1b8a2b782b773b521b5ba75b27584b381b3b781b351b051b431b031
theorem box27029_12_gram92_checked : box27029_12_gram92.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram64_right = true :=
  Tree.checkToFrom_close_eq box27029_12_gram92_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
