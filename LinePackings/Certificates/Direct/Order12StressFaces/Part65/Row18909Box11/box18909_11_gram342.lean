module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.Bounds

/-! # Gram checks for row 18909 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_11_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram326_right.bind (run row18909Orientation.signs 32 0x20616021213061203210219561949174915260527491645192516051502121303210619521957194915261529532549121303210219592536592915295322130321021959253))).map Grid.toRows)
private def box18909_11_gram342_run0 : Option (Grid 12) := box18909_11_gram342_run0Rows.map Grid.ofRows
private theorem box18909_11_gram342_run0_eq : (box18909_11_gram326_right.bind (run row18909Orientation.signs 32 0x20616021213061203210219561949174915260527491645192516051502121303210619521957194915261529532549121303210219592536592915295322130321021959253)) = box18909_11_gram342_run0 := by decide +kernel

private def box18909_11_gram342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram342_run0.bind (run row18909Orientation.signs 3 0x206160212130))).map Grid.toRows)
private def box18909_11_gram342_run32 : Option (Grid 12) := box18909_11_gram342_run32Rows.map Grid.ofRows
private theorem box18909_11_gram342_run32_eq : (box18909_11_gram342_run0.bind (run row18909Orientation.signs 3 0x206160212130)) = box18909_11_gram342_run32 := by decide +kernel

private theorem box18909_11_gram342_run : box18909_11_gram326_right.bind (run row18909Orientation.signs 35 0x20616021213061203210219561949174915260527491645192516051502121303210619521957194915261529532549121303210219592536592915295322130321021959253) = box18909_11_gram342_run32 :=
  run_from_eq row18909Orientation.signs 32 3 0x20616021213061203210219561949174915260527491645192516051502121303210619521957194915261529532549121303210219592536592915295322130321021959253 box18909_11_gram342_run0_eq (box18909_11_gram342_run32_eq)

def box18909_11_gram342 : Tree 12 := .close 35 0x20616021213061203210219561949174915260527491645192516051502121303210619521957194915261529532549121303210219592536592915295322130321021959253
theorem box18909_11_gram342_checked : box18909_11_gram342.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram326_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram342_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
