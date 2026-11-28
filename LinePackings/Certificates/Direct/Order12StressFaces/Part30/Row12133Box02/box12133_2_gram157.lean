module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box02.Bounds

/-! # Gram checks for row 12133 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_2_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram59_right.bind (run row12133Orientation.signs 32 0x648064b996b8408686b4608464b996b8b49864a786b486b374b164a763b4b784b38474b143b1403184b964b9b49864a7b784b384b18474b143b184b9b498b194b784b184918484b9b49884b9b49884b9b498))).map Grid.toRows)
private def box12133_2_gram157_run0 : Option (Grid 12) := box12133_2_gram157_run0Rows.map Grid.ofRows
private theorem box12133_2_gram157_run0_eq : (box12133_2_gram59_right.bind (run row12133Orientation.signs 32 0x648064b996b8408686b4608464b996b8b49864a786b486b374b164a763b4b784b38474b143b1403184b964b9b49864a7b784b384b18474b143b184b9b498b194b784b184918484b9b49884b9b49884b9b498)) = box12133_2_gram157_run0 := by decide +kernel

private def box12133_2_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram157_run0.bind (run row12133Orientation.signs 9 0x648064b996b8408686b4608464b996b8b498))).map Grid.toRows)
private def box12133_2_gram157_run32 : Option (Grid 12) := box12133_2_gram157_run32Rows.map Grid.ofRows
private theorem box12133_2_gram157_run32_eq : (box12133_2_gram157_run0.bind (run row12133Orientation.signs 9 0x648064b996b8408686b4608464b996b8b498)) = box12133_2_gram157_run32 := by decide +kernel

private theorem box12133_2_gram157_run : box12133_2_gram59_right.bind (run row12133Orientation.signs 41 0x648064b996b8408686b4608464b996b8b49864a786b486b374b164a763b4b784b38474b143b1403184b964b9b49864a7b784b384b18474b143b184b9b498b194b784b184918484b9b49884b9b49884b9b498) = box12133_2_gram157_run32 :=
  run_from_eq row12133Orientation.signs 32 9 0x648064b996b8408686b4608464b996b8b49864a786b486b374b164a763b4b784b38474b143b1403184b964b9b49864a7b784b384b18474b143b184b9b498b194b784b184918484b9b49884b9b49884b9b498 box12133_2_gram157_run0_eq (box12133_2_gram157_run32_eq)

def box12133_2_gram157 : Tree 12 := .close 41 0x648064b996b8408686b4608464b996b8b49864a786b486b374b164a763b4b784b38474b143b1403184b964b9b49864a7b784b384b18474b143b184b9b498b194b784b184918484b9b49884b9b49884b9b498
theorem box12133_2_gram157_checked : box12133_2_gram157.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram59_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram157_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
