module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box05.Bounds

/-! # Gram checks for row 12133 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_5_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram2_right.bind (run row12133Orientation.signs 32 0x432042b6b276327663b4b38472b14381b271b73121b04310421084b964b9b49864a7b184b08471b374b14081b73184b9b49881b4b18484b9b498b198918484b9b498))).map Grid.toRows)
private def box12133_5_gram66_run0 : Option (Grid 12) := box12133_5_gram66_run0Rows.map Grid.ofRows
private theorem box12133_5_gram66_run0_eq : (box12133_5_gram2_right.bind (run row12133Orientation.signs 32 0x432042b6b276327663b4b38472b14381b271b73121b04310421084b964b9b49864a7b184b08471b374b14081b73184b9b49881b4b18484b9b498b198918484b9b498)) = box12133_5_gram66_run0 := by decide +kernel

private def box12133_5_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram66_run0.bind (run row12133Orientation.signs 1 0x4320))).map Grid.toRows)
private def box12133_5_gram66_run32 : Option (Grid 12) := box12133_5_gram66_run32Rows.map Grid.ofRows
private theorem box12133_5_gram66_run32_eq : (box12133_5_gram66_run0.bind (run row12133Orientation.signs 1 0x4320)) = box12133_5_gram66_run32 := by decide +kernel

private theorem box12133_5_gram66_run : box12133_5_gram2_right.bind (run row12133Orientation.signs 33 0x432042b6b276327663b4b38472b14381b271b73121b04310421084b964b9b49864a7b184b08471b374b14081b73184b9b49881b4b18484b9b498b198918484b9b498) = box12133_5_gram66_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0x432042b6b276327663b4b38472b14381b271b73121b04310421084b964b9b49864a7b184b08471b374b14081b73184b9b49881b4b18484b9b498b198918484b9b498 box12133_5_gram66_run0_eq (box12133_5_gram66_run32_eq)

def box12133_5_gram66 : Tree 12 := .close 33 0x432042b6b276327663b4b38472b14381b271b73121b04310421084b964b9b49864a7b184b08471b374b14081b73184b9b49881b4b18484b9b498b198918484b9b498
theorem box12133_5_gram66_checked : box12133_5_gram66.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram66_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
