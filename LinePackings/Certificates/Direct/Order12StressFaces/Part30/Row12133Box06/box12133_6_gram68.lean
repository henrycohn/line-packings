module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box06.Bounds

/-! # Gram checks for row 12133 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_6_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram2_right.bind (run row12133Orientation.signs 32 0x432042b6b276327663b4b38472b143814081b271b73121b04310421084b964b9b49864a781b4b184b08471b374b14081b73184b9b49881b4b18484b9b498b198918484b9b498))).map Grid.toRows)
private def box12133_6_gram68_run0 : Option (Grid 12) := box12133_6_gram68_run0Rows.map Grid.ofRows
private theorem box12133_6_gram68_run0_eq : (box12133_6_gram2_right.bind (run row12133Orientation.signs 32 0x432042b6b276327663b4b38472b143814081b271b73121b04310421084b964b9b49864a781b4b184b08471b374b14081b73184b9b49881b4b18484b9b498b198918484b9b498)) = box12133_6_gram68_run0 := by decide +kernel

private def box12133_6_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram68_run0.bind (run row12133Orientation.signs 3 0x432042b6b276))).map Grid.toRows)
private def box12133_6_gram68_run32 : Option (Grid 12) := box12133_6_gram68_run32Rows.map Grid.ofRows
private theorem box12133_6_gram68_run32_eq : (box12133_6_gram68_run0.bind (run row12133Orientation.signs 3 0x432042b6b276)) = box12133_6_gram68_run32 := by decide +kernel

private theorem box12133_6_gram68_run : box12133_6_gram2_right.bind (run row12133Orientation.signs 35 0x432042b6b276327663b4b38472b143814081b271b73121b04310421084b964b9b49864a781b4b184b08471b374b14081b73184b9b49881b4b18484b9b498b198918484b9b498) = box12133_6_gram68_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0x432042b6b276327663b4b38472b143814081b271b73121b04310421084b964b9b49864a781b4b184b08471b374b14081b73184b9b49881b4b18484b9b498b198918484b9b498 box12133_6_gram68_run0_eq (box12133_6_gram68_run32_eq)

def box12133_6_gram68 : Tree 12 := .close 35 0x432042b6b276327663b4b38472b143814081b271b73121b04310421084b964b9b49864a781b4b184b08471b374b14081b73184b9b49881b4b18484b9b498b198918484b9b498
theorem box12133_6_gram68_checked : box12133_6_gram68.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram68_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
