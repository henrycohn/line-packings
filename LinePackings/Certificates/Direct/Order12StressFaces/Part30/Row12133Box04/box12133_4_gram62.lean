module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box04.Bounds

/-! # Gram checks for row 12133 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_4_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram2_right.bind (run row12133Orientation.signs 31 0x432042b6b276327663b4b38472b1b271b73121b04310421064b9b49864a7b184b08474b143814081b73184b9b49881b4b18484b9b498b198918484b9b498))).map Grid.toRows)
private def box12133_4_gram62_run0 : Option (Grid 12) := box12133_4_gram62_run0Rows.map Grid.ofRows
private theorem box12133_4_gram62_run0_eq : (box12133_4_gram2_right.bind (run row12133Orientation.signs 31 0x432042b6b276327663b4b38472b1b271b73121b04310421064b9b49864a7b184b08474b143814081b73184b9b49881b4b18484b9b498b198918484b9b498)) = box12133_4_gram62_run0 := by decide +kernel

private theorem box12133_4_gram62_run : box12133_4_gram2_right.bind (run row12133Orientation.signs 31 0x432042b6b276327663b4b38472b1b271b73121b04310421064b9b49864a7b184b08474b143814081b73184b9b49881b4b18484b9b498b198918484b9b498) = box12133_4_gram62_run0 :=
  box12133_4_gram62_run0_eq

def box12133_4_gram62 : Tree 12 := .close 31 0x432042b6b276327663b4b38472b1b271b73121b04310421064b9b49864a7b184b08474b143814081b73184b9b49881b4b18484b9b498b198918484b9b498
theorem box12133_4_gram62_checked : box12133_4_gram62.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram62_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
