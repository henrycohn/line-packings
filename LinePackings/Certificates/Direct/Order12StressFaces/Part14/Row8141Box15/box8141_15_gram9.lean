module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds

/-! # Gram checks for row 8141 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram8_left.bind (run row8141Orientation.signs 29 0x9170713070b990b7b0977091907191b790b7b173b071b170b397b197b394b071b47093104310b198b098b097b094807480914091907190419031))).map Grid.toRows)
private def box8141_15_gram9_run0 : Option (Grid 12) := box8141_15_gram9_run0Rows.map Grid.ofRows
private theorem box8141_15_gram9_run0_eq : (box8141_15_gram8_left.bind (run row8141Orientation.signs 29 0x9170713070b990b7b0977091907191b790b7b173b071b170b397b197b394b071b47093104310b198b098b097b094807480914091907190419031)) = box8141_15_gram9_run0 := by decide +kernel

private theorem box8141_15_gram9_run : box8141_15_gram8_left.bind (run row8141Orientation.signs 29 0x9170713070b990b7b0977091907191b790b7b173b071b170b397b197b394b071b47093104310b198b098b097b094807480914091907190419031) = box8141_15_gram9_run0 :=
  box8141_15_gram9_run0_eq

def box8141_15_gram9 : Tree 12 := .close 29 0x9170713070b990b7b0977091907191b790b7b173b071b170b397b197b394b071b47093104310b198b098b097b094807480914091907190419031
theorem box8141_15_gram9_checked : box8141_15_gram9.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram9_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
