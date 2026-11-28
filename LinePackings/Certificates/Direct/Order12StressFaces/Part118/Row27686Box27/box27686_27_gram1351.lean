module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram1351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1350_left.bind (run row27686Orientation.signs 21 0x987197417194917497839183817387a19871873181939173987197319180917497839830807387a17031))).map Grid.toRows)
private def box27686_27_gram1351_run0 : Option (Grid 12) := box27686_27_gram1351_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1351_run0_eq : (box27686_27_gram1350_left.bind (run row27686Orientation.signs 21 0x987197417194917497839183817387a19871873181939173987197319180917497839830807387a17031)) = box27686_27_gram1351_run0 := by decide +kernel

private theorem box27686_27_gram1351_run : box27686_27_gram1350_left.bind (run row27686Orientation.signs 21 0x987197417194917497839183817387a19871873181939173987197319180917497839830807387a17031) = box27686_27_gram1351_run0 :=
  box27686_27_gram1351_run0_eq

def box27686_27_gram1351 : Tree 12 := .close 21 0x987197417194917497839183817387a19871873181939173987197319180917497839830807387a17031
theorem box27686_27_gram1351_checked : box27686_27_gram1351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1350_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1351_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
