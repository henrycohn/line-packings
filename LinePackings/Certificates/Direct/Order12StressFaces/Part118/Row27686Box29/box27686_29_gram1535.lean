module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram1535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1534_left.bind (run row27686Orientation.signs 25 0x9183817387a17381873171949174819397839183817387a19871873181939173987197319180917497839830807387a17031))).map Grid.toRows)
private def box27686_29_gram1535_run0 : Option (Grid 12) := box27686_29_gram1535_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1535_run0_eq : (box27686_29_gram1534_left.bind (run row27686Orientation.signs 25 0x9183817387a17381873171949174819397839183817387a19871873181939173987197319180917497839830807387a17031)) = box27686_29_gram1535_run0 := by decide +kernel

private theorem box27686_29_gram1535_run : box27686_29_gram1534_left.bind (run row27686Orientation.signs 25 0x9183817387a17381873171949174819397839183817387a19871873181939173987197319180917497839830807387a17031) = box27686_29_gram1535_run0 :=
  box27686_29_gram1535_run0_eq

def box27686_29_gram1535 : Tree 12 := .close 25 0x9183817387a17381873171949174819397839183817387a19871873181939173987197319180917497839830807387a17031
theorem box27686_29_gram1535_checked : box27686_29_gram1535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1534_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1535_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
