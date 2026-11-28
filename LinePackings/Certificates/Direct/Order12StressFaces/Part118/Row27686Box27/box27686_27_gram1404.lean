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
private def box27686_27_gram1404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1403_left.bind (run row27686Orientation.signs 26 0x81a7a187a184718481748173a481a4718741849098407184807387a17081408184718490983084a78173807387a1a47187317031))).map Grid.toRows)
private def box27686_27_gram1404_run0 : Option (Grid 12) := box27686_27_gram1404_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1404_run0_eq : (box27686_27_gram1403_left.bind (run row27686Orientation.signs 26 0x81a7a187a184718481748173a481a4718741849098407184807387a17081408184718490983084a78173807387a1a47187317031)) = box27686_27_gram1404_run0 := by decide +kernel

private theorem box27686_27_gram1404_run : box27686_27_gram1403_left.bind (run row27686Orientation.signs 26 0x81a7a187a184718481748173a481a4718741849098407184807387a17081408184718490983084a78173807387a1a47187317031) = box27686_27_gram1404_run0 :=
  box27686_27_gram1404_run0_eq

def box27686_27_gram1404 : Tree 12 := .close 26 0x81a7a187a184718481748173a481a4718741849098407184807387a17081408184718490983084a78173807387a1a47187317031
theorem box27686_27_gram1404_checked : box27686_27_gram1404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1403_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1404_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
