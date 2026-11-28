module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram1621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1620_left.bind (run row27686Orientation.signs 27 0x819481939183817387a1987184718490917497837183817387a184a18193917398719731918091749783983084a7807387a1a4717031))).map Grid.toRows)
private def box27686_30_gram1621_run0 : Option (Grid 12) := box27686_30_gram1621_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1621_run0_eq : (box27686_30_gram1620_left.bind (run row27686Orientation.signs 27 0x819481939183817387a1987184718490917497837183817387a184a18193917398719731918091749783983084a7807387a1a4717031)) = box27686_30_gram1621_run0 := by decide +kernel

private theorem box27686_30_gram1621_run : box27686_30_gram1620_left.bind (run row27686Orientation.signs 27 0x819481939183817387a1987184718490917497837183817387a184a18193917398719731918091749783983084a7807387a1a4717031) = box27686_30_gram1621_run0 :=
  box27686_30_gram1621_run0_eq

def box27686_30_gram1621 : Tree 12 := .close 27 0x819481939183817387a1987184718490917497837183817387a184a18193917398719731918091749783983084a7807387a1a4717031
theorem box27686_30_gram1621_checked : box27686_30_gram1621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1620_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1621_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
