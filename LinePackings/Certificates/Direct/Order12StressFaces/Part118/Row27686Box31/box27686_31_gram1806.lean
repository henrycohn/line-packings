module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram1806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1805_left.bind (run row27686Orientation.signs 28 0x8174817387a184909840718481748741903184909840918391738173807387a17081408184718490983084a78173807387a1a47187317031))).map Grid.toRows)
private def box27686_31_gram1806_run0 : Option (Grid 12) := box27686_31_gram1806_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1806_run0_eq : (box27686_31_gram1805_left.bind (run row27686Orientation.signs 28 0x8174817387a184909840718481748741903184909840918391738173807387a17081408184718490983084a78173807387a1a47187317031)) = box27686_31_gram1806_run0 := by decide +kernel

private theorem box27686_31_gram1806_run : box27686_31_gram1805_left.bind (run row27686Orientation.signs 28 0x8174817387a184909840718481748741903184909840918391738173807387a17081408184718490983084a78173807387a1a47187317031) = box27686_31_gram1806_run0 :=
  box27686_31_gram1806_run0_eq

def box27686_31_gram1806 : Tree 12 := .close 28 0x8174817387a184909840718481748741903184909840918391738173807387a17081408184718490983084a78173807387a1a47187317031
theorem box27686_31_gram1806_checked : box27686_31_gram1806.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1805_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1806_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
