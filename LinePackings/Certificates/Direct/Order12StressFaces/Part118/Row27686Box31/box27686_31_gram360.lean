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
private def box27686_31_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram359_left.bind (run row27686Orientation.signs 23 0x10737032327173212130321021737132327173212130321021732130321021732130321021733270213070323270))).map Grid.toRows)
private def box27686_31_gram360_run0 : Option (Grid 12) := box27686_31_gram360_run0Rows.map Grid.ofRows
private theorem box27686_31_gram360_run0_eq : (box27686_31_gram359_left.bind (run row27686Orientation.signs 23 0x10737032327173212130321021737132327173212130321021732130321021732130321021733270213070323270)) = box27686_31_gram360_run0 := by decide +kernel

private theorem box27686_31_gram360_run : box27686_31_gram359_left.bind (run row27686Orientation.signs 23 0x10737032327173212130321021737132327173212130321021732130321021732130321021733270213070323270) = box27686_31_gram360_run0 :=
  box27686_31_gram360_run0_eq

def box27686_31_gram360 : Tree 12 := .close 23 0x10737032327173212130321021737132327173212130321021732130321021732130321021733270213070323270
theorem box27686_31_gram360_checked : box27686_31_gram360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram359_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram360_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
