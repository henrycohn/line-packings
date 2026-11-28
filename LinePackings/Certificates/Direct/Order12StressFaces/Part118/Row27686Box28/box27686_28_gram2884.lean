module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram2884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2838_right.bind (run row27686Orientation.signs 21 0x70434390409343a7a372a471a321713021303210a271903170317130213032107093a273917321733271))).map Grid.toRows)
private def box27686_28_gram2884_run0 : Option (Grid 12) := box27686_28_gram2884_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2884_run0_eq : (box27686_28_gram2838_right.bind (run row27686Orientation.signs 21 0x70434390409343a7a372a471a321713021303210a271903170317130213032107093a273917321733271)) = box27686_28_gram2884_run0 := by decide +kernel

private theorem box27686_28_gram2884_run : box27686_28_gram2838_right.bind (run row27686Orientation.signs 21 0x70434390409343a7a372a471a321713021303210a271903170317130213032107093a273917321733271) = box27686_28_gram2884_run0 :=
  box27686_28_gram2884_run0_eq

def box27686_28_gram2884 : Tree 12 := .close 21 0x70434390409343a7a372a471a321713021303210a271903170317130213032107093a273917321733271
theorem box27686_28_gram2884_checked : box27686_28_gram2884.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2838_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2884_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
