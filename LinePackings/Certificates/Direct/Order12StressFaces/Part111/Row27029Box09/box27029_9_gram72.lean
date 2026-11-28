module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box09.Bounds

/-! # Gram checks for row 27029 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram44_right.bind (run row27029Orientation.signs 32 0x8120821021b582b3b143804384b18271b4a021b5b143a0727032a2b0b4a0321080ba21b5b253a0727032a2b02130321021b570b5a0b4b253b043a0727032a0515041b43154b0b43021303210a1b8a2b773b521b570b5ba75b275b04350b1b781b351b051b431b031))).map Grid.toRows)
private def box27029_9_gram72_run0 : Option (Grid 12) := box27029_9_gram72_run0Rows.map Grid.ofRows
private theorem box27029_9_gram72_run0_eq : (box27029_9_gram44_right.bind (run row27029Orientation.signs 32 0x8120821021b582b3b143804384b18271b4a021b5b143a0727032a2b0b4a0321080ba21b5b253a0727032a2b02130321021b570b5a0b4b253b043a0727032a0515041b43154b0b43021303210a1b8a2b773b521b570b5ba75b275b04350b1b781b351b051b431b031)) = box27029_9_gram72_run0 := by decide +kernel

private def box27029_9_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram72_run0.bind (run row27029Orientation.signs 20 0x8120821021b582b3b143804384b18271b4a021b5b143a0727032a2b0b4a0321080ba21b5b253a072))).map Grid.toRows)
private def box27029_9_gram72_run32 : Option (Grid 12) := box27029_9_gram72_run32Rows.map Grid.ofRows
private theorem box27029_9_gram72_run32_eq : (box27029_9_gram72_run0.bind (run row27029Orientation.signs 20 0x8120821021b582b3b143804384b18271b4a021b5b143a0727032a2b0b4a0321080ba21b5b253a072)) = box27029_9_gram72_run32 := by decide +kernel

private theorem box27029_9_gram72_run : box27029_9_gram44_right.bind (run row27029Orientation.signs 52 0x8120821021b582b3b143804384b18271b4a021b5b143a0727032a2b0b4a0321080ba21b5b253a0727032a2b02130321021b570b5a0b4b253b043a0727032a0515041b43154b0b43021303210a1b8a2b773b521b570b5ba75b275b04350b1b781b351b051b431b031) = box27029_9_gram72_run32 :=
  run_from_eq row27029Orientation.signs 32 20 0x8120821021b582b3b143804384b18271b4a021b5b143a0727032a2b0b4a0321080ba21b5b253a0727032a2b02130321021b570b5a0b4b253b043a0727032a0515041b43154b0b43021303210a1b8a2b773b521b570b5ba75b275b04350b1b781b351b051b431b031 box27029_9_gram72_run0_eq (box27029_9_gram72_run32_eq)

def box27029_9_gram72 : Tree 12 := .close 52 0x8120821021b582b3b143804384b18271b4a021b5b143a0727032a2b0b4a0321080ba21b5b253a0727032a2b02130321021b570b5a0b4b253b043a0727032a0515041b43154b0b43021303210a1b8a2b773b521b570b5ba75b275b04350b1b781b351b051b431b031
theorem box27029_9_gram72_checked : box27029_9_gram72.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram44_right = true :=
  Tree.checkToFrom_close_eq box27029_9_gram72_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
