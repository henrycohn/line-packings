module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_1_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram739_right.bind (run row27686Orientation.signs 19 0x21a7718387a281a2a18282a1a281a271827171302130321082a7709382732173327187317031))).map Grid.toRows)
private def box27686_1_gram787_run0 : Option (Grid 12) := box27686_1_gram787_run0Rows.map Grid.ofRows
private theorem box27686_1_gram787_run0_eq : (box27686_1_gram739_right.bind (run row27686Orientation.signs 19 0x21a7718387a281a2a18282a1a281a271827171302130321082a7709382732173327187317031)) = box27686_1_gram787_run0 := by decide +kernel

private theorem box27686_1_gram787_run : box27686_1_gram739_right.bind (run row27686Orientation.signs 19 0x21a7718387a281a2a18282a1a281a271827171302130321082a7709382732173327187317031) = box27686_1_gram787_run0 :=
  box27686_1_gram787_run0_eq

def box27686_1_gram787 : Tree 12 := .close 19 0x21a7718387a281a2a18282a1a281a271827171302130321082a7709382732173327187317031
theorem box27686_1_gram787_checked : box27686_1_gram787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram739_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram787_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
