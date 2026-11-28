module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram1297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1296_left.bind (run row27686Orientation.signs 32 0x874184908193918371838173807387a1408198718471873190318490917481939783917340819871973184909180981091749783983084a78493807387a1a4717031))).map Grid.toRows)
private def box27686_26_gram1297_run0 : Option (Grid 12) := box27686_26_gram1297_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1297_run0_eq : (box27686_26_gram1296_left.bind (run row27686Orientation.signs 32 0x874184908193918371838173807387a1408198718471873190318490917481939783917340819871973184909180981091749783983084a78493807387a1a4717031)) = box27686_26_gram1297_run0 := by decide +kernel

private def box27686_26_gram1297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1297_run0.bind (run row27686Orientation.signs 1 0x8741))).map Grid.toRows)
private def box27686_26_gram1297_run32 : Option (Grid 12) := box27686_26_gram1297_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1297_run32_eq : (box27686_26_gram1297_run0.bind (run row27686Orientation.signs 1 0x8741)) = box27686_26_gram1297_run32 := by decide +kernel

private theorem box27686_26_gram1297_run : box27686_26_gram1296_left.bind (run row27686Orientation.signs 33 0x874184908193918371838173807387a1408198718471873190318490917481939783917340819871973184909180981091749783983084a78493807387a1a4717031) = box27686_26_gram1297_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x874184908193918371838173807387a1408198718471873190318490917481939783917340819871973184909180981091749783983084a78493807387a1a4717031 box27686_26_gram1297_run0_eq (box27686_26_gram1297_run32_eq)

def box27686_26_gram1297 : Tree 12 := .close 33 0x874184908193918371838173807387a1408198718471873190318490917481939783917340819871973184909180981091749783983084a78493807387a1a4717031
theorem box27686_26_gram1297_checked : box27686_26_gram1297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1296_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1297_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
