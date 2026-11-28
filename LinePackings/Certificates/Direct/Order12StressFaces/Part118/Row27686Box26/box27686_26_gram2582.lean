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
private def box27686_26_gram2582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2546_right.bind (run row27686Orientation.signs 32 0x704343904093904343a7a472a372427343903210409390434271439043a740939043a372a27143902130321043a740939043a372a271a3212130321043a7a372a271a32121303210a27121303210a27321733271))).map Grid.toRows)
private def box27686_26_gram2582_run0 : Option (Grid 12) := box27686_26_gram2582_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2582_run0_eq : (box27686_26_gram2546_right.bind (run row27686Orientation.signs 32 0x704343904093904343a7a472a372427343903210409390434271439043a740939043a372a27143902130321043a740939043a372a271a3212130321043a7a372a271a32121303210a27121303210a27321733271)) = box27686_26_gram2582_run0 := by decide +kernel

private def box27686_26_gram2582_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2582_run0.bind (run row27686Orientation.signs 10 0x704343904093904343a7a472a372427343903210))).map Grid.toRows)
private def box27686_26_gram2582_run32 : Option (Grid 12) := box27686_26_gram2582_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2582_run32_eq : (box27686_26_gram2582_run0.bind (run row27686Orientation.signs 10 0x704343904093904343a7a472a372427343903210)) = box27686_26_gram2582_run32 := by decide +kernel

private theorem box27686_26_gram2582_run : box27686_26_gram2546_right.bind (run row27686Orientation.signs 42 0x704343904093904343a7a472a372427343903210409390434271439043a740939043a372a27143902130321043a740939043a372a271a3212130321043a7a372a271a32121303210a27121303210a27321733271) = box27686_26_gram2582_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x704343904093904343a7a472a372427343903210409390434271439043a740939043a372a27143902130321043a740939043a372a271a3212130321043a7a372a271a32121303210a27121303210a27321733271 box27686_26_gram2582_run0_eq (box27686_26_gram2582_run32_eq)

def box27686_26_gram2582 : Tree 12 := .close 42 0x704343904093904343a7a472a372427343903210409390434271439043a740939043a372a27143902130321043a740939043a372a271a3212130321043a7a372a271a32121303210a27121303210a27321733271
theorem box27686_26_gram2582_checked : box27686_26_gram2582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2546_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2582_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
