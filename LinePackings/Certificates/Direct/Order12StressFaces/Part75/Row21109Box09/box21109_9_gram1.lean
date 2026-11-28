module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box09.Bounds

/-! # Gram checks for row 21109 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21109_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram0_left.bind (run row21109Orientation.signs 32 0x70437490746076947094607276907450964090b7b087b08380437652605275407385b375705484536543534150415470754070b9b08790415021913021307320321070b990b7b087908770542153b07221303210))).map Grid.toRows)
private def box21109_9_gram1_run0 : Option (Grid 12) := box21109_9_gram1_run0Rows.map Grid.ofRows
private theorem box21109_9_gram1_run0_eq : (box21109_9_gram0_left.bind (run row21109Orientation.signs 32 0x70437490746076947094607276907450964090b7b087b08380437652605275407385b375705484536543534150415470754070b9b08790415021913021307320321070b990b7b087908770542153b07221303210)) = box21109_9_gram1_run0 := by decide +kernel

private def box21109_9_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram1_run0.bind (run row21109Orientation.signs 10 0x70437490746076947094607276907450964090b7))).map Grid.toRows)
private def box21109_9_gram1_run32 : Option (Grid 12) := box21109_9_gram1_run32Rows.map Grid.ofRows
private theorem box21109_9_gram1_run32_eq : (box21109_9_gram1_run0.bind (run row21109Orientation.signs 10 0x70437490746076947094607276907450964090b7)) = box21109_9_gram1_run32 := by decide +kernel

private theorem box21109_9_gram1_run : box21109_9_gram0_left.bind (run row21109Orientation.signs 42 0x70437490746076947094607276907450964090b7b087b08380437652605275407385b375705484536543534150415470754070b9b08790415021913021307320321070b990b7b087908770542153b07221303210) = box21109_9_gram1_run32 :=
  run_from_eq row21109Orientation.signs 32 10 0x70437490746076947094607276907450964090b7b087b08380437652605275407385b375705484536543534150415470754070b9b08790415021913021307320321070b990b7b087908770542153b07221303210 box21109_9_gram1_run0_eq (box21109_9_gram1_run32_eq)

def box21109_9_gram1 : Tree 12 := .close 42 0x70437490746076947094607276907450964090b7b087b08380437652605275407385b375705484536543534150415470754070b9b08790415021913021307320321070b990b7b087908770542153b07221303210
theorem box21109_9_gram1_checked : box21109_9_gram1.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box21109_9_gram1_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
