module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.Bounds

/-! # Gram checks for row 8141 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram25_left.bind (run row8141Orientation.signs 32 0x908598645092905292519641904180419231403151902190431032105198509896b780959864916490419031403121905120431076b9509896b780749142924190418041403121904310921076b99864504240919641924190419031))).map Grid.toRows)
private def box8141_13_gram26_run0 : Option (Grid 12) := box8141_13_gram26_run0Rows.map Grid.ofRows
private theorem box8141_13_gram26_run0_eq : (box8141_13_gram25_left.bind (run row8141Orientation.signs 32 0x908598645092905292519641904180419231403151902190431032105198509896b780959864916490419031403121905120431076b9509896b780749142924190418041403121904310921076b99864504240919641924190419031)) = box8141_13_gram26_run0 := by decide +kernel

private def box8141_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram26_run0.bind (run row8141Orientation.signs 14 0x90859864509290529251964190418041923140315190219043103210))).map Grid.toRows)
private def box8141_13_gram26_run32 : Option (Grid 12) := box8141_13_gram26_run32Rows.map Grid.ofRows
private theorem box8141_13_gram26_run32_eq : (box8141_13_gram26_run0.bind (run row8141Orientation.signs 14 0x90859864509290529251964190418041923140315190219043103210)) = box8141_13_gram26_run32 := by decide +kernel

private theorem box8141_13_gram26_run : box8141_13_gram25_left.bind (run row8141Orientation.signs 46 0x908598645092905292519641904180419231403151902190431032105198509896b780959864916490419031403121905120431076b9509896b780749142924190418041403121904310921076b99864504240919641924190419031) = box8141_13_gram26_run32 :=
  run_from_eq row8141Orientation.signs 32 14 0x908598645092905292519641904180419231403151902190431032105198509896b780959864916490419031403121905120431076b9509896b780749142924190418041403121904310921076b99864504240919641924190419031 box8141_13_gram26_run0_eq (box8141_13_gram26_run32_eq)

def box8141_13_gram26 : Tree 12 := .close 46 0x908598645092905292519641904180419231403151902190431032105198509896b780959864916490419031403121905120431076b9509896b780749142924190418041403121904310921076b99864504240919641924190419031
theorem box8141_13_gram26_checked : box8141_13_gram26.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram26_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
