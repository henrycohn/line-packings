module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14461Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14461Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14461 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14461_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14461Pattern row14461Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box14461_1_start : Option (Grid 12) := box14461_1_startRows.map Grid.ofRows
private theorem box14461_1_start_eq : (some (angleStart row14461Pattern row14461Cuts (205265626766245, 206004498580110))) = box14461_1_start := by decide +kernel

private def box14461_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14461_1_start.bind (run row14461Orientation.signs 32 0x706370535062605276a1613063b975b8b897b6976197609465b364b3b653605276a1b94061306520431060b9b6976197b097b6a4a184508465b354b35493603276a14081a87184903260b94061306497b6a461946094a18495b37483b653b04380436032849032604310a8b76497b387ba8476837483408184904310b897b697b097b893b05343814081))).map Grid.toRows)
private def box14461_1_gram0_run0 : Option (Grid 12) := box14461_1_gram0_run0Rows.map Grid.ofRows
private theorem box14461_1_gram0_run0_eq : (box14461_1_start.bind (run row14461Orientation.signs 32 0x706370535062605276a1613063b975b8b897b6976197609465b364b3b653605276a1b94061306520431060b9b6976197b097b6a4a184508465b354b35493603276a14081a87184903260b94061306497b6a461946094a18495b37483b653b04380436032849032604310a8b76497b387ba8476837483408184904310b897b697b097b893b05343814081)) = box14461_1_gram0_run0 := by decide +kernel

private def box14461_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14461_1_gram0_run0.bind (run row14461Orientation.signs 32 0x706370535062605276a1613063b975b8b897b6976197609465b364b3b653605276a1b94061306520431060b9b6976197b097b6a4a184508465b354b35493603276a14081a87184903260))).map Grid.toRows)
private def box14461_1_gram0_run32 : Option (Grid 12) := box14461_1_gram0_run32Rows.map Grid.ofRows
private theorem box14461_1_gram0_run32_eq : (box14461_1_gram0_run0.bind (run row14461Orientation.signs 32 0x706370535062605276a1613063b975b8b897b6976197609465b364b3b653605276a1b94061306520431060b9b6976197b097b6a4a184508465b354b35493603276a14081a87184903260)) = box14461_1_gram0_run32 := by decide +kernel

private def box14461_1_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14461_1_gram0_run32.bind (run row14461Orientation.signs 5 0x706370535062605276a1))).map Grid.toRows)
private def box14461_1_gram0_run64 : Option (Grid 12) := box14461_1_gram0_run64Rows.map Grid.ofRows
private theorem box14461_1_gram0_run64_eq : (box14461_1_gram0_run32.bind (run row14461Orientation.signs 5 0x706370535062605276a1)) = box14461_1_gram0_run64 := by decide +kernel

private theorem box14461_1_gram0_run : box14461_1_start.bind (run row14461Orientation.signs 69 0x706370535062605276a1613063b975b8b897b6976197609465b364b3b653605276a1b94061306520431060b9b6976197b097b6a4a184508465b354b35493603276a14081a87184903260b94061306497b6a461946094a18495b37483b653b04380436032849032604310a8b76497b387ba8476837483408184904310b897b697b097b893b05343814081) = box14461_1_gram0_run64 :=
  run_from_eq row14461Orientation.signs 32 37 0x706370535062605276a1613063b975b8b897b6976197609465b364b3b653605276a1b94061306520431060b9b6976197b097b6a4a184508465b354b35493603276a14081a87184903260b94061306497b6a461946094a18495b37483b653b04380436032849032604310a8b76497b387ba8476837483408184904310b897b697b097b893b05343814081 box14461_1_gram0_run0_eq (run_from_eq row14461Orientation.signs 32 5 0x706370535062605276a1613063b975b8b897b6976197609465b364b3b653605276a1b94061306520431060b9b6976197b097b6a4a184508465b354b35493603276a14081a87184903260 box14461_1_gram0_run32_eq (box14461_1_gram0_run64_eq))

def box14461_1_gram0 : Tree 12 := .close 69 0x706370535062605276a1613063b975b8b897b6976197609465b364b3b653605276a1b94061306520431060b9b6976197b097b6a4a184508465b354b35493603276a14081a87184903260b94061306497b6a461946094a18495b37483b653b04380436032849032604310a8b76497b387ba8476837483408184904310b897b697b097b893b05343814081
private theorem box14461_1_gram0_checked : box14461_1_gram0.checkToFrom row14461Orientation.signs (fun _ => false) box14461_1_start = true :=
  Tree.checkToFrom_close_eq box14461_1_gram0_run (by decide +kernel)

def box14461_1 : CoherenceTree 12 := .box box14461_1_gram0

theorem box14461_1_checked : box14461_1.withAngles row14461Pattern row14461Orientation.signs row14461Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14461Pattern) (s := row14461Orientation.signs) (cuts := row14461Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box14461_1_gram0)
    box14461_1_start_eq box14461_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
