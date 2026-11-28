module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12902Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12902Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12902 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12902_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12902Pattern row12902Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box12902_1_start : Option (Grid 12) := box12902_1_startRows.map Grid.ofRows
private theorem box12902_1_start_eq : (some (angleStart row12902Pattern row12902Cuts (204526754952379, 205265626766245))) = box12902_1_start := by decide +kernel

private def box12902_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_1_start.bind (run row12902Orientation.signs 32 0x603232616031213061203210217660847263603276a14061326072306130608460327061406132606130213084a9a894a8647063603276a1603140313260613084a9a894a8646032436160313260613084a9a864603260313260613084a961a4a86464a36032))).map Grid.toRows)
private def box12902_1_gram0_run0 : Option (Grid 12) := box12902_1_gram0_run0Rows.map Grid.ofRows
private theorem box12902_1_gram0_run0_eq : (box12902_1_start.bind (run row12902Orientation.signs 32 0x603232616031213061203210217660847263603276a14061326072306130608460327061406132606130213084a9a894a8647063603276a1603140313260613084a9a894a8646032436160313260613084a9a864603260313260613084a961a4a86464a36032)) = box12902_1_gram0_run0 := by decide +kernel

private def box12902_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_1_gram0_run0.bind (run row12902Orientation.signs 19 0x603232616031213061203210217660847263603276a140613260723061306084603270614061))).map Grid.toRows)
private def box12902_1_gram0_run32 : Option (Grid 12) := box12902_1_gram0_run32Rows.map Grid.ofRows
private theorem box12902_1_gram0_run32_eq : (box12902_1_gram0_run0.bind (run row12902Orientation.signs 19 0x603232616031213061203210217660847263603276a140613260723061306084603270614061)) = box12902_1_gram0_run32 := by decide +kernel

private theorem box12902_1_gram0_run : box12902_1_start.bind (run row12902Orientation.signs 51 0x603232616031213061203210217660847263603276a14061326072306130608460327061406132606130213084a9a894a8647063603276a1603140313260613084a9a894a8646032436160313260613084a9a864603260313260613084a961a4a86464a36032) = box12902_1_gram0_run32 :=
  run_from_eq row12902Orientation.signs 32 19 0x603232616031213061203210217660847263603276a14061326072306130608460327061406132606130213084a9a894a8647063603276a1603140313260613084a9a894a8646032436160313260613084a9a864603260313260613084a961a4a86464a36032 box12902_1_gram0_run0_eq (box12902_1_gram0_run32_eq)

def box12902_1_gram0 : Tree 12 := .close 51 0x603232616031213061203210217660847263603276a14061326072306130608460327061406132606130213084a9a894a8647063603276a1603140313260613084a9a894a8646032436160313260613084a9a864603260313260613084a961a4a86464a36032
private theorem box12902_1_gram0_checked : box12902_1_gram0.checkToFrom row12902Orientation.signs (fun _ => false) box12902_1_start = true :=
  Tree.checkToFrom_close_eq box12902_1_gram0_run (by decide +kernel)

def box12902_1 : CoherenceTree 12 := .box box12902_1_gram0

theorem box12902_1_checked : box12902_1.withAngles row12902Pattern row12902Orientation.signs row12902Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12902Pattern) (s := row12902Orientation.signs) (cuts := row12902Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box12902_1_gram0)
    box12902_1_start_eq box12902_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
