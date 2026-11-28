module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13224 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13224_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13224Pattern row13224Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box13224_1_start : Option (Grid 12) := box13224_1_startRows.map Grid.ofRows
private theorem box13224_1_start_eq : (some (angleStart row13224Pattern row13224Cuts (205265626766245, 206004498580110))) = box13224_1_start := by decide +kernel

private def box13224_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_1_start.bind (run row13224Orientation.signs 16 0x84a9a894a864537184a95197a86484a9a5b751b7403175b943a661a4a86464a3))).map Grid.toRows)
private def box13224_1_gram0_run0 : Option (Grid 12) := box13224_1_gram0_run0Rows.map Grid.ofRows
private theorem box13224_1_gram0_run0_eq : (box13224_1_start.bind (run row13224Orientation.signs 16 0x84a9a894a864537184a95197a86484a9a5b751b7403175b943a661a4a86464a3)) = box13224_1_gram0_run0 := by decide +kernel

private theorem box13224_1_gram0_run : box13224_1_start.bind (run row13224Orientation.signs 16 0x84a9a894a864537184a95197a86484a9a5b751b7403175b943a661a4a86464a3) = box13224_1_gram0_run0 :=
  box13224_1_gram0_run0_eq

private def box13224_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_1_gram0_run0 0 0 3 9 (119808678094994) false).map Grid.toRows)
private def box13224_1_gram0_left : Option (Grid 12) := box13224_1_gram0_leftRows.map Grid.ofRows
private theorem box13224_1_gram0_left_eq : splitChild? row13224Orientation.signs box13224_1_gram0_run0 0 0 3 9 (119808678094994) false = box13224_1_gram0_left := by decide +kernel

private def box13224_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_1_gram0_run0 0 0 3 9 (119808678094994) true).map Grid.toRows)
private def box13224_1_gram0_right : Option (Grid 12) := box13224_1_gram0_rightRows.map Grid.ofRows
private theorem box13224_1_gram0_right_eq : splitChild? row13224Orientation.signs box13224_1_gram0_run0 0 0 3 9 (119808678094994) true = box13224_1_gram0_right := by decide +kernel

private def box13224_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_1_gram0_left.bind (run row13224Orientation.signs 32 0x652050b965a96098b097a586b09570959075a8949643506260324391a57165719031326084a993b7b395b3759175a8946084a864517376a1613084a95398a8946084a86460323260))).map Grid.toRows)
private def box13224_1_gram1_run0 : Option (Grid 12) := box13224_1_gram1_run0Rows.map Grid.ofRows
private theorem box13224_1_gram1_run0_eq : (box13224_1_gram0_left.bind (run row13224Orientation.signs 32 0x652050b965a96098b097a586b09570959075a8949643506260324391a57165719031326084a993b7b395b3759175a8946084a864517376a1613084a95398a8946084a86460323260)) = box13224_1_gram1_run0 := by decide +kernel

private def box13224_1_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_1_gram1_run0.bind (run row13224Orientation.signs 4 0x652050b965a96098))).map Grid.toRows)
private def box13224_1_gram1_run32 : Option (Grid 12) := box13224_1_gram1_run32Rows.map Grid.ofRows
private theorem box13224_1_gram1_run32_eq : (box13224_1_gram1_run0.bind (run row13224Orientation.signs 4 0x652050b965a96098)) = box13224_1_gram1_run32 := by decide +kernel

private theorem box13224_1_gram1_run : box13224_1_gram0_left.bind (run row13224Orientation.signs 36 0x652050b965a96098b097a586b09570959075a8949643506260324391a57165719031326084a993b7b395b3759175a8946084a864517376a1613084a95398a8946084a86460323260) = box13224_1_gram1_run32 :=
  run_from_eq row13224Orientation.signs 32 4 0x652050b965a96098b097a586b09570959075a8949643506260324391a57165719031326084a993b7b395b3759175a8946084a864517376a1613084a95398a8946084a86460323260 box13224_1_gram1_run0_eq (box13224_1_gram1_run32_eq)

def box13224_1_gram1 : Tree 12 := .close 36 0x652050b965a96098b097a586b09570959075a8949643506260324391a57165719031326084a993b7b395b3759175a8946084a864517376a1613084a95398a8946084a86460323260
private theorem box13224_1_gram1_checked : box13224_1_gram1.checkToFrom row13224Orientation.signs (fun _ => false) box13224_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box13224_1_gram1_run (by decide +kernel)

private def box13224_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_1_gram0_right.bind (run row13224Orientation.signs 30 0x84a96597a89476a16130213084a9a8946084a86484a9a894a8646032326084a9a8946084a8646032326084a9a8946084a864603284a9a894a86496a3))).map Grid.toRows)
private def box13224_1_gram2_run0 : Option (Grid 12) := box13224_1_gram2_run0Rows.map Grid.ofRows
private theorem box13224_1_gram2_run0_eq : (box13224_1_gram0_right.bind (run row13224Orientation.signs 30 0x84a96597a89476a16130213084a9a8946084a86484a9a894a8646032326084a9a8946084a8646032326084a9a8946084a864603284a9a894a86496a3)) = box13224_1_gram2_run0 := by decide +kernel

private theorem box13224_1_gram2_run : box13224_1_gram0_right.bind (run row13224Orientation.signs 30 0x84a96597a89476a16130213084a9a8946084a86484a9a894a8646032326084a9a8946084a8646032326084a9a8946084a864603284a9a894a86496a3) = box13224_1_gram2_run0 :=
  box13224_1_gram2_run0_eq

private def box13224_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_1_gram2_run0 0 0 3 4 (72656677460968) false).map Grid.toRows)
private def box13224_1_gram2_left : Option (Grid 12) := box13224_1_gram2_leftRows.map Grid.ofRows
private theorem box13224_1_gram2_left_eq : splitChild? row13224Orientation.signs box13224_1_gram2_run0 0 0 3 4 (72656677460968) false = box13224_1_gram2_left := by decide +kernel

private def box13224_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_1_gram2_run0 0 0 3 4 (72656677460968) true).map Grid.toRows)
private def box13224_1_gram2_right : Option (Grid 12) := box13224_1_gram2_rightRows.map Grid.ofRows
private theorem box13224_1_gram2_right_eq : splitChild? row13224Orientation.signs box13224_1_gram2_run0 0 0 3 4 (72656677460968) true = box13224_1_gram2_right := by decide +kernel

private def box13224_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_1_gram2_left.bind (run row13224Orientation.signs 32 0x6321215021306120321021767263604351625062603276a1406172513260215072306130213051206597709596a460435062603276a1406196419041603132606130638491439043604340614031))).map Grid.toRows)
private def box13224_1_gram3_run0 : Option (Grid 12) := box13224_1_gram3_run0Rows.map Grid.ofRows
private theorem box13224_1_gram3_run0_eq : (box13224_1_gram2_left.bind (run row13224Orientation.signs 32 0x6321215021306120321021767263604351625062603276a1406172513260215072306130213051206597709596a460435062603276a1406196419041603132606130638491439043604340614031)) = box13224_1_gram3_run0 := by decide +kernel

private def box13224_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_1_gram3_run0.bind (run row13224Orientation.signs 7 0x6321215021306120321021767263))).map Grid.toRows)
private def box13224_1_gram3_run32 : Option (Grid 12) := box13224_1_gram3_run32Rows.map Grid.ofRows
private theorem box13224_1_gram3_run32_eq : (box13224_1_gram3_run0.bind (run row13224Orientation.signs 7 0x6321215021306120321021767263)) = box13224_1_gram3_run32 := by decide +kernel

private theorem box13224_1_gram3_run : box13224_1_gram2_left.bind (run row13224Orientation.signs 39 0x6321215021306120321021767263604351625062603276a1406172513260215072306130213051206597709596a460435062603276a1406196419041603132606130638491439043604340614031) = box13224_1_gram3_run32 :=
  run_from_eq row13224Orientation.signs 32 7 0x6321215021306120321021767263604351625062603276a1406172513260215072306130213051206597709596a460435062603276a1406196419041603132606130638491439043604340614031 box13224_1_gram3_run0_eq (box13224_1_gram3_run32_eq)

def box13224_1_gram3 : Tree 12 := .close 39 0x6321215021306120321021767263604351625062603276a1406172513260215072306130213051206597709596a460435062603276a1406196419041603132606130638491439043604340614031
private theorem box13224_1_gram3_checked : box13224_1_gram3.checkToFrom row13224Orientation.signs (fun _ => false) box13224_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box13224_1_gram3_run (by decide +kernel)

private def box13224_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_1_gram2_right.bind (run row13224Orientation.signs 8 0x60436032436163416130632060844031))).map Grid.toRows)
private def box13224_1_gram4_run0 : Option (Grid 12) := box13224_1_gram4_run0Rows.map Grid.ofRows
private theorem box13224_1_gram4_run0_eq : (box13224_1_gram2_right.bind (run row13224Orientation.signs 8 0x60436032436163416130632060844031)) = box13224_1_gram4_run0 := by decide +kernel

private theorem box13224_1_gram4_run : box13224_1_gram2_right.bind (run row13224Orientation.signs 8 0x60436032436163416130632060844031) = box13224_1_gram4_run0 :=
  box13224_1_gram4_run0_eq

def box13224_1_gram4 : Tree 12 := .close 8 0x60436032436163416130632060844031
private theorem box13224_1_gram4_checked : box13224_1_gram4.checkToFrom row13224Orientation.signs (fun _ => false) box13224_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box13224_1_gram4_run (by decide +kernel)

def box13224_1_gram2 : Tree 12 := .split 30 0x84a96597a89476a16130213084a9a8946084a86484a9a894a8646032326084a9a8946084a8646032326084a9a8946084a864603284a9a894a86496a3 3 4 (72656677460968) box13224_1_gram3 box13224_1_gram4
private theorem box13224_1_gram2_checked : box13224_1_gram2.checkToFrom row13224Orientation.signs (fun _ => false) box13224_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box13224_1_gram2_run box13224_1_gram2_left_eq box13224_1_gram2_right_eq box13224_1_gram3_checked box13224_1_gram4_checked

def box13224_1_gram0 : Tree 12 := .split 16 0x84a9a894a864537184a95197a86484a9a5b751b7403175b943a661a4a86464a3 3 9 (119808678094994) box13224_1_gram1 box13224_1_gram2
private theorem box13224_1_gram0_checked : box13224_1_gram0.checkToFrom row13224Orientation.signs (fun _ => false) box13224_1_start = true :=
  Tree.checkToFrom_split_eq box13224_1_gram0_run box13224_1_gram0_left_eq box13224_1_gram0_right_eq box13224_1_gram1_checked box13224_1_gram2_checked

def box13224_1 : CoherenceTree 12 := .box box13224_1_gram0

theorem box13224_1_checked : box13224_1.withAngles row13224Pattern row13224Orientation.signs row13224Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13224Pattern) (s := row13224Orientation.signs) (cuts := row13224Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box13224_1_gram0)
    box13224_1_start_eq box13224_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
