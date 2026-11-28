module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part74.Row20822Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part74.Row20822Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20822 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box20822_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20822Pattern row20822Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box20822_1_start : Option (Grid 12) := box20822_1_startRows.map Grid.ofRows
private theorem box20822_1_start_eq : (some (angleStart row20822Pattern row20822Cuts (204526754952379, 205265626766245))) = box20822_1_start := by decide +kernel

private def box20822_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_1_start.bind (run row20822Orientation.signs 19 0x6152653221303210b398b983215321303210215321303210215321303210b397215321303210))).map Grid.toRows)
private def box20822_1_gram0_run0 : Option (Grid 12) := box20822_1_gram0_run0Rows.map Grid.ofRows
private theorem box20822_1_gram0_run0_eq : (box20822_1_start.bind (run row20822Orientation.signs 19 0x6152653221303210b398b983215321303210215321303210215321303210b397215321303210)) = box20822_1_gram0_run0 := by decide +kernel

private theorem box20822_1_gram0_run : box20822_1_start.bind (run row20822Orientation.signs 19 0x6152653221303210b398b983215321303210215321303210215321303210b397215321303210) = box20822_1_gram0_run0 :=
  box20822_1_gram0_run0_eq

private def box20822_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_1_gram0_run0 0 0 1 9 (165919309807495) false).map Grid.toRows)
private def box20822_1_gram0_left : Option (Grid 12) := box20822_1_gram0_leftRows.map Grid.ofRows
private theorem box20822_1_gram0_left_eq : splitChild? row20822Orientation.signs box20822_1_gram0_run0 0 0 1 9 (165919309807495) false = box20822_1_gram0_left := by decide +kernel

private def box20822_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_1_gram0_run0 0 0 1 9 (165919309807495) true).map Grid.toRows)
private def box20822_1_gram0_right : Option (Grid 12) := box20822_1_gram0_rightRows.map Grid.ofRows
private theorem box20822_1_gram0_right_eq : splitChild? row20822Orientation.signs box20822_1_gram0_run0 0 0 1 9 (165919309807495) true = box20822_1_gram0_right := by decide +kernel

private def box20822_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_1_gram0_left.bind (run row20822Orientation.signs 25 0x21602130612032106194609421634081643184906194613260326481438140813210619464a3819321534391903121303210))).map Grid.toRows)
private def box20822_1_gram1_run0 : Option (Grid 12) := box20822_1_gram1_run0Rows.map Grid.ofRows
private theorem box20822_1_gram1_run0_eq : (box20822_1_gram0_left.bind (run row20822Orientation.signs 25 0x21602130612032106194609421634081643184906194613260326481438140813210619464a3819321534391903121303210)) = box20822_1_gram1_run0 := by decide +kernel

private theorem box20822_1_gram1_run : box20822_1_gram0_left.bind (run row20822Orientation.signs 25 0x21602130612032106194609421634081643184906194613260326481438140813210619464a3819321534391903121303210) = box20822_1_gram1_run0 :=
  box20822_1_gram1_run0_eq

def box20822_1_gram1 : Tree 12 := .close 25 0x21602130612032106194609421634081643184906194613260326481438140813210619464a3819321534391903121303210
private theorem box20822_1_gram1_checked : box20822_1_gram1.checkToFrom row20822Orientation.signs (fun _ => false) box20822_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box20822_1_gram1_run (by decide +kernel)

private def box20822_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_1_gram0_right.bind (run row20822Orientation.signs 32 0x61945463648161946481619465326132603264815021864021303210b98321303210b3986194b9832153648143818490864021303210b3986194b9832153613260324081849021303210b3988193b983645321534391903121303210))).map Grid.toRows)
private def box20822_1_gram2_run0 : Option (Grid 12) := box20822_1_gram2_run0Rows.map Grid.ofRows
private theorem box20822_1_gram2_run0_eq : (box20822_1_gram0_right.bind (run row20822Orientation.signs 32 0x61945463648161946481619465326132603264815021864021303210b98321303210b3986194b9832153648143818490864021303210b3986194b9832153613260324081849021303210b3988193b983645321534391903121303210)) = box20822_1_gram2_run0 := by decide +kernel

private def box20822_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_1_gram2_run0.bind (run row20822Orientation.signs 14 0x61945463648161946481619465326132603264815021864021303210))).map Grid.toRows)
private def box20822_1_gram2_run32 : Option (Grid 12) := box20822_1_gram2_run32Rows.map Grid.ofRows
private theorem box20822_1_gram2_run32_eq : (box20822_1_gram2_run0.bind (run row20822Orientation.signs 14 0x61945463648161946481619465326132603264815021864021303210)) = box20822_1_gram2_run32 := by decide +kernel

private theorem box20822_1_gram2_run : box20822_1_gram0_right.bind (run row20822Orientation.signs 46 0x61945463648161946481619465326132603264815021864021303210b98321303210b3986194b9832153648143818490864021303210b3986194b9832153613260324081849021303210b3988193b983645321534391903121303210) = box20822_1_gram2_run32 :=
  run_from_eq row20822Orientation.signs 32 14 0x61945463648161946481619465326132603264815021864021303210b98321303210b3986194b9832153648143818490864021303210b3986194b9832153613260324081849021303210b3988193b983645321534391903121303210 box20822_1_gram2_run0_eq (box20822_1_gram2_run32_eq)

private def box20822_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_1_gram2_run32 0 0 1 7 (42632400329542) false).map Grid.toRows)
private def box20822_1_gram2_left : Option (Grid 12) := box20822_1_gram2_leftRows.map Grid.ofRows
private theorem box20822_1_gram2_left_eq : splitChild? row20822Orientation.signs box20822_1_gram2_run32 0 0 1 7 (42632400329542) false = box20822_1_gram2_left := by decide +kernel

private def box20822_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_1_gram2_run32 0 0 1 7 (42632400329542) true).map Grid.toRows)
private def box20822_1_gram2_right : Option (Grid 12) := box20822_1_gram2_rightRows.map Grid.ofRows
private theorem box20822_1_gram2_right_eq : splitChild? row20822Orientation.signs box20822_1_gram2_run32 0 0 1 7 (42632400329542) true = box20822_1_gram2_right := by decide +kernel

private def box20822_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_1_gram2_left.bind (run row20822Orientation.signs 32 0x71b881b787b5b175756376a1854175b96194a18454636481a87195719541b980864075b9a8b7b0976194a184546364814381ba71a871957195418490b980864075b995b875b8a8b7b197b0976194a17454637481648143814081ba718490b980864074308510b197b097619460949783807364819541873170318640))).map Grid.toRows)
private def box20822_1_gram3_run0 : Option (Grid 12) := box20822_1_gram3_run0Rows.map Grid.ofRows
private theorem box20822_1_gram3_run0_eq : (box20822_1_gram2_left.bind (run row20822Orientation.signs 32 0x71b881b787b5b175756376a1854175b96194a18454636481a87195719541b980864075b9a8b7b0976194a184546364814381ba71a871957195418490b980864075b995b875b8a8b7b197b0976194a17454637481648143814081ba718490b980864074308510b197b097619460949783807364819541873170318640)) = box20822_1_gram3_run0 := by decide +kernel

private def box20822_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_1_gram3_run0.bind (run row20822Orientation.signs 30 0x71b881b787b5b175756376a1854175b96194a18454636481a87195719541b980864075b9a8b7b0976194a184546364814381ba71a871957195418490))).map Grid.toRows)
private def box20822_1_gram3_run32 : Option (Grid 12) := box20822_1_gram3_run32Rows.map Grid.ofRows
private theorem box20822_1_gram3_run32_eq : (box20822_1_gram3_run0.bind (run row20822Orientation.signs 30 0x71b881b787b5b175756376a1854175b96194a18454636481a87195719541b980864075b9a8b7b0976194a184546364814381ba71a871957195418490)) = box20822_1_gram3_run32 := by decide +kernel

private theorem box20822_1_gram3_run : box20822_1_gram2_left.bind (run row20822Orientation.signs 62 0x71b881b787b5b175756376a1854175b96194a18454636481a87195719541b980864075b9a8b7b0976194a184546364814381ba71a871957195418490b980864075b995b875b8a8b7b197b0976194a17454637481648143814081ba718490b980864074308510b197b097619460949783807364819541873170318640) = box20822_1_gram3_run32 :=
  run_from_eq row20822Orientation.signs 32 30 0x71b881b787b5b175756376a1854175b96194a18454636481a87195719541b980864075b9a8b7b0976194a184546364814381ba71a871957195418490b980864075b995b875b8a8b7b197b0976194a17454637481648143814081ba718490b980864074308510b197b097619460949783807364819541873170318640 box20822_1_gram3_run0_eq (box20822_1_gram3_run32_eq)

def box20822_1_gram3 : Tree 12 := .close 62 0x71b881b787b5b175756376a1854175b96194a18454636481a87195719541b980864075b9a8b7b0976194a184546364814381ba71a871957195418490b980864075b995b875b8a8b7b197b0976194a17454637481648143814081ba718490b980864074308510b197b097619460949783807364819541873170318640
private theorem box20822_1_gram3_checked : box20822_1_gram3.checkToFrom row20822Orientation.signs (fun _ => false) box20822_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box20822_1_gram3_run (by decide +kernel)

private def box20822_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_1_gram2_right.bind (run row20822Orientation.signs 31 0x3120327621766173726376a176a4a18474a1a871a861a8b7a184ba71a861a8b7a184b193ba71b180b398a8b7b097a871b9807230b097a1747481ba717031))).map Grid.toRows)
private def box20822_1_gram4_run0 : Option (Grid 12) := box20822_1_gram4_run0Rows.map Grid.ofRows
private theorem box20822_1_gram4_run0_eq : (box20822_1_gram2_right.bind (run row20822Orientation.signs 31 0x3120327621766173726376a176a4a18474a1a871a861a8b7a184ba71a861a8b7a184b193ba71b180b398a8b7b097a871b9807230b097a1747481ba717031)) = box20822_1_gram4_run0 := by decide +kernel

private theorem box20822_1_gram4_run : box20822_1_gram2_right.bind (run row20822Orientation.signs 31 0x3120327621766173726376a176a4a18474a1a871a861a8b7a184ba71a861a8b7a184b193ba71b180b398a8b7b097a871b9807230b097a1747481ba717031) = box20822_1_gram4_run0 :=
  box20822_1_gram4_run0_eq

def box20822_1_gram4 : Tree 12 := .close 31 0x3120327621766173726376a176a4a18474a1a871a861a8b7a184ba71a861a8b7a184b193ba71b180b398a8b7b097a871b9807230b097a1747481ba717031
private theorem box20822_1_gram4_checked : box20822_1_gram4.checkToFrom row20822Orientation.signs (fun _ => false) box20822_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box20822_1_gram4_run (by decide +kernel)

def box20822_1_gram2 : Tree 12 := .split 46 0x61945463648161946481619465326132603264815021864021303210b98321303210b3986194b9832153648143818490864021303210b3986194b9832153613260324081849021303210b3988193b983645321534391903121303210 1 7 (42632400329542) box20822_1_gram3 box20822_1_gram4
private theorem box20822_1_gram2_checked : box20822_1_gram2.checkToFrom row20822Orientation.signs (fun _ => false) box20822_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box20822_1_gram2_run box20822_1_gram2_left_eq box20822_1_gram2_right_eq box20822_1_gram3_checked box20822_1_gram4_checked

def box20822_1_gram0 : Tree 12 := .split 19 0x6152653221303210b398b983215321303210215321303210215321303210b397215321303210 1 9 (165919309807495) box20822_1_gram1 box20822_1_gram2
private theorem box20822_1_gram0_checked : box20822_1_gram0.checkToFrom row20822Orientation.signs (fun _ => false) box20822_1_start = true :=
  Tree.checkToFrom_split_eq box20822_1_gram0_run box20822_1_gram0_left_eq box20822_1_gram0_right_eq box20822_1_gram1_checked box20822_1_gram2_checked

def box20822_1 : CoherenceTree 12 := .box box20822_1_gram0

theorem box20822_1_checked : box20822_1.withAngles row20822Pattern row20822Orientation.signs row20822Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20822Pattern) (s := row20822Orientation.signs) (cuts := row20822Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box20822_1_gram0)
    box20822_1_start_eq box20822_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
