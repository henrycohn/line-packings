module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22836 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22836_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22836Pattern row22836Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box22836_2_start : Option (Grid 12) := box22836_2_startRows.map Grid.ofRows
private theorem box22836_2_start_eq : (some (angleStart row22836Pattern row22836Cuts (206004498580110, 206373934487043))) = box22836_2_start := by decide +kernel

private def box22836_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_2_start.bind (run row22836Orientation.signs 4 0x2153a06254817351))).map Grid.toRows)
private def box22836_2_gram0_run0 : Option (Grid 12) := box22836_2_gram0_run0Rows.map Grid.ofRows
private theorem box22836_2_gram0_run0_eq : (box22836_2_start.bind (run row22836Orientation.signs 4 0x2153a06254817351)) = box22836_2_gram0_run0 := by decide +kernel

private theorem box22836_2_gram0_run : box22836_2_start.bind (run row22836Orientation.signs 4 0x2153a06254817351) = box22836_2_gram0_run0 :=
  box22836_2_gram0_run0_eq

private def box22836_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_2_gram0_run0 0 0 3 4 (138239541438336) false).map Grid.toRows)
private def box22836_2_gram0_left : Option (Grid 12) := box22836_2_gram0_leftRows.map Grid.ofRows
private theorem box22836_2_gram0_left_eq : splitChild? row22836Orientation.signs box22836_2_gram0_run0 0 0 3 4 (138239541438336) false = box22836_2_gram0_left := by decide +kernel

private def box22836_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_2_gram0_run0 0 0 3 4 (138239541438336) true).map Grid.toRows)
private def box22836_2_gram0_right : Option (Grid 12) := box22836_2_gram0_rightRows.map Grid.ofRows
private theorem box22836_2_gram0_right_eq : splitChild? row22836Orientation.signs box22836_2_gram0_run0 0 0 3 4 (138239541438336) true = box22836_2_gram0_right := by decide +kernel

private def box22836_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_2_gram0_left.bind (run row22836Orientation.signs 32 0xb3a842a7a273654363522130321063a9a3b8b3a8215321303210a3b8b3a8215365432130321063a9a3b8b3a82153b37573203210a3b876a470949764215364902130321076a440316490b3a8438553415431))).map Grid.toRows)
private def box22836_2_gram1_run0 : Option (Grid 12) := box22836_2_gram1_run0Rows.map Grid.ofRows
private theorem box22836_2_gram1_run0_eq : (box22836_2_gram0_left.bind (run row22836Orientation.signs 32 0xb3a842a7a273654363522130321063a9a3b8b3a8215321303210a3b8b3a8215365432130321063a9a3b8b3a82153b37573203210a3b876a470949764215364902130321076a440316490b3a8438553415431)) = box22836_2_gram1_run0 := by decide +kernel

private def box22836_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_2_gram1_run0.bind (run row22836Orientation.signs 9 0xb3a842a7a273654363522130321063a9a3b8))).map Grid.toRows)
private def box22836_2_gram1_run32 : Option (Grid 12) := box22836_2_gram1_run32Rows.map Grid.ofRows
private theorem box22836_2_gram1_run32_eq : (box22836_2_gram1_run0.bind (run row22836Orientation.signs 9 0xb3a842a7a273654363522130321063a9a3b8)) = box22836_2_gram1_run32 := by decide +kernel

private theorem box22836_2_gram1_run : box22836_2_gram0_left.bind (run row22836Orientation.signs 41 0xb3a842a7a273654363522130321063a9a3b8b3a8215321303210a3b8b3a8215365432130321063a9a3b8b3a82153b37573203210a3b876a470949764215364902130321076a440316490b3a8438553415431) = box22836_2_gram1_run32 :=
  run_from_eq row22836Orientation.signs 32 9 0xb3a842a7a273654363522130321063a9a3b8b3a8215321303210a3b8b3a8215365432130321063a9a3b8b3a82153b37573203210a3b876a470949764215364902130321076a440316490b3a8438553415431 box22836_2_gram1_run0_eq (box22836_2_gram1_run32_eq)

private def box22836_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_2_gram1_run32 0 0 3 4 (106954888465726) false).map Grid.toRows)
private def box22836_2_gram1_left : Option (Grid 12) := box22836_2_gram1_leftRows.map Grid.ofRows
private theorem box22836_2_gram1_left_eq : splitChild? row22836Orientation.signs box22836_2_gram1_run32 0 0 3 4 (106954888465726) false = box22836_2_gram1_left := by decide +kernel

private def box22836_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_2_gram1_run32 0 0 3 4 (106954888465726) true).map Grid.toRows)
private def box22836_2_gram1_right : Option (Grid 12) := box22836_2_gram1_rightRows.map Grid.ofRows
private theorem box22836_2_gram1_right_eq : splitChild? row22836Orientation.signs box22836_2_gram1_run32 0 0 3 4 (106954888465726) true = box22836_2_gram1_right := by decide +kernel

private def box22836_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_2_gram1_left.bind (run row22836Orientation.signs 1 0x5483))).map Grid.toRows)
private def box22836_2_gram2_run0 : Option (Grid 12) := box22836_2_gram2_run0Rows.map Grid.ofRows
private theorem box22836_2_gram2_run0_eq : (box22836_2_gram1_left.bind (run row22836Orientation.signs 1 0x5483)) = box22836_2_gram2_run0 := by decide +kernel

private theorem box22836_2_gram2_run : box22836_2_gram1_left.bind (run row22836Orientation.signs 1 0x5483) = box22836_2_gram2_run0 :=
  box22836_2_gram2_run0_eq

def box22836_2_gram2 : Tree 12 := .close 1 0x5483
private theorem box22836_2_gram2_checked : box22836_2_gram2.checkToFrom row22836Orientation.signs (fun _ => false) box22836_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box22836_2_gram2_run (by decide +kernel)

private def box22836_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_2_gram1_right.bind (run row22836Orientation.signs 30 0xa320a3b8b3a832a7b37573a4a064a2736043607275327032a2307320321063a9a3b873b5b375739470947364a0642153756263527642423140313210))).map Grid.toRows)
private def box22836_2_gram3_run0 : Option (Grid 12) := box22836_2_gram3_run0Rows.map Grid.ofRows
private theorem box22836_2_gram3_run0_eq : (box22836_2_gram1_right.bind (run row22836Orientation.signs 30 0xa320a3b8b3a832a7b37573a4a064a2736043607275327032a2307320321063a9a3b873b5b375739470947364a0642153756263527642423140313210)) = box22836_2_gram3_run0 := by decide +kernel

private theorem box22836_2_gram3_run : box22836_2_gram1_right.bind (run row22836Orientation.signs 30 0xa320a3b8b3a832a7b37573a4a064a2736043607275327032a2307320321063a9a3b873b5b375739470947364a0642153756263527642423140313210) = box22836_2_gram3_run0 :=
  box22836_2_gram3_run0_eq

def box22836_2_gram3 : Tree 12 := .close 30 0xa320a3b8b3a832a7b37573a4a064a2736043607275327032a2307320321063a9a3b873b5b375739470947364a0642153756263527642423140313210
private theorem box22836_2_gram3_checked : box22836_2_gram3.checkToFrom row22836Orientation.signs (fun _ => false) box22836_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box22836_2_gram3_run (by decide +kernel)

def box22836_2_gram1 : Tree 12 := .split 41 0xb3a842a7a273654363522130321063a9a3b8b3a8215321303210a3b8b3a8215365432130321063a9a3b8b3a82153b37573203210a3b876a470949764215364902130321076a440316490b3a8438553415431 3 4 (106954888465726) box22836_2_gram2 box22836_2_gram3
private theorem box22836_2_gram1_checked : box22836_2_gram1.checkToFrom row22836Orientation.signs (fun _ => false) box22836_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box22836_2_gram1_run box22836_2_gram1_left_eq box22836_2_gram1_right_eq box22836_2_gram2_checked box22836_2_gram3_checked

private def box22836_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_2_gram0_right.bind (run row22836Orientation.signs 25 0x42a7a2746352615242316540213032102153502121303210976421532130321076a421536490213032102153403121303210))).map Grid.toRows)
private def box22836_2_gram4_run0 : Option (Grid 12) := box22836_2_gram4_run0Rows.map Grid.ofRows
private theorem box22836_2_gram4_run0_eq : (box22836_2_gram0_right.bind (run row22836Orientation.signs 25 0x42a7a2746352615242316540213032102153502121303210976421532130321076a421536490213032102153403121303210)) = box22836_2_gram4_run0 := by decide +kernel

private theorem box22836_2_gram4_run : box22836_2_gram0_right.bind (run row22836Orientation.signs 25 0x42a7a2746352615242316540213032102153502121303210976421532130321076a421536490213032102153403121303210) = box22836_2_gram4_run0 :=
  box22836_2_gram4_run0_eq

private def box22836_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_2_gram4_run0 0 0 3 4 (172306737962689) false).map Grid.toRows)
private def box22836_2_gram4_left : Option (Grid 12) := box22836_2_gram4_leftRows.map Grid.ofRows
private theorem box22836_2_gram4_left_eq : splitChild? row22836Orientation.signs box22836_2_gram4_run0 0 0 3 4 (172306737962689) false = box22836_2_gram4_left := by decide +kernel

private def box22836_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_2_gram4_run0 0 0 3 4 (172306737962689) true).map Grid.toRows)
private def box22836_2_gram4_right : Option (Grid 12) := box22836_2_gram4_rightRows.map Grid.ofRows
private theorem box22836_2_gram4_right_eq : splitChild? row22836Orientation.signs box22836_2_gram4_run0 0 0 3 4 (172306737962689) true = box22836_2_gram4_right := by decide +kernel

private def box22836_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_2_gram4_left.bind (run row22836Orientation.signs 4 0x4396639464724231))).map Grid.toRows)
private def box22836_2_gram5_run0 : Option (Grid 12) := box22836_2_gram5_run0Rows.map Grid.ofRows
private theorem box22836_2_gram5_run0_eq : (box22836_2_gram4_left.bind (run row22836Orientation.signs 4 0x4396639464724231)) = box22836_2_gram5_run0 := by decide +kernel

private theorem box22836_2_gram5_run : box22836_2_gram4_left.bind (run row22836Orientation.signs 4 0x4396639464724231) = box22836_2_gram5_run0 :=
  box22836_2_gram5_run0_eq

def box22836_2_gram5 : Tree 12 := .close 4 0x4396639464724231
private theorem box22836_2_gram5_checked : box22836_2_gram5.checkToFrom row22836Orientation.signs (fun _ => false) box22836_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box22836_2_gram5_run (by decide +kernel)

private def box22836_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_2_gram4_right.bind (run row22836Orientation.signs 32 0x436161b5b17571a4a194a164b1739143756271626152764265324381423164902160813061307320651063a961a9b3a842a773a4a394a1947094a274a164a193619391839843914380434031))).map Grid.toRows)
private def box22836_2_gram6_run0 : Option (Grid 12) := box22836_2_gram6_run0Rows.map Grid.ofRows
private theorem box22836_2_gram6_run0_eq : (box22836_2_gram4_right.bind (run row22836Orientation.signs 32 0x436161b5b17571a4a194a164b1739143756271626152764265324381423164902160813061307320651063a961a9b3a842a773a4a394a1947094a274a164a193619391839843914380434031)) = box22836_2_gram6_run0 := by decide +kernel

private def box22836_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_2_gram6_run0.bind (run row22836Orientation.signs 6 0x436161b5b17571a4a194a164))).map Grid.toRows)
private def box22836_2_gram6_run32 : Option (Grid 12) := box22836_2_gram6_run32Rows.map Grid.ofRows
private theorem box22836_2_gram6_run32_eq : (box22836_2_gram6_run0.bind (run row22836Orientation.signs 6 0x436161b5b17571a4a194a164)) = box22836_2_gram6_run32 := by decide +kernel

private theorem box22836_2_gram6_run : box22836_2_gram4_right.bind (run row22836Orientation.signs 38 0x436161b5b17571a4a194a164b1739143756271626152764265324381423164902160813061307320651063a961a9b3a842a773a4a394a1947094a274a164a193619391839843914380434031) = box22836_2_gram6_run32 :=
  run_from_eq row22836Orientation.signs 32 6 0x436161b5b17571a4a194a164b1739143756271626152764265324381423164902160813061307320651063a961a9b3a842a773a4a394a1947094a274a164a193619391839843914380434031 box22836_2_gram6_run0_eq (box22836_2_gram6_run32_eq)

def box22836_2_gram6 : Tree 12 := .close 38 0x436161b5b17571a4a194a164b1739143756271626152764265324381423164902160813061307320651063a961a9b3a842a773a4a394a1947094a274a164a193619391839843914380434031
private theorem box22836_2_gram6_checked : box22836_2_gram6.checkToFrom row22836Orientation.signs (fun _ => false) box22836_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box22836_2_gram6_run (by decide +kernel)

def box22836_2_gram4 : Tree 12 := .split 25 0x42a7a2746352615242316540213032102153502121303210976421532130321076a421536490213032102153403121303210 3 4 (172306737962689) box22836_2_gram5 box22836_2_gram6
private theorem box22836_2_gram4_checked : box22836_2_gram4.checkToFrom row22836Orientation.signs (fun _ => false) box22836_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box22836_2_gram4_run box22836_2_gram4_left_eq box22836_2_gram4_right_eq box22836_2_gram5_checked box22836_2_gram6_checked

def box22836_2_gram0 : Tree 12 := .split 4 0x2153a06254817351 3 4 (138239541438336) box22836_2_gram1 box22836_2_gram4
private theorem box22836_2_gram0_checked : box22836_2_gram0.checkToFrom row22836Orientation.signs (fun _ => false) box22836_2_start = true :=
  Tree.checkToFrom_split_eq box22836_2_gram0_run box22836_2_gram0_left_eq box22836_2_gram0_right_eq box22836_2_gram1_checked box22836_2_gram4_checked

def box22836_2 : CoherenceTree 12 := .box box22836_2_gram0

theorem box22836_2_checked : box22836_2.withAngles row22836Pattern row22836Orientation.signs row22836Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22836Pattern) (s := row22836Orientation.signs) (cuts := row22836Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box22836_2_gram0)
    box22836_2_start_eq box22836_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
