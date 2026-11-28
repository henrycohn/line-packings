module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13224 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13224_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13224Pattern row13224Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box13224_6_start : Option (Grid 12) := box13224_6_startRows.map Grid.ofRows
private theorem box13224_6_start_eq : (some (angleStart row13224Pattern row13224Cuts (207482242207841, 207851678114774))) = box13224_6_start := by decide +kernel

private def box13224_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_6_start.bind (run row13224Orientation.signs 32 0x6597519791a696a496a8a894613084a9a894a864603276a13260613084a9a8946084a86484a9a89484a9a894a864a063603284a9a894a86484a951b7a894a864a3647631403175b984a943a661a4a86464a3))).map Grid.toRows)
private def box13224_6_gram0_run0 : Option (Grid 12) := box13224_6_gram0_run0Rows.map Grid.ofRows
private theorem box13224_6_gram0_run0_eq : (box13224_6_start.bind (run row13224Orientation.signs 32 0x6597519791a696a496a8a894613084a9a894a864603276a13260613084a9a8946084a86484a9a89484a9a894a864a063603284a9a894a86484a951b7a894a864a3647631403175b984a943a661a4a86464a3)) = box13224_6_gram0_run0 := by decide +kernel

private def box13224_6_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_6_gram0_run0.bind (run row13224Orientation.signs 9 0x6597519791a696a496a8a894613084a9a894))).map Grid.toRows)
private def box13224_6_gram0_run32 : Option (Grid 12) := box13224_6_gram0_run32Rows.map Grid.ofRows
private theorem box13224_6_gram0_run32_eq : (box13224_6_gram0_run0.bind (run row13224Orientation.signs 9 0x6597519791a696a496a8a894613084a9a894)) = box13224_6_gram0_run32 := by decide +kernel

private theorem box13224_6_gram0_run : box13224_6_start.bind (run row13224Orientation.signs 41 0x6597519791a696a496a8a894613084a9a894a864603276a13260613084a9a8946084a86484a9a89484a9a894a864a063603284a9a894a86484a951b7a894a864a3647631403175b984a943a661a4a86464a3) = box13224_6_gram0_run32 :=
  run_from_eq row13224Orientation.signs 32 9 0x6597519791a696a496a8a894613084a9a894a864603276a13260613084a9a8946084a86484a9a89484a9a894a864a063603284a9a894a86484a951b7a894a864a3647631403175b984a943a661a4a86464a3 box13224_6_gram0_run0_eq (box13224_6_gram0_run32_eq)

private def box13224_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_6_gram0_run32 0 0 3 9 (118224929257558) false).map Grid.toRows)
private def box13224_6_gram0_left : Option (Grid 12) := box13224_6_gram0_leftRows.map Grid.ofRows
private theorem box13224_6_gram0_left_eq : splitChild? row13224Orientation.signs box13224_6_gram0_run32 0 0 3 9 (118224929257558) false = box13224_6_gram0_left := by decide +kernel

private def box13224_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_6_gram0_run32 0 0 3 9 (118224929257558) true).map Grid.toRows)
private def box13224_6_gram0_right : Option (Grid 12) := box13224_6_gram0_rightRows.map Grid.ofRows
private theorem box13224_6_gram0_right_eq : splitChild? row13224Orientation.signs box13224_6_gram0_run32 0 0 3 9 (118224929257558) true = box13224_6_gram0_right := by decide +kernel

private def box13224_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_6_gram0_left.bind (run row13224Orientation.signs 32 0x931090b791a6b0959075a164b07390435062615265714361406190316031215021303210639893b721a6b3957095b37596435062615276a165a153714361a2519031603193b75397a586b37551736152a5716571537193b75397b375a5735173213053105398506276a1))).map Grid.toRows)
private def box13224_6_gram1_run0 : Option (Grid 12) := box13224_6_gram1_run0Rows.map Grid.ofRows
private theorem box13224_6_gram1_run0_eq : (box13224_6_gram0_left.bind (run row13224Orientation.signs 32 0x931090b791a6b0959075a164b07390435062615265714361406190316031215021303210639893b721a6b3957095b37596435062615276a165a153714361a2519031603193b75397a586b37551736152a5716571537193b75397b375a5735173213053105398506276a1)) = box13224_6_gram1_run0 := by decide +kernel

private def box13224_6_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_6_gram1_run0.bind (run row13224Orientation.signs 21 0x931090b791a6b0959075a164b07390435062615265714361406190316031215021303210639893b721a6))).map Grid.toRows)
private def box13224_6_gram1_run32 : Option (Grid 12) := box13224_6_gram1_run32Rows.map Grid.ofRows
private theorem box13224_6_gram1_run32_eq : (box13224_6_gram1_run0.bind (run row13224Orientation.signs 21 0x931090b791a6b0959075a164b07390435062615265714361406190316031215021303210639893b721a6)) = box13224_6_gram1_run32 := by decide +kernel

private theorem box13224_6_gram1_run : box13224_6_gram0_left.bind (run row13224Orientation.signs 53 0x931090b791a6b0959075a164b07390435062615265714361406190316031215021303210639893b721a6b3957095b37596435062615276a165a153714361a2519031603193b75397a586b37551736152a5716571537193b75397b375a5735173213053105398506276a1) = box13224_6_gram1_run32 :=
  run_from_eq row13224Orientation.signs 32 21 0x931090b791a6b0959075a164b07390435062615265714361406190316031215021303210639893b721a6b3957095b37596435062615276a165a153714361a2519031603193b75397a586b37551736152a5716571537193b75397b375a5735173213053105398506276a1 box13224_6_gram1_run0_eq (box13224_6_gram1_run32_eq)

def box13224_6_gram1 : Tree 12 := .close 53 0x931090b791a6b0959075a164b07390435062615265714361406190316031215021303210639893b721a6b3957095b37596435062615276a165a153714361a2519031603193b75397a586b37551736152a5716571537193b75397b375a5735173213053105398506276a1
private theorem box13224_6_gram1_checked : box13224_6_gram1.checkToFrom row13224Orientation.signs (fun _ => false) box13224_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box13224_6_gram1_run (by decide +kernel)

private def box13224_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_6_gram0_right.bind (run row13224Orientation.signs 3 0x608460323260))).map Grid.toRows)
private def box13224_6_gram2_run0 : Option (Grid 12) := box13224_6_gram2_run0Rows.map Grid.ofRows
private theorem box13224_6_gram2_run0_eq : (box13224_6_gram0_right.bind (run row13224Orientation.signs 3 0x608460323260)) = box13224_6_gram2_run0 := by decide +kernel

private theorem box13224_6_gram2_run : box13224_6_gram0_right.bind (run row13224Orientation.signs 3 0x608460323260) = box13224_6_gram2_run0 :=
  box13224_6_gram2_run0_eq

private def box13224_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_6_gram2_run0 0 0 3 9 (163038303686166) false).map Grid.toRows)
private def box13224_6_gram2_left : Option (Grid 12) := box13224_6_gram2_leftRows.map Grid.ofRows
private theorem box13224_6_gram2_left_eq : splitChild? row13224Orientation.signs box13224_6_gram2_run0 0 0 3 9 (163038303686166) false = box13224_6_gram2_left := by decide +kernel

private def box13224_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_6_gram2_run0 0 0 3 9 (163038303686166) true).map Grid.toRows)
private def box13224_6_gram2_right : Option (Grid 12) := box13224_6_gram2_rightRows.map Grid.ofRows
private theorem box13224_6_gram2_right_eq : splitChild? row13224Orientation.signs box13224_6_gram2_run0 0 0 3 9 (163038303686166) true = box13224_6_gram2_right := by decide +kernel

private def box13224_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_6_gram2_left.bind (run row13224Orientation.signs 5 0x61306320603161306398))).map Grid.toRows)
private def box13224_6_gram3_run0 : Option (Grid 12) := box13224_6_gram3_run0Rows.map Grid.ofRows
private theorem box13224_6_gram3_run0_eq : (box13224_6_gram2_left.bind (run row13224Orientation.signs 5 0x61306320603161306398)) = box13224_6_gram3_run0 := by decide +kernel

private theorem box13224_6_gram3_run : box13224_6_gram2_left.bind (run row13224Orientation.signs 5 0x61306320603161306398) = box13224_6_gram3_run0 :=
  box13224_6_gram3_run0_eq

def box13224_6_gram3 : Tree 12 := .close 5 0x61306320603161306398
private theorem box13224_6_gram3_checked : box13224_6_gram3.checkToFrom row13224Orientation.signs (fun _ => false) box13224_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box13224_6_gram3_run (by decide +kernel)

private def box13224_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_6_gram2_right.bind (run row13224Orientation.signs 10 0x84a96084a864a031403184a94398a397a1949173))).map Grid.toRows)
private def box13224_6_gram4_run0 : Option (Grid 12) := box13224_6_gram4_run0Rows.map Grid.ofRows
private theorem box13224_6_gram4_run0_eq : (box13224_6_gram2_right.bind (run row13224Orientation.signs 10 0x84a96084a864a031403184a94398a397a1949173)) = box13224_6_gram4_run0 := by decide +kernel

private theorem box13224_6_gram4_run : box13224_6_gram2_right.bind (run row13224Orientation.signs 10 0x84a96084a864a031403184a94398a397a1949173) = box13224_6_gram4_run0 :=
  box13224_6_gram4_run0_eq

private def box13224_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_6_gram4_run0 0 0 3 4 (69811726202242) false).map Grid.toRows)
private def box13224_6_gram4_left : Option (Grid 12) := box13224_6_gram4_leftRows.map Grid.ofRows
private theorem box13224_6_gram4_left_eq : splitChild? row13224Orientation.signs box13224_6_gram4_run0 0 0 3 4 (69811726202242) false = box13224_6_gram4_left := by decide +kernel

private def box13224_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_6_gram4_run0 0 0 3 4 (69811726202242) true).map Grid.toRows)
private def box13224_6_gram4_right : Option (Grid 12) := box13224_6_gram4_rightRows.map Grid.ofRows
private theorem box13224_6_gram4_right_eq : splitChild? row13224Orientation.signs box13224_6_gram4_run0 0 0 3 4 (69811726202242) true = box13224_6_gram4_right := by decide +kernel

private def box13224_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_6_gram4_left.bind (run row13224Orientation.signs 16 0x632121306120321021a6a2633260a2306130a394638460436032403132602130))).map Grid.toRows)
private def box13224_6_gram5_run0 : Option (Grid 12) := box13224_6_gram5_run0Rows.map Grid.ofRows
private theorem box13224_6_gram5_run0_eq : (box13224_6_gram4_left.bind (run row13224Orientation.signs 16 0x632121306120321021a6a2633260a2306130a394638460436032403132602130)) = box13224_6_gram5_run0 := by decide +kernel

private theorem box13224_6_gram5_run : box13224_6_gram4_left.bind (run row13224Orientation.signs 16 0x632121306120321021a6a2633260a2306130a394638460436032403132602130) = box13224_6_gram5_run0 :=
  box13224_6_gram5_run0_eq

def box13224_6_gram5 : Tree 12 := .close 16 0x632121306120321021a6a2633260a2306130a394638460436032403132602130
private theorem box13224_6_gram5_checked : box13224_6_gram5.checkToFrom row13224Orientation.signs (fun _ => false) box13224_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box13224_6_gram5_run (by decide +kernel)

private def box13224_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_6_gram4_right.bind (run row13224Orientation.signs 13 0x64306320639843a696a463a46084806464a38043603240313260))).map Grid.toRows)
private def box13224_6_gram6_run0 : Option (Grid 12) := box13224_6_gram6_run0Rows.map Grid.ofRows
private theorem box13224_6_gram6_run0_eq : (box13224_6_gram4_right.bind (run row13224Orientation.signs 13 0x64306320639843a696a463a46084806464a38043603240313260)) = box13224_6_gram6_run0 := by decide +kernel

private theorem box13224_6_gram6_run : box13224_6_gram4_right.bind (run row13224Orientation.signs 13 0x64306320639843a696a463a46084806464a38043603240313260) = box13224_6_gram6_run0 :=
  box13224_6_gram6_run0_eq

def box13224_6_gram6 : Tree 12 := .close 13 0x64306320639843a696a463a46084806464a38043603240313260
private theorem box13224_6_gram6_checked : box13224_6_gram6.checkToFrom row13224Orientation.signs (fun _ => false) box13224_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box13224_6_gram6_run (by decide +kernel)

def box13224_6_gram4 : Tree 12 := .split 10 0x84a96084a864a031403184a94398a397a1949173 3 4 (69811726202242) box13224_6_gram5 box13224_6_gram6
private theorem box13224_6_gram4_checked : box13224_6_gram4.checkToFrom row13224Orientation.signs (fun _ => false) box13224_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box13224_6_gram4_run box13224_6_gram4_left_eq box13224_6_gram4_right_eq box13224_6_gram5_checked box13224_6_gram6_checked

def box13224_6_gram2 : Tree 12 := .split 3 0x608460323260 3 9 (163038303686166) box13224_6_gram3 box13224_6_gram4
private theorem box13224_6_gram2_checked : box13224_6_gram2.checkToFrom row13224Orientation.signs (fun _ => false) box13224_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box13224_6_gram2_run box13224_6_gram2_left_eq box13224_6_gram2_right_eq box13224_6_gram3_checked box13224_6_gram4_checked

def box13224_6_gram0 : Tree 12 := .split 41 0x6597519791a696a496a8a894613084a9a894a864603276a13260613084a9a8946084a86484a9a89484a9a894a864a063603284a9a894a86484a951b7a894a864a3647631403175b984a943a661a4a86464a3 3 9 (118224929257558) box13224_6_gram1 box13224_6_gram2
private theorem box13224_6_gram0_checked : box13224_6_gram0.checkToFrom row13224Orientation.signs (fun _ => false) box13224_6_start = true :=
  Tree.checkToFrom_split_eq box13224_6_gram0_run box13224_6_gram0_left_eq box13224_6_gram0_right_eq box13224_6_gram1_checked box13224_6_gram2_checked

def box13224_6 : CoherenceTree 12 := .box box13224_6_gram0

theorem box13224_6_checked : box13224_6.withAngles row13224Pattern row13224Orientation.signs row13224Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13224Pattern) (s := row13224Orientation.signs) (cuts := row13224Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box13224_6_gram0)
    box13224_6_start_eq box13224_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
