module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27958Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27958Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27958 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27958_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27958Pattern row27958Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27958_9_start : Option (Grid 12) := box27958_9_startRows.map Grid.ofRows
private theorem box27958_9_start_eq : (some (angleStart row27958Pattern row27958Cuts (209329421742506, 209698857649439))) = box27958_9_start := by decide +kernel

private def box27958_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_9_start.bind (run row27958Orientation.signs 6 0x321050212150857173518541))).map Grid.toRows)
private def box27958_9_gram0_run0 : Option (Grid 12) := box27958_9_gram0_run0Rows.map Grid.ofRows
private theorem box27958_9_gram0_run0_eq : (box27958_9_start.bind (run row27958Orientation.signs 6 0x321050212150857173518541)) = box27958_9_gram0_run0 := by decide +kernel

private theorem box27958_9_gram0_run : box27958_9_start.bind (run row27958Orientation.signs 6 0x321050212150857173518541) = box27958_9_gram0_run0 :=
  box27958_9_gram0_run0_eq

private def box27958_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_9_gram0_run0 0 0 3 7 (103033931229106) false).map Grid.toRows)
private def box27958_9_gram0_left : Option (Grid 12) := box27958_9_gram0_leftRows.map Grid.ofRows
private theorem box27958_9_gram0_left_eq : splitChild? row27958Orientation.signs box27958_9_gram0_run0 0 0 3 7 (103033931229106) false = box27958_9_gram0_left := by decide +kernel

private def box27958_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_9_gram0_run0 0 0 3 7 (103033931229106) true).map Grid.toRows)
private def box27958_9_gram0_right : Option (Grid 12) := box27958_9_gram0_rightRows.map Grid.ofRows
private theorem box27958_9_gram0_right_eq : splitChild? row27958Orientation.signs box27958_9_gram0_run0 0 0 3 7 (103033931229106) true = box27958_9_gram0_right := by decide +kernel

private theorem box27958_9_gram1_run : box27958_9_gram0_left.bind (run row27958Orientation.signs 0 0x0) = box27958_9_gram0_left :=
  run_from_zero row27958Orientation.signs 0 box27958_9_gram0_left

private def box27958_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_9_gram0_left 0 0 3 7 (68393907402999) false).map Grid.toRows)
private def box27958_9_gram1_left : Option (Grid 12) := box27958_9_gram1_leftRows.map Grid.ofRows
private theorem box27958_9_gram1_left_eq : splitChild? row27958Orientation.signs box27958_9_gram0_left 0 0 3 7 (68393907402999) false = box27958_9_gram1_left := by decide +kernel

private def box27958_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_9_gram0_left 0 0 3 7 (68393907402999) true).map Grid.toRows)
private def box27958_9_gram1_right : Option (Grid 12) := box27958_9_gram1_rightRows.map Grid.ofRows
private theorem box27958_9_gram1_right_eq : splitChild? row27958Orientation.signs box27958_9_gram0_left 0 0 3 7 (68393907402999) true = box27958_9_gram1_right := by decide +kernel

private def box27958_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_9_gram1_left.bind (run row27958Orientation.signs 5 0xb38773b5b783b7535371))).map Grid.toRows)
private def box27958_9_gram2_run0 : Option (Grid 12) := box27958_9_gram2_run0Rows.map Grid.ofRows
private theorem box27958_9_gram2_run0_eq : (box27958_9_gram1_left.bind (run row27958Orientation.signs 5 0xb38773b5b783b7535371)) = box27958_9_gram2_run0 := by decide +kernel

private theorem box27958_9_gram2_run : box27958_9_gram1_left.bind (run row27958Orientation.signs 5 0xb38773b5b783b7535371) = box27958_9_gram2_run0 :=
  box27958_9_gram2_run0_eq

def box27958_9_gram2 : Tree 12 := .close 5 0xb38773b5b783b7535371
private theorem box27958_9_gram2_checked : box27958_9_gram2.checkToFrom row27958Orientation.signs (fun _ => false) box27958_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box27958_9_gram2_run (by decide +kernel)

private def box27958_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_9_gram1_right.bind (run row27958Orientation.signs 10 0x95b8a3959573857195b84375b9738173b7535371))).map Grid.toRows)
private def box27958_9_gram3_run0 : Option (Grid 12) := box27958_9_gram3_run0Rows.map Grid.ofRows
private theorem box27958_9_gram3_run0_eq : (box27958_9_gram1_right.bind (run row27958Orientation.signs 10 0x95b8a3959573857195b84375b9738173b7535371)) = box27958_9_gram3_run0 := by decide +kernel

private theorem box27958_9_gram3_run : box27958_9_gram1_right.bind (run row27958Orientation.signs 10 0x95b8a3959573857195b84375b9738173b7535371) = box27958_9_gram3_run0 :=
  box27958_9_gram3_run0_eq

private def box27958_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_9_gram3_run0 0 0 3 7 (85713919316052) false).map Grid.toRows)
private def box27958_9_gram3_left : Option (Grid 12) := box27958_9_gram3_leftRows.map Grid.ofRows
private theorem box27958_9_gram3_left_eq : splitChild? row27958Orientation.signs box27958_9_gram3_run0 0 0 3 7 (85713919316052) false = box27958_9_gram3_left := by decide +kernel

private def box27958_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_9_gram3_run0 0 0 3 7 (85713919316052) true).map Grid.toRows)
private def box27958_9_gram3_right : Option (Grid 12) := box27958_9_gram3_rightRows.map Grid.ofRows
private theorem box27958_9_gram3_right_eq : splitChild? row27958Orientation.signs box27958_9_gram3_run0 0 0 3 7 (85713919316052) true = box27958_9_gram3_right := by decide +kernel

private def box27958_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_9_gram3_left.bind (run row27958Orientation.signs 26 0xb2a6ba93b973b273b753a253ba43a352537143713271b341327073b85287a395b475b175b7838573b753a2535371437182717031))).map Grid.toRows)
private def box27958_9_gram4_run0 : Option (Grid 12) := box27958_9_gram4_run0Rows.map Grid.ofRows
private theorem box27958_9_gram4_run0_eq : (box27958_9_gram3_left.bind (run row27958Orientation.signs 26 0xb2a6ba93b973b273b753a253ba43a352537143713271b341327073b85287a395b475b175b7838573b753a2535371437182717031)) = box27958_9_gram4_run0 := by decide +kernel

private theorem box27958_9_gram4_run : box27958_9_gram3_left.bind (run row27958Orientation.signs 26 0xb2a6ba93b973b273b753a253ba43a352537143713271b341327073b85287a395b475b175b7838573b753a2535371437182717031) = box27958_9_gram4_run0 :=
  box27958_9_gram4_run0_eq

def box27958_9_gram4 : Tree 12 := .close 26 0xb2a6ba93b973b273b753a253ba43a352537143713271b341327073b85287a395b475b175b7838573b753a2535371437182717031
private theorem box27958_9_gram4_checked : box27958_9_gram4.checkToFrom row27958Orientation.signs (fun _ => false) box27958_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box27958_9_gram4_run (by decide +kernel)

private def box27958_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_9_gram3_right.bind (run row27958Orientation.signs 32 0x42a994b8a2b692a59273b253a2539253ba43a543a35295719471527142712130321095b8b39892a5a395b475b9739173b7818571847153412130321095b8b398b1759783b973857381732173b753a2534253537143713271))).map Grid.toRows)
private def box27958_9_gram5_run0 : Option (Grid 12) := box27958_9_gram5_run0Rows.map Grid.ofRows
private theorem box27958_9_gram5_run0_eq : (box27958_9_gram3_right.bind (run row27958Orientation.signs 32 0x42a994b8a2b692a59273b253a2539253ba43a543a35295719471527142712130321095b8b39892a5a395b475b9739173b7818571847153412130321095b8b398b1759783b973857381732173b753a2534253537143713271)) = box27958_9_gram5_run0 := by decide +kernel

private def box27958_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_9_gram5_run0.bind (run row27958Orientation.signs 12 0x42a994b8a2b692a59273b253a2539253ba43a543a3529571))).map Grid.toRows)
private def box27958_9_gram5_run32 : Option (Grid 12) := box27958_9_gram5_run32Rows.map Grid.ofRows
private theorem box27958_9_gram5_run32_eq : (box27958_9_gram5_run0.bind (run row27958Orientation.signs 12 0x42a994b8a2b692a59273b253a2539253ba43a543a3529571)) = box27958_9_gram5_run32 := by decide +kernel

private theorem box27958_9_gram5_run : box27958_9_gram3_right.bind (run row27958Orientation.signs 44 0x42a994b8a2b692a59273b253a2539253ba43a543a35295719471527142712130321095b8b39892a5a395b475b9739173b7818571847153412130321095b8b398b1759783b973857381732173b753a2534253537143713271) = box27958_9_gram5_run32 :=
  run_from_eq row27958Orientation.signs 32 12 0x42a994b8a2b692a59273b253a2539253ba43a543a35295719471527142712130321095b8b39892a5a395b475b9739173b7818571847153412130321095b8b398b1759783b973857381732173b753a2534253537143713271 box27958_9_gram5_run0_eq (box27958_9_gram5_run32_eq)

def box27958_9_gram5 : Tree 12 := .close 44 0x42a994b8a2b692a59273b253a2539253ba43a543a35295719471527142712130321095b8b39892a5a395b475b9739173b7818571847153412130321095b8b398b1759783b973857381732173b753a2534253537143713271
private theorem box27958_9_gram5_checked : box27958_9_gram5.checkToFrom row27958Orientation.signs (fun _ => false) box27958_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box27958_9_gram5_run (by decide +kernel)

def box27958_9_gram3 : Tree 12 := .split 10 0x95b8a3959573857195b84375b9738173b7535371 3 7 (85713919316052) box27958_9_gram4 box27958_9_gram5
private theorem box27958_9_gram3_checked : box27958_9_gram3.checkToFrom row27958Orientation.signs (fun _ => false) box27958_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27958_9_gram3_run box27958_9_gram3_left_eq box27958_9_gram3_right_eq box27958_9_gram4_checked box27958_9_gram5_checked

def box27958_9_gram1 : Tree 12 := .split 0 0x0 3 7 (68393907402999) box27958_9_gram2 box27958_9_gram3
private theorem box27958_9_gram1_checked : box27958_9_gram1.checkToFrom row27958Orientation.signs (fun _ => false) box27958_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27958_9_gram1_run box27958_9_gram1_left_eq box27958_9_gram1_right_eq box27958_9_gram2_checked box27958_9_gram3_checked

private def box27958_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_9_gram0_right.bind (run row27958Orientation.signs 32 0x42a994b8a2959475847597839283b973957385738273b75353718271527142714251732195402130321095b897839483b9734051732150214350213032102173504343713271))).map Grid.toRows)
private def box27958_9_gram6_run0 : Option (Grid 12) := box27958_9_gram6_run0Rows.map Grid.ofRows
private theorem box27958_9_gram6_run0_eq : (box27958_9_gram0_right.bind (run row27958Orientation.signs 32 0x42a994b8a2959475847597839283b973957385738273b75353718271527142714251732195402130321095b897839483b9734051732150214350213032102173504343713271)) = box27958_9_gram6_run0 := by decide +kernel

private def box27958_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_9_gram6_run0.bind (run row27958Orientation.signs 3 0x42a994b8a295))).map Grid.toRows)
private def box27958_9_gram6_run32 : Option (Grid 12) := box27958_9_gram6_run32Rows.map Grid.ofRows
private theorem box27958_9_gram6_run32_eq : (box27958_9_gram6_run0.bind (run row27958Orientation.signs 3 0x42a994b8a295)) = box27958_9_gram6_run32 := by decide +kernel

private theorem box27958_9_gram6_run : box27958_9_gram0_right.bind (run row27958Orientation.signs 35 0x42a994b8a2959475847597839283b973957385738273b75353718271527142714251732195402130321095b897839483b9734051732150214350213032102173504343713271) = box27958_9_gram6_run32 :=
  run_from_eq row27958Orientation.signs 32 3 0x42a994b8a2959475847597839283b973957385738273b75353718271527142714251732195402130321095b897839483b9734051732150214350213032102173504343713271 box27958_9_gram6_run0_eq (box27958_9_gram6_run32_eq)

def box27958_9_gram6 : Tree 12 := .close 35 0x42a994b8a2959475847597839283b973957385738273b75353718271527142714251732195402130321095b897839483b9734051732150214350213032102173504343713271
private theorem box27958_9_gram6_checked : box27958_9_gram6.checkToFrom row27958Orientation.signs (fun _ => false) box27958_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box27958_9_gram6_run (by decide +kernel)

def box27958_9_gram0 : Tree 12 := .split 6 0x321050212150857173518541 3 7 (103033931229106) box27958_9_gram1 box27958_9_gram6
private theorem box27958_9_gram0_checked : box27958_9_gram0.checkToFrom row27958Orientation.signs (fun _ => false) box27958_9_start = true :=
  Tree.checkToFrom_split_eq box27958_9_gram0_run box27958_9_gram0_left_eq box27958_9_gram0_right_eq box27958_9_gram1_checked box27958_9_gram6_checked

def box27958_9 : CoherenceTree 12 := .box box27958_9_gram0

theorem box27958_9_checked : box27958_9.withAngles row27958Pattern row27958Orientation.signs row27958Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27958Pattern) (s := row27958Orientation.signs) (cuts := row27958Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27958_9_gram0)
    box27958_9_start_eq box27958_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
