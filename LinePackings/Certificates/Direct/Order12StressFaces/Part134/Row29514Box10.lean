module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29514Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29514Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29514 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29514_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29514Pattern row29514Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box29514_10_start : Option (Grid 12) := box29514_10_startRows.map Grid.ofRows
private theorem box29514_10_start_eq : (some (angleStart row29514Pattern row29514Cuts (207851678114774, 208221114021707))) = box29514_10_start := by decide +kernel

private def box29514_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_10_start.bind (run row29514Orientation.signs 7 0x6374b043a0435471327073407310))).map Grid.toRows)
private def box29514_10_gram0_run0 : Option (Grid 12) := box29514_10_gram0_run0Rows.map Grid.ofRows
private theorem box29514_10_gram0_run0_eq : (box29514_10_start.bind (run row29514Orientation.signs 7 0x6374b043a0435471327073407310)) = box29514_10_gram0_run0 := by decide +kernel

private theorem box29514_10_gram0_run : box29514_10_start.bind (run row29514Orientation.signs 7 0x6374b043a0435471327073407310) = box29514_10_gram0_run0 :=
  box29514_10_gram0_run0_eq

private def box29514_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_10_gram0_run0 0 0 2 4 (-102676686266861) false).map Grid.toRows)
private def box29514_10_gram0_left : Option (Grid 12) := box29514_10_gram0_leftRows.map Grid.ofRows
private theorem box29514_10_gram0_left_eq : splitChild? row29514Orientation.signs box29514_10_gram0_run0 0 0 2 4 (-102676686266861) false = box29514_10_gram0_left := by decide +kernel

private def box29514_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_10_gram0_run0 0 0 2 4 (-102676686266861) true).map Grid.toRows)
private def box29514_10_gram0_right : Option (Grid 12) := box29514_10_gram0_rightRows.map Grid.ofRows
private theorem box29514_10_gram0_right_eq : splitChild? row29514Orientation.signs box29514_10_gram0_run0 0 0 2 4 (-102676686266861) true = box29514_10_gram0_right := by decide +kernel

private def box29514_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_10_gram0_left.bind (run row29514Orientation.signs 32 0xb540b410541050b754b6b5a6b075b165b764a65361436472b7426342b0427042504154b6b5a64276b264a65364726342b132a64042766472b34242763274b164647242312140))).map Grid.toRows)
private def box29514_10_gram1_run0 : Option (Grid 12) := box29514_10_gram1_run0Rows.map Grid.ofRows
private theorem box29514_10_gram1_run0_eq : (box29514_10_gram0_left.bind (run row29514Orientation.signs 32 0xb540b410541050b754b6b5a6b075b165b764a65361436472b7426342b0427042504154b6b5a64276b264a65364726342b132a64042766472b34242763274b164647242312140)) = box29514_10_gram1_run0 := by decide +kernel

private def box29514_10_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_10_gram1_run0.bind (run row29514Orientation.signs 3 0xb540b4105410))).map Grid.toRows)
private def box29514_10_gram1_run32 : Option (Grid 12) := box29514_10_gram1_run32Rows.map Grid.ofRows
private theorem box29514_10_gram1_run32_eq : (box29514_10_gram1_run0.bind (run row29514Orientation.signs 3 0xb540b4105410)) = box29514_10_gram1_run32 := by decide +kernel

private theorem box29514_10_gram1_run : box29514_10_gram0_left.bind (run row29514Orientation.signs 35 0xb540b410541050b754b6b5a6b075b165b764a65361436472b7426342b0427042504154b6b5a64276b264a65364726342b132a64042766472b34242763274b164647242312140) = box29514_10_gram1_run32 :=
  run_from_eq row29514Orientation.signs 32 3 0xb540b410541050b754b6b5a6b075b165b764a65361436472b7426342b0427042504154b6b5a64276b264a65364726342b132a64042766472b34242763274b164647242312140 box29514_10_gram1_run0_eq (box29514_10_gram1_run32_eq)

def box29514_10_gram1 : Tree 12 := .close 35 0xb540b410541050b754b6b5a6b075b165b764a65361436472b7426342b0427042504154b6b5a64276b264a65364726342b132a64042766472b34242763274b164647242312140
private theorem box29514_10_gram1_checked : box29514_10_gram1.checkToFrom row29514Orientation.signs (fun _ => false) box29514_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box29514_10_gram1_run (by decide +kernel)

private theorem box29514_10_gram2_run : box29514_10_gram0_right.bind (run row29514Orientation.signs 0 0x0) = box29514_10_gram0_right :=
  run_from_zero row29514Orientation.signs 0 box29514_10_gram0_right

private def box29514_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_10_gram0_right 0 0 2 4 (-64086328335980) false).map Grid.toRows)
private def box29514_10_gram2_left : Option (Grid 12) := box29514_10_gram2_leftRows.map Grid.ofRows
private theorem box29514_10_gram2_left_eq : splitChild? row29514Orientation.signs box29514_10_gram0_right 0 0 2 4 (-64086328335980) false = box29514_10_gram2_left := by decide +kernel

private def box29514_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_10_gram0_right 0 0 2 4 (-64086328335980) true).map Grid.toRows)
private def box29514_10_gram2_right : Option (Grid 12) := box29514_10_gram2_rightRows.map Grid.ofRows
private theorem box29514_10_gram2_right_eq : splitChild? row29514Orientation.signs box29514_10_gram0_right 0 0 2 4 (-64086328335980) true = box29514_10_gram2_right := by decide +kernel

private def box29514_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_10_gram2_left.bind (run row29514Orientation.signs 12 0xb5706340614060425071714060b43274b7646472b0427042))).map Grid.toRows)
private def box29514_10_gram3_run0 : Option (Grid 12) := box29514_10_gram3_run0Rows.map Grid.ofRows
private theorem box29514_10_gram3_run0_eq : (box29514_10_gram2_left.bind (run row29514Orientation.signs 12 0xb5706340614060425071714060b43274b7646472b0427042)) = box29514_10_gram3_run0 := by decide +kernel

private theorem box29514_10_gram3_run : box29514_10_gram2_left.bind (run row29514Orientation.signs 12 0xb5706340614060425071714060b43274b7646472b0427042) = box29514_10_gram3_run0 :=
  box29514_10_gram3_run0_eq

private def box29514_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_10_gram3_run0 0 0 2 4 (-83381507301421) false).map Grid.toRows)
private def box29514_10_gram3_left : Option (Grid 12) := box29514_10_gram3_leftRows.map Grid.ofRows
private theorem box29514_10_gram3_left_eq : splitChild? row29514Orientation.signs box29514_10_gram3_run0 0 0 2 4 (-83381507301421) false = box29514_10_gram3_left := by decide +kernel

private def box29514_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_10_gram3_run0 0 0 2 4 (-83381507301421) true).map Grid.toRows)
private def box29514_10_gram3_right : Option (Grid 12) := box29514_10_gram3_rightRows.map Grid.ofRows
private theorem box29514_10_gram3_right_eq : splitChild? row29514Orientation.signs box29514_10_gram3_run0 0 0 2 4 (-83381507301421) true = box29514_10_gram3_right := by decide +kernel

private def box29514_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_10_gram3_left.bind (run row29514Orientation.signs 28 0xb2512140213052b7b165b19452636342943292b1b5713240b1406140b16592b4b764b2643264b164b06494b3614364726342b04260422140))).map Grid.toRows)
private def box29514_10_gram4_run0 : Option (Grid 12) := box29514_10_gram4_run0Rows.map Grid.ofRows
private theorem box29514_10_gram4_run0_eq : (box29514_10_gram3_left.bind (run row29514Orientation.signs 28 0xb2512140213052b7b165b19452636342943292b1b5713240b1406140b16592b4b764b2643264b164b06494b3614364726342b04260422140)) = box29514_10_gram4_run0 := by decide +kernel

private theorem box29514_10_gram4_run : box29514_10_gram3_left.bind (run row29514Orientation.signs 28 0xb2512140213052b7b165b19452636342943292b1b5713240b1406140b16592b4b764b2643264b164b06494b3614364726342b04260422140) = box29514_10_gram4_run0 :=
  box29514_10_gram4_run0_eq

def box29514_10_gram4 : Tree 12 := .close 28 0xb2512140213052b7b165b19452636342943292b1b5713240b1406140b16592b4b764b2643264b164b06494b3614364726342b04260422140
private theorem box29514_10_gram4_checked : box29514_10_gram4.checkToFrom row29514Orientation.signs (fun _ => false) box29514_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box29514_10_gram4_run (by decide +kernel)

private def box29514_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_10_gram3_right.bind (run row29514Orientation.signs 3 0x312021433240))).map Grid.toRows)
private def box29514_10_gram5_run0 : Option (Grid 12) := box29514_10_gram5_run0Rows.map Grid.ofRows
private theorem box29514_10_gram5_run0_eq : (box29514_10_gram3_right.bind (run row29514Orientation.signs 3 0x312021433240)) = box29514_10_gram5_run0 := by decide +kernel

private theorem box29514_10_gram5_run : box29514_10_gram3_right.bind (run row29514Orientation.signs 3 0x312021433240) = box29514_10_gram5_run0 :=
  box29514_10_gram5_run0_eq

def box29514_10_gram5 : Tree 12 := .close 3 0x312021433240
private theorem box29514_10_gram5_checked : box29514_10_gram5.checkToFrom row29514Orientation.signs (fun _ => false) box29514_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box29514_10_gram5_run (by decide +kernel)

def box29514_10_gram3 : Tree 12 := .split 12 0xb5706340614060425071714060b43274b7646472b0427042 2 4 (-83381507301421) box29514_10_gram4 box29514_10_gram5
private theorem box29514_10_gram3_checked : box29514_10_gram3.checkToFrom row29514Orientation.signs (fun _ => false) box29514_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box29514_10_gram3_run box29514_10_gram3_left_eq box29514_10_gram3_right_eq box29514_10_gram4_checked box29514_10_gram5_checked

private def box29514_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_10_gram2_right.bind (run row29514Orientation.signs 3 0x312021433240))).map Grid.toRows)
private def box29514_10_gram6_run0 : Option (Grid 12) := box29514_10_gram6_run0Rows.map Grid.ofRows
private theorem box29514_10_gram6_run0_eq : (box29514_10_gram2_right.bind (run row29514Orientation.signs 3 0x312021433240)) = box29514_10_gram6_run0 := by decide +kernel

private theorem box29514_10_gram6_run : box29514_10_gram2_right.bind (run row29514Orientation.signs 3 0x312021433240) = box29514_10_gram6_run0 :=
  box29514_10_gram6_run0_eq

def box29514_10_gram6 : Tree 12 := .close 3 0x312021433240
private theorem box29514_10_gram6_checked : box29514_10_gram6.checkToFrom row29514Orientation.signs (fun _ => false) box29514_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box29514_10_gram6_run (by decide +kernel)

def box29514_10_gram2 : Tree 12 := .split 0 0x0 2 4 (-64086328335980) box29514_10_gram3 box29514_10_gram6
private theorem box29514_10_gram2_checked : box29514_10_gram2.checkToFrom row29514Orientation.signs (fun _ => false) box29514_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box29514_10_gram2_run box29514_10_gram2_left_eq box29514_10_gram2_right_eq box29514_10_gram3_checked box29514_10_gram6_checked

def box29514_10_gram0 : Tree 12 := .split 7 0x6374b043a0435471327073407310 2 4 (-102676686266861) box29514_10_gram1 box29514_10_gram2
private theorem box29514_10_gram0_checked : box29514_10_gram0.checkToFrom row29514Orientation.signs (fun _ => false) box29514_10_start = true :=
  Tree.checkToFrom_split_eq box29514_10_gram0_run box29514_10_gram0_left_eq box29514_10_gram0_right_eq box29514_10_gram1_checked box29514_10_gram2_checked

def box29514_10 : CoherenceTree 12 := .box box29514_10_gram0

theorem box29514_10_checked : box29514_10.withAngles row29514Pattern row29514Orientation.signs row29514Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29514Pattern) (s := row29514Orientation.signs) (cuts := row29514Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box29514_10_gram0)
    box29514_10_start_eq box29514_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
