module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27873 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27873_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27873Pattern row27873Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27873_3_start : Option (Grid 12) := box27873_3_startRows.map Grid.ofRows
private theorem box27873_3_start_eq : (some (angleStart row27873Pattern row27873Cuts (204896190859312, 205265626766245))) = box27873_3_start := by decide +kernel

private def box27873_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_start.bind (run row27873Orientation.signs 13 0x321054b121303210b18484b121303210b1857094a04121303210))).map Grid.toRows)
private def box27873_3_gram0_run0 : Option (Grid 12) := box27873_3_gram0_run0Rows.map Grid.ofRows
private theorem box27873_3_gram0_run0_eq : (box27873_3_start.bind (run row27873Orientation.signs 13 0x321054b121303210b18484b121303210b1857094a04121303210)) = box27873_3_gram0_run0 := by decide +kernel

private theorem box27873_3_gram0_run : box27873_3_start.bind (run row27873Orientation.signs 13 0x321054b121303210b18484b121303210b1857094a04121303210) = box27873_3_gram0_run0 :=
  box27873_3_gram0_run0_eq

private def box27873_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram0_run0 0 0 3 4 (129994807478627) false).map Grid.toRows)
private def box27873_3_gram0_left : Option (Grid 12) := box27873_3_gram0_leftRows.map Grid.ofRows
private theorem box27873_3_gram0_left_eq : splitChild? row27873Orientation.signs box27873_3_gram0_run0 0 0 3 4 (129994807478627) false = box27873_3_gram0_left := by decide +kernel

private def box27873_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram0_run0 0 0 3 4 (129994807478627) true).map Grid.toRows)
private def box27873_3_gram0_right : Option (Grid 12) := box27873_3_gram0_rightRows.map Grid.ofRows
private theorem box27873_3_gram0_right_eq : splitChild? row27873Orientation.signs box27873_3_gram0_run0 0 0 3 4 (129994807478627) true = box27873_3_gram0_right := by decide +kernel

private def box27873_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram0_left.bind (run row27873Orientation.signs 5 0x75945043435153415431))).map Grid.toRows)
private def box27873_3_gram1_run0 : Option (Grid 12) := box27873_3_gram1_run0Rows.map Grid.ofRows
private theorem box27873_3_gram1_run0_eq : (box27873_3_gram0_left.bind (run row27873Orientation.signs 5 0x75945043435153415431)) = box27873_3_gram1_run0 := by decide +kernel

private theorem box27873_3_gram1_run : box27873_3_gram0_left.bind (run row27873Orientation.signs 5 0x75945043435153415431) = box27873_3_gram1_run0 :=
  box27873_3_gram1_run0_eq

private def box27873_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram1_run0 0 0 1 7 (-79448348221791) false).map Grid.toRows)
private def box27873_3_gram1_left : Option (Grid 12) := box27873_3_gram1_leftRows.map Grid.ofRows
private theorem box27873_3_gram1_left_eq : splitChild? row27873Orientation.signs box27873_3_gram1_run0 0 0 1 7 (-79448348221791) false = box27873_3_gram1_left := by decide +kernel

private def box27873_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram1_run0 0 0 1 7 (-79448348221791) true).map Grid.toRows)
private def box27873_3_gram1_right : Option (Grid 12) := box27873_3_gram1_rightRows.map Grid.ofRows
private theorem box27873_3_gram1_right_eq : splitChild? row27873Orientation.signs box27873_3_gram1_run0 0 0 1 7 (-79448348221791) true = box27873_3_gram1_right := by decide +kernel

private theorem box27873_3_gram2_run : box27873_3_gram1_left.bind (run row27873Orientation.signs 0 0x0) = box27873_3_gram1_left :=
  run_from_zero row27873Orientation.signs 0 box27873_3_gram1_left

private def box27873_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram1_left 0 0 3 4 (92359399037672) false).map Grid.toRows)
private def box27873_3_gram2_left : Option (Grid 12) := box27873_3_gram2_leftRows.map Grid.ofRows
private theorem box27873_3_gram2_left_eq : splitChild? row27873Orientation.signs box27873_3_gram1_left 0 0 3 4 (92359399037672) false = box27873_3_gram2_left := by decide +kernel

private def box27873_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram1_left 0 0 3 4 (92359399037672) true).map Grid.toRows)
private def box27873_3_gram2_right : Option (Grid 12) := box27873_3_gram2_rightRows.map Grid.ofRows
private theorem box27873_3_gram2_right_eq : splitChild? row27873Orientation.signs box27873_3_gram1_left 0 0 3 4 (92359399037672) true = box27873_3_gram2_right := by decide +kernel

private def box27873_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram2_left.bind (run row27873Orientation.signs 25 0xa0626052503152a6a253a54354b1b4a952a6a394b193a253ba43a54391434395b394a394a09452747541b341534154314031))).map Grid.toRows)
private def box27873_3_gram3_run0 : Option (Grid 12) := box27873_3_gram3_run0Rows.map Grid.ofRows
private theorem box27873_3_gram3_run0_eq : (box27873_3_gram2_left.bind (run row27873Orientation.signs 25 0xa0626052503152a6a253a54354b1b4a952a6a394b193a253ba43a54391434395b394a394a09452747541b341534154314031)) = box27873_3_gram3_run0 := by decide +kernel

private theorem box27873_3_gram3_run : box27873_3_gram2_left.bind (run row27873Orientation.signs 25 0xa0626052503152a6a253a54354b1b4a952a6a394b193a253ba43a54391434395b394a394a09452747541b341534154314031) = box27873_3_gram3_run0 :=
  box27873_3_gram3_run0_eq

def box27873_3_gram3 : Tree 12 := .close 25 0xa0626052503152a6a253a54354b1b4a952a6a394b193a253ba43a54391434395b394a394a09452747541b341534154314031
private theorem box27873_3_gram3_checked : box27873_3_gram3.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box27873_3_gram3_run (by decide +kernel)

private theorem box27873_3_gram4_run : box27873_3_gram2_right.bind (run row27873Orientation.signs 0 0x0) = box27873_3_gram2_right :=
  run_from_zero row27873Orientation.signs 0 box27873_3_gram2_right

private def box27873_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram2_right 0 0 1 7 (-108427262144804) false).map Grid.toRows)
private def box27873_3_gram4_left : Option (Grid 12) := box27873_3_gram4_leftRows.map Grid.ofRows
private theorem box27873_3_gram4_left_eq : splitChild? row27873Orientation.signs box27873_3_gram2_right 0 0 1 7 (-108427262144804) false = box27873_3_gram4_left := by decide +kernel

private def box27873_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram2_right 0 0 1 7 (-108427262144804) true).map Grid.toRows)
private def box27873_3_gram4_right : Option (Grid 12) := box27873_3_gram4_rightRows.map Grid.ofRows
private theorem box27873_3_gram4_right_eq : splitChild? row27873Orientation.signs box27873_3_gram2_right 0 0 1 7 (-108427262144804) true = box27873_3_gram4_right := by decide +kernel

private def box27873_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram4_left.bind (run row27873Orientation.signs 4 0xb784847171848174))).map Grid.toRows)
private def box27873_3_gram5_run0 : Option (Grid 12) := box27873_3_gram5_run0Rows.map Grid.ofRows
private theorem box27873_3_gram5_run0_eq : (box27873_3_gram4_left.bind (run row27873Orientation.signs 4 0xb784847171848174)) = box27873_3_gram5_run0 := by decide +kernel

private theorem box27873_3_gram5_run : box27873_3_gram4_left.bind (run row27873Orientation.signs 4 0xb784847171848174) = box27873_3_gram5_run0 :=
  box27873_3_gram5_run0_eq

private def box27873_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram5_run0 0 0 3 4 (111177103258149) false).map Grid.toRows)
private def box27873_3_gram5_left : Option (Grid 12) := box27873_3_gram5_leftRows.map Grid.ofRows
private theorem box27873_3_gram5_left_eq : splitChild? row27873Orientation.signs box27873_3_gram5_run0 0 0 3 4 (111177103258149) false = box27873_3_gram5_left := by decide +kernel

private def box27873_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram5_run0 0 0 3 4 (111177103258149) true).map Grid.toRows)
private def box27873_3_gram5_right : Option (Grid 12) := box27873_3_gram5_rightRows.map Grid.ofRows
private theorem box27873_3_gram5_right_eq : splitChild? row27873Orientation.signs box27873_3_gram5_run0 0 0 3 4 (111177103258149) true = box27873_3_gram5_right := by decide +kernel

private def box27873_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram5_left.bind (run row27873Orientation.signs 17 0xa062a2312130609776b5a394a194a094b65491439043327175417341704154314031))).map Grid.toRows)
private def box27873_3_gram6_run0 : Option (Grid 12) := box27873_3_gram6_run0Rows.map Grid.ofRows
private theorem box27873_3_gram6_run0_eq : (box27873_3_gram5_left.bind (run row27873Orientation.signs 17 0xa062a2312130609776b5a394a194a094b65491439043327175417341704154314031)) = box27873_3_gram6_run0 := by decide +kernel

private theorem box27873_3_gram6_run : box27873_3_gram5_left.bind (run row27873Orientation.signs 17 0xa062a2312130609776b5a394a194a094b65491439043327175417341704154314031) = box27873_3_gram6_run0 :=
  box27873_3_gram6_run0_eq

def box27873_3_gram6 : Tree 12 := .close 17 0xa062a2312130609776b5a394a194a094b65491439043327175417341704154314031
private theorem box27873_3_gram6_checked : box27873_3_gram6.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box27873_3_gram6_run (by decide +kernel)

private def box27873_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram5_right.bind (run row27873Orientation.signs 10 0xa06260a1a231a0312130a394a194914332717341))).map Grid.toRows)
private def box27873_3_gram7_run0 : Option (Grid 12) := box27873_3_gram7_run0Rows.map Grid.ofRows
private theorem box27873_3_gram7_run0_eq : (box27873_3_gram5_right.bind (run row27873Orientation.signs 10 0xa06260a1a231a0312130a394a194914332717341)) = box27873_3_gram7_run0 := by decide +kernel

private theorem box27873_3_gram7_run : box27873_3_gram5_right.bind (run row27873Orientation.signs 10 0xa06260a1a231a0312130a394a194914332717341) = box27873_3_gram7_run0 :=
  box27873_3_gram7_run0_eq

def box27873_3_gram7 : Tree 12 := .close 10 0xa06260a1a231a0312130a394a194914332717341
private theorem box27873_3_gram7_checked : box27873_3_gram7.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box27873_3_gram7_run (by decide +kernel)

def box27873_3_gram5 : Tree 12 := .split 4 0xb784847171848174 3 4 (111177103258149) box27873_3_gram6 box27873_3_gram7
private theorem box27873_3_gram5_checked : box27873_3_gram5.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box27873_3_gram5_run box27873_3_gram5_left_eq box27873_3_gram5_right_eq box27873_3_gram6_checked box27873_3_gram7_checked

private theorem box27873_3_gram8_run : box27873_3_gram4_right.bind (run row27873Orientation.signs 0 0x0) = box27873_3_gram4_right :=
  run_from_zero row27873Orientation.signs 0 box27873_3_gram4_right

private def box27873_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram4_right 0 0 3 4 (111177103258149) false).map Grid.toRows)
private def box27873_3_gram8_left : Option (Grid 12) := box27873_3_gram8_leftRows.map Grid.ofRows
private theorem box27873_3_gram8_left_eq : splitChild? row27873Orientation.signs box27873_3_gram4_right 0 0 3 4 (111177103258149) false = box27873_3_gram8_left := by decide +kernel

private def box27873_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram4_right 0 0 3 4 (111177103258149) true).map Grid.toRows)
private def box27873_3_gram8_right : Option (Grid 12) := box27873_3_gram8_rightRows.map Grid.ofRows
private theorem box27873_3_gram8_right_eq : splitChild? row27873Orientation.signs box27873_3_gram4_right 0 0 3 4 (111177103258149) true = box27873_3_gram8_right := by decide +kernel

private def box27873_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram8_left.bind (run row27873Orientation.signs 16 0xa0626052503152a6a253534152a6a54354b1a531a231a031b1a9a394a1949143))).map Grid.toRows)
private def box27873_3_gram9_run0 : Option (Grid 12) := box27873_3_gram9_run0Rows.map Grid.ofRows
private theorem box27873_3_gram9_run0_eq : (box27873_3_gram8_left.bind (run row27873Orientation.signs 16 0xa0626052503152a6a253534152a6a54354b1a531a231a031b1a9a394a1949143)) = box27873_3_gram9_run0 := by decide +kernel

private theorem box27873_3_gram9_run : box27873_3_gram8_left.bind (run row27873Orientation.signs 16 0xa0626052503152a6a253534152a6a54354b1a531a231a031b1a9a394a1949143) = box27873_3_gram9_run0 :=
  box27873_3_gram9_run0_eq

def box27873_3_gram9 : Tree 12 := .close 16 0xa0626052503152a6a253534152a6a54354b1a531a231a031b1a9a394a1949143
private theorem box27873_3_gram9_checked : box27873_3_gram9.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box27873_3_gram9_run (by decide +kernel)

private def box27873_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram8_right.bind (run row27873Orientation.signs 7 0x60a1a231a031a394a19491434031))).map Grid.toRows)
private def box27873_3_gram10_run0 : Option (Grid 12) := box27873_3_gram10_run0Rows.map Grid.ofRows
private theorem box27873_3_gram10_run0_eq : (box27873_3_gram8_right.bind (run row27873Orientation.signs 7 0x60a1a231a031a394a19491434031)) = box27873_3_gram10_run0 := by decide +kernel

private theorem box27873_3_gram10_run : box27873_3_gram8_right.bind (run row27873Orientation.signs 7 0x60a1a231a031a394a19491434031) = box27873_3_gram10_run0 :=
  box27873_3_gram10_run0_eq

private def box27873_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram10_run0 0 0 1 7 (-93937805183298) false).map Grid.toRows)
private def box27873_3_gram10_left : Option (Grid 12) := box27873_3_gram10_leftRows.map Grid.ofRows
private theorem box27873_3_gram10_left_eq : splitChild? row27873Orientation.signs box27873_3_gram10_run0 0 0 1 7 (-93937805183298) false = box27873_3_gram10_left := by decide +kernel

private def box27873_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram10_run0 0 0 1 7 (-93937805183298) true).map Grid.toRows)
private def box27873_3_gram10_right : Option (Grid 12) := box27873_3_gram10_rightRows.map Grid.ofRows
private theorem box27873_3_gram10_right_eq : splitChild? row27873Orientation.signs box27873_3_gram10_run0 0 0 1 7 (-93937805183298) true = box27873_3_gram10_right := by decide +kernel

private def box27873_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram10_left.bind (run row27873Orientation.signs 5 0xa062a231213032717341))).map Grid.toRows)
private def box27873_3_gram11_run0 : Option (Grid 12) := box27873_3_gram11_run0Rows.map Grid.ofRows
private theorem box27873_3_gram11_run0_eq : (box27873_3_gram10_left.bind (run row27873Orientation.signs 5 0xa062a231213032717341)) = box27873_3_gram11_run0 := by decide +kernel

private theorem box27873_3_gram11_run : box27873_3_gram10_left.bind (run row27873Orientation.signs 5 0xa062a231213032717341) = box27873_3_gram11_run0 :=
  box27873_3_gram11_run0_eq

def box27873_3_gram11 : Tree 12 := .close 5 0xa062a231213032717341
private theorem box27873_3_gram11_checked : box27873_3_gram11.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box27873_3_gram11_run (by decide +kernel)

private def box27873_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram10_right.bind (run row27873Orientation.signs 8 0xa0727091913090a4a0727091a7417041))).map Grid.toRows)
private def box27873_3_gram12_run0 : Option (Grid 12) := box27873_3_gram12_run0Rows.map Grid.ofRows
private theorem box27873_3_gram12_run0_eq : (box27873_3_gram10_right.bind (run row27873Orientation.signs 8 0xa0727091913090a4a0727091a7417041)) = box27873_3_gram12_run0 := by decide +kernel

private theorem box27873_3_gram12_run : box27873_3_gram10_right.bind (run row27873Orientation.signs 8 0xa0727091913090a4a0727091a7417041) = box27873_3_gram12_run0 :=
  box27873_3_gram12_run0_eq

def box27873_3_gram12 : Tree 12 := .close 8 0xa0727091913090a4a0727091a7417041
private theorem box27873_3_gram12_checked : box27873_3_gram12.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box27873_3_gram12_run (by decide +kernel)

def box27873_3_gram10 : Tree 12 := .split 7 0x60a1a231a031a394a19491434031 1 7 (-93937805183298) box27873_3_gram11 box27873_3_gram12
private theorem box27873_3_gram10_checked : box27873_3_gram10.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box27873_3_gram10_run box27873_3_gram10_left_eq box27873_3_gram10_right_eq box27873_3_gram11_checked box27873_3_gram12_checked

def box27873_3_gram8 : Tree 12 := .split 0 0x0 3 4 (111177103258149) box27873_3_gram9 box27873_3_gram10
private theorem box27873_3_gram8_checked : box27873_3_gram8.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box27873_3_gram8_run box27873_3_gram8_left_eq box27873_3_gram8_right_eq box27873_3_gram9_checked box27873_3_gram10_checked

def box27873_3_gram4 : Tree 12 := .split 0 0x0 1 7 (-108427262144804) box27873_3_gram5 box27873_3_gram8
private theorem box27873_3_gram4_checked : box27873_3_gram4.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box27873_3_gram4_run box27873_3_gram4_left_eq box27873_3_gram4_right_eq box27873_3_gram5_checked box27873_3_gram8_checked

def box27873_3_gram2 : Tree 12 := .split 0 0x0 3 4 (92359399037672) box27873_3_gram3 box27873_3_gram4
private theorem box27873_3_gram2_checked : box27873_3_gram2.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27873_3_gram2_run box27873_3_gram2_left_eq box27873_3_gram2_right_eq box27873_3_gram3_checked box27873_3_gram4_checked

private theorem box27873_3_gram13_run : box27873_3_gram1_right.bind (run row27873Orientation.signs 0 0x0) = box27873_3_gram1_right :=
  run_from_zero row27873Orientation.signs 0 box27873_3_gram1_right

private def box27873_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram1_right 0 0 3 4 (92359399037672) false).map Grid.toRows)
private def box27873_3_gram13_left : Option (Grid 12) := box27873_3_gram13_leftRows.map Grid.ofRows
private theorem box27873_3_gram13_left_eq : splitChild? row27873Orientation.signs box27873_3_gram1_right 0 0 3 4 (92359399037672) false = box27873_3_gram13_left := by decide +kernel

private def box27873_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram1_right 0 0 3 4 (92359399037672) true).map Grid.toRows)
private def box27873_3_gram13_right : Option (Grid 12) := box27873_3_gram13_rightRows.map Grid.ofRows
private theorem box27873_3_gram13_right_eq : splitChild? row27873Orientation.signs box27873_3_gram1_right 0 0 3 4 (92359399037672) true = box27873_3_gram13_right := by decide +kernel

private def box27873_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram13_left.bind (run row27873Orientation.signs 32 0x40a990a4a06260b4b654a253a543b04360a1b05153415210b4a952a664b5a394a094b193ba43a54354b1a231503140314395b394a394b194a19491539143b34153415431))).map Grid.toRows)
private def box27873_3_gram14_run0 : Option (Grid 12) := box27873_3_gram14_run0Rows.map Grid.ofRows
private theorem box27873_3_gram14_run0_eq : (box27873_3_gram13_left.bind (run row27873Orientation.signs 32 0x40a990a4a06260b4b654a253a543b04360a1b05153415210b4a952a664b5a394a094b193ba43a54354b1a231503140314395b394a394b194a19491539143b34153415431)) = box27873_3_gram14_run0 := by decide +kernel

private def box27873_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram14_run0.bind (run row27873Orientation.signs 2 0x40a990a4))).map Grid.toRows)
private def box27873_3_gram14_run32 : Option (Grid 12) := box27873_3_gram14_run32Rows.map Grid.ofRows
private theorem box27873_3_gram14_run32_eq : (box27873_3_gram14_run0.bind (run row27873Orientation.signs 2 0x40a990a4)) = box27873_3_gram14_run32 := by decide +kernel

private theorem box27873_3_gram14_run : box27873_3_gram13_left.bind (run row27873Orientation.signs 34 0x40a990a4a06260b4b654a253a543b04360a1b05153415210b4a952a664b5a394a094b193ba43a54354b1a231503140314395b394a394b194a19491539143b34153415431) = box27873_3_gram14_run32 :=
  run_from_eq row27873Orientation.signs 32 2 0x40a990a4a06260b4b654a253a543b04360a1b05153415210b4a952a664b5a394a094b193ba43a54354b1a231503140314395b394a394b194a19491539143b34153415431 box27873_3_gram14_run0_eq (box27873_3_gram14_run32_eq)

def box27873_3_gram14 : Tree 12 := .close 34 0x40a990a4a06260b4b654a253a543b04360a1b05153415210b4a952a664b5a394a094b193ba43a54354b1a231503140314395b394a394b194a19491539143b34153415431
private theorem box27873_3_gram14_checked : box27873_3_gram14.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box27873_3_gram14_run (by decide +kernel)

private def box27873_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram13_right.bind (run row27873Orientation.signs 5 0xa231a394a19491434031))).map Grid.toRows)
private def box27873_3_gram15_run0 : Option (Grid 12) := box27873_3_gram15_run0Rows.map Grid.ofRows
private theorem box27873_3_gram15_run0_eq : (box27873_3_gram13_right.bind (run row27873Orientation.signs 5 0xa231a394a19491434031)) = box27873_3_gram15_run0 := by decide +kernel

private theorem box27873_3_gram15_run : box27873_3_gram13_right.bind (run row27873Orientation.signs 5 0xa231a394a19491434031) = box27873_3_gram15_run0 :=
  box27873_3_gram15_run0_eq

private def box27873_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram15_run0 0 0 1 7 (-50469434298778) false).map Grid.toRows)
private def box27873_3_gram15_left : Option (Grid 12) := box27873_3_gram15_leftRows.map Grid.ofRows
private theorem box27873_3_gram15_left_eq : splitChild? row27873Orientation.signs box27873_3_gram15_run0 0 0 1 7 (-50469434298778) false = box27873_3_gram15_left := by decide +kernel

private def box27873_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram15_run0 0 0 1 7 (-50469434298778) true).map Grid.toRows)
private def box27873_3_gram15_right : Option (Grid 12) := box27873_3_gram15_rightRows.map Grid.ofRows
private theorem box27873_3_gram15_right_eq : splitChild? row27873Orientation.signs box27873_3_gram15_run0 0 0 1 7 (-50469434298778) true = box27873_3_gram15_right := by decide +kernel

private def box27873_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram15_left.bind (run row27873Orientation.signs 3 0x54b1b1848471))).map Grid.toRows)
private def box27873_3_gram16_run0 : Option (Grid 12) := box27873_3_gram16_run0Rows.map Grid.ofRows
private theorem box27873_3_gram16_run0_eq : (box27873_3_gram15_left.bind (run row27873Orientation.signs 3 0x54b1b1848471)) = box27873_3_gram16_run0 := by decide +kernel

private theorem box27873_3_gram16_run : box27873_3_gram15_left.bind (run row27873Orientation.signs 3 0x54b1b1848471) = box27873_3_gram16_run0 :=
  box27873_3_gram16_run0_eq

private def box27873_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram16_run0 0 0 3 4 (111177103258149) false).map Grid.toRows)
private def box27873_3_gram16_left : Option (Grid 12) := box27873_3_gram16_leftRows.map Grid.ofRows
private theorem box27873_3_gram16_left_eq : splitChild? row27873Orientation.signs box27873_3_gram16_run0 0 0 3 4 (111177103258149) false = box27873_3_gram16_left := by decide +kernel

private def box27873_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram16_run0 0 0 3 4 (111177103258149) true).map Grid.toRows)
private def box27873_3_gram16_right : Option (Grid 12) := box27873_3_gram16_rightRows.map Grid.ofRows
private theorem box27873_3_gram16_right_eq : splitChild? row27873Orientation.signs box27873_3_gram16_run0 0 0 3 4 (111177103258149) true = box27873_3_gram16_right := by decide +kernel

private def box27873_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram16_left.bind (run row27873Orientation.signs 25 0xa062605252a052a6a253a543a07254b17051a7417541a531a231a0315031b1a952a6a394a194a54391435341704154314031))).map Grid.toRows)
private def box27873_3_gram17_run0 : Option (Grid 12) := box27873_3_gram17_run0Rows.map Grid.ofRows
private theorem box27873_3_gram17_run0_eq : (box27873_3_gram16_left.bind (run row27873Orientation.signs 25 0xa062605252a052a6a253a543a07254b17051a7417541a531a231a0315031b1a952a6a394a194a54391435341704154314031)) = box27873_3_gram17_run0 := by decide +kernel

private theorem box27873_3_gram17_run : box27873_3_gram16_left.bind (run row27873Orientation.signs 25 0xa062605252a052a6a253a543a07254b17051a7417541a531a231a0315031b1a952a6a394a194a54391435341704154314031) = box27873_3_gram17_run0 :=
  box27873_3_gram17_run0_eq

def box27873_3_gram17 : Tree 12 := .close 25 0xa062605252a052a6a253a543a07254b17051a7417541a531a231a0315031b1a952a6a394a194a54391435341704154314031
private theorem box27873_3_gram17_checked : box27873_3_gram17.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box27873_3_gram17_run (by decide +kernel)

private def box27873_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram16_right.bind (run row27873Orientation.signs 10 0xa0727091a741a231a031a394a194709491439043))).map Grid.toRows)
private def box27873_3_gram18_run0 : Option (Grid 12) := box27873_3_gram18_run0Rows.map Grid.ofRows
private theorem box27873_3_gram18_run0_eq : (box27873_3_gram16_right.bind (run row27873Orientation.signs 10 0xa0727091a741a231a031a394a194709491439043)) = box27873_3_gram18_run0 := by decide +kernel

private theorem box27873_3_gram18_run : box27873_3_gram16_right.bind (run row27873Orientation.signs 10 0xa0727091a741a231a031a394a194709491439043) = box27873_3_gram18_run0 :=
  box27873_3_gram18_run0_eq

def box27873_3_gram18 : Tree 12 := .close 10 0xa0727091a741a231a031a394a194709491439043
private theorem box27873_3_gram18_checked : box27873_3_gram18.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box27873_3_gram18_run (by decide +kernel)

def box27873_3_gram16 : Tree 12 := .split 3 0x54b1b1848471 3 4 (111177103258149) box27873_3_gram17 box27873_3_gram18
private theorem box27873_3_gram16_checked : box27873_3_gram16.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box27873_3_gram16_run box27873_3_gram16_left_eq box27873_3_gram16_right_eq box27873_3_gram17_checked box27873_3_gram18_checked

private def box27873_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram15_right.bind (run row27873Orientation.signs 8 0x9430431040a990a4a0727051a7417541))).map Grid.toRows)
private def box27873_3_gram19_run0 : Option (Grid 12) := box27873_3_gram19_run0Rows.map Grid.ofRows
private theorem box27873_3_gram19_run0_eq : (box27873_3_gram15_right.bind (run row27873Orientation.signs 8 0x9430431040a990a4a0727051a7417541)) = box27873_3_gram19_run0 := by decide +kernel

private theorem box27873_3_gram19_run : box27873_3_gram15_right.bind (run row27873Orientation.signs 8 0x9430431040a990a4a0727051a7417541) = box27873_3_gram19_run0 :=
  box27873_3_gram19_run0_eq

def box27873_3_gram19 : Tree 12 := .close 8 0x9430431040a990a4a0727051a7417541
private theorem box27873_3_gram19_checked : box27873_3_gram19.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box27873_3_gram19_run (by decide +kernel)

def box27873_3_gram15 : Tree 12 := .split 5 0xa231a394a19491434031 1 7 (-50469434298778) box27873_3_gram16 box27873_3_gram19
private theorem box27873_3_gram15_checked : box27873_3_gram15.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box27873_3_gram15_run box27873_3_gram15_left_eq box27873_3_gram15_right_eq box27873_3_gram16_checked box27873_3_gram19_checked

def box27873_3_gram13 : Tree 12 := .split 0 0x0 3 4 (92359399037672) box27873_3_gram14 box27873_3_gram15
private theorem box27873_3_gram13_checked : box27873_3_gram13.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box27873_3_gram13_run box27873_3_gram13_left_eq box27873_3_gram13_right_eq box27873_3_gram14_checked box27873_3_gram15_checked

def box27873_3_gram1 : Tree 12 := .split 5 0x75945043435153415431 1 7 (-79448348221791) box27873_3_gram2 box27873_3_gram13
private theorem box27873_3_gram1_checked : box27873_3_gram1.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27873_3_gram1_run box27873_3_gram1_left_eq box27873_3_gram1_right_eq box27873_3_gram2_checked box27873_3_gram13_checked

private def box27873_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram0_right.bind (run row27873Orientation.signs 2 0x70944031))).map Grid.toRows)
private def box27873_3_gram20_run0 : Option (Grid 12) := box27873_3_gram20_run0Rows.map Grid.ofRows
private theorem box27873_3_gram20_run0_eq : (box27873_3_gram0_right.bind (run row27873Orientation.signs 2 0x70944031)) = box27873_3_gram20_run0 := by decide +kernel

private theorem box27873_3_gram20_run : box27873_3_gram0_right.bind (run row27873Orientation.signs 2 0x70944031) = box27873_3_gram20_run0 :=
  box27873_3_gram20_run0_eq

private def box27873_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram20_run0 0 0 1 7 (-79448348221791) false).map Grid.toRows)
private def box27873_3_gram20_left : Option (Grid 12) := box27873_3_gram20_leftRows.map Grid.ofRows
private theorem box27873_3_gram20_left_eq : splitChild? row27873Orientation.signs box27873_3_gram20_run0 0 0 1 7 (-79448348221791) false = box27873_3_gram20_left := by decide +kernel

private def box27873_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram20_run0 0 0 1 7 (-79448348221791) true).map Grid.toRows)
private def box27873_3_gram20_right : Option (Grid 12) := box27873_3_gram20_rightRows.map Grid.ofRows
private theorem box27873_3_gram20_right_eq : splitChild? row27873Orientation.signs box27873_3_gram20_run0 0 0 1 7 (-79448348221791) true = box27873_3_gram20_right := by decide +kernel

private theorem box27873_3_gram21_run : box27873_3_gram20_left.bind (run row27873Orientation.signs 0 0x0) = box27873_3_gram20_left :=
  run_from_zero row27873Orientation.signs 0 box27873_3_gram20_left

private def box27873_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram20_left 0 0 3 4 (167630217122436) false).map Grid.toRows)
private def box27873_3_gram21_left : Option (Grid 12) := box27873_3_gram21_leftRows.map Grid.ofRows
private theorem box27873_3_gram21_left_eq : splitChild? row27873Orientation.signs box27873_3_gram20_left 0 0 3 4 (167630217122436) false = box27873_3_gram21_left := by decide +kernel

private def box27873_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram20_left 0 0 3 4 (167630217122436) true).map Grid.toRows)
private def box27873_3_gram21_right : Option (Grid 12) := box27873_3_gram21_rightRows.map Grid.ofRows
private theorem box27873_3_gram21_right_eq : splitChild? row27873Orientation.signs box27873_3_gram20_left 0 0 3 4 (167630217122436) true = box27873_3_gram21_right := by decide +kernel

private def box27873_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram21_left.bind (run row27873Orientation.signs 1 0xa394))).map Grid.toRows)
private def box27873_3_gram22_run0 : Option (Grid 12) := box27873_3_gram22_run0Rows.map Grid.ofRows
private theorem box27873_3_gram22_run0_eq : (box27873_3_gram21_left.bind (run row27873Orientation.signs 1 0xa394)) = box27873_3_gram22_run0 := by decide +kernel

private theorem box27873_3_gram22_run : box27873_3_gram21_left.bind (run row27873Orientation.signs 1 0xa394) = box27873_3_gram22_run0 :=
  box27873_3_gram22_run0_eq

private def box27873_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram22_run0 0 0 1 7 (-108332278654428) false).map Grid.toRows)
private def box27873_3_gram22_left : Option (Grid 12) := box27873_3_gram22_leftRows.map Grid.ofRows
private theorem box27873_3_gram22_left_eq : splitChild? row27873Orientation.signs box27873_3_gram22_run0 0 0 1 7 (-108332278654428) false = box27873_3_gram22_left := by decide +kernel

private def box27873_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram22_run0 0 0 1 7 (-108332278654428) true).map Grid.toRows)
private def box27873_3_gram22_right : Option (Grid 12) := box27873_3_gram22_rightRows.map Grid.ofRows
private theorem box27873_3_gram22_right_eq : splitChild? row27873Orientation.signs box27873_3_gram22_run0 0 0 1 7 (-108332278654428) true = box27873_3_gram22_right := by decide +kernel

private def box27873_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram22_left.bind (run row27873Orientation.signs 9 0x71848471a231321021877184847171848174))).map Grid.toRows)
private def box27873_3_gram23_run0 : Option (Grid 12) := box27873_3_gram23_run0Rows.map Grid.ofRows
private theorem box27873_3_gram23_run0_eq : (box27873_3_gram22_left.bind (run row27873Orientation.signs 9 0x71848471a231321021877184847171848174)) = box27873_3_gram23_run0 := by decide +kernel

private theorem box27873_3_gram23_run : box27873_3_gram22_left.bind (run row27873Orientation.signs 9 0x71848471a231321021877184847171848174) = box27873_3_gram23_run0 :=
  box27873_3_gram23_run0_eq

private def box27873_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram23_run0 0 0 3 4 (148812512300531) false).map Grid.toRows)
private def box27873_3_gram23_left : Option (Grid 12) := box27873_3_gram23_leftRows.map Grid.ofRows
private theorem box27873_3_gram23_left_eq : splitChild? row27873Orientation.signs box27873_3_gram23_run0 0 0 3 4 (148812512300531) false = box27873_3_gram23_left := by decide +kernel

private def box27873_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram23_run0 0 0 3 4 (148812512300531) true).map Grid.toRows)
private def box27873_3_gram23_right : Option (Grid 12) := box27873_3_gram23_rightRows.map Grid.ofRows
private theorem box27873_3_gram23_right_eq : splitChild? row27873Orientation.signs box27873_3_gram23_run0 0 0 3 4 (148812512300531) true = box27873_3_gram23_right := by decide +kernel

private def box27873_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram23_left.bind (run row27873Orientation.signs 14 0x439090a4a06260a1a2313210a394a194a09421739143904373414031))).map Grid.toRows)
private def box27873_3_gram24_run0 : Option (Grid 12) := box27873_3_gram24_run0Rows.map Grid.ofRows
private theorem box27873_3_gram24_run0_eq : (box27873_3_gram23_left.bind (run row27873Orientation.signs 14 0x439090a4a06260a1a2313210a394a194a09421739143904373414031)) = box27873_3_gram24_run0 := by decide +kernel

private theorem box27873_3_gram24_run : box27873_3_gram23_left.bind (run row27873Orientation.signs 14 0x439090a4a06260a1a2313210a394a194a09421739143904373414031) = box27873_3_gram24_run0 :=
  box27873_3_gram24_run0_eq

def box27873_3_gram24 : Tree 12 := .close 14 0x439090a4a06260a1a2313210a394a194a09421739143904373414031
private theorem box27873_3_gram24_checked : box27873_3_gram24.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram23_left = true :=
  Tree.checkToFrom_close_eq box27873_3_gram24_run (by decide +kernel)

private def box27873_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram23_right.bind (run row27873Orientation.signs 9 0xa273a79173419140a394a094914390434031))).map Grid.toRows)
private def box27873_3_gram25_run0 : Option (Grid 12) := box27873_3_gram25_run0Rows.map Grid.ofRows
private theorem box27873_3_gram25_run0_eq : (box27873_3_gram23_right.bind (run row27873Orientation.signs 9 0xa273a79173419140a394a094914390434031)) = box27873_3_gram25_run0 := by decide +kernel

private theorem box27873_3_gram25_run : box27873_3_gram23_right.bind (run row27873Orientation.signs 9 0xa273a79173419140a394a094914390434031) = box27873_3_gram25_run0 :=
  box27873_3_gram25_run0_eq

private def box27873_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram25_run0 0 0 1 7 (-121227777981560) false).map Grid.toRows)
private def box27873_3_gram25_left : Option (Grid 12) := box27873_3_gram25_leftRows.map Grid.ofRows
private theorem box27873_3_gram25_left_eq : splitChild? row27873Orientation.signs box27873_3_gram25_run0 0 0 1 7 (-121227777981560) false = box27873_3_gram25_left := by decide +kernel

private def box27873_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram25_run0 0 0 1 7 (-121227777981560) true).map Grid.toRows)
private def box27873_3_gram25_right : Option (Grid 12) := box27873_3_gram25_rightRows.map Grid.ofRows
private theorem box27873_3_gram25_right_eq : splitChild? row27873Orientation.signs box27873_3_gram25_run0 0 0 1 7 (-121227777981560) true = box27873_3_gram25_right := by decide +kernel

private def box27873_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram25_left.bind (run row27873Orientation.signs 13 0xa0727041a231a7402130321021877184a072a791847132717041))).map Grid.toRows)
private def box27873_3_gram26_run0 : Option (Grid 12) := box27873_3_gram26_run0Rows.map Grid.ofRows
private theorem box27873_3_gram26_run0_eq : (box27873_3_gram25_left.bind (run row27873Orientation.signs 13 0xa0727041a231a7402130321021877184a072a791847132717041)) = box27873_3_gram26_run0 := by decide +kernel

private theorem box27873_3_gram26_run : box27873_3_gram25_left.bind (run row27873Orientation.signs 13 0xa0727041a231a7402130321021877184a072a791847132717041) = box27873_3_gram26_run0 :=
  box27873_3_gram26_run0_eq

def box27873_3_gram26 : Tree 12 := .close 13 0xa0727041a231a7402130321021877184a072a791847132717041
private theorem box27873_3_gram26_checked : box27873_3_gram26.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box27873_3_gram26_run (by decide +kernel)

private def box27873_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram25_right.bind (run row27873Orientation.signs 3 0xa072a7917041))).map Grid.toRows)
private def box27873_3_gram27_run0 : Option (Grid 12) := box27873_3_gram27_run0Rows.map Grid.ofRows
private theorem box27873_3_gram27_run0_eq : (box27873_3_gram25_right.bind (run row27873Orientation.signs 3 0xa072a7917041)) = box27873_3_gram27_run0 := by decide +kernel

private theorem box27873_3_gram27_run : box27873_3_gram25_right.bind (run row27873Orientation.signs 3 0xa072a7917041) = box27873_3_gram27_run0 :=
  box27873_3_gram27_run0_eq

def box27873_3_gram27 : Tree 12 := .close 3 0xa072a7917041
private theorem box27873_3_gram27_checked : box27873_3_gram27.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box27873_3_gram27_run (by decide +kernel)

def box27873_3_gram25 : Tree 12 := .split 9 0xa273a79173419140a394a094914390434031 1 7 (-121227777981560) box27873_3_gram26 box27873_3_gram27
private theorem box27873_3_gram25_checked : box27873_3_gram25.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram23_right = true :=
  Tree.checkToFrom_split_eq box27873_3_gram25_run box27873_3_gram25_left_eq box27873_3_gram25_right_eq box27873_3_gram26_checked box27873_3_gram27_checked

def box27873_3_gram23 : Tree 12 := .split 9 0x71848471a231321021877184847171848174 3 4 (148812512300531) box27873_3_gram24 box27873_3_gram25
private theorem box27873_3_gram23_checked : box27873_3_gram23.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram22_left = true :=
  Tree.checkToFrom_split_eq box27873_3_gram23_run box27873_3_gram23_left_eq box27873_3_gram23_right_eq box27873_3_gram24_checked box27873_3_gram25_checked

private theorem box27873_3_gram28_run : box27873_3_gram22_right.bind (run row27873Orientation.signs 0 0x0) = box27873_3_gram22_right :=
  run_from_zero row27873Orientation.signs 0 box27873_3_gram22_right

private def box27873_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram22_right 0 0 3 4 (148812512300531) false).map Grid.toRows)
private def box27873_3_gram28_left : Option (Grid 12) := box27873_3_gram28_leftRows.map Grid.ofRows
private theorem box27873_3_gram28_left_eq : splitChild? row27873Orientation.signs box27873_3_gram22_right 0 0 3 4 (148812512300531) false = box27873_3_gram28_left := by decide +kernel

private def box27873_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram22_right 0 0 3 4 (148812512300531) true).map Grid.toRows)
private def box27873_3_gram28_right : Option (Grid 12) := box27873_3_gram28_rightRows.map Grid.ofRows
private theorem box27873_3_gram28_right_eq : splitChild? row27873Orientation.signs box27873_3_gram22_right 0 0 3 4 (148812512300531) true = box27873_3_gram28_right := by decide +kernel

private def box27873_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram28_left.bind (run row27873Orientation.signs 9 0x60a1a231a031a1949140a394914390434031))).map Grid.toRows)
private def box27873_3_gram29_run0 : Option (Grid 12) := box27873_3_gram29_run0Rows.map Grid.ofRows
private theorem box27873_3_gram29_run0_eq : (box27873_3_gram28_left.bind (run row27873Orientation.signs 9 0x60a1a231a031a1949140a394914390434031)) = box27873_3_gram29_run0 := by decide +kernel

private theorem box27873_3_gram29_run : box27873_3_gram28_left.bind (run row27873Orientation.signs 9 0x60a1a231a031a1949140a394914390434031) = box27873_3_gram29_run0 :=
  box27873_3_gram29_run0_eq

private def box27873_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram29_run0 0 0 1 7 (-93890313438110) false).map Grid.toRows)
private def box27873_3_gram29_left : Option (Grid 12) := box27873_3_gram29_leftRows.map Grid.ofRows
private theorem box27873_3_gram29_left_eq : splitChild? row27873Orientation.signs box27873_3_gram29_run0 0 0 1 7 (-93890313438110) false = box27873_3_gram29_left := by decide +kernel

private def box27873_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram29_run0 0 0 1 7 (-93890313438110) true).map Grid.toRows)
private def box27873_3_gram29_right : Option (Grid 12) := box27873_3_gram29_rightRows.map Grid.ofRows
private theorem box27873_3_gram29_right_eq : splitChild? row27873Orientation.signs box27873_3_gram29_run0 0 0 1 7 (-93890313438110) true = box27873_3_gram29_right := by decide +kernel

private def box27873_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram29_left.bind (run row27873Orientation.signs 9 0x913090a4a062a273a23132102173a7417341))).map Grid.toRows)
private def box27873_3_gram30_run0 : Option (Grid 12) := box27873_3_gram30_run0Rows.map Grid.ofRows
private theorem box27873_3_gram30_run0_eq : (box27873_3_gram29_left.bind (run row27873Orientation.signs 9 0x913090a4a062a273a23132102173a7417341)) = box27873_3_gram30_run0 := by decide +kernel

private theorem box27873_3_gram30_run : box27873_3_gram29_left.bind (run row27873Orientation.signs 9 0x913090a4a062a273a23132102173a7417341) = box27873_3_gram30_run0 :=
  box27873_3_gram30_run0_eq

def box27873_3_gram30 : Tree 12 := .close 9 0x913090a4a062a273a23132102173a7417341
private theorem box27873_3_gram30_checked : box27873_3_gram30.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram29_left = true :=
  Tree.checkToFrom_close_eq box27873_3_gram30_run (by decide +kernel)

private def box27873_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram29_right.bind (run row27873Orientation.signs 3 0xa0727091a741))).map Grid.toRows)
private def box27873_3_gram31_run0 : Option (Grid 12) := box27873_3_gram31_run0Rows.map Grid.ofRows
private theorem box27873_3_gram31_run0_eq : (box27873_3_gram29_right.bind (run row27873Orientation.signs 3 0xa0727091a741)) = box27873_3_gram31_run0 := by decide +kernel

private theorem box27873_3_gram31_run : box27873_3_gram29_right.bind (run row27873Orientation.signs 3 0xa0727091a741) = box27873_3_gram31_run0 :=
  box27873_3_gram31_run0_eq

def box27873_3_gram31 : Tree 12 := .close 3 0xa0727091a741
private theorem box27873_3_gram31_checked : box27873_3_gram31.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram29_right = true :=
  Tree.checkToFrom_close_eq box27873_3_gram31_run (by decide +kernel)

def box27873_3_gram29 : Tree 12 := .split 9 0x60a1a231a031a1949140a394914390434031 1 7 (-93890313438110) box27873_3_gram30 box27873_3_gram31
private theorem box27873_3_gram29_checked : box27873_3_gram29.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram28_left = true :=
  Tree.checkToFrom_split_eq box27873_3_gram29_run box27873_3_gram29_left_eq box27873_3_gram29_right_eq box27873_3_gram30_checked box27873_3_gram31_checked

private def box27873_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram28_right.bind (run row27873Orientation.signs 10 0xa072a7917041a2317031a0949143904373414031))).map Grid.toRows)
private def box27873_3_gram32_run0 : Option (Grid 12) := box27873_3_gram32_run0Rows.map Grid.ofRows
private theorem box27873_3_gram32_run0_eq : (box27873_3_gram28_right.bind (run row27873Orientation.signs 10 0xa072a7917041a2317031a0949143904373414031)) = box27873_3_gram32_run0 := by decide +kernel

private theorem box27873_3_gram32_run : box27873_3_gram28_right.bind (run row27873Orientation.signs 10 0xa072a7917041a2317031a0949143904373414031) = box27873_3_gram32_run0 :=
  box27873_3_gram32_run0_eq

def box27873_3_gram32 : Tree 12 := .close 10 0xa072a7917041a2317031a0949143904373414031
private theorem box27873_3_gram32_checked : box27873_3_gram32.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box27873_3_gram32_run (by decide +kernel)

def box27873_3_gram28 : Tree 12 := .split 0 0x0 3 4 (148812512300531) box27873_3_gram29 box27873_3_gram32
private theorem box27873_3_gram28_checked : box27873_3_gram28.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram22_right = true :=
  Tree.checkToFrom_split_eq box27873_3_gram28_run box27873_3_gram28_left_eq box27873_3_gram28_right_eq box27873_3_gram29_checked box27873_3_gram32_checked

def box27873_3_gram22 : Tree 12 := .split 1 0xa394 1 7 (-108332278654428) box27873_3_gram23 box27873_3_gram28
private theorem box27873_3_gram22_checked : box27873_3_gram22.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram21_left = true :=
  Tree.checkToFrom_split_eq box27873_3_gram22_run box27873_3_gram22_left_eq box27873_3_gram22_right_eq box27873_3_gram23_checked box27873_3_gram28_checked

private def box27873_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram21_right.bind (run row27873Orientation.signs 2 0xa8748431))).map Grid.toRows)
private def box27873_3_gram33_run0 : Option (Grid 12) := box27873_3_gram33_run0Rows.map Grid.ofRows
private theorem box27873_3_gram33_run0_eq : (box27873_3_gram21_right.bind (run row27873Orientation.signs 2 0xa8748431)) = box27873_3_gram33_run0 := by decide +kernel

private theorem box27873_3_gram33_run : box27873_3_gram21_right.bind (run row27873Orientation.signs 2 0xa8748431) = box27873_3_gram33_run0 :=
  box27873_3_gram33_run0_eq

private def box27873_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram33_run0 0 0 1 7 (-106506698906643) false).map Grid.toRows)
private def box27873_3_gram33_left : Option (Grid 12) := box27873_3_gram33_leftRows.map Grid.ofRows
private theorem box27873_3_gram33_left_eq : splitChild? row27873Orientation.signs box27873_3_gram33_run0 0 0 1 7 (-106506698906643) false = box27873_3_gram33_left := by decide +kernel

private def box27873_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram33_run0 0 0 1 7 (-106506698906643) true).map Grid.toRows)
private def box27873_3_gram33_right : Option (Grid 12) := box27873_3_gram33_rightRows.map Grid.ofRows
private theorem box27873_3_gram33_right_eq : splitChild? row27873Orientation.signs box27873_3_gram33_run0 0 0 1 7 (-106506698906643) true = box27873_3_gram33_right := by decide +kernel

private def box27873_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram33_left.bind (run row27873Orientation.signs 32 0xa072a791913090a491a3a072a310a094a2739073a0723210a174a2732173a74373417041703140313210a3947184217391434381a2818431321081742173a84382717341))).map Grid.toRows)
private def box27873_3_gram34_run0 : Option (Grid 12) := box27873_3_gram34_run0Rows.map Grid.ofRows
private theorem box27873_3_gram34_run0_eq : (box27873_3_gram33_left.bind (run row27873Orientation.signs 32 0xa072a791913090a491a3a072a310a094a2739073a0723210a174a2732173a74373417041703140313210a3947184217391434381a2818431321081742173a84382717341)) = box27873_3_gram34_run0 := by decide +kernel

private def box27873_3_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram34_run0.bind (run row27873Orientation.signs 2 0xa072a791))).map Grid.toRows)
private def box27873_3_gram34_run32 : Option (Grid 12) := box27873_3_gram34_run32Rows.map Grid.ofRows
private theorem box27873_3_gram34_run32_eq : (box27873_3_gram34_run0.bind (run row27873Orientation.signs 2 0xa072a791)) = box27873_3_gram34_run32 := by decide +kernel

private theorem box27873_3_gram34_run : box27873_3_gram33_left.bind (run row27873Orientation.signs 34 0xa072a791913090a491a3a072a310a094a2739073a0723210a174a2732173a74373417041703140313210a3947184217391434381a2818431321081742173a84382717341) = box27873_3_gram34_run32 :=
  run_from_eq row27873Orientation.signs 32 2 0xa072a791913090a491a3a072a310a094a2739073a0723210a174a2732173a74373417041703140313210a3947184217391434381a2818431321081742173a84382717341 box27873_3_gram34_run0_eq (box27873_3_gram34_run32_eq)

def box27873_3_gram34 : Tree 12 := .close 34 0xa072a791913090a491a3a072a310a094a2739073a0723210a174a2732173a74373417041703140313210a3947184217391434381a2818431321081742173a84382717341
private theorem box27873_3_gram34_checked : box27873_3_gram34.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram33_left = true :=
  Tree.checkToFrom_close_eq box27873_3_gram34_run (by decide +kernel)

private def box27873_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram33_right.bind (run row27873Orientation.signs 10 0xa072a281a731a0317031a19491749173a8437341))).map Grid.toRows)
private def box27873_3_gram35_run0 : Option (Grid 12) := box27873_3_gram35_run0Rows.map Grid.ofRows
private theorem box27873_3_gram35_run0_eq : (box27873_3_gram33_right.bind (run row27873Orientation.signs 10 0xa072a281a731a0317031a19491749173a8437341)) = box27873_3_gram35_run0 := by decide +kernel

private theorem box27873_3_gram35_run : box27873_3_gram33_right.bind (run row27873Orientation.signs 10 0xa072a281a731a0317031a19491749173a8437341) = box27873_3_gram35_run0 :=
  box27873_3_gram35_run0_eq

def box27873_3_gram35 : Tree 12 := .close 10 0xa072a281a731a0317031a19491749173a8437341
private theorem box27873_3_gram35_checked : box27873_3_gram35.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram33_right = true :=
  Tree.checkToFrom_close_eq box27873_3_gram35_run (by decide +kernel)

def box27873_3_gram33 : Tree 12 := .split 2 0xa8748431 1 7 (-106506698906643) box27873_3_gram34 box27873_3_gram35
private theorem box27873_3_gram33_checked : box27873_3_gram33.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram21_right = true :=
  Tree.checkToFrom_split_eq box27873_3_gram33_run box27873_3_gram33_left_eq box27873_3_gram33_right_eq box27873_3_gram34_checked box27873_3_gram35_checked

def box27873_3_gram21 : Tree 12 := .split 0 0x0 3 4 (167630217122436) box27873_3_gram22 box27873_3_gram33
private theorem box27873_3_gram21_checked : box27873_3_gram21.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram20_left = true :=
  Tree.checkToFrom_split_eq box27873_3_gram21_run box27873_3_gram21_left_eq box27873_3_gram21_right_eq box27873_3_gram22_checked box27873_3_gram33_checked

private def box27873_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram20_right.bind (run row27873Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27873_3_gram36_run0 : Option (Grid 12) := box27873_3_gram36_run0Rows.map Grid.ofRows
private theorem box27873_3_gram36_run0_eq : (box27873_3_gram20_right.bind (run row27873Orientation.signs 1 0x9174)) = box27873_3_gram36_run0 := by decide +kernel

private theorem box27873_3_gram36_run : box27873_3_gram20_right.bind (run row27873Orientation.signs 1 0x9174) = box27873_3_gram36_run0 :=
  box27873_3_gram36_run0_eq

private def box27873_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram36_run0 0 0 3 4 (167630217122436) false).map Grid.toRows)
private def box27873_3_gram36_left : Option (Grid 12) := box27873_3_gram36_leftRows.map Grid.ofRows
private theorem box27873_3_gram36_left_eq : splitChild? row27873Orientation.signs box27873_3_gram36_run0 0 0 3 4 (167630217122436) false = box27873_3_gram36_left := by decide +kernel

private def box27873_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_3_gram36_run0 0 0 3 4 (167630217122436) true).map Grid.toRows)
private def box27873_3_gram36_right : Option (Grid 12) := box27873_3_gram36_rightRows.map Grid.ofRows
private theorem box27873_3_gram36_right_eq : splitChild? row27873Orientation.signs box27873_3_gram36_run0 0 0 3 4 (167630217122436) true = box27873_3_gram36_right := by decide +kernel

private def box27873_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram36_left.bind (run row27873Orientation.signs 13 0xa07270a17094a0727091a741a231a0319031a394a19471949143))).map Grid.toRows)
private def box27873_3_gram37_run0 : Option (Grid 12) := box27873_3_gram37_run0Rows.map Grid.ofRows
private theorem box27873_3_gram37_run0_eq : (box27873_3_gram36_left.bind (run row27873Orientation.signs 13 0xa07270a17094a0727091a741a231a0319031a394a19471949143)) = box27873_3_gram37_run0 := by decide +kernel

private theorem box27873_3_gram37_run : box27873_3_gram36_left.bind (run row27873Orientation.signs 13 0xa07270a17094a0727091a741a231a0319031a394a19471949143) = box27873_3_gram37_run0 :=
  box27873_3_gram37_run0_eq

def box27873_3_gram37 : Tree 12 := .close 13 0xa07270a17094a0727091a741a231a0319031a394a19471949143
private theorem box27873_3_gram37_checked : box27873_3_gram37.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram36_left = true :=
  Tree.checkToFrom_close_eq box27873_3_gram37_run (by decide +kernel)

private def box27873_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_3_gram36_right.bind (run row27873Orientation.signs 2 0x41939143))).map Grid.toRows)
private def box27873_3_gram38_run0 : Option (Grid 12) := box27873_3_gram38_run0Rows.map Grid.ofRows
private theorem box27873_3_gram38_run0_eq : (box27873_3_gram36_right.bind (run row27873Orientation.signs 2 0x41939143)) = box27873_3_gram38_run0 := by decide +kernel

private theorem box27873_3_gram38_run : box27873_3_gram36_right.bind (run row27873Orientation.signs 2 0x41939143) = box27873_3_gram38_run0 :=
  box27873_3_gram38_run0_eq

def box27873_3_gram38 : Tree 12 := .close 2 0x41939143
private theorem box27873_3_gram38_checked : box27873_3_gram38.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram36_right = true :=
  Tree.checkToFrom_close_eq box27873_3_gram38_run (by decide +kernel)

def box27873_3_gram36 : Tree 12 := .split 1 0x9174 3 4 (167630217122436) box27873_3_gram37 box27873_3_gram38
private theorem box27873_3_gram36_checked : box27873_3_gram36.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram20_right = true :=
  Tree.checkToFrom_split_eq box27873_3_gram36_run box27873_3_gram36_left_eq box27873_3_gram36_right_eq box27873_3_gram37_checked box27873_3_gram38_checked

def box27873_3_gram20 : Tree 12 := .split 2 0x70944031 1 7 (-79448348221791) box27873_3_gram21 box27873_3_gram36
private theorem box27873_3_gram20_checked : box27873_3_gram20.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27873_3_gram20_run box27873_3_gram20_left_eq box27873_3_gram20_right_eq box27873_3_gram21_checked box27873_3_gram36_checked

def box27873_3_gram0 : Tree 12 := .split 13 0x321054b121303210b18484b121303210b1857094a04121303210 3 4 (129994807478627) box27873_3_gram1 box27873_3_gram20
private theorem box27873_3_gram0_checked : box27873_3_gram0.checkToFrom row27873Orientation.signs (fun _ => false) box27873_3_start = true :=
  Tree.checkToFrom_split_eq box27873_3_gram0_run box27873_3_gram0_left_eq box27873_3_gram0_right_eq box27873_3_gram1_checked box27873_3_gram20_checked

def box27873_3 : CoherenceTree 12 := .box box27873_3_gram0

theorem box27873_3_checked : box27873_3.withAngles row27873Pattern row27873Orientation.signs row27873Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27873Pattern) (s := row27873Orientation.signs) (cuts := row27873Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27873_3_gram0)
    box27873_3_start_eq box27873_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
