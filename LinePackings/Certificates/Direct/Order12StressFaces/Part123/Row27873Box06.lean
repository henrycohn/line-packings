module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27873 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27873_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27873Pattern row27873Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27873_6_start : Option (Grid 12) := box27873_6_startRows.map Grid.ofRows
private theorem box27873_6_start_eq : (some (angleStart row27873Pattern row27873Cuts (206004498580110, 206373934487043))) = box27873_6_start := by decide +kernel

private def box27873_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_start.bind (run row27873Orientation.signs 18 0x321085b154b1b781435121303210b18484b154b1b1842130321084b77094a04121303210))).map Grid.toRows)
private def box27873_6_gram0_run0 : Option (Grid 12) := box27873_6_gram0_run0Rows.map Grid.ofRows
private theorem box27873_6_gram0_run0_eq : (box27873_6_start.bind (run row27873Orientation.signs 18 0x321085b154b1b781435121303210b18484b154b1b1842130321084b77094a04121303210)) = box27873_6_gram0_run0 := by decide +kernel

private theorem box27873_6_gram0_run : box27873_6_start.bind (run row27873Orientation.signs 18 0x321085b154b1b781435121303210b18484b154b1b1842130321084b77094a04121303210) = box27873_6_gram0_run0 :=
  box27873_6_gram0_run0_eq

private def box27873_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram0_run0 0 0 3 4 (133351947599437) false).map Grid.toRows)
private def box27873_6_gram0_left : Option (Grid 12) := box27873_6_gram0_leftRows.map Grid.ofRows
private theorem box27873_6_gram0_left_eq : splitChild? row27873Orientation.signs box27873_6_gram0_run0 0 0 3 4 (133351947599437) false = box27873_6_gram0_left := by decide +kernel

private def box27873_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram0_run0 0 0 3 4 (133351947599437) true).map Grid.toRows)
private def box27873_6_gram0_right : Option (Grid 12) := box27873_6_gram0_rightRows.map Grid.ofRows
private theorem box27873_6_gram0_right_eq : splitChild? row27873Orientation.signs box27873_6_gram0_run0 0 0 3 4 (133351947599437) true = box27873_6_gram0_right := by decide +kernel

private def box27873_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram0_left.bind (run row27873Orientation.signs 4 0x75b4504353415431))).map Grid.toRows)
private def box27873_6_gram1_run0 : Option (Grid 12) := box27873_6_gram1_run0Rows.map Grid.ofRows
private theorem box27873_6_gram1_run0_eq : (box27873_6_gram0_left.bind (run row27873Orientation.signs 4 0x75b4504353415431)) = box27873_6_gram1_run0 := by decide +kernel

private theorem box27873_6_gram1_run : box27873_6_gram0_left.bind (run row27873Orientation.signs 4 0x75b4504353415431) = box27873_6_gram1_run0 :=
  box27873_6_gram1_run0_eq

private def box27873_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram1_run0 0 0 1 7 (-79716046835269) false).map Grid.toRows)
private def box27873_6_gram1_left : Option (Grid 12) := box27873_6_gram1_leftRows.map Grid.ofRows
private theorem box27873_6_gram1_left_eq : splitChild? row27873Orientation.signs box27873_6_gram1_run0 0 0 1 7 (-79716046835269) false = box27873_6_gram1_left := by decide +kernel

private def box27873_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram1_run0 0 0 1 7 (-79716046835269) true).map Grid.toRows)
private def box27873_6_gram1_right : Option (Grid 12) := box27873_6_gram1_rightRows.map Grid.ofRows
private theorem box27873_6_gram1_right_eq : splitChild? row27873Orientation.signs box27873_6_gram1_run0 0 0 1 7 (-79716046835269) true = box27873_6_gram1_right := by decide +kernel

private def box27873_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram1_left.bind (run row27873Orientation.signs 1 0x8271))).map Grid.toRows)
private def box27873_6_gram2_run0 : Option (Grid 12) := box27873_6_gram2_run0Rows.map Grid.ofRows
private theorem box27873_6_gram2_run0_eq : (box27873_6_gram1_left.bind (run row27873Orientation.signs 1 0x8271)) = box27873_6_gram2_run0 := by decide +kernel

private theorem box27873_6_gram2_run : box27873_6_gram1_left.bind (run row27873Orientation.signs 1 0x8271) = box27873_6_gram2_run0 :=
  box27873_6_gram2_run0_eq

private def box27873_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram2_run0 0 0 3 4 (96840954155634) false).map Grid.toRows)
private def box27873_6_gram2_left : Option (Grid 12) := box27873_6_gram2_leftRows.map Grid.ofRows
private theorem box27873_6_gram2_left_eq : splitChild? row27873Orientation.signs box27873_6_gram2_run0 0 0 3 4 (96840954155634) false = box27873_6_gram2_left := by decide +kernel

private def box27873_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram2_run0 0 0 3 4 (96840954155634) true).map Grid.toRows)
private def box27873_6_gram2_right : Option (Grid 12) := box27873_6_gram2_rightRows.map Grid.ofRows
private theorem box27873_6_gram2_right_eq : splitChild? row27873Orientation.signs box27873_6_gram2_run0 0 0 3 4 (96840954155634) true = box27873_6_gram2_right := by decide +kernel

private def box27873_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram2_left.bind (run row27873Orientation.signs 30 0xa0626052503152a6a253a54354b153415210b4a952a6a394a094b193a253ba43a54354b15031403152874395b394a394b19491437541b34153415431))).map Grid.toRows)
private def box27873_6_gram3_run0 : Option (Grid 12) := box27873_6_gram3_run0Rows.map Grid.ofRows
private theorem box27873_6_gram3_run0_eq : (box27873_6_gram2_left.bind (run row27873Orientation.signs 30 0xa0626052503152a6a253a54354b153415210b4a952a6a394a094b193a253ba43a54354b15031403152874395b394a394b19491437541b34153415431)) = box27873_6_gram3_run0 := by decide +kernel

private theorem box27873_6_gram3_run : box27873_6_gram2_left.bind (run row27873Orientation.signs 30 0xa0626052503152a6a253a54354b153415210b4a952a6a394a094b193a253ba43a54354b15031403152874395b394a394b19491437541b34153415431) = box27873_6_gram3_run0 :=
  box27873_6_gram3_run0_eq

def box27873_6_gram3 : Tree 12 := .close 30 0xa0626052503152a6a253a54354b153415210b4a952a6a394a094b193a253ba43a54354b15031403152874395b394a394b19491437541b34153415431
private theorem box27873_6_gram3_checked : box27873_6_gram3.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box27873_6_gram3_run (by decide +kernel)

private theorem box27873_6_gram4_run : box27873_6_gram2_right.bind (run row27873Orientation.signs 0 0x0) = box27873_6_gram2_right :=
  run_from_zero row27873Orientation.signs 0 box27873_6_gram2_right

private def box27873_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram2_right 0 0 1 7 (-107276339330821) false).map Grid.toRows)
private def box27873_6_gram4_left : Option (Grid 12) := box27873_6_gram4_leftRows.map Grid.ofRows
private theorem box27873_6_gram4_left_eq : splitChild? row27873Orientation.signs box27873_6_gram2_right 0 0 1 7 (-107276339330821) false = box27873_6_gram4_left := by decide +kernel

private def box27873_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram2_right 0 0 1 7 (-107276339330821) true).map Grid.toRows)
private def box27873_6_gram4_right : Option (Grid 12) := box27873_6_gram4_rightRows.map Grid.ofRows
private theorem box27873_6_gram4_right_eq : splitChild? row27873Orientation.signs box27873_6_gram2_right 0 0 1 7 (-107276339330821) true = box27873_6_gram4_right := by decide +kernel

private def box27873_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram4_left.bind (run row27873Orientation.signs 8 0x71848471718484713210218771848174))).map Grid.toRows)
private def box27873_6_gram5_run0 : Option (Grid 12) := box27873_6_gram5_run0Rows.map Grid.ofRows
private theorem box27873_6_gram5_run0_eq : (box27873_6_gram4_left.bind (run row27873Orientation.signs 8 0x71848471718484713210218771848174)) = box27873_6_gram5_run0 := by decide +kernel

private theorem box27873_6_gram5_run : box27873_6_gram4_left.bind (run row27873Orientation.signs 8 0x71848471718484713210218771848174) = box27873_6_gram5_run0 :=
  box27873_6_gram5_run0_eq

private def box27873_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram5_run0 0 0 3 4 (115096450877535) false).map Grid.toRows)
private def box27873_6_gram5_left : Option (Grid 12) := box27873_6_gram5_leftRows.map Grid.ofRows
private theorem box27873_6_gram5_left_eq : splitChild? row27873Orientation.signs box27873_6_gram5_run0 0 0 3 4 (115096450877535) false = box27873_6_gram5_left := by decide +kernel

private def box27873_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram5_run0 0 0 3 4 (115096450877535) true).map Grid.toRows)
private def box27873_6_gram5_right : Option (Grid 12) := box27873_6_gram5_rightRows.map Grid.ofRows
private theorem box27873_6_gram5_right_eq : splitChild? row27873Orientation.signs box27873_6_gram5_run0 0 0 3 4 (115096450877535) true = box27873_6_gram5_right := by decide +kernel

private def box27873_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram5_left.bind (run row27873Orientation.signs 10 0xa06260a1a231a0312130a394a194914332717341))).map Grid.toRows)
private def box27873_6_gram6_run0 : Option (Grid 12) := box27873_6_gram6_run0Rows.map Grid.ofRows
private theorem box27873_6_gram6_run0_eq : (box27873_6_gram5_left.bind (run row27873Orientation.signs 10 0xa06260a1a231a0312130a394a194914332717341)) = box27873_6_gram6_run0 := by decide +kernel

private theorem box27873_6_gram6_run : box27873_6_gram5_left.bind (run row27873Orientation.signs 10 0xa06260a1a231a0312130a394a194914332717341) = box27873_6_gram6_run0 :=
  box27873_6_gram6_run0_eq

def box27873_6_gram6 : Tree 12 := .close 10 0xa06260a1a231a0312130a394a194914332717341
private theorem box27873_6_gram6_checked : box27873_6_gram6.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box27873_6_gram6_run (by decide +kernel)

private def box27873_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram5_right.bind (run row27873Orientation.signs 12 0xa06260a1a231a03121303210a394a1942173914332717341))).map Grid.toRows)
private def box27873_6_gram7_run0 : Option (Grid 12) := box27873_6_gram7_run0Rows.map Grid.ofRows
private theorem box27873_6_gram7_run0_eq : (box27873_6_gram5_right.bind (run row27873Orientation.signs 12 0xa06260a1a231a03121303210a394a1942173914332717341)) = box27873_6_gram7_run0 := by decide +kernel

private theorem box27873_6_gram7_run : box27873_6_gram5_right.bind (run row27873Orientation.signs 12 0xa06260a1a231a03121303210a394a1942173914332717341) = box27873_6_gram7_run0 :=
  box27873_6_gram7_run0_eq

def box27873_6_gram7 : Tree 12 := .close 12 0xa06260a1a231a03121303210a394a1942173914332717341
private theorem box27873_6_gram7_checked : box27873_6_gram7.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box27873_6_gram7_run (by decide +kernel)

def box27873_6_gram5 : Tree 12 := .split 8 0x71848471718484713210218771848174 3 4 (115096450877535) box27873_6_gram6 box27873_6_gram7
private theorem box27873_6_gram5_checked : box27873_6_gram5.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box27873_6_gram5_run box27873_6_gram5_left_eq box27873_6_gram5_right_eq box27873_6_gram6_checked box27873_6_gram7_checked

private theorem box27873_6_gram8_run : box27873_6_gram4_right.bind (run row27873Orientation.signs 0 0x0) = box27873_6_gram4_right :=
  run_from_zero row27873Orientation.signs 0 box27873_6_gram4_right

private def box27873_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram4_right 0 0 3 4 (115096450877535) false).map Grid.toRows)
private def box27873_6_gram8_left : Option (Grid 12) := box27873_6_gram8_leftRows.map Grid.ofRows
private theorem box27873_6_gram8_left_eq : splitChild? row27873Orientation.signs box27873_6_gram4_right 0 0 3 4 (115096450877535) false = box27873_6_gram8_left := by decide +kernel

private def box27873_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram4_right 0 0 3 4 (115096450877535) true).map Grid.toRows)
private def box27873_6_gram8_right : Option (Grid 12) := box27873_6_gram8_rightRows.map Grid.ofRows
private theorem box27873_6_gram8_right_eq : splitChild? row27873Orientation.signs box27873_6_gram4_right 0 0 3 4 (115096450877535) true = box27873_6_gram8_right := by decide +kernel

private def box27873_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram8_left.bind (run row27873Orientation.signs 29 0xa0626052a231503152a0213052a632a5a253a543a06254b1534152a6b184a253847152a68193a54398b160a1a531a231a031a394a19491435043))).map Grid.toRows)
private def box27873_6_gram9_run0 : Option (Grid 12) := box27873_6_gram9_run0Rows.map Grid.ofRows
private theorem box27873_6_gram9_run0_eq : (box27873_6_gram8_left.bind (run row27873Orientation.signs 29 0xa0626052a231503152a0213052a632a5a253a543a06254b1534152a6b184a253847152a68193a54398b160a1a531a231a031a394a19491435043)) = box27873_6_gram9_run0 := by decide +kernel

private theorem box27873_6_gram9_run : box27873_6_gram8_left.bind (run row27873Orientation.signs 29 0xa0626052a231503152a0213052a632a5a253a543a06254b1534152a6b184a253847152a68193a54398b160a1a531a231a031a394a19491435043) = box27873_6_gram9_run0 :=
  box27873_6_gram9_run0_eq

def box27873_6_gram9 : Tree 12 := .close 29 0xa0626052a231503152a0213052a632a5a253a543a06254b1534152a6b184a253847152a68193a54398b160a1a531a231a031a394a19491435043
private theorem box27873_6_gram9_checked : box27873_6_gram9.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box27873_6_gram9_run (by decide +kernel)

private def box27873_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram8_right.bind (run row27873Orientation.signs 8 0x60a1a231a031a394a194914390434031))).map Grid.toRows)
private def box27873_6_gram10_run0 : Option (Grid 12) := box27873_6_gram10_run0Rows.map Grid.ofRows
private theorem box27873_6_gram10_run0_eq : (box27873_6_gram8_right.bind (run row27873Orientation.signs 8 0x60a1a231a031a394a194914390434031)) = box27873_6_gram10_run0 := by decide +kernel

private theorem box27873_6_gram10_run : box27873_6_gram8_right.bind (run row27873Orientation.signs 8 0x60a1a231a031a394a194914390434031) = box27873_6_gram10_run0 :=
  box27873_6_gram10_run0_eq

private def box27873_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram10_run0 0 0 1 7 (-93496193083045) false).map Grid.toRows)
private def box27873_6_gram10_left : Option (Grid 12) := box27873_6_gram10_leftRows.map Grid.ofRows
private theorem box27873_6_gram10_left_eq : splitChild? row27873Orientation.signs box27873_6_gram10_run0 0 0 1 7 (-93496193083045) false = box27873_6_gram10_left := by decide +kernel

private def box27873_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram10_run0 0 0 1 7 (-93496193083045) true).map Grid.toRows)
private def box27873_6_gram10_right : Option (Grid 12) := box27873_6_gram10_rightRows.map Grid.ofRows
private theorem box27873_6_gram10_right_eq : splitChild? row27873Orientation.signs box27873_6_gram10_run0 0 0 1 7 (-93496193083045) true = box27873_6_gram10_right := by decide +kernel

private def box27873_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram10_left.bind (run row27873Orientation.signs 9 0x40a990a4a062a23121303210217332717341))).map Grid.toRows)
private def box27873_6_gram11_run0 : Option (Grid 12) := box27873_6_gram11_run0Rows.map Grid.ofRows
private theorem box27873_6_gram11_run0_eq : (box27873_6_gram10_left.bind (run row27873Orientation.signs 9 0x40a990a4a062a23121303210217332717341)) = box27873_6_gram11_run0 := by decide +kernel

private theorem box27873_6_gram11_run : box27873_6_gram10_left.bind (run row27873Orientation.signs 9 0x40a990a4a062a23121303210217332717341) = box27873_6_gram11_run0 :=
  box27873_6_gram11_run0_eq

def box27873_6_gram11 : Tree 12 := .close 9 0x40a990a4a062a23121303210217332717341
private theorem box27873_6_gram11_checked : box27873_6_gram11.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box27873_6_gram11_run (by decide +kernel)

private def box27873_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram10_right.bind (run row27873Orientation.signs 12 0x431040a990a4a07270919031913090a4a0727091a7417041))).map Grid.toRows)
private def box27873_6_gram12_run0 : Option (Grid 12) := box27873_6_gram12_run0Rows.map Grid.ofRows
private theorem box27873_6_gram12_run0_eq : (box27873_6_gram10_right.bind (run row27873Orientation.signs 12 0x431040a990a4a07270919031913090a4a0727091a7417041)) = box27873_6_gram12_run0 := by decide +kernel

private theorem box27873_6_gram12_run : box27873_6_gram10_right.bind (run row27873Orientation.signs 12 0x431040a990a4a07270919031913090a4a0727091a7417041) = box27873_6_gram12_run0 :=
  box27873_6_gram12_run0_eq

def box27873_6_gram12 : Tree 12 := .close 12 0x431040a990a4a07270919031913090a4a0727091a7417041
private theorem box27873_6_gram12_checked : box27873_6_gram12.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box27873_6_gram12_run (by decide +kernel)

def box27873_6_gram10 : Tree 12 := .split 8 0x60a1a231a031a394a194914390434031 1 7 (-93496193083045) box27873_6_gram11 box27873_6_gram12
private theorem box27873_6_gram10_checked : box27873_6_gram10.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box27873_6_gram10_run box27873_6_gram10_left_eq box27873_6_gram10_right_eq box27873_6_gram11_checked box27873_6_gram12_checked

def box27873_6_gram8 : Tree 12 := .split 0 0x0 3 4 (115096450877535) box27873_6_gram9 box27873_6_gram10
private theorem box27873_6_gram8_checked : box27873_6_gram8.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box27873_6_gram8_run box27873_6_gram8_left_eq box27873_6_gram8_right_eq box27873_6_gram9_checked box27873_6_gram10_checked

def box27873_6_gram4 : Tree 12 := .split 0 0x0 1 7 (-107276339330821) box27873_6_gram5 box27873_6_gram8
private theorem box27873_6_gram4_checked : box27873_6_gram4.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27873_6_gram4_run box27873_6_gram4_left_eq box27873_6_gram4_right_eq box27873_6_gram5_checked box27873_6_gram8_checked

def box27873_6_gram2 : Tree 12 := .split 1 0x8271 3 4 (96840954155634) box27873_6_gram3 box27873_6_gram4
private theorem box27873_6_gram2_checked : box27873_6_gram2.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27873_6_gram2_run box27873_6_gram2_left_eq box27873_6_gram2_right_eq box27873_6_gram3_checked box27873_6_gram4_checked

private def box27873_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram1_right.bind (run row27873Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27873_6_gram13_run0 : Option (Grid 12) := box27873_6_gram13_run0Rows.map Grid.ofRows
private theorem box27873_6_gram13_run0_eq : (box27873_6_gram1_right.bind (run row27873Orientation.signs 1 0x9174)) = box27873_6_gram13_run0 := by decide +kernel

private theorem box27873_6_gram13_run : box27873_6_gram1_right.bind (run row27873Orientation.signs 1 0x9174) = box27873_6_gram13_run0 :=
  box27873_6_gram13_run0_eq

private def box27873_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram13_run0 0 0 3 4 (96840954155634) false).map Grid.toRows)
private def box27873_6_gram13_left : Option (Grid 12) := box27873_6_gram13_leftRows.map Grid.ofRows
private theorem box27873_6_gram13_left_eq : splitChild? row27873Orientation.signs box27873_6_gram13_run0 0 0 3 4 (96840954155634) false = box27873_6_gram13_left := by decide +kernel

private def box27873_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram13_run0 0 0 3 4 (96840954155634) true).map Grid.toRows)
private def box27873_6_gram13_right : Option (Grid 12) := box27873_6_gram13_rightRows.map Grid.ofRows
private theorem box27873_6_gram13_right_eq : splitChild? row27873Orientation.signs box27873_6_gram13_run0 0 0 3 4 (96840954155634) true = box27873_6_gram13_right := by decide +kernel

private def box27873_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram13_left.bind (run row27873Orientation.signs 32 0xa06260b4a25352a664b5b06560b4a253a543b04354b160a1b0515210b4a952a664b5a394a094b193ba43a54354b1a231503140314395b394a394b194a194b6549143b34153415431))).map Grid.toRows)
private def box27873_6_gram14_run0 : Option (Grid 12) := box27873_6_gram14_run0Rows.map Grid.ofRows
private theorem box27873_6_gram14_run0_eq : (box27873_6_gram13_left.bind (run row27873Orientation.signs 32 0xa06260b4a25352a664b5b06560b4a253a543b04354b160a1b0515210b4a952a664b5a394a094b193ba43a54354b1a231503140314395b394a394b194a194b6549143b34153415431)) = box27873_6_gram14_run0 := by decide +kernel

private def box27873_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram14_run0.bind (run row27873Orientation.signs 4 0xa06260b4a25352a6))).map Grid.toRows)
private def box27873_6_gram14_run32 : Option (Grid 12) := box27873_6_gram14_run32Rows.map Grid.ofRows
private theorem box27873_6_gram14_run32_eq : (box27873_6_gram14_run0.bind (run row27873Orientation.signs 4 0xa06260b4a25352a6)) = box27873_6_gram14_run32 := by decide +kernel

private theorem box27873_6_gram14_run : box27873_6_gram13_left.bind (run row27873Orientation.signs 36 0xa06260b4a25352a664b5b06560b4a253a543b04354b160a1b0515210b4a952a664b5a394a094b193ba43a54354b1a231503140314395b394a394b194a194b6549143b34153415431) = box27873_6_gram14_run32 :=
  run_from_eq row27873Orientation.signs 32 4 0xa06260b4a25352a664b5b06560b4a253a543b04354b160a1b0515210b4a952a664b5a394a094b193ba43a54354b1a231503140314395b394a394b194a194b6549143b34153415431 box27873_6_gram14_run0_eq (box27873_6_gram14_run32_eq)

def box27873_6_gram14 : Tree 12 := .close 36 0xa06260b4a25352a664b5b06560b4a253a543b04354b160a1b0515210b4a952a664b5a394a094b193ba43a54354b1a231503140314395b394a394b194a194b6549143b34153415431
private theorem box27873_6_gram14_checked : box27873_6_gram14.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box27873_6_gram14_run (by decide +kernel)

private def box27873_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram13_right.bind (run row27873Orientation.signs 6 0xa231a394a194a09491434031))).map Grid.toRows)
private def box27873_6_gram15_run0 : Option (Grid 12) := box27873_6_gram15_run0Rows.map Grid.ofRows
private theorem box27873_6_gram15_run0_eq : (box27873_6_gram13_right.bind (run row27873Orientation.signs 6 0xa231a394a194a09491434031)) = box27873_6_gram15_run0 := by decide +kernel

private theorem box27873_6_gram15_run : box27873_6_gram13_right.bind (run row27873Orientation.signs 6 0xa231a394a194a09491434031) = box27873_6_gram15_run0 :=
  box27873_6_gram15_run0_eq

private def box27873_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram15_run0 0 0 1 7 (-52155754339717) false).map Grid.toRows)
private def box27873_6_gram15_left : Option (Grid 12) := box27873_6_gram15_leftRows.map Grid.ofRows
private theorem box27873_6_gram15_left_eq : splitChild? row27873Orientation.signs box27873_6_gram15_run0 0 0 1 7 (-52155754339717) false = box27873_6_gram15_left := by decide +kernel

private def box27873_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram15_run0 0 0 1 7 (-52155754339717) true).map Grid.toRows)
private def box27873_6_gram15_right : Option (Grid 12) := box27873_6_gram15_rightRows.map Grid.ofRows
private theorem box27873_6_gram15_right_eq : splitChild? row27873Orientation.signs box27873_6_gram15_run0 0 0 1 7 (-52155754339717) true = box27873_6_gram15_right := by decide +kernel

private theorem box27873_6_gram16_run : box27873_6_gram15_left.bind (run row27873Orientation.signs 0 0x0) = box27873_6_gram15_left :=
  run_from_zero row27873Orientation.signs 0 box27873_6_gram15_left

private def box27873_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram15_left 0 0 3 4 (115096450877535) false).map Grid.toRows)
private def box27873_6_gram16_left : Option (Grid 12) := box27873_6_gram16_leftRows.map Grid.ofRows
private theorem box27873_6_gram16_left_eq : splitChild? row27873Orientation.signs box27873_6_gram15_left 0 0 3 4 (115096450877535) false = box27873_6_gram16_left := by decide +kernel

private def box27873_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram15_left 0 0 3 4 (115096450877535) true).map Grid.toRows)
private def box27873_6_gram16_right : Option (Grid 12) := box27873_6_gram16_rightRows.map Grid.ofRows
private theorem box27873_6_gram16_right_eq : splitChild? row27873Orientation.signs box27873_6_gram15_left 0 0 3 4 (115096450877535) true = box27873_6_gram16_right := by decide +kernel

private def box27873_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram16_left.bind (run row27873Orientation.signs 20 0xa062605252a052a6a253503152a6a543a072a7415341a531a231a031a394a1949143704154314031))).map Grid.toRows)
private def box27873_6_gram17_run0 : Option (Grid 12) := box27873_6_gram17_run0Rows.map Grid.ofRows
private theorem box27873_6_gram17_run0_eq : (box27873_6_gram16_left.bind (run row27873Orientation.signs 20 0xa062605252a052a6a253503152a6a543a072a7415341a531a231a031a394a1949143704154314031)) = box27873_6_gram17_run0 := by decide +kernel

private theorem box27873_6_gram17_run : box27873_6_gram16_left.bind (run row27873Orientation.signs 20 0xa062605252a052a6a253503152a6a543a072a7415341a531a231a031a394a1949143704154314031) = box27873_6_gram17_run0 :=
  box27873_6_gram17_run0_eq

def box27873_6_gram17 : Tree 12 := .close 20 0xa062605252a052a6a253503152a6a543a072a7415341a531a231a031a394a1949143704154314031
private theorem box27873_6_gram17_checked : box27873_6_gram17.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box27873_6_gram17_run (by decide +kernel)

private def box27873_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram16_right.bind (run row27873Orientation.signs 10 0xa0727091a741a231a031a394a194709491439043))).map Grid.toRows)
private def box27873_6_gram18_run0 : Option (Grid 12) := box27873_6_gram18_run0Rows.map Grid.ofRows
private theorem box27873_6_gram18_run0_eq : (box27873_6_gram16_right.bind (run row27873Orientation.signs 10 0xa0727091a741a231a031a394a194709491439043)) = box27873_6_gram18_run0 := by decide +kernel

private theorem box27873_6_gram18_run : box27873_6_gram16_right.bind (run row27873Orientation.signs 10 0xa0727091a741a231a031a394a194709491439043) = box27873_6_gram18_run0 :=
  box27873_6_gram18_run0_eq

def box27873_6_gram18 : Tree 12 := .close 10 0xa0727091a741a231a031a394a194709491439043
private theorem box27873_6_gram18_checked : box27873_6_gram18.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box27873_6_gram18_run (by decide +kernel)

def box27873_6_gram16 : Tree 12 := .split 0 0x0 3 4 (115096450877535) box27873_6_gram17 box27873_6_gram18
private theorem box27873_6_gram16_checked : box27873_6_gram16.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box27873_6_gram16_run box27873_6_gram16_left_eq box27873_6_gram16_right_eq box27873_6_gram17_checked box27873_6_gram18_checked

private def box27873_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram15_right.bind (run row27873Orientation.signs 13 0xa07270a1a741a231a031a130a310a1949174a0727051a7417541))).map Grid.toRows)
private def box27873_6_gram19_run0 : Option (Grid 12) := box27873_6_gram19_run0Rows.map Grid.ofRows
private theorem box27873_6_gram19_run0_eq : (box27873_6_gram15_right.bind (run row27873Orientation.signs 13 0xa07270a1a741a231a031a130a310a1949174a0727051a7417541)) = box27873_6_gram19_run0 := by decide +kernel

private theorem box27873_6_gram19_run : box27873_6_gram15_right.bind (run row27873Orientation.signs 13 0xa07270a1a741a231a031a130a310a1949174a0727051a7417541) = box27873_6_gram19_run0 :=
  box27873_6_gram19_run0_eq

def box27873_6_gram19 : Tree 12 := .close 13 0xa07270a1a741a231a031a130a310a1949174a0727051a7417541
private theorem box27873_6_gram19_checked : box27873_6_gram19.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box27873_6_gram19_run (by decide +kernel)

def box27873_6_gram15 : Tree 12 := .split 6 0xa231a394a194a09491434031 1 7 (-52155754339717) box27873_6_gram16 box27873_6_gram19
private theorem box27873_6_gram15_checked : box27873_6_gram15.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box27873_6_gram15_run box27873_6_gram15_left_eq box27873_6_gram15_right_eq box27873_6_gram16_checked box27873_6_gram19_checked

def box27873_6_gram13 : Tree 12 := .split 1 0x9174 3 4 (96840954155634) box27873_6_gram14 box27873_6_gram15
private theorem box27873_6_gram13_checked : box27873_6_gram13.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27873_6_gram13_run box27873_6_gram13_left_eq box27873_6_gram13_right_eq box27873_6_gram14_checked box27873_6_gram15_checked

def box27873_6_gram1 : Tree 12 := .split 4 0x75b4504353415431 1 7 (-79716046835269) box27873_6_gram2 box27873_6_gram13
private theorem box27873_6_gram1_checked : box27873_6_gram1.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27873_6_gram1_run box27873_6_gram1_left_eq box27873_6_gram1_right_eq box27873_6_gram2_checked box27873_6_gram13_checked

private theorem box27873_6_gram20_run : box27873_6_gram0_right.bind (run row27873Orientation.signs 0 0x0) = box27873_6_gram0_right :=
  run_from_zero row27873Orientation.signs 0 box27873_6_gram0_right

private def box27873_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram0_right 0 0 1 7 (-79716046835269) false).map Grid.toRows)
private def box27873_6_gram20_left : Option (Grid 12) := box27873_6_gram20_leftRows.map Grid.ofRows
private theorem box27873_6_gram20_left_eq : splitChild? row27873Orientation.signs box27873_6_gram0_right 0 0 1 7 (-79716046835269) false = box27873_6_gram20_left := by decide +kernel

private def box27873_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram0_right 0 0 1 7 (-79716046835269) true).map Grid.toRows)
private def box27873_6_gram20_right : Option (Grid 12) := box27873_6_gram20_rightRows.map Grid.ofRows
private theorem box27873_6_gram20_right_eq : splitChild? row27873Orientation.signs box27873_6_gram0_right 0 0 1 7 (-79716046835269) true = box27873_6_gram20_right := by decide +kernel

private theorem box27873_6_gram21_run : box27873_6_gram20_left.bind (run row27873Orientation.signs 0 0x0) = box27873_6_gram20_left :=
  run_from_zero row27873Orientation.signs 0 box27873_6_gram20_left

private def box27873_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram20_left 0 0 3 4 (169862941043240) false).map Grid.toRows)
private def box27873_6_gram21_left : Option (Grid 12) := box27873_6_gram21_leftRows.map Grid.ofRows
private theorem box27873_6_gram21_left_eq : splitChild? row27873Orientation.signs box27873_6_gram20_left 0 0 3 4 (169862941043240) false = box27873_6_gram21_left := by decide +kernel

private def box27873_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram20_left 0 0 3 4 (169862941043240) true).map Grid.toRows)
private def box27873_6_gram21_right : Option (Grid 12) := box27873_6_gram21_rightRows.map Grid.ofRows
private theorem box27873_6_gram21_right_eq : splitChild? row27873Orientation.signs box27873_6_gram20_left 0 0 3 4 (169862941043240) true = box27873_6_gram21_right := by decide +kernel

private def box27873_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram21_left.bind (run row27873Orientation.signs 1 0xa394))).map Grid.toRows)
private def box27873_6_gram22_run0 : Option (Grid 12) := box27873_6_gram22_run0Rows.map Grid.ofRows
private theorem box27873_6_gram22_run0_eq : (box27873_6_gram21_left.bind (run row27873Orientation.signs 1 0xa394)) = box27873_6_gram22_run0 := by decide +kernel

private theorem box27873_6_gram22_run : box27873_6_gram21_left.bind (run row27873Orientation.signs 1 0xa394) = box27873_6_gram22_run0 :=
  box27873_6_gram22_run0_eq

private def box27873_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram22_run0 0 0 1 7 (-107276339330821) false).map Grid.toRows)
private def box27873_6_gram22_left : Option (Grid 12) := box27873_6_gram22_leftRows.map Grid.ofRows
private theorem box27873_6_gram22_left_eq : splitChild? row27873Orientation.signs box27873_6_gram22_run0 0 0 1 7 (-107276339330821) false = box27873_6_gram22_left := by decide +kernel

private def box27873_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram22_run0 0 0 1 7 (-107276339330821) true).map Grid.toRows)
private def box27873_6_gram22_right : Option (Grid 12) := box27873_6_gram22_rightRows.map Grid.ofRows
private theorem box27873_6_gram22_right_eq : splitChild? row27873Orientation.signs box27873_6_gram22_run0 0 0 1 7 (-107276339330821) true = box27873_6_gram22_right := by decide +kernel

private def box27873_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram22_left.bind (run row27873Orientation.signs 6 0x71848471a231218771848174))).map Grid.toRows)
private def box27873_6_gram23_run0 : Option (Grid 12) := box27873_6_gram23_run0Rows.map Grid.ofRows
private theorem box27873_6_gram23_run0_eq : (box27873_6_gram22_left.bind (run row27873Orientation.signs 6 0x71848471a231218771848174)) = box27873_6_gram23_run0 := by decide +kernel

private theorem box27873_6_gram23_run : box27873_6_gram22_left.bind (run row27873Orientation.signs 6 0x71848471a231218771848174) = box27873_6_gram23_run0 :=
  box27873_6_gram23_run0_eq

private def box27873_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram23_run0 0 0 3 4 (151607444321338) false).map Grid.toRows)
private def box27873_6_gram23_left : Option (Grid 12) := box27873_6_gram23_leftRows.map Grid.ofRows
private theorem box27873_6_gram23_left_eq : splitChild? row27873Orientation.signs box27873_6_gram23_run0 0 0 3 4 (151607444321338) false = box27873_6_gram23_left := by decide +kernel

private def box27873_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram23_run0 0 0 3 4 (151607444321338) true).map Grid.toRows)
private def box27873_6_gram23_right : Option (Grid 12) := box27873_6_gram23_rightRows.map Grid.ofRows
private theorem box27873_6_gram23_right_eq : splitChild? row27873Orientation.signs box27873_6_gram23_run0 0 0 3 4 (151607444321338) true = box27873_6_gram23_right := by decide +kernel

private def box27873_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram23_left.bind (run row27873Orientation.signs 18 0x2173a062a23160a1a0313210a1942173a53191403210a394914390437341704150414031))).map Grid.toRows)
private def box27873_6_gram24_run0 : Option (Grid 12) := box27873_6_gram24_run0Rows.map Grid.ofRows
private theorem box27873_6_gram24_run0_eq : (box27873_6_gram23_left.bind (run row27873Orientation.signs 18 0x2173a062a23160a1a0313210a1942173a53191403210a394914390437341704150414031)) = box27873_6_gram24_run0 := by decide +kernel

private theorem box27873_6_gram24_run : box27873_6_gram23_left.bind (run row27873Orientation.signs 18 0x2173a062a23160a1a0313210a1942173a53191403210a394914390437341704150414031) = box27873_6_gram24_run0 :=
  box27873_6_gram24_run0_eq

private def box27873_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram24_run0 0 0 1 7 (-120090969714998) false).map Grid.toRows)
private def box27873_6_gram24_left : Option (Grid 12) := box27873_6_gram24_leftRows.map Grid.ofRows
private theorem box27873_6_gram24_left_eq : splitChild? row27873Orientation.signs box27873_6_gram24_run0 0 0 1 7 (-120090969714998) false = box27873_6_gram24_left := by decide +kernel

private def box27873_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram24_run0 0 0 1 7 (-120090969714998) true).map Grid.toRows)
private def box27873_6_gram24_right : Option (Grid 12) := box27873_6_gram24_rightRows.map Grid.ofRows
private theorem box27873_6_gram24_right_eq : splitChild? row27873Orientation.signs box27873_6_gram24_run0 0 0 1 7 (-120090969714998) true = box27873_6_gram24_right := by decide +kernel

private def box27873_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram24_left.bind (run row27873Orientation.signs 8 0xa062a231602121303210218732a13271))).map Grid.toRows)
private def box27873_6_gram25_run0 : Option (Grid 12) := box27873_6_gram25_run0Rows.map Grid.ofRows
private theorem box27873_6_gram25_run0_eq : (box27873_6_gram24_left.bind (run row27873Orientation.signs 8 0xa062a231602121303210218732a13271)) = box27873_6_gram25_run0 := by decide +kernel

private theorem box27873_6_gram25_run : box27873_6_gram24_left.bind (run row27873Orientation.signs 8 0xa062a231602121303210218732a13271) = box27873_6_gram25_run0 :=
  box27873_6_gram25_run0_eq

def box27873_6_gram25 : Tree 12 := .close 8 0xa062a231602121303210218732a13271
private theorem box27873_6_gram25_checked : box27873_6_gram25.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box27873_6_gram25_run (by decide +kernel)

private def box27873_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram24_right.bind (run row27873Orientation.signs 18 0xa065a09440a360a2a062a23121a021303210a2732173a062a79132717341a231a7403210))).map Grid.toRows)
private def box27873_6_gram26_run0 : Option (Grid 12) := box27873_6_gram26_run0Rows.map Grid.ofRows
private theorem box27873_6_gram26_run0_eq : (box27873_6_gram24_right.bind (run row27873Orientation.signs 18 0xa065a09440a360a2a062a23121a021303210a2732173a062a79132717341a231a7403210)) = box27873_6_gram26_run0 := by decide +kernel

private theorem box27873_6_gram26_run : box27873_6_gram24_right.bind (run row27873Orientation.signs 18 0xa065a09440a360a2a062a23121a021303210a2732173a062a79132717341a231a7403210) = box27873_6_gram26_run0 :=
  box27873_6_gram26_run0_eq

def box27873_6_gram26 : Tree 12 := .close 18 0xa065a09440a360a2a062a23121a021303210a2732173a062a79132717341a231a7403210
private theorem box27873_6_gram26_checked : box27873_6_gram26.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box27873_6_gram26_run (by decide +kernel)

def box27873_6_gram24 : Tree 12 := .split 18 0x2173a062a23160a1a0313210a1942173a53191403210a394914390437341704150414031 1 7 (-120090969714998) box27873_6_gram25 box27873_6_gram26
private theorem box27873_6_gram24_checked : box27873_6_gram24.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram23_left = true :=
  Tree.checkToFrom_split_eq box27873_6_gram24_run box27873_6_gram24_left_eq box27873_6_gram24_right_eq box27873_6_gram25_checked box27873_6_gram26_checked

private def box27873_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram23_right.bind (run row27873Orientation.signs 19 0xa2733210217332102173a0313210a1942173a743734191403210a39471849143904384314031))).map Grid.toRows)
private def box27873_6_gram27_run0 : Option (Grid 12) := box27873_6_gram27_run0Rows.map Grid.ofRows
private theorem box27873_6_gram27_run0_eq : (box27873_6_gram23_right.bind (run row27873Orientation.signs 19 0xa2733210217332102173a0313210a1942173a743734191403210a39471849143904384314031)) = box27873_6_gram27_run0 := by decide +kernel

private theorem box27873_6_gram27_run : box27873_6_gram23_right.bind (run row27873Orientation.signs 19 0xa2733210217332102173a0313210a1942173a743734191403210a39471849143904384314031) = box27873_6_gram27_run0 :=
  box27873_6_gram27_run0_eq

private def box27873_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram27_run0 0 0 1 7 (-119638652307503) false).map Grid.toRows)
private def box27873_6_gram27_left : Option (Grid 12) := box27873_6_gram27_leftRows.map Grid.ofRows
private theorem box27873_6_gram27_left_eq : splitChild? row27873Orientation.signs box27873_6_gram27_run0 0 0 1 7 (-119638652307503) false = box27873_6_gram27_left := by decide +kernel

private def box27873_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram27_run0 0 0 1 7 (-119638652307503) true).map Grid.toRows)
private def box27873_6_gram27_right : Option (Grid 12) := box27873_6_gram27_rightRows.map Grid.ofRows
private theorem box27873_6_gram27_right_eq : splitChild? row27873Orientation.signs box27873_6_gram27_run0 0 0 1 7 (-119638652307503) true = box27873_6_gram27_right := by decide +kernel

private def box27873_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram27_left.bind (run row27873Orientation.signs 14 0xa0727041a231a74021303210218771848174a07232a1847132717041))).map Grid.toRows)
private def box27873_6_gram28_run0 : Option (Grid 12) := box27873_6_gram28_run0Rows.map Grid.ofRows
private theorem box27873_6_gram28_run0_eq : (box27873_6_gram27_left.bind (run row27873Orientation.signs 14 0xa0727041a231a74021303210218771848174a07232a1847132717041)) = box27873_6_gram28_run0 := by decide +kernel

private theorem box27873_6_gram28_run : box27873_6_gram27_left.bind (run row27873Orientation.signs 14 0xa0727041a231a74021303210218771848174a07232a1847132717041) = box27873_6_gram28_run0 :=
  box27873_6_gram28_run0_eq

def box27873_6_gram28 : Tree 12 := .close 14 0xa0727041a231a74021303210218771848174a07232a1847132717041
private theorem box27873_6_gram28_checked : box27873_6_gram28.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box27873_6_gram28_run (by decide +kernel)

private def box27873_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram27_right.bind (run row27873Orientation.signs 5 0xa09440a3a0727041a731))).map Grid.toRows)
private def box27873_6_gram29_run0 : Option (Grid 12) := box27873_6_gram29_run0Rows.map Grid.ofRows
private theorem box27873_6_gram29_run0_eq : (box27873_6_gram27_right.bind (run row27873Orientation.signs 5 0xa09440a3a0727041a731)) = box27873_6_gram29_run0 := by decide +kernel

private theorem box27873_6_gram29_run : box27873_6_gram27_right.bind (run row27873Orientation.signs 5 0xa09440a3a0727041a731) = box27873_6_gram29_run0 :=
  box27873_6_gram29_run0_eq

def box27873_6_gram29 : Tree 12 := .close 5 0xa09440a3a0727041a731
private theorem box27873_6_gram29_checked : box27873_6_gram29.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box27873_6_gram29_run (by decide +kernel)

def box27873_6_gram27 : Tree 12 := .split 19 0xa2733210217332102173a0313210a1942173a743734191403210a39471849143904384314031 1 7 (-119638652307503) box27873_6_gram28 box27873_6_gram29
private theorem box27873_6_gram27_checked : box27873_6_gram27.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box27873_6_gram27_run box27873_6_gram27_left_eq box27873_6_gram27_right_eq box27873_6_gram28_checked box27873_6_gram29_checked

def box27873_6_gram23 : Tree 12 := .split 6 0x71848471a231218771848174 3 4 (151607444321338) box27873_6_gram24 box27873_6_gram27
private theorem box27873_6_gram23_checked : box27873_6_gram23.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box27873_6_gram23_run box27873_6_gram23_left_eq box27873_6_gram23_right_eq box27873_6_gram24_checked box27873_6_gram27_checked

private theorem box27873_6_gram30_run : box27873_6_gram22_right.bind (run row27873Orientation.signs 0 0x0) = box27873_6_gram22_right :=
  run_from_zero row27873Orientation.signs 0 box27873_6_gram22_right

private def box27873_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram22_right 0 0 3 4 (151607444321338) false).map Grid.toRows)
private def box27873_6_gram30_left : Option (Grid 12) := box27873_6_gram30_leftRows.map Grid.ofRows
private theorem box27873_6_gram30_left_eq : splitChild? row27873Orientation.signs box27873_6_gram22_right 0 0 3 4 (151607444321338) false = box27873_6_gram30_left := by decide +kernel

private def box27873_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram22_right 0 0 3 4 (151607444321338) true).map Grid.toRows)
private def box27873_6_gram30_right : Option (Grid 12) := box27873_6_gram30_rightRows.map Grid.ofRows
private theorem box27873_6_gram30_right_eq : splitChild? row27873Orientation.signs box27873_6_gram22_right 0 0 3 4 (151607444321338) true = box27873_6_gram30_right := by decide +kernel

private def box27873_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram30_left.bind (run row27873Orientation.signs 6 0xa231a031a194a39491434031))).map Grid.toRows)
private def box27873_6_gram31_run0 : Option (Grid 12) := box27873_6_gram31_run0Rows.map Grid.ofRows
private theorem box27873_6_gram31_run0_eq : (box27873_6_gram30_left.bind (run row27873Orientation.signs 6 0xa231a031a194a39491434031)) = box27873_6_gram31_run0 := by decide +kernel

private theorem box27873_6_gram31_run : box27873_6_gram30_left.bind (run row27873Orientation.signs 6 0xa231a031a194a39491434031) = box27873_6_gram31_run0 :=
  box27873_6_gram31_run0_eq

private def box27873_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram31_run0 0 0 1 7 (-93496193083045) false).map Grid.toRows)
private def box27873_6_gram31_left : Option (Grid 12) := box27873_6_gram31_leftRows.map Grid.ofRows
private theorem box27873_6_gram31_left_eq : splitChild? row27873Orientation.signs box27873_6_gram31_run0 0 0 1 7 (-93496193083045) false = box27873_6_gram31_left := by decide +kernel

private def box27873_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram31_run0 0 0 1 7 (-93496193083045) true).map Grid.toRows)
private def box27873_6_gram31_right : Option (Grid 12) := box27873_6_gram31_rightRows.map Grid.ofRows
private theorem box27873_6_gram31_right_eq : splitChild? row27873Orientation.signs box27873_6_gram31_run0 0 0 1 7 (-93496193083045) true = box27873_6_gram31_right := by decide +kernel

private def box27873_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram31_left.bind (run row27873Orientation.signs 10 0x913090a4a072a2737041a23170312173a7417341))).map Grid.toRows)
private def box27873_6_gram32_run0 : Option (Grid 12) := box27873_6_gram32_run0Rows.map Grid.ofRows
private theorem box27873_6_gram32_run0_eq : (box27873_6_gram31_left.bind (run row27873Orientation.signs 10 0x913090a4a072a2737041a23170312173a7417341)) = box27873_6_gram32_run0 := by decide +kernel

private theorem box27873_6_gram32_run : box27873_6_gram31_left.bind (run row27873Orientation.signs 10 0x913090a4a072a2737041a23170312173a7417341) = box27873_6_gram32_run0 :=
  box27873_6_gram32_run0_eq

def box27873_6_gram32 : Tree 12 := .close 10 0x913090a4a072a2737041a23170312173a7417341
private theorem box27873_6_gram32_checked : box27873_6_gram32.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram31_left = true :=
  Tree.checkToFrom_close_eq box27873_6_gram32_run (by decide +kernel)

private def box27873_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram31_right.bind (run row27873Orientation.signs 4 0xa0727091a7417041))).map Grid.toRows)
private def box27873_6_gram33_run0 : Option (Grid 12) := box27873_6_gram33_run0Rows.map Grid.ofRows
private theorem box27873_6_gram33_run0_eq : (box27873_6_gram31_right.bind (run row27873Orientation.signs 4 0xa0727091a7417041)) = box27873_6_gram33_run0 := by decide +kernel

private theorem box27873_6_gram33_run : box27873_6_gram31_right.bind (run row27873Orientation.signs 4 0xa0727091a7417041) = box27873_6_gram33_run0 :=
  box27873_6_gram33_run0_eq

def box27873_6_gram33 : Tree 12 := .close 4 0xa0727091a7417041
private theorem box27873_6_gram33_checked : box27873_6_gram33.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box27873_6_gram33_run (by decide +kernel)

def box27873_6_gram31 : Tree 12 := .split 6 0xa231a031a194a39491434031 1 7 (-93496193083045) box27873_6_gram32 box27873_6_gram33
private theorem box27873_6_gram31_checked : box27873_6_gram31.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram30_left = true :=
  Tree.checkToFrom_split_eq box27873_6_gram31_run box27873_6_gram31_left_eq box27873_6_gram31_right_eq box27873_6_gram32_checked box27873_6_gram33_checked

private def box27873_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram30_right.bind (run row27873Orientation.signs 14 0xa09440a3a072a7917041a23170319140a394a0949143904373414031))).map Grid.toRows)
private def box27873_6_gram34_run0 : Option (Grid 12) := box27873_6_gram34_run0Rows.map Grid.ofRows
private theorem box27873_6_gram34_run0_eq : (box27873_6_gram30_right.bind (run row27873Orientation.signs 14 0xa09440a3a072a7917041a23170319140a394a0949143904373414031)) = box27873_6_gram34_run0 := by decide +kernel

private theorem box27873_6_gram34_run : box27873_6_gram30_right.bind (run row27873Orientation.signs 14 0xa09440a3a072a7917041a23170319140a394a0949143904373414031) = box27873_6_gram34_run0 :=
  box27873_6_gram34_run0_eq

def box27873_6_gram34 : Tree 12 := .close 14 0xa09440a3a072a7917041a23170319140a394a0949143904373414031
private theorem box27873_6_gram34_checked : box27873_6_gram34.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram30_right = true :=
  Tree.checkToFrom_close_eq box27873_6_gram34_run (by decide +kernel)

def box27873_6_gram30 : Tree 12 := .split 0 0x0 3 4 (151607444321338) box27873_6_gram31 box27873_6_gram34
private theorem box27873_6_gram30_checked : box27873_6_gram30.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box27873_6_gram30_run box27873_6_gram30_left_eq box27873_6_gram30_right_eq box27873_6_gram31_checked box27873_6_gram34_checked

def box27873_6_gram22 : Tree 12 := .split 1 0xa394 1 7 (-107276339330821) box27873_6_gram23 box27873_6_gram30
private theorem box27873_6_gram22_checked : box27873_6_gram22.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box27873_6_gram22_run box27873_6_gram22_left_eq box27873_6_gram22_right_eq box27873_6_gram23_checked box27873_6_gram30_checked

private def box27873_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram21_right.bind (run row27873Orientation.signs 32 0xa072a791709191a4a130a310a031a130a310a072a031a130a310a1949174a743a0727341a031a194709471849174a743a2818271734184317184a8748193a84398439143704384314031))).map Grid.toRows)
private def box27873_6_gram35_run0 : Option (Grid 12) := box27873_6_gram35_run0Rows.map Grid.ofRows
private theorem box27873_6_gram35_run0_eq : (box27873_6_gram21_right.bind (run row27873Orientation.signs 32 0xa072a791709191a4a130a310a031a130a310a072a031a130a310a1949174a743a0727341a031a194709471849174a743a2818271734184317184a8748193a84398439143704384314031)) = box27873_6_gram35_run0 := by decide +kernel

private def box27873_6_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram35_run0.bind (run row27873Orientation.signs 5 0xa072a791709191a4a130))).map Grid.toRows)
private def box27873_6_gram35_run32 : Option (Grid 12) := box27873_6_gram35_run32Rows.map Grid.ofRows
private theorem box27873_6_gram35_run32_eq : (box27873_6_gram35_run0.bind (run row27873Orientation.signs 5 0xa072a791709191a4a130)) = box27873_6_gram35_run32 := by decide +kernel

private theorem box27873_6_gram35_run : box27873_6_gram21_right.bind (run row27873Orientation.signs 37 0xa072a791709191a4a130a310a031a130a310a072a031a130a310a1949174a743a0727341a031a194709471849174a743a2818271734184317184a8748193a84398439143704384314031) = box27873_6_gram35_run32 :=
  run_from_eq row27873Orientation.signs 32 5 0xa072a791709191a4a130a310a031a130a310a072a031a130a310a1949174a743a0727341a031a194709471849174a743a2818271734184317184a8748193a84398439143704384314031 box27873_6_gram35_run0_eq (box27873_6_gram35_run32_eq)

def box27873_6_gram35 : Tree 12 := .close 37 0xa072a791709191a4a130a310a031a130a310a072a031a130a310a1949174a743a0727341a031a194709471849174a743a2818271734184317184a8748193a84398439143704384314031
private theorem box27873_6_gram35_checked : box27873_6_gram35.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box27873_6_gram35_run (by decide +kernel)

def box27873_6_gram21 : Tree 12 := .split 0 0x0 3 4 (169862941043240) box27873_6_gram22 box27873_6_gram35
private theorem box27873_6_gram21_checked : box27873_6_gram21.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box27873_6_gram21_run box27873_6_gram21_left_eq box27873_6_gram21_right_eq box27873_6_gram22_checked box27873_6_gram35_checked

private def box27873_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram20_right.bind (run row27873Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27873_6_gram36_run0 : Option (Grid 12) := box27873_6_gram36_run0Rows.map Grid.ofRows
private theorem box27873_6_gram36_run0_eq : (box27873_6_gram20_right.bind (run row27873Orientation.signs 1 0x9174)) = box27873_6_gram36_run0 := by decide +kernel

private theorem box27873_6_gram36_run : box27873_6_gram20_right.bind (run row27873Orientation.signs 1 0x9174) = box27873_6_gram36_run0 :=
  box27873_6_gram36_run0_eq

private def box27873_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram36_run0 0 0 3 4 (169862941043240) false).map Grid.toRows)
private def box27873_6_gram36_left : Option (Grid 12) := box27873_6_gram36_leftRows.map Grid.ofRows
private theorem box27873_6_gram36_left_eq : splitChild? row27873Orientation.signs box27873_6_gram36_run0 0 0 3 4 (169862941043240) false = box27873_6_gram36_left := by decide +kernel

private def box27873_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_6_gram36_run0 0 0 3 4 (169862941043240) true).map Grid.toRows)
private def box27873_6_gram36_right : Option (Grid 12) := box27873_6_gram36_rightRows.map Grid.ofRows
private theorem box27873_6_gram36_right_eq : splitChild? row27873Orientation.signs box27873_6_gram36_run0 0 0 3 4 (169862941043240) true = box27873_6_gram36_right := by decide +kernel

private def box27873_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram36_left.bind (run row27873Orientation.signs 12 0xa07270947091a741a231a0319031a394a194719491434031))).map Grid.toRows)
private def box27873_6_gram37_run0 : Option (Grid 12) := box27873_6_gram37_run0Rows.map Grid.ofRows
private theorem box27873_6_gram37_run0_eq : (box27873_6_gram36_left.bind (run row27873Orientation.signs 12 0xa07270947091a741a231a0319031a394a194719491434031)) = box27873_6_gram37_run0 := by decide +kernel

private theorem box27873_6_gram37_run : box27873_6_gram36_left.bind (run row27873Orientation.signs 12 0xa07270947091a741a231a0319031a394a194719491434031) = box27873_6_gram37_run0 :=
  box27873_6_gram37_run0_eq

def box27873_6_gram37 : Tree 12 := .close 12 0xa07270947091a741a231a0319031a394a194719491434031
private theorem box27873_6_gram37_checked : box27873_6_gram37.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram36_left = true :=
  Tree.checkToFrom_close_eq box27873_6_gram37_run (by decide +kernel)

private def box27873_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_6_gram36_right.bind (run row27873Orientation.signs 2 0x41939143))).map Grid.toRows)
private def box27873_6_gram38_run0 : Option (Grid 12) := box27873_6_gram38_run0Rows.map Grid.ofRows
private theorem box27873_6_gram38_run0_eq : (box27873_6_gram36_right.bind (run row27873Orientation.signs 2 0x41939143)) = box27873_6_gram38_run0 := by decide +kernel

private theorem box27873_6_gram38_run : box27873_6_gram36_right.bind (run row27873Orientation.signs 2 0x41939143) = box27873_6_gram38_run0 :=
  box27873_6_gram38_run0_eq

def box27873_6_gram38 : Tree 12 := .close 2 0x41939143
private theorem box27873_6_gram38_checked : box27873_6_gram38.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram36_right = true :=
  Tree.checkToFrom_close_eq box27873_6_gram38_run (by decide +kernel)

def box27873_6_gram36 : Tree 12 := .split 1 0x9174 3 4 (169862941043240) box27873_6_gram37 box27873_6_gram38
private theorem box27873_6_gram36_checked : box27873_6_gram36.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box27873_6_gram36_run box27873_6_gram36_left_eq box27873_6_gram36_right_eq box27873_6_gram37_checked box27873_6_gram38_checked

def box27873_6_gram20 : Tree 12 := .split 0 0x0 1 7 (-79716046835269) box27873_6_gram21 box27873_6_gram36
private theorem box27873_6_gram20_checked : box27873_6_gram20.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27873_6_gram20_run box27873_6_gram20_left_eq box27873_6_gram20_right_eq box27873_6_gram21_checked box27873_6_gram36_checked

def box27873_6_gram0 : Tree 12 := .split 18 0x321085b154b1b781435121303210b18484b154b1b1842130321084b77094a04121303210 3 4 (133351947599437) box27873_6_gram1 box27873_6_gram20
private theorem box27873_6_gram0_checked : box27873_6_gram0.checkToFrom row27873Orientation.signs (fun _ => false) box27873_6_start = true :=
  Tree.checkToFrom_split_eq box27873_6_gram0_run box27873_6_gram0_left_eq box27873_6_gram0_right_eq box27873_6_gram1_checked box27873_6_gram20_checked

def box27873_6 : CoherenceTree 12 := .box box27873_6_gram0

theorem box27873_6_checked : box27873_6.withAngles row27873Pattern row27873Orientation.signs row27873Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27873Pattern) (s := row27873Orientation.signs) (cuts := row27873Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27873_6_gram0)
    box27873_6_start_eq box27873_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
