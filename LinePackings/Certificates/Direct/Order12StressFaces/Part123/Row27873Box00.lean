module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27873 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27873_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27873Pattern row27873Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27873_0_start : Option (Grid 12) := box27873_0_startRows.map Grid.ofRows
private theorem box27873_0_start_eq : (some (angleStart row27873Pattern row27873Cuts (203787883138514, 204157319045446))) = box27873_0_start := by decide +kernel

private def box27873_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_start.bind (run row27873Orientation.signs 10 0x2130321021303210213032107094a04121303210))).map Grid.toRows)
private def box27873_0_gram0_run0 : Option (Grid 12) := box27873_0_gram0_run0Rows.map Grid.ofRows
private theorem box27873_0_gram0_run0_eq : (box27873_0_start.bind (run row27873Orientation.signs 10 0x2130321021303210213032107094a04121303210)) = box27873_0_gram0_run0 := by decide +kernel

private theorem box27873_0_gram0_run : box27873_0_start.bind (run row27873Orientation.signs 10 0x2130321021303210213032107094a04121303210) = box27873_0_gram0_run0 :=
  box27873_0_gram0_run0_eq

private def box27873_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram0_run0 0 0 3 4 (126826249570073) false).map Grid.toRows)
private def box27873_0_gram0_left : Option (Grid 12) := box27873_0_gram0_leftRows.map Grid.ofRows
private theorem box27873_0_gram0_left_eq : splitChild? row27873Orientation.signs box27873_0_gram0_run0 0 0 3 4 (126826249570073) false = box27873_0_gram0_left := by decide +kernel

private def box27873_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram0_run0 0 0 3 4 (126826249570073) true).map Grid.toRows)
private def box27873_0_gram0_right : Option (Grid 12) := box27873_0_gram0_rightRows.map Grid.ofRows
private theorem box27873_0_gram0_right_eq : splitChild? row27873Orientation.signs box27873_0_gram0_run0 0 0 3 4 (126826249570073) true = box27873_0_gram0_right := by decide +kernel

private def box27873_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_gram0_left.bind (run row27873Orientation.signs 3 0x54b1b1855431))).map Grid.toRows)
private def box27873_0_gram1_run0 : Option (Grid 12) := box27873_0_gram1_run0Rows.map Grid.ofRows
private theorem box27873_0_gram1_run0_eq : (box27873_0_gram0_left.bind (run row27873Orientation.signs 3 0x54b1b1855431)) = box27873_0_gram1_run0 := by decide +kernel

private theorem box27873_0_gram1_run : box27873_0_gram0_left.bind (run row27873Orientation.signs 3 0x54b1b1855431) = box27873_0_gram1_run0 :=
  box27873_0_gram1_run0_eq

private def box27873_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram1_run0 0 0 1 7 (-79065090252334) false).map Grid.toRows)
private def box27873_0_gram1_left : Option (Grid 12) := box27873_0_gram1_leftRows.map Grid.ofRows
private theorem box27873_0_gram1_left_eq : splitChild? row27873Orientation.signs box27873_0_gram1_run0 0 0 1 7 (-79065090252334) false = box27873_0_gram1_left := by decide +kernel

private def box27873_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram1_run0 0 0 1 7 (-79065090252334) true).map Grid.toRows)
private def box27873_0_gram1_right : Option (Grid 12) := box27873_0_gram1_rightRows.map Grid.ofRows
private theorem box27873_0_gram1_right_eq : splitChild? row27873Orientation.signs box27873_0_gram1_run0 0 0 1 7 (-79065090252334) true = box27873_0_gram1_right := by decide +kernel

private theorem box27873_0_gram2_run : box27873_0_gram1_left.bind (run row27873Orientation.signs 0 0x0) = box27873_0_gram1_left :=
  run_from_zero row27873Orientation.signs 0 box27873_0_gram1_left

private def box27873_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram1_left 0 0 3 4 (88202863155098) false).map Grid.toRows)
private def box27873_0_gram2_left : Option (Grid 12) := box27873_0_gram2_leftRows.map Grid.ofRows
private theorem box27873_0_gram2_left_eq : splitChild? row27873Orientation.signs box27873_0_gram1_left 0 0 3 4 (88202863155098) false = box27873_0_gram2_left := by decide +kernel

private def box27873_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram1_left 0 0 3 4 (88202863155098) true).map Grid.toRows)
private def box27873_0_gram2_right : Option (Grid 12) := box27873_0_gram2_rightRows.map Grid.ofRows
private theorem box27873_0_gram2_right_eq : splitChild? row27873Orientation.signs box27873_0_gram1_left 0 0 3 4 (88202863155098) true = box27873_0_gram2_right := by decide +kernel

private def box27873_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_gram2_left.bind (run row27873Orientation.signs 18 0xa0626052503152a6a253a03152a6a394a194a253a5439143439552745043754153415431))).map Grid.toRows)
private def box27873_0_gram3_run0 : Option (Grid 12) := box27873_0_gram3_run0Rows.map Grid.ofRows
private theorem box27873_0_gram3_run0_eq : (box27873_0_gram2_left.bind (run row27873Orientation.signs 18 0xa0626052503152a6a253a03152a6a394a194a253a5439143439552745043754153415431)) = box27873_0_gram3_run0 := by decide +kernel

private theorem box27873_0_gram3_run : box27873_0_gram2_left.bind (run row27873Orientation.signs 18 0xa0626052503152a6a253a03152a6a394a194a253a5439143439552745043754153415431) = box27873_0_gram3_run0 :=
  box27873_0_gram3_run0_eq

def box27873_0_gram3 : Tree 12 := .close 18 0xa0626052503152a6a253a03152a6a394a194a253a5439143439552745043754153415431
private theorem box27873_0_gram3_checked : box27873_0_gram3.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box27873_0_gram3_run (by decide +kernel)

private theorem box27873_0_gram4_run : box27873_0_gram2_right.bind (run row27873Orientation.signs 0 0x0) = box27873_0_gram2_right :=
  run_from_zero row27873Orientation.signs 0 box27873_0_gram2_right

private def box27873_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram2_right 0 0 1 7 (-109173794724855) false).map Grid.toRows)
private def box27873_0_gram4_left : Option (Grid 12) := box27873_0_gram4_leftRows.map Grid.ofRows
private theorem box27873_0_gram4_left_eq : splitChild? row27873Orientation.signs box27873_0_gram2_right 0 0 1 7 (-109173794724855) false = box27873_0_gram4_left := by decide +kernel

private def box27873_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram2_right 0 0 1 7 (-109173794724855) true).map Grid.toRows)
private def box27873_0_gram4_right : Option (Grid 12) := box27873_0_gram4_rightRows.map Grid.ofRows
private theorem box27873_0_gram4_right_eq : splitChild? row27873Orientation.signs box27873_0_gram2_right 0 0 1 7 (-109173794724855) true = box27873_0_gram4_right := by decide +kernel

private def box27873_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_gram4_left.bind (run row27873Orientation.signs 1 0x7184))).map Grid.toRows)
private def box27873_0_gram5_run0 : Option (Grid 12) := box27873_0_gram5_run0Rows.map Grid.ofRows
private theorem box27873_0_gram5_run0_eq : (box27873_0_gram4_left.bind (run row27873Orientation.signs 1 0x7184)) = box27873_0_gram5_run0 := by decide +kernel

private theorem box27873_0_gram5_run : box27873_0_gram4_left.bind (run row27873Orientation.signs 1 0x7184) = box27873_0_gram5_run0 :=
  box27873_0_gram5_run0_eq

private def box27873_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram5_run0 0 0 3 4 (107514556362585) false).map Grid.toRows)
private def box27873_0_gram5_left : Option (Grid 12) := box27873_0_gram5_leftRows.map Grid.ofRows
private theorem box27873_0_gram5_left_eq : splitChild? row27873Orientation.signs box27873_0_gram5_run0 0 0 3 4 (107514556362585) false = box27873_0_gram5_left := by decide +kernel

private def box27873_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram5_run0 0 0 3 4 (107514556362585) true).map Grid.toRows)
private def box27873_0_gram5_right : Option (Grid 12) := box27873_0_gram5_rightRows.map Grid.ofRows
private theorem box27873_0_gram5_right_eq : splitChild? row27873Orientation.signs box27873_0_gram5_run0 0 0 3 4 (107514556362585) true = box27873_0_gram5_right := by decide +kernel

private def box27873_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_gram5_left.bind (run row27873Orientation.signs 19 0xa062a231a03132106097a394a194217376539143904375417341534170415431403163203210))).map Grid.toRows)
private def box27873_0_gram6_run0 : Option (Grid 12) := box27873_0_gram6_run0Rows.map Grid.ofRows
private theorem box27873_0_gram6_run0_eq : (box27873_0_gram5_left.bind (run row27873Orientation.signs 19 0xa062a231a03132106097a394a194217376539143904375417341534170415431403163203210)) = box27873_0_gram6_run0 := by decide +kernel

private theorem box27873_0_gram6_run : box27873_0_gram5_left.bind (run row27873Orientation.signs 19 0xa062a231a03132106097a394a194217376539143904375417341534170415431403163203210) = box27873_0_gram6_run0 :=
  box27873_0_gram6_run0_eq

def box27873_0_gram6 : Tree 12 := .close 19 0xa062a231a03132106097a394a194217376539143904375417341534170415431403163203210
private theorem box27873_0_gram6_checked : box27873_0_gram6.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box27873_0_gram6_run (by decide +kernel)

private def box27873_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_gram5_right.bind (run row27873Orientation.signs 10 0xa06260a1a231a0312130a394a194914332717341))).map Grid.toRows)
private def box27873_0_gram7_run0 : Option (Grid 12) := box27873_0_gram7_run0Rows.map Grid.ofRows
private theorem box27873_0_gram7_run0_eq : (box27873_0_gram5_right.bind (run row27873Orientation.signs 10 0xa06260a1a231a0312130a394a194914332717341)) = box27873_0_gram7_run0 := by decide +kernel

private theorem box27873_0_gram7_run : box27873_0_gram5_right.bind (run row27873Orientation.signs 10 0xa06260a1a231a0312130a394a194914332717341) = box27873_0_gram7_run0 :=
  box27873_0_gram7_run0_eq

def box27873_0_gram7 : Tree 12 := .close 10 0xa06260a1a231a0312130a394a194914332717341
private theorem box27873_0_gram7_checked : box27873_0_gram7.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box27873_0_gram7_run (by decide +kernel)

def box27873_0_gram5 : Tree 12 := .split 1 0x7184 3 4 (107514556362585) box27873_0_gram6 box27873_0_gram7
private theorem box27873_0_gram5_checked : box27873_0_gram5.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box27873_0_gram5_run box27873_0_gram5_left_eq box27873_0_gram5_right_eq box27873_0_gram6_checked box27873_0_gram7_checked

private def box27873_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_gram4_right.bind (run row27873Orientation.signs 4 0x534154b1b1848471))).map Grid.toRows)
private def box27873_0_gram8_run0 : Option (Grid 12) := box27873_0_gram8_run0Rows.map Grid.ofRows
private theorem box27873_0_gram8_run0_eq : (box27873_0_gram4_right.bind (run row27873Orientation.signs 4 0x534154b1b1848471)) = box27873_0_gram8_run0 := by decide +kernel

private theorem box27873_0_gram8_run : box27873_0_gram4_right.bind (run row27873Orientation.signs 4 0x534154b1b1848471) = box27873_0_gram8_run0 :=
  box27873_0_gram8_run0_eq

private def box27873_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram8_run0 0 0 3 4 (107514556362585) false).map Grid.toRows)
private def box27873_0_gram8_left : Option (Grid 12) := box27873_0_gram8_leftRows.map Grid.ofRows
private theorem box27873_0_gram8_left_eq : splitChild? row27873Orientation.signs box27873_0_gram8_run0 0 0 3 4 (107514556362585) false = box27873_0_gram8_left := by decide +kernel

private def box27873_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram8_run0 0 0 3 4 (107514556362585) true).map Grid.toRows)
private def box27873_0_gram8_right : Option (Grid 12) := box27873_0_gram8_rightRows.map Grid.ofRows
private theorem box27873_0_gram8_right_eq : splitChild? row27873Orientation.signs box27873_0_gram8_run0 0 0 3 4 (107514556362585) true = box27873_0_gram8_right := by decide +kernel

private def box27873_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_gram8_left.bind (run row27873Orientation.signs 16 0xa062605252a052a6a543a06254b160a1a531a231a031a394b194a19491435043))).map Grid.toRows)
private def box27873_0_gram9_run0 : Option (Grid 12) := box27873_0_gram9_run0Rows.map Grid.ofRows
private theorem box27873_0_gram9_run0_eq : (box27873_0_gram8_left.bind (run row27873Orientation.signs 16 0xa062605252a052a6a543a06254b160a1a531a231a031a394b194a19491435043)) = box27873_0_gram9_run0 := by decide +kernel

private theorem box27873_0_gram9_run : box27873_0_gram8_left.bind (run row27873Orientation.signs 16 0xa062605252a052a6a543a06254b160a1a531a231a031a394b194a19491435043) = box27873_0_gram9_run0 :=
  box27873_0_gram9_run0_eq

def box27873_0_gram9 : Tree 12 := .close 16 0xa062605252a052a6a543a06254b160a1a531a231a031a394b194a19491435043
private theorem box27873_0_gram9_checked : box27873_0_gram9.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box27873_0_gram9_run (by decide +kernel)

private def box27873_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_gram8_right.bind (run row27873Orientation.signs 19 0xa06260a1a031a194a253913052a690a4a543a06260a1a531a231a031a394a194914390434031))).map Grid.toRows)
private def box27873_0_gram10_run0 : Option (Grid 12) := box27873_0_gram10_run0Rows.map Grid.ofRows
private theorem box27873_0_gram10_run0_eq : (box27873_0_gram8_right.bind (run row27873Orientation.signs 19 0xa06260a1a031a194a253913052a690a4a543a06260a1a531a231a031a394a194914390434031)) = box27873_0_gram10_run0 := by decide +kernel

private theorem box27873_0_gram10_run : box27873_0_gram8_right.bind (run row27873Orientation.signs 19 0xa06260a1a031a194a253913052a690a4a543a06260a1a531a231a031a394a194914390434031) = box27873_0_gram10_run0 :=
  box27873_0_gram10_run0_eq

def box27873_0_gram10 : Tree 12 := .close 19 0xa06260a1a031a194a253913052a690a4a543a06260a1a531a231a031a394a194914390434031
private theorem box27873_0_gram10_checked : box27873_0_gram10.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box27873_0_gram10_run (by decide +kernel)

def box27873_0_gram8 : Tree 12 := .split 4 0x534154b1b1848471 3 4 (107514556362585) box27873_0_gram9 box27873_0_gram10
private theorem box27873_0_gram8_checked : box27873_0_gram8.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box27873_0_gram8_run box27873_0_gram8_left_eq box27873_0_gram8_right_eq box27873_0_gram9_checked box27873_0_gram10_checked

def box27873_0_gram4 : Tree 12 := .split 0 0x0 1 7 (-109173794724855) box27873_0_gram5 box27873_0_gram8
private theorem box27873_0_gram4_checked : box27873_0_gram4.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box27873_0_gram4_run box27873_0_gram4_left_eq box27873_0_gram4_right_eq box27873_0_gram5_checked box27873_0_gram8_checked

def box27873_0_gram2 : Tree 12 := .split 0 0x0 3 4 (88202863155098) box27873_0_gram3 box27873_0_gram4
private theorem box27873_0_gram2_checked : box27873_0_gram2.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box27873_0_gram2_run box27873_0_gram2_left_eq box27873_0_gram2_right_eq box27873_0_gram3_checked box27873_0_gram4_checked

private theorem box27873_0_gram11_run : box27873_0_gram1_right.bind (run row27873Orientation.signs 0 0x0) = box27873_0_gram1_right :=
  run_from_zero row27873Orientation.signs 0 box27873_0_gram1_right

private def box27873_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram1_right 0 0 3 4 (88202863155098) false).map Grid.toRows)
private def box27873_0_gram11_left : Option (Grid 12) := box27873_0_gram11_leftRows.map Grid.ofRows
private theorem box27873_0_gram11_left_eq : splitChild? row27873Orientation.signs box27873_0_gram1_right 0 0 3 4 (88202863155098) false = box27873_0_gram11_left := by decide +kernel

private def box27873_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram1_right 0 0 3 4 (88202863155098) true).map Grid.toRows)
private def box27873_0_gram11_right : Option (Grid 12) := box27873_0_gram11_rightRows.map Grid.ofRows
private theorem box27873_0_gram11_right_eq : splitChild? row27873Orientation.signs box27873_0_gram1_right 0 0 3 4 (88202863155098) true = box27873_0_gram11_right := by decide +kernel

private def box27873_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_gram11_left.bind (run row27873Orientation.signs 24 0xa062605252a6a253a54354b1521052a6a394a094b193a253a54354b14051a23150314395b394b1949143504353415431))).map Grid.toRows)
private def box27873_0_gram12_run0 : Option (Grid 12) := box27873_0_gram12_run0Rows.map Grid.ofRows
private theorem box27873_0_gram12_run0_eq : (box27873_0_gram11_left.bind (run row27873Orientation.signs 24 0xa062605252a6a253a54354b1521052a6a394a094b193a253a54354b14051a23150314395b394b1949143504353415431)) = box27873_0_gram12_run0 := by decide +kernel

private theorem box27873_0_gram12_run : box27873_0_gram11_left.bind (run row27873Orientation.signs 24 0xa062605252a6a253a54354b1521052a6a394a094b193a253a54354b14051a23150314395b394b1949143504353415431) = box27873_0_gram12_run0 :=
  box27873_0_gram12_run0_eq

def box27873_0_gram12 : Tree 12 := .close 24 0xa062605252a6a253a54354b1521052a6a394a094b193a253a54354b14051a23150314395b394b1949143504353415431
private theorem box27873_0_gram12_checked : box27873_0_gram12.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box27873_0_gram12_run (by decide +kernel)

private def box27873_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_gram11_right.bind (run row27873Orientation.signs 5 0xa231a394a19491434031))).map Grid.toRows)
private def box27873_0_gram13_run0 : Option (Grid 12) := box27873_0_gram13_run0Rows.map Grid.ofRows
private theorem box27873_0_gram13_run0_eq : (box27873_0_gram11_right.bind (run row27873Orientation.signs 5 0xa231a394a19491434031)) = box27873_0_gram13_run0 := by decide +kernel

private theorem box27873_0_gram13_run : box27873_0_gram11_right.bind (run row27873Orientation.signs 5 0xa231a394a19491434031) = box27873_0_gram13_run0 :=
  box27873_0_gram13_run0_eq

private def box27873_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram13_run0 0 0 1 7 (-48774587435910) false).map Grid.toRows)
private def box27873_0_gram13_left : Option (Grid 12) := box27873_0_gram13_leftRows.map Grid.ofRows
private theorem box27873_0_gram13_left_eq : splitChild? row27873Orientation.signs box27873_0_gram13_run0 0 0 1 7 (-48774587435910) false = box27873_0_gram13_left := by decide +kernel

private def box27873_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram13_run0 0 0 1 7 (-48774587435910) true).map Grid.toRows)
private def box27873_0_gram13_right : Option (Grid 12) := box27873_0_gram13_rightRows.map Grid.ofRows
private theorem box27873_0_gram13_right_eq : splitChild? row27873Orientation.signs box27873_0_gram13_run0 0 0 1 7 (-48774587435910) true = box27873_0_gram13_right := by decide +kernel

private theorem box27873_0_gram14_run : box27873_0_gram13_left.bind (run row27873Orientation.signs 0 0x0) = box27873_0_gram13_left :=
  run_from_zero row27873Orientation.signs 0 box27873_0_gram13_left

private def box27873_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram13_left 0 0 3 4 (107514556362585) false).map Grid.toRows)
private def box27873_0_gram14_left : Option (Grid 12) := box27873_0_gram14_leftRows.map Grid.ofRows
private theorem box27873_0_gram14_left_eq : splitChild? row27873Orientation.signs box27873_0_gram13_left 0 0 3 4 (107514556362585) false = box27873_0_gram14_left := by decide +kernel

private def box27873_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram13_left 0 0 3 4 (107514556362585) true).map Grid.toRows)
private def box27873_0_gram14_right : Option (Grid 12) := box27873_0_gram14_rightRows.map Grid.ofRows
private theorem box27873_0_gram14_right_eq : splitChild? row27873Orientation.signs box27873_0_gram13_left 0 0 3 4 (107514556362585) true = box27873_0_gram14_right := by decide +kernel

private def box27873_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_gram14_left.bind (run row27873Orientation.signs 15 0xa06260a1a031a130a253a06260a1a531a231a03152a6a394a194a5439143))).map Grid.toRows)
private def box27873_0_gram15_run0 : Option (Grid 12) := box27873_0_gram15_run0Rows.map Grid.ofRows
private theorem box27873_0_gram15_run0_eq : (box27873_0_gram14_left.bind (run row27873Orientation.signs 15 0xa06260a1a031a130a253a06260a1a531a231a03152a6a394a194a5439143)) = box27873_0_gram15_run0 := by decide +kernel

private theorem box27873_0_gram15_run : box27873_0_gram14_left.bind (run row27873Orientation.signs 15 0xa06260a1a031a130a253a06260a1a531a231a03152a6a394a194a5439143) = box27873_0_gram15_run0 :=
  box27873_0_gram15_run0_eq

def box27873_0_gram15 : Tree 12 := .close 15 0xa06260a1a031a130a253a06260a1a531a231a03152a6a394a194a5439143
private theorem box27873_0_gram15_checked : box27873_0_gram15.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box27873_0_gram15_run (by decide +kernel)

private def box27873_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_gram14_right.bind (run row27873Orientation.signs 9 0xa0727091a741a031a394a194709491439043))).map Grid.toRows)
private def box27873_0_gram16_run0 : Option (Grid 12) := box27873_0_gram16_run0Rows.map Grid.ofRows
private theorem box27873_0_gram16_run0_eq : (box27873_0_gram14_right.bind (run row27873Orientation.signs 9 0xa0727091a741a031a394a194709491439043)) = box27873_0_gram16_run0 := by decide +kernel

private theorem box27873_0_gram16_run : box27873_0_gram14_right.bind (run row27873Orientation.signs 9 0xa0727091a741a031a394a194709491439043) = box27873_0_gram16_run0 :=
  box27873_0_gram16_run0_eq

def box27873_0_gram16 : Tree 12 := .close 9 0xa0727091a741a031a394a194709491439043
private theorem box27873_0_gram16_checked : box27873_0_gram16.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box27873_0_gram16_run (by decide +kernel)

def box27873_0_gram14 : Tree 12 := .split 0 0x0 3 4 (107514556362585) box27873_0_gram15 box27873_0_gram16
private theorem box27873_0_gram14_checked : box27873_0_gram14.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box27873_0_gram14_run box27873_0_gram14_left_eq box27873_0_gram14_right_eq box27873_0_gram15_checked box27873_0_gram16_checked

private def box27873_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_gram13_right.bind (run row27873Orientation.signs 6 0x431040a990a4a072a7417041))).map Grid.toRows)
private def box27873_0_gram17_run0 : Option (Grid 12) := box27873_0_gram17_run0Rows.map Grid.ofRows
private theorem box27873_0_gram17_run0_eq : (box27873_0_gram13_right.bind (run row27873Orientation.signs 6 0x431040a990a4a072a7417041)) = box27873_0_gram17_run0 := by decide +kernel

private theorem box27873_0_gram17_run : box27873_0_gram13_right.bind (run row27873Orientation.signs 6 0x431040a990a4a072a7417041) = box27873_0_gram17_run0 :=
  box27873_0_gram17_run0_eq

def box27873_0_gram17 : Tree 12 := .close 6 0x431040a990a4a072a7417041
private theorem box27873_0_gram17_checked : box27873_0_gram17.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box27873_0_gram17_run (by decide +kernel)

def box27873_0_gram13 : Tree 12 := .split 5 0xa231a394a19491434031 1 7 (-48774587435910) box27873_0_gram14 box27873_0_gram17
private theorem box27873_0_gram13_checked : box27873_0_gram13.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box27873_0_gram13_run box27873_0_gram13_left_eq box27873_0_gram13_right_eq box27873_0_gram14_checked box27873_0_gram17_checked

def box27873_0_gram11 : Tree 12 := .split 0 0x0 3 4 (88202863155098) box27873_0_gram12 box27873_0_gram13
private theorem box27873_0_gram11_checked : box27873_0_gram11.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box27873_0_gram11_run box27873_0_gram11_left_eq box27873_0_gram11_right_eq box27873_0_gram12_checked box27873_0_gram13_checked

def box27873_0_gram1 : Tree 12 := .split 3 0x54b1b1855431 1 7 (-79065090252334) box27873_0_gram2 box27873_0_gram11
private theorem box27873_0_gram1_checked : box27873_0_gram1.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27873_0_gram1_run box27873_0_gram1_left_eq box27873_0_gram1_right_eq box27873_0_gram2_checked box27873_0_gram11_checked

private def box27873_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_gram0_right.bind (run row27873Orientation.signs 2 0x70944031))).map Grid.toRows)
private def box27873_0_gram18_run0 : Option (Grid 12) := box27873_0_gram18_run0Rows.map Grid.ofRows
private theorem box27873_0_gram18_run0_eq : (box27873_0_gram0_right.bind (run row27873Orientation.signs 2 0x70944031)) = box27873_0_gram18_run0 := by decide +kernel

private theorem box27873_0_gram18_run : box27873_0_gram0_right.bind (run row27873Orientation.signs 2 0x70944031) = box27873_0_gram18_run0 :=
  box27873_0_gram18_run0_eq

private def box27873_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram18_run0 0 0 1 7 (-78537706813812) false).map Grid.toRows)
private def box27873_0_gram18_left : Option (Grid 12) := box27873_0_gram18_leftRows.map Grid.ofRows
private theorem box27873_0_gram18_left_eq : splitChild? row27873Orientation.signs box27873_0_gram18_run0 0 0 1 7 (-78537706813812) false = box27873_0_gram18_left := by decide +kernel

private def box27873_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram18_run0 0 0 1 7 (-78537706813812) true).map Grid.toRows)
private def box27873_0_gram18_right : Option (Grid 12) := box27873_0_gram18_rightRows.map Grid.ofRows
private theorem box27873_0_gram18_right_eq : splitChild? row27873Orientation.signs box27873_0_gram18_run0 0 0 1 7 (-78537706813812) true = box27873_0_gram18_right := by decide +kernel

private theorem box27873_0_gram19_run : box27873_0_gram18_left.bind (run row27873Orientation.signs 0 0x0) = box27873_0_gram18_left :=
  run_from_zero row27873Orientation.signs 0 box27873_0_gram18_left

private def box27873_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram18_left 0 0 3 4 (165491784307759) false).map Grid.toRows)
private def box27873_0_gram19_left : Option (Grid 12) := box27873_0_gram19_leftRows.map Grid.ofRows
private theorem box27873_0_gram19_left_eq : splitChild? row27873Orientation.signs box27873_0_gram18_left 0 0 3 4 (165491784307759) false = box27873_0_gram19_left := by decide +kernel

private def box27873_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram18_left 0 0 3 4 (165491784307759) true).map Grid.toRows)
private def box27873_0_gram19_right : Option (Grid 12) := box27873_0_gram19_rightRows.map Grid.ofRows
private theorem box27873_0_gram19_right_eq : splitChild? row27873Orientation.signs box27873_0_gram18_left 0 0 3 4 (165491784307759) true = box27873_0_gram19_right := by decide +kernel

private def box27873_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_gram19_left.bind (run row27873Orientation.signs 1 0xa394))).map Grid.toRows)
private def box27873_0_gram20_run0 : Option (Grid 12) := box27873_0_gram20_run0Rows.map Grid.ofRows
private theorem box27873_0_gram20_run0_eq : (box27873_0_gram19_left.bind (run row27873Orientation.signs 1 0xa394)) = box27873_0_gram20_run0 := by decide +kernel

private theorem box27873_0_gram20_run : box27873_0_gram19_left.bind (run row27873Orientation.signs 1 0xa394) = box27873_0_gram20_run0 :=
  box27873_0_gram20_run0_eq

private def box27873_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram20_run0 0 0 1 7 (-108431292807923) false).map Grid.toRows)
private def box27873_0_gram20_left : Option (Grid 12) := box27873_0_gram20_leftRows.map Grid.ofRows
private theorem box27873_0_gram20_left_eq : splitChild? row27873Orientation.signs box27873_0_gram20_run0 0 0 1 7 (-108431292807923) false = box27873_0_gram20_left := by decide +kernel

private def box27873_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram20_run0 0 0 1 7 (-108431292807923) true).map Grid.toRows)
private def box27873_0_gram20_right : Option (Grid 12) := box27873_0_gram20_rightRows.map Grid.ofRows
private theorem box27873_0_gram20_right_eq : splitChild? row27873Orientation.signs box27873_0_gram20_run0 0 0 1 7 (-108431292807923) true = box27873_0_gram20_right := by decide +kernel

private def box27873_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_gram20_left.bind (run row27873Orientation.signs 9 0x7184a2313210218784717184847171848174))).map Grid.toRows)
private def box27873_0_gram21_run0 : Option (Grid 12) := box27873_0_gram21_run0Rows.map Grid.ofRows
private theorem box27873_0_gram21_run0_eq : (box27873_0_gram20_left.bind (run row27873Orientation.signs 9 0x7184a2313210218784717184847171848174)) = box27873_0_gram21_run0 := by decide +kernel

private theorem box27873_0_gram21_run : box27873_0_gram20_left.bind (run row27873Orientation.signs 9 0x7184a2313210218784717184847171848174) = box27873_0_gram21_run0 :=
  box27873_0_gram21_run0_eq

private def box27873_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram21_run0 0 0 3 4 (146159016938916) false).map Grid.toRows)
private def box27873_0_gram21_left : Option (Grid 12) := box27873_0_gram21_leftRows.map Grid.ofRows
private theorem box27873_0_gram21_left_eq : splitChild? row27873Orientation.signs box27873_0_gram21_run0 0 0 3 4 (146159016938916) false = box27873_0_gram21_left := by decide +kernel

private def box27873_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram21_run0 0 0 3 4 (146159016938916) true).map Grid.toRows)
private def box27873_0_gram21_right : Option (Grid 12) := box27873_0_gram21_rightRows.map Grid.ofRows
private theorem box27873_0_gram21_right_eq : splitChild? row27873Orientation.signs box27873_0_gram21_run0 0 0 3 4 (146159016938916) true = box27873_0_gram21_right := by decide +kernel

private def box27873_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_gram21_left.bind (run row27873Orientation.signs 15 0x40a990a440a3a06260a1a231a0313210a394a19421739143904373414031))).map Grid.toRows)
private def box27873_0_gram22_run0 : Option (Grid 12) := box27873_0_gram22_run0Rows.map Grid.ofRows
private theorem box27873_0_gram22_run0_eq : (box27873_0_gram21_left.bind (run row27873Orientation.signs 15 0x40a990a440a3a06260a1a231a0313210a394a19421739143904373414031)) = box27873_0_gram22_run0 := by decide +kernel

private theorem box27873_0_gram22_run : box27873_0_gram21_left.bind (run row27873Orientation.signs 15 0x40a990a440a3a06260a1a231a0313210a394a19421739143904373414031) = box27873_0_gram22_run0 :=
  box27873_0_gram22_run0_eq

def box27873_0_gram22 : Tree 12 := .close 15 0x40a990a440a3a06260a1a231a0313210a394a19421739143904373414031
private theorem box27873_0_gram22_checked : box27873_0_gram22.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box27873_0_gram22_run (by decide +kernel)

private def box27873_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_gram21_right.bind (run row27873Orientation.signs 15 0x913090a4a072a740a072a094a273a79190319140a3949143734170414031))).map Grid.toRows)
private def box27873_0_gram23_run0 : Option (Grid 12) := box27873_0_gram23_run0Rows.map Grid.ofRows
private theorem box27873_0_gram23_run0_eq : (box27873_0_gram21_right.bind (run row27873Orientation.signs 15 0x913090a4a072a740a072a094a273a79190319140a3949143734170414031)) = box27873_0_gram23_run0 := by decide +kernel

private theorem box27873_0_gram23_run : box27873_0_gram21_right.bind (run row27873Orientation.signs 15 0x913090a4a072a740a072a094a273a79190319140a3949143734170414031) = box27873_0_gram23_run0 :=
  box27873_0_gram23_run0_eq

def box27873_0_gram23 : Tree 12 := .close 15 0x913090a4a072a740a072a094a273a79190319140a3949143734170414031
private theorem box27873_0_gram23_checked : box27873_0_gram23.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram21_right = true :=
  Tree.checkToFrom_close_eq box27873_0_gram23_run (by decide +kernel)

def box27873_0_gram21 : Tree 12 := .split 9 0x7184a2313210218784717184847171848174 3 4 (146159016938916) box27873_0_gram22 box27873_0_gram23
private theorem box27873_0_gram21_checked : box27873_0_gram21.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram20_left = true :=
  Tree.checkToFrom_split_eq box27873_0_gram21_run box27873_0_gram21_left_eq box27873_0_gram21_right_eq box27873_0_gram22_checked box27873_0_gram23_checked

private theorem box27873_0_gram24_run : box27873_0_gram20_right.bind (run row27873Orientation.signs 0 0x0) = box27873_0_gram20_right :=
  run_from_zero row27873Orientation.signs 0 box27873_0_gram20_right

private def box27873_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram20_right 0 0 3 4 (146159016938916) false).map Grid.toRows)
private def box27873_0_gram24_left : Option (Grid 12) := box27873_0_gram24_leftRows.map Grid.ofRows
private theorem box27873_0_gram24_left_eq : splitChild? row27873Orientation.signs box27873_0_gram20_right 0 0 3 4 (146159016938916) false = box27873_0_gram24_left := by decide +kernel

private def box27873_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram20_right 0 0 3 4 (146159016938916) true).map Grid.toRows)
private def box27873_0_gram24_right : Option (Grid 12) := box27873_0_gram24_rightRows.map Grid.ofRows
private theorem box27873_0_gram24_right_eq : splitChild? row27873Orientation.signs box27873_0_gram20_right 0 0 3 4 (146159016938916) true = box27873_0_gram24_right := by decide +kernel

private def box27873_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_gram24_left.bind (run row27873Orientation.signs 9 0x60a1a231a031a1949140a394914390434031))).map Grid.toRows)
private def box27873_0_gram25_run0 : Option (Grid 12) := box27873_0_gram25_run0Rows.map Grid.ofRows
private theorem box27873_0_gram25_run0_eq : (box27873_0_gram24_left.bind (run row27873Orientation.signs 9 0x60a1a231a031a1949140a394914390434031)) = box27873_0_gram25_run0 := by decide +kernel

private theorem box27873_0_gram25_run : box27873_0_gram24_left.bind (run row27873Orientation.signs 9 0x60a1a231a031a1949140a394914390434031) = box27873_0_gram25_run0 :=
  box27873_0_gram25_run0_eq

private def box27873_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram25_run0 0 0 1 7 (-93484499810868) false).map Grid.toRows)
private def box27873_0_gram25_left : Option (Grid 12) := box27873_0_gram25_leftRows.map Grid.ofRows
private theorem box27873_0_gram25_left_eq : splitChild? row27873Orientation.signs box27873_0_gram25_run0 0 0 1 7 (-93484499810868) false = box27873_0_gram25_left := by decide +kernel

private def box27873_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram25_run0 0 0 1 7 (-93484499810868) true).map Grid.toRows)
private def box27873_0_gram25_right : Option (Grid 12) := box27873_0_gram25_rightRows.map Grid.ofRows
private theorem box27873_0_gram25_right_eq : splitChild? row27873Orientation.signs box27873_0_gram25_run0 0 0 1 7 (-93484499810868) true = box27873_0_gram25_right := by decide +kernel

private def box27873_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_gram25_left.bind (run row27873Orientation.signs 6 0x90a440a3a062a273a7417341))).map Grid.toRows)
private def box27873_0_gram26_run0 : Option (Grid 12) := box27873_0_gram26_run0Rows.map Grid.ofRows
private theorem box27873_0_gram26_run0_eq : (box27873_0_gram25_left.bind (run row27873Orientation.signs 6 0x90a440a3a062a273a7417341)) = box27873_0_gram26_run0 := by decide +kernel

private theorem box27873_0_gram26_run : box27873_0_gram25_left.bind (run row27873Orientation.signs 6 0x90a440a3a062a273a7417341) = box27873_0_gram26_run0 :=
  box27873_0_gram26_run0_eq

def box27873_0_gram26 : Tree 12 := .close 6 0x90a440a3a062a273a7417341
private theorem box27873_0_gram26_checked : box27873_0_gram26.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram25_left = true :=
  Tree.checkToFrom_close_eq box27873_0_gram26_run (by decide +kernel)

private def box27873_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_gram25_right.bind (run row27873Orientation.signs 3 0xa0727091a741))).map Grid.toRows)
private def box27873_0_gram27_run0 : Option (Grid 12) := box27873_0_gram27_run0Rows.map Grid.ofRows
private theorem box27873_0_gram27_run0_eq : (box27873_0_gram25_right.bind (run row27873Orientation.signs 3 0xa0727091a741)) = box27873_0_gram27_run0 := by decide +kernel

private theorem box27873_0_gram27_run : box27873_0_gram25_right.bind (run row27873Orientation.signs 3 0xa0727091a741) = box27873_0_gram27_run0 :=
  box27873_0_gram27_run0_eq

def box27873_0_gram27 : Tree 12 := .close 3 0xa0727091a741
private theorem box27873_0_gram27_checked : box27873_0_gram27.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram25_right = true :=
  Tree.checkToFrom_close_eq box27873_0_gram27_run (by decide +kernel)

def box27873_0_gram25 : Tree 12 := .split 9 0x60a1a231a031a1949140a394914390434031 1 7 (-93484499810868) box27873_0_gram26 box27873_0_gram27
private theorem box27873_0_gram25_checked : box27873_0_gram25.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram24_left = true :=
  Tree.checkToFrom_split_eq box27873_0_gram25_run box27873_0_gram25_left_eq box27873_0_gram25_right_eq box27873_0_gram26_checked box27873_0_gram27_checked

private def box27873_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_gram24_right.bind (run row27873Orientation.signs 9 0xa072a7917091a231a0949143904370414031))).map Grid.toRows)
private def box27873_0_gram28_run0 : Option (Grid 12) := box27873_0_gram28_run0Rows.map Grid.ofRows
private theorem box27873_0_gram28_run0_eq : (box27873_0_gram24_right.bind (run row27873Orientation.signs 9 0xa072a7917091a231a0949143904370414031)) = box27873_0_gram28_run0 := by decide +kernel

private theorem box27873_0_gram28_run : box27873_0_gram24_right.bind (run row27873Orientation.signs 9 0xa072a7917091a231a0949143904370414031) = box27873_0_gram28_run0 :=
  box27873_0_gram28_run0_eq

def box27873_0_gram28 : Tree 12 := .close 9 0xa072a7917091a231a0949143904370414031
private theorem box27873_0_gram28_checked : box27873_0_gram28.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram24_right = true :=
  Tree.checkToFrom_close_eq box27873_0_gram28_run (by decide +kernel)

def box27873_0_gram24 : Tree 12 := .split 0 0x0 3 4 (146159016938916) box27873_0_gram25 box27873_0_gram28
private theorem box27873_0_gram24_checked : box27873_0_gram24.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram20_right = true :=
  Tree.checkToFrom_split_eq box27873_0_gram24_run box27873_0_gram24_left_eq box27873_0_gram24_right_eq box27873_0_gram25_checked box27873_0_gram28_checked

def box27873_0_gram20 : Tree 12 := .split 1 0xa394 1 7 (-108431292807923) box27873_0_gram21 box27873_0_gram24
private theorem box27873_0_gram20_checked : box27873_0_gram20.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram19_left = true :=
  Tree.checkToFrom_split_eq box27873_0_gram20_run box27873_0_gram20_left_eq box27873_0_gram20_right_eq box27873_0_gram21_checked box27873_0_gram24_checked

private def box27873_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_gram19_right.bind (run row27873Orientation.signs 2 0xa8439143))).map Grid.toRows)
private def box27873_0_gram29_run0 : Option (Grid 12) := box27873_0_gram29_run0Rows.map Grid.ofRows
private theorem box27873_0_gram29_run0_eq : (box27873_0_gram19_right.bind (run row27873Orientation.signs 2 0xa8439143)) = box27873_0_gram29_run0 := by decide +kernel

private theorem box27873_0_gram29_run : box27873_0_gram19_right.bind (run row27873Orientation.signs 2 0xa8439143) = box27873_0_gram29_run0 :=
  box27873_0_gram29_run0_eq

private def box27873_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram29_run0 0 0 1 7 (-106971260700324) false).map Grid.toRows)
private def box27873_0_gram29_left : Option (Grid 12) := box27873_0_gram29_leftRows.map Grid.ofRows
private theorem box27873_0_gram29_left_eq : splitChild? row27873Orientation.signs box27873_0_gram29_run0 0 0 1 7 (-106971260700324) false = box27873_0_gram29_left := by decide +kernel

private def box27873_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram29_run0 0 0 1 7 (-106971260700324) true).map Grid.toRows)
private def box27873_0_gram29_right : Option (Grid 12) := box27873_0_gram29_rightRows.map Grid.ofRows
private theorem box27873_0_gram29_right_eq : splitChild? row27873Orientation.signs box27873_0_gram29_run0 0 0 1 7 (-106971260700324) true = box27873_0_gram29_right := by decide +kernel

private def box27873_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_gram29_left.bind (run row27873Orientation.signs 14 0x7184a273a743a2817341843132107184a87481748473217382717341))).map Grid.toRows)
private def box27873_0_gram30_run0 : Option (Grid 12) := box27873_0_gram30_run0Rows.map Grid.ofRows
private theorem box27873_0_gram30_run0_eq : (box27873_0_gram29_left.bind (run row27873Orientation.signs 14 0x7184a273a743a2817341843132107184a87481748473217382717341)) = box27873_0_gram30_run0 := by decide +kernel

private theorem box27873_0_gram30_run : box27873_0_gram29_left.bind (run row27873Orientation.signs 14 0x7184a273a743a2817341843132107184a87481748473217382717341) = box27873_0_gram30_run0 :=
  box27873_0_gram30_run0_eq

private def box27873_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram30_run0 0 0 3 4 (184087411481432) false).map Grid.toRows)
private def box27873_0_gram30_left : Option (Grid 12) := box27873_0_gram30_leftRows.map Grid.ofRows
private theorem box27873_0_gram30_left_eq : splitChild? row27873Orientation.signs box27873_0_gram30_run0 0 0 3 4 (184087411481432) false = box27873_0_gram30_left := by decide +kernel

private def box27873_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram30_run0 0 0 3 4 (184087411481432) true).map Grid.toRows)
private def box27873_0_gram30_right : Option (Grid 12) := box27873_0_gram30_rightRows.map Grid.ofRows
private theorem box27873_0_gram30_right_eq : splitChild? row27873Orientation.signs box27873_0_gram30_run0 0 0 3 4 (184087411481432) true = box27873_0_gram30_right := by decide +kernel

private def box27873_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_gram30_left.bind (run row27873Orientation.signs 6 0x943090a49043a07270414031))).map Grid.toRows)
private def box27873_0_gram31_run0 : Option (Grid 12) := box27873_0_gram31_run0Rows.map Grid.ofRows
private theorem box27873_0_gram31_run0_eq : (box27873_0_gram30_left.bind (run row27873Orientation.signs 6 0x943090a49043a07270414031)) = box27873_0_gram31_run0 := by decide +kernel

private theorem box27873_0_gram31_run : box27873_0_gram30_left.bind (run row27873Orientation.signs 6 0x943090a49043a07270414031) = box27873_0_gram31_run0 :=
  box27873_0_gram31_run0_eq

def box27873_0_gram31 : Tree 12 := .close 6 0x943090a49043a07270414031
private theorem box27873_0_gram31_checked : box27873_0_gram31.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram30_left = true :=
  Tree.checkToFrom_close_eq box27873_0_gram31_run (by decide +kernel)

private def box27873_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_gram30_right.bind (run row27873Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27873_0_gram32_run0 : Option (Grid 12) := box27873_0_gram32_run0Rows.map Grid.ofRows
private theorem box27873_0_gram32_run0_eq : (box27873_0_gram30_right.bind (run row27873Orientation.signs 1 0x7043)) = box27873_0_gram32_run0 := by decide +kernel

private theorem box27873_0_gram32_run : box27873_0_gram30_right.bind (run row27873Orientation.signs 1 0x7043) = box27873_0_gram32_run0 :=
  box27873_0_gram32_run0_eq

def box27873_0_gram32 : Tree 12 := .close 1 0x7043
private theorem box27873_0_gram32_checked : box27873_0_gram32.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram30_right = true :=
  Tree.checkToFrom_close_eq box27873_0_gram32_run (by decide +kernel)

def box27873_0_gram30 : Tree 12 := .split 14 0x7184a273a743a2817341843132107184a87481748473217382717341 3 4 (184087411481432) box27873_0_gram31 box27873_0_gram32
private theorem box27873_0_gram30_checked : box27873_0_gram30.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram29_left = true :=
  Tree.checkToFrom_split_eq box27873_0_gram30_run box27873_0_gram30_left_eq box27873_0_gram30_right_eq box27873_0_gram31_checked box27873_0_gram32_checked

private def box27873_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_gram29_right.bind (run row27873Orientation.signs 11 0xa072a281a731a0317031a194a8749174849398717341))).map Grid.toRows)
private def box27873_0_gram33_run0 : Option (Grid 12) := box27873_0_gram33_run0Rows.map Grid.ofRows
private theorem box27873_0_gram33_run0_eq : (box27873_0_gram29_right.bind (run row27873Orientation.signs 11 0xa072a281a731a0317031a194a8749174849398717341)) = box27873_0_gram33_run0 := by decide +kernel

private theorem box27873_0_gram33_run : box27873_0_gram29_right.bind (run row27873Orientation.signs 11 0xa072a281a731a0317031a194a8749174849398717341) = box27873_0_gram33_run0 :=
  box27873_0_gram33_run0_eq

def box27873_0_gram33 : Tree 12 := .close 11 0xa072a281a731a0317031a194a8749174849398717341
private theorem box27873_0_gram33_checked : box27873_0_gram33.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram29_right = true :=
  Tree.checkToFrom_close_eq box27873_0_gram33_run (by decide +kernel)

def box27873_0_gram29 : Tree 12 := .split 2 0xa8439143 1 7 (-106971260700324) box27873_0_gram30 box27873_0_gram33
private theorem box27873_0_gram29_checked : box27873_0_gram29.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram19_right = true :=
  Tree.checkToFrom_split_eq box27873_0_gram29_run box27873_0_gram29_left_eq box27873_0_gram29_right_eq box27873_0_gram30_checked box27873_0_gram33_checked

def box27873_0_gram19 : Tree 12 := .split 0 0x0 3 4 (165491784307759) box27873_0_gram20 box27873_0_gram29
private theorem box27873_0_gram19_checked : box27873_0_gram19.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box27873_0_gram19_run box27873_0_gram19_left_eq box27873_0_gram19_right_eq box27873_0_gram20_checked box27873_0_gram29_checked

private def box27873_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_gram18_right.bind (run row27873Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27873_0_gram34_run0 : Option (Grid 12) := box27873_0_gram34_run0Rows.map Grid.ofRows
private theorem box27873_0_gram34_run0_eq : (box27873_0_gram18_right.bind (run row27873Orientation.signs 1 0x9174)) = box27873_0_gram34_run0 := by decide +kernel

private theorem box27873_0_gram34_run : box27873_0_gram18_right.bind (run row27873Orientation.signs 1 0x9174) = box27873_0_gram34_run0 :=
  box27873_0_gram34_run0_eq

private def box27873_0_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram34_run0 0 0 3 4 (165491784307759) false).map Grid.toRows)
private def box27873_0_gram34_left : Option (Grid 12) := box27873_0_gram34_leftRows.map Grid.ofRows
private theorem box27873_0_gram34_left_eq : splitChild? row27873Orientation.signs box27873_0_gram34_run0 0 0 3 4 (165491784307759) false = box27873_0_gram34_left := by decide +kernel

private def box27873_0_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_0_gram34_run0 0 0 3 4 (165491784307759) true).map Grid.toRows)
private def box27873_0_gram34_right : Option (Grid 12) := box27873_0_gram34_rightRows.map Grid.ofRows
private theorem box27873_0_gram34_right_eq : splitChild? row27873Orientation.signs box27873_0_gram34_run0 0 0 3 4 (165491784307759) true = box27873_0_gram34_right := by decide +kernel

private def box27873_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_gram34_left.bind (run row27873Orientation.signs 13 0x9431913090a4a0727091a741a2319031a394a194719491434031))).map Grid.toRows)
private def box27873_0_gram35_run0 : Option (Grid 12) := box27873_0_gram35_run0Rows.map Grid.ofRows
private theorem box27873_0_gram35_run0_eq : (box27873_0_gram34_left.bind (run row27873Orientation.signs 13 0x9431913090a4a0727091a741a2319031a394a194719491434031)) = box27873_0_gram35_run0 := by decide +kernel

private theorem box27873_0_gram35_run : box27873_0_gram34_left.bind (run row27873Orientation.signs 13 0x9431913090a4a0727091a741a2319031a394a194719491434031) = box27873_0_gram35_run0 :=
  box27873_0_gram35_run0_eq

def box27873_0_gram35 : Tree 12 := .close 13 0x9431913090a4a0727091a741a2319031a394a194719491434031
private theorem box27873_0_gram35_checked : box27873_0_gram35.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram34_left = true :=
  Tree.checkToFrom_close_eq box27873_0_gram35_run (by decide +kernel)

private def box27873_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_0_gram34_right.bind (run row27873Orientation.signs 2 0x41939143))).map Grid.toRows)
private def box27873_0_gram36_run0 : Option (Grid 12) := box27873_0_gram36_run0Rows.map Grid.ofRows
private theorem box27873_0_gram36_run0_eq : (box27873_0_gram34_right.bind (run row27873Orientation.signs 2 0x41939143)) = box27873_0_gram36_run0 := by decide +kernel

private theorem box27873_0_gram36_run : box27873_0_gram34_right.bind (run row27873Orientation.signs 2 0x41939143) = box27873_0_gram36_run0 :=
  box27873_0_gram36_run0_eq

def box27873_0_gram36 : Tree 12 := .close 2 0x41939143
private theorem box27873_0_gram36_checked : box27873_0_gram36.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram34_right = true :=
  Tree.checkToFrom_close_eq box27873_0_gram36_run (by decide +kernel)

def box27873_0_gram34 : Tree 12 := .split 1 0x9174 3 4 (165491784307759) box27873_0_gram35 box27873_0_gram36
private theorem box27873_0_gram34_checked : box27873_0_gram34.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram18_right = true :=
  Tree.checkToFrom_split_eq box27873_0_gram34_run box27873_0_gram34_left_eq box27873_0_gram34_right_eq box27873_0_gram35_checked box27873_0_gram36_checked

def box27873_0_gram18 : Tree 12 := .split 2 0x70944031 1 7 (-78537706813812) box27873_0_gram19 box27873_0_gram34
private theorem box27873_0_gram18_checked : box27873_0_gram18.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27873_0_gram18_run box27873_0_gram18_left_eq box27873_0_gram18_right_eq box27873_0_gram19_checked box27873_0_gram34_checked

def box27873_0_gram0 : Tree 12 := .split 10 0x2130321021303210213032107094a04121303210 3 4 (126826249570073) box27873_0_gram1 box27873_0_gram18
private theorem box27873_0_gram0_checked : box27873_0_gram0.checkToFrom row27873Orientation.signs (fun _ => false) box27873_0_start = true :=
  Tree.checkToFrom_split_eq box27873_0_gram0_run box27873_0_gram0_left_eq box27873_0_gram0_right_eq box27873_0_gram1_checked box27873_0_gram18_checked

def box27873_0 : CoherenceTree 12 := .box box27873_0_gram0

theorem box27873_0_checked : box27873_0.withAngles row27873Pattern row27873Orientation.signs row27873Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27873Pattern) (s := row27873Orientation.signs) (cuts := row27873Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27873_0_gram0)
    box27873_0_start_eq box27873_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
