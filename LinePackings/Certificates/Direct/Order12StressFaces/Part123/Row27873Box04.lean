module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27873 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27873_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27873Pattern row27873Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27873_4_start : Option (Grid 12) := box27873_4_startRows.map Grid.ofRows
private theorem box27873_4_start_eq : (some (angleStart row27873Pattern row27873Cuts (205265626766245, 205635062673177))) = box27873_4_start := by decide +kernel

private def box27873_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_start.bind (run row27873Orientation.signs 20 0x2130321054b1435121303210b18484b154b121303210b18484b121303210b1857094a04121303210))).map Grid.toRows)
private def box27873_4_gram0_run0 : Option (Grid 12) := box27873_4_gram0_run0Rows.map Grid.ofRows
private theorem box27873_4_gram0_run0_eq : (box27873_4_start.bind (run row27873Orientation.signs 20 0x2130321054b1435121303210b18484b154b121303210b18484b121303210b1857094a04121303210)) = box27873_4_gram0_run0 := by decide +kernel

private theorem box27873_4_gram0_run : box27873_4_start.bind (run row27873Orientation.signs 20 0x2130321054b1435121303210b18484b154b121303210b18484b121303210b1857094a04121303210) = box27873_4_gram0_run0 :=
  box27873_4_gram0_run0_eq

private def box27873_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram0_run0 0 0 3 4 (131097299424587) false).map Grid.toRows)
private def box27873_4_gram0_left : Option (Grid 12) := box27873_4_gram0_leftRows.map Grid.ofRows
private theorem box27873_4_gram0_left_eq : splitChild? row27873Orientation.signs box27873_4_gram0_run0 0 0 3 4 (131097299424587) false = box27873_4_gram0_left := by decide +kernel

private def box27873_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram0_run0 0 0 3 4 (131097299424587) true).map Grid.toRows)
private def box27873_4_gram0_right : Option (Grid 12) := box27873_4_gram0_rightRows.map Grid.ofRows
private theorem box27873_4_gram0_right_eq : splitChild? row27873Orientation.signs box27873_4_gram0_run0 0 0 3 4 (131097299424587) true = box27873_4_gram0_right := by decide +kernel

private def box27873_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram0_left.bind (run row27873Orientation.signs 4 0x7594504353415431))).map Grid.toRows)
private def box27873_4_gram1_run0 : Option (Grid 12) := box27873_4_gram1_run0Rows.map Grid.ofRows
private theorem box27873_4_gram1_run0_eq : (box27873_4_gram0_left.bind (run row27873Orientation.signs 4 0x7594504353415431)) = box27873_4_gram1_run0 := by decide +kernel

private theorem box27873_4_gram1_run : box27873_4_gram0_left.bind (run row27873Orientation.signs 4 0x7594504353415431) = box27873_4_gram1_run0 :=
  box27873_4_gram1_run0_eq

private def box27873_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram1_run0 0 0 1 7 (-79537183583000) false).map Grid.toRows)
private def box27873_4_gram1_left : Option (Grid 12) := box27873_4_gram1_leftRows.map Grid.ofRows
private theorem box27873_4_gram1_left_eq : splitChild? row27873Orientation.signs box27873_4_gram1_run0 0 0 1 7 (-79537183583000) false = box27873_4_gram1_left := by decide +kernel

private def box27873_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram1_run0 0 0 1 7 (-79537183583000) true).map Grid.toRows)
private def box27873_4_gram1_right : Option (Grid 12) := box27873_4_gram1_rightRows.map Grid.ofRows
private theorem box27873_4_gram1_right_eq : splitChild? row27873Orientation.signs box27873_4_gram1_run0 0 0 1 7 (-79537183583000) true = box27873_4_gram1_right := by decide +kernel

private theorem box27873_4_gram2_run : box27873_4_gram1_left.bind (run row27873Orientation.signs 0 0x0) = box27873_4_gram1_left :=
  run_from_zero row27873Orientation.signs 0 box27873_4_gram1_left

private def box27873_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram1_left 0 0 3 4 (93828417800292) false).map Grid.toRows)
private def box27873_4_gram2_left : Option (Grid 12) := box27873_4_gram2_leftRows.map Grid.ofRows
private theorem box27873_4_gram2_left_eq : splitChild? row27873Orientation.signs box27873_4_gram1_left 0 0 3 4 (93828417800292) false = box27873_4_gram2_left := by decide +kernel

private def box27873_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram1_left 0 0 3 4 (93828417800292) true).map Grid.toRows)
private def box27873_4_gram2_right : Option (Grid 12) := box27873_4_gram2_rightRows.map Grid.ofRows
private theorem box27873_4_gram2_right_eq : splitChild? row27873Orientation.signs box27873_4_gram1_left 0 0 3 4 (93828417800292) true = box27873_4_gram2_right := by decide +kernel

private def box27873_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram2_left.bind (run row27873Orientation.signs 27 0xa0626052a03152a6a194a2539153a54354b15210b4a952a6a394b193a253ba43a543914350314395b394a39452747541b34153415431))).map Grid.toRows)
private def box27873_4_gram3_run0 : Option (Grid 12) := box27873_4_gram3_run0Rows.map Grid.ofRows
private theorem box27873_4_gram3_run0_eq : (box27873_4_gram2_left.bind (run row27873Orientation.signs 27 0xa0626052a03152a6a194a2539153a54354b15210b4a952a6a394b193a253ba43a543914350314395b394a39452747541b34153415431)) = box27873_4_gram3_run0 := by decide +kernel

private theorem box27873_4_gram3_run : box27873_4_gram2_left.bind (run row27873Orientation.signs 27 0xa0626052a03152a6a194a2539153a54354b15210b4a952a6a394b193a253ba43a543914350314395b394a39452747541b34153415431) = box27873_4_gram3_run0 :=
  box27873_4_gram3_run0_eq

def box27873_4_gram3 : Tree 12 := .close 27 0xa0626052a03152a6a194a2539153a54354b15210b4a952a6a394b193a253ba43a543914350314395b394a39452747541b34153415431
private theorem box27873_4_gram3_checked : box27873_4_gram3.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box27873_4_gram3_run (by decide +kernel)

private theorem box27873_4_gram4_run : box27873_4_gram2_right.bind (run row27873Orientation.signs 0 0x0) = box27873_4_gram2_right :=
  run_from_zero row27873Orientation.signs 0 box27873_4_gram2_right

private def box27873_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram2_right 0 0 1 7 (-108056787504263) false).map Grid.toRows)
private def box27873_4_gram4_left : Option (Grid 12) := box27873_4_gram4_leftRows.map Grid.ofRows
private theorem box27873_4_gram4_left_eq : splitChild? row27873Orientation.signs box27873_4_gram2_right 0 0 1 7 (-108056787504263) false = box27873_4_gram4_left := by decide +kernel

private def box27873_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram2_right 0 0 1 7 (-108056787504263) true).map Grid.toRows)
private def box27873_4_gram4_right : Option (Grid 12) := box27873_4_gram4_rightRows.map Grid.ofRows
private theorem box27873_4_gram4_right_eq : splitChild? row27873Orientation.signs box27873_4_gram2_right 0 0 1 7 (-108056787504263) true = box27873_4_gram4_right := by decide +kernel

private def box27873_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram4_left.bind (run row27873Orientation.signs 5 0xb7847184847171848174))).map Grid.toRows)
private def box27873_4_gram5_run0 : Option (Grid 12) := box27873_4_gram5_run0Rows.map Grid.ofRows
private theorem box27873_4_gram5_run0_eq : (box27873_4_gram4_left.bind (run row27873Orientation.signs 5 0xb7847184847171848174)) = box27873_4_gram5_run0 := by decide +kernel

private theorem box27873_4_gram5_run : box27873_4_gram4_left.bind (run row27873Orientation.signs 5 0xb7847184847171848174) = box27873_4_gram5_run0 :=
  box27873_4_gram5_run0_eq

private def box27873_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram5_run0 0 0 3 4 (112462858612439) false).map Grid.toRows)
private def box27873_4_gram5_left : Option (Grid 12) := box27873_4_gram5_leftRows.map Grid.ofRows
private theorem box27873_4_gram5_left_eq : splitChild? row27873Orientation.signs box27873_4_gram5_run0 0 0 3 4 (112462858612439) false = box27873_4_gram5_left := by decide +kernel

private def box27873_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram5_run0 0 0 3 4 (112462858612439) true).map Grid.toRows)
private def box27873_4_gram5_right : Option (Grid 12) := box27873_4_gram5_rightRows.map Grid.ofRows
private theorem box27873_4_gram5_right_eq : splitChild? row27873Orientation.signs box27873_4_gram5_run0 0 0 3 4 (112462858612439) true = box27873_4_gram5_right := by decide +kernel

private def box27873_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram5_left.bind (run row27873Orientation.signs 19 0xa062a231a03121303210609776b5a394a194b654217391439043327175417341704154314031))).map Grid.toRows)
private def box27873_4_gram6_run0 : Option (Grid 12) := box27873_4_gram6_run0Rows.map Grid.ofRows
private theorem box27873_4_gram6_run0_eq : (box27873_4_gram5_left.bind (run row27873Orientation.signs 19 0xa062a231a03121303210609776b5a394a194b654217391439043327175417341704154314031)) = box27873_4_gram6_run0 := by decide +kernel

private theorem box27873_4_gram6_run : box27873_4_gram5_left.bind (run row27873Orientation.signs 19 0xa062a231a03121303210609776b5a394a194b654217391439043327175417341704154314031) = box27873_4_gram6_run0 :=
  box27873_4_gram6_run0_eq

def box27873_4_gram6 : Tree 12 := .close 19 0xa062a231a03121303210609776b5a394a194b654217391439043327175417341704154314031
private theorem box27873_4_gram6_checked : box27873_4_gram6.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box27873_4_gram6_run (by decide +kernel)

private def box27873_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram5_right.bind (run row27873Orientation.signs 12 0xa06260a1a231a03121303210a394a1942173914332717341))).map Grid.toRows)
private def box27873_4_gram7_run0 : Option (Grid 12) := box27873_4_gram7_run0Rows.map Grid.ofRows
private theorem box27873_4_gram7_run0_eq : (box27873_4_gram5_right.bind (run row27873Orientation.signs 12 0xa06260a1a231a03121303210a394a1942173914332717341)) = box27873_4_gram7_run0 := by decide +kernel

private theorem box27873_4_gram7_run : box27873_4_gram5_right.bind (run row27873Orientation.signs 12 0xa06260a1a231a03121303210a394a1942173914332717341) = box27873_4_gram7_run0 :=
  box27873_4_gram7_run0_eq

def box27873_4_gram7 : Tree 12 := .close 12 0xa06260a1a231a03121303210a394a1942173914332717341
private theorem box27873_4_gram7_checked : box27873_4_gram7.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box27873_4_gram7_run (by decide +kernel)

def box27873_4_gram5 : Tree 12 := .split 5 0xb7847184847171848174 3 4 (112462858612439) box27873_4_gram6 box27873_4_gram7
private theorem box27873_4_gram5_checked : box27873_4_gram5.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box27873_4_gram5_run box27873_4_gram5_left_eq box27873_4_gram5_right_eq box27873_4_gram6_checked box27873_4_gram7_checked

private theorem box27873_4_gram8_run : box27873_4_gram4_right.bind (run row27873Orientation.signs 0 0x0) = box27873_4_gram4_right :=
  run_from_zero row27873Orientation.signs 0 box27873_4_gram4_right

private def box27873_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram4_right 0 0 3 4 (112462858612439) false).map Grid.toRows)
private def box27873_4_gram8_left : Option (Grid 12) := box27873_4_gram8_leftRows.map Grid.ofRows
private theorem box27873_4_gram8_left_eq : splitChild? row27873Orientation.signs box27873_4_gram4_right 0 0 3 4 (112462858612439) false = box27873_4_gram8_left := by decide +kernel

private def box27873_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram4_right 0 0 3 4 (112462858612439) true).map Grid.toRows)
private def box27873_4_gram8_right : Option (Grid 12) := box27873_4_gram8_rightRows.map Grid.ofRows
private theorem box27873_4_gram8_right_eq : splitChild? row27873Orientation.signs box27873_4_gram4_right 0 0 3 4 (112462858612439) true = box27873_4_gram8_right := by decide +kernel

private def box27873_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram8_left.bind (run row27873Orientation.signs 17 0xa062605252a052a6a25352a6a543a06260a1a531a231a0315031a394a19491435341))).map Grid.toRows)
private def box27873_4_gram9_run0 : Option (Grid 12) := box27873_4_gram9_run0Rows.map Grid.ofRows
private theorem box27873_4_gram9_run0_eq : (box27873_4_gram8_left.bind (run row27873Orientation.signs 17 0xa062605252a052a6a25352a6a543a06260a1a531a231a0315031a394a19491435341)) = box27873_4_gram9_run0 := by decide +kernel

private theorem box27873_4_gram9_run : box27873_4_gram8_left.bind (run row27873Orientation.signs 17 0xa062605252a052a6a25352a6a543a06260a1a531a231a0315031a394a19491435341) = box27873_4_gram9_run0 :=
  box27873_4_gram9_run0_eq

def box27873_4_gram9 : Tree 12 := .close 17 0xa062605252a052a6a25352a6a543a06260a1a531a231a0315031a394a19491435341
private theorem box27873_4_gram9_checked : box27873_4_gram9.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box27873_4_gram9_run (by decide +kernel)

private def box27873_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram8_right.bind (run row27873Orientation.signs 7 0x60a1a231a031a394a19491434031))).map Grid.toRows)
private def box27873_4_gram10_run0 : Option (Grid 12) := box27873_4_gram10_run0Rows.map Grid.ofRows
private theorem box27873_4_gram10_run0_eq : (box27873_4_gram8_right.bind (run row27873Orientation.signs 7 0x60a1a231a031a394a19491434031)) = box27873_4_gram10_run0 := by decide +kernel

private theorem box27873_4_gram10_run : box27873_4_gram8_right.bind (run row27873Orientation.signs 7 0x60a1a231a031a394a19491434031) = box27873_4_gram10_run0 :=
  box27873_4_gram10_run0_eq

private def box27873_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram10_run0 0 0 1 7 (-93796985543632) false).map Grid.toRows)
private def box27873_4_gram10_left : Option (Grid 12) := box27873_4_gram10_leftRows.map Grid.ofRows
private theorem box27873_4_gram10_left_eq : splitChild? row27873Orientation.signs box27873_4_gram10_run0 0 0 1 7 (-93796985543632) false = box27873_4_gram10_left := by decide +kernel

private def box27873_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram10_run0 0 0 1 7 (-93796985543632) true).map Grid.toRows)
private def box27873_4_gram10_right : Option (Grid 12) := box27873_4_gram10_rightRows.map Grid.ofRows
private theorem box27873_4_gram10_right_eq : splitChild? row27873Orientation.signs box27873_4_gram10_run0 0 0 1 7 (-93796985543632) true = box27873_4_gram10_right := by decide +kernel

private def box27873_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram10_left.bind (run row27873Orientation.signs 7 0xa062a23121303210217332717341))).map Grid.toRows)
private def box27873_4_gram11_run0 : Option (Grid 12) := box27873_4_gram11_run0Rows.map Grid.ofRows
private theorem box27873_4_gram11_run0_eq : (box27873_4_gram10_left.bind (run row27873Orientation.signs 7 0xa062a23121303210217332717341)) = box27873_4_gram11_run0 := by decide +kernel

private theorem box27873_4_gram11_run : box27873_4_gram10_left.bind (run row27873Orientation.signs 7 0xa062a23121303210217332717341) = box27873_4_gram11_run0 :=
  box27873_4_gram11_run0_eq

def box27873_4_gram11 : Tree 12 := .close 7 0xa062a23121303210217332717341
private theorem box27873_4_gram11_checked : box27873_4_gram11.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box27873_4_gram11_run (by decide +kernel)

private def box27873_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram10_right.bind (run row27873Orientation.signs 10 0xa0727091a741a130913090a4a0727091a7417041))).map Grid.toRows)
private def box27873_4_gram12_run0 : Option (Grid 12) := box27873_4_gram12_run0Rows.map Grid.ofRows
private theorem box27873_4_gram12_run0_eq : (box27873_4_gram10_right.bind (run row27873Orientation.signs 10 0xa0727091a741a130913090a4a0727091a7417041)) = box27873_4_gram12_run0 := by decide +kernel

private theorem box27873_4_gram12_run : box27873_4_gram10_right.bind (run row27873Orientation.signs 10 0xa0727091a741a130913090a4a0727091a7417041) = box27873_4_gram12_run0 :=
  box27873_4_gram12_run0_eq

def box27873_4_gram12 : Tree 12 := .close 10 0xa0727091a741a130913090a4a0727091a7417041
private theorem box27873_4_gram12_checked : box27873_4_gram12.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box27873_4_gram12_run (by decide +kernel)

def box27873_4_gram10 : Tree 12 := .split 7 0x60a1a231a031a394a19491434031 1 7 (-93796985543632) box27873_4_gram11 box27873_4_gram12
private theorem box27873_4_gram10_checked : box27873_4_gram10.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box27873_4_gram10_run box27873_4_gram10_left_eq box27873_4_gram10_right_eq box27873_4_gram11_checked box27873_4_gram12_checked

def box27873_4_gram8 : Tree 12 := .split 0 0x0 3 4 (112462858612439) box27873_4_gram9 box27873_4_gram10
private theorem box27873_4_gram8_checked : box27873_4_gram8.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box27873_4_gram8_run box27873_4_gram8_left_eq box27873_4_gram8_right_eq box27873_4_gram9_checked box27873_4_gram10_checked

def box27873_4_gram4 : Tree 12 := .split 0 0x0 1 7 (-108056787504263) box27873_4_gram5 box27873_4_gram8
private theorem box27873_4_gram4_checked : box27873_4_gram4.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box27873_4_gram4_run box27873_4_gram4_left_eq box27873_4_gram4_right_eq box27873_4_gram5_checked box27873_4_gram8_checked

def box27873_4_gram2 : Tree 12 := .split 0 0x0 3 4 (93828417800292) box27873_4_gram3 box27873_4_gram4
private theorem box27873_4_gram2_checked : box27873_4_gram2.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27873_4_gram2_run box27873_4_gram2_left_eq box27873_4_gram2_right_eq box27873_4_gram3_checked box27873_4_gram4_checked

private theorem box27873_4_gram13_run : box27873_4_gram1_right.bind (run row27873Orientation.signs 0 0x0) = box27873_4_gram1_right :=
  run_from_zero row27873Orientation.signs 0 box27873_4_gram1_right

private def box27873_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram1_right 0 0 3 4 (93828417800292) false).map Grid.toRows)
private def box27873_4_gram13_left : Option (Grid 12) := box27873_4_gram13_leftRows.map Grid.ofRows
private theorem box27873_4_gram13_left_eq : splitChild? row27873Orientation.signs box27873_4_gram1_right 0 0 3 4 (93828417800292) false = box27873_4_gram13_left := by decide +kernel

private def box27873_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram1_right 0 0 3 4 (93828417800292) true).map Grid.toRows)
private def box27873_4_gram13_right : Option (Grid 12) := box27873_4_gram13_rightRows.map Grid.ofRows
private theorem box27873_4_gram13_right_eq : splitChild? row27873Orientation.signs box27873_4_gram1_right 0 0 3 4 (93828417800292) true = box27873_4_gram13_right := by decide +kernel

private def box27873_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram13_left.bind (run row27873Orientation.signs 32 0x40a990a4a062a2314031215052a6439560b4a194b654a2539153a543b04354b160a1b051b34153415210b4a952a664b5a394a094b193ba43a543914354b1a231503140314395b394a394b194a19491539143b34153415431))).map Grid.toRows)
private def box27873_4_gram14_run0 : Option (Grid 12) := box27873_4_gram14_run0Rows.map Grid.ofRows
private theorem box27873_4_gram14_run0_eq : (box27873_4_gram13_left.bind (run row27873Orientation.signs 32 0x40a990a4a062a2314031215052a6439560b4a194b654a2539153a543b04354b160a1b051b34153415210b4a952a664b5a394a094b193ba43a543914354b1a231503140314395b394a394b194a19491539143b34153415431)) = box27873_4_gram14_run0 := by decide +kernel

private def box27873_4_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram14_run0.bind (run row27873Orientation.signs 12 0x40a990a4a062a2314031215052a6439560b4a194b654a253))).map Grid.toRows)
private def box27873_4_gram14_run32 : Option (Grid 12) := box27873_4_gram14_run32Rows.map Grid.ofRows
private theorem box27873_4_gram14_run32_eq : (box27873_4_gram14_run0.bind (run row27873Orientation.signs 12 0x40a990a4a062a2314031215052a6439560b4a194b654a253)) = box27873_4_gram14_run32 := by decide +kernel

private theorem box27873_4_gram14_run : box27873_4_gram13_left.bind (run row27873Orientation.signs 44 0x40a990a4a062a2314031215052a6439560b4a194b654a2539153a543b04354b160a1b051b34153415210b4a952a664b5a394a094b193ba43a543914354b1a231503140314395b394a394b194a19491539143b34153415431) = box27873_4_gram14_run32 :=
  run_from_eq row27873Orientation.signs 32 12 0x40a990a4a062a2314031215052a6439560b4a194b654a2539153a543b04354b160a1b051b34153415210b4a952a664b5a394a094b193ba43a543914354b1a231503140314395b394a394b194a19491539143b34153415431 box27873_4_gram14_run0_eq (box27873_4_gram14_run32_eq)

def box27873_4_gram14 : Tree 12 := .close 44 0x40a990a4a062a2314031215052a6439560b4a194b654a2539153a543b04354b160a1b051b34153415210b4a952a664b5a394a094b193ba43a543914354b1a231503140314395b394a394b194a19491539143b34153415431
private theorem box27873_4_gram14_checked : box27873_4_gram14.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box27873_4_gram14_run (by decide +kernel)

private def box27873_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram13_right.bind (run row27873Orientation.signs 5 0xa231a394a19491434031))).map Grid.toRows)
private def box27873_4_gram15_run0 : Option (Grid 12) := box27873_4_gram15_run0Rows.map Grid.ofRows
private theorem box27873_4_gram15_run0_eq : (box27873_4_gram13_right.bind (run row27873Orientation.signs 5 0xa231a394a19491434031)) = box27873_4_gram15_run0 := by decide +kernel

private theorem box27873_4_gram15_run : box27873_4_gram13_right.bind (run row27873Orientation.signs 5 0xa231a394a19491434031) = box27873_4_gram15_run0 :=
  box27873_4_gram15_run0_eq

private def box27873_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram15_run0 0 0 1 7 (-51017579661737) false).map Grid.toRows)
private def box27873_4_gram15_left : Option (Grid 12) := box27873_4_gram15_leftRows.map Grid.ofRows
private theorem box27873_4_gram15_left_eq : splitChild? row27873Orientation.signs box27873_4_gram15_run0 0 0 1 7 (-51017579661737) false = box27873_4_gram15_left := by decide +kernel

private def box27873_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram15_run0 0 0 1 7 (-51017579661737) true).map Grid.toRows)
private def box27873_4_gram15_right : Option (Grid 12) := box27873_4_gram15_rightRows.map Grid.ofRows
private theorem box27873_4_gram15_right_eq : splitChild? row27873Orientation.signs box27873_4_gram15_run0 0 0 1 7 (-51017579661737) true = box27873_4_gram15_right := by decide +kernel

private theorem box27873_4_gram16_run : box27873_4_gram15_left.bind (run row27873Orientation.signs 0 0x0) = box27873_4_gram15_left :=
  run_from_zero row27873Orientation.signs 0 box27873_4_gram15_left

private def box27873_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram15_left 0 0 3 4 (112462858612439) false).map Grid.toRows)
private def box27873_4_gram16_left : Option (Grid 12) := box27873_4_gram16_leftRows.map Grid.ofRows
private theorem box27873_4_gram16_left_eq : splitChild? row27873Orientation.signs box27873_4_gram15_left 0 0 3 4 (112462858612439) false = box27873_4_gram16_left := by decide +kernel

private def box27873_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram15_left 0 0 3 4 (112462858612439) true).map Grid.toRows)
private def box27873_4_gram16_right : Option (Grid 12) := box27873_4_gram16_rightRows.map Grid.ofRows
private theorem box27873_4_gram16_right_eq : splitChild? row27873Orientation.signs box27873_4_gram15_left 0 0 3 4 (112462858612439) true = box27873_4_gram16_right := by decide +kernel

private def box27873_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram16_left.bind (run row27873Orientation.signs 21 0xa062605252a052a6a253a543a07252a6a741a531a231a394a194a094a543914390435043534170414031))).map Grid.toRows)
private def box27873_4_gram17_run0 : Option (Grid 12) := box27873_4_gram17_run0Rows.map Grid.ofRows
private theorem box27873_4_gram17_run0_eq : (box27873_4_gram16_left.bind (run row27873Orientation.signs 21 0xa062605252a052a6a253a543a07252a6a741a531a231a394a194a094a543914390435043534170414031)) = box27873_4_gram17_run0 := by decide +kernel

private theorem box27873_4_gram17_run : box27873_4_gram16_left.bind (run row27873Orientation.signs 21 0xa062605252a052a6a253a543a07252a6a741a531a231a394a194a094a543914390435043534170414031) = box27873_4_gram17_run0 :=
  box27873_4_gram17_run0_eq

def box27873_4_gram17 : Tree 12 := .close 21 0xa062605252a052a6a253a543a07252a6a741a531a231a394a194a094a543914390435043534170414031
private theorem box27873_4_gram17_checked : box27873_4_gram17.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box27873_4_gram17_run (by decide +kernel)

private def box27873_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram16_right.bind (run row27873Orientation.signs 10 0xa0727091a741a231a031a394a194709491439043))).map Grid.toRows)
private def box27873_4_gram18_run0 : Option (Grid 12) := box27873_4_gram18_run0Rows.map Grid.ofRows
private theorem box27873_4_gram18_run0_eq : (box27873_4_gram16_right.bind (run row27873Orientation.signs 10 0xa0727091a741a231a031a394a194709491439043)) = box27873_4_gram18_run0 := by decide +kernel

private theorem box27873_4_gram18_run : box27873_4_gram16_right.bind (run row27873Orientation.signs 10 0xa0727091a741a231a031a394a194709491439043) = box27873_4_gram18_run0 :=
  box27873_4_gram18_run0_eq

def box27873_4_gram18 : Tree 12 := .close 10 0xa0727091a741a231a031a394a194709491439043
private theorem box27873_4_gram18_checked : box27873_4_gram18.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box27873_4_gram18_run (by decide +kernel)

def box27873_4_gram16 : Tree 12 := .split 0 0x0 3 4 (112462858612439) box27873_4_gram17 box27873_4_gram18
private theorem box27873_4_gram16_checked : box27873_4_gram16.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box27873_4_gram16_run box27873_4_gram16_left_eq box27873_4_gram16_right_eq box27873_4_gram17_checked box27873_4_gram18_checked

private def box27873_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram15_right.bind (run row27873Orientation.signs 8 0x9430431040a990a4a0727051a7417541))).map Grid.toRows)
private def box27873_4_gram19_run0 : Option (Grid 12) := box27873_4_gram19_run0Rows.map Grid.ofRows
private theorem box27873_4_gram19_run0_eq : (box27873_4_gram15_right.bind (run row27873Orientation.signs 8 0x9430431040a990a4a0727051a7417541)) = box27873_4_gram19_run0 := by decide +kernel

private theorem box27873_4_gram19_run : box27873_4_gram15_right.bind (run row27873Orientation.signs 8 0x9430431040a990a4a0727051a7417541) = box27873_4_gram19_run0 :=
  box27873_4_gram19_run0_eq

def box27873_4_gram19 : Tree 12 := .close 8 0x9430431040a990a4a0727051a7417541
private theorem box27873_4_gram19_checked : box27873_4_gram19.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box27873_4_gram19_run (by decide +kernel)

def box27873_4_gram15 : Tree 12 := .split 5 0xa231a394a19491434031 1 7 (-51017579661737) box27873_4_gram16 box27873_4_gram19
private theorem box27873_4_gram15_checked : box27873_4_gram15.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box27873_4_gram15_run box27873_4_gram15_left_eq box27873_4_gram15_right_eq box27873_4_gram16_checked box27873_4_gram19_checked

def box27873_4_gram13 : Tree 12 := .split 0 0x0 3 4 (93828417800292) box27873_4_gram14 box27873_4_gram15
private theorem box27873_4_gram13_checked : box27873_4_gram13.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27873_4_gram13_run box27873_4_gram13_left_eq box27873_4_gram13_right_eq box27873_4_gram14_checked box27873_4_gram15_checked

def box27873_4_gram1 : Tree 12 := .split 4 0x7594504353415431 1 7 (-79537183583000) box27873_4_gram2 box27873_4_gram13
private theorem box27873_4_gram1_checked : box27873_4_gram1.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27873_4_gram1_run box27873_4_gram1_left_eq box27873_4_gram1_right_eq box27873_4_gram2_checked box27873_4_gram13_checked

private theorem box27873_4_gram20_run : box27873_4_gram0_right.bind (run row27873Orientation.signs 0 0x0) = box27873_4_gram0_right :=
  run_from_zero row27873Orientation.signs 0 box27873_4_gram0_right

private def box27873_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram0_right 0 0 1 7 (-79537183583000) false).map Grid.toRows)
private def box27873_4_gram20_left : Option (Grid 12) := box27873_4_gram20_leftRows.map Grid.ofRows
private theorem box27873_4_gram20_left_eq : splitChild? row27873Orientation.signs box27873_4_gram0_right 0 0 1 7 (-79537183583000) false = box27873_4_gram20_left := by decide +kernel

private def box27873_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram0_right 0 0 1 7 (-79537183583000) true).map Grid.toRows)
private def box27873_4_gram20_right : Option (Grid 12) := box27873_4_gram20_rightRows.map Grid.ofRows
private theorem box27873_4_gram20_right_eq : splitChild? row27873Orientation.signs box27873_4_gram0_right 0 0 1 7 (-79537183583000) true = box27873_4_gram20_right := by decide +kernel

private theorem box27873_4_gram21_run : box27873_4_gram20_left.bind (run row27873Orientation.signs 0 0x0) = box27873_4_gram20_left :=
  run_from_zero row27873Orientation.signs 0 box27873_4_gram20_left

private def box27873_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram20_left 0 0 3 4 (168366181048882) false).map Grid.toRows)
private def box27873_4_gram21_left : Option (Grid 12) := box27873_4_gram21_leftRows.map Grid.ofRows
private theorem box27873_4_gram21_left_eq : splitChild? row27873Orientation.signs box27873_4_gram20_left 0 0 3 4 (168366181048882) false = box27873_4_gram21_left := by decide +kernel

private def box27873_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram20_left 0 0 3 4 (168366181048882) true).map Grid.toRows)
private def box27873_4_gram21_right : Option (Grid 12) := box27873_4_gram21_rightRows.map Grid.ofRows
private theorem box27873_4_gram21_right_eq : splitChild? row27873Orientation.signs box27873_4_gram20_left 0 0 3 4 (168366181048882) true = box27873_4_gram21_right := by decide +kernel

private def box27873_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram21_left.bind (run row27873Orientation.signs 1 0xa394))).map Grid.toRows)
private def box27873_4_gram22_run0 : Option (Grid 12) := box27873_4_gram22_run0Rows.map Grid.ofRows
private theorem box27873_4_gram22_run0_eq : (box27873_4_gram21_left.bind (run row27873Orientation.signs 1 0xa394)) = box27873_4_gram22_run0 := by decide +kernel

private theorem box27873_4_gram22_run : box27873_4_gram21_left.bind (run row27873Orientation.signs 1 0xa394) = box27873_4_gram22_run0 :=
  box27873_4_gram22_run0_eq

private def box27873_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram22_run0 0 0 1 7 (-108056787504263) false).map Grid.toRows)
private def box27873_4_gram22_left : Option (Grid 12) := box27873_4_gram22_leftRows.map Grid.ofRows
private theorem box27873_4_gram22_left_eq : splitChild? row27873Orientation.signs box27873_4_gram22_run0 0 0 1 7 (-108056787504263) false = box27873_4_gram22_left := by decide +kernel

private def box27873_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram22_run0 0 0 1 7 (-108056787504263) true).map Grid.toRows)
private def box27873_4_gram22_right : Option (Grid 12) := box27873_4_gram22_rightRows.map Grid.ofRows
private theorem box27873_4_gram22_right_eq : splitChild? row27873Orientation.signs box27873_4_gram22_run0 0 0 1 7 (-108056787504263) true = box27873_4_gram22_right := by decide +kernel

private def box27873_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram22_left.bind (run row27873Orientation.signs 9 0xa23132102187718484717184847171848174))).map Grid.toRows)
private def box27873_4_gram23_run0 : Option (Grid 12) := box27873_4_gram23_run0Rows.map Grid.ofRows
private theorem box27873_4_gram23_run0_eq : (box27873_4_gram22_left.bind (run row27873Orientation.signs 9 0xa23132102187718484717184847171848174)) = box27873_4_gram23_run0 := by decide +kernel

private theorem box27873_4_gram23_run : box27873_4_gram22_left.bind (run row27873Orientation.signs 9 0xa23132102187718484717184847171848174) = box27873_4_gram23_run0 :=
  box27873_4_gram23_run0_eq

private def box27873_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram23_run0 0 0 3 4 (149731740236734) false).map Grid.toRows)
private def box27873_4_gram23_left : Option (Grid 12) := box27873_4_gram23_leftRows.map Grid.ofRows
private theorem box27873_4_gram23_left_eq : splitChild? row27873Orientation.signs box27873_4_gram23_run0 0 0 3 4 (149731740236734) false = box27873_4_gram23_left := by decide +kernel

private def box27873_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram23_run0 0 0 3 4 (149731740236734) true).map Grid.toRows)
private def box27873_4_gram23_right : Option (Grid 12) := box27873_4_gram23_rightRows.map Grid.ofRows
private theorem box27873_4_gram23_right_eq : splitChild? row27873Orientation.signs box27873_4_gram23_run0 0 0 3 4 (149731740236734) true = box27873_4_gram23_right := by decide +kernel

private def box27873_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram23_left.bind (run row27873Orientation.signs 29 0x40a990a44093a06260a1a231a0319031403143a0a3409130321090a4a1942173a06260a1a23191403210a394a194a09421739143904373414031))).map Grid.toRows)
private def box27873_4_gram24_run0 : Option (Grid 12) := box27873_4_gram24_run0Rows.map Grid.ofRows
private theorem box27873_4_gram24_run0_eq : (box27873_4_gram23_left.bind (run row27873Orientation.signs 29 0x40a990a44093a06260a1a231a0319031403143a0a3409130321090a4a1942173a06260a1a23191403210a394a194a09421739143904373414031)) = box27873_4_gram24_run0 := by decide +kernel

private theorem box27873_4_gram24_run : box27873_4_gram23_left.bind (run row27873Orientation.signs 29 0x40a990a44093a06260a1a231a0319031403143a0a3409130321090a4a1942173a06260a1a23191403210a394a194a09421739143904373414031) = box27873_4_gram24_run0 :=
  box27873_4_gram24_run0_eq

def box27873_4_gram24 : Tree 12 := .close 29 0x40a990a44093a06260a1a231a0319031403143a0a3409130321090a4a1942173a06260a1a23191403210a394a194a09421739143904373414031
private theorem box27873_4_gram24_checked : box27873_4_gram24.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box27873_4_gram24_run (by decide +kernel)

private def box27873_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram23_right.bind (run row27873Orientation.signs 12 0xa031a194a273a79191403210a39421739143904373414031))).map Grid.toRows)
private def box27873_4_gram25_run0 : Option (Grid 12) := box27873_4_gram25_run0Rows.map Grid.ofRows
private theorem box27873_4_gram25_run0_eq : (box27873_4_gram23_right.bind (run row27873Orientation.signs 12 0xa031a194a273a79191403210a39421739143904373414031)) = box27873_4_gram25_run0 := by decide +kernel

private theorem box27873_4_gram25_run : box27873_4_gram23_right.bind (run row27873Orientation.signs 12 0xa031a194a273a79191403210a39421739143904373414031) = box27873_4_gram25_run0 :=
  box27873_4_gram25_run0_eq

private def box27873_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram25_run0 0 0 1 7 (-120745996344165) false).map Grid.toRows)
private def box27873_4_gram25_left : Option (Grid 12) := box27873_4_gram25_leftRows.map Grid.ofRows
private theorem box27873_4_gram25_left_eq : splitChild? row27873Orientation.signs box27873_4_gram25_run0 0 0 1 7 (-120745996344165) false = box27873_4_gram25_left := by decide +kernel

private def box27873_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram25_run0 0 0 1 7 (-120745996344165) true).map Grid.toRows)
private def box27873_4_gram25_right : Option (Grid 12) := box27873_4_gram25_rightRows.map Grid.ofRows
private theorem box27873_4_gram25_right_eq : splitChild? row27873Orientation.signs box27873_4_gram25_run0 0 0 1 7 (-120745996344165) true = box27873_4_gram25_right := by decide +kernel

private def box27873_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram25_left.bind (run row27873Orientation.signs 9 0xa062a2316021213032102187817432a13271))).map Grid.toRows)
private def box27873_4_gram26_run0 : Option (Grid 12) := box27873_4_gram26_run0Rows.map Grid.ofRows
private theorem box27873_4_gram26_run0_eq : (box27873_4_gram25_left.bind (run row27873Orientation.signs 9 0xa062a2316021213032102187817432a13271)) = box27873_4_gram26_run0 := by decide +kernel

private theorem box27873_4_gram26_run : box27873_4_gram25_left.bind (run row27873Orientation.signs 9 0xa062a2316021213032102187817432a13271) = box27873_4_gram26_run0 :=
  box27873_4_gram26_run0_eq

def box27873_4_gram26 : Tree 12 := .close 9 0xa062a2316021213032102187817432a13271
private theorem box27873_4_gram26_checked : box27873_4_gram26.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box27873_4_gram26_run (by decide +kernel)

private def box27873_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram25_right.bind (run row27873Orientation.signs 3 0xa072a7917041))).map Grid.toRows)
private def box27873_4_gram27_run0 : Option (Grid 12) := box27873_4_gram27_run0Rows.map Grid.ofRows
private theorem box27873_4_gram27_run0_eq : (box27873_4_gram25_right.bind (run row27873Orientation.signs 3 0xa072a7917041)) = box27873_4_gram27_run0 := by decide +kernel

private theorem box27873_4_gram27_run : box27873_4_gram25_right.bind (run row27873Orientation.signs 3 0xa072a7917041) = box27873_4_gram27_run0 :=
  box27873_4_gram27_run0_eq

def box27873_4_gram27 : Tree 12 := .close 3 0xa072a7917041
private theorem box27873_4_gram27_checked : box27873_4_gram27.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box27873_4_gram27_run (by decide +kernel)

def box27873_4_gram25 : Tree 12 := .split 12 0xa031a194a273a79191403210a39421739143904373414031 1 7 (-120745996344165) box27873_4_gram26 box27873_4_gram27
private theorem box27873_4_gram25_checked : box27873_4_gram25.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram23_right = true :=
  Tree.checkToFrom_split_eq box27873_4_gram25_run box27873_4_gram25_left_eq box27873_4_gram25_right_eq box27873_4_gram26_checked box27873_4_gram27_checked

def box27873_4_gram23 : Tree 12 := .split 9 0xa23132102187718484717184847171848174 3 4 (149731740236734) box27873_4_gram24 box27873_4_gram25
private theorem box27873_4_gram23_checked : box27873_4_gram23.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram22_left = true :=
  Tree.checkToFrom_split_eq box27873_4_gram23_run box27873_4_gram23_left_eq box27873_4_gram23_right_eq box27873_4_gram24_checked box27873_4_gram25_checked

private theorem box27873_4_gram28_run : box27873_4_gram22_right.bind (run row27873Orientation.signs 0 0x0) = box27873_4_gram22_right :=
  run_from_zero row27873Orientation.signs 0 box27873_4_gram22_right

private def box27873_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram22_right 0 0 3 4 (149731740236734) false).map Grid.toRows)
private def box27873_4_gram28_left : Option (Grid 12) := box27873_4_gram28_leftRows.map Grid.ofRows
private theorem box27873_4_gram28_left_eq : splitChild? row27873Orientation.signs box27873_4_gram22_right 0 0 3 4 (149731740236734) false = box27873_4_gram28_left := by decide +kernel

private def box27873_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram22_right 0 0 3 4 (149731740236734) true).map Grid.toRows)
private def box27873_4_gram28_right : Option (Grid 12) := box27873_4_gram28_rightRows.map Grid.ofRows
private theorem box27873_4_gram28_right_eq : splitChild? row27873Orientation.signs box27873_4_gram22_right 0 0 3 4 (149731740236734) true = box27873_4_gram28_right := by decide +kernel

private def box27873_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram28_left.bind (run row27873Orientation.signs 8 0x60a1a231a394a194a094914390434031))).map Grid.toRows)
private def box27873_4_gram29_run0 : Option (Grid 12) := box27873_4_gram29_run0Rows.map Grid.ofRows
private theorem box27873_4_gram29_run0_eq : (box27873_4_gram28_left.bind (run row27873Orientation.signs 8 0x60a1a231a394a194a094914390434031)) = box27873_4_gram29_run0 := by decide +kernel

private theorem box27873_4_gram29_run : box27873_4_gram28_left.bind (run row27873Orientation.signs 8 0x60a1a231a394a194a094914390434031) = box27873_4_gram29_run0 :=
  box27873_4_gram29_run0_eq

private def box27873_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram29_run0 0 0 1 7 (-93796985543632) false).map Grid.toRows)
private def box27873_4_gram29_left : Option (Grid 12) := box27873_4_gram29_leftRows.map Grid.ofRows
private theorem box27873_4_gram29_left_eq : splitChild? row27873Orientation.signs box27873_4_gram29_run0 0 0 1 7 (-93796985543632) false = box27873_4_gram29_left := by decide +kernel

private def box27873_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram29_run0 0 0 1 7 (-93796985543632) true).map Grid.toRows)
private def box27873_4_gram29_right : Option (Grid 12) := box27873_4_gram29_rightRows.map Grid.ofRows
private theorem box27873_4_gram29_right_eq : splitChild? row27873Orientation.signs box27873_4_gram29_run0 0 0 1 7 (-93796985543632) true = box27873_4_gram29_right := by decide +kernel

private def box27873_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram29_left.bind (run row27873Orientation.signs 15 0xa072a7917091913090a4a273a0623210a2732173a23132102173a7417341))).map Grid.toRows)
private def box27873_4_gram30_run0 : Option (Grid 12) := box27873_4_gram30_run0Rows.map Grid.ofRows
private theorem box27873_4_gram30_run0_eq : (box27873_4_gram29_left.bind (run row27873Orientation.signs 15 0xa072a7917091913090a4a273a0623210a2732173a23132102173a7417341)) = box27873_4_gram30_run0 := by decide +kernel

private theorem box27873_4_gram30_run : box27873_4_gram29_left.bind (run row27873Orientation.signs 15 0xa072a7917091913090a4a273a0623210a2732173a23132102173a7417341) = box27873_4_gram30_run0 :=
  box27873_4_gram30_run0_eq

def box27873_4_gram30 : Tree 12 := .close 15 0xa072a7917091913090a4a273a0623210a2732173a23132102173a7417341
private theorem box27873_4_gram30_checked : box27873_4_gram30.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box27873_4_gram30_run (by decide +kernel)

private def box27873_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram29_right.bind (run row27873Orientation.signs 4 0xa0727091a7417041))).map Grid.toRows)
private def box27873_4_gram31_run0 : Option (Grid 12) := box27873_4_gram31_run0Rows.map Grid.ofRows
private theorem box27873_4_gram31_run0_eq : (box27873_4_gram29_right.bind (run row27873Orientation.signs 4 0xa0727091a7417041)) = box27873_4_gram31_run0 := by decide +kernel

private theorem box27873_4_gram31_run : box27873_4_gram29_right.bind (run row27873Orientation.signs 4 0xa0727091a7417041) = box27873_4_gram31_run0 :=
  box27873_4_gram31_run0_eq

def box27873_4_gram31 : Tree 12 := .close 4 0xa0727091a7417041
private theorem box27873_4_gram31_checked : box27873_4_gram31.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box27873_4_gram31_run (by decide +kernel)

def box27873_4_gram29 : Tree 12 := .split 8 0x60a1a231a394a194a094914390434031 1 7 (-93796985543632) box27873_4_gram30 box27873_4_gram31
private theorem box27873_4_gram29_checked : box27873_4_gram29.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram28_left = true :=
  Tree.checkToFrom_split_eq box27873_4_gram29_run box27873_4_gram29_left_eq box27873_4_gram29_right_eq box27873_4_gram30_checked box27873_4_gram31_checked

private def box27873_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram28_right.bind (run row27873Orientation.signs 10 0xa072a7917041a2317031a0949143904373414031))).map Grid.toRows)
private def box27873_4_gram32_run0 : Option (Grid 12) := box27873_4_gram32_run0Rows.map Grid.ofRows
private theorem box27873_4_gram32_run0_eq : (box27873_4_gram28_right.bind (run row27873Orientation.signs 10 0xa072a7917041a2317031a0949143904373414031)) = box27873_4_gram32_run0 := by decide +kernel

private theorem box27873_4_gram32_run : box27873_4_gram28_right.bind (run row27873Orientation.signs 10 0xa072a7917041a2317031a0949143904373414031) = box27873_4_gram32_run0 :=
  box27873_4_gram32_run0_eq

def box27873_4_gram32 : Tree 12 := .close 10 0xa072a7917041a2317031a0949143904373414031
private theorem box27873_4_gram32_checked : box27873_4_gram32.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box27873_4_gram32_run (by decide +kernel)

def box27873_4_gram28 : Tree 12 := .split 0 0x0 3 4 (149731740236734) box27873_4_gram29 box27873_4_gram32
private theorem box27873_4_gram28_checked : box27873_4_gram28.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram22_right = true :=
  Tree.checkToFrom_split_eq box27873_4_gram28_run box27873_4_gram28_left_eq box27873_4_gram28_right_eq box27873_4_gram29_checked box27873_4_gram32_checked

def box27873_4_gram22 : Tree 12 := .split 1 0xa394 1 7 (-108056787504263) box27873_4_gram23 box27873_4_gram28
private theorem box27873_4_gram22_checked : box27873_4_gram22.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box27873_4_gram22_run box27873_4_gram22_left_eq box27873_4_gram22_right_eq box27873_4_gram23_checked box27873_4_gram28_checked

private def box27873_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram21_right.bind (run row27873Orientation.signs 7 0xa7437341a0947184a874a8438431))).map Grid.toRows)
private def box27873_4_gram33_run0 : Option (Grid 12) := box27873_4_gram33_run0Rows.map Grid.ofRows
private theorem box27873_4_gram33_run0_eq : (box27873_4_gram21_right.bind (run row27873Orientation.signs 7 0xa7437341a0947184a874a8438431)) = box27873_4_gram33_run0 := by decide +kernel

private theorem box27873_4_gram33_run : box27873_4_gram21_right.bind (run row27873Orientation.signs 7 0xa7437341a0947184a874a8438431) = box27873_4_gram33_run0 :=
  box27873_4_gram33_run0_eq

private def box27873_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram33_run0 0 0 1 7 (-106221308699386) false).map Grid.toRows)
private def box27873_4_gram33_left : Option (Grid 12) := box27873_4_gram33_leftRows.map Grid.ofRows
private theorem box27873_4_gram33_left_eq : splitChild? row27873Orientation.signs box27873_4_gram33_run0 0 0 1 7 (-106221308699386) false = box27873_4_gram33_left := by decide +kernel

private def box27873_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram33_run0 0 0 1 7 (-106221308699386) true).map Grid.toRows)
private def box27873_4_gram33_right : Option (Grid 12) := box27873_4_gram33_rightRows.map Grid.ofRows
private theorem box27873_4_gram33_right_eq : splitChild? row27873Orientation.signs box27873_4_gram33_run0 0 0 1 7 (-106221308699386) true = box27873_4_gram33_right := by decide +kernel

private def box27873_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram33_left.bind (run row27873Orientation.signs 20 0x913090a491739073a07270417031403197a47184a273a7434381a281734184313210a17481742173))).map Grid.toRows)
private def box27873_4_gram34_run0 : Option (Grid 12) := box27873_4_gram34_run0Rows.map Grid.ofRows
private theorem box27873_4_gram34_run0_eq : (box27873_4_gram33_left.bind (run row27873Orientation.signs 20 0x913090a491739073a07270417031403197a47184a273a7434381a281734184313210a17481742173)) = box27873_4_gram34_run0 := by decide +kernel

private theorem box27873_4_gram34_run : box27873_4_gram33_left.bind (run row27873Orientation.signs 20 0x913090a491739073a07270417031403197a47184a273a7434381a281734184313210a17481742173) = box27873_4_gram34_run0 :=
  box27873_4_gram34_run0_eq

def box27873_4_gram34 : Tree 12 := .close 20 0x913090a491739073a07270417031403197a47184a273a7434381a281734184313210a17481742173
private theorem box27873_4_gram34_checked : box27873_4_gram34.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram33_left = true :=
  Tree.checkToFrom_close_eq box27873_4_gram34_run (by decide +kernel)

private def box27873_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram33_right.bind (run row27873Orientation.signs 7 0x31a0a19491749143a072a2817031))).map Grid.toRows)
private def box27873_4_gram35_run0 : Option (Grid 12) := box27873_4_gram35_run0Rows.map Grid.ofRows
private theorem box27873_4_gram35_run0_eq : (box27873_4_gram33_right.bind (run row27873Orientation.signs 7 0x31a0a19491749143a072a2817031)) = box27873_4_gram35_run0 := by decide +kernel

private theorem box27873_4_gram35_run : box27873_4_gram33_right.bind (run row27873Orientation.signs 7 0x31a0a19491749143a072a2817031) = box27873_4_gram35_run0 :=
  box27873_4_gram35_run0_eq

def box27873_4_gram35 : Tree 12 := .close 7 0x31a0a19491749143a072a2817031
private theorem box27873_4_gram35_checked : box27873_4_gram35.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram33_right = true :=
  Tree.checkToFrom_close_eq box27873_4_gram35_run (by decide +kernel)

def box27873_4_gram33 : Tree 12 := .split 7 0xa7437341a0947184a874a8438431 1 7 (-106221308699386) box27873_4_gram34 box27873_4_gram35
private theorem box27873_4_gram33_checked : box27873_4_gram33.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram21_right = true :=
  Tree.checkToFrom_split_eq box27873_4_gram33_run box27873_4_gram33_left_eq box27873_4_gram33_right_eq box27873_4_gram34_checked box27873_4_gram35_checked

def box27873_4_gram21 : Tree 12 := .split 0 0x0 3 4 (168366181048882) box27873_4_gram22 box27873_4_gram33
private theorem box27873_4_gram21_checked : box27873_4_gram21.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box27873_4_gram21_run box27873_4_gram21_left_eq box27873_4_gram21_right_eq box27873_4_gram22_checked box27873_4_gram33_checked

private def box27873_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram20_right.bind (run row27873Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27873_4_gram36_run0 : Option (Grid 12) := box27873_4_gram36_run0Rows.map Grid.ofRows
private theorem box27873_4_gram36_run0_eq : (box27873_4_gram20_right.bind (run row27873Orientation.signs 1 0x9174)) = box27873_4_gram36_run0 := by decide +kernel

private theorem box27873_4_gram36_run : box27873_4_gram20_right.bind (run row27873Orientation.signs 1 0x9174) = box27873_4_gram36_run0 :=
  box27873_4_gram36_run0_eq

private def box27873_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram36_run0 0 0 3 4 (168366181048882) false).map Grid.toRows)
private def box27873_4_gram36_left : Option (Grid 12) := box27873_4_gram36_leftRows.map Grid.ofRows
private theorem box27873_4_gram36_left_eq : splitChild? row27873Orientation.signs box27873_4_gram36_run0 0 0 3 4 (168366181048882) false = box27873_4_gram36_left := by decide +kernel

private def box27873_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_4_gram36_run0 0 0 3 4 (168366181048882) true).map Grid.toRows)
private def box27873_4_gram36_right : Option (Grid 12) := box27873_4_gram36_rightRows.map Grid.ofRows
private theorem box27873_4_gram36_right_eq : splitChild? row27873Orientation.signs box27873_4_gram36_run0 0 0 3 4 (168366181048882) true = box27873_4_gram36_right := by decide +kernel

private def box27873_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram36_left.bind (run row27873Orientation.signs 13 0xa0727091a23197a47094a741a0319031a394a194719491434031))).map Grid.toRows)
private def box27873_4_gram37_run0 : Option (Grid 12) := box27873_4_gram37_run0Rows.map Grid.ofRows
private theorem box27873_4_gram37_run0_eq : (box27873_4_gram36_left.bind (run row27873Orientation.signs 13 0xa0727091a23197a47094a741a0319031a394a194719491434031)) = box27873_4_gram37_run0 := by decide +kernel

private theorem box27873_4_gram37_run : box27873_4_gram36_left.bind (run row27873Orientation.signs 13 0xa0727091a23197a47094a741a0319031a394a194719491434031) = box27873_4_gram37_run0 :=
  box27873_4_gram37_run0_eq

def box27873_4_gram37 : Tree 12 := .close 13 0xa0727091a23197a47094a741a0319031a394a194719491434031
private theorem box27873_4_gram37_checked : box27873_4_gram37.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram36_left = true :=
  Tree.checkToFrom_close_eq box27873_4_gram37_run (by decide +kernel)

private def box27873_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_4_gram36_right.bind (run row27873Orientation.signs 2 0x41939143))).map Grid.toRows)
private def box27873_4_gram38_run0 : Option (Grid 12) := box27873_4_gram38_run0Rows.map Grid.ofRows
private theorem box27873_4_gram38_run0_eq : (box27873_4_gram36_right.bind (run row27873Orientation.signs 2 0x41939143)) = box27873_4_gram38_run0 := by decide +kernel

private theorem box27873_4_gram38_run : box27873_4_gram36_right.bind (run row27873Orientation.signs 2 0x41939143) = box27873_4_gram38_run0 :=
  box27873_4_gram38_run0_eq

def box27873_4_gram38 : Tree 12 := .close 2 0x41939143
private theorem box27873_4_gram38_checked : box27873_4_gram38.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram36_right = true :=
  Tree.checkToFrom_close_eq box27873_4_gram38_run (by decide +kernel)

def box27873_4_gram36 : Tree 12 := .split 1 0x9174 3 4 (168366181048882) box27873_4_gram37 box27873_4_gram38
private theorem box27873_4_gram36_checked : box27873_4_gram36.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box27873_4_gram36_run box27873_4_gram36_left_eq box27873_4_gram36_right_eq box27873_4_gram37_checked box27873_4_gram38_checked

def box27873_4_gram20 : Tree 12 := .split 0 0x0 1 7 (-79537183583000) box27873_4_gram21 box27873_4_gram36
private theorem box27873_4_gram20_checked : box27873_4_gram20.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27873_4_gram20_run box27873_4_gram20_left_eq box27873_4_gram20_right_eq box27873_4_gram21_checked box27873_4_gram36_checked

def box27873_4_gram0 : Tree 12 := .split 20 0x2130321054b1435121303210b18484b154b121303210b18484b121303210b1857094a04121303210 3 4 (131097299424587) box27873_4_gram1 box27873_4_gram20
private theorem box27873_4_gram0_checked : box27873_4_gram0.checkToFrom row27873Orientation.signs (fun _ => false) box27873_4_start = true :=
  Tree.checkToFrom_split_eq box27873_4_gram0_run box27873_4_gram0_left_eq box27873_4_gram0_right_eq box27873_4_gram1_checked box27873_4_gram20_checked

def box27873_4 : CoherenceTree 12 := .box box27873_4_gram0

theorem box27873_4_checked : box27873_4.withAngles row27873Pattern row27873Orientation.signs row27873Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27873Pattern) (s := row27873Orientation.signs) (cuts := row27873Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27873_4_gram0)
    box27873_4_start_eq box27873_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
