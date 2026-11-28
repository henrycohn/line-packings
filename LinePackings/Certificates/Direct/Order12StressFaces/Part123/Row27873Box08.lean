module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27873 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27873_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27873Pattern row27873Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27873_8_start : Option (Grid 12) := box27873_8_startRows.map Grid.ofRows
private theorem box27873_8_start_eq : (some (angleStart row27873Pattern row27873Cuts (206743370393976, 207112806300908))) = box27873_8_start := by decide +kernel

private def box27873_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_start.bind (run row27873Orientation.signs 20 0x2130321085b143512130321054b121303210b18484b1b781b1842130321084b77094a04121303210))).map Grid.toRows)
private def box27873_8_gram0_run0 : Option (Grid 12) := box27873_8_gram0_run0Rows.map Grid.ofRows
private theorem box27873_8_gram0_run0_eq : (box27873_8_start.bind (run row27873Orientation.signs 20 0x2130321085b143512130321054b121303210b18484b1b781b1842130321084b77094a04121303210)) = box27873_8_gram0_run0 := by decide +kernel

private theorem box27873_8_gram0_run : box27873_8_start.bind (run row27873Orientation.signs 20 0x2130321085b143512130321054b121303210b18484b1b781b1842130321084b77094a04121303210) = box27873_8_gram0_run0 :=
  box27873_8_gram0_run0_eq

private def box27873_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram0_run0 0 0 3 4 (135690975377893) false).map Grid.toRows)
private def box27873_8_gram0_left : Option (Grid 12) := box27873_8_gram0_leftRows.map Grid.ofRows
private theorem box27873_8_gram0_left_eq : splitChild? row27873Orientation.signs box27873_8_gram0_run0 0 0 3 4 (135690975377893) false = box27873_8_gram0_left := by decide +kernel

private def box27873_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram0_run0 0 0 3 4 (135690975377893) true).map Grid.toRows)
private def box27873_8_gram0_right : Option (Grid 12) := box27873_8_gram0_rightRows.map Grid.ofRows
private theorem box27873_8_gram0_right_eq : splitChild? row27873Orientation.signs box27873_8_gram0_run0 0 0 3 4 (135690975377893) true = box27873_8_gram0_right := by decide +kernel

private def box27873_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram0_left.bind (run row27873Orientation.signs 3 0x504353415431))).map Grid.toRows)
private def box27873_8_gram1_run0 : Option (Grid 12) := box27873_8_gram1_run0Rows.map Grid.ofRows
private theorem box27873_8_gram1_run0_eq : (box27873_8_gram0_left.bind (run row27873Orientation.signs 3 0x504353415431)) = box27873_8_gram1_run0 := by decide +kernel

private theorem box27873_8_gram1_run : box27873_8_gram0_left.bind (run row27873Orientation.signs 3 0x504353415431) = box27873_8_gram1_run0 :=
  box27873_8_gram1_run0_eq

private def box27873_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram1_run0 0 0 1 7 (-81459693637350) false).map Grid.toRows)
private def box27873_8_gram1_left : Option (Grid 12) := box27873_8_gram1_leftRows.map Grid.ofRows
private theorem box27873_8_gram1_left_eq : splitChild? row27873Orientation.signs box27873_8_gram1_run0 0 0 1 7 (-81459693637350) false = box27873_8_gram1_left := by decide +kernel

private def box27873_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram1_run0 0 0 1 7 (-81459693637350) true).map Grid.toRows)
private def box27873_8_gram1_right : Option (Grid 12) := box27873_8_gram1_rightRows.map Grid.ofRows
private theorem box27873_8_gram1_right_eq : splitChild? row27873Orientation.signs box27873_8_gram1_run0 0 0 1 7 (-81459693637350) true = box27873_8_gram1_right := by decide +kernel

private def box27873_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram1_left.bind (run row27873Orientation.signs 1 0x8271))).map Grid.toRows)
private def box27873_8_gram2_run0 : Option (Grid 12) := box27873_8_gram2_run0Rows.map Grid.ofRows
private theorem box27873_8_gram2_run0_eq : (box27873_8_gram1_left.bind (run row27873Orientation.signs 1 0x8271)) = box27873_8_gram2_run0 := by decide +kernel

private theorem box27873_8_gram2_run : box27873_8_gram1_left.bind (run row27873Orientation.signs 1 0x8271) = box27873_8_gram2_run0 :=
  box27873_8_gram2_run0_eq

private def box27873_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram2_run0 0 0 3 4 (99980059916385) false).map Grid.toRows)
private def box27873_8_gram2_left : Option (Grid 12) := box27873_8_gram2_leftRows.map Grid.ofRows
private theorem box27873_8_gram2_left_eq : splitChild? row27873Orientation.signs box27873_8_gram2_run0 0 0 3 4 (99980059916385) false = box27873_8_gram2_left := by decide +kernel

private def box27873_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram2_run0 0 0 3 4 (99980059916385) true).map Grid.toRows)
private def box27873_8_gram2_right : Option (Grid 12) := box27873_8_gram2_rightRows.map Grid.ofRows
private theorem box27873_8_gram2_right_eq : splitChild? row27873Orientation.signs box27873_8_gram2_run0 0 0 3 4 (99980059916385) true = box27873_8_gram2_right := by decide +kernel

private def box27873_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram2_left.bind (run row27873Orientation.signs 32 0xa0626052a23150312150321052a6a194a2539153a54354b1534121505210b4a952a6a394a094b193a253ba43a543914354b15031403152874395b394a394b19491437541b34153415431))).map Grid.toRows)
private def box27873_8_gram3_run0 : Option (Grid 12) := box27873_8_gram3_run0Rows.map Grid.ofRows
private theorem box27873_8_gram3_run0_eq : (box27873_8_gram2_left.bind (run row27873Orientation.signs 32 0xa0626052a23150312150321052a6a194a2539153a54354b1534121505210b4a952a6a394a094b193a253ba43a543914354b15031403152874395b394a394b19491437541b34153415431)) = box27873_8_gram3_run0 := by decide +kernel

private def box27873_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram3_run0.bind (run row27873Orientation.signs 5 0xa0626052a23150312150))).map Grid.toRows)
private def box27873_8_gram3_run32 : Option (Grid 12) := box27873_8_gram3_run32Rows.map Grid.ofRows
private theorem box27873_8_gram3_run32_eq : (box27873_8_gram3_run0.bind (run row27873Orientation.signs 5 0xa0626052a23150312150)) = box27873_8_gram3_run32 := by decide +kernel

private theorem box27873_8_gram3_run : box27873_8_gram2_left.bind (run row27873Orientation.signs 37 0xa0626052a23150312150321052a6a194a2539153a54354b1534121505210b4a952a6a394a094b193a253ba43a543914354b15031403152874395b394a394b19491437541b34153415431) = box27873_8_gram3_run32 :=
  run_from_eq row27873Orientation.signs 32 5 0xa0626052a23150312150321052a6a194a2539153a54354b1534121505210b4a952a6a394a094b193a253ba43a543914354b15031403152874395b394a394b19491437541b34153415431 box27873_8_gram3_run0_eq (box27873_8_gram3_run32_eq)

def box27873_8_gram3 : Tree 12 := .close 37 0xa0626052a23150312150321052a6a194a2539153a54354b1534121505210b4a952a6a394a094b193a253ba43a543914354b15031403152874395b394a394b19491437541b34153415431
private theorem box27873_8_gram3_checked : box27873_8_gram3.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box27873_8_gram3_run (by decide +kernel)

private def box27873_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram2_right.bind (run row27873Orientation.signs 2 0x98b19143))).map Grid.toRows)
private def box27873_8_gram4_run0 : Option (Grid 12) := box27873_8_gram4_run0Rows.map Grid.ofRows
private theorem box27873_8_gram4_run0_eq : (box27873_8_gram2_right.bind (run row27873Orientation.signs 2 0x98b19143)) = box27873_8_gram4_run0 := by decide +kernel

private theorem box27873_8_gram4_run : box27873_8_gram2_right.bind (run row27873Orientation.signs 2 0x98b19143) = box27873_8_gram4_run0 :=
  box27873_8_gram4_run0_eq

private def box27873_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram4_run0 0 0 1 7 (-107204782987879) false).map Grid.toRows)
private def box27873_8_gram4_left : Option (Grid 12) := box27873_8_gram4_leftRows.map Grid.ofRows
private theorem box27873_8_gram4_left_eq : splitChild? row27873Orientation.signs box27873_8_gram4_run0 0 0 1 7 (-107204782987879) false = box27873_8_gram4_left := by decide +kernel

private def box27873_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram4_run0 0 0 1 7 (-107204782987879) true).map Grid.toRows)
private def box27873_8_gram4_right : Option (Grid 12) := box27873_8_gram4_rightRows.map Grid.ofRows
private theorem box27873_8_gram4_right_eq : splitChild? row27873Orientation.signs box27873_8_gram4_run0 0 0 1 7 (-107204782987879) true = box27873_8_gram4_right := by decide +kernel

private def box27873_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram4_left.bind (run row27873Orientation.signs 8 0x50312130327173417184847171848174))).map Grid.toRows)
private def box27873_8_gram5_run0 : Option (Grid 12) := box27873_8_gram5_run0Rows.map Grid.ofRows
private theorem box27873_8_gram5_run0_eq : (box27873_8_gram4_left.bind (run row27873Orientation.signs 8 0x50312130327173417184847171848174)) = box27873_8_gram5_run0 := by decide +kernel

private theorem box27873_8_gram5_run : box27873_8_gram4_left.bind (run row27873Orientation.signs 8 0x50312130327173417184847171848174) = box27873_8_gram5_run0 :=
  box27873_8_gram5_run0_eq

private def box27873_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram5_run0 0 0 3 4 (117835517647139) false).map Grid.toRows)
private def box27873_8_gram5_left : Option (Grid 12) := box27873_8_gram5_leftRows.map Grid.ofRows
private theorem box27873_8_gram5_left_eq : splitChild? row27873Orientation.signs box27873_8_gram5_run0 0 0 3 4 (117835517647139) false = box27873_8_gram5_left := by decide +kernel

private def box27873_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram5_run0 0 0 3 4 (117835517647139) true).map Grid.toRows)
private def box27873_8_gram5_right : Option (Grid 12) := box27873_8_gram5_rightRows.map Grid.ofRows
private theorem box27873_8_gram5_right_eq : splitChild? row27873Orientation.signs box27873_8_gram5_run0 0 0 3 4 (117835517647139) true = box27873_8_gram5_right := by decide +kernel

private def box27873_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram5_left.bind (run row27873Orientation.signs 12 0xa06260a1a231a03121303210a394a1942173914332717341))).map Grid.toRows)
private def box27873_8_gram6_run0 : Option (Grid 12) := box27873_8_gram6_run0Rows.map Grid.ofRows
private theorem box27873_8_gram6_run0_eq : (box27873_8_gram5_left.bind (run row27873Orientation.signs 12 0xa06260a1a231a03121303210a394a1942173914332717341)) = box27873_8_gram6_run0 := by decide +kernel

private theorem box27873_8_gram6_run : box27873_8_gram5_left.bind (run row27873Orientation.signs 12 0xa06260a1a231a03121303210a394a1942173914332717341) = box27873_8_gram6_run0 :=
  box27873_8_gram6_run0_eq

def box27873_8_gram6 : Tree 12 := .close 12 0xa06260a1a231a03121303210a394a1942173914332717341
private theorem box27873_8_gram6_checked : box27873_8_gram6.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box27873_8_gram6_run (by decide +kernel)

private def box27873_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram5_right.bind (run row27873Orientation.signs 16 0xa06560a2a06260a1a531a231a03121303210a394a19421739143327173413210))).map Grid.toRows)
private def box27873_8_gram7_run0 : Option (Grid 12) := box27873_8_gram7_run0Rows.map Grid.ofRows
private theorem box27873_8_gram7_run0_eq : (box27873_8_gram5_right.bind (run row27873Orientation.signs 16 0xa06560a2a06260a1a531a231a03121303210a394a19421739143327173413210)) = box27873_8_gram7_run0 := by decide +kernel

private theorem box27873_8_gram7_run : box27873_8_gram5_right.bind (run row27873Orientation.signs 16 0xa06560a2a06260a1a531a231a03121303210a394a19421739143327173413210) = box27873_8_gram7_run0 :=
  box27873_8_gram7_run0_eq

def box27873_8_gram7 : Tree 12 := .close 16 0xa06560a2a06260a1a531a231a03121303210a394a19421739143327173413210
private theorem box27873_8_gram7_checked : box27873_8_gram7.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box27873_8_gram7_run (by decide +kernel)

def box27873_8_gram5 : Tree 12 := .split 8 0x50312130327173417184847171848174 3 4 (117835517647139) box27873_8_gram6 box27873_8_gram7
private theorem box27873_8_gram5_checked : box27873_8_gram5.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box27873_8_gram5_run box27873_8_gram5_left_eq box27873_8_gram5_right_eq box27873_8_gram6_checked box27873_8_gram7_checked

private def box27873_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram4_right.bind (run row27873Orientation.signs 3 0x54b1b1848471))).map Grid.toRows)
private def box27873_8_gram8_run0 : Option (Grid 12) := box27873_8_gram8_run0Rows.map Grid.ofRows
private theorem box27873_8_gram8_run0_eq : (box27873_8_gram4_right.bind (run row27873Orientation.signs 3 0x54b1b1848471)) = box27873_8_gram8_run0 := by decide +kernel

private theorem box27873_8_gram8_run : box27873_8_gram4_right.bind (run row27873Orientation.signs 3 0x54b1b1848471) = box27873_8_gram8_run0 :=
  box27873_8_gram8_run0_eq

private def box27873_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram8_run0 0 0 3 4 (117835517647139) false).map Grid.toRows)
private def box27873_8_gram8_left : Option (Grid 12) := box27873_8_gram8_leftRows.map Grid.ofRows
private theorem box27873_8_gram8_left_eq : splitChild? row27873Orientation.signs box27873_8_gram8_run0 0 0 3 4 (117835517647139) false = box27873_8_gram8_left := by decide +kernel

private def box27873_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram8_run0 0 0 3 4 (117835517647139) true).map Grid.toRows)
private def box27873_8_gram8_right : Option (Grid 12) := box27873_8_gram8_rightRows.map Grid.ofRows
private theorem box27873_8_gram8_right_eq : splitChild? row27873Orientation.signs box27873_8_gram8_run0 0 0 3 4 (117835517647139) true = box27873_8_gram8_right := by decide +kernel

private def box27873_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram8_left.bind (run row27873Orientation.signs 32 0x40a990a440a3a0626052503152a052a6a253a543a06254b1534152a6b184a253a54354b1847152a6b1848193a54398b160a18471a531a231a0315031a394a1948193984391439043534154314031))).map Grid.toRows)
private def box27873_8_gram9_run0 : Option (Grid 12) := box27873_8_gram9_run0Rows.map Grid.ofRows
private theorem box27873_8_gram9_run0_eq : (box27873_8_gram8_left.bind (run row27873Orientation.signs 32 0x40a990a440a3a0626052503152a052a6a253a543a06254b1534152a6b184a253a54354b1847152a6b1848193a54398b160a18471a531a231a0315031a394a1948193984391439043534154314031)) = box27873_8_gram9_run0 := by decide +kernel

private def box27873_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram9_run0.bind (run row27873Orientation.signs 7 0x40a990a440a3a0626052503152a0))).map Grid.toRows)
private def box27873_8_gram9_run32 : Option (Grid 12) := box27873_8_gram9_run32Rows.map Grid.ofRows
private theorem box27873_8_gram9_run32_eq : (box27873_8_gram9_run0.bind (run row27873Orientation.signs 7 0x40a990a440a3a0626052503152a0)) = box27873_8_gram9_run32 := by decide +kernel

private theorem box27873_8_gram9_run : box27873_8_gram8_left.bind (run row27873Orientation.signs 39 0x40a990a440a3a0626052503152a052a6a253a543a06254b1534152a6b184a253a54354b1847152a6b1848193a54398b160a18471a531a231a0315031a394a1948193984391439043534154314031) = box27873_8_gram9_run32 :=
  run_from_eq row27873Orientation.signs 32 7 0x40a990a440a3a0626052503152a052a6a253a543a06254b1534152a6b184a253a54354b1847152a6b1848193a54398b160a18471a531a231a0315031a394a1948193984391439043534154314031 box27873_8_gram9_run0_eq (box27873_8_gram9_run32_eq)

def box27873_8_gram9 : Tree 12 := .close 39 0x40a990a440a3a0626052503152a052a6a253a543a06254b1534152a6b184a253a54354b1847152a6b1848193a54398b160a18471a531a231a0315031a394a1948193984391439043534154314031
private theorem box27873_8_gram9_checked : box27873_8_gram9.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box27873_8_gram9_run (by decide +kernel)

private def box27873_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram8_right.bind (run row27873Orientation.signs 7 0x60a1a031a394a194914390434031))).map Grid.toRows)
private def box27873_8_gram10_run0 : Option (Grid 12) := box27873_8_gram10_run0Rows.map Grid.ofRows
private theorem box27873_8_gram10_run0_eq : (box27873_8_gram8_right.bind (run row27873Orientation.signs 7 0x60a1a031a394a194914390434031)) = box27873_8_gram10_run0 := by decide +kernel

private theorem box27873_8_gram10_run : box27873_8_gram8_right.bind (run row27873Orientation.signs 7 0x60a1a031a394a194914390434031) = box27873_8_gram10_run0 :=
  box27873_8_gram10_run0_eq

private def box27873_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram10_run0 0 0 1 7 (-94332238312615) false).map Grid.toRows)
private def box27873_8_gram10_left : Option (Grid 12) := box27873_8_gram10_leftRows.map Grid.ofRows
private theorem box27873_8_gram10_left_eq : splitChild? row27873Orientation.signs box27873_8_gram10_run0 0 0 1 7 (-94332238312615) false = box27873_8_gram10_left := by decide +kernel

private def box27873_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram10_run0 0 0 1 7 (-94332238312615) true).map Grid.toRows)
private def box27873_8_gram10_right : Option (Grid 12) := box27873_8_gram10_rightRows.map Grid.ofRows
private theorem box27873_8_gram10_right_eq : splitChild? row27873Orientation.signs box27873_8_gram10_run0 0 0 1 7 (-94332238312615) true = box27873_8_gram10_right := by decide +kernel

private def box27873_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram10_left.bind (run row27873Orientation.signs 9 0x913090a4a062a23121303210217332717341))).map Grid.toRows)
private def box27873_8_gram11_run0 : Option (Grid 12) := box27873_8_gram11_run0Rows.map Grid.ofRows
private theorem box27873_8_gram11_run0_eq : (box27873_8_gram10_left.bind (run row27873Orientation.signs 9 0x913090a4a062a23121303210217332717341)) = box27873_8_gram11_run0 := by decide +kernel

private theorem box27873_8_gram11_run : box27873_8_gram10_left.bind (run row27873Orientation.signs 9 0x913090a4a062a23121303210217332717341) = box27873_8_gram11_run0 :=
  box27873_8_gram11_run0_eq

def box27873_8_gram11 : Tree 12 := .close 9 0x913090a4a062a23121303210217332717341
private theorem box27873_8_gram11_checked : box27873_8_gram11.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box27873_8_gram11_run (by decide +kernel)

private def box27873_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram10_right.bind (run row27873Orientation.signs 11 0x913090a4a0727091913090a4a072a2317031a7417341))).map Grid.toRows)
private def box27873_8_gram12_run0 : Option (Grid 12) := box27873_8_gram12_run0Rows.map Grid.ofRows
private theorem box27873_8_gram12_run0_eq : (box27873_8_gram10_right.bind (run row27873Orientation.signs 11 0x913090a4a0727091913090a4a072a2317031a7417341)) = box27873_8_gram12_run0 := by decide +kernel

private theorem box27873_8_gram12_run : box27873_8_gram10_right.bind (run row27873Orientation.signs 11 0x913090a4a0727091913090a4a072a2317031a7417341) = box27873_8_gram12_run0 :=
  box27873_8_gram12_run0_eq

def box27873_8_gram12 : Tree 12 := .close 11 0x913090a4a0727091913090a4a072a2317031a7417341
private theorem box27873_8_gram12_checked : box27873_8_gram12.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box27873_8_gram12_run (by decide +kernel)

def box27873_8_gram10 : Tree 12 := .split 7 0x60a1a031a394a194914390434031 1 7 (-94332238312615) box27873_8_gram11 box27873_8_gram12
private theorem box27873_8_gram10_checked : box27873_8_gram10.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box27873_8_gram10_run box27873_8_gram10_left_eq box27873_8_gram10_right_eq box27873_8_gram11_checked box27873_8_gram12_checked

def box27873_8_gram8 : Tree 12 := .split 3 0x54b1b1848471 3 4 (117835517647139) box27873_8_gram9 box27873_8_gram10
private theorem box27873_8_gram8_checked : box27873_8_gram8.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box27873_8_gram8_run box27873_8_gram8_left_eq box27873_8_gram8_right_eq box27873_8_gram9_checked box27873_8_gram10_checked

def box27873_8_gram4 : Tree 12 := .split 2 0x98b19143 1 7 (-107204782987879) box27873_8_gram5 box27873_8_gram8
private theorem box27873_8_gram4_checked : box27873_8_gram4.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27873_8_gram4_run box27873_8_gram4_left_eq box27873_8_gram4_right_eq box27873_8_gram5_checked box27873_8_gram8_checked

def box27873_8_gram2 : Tree 12 := .split 1 0x8271 3 4 (99980059916385) box27873_8_gram3 box27873_8_gram4
private theorem box27873_8_gram2_checked : box27873_8_gram2.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27873_8_gram2_run box27873_8_gram2_left_eq box27873_8_gram2_right_eq box27873_8_gram3_checked box27873_8_gram4_checked

private theorem box27873_8_gram13_run : box27873_8_gram1_right.bind (run row27873Orientation.signs 0 0x0) = box27873_8_gram1_right :=
  run_from_zero row27873Orientation.signs 0 box27873_8_gram1_right

private def box27873_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram1_right 0 0 3 4 (99980059916385) false).map Grid.toRows)
private def box27873_8_gram13_left : Option (Grid 12) := box27873_8_gram13_leftRows.map Grid.ofRows
private theorem box27873_8_gram13_left_eq : splitChild? row27873Orientation.signs box27873_8_gram1_right 0 0 3 4 (99980059916385) false = box27873_8_gram13_left := by decide +kernel

private def box27873_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram1_right 0 0 3 4 (99980059916385) true).map Grid.toRows)
private def box27873_8_gram13_right : Option (Grid 12) := box27873_8_gram13_rightRows.map Grid.ofRows
private theorem box27873_8_gram13_right_eq : splitChild? row27873Orientation.signs box27873_8_gram1_right 0 0 3 4 (99980059916385) true = box27873_8_gram13_right := by decide +kernel

private def box27873_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram13_left.bind (run row27873Orientation.signs 32 0xa062a2312150521052a660b4a394a194a094b654a2539153a54350314031b4a952a664b54395b06560b4b654a253ba43a543b04354b1b051b34153415210b4a952a664b5a394b193ba43a543914354b1a231503140314395b394a394b194a1949143b34153415431))).map Grid.toRows)
private def box27873_8_gram14_run0 : Option (Grid 12) := box27873_8_gram14_run0Rows.map Grid.ofRows
private theorem box27873_8_gram14_run0_eq : (box27873_8_gram13_left.bind (run row27873Orientation.signs 32 0xa062a2312150521052a660b4a394a194a094b654a2539153a54350314031b4a952a664b54395b06560b4b654a253ba43a543b04354b1b051b34153415210b4a952a664b5a394b193ba43a543914354b1a231503140314395b394a394b194a1949143b34153415431)) = box27873_8_gram14_run0 := by decide +kernel

private def box27873_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram14_run0.bind (run row27873Orientation.signs 20 0xa062a2312150521052a660b4a394a194a094b654a2539153a54350314031b4a952a664b54395b065))).map Grid.toRows)
private def box27873_8_gram14_run32 : Option (Grid 12) := box27873_8_gram14_run32Rows.map Grid.ofRows
private theorem box27873_8_gram14_run32_eq : (box27873_8_gram14_run0.bind (run row27873Orientation.signs 20 0xa062a2312150521052a660b4a394a194a094b654a2539153a54350314031b4a952a664b54395b065)) = box27873_8_gram14_run32 := by decide +kernel

private theorem box27873_8_gram14_run : box27873_8_gram13_left.bind (run row27873Orientation.signs 52 0xa062a2312150521052a660b4a394a194a094b654a2539153a54350314031b4a952a664b54395b06560b4b654a253ba43a543b04354b1b051b34153415210b4a952a664b5a394b193ba43a543914354b1a231503140314395b394a394b194a1949143b34153415431) = box27873_8_gram14_run32 :=
  run_from_eq row27873Orientation.signs 32 20 0xa062a2312150521052a660b4a394a194a094b654a2539153a54350314031b4a952a664b54395b06560b4b654a253ba43a543b04354b1b051b34153415210b4a952a664b5a394b193ba43a543914354b1a231503140314395b394a394b194a1949143b34153415431 box27873_8_gram14_run0_eq (box27873_8_gram14_run32_eq)

def box27873_8_gram14 : Tree 12 := .close 52 0xa062a2312150521052a660b4a394a194a094b654a2539153a54350314031b4a952a664b54395b06560b4b654a253ba43a543b04354b1b051b34153415210b4a952a664b5a394b193ba43a543914354b1a231503140314395b394a394b194a1949143b34153415431
private theorem box27873_8_gram14_checked : box27873_8_gram14.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box27873_8_gram14_run (by decide +kernel)

private def box27873_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram13_right.bind (run row27873Orientation.signs 3 0xa39491434031))).map Grid.toRows)
private def box27873_8_gram15_run0 : Option (Grid 12) := box27873_8_gram15_run0Rows.map Grid.ofRows
private theorem box27873_8_gram15_run0_eq : (box27873_8_gram13_right.bind (run row27873Orientation.signs 3 0xa39491434031)) = box27873_8_gram15_run0 := by decide +kernel

private theorem box27873_8_gram15_run : box27873_8_gram13_right.bind (run row27873Orientation.signs 3 0xa39491434031) = box27873_8_gram15_run0 :=
  box27873_8_gram15_run0_eq

private def box27873_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram15_run0 0 0 1 7 (-55714604286821) false).map Grid.toRows)
private def box27873_8_gram15_left : Option (Grid 12) := box27873_8_gram15_leftRows.map Grid.ofRows
private theorem box27873_8_gram15_left_eq : splitChild? row27873Orientation.signs box27873_8_gram15_run0 0 0 1 7 (-55714604286821) false = box27873_8_gram15_left := by decide +kernel

private def box27873_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram15_run0 0 0 1 7 (-55714604286821) true).map Grid.toRows)
private def box27873_8_gram15_right : Option (Grid 12) := box27873_8_gram15_rightRows.map Grid.ofRows
private theorem box27873_8_gram15_right_eq : splitChild? row27873Orientation.signs box27873_8_gram15_run0 0 0 1 7 (-55714604286821) true = box27873_8_gram15_right := by decide +kernel

private theorem box27873_8_gram16_run : box27873_8_gram15_left.bind (run row27873Orientation.signs 0 0x0) = box27873_8_gram15_left :=
  run_from_zero row27873Orientation.signs 0 box27873_8_gram15_left

private def box27873_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram15_left 0 0 3 4 (117835517647139) false).map Grid.toRows)
private def box27873_8_gram16_left : Option (Grid 12) := box27873_8_gram16_leftRows.map Grid.ofRows
private theorem box27873_8_gram16_left_eq : splitChild? row27873Orientation.signs box27873_8_gram15_left 0 0 3 4 (117835517647139) false = box27873_8_gram16_left := by decide +kernel

private def box27873_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram15_left 0 0 3 4 (117835517647139) true).map Grid.toRows)
private def box27873_8_gram16_right : Option (Grid 12) := box27873_8_gram16_rightRows.map Grid.ofRows
private theorem box27873_8_gram16_right_eq : splitChild? row27873Orientation.signs box27873_8_gram15_left 0 0 3 4 (117835517647139) true = box27873_8_gram16_right := by decide +kernel

private def box27873_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram16_left.bind (run row27873Orientation.signs 22 0xa062605252a052a6a25352a6a25352a6a543a072a741a531a231a0315031a394a19491435341704154314031))).map Grid.toRows)
private def box27873_8_gram17_run0 : Option (Grid 12) := box27873_8_gram17_run0Rows.map Grid.ofRows
private theorem box27873_8_gram17_run0_eq : (box27873_8_gram16_left.bind (run row27873Orientation.signs 22 0xa062605252a052a6a25352a6a25352a6a543a072a741a531a231a0315031a394a19491435341704154314031)) = box27873_8_gram17_run0 := by decide +kernel

private theorem box27873_8_gram17_run : box27873_8_gram16_left.bind (run row27873Orientation.signs 22 0xa062605252a052a6a25352a6a25352a6a543a072a741a531a231a0315031a394a19491435341704154314031) = box27873_8_gram17_run0 :=
  box27873_8_gram17_run0_eq

def box27873_8_gram17 : Tree 12 := .close 22 0xa062605252a052a6a25352a6a25352a6a543a072a741a531a231a0315031a394a19491435341704154314031
private theorem box27873_8_gram17_checked : box27873_8_gram17.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box27873_8_gram17_run (by decide +kernel)

private def box27873_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram16_right.bind (run row27873Orientation.signs 11 0xa0727091a741a231a031a394a1947094914390434031))).map Grid.toRows)
private def box27873_8_gram18_run0 : Option (Grid 12) := box27873_8_gram18_run0Rows.map Grid.ofRows
private theorem box27873_8_gram18_run0_eq : (box27873_8_gram16_right.bind (run row27873Orientation.signs 11 0xa0727091a741a231a031a394a1947094914390434031)) = box27873_8_gram18_run0 := by decide +kernel

private theorem box27873_8_gram18_run : box27873_8_gram16_right.bind (run row27873Orientation.signs 11 0xa0727091a741a231a031a394a1947094914390434031) = box27873_8_gram18_run0 :=
  box27873_8_gram18_run0_eq

def box27873_8_gram18 : Tree 12 := .close 11 0xa0727091a741a231a031a394a1947094914390434031
private theorem box27873_8_gram18_checked : box27873_8_gram18.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box27873_8_gram18_run (by decide +kernel)

def box27873_8_gram16 : Tree 12 := .split 0 0x0 3 4 (117835517647139) box27873_8_gram17 box27873_8_gram18
private theorem box27873_8_gram16_checked : box27873_8_gram16.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box27873_8_gram16_run box27873_8_gram16_left_eq box27873_8_gram16_right_eq box27873_8_gram17_checked box27873_8_gram18_checked

private def box27873_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram15_right.bind (run row27873Orientation.signs 12 0x9431913090a4a0727051a741a23175b471b4a19491747541))).map Grid.toRows)
private def box27873_8_gram19_run0 : Option (Grid 12) := box27873_8_gram19_run0Rows.map Grid.ofRows
private theorem box27873_8_gram19_run0_eq : (box27873_8_gram15_right.bind (run row27873Orientation.signs 12 0x9431913090a4a0727051a741a23175b471b4a19491747541)) = box27873_8_gram19_run0 := by decide +kernel

private theorem box27873_8_gram19_run : box27873_8_gram15_right.bind (run row27873Orientation.signs 12 0x9431913090a4a0727051a741a23175b471b4a19491747541) = box27873_8_gram19_run0 :=
  box27873_8_gram19_run0_eq

def box27873_8_gram19 : Tree 12 := .close 12 0x9431913090a4a0727051a741a23175b471b4a19491747541
private theorem box27873_8_gram19_checked : box27873_8_gram19.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box27873_8_gram19_run (by decide +kernel)

def box27873_8_gram15 : Tree 12 := .split 3 0xa39491434031 1 7 (-55714604286821) box27873_8_gram16 box27873_8_gram19
private theorem box27873_8_gram15_checked : box27873_8_gram15.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box27873_8_gram15_run box27873_8_gram15_left_eq box27873_8_gram15_right_eq box27873_8_gram16_checked box27873_8_gram19_checked

def box27873_8_gram13 : Tree 12 := .split 0 0x0 3 4 (99980059916385) box27873_8_gram14 box27873_8_gram15
private theorem box27873_8_gram13_checked : box27873_8_gram13.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27873_8_gram13_run box27873_8_gram13_left_eq box27873_8_gram13_right_eq box27873_8_gram14_checked box27873_8_gram15_checked

def box27873_8_gram1 : Tree 12 := .split 3 0x504353415431 1 7 (-81459693637350) box27873_8_gram2 box27873_8_gram13
private theorem box27873_8_gram1_checked : box27873_8_gram1.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27873_8_gram1_run box27873_8_gram1_left_eq box27873_8_gram1_right_eq box27873_8_gram2_checked box27873_8_gram13_checked

private theorem box27873_8_gram20_run : box27873_8_gram0_right.bind (run row27873Orientation.signs 0 0x0) = box27873_8_gram0_right :=
  run_from_zero row27873Orientation.signs 0 box27873_8_gram0_right

private def box27873_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram0_right 0 0 1 7 (-81459693637350) false).map Grid.toRows)
private def box27873_8_gram20_left : Option (Grid 12) := box27873_8_gram20_leftRows.map Grid.ofRows
private theorem box27873_8_gram20_left_eq : splitChild? row27873Orientation.signs box27873_8_gram0_right 0 0 1 7 (-81459693637350) false = box27873_8_gram20_left := by decide +kernel

private def box27873_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram0_right 0 0 1 7 (-81459693637350) true).map Grid.toRows)
private def box27873_8_gram20_right : Option (Grid 12) := box27873_8_gram20_rightRows.map Grid.ofRows
private theorem box27873_8_gram20_right_eq : splitChild? row27873Orientation.signs box27873_8_gram0_right 0 0 1 7 (-81459693637350) true = box27873_8_gram20_right := by decide +kernel

private def box27873_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram20_left.bind (run row27873Orientation.signs 1 0x8271))).map Grid.toRows)
private def box27873_8_gram21_run0 : Option (Grid 12) := box27873_8_gram21_run0Rows.map Grid.ofRows
private theorem box27873_8_gram21_run0_eq : (box27873_8_gram20_left.bind (run row27873Orientation.signs 1 0x8271)) = box27873_8_gram21_run0 := by decide +kernel

private theorem box27873_8_gram21_run : box27873_8_gram20_left.bind (run row27873Orientation.signs 1 0x8271) = box27873_8_gram21_run0 :=
  box27873_8_gram21_run0_eq

private def box27873_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram21_run0 0 0 3 4 (171401890839400) false).map Grid.toRows)
private def box27873_8_gram21_left : Option (Grid 12) := box27873_8_gram21_leftRows.map Grid.ofRows
private theorem box27873_8_gram21_left_eq : splitChild? row27873Orientation.signs box27873_8_gram21_run0 0 0 3 4 (171401890839400) false = box27873_8_gram21_left := by decide +kernel

private def box27873_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram21_run0 0 0 3 4 (171401890839400) true).map Grid.toRows)
private def box27873_8_gram21_right : Option (Grid 12) := box27873_8_gram21_rightRows.map Grid.ofRows
private theorem box27873_8_gram21_right_eq : splitChild? row27873Orientation.signs box27873_8_gram21_run0 0 0 3 4 (171401890839400) true = box27873_8_gram21_right := by decide +kernel

private theorem box27873_8_gram22_run : box27873_8_gram21_left.bind (run row27873Orientation.signs 0 0x0) = box27873_8_gram21_left :=
  run_from_zero row27873Orientation.signs 0 box27873_8_gram21_left

private def box27873_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram21_left 0 0 1 7 (-107204782987879) false).map Grid.toRows)
private def box27873_8_gram22_left : Option (Grid 12) := box27873_8_gram22_leftRows.map Grid.ofRows
private theorem box27873_8_gram22_left_eq : splitChild? row27873Orientation.signs box27873_8_gram21_left 0 0 1 7 (-107204782987879) false = box27873_8_gram22_left := by decide +kernel

private def box27873_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram21_left 0 0 1 7 (-107204782987879) true).map Grid.toRows)
private def box27873_8_gram22_right : Option (Grid 12) := box27873_8_gram22_rightRows.map Grid.ofRows
private theorem box27873_8_gram22_right_eq : splitChild? row27873Orientation.signs box27873_8_gram21_left 0 0 1 7 (-107204782987879) true = box27873_8_gram22_right := by decide +kernel

private def box27873_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram22_left.bind (run row27873Orientation.signs 5 0x21733210817421737341))).map Grid.toRows)
private def box27873_8_gram23_run0 : Option (Grid 12) := box27873_8_gram23_run0Rows.map Grid.ofRows
private theorem box27873_8_gram23_run0_eq : (box27873_8_gram22_left.bind (run row27873Orientation.signs 5 0x21733210817421737341)) = box27873_8_gram23_run0 := by decide +kernel

private theorem box27873_8_gram23_run : box27873_8_gram22_left.bind (run row27873Orientation.signs 5 0x21733210817421737341) = box27873_8_gram23_run0 :=
  box27873_8_gram23_run0_eq

private def box27873_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram23_run0 0 0 3 4 (153546433108646) false).map Grid.toRows)
private def box27873_8_gram23_left : Option (Grid 12) := box27873_8_gram23_leftRows.map Grid.ofRows
private theorem box27873_8_gram23_left_eq : splitChild? row27873Orientation.signs box27873_8_gram23_run0 0 0 3 4 (153546433108646) false = box27873_8_gram23_left := by decide +kernel

private def box27873_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram23_run0 0 0 3 4 (153546433108646) true).map Grid.toRows)
private def box27873_8_gram23_right : Option (Grid 12) := box27873_8_gram23_rightRows.map Grid.ofRows
private theorem box27873_8_gram23_right_eq : splitChild? row27873Orientation.signs box27873_8_gram23_run0 0 0 3 4 (153546433108646) true = box27873_8_gram23_right := by decide +kernel

private def box27873_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram23_left.bind (run row27873Orientation.signs 12 0x6140217360a13210a394a194a09421739143904340313210))).map Grid.toRows)
private def box27873_8_gram24_run0 : Option (Grid 12) := box27873_8_gram24_run0Rows.map Grid.ofRows
private theorem box27873_8_gram24_run0_eq : (box27873_8_gram23_left.bind (run row27873Orientation.signs 12 0x6140217360a13210a394a194a09421739143904340313210)) = box27873_8_gram24_run0 := by decide +kernel

private theorem box27873_8_gram24_run : box27873_8_gram23_left.bind (run row27873Orientation.signs 12 0x6140217360a13210a394a194a09421739143904340313210) = box27873_8_gram24_run0 :=
  box27873_8_gram24_run0_eq

private def box27873_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram24_run0 0 0 1 7 (-119511814991141) false).map Grid.toRows)
private def box27873_8_gram24_left : Option (Grid 12) := box27873_8_gram24_leftRows.map Grid.ofRows
private theorem box27873_8_gram24_left_eq : splitChild? row27873Orientation.signs box27873_8_gram24_run0 0 0 1 7 (-119511814991141) false = box27873_8_gram24_left := by decide +kernel

private def box27873_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram24_run0 0 0 1 7 (-119511814991141) true).map Grid.toRows)
private def box27873_8_gram24_right : Option (Grid 12) := box27873_8_gram24_rightRows.map Grid.ofRows
private theorem box27873_8_gram24_right_eq : splitChild? row27873Orientation.signs box27873_8_gram24_run0 0 0 1 7 (-119511814991141) true = box27873_8_gram24_right := by decide +kernel

private def box27873_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram24_left.bind (run row27873Orientation.signs 10 0xa062a23160212130321021877184817432a13271))).map Grid.toRows)
private def box27873_8_gram25_run0 : Option (Grid 12) := box27873_8_gram25_run0Rows.map Grid.ofRows
private theorem box27873_8_gram25_run0_eq : (box27873_8_gram24_left.bind (run row27873Orientation.signs 10 0xa062a23160212130321021877184817432a13271)) = box27873_8_gram25_run0 := by decide +kernel

private theorem box27873_8_gram25_run : box27873_8_gram24_left.bind (run row27873Orientation.signs 10 0xa062a23160212130321021877184817432a13271) = box27873_8_gram25_run0 :=
  box27873_8_gram25_run0_eq

def box27873_8_gram25 : Tree 12 := .close 10 0xa062a23160212130321021877184817432a13271
private theorem box27873_8_gram25_checked : box27873_8_gram25.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box27873_8_gram25_run (by decide +kernel)

private def box27873_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram24_right.bind (run row27873Orientation.signs 7 0xa062a2316021213032a121737341))).map Grid.toRows)
private def box27873_8_gram26_run0 : Option (Grid 12) := box27873_8_gram26_run0Rows.map Grid.ofRows
private theorem box27873_8_gram26_run0_eq : (box27873_8_gram24_right.bind (run row27873Orientation.signs 7 0xa062a2316021213032a121737341)) = box27873_8_gram26_run0 := by decide +kernel

private theorem box27873_8_gram26_run : box27873_8_gram24_right.bind (run row27873Orientation.signs 7 0xa062a2316021213032a121737341) = box27873_8_gram26_run0 :=
  box27873_8_gram26_run0_eq

def box27873_8_gram26 : Tree 12 := .close 7 0xa062a2316021213032a121737341
private theorem box27873_8_gram26_checked : box27873_8_gram26.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box27873_8_gram26_run (by decide +kernel)

def box27873_8_gram24 : Tree 12 := .split 12 0x6140217360a13210a394a194a09421739143904340313210 1 7 (-119511814991141) box27873_8_gram25 box27873_8_gram26
private theorem box27873_8_gram24_checked : box27873_8_gram24.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram23_left = true :=
  Tree.checkToFrom_split_eq box27873_8_gram24_run box27873_8_gram24_left_eq box27873_8_gram24_right_eq box27873_8_gram25_checked box27873_8_gram26_checked

private def box27873_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram23_right.bind (run row27873Orientation.signs 32 0x4093908380737092907298a192a1a2819281a821213032109283a2739273217332a13210a1942173a8437041a83191403210a394a194718421739843a74391439043804373418431a2314031))).map Grid.toRows)
private def box27873_8_gram27_run0 : Option (Grid 12) := box27873_8_gram27_run0Rows.map Grid.ofRows
private theorem box27873_8_gram27_run0_eq : (box27873_8_gram23_right.bind (run row27873Orientation.signs 32 0x4093908380737092907298a192a1a2819281a821213032109283a2739273217332a13210a1942173a8437041a83191403210a394a194718421739843a74391439043804373418431a2314031)) = box27873_8_gram27_run0 := by decide +kernel

private def box27873_8_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram27_run0.bind (run row27873Orientation.signs 6 0x4093908380737092907298a1))).map Grid.toRows)
private def box27873_8_gram27_run32 : Option (Grid 12) := box27873_8_gram27_run32Rows.map Grid.ofRows
private theorem box27873_8_gram27_run32_eq : (box27873_8_gram27_run0.bind (run row27873Orientation.signs 6 0x4093908380737092907298a1)) = box27873_8_gram27_run32 := by decide +kernel

private theorem box27873_8_gram27_run : box27873_8_gram23_right.bind (run row27873Orientation.signs 38 0x4093908380737092907298a192a1a2819281a821213032109283a2739273217332a13210a1942173a8437041a83191403210a394a194718421739843a74391439043804373418431a2314031) = box27873_8_gram27_run32 :=
  run_from_eq row27873Orientation.signs 32 6 0x4093908380737092907298a192a1a2819281a821213032109283a2739273217332a13210a1942173a8437041a83191403210a394a194718421739843a74391439043804373418431a2314031 box27873_8_gram27_run0_eq (box27873_8_gram27_run32_eq)

def box27873_8_gram27 : Tree 12 := .close 38 0x4093908380737092907298a192a1a2819281a821213032109283a2739273217332a13210a1942173a8437041a83191403210a394a194718421739843a74391439043804373418431a2314031
private theorem box27873_8_gram27_checked : box27873_8_gram27.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box27873_8_gram27_run (by decide +kernel)

def box27873_8_gram23 : Tree 12 := .split 5 0x21733210817421737341 3 4 (153546433108646) box27873_8_gram24 box27873_8_gram27
private theorem box27873_8_gram23_checked : box27873_8_gram23.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box27873_8_gram23_run box27873_8_gram23_left_eq box27873_8_gram23_right_eq box27873_8_gram24_checked box27873_8_gram27_checked

private theorem box27873_8_gram28_run : box27873_8_gram22_right.bind (run row27873Orientation.signs 0 0x0) = box27873_8_gram22_right :=
  run_from_zero row27873Orientation.signs 0 box27873_8_gram22_right

private def box27873_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram22_right 0 0 3 4 (153546433108646) false).map Grid.toRows)
private def box27873_8_gram28_left : Option (Grid 12) := box27873_8_gram28_leftRows.map Grid.ofRows
private theorem box27873_8_gram28_left_eq : splitChild? row27873Orientation.signs box27873_8_gram22_right 0 0 3 4 (153546433108646) false = box27873_8_gram28_left := by decide +kernel

private def box27873_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram22_right 0 0 3 4 (153546433108646) true).map Grid.toRows)
private def box27873_8_gram28_right : Option (Grid 12) := box27873_8_gram28_rightRows.map Grid.ofRows
private theorem box27873_8_gram28_right_eq : splitChild? row27873Orientation.signs box27873_8_gram22_right 0 0 3 4 (153546433108646) true = box27873_8_gram28_right := by decide +kernel

private def box27873_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram28_left.bind (run row27873Orientation.signs 10 0xa231a031a19470919140a3949143904373414031))).map Grid.toRows)
private def box27873_8_gram29_run0 : Option (Grid 12) := box27873_8_gram29_run0Rows.map Grid.ofRows
private theorem box27873_8_gram29_run0_eq : (box27873_8_gram28_left.bind (run row27873Orientation.signs 10 0xa231a031a19470919140a3949143904373414031)) = box27873_8_gram29_run0 := by decide +kernel

private theorem box27873_8_gram29_run : box27873_8_gram28_left.bind (run row27873Orientation.signs 10 0xa231a031a19470919140a3949143904373414031) = box27873_8_gram29_run0 :=
  box27873_8_gram29_run0_eq

private def box27873_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram29_run0 0 0 1 7 (-94332238312615) false).map Grid.toRows)
private def box27873_8_gram29_left : Option (Grid 12) := box27873_8_gram29_leftRows.map Grid.ofRows
private theorem box27873_8_gram29_left_eq : splitChild? row27873Orientation.signs box27873_8_gram29_run0 0 0 1 7 (-94332238312615) false = box27873_8_gram29_left := by decide +kernel

private def box27873_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram29_run0 0 0 1 7 (-94332238312615) true).map Grid.toRows)
private def box27873_8_gram29_right : Option (Grid 12) := box27873_8_gram29_rightRows.map Grid.ofRows
private theorem box27873_8_gram29_right_eq : splitChild? row27873Orientation.signs box27873_8_gram29_run0 0 0 1 7 (-94332238312615) true = box27873_8_gram29_right := by decide +kernel

private def box27873_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram29_left.bind (run row27873Orientation.signs 10 0x40a990a440a3a072a273a2313270a74173417041))).map Grid.toRows)
private def box27873_8_gram30_run0 : Option (Grid 12) := box27873_8_gram30_run0Rows.map Grid.ofRows
private theorem box27873_8_gram30_run0_eq : (box27873_8_gram29_left.bind (run row27873Orientation.signs 10 0x40a990a440a3a072a273a2313270a74173417041)) = box27873_8_gram30_run0 := by decide +kernel

private theorem box27873_8_gram30_run : box27873_8_gram29_left.bind (run row27873Orientation.signs 10 0x40a990a440a3a072a273a2313270a74173417041) = box27873_8_gram30_run0 :=
  box27873_8_gram30_run0_eq

def box27873_8_gram30 : Tree 12 := .close 10 0x40a990a440a3a072a273a2313270a74173417041
private theorem box27873_8_gram30_checked : box27873_8_gram30.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box27873_8_gram30_run (by decide +kernel)

private def box27873_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram29_right.bind (run row27873Orientation.signs 3 0xa072a7417031))).map Grid.toRows)
private def box27873_8_gram31_run0 : Option (Grid 12) := box27873_8_gram31_run0Rows.map Grid.ofRows
private theorem box27873_8_gram31_run0_eq : (box27873_8_gram29_right.bind (run row27873Orientation.signs 3 0xa072a7417031)) = box27873_8_gram31_run0 := by decide +kernel

private theorem box27873_8_gram31_run : box27873_8_gram29_right.bind (run row27873Orientation.signs 3 0xa072a7417031) = box27873_8_gram31_run0 :=
  box27873_8_gram31_run0_eq

def box27873_8_gram31 : Tree 12 := .close 3 0xa072a7417031
private theorem box27873_8_gram31_checked : box27873_8_gram31.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box27873_8_gram31_run (by decide +kernel)

def box27873_8_gram29 : Tree 12 := .split 10 0xa231a031a19470919140a3949143904373414031 1 7 (-94332238312615) box27873_8_gram30 box27873_8_gram31
private theorem box27873_8_gram29_checked : box27873_8_gram29.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box27873_8_gram29_run box27873_8_gram29_left_eq box27873_8_gram29_right_eq box27873_8_gram30_checked box27873_8_gram31_checked

private def box27873_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram28_right.bind (run row27873Orientation.signs 11 0x913090a4a072a7917041a2317031a394914373414031))).map Grid.toRows)
private def box27873_8_gram32_run0 : Option (Grid 12) := box27873_8_gram32_run0Rows.map Grid.ofRows
private theorem box27873_8_gram32_run0_eq : (box27873_8_gram28_right.bind (run row27873Orientation.signs 11 0x913090a4a072a7917041a2317031a394914373414031)) = box27873_8_gram32_run0 := by decide +kernel

private theorem box27873_8_gram32_run : box27873_8_gram28_right.bind (run row27873Orientation.signs 11 0x913090a4a072a7917041a2317031a394914373414031) = box27873_8_gram32_run0 :=
  box27873_8_gram32_run0_eq

def box27873_8_gram32 : Tree 12 := .close 11 0x913090a4a072a7917041a2317031a394914373414031
private theorem box27873_8_gram32_checked : box27873_8_gram32.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box27873_8_gram32_run (by decide +kernel)

def box27873_8_gram28 : Tree 12 := .split 0 0x0 3 4 (153546433108646) box27873_8_gram29 box27873_8_gram32
private theorem box27873_8_gram28_checked : box27873_8_gram28.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box27873_8_gram28_run box27873_8_gram28_left_eq box27873_8_gram28_right_eq box27873_8_gram29_checked box27873_8_gram32_checked

def box27873_8_gram22 : Tree 12 := .split 0 0x0 1 7 (-107204782987879) box27873_8_gram23 box27873_8_gram28
private theorem box27873_8_gram22_checked : box27873_8_gram22.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram21_left = true :=
  Tree.checkToFrom_split_eq box27873_8_gram22_run box27873_8_gram22_left_eq box27873_8_gram22_right_eq box27873_8_gram23_checked box27873_8_gram28_checked

private def box27873_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram21_right.bind (run row27873Orientation.signs 10 0xa072a2313280a0947094a7438043704373414031))).map Grid.toRows)
private def box27873_8_gram33_run0 : Option (Grid 12) := box27873_8_gram33_run0Rows.map Grid.ofRows
private theorem box27873_8_gram33_run0_eq : (box27873_8_gram21_right.bind (run row27873Orientation.signs 10 0xa072a2313280a0947094a7438043704373414031)) = box27873_8_gram33_run0 := by decide +kernel

private theorem box27873_8_gram33_run : box27873_8_gram21_right.bind (run row27873Orientation.signs 10 0xa072a2313280a0947094a7438043704373414031) = box27873_8_gram33_run0 :=
  box27873_8_gram33_run0_eq

def box27873_8_gram33 : Tree 12 := .close 10 0xa072a2313280a0947094a7438043704373414031
private theorem box27873_8_gram33_checked : box27873_8_gram33.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box27873_8_gram33_run (by decide +kernel)

def box27873_8_gram21 : Tree 12 := .split 1 0x8271 3 4 (171401890839400) box27873_8_gram22 box27873_8_gram33
private theorem box27873_8_gram21_checked : box27873_8_gram21.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box27873_8_gram21_run box27873_8_gram21_left_eq box27873_8_gram21_right_eq box27873_8_gram22_checked box27873_8_gram33_checked

private def box27873_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram20_right.bind (run row27873Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27873_8_gram34_run0 : Option (Grid 12) := box27873_8_gram34_run0Rows.map Grid.ofRows
private theorem box27873_8_gram34_run0_eq : (box27873_8_gram20_right.bind (run row27873Orientation.signs 1 0x9174)) = box27873_8_gram34_run0 := by decide +kernel

private theorem box27873_8_gram34_run : box27873_8_gram20_right.bind (run row27873Orientation.signs 1 0x9174) = box27873_8_gram34_run0 :=
  box27873_8_gram34_run0_eq

private def box27873_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram34_run0 0 0 3 4 (171401890839400) false).map Grid.toRows)
private def box27873_8_gram34_left : Option (Grid 12) := box27873_8_gram34_leftRows.map Grid.ofRows
private theorem box27873_8_gram34_left_eq : splitChild? row27873Orientation.signs box27873_8_gram34_run0 0 0 3 4 (171401890839400) false = box27873_8_gram34_left := by decide +kernel

private def box27873_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_8_gram34_run0 0 0 3 4 (171401890839400) true).map Grid.toRows)
private def box27873_8_gram34_right : Option (Grid 12) := box27873_8_gram34_rightRows.map Grid.ofRows
private theorem box27873_8_gram34_right_eq : splitChild? row27873Orientation.signs box27873_8_gram34_run0 0 0 3 4 (171401890839400) true = box27873_8_gram34_right := by decide +kernel

private def box27873_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram34_left.bind (run row27873Orientation.signs 13 0xa072709197a47094a741a231a0319031a394a194719491434031))).map Grid.toRows)
private def box27873_8_gram35_run0 : Option (Grid 12) := box27873_8_gram35_run0Rows.map Grid.ofRows
private theorem box27873_8_gram35_run0_eq : (box27873_8_gram34_left.bind (run row27873Orientation.signs 13 0xa072709197a47094a741a231a0319031a394a194719491434031)) = box27873_8_gram35_run0 := by decide +kernel

private theorem box27873_8_gram35_run : box27873_8_gram34_left.bind (run row27873Orientation.signs 13 0xa072709197a47094a741a231a0319031a394a194719491434031) = box27873_8_gram35_run0 :=
  box27873_8_gram35_run0_eq

def box27873_8_gram35 : Tree 12 := .close 13 0xa072709197a47094a741a231a0319031a394a194719491434031
private theorem box27873_8_gram35_checked : box27873_8_gram35.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram34_left = true :=
  Tree.checkToFrom_close_eq box27873_8_gram35_run (by decide +kernel)

private def box27873_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_8_gram34_right.bind (run row27873Orientation.signs 2 0x41939143))).map Grid.toRows)
private def box27873_8_gram36_run0 : Option (Grid 12) := box27873_8_gram36_run0Rows.map Grid.ofRows
private theorem box27873_8_gram36_run0_eq : (box27873_8_gram34_right.bind (run row27873Orientation.signs 2 0x41939143)) = box27873_8_gram36_run0 := by decide +kernel

private theorem box27873_8_gram36_run : box27873_8_gram34_right.bind (run row27873Orientation.signs 2 0x41939143) = box27873_8_gram36_run0 :=
  box27873_8_gram36_run0_eq

def box27873_8_gram36 : Tree 12 := .close 2 0x41939143
private theorem box27873_8_gram36_checked : box27873_8_gram36.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram34_right = true :=
  Tree.checkToFrom_close_eq box27873_8_gram36_run (by decide +kernel)

def box27873_8_gram34 : Tree 12 := .split 1 0x9174 3 4 (171401890839400) box27873_8_gram35 box27873_8_gram36
private theorem box27873_8_gram34_checked : box27873_8_gram34.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box27873_8_gram34_run box27873_8_gram34_left_eq box27873_8_gram34_right_eq box27873_8_gram35_checked box27873_8_gram36_checked

def box27873_8_gram20 : Tree 12 := .split 0 0x0 1 7 (-81459693637350) box27873_8_gram21 box27873_8_gram34
private theorem box27873_8_gram20_checked : box27873_8_gram20.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27873_8_gram20_run box27873_8_gram20_left_eq box27873_8_gram20_right_eq box27873_8_gram21_checked box27873_8_gram34_checked

def box27873_8_gram0 : Tree 12 := .split 20 0x2130321085b143512130321054b121303210b18484b1b781b1842130321084b77094a04121303210 3 4 (135690975377893) box27873_8_gram1 box27873_8_gram20
private theorem box27873_8_gram0_checked : box27873_8_gram0.checkToFrom row27873Orientation.signs (fun _ => false) box27873_8_start = true :=
  Tree.checkToFrom_split_eq box27873_8_gram0_run box27873_8_gram0_left_eq box27873_8_gram0_right_eq box27873_8_gram1_checked box27873_8_gram20_checked

def box27873_8 : CoherenceTree 12 := .box box27873_8_gram0

theorem box27873_8_checked : box27873_8.withAngles row27873Pattern row27873Orientation.signs row27873Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27873Pattern) (s := row27873Orientation.signs) (cuts := row27873Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27873_8_gram0)
    box27873_8_start_eq box27873_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
