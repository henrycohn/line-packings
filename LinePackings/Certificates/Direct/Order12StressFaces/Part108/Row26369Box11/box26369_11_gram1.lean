module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box11.Bounds

/-! # Gram checks for row 26369 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26369_11_gram1_run : box26369_11_gram0_left.bind (run row26369Orientation.signs 0 0x0) = box26369_11_gram0_left :=
  run_from_zero row26369Orientation.signs 0 box26369_11_gram0_left

private def box26369_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram0_left 0 0 4 7 (-116858542213403) false).map Grid.toRows)
private def box26369_11_gram1_left : Option (Grid 12) := box26369_11_gram1_leftRows.map Grid.ofRows
private theorem box26369_11_gram1_left_eq : splitChild? row26369Orientation.signs box26369_11_gram0_left 0 0 4 7 (-116858542213403) false = box26369_11_gram1_left := by decide +kernel

private def box26369_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram0_left 0 0 4 7 (-116858542213403) true).map Grid.toRows)
private def box26369_11_gram1_right : Option (Grid 12) := box26369_11_gram1_rightRows.map Grid.ofRows
private theorem box26369_11_gram1_right_eq : splitChild? row26369Orientation.signs box26369_11_gram0_left 0 0 4 7 (-116858542213403) true = box26369_11_gram1_right := by decide +kernel

private def box26369_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram1_left.bind (run row26369Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26369_11_gram2_run0 : Option (Grid 12) := box26369_11_gram2_run0Rows.map Grid.ofRows
private theorem box26369_11_gram2_run0_eq : (box26369_11_gram1_left.bind (run row26369Orientation.signs 1 0x7340)) = box26369_11_gram2_run0 := by decide +kernel

private theorem box26369_11_gram2_run : box26369_11_gram1_left.bind (run row26369Orientation.signs 1 0x7340) = box26369_11_gram2_run0 :=
  box26369_11_gram2_run0_eq

private def box26369_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram2_run0 0 0 0 7 (71177256309250) false).map Grid.toRows)
private def box26369_11_gram2_left : Option (Grid 12) := box26369_11_gram2_leftRows.map Grid.ofRows
private theorem box26369_11_gram2_left_eq : splitChild? row26369Orientation.signs box26369_11_gram2_run0 0 0 0 7 (71177256309250) false = box26369_11_gram2_left := by decide +kernel

private def box26369_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram2_run0 0 0 0 7 (71177256309250) true).map Grid.toRows)
private def box26369_11_gram2_right : Option (Grid 12) := box26369_11_gram2_rightRows.map Grid.ofRows
private theorem box26369_11_gram2_right_eq : splitChild? row26369Orientation.signs box26369_11_gram2_run0 0 0 0 7 (71177256309250) true = box26369_11_gram2_right := by decide +kernel

private def box26369_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram2_left.bind (run row26369Orientation.signs 8 0x70949074907270417194714074307130))).map Grid.toRows)
private def box26369_11_gram3_run0 : Option (Grid 12) := box26369_11_gram3_run0Rows.map Grid.ofRows
private theorem box26369_11_gram3_run0_eq : (box26369_11_gram2_left.bind (run row26369Orientation.signs 8 0x70949074907270417194714074307130)) = box26369_11_gram3_run0 := by decide +kernel

private theorem box26369_11_gram3_run : box26369_11_gram2_left.bind (run row26369Orientation.signs 8 0x70949074907270417194714074307130) = box26369_11_gram3_run0 :=
  box26369_11_gram3_run0_eq

def box26369_11_gram3 : Tree 12 := .close 8 0x70949074907270417194714074307130
private theorem box26369_11_gram3_checked : box26369_11_gram3.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box26369_11_gram3_run (by decide +kernel)

private def box26369_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram2_right.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_11_gram4_run0 : Option (Grid 12) := box26369_11_gram4_run0Rows.map Grid.ofRows
private theorem box26369_11_gram4_run0_eq : (box26369_11_gram2_right.bind (run row26369Orientation.signs 1 0x7130)) = box26369_11_gram4_run0 := by decide +kernel

private theorem box26369_11_gram4_run : box26369_11_gram2_right.bind (run row26369Orientation.signs 1 0x7130) = box26369_11_gram4_run0 :=
  box26369_11_gram4_run0_eq

private def box26369_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram4_run0 0 0 4 7 (-158004723501123) false).map Grid.toRows)
private def box26369_11_gram4_left : Option (Grid 12) := box26369_11_gram4_leftRows.map Grid.ofRows
private theorem box26369_11_gram4_left_eq : splitChild? row26369Orientation.signs box26369_11_gram4_run0 0 0 4 7 (-158004723501123) false = box26369_11_gram4_left := by decide +kernel

private def box26369_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram4_run0 0 0 4 7 (-158004723501123) true).map Grid.toRows)
private def box26369_11_gram4_right : Option (Grid 12) := box26369_11_gram4_rightRows.map Grid.ofRows
private theorem box26369_11_gram4_right_eq : splitChild? row26369Orientation.signs box26369_11_gram4_run0 0 0 4 7 (-158004723501123) true = box26369_11_gram4_right := by decide +kernel

private def box26369_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340))).map Grid.toRows)
private def box26369_11_gram5_run0 : Option (Grid 12) := box26369_11_gram5_run0Rows.map Grid.ofRows
private theorem box26369_11_gram5_run0_eq : (box26369_11_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340)) = box26369_11_gram5_run0 := by decide +kernel

private theorem box26369_11_gram5_run : box26369_11_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340) = box26369_11_gram5_run0 :=
  box26369_11_gram5_run0_eq

def box26369_11_gram5 : Tree 12 := .close 5 0x71959184759384737340
private theorem box26369_11_gram5_checked : box26369_11_gram5.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box26369_11_gram5_run (by decide +kernel)

private def box26369_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram4_right.bind (run row26369Orientation.signs 5 0x70949072924090744270))).map Grid.toRows)
private def box26369_11_gram6_run0 : Option (Grid 12) := box26369_11_gram6_run0Rows.map Grid.ofRows
private theorem box26369_11_gram6_run0_eq : (box26369_11_gram4_right.bind (run row26369Orientation.signs 5 0x70949072924090744270)) = box26369_11_gram6_run0 := by decide +kernel

private theorem box26369_11_gram6_run : box26369_11_gram4_right.bind (run row26369Orientation.signs 5 0x70949072924090744270) = box26369_11_gram6_run0 :=
  box26369_11_gram6_run0_eq

def box26369_11_gram6 : Tree 12 := .close 5 0x70949072924090744270
private theorem box26369_11_gram6_checked : box26369_11_gram6.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box26369_11_gram6_run (by decide +kernel)

def box26369_11_gram4 : Tree 12 := .split 1 0x7130 4 7 (-158004723501123) box26369_11_gram5 box26369_11_gram6
private theorem box26369_11_gram4_checked : box26369_11_gram4.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box26369_11_gram4_run box26369_11_gram4_left_eq box26369_11_gram4_right_eq box26369_11_gram5_checked box26369_11_gram6_checked

def box26369_11_gram2 : Tree 12 := .split 1 0x7340 0 7 (71177256309250) box26369_11_gram3 box26369_11_gram4
private theorem box26369_11_gram2_checked : box26369_11_gram2.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box26369_11_gram2_run box26369_11_gram2_left_eq box26369_11_gram2_right_eq box26369_11_gram3_checked box26369_11_gram4_checked

private theorem box26369_11_gram7_run : box26369_11_gram1_right.bind (run row26369Orientation.signs 0 0x0) = box26369_11_gram1_right :=
  run_from_zero row26369Orientation.signs 0 box26369_11_gram1_right

private def box26369_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram1_right 0 0 4 7 (-71177256309251) false).map Grid.toRows)
private def box26369_11_gram7_left : Option (Grid 12) := box26369_11_gram7_leftRows.map Grid.ofRows
private theorem box26369_11_gram7_left_eq : splitChild? row26369Orientation.signs box26369_11_gram1_right 0 0 4 7 (-71177256309251) false = box26369_11_gram7_left := by decide +kernel

private def box26369_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram1_right 0 0 4 7 (-71177256309251) true).map Grid.toRows)
private def box26369_11_gram7_right : Option (Grid 12) := box26369_11_gram7_rightRows.map Grid.ofRows
private theorem box26369_11_gram7_right_eq : splitChild? row26369Orientation.signs box26369_11_gram1_right 0 0 4 7 (-71177256309251) true = box26369_11_gram7_right := by decide +kernel

private def box26369_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram7_left.bind (run row26369Orientation.signs 4 0x7041713071947340))).map Grid.toRows)
private def box26369_11_gram8_run0 : Option (Grid 12) := box26369_11_gram8_run0Rows.map Grid.ofRows
private theorem box26369_11_gram8_run0_eq : (box26369_11_gram7_left.bind (run row26369Orientation.signs 4 0x7041713071947340)) = box26369_11_gram8_run0 := by decide +kernel

private theorem box26369_11_gram8_run : box26369_11_gram7_left.bind (run row26369Orientation.signs 4 0x7041713071947340) = box26369_11_gram8_run0 :=
  box26369_11_gram8_run0_eq

private def box26369_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram8_run0 0 0 0 7 (74077263346410) false).map Grid.toRows)
private def box26369_11_gram8_left : Option (Grid 12) := box26369_11_gram8_leftRows.map Grid.ofRows
private theorem box26369_11_gram8_left_eq : splitChild? row26369Orientation.signs box26369_11_gram8_run0 0 0 0 7 (74077263346410) false = box26369_11_gram8_left := by decide +kernel

private def box26369_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram8_run0 0 0 0 7 (74077263346410) true).map Grid.toRows)
private def box26369_11_gram8_right : Option (Grid 12) := box26369_11_gram8_rightRows.map Grid.ofRows
private theorem box26369_11_gram8_right_eq : splitChild? row26369Orientation.signs box26369_11_gram8_run0 0 0 0 7 (74077263346410) true = box26369_11_gram8_right := by decide +kernel

private def box26369_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram8_left.bind (run row26369Orientation.signs 5 0x71949154547175417140))).map Grid.toRows)
private def box26369_11_gram9_run0 : Option (Grid 12) := box26369_11_gram9_run0Rows.map Grid.ofRows
private theorem box26369_11_gram9_run0_eq : (box26369_11_gram8_left.bind (run row26369Orientation.signs 5 0x71949154547175417140)) = box26369_11_gram9_run0 := by decide +kernel

private theorem box26369_11_gram9_run : box26369_11_gram8_left.bind (run row26369Orientation.signs 5 0x71949154547175417140) = box26369_11_gram9_run0 :=
  box26369_11_gram9_run0_eq

def box26369_11_gram9 : Tree 12 := .close 5 0x71949154547175417140
private theorem box26369_11_gram9_checked : box26369_11_gram9.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box26369_11_gram9_run (by decide +kernel)

private theorem box26369_11_gram10_run : box26369_11_gram8_right.bind (run row26369Orientation.signs 0 0x0) = box26369_11_gram8_right :=
  run_from_zero row26369Orientation.signs 0 box26369_11_gram8_right

private def box26369_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram8_right 0 0 4 7 (-94017899261327) false).map Grid.toRows)
private def box26369_11_gram10_left : Option (Grid 12) := box26369_11_gram10_leftRows.map Grid.ofRows
private theorem box26369_11_gram10_left_eq : splitChild? row26369Orientation.signs box26369_11_gram8_right 0 0 4 7 (-94017899261327) false = box26369_11_gram10_left := by decide +kernel

private def box26369_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram8_right 0 0 4 7 (-94017899261327) true).map Grid.toRows)
private def box26369_11_gram10_right : Option (Grid 12) := box26369_11_gram10_rightRows.map Grid.ofRows
private theorem box26369_11_gram10_right_eq : splitChild? row26369Orientation.signs box26369_11_gram8_right 0 0 4 7 (-94017899261327) true = box26369_11_gram10_right := by decide +kernel

private def box26369_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram10_left.bind (run row26369Orientation.signs 4 0x9072924090744270))).map Grid.toRows)
private def box26369_11_gram11_run0 : Option (Grid 12) := box26369_11_gram11_run0Rows.map Grid.ofRows
private theorem box26369_11_gram11_run0_eq : (box26369_11_gram10_left.bind (run row26369Orientation.signs 4 0x9072924090744270)) = box26369_11_gram11_run0 := by decide +kernel

private theorem box26369_11_gram11_run : box26369_11_gram10_left.bind (run row26369Orientation.signs 4 0x9072924090744270) = box26369_11_gram11_run0 :=
  box26369_11_gram11_run0_eq

def box26369_11_gram11 : Tree 12 := .close 4 0x9072924090744270
private theorem box26369_11_gram11_checked : box26369_11_gram11.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box26369_11_gram11_run (by decide +kernel)

private def box26369_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram10_right.bind (run row26369Orientation.signs 9 0x907490727041924071949274907442707140))).map Grid.toRows)
private def box26369_11_gram12_run0 : Option (Grid 12) := box26369_11_gram12_run0Rows.map Grid.ofRows
private theorem box26369_11_gram12_run0_eq : (box26369_11_gram10_right.bind (run row26369Orientation.signs 9 0x907490727041924071949274907442707140)) = box26369_11_gram12_run0 := by decide +kernel

private theorem box26369_11_gram12_run : box26369_11_gram10_right.bind (run row26369Orientation.signs 9 0x907490727041924071949274907442707140) = box26369_11_gram12_run0 :=
  box26369_11_gram12_run0_eq

def box26369_11_gram12 : Tree 12 := .close 9 0x907490727041924071949274907442707140
private theorem box26369_11_gram12_checked : box26369_11_gram12.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box26369_11_gram12_run (by decide +kernel)

def box26369_11_gram10 : Tree 12 := .split 0 0x0 4 7 (-94017899261327) box26369_11_gram11 box26369_11_gram12
private theorem box26369_11_gram10_checked : box26369_11_gram10.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box26369_11_gram10_run box26369_11_gram10_left_eq box26369_11_gram10_right_eq box26369_11_gram11_checked box26369_11_gram12_checked

def box26369_11_gram8 : Tree 12 := .split 4 0x7041713071947340 0 7 (74077263346410) box26369_11_gram9 box26369_11_gram10
private theorem box26369_11_gram8_checked : box26369_11_gram8.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box26369_11_gram8_run box26369_11_gram8_left_eq box26369_11_gram8_right_eq box26369_11_gram9_checked box26369_11_gram10_checked

private def box26369_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram7_right.bind (run row26369Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26369_11_gram13_run0 : Option (Grid 12) := box26369_11_gram13_run0Rows.map Grid.ofRows
private theorem box26369_11_gram13_run0_eq : (box26369_11_gram7_right.bind (run row26369Orientation.signs 1 0x7340)) = box26369_11_gram13_run0 := by decide +kernel

private theorem box26369_11_gram13_run : box26369_11_gram7_right.bind (run row26369Orientation.signs 1 0x7340) = box26369_11_gram13_run0 :=
  box26369_11_gram13_run0_eq

private def box26369_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram13_run0 0 0 0 7 (71177256309250) false).map Grid.toRows)
private def box26369_11_gram13_left : Option (Grid 12) := box26369_11_gram13_leftRows.map Grid.ofRows
private theorem box26369_11_gram13_left_eq : splitChild? row26369Orientation.signs box26369_11_gram13_run0 0 0 0 7 (71177256309250) false = box26369_11_gram13_left := by decide +kernel

private def box26369_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram13_run0 0 0 0 7 (71177256309250) true).map Grid.toRows)
private def box26369_11_gram13_right : Option (Grid 12) := box26369_11_gram13_rightRows.map Grid.ofRows
private theorem box26369_11_gram13_right_eq : splitChild? row26369Orientation.signs box26369_11_gram13_run0 0 0 0 7 (71177256309250) true = box26369_11_gram13_right := by decide +kernel

private def box26369_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram13_left.bind (run row26369Orientation.signs 26 0x72939273937292414270327073407320321091749283827370627642602142302130732032102130321021743270734071407130))).map Grid.toRows)
private def box26369_11_gram14_run0 : Option (Grid 12) := box26369_11_gram14_run0Rows.map Grid.ofRows
private theorem box26369_11_gram14_run0_eq : (box26369_11_gram13_left.bind (run row26369Orientation.signs 26 0x72939273937292414270327073407320321091749283827370627642602142302130732032102130321021743270734071407130)) = box26369_11_gram14_run0 := by decide +kernel

private theorem box26369_11_gram14_run : box26369_11_gram13_left.bind (run row26369Orientation.signs 26 0x72939273937292414270327073407320321091749283827370627642602142302130732032102130321021743270734071407130) = box26369_11_gram14_run0 :=
  box26369_11_gram14_run0_eq

def box26369_11_gram14 : Tree 12 := .close 26 0x72939273937292414270327073407320321091749283827370627642602142302130732032102130321021743270734071407130
private theorem box26369_11_gram14_checked : box26369_11_gram14.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box26369_11_gram14_run (by decide +kernel)

private def box26369_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram13_right.bind (run row26369Orientation.signs 2 0x21747130))).map Grid.toRows)
private def box26369_11_gram15_run0 : Option (Grid 12) := box26369_11_gram15_run0Rows.map Grid.ofRows
private theorem box26369_11_gram15_run0_eq : (box26369_11_gram13_right.bind (run row26369Orientation.signs 2 0x21747130)) = box26369_11_gram15_run0 := by decide +kernel

private theorem box26369_11_gram15_run : box26369_11_gram13_right.bind (run row26369Orientation.signs 2 0x21747130) = box26369_11_gram15_run0 :=
  box26369_11_gram15_run0_eq

private def box26369_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram15_run0 0 0 4 7 (-48336613357175) false).map Grid.toRows)
private def box26369_11_gram15_left : Option (Grid 12) := box26369_11_gram15_leftRows.map Grid.ofRows
private theorem box26369_11_gram15_left_eq : splitChild? row26369Orientation.signs box26369_11_gram15_run0 0 0 4 7 (-48336613357175) false = box26369_11_gram15_left := by decide +kernel

private def box26369_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram15_run0 0 0 4 7 (-48336613357175) true).map Grid.toRows)
private def box26369_11_gram15_right : Option (Grid 12) := box26369_11_gram15_rightRows.map Grid.ofRows
private theorem box26369_11_gram15_right_eq : splitChild? row26369Orientation.signs box26369_11_gram15_run0 0 0 4 7 (-48336613357175) true = box26369_11_gram15_right := by decide +kernel

private def box26369_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram15_left.bind (run row26369Orientation.signs 32 0x9430931091a59074a98290728271714021303210a1877194927442717041a821427032707140913021303210a19571947094a18290728271734132707140913021303210719470949274907242717341427032707140913021307194709492749072427173414270327071409130213032107194709492749072427173414270327071409130213032109274907242717341704121307194927491744271427032707340714073417041719491747140))).map Grid.toRows)
private def box26369_11_gram16_run0 : Option (Grid 12) := box26369_11_gram16_run0Rows.map Grid.ofRows
private theorem box26369_11_gram16_run0_eq : (box26369_11_gram15_left.bind (run row26369Orientation.signs 32 0x9430931091a59074a98290728271714021303210a1877194927442717041a821427032707140913021303210a19571947094a18290728271734132707140913021303210719470949274907242717341427032707140913021307194709492749072427173414270327071409130213032107194709492749072427173414270327071409130213032109274907242717341704121307194927491744271427032707340714073417041719491747140)) = box26369_11_gram16_run0 := by decide +kernel

private def box26369_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram16_run0.bind (run row26369Orientation.signs 32 0x9430931091a59074a98290728271714021303210a1877194927442717041a821427032707140913021303210a19571947094a182907282717341327071409130213032107194709492749072427173414270327071409130213071947094927490724271734142703270714091302130))).map Grid.toRows)
private def box26369_11_gram16_run32 : Option (Grid 12) := box26369_11_gram16_run32Rows.map Grid.ofRows
private theorem box26369_11_gram16_run32_eq : (box26369_11_gram16_run0.bind (run row26369Orientation.signs 32 0x9430931091a59074a98290728271714021303210a1877194927442717041a821427032707140913021303210a19571947094a182907282717341327071409130213032107194709492749072427173414270327071409130213071947094927490724271734142703270714091302130)) = box26369_11_gram16_run32 := by decide +kernel

private def box26369_11_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram16_run32.bind (run row26369Orientation.signs 24 0x9430931091a59074a98290728271714021303210a1877194927442717041a821427032707140913021303210a1957194))).map Grid.toRows)
private def box26369_11_gram16_run64 : Option (Grid 12) := box26369_11_gram16_run64Rows.map Grid.ofRows
private theorem box26369_11_gram16_run64_eq : (box26369_11_gram16_run32.bind (run row26369Orientation.signs 24 0x9430931091a59074a98290728271714021303210a1877194927442717041a821427032707140913021303210a1957194)) = box26369_11_gram16_run64 := by decide +kernel

private theorem box26369_11_gram16_run : box26369_11_gram15_left.bind (run row26369Orientation.signs 88 0x9430931091a59074a98290728271714021303210a1877194927442717041a821427032707140913021303210a19571947094a18290728271734132707140913021303210719470949274907242717341427032707140913021307194709492749072427173414270327071409130213032107194709492749072427173414270327071409130213032109274907242717341704121307194927491744271427032707340714073417041719491747140) = box26369_11_gram16_run64 :=
  run_from_eq row26369Orientation.signs 32 56 0x9430931091a59074a98290728271714021303210a1877194927442717041a821427032707140913021303210a19571947094a18290728271734132707140913021303210719470949274907242717341427032707140913021307194709492749072427173414270327071409130213032107194709492749072427173414270327071409130213032109274907242717341704121307194927491744271427032707340714073417041719491747140 box26369_11_gram16_run0_eq (run_from_eq row26369Orientation.signs 32 24 0x9430931091a59074a98290728271714021303210a1877194927442717041a821427032707140913021303210a19571947094a182907282717341327071409130213032107194709492749072427173414270327071409130213071947094927490724271734142703270714091302130 box26369_11_gram16_run32_eq (box26369_11_gram16_run64_eq))

def box26369_11_gram16 : Tree 12 := .close 88 0x9430931091a59074a98290728271714021303210a1877194927442717041a821427032707140913021303210a19571947094a18290728271734132707140913021303210719470949274907242717341427032707140913021307194709492749072427173414270327071409130213032107194709492749072427173414270327071409130213032109274907242717341704121307194927491744271427032707340714073417041719491747140
private theorem box26369_11_gram16_checked : box26369_11_gram16.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box26369_11_gram16_run (by decide +kernel)

private def box26369_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram15_right.bind (run row26369Orientation.signs 23 0x2130321080438470213032108043847021303210927480438470804384702130a195917480734270327073407140))).map Grid.toRows)
private def box26369_11_gram17_run0 : Option (Grid 12) := box26369_11_gram17_run0Rows.map Grid.ofRows
private theorem box26369_11_gram17_run0_eq : (box26369_11_gram15_right.bind (run row26369Orientation.signs 23 0x2130321080438470213032108043847021303210927480438470804384702130a195917480734270327073407140)) = box26369_11_gram17_run0 := by decide +kernel

private theorem box26369_11_gram17_run : box26369_11_gram15_right.bind (run row26369Orientation.signs 23 0x2130321080438470213032108043847021303210927480438470804384702130a195917480734270327073407140) = box26369_11_gram17_run0 :=
  box26369_11_gram17_run0_eq

private def box26369_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram17_run0 0 0 0 7 (94017899261326) false).map Grid.toRows)
private def box26369_11_gram17_left : Option (Grid 12) := box26369_11_gram17_leftRows.map Grid.ofRows
private theorem box26369_11_gram17_left_eq : splitChild? row26369Orientation.signs box26369_11_gram17_run0 0 0 0 7 (94017899261326) false = box26369_11_gram17_left := by decide +kernel

private def box26369_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram17_run0 0 0 0 7 (94017899261326) true).map Grid.toRows)
private def box26369_11_gram17_right : Option (Grid 12) := box26369_11_gram17_rightRows.map Grid.ofRows
private theorem box26369_11_gram17_right_eq : splitChild? row26369Orientation.signs box26369_11_gram17_run0 0 0 0 7 (94017899261326) true = box26369_11_gram17_right := by decide +kernel

private def box26369_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram17_left.bind (run row26369Orientation.signs 32 0xa19591858593a9538143a982a132a951a2518521a32184708270914092302130a310321085a75297a387a187a087917481438043a182907282717541a821847082703270217073407140))).map Grid.toRows)
private def box26369_11_gram18_run0 : Option (Grid 12) := box26369_11_gram18_run0Rows.map Grid.ofRows
private theorem box26369_11_gram18_run0_eq : (box26369_11_gram17_left.bind (run row26369Orientation.signs 32 0xa19591858593a9538143a982a132a951a2518521a32184708270914092302130a310321085a75297a387a187a087917481438043a182907282717541a821847082703270217073407140)) = box26369_11_gram18_run0 := by decide +kernel

private def box26369_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram18_run0.bind (run row26369Orientation.signs 5 0xa19591858593a9538143))).map Grid.toRows)
private def box26369_11_gram18_run32 : Option (Grid 12) := box26369_11_gram18_run32Rows.map Grid.ofRows
private theorem box26369_11_gram18_run32_eq : (box26369_11_gram18_run0.bind (run row26369Orientation.signs 5 0xa19591858593a9538143)) = box26369_11_gram18_run32 := by decide +kernel

private theorem box26369_11_gram18_run : box26369_11_gram17_left.bind (run row26369Orientation.signs 37 0xa19591858593a9538143a982a132a951a2518521a32184708270914092302130a310321085a75297a387a187a087917481438043a182907282717541a821847082703270217073407140) = box26369_11_gram18_run32 :=
  run_from_eq row26369Orientation.signs 32 5 0xa19591858593a9538143a982a132a951a2518521a32184708270914092302130a310321085a75297a387a187a087917481438043a182907282717541a821847082703270217073407140 box26369_11_gram18_run0_eq (box26369_11_gram18_run32_eq)

def box26369_11_gram18 : Tree 12 := .close 37 0xa19591858593a9538143a982a132a951a2518521a32184708270914092302130a310321085a75297a387a187a087917481438043a182907282717541a821847082703270217073407140
private theorem box26369_11_gram18_checked : box26369_11_gram18.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box26369_11_gram18_run (by decide +kernel)

private def box26369_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram17_right.bind (run row26369Orientation.signs 29 0xa19591858593a9538143a9828591a95184708270914091308510509885a7a387a18791a581438043a982a182907282717541a821847082707140))).map Grid.toRows)
private def box26369_11_gram19_run0 : Option (Grid 12) := box26369_11_gram19_run0Rows.map Grid.ofRows
private theorem box26369_11_gram19_run0_eq : (box26369_11_gram17_right.bind (run row26369Orientation.signs 29 0xa19591858593a9538143a9828591a95184708270914091308510509885a7a387a18791a581438043a982a182907282717541a821847082707140)) = box26369_11_gram19_run0 := by decide +kernel

private theorem box26369_11_gram19_run : box26369_11_gram17_right.bind (run row26369Orientation.signs 29 0xa19591858593a9538143a9828591a95184708270914091308510509885a7a387a18791a581438043a982a182907282717541a821847082707140) = box26369_11_gram19_run0 :=
  box26369_11_gram19_run0_eq

def box26369_11_gram19 : Tree 12 := .close 29 0xa19591858593a9538143a9828591a95184708270914091308510509885a7a387a18791a581438043a982a182907282717541a821847082707140
private theorem box26369_11_gram19_checked : box26369_11_gram19.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box26369_11_gram19_run (by decide +kernel)

def box26369_11_gram17 : Tree 12 := .split 23 0x2130321080438470213032108043847021303210927480438470804384702130a195917480734270327073407140 0 7 (94017899261326) box26369_11_gram18 box26369_11_gram19
private theorem box26369_11_gram17_checked : box26369_11_gram17.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box26369_11_gram17_run box26369_11_gram17_left_eq box26369_11_gram17_right_eq box26369_11_gram18_checked box26369_11_gram19_checked

def box26369_11_gram15 : Tree 12 := .split 2 0x21747130 4 7 (-48336613357175) box26369_11_gram16 box26369_11_gram17
private theorem box26369_11_gram15_checked : box26369_11_gram15.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box26369_11_gram15_run box26369_11_gram15_left_eq box26369_11_gram15_right_eq box26369_11_gram16_checked box26369_11_gram17_checked

def box26369_11_gram13 : Tree 12 := .split 1 0x7340 0 7 (71177256309250) box26369_11_gram14 box26369_11_gram15
private theorem box26369_11_gram13_checked : box26369_11_gram13.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box26369_11_gram13_run box26369_11_gram13_left_eq box26369_11_gram13_right_eq box26369_11_gram14_checked box26369_11_gram15_checked

def box26369_11_gram7 : Tree 12 := .split 0 0x0 4 7 (-71177256309251) box26369_11_gram8 box26369_11_gram13
private theorem box26369_11_gram7_checked : box26369_11_gram7.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box26369_11_gram7_run box26369_11_gram7_left_eq box26369_11_gram7_right_eq box26369_11_gram8_checked box26369_11_gram13_checked

def box26369_11_gram1 : Tree 12 := .split 0 0x0 4 7 (-116858542213403) box26369_11_gram2 box26369_11_gram7
theorem box26369_11_gram1_checked : box26369_11_gram1.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box26369_11_gram1_run box26369_11_gram1_left_eq box26369_11_gram1_right_eq box26369_11_gram2_checked box26369_11_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
