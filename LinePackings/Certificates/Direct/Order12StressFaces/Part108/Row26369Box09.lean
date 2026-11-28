module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26369 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26369_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26369Pattern row26369Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box26369_9_start : Option (Grid 12) := box26369_9_startRows.map Grid.ofRows
private theorem box26369_9_start_eq : (some (angleStart row26369Pattern row26369Cuts (207112806300908, 207482242207841))) = box26369_9_start := by decide +kernel

private def box26369_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_start.bind (run row26369Orientation.signs 6 0x549391539043a8b242312160))).map Grid.toRows)
private def box26369_9_gram0_run0 : Option (Grid 12) := box26369_9_gram0_run0Rows.map Grid.ofRows
private theorem box26369_9_gram0_run0_eq : (box26369_9_start.bind (run row26369Orientation.signs 6 0x549391539043a8b242312160)) = box26369_9_gram0_run0 := by decide +kernel

private theorem box26369_9_gram0_run : box26369_9_start.bind (run row26369Orientation.signs 6 0x549391539043a8b242312160) = box26369_9_gram0_run0 :=
  box26369_9_gram0_run0_eq

private def box26369_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram0_run0 0 0 0 7 (115399824534877) false).map Grid.toRows)
private def box26369_9_gram0_left : Option (Grid 12) := box26369_9_gram0_leftRows.map Grid.ofRows
private theorem box26369_9_gram0_left_eq : splitChild? row26369Orientation.signs box26369_9_gram0_run0 0 0 0 7 (115399824534877) false = box26369_9_gram0_left := by decide +kernel

private def box26369_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram0_run0 0 0 0 7 (115399824534877) true).map Grid.toRows)
private def box26369_9_gram0_right : Option (Grid 12) := box26369_9_gram0_rightRows.map Grid.ofRows
private theorem box26369_9_gram0_right_eq : splitChild? row26369Orientation.signs box26369_9_gram0_run0 0 0 0 7 (115399824534877) true = box26369_9_gram0_right := by decide +kernel

private theorem box26369_9_gram1_run : box26369_9_gram0_left.bind (run row26369Orientation.signs 0 0x0) = box26369_9_gram0_left :=
  run_from_zero row26369Orientation.signs 0 box26369_9_gram0_left

private def box26369_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram0_left 0 0 4 7 (-115399824534878) false).map Grid.toRows)
private def box26369_9_gram1_left : Option (Grid 12) := box26369_9_gram1_leftRows.map Grid.ofRows
private theorem box26369_9_gram1_left_eq : splitChild? row26369Orientation.signs box26369_9_gram0_left 0 0 4 7 (-115399824534878) false = box26369_9_gram1_left := by decide +kernel

private def box26369_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram0_left 0 0 4 7 (-115399824534878) true).map Grid.toRows)
private def box26369_9_gram1_right : Option (Grid 12) := box26369_9_gram1_rightRows.map Grid.ofRows
private theorem box26369_9_gram1_right_eq : splitChild? row26369Orientation.signs box26369_9_gram0_left 0 0 4 7 (-115399824534878) true = box26369_9_gram1_right := by decide +kernel

private def box26369_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram1_left.bind (run row26369Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26369_9_gram2_run0 : Option (Grid 12) := box26369_9_gram2_run0Rows.map Grid.ofRows
private theorem box26369_9_gram2_run0_eq : (box26369_9_gram1_left.bind (run row26369Orientation.signs 1 0x7340)) = box26369_9_gram2_run0 := by decide +kernel

private theorem box26369_9_gram2_run : box26369_9_gram1_left.bind (run row26369Orientation.signs 1 0x7340) = box26369_9_gram2_run0 :=
  box26369_9_gram2_run0_eq

private def box26369_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram2_run0 0 0 0 7 (69358615698395) false).map Grid.toRows)
private def box26369_9_gram2_left : Option (Grid 12) := box26369_9_gram2_leftRows.map Grid.ofRows
private theorem box26369_9_gram2_left_eq : splitChild? row26369Orientation.signs box26369_9_gram2_run0 0 0 0 7 (69358615698395) false = box26369_9_gram2_left := by decide +kernel

private def box26369_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram2_run0 0 0 0 7 (69358615698395) true).map Grid.toRows)
private def box26369_9_gram2_right : Option (Grid 12) := box26369_9_gram2_rightRows.map Grid.ofRows
private theorem box26369_9_gram2_right_eq : splitChild? row26369Orientation.signs box26369_9_gram2_run0 0 0 0 7 (69358615698395) true = box26369_9_gram2_right := by decide +kernel

private def box26369_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram2_left.bind (run row26369Orientation.signs 6 0x71a5a195a975759373407130))).map Grid.toRows)
private def box26369_9_gram3_run0 : Option (Grid 12) := box26369_9_gram3_run0Rows.map Grid.ofRows
private theorem box26369_9_gram3_run0_eq : (box26369_9_gram2_left.bind (run row26369Orientation.signs 6 0x71a5a195a975759373407130)) = box26369_9_gram3_run0 := by decide +kernel

private theorem box26369_9_gram3_run : box26369_9_gram2_left.bind (run row26369Orientation.signs 6 0x71a5a195a975759373407130) = box26369_9_gram3_run0 :=
  box26369_9_gram3_run0_eq

def box26369_9_gram3 : Tree 12 := .close 6 0x71a5a195a975759373407130
private theorem box26369_9_gram3_checked : box26369_9_gram3.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box26369_9_gram3_run (by decide +kernel)

private def box26369_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram2_right.bind (run row26369Orientation.signs 2 0x71309072))).map Grid.toRows)
private def box26369_9_gram4_run0 : Option (Grid 12) := box26369_9_gram4_run0Rows.map Grid.ofRows
private theorem box26369_9_gram4_run0_eq : (box26369_9_gram2_right.bind (run row26369Orientation.signs 2 0x71309072)) = box26369_9_gram4_run0 := by decide +kernel

private theorem box26369_9_gram4_run : box26369_9_gram2_right.bind (run row26369Orientation.signs 2 0x71309072) = box26369_9_gram4_run0 :=
  box26369_9_gram4_run0_eq

private def box26369_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram4_run0 0 0 4 7 (-158439324885670) false).map Grid.toRows)
private def box26369_9_gram4_left : Option (Grid 12) := box26369_9_gram4_leftRows.map Grid.ofRows
private theorem box26369_9_gram4_left_eq : splitChild? row26369Orientation.signs box26369_9_gram4_run0 0 0 4 7 (-158439324885670) false = box26369_9_gram4_left := by decide +kernel

private def box26369_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram4_run0 0 0 4 7 (-158439324885670) true).map Grid.toRows)
private def box26369_9_gram4_right : Option (Grid 12) := box26369_9_gram4_rightRows.map Grid.ofRows
private theorem box26369_9_gram4_right_eq : splitChild? row26369Orientation.signs box26369_9_gram4_run0 0 0 4 7 (-158439324885670) true = box26369_9_gram4_right := by decide +kernel

private def box26369_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340))).map Grid.toRows)
private def box26369_9_gram5_run0 : Option (Grid 12) := box26369_9_gram5_run0Rows.map Grid.ofRows
private theorem box26369_9_gram5_run0_eq : (box26369_9_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340)) = box26369_9_gram5_run0 := by decide +kernel

private theorem box26369_9_gram5_run : box26369_9_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340) = box26369_9_gram5_run0 :=
  box26369_9_gram5_run0_eq

def box26369_9_gram5 : Tree 12 := .close 5 0x71959184759384737340
private theorem box26369_9_gram5_checked : box26369_9_gram5.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box26369_9_gram5_run (by decide +kernel)

private def box26369_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram4_right.bind (run row26369Orientation.signs 6 0x907292707094927490744270))).map Grid.toRows)
private def box26369_9_gram6_run0 : Option (Grid 12) := box26369_9_gram6_run0Rows.map Grid.ofRows
private theorem box26369_9_gram6_run0_eq : (box26369_9_gram4_right.bind (run row26369Orientation.signs 6 0x907292707094927490744270)) = box26369_9_gram6_run0 := by decide +kernel

private theorem box26369_9_gram6_run : box26369_9_gram4_right.bind (run row26369Orientation.signs 6 0x907292707094927490744270) = box26369_9_gram6_run0 :=
  box26369_9_gram6_run0_eq

def box26369_9_gram6 : Tree 12 := .close 6 0x907292707094927490744270
private theorem box26369_9_gram6_checked : box26369_9_gram6.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box26369_9_gram6_run (by decide +kernel)

def box26369_9_gram4 : Tree 12 := .split 2 0x71309072 4 7 (-158439324885670) box26369_9_gram5 box26369_9_gram6
private theorem box26369_9_gram4_checked : box26369_9_gram4.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box26369_9_gram4_run box26369_9_gram4_left_eq box26369_9_gram4_right_eq box26369_9_gram5_checked box26369_9_gram6_checked

def box26369_9_gram2 : Tree 12 := .split 1 0x7340 0 7 (69358615698395) box26369_9_gram3 box26369_9_gram4
private theorem box26369_9_gram2_checked : box26369_9_gram2.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box26369_9_gram2_run box26369_9_gram2_left_eq box26369_9_gram2_right_eq box26369_9_gram3_checked box26369_9_gram4_checked

private theorem box26369_9_gram7_run : box26369_9_gram1_right.bind (run row26369Orientation.signs 0 0x0) = box26369_9_gram1_right :=
  run_from_zero row26369Orientation.signs 0 box26369_9_gram1_right

private def box26369_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram1_right 0 0 4 7 (-69358615698396) false).map Grid.toRows)
private def box26369_9_gram7_left : Option (Grid 12) := box26369_9_gram7_leftRows.map Grid.ofRows
private theorem box26369_9_gram7_left_eq : splitChild? row26369Orientation.signs box26369_9_gram1_right 0 0 4 7 (-69358615698396) false = box26369_9_gram7_left := by decide +kernel

private def box26369_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram1_right 0 0 4 7 (-69358615698396) true).map Grid.toRows)
private def box26369_9_gram7_right : Option (Grid 12) := box26369_9_gram7_rightRows.map Grid.ofRows
private theorem box26369_9_gram7_right_eq : splitChild? row26369Orientation.signs box26369_9_gram1_right 0 0 4 7 (-69358615698396) true = box26369_9_gram7_right := by decide +kernel

private def box26369_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram7_left.bind (run row26369Orientation.signs 8 0x70417140704171307041713071947340))).map Grid.toRows)
private def box26369_9_gram8_run0 : Option (Grid 12) := box26369_9_gram8_run0Rows.map Grid.ofRows
private theorem box26369_9_gram8_run0_eq : (box26369_9_gram7_left.bind (run row26369Orientation.signs 8 0x70417140704171307041713071947340)) = box26369_9_gram8_run0 := by decide +kernel

private theorem box26369_9_gram8_run : box26369_9_gram7_left.bind (run row26369Orientation.signs 8 0x70417140704171307041713071947340) = box26369_9_gram8_run0 :=
  box26369_9_gram8_run0_eq

private def box26369_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram8_run0 0 0 0 7 (85102309469595) false).map Grid.toRows)
private def box26369_9_gram8_left : Option (Grid 12) := box26369_9_gram8_leftRows.map Grid.ofRows
private theorem box26369_9_gram8_left_eq : splitChild? row26369Orientation.signs box26369_9_gram8_run0 0 0 0 7 (85102309469595) false = box26369_9_gram8_left := by decide +kernel

private def box26369_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram8_run0 0 0 0 7 (85102309469595) true).map Grid.toRows)
private def box26369_9_gram8_right : Option (Grid 12) := box26369_9_gram8_rightRows.map Grid.ofRows
private theorem box26369_9_gram8_right_eq : splitChild? row26369Orientation.signs box26369_9_gram8_run0 0 0 0 7 (85102309469595) true = box26369_9_gram8_right := by decide +kernel

private def box26369_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram8_left.bind (run row26369Orientation.signs 15 0x907292818271704191407140213032107194927490744270327074107310))).map Grid.toRows)
private def box26369_9_gram9_run0 : Option (Grid 12) := box26369_9_gram9_run0Rows.map Grid.ofRows
private theorem box26369_9_gram9_run0_eq : (box26369_9_gram8_left.bind (run row26369Orientation.signs 15 0x907292818271704191407140213032107194927490744270327074107310)) = box26369_9_gram9_run0 := by decide +kernel

private theorem box26369_9_gram9_run : box26369_9_gram8_left.bind (run row26369Orientation.signs 15 0x907292818271704191407140213032107194927490744270327074107310) = box26369_9_gram9_run0 :=
  box26369_9_gram9_run0_eq

def box26369_9_gram9 : Tree 12 := .close 15 0x907292818271704191407140213032107194927490744270327074107310
private theorem box26369_9_gram9_checked : box26369_9_gram9.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box26369_9_gram9_run (by decide +kernel)

private def box26369_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram8_right.bind (run row26369Orientation.signs 1 0x9072))).map Grid.toRows)
private def box26369_9_gram10_run0 : Option (Grid 12) := box26369_9_gram10_run0Rows.map Grid.ofRows
private theorem box26369_9_gram10_run0_eq : (box26369_9_gram8_right.bind (run row26369Orientation.signs 1 0x9072)) = box26369_9_gram10_run0 := by decide +kernel

private theorem box26369_9_gram10_run : box26369_9_gram8_right.bind (run row26369Orientation.signs 1 0x9072) = box26369_9_gram10_run0 :=
  box26369_9_gram10_run0_eq

private def box26369_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram10_run0 0 0 4 7 (-92379220116637) false).map Grid.toRows)
private def box26369_9_gram10_left : Option (Grid 12) := box26369_9_gram10_leftRows.map Grid.ofRows
private theorem box26369_9_gram10_left_eq : splitChild? row26369Orientation.signs box26369_9_gram10_run0 0 0 4 7 (-92379220116637) false = box26369_9_gram10_left := by decide +kernel

private def box26369_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram10_run0 0 0 4 7 (-92379220116637) true).map Grid.toRows)
private def box26369_9_gram10_right : Option (Grid 12) := box26369_9_gram10_rightRows.map Grid.ofRows
private theorem box26369_9_gram10_right_eq : splitChild? row26369Orientation.signs box26369_9_gram10_run0 0 0 4 7 (-92379220116637) true = box26369_9_gram10_right := by decide +kernel

private def box26369_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram10_left.bind (run row26369Orientation.signs 4 0x7410719470949074))).map Grid.toRows)
private def box26369_9_gram11_run0 : Option (Grid 12) := box26369_9_gram11_run0Rows.map Grid.ofRows
private theorem box26369_9_gram11_run0_eq : (box26369_9_gram10_left.bind (run row26369Orientation.signs 4 0x7410719470949074)) = box26369_9_gram11_run0 := by decide +kernel

private theorem box26369_9_gram11_run : box26369_9_gram10_left.bind (run row26369Orientation.signs 4 0x7410719470949074) = box26369_9_gram11_run0 :=
  box26369_9_gram11_run0_eq

def box26369_9_gram11 : Tree 12 := .close 4 0x7410719470949074
private theorem box26369_9_gram11_checked : box26369_9_gram11.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box26369_9_gram11_run (by decide +kernel)

private def box26369_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram10_right.bind (run row26369Orientation.signs 10 0x9821927091402130927490748273427032707340))).map Grid.toRows)
private def box26369_9_gram12_run0 : Option (Grid 12) := box26369_9_gram12_run0Rows.map Grid.ofRows
private theorem box26369_9_gram12_run0_eq : (box26369_9_gram10_right.bind (run row26369Orientation.signs 10 0x9821927091402130927490748273427032707340)) = box26369_9_gram12_run0 := by decide +kernel

private theorem box26369_9_gram12_run : box26369_9_gram10_right.bind (run row26369Orientation.signs 10 0x9821927091402130927490748273427032707340) = box26369_9_gram12_run0 :=
  box26369_9_gram12_run0_eq

def box26369_9_gram12 : Tree 12 := .close 10 0x9821927091402130927490748273427032707340
private theorem box26369_9_gram12_checked : box26369_9_gram12.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box26369_9_gram12_run (by decide +kernel)

def box26369_9_gram10 : Tree 12 := .split 1 0x9072 4 7 (-92379220116637) box26369_9_gram11 box26369_9_gram12
private theorem box26369_9_gram10_checked : box26369_9_gram10.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box26369_9_gram10_run box26369_9_gram10_left_eq box26369_9_gram10_right_eq box26369_9_gram11_checked box26369_9_gram12_checked

def box26369_9_gram8 : Tree 12 := .split 8 0x70417140704171307041713071947340 0 7 (85102309469595) box26369_9_gram9 box26369_9_gram10
private theorem box26369_9_gram8_checked : box26369_9_gram8.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box26369_9_gram8_run box26369_9_gram8_left_eq box26369_9_gram8_right_eq box26369_9_gram9_checked box26369_9_gram10_checked

private theorem box26369_9_gram13_run : box26369_9_gram7_right.bind (run row26369Orientation.signs 0 0x0) = box26369_9_gram7_right :=
  run_from_zero row26369Orientation.signs 0 box26369_9_gram7_right

private def box26369_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram7_right 0 0 0 7 (69358615698395) false).map Grid.toRows)
private def box26369_9_gram13_left : Option (Grid 12) := box26369_9_gram13_leftRows.map Grid.ofRows
private theorem box26369_9_gram13_left_eq : splitChild? row26369Orientation.signs box26369_9_gram7_right 0 0 0 7 (69358615698395) false = box26369_9_gram13_left := by decide +kernel

private def box26369_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram7_right 0 0 0 7 (69358615698395) true).map Grid.toRows)
private def box26369_9_gram13_right : Option (Grid 12) := box26369_9_gram13_rightRows.map Grid.ofRows
private theorem box26369_9_gram13_right_eq : splitChild? row26369Orientation.signs box26369_9_gram7_right 0 0 0 7 (69358615698395) true = box26369_9_gram13_right := by decide +kernel

private def box26369_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram13_left.bind (run row26369Orientation.signs 27 0x907390439372907270429241423142703270734021307420732032109174703292814230713021307320321021303210827032707340))).map Grid.toRows)
private def box26369_9_gram14_run0 : Option (Grid 12) := box26369_9_gram14_run0Rows.map Grid.ofRows
private theorem box26369_9_gram14_run0_eq : (box26369_9_gram13_left.bind (run row26369Orientation.signs 27 0x907390439372907270429241423142703270734021307420732032109174703292814230713021307320321021303210827032707340)) = box26369_9_gram14_run0 := by decide +kernel

private theorem box26369_9_gram14_run : box26369_9_gram13_left.bind (run row26369Orientation.signs 27 0x907390439372907270429241423142703270734021307420732032109174703292814230713021307320321021303210827032707340) = box26369_9_gram14_run0 :=
  box26369_9_gram14_run0_eq

def box26369_9_gram14 : Tree 12 := .close 27 0x907390439372907270429241423142703270734021307420732032109174703292814230713021307320321021303210827032707340
private theorem box26369_9_gram14_checked : box26369_9_gram14.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box26369_9_gram14_run (by decide +kernel)

private def box26369_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram13_right.bind (run row26369Orientation.signs 9 0x321092742130321021303210427032707340))).map Grid.toRows)
private def box26369_9_gram15_run0 : Option (Grid 12) := box26369_9_gram15_run0Rows.map Grid.ofRows
private theorem box26369_9_gram15_run0_eq : (box26369_9_gram13_right.bind (run row26369Orientation.signs 9 0x321092742130321021303210427032707340)) = box26369_9_gram15_run0 := by decide +kernel

private theorem box26369_9_gram15_run : box26369_9_gram13_right.bind (run row26369Orientation.signs 9 0x321092742130321021303210427032707340) = box26369_9_gram15_run0 :=
  box26369_9_gram15_run0_eq

private def box26369_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram15_run0 0 0 0 7 (92379220116636) false).map Grid.toRows)
private def box26369_9_gram15_left : Option (Grid 12) := box26369_9_gram15_leftRows.map Grid.ofRows
private theorem box26369_9_gram15_left_eq : splitChild? row26369Orientation.signs box26369_9_gram15_run0 0 0 0 7 (92379220116636) false = box26369_9_gram15_left := by decide +kernel

private def box26369_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram15_run0 0 0 0 7 (92379220116636) true).map Grid.toRows)
private def box26369_9_gram15_right : Option (Grid 12) := box26369_9_gram15_rightRows.map Grid.ofRows
private theorem box26369_9_gram15_right_eq : splitChild? row26369Orientation.signs box26369_9_gram15_run0 0 0 0 7 (92379220116636) true = box26369_9_gram15_right := by decide +kernel

private def box26369_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram15_left.bind (run row26369Orientation.signs 32 0xa25121305210321052975097a18771a5a19581439072a95175419041a82184708270914092309130713021307320a1203210a08780439072a82184708270923021308073907282713270734071407130))).map Grid.toRows)
private def box26369_9_gram16_run0 : Option (Grid 12) := box26369_9_gram16_run0Rows.map Grid.ofRows
private theorem box26369_9_gram16_run0_eq : (box26369_9_gram15_left.bind (run row26369Orientation.signs 32 0xa25121305210321052975097a18771a5a19581439072a95175419041a82184708270914092309130713021307320a1203210a08780439072a82184708270923021308073907282713270734071407130)) = box26369_9_gram16_run0 := by decide +kernel

private def box26369_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram16_run0.bind (run row26369Orientation.signs 8 0xa25121305210321052975097a18771a5))).map Grid.toRows)
private def box26369_9_gram16_run32 : Option (Grid 12) := box26369_9_gram16_run32Rows.map Grid.ofRows
private theorem box26369_9_gram16_run32_eq : (box26369_9_gram16_run0.bind (run row26369Orientation.signs 8 0xa25121305210321052975097a18771a5)) = box26369_9_gram16_run32 := by decide +kernel

private theorem box26369_9_gram16_run : box26369_9_gram15_left.bind (run row26369Orientation.signs 40 0xa25121305210321052975097a18771a5a19581439072a95175419041a82184708270914092309130713021307320a1203210a08780439072a82184708270923021308073907282713270734071407130) = box26369_9_gram16_run32 :=
  run_from_eq row26369Orientation.signs 32 8 0xa25121305210321052975097a18771a5a19581439072a95175419041a82184708270914092309130713021307320a1203210a08780439072a82184708270923021308073907282713270734071407130 box26369_9_gram16_run0_eq (box26369_9_gram16_run32_eq)

def box26369_9_gram16 : Tree 12 := .close 40 0xa25121305210321052975097a18771a5a19581439072a95175419041a82184708270914092309130713021307320a1203210a08780439072a82184708270923021308073907282713270734071407130
private theorem box26369_9_gram16_checked : box26369_9_gram16.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box26369_9_gram16_run (by decide +kernel)

private def box26369_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram15_right.bind (run row26369Orientation.signs 32 0x80728031813082a980a981a790a7a097a08771a5a19592a38093a953a9829072a132a871a9517541a821a3218270914092302130a3103210a387a08771a5a1958093a18290729041a8218270914092309130213032108043a1829072847082702130927480738271754142703270734071407130))).map Grid.toRows)
private def box26369_9_gram17_run0 : Option (Grid 12) := box26369_9_gram17_run0Rows.map Grid.ofRows
private theorem box26369_9_gram17_run0_eq : (box26369_9_gram15_right.bind (run row26369Orientation.signs 32 0x80728031813082a980a981a790a7a097a08771a5a19592a38093a953a9829072a132a871a9517541a821a3218270914092302130a3103210a387a08771a5a1958093a18290729041a8218270914092309130213032108043a1829072847082702130927480738271754142703270734071407130)) = box26369_9_gram17_run0 := by decide +kernel

private def box26369_9_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram17_run0.bind (run row26369Orientation.signs 26 0x80728031813082a980a981a790a7a097a08771a5a19592a38093a953a9829072a132a871a9517541a821a3218270914092302130))).map Grid.toRows)
private def box26369_9_gram17_run32 : Option (Grid 12) := box26369_9_gram17_run32Rows.map Grid.ofRows
private theorem box26369_9_gram17_run32_eq : (box26369_9_gram17_run0.bind (run row26369Orientation.signs 26 0x80728031813082a980a981a790a7a097a08771a5a19592a38093a953a9829072a132a871a9517541a821a3218270914092302130)) = box26369_9_gram17_run32 := by decide +kernel

private theorem box26369_9_gram17_run : box26369_9_gram15_right.bind (run row26369Orientation.signs 58 0x80728031813082a980a981a790a7a097a08771a5a19592a38093a953a9829072a132a871a9517541a821a3218270914092302130a3103210a387a08771a5a1958093a18290729041a8218270914092309130213032108043a1829072847082702130927480738271754142703270734071407130) = box26369_9_gram17_run32 :=
  run_from_eq row26369Orientation.signs 32 26 0x80728031813082a980a981a790a7a097a08771a5a19592a38093a953a9829072a132a871a9517541a821a3218270914092302130a3103210a387a08771a5a1958093a18290729041a8218270914092309130213032108043a1829072847082702130927480738271754142703270734071407130 box26369_9_gram17_run0_eq (box26369_9_gram17_run32_eq)

def box26369_9_gram17 : Tree 12 := .close 58 0x80728031813082a980a981a790a7a097a08771a5a19592a38093a953a9829072a132a871a9517541a821a3218270914092302130a3103210a387a08771a5a1958093a18290729041a8218270914092309130213032108043a1829072847082702130927480738271754142703270734071407130
private theorem box26369_9_gram17_checked : box26369_9_gram17.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box26369_9_gram17_run (by decide +kernel)

def box26369_9_gram15 : Tree 12 := .split 9 0x321092742130321021303210427032707340 0 7 (92379220116636) box26369_9_gram16 box26369_9_gram17
private theorem box26369_9_gram15_checked : box26369_9_gram15.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box26369_9_gram15_run box26369_9_gram15_left_eq box26369_9_gram15_right_eq box26369_9_gram16_checked box26369_9_gram17_checked

def box26369_9_gram13 : Tree 12 := .split 0 0x0 0 7 (69358615698395) box26369_9_gram14 box26369_9_gram15
private theorem box26369_9_gram13_checked : box26369_9_gram13.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box26369_9_gram13_run box26369_9_gram13_left_eq box26369_9_gram13_right_eq box26369_9_gram14_checked box26369_9_gram15_checked

def box26369_9_gram7 : Tree 12 := .split 0 0x0 4 7 (-69358615698396) box26369_9_gram8 box26369_9_gram13
private theorem box26369_9_gram7_checked : box26369_9_gram7.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box26369_9_gram7_run box26369_9_gram7_left_eq box26369_9_gram7_right_eq box26369_9_gram8_checked box26369_9_gram13_checked

def box26369_9_gram1 : Tree 12 := .split 0 0x0 4 7 (-115399824534878) box26369_9_gram2 box26369_9_gram7
private theorem box26369_9_gram1_checked : box26369_9_gram1.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box26369_9_gram1_run box26369_9_gram1_left_eq box26369_9_gram1_right_eq box26369_9_gram2_checked box26369_9_gram7_checked

private theorem box26369_9_gram18_run : box26369_9_gram0_right.bind (run row26369Orientation.signs 0 0x0) = box26369_9_gram0_right :=
  run_from_zero row26369Orientation.signs 0 box26369_9_gram0_right

private def box26369_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram0_right 0 0 4 7 (-115399824534878) false).map Grid.toRows)
private def box26369_9_gram18_left : Option (Grid 12) := box26369_9_gram18_leftRows.map Grid.ofRows
private theorem box26369_9_gram18_left_eq : splitChild? row26369Orientation.signs box26369_9_gram0_right 0 0 4 7 (-115399824534878) false = box26369_9_gram18_left := by decide +kernel

private def box26369_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram0_right 0 0 4 7 (-115399824534878) true).map Grid.toRows)
private def box26369_9_gram18_right : Option (Grid 12) := box26369_9_gram18_rightRows.map Grid.ofRows
private theorem box26369_9_gram18_right_eq : splitChild? row26369Orientation.signs box26369_9_gram0_right 0 0 4 7 (-115399824534878) true = box26369_9_gram18_right := by decide +kernel

private theorem box26369_9_gram19_run : box26369_9_gram18_left.bind (run row26369Orientation.signs 0 0x0) = box26369_9_gram18_left :=
  run_from_zero row26369Orientation.signs 0 box26369_9_gram18_left

private def box26369_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram18_left 0 0 0 7 (161441033371359) false).map Grid.toRows)
private def box26369_9_gram19_left : Option (Grid 12) := box26369_9_gram19_leftRows.map Grid.ofRows
private theorem box26369_9_gram19_left_eq : splitChild? row26369Orientation.signs box26369_9_gram18_left 0 0 0 7 (161441033371359) false = box26369_9_gram19_left := by decide +kernel

private def box26369_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram18_left 0 0 0 7 (161441033371359) true).map Grid.toRows)
private def box26369_9_gram19_right : Option (Grid 12) := box26369_9_gram19_rightRows.map Grid.ofRows
private theorem box26369_9_gram19_right_eq : splitChild? row26369Orientation.signs box26369_9_gram18_left 0 0 0 7 (161441033371359) true = box26369_9_gram19_right := by decide +kernel

private theorem box26369_9_gram20_run : box26369_9_gram19_left.bind (run row26369Orientation.signs 0 0x0) = box26369_9_gram19_left :=
  run_from_zero row26369Orientation.signs 0 box26369_9_gram19_left

private def box26369_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram19_left 0 0 4 7 (-161441033371360) false).map Grid.toRows)
private def box26369_9_gram20_left : Option (Grid 12) := box26369_9_gram20_leftRows.map Grid.ofRows
private theorem box26369_9_gram20_left_eq : splitChild? row26369Orientation.signs box26369_9_gram19_left 0 0 4 7 (-161441033371360) false = box26369_9_gram20_left := by decide +kernel

private def box26369_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram19_left 0 0 4 7 (-161441033371360) true).map Grid.toRows)
private def box26369_9_gram20_right : Option (Grid 12) := box26369_9_gram20_rightRows.map Grid.ofRows
private theorem box26369_9_gram20_right_eq : splitChild? row26369Orientation.signs box26369_9_gram19_left 0 0 4 7 (-161441033371360) true = box26369_9_gram20_right := by decide +kernel

private def box26369_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram20_left.bind (run row26369Orientation.signs 6 0x719591847184759384737340))).map Grid.toRows)
private def box26369_9_gram21_run0 : Option (Grid 12) := box26369_9_gram21_run0Rows.map Grid.ofRows
private theorem box26369_9_gram21_run0_eq : (box26369_9_gram20_left.bind (run row26369Orientation.signs 6 0x719591847184759384737340)) = box26369_9_gram21_run0 := by decide +kernel

private theorem box26369_9_gram21_run : box26369_9_gram20_left.bind (run row26369Orientation.signs 6 0x719591847184759384737340) = box26369_9_gram21_run0 :=
  box26369_9_gram21_run0_eq

def box26369_9_gram21 : Tree 12 := .close 6 0x719591847184759384737340
private theorem box26369_9_gram21_checked : box26369_9_gram21.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box26369_9_gram21_run (by decide +kernel)

private theorem box26369_9_gram22_run : box26369_9_gram20_right.bind (run row26369Orientation.signs 0 0x0) = box26369_9_gram20_right :=
  run_from_zero row26369Orientation.signs 0 box26369_9_gram20_right

private def box26369_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram20_right 0 0 0 7 (138420428953118) false).map Grid.toRows)
private def box26369_9_gram22_left : Option (Grid 12) := box26369_9_gram22_leftRows.map Grid.ofRows
private theorem box26369_9_gram22_left_eq : splitChild? row26369Orientation.signs box26369_9_gram20_right 0 0 0 7 (138420428953118) false = box26369_9_gram22_left := by decide +kernel

private def box26369_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram20_right 0 0 0 7 (138420428953118) true).map Grid.toRows)
private def box26369_9_gram22_right : Option (Grid 12) := box26369_9_gram22_rightRows.map Grid.ofRows
private theorem box26369_9_gram22_right_eq : splitChild? row26369Orientation.signs box26369_9_gram20_right 0 0 0 7 (138420428953118) true = box26369_9_gram22_right := by decide +kernel

private def box26369_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram22_left.bind (run row26369Orientation.signs 3 0x907292744270))).map Grid.toRows)
private def box26369_9_gram23_run0 : Option (Grid 12) := box26369_9_gram23_run0Rows.map Grid.ofRows
private theorem box26369_9_gram23_run0_eq : (box26369_9_gram22_left.bind (run row26369Orientation.signs 3 0x907292744270)) = box26369_9_gram23_run0 := by decide +kernel

private theorem box26369_9_gram23_run : box26369_9_gram22_left.bind (run row26369Orientation.signs 3 0x907292744270) = box26369_9_gram23_run0 :=
  box26369_9_gram23_run0_eq

private def box26369_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram23_run0 0 0 4 7 (-138420428953119) false).map Grid.toRows)
private def box26369_9_gram23_left : Option (Grid 12) := box26369_9_gram23_leftRows.map Grid.ofRows
private theorem box26369_9_gram23_left_eq : splitChild? row26369Orientation.signs box26369_9_gram23_run0 0 0 4 7 (-138420428953119) false = box26369_9_gram23_left := by decide +kernel

private def box26369_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram23_run0 0 0 4 7 (-138420428953119) true).map Grid.toRows)
private def box26369_9_gram23_right : Option (Grid 12) := box26369_9_gram23_rightRows.map Grid.ofRows
private theorem box26369_9_gram23_right_eq : splitChild? row26369Orientation.signs box26369_9_gram23_run0 0 0 4 7 (-138420428953119) true = box26369_9_gram23_right := by decide +kernel

private def box26369_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram23_left.bind (run row26369Orientation.signs 5 0x20949074927332707340))).map Grid.toRows)
private def box26369_9_gram24_run0 : Option (Grid 12) := box26369_9_gram24_run0Rows.map Grid.ofRows
private theorem box26369_9_gram24_run0_eq : (box26369_9_gram23_left.bind (run row26369Orientation.signs 5 0x20949074927332707340)) = box26369_9_gram24_run0 := by decide +kernel

private theorem box26369_9_gram24_run : box26369_9_gram23_left.bind (run row26369Orientation.signs 5 0x20949074927332707340) = box26369_9_gram24_run0 :=
  box26369_9_gram24_run0_eq

def box26369_9_gram24 : Tree 12 := .close 5 0x20949074927332707340
private theorem box26369_9_gram24_checked : box26369_9_gram24.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box26369_9_gram24_run (by decide +kernel)

private def box26369_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram23_right.bind (run row26369Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box26369_9_gram25_run0 : Option (Grid 12) := box26369_9_gram25_run0Rows.map Grid.ofRows
private theorem box26369_9_gram25_run0_eq : (box26369_9_gram23_right.bind (run row26369Orientation.signs 2 0x70949074)) = box26369_9_gram25_run0 := by decide +kernel

private theorem box26369_9_gram25_run : box26369_9_gram23_right.bind (run row26369Orientation.signs 2 0x70949074) = box26369_9_gram25_run0 :=
  box26369_9_gram25_run0_eq

def box26369_9_gram25 : Tree 12 := .close 2 0x70949074
private theorem box26369_9_gram25_checked : box26369_9_gram25.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box26369_9_gram25_run (by decide +kernel)

def box26369_9_gram23 : Tree 12 := .split 3 0x907292744270 4 7 (-138420428953119) box26369_9_gram24 box26369_9_gram25
private theorem box26369_9_gram23_checked : box26369_9_gram23.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box26369_9_gram23_run box26369_9_gram23_left_eq box26369_9_gram23_right_eq box26369_9_gram24_checked box26369_9_gram25_checked

private def box26369_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram22_right.bind (run row26369Orientation.signs 7 0x7620607276949640908380737340))).map Grid.toRows)
private def box26369_9_gram26_run0 : Option (Grid 12) := box26369_9_gram26_run0Rows.map Grid.ofRows
private theorem box26369_9_gram26_run0_eq : (box26369_9_gram22_right.bind (run row26369Orientation.signs 7 0x7620607276949640908380737340)) = box26369_9_gram26_run0 := by decide +kernel

private theorem box26369_9_gram26_run : box26369_9_gram22_right.bind (run row26369Orientation.signs 7 0x7620607276949640908380737340) = box26369_9_gram26_run0 :=
  box26369_9_gram26_run0_eq

private def box26369_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram26_run0 0 0 4 7 (-138420428953119) false).map Grid.toRows)
private def box26369_9_gram26_left : Option (Grid 12) := box26369_9_gram26_leftRows.map Grid.ofRows
private theorem box26369_9_gram26_left_eq : splitChild? row26369Orientation.signs box26369_9_gram26_run0 0 0 4 7 (-138420428953119) false = box26369_9_gram26_left := by decide +kernel

private def box26369_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram26_run0 0 0 4 7 (-138420428953119) true).map Grid.toRows)
private def box26369_9_gram26_right : Option (Grid 12) := box26369_9_gram26_rightRows.map Grid.ofRows
private theorem box26369_9_gram26_right_eq : splitChild? row26369Orientation.signs box26369_9_gram26_run0 0 0 4 7 (-138420428953119) true = box26369_9_gram26_right := by decide +kernel

private def box26369_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram26_left.bind (run row26369Orientation.signs 9 0x907676946094967490749083807376407340))).map Grid.toRows)
private def box26369_9_gram27_run0 : Option (Grid 12) := box26369_9_gram27_run0Rows.map Grid.ofRows
private theorem box26369_9_gram27_run0_eq : (box26369_9_gram26_left.bind (run row26369Orientation.signs 9 0x907676946094967490749083807376407340)) = box26369_9_gram27_run0 := by decide +kernel

private theorem box26369_9_gram27_run : box26369_9_gram26_left.bind (run row26369Orientation.signs 9 0x907676946094967490749083807376407340) = box26369_9_gram27_run0 :=
  box26369_9_gram27_run0_eq

def box26369_9_gram27 : Tree 12 := .close 9 0x907676946094967490749083807376407340
private theorem box26369_9_gram27_checked : box26369_9_gram27.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box26369_9_gram27_run (by decide +kernel)

private def box26369_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram26_right.bind (run row26369Orientation.signs 3 0x976496707640))).map Grid.toRows)
private def box26369_9_gram28_run0 : Option (Grid 12) := box26369_9_gram28_run0Rows.map Grid.ofRows
private theorem box26369_9_gram28_run0_eq : (box26369_9_gram26_right.bind (run row26369Orientation.signs 3 0x976496707640)) = box26369_9_gram28_run0 := by decide +kernel

private theorem box26369_9_gram28_run : box26369_9_gram26_right.bind (run row26369Orientation.signs 3 0x976496707640) = box26369_9_gram28_run0 :=
  box26369_9_gram28_run0_eq

def box26369_9_gram28 : Tree 12 := .close 3 0x976496707640
private theorem box26369_9_gram28_checked : box26369_9_gram28.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box26369_9_gram28_run (by decide +kernel)

def box26369_9_gram26 : Tree 12 := .split 7 0x7620607276949640908380737340 4 7 (-138420428953119) box26369_9_gram27 box26369_9_gram28
private theorem box26369_9_gram26_checked : box26369_9_gram26.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box26369_9_gram26_run box26369_9_gram26_left_eq box26369_9_gram26_right_eq box26369_9_gram27_checked box26369_9_gram28_checked

def box26369_9_gram22 : Tree 12 := .split 0 0x0 0 7 (138420428953118) box26369_9_gram23 box26369_9_gram26
private theorem box26369_9_gram22_checked : box26369_9_gram22.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box26369_9_gram22_run box26369_9_gram22_left_eq box26369_9_gram22_right_eq box26369_9_gram23_checked box26369_9_gram26_checked

def box26369_9_gram20 : Tree 12 := .split 0 0x0 4 7 (-161441033371360) box26369_9_gram21 box26369_9_gram22
private theorem box26369_9_gram20_checked : box26369_9_gram20.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram19_left = true :=
  Tree.checkToFrom_split_eq box26369_9_gram20_run box26369_9_gram20_left_eq box26369_9_gram20_right_eq box26369_9_gram21_checked box26369_9_gram22_checked

private def box26369_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram19_right.bind (run row26369Orientation.signs 7 0x6310607276949640908380747320))).map Grid.toRows)
private def box26369_9_gram29_run0 : Option (Grid 12) := box26369_9_gram29_run0Rows.map Grid.ofRows
private theorem box26369_9_gram29_run0_eq : (box26369_9_gram19_right.bind (run row26369Orientation.signs 7 0x6310607276949640908380747320)) = box26369_9_gram29_run0 := by decide +kernel

private theorem box26369_9_gram29_run : box26369_9_gram19_right.bind (run row26369Orientation.signs 7 0x6310607276949640908380747320) = box26369_9_gram29_run0 :=
  box26369_9_gram29_run0_eq

private def box26369_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram29_run0 0 0 4 7 (-161441033371360) false).map Grid.toRows)
private def box26369_9_gram29_left : Option (Grid 12) := box26369_9_gram29_leftRows.map Grid.ofRows
private theorem box26369_9_gram29_left_eq : splitChild? row26369Orientation.signs box26369_9_gram29_run0 0 0 4 7 (-161441033371360) false = box26369_9_gram29_left := by decide +kernel

private def box26369_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram29_run0 0 0 4 7 (-161441033371360) true).map Grid.toRows)
private def box26369_9_gram29_right : Option (Grid 12) := box26369_9_gram29_rightRows.map Grid.ofRows
private theorem box26369_9_gram29_right_eq : splitChild? row26369Orientation.signs box26369_9_gram29_run0 0 0 4 7 (-161441033371360) true = box26369_9_gram29_right := by decide +kernel

private def box26369_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram29_left.bind (run row26369Orientation.signs 1 0x8074))).map Grid.toRows)
private def box26369_9_gram30_run0 : Option (Grid 12) := box26369_9_gram30_run0Rows.map Grid.ofRows
private theorem box26369_9_gram30_run0_eq : (box26369_9_gram29_left.bind (run row26369Orientation.signs 1 0x8074)) = box26369_9_gram30_run0 := by decide +kernel

private theorem box26369_9_gram30_run : box26369_9_gram29_left.bind (run row26369Orientation.signs 1 0x8074) = box26369_9_gram30_run0 :=
  box26369_9_gram30_run0_eq

def box26369_9_gram30 : Tree 12 := .close 1 0x8074
private theorem box26369_9_gram30_checked : box26369_9_gram30.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box26369_9_gram30_run (by decide +kernel)

private def box26369_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram29_right.bind (run row26369Orientation.signs 6 0x607296747620607276207694))).map Grid.toRows)
private def box26369_9_gram31_run0 : Option (Grid 12) := box26369_9_gram31_run0Rows.map Grid.ofRows
private theorem box26369_9_gram31_run0_eq : (box26369_9_gram29_right.bind (run row26369Orientation.signs 6 0x607296747620607276207694)) = box26369_9_gram31_run0 := by decide +kernel

private theorem box26369_9_gram31_run : box26369_9_gram29_right.bind (run row26369Orientation.signs 6 0x607296747620607276207694) = box26369_9_gram31_run0 :=
  box26369_9_gram31_run0_eq

private def box26369_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram31_run0 0 0 0 7 (184461637789600) false).map Grid.toRows)
private def box26369_9_gram31_left : Option (Grid 12) := box26369_9_gram31_leftRows.map Grid.ofRows
private theorem box26369_9_gram31_left_eq : splitChild? row26369Orientation.signs box26369_9_gram31_run0 0 0 0 7 (184461637789600) false = box26369_9_gram31_left := by decide +kernel

private def box26369_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram31_run0 0 0 0 7 (184461637789600) true).map Grid.toRows)
private def box26369_9_gram31_right : Option (Grid 12) := box26369_9_gram31_rightRows.map Grid.ofRows
private theorem box26369_9_gram31_right_eq : splitChild? row26369Orientation.signs box26369_9_gram31_run0 0 0 0 7 (184461637789600) true = box26369_9_gram31_right := by decide +kernel

private def box26369_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram31_left.bind (run row26369Orientation.signs 27 0x209792769076769496749264968360727642867186904260634061407130429796749064928390838073607282703270734071407620))).map Grid.toRows)
private def box26369_9_gram32_run0 : Option (Grid 12) := box26369_9_gram32_run0Rows.map Grid.ofRows
private theorem box26369_9_gram32_run0_eq : (box26369_9_gram31_left.bind (run row26369Orientation.signs 27 0x209792769076769496749264968360727642867186904260634061407130429796749064928390838073607282703270734071407620)) = box26369_9_gram32_run0 := by decide +kernel

private theorem box26369_9_gram32_run : box26369_9_gram31_left.bind (run row26369Orientation.signs 27 0x209792769076769496749264968360727642867186904260634061407130429796749064928390838073607282703270734071407620) = box26369_9_gram32_run0 :=
  box26369_9_gram32_run0_eq

def box26369_9_gram32 : Tree 12 := .close 27 0x209792769076769496749264968360727642867186904260634061407130429796749064928390838073607282703270734071407620
private theorem box26369_9_gram32_checked : box26369_9_gram32.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box26369_9_gram32_run (by decide +kernel)

private def box26369_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram31_right.bind (run row26369Orientation.signs 7 0x4120429792838273327073407320))).map Grid.toRows)
private def box26369_9_gram33_run0 : Option (Grid 12) := box26369_9_gram33_run0Rows.map Grid.ofRows
private theorem box26369_9_gram33_run0_eq : (box26369_9_gram31_right.bind (run row26369Orientation.signs 7 0x4120429792838273327073407320)) = box26369_9_gram33_run0 := by decide +kernel

private theorem box26369_9_gram33_run : box26369_9_gram31_right.bind (run row26369Orientation.signs 7 0x4120429792838273327073407320) = box26369_9_gram33_run0 :=
  box26369_9_gram33_run0_eq

def box26369_9_gram33 : Tree 12 := .close 7 0x4120429792838273327073407320
private theorem box26369_9_gram33_checked : box26369_9_gram33.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box26369_9_gram33_run (by decide +kernel)

def box26369_9_gram31 : Tree 12 := .split 6 0x607296747620607276207694 0 7 (184461637789600) box26369_9_gram32 box26369_9_gram33
private theorem box26369_9_gram31_checked : box26369_9_gram31.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram29_right = true :=
  Tree.checkToFrom_split_eq box26369_9_gram31_run box26369_9_gram31_left_eq box26369_9_gram31_right_eq box26369_9_gram32_checked box26369_9_gram33_checked

def box26369_9_gram29 : Tree 12 := .split 7 0x6310607276949640908380747320 4 7 (-161441033371360) box26369_9_gram30 box26369_9_gram31
private theorem box26369_9_gram29_checked : box26369_9_gram29.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box26369_9_gram29_run box26369_9_gram29_left_eq box26369_9_gram29_right_eq box26369_9_gram30_checked box26369_9_gram31_checked

def box26369_9_gram19 : Tree 12 := .split 0 0x0 0 7 (161441033371359) box26369_9_gram20 box26369_9_gram29
private theorem box26369_9_gram19_checked : box26369_9_gram19.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box26369_9_gram19_run box26369_9_gram19_left_eq box26369_9_gram19_right_eq box26369_9_gram20_checked box26369_9_gram29_checked

private theorem box26369_9_gram34_run : box26369_9_gram18_right.bind (run row26369Orientation.signs 0 0x0) = box26369_9_gram18_right :=
  run_from_zero row26369Orientation.signs 0 box26369_9_gram18_right

private def box26369_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram18_right 0 0 0 7 (161441033371359) false).map Grid.toRows)
private def box26369_9_gram34_left : Option (Grid 12) := box26369_9_gram34_leftRows.map Grid.ofRows
private theorem box26369_9_gram34_left_eq : splitChild? row26369Orientation.signs box26369_9_gram18_right 0 0 0 7 (161441033371359) false = box26369_9_gram34_left := by decide +kernel

private def box26369_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram18_right 0 0 0 7 (161441033371359) true).map Grid.toRows)
private def box26369_9_gram34_right : Option (Grid 12) := box26369_9_gram34_rightRows.map Grid.ofRows
private theorem box26369_9_gram34_right_eq : splitChild? row26369Orientation.signs box26369_9_gram18_right 0 0 0 7 (161441033371359) true = box26369_9_gram34_right := by decide +kernel

private def box26369_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram34_left.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_9_gram35_run0 : Option (Grid 12) := box26369_9_gram35_run0Rows.map Grid.ofRows
private theorem box26369_9_gram35_run0_eq : (box26369_9_gram34_left.bind (run row26369Orientation.signs 1 0x7130)) = box26369_9_gram35_run0 := by decide +kernel

private theorem box26369_9_gram35_run : box26369_9_gram34_left.bind (run row26369Orientation.signs 1 0x7130) = box26369_9_gram35_run0 :=
  box26369_9_gram35_run0_eq

private def box26369_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram35_run0 0 0 4 7 (-69358615698396) false).map Grid.toRows)
private def box26369_9_gram35_left : Option (Grid 12) := box26369_9_gram35_leftRows.map Grid.ofRows
private theorem box26369_9_gram35_left_eq : splitChild? row26369Orientation.signs box26369_9_gram35_run0 0 0 4 7 (-69358615698396) false = box26369_9_gram35_left := by decide +kernel

private def box26369_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram35_run0 0 0 4 7 (-69358615698396) true).map Grid.toRows)
private def box26369_9_gram35_right : Option (Grid 12) := box26369_9_gram35_rightRows.map Grid.ofRows
private theorem box26369_9_gram35_right_eq : splitChild? row26369Orientation.signs box26369_9_gram35_run0 0 0 4 7 (-69358615698396) true = box26369_9_gram35_right := by decide +kernel

private theorem box26369_9_gram36_run : box26369_9_gram35_left.bind (run row26369Orientation.signs 0 0x0) = box26369_9_gram35_left :=
  run_from_zero row26369Orientation.signs 0 box26369_9_gram35_left

private def box26369_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram35_left 0 0 0 7 (138420428953118) false).map Grid.toRows)
private def box26369_9_gram36_left : Option (Grid 12) := box26369_9_gram36_leftRows.map Grid.ofRows
private theorem box26369_9_gram36_left_eq : splitChild? row26369Orientation.signs box26369_9_gram35_left 0 0 0 7 (138420428953118) false = box26369_9_gram36_left := by decide +kernel

private def box26369_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram35_left 0 0 0 7 (138420428953118) true).map Grid.toRows)
private def box26369_9_gram36_right : Option (Grid 12) := box26369_9_gram36_rightRows.map Grid.ofRows
private theorem box26369_9_gram36_right_eq : splitChild? row26369Orientation.signs box26369_9_gram35_left 0 0 0 7 (138420428953118) true = box26369_9_gram36_right := by decide +kernel

private def box26369_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram36_left.bind (run row26369Orientation.signs 1 0x9072))).map Grid.toRows)
private def box26369_9_gram37_run0 : Option (Grid 12) := box26369_9_gram37_run0Rows.map Grid.ofRows
private theorem box26369_9_gram37_run0_eq : (box26369_9_gram36_left.bind (run row26369Orientation.signs 1 0x9072)) = box26369_9_gram37_run0 := by decide +kernel

private theorem box26369_9_gram37_run : box26369_9_gram36_left.bind (run row26369Orientation.signs 1 0x9072) = box26369_9_gram37_run0 :=
  box26369_9_gram37_run0_eq

private def box26369_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram37_run0 0 0 4 7 (-92379220116637) false).map Grid.toRows)
private def box26369_9_gram37_left : Option (Grid 12) := box26369_9_gram37_leftRows.map Grid.ofRows
private theorem box26369_9_gram37_left_eq : splitChild? row26369Orientation.signs box26369_9_gram37_run0 0 0 4 7 (-92379220116637) false = box26369_9_gram37_left := by decide +kernel

private def box26369_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram37_run0 0 0 4 7 (-92379220116637) true).map Grid.toRows)
private def box26369_9_gram37_right : Option (Grid 12) := box26369_9_gram37_rightRows.map Grid.ofRows
private theorem box26369_9_gram37_right_eq : splitChild? row26369Orientation.signs box26369_9_gram37_run0 0 0 4 7 (-92379220116637) true = box26369_9_gram37_right := by decide +kernel

private def box26369_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram37_left.bind (run row26369Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box26369_9_gram38_run0 : Option (Grid 12) := box26369_9_gram38_run0Rows.map Grid.ofRows
private theorem box26369_9_gram38_run0_eq : (box26369_9_gram37_left.bind (run row26369Orientation.signs 2 0x70949074)) = box26369_9_gram38_run0 := by decide +kernel

private theorem box26369_9_gram38_run : box26369_9_gram37_left.bind (run row26369Orientation.signs 2 0x70949074) = box26369_9_gram38_run0 :=
  box26369_9_gram38_run0_eq

def box26369_9_gram38 : Tree 12 := .close 2 0x70949074
private theorem box26369_9_gram38_checked : box26369_9_gram38.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram37_left = true :=
  Tree.checkToFrom_close_eq box26369_9_gram38_run (by decide +kernel)

private def box26369_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram37_right.bind (run row26369Orientation.signs 5 0x40979074907292744270))).map Grid.toRows)
private def box26369_9_gram39_run0 : Option (Grid 12) := box26369_9_gram39_run0Rows.map Grid.ofRows
private theorem box26369_9_gram39_run0_eq : (box26369_9_gram37_right.bind (run row26369Orientation.signs 5 0x40979074907292744270)) = box26369_9_gram39_run0 := by decide +kernel

private theorem box26369_9_gram39_run : box26369_9_gram37_right.bind (run row26369Orientation.signs 5 0x40979074907292744270) = box26369_9_gram39_run0 :=
  box26369_9_gram39_run0_eq

def box26369_9_gram39 : Tree 12 := .close 5 0x40979074907292744270
private theorem box26369_9_gram39_checked : box26369_9_gram39.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box26369_9_gram39_run (by decide +kernel)

def box26369_9_gram37 : Tree 12 := .split 1 0x9072 4 7 (-92379220116637) box26369_9_gram38 box26369_9_gram39
private theorem box26369_9_gram37_checked : box26369_9_gram37.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box26369_9_gram37_run box26369_9_gram37_left_eq box26369_9_gram37_right_eq box26369_9_gram38_checked box26369_9_gram39_checked

private theorem box26369_9_gram40_run : box26369_9_gram36_right.bind (run row26369Orientation.signs 0 0x0) = box26369_9_gram36_right :=
  run_from_zero row26369Orientation.signs 0 box26369_9_gram36_right

private def box26369_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram36_right 0 0 4 7 (-92379220116637) false).map Grid.toRows)
private def box26369_9_gram40_left : Option (Grid 12) := box26369_9_gram40_leftRows.map Grid.ofRows
private theorem box26369_9_gram40_left_eq : splitChild? row26369Orientation.signs box26369_9_gram36_right 0 0 4 7 (-92379220116637) false = box26369_9_gram40_left := by decide +kernel

private def box26369_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram36_right 0 0 4 7 (-92379220116637) true).map Grid.toRows)
private def box26369_9_gram40_right : Option (Grid 12) := box26369_9_gram40_rightRows.map Grid.ofRows
private theorem box26369_9_gram40_right_eq : splitChild? row26369Orientation.signs box26369_9_gram36_right 0 0 4 7 (-92379220116637) true = box26369_9_gram40_right := by decide +kernel

private def box26369_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram40_left.bind (run row26369Orientation.signs 12 0x409790877094907480939072927492838273427032707340))).map Grid.toRows)
private def box26369_9_gram41_run0 : Option (Grid 12) := box26369_9_gram41_run0Rows.map Grid.ofRows
private theorem box26369_9_gram41_run0_eq : (box26369_9_gram40_left.bind (run row26369Orientation.signs 12 0x409790877094907480939072927492838273427032707340)) = box26369_9_gram41_run0 := by decide +kernel

private theorem box26369_9_gram41_run : box26369_9_gram40_left.bind (run row26369Orientation.signs 12 0x409790877094907480939072927492838273427032707340) = box26369_9_gram41_run0 :=
  box26369_9_gram41_run0_eq

def box26369_9_gram41 : Tree 12 := .close 12 0x409790877094907480939072927492838273427032707340
private theorem box26369_9_gram41_checked : box26369_9_gram41.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram40_left = true :=
  Tree.checkToFrom_close_eq box26369_9_gram41_run (by decide +kernel)

private def box26369_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram40_right.bind (run row26369Orientation.signs 14 0x91a5a982a18221808270913090748093907292838273807332707340))).map Grid.toRows)
private def box26369_9_gram42_run0 : Option (Grid 12) := box26369_9_gram42_run0Rows.map Grid.ofRows
private theorem box26369_9_gram42_run0_eq : (box26369_9_gram40_right.bind (run row26369Orientation.signs 14 0x91a5a982a18221808270913090748093907292838273807332707340)) = box26369_9_gram42_run0 := by decide +kernel

private theorem box26369_9_gram42_run : box26369_9_gram40_right.bind (run row26369Orientation.signs 14 0x91a5a982a18221808270913090748093907292838273807332707340) = box26369_9_gram42_run0 :=
  box26369_9_gram42_run0_eq

def box26369_9_gram42 : Tree 12 := .close 14 0x91a5a982a18221808270913090748093907292838273807332707340
private theorem box26369_9_gram42_checked : box26369_9_gram42.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram40_right = true :=
  Tree.checkToFrom_close_eq box26369_9_gram42_run (by decide +kernel)

def box26369_9_gram40 : Tree 12 := .split 0 0x0 4 7 (-92379220116637) box26369_9_gram41 box26369_9_gram42
private theorem box26369_9_gram40_checked : box26369_9_gram40.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram36_right = true :=
  Tree.checkToFrom_split_eq box26369_9_gram40_run box26369_9_gram40_left_eq box26369_9_gram40_right_eq box26369_9_gram41_checked box26369_9_gram42_checked

def box26369_9_gram36 : Tree 12 := .split 0 0x0 0 7 (138420428953118) box26369_9_gram37 box26369_9_gram40
private theorem box26369_9_gram36_checked : box26369_9_gram36.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram35_left = true :=
  Tree.checkToFrom_split_eq box26369_9_gram36_run box26369_9_gram36_left_eq box26369_9_gram36_right_eq box26369_9_gram37_checked box26369_9_gram40_checked

private theorem box26369_9_gram43_run : box26369_9_gram35_right.bind (run row26369Orientation.signs 0 0x0) = box26369_9_gram35_right :=
  run_from_zero row26369Orientation.signs 0 box26369_9_gram35_right

private def box26369_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram35_right 0 0 0 7 (138420428953118) false).map Grid.toRows)
private def box26369_9_gram43_left : Option (Grid 12) := box26369_9_gram43_leftRows.map Grid.ofRows
private theorem box26369_9_gram43_left_eq : splitChild? row26369Orientation.signs box26369_9_gram35_right 0 0 0 7 (138420428953118) false = box26369_9_gram43_left := by decide +kernel

private def box26369_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram35_right 0 0 0 7 (138420428953118) true).map Grid.toRows)
private def box26369_9_gram43_right : Option (Grid 12) := box26369_9_gram43_rightRows.map Grid.ofRows
private theorem box26369_9_gram43_right_eq : splitChild? row26369Orientation.signs box26369_9_gram35_right 0 0 0 7 (138420428953118) true = box26369_9_gram43_right := by decide +kernel

private def box26369_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram43_left.bind (run row26369Orientation.signs 30 0xa32121a0a210321021a881a7a097a387a187a087a195a871a951a82191a5a195a982a182827091409130809390722130927482714270327073407140))).map Grid.toRows)
private def box26369_9_gram44_run0 : Option (Grid 12) := box26369_9_gram44_run0Rows.map Grid.ofRows
private theorem box26369_9_gram44_run0_eq : (box26369_9_gram43_left.bind (run row26369Orientation.signs 30 0xa32121a0a210321021a881a7a097a387a187a087a195a871a951a82191a5a195a982a182827091409130809390722130927482714270327073407140)) = box26369_9_gram44_run0 := by decide +kernel

private theorem box26369_9_gram44_run : box26369_9_gram43_left.bind (run row26369Orientation.signs 30 0xa32121a0a210321021a881a7a097a387a187a087a195a871a951a82191a5a195a982a182827091409130809390722130927482714270327073407140) = box26369_9_gram44_run0 :=
  box26369_9_gram44_run0_eq

def box26369_9_gram44 : Tree 12 := .close 30 0xa32121a0a210321021a881a7a097a387a187a087a195a871a951a82191a5a195a982a182827091409130809390722130927482714270327073407140
private theorem box26369_9_gram44_checked : box26369_9_gram44.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram43_left = true :=
  Tree.checkToFrom_close_eq box26369_9_gram44_run (by decide +kernel)

private def box26369_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram43_right.bind (run row26369Orientation.signs 32 0xa940a430a310a098a497a097a3878093a9539072a471a951a8219280218082709140a387a195809390729041a82192809130a08791a5a19590419130a1879041a82191a5a1959130a1879041a82191a5a195a982218082709130a18780939072a821a1959274a9824231218082709130809390729274a3724270327073407140))).map Grid.toRows)
private def box26369_9_gram45_run0 : Option (Grid 12) := box26369_9_gram45_run0Rows.map Grid.ofRows
private theorem box26369_9_gram45_run0_eq : (box26369_9_gram43_right.bind (run row26369Orientation.signs 32 0xa940a430a310a098a497a097a3878093a9539072a471a951a8219280218082709140a387a195809390729041a82192809130a08791a5a19590419130a1879041a82191a5a1959130a1879041a82191a5a195a982218082709130a18780939072a821a1959274a9824231218082709130809390729274a3724270327073407140)) = box26369_9_gram45_run0 := by decide +kernel

private def box26369_9_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram45_run0.bind (run row26369Orientation.signs 32 0xa940a430a310a098a497a097a3878093a9539072a471a951a8219280218082709140a387a195809390729041a82192809130a08791a5a19590419130a1879041))).map Grid.toRows)
private def box26369_9_gram45_run32 : Option (Grid 12) := box26369_9_gram45_run32Rows.map Grid.ofRows
private theorem box26369_9_gram45_run32_eq : (box26369_9_gram45_run0.bind (run row26369Orientation.signs 32 0xa940a430a310a098a497a097a3878093a9539072a471a951a8219280218082709140a387a195809390729041a82192809130a08791a5a19590419130a1879041)) = box26369_9_gram45_run32 := by decide +kernel

private theorem box26369_9_gram45_run : box26369_9_gram43_right.bind (run row26369Orientation.signs 64 0xa940a430a310a098a497a097a3878093a9539072a471a951a8219280218082709140a387a195809390729041a82192809130a08791a5a19590419130a1879041a82191a5a1959130a1879041a82191a5a195a982218082709130a18780939072a821a1959274a9824231218082709130809390729274a3724270327073407140) = box26369_9_gram45_run32 :=
  run_from_eq row26369Orientation.signs 32 32 0xa940a430a310a098a497a097a3878093a9539072a471a951a8219280218082709140a387a195809390729041a82192809130a08791a5a19590419130a1879041a82191a5a1959130a1879041a82191a5a195a982218082709130a18780939072a821a1959274a9824231218082709130809390729274a3724270327073407140 box26369_9_gram45_run0_eq (box26369_9_gram45_run32_eq)

def box26369_9_gram45 : Tree 12 := .close 64 0xa940a430a310a098a497a097a3878093a9539072a471a951a8219280218082709140a387a195809390729041a82192809130a08791a5a19590419130a1879041a82191a5a1959130a1879041a82191a5a195a982218082709130a18780939072a821a1959274a9824231218082709130809390729274a3724270327073407140
private theorem box26369_9_gram45_checked : box26369_9_gram45.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram43_right = true :=
  Tree.checkToFrom_close_eq box26369_9_gram45_run (by decide +kernel)

def box26369_9_gram43 : Tree 12 := .split 0 0x0 0 7 (138420428953118) box26369_9_gram44 box26369_9_gram45
private theorem box26369_9_gram43_checked : box26369_9_gram43.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram35_right = true :=
  Tree.checkToFrom_split_eq box26369_9_gram43_run box26369_9_gram43_left_eq box26369_9_gram43_right_eq box26369_9_gram44_checked box26369_9_gram45_checked

def box26369_9_gram35 : Tree 12 := .split 1 0x7130 4 7 (-69358615698396) box26369_9_gram36 box26369_9_gram43
private theorem box26369_9_gram35_checked : box26369_9_gram35.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram34_left = true :=
  Tree.checkToFrom_split_eq box26369_9_gram35_run box26369_9_gram35_left_eq box26369_9_gram35_right_eq box26369_9_gram36_checked box26369_9_gram43_checked

private def box26369_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram34_right.bind (run row26369Orientation.signs 2 0x80727320))).map Grid.toRows)
private def box26369_9_gram46_run0 : Option (Grid 12) := box26369_9_gram46_run0Rows.map Grid.ofRows
private theorem box26369_9_gram46_run0_eq : (box26369_9_gram34_right.bind (run row26369Orientation.signs 2 0x80727320)) = box26369_9_gram46_run0 := by decide +kernel

private theorem box26369_9_gram46_run : box26369_9_gram34_right.bind (run row26369Orientation.signs 2 0x80727320) = box26369_9_gram46_run0 :=
  box26369_9_gram46_run0_eq

private def box26369_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram46_run0 0 0 4 7 (-69358615698396) false).map Grid.toRows)
private def box26369_9_gram46_left : Option (Grid 12) := box26369_9_gram46_leftRows.map Grid.ofRows
private theorem box26369_9_gram46_left_eq : splitChild? row26369Orientation.signs box26369_9_gram46_run0 0 0 4 7 (-69358615698396) false = box26369_9_gram46_left := by decide +kernel

private def box26369_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram46_run0 0 0 4 7 (-69358615698396) true).map Grid.toRows)
private def box26369_9_gram46_right : Option (Grid 12) := box26369_9_gram46_rightRows.map Grid.ofRows
private theorem box26369_9_gram46_right_eq : splitChild? row26369Orientation.signs box26369_9_gram46_run0 0 0 4 7 (-69358615698396) true = box26369_9_gram46_right := by decide +kernel

private def box26369_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram46_left.bind (run row26369Orientation.signs 2 0xa4977340))).map Grid.toRows)
private def box26369_9_gram47_run0 : Option (Grid 12) := box26369_9_gram47_run0Rows.map Grid.ofRows
private theorem box26369_9_gram47_run0_eq : (box26369_9_gram46_left.bind (run row26369Orientation.signs 2 0xa4977340)) = box26369_9_gram47_run0 := by decide +kernel

private theorem box26369_9_gram47_run : box26369_9_gram46_left.bind (run row26369Orientation.signs 2 0xa4977340) = box26369_9_gram47_run0 :=
  box26369_9_gram47_run0_eq

private def box26369_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram47_run0 0 0 0 7 (184461637789600) false).map Grid.toRows)
private def box26369_9_gram47_left : Option (Grid 12) := box26369_9_gram47_leftRows.map Grid.ofRows
private theorem box26369_9_gram47_left_eq : splitChild? row26369Orientation.signs box26369_9_gram47_run0 0 0 0 7 (184461637789600) false = box26369_9_gram47_left := by decide +kernel

private def box26369_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram47_run0 0 0 0 7 (184461637789600) true).map Grid.toRows)
private def box26369_9_gram47_right : Option (Grid 12) := box26369_9_gram47_rightRows.map Grid.ofRows
private theorem box26369_9_gram47_right_eq : splitChild? row26369Orientation.signs box26369_9_gram47_run0 0 0 0 7 (184461637789600) true = box26369_9_gram47_right := by decide +kernel

private def box26369_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram47_left.bind (run row26369Orientation.signs 5 0x42312130327073407130))).map Grid.toRows)
private def box26369_9_gram48_run0 : Option (Grid 12) := box26369_9_gram48_run0Rows.map Grid.ofRows
private theorem box26369_9_gram48_run0_eq : (box26369_9_gram47_left.bind (run row26369Orientation.signs 5 0x42312130327073407130)) = box26369_9_gram48_run0 := by decide +kernel

private theorem box26369_9_gram48_run : box26369_9_gram47_left.bind (run row26369Orientation.signs 5 0x42312130327073407130) = box26369_9_gram48_run0 :=
  box26369_9_gram48_run0_eq

private def box26369_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram48_run0 0 0 4 7 (-92379220116637) false).map Grid.toRows)
private def box26369_9_gram48_left : Option (Grid 12) := box26369_9_gram48_leftRows.map Grid.ofRows
private theorem box26369_9_gram48_left_eq : splitChild? row26369Orientation.signs box26369_9_gram48_run0 0 0 4 7 (-92379220116637) false = box26369_9_gram48_left := by decide +kernel

private def box26369_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram48_run0 0 0 4 7 (-92379220116637) true).map Grid.toRows)
private def box26369_9_gram48_right : Option (Grid 12) := box26369_9_gram48_rightRows.map Grid.ofRows
private theorem box26369_9_gram48_right_eq : splitChild? row26369Orientation.signs box26369_9_gram48_run0 0 0 4 7 (-92379220116637) true = box26369_9_gram48_right := by decide +kernel

private def box26369_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram48_left.bind (run row26369Orientation.signs 24 0x9310917691a596749074a18290727642a9328271423121404297a387a374927492839083827380734270327073407140))).map Grid.toRows)
private def box26369_9_gram49_run0 : Option (Grid 12) := box26369_9_gram49_run0Rows.map Grid.ofRows
private theorem box26369_9_gram49_run0_eq : (box26369_9_gram48_left.bind (run row26369Orientation.signs 24 0x9310917691a596749074a18290727642a9328271423121404297a387a374927492839083827380734270327073407140)) = box26369_9_gram49_run0 := by decide +kernel

private theorem box26369_9_gram49_run : box26369_9_gram48_left.bind (run row26369Orientation.signs 24 0x9310917691a596749074a18290727642a9328271423121404297a387a374927492839083827380734270327073407140) = box26369_9_gram49_run0 :=
  box26369_9_gram49_run0_eq

def box26369_9_gram49 : Tree 12 := .close 24 0x9310917691a596749074a18290727642a9328271423121404297a387a374927492839083827380734270327073407140
private theorem box26369_9_gram49_checked : box26369_9_gram49.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram48_left = true :=
  Tree.checkToFrom_close_eq box26369_9_gram49_run (by decide +kernel)

private def box26369_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram48_right.bind (run row26369Orientation.signs 14 0x91a5a982a18221808270914091308097907480939072928382737340))).map Grid.toRows)
private def box26369_9_gram50_run0 : Option (Grid 12) := box26369_9_gram50_run0Rows.map Grid.ofRows
private theorem box26369_9_gram50_run0_eq : (box26369_9_gram48_right.bind (run row26369Orientation.signs 14 0x91a5a982a18221808270914091308097907480939072928382737340)) = box26369_9_gram50_run0 := by decide +kernel

private theorem box26369_9_gram50_run : box26369_9_gram48_right.bind (run row26369Orientation.signs 14 0x91a5a982a18221808270914091308097907480939072928382737340) = box26369_9_gram50_run0 :=
  box26369_9_gram50_run0_eq

def box26369_9_gram50 : Tree 12 := .close 14 0x91a5a982a18221808270914091308097907480939072928382737340
private theorem box26369_9_gram50_checked : box26369_9_gram50.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram48_right = true :=
  Tree.checkToFrom_close_eq box26369_9_gram50_run (by decide +kernel)

def box26369_9_gram48 : Tree 12 := .split 5 0x42312130327073407130 4 7 (-92379220116637) box26369_9_gram49 box26369_9_gram50
private theorem box26369_9_gram48_checked : box26369_9_gram48.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram47_left = true :=
  Tree.checkToFrom_split_eq box26369_9_gram48_run box26369_9_gram48_left_eq box26369_9_gram48_right_eq box26369_9_gram49_checked box26369_9_gram50_checked

private def box26369_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram47_right.bind (run row26369Orientation.signs 7 0x8270713021308072327073407320))).map Grid.toRows)
private def box26369_9_gram51_run0 : Option (Grid 12) := box26369_9_gram51_run0Rows.map Grid.ofRows
private theorem box26369_9_gram51_run0_eq : (box26369_9_gram47_right.bind (run row26369Orientation.signs 7 0x8270713021308072327073407320)) = box26369_9_gram51_run0 := by decide +kernel

private theorem box26369_9_gram51_run : box26369_9_gram47_right.bind (run row26369Orientation.signs 7 0x8270713021308072327073407320) = box26369_9_gram51_run0 :=
  box26369_9_gram51_run0_eq

private def box26369_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram51_run0 0 0 4 7 (-92379220116637) false).map Grid.toRows)
private def box26369_9_gram51_left : Option (Grid 12) := box26369_9_gram51_leftRows.map Grid.ofRows
private theorem box26369_9_gram51_left_eq : splitChild? row26369Orientation.signs box26369_9_gram51_run0 0 0 4 7 (-92379220116637) false = box26369_9_gram51_left := by decide +kernel

private def box26369_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram51_run0 0 0 4 7 (-92379220116637) true).map Grid.toRows)
private def box26369_9_gram51_right : Option (Grid 12) := box26369_9_gram51_rightRows.map Grid.ofRows
private theorem box26369_9_gram51_right_eq : splitChild? row26369Orientation.signs box26369_9_gram51_run0 0 0 4 7 (-92379220116637) true = box26369_9_gram51_right := by decide +kernel

private def box26369_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram51_left.bind (run row26369Orientation.signs 12 0x724042979274928382712140429792838271327073407140))).map Grid.toRows)
private def box26369_9_gram52_run0 : Option (Grid 12) := box26369_9_gram52_run0Rows.map Grid.ofRows
private theorem box26369_9_gram52_run0_eq : (box26369_9_gram51_left.bind (run row26369Orientation.signs 12 0x724042979274928382712140429792838271327073407140)) = box26369_9_gram52_run0 := by decide +kernel

private theorem box26369_9_gram52_run : box26369_9_gram51_left.bind (run row26369Orientation.signs 12 0x724042979274928382712140429792838271327073407140) = box26369_9_gram52_run0 :=
  box26369_9_gram52_run0_eq

def box26369_9_gram52 : Tree 12 := .close 12 0x724042979274928382712140429792838271327073407140
private theorem box26369_9_gram52_checked : box26369_9_gram52.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram51_left = true :=
  Tree.checkToFrom_close_eq box26369_9_gram52_run (by decide +kernel)

private def box26369_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram51_right.bind (run row26369Orientation.signs 25 0x95a3a953a382a932a832827121404297a395a37492749283a982a382a8728271423121404297a38792838271327073407140))).map Grid.toRows)
private def box26369_9_gram53_run0 : Option (Grid 12) := box26369_9_gram53_run0Rows.map Grid.ofRows
private theorem box26369_9_gram53_run0_eq : (box26369_9_gram51_right.bind (run row26369Orientation.signs 25 0x95a3a953a382a932a832827121404297a395a37492749283a982a382a8728271423121404297a38792838271327073407140)) = box26369_9_gram53_run0 := by decide +kernel

private theorem box26369_9_gram53_run : box26369_9_gram51_right.bind (run row26369Orientation.signs 25 0x95a3a953a382a932a832827121404297a395a37492749283a982a382a8728271423121404297a38792838271327073407140) = box26369_9_gram53_run0 :=
  box26369_9_gram53_run0_eq

def box26369_9_gram53 : Tree 12 := .close 25 0x95a3a953a382a932a832827121404297a395a37492749283a982a382a8728271423121404297a38792838271327073407140
private theorem box26369_9_gram53_checked : box26369_9_gram53.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram51_right = true :=
  Tree.checkToFrom_close_eq box26369_9_gram53_run (by decide +kernel)

def box26369_9_gram51 : Tree 12 := .split 7 0x8270713021308072327073407320 4 7 (-92379220116637) box26369_9_gram52 box26369_9_gram53
private theorem box26369_9_gram51_checked : box26369_9_gram51.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram47_right = true :=
  Tree.checkToFrom_split_eq box26369_9_gram51_run box26369_9_gram51_left_eq box26369_9_gram51_right_eq box26369_9_gram52_checked box26369_9_gram53_checked

def box26369_9_gram47 : Tree 12 := .split 2 0xa4977340 0 7 (184461637789600) box26369_9_gram48 box26369_9_gram51
private theorem box26369_9_gram47_checked : box26369_9_gram47.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram46_left = true :=
  Tree.checkToFrom_split_eq box26369_9_gram47_run box26369_9_gram47_left_eq box26369_9_gram47_right_eq box26369_9_gram48_checked box26369_9_gram51_checked

private theorem box26369_9_gram54_run : box26369_9_gram46_right.bind (run row26369Orientation.signs 0 0x0) = box26369_9_gram46_right :=
  run_from_zero row26369Orientation.signs 0 box26369_9_gram46_right

private def box26369_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram46_right 0 0 0 7 (184461637789600) false).map Grid.toRows)
private def box26369_9_gram54_left : Option (Grid 12) := box26369_9_gram54_leftRows.map Grid.ofRows
private theorem box26369_9_gram54_left_eq : splitChild? row26369Orientation.signs box26369_9_gram46_right 0 0 0 7 (184461637789600) false = box26369_9_gram54_left := by decide +kernel

private def box26369_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram46_right 0 0 0 7 (184461637789600) true).map Grid.toRows)
private def box26369_9_gram54_right : Option (Grid 12) := box26369_9_gram54_rightRows.map Grid.ofRows
private theorem box26369_9_gram54_right_eq : splitChild? row26369Orientation.signs box26369_9_gram46_right 0 0 0 7 (184461637789600) true = box26369_9_gram54_right := by decide +kernel

private def box26369_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram54_left.bind (run row26369Orientation.signs 29 0x80939072928382712180809390728072928382708093907280729283827080939072928380738072827132707340214073418270427071407130))).map Grid.toRows)
private def box26369_9_gram55_run0 : Option (Grid 12) := box26369_9_gram55_run0Rows.map Grid.ofRows
private theorem box26369_9_gram55_run0_eq : (box26369_9_gram54_left.bind (run row26369Orientation.signs 29 0x80939072928382712180809390728072928382708093907280729283827080939072928380738072827132707340214073418270427071407130)) = box26369_9_gram55_run0 := by decide +kernel

private theorem box26369_9_gram55_run : box26369_9_gram54_left.bind (run row26369Orientation.signs 29 0x80939072928382712180809390728072928382708093907280729283827080939072928380738072827132707340214073418270427071407130) = box26369_9_gram55_run0 :=
  box26369_9_gram55_run0_eq

private def box26369_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram55_run0 0 0 4 7 (-46338011280155) false).map Grid.toRows)
private def box26369_9_gram55_left : Option (Grid 12) := box26369_9_gram55_leftRows.map Grid.ofRows
private theorem box26369_9_gram55_left_eq : splitChild? row26369Orientation.signs box26369_9_gram55_run0 0 0 4 7 (-46338011280155) false = box26369_9_gram55_left := by decide +kernel

private def box26369_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram55_run0 0 0 4 7 (-46338011280155) true).map Grid.toRows)
private def box26369_9_gram55_right : Option (Grid 12) := box26369_9_gram55_rightRows.map Grid.ofRows
private theorem box26369_9_gram55_right_eq : splitChild? row26369Orientation.signs box26369_9_gram55_run0 0 0 4 7 (-46338011280155) true = box26369_9_gram55_right := by decide +kernel

private def box26369_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram55_left.bind (run row26369Orientation.signs 18 0xa187a195a932a83291409130a38791a5a3959074a982a182a872a3728271327073407140))).map Grid.toRows)
private def box26369_9_gram56_run0 : Option (Grid 12) := box26369_9_gram56_run0Rows.map Grid.ofRows
private theorem box26369_9_gram56_run0_eq : (box26369_9_gram55_left.bind (run row26369Orientation.signs 18 0xa187a195a932a83291409130a38791a5a3959074a982a182a872a3728271327073407140)) = box26369_9_gram56_run0 := by decide +kernel

private theorem box26369_9_gram56_run : box26369_9_gram55_left.bind (run row26369Orientation.signs 18 0xa187a195a932a83291409130a38791a5a3959074a982a182a872a3728271327073407140) = box26369_9_gram56_run0 :=
  box26369_9_gram56_run0_eq

def box26369_9_gram56 : Tree 12 := .close 18 0xa187a195a932a83291409130a38791a5a3959074a982a182a872a3728271327073407140
private theorem box26369_9_gram56_checked : box26369_9_gram56.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram55_left = true :=
  Tree.checkToFrom_close_eq box26369_9_gram56_run (by decide +kernel)

private def box26369_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram55_right.bind (run row26369Orientation.signs 19 0x93a5a983a982a382a83282712180a387a3958043a982a872a372807284718271218073407140))).map Grid.toRows)
private def box26369_9_gram57_run0 : Option (Grid 12) := box26369_9_gram57_run0Rows.map Grid.ofRows
private theorem box26369_9_gram57_run0_eq : (box26369_9_gram55_right.bind (run row26369Orientation.signs 19 0x93a5a983a982a382a83282712180a387a3958043a982a872a372807284718271218073407140)) = box26369_9_gram57_run0 := by decide +kernel

private theorem box26369_9_gram57_run : box26369_9_gram55_right.bind (run row26369Orientation.signs 19 0x93a5a983a982a382a83282712180a387a3958043a982a872a372807284718271218073407140) = box26369_9_gram57_run0 :=
  box26369_9_gram57_run0_eq

def box26369_9_gram57 : Tree 12 := .close 19 0x93a5a983a982a382a83282712180a387a3958043a982a872a372807284718271218073407140
private theorem box26369_9_gram57_checked : box26369_9_gram57.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram55_right = true :=
  Tree.checkToFrom_close_eq box26369_9_gram57_run (by decide +kernel)

def box26369_9_gram55 : Tree 12 := .split 29 0x80939072928382712180809390728072928382708093907280729283827080939072928380738072827132707340214073418270427071407130 4 7 (-46338011280155) box26369_9_gram56 box26369_9_gram57
private theorem box26369_9_gram55_checked : box26369_9_gram55.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram54_left = true :=
  Tree.checkToFrom_split_eq box26369_9_gram55_run box26369_9_gram55_left_eq box26369_9_gram55_right_eq box26369_9_gram56_checked box26369_9_gram57_checked

private def box26369_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram54_right.bind (run row26369Orientation.signs 10 0xa387928382712130827032707340714071307320))).map Grid.toRows)
private def box26369_9_gram58_run0 : Option (Grid 12) := box26369_9_gram58_run0Rows.map Grid.ofRows
private theorem box26369_9_gram58_run0_eq : (box26369_9_gram54_right.bind (run row26369Orientation.signs 10 0xa387928382712130827032707340714071307320)) = box26369_9_gram58_run0 := by decide +kernel

private theorem box26369_9_gram58_run : box26369_9_gram54_right.bind (run row26369Orientation.signs 10 0xa387928382712130827032707340714071307320) = box26369_9_gram58_run0 :=
  box26369_9_gram58_run0_eq

private def box26369_9_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram58_run0 0 0 4 7 (-46338011280155) false).map Grid.toRows)
private def box26369_9_gram58_left : Option (Grid 12) := box26369_9_gram58_leftRows.map Grid.ofRows
private theorem box26369_9_gram58_left_eq : splitChild? row26369Orientation.signs box26369_9_gram58_run0 0 0 4 7 (-46338011280155) false = box26369_9_gram58_left := by decide +kernel

private def box26369_9_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_9_gram58_run0 0 0 4 7 (-46338011280155) true).map Grid.toRows)
private def box26369_9_gram58_right : Option (Grid 12) := box26369_9_gram58_rightRows.map Grid.ofRows
private theorem box26369_9_gram58_right_eq : splitChild? row26369Orientation.signs box26369_9_gram58_run0 0 0 4 7 (-46338011280155) true = box26369_9_gram58_right := by decide +kernel

private def box26369_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram58_left.bind (run row26369Orientation.signs 17 0xa953a940a430a410a387a187a087a07490728072a832a497a395a982a37232707340))).map Grid.toRows)
private def box26369_9_gram59_run0 : Option (Grid 12) := box26369_9_gram59_run0Rows.map Grid.ofRows
private theorem box26369_9_gram59_run0_eq : (box26369_9_gram58_left.bind (run row26369Orientation.signs 17 0xa953a940a430a410a387a187a087a07490728072a832a497a395a982a37232707340)) = box26369_9_gram59_run0 := by decide +kernel

private theorem box26369_9_gram59_run : box26369_9_gram58_left.bind (run row26369Orientation.signs 17 0xa953a940a430a410a387a187a087a07490728072a832a497a395a982a37232707340) = box26369_9_gram59_run0 :=
  box26369_9_gram59_run0_eq

def box26369_9_gram59 : Tree 12 := .close 17 0xa953a940a430a410a387a187a087a07490728072a832a497a395a982a37232707340
private theorem box26369_9_gram59_checked : box26369_9_gram59.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram58_left = true :=
  Tree.checkToFrom_close_eq box26369_9_gram59_run (by decide +kernel)

private def box26369_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_9_gram58_right.bind (run row26369Orientation.signs 11 0xa387a395a983a382a832a395a982a872a37282717140))).map Grid.toRows)
private def box26369_9_gram60_run0 : Option (Grid 12) := box26369_9_gram60_run0Rows.map Grid.ofRows
private theorem box26369_9_gram60_run0_eq : (box26369_9_gram58_right.bind (run row26369Orientation.signs 11 0xa387a395a983a382a832a395a982a872a37282717140)) = box26369_9_gram60_run0 := by decide +kernel

private theorem box26369_9_gram60_run : box26369_9_gram58_right.bind (run row26369Orientation.signs 11 0xa387a395a983a382a832a395a982a872a37282717140) = box26369_9_gram60_run0 :=
  box26369_9_gram60_run0_eq

def box26369_9_gram60 : Tree 12 := .close 11 0xa387a395a983a382a832a395a982a872a37282717140
private theorem box26369_9_gram60_checked : box26369_9_gram60.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram58_right = true :=
  Tree.checkToFrom_close_eq box26369_9_gram60_run (by decide +kernel)

def box26369_9_gram58 : Tree 12 := .split 10 0xa387928382712130827032707340714071307320 4 7 (-46338011280155) box26369_9_gram59 box26369_9_gram60
private theorem box26369_9_gram58_checked : box26369_9_gram58.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram54_right = true :=
  Tree.checkToFrom_split_eq box26369_9_gram58_run box26369_9_gram58_left_eq box26369_9_gram58_right_eq box26369_9_gram59_checked box26369_9_gram60_checked

def box26369_9_gram54 : Tree 12 := .split 0 0x0 0 7 (184461637789600) box26369_9_gram55 box26369_9_gram58
private theorem box26369_9_gram54_checked : box26369_9_gram54.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram46_right = true :=
  Tree.checkToFrom_split_eq box26369_9_gram54_run box26369_9_gram54_left_eq box26369_9_gram54_right_eq box26369_9_gram55_checked box26369_9_gram58_checked

def box26369_9_gram46 : Tree 12 := .split 2 0x80727320 4 7 (-69358615698396) box26369_9_gram47 box26369_9_gram54
private theorem box26369_9_gram46_checked : box26369_9_gram46.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram34_right = true :=
  Tree.checkToFrom_split_eq box26369_9_gram46_run box26369_9_gram46_left_eq box26369_9_gram46_right_eq box26369_9_gram47_checked box26369_9_gram54_checked

def box26369_9_gram34 : Tree 12 := .split 0 0x0 0 7 (161441033371359) box26369_9_gram35 box26369_9_gram46
private theorem box26369_9_gram34_checked : box26369_9_gram34.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram18_right = true :=
  Tree.checkToFrom_split_eq box26369_9_gram34_run box26369_9_gram34_left_eq box26369_9_gram34_right_eq box26369_9_gram35_checked box26369_9_gram46_checked

def box26369_9_gram18 : Tree 12 := .split 0 0x0 4 7 (-115399824534878) box26369_9_gram19 box26369_9_gram34
private theorem box26369_9_gram18_checked : box26369_9_gram18.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box26369_9_gram18_run box26369_9_gram18_left_eq box26369_9_gram18_right_eq box26369_9_gram19_checked box26369_9_gram34_checked

def box26369_9_gram0 : Tree 12 := .split 6 0x549391539043a8b242312160 0 7 (115399824534877) box26369_9_gram1 box26369_9_gram18
private theorem box26369_9_gram0_checked : box26369_9_gram0.checkToFrom row26369Orientation.signs (fun _ => false) box26369_9_start = true :=
  Tree.checkToFrom_split_eq box26369_9_gram0_run box26369_9_gram0_left_eq box26369_9_gram0_right_eq box26369_9_gram1_checked box26369_9_gram18_checked

def box26369_9 : CoherenceTree 12 := .box box26369_9_gram0

theorem box26369_9_checked : box26369_9.withAngles row26369Pattern row26369Orientation.signs row26369Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26369Pattern) (s := row26369Orientation.signs) (cuts := row26369Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box26369_9_gram0)
    box26369_9_start_eq box26369_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
