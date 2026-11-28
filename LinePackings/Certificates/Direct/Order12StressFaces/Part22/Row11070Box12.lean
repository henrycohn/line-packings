module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11070 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11070_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11070Pattern row11070Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box11070_12_start : Option (Grid 12) := box11070_12_startRows.map Grid.ofRows
private theorem box11070_12_start_eq : (some (angleStart row11070Pattern row11070Cuts (208221114021707, 208590549928640))) = box11070_12_start := by decide +kernel

private def box11070_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_12_start.bind (run row11070Orientation.signs 1 0xa6b9))).map Grid.toRows)
private def box11070_12_gram0_run0 : Option (Grid 12) := box11070_12_gram0_run0Rows.map Grid.ofRows
private theorem box11070_12_gram0_run0_eq : (box11070_12_start.bind (run row11070Orientation.signs 1 0xa6b9)) = box11070_12_gram0_run0 := by decide +kernel

private theorem box11070_12_gram0_run : box11070_12_start.bind (run row11070Orientation.signs 1 0xa6b9) = box11070_12_gram0_run0 :=
  box11070_12_gram0_run0_eq

private def box11070_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_12_gram0_run0 0 0 4 5 (115003285947853) false).map Grid.toRows)
private def box11070_12_gram0_left : Option (Grid 12) := box11070_12_gram0_leftRows.map Grid.ofRows
private theorem box11070_12_gram0_left_eq : splitChild? row11070Orientation.signs box11070_12_gram0_run0 0 0 4 5 (115003285947853) false = box11070_12_gram0_left := by decide +kernel

private def box11070_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_12_gram0_run0 0 0 4 5 (115003285947853) true).map Grid.toRows)
private def box11070_12_gram0_right : Option (Grid 12) := box11070_12_gram0_rightRows.map Grid.ofRows
private theorem box11070_12_gram0_right_eq : splitChild? row11070Orientation.signs box11070_12_gram0_run0 0 0 4 5 (115003285947853) true = box11070_12_gram0_right := by decide +kernel

private theorem box11070_12_gram1_run : box11070_12_gram0_left.bind (run row11070Orientation.signs 0 0x0) = box11070_12_gram0_left :=
  run_from_zero row11070Orientation.signs 0 box11070_12_gram0_left

private def box11070_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_12_gram0_left 0 0 6 10 (-129216384023914) false).map Grid.toRows)
private def box11070_12_gram1_left : Option (Grid 12) := box11070_12_gram1_leftRows.map Grid.ofRows
private theorem box11070_12_gram1_left_eq : splitChild? row11070Orientation.signs box11070_12_gram0_left 0 0 6 10 (-129216384023914) false = box11070_12_gram1_left := by decide +kernel

private def box11070_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_12_gram0_left 0 0 6 10 (-129216384023914) true).map Grid.toRows)
private def box11070_12_gram1_right : Option (Grid 12) := box11070_12_gram1_rightRows.map Grid.ofRows
private theorem box11070_12_gram1_right_eq : splitChild? row11070Orientation.signs box11070_12_gram0_left 0 0 6 10 (-129216384023914) true = box11070_12_gram1_right := by decide +kernel

private def box11070_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_12_gram1_left.bind (run row11070Orientation.signs 1 0xa264))).map Grid.toRows)
private def box11070_12_gram2_run0 : Option (Grid 12) := box11070_12_gram2_run0Rows.map Grid.ofRows
private theorem box11070_12_gram2_run0_eq : (box11070_12_gram1_left.bind (run row11070Orientation.signs 1 0xa264)) = box11070_12_gram2_run0 := by decide +kernel

private theorem box11070_12_gram2_run : box11070_12_gram1_left.bind (run row11070Orientation.signs 1 0xa264) = box11070_12_gram2_run0 :=
  box11070_12_gram2_run0_eq

private def box11070_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_12_gram2_run0 0 0 4 5 (70795723716155) false).map Grid.toRows)
private def box11070_12_gram2_left : Option (Grid 12) := box11070_12_gram2_leftRows.map Grid.ofRows
private theorem box11070_12_gram2_left_eq : splitChild? row11070Orientation.signs box11070_12_gram2_run0 0 0 4 5 (70795723716155) false = box11070_12_gram2_left := by decide +kernel

private def box11070_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_12_gram2_run0 0 0 4 5 (70795723716155) true).map Grid.toRows)
private def box11070_12_gram2_right : Option (Grid 12) := box11070_12_gram2_rightRows.map Grid.ofRows
private theorem box11070_12_gram2_right_eq : splitChild? row11070Orientation.signs box11070_12_gram2_run0 0 0 4 5 (70795723716155) true = box11070_12_gram2_right := by decide +kernel

private def box11070_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_12_gram2_left.bind (run row11070Orientation.signs 2 0xa76565a4))).map Grid.toRows)
private def box11070_12_gram3_run0 : Option (Grid 12) := box11070_12_gram3_run0Rows.map Grid.ofRows
private theorem box11070_12_gram3_run0_eq : (box11070_12_gram2_left.bind (run row11070Orientation.signs 2 0xa76565a4)) = box11070_12_gram3_run0 := by decide +kernel

private theorem box11070_12_gram3_run : box11070_12_gram2_left.bind (run row11070Orientation.signs 2 0xa76565a4) = box11070_12_gram3_run0 :=
  box11070_12_gram3_run0_eq

private def box11070_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_12_gram3_run0 0 0 6 10 (-165068679390259) false).map Grid.toRows)
private def box11070_12_gram3_left : Option (Grid 12) := box11070_12_gram3_leftRows.map Grid.ofRows
private theorem box11070_12_gram3_left_eq : splitChild? row11070Orientation.signs box11070_12_gram3_run0 0 0 6 10 (-165068679390259) false = box11070_12_gram3_left := by decide +kernel

private def box11070_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_12_gram3_run0 0 0 6 10 (-165068679390259) true).map Grid.toRows)
private def box11070_12_gram3_right : Option (Grid 12) := box11070_12_gram3_rightRows.map Grid.ofRows
private theorem box11070_12_gram3_right_eq : splitChild? row11070Orientation.signs box11070_12_gram3_run0 0 0 6 10 (-165068679390259) true = box11070_12_gram3_right := by decide +kernel

private def box11070_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_12_gram3_left.bind (run row11070Orientation.signs 4 0x659886a5956465a2))).map Grid.toRows)
private def box11070_12_gram4_run0 : Option (Grid 12) := box11070_12_gram4_run0Rows.map Grid.ofRows
private theorem box11070_12_gram4_run0_eq : (box11070_12_gram3_left.bind (run row11070Orientation.signs 4 0x659886a5956465a2)) = box11070_12_gram4_run0 := by decide +kernel

private theorem box11070_12_gram4_run : box11070_12_gram3_left.bind (run row11070Orientation.signs 4 0x659886a5956465a2) = box11070_12_gram4_run0 :=
  box11070_12_gram4_run0_eq

def box11070_12_gram4 : Tree 12 := .close 4 0x659886a5956465a2
private theorem box11070_12_gram4_checked : box11070_12_gram4.checkToFrom row11070Orientation.signs (fun _ => false) box11070_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box11070_12_gram4_run (by decide +kernel)

private def box11070_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_12_gram3_right.bind (run row11070Orientation.signs 7 0x873282a597a474bab4a6a296a964))).map Grid.toRows)
private def box11070_12_gram5_run0 : Option (Grid 12) := box11070_12_gram5_run0Rows.map Grid.ofRows
private theorem box11070_12_gram5_run0_eq : (box11070_12_gram3_right.bind (run row11070Orientation.signs 7 0x873282a597a474bab4a6a296a964)) = box11070_12_gram5_run0 := by decide +kernel

private theorem box11070_12_gram5_run : box11070_12_gram3_right.bind (run row11070Orientation.signs 7 0x873282a597a474bab4a6a296a964) = box11070_12_gram5_run0 :=
  box11070_12_gram5_run0_eq

private def box11070_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_12_gram5_run0 0 0 4 5 (48691942600306) false).map Grid.toRows)
private def box11070_12_gram5_left : Option (Grid 12) := box11070_12_gram5_leftRows.map Grid.ofRows
private theorem box11070_12_gram5_left_eq : splitChild? row11070Orientation.signs box11070_12_gram5_run0 0 0 4 5 (48691942600306) false = box11070_12_gram5_left := by decide +kernel

private def box11070_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_12_gram5_run0 0 0 4 5 (48691942600306) true).map Grid.toRows)
private def box11070_12_gram5_right : Option (Grid 12) := box11070_12_gram5_rightRows.map Grid.ofRows
private theorem box11070_12_gram5_right_eq : splitChild? row11070Orientation.signs box11070_12_gram5_run0 0 0 4 5 (48691942600306) true = box11070_12_gram5_right := by decide +kernel

private def box11070_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_12_gram5_left.bind (run row11070Orientation.signs 4 0x956497bab5a465a4))).map Grid.toRows)
private def box11070_12_gram6_run0 : Option (Grid 12) := box11070_12_gram6_run0Rows.map Grid.ofRows
private theorem box11070_12_gram6_run0_eq : (box11070_12_gram5_left.bind (run row11070Orientation.signs 4 0x956497bab5a465a4)) = box11070_12_gram6_run0 := by decide +kernel

private theorem box11070_12_gram6_run : box11070_12_gram5_left.bind (run row11070Orientation.signs 4 0x956497bab5a465a4) = box11070_12_gram6_run0 :=
  box11070_12_gram6_run0_eq

private def box11070_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_12_gram6_run0 0 0 6 10 (-147142531707087) false).map Grid.toRows)
private def box11070_12_gram6_left : Option (Grid 12) := box11070_12_gram6_leftRows.map Grid.ofRows
private theorem box11070_12_gram6_left_eq : splitChild? row11070Orientation.signs box11070_12_gram6_run0 0 0 6 10 (-147142531707087) false = box11070_12_gram6_left := by decide +kernel

private def box11070_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_12_gram6_run0 0 0 6 10 (-147142531707087) true).map Grid.toRows)
private def box11070_12_gram6_right : Option (Grid 12) := box11070_12_gram6_rightRows.map Grid.ofRows
private theorem box11070_12_gram6_right_eq : splitChild? row11070Orientation.signs box11070_12_gram6_run0 0 0 6 10 (-147142531707087) true = box11070_12_gram6_right := by decide +kernel

private def box11070_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_12_gram6_left.bind (run row11070Orientation.signs 6 0x97baa7b9b9a69785a765a964))).map Grid.toRows)
private def box11070_12_gram7_run0 : Option (Grid 12) := box11070_12_gram7_run0Rows.map Grid.ofRows
private theorem box11070_12_gram7_run0_eq : (box11070_12_gram6_left.bind (run row11070Orientation.signs 6 0x97baa7b9b9a69785a765a964)) = box11070_12_gram7_run0 := by decide +kernel

private theorem box11070_12_gram7_run : box11070_12_gram6_left.bind (run row11070Orientation.signs 6 0x97baa7b9b9a69785a765a964) = box11070_12_gram7_run0 :=
  box11070_12_gram7_run0_eq

def box11070_12_gram7 : Tree 12 := .close 6 0x97baa7b9b9a69785a765a964
private theorem box11070_12_gram7_checked : box11070_12_gram7.checkToFrom row11070Orientation.signs (fun _ => false) box11070_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box11070_12_gram7_run (by decide +kernel)

private def box11070_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_12_gram6_right.bind (run row11070Orientation.signs 12 0x97baa7b9a798a9b79785956497ba95bab9a6a76565a4a964))).map Grid.toRows)
private def box11070_12_gram8_run0 : Option (Grid 12) := box11070_12_gram8_run0Rows.map Grid.ofRows
private theorem box11070_12_gram8_run0_eq : (box11070_12_gram6_right.bind (run row11070Orientation.signs 12 0x97baa7b9a798a9b79785956497ba95bab9a6a76565a4a964)) = box11070_12_gram8_run0 := by decide +kernel

private theorem box11070_12_gram8_run : box11070_12_gram6_right.bind (run row11070Orientation.signs 12 0x97baa7b9a798a9b79785956497ba95bab9a6a76565a4a964) = box11070_12_gram8_run0 :=
  box11070_12_gram8_run0_eq

def box11070_12_gram8 : Tree 12 := .close 12 0x97baa7b9a798a9b79785956497ba95bab9a6a76565a4a964
private theorem box11070_12_gram8_checked : box11070_12_gram8.checkToFrom row11070Orientation.signs (fun _ => false) box11070_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box11070_12_gram8_run (by decide +kernel)

def box11070_12_gram6 : Tree 12 := .split 4 0x956497bab5a465a4 6 10 (-147142531707087) box11070_12_gram7 box11070_12_gram8
private theorem box11070_12_gram6_checked : box11070_12_gram6.checkToFrom row11070Orientation.signs (fun _ => false) box11070_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box11070_12_gram6_run box11070_12_gram6_left_eq box11070_12_gram6_right_eq box11070_12_gram7_checked box11070_12_gram8_checked

private theorem box11070_12_gram9_run : box11070_12_gram5_right.bind (run row11070Orientation.signs 0 0x0) = box11070_12_gram5_right :=
  run_from_zero row11070Orientation.signs 0 box11070_12_gram5_right

private def box11070_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_12_gram5_right 0 0 6 10 (-147142531707087) false).map Grid.toRows)
private def box11070_12_gram9_left : Option (Grid 12) := box11070_12_gram9_leftRows.map Grid.ofRows
private theorem box11070_12_gram9_left_eq : splitChild? row11070Orientation.signs box11070_12_gram5_right 0 0 6 10 (-147142531707087) false = box11070_12_gram9_left := by decide +kernel

private def box11070_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_12_gram5_right 0 0 6 10 (-147142531707087) true).map Grid.toRows)
private def box11070_12_gram9_right : Option (Grid 12) := box11070_12_gram9_rightRows.map Grid.ofRows
private theorem box11070_12_gram9_right_eq : splitChild? row11070Orientation.signs box11070_12_gram5_right 0 0 6 10 (-147142531707087) true = box11070_12_gram9_right := by decide +kernel

private def box11070_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_12_gram9_left.bind (run row11070Orientation.signs 10 0x97859564873297bab9a682a5a76565a4a964a264))).map Grid.toRows)
private def box11070_12_gram10_run0 : Option (Grid 12) := box11070_12_gram10_run0Rows.map Grid.ofRows
private theorem box11070_12_gram10_run0_eq : (box11070_12_gram9_left.bind (run row11070Orientation.signs 10 0x97859564873297bab9a682a5a76565a4a964a264)) = box11070_12_gram10_run0 := by decide +kernel

private theorem box11070_12_gram10_run : box11070_12_gram9_left.bind (run row11070Orientation.signs 10 0x97859564873297bab9a682a5a76565a4a964a264) = box11070_12_gram10_run0 :=
  box11070_12_gram10_run0_eq

def box11070_12_gram10 : Tree 12 := .close 10 0x97859564873297bab9a682a5a76565a4a964a264
private theorem box11070_12_gram10_checked : box11070_12_gram10.checkToFrom row11070Orientation.signs (fun _ => false) box11070_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box11070_12_gram10_run (by decide +kernel)

private def box11070_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_12_gram9_right.bind (run row11070Orientation.signs 12 0xa7b6a7867685876186a98694765474ba84a9b4a665a4a964))).map Grid.toRows)
private def box11070_12_gram11_run0 : Option (Grid 12) := box11070_12_gram11_run0Rows.map Grid.ofRows
private theorem box11070_12_gram11_run0_eq : (box11070_12_gram9_right.bind (run row11070Orientation.signs 12 0xa7b6a7867685876186a98694765474ba84a9b4a665a4a964)) = box11070_12_gram11_run0 := by decide +kernel

private theorem box11070_12_gram11_run : box11070_12_gram9_right.bind (run row11070Orientation.signs 12 0xa7b6a7867685876186a98694765474ba84a9b4a665a4a964) = box11070_12_gram11_run0 :=
  box11070_12_gram11_run0_eq

def box11070_12_gram11 : Tree 12 := .close 12 0xa7b6a7867685876186a98694765474ba84a9b4a665a4a964
private theorem box11070_12_gram11_checked : box11070_12_gram11.checkToFrom row11070Orientation.signs (fun _ => false) box11070_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box11070_12_gram11_run (by decide +kernel)

def box11070_12_gram9 : Tree 12 := .split 0 0x0 6 10 (-147142531707087) box11070_12_gram10 box11070_12_gram11
private theorem box11070_12_gram9_checked : box11070_12_gram9.checkToFrom row11070Orientation.signs (fun _ => false) box11070_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box11070_12_gram9_run box11070_12_gram9_left_eq box11070_12_gram9_right_eq box11070_12_gram10_checked box11070_12_gram11_checked

def box11070_12_gram5 : Tree 12 := .split 7 0x873282a597a474bab4a6a296a964 4 5 (48691942600306) box11070_12_gram6 box11070_12_gram9
private theorem box11070_12_gram5_checked : box11070_12_gram5.checkToFrom row11070Orientation.signs (fun _ => false) box11070_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box11070_12_gram5_run box11070_12_gram5_left_eq box11070_12_gram5_right_eq box11070_12_gram6_checked box11070_12_gram9_checked

def box11070_12_gram3 : Tree 12 := .split 2 0xa76565a4 6 10 (-165068679390259) box11070_12_gram4 box11070_12_gram5
private theorem box11070_12_gram3_checked : box11070_12_gram3.checkToFrom row11070Orientation.signs (fun _ => false) box11070_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box11070_12_gram3_run box11070_12_gram3_left_eq box11070_12_gram3_right_eq box11070_12_gram4_checked box11070_12_gram5_checked

private def box11070_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_12_gram2_right.bind (run row11070Orientation.signs 2 0xa76565a4))).map Grid.toRows)
private def box11070_12_gram12_run0 : Option (Grid 12) := box11070_12_gram12_run0Rows.map Grid.ofRows
private theorem box11070_12_gram12_run0_eq : (box11070_12_gram2_right.bind (run row11070Orientation.signs 2 0xa76565a4)) = box11070_12_gram12_run0 := by decide +kernel

private theorem box11070_12_gram12_run : box11070_12_gram2_right.bind (run row11070Orientation.signs 2 0xa76565a4) = box11070_12_gram12_run0 :=
  box11070_12_gram12_run0_eq

private def box11070_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_12_gram12_run0 0 0 6 10 (-168903466976277) false).map Grid.toRows)
private def box11070_12_gram12_left : Option (Grid 12) := box11070_12_gram12_leftRows.map Grid.ofRows
private theorem box11070_12_gram12_left_eq : splitChild? row11070Orientation.signs box11070_12_gram12_run0 0 0 6 10 (-168903466976277) false = box11070_12_gram12_left := by decide +kernel

private def box11070_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_12_gram12_run0 0 0 6 10 (-168903466976277) true).map Grid.toRows)
private def box11070_12_gram12_right : Option (Grid 12) := box11070_12_gram12_rightRows.map Grid.ofRows
private theorem box11070_12_gram12_right_eq : splitChild? row11070Orientation.signs box11070_12_gram12_run0 0 0 6 10 (-168903466976277) true = box11070_12_gram12_right := by decide +kernel

private def box11070_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_12_gram12_left.bind (run row11070Orientation.signs 1 0xa062))).map Grid.toRows)
private def box11070_12_gram13_run0 : Option (Grid 12) := box11070_12_gram13_run0Rows.map Grid.ofRows
private theorem box11070_12_gram13_run0_eq : (box11070_12_gram12_left.bind (run row11070Orientation.signs 1 0xa062)) = box11070_12_gram13_run0 := by decide +kernel

private theorem box11070_12_gram13_run : box11070_12_gram12_left.bind (run row11070Orientation.signs 1 0xa062) = box11070_12_gram13_run0 :=
  box11070_12_gram13_run0_eq

def box11070_12_gram13 : Tree 12 := .close 1 0xa062
private theorem box11070_12_gram13_checked : box11070_12_gram13.checkToFrom row11070Orientation.signs (fun _ => false) box11070_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box11070_12_gram13_run (by decide +kernel)

private def box11070_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_12_gram12_right.bind (run row11070Orientation.signs 4 0xb4a9b4a692a6a964))).map Grid.toRows)
private def box11070_12_gram14_run0 : Option (Grid 12) := box11070_12_gram14_run0Rows.map Grid.ofRows
private theorem box11070_12_gram14_run0_eq : (box11070_12_gram12_right.bind (run row11070Orientation.signs 4 0xb4a9b4a692a6a964)) = box11070_12_gram14_run0 := by decide +kernel

private theorem box11070_12_gram14_run : box11070_12_gram12_right.bind (run row11070Orientation.signs 4 0xb4a9b4a692a6a964) = box11070_12_gram14_run0 :=
  box11070_12_gram14_run0_eq

private def box11070_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_12_gram14_run0 0 0 4 5 (92899504832004) false).map Grid.toRows)
private def box11070_12_gram14_left : Option (Grid 12) := box11070_12_gram14_leftRows.map Grid.ofRows
private theorem box11070_12_gram14_left_eq : splitChild? row11070Orientation.signs box11070_12_gram14_run0 0 0 4 5 (92899504832004) false = box11070_12_gram14_left := by decide +kernel

private def box11070_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_12_gram14_run0 0 0 4 5 (92899504832004) true).map Grid.toRows)
private def box11070_12_gram14_right : Option (Grid 12) := box11070_12_gram14_rightRows.map Grid.ofRows
private theorem box11070_12_gram14_right_eq : splitChild? row11070Orientation.signs box11070_12_gram14_run0 0 0 4 5 (92899504832004) true = box11070_12_gram14_right := by decide +kernel

private def box11070_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_12_gram14_left.bind (run row11070Orientation.signs 32 0xa5b7a7b676856574876186a9869484a28475a2547452429692a882a57654a254429674a592a882a5a254429692a882a5a254429692a882a5a765b5a465a4a254))).map Grid.toRows)
private def box11070_12_gram15_run0 : Option (Grid 12) := box11070_12_gram15_run0Rows.map Grid.ofRows
private theorem box11070_12_gram15_run0_eq : (box11070_12_gram14_left.bind (run row11070Orientation.signs 32 0xa5b7a7b676856574876186a9869484a28475a2547452429692a882a57654a254429674a592a882a5a254429692a882a5a254429692a882a5a765b5a465a4a254)) = box11070_12_gram15_run0 := by decide +kernel

private theorem box11070_12_gram15_run : box11070_12_gram14_left.bind (run row11070Orientation.signs 32 0xa5b7a7b676856574876186a9869484a28475a2547452429692a882a57654a254429674a592a882a5a254429692a882a5a254429692a882a5a765b5a465a4a254) = box11070_12_gram15_run0 :=
  box11070_12_gram15_run0_eq

def box11070_12_gram15 : Tree 12 := .close 32 0xa5b7a7b676856574876186a9869484a28475a2547452429692a882a57654a254429674a592a882a5a254429692a882a5a254429692a882a5a765b5a465a4a254
private theorem box11070_12_gram15_checked : box11070_12_gram15.checkToFrom row11070Orientation.signs (fun _ => false) box11070_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box11070_12_gram15_run (by decide +kernel)

private def box11070_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_12_gram14_right.bind (run row11070Orientation.signs 16 0x8496867584758765869465747654875384a284527452534274a582a542a5a254))).map Grid.toRows)
private def box11070_12_gram16_run0 : Option (Grid 12) := box11070_12_gram16_run0Rows.map Grid.ofRows
private theorem box11070_12_gram16_run0_eq : (box11070_12_gram14_right.bind (run row11070Orientation.signs 16 0x8496867584758765869465747654875384a284527452534274a582a542a5a254)) = box11070_12_gram16_run0 := by decide +kernel

private theorem box11070_12_gram16_run : box11070_12_gram14_right.bind (run row11070Orientation.signs 16 0x8496867584758765869465747654875384a284527452534274a582a542a5a254) = box11070_12_gram16_run0 :=
  box11070_12_gram16_run0_eq

def box11070_12_gram16 : Tree 12 := .close 16 0x8496867584758765869465747654875384a284527452534274a582a542a5a254
private theorem box11070_12_gram16_checked : box11070_12_gram16.checkToFrom row11070Orientation.signs (fun _ => false) box11070_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box11070_12_gram16_run (by decide +kernel)

def box11070_12_gram14 : Tree 12 := .split 4 0xb4a9b4a692a6a964 4 5 (92899504832004) box11070_12_gram15 box11070_12_gram16
private theorem box11070_12_gram14_checked : box11070_12_gram14.checkToFrom row11070Orientation.signs (fun _ => false) box11070_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box11070_12_gram14_run box11070_12_gram14_left_eq box11070_12_gram14_right_eq box11070_12_gram15_checked box11070_12_gram16_checked

def box11070_12_gram12 : Tree 12 := .split 2 0xa76565a4 6 10 (-168903466976277) box11070_12_gram13 box11070_12_gram14
private theorem box11070_12_gram12_checked : box11070_12_gram12.checkToFrom row11070Orientation.signs (fun _ => false) box11070_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box11070_12_gram12_run box11070_12_gram12_left_eq box11070_12_gram12_right_eq box11070_12_gram13_checked box11070_12_gram14_checked

def box11070_12_gram2 : Tree 12 := .split 1 0xa264 4 5 (70795723716155) box11070_12_gram3 box11070_12_gram12
private theorem box11070_12_gram2_checked : box11070_12_gram2.checkToFrom row11070Orientation.signs (fun _ => false) box11070_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box11070_12_gram2_run box11070_12_gram2_left_eq box11070_12_gram2_right_eq box11070_12_gram3_checked box11070_12_gram12_checked

private theorem box11070_12_gram17_run : box11070_12_gram1_right.bind (run row11070Orientation.signs 0 0x0) = box11070_12_gram1_right :=
  run_from_zero row11070Orientation.signs 0 box11070_12_gram1_right

private def box11070_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_12_gram1_right 0 0 4 5 (70795723716155) false).map Grid.toRows)
private def box11070_12_gram17_left : Option (Grid 12) := box11070_12_gram17_leftRows.map Grid.ofRows
private theorem box11070_12_gram17_left_eq : splitChild? row11070Orientation.signs box11070_12_gram1_right 0 0 4 5 (70795723716155) false = box11070_12_gram17_left := by decide +kernel

private def box11070_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_12_gram1_right 0 0 4 5 (70795723716155) true).map Grid.toRows)
private def box11070_12_gram17_right : Option (Grid 12) := box11070_12_gram17_rightRows.map Grid.ofRows
private theorem box11070_12_gram17_right_eq : splitChild? row11070Orientation.signs box11070_12_gram1_right 0 0 4 5 (70795723716155) true = box11070_12_gram17_right := by decide +kernel

private def box11070_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_12_gram17_left.bind (run row11070Orientation.signs 3 0x74a582a5a254))).map Grid.toRows)
private def box11070_12_gram18_run0 : Option (Grid 12) := box11070_12_gram18_run0Rows.map Grid.ofRows
private theorem box11070_12_gram18_run0_eq : (box11070_12_gram17_left.bind (run row11070Orientation.signs 3 0x74a582a5a254)) = box11070_12_gram18_run0 := by decide +kernel

private theorem box11070_12_gram18_run : box11070_12_gram17_left.bind (run row11070Orientation.signs 3 0x74a582a5a254) = box11070_12_gram18_run0 :=
  box11070_12_gram18_run0_eq

private def box11070_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_12_gram18_run0 0 0 6 10 (-89529301071551) false).map Grid.toRows)
private def box11070_12_gram18_left : Option (Grid 12) := box11070_12_gram18_leftRows.map Grid.ofRows
private theorem box11070_12_gram18_left_eq : splitChild? row11070Orientation.signs box11070_12_gram18_run0 0 0 6 10 (-89529301071551) false = box11070_12_gram18_left := by decide +kernel

private def box11070_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_12_gram18_run0 0 0 6 10 (-89529301071551) true).map Grid.toRows)
private def box11070_12_gram18_right : Option (Grid 12) := box11070_12_gram18_rightRows.map Grid.ofRows
private theorem box11070_12_gram18_right_eq : splitChild? row11070Orientation.signs box11070_12_gram18_run0 0 0 6 10 (-89529301071551) true = box11070_12_gram18_right := by decide +kernel

private def box11070_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_12_gram18_left.bind (run row11070Orientation.signs 17 0xb5a8b875b5a8b8758742b5a874658265b8a965a8b896849686a9869484a9b4a6a964))).map Grid.toRows)
private def box11070_12_gram19_run0 : Option (Grid 12) := box11070_12_gram19_run0Rows.map Grid.ofRows
private theorem box11070_12_gram19_run0_eq : (box11070_12_gram18_left.bind (run row11070Orientation.signs 17 0xb5a8b875b5a8b8758742b5a874658265b8a965a8b896849686a9869484a9b4a6a964)) = box11070_12_gram19_run0 := by decide +kernel

private theorem box11070_12_gram19_run : box11070_12_gram18_left.bind (run row11070Orientation.signs 17 0xb5a8b875b5a8b8758742b5a874658265b8a965a8b896849686a9869484a9b4a6a964) = box11070_12_gram19_run0 :=
  box11070_12_gram19_run0_eq

private def box11070_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_12_gram19_run0 0 0 4 5 (48691942600306) false).map Grid.toRows)
private def box11070_12_gram19_left : Option (Grid 12) := box11070_12_gram19_leftRows.map Grid.ofRows
private theorem box11070_12_gram19_left_eq : splitChild? row11070Orientation.signs box11070_12_gram19_run0 0 0 4 5 (48691942600306) false = box11070_12_gram19_left := by decide +kernel

private def box11070_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_12_gram19_run0 0 0 4 5 (48691942600306) true).map Grid.toRows)
private def box11070_12_gram19_right : Option (Grid 12) := box11070_12_gram19_rightRows.map Grid.ofRows
private theorem box11070_12_gram19_right_eq : splitChild? row11070Orientation.signs box11070_12_gram19_run0 0 0 4 5 (48691942600306) true = box11070_12_gram19_right := by decide +kernel

private def box11070_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_12_gram19_left.bind (run row11070Orientation.signs 30 0xa7b9a798a7b6978597ba87ba76ba95bab5a8a798a7b697ba87ba76bab875a765a7b69785768587bab875a76576857654874295ba74a5b56495648254))).map Grid.toRows)
private def box11070_12_gram20_run0 : Option (Grid 12) := box11070_12_gram20_run0Rows.map Grid.ofRows
private theorem box11070_12_gram20_run0_eq : (box11070_12_gram19_left.bind (run row11070Orientation.signs 30 0xa7b9a798a7b6978597ba87ba76ba95bab5a8a798a7b697ba87ba76bab875a765a7b69785768587bab875a76576857654874295ba74a5b56495648254)) = box11070_12_gram20_run0 := by decide +kernel

private theorem box11070_12_gram20_run : box11070_12_gram19_left.bind (run row11070Orientation.signs 30 0xa7b9a798a7b6978597ba87ba76ba95bab5a8a798a7b697ba87ba76bab875a765a7b69785768587bab875a76576857654874295ba74a5b56495648254) = box11070_12_gram20_run0 :=
  box11070_12_gram20_run0_eq

def box11070_12_gram20 : Tree 12 := .close 30 0xa7b9a798a7b6978597ba87ba76ba95bab5a8a798a7b697ba87ba76bab875a765a7b69785768587bab875a76576857654874295ba74a5b56495648254
private theorem box11070_12_gram20_checked : box11070_12_gram20.checkToFrom row11070Orientation.signs (fun _ => false) box11070_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box11070_12_gram20_run (by decide +kernel)

private def box11070_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_12_gram19_right.bind (run row11070Orientation.signs 26 0x8475846565a486946584748287ba84ba54baa8b982a9a6b8b9a8b5a892a8b4869286b4a574a582a5b875a7658265b5a465a4a254))).map Grid.toRows)
private def box11070_12_gram21_run0 : Option (Grid 12) := box11070_12_gram21_run0Rows.map Grid.ofRows
private theorem box11070_12_gram21_run0_eq : (box11070_12_gram19_right.bind (run row11070Orientation.signs 26 0x8475846565a486946584748287ba84ba54baa8b982a9a6b8b9a8b5a892a8b4869286b4a574a582a5b875a7658265b5a465a4a254)) = box11070_12_gram21_run0 := by decide +kernel

private theorem box11070_12_gram21_run : box11070_12_gram19_right.bind (run row11070Orientation.signs 26 0x8475846565a486946584748287ba84ba54baa8b982a9a6b8b9a8b5a892a8b4869286b4a574a582a5b875a7658265b5a465a4a254) = box11070_12_gram21_run0 :=
  box11070_12_gram21_run0_eq

def box11070_12_gram21 : Tree 12 := .close 26 0x8475846565a486946584748287ba84ba54baa8b982a9a6b8b9a8b5a892a8b4869286b4a574a582a5b875a7658265b5a465a4a254
private theorem box11070_12_gram21_checked : box11070_12_gram21.checkToFrom row11070Orientation.signs (fun _ => false) box11070_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box11070_12_gram21_run (by decide +kernel)

def box11070_12_gram19 : Tree 12 := .split 17 0xb5a8b875b5a8b8758742b5a874658265b8a965a8b896849686a9869484a9b4a6a964 4 5 (48691942600306) box11070_12_gram20 box11070_12_gram21
private theorem box11070_12_gram19_checked : box11070_12_gram19.checkToFrom row11070Orientation.signs (fun _ => false) box11070_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box11070_12_gram19_run box11070_12_gram19_left_eq box11070_12_gram19_right_eq box11070_12_gram20_checked box11070_12_gram21_checked

private def box11070_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_12_gram18_right.bind (run row11070Orientation.signs 26 0xb5a8b4a68496b87582658742b8a986a9b5a865a88265b5a4a964a6b9b8a986a965a8a964b896849674baa6b986a9a9b6b9a6b4a6))).map Grid.toRows)
private def box11070_12_gram22_run0 : Option (Grid 12) := box11070_12_gram22_run0Rows.map Grid.ofRows
private theorem box11070_12_gram22_run0_eq : (box11070_12_gram18_right.bind (run row11070Orientation.signs 26 0xb5a8b4a68496b87582658742b8a986a9b5a865a88265b5a4a964a6b9b8a986a965a8a964b896849674baa6b986a9a9b6b9a6b4a6)) = box11070_12_gram22_run0 := by decide +kernel

private theorem box11070_12_gram22_run : box11070_12_gram18_right.bind (run row11070Orientation.signs 26 0xb5a8b4a68496b87582658742b8a986a9b5a865a88265b5a4a964a6b9b8a986a965a8a964b896849674baa6b986a9a9b6b9a6b4a6) = box11070_12_gram22_run0 :=
  box11070_12_gram22_run0_eq

private def box11070_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_12_gram22_run0 0 0 4 5 (48691942600306) false).map Grid.toRows)
private def box11070_12_gram22_left : Option (Grid 12) := box11070_12_gram22_leftRows.map Grid.ofRows
private theorem box11070_12_gram22_left_eq : splitChild? row11070Orientation.signs box11070_12_gram22_run0 0 0 4 5 (48691942600306) false = box11070_12_gram22_left := by decide +kernel

private def box11070_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_12_gram22_run0 0 0 4 5 (48691942600306) true).map Grid.toRows)
private def box11070_12_gram22_right : Option (Grid 12) := box11070_12_gram22_rightRows.map Grid.ofRows
private theorem box11070_12_gram22_right_eq : splitChild? row11070Orientation.signs box11070_12_gram22_run0 0 0 4 5 (48691942600306) true = box11070_12_gram22_right := by decide +kernel

private def box11070_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_12_gram22_left.bind (run row11070Orientation.signs 7 0xa9b8b87587baa7b5b875b5a48742))).map Grid.toRows)
private def box11070_12_gram23_run0 : Option (Grid 12) := box11070_12_gram23_run0Rows.map Grid.ofRows
private theorem box11070_12_gram23_run0_eq : (box11070_12_gram22_left.bind (run row11070Orientation.signs 7 0xa9b8b87587baa7b5b875b5a48742)) = box11070_12_gram23_run0 := by decide +kernel

private theorem box11070_12_gram23_run : box11070_12_gram22_left.bind (run row11070Orientation.signs 7 0xa9b8b87587baa7b5b875b5a48742) = box11070_12_gram23_run0 :=
  box11070_12_gram23_run0_eq

def box11070_12_gram23 : Tree 12 := .close 7 0xa9b8b87587baa7b5b875b5a48742
private theorem box11070_12_gram23_checked : box11070_12_gram23.checkToFrom row11070Orientation.signs (fun _ => false) box11070_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box11070_12_gram23_run (by decide +kernel)

private def box11070_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_12_gram22_right.bind (run row11070Orientation.signs 4 0x42a5a285826565a4))).map Grid.toRows)
private def box11070_12_gram24_run0 : Option (Grid 12) := box11070_12_gram24_run0Rows.map Grid.ofRows
private theorem box11070_12_gram24_run0_eq : (box11070_12_gram22_right.bind (run row11070Orientation.signs 4 0x42a5a285826565a4)) = box11070_12_gram24_run0 := by decide +kernel

private theorem box11070_12_gram24_run : box11070_12_gram22_right.bind (run row11070Orientation.signs 4 0x42a5a285826565a4) = box11070_12_gram24_run0 :=
  box11070_12_gram24_run0_eq

def box11070_12_gram24 : Tree 12 := .close 4 0x42a5a285826565a4
private theorem box11070_12_gram24_checked : box11070_12_gram24.checkToFrom row11070Orientation.signs (fun _ => false) box11070_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box11070_12_gram24_run (by decide +kernel)

def box11070_12_gram22 : Tree 12 := .split 26 0xb5a8b4a68496b87582658742b8a986a9b5a865a88265b5a4a964a6b9b8a986a965a8a964b896849674baa6b986a9a9b6b9a6b4a6 4 5 (48691942600306) box11070_12_gram23 box11070_12_gram24
private theorem box11070_12_gram22_checked : box11070_12_gram22.checkToFrom row11070Orientation.signs (fun _ => false) box11070_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box11070_12_gram22_run box11070_12_gram22_left_eq box11070_12_gram22_right_eq box11070_12_gram23_checked box11070_12_gram24_checked

def box11070_12_gram18 : Tree 12 := .split 3 0x74a582a5a254 6 10 (-89529301071551) box11070_12_gram19 box11070_12_gram22
private theorem box11070_12_gram18_checked : box11070_12_gram18.checkToFrom row11070Orientation.signs (fun _ => false) box11070_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box11070_12_gram18_run box11070_12_gram18_left_eq box11070_12_gram18_right_eq box11070_12_gram19_checked box11070_12_gram22_checked

private def box11070_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_12_gram17_right.bind (run row11070Orientation.signs 2 0x765474a5))).map Grid.toRows)
private def box11070_12_gram25_run0 : Option (Grid 12) := box11070_12_gram25_run0Rows.map Grid.ofRows
private theorem box11070_12_gram25_run0_eq : (box11070_12_gram17_right.bind (run row11070Orientation.signs 2 0x765474a5)) = box11070_12_gram25_run0 := by decide +kernel

private theorem box11070_12_gram25_run : box11070_12_gram17_right.bind (run row11070Orientation.signs 2 0x765474a5) = box11070_12_gram25_run0 :=
  box11070_12_gram25_run0_eq

private def box11070_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_12_gram25_run0 0 0 6 10 (-89529301071551) false).map Grid.toRows)
private def box11070_12_gram25_left : Option (Grid 12) := box11070_12_gram25_leftRows.map Grid.ofRows
private theorem box11070_12_gram25_left_eq : splitChild? row11070Orientation.signs box11070_12_gram25_run0 0 0 6 10 (-89529301071551) false = box11070_12_gram25_left := by decide +kernel

private def box11070_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_12_gram25_run0 0 0 6 10 (-89529301071551) true).map Grid.toRows)
private def box11070_12_gram25_right : Option (Grid 12) := box11070_12_gram25_rightRows.map Grid.ofRows
private theorem box11070_12_gram25_right_eq : splitChild? row11070Orientation.signs box11070_12_gram25_run0 0 0 6 10 (-89529301071551) true = box11070_12_gram25_right := by decide +kernel

private def box11070_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_12_gram25_left.bind (run row11070Orientation.signs 20 0x54bab5a8b486b8758465b5a454bab8a9b5a865a8b8a6b896876186a9b8a5b5a4869484a9b4a6a964))).map Grid.toRows)
private def box11070_12_gram26_run0 : Option (Grid 12) := box11070_12_gram26_run0Rows.map Grid.ofRows
private theorem box11070_12_gram26_run0_eq : (box11070_12_gram25_left.bind (run row11070Orientation.signs 20 0x54bab5a8b486b8758465b5a454bab8a9b5a865a8b8a6b896876186a9b8a5b5a4869484a9b4a6a964)) = box11070_12_gram26_run0 := by decide +kernel

private theorem box11070_12_gram26_run : box11070_12_gram25_left.bind (run row11070Orientation.signs 20 0x54bab5a8b486b8758465b5a454bab8a9b5a865a8b8a6b896876186a9b8a5b5a4869484a9b4a6a964) = box11070_12_gram26_run0 :=
  box11070_12_gram26_run0_eq

def box11070_12_gram26 : Tree 12 := .close 20 0x54bab5a8b486b8758465b5a454bab8a9b5a865a8b8a6b896876186a9b8a5b5a4869484a9b4a6a964
private theorem box11070_12_gram26_checked : box11070_12_gram26.checkToFrom row11070Orientation.signs (fun _ => false) box11070_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box11070_12_gram26_run (by decide +kernel)

private def box11070_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_12_gram25_right.bind (run row11070Orientation.signs 9 0xb8a9a9b8b9a8b896b8a5b5a486a9a9b6b4a6))).map Grid.toRows)
private def box11070_12_gram27_run0 : Option (Grid 12) := box11070_12_gram27_run0Rows.map Grid.ofRows
private theorem box11070_12_gram27_run0_eq : (box11070_12_gram25_right.bind (run row11070Orientation.signs 9 0xb8a9a9b8b9a8b896b8a5b5a486a9a9b6b4a6)) = box11070_12_gram27_run0 := by decide +kernel

private theorem box11070_12_gram27_run : box11070_12_gram25_right.bind (run row11070Orientation.signs 9 0xb8a9a9b8b9a8b896b8a5b5a486a9a9b6b4a6) = box11070_12_gram27_run0 :=
  box11070_12_gram27_run0_eq

def box11070_12_gram27 : Tree 12 := .close 9 0xb8a9a9b8b9a8b896b8a5b5a486a9a9b6b4a6
private theorem box11070_12_gram27_checked : box11070_12_gram27.checkToFrom row11070Orientation.signs (fun _ => false) box11070_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box11070_12_gram27_run (by decide +kernel)

def box11070_12_gram25 : Tree 12 := .split 2 0x765474a5 6 10 (-89529301071551) box11070_12_gram26 box11070_12_gram27
private theorem box11070_12_gram25_checked : box11070_12_gram25.checkToFrom row11070Orientation.signs (fun _ => false) box11070_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box11070_12_gram25_run box11070_12_gram25_left_eq box11070_12_gram25_right_eq box11070_12_gram26_checked box11070_12_gram27_checked

def box11070_12_gram17 : Tree 12 := .split 0 0x0 4 5 (70795723716155) box11070_12_gram18 box11070_12_gram25
private theorem box11070_12_gram17_checked : box11070_12_gram17.checkToFrom row11070Orientation.signs (fun _ => false) box11070_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box11070_12_gram17_run box11070_12_gram17_left_eq box11070_12_gram17_right_eq box11070_12_gram18_checked box11070_12_gram25_checked

def box11070_12_gram1 : Tree 12 := .split 0 0x0 6 10 (-129216384023914) box11070_12_gram2 box11070_12_gram17
private theorem box11070_12_gram1_checked : box11070_12_gram1.checkToFrom row11070Orientation.signs (fun _ => false) box11070_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box11070_12_gram1_run box11070_12_gram1_left_eq box11070_12_gram1_right_eq box11070_12_gram2_checked box11070_12_gram17_checked

private def box11070_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_12_gram0_right.bind (run row11070Orientation.signs 1 0x42a5))).map Grid.toRows)
private def box11070_12_gram28_run0 : Option (Grid 12) := box11070_12_gram28_run0Rows.map Grid.ofRows
private theorem box11070_12_gram28_run0_eq : (box11070_12_gram0_right.bind (run row11070Orientation.signs 1 0x42a5)) = box11070_12_gram28_run0 := by decide +kernel

private theorem box11070_12_gram28_run : box11070_12_gram0_right.bind (run row11070Orientation.signs 1 0x42a5) = box11070_12_gram28_run0 :=
  box11070_12_gram28_run0_eq

def box11070_12_gram28 : Tree 12 := .close 1 0x42a5
private theorem box11070_12_gram28_checked : box11070_12_gram28.checkToFrom row11070Orientation.signs (fun _ => false) box11070_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box11070_12_gram28_run (by decide +kernel)

def box11070_12_gram0 : Tree 12 := .split 1 0xa6b9 4 5 (115003285947853) box11070_12_gram1 box11070_12_gram28
private theorem box11070_12_gram0_checked : box11070_12_gram0.checkToFrom row11070Orientation.signs (fun _ => false) box11070_12_start = true :=
  Tree.checkToFrom_split_eq box11070_12_gram0_run box11070_12_gram0_left_eq box11070_12_gram0_right_eq box11070_12_gram1_checked box11070_12_gram28_checked

def box11070_12 : CoherenceTree 12 := .box box11070_12_gram0

theorem box11070_12_checked : box11070_12.withAngles row11070Pattern row11070Orientation.signs row11070Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11070Pattern) (s := row11070Orientation.signs) (cuts := row11070Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box11070_12_gram0)
    box11070_12_start_eq box11070_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
