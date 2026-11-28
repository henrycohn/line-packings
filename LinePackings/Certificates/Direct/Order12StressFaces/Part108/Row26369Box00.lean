module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26369 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26369_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26369Pattern row26369Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box26369_0_start : Option (Grid 12) := box26369_0_startRows.map Grid.ofRows
private theorem box26369_0_start_eq : (some (angleStart row26369Pattern row26369Cuts (203787883138514, 204157319045446))) = box26369_0_start := by decide +kernel

private def box26369_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_0_start.bind (run row26369Orientation.signs 11 0x7395759885a732107598859354939153904385312160))).map Grid.toRows)
private def box26369_0_gram0_run0 : Option (Grid 12) := box26369_0_gram0_run0Rows.map Grid.ofRows
private theorem box26369_0_gram0_run0_eq : (box26369_0_start.bind (run row26369Orientation.signs 11 0x7395759885a732107598859354939153904385312160)) = box26369_0_gram0_run0 := by decide +kernel

private theorem box26369_0_gram0_run : box26369_0_start.bind (run row26369Orientation.signs 11 0x7395759885a732107598859354939153904385312160) = box26369_0_gram0_run0 :=
  box26369_0_gram0_run0_eq

private def box26369_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_0_gram0_run0 0 0 0 7 (108883598559678) false).map Grid.toRows)
private def box26369_0_gram0_left : Option (Grid 12) := box26369_0_gram0_leftRows.map Grid.ofRows
private theorem box26369_0_gram0_left_eq : splitChild? row26369Orientation.signs box26369_0_gram0_run0 0 0 0 7 (108883598559678) false = box26369_0_gram0_left := by decide +kernel

private def box26369_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_0_gram0_run0 0 0 0 7 (108883598559678) true).map Grid.toRows)
private def box26369_0_gram0_right : Option (Grid 12) := box26369_0_gram0_rightRows.map Grid.ofRows
private theorem box26369_0_gram0_right_eq : splitChild? row26369Orientation.signs box26369_0_gram0_run0 0 0 0 7 (108883598559678) true = box26369_0_gram0_right := by decide +kernel

private theorem box26369_0_gram1_run : box26369_0_gram0_left.bind (run row26369Orientation.signs 0 0x0) = box26369_0_gram0_left :=
  run_from_zero row26369Orientation.signs 0 box26369_0_gram0_left

private def box26369_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_0_gram0_left 0 0 4 7 (-102907027473095) false).map Grid.toRows)
private def box26369_0_gram1_left : Option (Grid 12) := box26369_0_gram1_leftRows.map Grid.ofRows
private theorem box26369_0_gram1_left_eq : splitChild? row26369Orientation.signs box26369_0_gram0_left 0 0 4 7 (-102907027473095) false = box26369_0_gram1_left := by decide +kernel

private def box26369_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_0_gram0_left 0 0 4 7 (-102907027473095) true).map Grid.toRows)
private def box26369_0_gram1_right : Option (Grid 12) := box26369_0_gram1_rightRows.map Grid.ofRows
private theorem box26369_0_gram1_right_eq : splitChild? row26369Orientation.signs box26369_0_gram0_left 0 0 4 7 (-102907027473095) true = box26369_0_gram1_right := by decide +kernel

private def box26369_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_0_gram1_left.bind (run row26369Orientation.signs 2 0x71947340))).map Grid.toRows)
private def box26369_0_gram2_run0 : Option (Grid 12) := box26369_0_gram2_run0Rows.map Grid.ofRows
private theorem box26369_0_gram2_run0_eq : (box26369_0_gram1_left.bind (run row26369Orientation.signs 2 0x71947340)) = box26369_0_gram2_run0 := by decide +kernel

private theorem box26369_0_gram2_run : box26369_0_gram1_left.bind (run row26369Orientation.signs 2 0x71947340) = box26369_0_gram2_run0 :=
  box26369_0_gram2_run0_eq

private def box26369_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_0_gram2_run0 0 0 0 7 (61246738316794) false).map Grid.toRows)
private def box26369_0_gram2_left : Option (Grid 12) := box26369_0_gram2_leftRows.map Grid.ofRows
private theorem box26369_0_gram2_left_eq : splitChild? row26369Orientation.signs box26369_0_gram2_run0 0 0 0 7 (61246738316794) false = box26369_0_gram2_left := by decide +kernel

private def box26369_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_0_gram2_run0 0 0 0 7 (61246738316794) true).map Grid.toRows)
private def box26369_0_gram2_right : Option (Grid 12) := box26369_0_gram2_rightRows.map Grid.ofRows
private theorem box26369_0_gram2_right_eq : splitChild? row26369Orientation.signs box26369_0_gram2_run0 0 0 0 7 (61246738316794) true = box26369_0_gram2_right := by decide +kernel

private def box26369_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_0_gram2_left.bind (run row26369Orientation.signs 6 0x759375417340714074307130))).map Grid.toRows)
private def box26369_0_gram3_run0 : Option (Grid 12) := box26369_0_gram3_run0Rows.map Grid.ofRows
private theorem box26369_0_gram3_run0_eq : (box26369_0_gram2_left.bind (run row26369Orientation.signs 6 0x759375417340714074307130)) = box26369_0_gram3_run0 := by decide +kernel

private theorem box26369_0_gram3_run : box26369_0_gram2_left.bind (run row26369Orientation.signs 6 0x759375417340714074307130) = box26369_0_gram3_run0 :=
  box26369_0_gram3_run0_eq

def box26369_0_gram3 : Tree 12 := .close 6 0x759375417340714074307130
private theorem box26369_0_gram3_checked : box26369_0_gram3.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box26369_0_gram3_run (by decide +kernel)

private def box26369_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_0_gram2_right.bind (run row26369Orientation.signs 19 0x9083907380439072847073407094928390728271827032707340743071307094809390727430))).map Grid.toRows)
private def box26369_0_gram4_run0 : Option (Grid 12) := box26369_0_gram4_run0Rows.map Grid.ofRows
private theorem box26369_0_gram4_run0_eq : (box26369_0_gram2_right.bind (run row26369Orientation.signs 19 0x9083907380439072847073407094928390728271827032707340743071307094809390727430)) = box26369_0_gram4_run0 := by decide +kernel

private theorem box26369_0_gram4_run : box26369_0_gram2_right.bind (run row26369Orientation.signs 19 0x9083907380439072847073407094928390728271827032707340743071307094809390727430) = box26369_0_gram4_run0 :=
  box26369_0_gram4_run0_eq

def box26369_0_gram4 : Tree 12 := .close 19 0x9083907380439072847073407094928390728271827032707340743071307094809390727430
private theorem box26369_0_gram4_checked : box26369_0_gram4.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box26369_0_gram4_run (by decide +kernel)

def box26369_0_gram2 : Tree 12 := .split 2 0x71947340 0 7 (61246738316794) box26369_0_gram3 box26369_0_gram4
private theorem box26369_0_gram2_checked : box26369_0_gram2.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box26369_0_gram2_run box26369_0_gram2_left_eq box26369_0_gram2_right_eq box26369_0_gram3_checked box26369_0_gram4_checked

private theorem box26369_0_gram5_run : box26369_0_gram1_right.bind (run row26369Orientation.signs 0 0x0) = box26369_0_gram1_right :=
  run_from_zero row26369Orientation.signs 0 box26369_0_gram1_right

private def box26369_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_0_gram1_right 0 0 0 7 (61246738316794) false).map Grid.toRows)
private def box26369_0_gram5_left : Option (Grid 12) := box26369_0_gram5_leftRows.map Grid.ofRows
private theorem box26369_0_gram5_left_eq : splitChild? row26369Orientation.signs box26369_0_gram1_right 0 0 0 7 (61246738316794) false = box26369_0_gram5_left := by decide +kernel

private def box26369_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_0_gram1_right 0 0 0 7 (61246738316794) true).map Grid.toRows)
private def box26369_0_gram5_right : Option (Grid 12) := box26369_0_gram5_rightRows.map Grid.ofRows
private theorem box26369_0_gram5_right_eq : splitChild? row26369Orientation.signs box26369_0_gram1_right 0 0 0 7 (61246738316794) true = box26369_0_gram5_right := by decide +kernel

private def box26369_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_0_gram5_left.bind (run row26369Orientation.signs 18 0x937292414231213073203210329792838273913292818271213073207120321021303270))).map Grid.toRows)
private def box26369_0_gram6_run0 : Option (Grid 12) := box26369_0_gram6_run0Rows.map Grid.ofRows
private theorem box26369_0_gram6_run0_eq : (box26369_0_gram5_left.bind (run row26369Orientation.signs 18 0x937292414231213073203210329792838273913292818271213073207120321021303270)) = box26369_0_gram6_run0 := by decide +kernel

private theorem box26369_0_gram6_run : box26369_0_gram5_left.bind (run row26369Orientation.signs 18 0x937292414231213073203210329792838273913292818271213073207120321021303270) = box26369_0_gram6_run0 :=
  box26369_0_gram6_run0_eq

def box26369_0_gram6 : Tree 12 := .close 18 0x937292414231213073203210329792838273913292818271213073207120321021303270
private theorem box26369_0_gram6_checked : box26369_0_gram6.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box26369_0_gram6_run (by decide +kernel)

private def box26369_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_0_gram5_right.bind (run row26369Orientation.signs 6 0x213080939072327073407130))).map Grid.toRows)
private def box26369_0_gram7_run0 : Option (Grid 12) := box26369_0_gram7_run0Rows.map Grid.ofRows
private theorem box26369_0_gram7_run0_eq : (box26369_0_gram5_right.bind (run row26369Orientation.signs 6 0x213080939072327073407130)) = box26369_0_gram7_run0 := by decide +kernel

private theorem box26369_0_gram7_run : box26369_0_gram5_right.bind (run row26369Orientation.signs 6 0x213080939072327073407130) = box26369_0_gram7_run0 :=
  box26369_0_gram7_run0_eq

private def box26369_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_0_gram7_run0 0 0 4 7 (-58258452773503) false).map Grid.toRows)
private def box26369_0_gram7_left : Option (Grid 12) := box26369_0_gram7_leftRows.map Grid.ofRows
private theorem box26369_0_gram7_left_eq : splitChild? row26369Orientation.signs box26369_0_gram7_run0 0 0 4 7 (-58258452773503) false = box26369_0_gram7_left := by decide +kernel

private def box26369_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_0_gram7_run0 0 0 4 7 (-58258452773503) true).map Grid.toRows)
private def box26369_0_gram7_right : Option (Grid 12) := box26369_0_gram7_rightRows.map Grid.ofRows
private theorem box26369_0_gram7_right_eq : splitChild? row26369Orientation.signs box26369_0_gram7_run0 0 0 4 7 (-58258452773503) true = box26369_0_gram7_right := by decide +kernel

private def box26369_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_0_gram7_left.bind (run row26369Orientation.signs 10 0x9072928182717041827091407140719470949074))).map Grid.toRows)
private def box26369_0_gram8_run0 : Option (Grid 12) := box26369_0_gram8_run0Rows.map Grid.ofRows
private theorem box26369_0_gram8_run0_eq : (box26369_0_gram7_left.bind (run row26369Orientation.signs 10 0x9072928182717041827091407140719470949074)) = box26369_0_gram8_run0 := by decide +kernel

private theorem box26369_0_gram8_run : box26369_0_gram7_left.bind (run row26369Orientation.signs 10 0x9072928182717041827091407140719470949074) = box26369_0_gram8_run0 :=
  box26369_0_gram8_run0_eq

def box26369_0_gram8 : Tree 12 := .close 10 0x9072928182717041827091407140719470949074
private theorem box26369_0_gram8_checked : box26369_0_gram8.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box26369_0_gram8_run (by decide +kernel)

private def box26369_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_0_gram7_right.bind (run row26369Orientation.signs 16 0x918598519140913085a790729281a82182702130804375418470327073407140))).map Grid.toRows)
private def box26369_0_gram9_run0 : Option (Grid 12) := box26369_0_gram9_run0Rows.map Grid.ofRows
private theorem box26369_0_gram9_run0_eq : (box26369_0_gram7_right.bind (run row26369Orientation.signs 16 0x918598519140913085a790729281a82182702130804375418470327073407140)) = box26369_0_gram9_run0 := by decide +kernel

private theorem box26369_0_gram9_run : box26369_0_gram7_right.bind (run row26369Orientation.signs 16 0x918598519140913085a790729281a82182702130804375418470327073407140) = box26369_0_gram9_run0 :=
  box26369_0_gram9_run0_eq

def box26369_0_gram9 : Tree 12 := .close 16 0x918598519140913085a790729281a82182702130804375418470327073407140
private theorem box26369_0_gram9_checked : box26369_0_gram9.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box26369_0_gram9_run (by decide +kernel)

def box26369_0_gram7 : Tree 12 := .split 6 0x213080939072327073407130 4 7 (-58258452773503) box26369_0_gram8 box26369_0_gram9
private theorem box26369_0_gram7_checked : box26369_0_gram7.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box26369_0_gram7_run box26369_0_gram7_left_eq box26369_0_gram7_right_eq box26369_0_gram8_checked box26369_0_gram9_checked

def box26369_0_gram5 : Tree 12 := .split 0 0x0 0 7 (61246738316794) box26369_0_gram6 box26369_0_gram7
private theorem box26369_0_gram5_checked : box26369_0_gram5.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box26369_0_gram5_run box26369_0_gram5_left_eq box26369_0_gram5_right_eq box26369_0_gram6_checked box26369_0_gram7_checked

def box26369_0_gram1 : Tree 12 := .split 0 0x0 4 7 (-102907027473095) box26369_0_gram2 box26369_0_gram5
private theorem box26369_0_gram1_checked : box26369_0_gram1.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box26369_0_gram1_run box26369_0_gram1_left_eq box26369_0_gram1_right_eq box26369_0_gram2_checked box26369_0_gram5_checked

private theorem box26369_0_gram10_run : box26369_0_gram0_right.bind (run row26369Orientation.signs 0 0x0) = box26369_0_gram0_right :=
  run_from_zero row26369Orientation.signs 0 box26369_0_gram0_right

private def box26369_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_0_gram0_right 0 0 4 7 (-108883598559678) false).map Grid.toRows)
private def box26369_0_gram10_left : Option (Grid 12) := box26369_0_gram10_leftRows.map Grid.ofRows
private theorem box26369_0_gram10_left_eq : splitChild? row26369Orientation.signs box26369_0_gram0_right 0 0 4 7 (-108883598559678) false = box26369_0_gram10_left := by decide +kernel

private def box26369_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_0_gram0_right 0 0 4 7 (-108883598559678) true).map Grid.toRows)
private def box26369_0_gram10_right : Option (Grid 12) := box26369_0_gram10_rightRows.map Grid.ofRows
private theorem box26369_0_gram10_right_eq : splitChild? row26369Orientation.signs box26369_0_gram0_right 0 0 4 7 (-108883598559678) true = box26369_0_gram10_right := by decide +kernel

private theorem box26369_0_gram11_run : box26369_0_gram10_left.bind (run row26369Orientation.signs 0 0x0) = box26369_0_gram10_left :=
  run_from_zero row26369Orientation.signs 0 box26369_0_gram10_left

private def box26369_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_0_gram10_left 0 0 0 7 (156520458802562) false).map Grid.toRows)
private def box26369_0_gram11_left : Option (Grid 12) := box26369_0_gram11_leftRows.map Grid.ofRows
private theorem box26369_0_gram11_left_eq : splitChild? row26369Orientation.signs box26369_0_gram10_left 0 0 0 7 (156520458802562) false = box26369_0_gram11_left := by decide +kernel

private def box26369_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_0_gram10_left 0 0 0 7 (156520458802562) true).map Grid.toRows)
private def box26369_0_gram11_right : Option (Grid 12) := box26369_0_gram11_rightRows.map Grid.ofRows
private theorem box26369_0_gram11_right_eq : splitChild? row26369Orientation.signs box26369_0_gram10_left 0 0 0 7 (156520458802562) true = box26369_0_gram11_right := by decide +kernel

private def box26369_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_0_gram11_left.bind (run row26369Orientation.signs 2 0x71307340))).map Grid.toRows)
private def box26369_0_gram12_run0 : Option (Grid 12) := box26369_0_gram12_run0Rows.map Grid.ofRows
private theorem box26369_0_gram12_run0_eq : (box26369_0_gram11_left.bind (run row26369Orientation.signs 2 0x71307340)) = box26369_0_gram12_run0 := by decide +kernel

private theorem box26369_0_gram12_run : box26369_0_gram11_left.bind (run row26369Orientation.signs 2 0x71307340) = box26369_0_gram12_run0 :=
  box26369_0_gram12_run0_eq

private def box26369_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_0_gram12_run0 0 0 4 7 (-155906185590736) false).map Grid.toRows)
private def box26369_0_gram12_left : Option (Grid 12) := box26369_0_gram12_leftRows.map Grid.ofRows
private theorem box26369_0_gram12_left_eq : splitChild? row26369Orientation.signs box26369_0_gram12_run0 0 0 4 7 (-155906185590736) false = box26369_0_gram12_left := by decide +kernel

private def box26369_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_0_gram12_run0 0 0 4 7 (-155906185590736) true).map Grid.toRows)
private def box26369_0_gram12_right : Option (Grid 12) := box26369_0_gram12_rightRows.map Grid.ofRows
private theorem box26369_0_gram12_right_eq : splitChild? row26369Orientation.signs box26369_0_gram12_run0 0 0 4 7 (-155906185590736) true = box26369_0_gram12_right := by decide +kernel

private def box26369_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_0_gram12_left.bind (run row26369Orientation.signs 5 0x92839273827332707340))).map Grid.toRows)
private def box26369_0_gram13_run0 : Option (Grid 12) := box26369_0_gram13_run0Rows.map Grid.ofRows
private theorem box26369_0_gram13_run0_eq : (box26369_0_gram12_left.bind (run row26369Orientation.signs 5 0x92839273827332707340)) = box26369_0_gram13_run0 := by decide +kernel

private theorem box26369_0_gram13_run : box26369_0_gram12_left.bind (run row26369Orientation.signs 5 0x92839273827332707340) = box26369_0_gram13_run0 :=
  box26369_0_gram13_run0_eq

def box26369_0_gram13 : Tree 12 := .close 5 0x92839273827332707340
private theorem box26369_0_gram13_checked : box26369_0_gram13.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box26369_0_gram13_run (by decide +kernel)

private def box26369_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_0_gram12_right.bind (run row26369Orientation.signs 9 0x71a5a195a975915475935497759454977140))).map Grid.toRows)
private def box26369_0_gram14_run0 : Option (Grid 12) := box26369_0_gram14_run0Rows.map Grid.ofRows
private theorem box26369_0_gram14_run0_eq : (box26369_0_gram12_right.bind (run row26369Orientation.signs 9 0x71a5a195a975915475935497759454977140)) = box26369_0_gram14_run0 := by decide +kernel

private theorem box26369_0_gram14_run : box26369_0_gram12_right.bind (run row26369Orientation.signs 9 0x71a5a195a975915475935497759454977140) = box26369_0_gram14_run0 :=
  box26369_0_gram14_run0_eq

def box26369_0_gram14 : Tree 12 := .close 9 0x71a5a195a975915475935497759454977140
private theorem box26369_0_gram14_checked : box26369_0_gram14.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box26369_0_gram14_run (by decide +kernel)

def box26369_0_gram12 : Tree 12 := .split 2 0x71307340 4 7 (-155906185590736) box26369_0_gram13 box26369_0_gram14
private theorem box26369_0_gram12_checked : box26369_0_gram12.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_gram11_left = true :=
  Tree.checkToFrom_split_eq box26369_0_gram12_run box26369_0_gram12_left_eq box26369_0_gram12_right_eq box26369_0_gram13_checked box26369_0_gram14_checked

private def box26369_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_0_gram11_right.bind (run row26369Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26369_0_gram15_run0 : Option (Grid 12) := box26369_0_gram15_run0Rows.map Grid.ofRows
private theorem box26369_0_gram15_run0_eq : (box26369_0_gram11_right.bind (run row26369Orientation.signs 1 0x7340)) = box26369_0_gram15_run0 := by decide +kernel

private theorem box26369_0_gram15_run : box26369_0_gram11_right.bind (run row26369Orientation.signs 1 0x7340) = box26369_0_gram15_run0 :=
  box26369_0_gram15_run0_eq

private def box26369_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_0_gram15_run0 0 0 4 7 (-156520458802562) false).map Grid.toRows)
private def box26369_0_gram15_left : Option (Grid 12) := box26369_0_gram15_leftRows.map Grid.ofRows
private theorem box26369_0_gram15_left_eq : splitChild? row26369Orientation.signs box26369_0_gram15_run0 0 0 4 7 (-156520458802562) false = box26369_0_gram15_left := by decide +kernel

private def box26369_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_0_gram15_run0 0 0 4 7 (-156520458802562) true).map Grid.toRows)
private def box26369_0_gram15_right : Option (Grid 12) := box26369_0_gram15_rightRows.map Grid.ofRows
private theorem box26369_0_gram15_right_eq : splitChild? row26369Orientation.signs box26369_0_gram15_run0 0 0 4 7 (-156520458802562) true = box26369_0_gram15_right := by decide +kernel

private def box26369_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_0_gram15_left.bind (run row26369Orientation.signs 6 0x319593759184759384737340))).map Grid.toRows)
private def box26369_0_gram16_run0 : Option (Grid 12) := box26369_0_gram16_run0Rows.map Grid.ofRows
private theorem box26369_0_gram16_run0_eq : (box26369_0_gram15_left.bind (run row26369Orientation.signs 6 0x319593759184759384737340)) = box26369_0_gram16_run0 := by decide +kernel

private theorem box26369_0_gram16_run : box26369_0_gram15_left.bind (run row26369Orientation.signs 6 0x319593759184759384737340) = box26369_0_gram16_run0 :=
  box26369_0_gram16_run0_eq

def box26369_0_gram16 : Tree 12 := .close 6 0x319593759184759384737340
private theorem box26369_0_gram16_checked : box26369_0_gram16.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box26369_0_gram16_run (by decide +kernel)

private def box26369_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_0_gram15_right.bind (run row26369Orientation.signs 18 0x5031539885a75041a8212130a195a97575949154327054977594759885a7549775945497))).map Grid.toRows)
private def box26369_0_gram17_run0 : Option (Grid 12) := box26369_0_gram17_run0Rows.map Grid.ofRows
private theorem box26369_0_gram17_run0_eq : (box26369_0_gram15_right.bind (run row26369Orientation.signs 18 0x5031539885a75041a8212130a195a97575949154327054977594759885a7549775945497)) = box26369_0_gram17_run0 := by decide +kernel

private theorem box26369_0_gram17_run : box26369_0_gram15_right.bind (run row26369Orientation.signs 18 0x5031539885a75041a8212130a195a97575949154327054977594759885a7549775945497) = box26369_0_gram17_run0 :=
  box26369_0_gram17_run0_eq

def box26369_0_gram17 : Tree 12 := .close 18 0x5031539885a75041a8212130a195a97575949154327054977594759885a7549775945497
private theorem box26369_0_gram17_checked : box26369_0_gram17.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box26369_0_gram17_run (by decide +kernel)

def box26369_0_gram15 : Tree 12 := .split 1 0x7340 4 7 (-156520458802562) box26369_0_gram16 box26369_0_gram17
private theorem box26369_0_gram15_checked : box26369_0_gram15.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box26369_0_gram15_run box26369_0_gram15_left_eq box26369_0_gram15_right_eq box26369_0_gram16_checked box26369_0_gram17_checked

def box26369_0_gram11 : Tree 12 := .split 0 0x0 0 7 (156520458802562) box26369_0_gram12 box26369_0_gram15
private theorem box26369_0_gram11_checked : box26369_0_gram11.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_gram10_left = true :=
  Tree.checkToFrom_split_eq box26369_0_gram11_run box26369_0_gram11_left_eq box26369_0_gram11_right_eq box26369_0_gram12_checked box26369_0_gram15_checked

private theorem box26369_0_gram18_run : box26369_0_gram10_right.bind (run row26369Orientation.signs 0 0x0) = box26369_0_gram10_right :=
  run_from_zero row26369Orientation.signs 0 box26369_0_gram10_right

private def box26369_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_0_gram10_right 0 0 0 7 (156520458802562) false).map Grid.toRows)
private def box26369_0_gram18_left : Option (Grid 12) := box26369_0_gram18_leftRows.map Grid.ofRows
private theorem box26369_0_gram18_left_eq : splitChild? row26369Orientation.signs box26369_0_gram10_right 0 0 0 7 (156520458802562) false = box26369_0_gram18_left := by decide +kernel

private def box26369_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_0_gram10_right 0 0 0 7 (156520458802562) true).map Grid.toRows)
private def box26369_0_gram18_right : Option (Grid 12) := box26369_0_gram18_rightRows.map Grid.ofRows
private theorem box26369_0_gram18_right_eq : splitChild? row26369Orientation.signs box26369_0_gram10_right 0 0 0 7 (156520458802562) true = box26369_0_gram18_right := by decide +kernel

private def box26369_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_0_gram18_left.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_0_gram19_run0 : Option (Grid 12) := box26369_0_gram19_run0Rows.map Grid.ofRows
private theorem box26369_0_gram19_run0_eq : (box26369_0_gram18_left.bind (run row26369Orientation.signs 1 0x7130)) = box26369_0_gram19_run0 := by decide +kernel

private theorem box26369_0_gram19_run : box26369_0_gram18_left.bind (run row26369Orientation.signs 1 0x7130) = box26369_0_gram19_run0 :=
  box26369_0_gram19_run0_eq

private def box26369_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_0_gram19_run0 0 0 4 7 (-61246738316794) false).map Grid.toRows)
private def box26369_0_gram19_left : Option (Grid 12) := box26369_0_gram19_leftRows.map Grid.ofRows
private theorem box26369_0_gram19_left_eq : splitChild? row26369Orientation.signs box26369_0_gram19_run0 0 0 4 7 (-61246738316794) false = box26369_0_gram19_left := by decide +kernel

private def box26369_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_0_gram19_run0 0 0 4 7 (-61246738316794) true).map Grid.toRows)
private def box26369_0_gram19_right : Option (Grid 12) := box26369_0_gram19_rightRows.map Grid.ofRows
private theorem box26369_0_gram19_right_eq : splitChild? row26369Orientation.signs box26369_0_gram19_run0 0 0 4 7 (-61246738316794) true = box26369_0_gram19_right := by decide +kernel

private theorem box26369_0_gram20_run : box26369_0_gram19_left.bind (run row26369Orientation.signs 0 0x0) = box26369_0_gram19_left :=
  run_from_zero row26369Orientation.signs 0 box26369_0_gram19_left

private def box26369_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_0_gram19_left 0 0 0 7 (132702028681120) false).map Grid.toRows)
private def box26369_0_gram20_left : Option (Grid 12) := box26369_0_gram20_leftRows.map Grid.ofRows
private theorem box26369_0_gram20_left_eq : splitChild? row26369Orientation.signs box26369_0_gram19_left 0 0 0 7 (132702028681120) false = box26369_0_gram20_left := by decide +kernel

private def box26369_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_0_gram19_left 0 0 0 7 (132702028681120) true).map Grid.toRows)
private def box26369_0_gram20_right : Option (Grid 12) := box26369_0_gram20_rightRows.map Grid.ofRows
private theorem box26369_0_gram20_right_eq : splitChild? row26369Orientation.signs box26369_0_gram19_left 0 0 0 7 (132702028681120) true = box26369_0_gram20_right := by decide +kernel

private def box26369_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_0_gram20_left.bind (run row26369Orientation.signs 7 0x7094907490729283827332707340))).map Grid.toRows)
private def box26369_0_gram21_run0 : Option (Grid 12) := box26369_0_gram21_run0Rows.map Grid.ofRows
private theorem box26369_0_gram21_run0_eq : (box26369_0_gram20_left.bind (run row26369Orientation.signs 7 0x7094907490729283827332707340)) = box26369_0_gram21_run0 := by decide +kernel

private theorem box26369_0_gram21_run : box26369_0_gram20_left.bind (run row26369Orientation.signs 7 0x7094907490729283827332707340) = box26369_0_gram21_run0 :=
  box26369_0_gram21_run0_eq

def box26369_0_gram21 : Tree 12 := .close 7 0x7094907490729283827332707340
private theorem box26369_0_gram21_checked : box26369_0_gram21.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box26369_0_gram21_run (by decide +kernel)

private def box26369_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_0_gram20_right.bind (run row26369Orientation.signs 16 0xa293a953a382a372a821739021808270907480939072a3879283827332707340))).map Grid.toRows)
private def box26369_0_gram22_run0 : Option (Grid 12) := box26369_0_gram22_run0Rows.map Grid.ofRows
private theorem box26369_0_gram22_run0_eq : (box26369_0_gram20_right.bind (run row26369Orientation.signs 16 0xa293a953a382a372a821739021808270907480939072a3879283827332707340)) = box26369_0_gram22_run0 := by decide +kernel

private theorem box26369_0_gram22_run : box26369_0_gram20_right.bind (run row26369Orientation.signs 16 0xa293a953a382a372a821739021808270907480939072a3879283827332707340) = box26369_0_gram22_run0 :=
  box26369_0_gram22_run0_eq

def box26369_0_gram22 : Tree 12 := .close 16 0xa293a953a382a372a821739021808270907480939072a3879283827332707340
private theorem box26369_0_gram22_checked : box26369_0_gram22.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box26369_0_gram22_run (by decide +kernel)

def box26369_0_gram20 : Tree 12 := .split 0 0x0 0 7 (132702028681120) box26369_0_gram21 box26369_0_gram22
private theorem box26369_0_gram20_checked : box26369_0_gram20.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_gram19_left = true :=
  Tree.checkToFrom_split_eq box26369_0_gram20_run box26369_0_gram20_left_eq box26369_0_gram20_right_eq box26369_0_gram21_checked box26369_0_gram22_checked

private def box26369_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_0_gram19_right.bind (run row26369Orientation.signs 21 0xa18771a5a195a982a951a82182709140a1958093a1829072928021808270913080939072927442707140))).map Grid.toRows)
private def box26369_0_gram23_run0 : Option (Grid 12) := box26369_0_gram23_run0Rows.map Grid.ofRows
private theorem box26369_0_gram23_run0_eq : (box26369_0_gram19_right.bind (run row26369Orientation.signs 21 0xa18771a5a195a982a951a82182709140a1958093a1829072928021808270913080939072927442707140)) = box26369_0_gram23_run0 := by decide +kernel

private theorem box26369_0_gram23_run : box26369_0_gram19_right.bind (run row26369Orientation.signs 21 0xa18771a5a195a982a951a82182709140a1958093a1829072928021808270913080939072927442707140) = box26369_0_gram23_run0 :=
  box26369_0_gram23_run0_eq

def box26369_0_gram23 : Tree 12 := .close 21 0xa18771a5a195a982a951a82182709140a1958093a1829072928021808270913080939072927442707140
private theorem box26369_0_gram23_checked : box26369_0_gram23.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box26369_0_gram23_run (by decide +kernel)

def box26369_0_gram19 : Tree 12 := .split 1 0x7130 4 7 (-61246738316794) box26369_0_gram20 box26369_0_gram23
private theorem box26369_0_gram19_checked : box26369_0_gram19.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box26369_0_gram19_run box26369_0_gram19_left_eq box26369_0_gram19_right_eq box26369_0_gram20_checked box26369_0_gram23_checked

private def box26369_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_0_gram18_right.bind (run row26369Orientation.signs 3 0x216080726072))).map Grid.toRows)
private def box26369_0_gram24_run0 : Option (Grid 12) := box26369_0_gram24_run0Rows.map Grid.ofRows
private theorem box26369_0_gram24_run0_eq : (box26369_0_gram18_right.bind (run row26369Orientation.signs 3 0x216080726072)) = box26369_0_gram24_run0 := by decide +kernel

private theorem box26369_0_gram24_run : box26369_0_gram18_right.bind (run row26369Orientation.signs 3 0x216080726072) = box26369_0_gram24_run0 :=
  box26369_0_gram24_run0_eq

private def box26369_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_0_gram24_run0 0 0 4 7 (-61246738316794) false).map Grid.toRows)
private def box26369_0_gram24_left : Option (Grid 12) := box26369_0_gram24_leftRows.map Grid.ofRows
private theorem box26369_0_gram24_left_eq : splitChild? row26369Orientation.signs box26369_0_gram24_run0 0 0 4 7 (-61246738316794) false = box26369_0_gram24_left := by decide +kernel

private def box26369_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_0_gram24_run0 0 0 4 7 (-61246738316794) true).map Grid.toRows)
private def box26369_0_gram24_right : Option (Grid 12) := box26369_0_gram24_rightRows.map Grid.ofRows
private theorem box26369_0_gram24_right_eq : splitChild? row26369Orientation.signs box26369_0_gram24_run0 0 0 4 7 (-61246738316794) true = box26369_0_gram24_right := by decide +kernel

private def box26369_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_0_gram24_left.bind (run row26369Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26369_0_gram25_run0 : Option (Grid 12) := box26369_0_gram25_run0Rows.map Grid.ofRows
private theorem box26369_0_gram25_run0_eq : (box26369_0_gram24_left.bind (run row26369Orientation.signs 1 0x7340)) = box26369_0_gram25_run0 := by decide +kernel

private theorem box26369_0_gram25_run : box26369_0_gram24_left.bind (run row26369Orientation.signs 1 0x7340) = box26369_0_gram25_run0 :=
  box26369_0_gram25_run0_eq

private def box26369_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_0_gram25_run0 0 0 0 7 (180338888924004) false).map Grid.toRows)
private def box26369_0_gram25_left : Option (Grid 12) := box26369_0_gram25_leftRows.map Grid.ofRows
private theorem box26369_0_gram25_left_eq : splitChild? row26369Orientation.signs box26369_0_gram25_run0 0 0 0 7 (180338888924004) false = box26369_0_gram25_left := by decide +kernel

private def box26369_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_0_gram25_run0 0 0 0 7 (180338888924004) true).map Grid.toRows)
private def box26369_0_gram25_right : Option (Grid 12) := box26369_0_gram25_rightRows.map Grid.ofRows
private theorem box26369_0_gram25_right_eq : splitChild? row26369Orientation.signs box26369_0_gram25_run0 0 0 0 7 (180338888924004) true = box26369_0_gram25_right := by decide +kernel

private def box26369_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_0_gram25_left.bind (run row26369Orientation.signs 18 0xa953a982a382a821928021808270a195809390728072a932a3879283a372827032707340))).map Grid.toRows)
private def box26369_0_gram26_run0 : Option (Grid 12) := box26369_0_gram26_run0Rows.map Grid.ofRows
private theorem box26369_0_gram26_run0_eq : (box26369_0_gram25_left.bind (run row26369Orientation.signs 18 0xa953a982a382a821928021808270a195809390728072a932a3879283a372827032707340)) = box26369_0_gram26_run0 := by decide +kernel

private theorem box26369_0_gram26_run : box26369_0_gram25_left.bind (run row26369Orientation.signs 18 0xa953a982a382a821928021808270a195809390728072a932a3879283a372827032707340) = box26369_0_gram26_run0 :=
  box26369_0_gram26_run0_eq

def box26369_0_gram26 : Tree 12 := .close 18 0xa953a982a382a821928021808270a195809390728072a932a3879283a372827032707340
private theorem box26369_0_gram26_checked : box26369_0_gram26.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_gram25_left = true :=
  Tree.checkToFrom_close_eq box26369_0_gram26_run (by decide +kernel)

private def box26369_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_0_gram25_right.bind (run row26369Orientation.signs 32 0x53a2a382a3528271a2512180327081307130a820a32073203298a387a087529380939283a182a87290728072827121405297429792838271827032707340714071307320))).map Grid.toRows)
private def box26369_0_gram27_run0 : Option (Grid 12) := box26369_0_gram27_run0Rows.map Grid.ofRows
private theorem box26369_0_gram27_run0_eq : (box26369_0_gram25_right.bind (run row26369Orientation.signs 32 0x53a2a382a3528271a2512180327081307130a820a32073203298a387a087529380939283a182a87290728072827121405297429792838271827032707340714071307320)) = box26369_0_gram27_run0 := by decide +kernel

private def box26369_0_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_0_gram27_run0.bind (run row26369Orientation.signs 2 0x53a2a382))).map Grid.toRows)
private def box26369_0_gram27_run32 : Option (Grid 12) := box26369_0_gram27_run32Rows.map Grid.ofRows
private theorem box26369_0_gram27_run32_eq : (box26369_0_gram27_run0.bind (run row26369Orientation.signs 2 0x53a2a382)) = box26369_0_gram27_run32 := by decide +kernel

private theorem box26369_0_gram27_run : box26369_0_gram25_right.bind (run row26369Orientation.signs 34 0x53a2a382a3528271a2512180327081307130a820a32073203298a387a087529380939283a182a87290728072827121405297429792838271827032707340714071307320) = box26369_0_gram27_run32 :=
  run_from_eq row26369Orientation.signs 32 2 0x53a2a382a3528271a2512180327081307130a820a32073203298a387a087529380939283a182a87290728072827121405297429792838271827032707340714071307320 box26369_0_gram27_run0_eq (box26369_0_gram27_run32_eq)

def box26369_0_gram27 : Tree 12 := .close 34 0x53a2a382a3528271a2512180327081307130a820a32073203298a387a087529380939283a182a87290728072827121405297429792838271827032707340714071307320
private theorem box26369_0_gram27_checked : box26369_0_gram27.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_gram25_right = true :=
  Tree.checkToFrom_close_eq box26369_0_gram27_run (by decide +kernel)

def box26369_0_gram25 : Tree 12 := .split 1 0x7340 0 7 (180338888924004) box26369_0_gram26 box26369_0_gram27
private theorem box26369_0_gram25_checked : box26369_0_gram25.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_gram24_left = true :=
  Tree.checkToFrom_split_eq box26369_0_gram25_run box26369_0_gram25_left_eq box26369_0_gram25_right_eq box26369_0_gram26_checked box26369_0_gram27_checked

private def box26369_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_0_gram24_right.bind (run row26369Orientation.signs 2 0x92744270))).map Grid.toRows)
private def box26369_0_gram28_run0 : Option (Grid 12) := box26369_0_gram28_run0Rows.map Grid.ofRows
private theorem box26369_0_gram28_run0_eq : (box26369_0_gram24_right.bind (run row26369Orientation.signs 2 0x92744270)) = box26369_0_gram28_run0 := by decide +kernel

private theorem box26369_0_gram28_run : box26369_0_gram24_right.bind (run row26369Orientation.signs 2 0x92744270) = box26369_0_gram28_run0 :=
  box26369_0_gram28_run0_eq

private def box26369_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_0_gram28_run0 0 0 0 7 (180338888924004) false).map Grid.toRows)
private def box26369_0_gram28_left : Option (Grid 12) := box26369_0_gram28_leftRows.map Grid.ofRows
private theorem box26369_0_gram28_left_eq : splitChild? row26369Orientation.signs box26369_0_gram28_run0 0 0 0 7 (180338888924004) false = box26369_0_gram28_left := by decide +kernel

private def box26369_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_0_gram28_run0 0 0 0 7 (180338888924004) true).map Grid.toRows)
private def box26369_0_gram28_right : Option (Grid 12) := box26369_0_gram28_rightRows.map Grid.ofRows
private theorem box26369_0_gram28_right_eq : splitChild? row26369Orientation.signs box26369_0_gram28_run0 0 0 0 7 (180338888924004) true = box26369_0_gram28_right := by decide +kernel

private def box26369_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_0_gram28_left.bind (run row26369Orientation.signs 18 0x321032a82198a38791a5a395a982a1828271a821218082708093a3729072734071407130))).map Grid.toRows)
private def box26369_0_gram29_run0 : Option (Grid 12) := box26369_0_gram29_run0Rows.map Grid.ofRows
private theorem box26369_0_gram29_run0_eq : (box26369_0_gram28_left.bind (run row26369Orientation.signs 18 0x321032a82198a38791a5a395a982a1828271a821218082708093a3729072734071407130)) = box26369_0_gram29_run0 := by decide +kernel

private theorem box26369_0_gram29_run : box26369_0_gram28_left.bind (run row26369Orientation.signs 18 0x321032a82198a38791a5a395a982a1828271a821218082708093a3729072734071407130) = box26369_0_gram29_run0 :=
  box26369_0_gram29_run0_eq

def box26369_0_gram29 : Tree 12 := .close 18 0x321032a82198a38791a5a395a982a1828271a821218082708093a3729072734071407130
private theorem box26369_0_gram29_checked : box26369_0_gram29.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box26369_0_gram29_run (by decide +kernel)

private def box26369_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_0_gram28_right.bind (run row26369Orientation.signs 20 0xa953a982a382a3728271a8213270734021303298a387a87282717341827032707340714071307320))).map Grid.toRows)
private def box26369_0_gram30_run0 : Option (Grid 12) := box26369_0_gram30_run0Rows.map Grid.ofRows
private theorem box26369_0_gram30_run0_eq : (box26369_0_gram28_right.bind (run row26369Orientation.signs 20 0xa953a982a382a3728271a8213270734021303298a387a87282717341827032707340714071307320)) = box26369_0_gram30_run0 := by decide +kernel

private theorem box26369_0_gram30_run : box26369_0_gram28_right.bind (run row26369Orientation.signs 20 0xa953a982a382a3728271a8213270734021303298a387a87282717341827032707340714071307320) = box26369_0_gram30_run0 :=
  box26369_0_gram30_run0_eq

def box26369_0_gram30 : Tree 12 := .close 20 0xa953a982a382a3728271a8213270734021303298a387a87282717341827032707340714071307320
private theorem box26369_0_gram30_checked : box26369_0_gram30.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box26369_0_gram30_run (by decide +kernel)

def box26369_0_gram28 : Tree 12 := .split 2 0x92744270 0 7 (180338888924004) box26369_0_gram29 box26369_0_gram30
private theorem box26369_0_gram28_checked : box26369_0_gram28.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_gram24_right = true :=
  Tree.checkToFrom_split_eq box26369_0_gram28_run box26369_0_gram28_left_eq box26369_0_gram28_right_eq box26369_0_gram29_checked box26369_0_gram30_checked

def box26369_0_gram24 : Tree 12 := .split 3 0x216080726072 4 7 (-61246738316794) box26369_0_gram25 box26369_0_gram28
private theorem box26369_0_gram24_checked : box26369_0_gram24.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_gram18_right = true :=
  Tree.checkToFrom_split_eq box26369_0_gram24_run box26369_0_gram24_left_eq box26369_0_gram24_right_eq box26369_0_gram25_checked box26369_0_gram28_checked

def box26369_0_gram18 : Tree 12 := .split 0 0x0 0 7 (156520458802562) box26369_0_gram19 box26369_0_gram24
private theorem box26369_0_gram18_checked : box26369_0_gram18.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_gram10_right = true :=
  Tree.checkToFrom_split_eq box26369_0_gram18_run box26369_0_gram18_left_eq box26369_0_gram18_right_eq box26369_0_gram19_checked box26369_0_gram24_checked

def box26369_0_gram10 : Tree 12 := .split 0 0x0 4 7 (-108883598559678) box26369_0_gram11 box26369_0_gram18
private theorem box26369_0_gram10_checked : box26369_0_gram10.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box26369_0_gram10_run box26369_0_gram10_left_eq box26369_0_gram10_right_eq box26369_0_gram11_checked box26369_0_gram18_checked

def box26369_0_gram0 : Tree 12 := .split 11 0x7395759885a732107598859354939153904385312160 0 7 (108883598559678) box26369_0_gram1 box26369_0_gram10
private theorem box26369_0_gram0_checked : box26369_0_gram0.checkToFrom row26369Orientation.signs (fun _ => false) box26369_0_start = true :=
  Tree.checkToFrom_split_eq box26369_0_gram0_run box26369_0_gram0_left_eq box26369_0_gram0_right_eq box26369_0_gram1_checked box26369_0_gram10_checked

def box26369_0 : CoherenceTree 12 := .box box26369_0_gram0

theorem box26369_0_checked : box26369_0.withAngles row26369Pattern row26369Orientation.signs row26369Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26369Pattern) (s := row26369Orientation.signs) (cuts := row26369Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box26369_0_gram0)
    box26369_0_start_eq box26369_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
