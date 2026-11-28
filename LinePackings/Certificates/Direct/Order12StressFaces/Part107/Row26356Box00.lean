module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26356 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26356_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26356Pattern row26356Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box26356_0_start : Option (Grid 12) := box26356_0_startRows.map Grid.ofRows
private theorem box26356_0_start_eq : (some (angleStart row26356Pattern row26356Cuts (203787883138514, 204157319045446))) = box26356_0_start := by decide +kernel

private def box26356_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_0_start.bind (run row26356Orientation.signs 7 0x86b4549350939153904352618531))).map Grid.toRows)
private def box26356_0_gram0_run0 : Option (Grid 12) := box26356_0_gram0_run0Rows.map Grid.ofRows
private theorem box26356_0_gram0_run0_eq : (box26356_0_start.bind (run row26356Orientation.signs 7 0x86b4549350939153904352618531)) = box26356_0_gram0_run0 := by decide +kernel

private theorem box26356_0_gram0_run : box26356_0_start.bind (run row26356Orientation.signs 7 0x86b4549350939153904352618531) = box26356_0_gram0_run0 :=
  box26356_0_gram0_run0_eq

private def box26356_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_0_gram0_run0 0 0 0 7 (108883598559678) false).map Grid.toRows)
private def box26356_0_gram0_left : Option (Grid 12) := box26356_0_gram0_leftRows.map Grid.ofRows
private theorem box26356_0_gram0_left_eq : splitChild? row26356Orientation.signs box26356_0_gram0_run0 0 0 0 7 (108883598559678) false = box26356_0_gram0_left := by decide +kernel

private def box26356_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_0_gram0_run0 0 0 0 7 (108883598559678) true).map Grid.toRows)
private def box26356_0_gram0_right : Option (Grid 12) := box26356_0_gram0_rightRows.map Grid.ofRows
private theorem box26356_0_gram0_right_eq : splitChild? row26356Orientation.signs box26356_0_gram0_run0 0 0 0 7 (108883598559678) true = box26356_0_gram0_right := by decide +kernel

private theorem box26356_0_gram1_run : box26356_0_gram0_left.bind (run row26356Orientation.signs 0 0x0) = box26356_0_gram0_left :=
  run_from_zero row26356Orientation.signs 0 box26356_0_gram0_left

private def box26356_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_0_gram0_left 0 0 4 7 (-111320701832466) false).map Grid.toRows)
private def box26356_0_gram1_left : Option (Grid 12) := box26356_0_gram1_leftRows.map Grid.ofRows
private theorem box26356_0_gram1_left_eq : splitChild? row26356Orientation.signs box26356_0_gram0_left 0 0 4 7 (-111320701832466) false = box26356_0_gram1_left := by decide +kernel

private def box26356_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_0_gram0_left 0 0 4 7 (-111320701832466) true).map Grid.toRows)
private def box26356_0_gram1_right : Option (Grid 12) := box26356_0_gram1_rightRows.map Grid.ofRows
private theorem box26356_0_gram1_right_eq : splitChild? row26356Orientation.signs box26356_0_gram0_left 0 0 4 7 (-111320701832466) true = box26356_0_gram1_right := by decide +kernel

private def box26356_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_0_gram1_left.bind (run row26356Orientation.signs 8 0x73907350709490535041543050737340))).map Grid.toRows)
private def box26356_0_gram2_run0 : Option (Grid 12) := box26356_0_gram2_run0Rows.map Grid.ofRows
private theorem box26356_0_gram2_run0_eq : (box26356_0_gram1_left.bind (run row26356Orientation.signs 8 0x73907350709490535041543050737340)) = box26356_0_gram2_run0 := by decide +kernel

private theorem box26356_0_gram2_run : box26356_0_gram1_left.bind (run row26356Orientation.signs 8 0x73907350709490535041543050737340) = box26356_0_gram2_run0 :=
  box26356_0_gram2_run0_eq

def box26356_0_gram2 : Tree 12 := .close 8 0x73907350709490535041543050737340
private theorem box26356_0_gram2_checked : box26356_0_gram2.checkToFrom row26356Orientation.signs (fun _ => false) box26356_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box26356_0_gram2_run (by decide +kernel)

private def box26356_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_0_gram1_right.bind (run row26356Orientation.signs 3 0x507450415470))).map Grid.toRows)
private def box26356_0_gram3_run0 : Option (Grid 12) := box26356_0_gram3_run0Rows.map Grid.ofRows
private theorem box26356_0_gram3_run0_eq : (box26356_0_gram1_right.bind (run row26356Orientation.signs 3 0x507450415470)) = box26356_0_gram3_run0 := by decide +kernel

private theorem box26356_0_gram3_run : box26356_0_gram1_right.bind (run row26356Orientation.signs 3 0x507450415470) = box26356_0_gram3_run0 :=
  box26356_0_gram3_run0_eq

def box26356_0_gram3 : Tree 12 := .close 3 0x507450415470
private theorem box26356_0_gram3_checked : box26356_0_gram3.checkToFrom row26356Orientation.signs (fun _ => false) box26356_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box26356_0_gram3_run (by decide +kernel)

def box26356_0_gram1 : Tree 12 := .split 0 0x0 4 7 (-111320701832466) box26356_0_gram2 box26356_0_gram3
private theorem box26356_0_gram1_checked : box26356_0_gram1.checkToFrom row26356Orientation.signs (fun _ => false) box26356_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box26356_0_gram1_run box26356_0_gram1_left_eq box26356_0_gram1_right_eq box26356_0_gram2_checked box26356_0_gram3_checked

private theorem box26356_0_gram4_run : box26356_0_gram0_right.bind (run row26356Orientation.signs 0 0x0) = box26356_0_gram0_right :=
  run_from_zero row26356Orientation.signs 0 box26356_0_gram0_right

private def box26356_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_0_gram0_right 0 0 4 7 (-111320701832466) false).map Grid.toRows)
private def box26356_0_gram4_left : Option (Grid 12) := box26356_0_gram4_leftRows.map Grid.ofRows
private theorem box26356_0_gram4_left_eq : splitChild? row26356Orientation.signs box26356_0_gram0_right 0 0 4 7 (-111320701832466) false = box26356_0_gram4_left := by decide +kernel

private def box26356_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_0_gram0_right 0 0 4 7 (-111320701832466) true).map Grid.toRows)
private def box26356_0_gram4_right : Option (Grid 12) := box26356_0_gram4_rightRows.map Grid.ofRows
private theorem box26356_0_gram4_right_eq : splitChild? row26356Orientation.signs box26356_0_gram0_right 0 0 4 7 (-111320701832466) true = box26356_0_gram4_right := by decide +kernel

private def box26356_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_0_gram4_left.bind (run row26356Orientation.signs 1 0xb784))).map Grid.toRows)
private def box26356_0_gram5_run0 : Option (Grid 12) := box26356_0_gram5_run0Rows.map Grid.ofRows
private theorem box26356_0_gram5_run0_eq : (box26356_0_gram4_left.bind (run row26356Orientation.signs 1 0xb784)) = box26356_0_gram5_run0 := by decide +kernel

private theorem box26356_0_gram5_run : box26356_0_gram4_left.bind (run row26356Orientation.signs 1 0xb784) = box26356_0_gram5_run0 :=
  box26356_0_gram5_run0_eq

private def box26356_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_0_gram5_run0 0 0 0 7 (156520458802562) false).map Grid.toRows)
private def box26356_0_gram5_left : Option (Grid 12) := box26356_0_gram5_leftRows.map Grid.ofRows
private theorem box26356_0_gram5_left_eq : splitChild? row26356Orientation.signs box26356_0_gram5_run0 0 0 0 7 (156520458802562) false = box26356_0_gram5_left := by decide +kernel

private def box26356_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_0_gram5_run0 0 0 0 7 (156520458802562) true).map Grid.toRows)
private def box26356_0_gram5_right : Option (Grid 12) := box26356_0_gram5_rightRows.map Grid.ofRows
private theorem box26356_0_gram5_right_eq : splitChild? row26356Orientation.signs box26356_0_gram5_run0 0 0 0 7 (156520458802562) true = box26356_0_gram5_right := by decide +kernel

private def box26356_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_0_gram5_left.bind (run row26356Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26356_0_gram6_run0 : Option (Grid 12) := box26356_0_gram6_run0Rows.map Grid.ofRows
private theorem box26356_0_gram6_run0_eq : (box26356_0_gram5_left.bind (run row26356Orientation.signs 1 0x7340)) = box26356_0_gram6_run0 := by decide +kernel

private theorem box26356_0_gram6_run : box26356_0_gram5_left.bind (run row26356Orientation.signs 1 0x7340) = box26356_0_gram6_run0 :=
  box26356_0_gram6_run0_eq

private def box26356_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_0_gram6_run0 0 0 4 7 (-157739010438956) false).map Grid.toRows)
private def box26356_0_gram6_left : Option (Grid 12) := box26356_0_gram6_leftRows.map Grid.ofRows
private theorem box26356_0_gram6_left_eq : splitChild? row26356Orientation.signs box26356_0_gram6_run0 0 0 4 7 (-157739010438956) false = box26356_0_gram6_left := by decide +kernel

private def box26356_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_0_gram6_run0 0 0 4 7 (-157739010438956) true).map Grid.toRows)
private def box26356_0_gram6_right : Option (Grid 12) := box26356_0_gram6_rightRows.map Grid.ofRows
private theorem box26356_0_gram6_right_eq : splitChild? row26356Orientation.signs box26356_0_gram6_run0 0 0 4 7 (-157739010438956) true = box26356_0_gram6_right := by decide +kernel

private def box26356_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_0_gram6_left.bind (run row26356Orientation.signs 32 0x864384b186717651634065ba71b8b587b187b195b64085b9b587b084b083b0438043607285b98497b3957694b5739841854196409140b3846072847190417694719490729132964063109273925360725430713021307694b7845273507332707340))).map Grid.toRows)
private def box26356_0_gram7_run0 : Option (Grid 12) := box26356_0_gram7_run0Rows.map Grid.ofRows
private theorem box26356_0_gram7_run0_eq : (box26356_0_gram6_left.bind (run row26356Orientation.signs 32 0x864384b186717651634065ba71b8b587b187b195b64085b9b587b084b083b0438043607285b98497b3957694b5739841854196409140b3846072847190417694719490729132964063109273925360725430713021307694b7845273507332707340)) = box26356_0_gram7_run0 := by decide +kernel

private def box26356_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_0_gram7_run0.bind (run row26356Orientation.signs 17 0x864384b186717651634065ba71b8b587b187b195b64085b9b587b084b083b0438043))).map Grid.toRows)
private def box26356_0_gram7_run32 : Option (Grid 12) := box26356_0_gram7_run32Rows.map Grid.ofRows
private theorem box26356_0_gram7_run32_eq : (box26356_0_gram7_run0.bind (run row26356Orientation.signs 17 0x864384b186717651634065ba71b8b587b187b195b64085b9b587b084b083b0438043)) = box26356_0_gram7_run32 := by decide +kernel

private theorem box26356_0_gram7_run : box26356_0_gram6_left.bind (run row26356Orientation.signs 49 0x864384b186717651634065ba71b8b587b187b195b64085b9b587b084b083b0438043607285b98497b3957694b5739841854196409140b3846072847190417694719490729132964063109273925360725430713021307694b7845273507332707340) = box26356_0_gram7_run32 :=
  run_from_eq row26356Orientation.signs 32 17 0x864384b186717651634065ba71b8b587b187b195b64085b9b587b084b083b0438043607285b98497b3957694b5739841854196409140b3846072847190417694719490729132964063109273925360725430713021307694b7845273507332707340 box26356_0_gram7_run0_eq (box26356_0_gram7_run32_eq)

def box26356_0_gram7 : Tree 12 := .close 49 0x864384b186717651634065ba71b8b587b187b195b64085b9b587b084b083b0438043607285b98497b3957694b5739841854196409140b3846072847190417694719490729132964063109273925360725430713021307694b7845273507332707340
private theorem box26356_0_gram7_checked : box26356_0_gram7.checkToFrom row26356Orientation.signs (fun _ => false) box26356_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box26356_0_gram7_run (by decide +kernel)

private def box26356_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_0_gram6_right.bind (run row26356Orientation.signs 1 0x7194))).map Grid.toRows)
private def box26356_0_gram8_run0 : Option (Grid 12) := box26356_0_gram8_run0Rows.map Grid.ofRows
private theorem box26356_0_gram8_run0_eq : (box26356_0_gram6_right.bind (run row26356Orientation.signs 1 0x7194)) = box26356_0_gram8_run0 := by decide +kernel

private theorem box26356_0_gram8_run : box26356_0_gram6_right.bind (run row26356Orientation.signs 1 0x7194) = box26356_0_gram8_run0 :=
  box26356_0_gram8_run0_eq

private def box26356_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_0_gram8_run0 0 0 0 7 (132702028681120) false).map Grid.toRows)
private def box26356_0_gram8_left : Option (Grid 12) := box26356_0_gram8_leftRows.map Grid.ofRows
private theorem box26356_0_gram8_left_eq : splitChild? row26356Orientation.signs box26356_0_gram8_run0 0 0 0 7 (132702028681120) false = box26356_0_gram8_left := by decide +kernel

private def box26356_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_0_gram8_run0 0 0 0 7 (132702028681120) true).map Grid.toRows)
private def box26356_0_gram8_right : Option (Grid 12) := box26356_0_gram8_rightRows.map Grid.ofRows
private theorem box26356_0_gram8_right_eq : splitChild? row26356Orientation.signs box26356_0_gram8_run0 0 0 0 7 (132702028681120) true = box26356_0_gram8_right := by decide +kernel

private def box26356_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_0_gram8_left.bind (run row26356Orientation.signs 6 0x709490545043547171407130))).map Grid.toRows)
private def box26356_0_gram9_run0 : Option (Grid 12) := box26356_0_gram9_run0Rows.map Grid.ofRows
private theorem box26356_0_gram9_run0_eq : (box26356_0_gram8_left.bind (run row26356Orientation.signs 6 0x709490545043547171407130)) = box26356_0_gram9_run0 := by decide +kernel

private theorem box26356_0_gram9_run : box26356_0_gram8_left.bind (run row26356Orientation.signs 6 0x709490545043547171407130) = box26356_0_gram9_run0 :=
  box26356_0_gram9_run0_eq

def box26356_0_gram9 : Tree 12 := .close 6 0x709490545043547171407130
private theorem box26356_0_gram9_checked : box26356_0_gram9.checkToFrom row26356Orientation.signs (fun _ => false) box26356_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box26356_0_gram9_run (by decide +kernel)

private def box26356_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_0_gram8_right.bind (run row26356Orientation.signs 18 0x937093407340709490749054504354717194913292739253213052733270734071407130))).map Grid.toRows)
private def box26356_0_gram10_run0 : Option (Grid 12) := box26356_0_gram10_run0Rows.map Grid.ofRows
private theorem box26356_0_gram10_run0_eq : (box26356_0_gram8_right.bind (run row26356Orientation.signs 18 0x937093407340709490749054504354717194913292739253213052733270734071407130)) = box26356_0_gram10_run0 := by decide +kernel

private theorem box26356_0_gram10_run : box26356_0_gram8_right.bind (run row26356Orientation.signs 18 0x937093407340709490749054504354717194913292739253213052733270734071407130) = box26356_0_gram10_run0 :=
  box26356_0_gram10_run0_eq

def box26356_0_gram10 : Tree 12 := .close 18 0x937093407340709490749054504354717194913292739253213052733270734071407130
private theorem box26356_0_gram10_checked : box26356_0_gram10.checkToFrom row26356Orientation.signs (fun _ => false) box26356_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box26356_0_gram10_run (by decide +kernel)

def box26356_0_gram8 : Tree 12 := .split 1 0x7194 0 7 (132702028681120) box26356_0_gram9 box26356_0_gram10
private theorem box26356_0_gram8_checked : box26356_0_gram8.checkToFrom row26356Orientation.signs (fun _ => false) box26356_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box26356_0_gram8_run box26356_0_gram8_left_eq box26356_0_gram8_right_eq box26356_0_gram9_checked box26356_0_gram10_checked

def box26356_0_gram6 : Tree 12 := .split 1 0x7340 4 7 (-157739010438956) box26356_0_gram7 box26356_0_gram8
private theorem box26356_0_gram6_checked : box26356_0_gram6.checkToFrom row26356Orientation.signs (fun _ => false) box26356_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box26356_0_gram6_run box26356_0_gram6_left_eq box26356_0_gram6_right_eq box26356_0_gram7_checked box26356_0_gram8_checked

private def box26356_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_0_gram5_right.bind (run row26356Orientation.signs 1 0x7320))).map Grid.toRows)
private def box26356_0_gram11_run0 : Option (Grid 12) := box26356_0_gram11_run0Rows.map Grid.ofRows
private theorem box26356_0_gram11_run0_eq : (box26356_0_gram5_right.bind (run row26356Orientation.signs 1 0x7320)) = box26356_0_gram11_run0 := by decide +kernel

private theorem box26356_0_gram11_run : box26356_0_gram5_right.bind (run row26356Orientation.signs 1 0x7320) = box26356_0_gram11_run0 :=
  box26356_0_gram11_run0_eq

private def box26356_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_0_gram11_run0 0 0 4 7 (-157739010438956) false).map Grid.toRows)
private def box26356_0_gram11_left : Option (Grid 12) := box26356_0_gram11_leftRows.map Grid.ofRows
private theorem box26356_0_gram11_left_eq : splitChild? row26356Orientation.signs box26356_0_gram11_run0 0 0 4 7 (-157739010438956) false = box26356_0_gram11_left := by decide +kernel

private def box26356_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_0_gram11_run0 0 0 4 7 (-157739010438956) true).map Grid.toRows)
private def box26356_0_gram11_right : Option (Grid 12) := box26356_0_gram11_rightRows.map Grid.ofRows
private theorem box26356_0_gram11_right_eq : splitChild? row26356Orientation.signs box26356_0_gram11_run0 0 0 4 7 (-157739010438956) true = box26356_0_gram11_right := by decide +kernel

private def box26356_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_0_gram11_left.bind (run row26356Orientation.signs 30 0x7062765165bab587b573b64085b99875b3847184b0847364b57385736072854163408430813076206310b087b784b384807460728471764073407140))).map Grid.toRows)
private def box26356_0_gram12_run0 : Option (Grid 12) := box26356_0_gram12_run0Rows.map Grid.ofRows
private theorem box26356_0_gram12_run0_eq : (box26356_0_gram11_left.bind (run row26356Orientation.signs 30 0x7062765165bab587b573b64085b99875b3847184b0847364b57385736072854163408430813076206310b087b784b384807460728471764073407140)) = box26356_0_gram12_run0 := by decide +kernel

private theorem box26356_0_gram12_run : box26356_0_gram11_left.bind (run row26356Orientation.signs 30 0x7062765165bab587b573b64085b99875b3847184b0847364b57385736072854163408430813076206310b087b784b384807460728471764073407140) = box26356_0_gram12_run0 :=
  box26356_0_gram12_run0_eq

def box26356_0_gram12 : Tree 12 := .close 30 0x7062765165bab587b573b64085b99875b3847184b0847364b57385736072854163408430813076206310b087b784b384807460728471764073407140
private theorem box26356_0_gram12_checked : box26356_0_gram12.checkToFrom row26356Orientation.signs (fun _ => false) box26356_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box26356_0_gram12_run (by decide +kernel)

private theorem box26356_0_gram13_run : box26356_0_gram11_right.bind (run row26356Orientation.signs 0 0x0) = box26356_0_gram11_right :=
  run_from_zero row26356Orientation.signs 0 box26356_0_gram11_right

private def box26356_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_0_gram11_right 0 0 0 7 (180338888924004) false).map Grid.toRows)
private def box26356_0_gram13_left : Option (Grid 12) := box26356_0_gram13_leftRows.map Grid.ofRows
private theorem box26356_0_gram13_left_eq : splitChild? row26356Orientation.signs box26356_0_gram11_right 0 0 0 7 (180338888924004) false = box26356_0_gram13_left := by decide +kernel

private def box26356_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_0_gram11_right 0 0 0 7 (180338888924004) true).map Grid.toRows)
private def box26356_0_gram13_right : Option (Grid 12) := box26356_0_gram13_rightRows.map Grid.ofRows
private theorem box26356_0_gram13_right_eq : splitChild? row26356Orientation.signs box26356_0_gram11_right 0 0 0 7 (180338888924004) true = box26356_0_gram13_right := by decide +kernel

private def box26356_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_0_gram13_left.bind (run row26356Orientation.signs 5 0x92537130527332707340))).map Grid.toRows)
private def box26356_0_gram14_run0 : Option (Grid 12) := box26356_0_gram14_run0Rows.map Grid.ofRows
private theorem box26356_0_gram14_run0_eq : (box26356_0_gram13_left.bind (run row26356Orientation.signs 5 0x92537130527332707340)) = box26356_0_gram14_run0 := by decide +kernel

private theorem box26356_0_gram14_run : box26356_0_gram13_left.bind (run row26356Orientation.signs 5 0x92537130527332707340) = box26356_0_gram14_run0 :=
  box26356_0_gram14_run0_eq

private def box26356_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_0_gram14_run0 0 0 4 7 (-134529856135711) false).map Grid.toRows)
private def box26356_0_gram14_left : Option (Grid 12) := box26356_0_gram14_leftRows.map Grid.ofRows
private theorem box26356_0_gram14_left_eq : splitChild? row26356Orientation.signs box26356_0_gram14_run0 0 0 4 7 (-134529856135711) false = box26356_0_gram14_left := by decide +kernel

private def box26356_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_0_gram14_run0 0 0 4 7 (-134529856135711) true).map Grid.toRows)
private def box26356_0_gram14_right : Option (Grid 12) := box26356_0_gram14_rightRows.map Grid.ofRows
private theorem box26356_0_gram14_right_eq : splitChild? row26356Orientation.signs box26356_0_gram14_run0 0 0 4 7 (-134529856135711) true = box26356_0_gram14_right := by decide +kernel

private def box26356_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_0_gram14_left.bind (run row26356Orientation.signs 21 0xb841b195b587b18485b9b187b573b143b38498328571847182717194913271302130b784927332707340))).map Grid.toRows)
private def box26356_0_gram15_run0 : Option (Grid 12) := box26356_0_gram15_run0Rows.map Grid.ofRows
private theorem box26356_0_gram15_run0_eq : (box26356_0_gram14_left.bind (run row26356Orientation.signs 21 0xb841b195b587b18485b9b187b573b143b38498328571847182717194913271302130b784927332707340)) = box26356_0_gram15_run0 := by decide +kernel

private theorem box26356_0_gram15_run : box26356_0_gram14_left.bind (run row26356Orientation.signs 21 0xb841b195b587b18485b9b187b573b143b38498328571847182717194913271302130b784927332707340) = box26356_0_gram15_run0 :=
  box26356_0_gram15_run0_eq

def box26356_0_gram15 : Tree 12 := .close 21 0xb841b195b587b18485b9b187b573b143b38498328571847182717194913271302130b784927332707340
private theorem box26356_0_gram15_checked : box26356_0_gram15.checkToFrom row26356Orientation.signs (fun _ => false) box26356_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box26356_0_gram15_run (by decide +kernel)

private def box26356_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_0_gram14_right.bind (run row26356Orientation.signs 8 0x71b8b1957194b574b754915454717140))).map Grid.toRows)
private def box26356_0_gram16_run0 : Option (Grid 12) := box26356_0_gram16_run0Rows.map Grid.ofRows
private theorem box26356_0_gram16_run0_eq : (box26356_0_gram14_right.bind (run row26356Orientation.signs 8 0x71b8b1957194b574b754915454717140)) = box26356_0_gram16_run0 := by decide +kernel

private theorem box26356_0_gram16_run : box26356_0_gram14_right.bind (run row26356Orientation.signs 8 0x71b8b1957194b574b754915454717140) = box26356_0_gram16_run0 :=
  box26356_0_gram16_run0_eq

def box26356_0_gram16 : Tree 12 := .close 8 0x71b8b1957194b574b754915454717140
private theorem box26356_0_gram16_checked : box26356_0_gram16.checkToFrom row26356Orientation.signs (fun _ => false) box26356_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box26356_0_gram16_run (by decide +kernel)

def box26356_0_gram14 : Tree 12 := .split 5 0x92537130527332707340 4 7 (-134529856135711) box26356_0_gram15 box26356_0_gram16
private theorem box26356_0_gram14_checked : box26356_0_gram14.checkToFrom row26356Orientation.signs (fun _ => false) box26356_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box26356_0_gram14_run box26356_0_gram14_left_eq box26356_0_gram14_right_eq box26356_0_gram15_checked box26356_0_gram16_checked

private def box26356_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_0_gram13_right.bind (run row26356Orientation.signs 10 0x9273925371302130b08752738073327073407320))).map Grid.toRows)
private def box26356_0_gram17_run0 : Option (Grid 12) := box26356_0_gram17_run0Rows.map Grid.ofRows
private theorem box26356_0_gram17_run0_eq : (box26356_0_gram13_right.bind (run row26356Orientation.signs 10 0x9273925371302130b08752738073327073407320)) = box26356_0_gram17_run0 := by decide +kernel

private theorem box26356_0_gram17_run : box26356_0_gram13_right.bind (run row26356Orientation.signs 10 0x9273925371302130b08752738073327073407320) = box26356_0_gram17_run0 :=
  box26356_0_gram17_run0_eq

private def box26356_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_0_gram17_run0 0 0 4 7 (-134529856135711) false).map Grid.toRows)
private def box26356_0_gram17_left : Option (Grid 12) := box26356_0_gram17_leftRows.map Grid.ofRows
private theorem box26356_0_gram17_left_eq : splitChild? row26356Orientation.signs box26356_0_gram17_run0 0 0 4 7 (-134529856135711) false = box26356_0_gram17_left := by decide +kernel

private def box26356_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_0_gram17_run0 0 0 4 7 (-134529856135711) true).map Grid.toRows)
private def box26356_0_gram17_right : Option (Grid 12) := box26356_0_gram17_rightRows.map Grid.ofRows
private theorem box26356_0_gram17_right_eq : splitChild? row26356Orientation.signs box26356_0_gram17_run0 0 0 4 7 (-134529856135711) true = box26356_0_gram17_right := by decide +kernel

private def box26356_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_0_gram17_left.bind (run row26356Orientation.signs 32 0x876186517651854154608640614065ba85b971b8b587b195b783b57354736072867185716571b640762085b9b395b384b084b57360729832913282718430713021307620b784b38480749273607284713270764073407140))).map Grid.toRows)
private def box26356_0_gram18_run0 : Option (Grid 12) := box26356_0_gram18_run0Rows.map Grid.ofRows
private theorem box26356_0_gram18_run0_eq : (box26356_0_gram17_left.bind (run row26356Orientation.signs 32 0x876186517651854154608640614065ba85b971b8b587b195b783b57354736072867185716571b640762085b9b395b384b084b57360729832913282718430713021307620b784b38480749273607284713270764073407140)) = box26356_0_gram18_run0 := by decide +kernel

private def box26356_0_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_0_gram18_run0.bind (run row26356Orientation.signs 12 0x876186517651854154608640614065ba85b971b8b587b195))).map Grid.toRows)
private def box26356_0_gram18_run32 : Option (Grid 12) := box26356_0_gram18_run32Rows.map Grid.ofRows
private theorem box26356_0_gram18_run32_eq : (box26356_0_gram18_run0.bind (run row26356Orientation.signs 12 0x876186517651854154608640614065ba85b971b8b587b195)) = box26356_0_gram18_run32 := by decide +kernel

private theorem box26356_0_gram18_run : box26356_0_gram17_left.bind (run row26356Orientation.signs 44 0x876186517651854154608640614065ba85b971b8b587b195b783b57354736072867185716571b640762085b9b395b384b084b57360729832913282718430713021307620b784b38480749273607284713270764073407140) = box26356_0_gram18_run32 :=
  run_from_eq row26356Orientation.signs 32 12 0x876186517651854154608640614065ba85b971b8b587b195b783b57354736072867185716571b640762085b9b395b384b084b57360729832913282718430713021307620b784b38480749273607284713270764073407140 box26356_0_gram18_run0_eq (box26356_0_gram18_run32_eq)

def box26356_0_gram18 : Tree 12 := .close 44 0x876186517651854154608640614065ba85b971b8b587b195b783b57354736072867185716571b640762085b9b395b384b084b57360729832913282718430713021307620b784b38480749273607284713270764073407140
private theorem box26356_0_gram18_checked : box26356_0_gram18.checkToFrom row26356Orientation.signs (fun _ => false) box26356_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box26356_0_gram18_run (by decide +kernel)

private theorem box26356_0_gram19_run : box26356_0_gram17_right.bind (run row26356Orientation.signs 0 0x0) = box26356_0_gram17_right :=
  run_from_zero row26356Orientation.signs 0 box26356_0_gram17_right

private def box26356_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_0_gram17_right 0 0 0 7 (192248103984725) false).map Grid.toRows)
private def box26356_0_gram19_left : Option (Grid 12) := box26356_0_gram19_leftRows.map Grid.ofRows
private theorem box26356_0_gram19_left_eq : splitChild? row26356Orientation.signs box26356_0_gram17_right 0 0 0 7 (192248103984725) false = box26356_0_gram19_left := by decide +kernel

private def box26356_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_0_gram17_right 0 0 0 7 (192248103984725) true).map Grid.toRows)
private def box26356_0_gram19_right : Option (Grid 12) := box26356_0_gram19_rightRows.map Grid.ofRows
private theorem box26356_0_gram19_right_eq : splitChild? row26356Orientation.signs box26356_0_gram17_right 0 0 0 7 (192248103984725) true = box26356_0_gram19_right := by decide +kernel

private def box26356_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_0_gram19_left.bind (run row26356Orientation.signs 7 0x71b8b195b574b754915454717140))).map Grid.toRows)
private def box26356_0_gram20_run0 : Option (Grid 12) := box26356_0_gram20_run0Rows.map Grid.ofRows
private theorem box26356_0_gram20_run0_eq : (box26356_0_gram19_left.bind (run row26356Orientation.signs 7 0x71b8b195b574b754915454717140)) = box26356_0_gram20_run0 := by decide +kernel

private theorem box26356_0_gram20_run : box26356_0_gram19_left.bind (run row26356Orientation.signs 7 0x71b8b195b574b754915454717140) = box26356_0_gram20_run0 :=
  box26356_0_gram20_run0_eq

def box26356_0_gram20 : Tree 12 := .close 7 0x71b8b195b574b754915454717140
private theorem box26356_0_gram20_checked : box26356_0_gram20.checkToFrom row26356Orientation.signs (fun _ => false) box26356_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box26356_0_gram20_run (by decide +kernel)

private def box26356_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_0_gram19_right.bind (run row26356Orientation.signs 11 0xb781b751b187b195b5749174b7549132547171407130))).map Grid.toRows)
private def box26356_0_gram21_run0 : Option (Grid 12) := box26356_0_gram21_run0Rows.map Grid.ofRows
private theorem box26356_0_gram21_run0_eq : (box26356_0_gram19_right.bind (run row26356Orientation.signs 11 0xb781b751b187b195b5749174b7549132547171407130)) = box26356_0_gram21_run0 := by decide +kernel

private theorem box26356_0_gram21_run : box26356_0_gram19_right.bind (run row26356Orientation.signs 11 0xb781b751b187b195b5749174b7549132547171407130) = box26356_0_gram21_run0 :=
  box26356_0_gram21_run0_eq

def box26356_0_gram21 : Tree 12 := .close 11 0xb781b751b187b195b5749174b7549132547171407130
private theorem box26356_0_gram21_checked : box26356_0_gram21.checkToFrom row26356Orientation.signs (fun _ => false) box26356_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box26356_0_gram21_run (by decide +kernel)

def box26356_0_gram19 : Tree 12 := .split 0 0x0 0 7 (192248103984725) box26356_0_gram20 box26356_0_gram21
private theorem box26356_0_gram19_checked : box26356_0_gram19.checkToFrom row26356Orientation.signs (fun _ => false) box26356_0_gram17_right = true :=
  Tree.checkToFrom_split_eq box26356_0_gram19_run box26356_0_gram19_left_eq box26356_0_gram19_right_eq box26356_0_gram20_checked box26356_0_gram21_checked

def box26356_0_gram17 : Tree 12 := .split 10 0x9273925371302130b08752738073327073407320 4 7 (-134529856135711) box26356_0_gram18 box26356_0_gram19
private theorem box26356_0_gram17_checked : box26356_0_gram17.checkToFrom row26356Orientation.signs (fun _ => false) box26356_0_gram13_right = true :=
  Tree.checkToFrom_split_eq box26356_0_gram17_run box26356_0_gram17_left_eq box26356_0_gram17_right_eq box26356_0_gram18_checked box26356_0_gram19_checked

def box26356_0_gram13 : Tree 12 := .split 0 0x0 0 7 (180338888924004) box26356_0_gram14 box26356_0_gram17
private theorem box26356_0_gram13_checked : box26356_0_gram13.checkToFrom row26356Orientation.signs (fun _ => false) box26356_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box26356_0_gram13_run box26356_0_gram13_left_eq box26356_0_gram13_right_eq box26356_0_gram14_checked box26356_0_gram17_checked

def box26356_0_gram11 : Tree 12 := .split 1 0x7320 4 7 (-157739010438956) box26356_0_gram12 box26356_0_gram13
private theorem box26356_0_gram11_checked : box26356_0_gram11.checkToFrom row26356Orientation.signs (fun _ => false) box26356_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box26356_0_gram11_run box26356_0_gram11_left_eq box26356_0_gram11_right_eq box26356_0_gram12_checked box26356_0_gram13_checked

def box26356_0_gram5 : Tree 12 := .split 1 0xb784 0 7 (156520458802562) box26356_0_gram6 box26356_0_gram11
private theorem box26356_0_gram5_checked : box26356_0_gram5.checkToFrom row26356Orientation.signs (fun _ => false) box26356_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box26356_0_gram5_run box26356_0_gram5_left_eq box26356_0_gram5_right_eq box26356_0_gram6_checked box26356_0_gram11_checked

private def box26356_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_0_gram4_right.bind (run row26356Orientation.signs 1 0x5497))).map Grid.toRows)
private def box26356_0_gram22_run0 : Option (Grid 12) := box26356_0_gram22_run0Rows.map Grid.ofRows
private theorem box26356_0_gram22_run0_eq : (box26356_0_gram4_right.bind (run row26356Orientation.signs 1 0x5497)) = box26356_0_gram22_run0 := by decide +kernel

private theorem box26356_0_gram22_run : box26356_0_gram4_right.bind (run row26356Orientation.signs 1 0x5497) = box26356_0_gram22_run0 :=
  box26356_0_gram22_run0_eq

private def box26356_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_0_gram22_run0 0 0 0 7 (156520458802562) false).map Grid.toRows)
private def box26356_0_gram22_left : Option (Grid 12) := box26356_0_gram22_leftRows.map Grid.ofRows
private theorem box26356_0_gram22_left_eq : splitChild? row26356Orientation.signs box26356_0_gram22_run0 0 0 0 7 (156520458802562) false = box26356_0_gram22_left := by decide +kernel

private def box26356_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_0_gram22_run0 0 0 0 7 (156520458802562) true).map Grid.toRows)
private def box26356_0_gram22_right : Option (Grid 12) := box26356_0_gram22_rightRows.map Grid.ofRows
private theorem box26356_0_gram22_right_eq : splitChild? row26356Orientation.signs box26356_0_gram22_run0 0 0 0 7 (156520458802562) true = box26356_0_gram22_right := by decide +kernel

private def box26356_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_0_gram22_left.bind (run row26356Orientation.signs 15 0x73b8b387b395b574b7547354547173407140745171405430713050747340))).map Grid.toRows)
private def box26356_0_gram23_run0 : Option (Grid 12) := box26356_0_gram23_run0Rows.map Grid.ofRows
private theorem box26356_0_gram23_run0_eq : (box26356_0_gram22_left.bind (run row26356Orientation.signs 15 0x73b8b387b395b574b7547354547173407140745171405430713050747340)) = box26356_0_gram23_run0 := by decide +kernel

private theorem box26356_0_gram23_run : box26356_0_gram22_left.bind (run row26356Orientation.signs 15 0x73b8b387b395b574b7547354547173407140745171405430713050747340) = box26356_0_gram23_run0 :=
  box26356_0_gram23_run0_eq

def box26356_0_gram23 : Tree 12 := .close 15 0x73b8b387b395b574b7547354547173407140745171405430713050747340
private theorem box26356_0_gram23_checked : box26356_0_gram23.checkToFrom row26356Orientation.signs (fun _ => false) box26356_0_gram22_left = true :=
  Tree.checkToFrom_close_eq box26356_0_gram23_run (by decide +kernel)

private def box26356_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_0_gram22_right.bind (run row26356Orientation.signs 1 0x7320))).map Grid.toRows)
private def box26356_0_gram24_run0 : Option (Grid 12) := box26356_0_gram24_run0Rows.map Grid.ofRows
private theorem box26356_0_gram24_run0_eq : (box26356_0_gram22_right.bind (run row26356Orientation.signs 1 0x7320)) = box26356_0_gram24_run0 := by decide +kernel

private theorem box26356_0_gram24_run : box26356_0_gram22_right.bind (run row26356Orientation.signs 1 0x7320) = box26356_0_gram24_run0 :=
  box26356_0_gram24_run0_eq

private def box26356_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_0_gram24_run0 0 0 4 7 (-64902393225976) false).map Grid.toRows)
private def box26356_0_gram24_left : Option (Grid 12) := box26356_0_gram24_leftRows.map Grid.ofRows
private theorem box26356_0_gram24_left_eq : splitChild? row26356Orientation.signs box26356_0_gram24_run0 0 0 4 7 (-64902393225976) false = box26356_0_gram24_left := by decide +kernel

private def box26356_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_0_gram24_run0 0 0 4 7 (-64902393225976) true).map Grid.toRows)
private def box26356_0_gram24_right : Option (Grid 12) := box26356_0_gram24_rightRows.map Grid.ofRows
private theorem box26356_0_gram24_right_eq : splitChild? row26356Orientation.signs box26356_0_gram24_run0 0 0 4 7 (-64902393225976) true = box26356_0_gram24_right := by decide +kernel

private def box26356_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_0_gram24_left.bind (run row26356Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26356_0_gram25_run0 : Option (Grid 12) := box26356_0_gram25_run0Rows.map Grid.ofRows
private theorem box26356_0_gram25_run0_eq : (box26356_0_gram24_left.bind (run row26356Orientation.signs 1 0x7340)) = box26356_0_gram25_run0 := by decide +kernel

private theorem box26356_0_gram25_run : box26356_0_gram24_left.bind (run row26356Orientation.signs 1 0x7340) = box26356_0_gram25_run0 :=
  box26356_0_gram25_run0_eq

private def box26356_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_0_gram25_run0 0 0 0 7 (180338888924004) false).map Grid.toRows)
private def box26356_0_gram25_left : Option (Grid 12) := box26356_0_gram25_leftRows.map Grid.ofRows
private theorem box26356_0_gram25_left_eq : splitChild? row26356Orientation.signs box26356_0_gram25_run0 0 0 0 7 (180338888924004) false = box26356_0_gram25_left := by decide +kernel

private def box26356_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_0_gram25_run0 0 0 0 7 (180338888924004) true).map Grid.toRows)
private def box26356_0_gram25_right : Option (Grid 12) := box26356_0_gram25_rightRows.map Grid.ofRows
private theorem box26356_0_gram25_right_eq : splitChild? row26356Orientation.signs box26356_0_gram25_run0 0 0 0 7 (180338888924004) true = box26356_0_gram25_right := by decide +kernel

private def box26356_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_0_gram25_left.bind (run row26356Orientation.signs 8 0x71b8b195b574b7549154547171407130))).map Grid.toRows)
private def box26356_0_gram26_run0 : Option (Grid 12) := box26356_0_gram26_run0Rows.map Grid.ofRows
private theorem box26356_0_gram26_run0_eq : (box26356_0_gram25_left.bind (run row26356Orientation.signs 8 0x71b8b195b574b7549154547171407130)) = box26356_0_gram26_run0 := by decide +kernel

private theorem box26356_0_gram26_run : box26356_0_gram25_left.bind (run row26356Orientation.signs 8 0x71b8b195b574b7549154547171407130) = box26356_0_gram26_run0 :=
  box26356_0_gram26_run0_eq

def box26356_0_gram26 : Tree 12 := .close 8 0x71b8b195b574b7549154547171407130
private theorem box26356_0_gram26_checked : box26356_0_gram26.checkToFrom row26356Orientation.signs (fun _ => false) box26356_0_gram25_left = true :=
  Tree.checkToFrom_close_eq box26356_0_gram26_run (by decide +kernel)

private def box26356_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_0_gram25_right.bind (run row26356Orientation.signs 9 0x73b8b395b574b75454717340714071307320))).map Grid.toRows)
private def box26356_0_gram27_run0 : Option (Grid 12) := box26356_0_gram27_run0Rows.map Grid.ofRows
private theorem box26356_0_gram27_run0_eq : (box26356_0_gram25_right.bind (run row26356Orientation.signs 9 0x73b8b395b574b75454717340714071307320)) = box26356_0_gram27_run0 := by decide +kernel

private theorem box26356_0_gram27_run : box26356_0_gram25_right.bind (run row26356Orientation.signs 9 0x73b8b395b574b75454717340714071307320) = box26356_0_gram27_run0 :=
  box26356_0_gram27_run0_eq

def box26356_0_gram27 : Tree 12 := .close 9 0x73b8b395b574b75454717340714071307320
private theorem box26356_0_gram27_checked : box26356_0_gram27.checkToFrom row26356Orientation.signs (fun _ => false) box26356_0_gram25_right = true :=
  Tree.checkToFrom_close_eq box26356_0_gram27_run (by decide +kernel)

def box26356_0_gram25 : Tree 12 := .split 1 0x7340 0 7 (180338888924004) box26356_0_gram26 box26356_0_gram27
private theorem box26356_0_gram25_checked : box26356_0_gram25.checkToFrom row26356Orientation.signs (fun _ => false) box26356_0_gram24_left = true :=
  Tree.checkToFrom_split_eq box26356_0_gram25_run box26356_0_gram25_left_eq box26356_0_gram25_right_eq box26356_0_gram26_checked box26356_0_gram27_checked

private def box26356_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_0_gram24_right.bind (run row26356Orientation.signs 8 0x743173407140713073b8b395b794b574))).map Grid.toRows)
private def box26356_0_gram28_run0 : Option (Grid 12) := box26356_0_gram28_run0Rows.map Grid.ofRows
private theorem box26356_0_gram28_run0_eq : (box26356_0_gram24_right.bind (run row26356Orientation.signs 8 0x743173407140713073b8b395b794b574)) = box26356_0_gram28_run0 := by decide +kernel

private theorem box26356_0_gram28_run : box26356_0_gram24_right.bind (run row26356Orientation.signs 8 0x743173407140713073b8b395b794b574) = box26356_0_gram28_run0 :=
  box26356_0_gram28_run0_eq

def box26356_0_gram28 : Tree 12 := .close 8 0x743173407140713073b8b395b794b574
private theorem box26356_0_gram28_checked : box26356_0_gram28.checkToFrom row26356Orientation.signs (fun _ => false) box26356_0_gram24_right = true :=
  Tree.checkToFrom_close_eq box26356_0_gram28_run (by decide +kernel)

def box26356_0_gram24 : Tree 12 := .split 1 0x7320 4 7 (-64902393225976) box26356_0_gram25 box26356_0_gram28
private theorem box26356_0_gram24_checked : box26356_0_gram24.checkToFrom row26356Orientation.signs (fun _ => false) box26356_0_gram22_right = true :=
  Tree.checkToFrom_split_eq box26356_0_gram24_run box26356_0_gram24_left_eq box26356_0_gram24_right_eq box26356_0_gram25_checked box26356_0_gram28_checked

def box26356_0_gram22 : Tree 12 := .split 1 0x5497 0 7 (156520458802562) box26356_0_gram23 box26356_0_gram24
private theorem box26356_0_gram22_checked : box26356_0_gram22.checkToFrom row26356Orientation.signs (fun _ => false) box26356_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box26356_0_gram22_run box26356_0_gram22_left_eq box26356_0_gram22_right_eq box26356_0_gram23_checked box26356_0_gram24_checked

def box26356_0_gram4 : Tree 12 := .split 0 0x0 4 7 (-111320701832466) box26356_0_gram5 box26356_0_gram22
private theorem box26356_0_gram4_checked : box26356_0_gram4.checkToFrom row26356Orientation.signs (fun _ => false) box26356_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box26356_0_gram4_run box26356_0_gram4_left_eq box26356_0_gram4_right_eq box26356_0_gram5_checked box26356_0_gram22_checked

def box26356_0_gram0 : Tree 12 := .split 7 0x86b4549350939153904352618531 0 7 (108883598559678) box26356_0_gram1 box26356_0_gram4
private theorem box26356_0_gram0_checked : box26356_0_gram0.checkToFrom row26356Orientation.signs (fun _ => false) box26356_0_start = true :=
  Tree.checkToFrom_split_eq box26356_0_gram0_run box26356_0_gram0_left_eq box26356_0_gram0_right_eq box26356_0_gram1_checked box26356_0_gram4_checked

def box26356_0 : CoherenceTree 12 := .box box26356_0_gram0

theorem box26356_0_checked : box26356_0.withAngles row26356Pattern row26356Orientation.signs row26356Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26356Pattern) (s := row26356Orientation.signs) (cuts := row26356Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box26356_0_gram0)
    box26356_0_start_eq box26356_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
