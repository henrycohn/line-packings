module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26356 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26356_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26356Pattern row26356Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box26356_11_start : Option (Grid 12) := box26356_11_startRows.map Grid.ofRows
private theorem box26356_11_start_eq : (some (angleStart row26356Pattern row26356Cuts (207851678114774, 208221114021707))) = box26356_11_start := by decide +kernel

private def box26356_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_start.bind (run row26356Orientation.signs 8 0x86b4b164549350939043546152618531))).map Grid.toRows)
private def box26356_11_gram0_run0 : Option (Grid 12) := box26356_11_gram0_run0Rows.map Grid.ofRows
private theorem box26356_11_gram0_run0_eq : (box26356_11_start.bind (run row26356Orientation.signs 8 0x86b4b164549350939043546152618531)) = box26356_11_gram0_run0 := by decide +kernel

private theorem box26356_11_gram0_run : box26356_11_start.bind (run row26356Orientation.signs 8 0x86b4b164549350939043546152618531) = box26356_11_gram0_run0 :=
  box26356_11_gram0_run0_eq

private def box26356_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram0_run0 0 0 0 7 (116858542213402) false).map Grid.toRows)
private def box26356_11_gram0_left : Option (Grid 12) := box26356_11_gram0_leftRows.map Grid.ofRows
private theorem box26356_11_gram0_left_eq : splitChild? row26356Orientation.signs box26356_11_gram0_run0 0 0 0 7 (116858542213402) false = box26356_11_gram0_left := by decide +kernel

private def box26356_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram0_run0 0 0 0 7 (116858542213402) true).map Grid.toRows)
private def box26356_11_gram0_right : Option (Grid 12) := box26356_11_gram0_rightRows.map Grid.ofRows
private theorem box26356_11_gram0_right_eq : splitChild? row26356Orientation.signs box26356_11_gram0_run0 0 0 0 7 (116858542213402) true = box26356_11_gram0_right := by decide +kernel

private theorem box26356_11_gram1_run : box26356_11_gram0_left.bind (run row26356Orientation.signs 0 0x0) = box26356_11_gram0_left :=
  run_from_zero row26356Orientation.signs 0 box26356_11_gram0_left

private def box26356_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram0_left 0 0 4 7 (-118922601472235) false).map Grid.toRows)
private def box26356_11_gram1_left : Option (Grid 12) := box26356_11_gram1_leftRows.map Grid.ofRows
private theorem box26356_11_gram1_left_eq : splitChild? row26356Orientation.signs box26356_11_gram0_left 0 0 4 7 (-118922601472235) false = box26356_11_gram1_left := by decide +kernel

private def box26356_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram0_left 0 0 4 7 (-118922601472235) true).map Grid.toRows)
private def box26356_11_gram1_right : Option (Grid 12) := box26356_11_gram1_rightRows.map Grid.ofRows
private theorem box26356_11_gram1_right_eq : splitChild? row26356Orientation.signs box26356_11_gram0_left 0 0 4 7 (-118922601472235) true = box26356_11_gram1_right := by decide +kernel

private def box26356_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram1_left.bind (run row26356Orientation.signs 18 0x709490739053537073407094905450735041749073407430541070949053543050737340))).map Grid.toRows)
private def box26356_11_gram2_run0 : Option (Grid 12) := box26356_11_gram2_run0Rows.map Grid.ofRows
private theorem box26356_11_gram2_run0_eq : (box26356_11_gram1_left.bind (run row26356Orientation.signs 18 0x709490739053537073407094905450735041749073407430541070949053543050737340)) = box26356_11_gram2_run0 := by decide +kernel

private theorem box26356_11_gram2_run : box26356_11_gram1_left.bind (run row26356Orientation.signs 18 0x709490739053537073407094905450735041749073407430541070949053543050737340) = box26356_11_gram2_run0 :=
  box26356_11_gram2_run0_eq

def box26356_11_gram2 : Tree 12 := .close 18 0x709490739053537073407094905450735041749073407430541070949053543050737340
private theorem box26356_11_gram2_checked : box26356_11_gram2.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box26356_11_gram2_run (by decide +kernel)

private def box26356_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram1_right.bind (run row26356Orientation.signs 12 0x407550415410507454305074543050745430507450435497))).map Grid.toRows)
private def box26356_11_gram3_run0 : Option (Grid 12) := box26356_11_gram3_run0Rows.map Grid.ofRows
private theorem box26356_11_gram3_run0_eq : (box26356_11_gram1_right.bind (run row26356Orientation.signs 12 0x407550415410507454305074543050745430507450435497)) = box26356_11_gram3_run0 := by decide +kernel

private theorem box26356_11_gram3_run : box26356_11_gram1_right.bind (run row26356Orientation.signs 12 0x407550415410507454305074543050745430507450435497) = box26356_11_gram3_run0 :=
  box26356_11_gram3_run0_eq

def box26356_11_gram3 : Tree 12 := .close 12 0x407550415410507454305074543050745430507450435497
private theorem box26356_11_gram3_checked : box26356_11_gram3.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box26356_11_gram3_run (by decide +kernel)

def box26356_11_gram1 : Tree 12 := .split 0 0x0 4 7 (-118922601472235) box26356_11_gram2 box26356_11_gram3
private theorem box26356_11_gram1_checked : box26356_11_gram1.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box26356_11_gram1_run box26356_11_gram1_left_eq box26356_11_gram1_right_eq box26356_11_gram2_checked box26356_11_gram3_checked

private theorem box26356_11_gram4_run : box26356_11_gram0_right.bind (run row26356Orientation.signs 0 0x0) = box26356_11_gram0_right :=
  run_from_zero row26356Orientation.signs 0 box26356_11_gram0_right

private def box26356_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram0_right 0 0 4 7 (-118922601472235) false).map Grid.toRows)
private def box26356_11_gram4_left : Option (Grid 12) := box26356_11_gram4_leftRows.map Grid.ofRows
private theorem box26356_11_gram4_left_eq : splitChild? row26356Orientation.signs box26356_11_gram0_right 0 0 4 7 (-118922601472235) false = box26356_11_gram4_left := by decide +kernel

private def box26356_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram0_right 0 0 4 7 (-118922601472235) true).map Grid.toRows)
private def box26356_11_gram4_right : Option (Grid 12) := box26356_11_gram4_rightRows.map Grid.ofRows
private theorem box26356_11_gram4_right_eq : splitChild? row26356Orientation.signs box26356_11_gram0_right 0 0 4 7 (-118922601472235) true = box26356_11_gram4_right := by decide +kernel

private def box26356_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram4_left.bind (run row26356Orientation.signs 1 0xb784))).map Grid.toRows)
private def box26356_11_gram5_run0 : Option (Grid 12) := box26356_11_gram5_run0Rows.map Grid.ofRows
private theorem box26356_11_gram5_run0_eq : (box26356_11_gram4_left.bind (run row26356Orientation.signs 1 0xb784)) = box26356_11_gram5_run0 := by decide +kernel

private theorem box26356_11_gram5_run : box26356_11_gram4_left.bind (run row26356Orientation.signs 1 0xb784) = box26356_11_gram5_run0 :=
  box26356_11_gram5_run0_eq

private def box26356_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram5_run0 0 0 0 7 (162539828117554) false).map Grid.toRows)
private def box26356_11_gram5_left : Option (Grid 12) := box26356_11_gram5_leftRows.map Grid.ofRows
private theorem box26356_11_gram5_left_eq : splitChild? row26356Orientation.signs box26356_11_gram5_run0 0 0 0 7 (162539828117554) false = box26356_11_gram5_left := by decide +kernel

private def box26356_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram5_run0 0 0 0 7 (162539828117554) true).map Grid.toRows)
private def box26356_11_gram5_right : Option (Grid 12) := box26356_11_gram5_rightRows.map Grid.ofRows
private theorem box26356_11_gram5_right_eq : splitChild? row26356Orientation.signs box26356_11_gram5_run0 0 0 0 7 (162539828117554) true = box26356_11_gram5_right := by decide +kernel

private def box26356_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram5_left.bind (run row26356Orientation.signs 3 0x527332707340))).map Grid.toRows)
private def box26356_11_gram6_run0 : Option (Grid 12) := box26356_11_gram6_run0Rows.map Grid.ofRows
private theorem box26356_11_gram6_run0_eq : (box26356_11_gram5_left.bind (run row26356Orientation.signs 3 0x527332707340)) = box26356_11_gram6_run0 := by decide +kernel

private theorem box26356_11_gram6_run : box26356_11_gram5_left.bind (run row26356Orientation.signs 3 0x527332707340) = box26356_11_gram6_run0 :=
  box26356_11_gram6_run0_eq

private def box26356_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram6_run0 0 0 4 7 (-163571857746971) false).map Grid.toRows)
private def box26356_11_gram6_left : Option (Grid 12) := box26356_11_gram6_leftRows.map Grid.ofRows
private theorem box26356_11_gram6_left_eq : splitChild? row26356Orientation.signs box26356_11_gram6_run0 0 0 4 7 (-163571857746971) false = box26356_11_gram6_left := by decide +kernel

private def box26356_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram6_run0 0 0 4 7 (-163571857746971) true).map Grid.toRows)
private def box26356_11_gram6_right : Option (Grid 12) := box26356_11_gram6_rightRows.map Grid.ofRows
private theorem box26356_11_gram6_right_eq : splitChild? row26356Orientation.signs box26356_11_gram6_run0 0 0 4 7 (-163571857746971) true = box26356_11_gram6_right := by decide +kernel

private def box26356_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram6_left.bind (run row26356Orientation.signs 32 0x84b1b195b584b18484735481734185b991b7b187b19571948473b13291329841734174313290b5875487b28790879875719471848574b273b14391328541827084308130213098b7b397b784b3848074847392738273925332707340))).map Grid.toRows)
private def box26356_11_gram7_run0 : Option (Grid 12) := box26356_11_gram7_run0Rows.map Grid.ofRows
private theorem box26356_11_gram7_run0_eq : (box26356_11_gram6_left.bind (run row26356Orientation.signs 32 0x84b1b195b584b18484735481734185b991b7b187b19571948473b13291329841734174313290b5875487b28790879875719471848574b273b14391328541827084308130213098b7b397b784b3848074847392738273925332707340)) = box26356_11_gram7_run0 := by decide +kernel

private def box26356_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram7_run0.bind (run row26356Orientation.signs 14 0x84b1b195b584b18484735481734185b991b7b187b19571948473b132))).map Grid.toRows)
private def box26356_11_gram7_run32 : Option (Grid 12) := box26356_11_gram7_run32Rows.map Grid.ofRows
private theorem box26356_11_gram7_run32_eq : (box26356_11_gram7_run0.bind (run row26356Orientation.signs 14 0x84b1b195b584b18484735481734185b991b7b187b19571948473b132)) = box26356_11_gram7_run32 := by decide +kernel

private theorem box26356_11_gram7_run : box26356_11_gram6_left.bind (run row26356Orientation.signs 46 0x84b1b195b584b18484735481734185b991b7b187b19571948473b13291329841734174313290b5875487b28790879875719471848574b273b14391328541827084308130213098b7b397b784b3848074847392738273925332707340) = box26356_11_gram7_run32 :=
  run_from_eq row26356Orientation.signs 32 14 0x84b1b195b584b18484735481734185b991b7b187b19571948473b13291329841734174313290b5875487b28790879875719471848574b273b14391328541827084308130213098b7b397b784b3848074847392738273925332707340 box26356_11_gram7_run0_eq (box26356_11_gram7_run32_eq)

def box26356_11_gram7 : Tree 12 := .close 46 0x84b1b195b584b18484735481734185b991b7b187b19571948473b13291329841734174313290b5875487b28790879875719471848574b273b14391328541827084308130213098b7b397b784b3848074847392738273925332707340
private theorem box26356_11_gram7_checked : box26356_11_gram7.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box26356_11_gram7_run (by decide +kernel)

private theorem box26356_11_gram8_run : box26356_11_gram6_right.bind (run row26356Orientation.signs 0 0x0) = box26356_11_gram6_right :=
  run_from_zero row26356Orientation.signs 0 box26356_11_gram6_right

private def box26356_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram6_right 0 0 0 7 (139699185165478) false).map Grid.toRows)
private def box26356_11_gram8_left : Option (Grid 12) := box26356_11_gram8_leftRows.map Grid.ofRows
private theorem box26356_11_gram8_left_eq : splitChild? row26356Orientation.signs box26356_11_gram6_right 0 0 0 7 (139699185165478) false = box26356_11_gram8_left := by decide +kernel

private def box26356_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram6_right 0 0 0 7 (139699185165478) true).map Grid.toRows)
private def box26356_11_gram8_right : Option (Grid 12) := box26356_11_gram8_rightRows.map Grid.ofRows
private theorem box26356_11_gram8_right_eq : splitChild? row26356Orientation.signs box26356_11_gram6_right 0 0 0 7 (139699185165478) true = box26356_11_gram8_right := by decide +kernel

private def box26356_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram8_left.bind (run row26356Orientation.signs 15 0x709490747490905454717194913221309273507392533270734071407130))).map Grid.toRows)
private def box26356_11_gram9_run0 : Option (Grid 12) := box26356_11_gram9_run0Rows.map Grid.ofRows
private theorem box26356_11_gram9_run0_eq : (box26356_11_gram8_left.bind (run row26356Orientation.signs 15 0x709490747490905454717194913221309273507392533270734071407130)) = box26356_11_gram9_run0 := by decide +kernel

private theorem box26356_11_gram9_run : box26356_11_gram8_left.bind (run row26356Orientation.signs 15 0x709490747490905454717194913221309273507392533270734071407130) = box26356_11_gram9_run0 :=
  box26356_11_gram9_run0_eq

def box26356_11_gram9 : Tree 12 := .close 15 0x709490747490905454717194913221309273507392533270734071407130
private theorem box26356_11_gram9_checked : box26356_11_gram9.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box26356_11_gram9_run (by decide +kernel)

private def box26356_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram8_right.bind (run row26356Orientation.signs 7 0x9273925321305273327073407130))).map Grid.toRows)
private def box26356_11_gram10_run0 : Option (Grid 12) := box26356_11_gram10_run0Rows.map Grid.ofRows
private theorem box26356_11_gram10_run0_eq : (box26356_11_gram8_right.bind (run row26356Orientation.signs 7 0x9273925321305273327073407130)) = box26356_11_gram10_run0 := by decide +kernel

private theorem box26356_11_gram10_run : box26356_11_gram8_right.bind (run row26356Orientation.signs 7 0x9273925321305273327073407130) = box26356_11_gram10_run0 :=
  box26356_11_gram10_run0_eq

private def box26356_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram10_run0 0 0 4 7 (-141247229609603) false).map Grid.toRows)
private def box26356_11_gram10_left : Option (Grid 12) := box26356_11_gram10_leftRows.map Grid.ofRows
private theorem box26356_11_gram10_left_eq : splitChild? row26356Orientation.signs box26356_11_gram10_run0 0 0 4 7 (-141247229609603) false = box26356_11_gram10_left := by decide +kernel

private def box26356_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram10_run0 0 0 4 7 (-141247229609603) true).map Grid.toRows)
private def box26356_11_gram10_right : Option (Grid 12) := box26356_11_gram10_rightRows.map Grid.ofRows
private theorem box26356_11_gram10_right_eq : splitChild? row26356Orientation.signs box26356_11_gram10_run0 0 0 4 7 (-141247229609603) true = box26356_11_gram10_right := by decide +kernel

private def box26356_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram10_left.bind (run row26356Orientation.signs 27 0xb083804384b1b341b041b195b574b074b781b195b384b184b57184715471b187b1957194b574915454717194b7849132327073407140))).map Grid.toRows)
private def box26356_11_gram11_run0 : Option (Grid 12) := box26356_11_gram11_run0Rows.map Grid.ofRows
private theorem box26356_11_gram11_run0_eq : (box26356_11_gram10_left.bind (run row26356Orientation.signs 27 0xb083804384b1b341b041b195b574b074b781b195b384b184b57184715471b187b1957194b574915454717194b7849132327073407140)) = box26356_11_gram11_run0 := by decide +kernel

private theorem box26356_11_gram11_run : box26356_11_gram10_left.bind (run row26356Orientation.signs 27 0xb083804384b1b341b041b195b574b074b781b195b384b184b57184715471b187b1957194b574915454717194b7849132327073407140) = box26356_11_gram11_run0 :=
  box26356_11_gram11_run0_eq

def box26356_11_gram11 : Tree 12 := .close 27 0xb083804384b1b341b041b195b574b074b781b195b384b184b57184715471b187b1957194b574915454717194b7849132327073407140
private theorem box26356_11_gram11_checked : box26356_11_gram11.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box26356_11_gram11_run (by decide +kernel)

private def box26356_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram10_right.bind (run row26356Orientation.signs 13 0xb074b781b041b187b087b1957194b574b7549154807354717140))).map Grid.toRows)
private def box26356_11_gram12_run0 : Option (Grid 12) := box26356_11_gram12_run0Rows.map Grid.ofRows
private theorem box26356_11_gram12_run0_eq : (box26356_11_gram10_right.bind (run row26356Orientation.signs 13 0xb074b781b041b187b087b1957194b574b7549154807354717140)) = box26356_11_gram12_run0 := by decide +kernel

private theorem box26356_11_gram12_run : box26356_11_gram10_right.bind (run row26356Orientation.signs 13 0xb074b781b041b187b087b1957194b574b7549154807354717140) = box26356_11_gram12_run0 :=
  box26356_11_gram12_run0_eq

def box26356_11_gram12 : Tree 12 := .close 13 0xb074b781b041b187b087b1957194b574b7549154807354717140
private theorem box26356_11_gram12_checked : box26356_11_gram12.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box26356_11_gram12_run (by decide +kernel)

def box26356_11_gram10 : Tree 12 := .split 7 0x9273925321305273327073407130 4 7 (-141247229609603) box26356_11_gram11 box26356_11_gram12
private theorem box26356_11_gram10_checked : box26356_11_gram10.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box26356_11_gram10_run box26356_11_gram10_left_eq box26356_11_gram10_right_eq box26356_11_gram11_checked box26356_11_gram12_checked

def box26356_11_gram8 : Tree 12 := .split 0 0x0 0 7 (139699185165478) box26356_11_gram9 box26356_11_gram10
private theorem box26356_11_gram8_checked : box26356_11_gram8.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box26356_11_gram8_run box26356_11_gram8_left_eq box26356_11_gram8_right_eq box26356_11_gram9_checked box26356_11_gram10_checked

def box26356_11_gram6 : Tree 12 := .split 3 0x527332707340 4 7 (-163571857746971) box26356_11_gram7 box26356_11_gram8
private theorem box26356_11_gram6_checked : box26356_11_gram6.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box26356_11_gram6_run box26356_11_gram6_left_eq box26356_11_gram6_right_eq box26356_11_gram7_checked box26356_11_gram8_checked

private def box26356_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram5_right.bind (run row26356Orientation.signs 3 0x607276407320))).map Grid.toRows)
private def box26356_11_gram13_run0 : Option (Grid 12) := box26356_11_gram13_run0Rows.map Grid.ofRows
private theorem box26356_11_gram13_run0_eq : (box26356_11_gram5_right.bind (run row26356Orientation.signs 3 0x607276407320)) = box26356_11_gram13_run0 := by decide +kernel

private theorem box26356_11_gram13_run : box26356_11_gram5_right.bind (run row26356Orientation.signs 3 0x607276407320) = box26356_11_gram13_run0 :=
  box26356_11_gram13_run0_eq

private def box26356_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram13_run0 0 0 4 7 (-163571857746971) false).map Grid.toRows)
private def box26356_11_gram13_left : Option (Grid 12) := box26356_11_gram13_leftRows.map Grid.ofRows
private theorem box26356_11_gram13_left_eq : splitChild? row26356Orientation.signs box26356_11_gram13_run0 0 0 4 7 (-163571857746971) false = box26356_11_gram13_left := by decide +kernel

private def box26356_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram13_run0 0 0 4 7 (-163571857746971) true).map Grid.toRows)
private def box26356_11_gram13_right : Option (Grid 12) := box26356_11_gram13_rightRows.map Grid.ofRows
private theorem box26356_11_gram13_right_eq : splitChild? row26356Orientation.signs box26356_11_gram13_run0 0 0 4 7 (-163571857746971) true = box26356_11_gram13_right := by decide +kernel

private def box26356_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram13_left.bind (run row26356Orientation.signs 1 0x8074))).map Grid.toRows)
private def box26356_11_gram14_run0 : Option (Grid 12) := box26356_11_gram14_run0Rows.map Grid.ofRows
private theorem box26356_11_gram14_run0_eq : (box26356_11_gram13_left.bind (run row26356Orientation.signs 1 0x8074)) = box26356_11_gram14_run0 := by decide +kernel

private theorem box26356_11_gram14_run : box26356_11_gram13_left.bind (run row26356Orientation.signs 1 0x8074) = box26356_11_gram14_run0 :=
  box26356_11_gram14_run0_eq

def box26356_11_gram14 : Tree 12 := .close 1 0x8074
private theorem box26356_11_gram14_checked : box26356_11_gram14.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box26356_11_gram14_run (by decide +kernel)

private theorem box26356_11_gram15_run : box26356_11_gram13_right.bind (run row26356Orientation.signs 0 0x0) = box26356_11_gram13_right :=
  run_from_zero row26356Orientation.signs 0 box26356_11_gram13_right

private def box26356_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram13_right 0 0 0 7 (185380471069630) false).map Grid.toRows)
private def box26356_11_gram15_left : Option (Grid 12) := box26356_11_gram15_leftRows.map Grid.ofRows
private theorem box26356_11_gram15_left_eq : splitChild? row26356Orientation.signs box26356_11_gram13_right 0 0 0 7 (185380471069630) false = box26356_11_gram15_left := by decide +kernel

private def box26356_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram13_right 0 0 0 7 (185380471069630) true).map Grid.toRows)
private def box26356_11_gram15_right : Option (Grid 12) := box26356_11_gram15_rightRows.map Grid.ofRows
private theorem box26356_11_gram15_right_eq : splitChild? row26356Orientation.signs box26356_11_gram13_right 0 0 0 7 (185380471069630) true = box26356_11_gram15_right := by decide +kernel

private def box26356_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram15_left.bind (run row26356Orientation.signs 5 0x9253b087527332707340))).map Grid.toRows)
private def box26356_11_gram16_run0 : Option (Grid 12) := box26356_11_gram16_run0Rows.map Grid.ofRows
private theorem box26356_11_gram16_run0_eq : (box26356_11_gram15_left.bind (run row26356Orientation.signs 5 0x9253b087527332707340)) = box26356_11_gram16_run0 := by decide +kernel

private theorem box26356_11_gram16_run : box26356_11_gram15_left.bind (run row26356Orientation.signs 5 0x9253b087527332707340) = box26356_11_gram16_run0 :=
  box26356_11_gram16_run0_eq

private def box26356_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram16_run0 0 0 4 7 (-141247229609603) false).map Grid.toRows)
private def box26356_11_gram16_left : Option (Grid 12) := box26356_11_gram16_leftRows.map Grid.ofRows
private theorem box26356_11_gram16_left_eq : splitChild? row26356Orientation.signs box26356_11_gram16_run0 0 0 4 7 (-141247229609603) false = box26356_11_gram16_left := by decide +kernel

private def box26356_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram16_run0 0 0 4 7 (-141247229609603) true).map Grid.toRows)
private def box26356_11_gram16_right : Option (Grid 12) := box26356_11_gram16_rightRows.map Grid.ofRows
private theorem box26356_11_gram16_right_eq : splitChild? row26356Orientation.signs box26356_11_gram16_run0 0 0 4 7 (-141247229609603) true = box26356_11_gram16_right := by decide +kernel

private def box26356_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram16_left.bind (run row26356Orientation.signs 32 0xb1a6a1b5b165a165b561b651b64065bab6818671b5716571b041b6408640614071b8b19581b46072b571b195b5717620b195b5737194b384b1847184b08460729132843021307620b187b784718480749273607284703270764073407140))).map Grid.toRows)
private def box26356_11_gram17_run0 : Option (Grid 12) := box26356_11_gram17_run0Rows.map Grid.ofRows
private theorem box26356_11_gram17_run0_eq : (box26356_11_gram16_left.bind (run row26356Orientation.signs 32 0xb1a6a1b5b165a165b561b651b64065bab6818671b5716571b041b6408640614071b8b19581b46072b571b195b5717620b195b5737194b384b1847184b08460729132843021307620b187b784718480749273607284703270764073407140)) = box26356_11_gram17_run0 := by decide +kernel

private def box26356_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram17_run0.bind (run row26356Orientation.signs 15 0xb1a6a1b5b165a165b561b651b64065bab6818671b5716571b041b6408640))).map Grid.toRows)
private def box26356_11_gram17_run32 : Option (Grid 12) := box26356_11_gram17_run32Rows.map Grid.ofRows
private theorem box26356_11_gram17_run32_eq : (box26356_11_gram17_run0.bind (run row26356Orientation.signs 15 0xb1a6a1b5b165a165b561b651b64065bab6818671b5716571b041b6408640)) = box26356_11_gram17_run32 := by decide +kernel

private theorem box26356_11_gram17_run : box26356_11_gram16_left.bind (run row26356Orientation.signs 47 0xb1a6a1b5b165a165b561b651b64065bab6818671b5716571b041b6408640614071b8b19581b46072b571b195b5717620b195b5737194b384b1847184b08460729132843021307620b187b784718480749273607284703270764073407140) = box26356_11_gram17_run32 :=
  run_from_eq row26356Orientation.signs 32 15 0xb1a6a1b5b165a165b561b651b64065bab6818671b5716571b041b6408640614071b8b19581b46072b571b195b5717620b195b5737194b384b1847184b08460729132843021307620b187b784718480749273607284703270764073407140 box26356_11_gram17_run0_eq (box26356_11_gram17_run32_eq)

def box26356_11_gram17 : Tree 12 := .close 47 0xb1a6a1b5b165a165b561b651b64065bab6818671b5716571b041b6408640614071b8b19581b46072b571b195b5717620b195b5737194b384b1847184b08460729132843021307620b187b784718480749273607284703270764073407140
private theorem box26356_11_gram17_checked : box26356_11_gram17.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box26356_11_gram17_run (by decide +kernel)

private theorem box26356_11_gram18_run : box26356_11_gram16_right.bind (run row26356Orientation.signs 0 0x0) = box26356_11_gram16_right :=
  run_from_zero row26356Orientation.signs 0 box26356_11_gram16_right

private def box26356_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram16_right 0 0 0 7 (173960149593592) false).map Grid.toRows)
private def box26356_11_gram18_left : Option (Grid 12) := box26356_11_gram18_leftRows.map Grid.ofRows
private theorem box26356_11_gram18_left_eq : splitChild? row26356Orientation.signs box26356_11_gram16_right 0 0 0 7 (173960149593592) false = box26356_11_gram18_left := by decide +kernel

private def box26356_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram16_right 0 0 0 7 (173960149593592) true).map Grid.toRows)
private def box26356_11_gram18_right : Option (Grid 12) := box26356_11_gram18_rightRows.map Grid.ofRows
private theorem box26356_11_gram18_right_eq : splitChild? row26356Orientation.signs box26356_11_gram16_right 0 0 0 7 (173960149593592) true = box26356_11_gram18_right := by decide +kernel

private def box26356_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram18_left.bind (run row26356Orientation.signs 19 0xb74171b8b195b574b174b7545493b78154715341b187b1957194b574b7549154547171407130))).map Grid.toRows)
private def box26356_11_gram19_run0 : Option (Grid 12) := box26356_11_gram19_run0Rows.map Grid.ofRows
private theorem box26356_11_gram19_run0_eq : (box26356_11_gram18_left.bind (run row26356Orientation.signs 19 0xb74171b8b195b574b174b7545493b78154715341b187b1957194b574b7549154547171407130)) = box26356_11_gram19_run0 := by decide +kernel

private theorem box26356_11_gram19_run : box26356_11_gram18_left.bind (run row26356Orientation.signs 19 0xb74171b8b195b574b174b7545493b78154715341b187b1957194b574b7549154547171407130) = box26356_11_gram19_run0 :=
  box26356_11_gram19_run0_eq

def box26356_11_gram19 : Tree 12 := .close 19 0xb74171b8b195b574b174b7545493b78154715341b187b1957194b574b7549154547171407130
private theorem box26356_11_gram19_checked : box26356_11_gram19.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box26356_11_gram19_run (by decide +kernel)

private def box26356_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram18_right.bind (run row26356Orientation.signs 32 0xb187b195b740b041b587b19585b9b5879841914085b9b08490749832984190418270b187b087b5749174b75491545493927382738073857184715471537132707340714071307320))).map Grid.toRows)
private def box26356_11_gram20_run0 : Option (Grid 12) := box26356_11_gram20_run0Rows.map Grid.ofRows
private theorem box26356_11_gram20_run0_eq : (box26356_11_gram18_right.bind (run row26356Orientation.signs 32 0xb187b195b740b041b587b19585b9b5879841914085b9b08490749832984190418270b187b087b5749174b75491545493927382738073857184715471537132707340714071307320)) = box26356_11_gram20_run0 := by decide +kernel

private def box26356_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram20_run0.bind (run row26356Orientation.signs 4 0xb187b195b740b041))).map Grid.toRows)
private def box26356_11_gram20_run32 : Option (Grid 12) := box26356_11_gram20_run32Rows.map Grid.ofRows
private theorem box26356_11_gram20_run32_eq : (box26356_11_gram20_run0.bind (run row26356Orientation.signs 4 0xb187b195b740b041)) = box26356_11_gram20_run32 := by decide +kernel

private theorem box26356_11_gram20_run : box26356_11_gram18_right.bind (run row26356Orientation.signs 36 0xb187b195b740b041b587b19585b9b5879841914085b9b08490749832984190418270b187b087b5749174b75491545493927382738073857184715471537132707340714071307320) = box26356_11_gram20_run32 :=
  run_from_eq row26356Orientation.signs 32 4 0xb187b195b740b041b587b19585b9b5879841914085b9b08490749832984190418270b187b087b5749174b75491545493927382738073857184715471537132707340714071307320 box26356_11_gram20_run0_eq (box26356_11_gram20_run32_eq)

private def box26356_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram20_run32 0 0 4 7 (-130084915540919) false).map Grid.toRows)
private def box26356_11_gram20_left : Option (Grid 12) := box26356_11_gram20_leftRows.map Grid.ofRows
private theorem box26356_11_gram20_left_eq : splitChild? row26356Orientation.signs box26356_11_gram20_run32 0 0 4 7 (-130084915540919) false = box26356_11_gram20_left := by decide +kernel

private def box26356_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram20_run32 0 0 4 7 (-130084915540919) true).map Grid.toRows)
private def box26356_11_gram20_right : Option (Grid 12) := box26356_11_gram20_rightRows.map Grid.ofRows
private theorem box26356_11_gram20_right_eq : splitChild? row26356Orientation.signs box26356_11_gram20_run32 0 0 4 7 (-130084915540919) true = box26356_11_gram20_right := by decide +kernel

private def box26356_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram20_left.bind (run row26356Orientation.signs 6 0x721071b5b574b174b7817140))).map Grid.toRows)
private def box26356_11_gram21_run0 : Option (Grid 12) := box26356_11_gram21_run0Rows.map Grid.ofRows
private theorem box26356_11_gram21_run0_eq : (box26356_11_gram20_left.bind (run row26356Orientation.signs 6 0x721071b5b574b174b7817140)) = box26356_11_gram21_run0 := by decide +kernel

private theorem box26356_11_gram21_run : box26356_11_gram20_left.bind (run row26356Orientation.signs 6 0x721071b5b574b174b7817140) = box26356_11_gram21_run0 :=
  box26356_11_gram21_run0_eq

def box26356_11_gram21 : Tree 12 := .close 6 0x721071b5b574b174b7817140
private theorem box26356_11_gram21_checked : box26356_11_gram21.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box26356_11_gram21_run (by decide +kernel)

private def box26356_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram20_right.bind (run row26356Orientation.signs 4 0xb175b174b7817140))).map Grid.toRows)
private def box26356_11_gram22_run0 : Option (Grid 12) := box26356_11_gram22_run0Rows.map Grid.ofRows
private theorem box26356_11_gram22_run0_eq : (box26356_11_gram20_right.bind (run row26356Orientation.signs 4 0xb175b174b7817140)) = box26356_11_gram22_run0 := by decide +kernel

private theorem box26356_11_gram22_run : box26356_11_gram20_right.bind (run row26356Orientation.signs 4 0xb175b174b7817140) = box26356_11_gram22_run0 :=
  box26356_11_gram22_run0_eq

def box26356_11_gram22 : Tree 12 := .close 4 0xb175b174b7817140
private theorem box26356_11_gram22_checked : box26356_11_gram22.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box26356_11_gram22_run (by decide +kernel)

def box26356_11_gram20 : Tree 12 := .split 36 0xb187b195b740b041b587b19585b9b5879841914085b9b08490749832984190418270b187b087b5749174b75491545493927382738073857184715471537132707340714071307320 4 7 (-130084915540919) box26356_11_gram21 box26356_11_gram22
private theorem box26356_11_gram20_checked : box26356_11_gram20.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box26356_11_gram20_run box26356_11_gram20_left_eq box26356_11_gram20_right_eq box26356_11_gram21_checked box26356_11_gram22_checked

def box26356_11_gram18 : Tree 12 := .split 0 0x0 0 7 (173960149593592) box26356_11_gram19 box26356_11_gram20
private theorem box26356_11_gram18_checked : box26356_11_gram18.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box26356_11_gram18_run box26356_11_gram18_left_eq box26356_11_gram18_right_eq box26356_11_gram19_checked box26356_11_gram20_checked

def box26356_11_gram16 : Tree 12 := .split 5 0x9253b087527332707340 4 7 (-141247229609603) box26356_11_gram17 box26356_11_gram18
private theorem box26356_11_gram16_checked : box26356_11_gram16.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box26356_11_gram16_run box26356_11_gram16_left_eq box26356_11_gram16_right_eq box26356_11_gram17_checked box26356_11_gram18_checked

private def box26356_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram15_right.bind (run row26356Orientation.signs 21 0x736463406072762060727620b38492536072843076206310807452736072847032707640734076207320))).map Grid.toRows)
private def box26356_11_gram23_run0 : Option (Grid 12) := box26356_11_gram23_run0Rows.map Grid.ofRows
private theorem box26356_11_gram23_run0_eq : (box26356_11_gram15_right.bind (run row26356Orientation.signs 21 0x736463406072762060727620b38492536072843076206310807452736072847032707640734076207320)) = box26356_11_gram23_run0 := by decide +kernel

private theorem box26356_11_gram23_run : box26356_11_gram15_right.bind (run row26356Orientation.signs 21 0x736463406072762060727620b38492536072843076206310807452736072847032707640734076207320) = box26356_11_gram23_run0 :=
  box26356_11_gram23_run0_eq

private def box26356_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram23_run0 0 0 4 7 (-141247229609603) false).map Grid.toRows)
private def box26356_11_gram23_left : Option (Grid 12) := box26356_11_gram23_leftRows.map Grid.ofRows
private theorem box26356_11_gram23_left_eq : splitChild? row26356Orientation.signs box26356_11_gram23_run0 0 0 4 7 (-141247229609603) false = box26356_11_gram23_left := by decide +kernel

private def box26356_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram23_run0 0 0 4 7 (-141247229609603) true).map Grid.toRows)
private def box26356_11_gram23_right : Option (Grid 12) := box26356_11_gram23_rightRows.map Grid.ofRows
private theorem box26356_11_gram23_right_eq : splitChild? row26356Orientation.signs box26356_11_gram23_run0 0 0 4 7 (-141247229609603) true = box26356_11_gram23_right := by decide +kernel

private def box26356_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram23_left.bind (run row26356Orientation.signs 1 0x7043))).map Grid.toRows)
private def box26356_11_gram24_run0 : Option (Grid 12) := box26356_11_gram24_run0Rows.map Grid.ofRows
private theorem box26356_11_gram24_run0_eq : (box26356_11_gram23_left.bind (run row26356Orientation.signs 1 0x7043)) = box26356_11_gram24_run0 := by decide +kernel

private theorem box26356_11_gram24_run : box26356_11_gram23_left.bind (run row26356Orientation.signs 1 0x7043) = box26356_11_gram24_run0 :=
  box26356_11_gram24_run0_eq

def box26356_11_gram24 : Tree 12 := .close 1 0x7043
private theorem box26356_11_gram24_checked : box26356_11_gram24.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box26356_11_gram24_run (by decide +kernel)

private def box26356_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram23_right.bind (run row26356Orientation.signs 3 0x913292732130))).map Grid.toRows)
private def box26356_11_gram25_run0 : Option (Grid 12) := box26356_11_gram25_run0Rows.map Grid.ofRows
private theorem box26356_11_gram25_run0_eq : (box26356_11_gram23_right.bind (run row26356Orientation.signs 3 0x913292732130)) = box26356_11_gram25_run0 := by decide +kernel

private theorem box26356_11_gram25_run : box26356_11_gram23_right.bind (run row26356Orientation.signs 3 0x913292732130) = box26356_11_gram25_run0 :=
  box26356_11_gram25_run0_eq

private def box26356_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram25_run0 0 0 0 7 (196800792545668) false).map Grid.toRows)
private def box26356_11_gram25_left : Option (Grid 12) := box26356_11_gram25_leftRows.map Grid.ofRows
private theorem box26356_11_gram25_left_eq : splitChild? row26356Orientation.signs box26356_11_gram25_run0 0 0 0 7 (196800792545668) false = box26356_11_gram25_left := by decide +kernel

private def box26356_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram25_run0 0 0 0 7 (196800792545668) true).map Grid.toRows)
private def box26356_11_gram25_right : Option (Grid 12) := box26356_11_gram25_rightRows.map Grid.ofRows
private theorem box26356_11_gram25_right_eq : splitChild? row26356Orientation.signs box26356_11_gram25_run0 0 0 0 7 (196800792545668) true = box26356_11_gram25_right := by decide +kernel

private def box26356_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram25_left.bind (run row26356Orientation.signs 28 0xb083804384b1b341b041b195b58785b9b587b184983282719841213085b9b187b0879174b573927398328571537182703270734071407130))).map Grid.toRows)
private def box26356_11_gram26_run0 : Option (Grid 12) := box26356_11_gram26_run0Rows.map Grid.ofRows
private theorem box26356_11_gram26_run0_eq : (box26356_11_gram25_left.bind (run row26356Orientation.signs 28 0xb083804384b1b341b041b195b58785b9b587b184983282719841213085b9b187b0879174b573927398328571537182703270734071407130)) = box26356_11_gram26_run0 := by decide +kernel

private theorem box26356_11_gram26_run : box26356_11_gram25_left.bind (run row26356Orientation.signs 28 0xb083804384b1b341b041b195b58785b9b587b184983282719841213085b9b187b0879174b573927398328571537182703270734071407130) = box26356_11_gram26_run0 :=
  box26356_11_gram26_run0_eq

def box26356_11_gram26 : Tree 12 := .close 28 0xb083804384b1b341b041b195b58785b9b587b184983282719841213085b9b187b0879174b573927398328571537182703270734071407130
private theorem box26356_11_gram26_checked : box26356_11_gram26.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box26356_11_gram26_run (by decide +kernel)

private def box26356_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram25_right.bind (run row26356Orientation.signs 18 0xb84184308130b187b19591748074b5738173807371437032537132707340743071307320))).map Grid.toRows)
private def box26356_11_gram27_run0 : Option (Grid 12) := box26356_11_gram27_run0Rows.map Grid.ofRows
private theorem box26356_11_gram27_run0_eq : (box26356_11_gram25_right.bind (run row26356Orientation.signs 18 0xb84184308130b187b19591748074b5738173807371437032537132707340743071307320)) = box26356_11_gram27_run0 := by decide +kernel

private theorem box26356_11_gram27_run : box26356_11_gram25_right.bind (run row26356Orientation.signs 18 0xb84184308130b187b19591748074b5738173807371437032537132707340743071307320) = box26356_11_gram27_run0 :=
  box26356_11_gram27_run0_eq

def box26356_11_gram27 : Tree 12 := .close 18 0xb84184308130b187b19591748074b5738173807371437032537132707340743071307320
private theorem box26356_11_gram27_checked : box26356_11_gram27.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box26356_11_gram27_run (by decide +kernel)

def box26356_11_gram25 : Tree 12 := .split 3 0x913292732130 0 7 (196800792545668) box26356_11_gram26 box26356_11_gram27
private theorem box26356_11_gram25_checked : box26356_11_gram25.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box26356_11_gram25_run box26356_11_gram25_left_eq box26356_11_gram25_right_eq box26356_11_gram26_checked box26356_11_gram27_checked

def box26356_11_gram23 : Tree 12 := .split 21 0x736463406072762060727620b38492536072843076206310807452736072847032707640734076207320 4 7 (-141247229609603) box26356_11_gram24 box26356_11_gram25
private theorem box26356_11_gram23_checked : box26356_11_gram23.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box26356_11_gram23_run box26356_11_gram23_left_eq box26356_11_gram23_right_eq box26356_11_gram24_checked box26356_11_gram25_checked

def box26356_11_gram15 : Tree 12 := .split 0 0x0 0 7 (185380471069630) box26356_11_gram16 box26356_11_gram23
private theorem box26356_11_gram15_checked : box26356_11_gram15.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box26356_11_gram15_run box26356_11_gram15_left_eq box26356_11_gram15_right_eq box26356_11_gram16_checked box26356_11_gram23_checked

def box26356_11_gram13 : Tree 12 := .split 3 0x607276407320 4 7 (-163571857746971) box26356_11_gram14 box26356_11_gram15
private theorem box26356_11_gram13_checked : box26356_11_gram13.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box26356_11_gram13_run box26356_11_gram13_left_eq box26356_11_gram13_right_eq box26356_11_gram14_checked box26356_11_gram15_checked

def box26356_11_gram5 : Tree 12 := .split 1 0xb784 0 7 (162539828117554) box26356_11_gram6 box26356_11_gram13
private theorem box26356_11_gram5_checked : box26356_11_gram5.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box26356_11_gram5_run box26356_11_gram5_left_eq box26356_11_gram5_right_eq box26356_11_gram6_checked box26356_11_gram13_checked

private theorem box26356_11_gram28_run : box26356_11_gram4_right.bind (run row26356Orientation.signs 0 0x0) = box26356_11_gram4_right :=
  run_from_zero row26356Orientation.signs 0 box26356_11_gram4_right

private def box26356_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram4_right 0 0 0 7 (162539828117554) false).map Grid.toRows)
private def box26356_11_gram28_left : Option (Grid 12) := box26356_11_gram28_leftRows.map Grid.ofRows
private theorem box26356_11_gram28_left_eq : splitChild? row26356Orientation.signs box26356_11_gram4_right 0 0 0 7 (162539828117554) false = box26356_11_gram28_left := by decide +kernel

private def box26356_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram4_right 0 0 0 7 (162539828117554) true).map Grid.toRows)
private def box26356_11_gram28_right : Option (Grid 12) := box26356_11_gram28_rightRows.map Grid.ofRows
private theorem box26356_11_gram28_right_eq : splitChild? row26356Orientation.signs box26356_11_gram4_right 0 0 0 7 (162539828117554) true = box26356_11_gram28_right := by decide +kernel

private def box26356_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram28_left.bind (run row26356Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26356_11_gram29_run0 : Option (Grid 12) := box26356_11_gram29_run0Rows.map Grid.ofRows
private theorem box26356_11_gram29_run0_eq : (box26356_11_gram28_left.bind (run row26356Orientation.signs 1 0x7130)) = box26356_11_gram29_run0 := by decide +kernel

private theorem box26356_11_gram29_run : box26356_11_gram28_left.bind (run row26356Orientation.signs 1 0x7130) = box26356_11_gram29_run0 :=
  box26356_11_gram29_run0_eq

private def box26356_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram29_run0 0 0 4 7 (-74273345197499) false).map Grid.toRows)
private def box26356_11_gram29_left : Option (Grid 12) := box26356_11_gram29_leftRows.map Grid.ofRows
private theorem box26356_11_gram29_left_eq : splitChild? row26356Orientation.signs box26356_11_gram29_run0 0 0 4 7 (-74273345197499) false = box26356_11_gram29_left := by decide +kernel

private def box26356_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram29_run0 0 0 4 7 (-74273345197499) true).map Grid.toRows)
private def box26356_11_gram29_right : Option (Grid 12) := box26356_11_gram29_rightRows.map Grid.ofRows
private theorem box26356_11_gram29_right_eq : splitChild? row26356Orientation.signs box26356_11_gram29_run0 0 0 4 7 (-74273345197499) true = box26356_11_gram29_right := by decide +kernel

private def box26356_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram29_left.bind (run row26356Orientation.signs 15 0xb781b74171b871b4b741b187b1957194b574b75491545471714071307340))).map Grid.toRows)
private def box26356_11_gram30_run0 : Option (Grid 12) := box26356_11_gram30_run0Rows.map Grid.ofRows
private theorem box26356_11_gram30_run0_eq : (box26356_11_gram29_left.bind (run row26356Orientation.signs 15 0xb781b74171b871b4b741b187b1957194b574b75491545471714071307340)) = box26356_11_gram30_run0 := by decide +kernel

private theorem box26356_11_gram30_run : box26356_11_gram29_left.bind (run row26356Orientation.signs 15 0xb781b74171b871b4b741b187b1957194b574b75491545471714071307340) = box26356_11_gram30_run0 :=
  box26356_11_gram30_run0_eq

def box26356_11_gram30 : Tree 12 := .close 15 0xb781b74171b871b4b741b187b1957194b574b75491545471714071307340
private theorem box26356_11_gram30_checked : box26356_11_gram30.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box26356_11_gram30_run (by decide +kernel)

private def box26356_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram29_right.bind (run row26356Orientation.signs 3 0x759454717140))).map Grid.toRows)
private def box26356_11_gram31_run0 : Option (Grid 12) := box26356_11_gram31_run0Rows.map Grid.ofRows
private theorem box26356_11_gram31_run0_eq : (box26356_11_gram29_right.bind (run row26356Orientation.signs 3 0x759454717140)) = box26356_11_gram31_run0 := by decide +kernel

private theorem box26356_11_gram31_run : box26356_11_gram29_right.bind (run row26356Orientation.signs 3 0x759454717140) = box26356_11_gram31_run0 :=
  box26356_11_gram31_run0_eq

def box26356_11_gram31 : Tree 12 := .close 3 0x759454717140
private theorem box26356_11_gram31_checked : box26356_11_gram31.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box26356_11_gram31_run (by decide +kernel)

def box26356_11_gram29 : Tree 12 := .split 1 0x7130 4 7 (-74273345197499) box26356_11_gram30 box26356_11_gram31
private theorem box26356_11_gram29_checked : box26356_11_gram29.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box26356_11_gram29_run box26356_11_gram29_left_eq box26356_11_gram29_right_eq box26356_11_gram30_checked box26356_11_gram31_checked

private def box26356_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram28_right.bind (run row26356Orientation.signs 1 0x7320))).map Grid.toRows)
private def box26356_11_gram32_run0 : Option (Grid 12) := box26356_11_gram32_run0Rows.map Grid.ofRows
private theorem box26356_11_gram32_run0_eq : (box26356_11_gram28_right.bind (run row26356Orientation.signs 1 0x7320)) = box26356_11_gram32_run0 := by decide +kernel

private theorem box26356_11_gram32_run : box26356_11_gram28_right.bind (run row26356Orientation.signs 1 0x7320) = box26356_11_gram32_run0 :=
  box26356_11_gram32_run0_eq

private def box26356_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram32_run0 0 0 4 7 (-74273345197499) false).map Grid.toRows)
private def box26356_11_gram32_left : Option (Grid 12) := box26356_11_gram32_leftRows.map Grid.ofRows
private theorem box26356_11_gram32_left_eq : splitChild? row26356Orientation.signs box26356_11_gram32_run0 0 0 4 7 (-74273345197499) false = box26356_11_gram32_left := by decide +kernel

private def box26356_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram32_run0 0 0 4 7 (-74273345197499) true).map Grid.toRows)
private def box26356_11_gram32_right : Option (Grid 12) := box26356_11_gram32_rightRows.map Grid.ofRows
private theorem box26356_11_gram32_right_eq : splitChild? row26356Orientation.signs box26356_11_gram32_run0 0 0 4 7 (-74273345197499) true = box26356_11_gram32_right := by decide +kernel

private def box26356_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram32_left.bind (run row26356Orientation.signs 1 0x5497))).map Grid.toRows)
private def box26356_11_gram33_run0 : Option (Grid 12) := box26356_11_gram33_run0Rows.map Grid.ofRows
private theorem box26356_11_gram33_run0_eq : (box26356_11_gram32_left.bind (run row26356Orientation.signs 1 0x5497)) = box26356_11_gram33_run0 := by decide +kernel

private theorem box26356_11_gram33_run : box26356_11_gram32_left.bind (run row26356Orientation.signs 1 0x5497) = box26356_11_gram33_run0 :=
  box26356_11_gram33_run0_eq

private def box26356_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram33_run0 0 0 0 7 (185380471069630) false).map Grid.toRows)
private def box26356_11_gram33_left : Option (Grid 12) := box26356_11_gram33_leftRows.map Grid.ofRows
private theorem box26356_11_gram33_left_eq : splitChild? row26356Orientation.signs box26356_11_gram33_run0 0 0 0 7 (185380471069630) false = box26356_11_gram33_left := by decide +kernel

private def box26356_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram33_run0 0 0 0 7 (185380471069630) true).map Grid.toRows)
private def box26356_11_gram33_right : Option (Grid 12) := box26356_11_gram33_rightRows.map Grid.ofRows
private theorem box26356_11_gram33_right_eq : splitChild? row26356Orientation.signs box26356_11_gram33_run0 0 0 0 7 (185380471069630) true = box26356_11_gram33_right := by decide +kernel

private def box26356_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram33_left.bind (run row26356Orientation.signs 21 0xb781b74171b8b195b574b1745471b74171b8b187b754547171b8b195b574b75491545471714071307340))).map Grid.toRows)
private def box26356_11_gram34_run0 : Option (Grid 12) := box26356_11_gram34_run0Rows.map Grid.ofRows
private theorem box26356_11_gram34_run0_eq : (box26356_11_gram33_left.bind (run row26356Orientation.signs 21 0xb781b74171b8b195b574b1745471b74171b8b187b754547171b8b195b574b75491545471714071307340)) = box26356_11_gram34_run0 := by decide +kernel

private theorem box26356_11_gram34_run : box26356_11_gram33_left.bind (run row26356Orientation.signs 21 0xb781b74171b8b195b574b1745471b74171b8b187b754547171b8b195b574b75491545471714071307340) = box26356_11_gram34_run0 :=
  box26356_11_gram34_run0_eq

def box26356_11_gram34 : Tree 12 := .close 21 0xb781b74171b8b195b574b1745471b74171b8b187b754547171b8b195b574b75491545471714071307340
private theorem box26356_11_gram34_checked : box26356_11_gram34.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box26356_11_gram34_run (by decide +kernel)

private def box26356_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram33_right.bind (run row26356Orientation.signs 3 0x713073407320))).map Grid.toRows)
private def box26356_11_gram35_run0 : Option (Grid 12) := box26356_11_gram35_run0Rows.map Grid.ofRows
private theorem box26356_11_gram35_run0_eq : (box26356_11_gram33_right.bind (run row26356Orientation.signs 3 0x713073407320)) = box26356_11_gram35_run0 := by decide +kernel

private theorem box26356_11_gram35_run : box26356_11_gram33_right.bind (run row26356Orientation.signs 3 0x713073407320) = box26356_11_gram35_run0 :=
  box26356_11_gram35_run0_eq

private def box26356_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram35_run0 0 0 4 7 (-96597973334867) false).map Grid.toRows)
private def box26356_11_gram35_left : Option (Grid 12) := box26356_11_gram35_leftRows.map Grid.ofRows
private theorem box26356_11_gram35_left_eq : splitChild? row26356Orientation.signs box26356_11_gram35_run0 0 0 4 7 (-96597973334867) false = box26356_11_gram35_left := by decide +kernel

private def box26356_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram35_run0 0 0 4 7 (-96597973334867) true).map Grid.toRows)
private def box26356_11_gram35_right : Option (Grid 12) := box26356_11_gram35_rightRows.map Grid.ofRows
private theorem box26356_11_gram35_right_eq : splitChild? row26356Orientation.signs box26356_11_gram35_run0 0 0 4 7 (-96597973334867) true = box26356_11_gram35_right := by decide +kernel

private def box26356_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram35_left.bind (run row26356Orientation.signs 3 0x854154978471))).map Grid.toRows)
private def box26356_11_gram36_run0 : Option (Grid 12) := box26356_11_gram36_run0Rows.map Grid.ofRows
private theorem box26356_11_gram36_run0_eq : (box26356_11_gram35_left.bind (run row26356Orientation.signs 3 0x854154978471)) = box26356_11_gram36_run0 := by decide +kernel

private theorem box26356_11_gram36_run : box26356_11_gram35_left.bind (run row26356Orientation.signs 3 0x854154978471) = box26356_11_gram36_run0 :=
  box26356_11_gram36_run0_eq

private def box26356_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram36_run0 0 0 0 7 (196800792545668) false).map Grid.toRows)
private def box26356_11_gram36_left : Option (Grid 12) := box26356_11_gram36_leftRows.map Grid.ofRows
private theorem box26356_11_gram36_left_eq : splitChild? row26356Orientation.signs box26356_11_gram36_run0 0 0 0 7 (196800792545668) false = box26356_11_gram36_left := by decide +kernel

private def box26356_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram36_run0 0 0 0 7 (196800792545668) true).map Grid.toRows)
private def box26356_11_gram36_right : Option (Grid 12) := box26356_11_gram36_rightRows.map Grid.ofRows
private theorem box26356_11_gram36_right_eq : splitChild? row26356Orientation.signs box26356_11_gram36_run0 0 0 0 7 (196800792545668) true = box26356_11_gram36_right := by decide +kernel

private def box26356_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram36_left.bind (run row26356Orientation.signs 11 0xb781b74171b8b187b195b574b7549154547171407130))).map Grid.toRows)
private def box26356_11_gram37_run0 : Option (Grid 12) := box26356_11_gram37_run0Rows.map Grid.ofRows
private theorem box26356_11_gram37_run0_eq : (box26356_11_gram36_left.bind (run row26356Orientation.signs 11 0xb781b74171b8b187b195b574b7549154547171407130)) = box26356_11_gram37_run0 := by decide +kernel

private theorem box26356_11_gram37_run : box26356_11_gram36_left.bind (run row26356Orientation.signs 11 0xb781b74171b8b187b195b574b7549154547171407130) = box26356_11_gram37_run0 :=
  box26356_11_gram37_run0_eq

def box26356_11_gram37 : Tree 12 := .close 11 0xb781b74171b8b187b195b574b7549154547171407130
private theorem box26356_11_gram37_checked : box26356_11_gram37.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box26356_11_gram37_run (by decide +kernel)

private def box26356_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram36_right.bind (run row26356Orientation.signs 16 0xb187b395b58785b9987585b99875b384b574b754857184715471714071307320))).map Grid.toRows)
private def box26356_11_gram38_run0 : Option (Grid 12) := box26356_11_gram38_run0Rows.map Grid.ofRows
private theorem box26356_11_gram38_run0_eq : (box26356_11_gram36_right.bind (run row26356Orientation.signs 16 0xb187b395b58785b9987585b99875b384b574b754857184715471714071307320)) = box26356_11_gram38_run0 := by decide +kernel

private theorem box26356_11_gram38_run : box26356_11_gram36_right.bind (run row26356Orientation.signs 16 0xb187b395b58785b9987585b99875b384b574b754857184715471714071307320) = box26356_11_gram38_run0 :=
  box26356_11_gram38_run0_eq

private def box26356_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram38_run0 0 0 4 7 (-107760287403551) false).map Grid.toRows)
private def box26356_11_gram38_left : Option (Grid 12) := box26356_11_gram38_leftRows.map Grid.ofRows
private theorem box26356_11_gram38_left_eq : splitChild? row26356Orientation.signs box26356_11_gram38_run0 0 0 4 7 (-107760287403551) false = box26356_11_gram38_left := by decide +kernel

private def box26356_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_11_gram38_run0 0 0 4 7 (-107760287403551) true).map Grid.toRows)
private def box26356_11_gram38_right : Option (Grid 12) := box26356_11_gram38_rightRows.map Grid.ofRows
private theorem box26356_11_gram38_right_eq : splitChild? row26356Orientation.signs box26356_11_gram38_run0 0 0 4 7 (-107760287403551) true = box26356_11_gram38_right := by decide +kernel

private def box26356_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram38_left.bind (run row26356Orientation.signs 15 0xb481b471847171b8b195b184b5749174b7549154b7838471547173407140))).map Grid.toRows)
private def box26356_11_gram39_run0 : Option (Grid 12) := box26356_11_gram39_run0Rows.map Grid.ofRows
private theorem box26356_11_gram39_run0_eq : (box26356_11_gram38_left.bind (run row26356Orientation.signs 15 0xb481b471847171b8b195b184b5749174b7549154b7838471547173407140)) = box26356_11_gram39_run0 := by decide +kernel

private theorem box26356_11_gram39_run : box26356_11_gram38_left.bind (run row26356Orientation.signs 15 0xb481b471847171b8b195b184b5749174b7549154b7838471547173407140) = box26356_11_gram39_run0 :=
  box26356_11_gram39_run0_eq

def box26356_11_gram39 : Tree 12 := .close 15 0xb481b471847171b8b195b184b5749174b7549154b7838471547173407140
private theorem box26356_11_gram39_checked : box26356_11_gram39.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box26356_11_gram39_run (by decide +kernel)

private def box26356_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram38_right.bind (run row26356Orientation.signs 7 0x71b8b195b574b754915454717140))).map Grid.toRows)
private def box26356_11_gram40_run0 : Option (Grid 12) := box26356_11_gram40_run0Rows.map Grid.ofRows
private theorem box26356_11_gram40_run0_eq : (box26356_11_gram38_right.bind (run row26356Orientation.signs 7 0x71b8b195b574b754915454717140)) = box26356_11_gram40_run0 := by decide +kernel

private theorem box26356_11_gram40_run : box26356_11_gram38_right.bind (run row26356Orientation.signs 7 0x71b8b195b574b754915454717140) = box26356_11_gram40_run0 :=
  box26356_11_gram40_run0_eq

def box26356_11_gram40 : Tree 12 := .close 7 0x71b8b195b574b754915454717140
private theorem box26356_11_gram40_checked : box26356_11_gram40.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram38_right = true :=
  Tree.checkToFrom_close_eq box26356_11_gram40_run (by decide +kernel)

def box26356_11_gram38 : Tree 12 := .split 16 0xb187b395b58785b9987585b99875b384b574b754857184715471714071307320 4 7 (-107760287403551) box26356_11_gram39 box26356_11_gram40
private theorem box26356_11_gram38_checked : box26356_11_gram38.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box26356_11_gram38_run box26356_11_gram38_left_eq box26356_11_gram38_right_eq box26356_11_gram39_checked box26356_11_gram40_checked

def box26356_11_gram36 : Tree 12 := .split 3 0x854154978471 0 7 (196800792545668) box26356_11_gram37 box26356_11_gram38
private theorem box26356_11_gram36_checked : box26356_11_gram36.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box26356_11_gram36_run box26356_11_gram36_left_eq box26356_11_gram36_right_eq box26356_11_gram37_checked box26356_11_gram38_checked

private def box26356_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram35_right.bind (run row26356Orientation.signs 8 0x741071b8b195b574b754915454717140))).map Grid.toRows)
private def box26356_11_gram41_run0 : Option (Grid 12) := box26356_11_gram41_run0Rows.map Grid.ofRows
private theorem box26356_11_gram41_run0_eq : (box26356_11_gram35_right.bind (run row26356Orientation.signs 8 0x741071b8b195b574b754915454717140)) = box26356_11_gram41_run0 := by decide +kernel

private theorem box26356_11_gram41_run : box26356_11_gram35_right.bind (run row26356Orientation.signs 8 0x741071b8b195b574b754915454717140) = box26356_11_gram41_run0 :=
  box26356_11_gram41_run0_eq

def box26356_11_gram41 : Tree 12 := .close 8 0x741071b8b195b574b754915454717140
private theorem box26356_11_gram41_checked : box26356_11_gram41.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box26356_11_gram41_run (by decide +kernel)

def box26356_11_gram35 : Tree 12 := .split 3 0x713073407320 4 7 (-96597973334867) box26356_11_gram36 box26356_11_gram41
private theorem box26356_11_gram35_checked : box26356_11_gram35.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram33_right = true :=
  Tree.checkToFrom_split_eq box26356_11_gram35_run box26356_11_gram35_left_eq box26356_11_gram35_right_eq box26356_11_gram36_checked box26356_11_gram41_checked

def box26356_11_gram33 : Tree 12 := .split 1 0x5497 0 7 (185380471069630) box26356_11_gram34 box26356_11_gram35
private theorem box26356_11_gram33_checked : box26356_11_gram33.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram32_left = true :=
  Tree.checkToFrom_split_eq box26356_11_gram33_run box26356_11_gram33_left_eq box26356_11_gram33_right_eq box26356_11_gram34_checked box26356_11_gram35_checked

private def box26356_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_11_gram32_right.bind (run row26356Orientation.signs 9 0x705450415470745075405410507450415497))).map Grid.toRows)
private def box26356_11_gram42_run0 : Option (Grid 12) := box26356_11_gram42_run0Rows.map Grid.ofRows
private theorem box26356_11_gram42_run0_eq : (box26356_11_gram32_right.bind (run row26356Orientation.signs 9 0x705450415470745075405410507450415497)) = box26356_11_gram42_run0 := by decide +kernel

private theorem box26356_11_gram42_run : box26356_11_gram32_right.bind (run row26356Orientation.signs 9 0x705450415470745075405410507450415497) = box26356_11_gram42_run0 :=
  box26356_11_gram42_run0_eq

def box26356_11_gram42 : Tree 12 := .close 9 0x705450415470745075405410507450415497
private theorem box26356_11_gram42_checked : box26356_11_gram42.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box26356_11_gram42_run (by decide +kernel)

def box26356_11_gram32 : Tree 12 := .split 1 0x7320 4 7 (-74273345197499) box26356_11_gram33 box26356_11_gram42
private theorem box26356_11_gram32_checked : box26356_11_gram32.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram28_right = true :=
  Tree.checkToFrom_split_eq box26356_11_gram32_run box26356_11_gram32_left_eq box26356_11_gram32_right_eq box26356_11_gram33_checked box26356_11_gram42_checked

def box26356_11_gram28 : Tree 12 := .split 0 0x0 0 7 (162539828117554) box26356_11_gram29 box26356_11_gram32
private theorem box26356_11_gram28_checked : box26356_11_gram28.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box26356_11_gram28_run box26356_11_gram28_left_eq box26356_11_gram28_right_eq box26356_11_gram29_checked box26356_11_gram32_checked

def box26356_11_gram4 : Tree 12 := .split 0 0x0 4 7 (-118922601472235) box26356_11_gram5 box26356_11_gram28
private theorem box26356_11_gram4_checked : box26356_11_gram4.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box26356_11_gram4_run box26356_11_gram4_left_eq box26356_11_gram4_right_eq box26356_11_gram5_checked box26356_11_gram28_checked

def box26356_11_gram0 : Tree 12 := .split 8 0x86b4b164549350939043546152618531 0 7 (116858542213402) box26356_11_gram1 box26356_11_gram4
private theorem box26356_11_gram0_checked : box26356_11_gram0.checkToFrom row26356Orientation.signs (fun _ => false) box26356_11_start = true :=
  Tree.checkToFrom_split_eq box26356_11_gram0_run box26356_11_gram0_left_eq box26356_11_gram0_right_eq box26356_11_gram1_checked box26356_11_gram4_checked

def box26356_11 : CoherenceTree 12 := .box box26356_11_gram0

theorem box26356_11_checked : box26356_11.withAngles row26356Pattern row26356Orientation.signs row26356Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26356Pattern) (s := row26356Orientation.signs) (cuts := row26356Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box26356_11_gram0)
    box26356_11_start_eq box26356_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
