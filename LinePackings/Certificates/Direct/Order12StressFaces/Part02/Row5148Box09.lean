module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5148 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5148_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5148Pattern row5148Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box5148_9_start : Option (Grid 12) := box5148_9_startRows.map Grid.ofRows
private theorem box5148_9_start_eq : (some (angleStart row5148Pattern row5148Cuts (207112806300908, 207482242207841))) = box5148_9_start := by decide +kernel

private def box5148_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_start.bind (run row5148Orientation.signs 4 0x4031a483a1834381))).map Grid.toRows)
private def box5148_9_gram0_run0 : Option (Grid 12) := box5148_9_gram0_run0Rows.map Grid.ofRows
private theorem box5148_9_gram0_run0_eq : (box5148_9_start.bind (run row5148Orientation.signs 4 0x4031a483a1834381)) = box5148_9_gram0_run0 := by decide +kernel

private theorem box5148_9_gram0_run : box5148_9_start.bind (run row5148Orientation.signs 4 0x4031a483a1834381) = box5148_9_gram0_run0 :=
  box5148_9_gram0_run0_eq

private def box5148_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram0_run0 0 0 2 10 (115399824534877) false).map Grid.toRows)
private def box5148_9_gram0_left : Option (Grid 12) := box5148_9_gram0_leftRows.map Grid.ofRows
private theorem box5148_9_gram0_left_eq : splitChild? row5148Orientation.signs box5148_9_gram0_run0 0 0 2 10 (115399824534877) false = box5148_9_gram0_left := by decide +kernel

private def box5148_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram0_run0 0 0 2 10 (115399824534877) true).map Grid.toRows)
private def box5148_9_gram0_right : Option (Grid 12) := box5148_9_gram0_rightRows.map Grid.ofRows
private theorem box5148_9_gram0_right_eq : splitChild? row5148Orientation.signs box5148_9_gram0_run0 0 0 2 10 (115399824534877) true = box5148_9_gram0_right := by decide +kernel

private def box5148_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram0_left.bind (run row5148Orientation.signs 8 0xb362603232102130321032612130321032612130321032612130321032612130))).map Grid.toRows)
private def box5148_9_gram1_run0 : Option (Grid 12) := box5148_9_gram1_run0Rows.map Grid.ofRows
private theorem box5148_9_gram1_run0_eq : (box5148_9_gram0_left.bind (run row5148Orientation.signs 8 0xb362603232102130321032612130321032612130321032612130321032612130)) = box5148_9_gram1_run0 := by decide +kernel

private def box5148_9_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram1_run0.bind (run row5148Orientation.signs 8 0xb3626032321021303210326121303210))).map Grid.toRows)
private def box5148_9_gram1_run8 : Option (Grid 12) := box5148_9_gram1_run8Rows.map Grid.ofRows
private theorem box5148_9_gram1_run8_eq : (box5148_9_gram1_run0.bind (run row5148Orientation.signs 8 0xb3626032321021303210326121303210)) = box5148_9_gram1_run8 := by decide +kernel

private theorem box5148_9_gram1_run : box5148_9_gram0_left.bind (run row5148Orientation.signs 16 0xb362603232102130321032612130321032612130321032612130321032612130) = box5148_9_gram1_run8 :=
  run_from_eq row5148Orientation.signs 8 8 0xb362603232102130321032612130321032612130321032612130321032612130 box5148_9_gram1_run0_eq (box5148_9_gram1_run8_eq)

private def box5148_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram1_run8 0 0 3 10 (-84206047216767) false).map Grid.toRows)
private def box5148_9_gram1_left : Option (Grid 12) := box5148_9_gram1_leftRows.map Grid.ofRows
private theorem box5148_9_gram1_left_eq : splitChild? row5148Orientation.signs box5148_9_gram1_run8 0 0 3 10 (-84206047216767) false = box5148_9_gram1_left := by decide +kernel

private def box5148_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram1_run8 0 0 3 10 (-84206047216767) true).map Grid.toRows)
private def box5148_9_gram1_right : Option (Grid 12) := box5148_9_gram1_rightRows.map Grid.ofRows
private theorem box5148_9_gram1_right_eq : splitChild? row5148Orientation.signs box5148_9_gram1_run8 0 0 3 10 (-84206047216767) true = box5148_9_gram1_right := by decide +kernel

private def box5148_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram1_left.bind (run row5148Orientation.signs 7 0xa162a38787a3a683a38787a3a387))).map Grid.toRows)
private def box5148_9_gram2_run0 : Option (Grid 12) := box5148_9_gram2_run0Rows.map Grid.ofRows
private theorem box5148_9_gram2_run0_eq : (box5148_9_gram1_left.bind (run row5148Orientation.signs 7 0xa162a38787a3a683a38787a3a387)) = box5148_9_gram2_run0 := by decide +kernel

private theorem box5148_9_gram2_run : box5148_9_gram1_left.bind (run row5148Orientation.signs 7 0xa162a38787a3a683a38787a3a387) = box5148_9_gram2_run0 :=
  box5148_9_gram2_run0_eq

private def box5148_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram2_run0 0 0 2 10 (69358615698395) false).map Grid.toRows)
private def box5148_9_gram2_left : Option (Grid 12) := box5148_9_gram2_leftRows.map Grid.ofRows
private theorem box5148_9_gram2_left_eq : splitChild? row5148Orientation.signs box5148_9_gram2_run0 0 0 2 10 (69358615698395) false = box5148_9_gram2_left := by decide +kernel

private def box5148_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram2_run0 0 0 2 10 (69358615698395) true).map Grid.toRows)
private def box5148_9_gram2_right : Option (Grid 12) := box5148_9_gram2_rightRows.map Grid.ofRows
private theorem box5148_9_gram2_right_eq : splitChild? row5148Orientation.signs box5148_9_gram2_run0 0 0 2 10 (69358615698395) true = box5148_9_gram2_right := by decide +kernel

private def box5148_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram2_left.bind (run row5148Orientation.signs 6 0xba73a3b2b3a2ba62ba32a621))).map Grid.toRows)
private def box5148_9_gram3_run0 : Option (Grid 12) := box5148_9_gram3_run0Rows.map Grid.ofRows
private theorem box5148_9_gram3_run0_eq : (box5148_9_gram2_left.bind (run row5148Orientation.signs 6 0xba73a3b2b3a2ba62ba32a621)) = box5148_9_gram3_run0 := by decide +kernel

private theorem box5148_9_gram3_run : box5148_9_gram2_left.bind (run row5148Orientation.signs 6 0xba73a3b2b3a2ba62ba32a621) = box5148_9_gram3_run0 :=
  box5148_9_gram3_run0_eq

def box5148_9_gram3 : Tree 12 := .close 6 0xba73a3b2b3a2ba62ba32a621
private theorem box5148_9_gram3_checked : box5148_9_gram3.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box5148_9_gram3_run (by decide +kernel)

private def box5148_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram2_right.bind (run row5148Orientation.signs 3 0xa031a132a162))).map Grid.toRows)
private def box5148_9_gram4_run0 : Option (Grid 12) := box5148_9_gram4_run0Rows.map Grid.ofRows
private theorem box5148_9_gram4_run0_eq : (box5148_9_gram2_right.bind (run row5148Orientation.signs 3 0xa031a132a162)) = box5148_9_gram4_run0 := by decide +kernel

private theorem box5148_9_gram4_run : box5148_9_gram2_right.bind (run row5148Orientation.signs 3 0xa031a132a162) = box5148_9_gram4_run0 :=
  box5148_9_gram4_run0_eq

private def box5148_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram4_run0 0 0 2 3 (83508573159612) false).map Grid.toRows)
private def box5148_9_gram4_left : Option (Grid 12) := box5148_9_gram4_leftRows.map Grid.ofRows
private theorem box5148_9_gram4_left_eq : splitChild? row5148Orientation.signs box5148_9_gram4_run0 0 0 2 3 (83508573159612) false = box5148_9_gram4_left := by decide +kernel

private def box5148_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram4_run0 0 0 2 3 (83508573159612) true).map Grid.toRows)
private def box5148_9_gram4_right : Option (Grid 12) := box5148_9_gram4_rightRows.map Grid.ofRows
private theorem box5148_9_gram4_right_eq : splitChild? row5148Orientation.signs box5148_9_gram4_run0 0 0 2 3 (83508573159612) true = box5148_9_gram4_right := by decide +kernel

private def box5148_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram4_left.bind (run row5148Orientation.signs 7 0xb0a7b063b362a062ba32a6326032))).map Grid.toRows)
private def box5148_9_gram5_run0 : Option (Grid 12) := box5148_9_gram5_run0Rows.map Grid.ofRows
private theorem box5148_9_gram5_run0_eq : (box5148_9_gram4_left.bind (run row5148Orientation.signs 7 0xb0a7b063b362a062ba32a6326032)) = box5148_9_gram5_run0 := by decide +kernel

private theorem box5148_9_gram5_run : box5148_9_gram4_left.bind (run row5148Orientation.signs 7 0xb0a7b063b362a062ba32a6326032) = box5148_9_gram5_run0 :=
  box5148_9_gram5_run0_eq

def box5148_9_gram5 : Tree 12 := .close 7 0xb0a7b063b362a062ba32a6326032
private theorem box5148_9_gram5_checked : box5148_9_gram5.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box5148_9_gram5_run (by decide +kernel)

private def box5148_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram4_right.bind (run row5148Orientation.signs 8 0xa32121303210a38787a3a132a3212130))).map Grid.toRows)
private def box5148_9_gram6_run0 : Option (Grid 12) := box5148_9_gram6_run0Rows.map Grid.ofRows
private theorem box5148_9_gram6_run0_eq : (box5148_9_gram4_right.bind (run row5148Orientation.signs 8 0xa32121303210a38787a3a132a3212130)) = box5148_9_gram6_run0 := by decide +kernel

private theorem box5148_9_gram6_run : box5148_9_gram4_right.bind (run row5148Orientation.signs 8 0xa32121303210a38787a3a132a3212130) = box5148_9_gram6_run0 :=
  box5148_9_gram6_run0_eq

def box5148_9_gram6 : Tree 12 := .close 8 0xa32121303210a38787a3a132a3212130
private theorem box5148_9_gram6_checked : box5148_9_gram6.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box5148_9_gram6_run (by decide +kernel)

def box5148_9_gram4 : Tree 12 := .split 3 0xa031a132a162 2 3 (83508573159612) box5148_9_gram5 box5148_9_gram6
private theorem box5148_9_gram4_checked : box5148_9_gram4.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box5148_9_gram4_run box5148_9_gram4_left_eq box5148_9_gram4_right_eq box5148_9_gram5_checked box5148_9_gram6_checked

def box5148_9_gram2 : Tree 12 := .split 7 0xa162a38787a3a683a38787a3a387 2 10 (69358615698395) box5148_9_gram3 box5148_9_gram4
private theorem box5148_9_gram2_checked : box5148_9_gram2.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box5148_9_gram2_run box5148_9_gram2_left_eq box5148_9_gram2_right_eq box5148_9_gram3_checked box5148_9_gram4_checked

private def box5148_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram1_right.bind (run row5148Orientation.signs 8 0xa620a0b7b0a6b063a6b2b362ba32603232a0a230a062a073a6b2ba32))).map Grid.toRows)
private def box5148_9_gram7_run0 : Option (Grid 12) := box5148_9_gram7_run0Rows.map Grid.ofRows
private theorem box5148_9_gram7_run0_eq : (box5148_9_gram1_right.bind (run row5148Orientation.signs 8 0xa620a0b7b0a6b063a6b2b362ba32603232a0a230a062a073a6b2ba32)) = box5148_9_gram7_run0 := by decide +kernel

private def box5148_9_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram7_run0.bind (run row5148Orientation.signs 6 0xa620a0b7b0a6b063a6b2b362))).map Grid.toRows)
private def box5148_9_gram7_run8 : Option (Grid 12) := box5148_9_gram7_run8Rows.map Grid.ofRows
private theorem box5148_9_gram7_run8_eq : (box5148_9_gram7_run0.bind (run row5148Orientation.signs 6 0xa620a0b7b0a6b063a6b2b362)) = box5148_9_gram7_run8 := by decide +kernel

private theorem box5148_9_gram7_run : box5148_9_gram1_right.bind (run row5148Orientation.signs 14 0xa620a0b7b0a6b063a6b2b362ba32603232a0a230a062a073a6b2ba32) = box5148_9_gram7_run8 :=
  run_from_eq row5148Orientation.signs 8 6 0xa620a0b7b0a6b063a6b2b362ba32603232a0a230a062a073a6b2ba32 box5148_9_gram7_run0_eq (box5148_9_gram7_run8_eq)

def box5148_9_gram7 : Tree 12 := .close 14 0xa620a0b7b0a6b063a6b2b362ba32603232a0a230a062a073a6b2ba32
private theorem box5148_9_gram7_checked : box5148_9_gram7.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box5148_9_gram7_run (by decide +kernel)

def box5148_9_gram1 : Tree 12 := .split 16 0xb362603232102130321032612130321032612130321032612130321032612130 3 10 (-84206047216767) box5148_9_gram2 box5148_9_gram7
private theorem box5148_9_gram1_checked : box5148_9_gram1.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box5148_9_gram1_run box5148_9_gram1_left_eq box5148_9_gram1_right_eq box5148_9_gram2_checked box5148_9_gram7_checked

private def box5148_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram0_right.bind (run row5148Orientation.signs 8 0x2130321021303210326121303210326121303210))).map Grid.toRows)
private def box5148_9_gram8_run0 : Option (Grid 12) := box5148_9_gram8_run0Rows.map Grid.ofRows
private theorem box5148_9_gram8_run0_eq : (box5148_9_gram0_right.bind (run row5148Orientation.signs 8 0x2130321021303210326121303210326121303210)) = box5148_9_gram8_run0 := by decide +kernel

private def box5148_9_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram8_run0.bind (run row5148Orientation.signs 2 0x21303210))).map Grid.toRows)
private def box5148_9_gram8_run8 : Option (Grid 12) := box5148_9_gram8_run8Rows.map Grid.ofRows
private theorem box5148_9_gram8_run8_eq : (box5148_9_gram8_run0.bind (run row5148Orientation.signs 2 0x21303210)) = box5148_9_gram8_run8 := by decide +kernel

private theorem box5148_9_gram8_run : box5148_9_gram0_right.bind (run row5148Orientation.signs 10 0x2130321021303210326121303210326121303210) = box5148_9_gram8_run8 :=
  run_from_eq row5148Orientation.signs 8 2 0x2130321021303210326121303210326121303210 box5148_9_gram8_run0_eq (box5148_9_gram8_run8_eq)

private def box5148_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram8_run8 0 0 3 10 (-84206047216767) false).map Grid.toRows)
private def box5148_9_gram8_left : Option (Grid 12) := box5148_9_gram8_leftRows.map Grid.ofRows
private theorem box5148_9_gram8_left_eq : splitChild? row5148Orientation.signs box5148_9_gram8_run8 0 0 3 10 (-84206047216767) false = box5148_9_gram8_left := by decide +kernel

private def box5148_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram8_run8 0 0 3 10 (-84206047216767) true).map Grid.toRows)
private def box5148_9_gram8_right : Option (Grid 12) := box5148_9_gram8_rightRows.map Grid.ofRows
private theorem box5148_9_gram8_right_eq : splitChild? row5148Orientation.signs box5148_9_gram8_run8 0 0 3 10 (-84206047216767) true = box5148_9_gram8_right := by decide +kernel

private def box5148_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram8_left.bind (run row5148Orientation.signs 5 0xa38787a3a683a387a483))).map Grid.toRows)
private def box5148_9_gram9_run0 : Option (Grid 12) := box5148_9_gram9_run0Rows.map Grid.ofRows
private theorem box5148_9_gram9_run0_eq : (box5148_9_gram8_left.bind (run row5148Orientation.signs 5 0xa38787a3a683a387a483)) = box5148_9_gram9_run0 := by decide +kernel

private theorem box5148_9_gram9_run : box5148_9_gram8_left.bind (run row5148Orientation.signs 5 0xa38787a3a683a387a483) = box5148_9_gram9_run0 :=
  box5148_9_gram9_run0_eq

private def box5148_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram9_run0 0 0 2 10 (161441033371359) false).map Grid.toRows)
private def box5148_9_gram9_left : Option (Grid 12) := box5148_9_gram9_leftRows.map Grid.ofRows
private theorem box5148_9_gram9_left_eq : splitChild? row5148Orientation.signs box5148_9_gram9_run0 0 0 2 10 (161441033371359) false = box5148_9_gram9_left := by decide +kernel

private def box5148_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram9_run0 0 0 2 10 (161441033371359) true).map Grid.toRows)
private def box5148_9_gram9_right : Option (Grid 12) := box5148_9_gram9_rightRows.map Grid.ofRows
private theorem box5148_9_gram9_right_eq : splitChild? row5148Orientation.signs box5148_9_gram9_run0 0 0 2 10 (161441033371359) true = box5148_9_gram9_right := by decide +kernel

private def box5148_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram9_left.bind (run row5148Orientation.signs 1 0xa162))).map Grid.toRows)
private def box5148_9_gram10_run0 : Option (Grid 12) := box5148_9_gram10_run0Rows.map Grid.ofRows
private theorem box5148_9_gram10_run0_eq : (box5148_9_gram9_left.bind (run row5148Orientation.signs 1 0xa162)) = box5148_9_gram10_run0 := by decide +kernel

private theorem box5148_9_gram10_run : box5148_9_gram9_left.bind (run row5148Orientation.signs 1 0xa162) = box5148_9_gram10_run0 :=
  box5148_9_gram10_run0_eq

private def box5148_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram10_run0 0 0 2 3 (83508573159612) false).map Grid.toRows)
private def box5148_9_gram10_left : Option (Grid 12) := box5148_9_gram10_leftRows.map Grid.ofRows
private theorem box5148_9_gram10_left_eq : splitChild? row5148Orientation.signs box5148_9_gram10_run0 0 0 2 3 (83508573159612) false = box5148_9_gram10_left := by decide +kernel

private def box5148_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram10_run0 0 0 2 3 (83508573159612) true).map Grid.toRows)
private def box5148_9_gram10_right : Option (Grid 12) := box5148_9_gram10_rightRows.map Grid.ofRows
private theorem box5148_9_gram10_right_eq : splitChild? row5148Orientation.signs box5148_9_gram10_run0 0 0 2 3 (83508573159612) true = box5148_9_gram10_right := by decide +kernel

private def box5148_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram10_left.bind (run row5148Orientation.signs 8 0xb063b3a2a062a6323261a031ba7061302130a13260323261a03161302130ba73b063b362a062a632a132603232612130))).map Grid.toRows)
private def box5148_9_gram11_run0 : Option (Grid 12) := box5148_9_gram11_run0Rows.map Grid.ofRows
private theorem box5148_9_gram11_run0_eq : (box5148_9_gram10_left.bind (run row5148Orientation.signs 8 0xb063b3a2a062a6323261a031ba7061302130a13260323261a03161302130ba73b063b362a062a632a132603232612130)) = box5148_9_gram11_run0 := by decide +kernel

private def box5148_9_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram11_run0.bind (run row5148Orientation.signs 8 0xb063b3a2a062a6323261a031ba7061302130a13260323261a03161302130ba73))).map Grid.toRows)
private def box5148_9_gram11_run8 : Option (Grid 12) := box5148_9_gram11_run8Rows.map Grid.ofRows
private theorem box5148_9_gram11_run8_eq : (box5148_9_gram11_run0.bind (run row5148Orientation.signs 8 0xb063b3a2a062a6323261a031ba7061302130a13260323261a03161302130ba73)) = box5148_9_gram11_run8 := by decide +kernel

private def box5148_9_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram11_run8.bind (run row5148Orientation.signs 8 0xb063b3a2a062a6323261a031ba706130))).map Grid.toRows)
private def box5148_9_gram11_run16 : Option (Grid 12) := box5148_9_gram11_run16Rows.map Grid.ofRows
private theorem box5148_9_gram11_run16_eq : (box5148_9_gram11_run8.bind (run row5148Orientation.signs 8 0xb063b3a2a062a6323261a031ba706130)) = box5148_9_gram11_run16 := by decide +kernel

private theorem box5148_9_gram11_run : box5148_9_gram10_left.bind (run row5148Orientation.signs 24 0xb063b3a2a062a6323261a031ba7061302130a13260323261a03161302130ba73b063b362a062a632a132603232612130) = box5148_9_gram11_run16 :=
  run_from_eq row5148Orientation.signs 8 16 0xb063b3a2a062a6323261a031ba7061302130a13260323261a03161302130ba73b063b362a062a632a132603232612130 box5148_9_gram11_run0_eq (run_from_eq row5148Orientation.signs 8 8 0xb063b3a2a062a6323261a031ba7061302130a13260323261a03161302130ba73 box5148_9_gram11_run8_eq (box5148_9_gram11_run16_eq))

private def box5148_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram11_run16 0 0 3 10 (-111497408321091) false).map Grid.toRows)
private def box5148_9_gram11_left : Option (Grid 12) := box5148_9_gram11_leftRows.map Grid.ofRows
private theorem box5148_9_gram11_left_eq : splitChild? row5148Orientation.signs box5148_9_gram11_run16 0 0 3 10 (-111497408321091) false = box5148_9_gram11_left := by decide +kernel

private def box5148_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram11_run16 0 0 3 10 (-111497408321091) true).map Grid.toRows)
private def box5148_9_gram11_right : Option (Grid 12) := box5148_9_gram11_rightRows.map Grid.ofRows
private theorem box5148_9_gram11_right_eq : splitChild? row5148Orientation.signs box5148_9_gram11_run16 0 0 3 10 (-111497408321091) true = box5148_9_gram11_right := by decide +kernel

private def box5148_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram11_left.bind (run row5148Orientation.signs 8 0x32b6b2a3b3a2ba70a387b28687a3b8738263b063b3a2b832a031ba70b3a783a7a38787a3a062a632))).map Grid.toRows)
private def box5148_9_gram12_run0 : Option (Grid 12) := box5148_9_gram12_run0Rows.map Grid.ofRows
private theorem box5148_9_gram12_run0_eq : (box5148_9_gram11_left.bind (run row5148Orientation.signs 8 0x32b6b2a3b3a2ba70a387b28687a3b8738263b063b3a2b832a031ba70b3a783a7a38787a3a062a632)) = box5148_9_gram12_run0 := by decide +kernel

private def box5148_9_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram12_run0.bind (run row5148Orientation.signs 8 0x32b6b2a3b3a2ba70a387b28687a3b8738263b063b3a2b832))).map Grid.toRows)
private def box5148_9_gram12_run8 : Option (Grid 12) := box5148_9_gram12_run8Rows.map Grid.ofRows
private theorem box5148_9_gram12_run8_eq : (box5148_9_gram12_run0.bind (run row5148Orientation.signs 8 0x32b6b2a3b3a2ba70a387b28687a3b8738263b063b3a2b832)) = box5148_9_gram12_run8 := by decide +kernel

private def box5148_9_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram12_run8.bind (run row5148Orientation.signs 4 0x32b6b2a3b3a2ba70))).map Grid.toRows)
private def box5148_9_gram12_run16 : Option (Grid 12) := box5148_9_gram12_run16Rows.map Grid.ofRows
private theorem box5148_9_gram12_run16_eq : (box5148_9_gram12_run8.bind (run row5148Orientation.signs 4 0x32b6b2a3b3a2ba70)) = box5148_9_gram12_run16 := by decide +kernel

private theorem box5148_9_gram12_run : box5148_9_gram11_left.bind (run row5148Orientation.signs 20 0x32b6b2a3b3a2ba70a387b28687a3b8738263b063b3a2b832a031ba70b3a783a7a38787a3a062a632) = box5148_9_gram12_run16 :=
  run_from_eq row5148Orientation.signs 8 12 0x32b6b2a3b3a2ba70a387b28687a3b8738263b063b3a2b832a031ba70b3a783a7a38787a3a062a632 box5148_9_gram12_run0_eq (run_from_eq row5148Orientation.signs 8 4 0x32b6b2a3b3a2ba70a387b28687a3b8738263b063b3a2b832 box5148_9_gram12_run8_eq (box5148_9_gram12_run16_eq))

def box5148_9_gram12 : Tree 12 := .close 20 0x32b6b2a3b3a2ba70a387b28687a3b8738263b063b3a2b832a031ba70b3a783a7a38787a3a062a632
private theorem box5148_9_gram12_checked : box5148_9_gram12.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box5148_9_gram12_run (by decide +kernel)

private def box5148_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram11_right.bind (run row5148Orientation.signs 5 0xba73a3b2b3a2ba32ba70))).map Grid.toRows)
private def box5148_9_gram13_run0 : Option (Grid 12) := box5148_9_gram13_run0Rows.map Grid.ofRows
private theorem box5148_9_gram13_run0_eq : (box5148_9_gram11_right.bind (run row5148Orientation.signs 5 0xba73a3b2b3a2ba32ba70)) = box5148_9_gram13_run0 := by decide +kernel

private theorem box5148_9_gram13_run : box5148_9_gram11_right.bind (run row5148Orientation.signs 5 0xba73a3b2b3a2ba32ba70) = box5148_9_gram13_run0 :=
  box5148_9_gram13_run0_eq

def box5148_9_gram13 : Tree 12 := .close 5 0xba73a3b2b3a2ba32ba70
private theorem box5148_9_gram13_checked : box5148_9_gram13.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box5148_9_gram13_run (by decide +kernel)

def box5148_9_gram11 : Tree 12 := .split 24 0xb063b3a2a062a6323261a031ba7061302130a13260323261a03161302130ba73b063b362a062a632a132603232612130 3 10 (-111497408321091) box5148_9_gram12 box5148_9_gram13
private theorem box5148_9_gram11_checked : box5148_9_gram11.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box5148_9_gram11_run box5148_9_gram11_left_eq box5148_9_gram11_right_eq box5148_9_gram12_checked box5148_9_gram13_checked

private def box5148_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram10_right.bind (run row5148Orientation.signs 8 0x4031432142302130321042a8826321304210321065a2a13240314321723021304210321042a8826321303210a1622130))).map Grid.toRows)
private def box5148_9_gram14_run0 : Option (Grid 12) := box5148_9_gram14_run0Rows.map Grid.ofRows
private theorem box5148_9_gram14_run0_eq : (box5148_9_gram10_right.bind (run row5148Orientation.signs 8 0x4031432142302130321042a8826321304210321065a2a13240314321723021304210321042a8826321303210a1622130)) = box5148_9_gram14_run0 := by decide +kernel

private def box5148_9_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram14_run0.bind (run row5148Orientation.signs 8 0x4031432142302130321042a8826321304210321065a2a1324031432172302130))).map Grid.toRows)
private def box5148_9_gram14_run8 : Option (Grid 12) := box5148_9_gram14_run8Rows.map Grid.ofRows
private theorem box5148_9_gram14_run8_eq : (box5148_9_gram14_run0.bind (run row5148Orientation.signs 8 0x4031432142302130321042a8826321304210321065a2a1324031432172302130)) = box5148_9_gram14_run8 := by decide +kernel

private def box5148_9_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram14_run8.bind (run row5148Orientation.signs 8 0x4031432142302130321042a882632130))).map Grid.toRows)
private def box5148_9_gram14_run16 : Option (Grid 12) := box5148_9_gram14_run16Rows.map Grid.ofRows
private theorem box5148_9_gram14_run16_eq : (box5148_9_gram14_run8.bind (run row5148Orientation.signs 8 0x4031432142302130321042a882632130)) = box5148_9_gram14_run16 := by decide +kernel

private theorem box5148_9_gram14_run : box5148_9_gram10_right.bind (run row5148Orientation.signs 24 0x4031432142302130321042a8826321304210321065a2a13240314321723021304210321042a8826321303210a1622130) = box5148_9_gram14_run16 :=
  run_from_eq row5148Orientation.signs 8 16 0x4031432142302130321042a8826321304210321065a2a13240314321723021304210321042a8826321303210a1622130 box5148_9_gram14_run0_eq (run_from_eq row5148Orientation.signs 8 8 0x4031432142302130321042a8826321304210321065a2a1324031432172302130 box5148_9_gram14_run8_eq (box5148_9_gram14_run16_eq))

private def box5148_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram14_run16 0 0 3 10 (-111497408321091) false).map Grid.toRows)
private def box5148_9_gram14_left : Option (Grid 12) := box5148_9_gram14_leftRows.map Grid.ofRows
private theorem box5148_9_gram14_left_eq : splitChild? row5148Orientation.signs box5148_9_gram14_run16 0 0 3 10 (-111497408321091) false = box5148_9_gram14_left := by decide +kernel

private def box5148_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram14_run16 0 0 3 10 (-111497408321091) true).map Grid.toRows)
private def box5148_9_gram14_right : Option (Grid 12) := box5148_9_gram14_rightRows.map Grid.ofRows
private theorem box5148_9_gram14_right_eq : splitChild? row5148Orientation.signs box5148_9_gram14_run16 0 0 3 10 (-111497408321091) true = box5148_9_gram14_right := by decide +kernel

private def box5148_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram14_left.bind (run row5148Orientation.signs 8 0x312032a7a38772a575a487a374a354a372a3a483a2838243724353625342a432a231652143214230a38787a37483428382435142a132403143214230512042a883a7a38787a3a483403143214230))).map Grid.toRows)
private def box5148_9_gram15_run0 : Option (Grid 12) := box5148_9_gram15_run0Rows.map Grid.ofRows
private theorem box5148_9_gram15_run0_eq : (box5148_9_gram14_left.bind (run row5148Orientation.signs 8 0x312032a7a38772a575a487a374a354a372a3a483a2838243724353625342a432a231652143214230a38787a37483428382435142a132403143214230512042a883a7a38787a3a483403143214230)) = box5148_9_gram15_run0 := by decide +kernel

private def box5148_9_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram15_run0.bind (run row5148Orientation.signs 8 0x312032a7a38772a575a487a374a354a372a3a483a2838243724353625342a432a231652143214230a38787a37483428382435142a1324031432142305120))).map Grid.toRows)
private def box5148_9_gram15_run8 : Option (Grid 12) := box5148_9_gram15_run8Rows.map Grid.ofRows
private theorem box5148_9_gram15_run8_eq : (box5148_9_gram15_run0.bind (run row5148Orientation.signs 8 0x312032a7a38772a575a487a374a354a372a3a483a2838243724353625342a432a231652143214230a38787a37483428382435142a1324031432142305120)) = box5148_9_gram15_run8 := by decide +kernel

private def box5148_9_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram15_run8.bind (run row5148Orientation.signs 8 0x312032a7a38772a575a487a374a354a372a3a483a2838243724353625342a432a231652143214230a38787a37483))).map Grid.toRows)
private def box5148_9_gram15_run16 : Option (Grid 12) := box5148_9_gram15_run16Rows.map Grid.ofRows
private theorem box5148_9_gram15_run16_eq : (box5148_9_gram15_run8.bind (run row5148Orientation.signs 8 0x312032a7a38772a575a487a374a354a372a3a483a2838243724353625342a432a231652143214230a38787a37483)) = box5148_9_gram15_run16 := by decide +kernel

private def box5148_9_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram15_run16.bind (run row5148Orientation.signs 8 0x312032a7a38772a575a487a374a354a372a3a483a2838243724353625342))).map Grid.toRows)
private def box5148_9_gram15_run24 : Option (Grid 12) := box5148_9_gram15_run24Rows.map Grid.ofRows
private theorem box5148_9_gram15_run24_eq : (box5148_9_gram15_run16.bind (run row5148Orientation.signs 8 0x312032a7a38772a575a487a374a354a372a3a483a2838243724353625342)) = box5148_9_gram15_run24 := by decide +kernel

private def box5148_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram15_run24.bind (run row5148Orientation.signs 7 0x312032a7a38772a575a487a374a3))).map Grid.toRows)
private def box5148_9_gram15_run32 : Option (Grid 12) := box5148_9_gram15_run32Rows.map Grid.ofRows
private theorem box5148_9_gram15_run32_eq : (box5148_9_gram15_run24.bind (run row5148Orientation.signs 7 0x312032a7a38772a575a487a374a3)) = box5148_9_gram15_run32 := by decide +kernel

private theorem box5148_9_gram15_run : box5148_9_gram14_left.bind (run row5148Orientation.signs 39 0x312032a7a38772a575a487a374a354a372a3a483a2838243724353625342a432a231652143214230a38787a37483428382435142a132403143214230512042a883a7a38787a3a483403143214230) = box5148_9_gram15_run32 :=
  run_from_eq row5148Orientation.signs 8 31 0x312032a7a38772a575a487a374a354a372a3a483a2838243724353625342a432a231652143214230a38787a37483428382435142a132403143214230512042a883a7a38787a3a483403143214230 box5148_9_gram15_run0_eq (run_from_eq row5148Orientation.signs 8 23 0x312032a7a38772a575a487a374a354a372a3a483a2838243724353625342a432a231652143214230a38787a37483428382435142a1324031432142305120 box5148_9_gram15_run8_eq (run_from_eq row5148Orientation.signs 8 15 0x312032a7a38772a575a487a374a354a372a3a483a2838243724353625342a432a231652143214230a38787a37483 box5148_9_gram15_run16_eq (run_from_eq row5148Orientation.signs 8 7 0x312032a7a38772a575a487a374a354a372a3a483a2838243724353625342 box5148_9_gram15_run24_eq (box5148_9_gram15_run32_eq))))

def box5148_9_gram15 : Tree 12 := .close 39 0x312032a7a38772a575a487a374a354a372a3a483a2838243724353625342a432a231652143214230a38787a37483428382435142a132403143214230512042a883a7a38787a3a483403143214230
private theorem box5148_9_gram15_checked : box5148_9_gram15.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box5148_9_gram15_run (by decide +kernel)

private def box5148_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram14_right.bind (run row5148Orientation.signs 8 0x324142a3a4834321423042a8a4838243a431a23140314321423042a8a483a132a431403143214230))).map Grid.toRows)
private def box5148_9_gram16_run0 : Option (Grid 12) := box5148_9_gram16_run0Rows.map Grid.ofRows
private theorem box5148_9_gram16_run0_eq : (box5148_9_gram14_right.bind (run row5148Orientation.signs 8 0x324142a3a4834321423042a8a4838243a431a23140314321423042a8a483a132a431403143214230)) = box5148_9_gram16_run0 := by decide +kernel

private def box5148_9_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram16_run0.bind (run row5148Orientation.signs 8 0x324142a3a4834321423042a8a4838243a431a23140314321))).map Grid.toRows)
private def box5148_9_gram16_run8 : Option (Grid 12) := box5148_9_gram16_run8Rows.map Grid.ofRows
private theorem box5148_9_gram16_run8_eq : (box5148_9_gram16_run0.bind (run row5148Orientation.signs 8 0x324142a3a4834321423042a8a4838243a431a23140314321)) = box5148_9_gram16_run8 := by decide +kernel

private def box5148_9_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram16_run8.bind (run row5148Orientation.signs 4 0x324142a3a4834321))).map Grid.toRows)
private def box5148_9_gram16_run16 : Option (Grid 12) := box5148_9_gram16_run16Rows.map Grid.ofRows
private theorem box5148_9_gram16_run16_eq : (box5148_9_gram16_run8.bind (run row5148Orientation.signs 4 0x324142a3a4834321)) = box5148_9_gram16_run16 := by decide +kernel

private theorem box5148_9_gram16_run : box5148_9_gram14_right.bind (run row5148Orientation.signs 20 0x324142a3a4834321423042a8a4838243a431a23140314321423042a8a483a132a431403143214230) = box5148_9_gram16_run16 :=
  run_from_eq row5148Orientation.signs 8 12 0x324142a3a4834321423042a8a4838243a431a23140314321423042a8a483a132a431403143214230 box5148_9_gram16_run0_eq (run_from_eq row5148Orientation.signs 8 4 0x324142a3a4834321423042a8a4838243a431a23140314321 box5148_9_gram16_run8_eq (box5148_9_gram16_run16_eq))

def box5148_9_gram16 : Tree 12 := .close 20 0x324142a3a4834321423042a8a4838243a431a23140314321423042a8a483a132a431403143214230
private theorem box5148_9_gram16_checked : box5148_9_gram16.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box5148_9_gram16_run (by decide +kernel)

def box5148_9_gram14 : Tree 12 := .split 24 0x4031432142302130321042a8826321304210321065a2a13240314321723021304210321042a8826321303210a1622130 3 10 (-111497408321091) box5148_9_gram15 box5148_9_gram16
private theorem box5148_9_gram14_checked : box5148_9_gram14.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box5148_9_gram14_run box5148_9_gram14_left_eq box5148_9_gram14_right_eq box5148_9_gram15_checked box5148_9_gram16_checked

def box5148_9_gram10 : Tree 12 := .split 1 0xa162 2 3 (83508573159612) box5148_9_gram11 box5148_9_gram14
private theorem box5148_9_gram10_checked : box5148_9_gram10.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box5148_9_gram10_run box5148_9_gram10_left_eq box5148_9_gram10_right_eq box5148_9_gram11_checked box5148_9_gram14_checked

private def box5148_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram9_right.bind (run row5148Orientation.signs 1 0xa652))).map Grid.toRows)
private def box5148_9_gram17_run0 : Option (Grid 12) := box5148_9_gram17_run0Rows.map Grid.ofRows
private theorem box5148_9_gram17_run0_eq : (box5148_9_gram9_right.bind (run row5148Orientation.signs 1 0xa652)) = box5148_9_gram17_run0 := by decide +kernel

private theorem box5148_9_gram17_run : box5148_9_gram9_right.bind (run row5148Orientation.signs 1 0xa652) = box5148_9_gram17_run0 :=
  box5148_9_gram17_run0_eq

private def box5148_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram17_run0 0 0 2 3 (83508573159612) false).map Grid.toRows)
private def box5148_9_gram17_left : Option (Grid 12) := box5148_9_gram17_leftRows.map Grid.ofRows
private theorem box5148_9_gram17_left_eq : splitChild? row5148Orientation.signs box5148_9_gram17_run0 0 0 2 3 (83508573159612) false = box5148_9_gram17_left := by decide +kernel

private def box5148_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram17_run0 0 0 2 3 (83508573159612) true).map Grid.toRows)
private def box5148_9_gram17_right : Option (Grid 12) := box5148_9_gram17_rightRows.map Grid.ofRows
private theorem box5148_9_gram17_right_eq : splitChild? row5148Orientation.signs box5148_9_gram17_run0 0 0 2 3 (83508573159612) true = box5148_9_gram17_right := by decide +kernel

private def box5148_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram17_left.bind (run row5148Orientation.signs 8 0x60323261213080623261613021308263603232612130))).map Grid.toRows)
private def box5148_9_gram18_run0 : Option (Grid 12) := box5148_9_gram18_run0Rows.map Grid.ofRows
private theorem box5148_9_gram18_run0_eq : (box5148_9_gram17_left.bind (run row5148Orientation.signs 8 0x60323261213080623261613021308263603232612130)) = box5148_9_gram18_run0 := by decide +kernel

private def box5148_9_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram18_run0.bind (run row5148Orientation.signs 3 0x603232612130))).map Grid.toRows)
private def box5148_9_gram18_run8 : Option (Grid 12) := box5148_9_gram18_run8Rows.map Grid.ofRows
private theorem box5148_9_gram18_run8_eq : (box5148_9_gram18_run0.bind (run row5148Orientation.signs 3 0x603232612130)) = box5148_9_gram18_run8 := by decide +kernel

private theorem box5148_9_gram18_run : box5148_9_gram17_left.bind (run row5148Orientation.signs 11 0x60323261213080623261613021308263603232612130) = box5148_9_gram18_run8 :=
  run_from_eq row5148Orientation.signs 8 3 0x60323261213080623261613021308263603232612130 box5148_9_gram18_run0_eq (box5148_9_gram18_run8_eq)

private def box5148_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram18_run8 0 0 3 10 (-111497408321091) false).map Grid.toRows)
private def box5148_9_gram18_left : Option (Grid 12) := box5148_9_gram18_leftRows.map Grid.ofRows
private theorem box5148_9_gram18_left_eq : splitChild? row5148Orientation.signs box5148_9_gram18_run8 0 0 3 10 (-111497408321091) false = box5148_9_gram18_left := by decide +kernel

private def box5148_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram18_run8 0 0 3 10 (-111497408321091) true).map Grid.toRows)
private def box5148_9_gram18_right : Option (Grid 12) := box5148_9_gram18_rightRows.map Grid.ofRows
private theorem box5148_9_gram18_right_eq : splitChild? row5148Orientation.signs box5148_9_gram18_run8 0 0 3 10 (-111497408321091) true = box5148_9_gram18_right := by decide +kernel

private def box5148_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram18_left.bind (run row5148Orientation.signs 8 0x853053a775835083804350628532403143214230421053a7a3874283408365a25362403143217580a683428385a280625062432142a887a3826383a7a48365a2a632))).map Grid.toRows)
private def box5148_9_gram19_run0 : Option (Grid 12) := box5148_9_gram19_run0Rows.map Grid.ofRows
private theorem box5148_9_gram19_run0_eq : (box5148_9_gram18_left.bind (run row5148Orientation.signs 8 0x853053a775835083804350628532403143214230421053a7a3874283408365a25362403143217580a683428385a280625062432142a887a3826383a7a48365a2a632)) = box5148_9_gram19_run0 := by decide +kernel

private def box5148_9_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram19_run0.bind (run row5148Orientation.signs 8 0x853053a775835083804350628532403143214230421053a7a3874283408365a25362403143217580a683428385a280625062))).map Grid.toRows)
private def box5148_9_gram19_run8 : Option (Grid 12) := box5148_9_gram19_run8Rows.map Grid.ofRows
private theorem box5148_9_gram19_run8_eq : (box5148_9_gram19_run0.bind (run row5148Orientation.signs 8 0x853053a775835083804350628532403143214230421053a7a3874283408365a25362403143217580a683428385a280625062)) = box5148_9_gram19_run8 := by decide +kernel

private def box5148_9_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram19_run8.bind (run row5148Orientation.signs 8 0x853053a775835083804350628532403143214230421053a7a3874283408365a25362))).map Grid.toRows)
private def box5148_9_gram19_run16 : Option (Grid 12) := box5148_9_gram19_run16Rows.map Grid.ofRows
private theorem box5148_9_gram19_run16_eq : (box5148_9_gram19_run8.bind (run row5148Orientation.signs 8 0x853053a775835083804350628532403143214230421053a7a3874283408365a25362)) = box5148_9_gram19_run16 := by decide +kernel

private def box5148_9_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram19_run16.bind (run row5148Orientation.signs 8 0x853053a77583508380435062853240314321))).map Grid.toRows)
private def box5148_9_gram19_run24 : Option (Grid 12) := box5148_9_gram19_run24Rows.map Grid.ofRows
private theorem box5148_9_gram19_run24_eq : (box5148_9_gram19_run16.bind (run row5148Orientation.signs 8 0x853053a77583508380435062853240314321)) = box5148_9_gram19_run24 := by decide +kernel

private def box5148_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram19_run24.bind (run row5148Orientation.signs 1 0x8530))).map Grid.toRows)
private def box5148_9_gram19_run32 : Option (Grid 12) := box5148_9_gram19_run32Rows.map Grid.ofRows
private theorem box5148_9_gram19_run32_eq : (box5148_9_gram19_run24.bind (run row5148Orientation.signs 1 0x8530)) = box5148_9_gram19_run32 := by decide +kernel

private theorem box5148_9_gram19_run : box5148_9_gram18_left.bind (run row5148Orientation.signs 33 0x853053a775835083804350628532403143214230421053a7a3874283408365a25362403143217580a683428385a280625062432142a887a3826383a7a48365a2a632) = box5148_9_gram19_run32 :=
  run_from_eq row5148Orientation.signs 8 25 0x853053a775835083804350628532403143214230421053a7a3874283408365a25362403143217580a683428385a280625062432142a887a3826383a7a48365a2a632 box5148_9_gram19_run0_eq (run_from_eq row5148Orientation.signs 8 17 0x853053a775835083804350628532403143214230421053a7a3874283408365a25362403143217580a683428385a280625062 box5148_9_gram19_run8_eq (run_from_eq row5148Orientation.signs 8 9 0x853053a775835083804350628532403143214230421053a7a3874283408365a25362 box5148_9_gram19_run16_eq (run_from_eq row5148Orientation.signs 8 1 0x853053a77583508380435062853240314321 box5148_9_gram19_run24_eq (box5148_9_gram19_run32_eq))))

def box5148_9_gram19 : Tree 12 := .close 33 0x853053a775835083804350628532403143214230421053a7a3874283408365a25362403143217580a683428385a280625062432142a887a3826383a7a48365a2a632
private theorem box5148_9_gram19_checked : box5148_9_gram19.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box5148_9_gram19_run (by decide +kernel)

private def box5148_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram18_right.bind (run row5148Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box5148_9_gram20_run0 : Option (Grid 12) := box5148_9_gram20_run0Rows.map Grid.ofRows
private theorem box5148_9_gram20_run0_eq : (box5148_9_gram18_right.bind (run row5148Orientation.signs 1 0x87a3)) = box5148_9_gram20_run0 := by decide +kernel

private theorem box5148_9_gram20_run : box5148_9_gram18_right.bind (run row5148Orientation.signs 1 0x87a3) = box5148_9_gram20_run0 :=
  box5148_9_gram20_run0_eq

private def box5148_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram20_run0 0 0 2 10 (184461637789600) false).map Grid.toRows)
private def box5148_9_gram20_left : Option (Grid 12) := box5148_9_gram20_leftRows.map Grid.ofRows
private theorem box5148_9_gram20_left_eq : splitChild? row5148Orientation.signs box5148_9_gram20_run0 0 0 2 10 (184461637789600) false = box5148_9_gram20_left := by decide +kernel

private def box5148_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram20_run0 0 0 2 10 (184461637789600) true).map Grid.toRows)
private def box5148_9_gram20_right : Option (Grid 12) := box5148_9_gram20_rightRows.map Grid.ofRows
private theorem box5148_9_gram20_right_eq : splitChild? row5148Orientation.signs box5148_9_gram20_run0 0 0 2 10 (184461637789600) true = box5148_9_gram20_right := by decide +kernel

private def box5148_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram20_left.bind (run row5148Orientation.signs 8 0xa53253a7758053a25362506285a265a2a632))).map Grid.toRows)
private def box5148_9_gram21_run0 : Option (Grid 12) := box5148_9_gram21_run0Rows.map Grid.ofRows
private theorem box5148_9_gram21_run0_eq : (box5148_9_gram20_left.bind (run row5148Orientation.signs 8 0xa53253a7758053a25362506285a265a2a632)) = box5148_9_gram21_run0 := by decide +kernel

private def box5148_9_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram21_run0.bind (run row5148Orientation.signs 1 0xa532))).map Grid.toRows)
private def box5148_9_gram21_run8 : Option (Grid 12) := box5148_9_gram21_run8Rows.map Grid.ofRows
private theorem box5148_9_gram21_run8_eq : (box5148_9_gram21_run0.bind (run row5148Orientation.signs 1 0xa532)) = box5148_9_gram21_run8 := by decide +kernel

private theorem box5148_9_gram21_run : box5148_9_gram20_left.bind (run row5148Orientation.signs 9 0xa53253a7758053a25362506285a265a2a632) = box5148_9_gram21_run8 :=
  run_from_eq row5148Orientation.signs 8 1 0xa53253a7758053a25362506285a265a2a632 box5148_9_gram21_run0_eq (box5148_9_gram21_run8_eq)

def box5148_9_gram21 : Tree 12 := .close 9 0xa53253a7758053a25362506285a265a2a632
private theorem box5148_9_gram21_checked : box5148_9_gram21.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box5148_9_gram21_run (by decide +kernel)

private def box5148_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram20_right.bind (run row5148Orientation.signs 8 0x532053a732a575a3758350635062a3526532532053a7758350635362653253a775805362506285a265a2a652a632))).map Grid.toRows)
private def box5148_9_gram22_run0 : Option (Grid 12) := box5148_9_gram22_run0Rows.map Grid.ofRows
private theorem box5148_9_gram22_run0_eq : (box5148_9_gram20_right.bind (run row5148Orientation.signs 8 0x532053a732a575a3758350635062a3526532532053a7758350635362653253a775805362506285a265a2a652a632)) = box5148_9_gram22_run0 := by decide +kernel

private def box5148_9_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram22_run0.bind (run row5148Orientation.signs 8 0x532053a732a575a3758350635062a3526532532053a77583506353626532))).map Grid.toRows)
private def box5148_9_gram22_run8 : Option (Grid 12) := box5148_9_gram22_run8Rows.map Grid.ofRows
private theorem box5148_9_gram22_run8_eq : (box5148_9_gram22_run0.bind (run row5148Orientation.signs 8 0x532053a732a575a3758350635062a3526532532053a77583506353626532)) = box5148_9_gram22_run8 := by decide +kernel

private def box5148_9_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram22_run8.bind (run row5148Orientation.signs 7 0x532053a732a575a3758350635062))).map Grid.toRows)
private def box5148_9_gram22_run16 : Option (Grid 12) := box5148_9_gram22_run16Rows.map Grid.ofRows
private theorem box5148_9_gram22_run16_eq : (box5148_9_gram22_run8.bind (run row5148Orientation.signs 7 0x532053a732a575a3758350635062)) = box5148_9_gram22_run16 := by decide +kernel

private theorem box5148_9_gram22_run : box5148_9_gram20_right.bind (run row5148Orientation.signs 23 0x532053a732a575a3758350635062a3526532532053a7758350635362653253a775805362506285a265a2a652a632) = box5148_9_gram22_run16 :=
  run_from_eq row5148Orientation.signs 8 15 0x532053a732a575a3758350635062a3526532532053a7758350635362653253a775805362506285a265a2a652a632 box5148_9_gram22_run0_eq (run_from_eq row5148Orientation.signs 8 7 0x532053a732a575a3758350635062a3526532532053a77583506353626532 box5148_9_gram22_run8_eq (box5148_9_gram22_run16_eq))

def box5148_9_gram22 : Tree 12 := .close 23 0x532053a732a575a3758350635062a3526532532053a7758350635362653253a775805362506285a265a2a652a632
private theorem box5148_9_gram22_checked : box5148_9_gram22.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box5148_9_gram22_run (by decide +kernel)

def box5148_9_gram20 : Tree 12 := .split 1 0x87a3 2 10 (184461637789600) box5148_9_gram21 box5148_9_gram22
private theorem box5148_9_gram20_checked : box5148_9_gram20.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram18_right = true :=
  Tree.checkToFrom_split_eq box5148_9_gram20_run box5148_9_gram20_left_eq box5148_9_gram20_right_eq box5148_9_gram21_checked box5148_9_gram22_checked

def box5148_9_gram18 : Tree 12 := .split 11 0x60323261213080623261613021308263603232612130 3 10 (-111497408321091) box5148_9_gram19 box5148_9_gram20
private theorem box5148_9_gram18_checked : box5148_9_gram18.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box5148_9_gram18_run box5148_9_gram18_left_eq box5148_9_gram18_right_eq box5148_9_gram19_checked box5148_9_gram20_checked

private def box5148_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram17_right.bind (run row5148Orientation.signs 8 0x61326032438121303210826321303210813221303210213032102130))).map Grid.toRows)
private def box5148_9_gram23_run0 : Option (Grid 12) := box5148_9_gram23_run0Rows.map Grid.ofRows
private theorem box5148_9_gram23_run0_eq : (box5148_9_gram17_right.bind (run row5148Orientation.signs 8 0x61326032438121303210826321303210813221303210213032102130)) = box5148_9_gram23_run0 := by decide +kernel

private def box5148_9_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram23_run0.bind (run row5148Orientation.signs 6 0x613260324381213032108263))).map Grid.toRows)
private def box5148_9_gram23_run8 : Option (Grid 12) := box5148_9_gram23_run8Rows.map Grid.ofRows
private theorem box5148_9_gram23_run8_eq : (box5148_9_gram23_run0.bind (run row5148Orientation.signs 6 0x613260324381213032108263)) = box5148_9_gram23_run8 := by decide +kernel

private theorem box5148_9_gram23_run : box5148_9_gram17_right.bind (run row5148Orientation.signs 14 0x61326032438121303210826321303210813221303210213032102130) = box5148_9_gram23_run8 :=
  run_from_eq row5148Orientation.signs 8 6 0x61326032438121303210826321303210813221303210213032102130 box5148_9_gram23_run0_eq (box5148_9_gram23_run8_eq)

private def box5148_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram23_run8 0 0 3 10 (-111497408321091) false).map Grid.toRows)
private def box5148_9_gram23_left : Option (Grid 12) := box5148_9_gram23_leftRows.map Grid.ofRows
private theorem box5148_9_gram23_left_eq : splitChild? row5148Orientation.signs box5148_9_gram23_run8 0 0 3 10 (-111497408321091) false = box5148_9_gram23_left := by decide +kernel

private def box5148_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram23_run8 0 0 3 10 (-111497408321091) true).map Grid.toRows)
private def box5148_9_gram23_right : Option (Grid 12) := box5148_9_gram23_rightRows.map Grid.ofRows
private theorem box5148_9_gram23_right_eq : splitChild? row5148Orientation.signs box5148_9_gram23_run8 0 0 3 10 (-111497408321091) true = box5148_9_gram23_right := by decide +kernel

private def box5148_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram23_left.bind (run row5148Orientation.signs 8 0x85323241853053a750a775834283a08370838243804385a253628062506240316521432153a7a38787a342838243514243217580423042a8a387807487a3a483748385a2a0628062403143214230512042a8a38787a38263506240314321421042a883a7a38787a382a3a48365a2a6324031))).map Grid.toRows)
private def box5148_9_gram24_run0 : Option (Grid 12) := box5148_9_gram24_run0Rows.map Grid.ofRows
private theorem box5148_9_gram24_run0_eq : (box5148_9_gram23_left.bind (run row5148Orientation.signs 8 0x85323241853053a750a775834283a08370838243804385a253628062506240316521432153a7a38787a342838243514243217580423042a8a387807487a3a483748385a2a0628062403143214230512042a8a38787a38263506240314321421042a883a7a38787a382a3a48365a2a6324031)) = box5148_9_gram24_run0 := by decide +kernel

private def box5148_9_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram24_run0.bind (run row5148Orientation.signs 8 0x85323241853053a750a775834283a08370838243804385a253628062506240316521432153a7a38787a342838243514243217580423042a8a387807487a3a483748385a2a0628062403143214230512042a8a38787a38263506240314321421042a8))).map Grid.toRows)
private def box5148_9_gram24_run8 : Option (Grid 12) := box5148_9_gram24_run8Rows.map Grid.ofRows
private theorem box5148_9_gram24_run8_eq : (box5148_9_gram24_run0.bind (run row5148Orientation.signs 8 0x85323241853053a750a775834283a08370838243804385a253628062506240316521432153a7a38787a342838243514243217580423042a8a387807487a3a483748385a2a0628062403143214230512042a8a38787a38263506240314321421042a8)) = box5148_9_gram24_run8 := by decide +kernel

private def box5148_9_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram24_run8.bind (run row5148Orientation.signs 8 0x85323241853053a750a775834283a08370838243804385a253628062506240316521432153a7a38787a342838243514243217580423042a8a387807487a3a483748385a2a0628062403143214230512042a8))).map Grid.toRows)
private def box5148_9_gram24_run16 : Option (Grid 12) := box5148_9_gram24_run16Rows.map Grid.ofRows
private theorem box5148_9_gram24_run16_eq : (box5148_9_gram24_run8.bind (run row5148Orientation.signs 8 0x85323241853053a750a775834283a08370838243804385a253628062506240316521432153a7a38787a342838243514243217580423042a8a387807487a3a483748385a2a0628062403143214230512042a8)) = box5148_9_gram24_run16 := by decide +kernel

private def box5148_9_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram24_run16.bind (run row5148Orientation.signs 8 0x85323241853053a750a775834283a08370838243804385a253628062506240316521432153a7a38787a342838243514243217580423042a8a387807487a3a4837483))).map Grid.toRows)
private def box5148_9_gram24_run24 : Option (Grid 12) := box5148_9_gram24_run24Rows.map Grid.ofRows
private theorem box5148_9_gram24_run24_eq : (box5148_9_gram24_run16.bind (run row5148Orientation.signs 8 0x85323241853053a750a775834283a08370838243804385a253628062506240316521432153a7a38787a342838243514243217580423042a8a387807487a3a4837483)) = box5148_9_gram24_run24 := by decide +kernel

private def box5148_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram24_run24.bind (run row5148Orientation.signs 8 0x85323241853053a750a775834283a08370838243804385a253628062506240316521432153a7a38787a34283824351424321))).map Grid.toRows)
private def box5148_9_gram24_run32 : Option (Grid 12) := box5148_9_gram24_run32Rows.map Grid.ofRows
private theorem box5148_9_gram24_run32_eq : (box5148_9_gram24_run24.bind (run row5148Orientation.signs 8 0x85323241853053a750a775834283a08370838243804385a253628062506240316521432153a7a38787a34283824351424321)) = box5148_9_gram24_run32 := by decide +kernel

private def box5148_9_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram24_run32.bind (run row5148Orientation.signs 8 0x85323241853053a750a775834283a08370838243804385a253628062506240316521))).map Grid.toRows)
private def box5148_9_gram24_run40 : Option (Grid 12) := box5148_9_gram24_run40Rows.map Grid.ofRows
private theorem box5148_9_gram24_run40_eq : (box5148_9_gram24_run32.bind (run row5148Orientation.signs 8 0x85323241853053a750a775834283a08370838243804385a253628062506240316521)) = box5148_9_gram24_run40 := by decide +kernel

private def box5148_9_gram24_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram24_run40.bind (run row5148Orientation.signs 8 0x85323241853053a750a775834283a0837083))).map Grid.toRows)
private def box5148_9_gram24_run48 : Option (Grid 12) := box5148_9_gram24_run48Rows.map Grid.ofRows
private theorem box5148_9_gram24_run48_eq : (box5148_9_gram24_run40.bind (run row5148Orientation.signs 8 0x85323241853053a750a775834283a0837083)) = box5148_9_gram24_run48 := by decide +kernel

private def box5148_9_gram24_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram24_run48.bind (run row5148Orientation.signs 1 0x8532))).map Grid.toRows)
private def box5148_9_gram24_run56 : Option (Grid 12) := box5148_9_gram24_run56Rows.map Grid.ofRows
private theorem box5148_9_gram24_run56_eq : (box5148_9_gram24_run48.bind (run row5148Orientation.signs 1 0x8532)) = box5148_9_gram24_run56 := by decide +kernel

private theorem box5148_9_gram24_run : box5148_9_gram23_left.bind (run row5148Orientation.signs 57 0x85323241853053a750a775834283a08370838243804385a253628062506240316521432153a7a38787a342838243514243217580423042a8a387807487a3a483748385a2a0628062403143214230512042a8a38787a38263506240314321421042a883a7a38787a382a3a48365a2a6324031) = box5148_9_gram24_run56 :=
  run_from_eq row5148Orientation.signs 8 49 0x85323241853053a750a775834283a08370838243804385a253628062506240316521432153a7a38787a342838243514243217580423042a8a387807487a3a483748385a2a0628062403143214230512042a8a38787a38263506240314321421042a883a7a38787a382a3a48365a2a6324031 box5148_9_gram24_run0_eq (run_from_eq row5148Orientation.signs 8 41 0x85323241853053a750a775834283a08370838243804385a253628062506240316521432153a7a38787a342838243514243217580423042a8a387807487a3a483748385a2a0628062403143214230512042a8a38787a38263506240314321421042a8 box5148_9_gram24_run8_eq (run_from_eq row5148Orientation.signs 8 33 0x85323241853053a750a775834283a08370838243804385a253628062506240316521432153a7a38787a342838243514243217580423042a8a387807487a3a483748385a2a0628062403143214230512042a8 box5148_9_gram24_run16_eq (run_from_eq row5148Orientation.signs 8 25 0x85323241853053a750a775834283a08370838243804385a253628062506240316521432153a7a38787a342838243514243217580423042a8a387807487a3a4837483 box5148_9_gram24_run24_eq (run_from_eq row5148Orientation.signs 8 17 0x85323241853053a750a775834283a08370838243804385a253628062506240316521432153a7a38787a34283824351424321 box5148_9_gram24_run32_eq (run_from_eq row5148Orientation.signs 8 9 0x85323241853053a750a775834283a08370838243804385a253628062506240316521 box5148_9_gram24_run40_eq (run_from_eq row5148Orientation.signs 8 1 0x85323241853053a750a775834283a0837083 box5148_9_gram24_run48_eq (box5148_9_gram24_run56_eq)))))))

def box5148_9_gram24 : Tree 12 := .close 57 0x85323241853053a750a775834283a08370838243804385a253628062506240316521432153a7a38787a342838243514243217580423042a8a387807487a3a483748385a2a0628062403143214230512042a8a38787a38263506240314321421042a883a7a38787a382a3a48365a2a6324031
private theorem box5148_9_gram24_checked : box5148_9_gram24.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box5148_9_gram24_run (by decide +kernel)

private def box5148_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram23_right.bind (run row5148Orientation.signs 3 0x421087a34031))).map Grid.toRows)
private def box5148_9_gram25_run0 : Option (Grid 12) := box5148_9_gram25_run0Rows.map Grid.ofRows
private theorem box5148_9_gram25_run0_eq : (box5148_9_gram23_right.bind (run row5148Orientation.signs 3 0x421087a34031)) = box5148_9_gram25_run0 := by decide +kernel

private theorem box5148_9_gram25_run : box5148_9_gram23_right.bind (run row5148Orientation.signs 3 0x421087a34031) = box5148_9_gram25_run0 :=
  box5148_9_gram25_run0_eq

private def box5148_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram25_run0 0 0 2 10 (184461637789600) false).map Grid.toRows)
private def box5148_9_gram25_left : Option (Grid 12) := box5148_9_gram25_leftRows.map Grid.ofRows
private theorem box5148_9_gram25_left_eq : splitChild? row5148Orientation.signs box5148_9_gram25_run0 0 0 2 10 (184461637789600) false = box5148_9_gram25_left := by decide +kernel

private def box5148_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram25_run0 0 0 2 10 (184461637789600) true).map Grid.toRows)
private def box5148_9_gram25_right : Option (Grid 12) := box5148_9_gram25_rightRows.map Grid.ofRows
private theorem box5148_9_gram25_right_eq : splitChild? row5148Orientation.signs box5148_9_gram25_run0 0 0 2 10 (184461637789600) true = box5148_9_gram25_right := by decide +kernel

private def box5148_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram25_left.bind (run row5148Orientation.signs 8 0x105353a25062a35265325132503253a750a77543a04354a253a253625342a4326521432175404230512074a842a874a3a4837483824354a250625142a43240314321423042a8a483824340314321423042a8a483a431403143214230a1324031432142a865a2a162a062))).map Grid.toRows)
private def box5148_9_gram26_run0 : Option (Grid 12) := box5148_9_gram26_run0Rows.map Grid.ofRows
private theorem box5148_9_gram26_run0_eq : (box5148_9_gram25_left.bind (run row5148Orientation.signs 8 0x105353a25062a35265325132503253a750a77543a04354a253a253625342a4326521432175404230512074a842a874a3a4837483824354a250625142a43240314321423042a8a483824340314321423042a8a483a431403143214230a1324031432142a865a2a162a062)) = box5148_9_gram26_run0 := by decide +kernel

private def box5148_9_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram26_run0.bind (run row5148Orientation.signs 8 0x105353a25062a35265325132503253a750a77543a04354a253a253625342a4326521432175404230512074a842a874a3a4837483824354a250625142a43240314321423042a8a483824340314321423042a8a483a43140314321))).map Grid.toRows)
private def box5148_9_gram26_run8 : Option (Grid 12) := box5148_9_gram26_run8Rows.map Grid.ofRows
private theorem box5148_9_gram26_run8_eq : (box5148_9_gram26_run0.bind (run row5148Orientation.signs 8 0x105353a25062a35265325132503253a750a77543a04354a253a253625342a4326521432175404230512074a842a874a3a4837483824354a250625142a43240314321423042a8a483824340314321423042a8a483a43140314321)) = box5148_9_gram26_run8 := by decide +kernel

private def box5148_9_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram26_run8.bind (run row5148Orientation.signs 8 0x105353a25062a35265325132503253a750a77543a04354a253a253625342a4326521432175404230512074a842a874a3a4837483824354a250625142a43240314321423042a8a4838243))).map Grid.toRows)
private def box5148_9_gram26_run16 : Option (Grid 12) := box5148_9_gram26_run16Rows.map Grid.ofRows
private theorem box5148_9_gram26_run16_eq : (box5148_9_gram26_run8.bind (run row5148Orientation.signs 8 0x105353a25062a35265325132503253a750a77543a04354a253a253625342a4326521432175404230512074a842a874a3a4837483824354a250625142a43240314321423042a8a4838243)) = box5148_9_gram26_run16 := by decide +kernel

private def box5148_9_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram26_run16.bind (run row5148Orientation.signs 8 0x105353a25062a35265325132503253a750a77543a04354a253a253625342a4326521432175404230512074a842a874a3a4837483824354a25062))).map Grid.toRows)
private def box5148_9_gram26_run24 : Option (Grid 12) := box5148_9_gram26_run24Rows.map Grid.ofRows
private theorem box5148_9_gram26_run24_eq : (box5148_9_gram26_run16.bind (run row5148Orientation.signs 8 0x105353a25062a35265325132503253a750a77543a04354a253a253625342a4326521432175404230512074a842a874a3a4837483824354a25062)) = box5148_9_gram26_run24 := by decide +kernel

private def box5148_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram26_run24.bind (run row5148Orientation.signs 8 0x105353a25062a35265325132503253a750a77543a04354a253a253625342a43265214321754042305120))).map Grid.toRows)
private def box5148_9_gram26_run32 : Option (Grid 12) := box5148_9_gram26_run32Rows.map Grid.ofRows
private theorem box5148_9_gram26_run32_eq : (box5148_9_gram26_run24.bind (run row5148Orientation.signs 8 0x105353a25062a35265325132503253a750a77543a04354a253a253625342a43265214321754042305120)) = box5148_9_gram26_run32 := by decide +kernel

private def box5148_9_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram26_run32.bind (run row5148Orientation.signs 8 0x105353a25062a35265325132503253a750a77543a04354a253a2))).map Grid.toRows)
private def box5148_9_gram26_run40 : Option (Grid 12) := box5148_9_gram26_run40Rows.map Grid.ofRows
private theorem box5148_9_gram26_run40_eq : (box5148_9_gram26_run32.bind (run row5148Orientation.signs 8 0x105353a25062a35265325132503253a750a77543a04354a253a2)) = box5148_9_gram26_run40 := by decide +kernel

private def box5148_9_gram26_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram26_run40.bind (run row5148Orientation.signs 5 0x105353a25062a3526532))).map Grid.toRows)
private def box5148_9_gram26_run48 : Option (Grid 12) := box5148_9_gram26_run48Rows.map Grid.ofRows
private theorem box5148_9_gram26_run48_eq : (box5148_9_gram26_run40.bind (run row5148Orientation.signs 5 0x105353a25062a3526532)) = box5148_9_gram26_run48 := by decide +kernel

private theorem box5148_9_gram26_run : box5148_9_gram25_left.bind (run row5148Orientation.signs 53 0x105353a25062a35265325132503253a750a77543a04354a253a253625342a4326521432175404230512074a842a874a3a4837483824354a250625142a43240314321423042a8a483824340314321423042a8a483a431403143214230a1324031432142a865a2a162a062) = box5148_9_gram26_run48 :=
  run_from_eq row5148Orientation.signs 8 45 0x105353a25062a35265325132503253a750a77543a04354a253a253625342a4326521432175404230512074a842a874a3a4837483824354a250625142a43240314321423042a8a483824340314321423042a8a483a431403143214230a1324031432142a865a2a162a062 box5148_9_gram26_run0_eq (run_from_eq row5148Orientation.signs 8 37 0x105353a25062a35265325132503253a750a77543a04354a253a253625342a4326521432175404230512074a842a874a3a4837483824354a250625142a43240314321423042a8a483824340314321423042a8a483a43140314321 box5148_9_gram26_run8_eq (run_from_eq row5148Orientation.signs 8 29 0x105353a25062a35265325132503253a750a77543a04354a253a253625342a4326521432175404230512074a842a874a3a4837483824354a250625142a43240314321423042a8a4838243 box5148_9_gram26_run16_eq (run_from_eq row5148Orientation.signs 8 21 0x105353a25062a35265325132503253a750a77543a04354a253a253625342a4326521432175404230512074a842a874a3a4837483824354a25062 box5148_9_gram26_run24_eq (run_from_eq row5148Orientation.signs 8 13 0x105353a25062a35265325132503253a750a77543a04354a253a253625342a43265214321754042305120 box5148_9_gram26_run32_eq (run_from_eq row5148Orientation.signs 8 5 0x105353a25062a35265325132503253a750a77543a04354a253a2 box5148_9_gram26_run40_eq (box5148_9_gram26_run48_eq))))))

def box5148_9_gram26 : Tree 12 := .close 53 0x105353a25062a35265325132503253a750a77543a04354a253a253625342a4326521432175404230512074a842a874a3a4837483824354a250625142a43240314321423042a8a483824340314321423042a8a483a431403143214230a1324031432142a865a2a162a062
private theorem box5148_9_gram26_checked : box5148_9_gram26.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box5148_9_gram26_run (by decide +kernel)

private def box5148_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram25_right.bind (run row5148Orientation.signs 8 0x53a75063506265327580532053a75063506265327580532050635062653253a7758085a253628062506282a365a2a652a632))).map Grid.toRows)
private def box5148_9_gram27_run0 : Option (Grid 12) := box5148_9_gram27_run0Rows.map Grid.ofRows
private theorem box5148_9_gram27_run0_eq : (box5148_9_gram25_right.bind (run row5148Orientation.signs 8 0x53a75063506265327580532053a75063506265327580532050635062653253a7758085a253628062506282a365a2a652a632)) = box5148_9_gram27_run0 := by decide +kernel

private def box5148_9_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram27_run0.bind (run row5148Orientation.signs 8 0x53a75063506265327580532053a75063506265327580532050635062653253a77580))).map Grid.toRows)
private def box5148_9_gram27_run8 : Option (Grid 12) := box5148_9_gram27_run8Rows.map Grid.ofRows
private theorem box5148_9_gram27_run8_eq : (box5148_9_gram27_run0.bind (run row5148Orientation.signs 8 0x53a75063506265327580532053a75063506265327580532050635062653253a77580)) = box5148_9_gram27_run8 := by decide +kernel

private def box5148_9_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram27_run8.bind (run row5148Orientation.signs 8 0x53a75063506265327580532053a750635062))).map Grid.toRows)
private def box5148_9_gram27_run16 : Option (Grid 12) := box5148_9_gram27_run16Rows.map Grid.ofRows
private theorem box5148_9_gram27_run16_eq : (box5148_9_gram27_run8.bind (run row5148Orientation.signs 8 0x53a75063506265327580532053a750635062)) = box5148_9_gram27_run16 := by decide +kernel

private def box5148_9_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram27_run16.bind (run row5148Orientation.signs 1 0x53a7))).map Grid.toRows)
private def box5148_9_gram27_run24 : Option (Grid 12) := box5148_9_gram27_run24Rows.map Grid.ofRows
private theorem box5148_9_gram27_run24_eq : (box5148_9_gram27_run16.bind (run row5148Orientation.signs 1 0x53a7)) = box5148_9_gram27_run24 := by decide +kernel

private theorem box5148_9_gram27_run : box5148_9_gram25_right.bind (run row5148Orientation.signs 25 0x53a75063506265327580532053a75063506265327580532050635062653253a7758085a253628062506282a365a2a652a632) = box5148_9_gram27_run24 :=
  run_from_eq row5148Orientation.signs 8 17 0x53a75063506265327580532053a75063506265327580532050635062653253a7758085a253628062506282a365a2a652a632 box5148_9_gram27_run0_eq (run_from_eq row5148Orientation.signs 8 9 0x53a75063506265327580532053a75063506265327580532050635062653253a77580 box5148_9_gram27_run8_eq (run_from_eq row5148Orientation.signs 8 1 0x53a75063506265327580532053a750635062 box5148_9_gram27_run16_eq (box5148_9_gram27_run24_eq)))

private def box5148_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram27_run24 0 0 3 10 (-97851727768929) false).map Grid.toRows)
private def box5148_9_gram27_left : Option (Grid 12) := box5148_9_gram27_leftRows.map Grid.ofRows
private theorem box5148_9_gram27_left_eq : splitChild? row5148Orientation.signs box5148_9_gram27_run24 0 0 3 10 (-97851727768929) false = box5148_9_gram27_left := by decide +kernel

private def box5148_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram27_run24 0 0 3 10 (-97851727768929) true).map Grid.toRows)
private def box5148_9_gram27_right : Option (Grid 12) := box5148_9_gram27_rightRows.map Grid.ofRows
private theorem box5148_9_gram27_right_eq : splitChild? row5148Orientation.signs box5148_9_gram27_run24 0 0 3 10 (-97851727768929) true = box5148_9_gram27_right := by decide +kernel

private def box5148_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram27_left.bind (run row5148Orientation.signs 8 0x615251325320512053a7758350636532532083a753a787a35063653275805320))).map Grid.toRows)
private def box5148_9_gram28_run0 : Option (Grid 12) := box5148_9_gram28_run0Rows.map Grid.ofRows
private theorem box5148_9_gram28_run0_eq : (box5148_9_gram27_left.bind (run row5148Orientation.signs 8 0x615251325320512053a7758350636532532083a753a787a35063653275805320)) = box5148_9_gram28_run0 := by decide +kernel

private def box5148_9_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram28_run0.bind (run row5148Orientation.signs 8 0x615251325320512053a7758350636532))).map Grid.toRows)
private def box5148_9_gram28_run8 : Option (Grid 12) := box5148_9_gram28_run8Rows.map Grid.ofRows
private theorem box5148_9_gram28_run8_eq : (box5148_9_gram28_run0.bind (run row5148Orientation.signs 8 0x615251325320512053a7758350636532)) = box5148_9_gram28_run8 := by decide +kernel

private theorem box5148_9_gram28_run : box5148_9_gram27_left.bind (run row5148Orientation.signs 16 0x615251325320512053a7758350636532532083a753a787a35063653275805320) = box5148_9_gram28_run8 :=
  run_from_eq row5148Orientation.signs 8 8 0x615251325320512053a7758350636532532083a753a787a35063653275805320 box5148_9_gram28_run0_eq (box5148_9_gram28_run8_eq)

def box5148_9_gram28 : Tree 12 := .close 16 0x615251325320512053a7758350636532532083a753a787a35063653275805320
private theorem box5148_9_gram28_checked : box5148_9_gram28.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box5148_9_gram28_run (by decide +kernel)

private def box5148_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram27_right.bind (run row5148Orientation.signs 8 0x3162615251325320512053a7758350636532532053a787a3))).map Grid.toRows)
private def box5148_9_gram29_run0 : Option (Grid 12) := box5148_9_gram29_run0Rows.map Grid.ofRows
private theorem box5148_9_gram29_run0_eq : (box5148_9_gram27_right.bind (run row5148Orientation.signs 8 0x3162615251325320512053a7758350636532532053a787a3)) = box5148_9_gram29_run0 := by decide +kernel

private def box5148_9_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram29_run0.bind (run row5148Orientation.signs 4 0x3162615251325320))).map Grid.toRows)
private def box5148_9_gram29_run8 : Option (Grid 12) := box5148_9_gram29_run8Rows.map Grid.ofRows
private theorem box5148_9_gram29_run8_eq : (box5148_9_gram29_run0.bind (run row5148Orientation.signs 4 0x3162615251325320)) = box5148_9_gram29_run8 := by decide +kernel

private theorem box5148_9_gram29_run : box5148_9_gram27_right.bind (run row5148Orientation.signs 12 0x3162615251325320512053a7758350636532532053a787a3) = box5148_9_gram29_run8 :=
  run_from_eq row5148Orientation.signs 8 4 0x3162615251325320512053a7758350636532532053a787a3 box5148_9_gram29_run0_eq (box5148_9_gram29_run8_eq)

def box5148_9_gram29 : Tree 12 := .close 12 0x3162615251325320512053a7758350636532532053a787a3
private theorem box5148_9_gram29_checked : box5148_9_gram29.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box5148_9_gram29_run (by decide +kernel)

def box5148_9_gram27 : Tree 12 := .split 25 0x53a75063506265327580532053a75063506265327580532050635062653253a7758085a253628062506282a365a2a652a632 3 10 (-97851727768929) box5148_9_gram28 box5148_9_gram29
private theorem box5148_9_gram27_checked : box5148_9_gram27.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram25_right = true :=
  Tree.checkToFrom_split_eq box5148_9_gram27_run box5148_9_gram27_left_eq box5148_9_gram27_right_eq box5148_9_gram28_checked box5148_9_gram29_checked

def box5148_9_gram25 : Tree 12 := .split 3 0x421087a34031 2 10 (184461637789600) box5148_9_gram26 box5148_9_gram27
private theorem box5148_9_gram25_checked : box5148_9_gram25.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box5148_9_gram25_run box5148_9_gram25_left_eq box5148_9_gram25_right_eq box5148_9_gram26_checked box5148_9_gram27_checked

def box5148_9_gram23 : Tree 12 := .split 14 0x61326032438121303210826321303210813221303210213032102130 3 10 (-111497408321091) box5148_9_gram24 box5148_9_gram25
private theorem box5148_9_gram23_checked : box5148_9_gram23.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box5148_9_gram23_run box5148_9_gram23_left_eq box5148_9_gram23_right_eq box5148_9_gram24_checked box5148_9_gram25_checked

def box5148_9_gram17 : Tree 12 := .split 1 0xa652 2 3 (83508573159612) box5148_9_gram18 box5148_9_gram23
private theorem box5148_9_gram17_checked : box5148_9_gram17.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box5148_9_gram17_run box5148_9_gram17_left_eq box5148_9_gram17_right_eq box5148_9_gram18_checked box5148_9_gram23_checked

def box5148_9_gram9 : Tree 12 := .split 5 0xa38787a3a683a387a483 2 10 (161441033371359) box5148_9_gram10 box5148_9_gram17
private theorem box5148_9_gram9_checked : box5148_9_gram9.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box5148_9_gram9_run box5148_9_gram9_left_eq box5148_9_gram9_right_eq box5148_9_gram10_checked box5148_9_gram17_checked

private def box5148_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram8_right.bind (run row5148Orientation.signs 2 0x53a7a073))).map Grid.toRows)
private def box5148_9_gram30_run0 : Option (Grid 12) := box5148_9_gram30_run0Rows.map Grid.ofRows
private theorem box5148_9_gram30_run0_eq : (box5148_9_gram8_right.bind (run row5148Orientation.signs 2 0x53a7a073)) = box5148_9_gram30_run0 := by decide +kernel

private theorem box5148_9_gram30_run : box5148_9_gram8_right.bind (run row5148Orientation.signs 2 0x53a7a073) = box5148_9_gram30_run0 :=
  box5148_9_gram30_run0_eq

private def box5148_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram30_run0 0 0 2 10 (161441033371359) false).map Grid.toRows)
private def box5148_9_gram30_left : Option (Grid 12) := box5148_9_gram30_leftRows.map Grid.ofRows
private theorem box5148_9_gram30_left_eq : splitChild? row5148Orientation.signs box5148_9_gram30_run0 0 0 2 10 (161441033371359) false = box5148_9_gram30_left := by decide +kernel

private def box5148_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram30_run0 0 0 2 10 (161441033371359) true).map Grid.toRows)
private def box5148_9_gram30_right : Option (Grid 12) := box5148_9_gram30_rightRows.map Grid.ofRows
private theorem box5148_9_gram30_right_eq : splitChild? row5148Orientation.signs box5148_9_gram30_run0 0 0 2 10 (161441033371359) true = box5148_9_gram30_right := by decide +kernel

private def box5148_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram30_left.bind (run row5148Orientation.signs 1 0xa162))).map Grid.toRows)
private def box5148_9_gram31_run0 : Option (Grid 12) := box5148_9_gram31_run0Rows.map Grid.ofRows
private theorem box5148_9_gram31_run0_eq : (box5148_9_gram30_left.bind (run row5148Orientation.signs 1 0xa162)) = box5148_9_gram31_run0 := by decide +kernel

private theorem box5148_9_gram31_run : box5148_9_gram30_left.bind (run row5148Orientation.signs 1 0xa162) = box5148_9_gram31_run0 :=
  box5148_9_gram31_run0_eq

private def box5148_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram31_run0 0 0 2 3 (83508573159612) false).map Grid.toRows)
private def box5148_9_gram31_left : Option (Grid 12) := box5148_9_gram31_leftRows.map Grid.ofRows
private theorem box5148_9_gram31_left_eq : splitChild? row5148Orientation.signs box5148_9_gram31_run0 0 0 2 3 (83508573159612) false = box5148_9_gram31_left := by decide +kernel

private def box5148_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram31_run0 0 0 2 3 (83508573159612) true).map Grid.toRows)
private def box5148_9_gram31_right : Option (Grid 12) := box5148_9_gram31_rightRows.map Grid.ofRows
private theorem box5148_9_gram31_right_eq : splitChild? row5148Orientation.signs box5148_9_gram31_run0 0 0 2 3 (83508573159612) true = box5148_9_gram31_right := by decide +kernel

private def box5148_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram31_left.bind (run row5148Orientation.signs 8 0xa320a0b7b063a062ba32603232612163a6b2b362ba326132))).map Grid.toRows)
private def box5148_9_gram32_run0 : Option (Grid 12) := box5148_9_gram32_run0Rows.map Grid.ofRows
private theorem box5148_9_gram32_run0_eq : (box5148_9_gram31_left.bind (run row5148Orientation.signs 8 0xa320a0b7b063a062ba32603232612163a6b2b362ba326132)) = box5148_9_gram32_run0 := by decide +kernel

private def box5148_9_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram32_run0.bind (run row5148Orientation.signs 4 0xa320a0b7b063a062))).map Grid.toRows)
private def box5148_9_gram32_run8 : Option (Grid 12) := box5148_9_gram32_run8Rows.map Grid.ofRows
private theorem box5148_9_gram32_run8_eq : (box5148_9_gram32_run0.bind (run row5148Orientation.signs 4 0xa320a0b7b063a062)) = box5148_9_gram32_run8 := by decide +kernel

private theorem box5148_9_gram32_run : box5148_9_gram31_left.bind (run row5148Orientation.signs 12 0xa320a0b7b063a062ba32603232612163a6b2b362ba326132) = box5148_9_gram32_run8 :=
  run_from_eq row5148Orientation.signs 8 4 0xa320a0b7b063a062ba32603232612163a6b2b362ba326132 box5148_9_gram32_run0_eq (box5148_9_gram32_run8_eq)

def box5148_9_gram32 : Tree 12 := .close 12 0xa320a0b7b063a062ba32603232612163a6b2b362ba326132
private theorem box5148_9_gram32_checked : box5148_9_gram32.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box5148_9_gram32_run (by decide +kernel)

private def box5148_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram31_right.bind (run row5148Orientation.signs 8 0x42a3a4834321423042a840a3a483a0626032a4314031432121304210321042a88263a6b2ba32a132a43121303210a1322130))).map Grid.toRows)
private def box5148_9_gram33_run0 : Option (Grid 12) := box5148_9_gram33_run0Rows.map Grid.ofRows
private theorem box5148_9_gram33_run0_eq : (box5148_9_gram31_right.bind (run row5148Orientation.signs 8 0x42a3a4834321423042a840a3a483a0626032a4314031432121304210321042a88263a6b2ba32a132a43121303210a1322130)) = box5148_9_gram33_run0 := by decide +kernel

private def box5148_9_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram33_run0.bind (run row5148Orientation.signs 8 0x42a3a4834321423042a840a3a483a0626032a4314031432121304210321042a88263))).map Grid.toRows)
private def box5148_9_gram33_run8 : Option (Grid 12) := box5148_9_gram33_run8Rows.map Grid.ofRows
private theorem box5148_9_gram33_run8_eq : (box5148_9_gram33_run0.bind (run row5148Orientation.signs 8 0x42a3a4834321423042a840a3a483a0626032a4314031432121304210321042a88263)) = box5148_9_gram33_run8 := by decide +kernel

private def box5148_9_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram33_run8.bind (run row5148Orientation.signs 8 0x42a3a4834321423042a840a3a483a0626032))).map Grid.toRows)
private def box5148_9_gram33_run16 : Option (Grid 12) := box5148_9_gram33_run16Rows.map Grid.ofRows
private theorem box5148_9_gram33_run16_eq : (box5148_9_gram33_run8.bind (run row5148Orientation.signs 8 0x42a3a4834321423042a840a3a483a0626032)) = box5148_9_gram33_run16 := by decide +kernel

private def box5148_9_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram33_run16.bind (run row5148Orientation.signs 1 0x42a3))).map Grid.toRows)
private def box5148_9_gram33_run24 : Option (Grid 12) := box5148_9_gram33_run24Rows.map Grid.ofRows
private theorem box5148_9_gram33_run24_eq : (box5148_9_gram33_run16.bind (run row5148Orientation.signs 1 0x42a3)) = box5148_9_gram33_run24 := by decide +kernel

private theorem box5148_9_gram33_run : box5148_9_gram31_right.bind (run row5148Orientation.signs 25 0x42a3a4834321423042a840a3a483a0626032a4314031432121304210321042a88263a6b2ba32a132a43121303210a1322130) = box5148_9_gram33_run24 :=
  run_from_eq row5148Orientation.signs 8 17 0x42a3a4834321423042a840a3a483a0626032a4314031432121304210321042a88263a6b2ba32a132a43121303210a1322130 box5148_9_gram33_run0_eq (run_from_eq row5148Orientation.signs 8 9 0x42a3a4834321423042a840a3a483a0626032a4314031432121304210321042a88263 box5148_9_gram33_run8_eq (run_from_eq row5148Orientation.signs 8 1 0x42a3a4834321423042a840a3a483a0626032 box5148_9_gram33_run16_eq (box5148_9_gram33_run24_eq)))

def box5148_9_gram33 : Tree 12 := .close 25 0x42a3a4834321423042a840a3a483a0626032a4314031432121304210321042a88263a6b2ba32a132a43121303210a1322130
private theorem box5148_9_gram33_checked : box5148_9_gram33.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box5148_9_gram33_run (by decide +kernel)

def box5148_9_gram31 : Tree 12 := .split 1 0xa162 2 3 (83508573159612) box5148_9_gram32 box5148_9_gram33
private theorem box5148_9_gram31_checked : box5148_9_gram31.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram30_left = true :=
  Tree.checkToFrom_split_eq box5148_9_gram31_run box5148_9_gram31_left_eq box5148_9_gram31_right_eq box5148_9_gram32_checked box5148_9_gram33_checked

private theorem box5148_9_gram34_run : box5148_9_gram30_right.bind (run row5148Orientation.signs 0 0x0) = box5148_9_gram30_right :=
  run_from_zero row5148Orientation.signs 0 box5148_9_gram30_right

private def box5148_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram30_right 0 0 2 3 (83508573159612) false).map Grid.toRows)
private def box5148_9_gram34_left : Option (Grid 12) := box5148_9_gram34_leftRows.map Grid.ofRows
private theorem box5148_9_gram34_left_eq : splitChild? row5148Orientation.signs box5148_9_gram30_right 0 0 2 3 (83508573159612) false = box5148_9_gram34_left := by decide +kernel

private def box5148_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram30_right 0 0 2 3 (83508573159612) true).map Grid.toRows)
private def box5148_9_gram34_right : Option (Grid 12) := box5148_9_gram34_rightRows.map Grid.ofRows
private theorem box5148_9_gram34_right_eq : splitChild? row5148Orientation.signs box5148_9_gram30_right 0 0 2 3 (83508573159612) true = box5148_9_gram34_right := by decide +kernel

private def box5148_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram34_left.bind (run row5148Orientation.signs 8 0x32612130b063806260323261613021308263b362603232612130))).map Grid.toRows)
private def box5148_9_gram35_run0 : Option (Grid 12) := box5148_9_gram35_run0Rows.map Grid.ofRows
private theorem box5148_9_gram35_run0_eq : (box5148_9_gram34_left.bind (run row5148Orientation.signs 8 0x32612130b063806260323261613021308263b362603232612130)) = box5148_9_gram35_run0 := by decide +kernel

private def box5148_9_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram35_run0.bind (run row5148Orientation.signs 5 0x32612130b06380626032))).map Grid.toRows)
private def box5148_9_gram35_run8 : Option (Grid 12) := box5148_9_gram35_run8Rows.map Grid.ofRows
private theorem box5148_9_gram35_run8_eq : (box5148_9_gram35_run0.bind (run row5148Orientation.signs 5 0x32612130b06380626032)) = box5148_9_gram35_run8 := by decide +kernel

private theorem box5148_9_gram35_run : box5148_9_gram34_left.bind (run row5148Orientation.signs 13 0x32612130b063806260323261613021308263b362603232612130) = box5148_9_gram35_run8 :=
  run_from_eq row5148Orientation.signs 8 5 0x32612130b063806260323261613021308263b362603232612130 box5148_9_gram35_run0_eq (box5148_9_gram35_run8_eq)

private def box5148_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram35_run8 0 0 3 10 (-53761727039341) false).map Grid.toRows)
private def box5148_9_gram35_left : Option (Grid 12) := box5148_9_gram35_leftRows.map Grid.ofRows
private theorem box5148_9_gram35_left_eq : splitChild? row5148Orientation.signs box5148_9_gram35_run8 0 0 3 10 (-53761727039341) false = box5148_9_gram35_left := by decide +kernel

private def box5148_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram35_run8 0 0 3 10 (-53761727039341) true).map Grid.toRows)
private def box5148_9_gram35_right : Option (Grid 12) := box5148_9_gram35_rightRows.map Grid.ofRows
private theorem box5148_9_gram35_right_eq : splitChild? row5148Orientation.signs box5148_9_gram35_run8 0 0 3 10 (-53761727039341) true = box5148_9_gram35_right := by decide +kernel

private def box5148_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram35_left.bind (run row5148Orientation.signs 2 0x87a3ba73))).map Grid.toRows)
private def box5148_9_gram36_run0 : Option (Grid 12) := box5148_9_gram36_run0Rows.map Grid.ofRows
private theorem box5148_9_gram36_run0_eq : (box5148_9_gram35_left.bind (run row5148Orientation.signs 2 0x87a3ba73)) = box5148_9_gram36_run0 := by decide +kernel

private theorem box5148_9_gram36_run : box5148_9_gram35_left.bind (run row5148Orientation.signs 2 0x87a3ba73) = box5148_9_gram36_run0 :=
  box5148_9_gram36_run0_eq

private def box5148_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram36_run0 0 0 2 10 (184461637789600) false).map Grid.toRows)
private def box5148_9_gram36_left : Option (Grid 12) := box5148_9_gram36_leftRows.map Grid.ofRows
private theorem box5148_9_gram36_left_eq : splitChild? row5148Orientation.signs box5148_9_gram36_run0 0 0 2 10 (184461637789600) false = box5148_9_gram36_left := by decide +kernel

private def box5148_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram36_run0 0 0 2 10 (184461637789600) true).map Grid.toRows)
private def box5148_9_gram36_right : Option (Grid 12) := box5148_9_gram36_rightRows.map Grid.ofRows
private theorem box5148_9_gram36_right_eq : splitChild? row5148Orientation.signs box5148_9_gram36_run0 0 0 2 10 (184461637789600) true = box5148_9_gram36_right := by decide +kernel

private def box5148_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram36_left.bind (run row5148Orientation.signs 8 0xba73a3b2b3a2ba32ba70a0b7b3a7a062ba32a632))).map Grid.toRows)
private def box5148_9_gram37_run0 : Option (Grid 12) := box5148_9_gram37_run0Rows.map Grid.ofRows
private theorem box5148_9_gram37_run0_eq : (box5148_9_gram36_left.bind (run row5148Orientation.signs 8 0xba73a3b2b3a2ba32ba70a0b7b3a7a062ba32a632)) = box5148_9_gram37_run0 := by decide +kernel

private def box5148_9_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram37_run0.bind (run row5148Orientation.signs 2 0xba73a3b2))).map Grid.toRows)
private def box5148_9_gram37_run8 : Option (Grid 12) := box5148_9_gram37_run8Rows.map Grid.ofRows
private theorem box5148_9_gram37_run8_eq : (box5148_9_gram37_run0.bind (run row5148Orientation.signs 2 0xba73a3b2)) = box5148_9_gram37_run8 := by decide +kernel

private theorem box5148_9_gram37_run : box5148_9_gram36_left.bind (run row5148Orientation.signs 10 0xba73a3b2b3a2ba32ba70a0b7b3a7a062ba32a632) = box5148_9_gram37_run8 :=
  run_from_eq row5148Orientation.signs 8 2 0xba73a3b2b3a2ba32ba70a0b7b3a7a062ba32a632 box5148_9_gram37_run0_eq (box5148_9_gram37_run8_eq)

def box5148_9_gram37 : Tree 12 := .close 10 0xba73a3b2b3a2ba32ba70a0b7b3a7a062ba32a632
private theorem box5148_9_gram37_checked : box5148_9_gram37.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram36_left = true :=
  Tree.checkToFrom_close_eq box5148_9_gram37_run (by decide +kernel)

private def box5148_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram36_right.bind (run row5148Orientation.signs 8 0x53a77583a352758053a785a375a353a25362506285a265a2a652))).map Grid.toRows)
private def box5148_9_gram38_run0 : Option (Grid 12) := box5148_9_gram38_run0Rows.map Grid.ofRows
private theorem box5148_9_gram38_run0_eq : (box5148_9_gram36_right.bind (run row5148Orientation.signs 8 0x53a77583a352758053a785a375a353a25362506285a265a2a652)) = box5148_9_gram38_run0 := by decide +kernel

private def box5148_9_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram38_run0.bind (run row5148Orientation.signs 5 0x53a77583a352758053a7))).map Grid.toRows)
private def box5148_9_gram38_run8 : Option (Grid 12) := box5148_9_gram38_run8Rows.map Grid.ofRows
private theorem box5148_9_gram38_run8_eq : (box5148_9_gram38_run0.bind (run row5148Orientation.signs 5 0x53a77583a352758053a7)) = box5148_9_gram38_run8 := by decide +kernel

private theorem box5148_9_gram38_run : box5148_9_gram36_right.bind (run row5148Orientation.signs 13 0x53a77583a352758053a785a375a353a25362506285a265a2a652) = box5148_9_gram38_run8 :=
  run_from_eq row5148Orientation.signs 8 5 0x53a77583a352758053a785a375a353a25362506285a265a2a652 box5148_9_gram38_run0_eq (box5148_9_gram38_run8_eq)

def box5148_9_gram38 : Tree 12 := .close 13 0x53a77583a352758053a785a375a353a25362506285a265a2a652
private theorem box5148_9_gram38_checked : box5148_9_gram38.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box5148_9_gram38_run (by decide +kernel)

def box5148_9_gram36 : Tree 12 := .split 2 0x87a3ba73 2 10 (184461637789600) box5148_9_gram37 box5148_9_gram38
private theorem box5148_9_gram36_checked : box5148_9_gram36.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram35_left = true :=
  Tree.checkToFrom_split_eq box5148_9_gram36_run box5148_9_gram36_left_eq box5148_9_gram36_right_eq box5148_9_gram37_checked box5148_9_gram38_checked

private theorem box5148_9_gram39_run : box5148_9_gram35_right.bind (run row5148Orientation.signs 0 0x0) = box5148_9_gram35_right :=
  run_from_zero row5148Orientation.signs 0 box5148_9_gram35_right

private def box5148_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram35_right 0 0 2 10 (184461637789600) false).map Grid.toRows)
private def box5148_9_gram39_left : Option (Grid 12) := box5148_9_gram39_leftRows.map Grid.ofRows
private theorem box5148_9_gram39_left_eq : splitChild? row5148Orientation.signs box5148_9_gram35_right 0 0 2 10 (184461637789600) false = box5148_9_gram39_left := by decide +kernel

private def box5148_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram35_right 0 0 2 10 (184461637789600) true).map Grid.toRows)
private def box5148_9_gram39_right : Option (Grid 12) := box5148_9_gram39_rightRows.map Grid.ofRows
private theorem box5148_9_gram39_right_eq : splitChild? row5148Orientation.signs box5148_9_gram35_right 0 0 2 10 (184461637789600) true = box5148_9_gram39_right := by decide +kernel

private def box5148_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram39_left.bind (run row5148Orientation.signs 1 0x82a3))).map Grid.toRows)
private def box5148_9_gram40_run0 : Option (Grid 12) := box5148_9_gram40_run0Rows.map Grid.ofRows
private theorem box5148_9_gram40_run0_eq : (box5148_9_gram39_left.bind (run row5148Orientation.signs 1 0x82a3)) = box5148_9_gram40_run0 := by decide +kernel

private theorem box5148_9_gram40_run : box5148_9_gram39_left.bind (run row5148Orientation.signs 1 0x82a3) = box5148_9_gram40_run0 :=
  box5148_9_gram40_run0_eq

def box5148_9_gram40 : Tree 12 := .close 1 0x82a3
private theorem box5148_9_gram40_checked : box5148_9_gram40.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram39_left = true :=
  Tree.checkToFrom_close_eq box5148_9_gram40_run (by decide +kernel)

private def box5148_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram39_right.bind (run row5148Orientation.signs 7 0xa3b2b3a2ba82ba32b832328682a3))).map Grid.toRows)
private def box5148_9_gram41_run0 : Option (Grid 12) := box5148_9_gram41_run0Rows.map Grid.ofRows
private theorem box5148_9_gram41_run0_eq : (box5148_9_gram39_right.bind (run row5148Orientation.signs 7 0xa3b2b3a2ba82ba32b832328682a3)) = box5148_9_gram41_run0 := by decide +kernel

private theorem box5148_9_gram41_run : box5148_9_gram39_right.bind (run row5148Orientation.signs 7 0xa3b2b3a2ba82ba32b832328682a3) = box5148_9_gram41_run0 :=
  box5148_9_gram41_run0_eq

def box5148_9_gram41 : Tree 12 := .close 7 0xa3b2b3a2ba82ba32b832328682a3
private theorem box5148_9_gram41_checked : box5148_9_gram41.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram39_right = true :=
  Tree.checkToFrom_close_eq box5148_9_gram41_run (by decide +kernel)

def box5148_9_gram39 : Tree 12 := .split 0 0x0 2 10 (184461637789600) box5148_9_gram40 box5148_9_gram41
private theorem box5148_9_gram39_checked : box5148_9_gram39.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram35_right = true :=
  Tree.checkToFrom_split_eq box5148_9_gram39_run box5148_9_gram39_left_eq box5148_9_gram39_right_eq box5148_9_gram40_checked box5148_9_gram41_checked

def box5148_9_gram35 : Tree 12 := .split 13 0x32612130b063806260323261613021308263b362603232612130 3 10 (-53761727039341) box5148_9_gram36 box5148_9_gram39
private theorem box5148_9_gram35_checked : box5148_9_gram35.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram34_left = true :=
  Tree.checkToFrom_split_eq box5148_9_gram35_run box5148_9_gram35_left_eq box5148_9_gram35_right_eq box5148_9_gram36_checked box5148_9_gram39_checked

private def box5148_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram34_right.bind (run row5148Orientation.signs 8 0x806243818263b3628162603221303210213032108263213032102130))).map Grid.toRows)
private def box5148_9_gram42_run0 : Option (Grid 12) := box5148_9_gram42_run0Rows.map Grid.ofRows
private theorem box5148_9_gram42_run0_eq : (box5148_9_gram34_right.bind (run row5148Orientation.signs 8 0x806243818263b3628162603221303210213032108263213032102130)) = box5148_9_gram42_run0 := by decide +kernel

private def box5148_9_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram42_run0.bind (run row5148Orientation.signs 6 0x806243818263b36281626032))).map Grid.toRows)
private def box5148_9_gram42_run8 : Option (Grid 12) := box5148_9_gram42_run8Rows.map Grid.ofRows
private theorem box5148_9_gram42_run8_eq : (box5148_9_gram42_run0.bind (run row5148Orientation.signs 6 0x806243818263b36281626032)) = box5148_9_gram42_run8 := by decide +kernel

private theorem box5148_9_gram42_run : box5148_9_gram34_right.bind (run row5148Orientation.signs 14 0x806243818263b3628162603221303210213032108263213032102130) = box5148_9_gram42_run8 :=
  run_from_eq row5148Orientation.signs 8 6 0x806243818263b3628162603221303210213032108263213032102130 box5148_9_gram42_run0_eq (box5148_9_gram42_run8_eq)

private def box5148_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram42_run8 0 0 3 10 (-53761727039341) false).map Grid.toRows)
private def box5148_9_gram42_left : Option (Grid 12) := box5148_9_gram42_leftRows.map Grid.ofRows
private theorem box5148_9_gram42_left_eq : splitChild? row5148Orientation.signs box5148_9_gram42_run8 0 0 3 10 (-53761727039341) false = box5148_9_gram42_left := by decide +kernel

private def box5148_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram42_run8 0 0 3 10 (-53761727039341) true).map Grid.toRows)
private def box5148_9_gram42_right : Option (Grid 12) := box5148_9_gram42_rightRows.map Grid.ofRows
private theorem box5148_9_gram42_right_eq : splitChild? row5148Orientation.signs box5148_9_gram42_run8 0 0 3 10 (-53761727039341) true = box5148_9_gram42_right := by decide +kernel

private def box5148_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram42_left.bind (run row5148Orientation.signs 2 0x421087a3))).map Grid.toRows)
private def box5148_9_gram43_run0 : Option (Grid 12) := box5148_9_gram43_run0Rows.map Grid.ofRows
private theorem box5148_9_gram43_run0_eq : (box5148_9_gram42_left.bind (run row5148Orientation.signs 2 0x421087a3)) = box5148_9_gram43_run0 := by decide +kernel

private theorem box5148_9_gram43_run : box5148_9_gram42_left.bind (run row5148Orientation.signs 2 0x421087a3) = box5148_9_gram43_run0 :=
  box5148_9_gram43_run0_eq

private def box5148_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram43_run0 0 0 2 10 (184461637789600) false).map Grid.toRows)
private def box5148_9_gram43_left : Option (Grid 12) := box5148_9_gram43_leftRows.map Grid.ofRows
private theorem box5148_9_gram43_left_eq : splitChild? row5148Orientation.signs box5148_9_gram43_run0 0 0 2 10 (184461637789600) false = box5148_9_gram43_left := by decide +kernel

private def box5148_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram43_run0 0 0 2 10 (184461637789600) true).map Grid.toRows)
private def box5148_9_gram43_right : Option (Grid 12) := box5148_9_gram43_rightRows.map Grid.ofRows
private theorem box5148_9_gram43_right_eq : splitChild? row5148Orientation.signs box5148_9_gram43_run0 0 0 2 10 (184461637789600) true = box5148_9_gram43_right := by decide +kernel

private def box5148_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram43_left.bind (run row5148Orientation.signs 8 0xa53253a7758085a353a25362506285a265a2))).map Grid.toRows)
private def box5148_9_gram44_run0 : Option (Grid 12) := box5148_9_gram44_run0Rows.map Grid.ofRows
private theorem box5148_9_gram44_run0_eq : (box5148_9_gram43_left.bind (run row5148Orientation.signs 8 0xa53253a7758085a353a25362506285a265a2)) = box5148_9_gram44_run0 := by decide +kernel

private def box5148_9_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram44_run0.bind (run row5148Orientation.signs 1 0xa532))).map Grid.toRows)
private def box5148_9_gram44_run8 : Option (Grid 12) := box5148_9_gram44_run8Rows.map Grid.ofRows
private theorem box5148_9_gram44_run8_eq : (box5148_9_gram44_run0.bind (run row5148Orientation.signs 1 0xa532)) = box5148_9_gram44_run8 := by decide +kernel

private theorem box5148_9_gram44_run : box5148_9_gram43_left.bind (run row5148Orientation.signs 9 0xa53253a7758085a353a25362506285a265a2) = box5148_9_gram44_run8 :=
  run_from_eq row5148Orientation.signs 8 1 0xa53253a7758085a353a25362506285a265a2 box5148_9_gram44_run0_eq (box5148_9_gram44_run8_eq)

def box5148_9_gram44 : Tree 12 := .close 9 0xa53253a7758085a353a25362506285a265a2
private theorem box5148_9_gram44_checked : box5148_9_gram44.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram43_left = true :=
  Tree.checkToFrom_close_eq box5148_9_gram44_run (by decide +kernel)

private def box5148_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram43_right.bind (run row5148Orientation.signs 8 0x42a3a483a342a43232414321423042a3a48340314321423042a8a483824340314321423042a8a48340314321423042a8a48340314321423042104031432142a8a431a132a162a652))).map Grid.toRows)
private def box5148_9_gram45_run0 : Option (Grid 12) := box5148_9_gram45_run0Rows.map Grid.ofRows
private theorem box5148_9_gram45_run0_eq : (box5148_9_gram43_right.bind (run row5148Orientation.signs 8 0x42a3a483a342a43232414321423042a3a48340314321423042a8a483824340314321423042a8a48340314321423042a8a48340314321423042104031432142a8a431a132a162a652)) = box5148_9_gram45_run0 := by decide +kernel

private def box5148_9_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram45_run0.bind (run row5148Orientation.signs 8 0x42a3a483a342a43232414321423042a3a48340314321423042a8a483824340314321423042a8a48340314321423042a8a483403143214230))).map Grid.toRows)
private def box5148_9_gram45_run8 : Option (Grid 12) := box5148_9_gram45_run8Rows.map Grid.ofRows
private theorem box5148_9_gram45_run8_eq : (box5148_9_gram45_run0.bind (run row5148Orientation.signs 8 0x42a3a483a342a43232414321423042a3a48340314321423042a8a483824340314321423042a8a48340314321423042a8a483403143214230)) = box5148_9_gram45_run8 := by decide +kernel

private def box5148_9_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram45_run8.bind (run row5148Orientation.signs 8 0x42a3a483a342a43232414321423042a3a48340314321423042a8a483824340314321423042a8a483))).map Grid.toRows)
private def box5148_9_gram45_run16 : Option (Grid 12) := box5148_9_gram45_run16Rows.map Grid.ofRows
private theorem box5148_9_gram45_run16_eq : (box5148_9_gram45_run8.bind (run row5148Orientation.signs 8 0x42a3a483a342a43232414321423042a3a48340314321423042a8a483824340314321423042a8a483)) = box5148_9_gram45_run16 := by decide +kernel

private def box5148_9_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram45_run16.bind (run row5148Orientation.signs 8 0x42a3a483a342a43232414321423042a3a483403143214230))).map Grid.toRows)
private def box5148_9_gram45_run24 : Option (Grid 12) := box5148_9_gram45_run24Rows.map Grid.ofRows
private theorem box5148_9_gram45_run24_eq : (box5148_9_gram45_run16.bind (run row5148Orientation.signs 8 0x42a3a483a342a43232414321423042a3a483403143214230)) = box5148_9_gram45_run24 := by decide +kernel

private def box5148_9_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram45_run24.bind (run row5148Orientation.signs 4 0x42a3a483a342a432))).map Grid.toRows)
private def box5148_9_gram45_run32 : Option (Grid 12) := box5148_9_gram45_run32Rows.map Grid.ofRows
private theorem box5148_9_gram45_run32_eq : (box5148_9_gram45_run24.bind (run row5148Orientation.signs 4 0x42a3a483a342a432)) = box5148_9_gram45_run32 := by decide +kernel

private theorem box5148_9_gram45_run : box5148_9_gram43_right.bind (run row5148Orientation.signs 36 0x42a3a483a342a43232414321423042a3a48340314321423042a8a483824340314321423042a8a48340314321423042a8a48340314321423042104031432142a8a431a132a162a652) = box5148_9_gram45_run32 :=
  run_from_eq row5148Orientation.signs 8 28 0x42a3a483a342a43232414321423042a3a48340314321423042a8a483824340314321423042a8a48340314321423042a8a48340314321423042104031432142a8a431a132a162a652 box5148_9_gram45_run0_eq (run_from_eq row5148Orientation.signs 8 20 0x42a3a483a342a43232414321423042a3a48340314321423042a8a483824340314321423042a8a48340314321423042a8a483403143214230 box5148_9_gram45_run8_eq (run_from_eq row5148Orientation.signs 8 12 0x42a3a483a342a43232414321423042a3a48340314321423042a8a483824340314321423042a8a483 box5148_9_gram45_run16_eq (run_from_eq row5148Orientation.signs 8 4 0x42a3a483a342a43232414321423042a3a483403143214230 box5148_9_gram45_run24_eq (box5148_9_gram45_run32_eq))))

def box5148_9_gram45 : Tree 12 := .close 36 0x42a3a483a342a43232414321423042a3a48340314321423042a8a483824340314321423042a8a48340314321423042a8a48340314321423042104031432142a8a431a132a162a652
private theorem box5148_9_gram45_checked : box5148_9_gram45.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram43_right = true :=
  Tree.checkToFrom_close_eq box5148_9_gram45_run (by decide +kernel)

def box5148_9_gram43 : Tree 12 := .split 2 0x421087a3 2 10 (184461637789600) box5148_9_gram44 box5148_9_gram45
private theorem box5148_9_gram43_checked : box5148_9_gram43.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram42_left = true :=
  Tree.checkToFrom_split_eq box5148_9_gram43_run box5148_9_gram43_left_eq box5148_9_gram43_right_eq box5148_9_gram44_checked box5148_9_gram45_checked

private def box5148_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram42_right.bind (run row5148Orientation.signs 2 0x42104031))).map Grid.toRows)
private def box5148_9_gram46_run0 : Option (Grid 12) := box5148_9_gram46_run0Rows.map Grid.ofRows
private theorem box5148_9_gram46_run0_eq : (box5148_9_gram42_right.bind (run row5148Orientation.signs 2 0x42104031)) = box5148_9_gram46_run0 := by decide +kernel

private theorem box5148_9_gram46_run : box5148_9_gram42_right.bind (run row5148Orientation.signs 2 0x42104031) = box5148_9_gram46_run0 :=
  box5148_9_gram46_run0_eq

private def box5148_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram46_run0 0 0 2 10 (184461637789600) false).map Grid.toRows)
private def box5148_9_gram46_left : Option (Grid 12) := box5148_9_gram46_leftRows.map Grid.ofRows
private theorem box5148_9_gram46_left_eq : splitChild? row5148Orientation.signs box5148_9_gram46_run0 0 0 2 10 (184461637789600) false = box5148_9_gram46_left := by decide +kernel

private def box5148_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_9_gram46_run0 0 0 2 10 (184461637789600) true).map Grid.toRows)
private def box5148_9_gram46_right : Option (Grid 12) := box5148_9_gram46_rightRows.map Grid.ofRows
private theorem box5148_9_gram46_right_eq : splitChild? row5148Orientation.signs box5148_9_gram46_run0 0 0 2 10 (184461637789600) true = box5148_9_gram46_right := by decide +kernel

private def box5148_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram46_left.bind (run row5148Orientation.signs 8 0x83b2b8a2b3a2ba828362ba32b83282a3))).map Grid.toRows)
private def box5148_9_gram47_run0 : Option (Grid 12) := box5148_9_gram47_run0Rows.map Grid.ofRows
private theorem box5148_9_gram47_run0_eq : (box5148_9_gram46_left.bind (run row5148Orientation.signs 8 0x83b2b8a2b3a2ba828362ba32b83282a3)) = box5148_9_gram47_run0 := by decide +kernel

private theorem box5148_9_gram47_run : box5148_9_gram46_left.bind (run row5148Orientation.signs 8 0x83b2b8a2b3a2ba828362ba32b83282a3) = box5148_9_gram47_run0 :=
  box5148_9_gram47_run0_eq

def box5148_9_gram47 : Tree 12 := .close 8 0x83b2b8a2b3a2ba828362ba32b83282a3
private theorem box5148_9_gram47_checked : box5148_9_gram47.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram46_left = true :=
  Tree.checkToFrom_close_eq box5148_9_gram47_run (by decide +kernel)

private def box5148_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram46_right.bind (run row5148Orientation.signs 8 0x10434382824140314321423042a840a3a4838132a032a4314031432142a882a3a162a062a652))).map Grid.toRows)
private def box5148_9_gram48_run0 : Option (Grid 12) := box5148_9_gram48_run0Rows.map Grid.ofRows
private theorem box5148_9_gram48_run0_eq : (box5148_9_gram46_right.bind (run row5148Orientation.signs 8 0x10434382824140314321423042a840a3a4838132a032a4314031432142a882a3a162a062a652)) = box5148_9_gram48_run0 := by decide +kernel

private def box5148_9_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram48_run0.bind (run row5148Orientation.signs 8 0x10434382824140314321423042a840a3a4838132a032))).map Grid.toRows)
private def box5148_9_gram48_run8 : Option (Grid 12) := box5148_9_gram48_run8Rows.map Grid.ofRows
private theorem box5148_9_gram48_run8_eq : (box5148_9_gram48_run0.bind (run row5148Orientation.signs 8 0x10434382824140314321423042a840a3a4838132a032)) = box5148_9_gram48_run8 := by decide +kernel

private def box5148_9_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_9_gram48_run8.bind (run row5148Orientation.signs 3 0x104343828241))).map Grid.toRows)
private def box5148_9_gram48_run16 : Option (Grid 12) := box5148_9_gram48_run16Rows.map Grid.ofRows
private theorem box5148_9_gram48_run16_eq : (box5148_9_gram48_run8.bind (run row5148Orientation.signs 3 0x104343828241)) = box5148_9_gram48_run16 := by decide +kernel

private theorem box5148_9_gram48_run : box5148_9_gram46_right.bind (run row5148Orientation.signs 19 0x10434382824140314321423042a840a3a4838132a032a4314031432142a882a3a162a062a652) = box5148_9_gram48_run16 :=
  run_from_eq row5148Orientation.signs 8 11 0x10434382824140314321423042a840a3a4838132a032a4314031432142a882a3a162a062a652 box5148_9_gram48_run0_eq (run_from_eq row5148Orientation.signs 8 3 0x10434382824140314321423042a840a3a4838132a032 box5148_9_gram48_run8_eq (box5148_9_gram48_run16_eq))

def box5148_9_gram48 : Tree 12 := .close 19 0x10434382824140314321423042a840a3a4838132a032a4314031432142a882a3a162a062a652
private theorem box5148_9_gram48_checked : box5148_9_gram48.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram46_right = true :=
  Tree.checkToFrom_close_eq box5148_9_gram48_run (by decide +kernel)

def box5148_9_gram46 : Tree 12 := .split 2 0x42104031 2 10 (184461637789600) box5148_9_gram47 box5148_9_gram48
private theorem box5148_9_gram46_checked : box5148_9_gram46.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram42_right = true :=
  Tree.checkToFrom_split_eq box5148_9_gram46_run box5148_9_gram46_left_eq box5148_9_gram46_right_eq box5148_9_gram47_checked box5148_9_gram48_checked

def box5148_9_gram42 : Tree 12 := .split 14 0x806243818263b3628162603221303210213032108263213032102130 3 10 (-53761727039341) box5148_9_gram43 box5148_9_gram46
private theorem box5148_9_gram42_checked : box5148_9_gram42.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram34_right = true :=
  Tree.checkToFrom_split_eq box5148_9_gram42_run box5148_9_gram42_left_eq box5148_9_gram42_right_eq box5148_9_gram43_checked box5148_9_gram46_checked

def box5148_9_gram34 : Tree 12 := .split 0 0x0 2 3 (83508573159612) box5148_9_gram35 box5148_9_gram42
private theorem box5148_9_gram34_checked : box5148_9_gram34.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram30_right = true :=
  Tree.checkToFrom_split_eq box5148_9_gram34_run box5148_9_gram34_left_eq box5148_9_gram34_right_eq box5148_9_gram35_checked box5148_9_gram42_checked

def box5148_9_gram30 : Tree 12 := .split 2 0x53a7a073 2 10 (161441033371359) box5148_9_gram31 box5148_9_gram34
private theorem box5148_9_gram30_checked : box5148_9_gram30.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box5148_9_gram30_run box5148_9_gram30_left_eq box5148_9_gram30_right_eq box5148_9_gram31_checked box5148_9_gram34_checked

def box5148_9_gram8 : Tree 12 := .split 10 0x2130321021303210326121303210326121303210 3 10 (-84206047216767) box5148_9_gram9 box5148_9_gram30
private theorem box5148_9_gram8_checked : box5148_9_gram8.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box5148_9_gram8_run box5148_9_gram8_left_eq box5148_9_gram8_right_eq box5148_9_gram9_checked box5148_9_gram30_checked

def box5148_9_gram0 : Tree 12 := .split 4 0x4031a483a1834381 2 10 (115399824534877) box5148_9_gram1 box5148_9_gram8
private theorem box5148_9_gram0_checked : box5148_9_gram0.checkToFrom row5148Orientation.signs (fun _ => false) box5148_9_start = true :=
  Tree.checkToFrom_split_eq box5148_9_gram0_run box5148_9_gram0_left_eq box5148_9_gram0_right_eq box5148_9_gram1_checked box5148_9_gram8_checked

def box5148_9 : CoherenceTree 12 := .box box5148_9_gram0

theorem box5148_9_checked : box5148_9.withAngles row5148Pattern row5148Orientation.signs row5148Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5148Pattern) (s := row5148Orientation.signs) (cuts := row5148Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box5148_9_gram0)
    box5148_9_start_eq box5148_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
