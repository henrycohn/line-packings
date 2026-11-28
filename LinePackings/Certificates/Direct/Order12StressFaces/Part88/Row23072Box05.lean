module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23072 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23072_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23072Pattern row23072Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box23072_5_start : Option (Grid 12) := box23072_5_startRows.map Grid.ofRows
private theorem box23072_5_start_eq : (some (angleStart row23072Pattern row23072Cuts (205635062673177, 206004498580110))) = box23072_5_start := by decide +kernel

private def box23072_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_5_start.bind (run row23072Orientation.signs 9 0x74607185718365727385a06476a2a0626490))).map Grid.toRows)
private def box23072_5_gram0_run0 : Option (Grid 12) := box23072_5_gram0_run0Rows.map Grid.ofRows
private theorem box23072_5_gram0_run0_eq : (box23072_5_start.bind (run row23072Orientation.signs 9 0x74607185718365727385a06476a2a0626490)) = box23072_5_gram0_run0 := by decide +kernel

private theorem box23072_5_gram0_run : box23072_5_start.bind (run row23072Orientation.signs 9 0x74607185718365727385a06476a2a0626490) = box23072_5_gram0_run0 :=
  box23072_5_gram0_run0_eq

private def box23072_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_5_gram0_run0 0 0 1 11 (112494026408898) false).map Grid.toRows)
private def box23072_5_gram0_left : Option (Grid 12) := box23072_5_gram0_leftRows.map Grid.ofRows
private theorem box23072_5_gram0_left_eq : splitChild? row23072Orientation.signs box23072_5_gram0_run0 0 0 1 11 (112494026408898) false = box23072_5_gram0_left := by decide +kernel

private def box23072_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_5_gram0_run0 0 0 1 11 (112494026408898) true).map Grid.toRows)
private def box23072_5_gram0_right : Option (Grid 12) := box23072_5_gram0_rightRows.map Grid.ofRows
private theorem box23072_5_gram0_right_eq : splitChild? row23072Orientation.signs box23072_5_gram0_run0 0 0 1 11 (112494026408898) true = box23072_5_gram0_right := by decide +kernel

private def box23072_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_5_gram0_left.bind (run row23072Orientation.signs 14 0x50212130321021532130321021532130321021532130321021532130))).map Grid.toRows)
private def box23072_5_gram1_run0 : Option (Grid 12) := box23072_5_gram1_run0Rows.map Grid.ofRows
private theorem box23072_5_gram1_run0_eq : (box23072_5_gram0_left.bind (run row23072Orientation.signs 14 0x50212130321021532130321021532130321021532130321021532130)) = box23072_5_gram1_run0 := by decide +kernel

private theorem box23072_5_gram1_run : box23072_5_gram0_left.bind (run row23072Orientation.signs 14 0x50212130321021532130321021532130321021532130321021532130) = box23072_5_gram1_run0 :=
  box23072_5_gram1_run0_eq

private def box23072_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_5_gram1_run0 0 0 1 11 (65738790323292) false).map Grid.toRows)
private def box23072_5_gram1_left : Option (Grid 12) := box23072_5_gram1_leftRows.map Grid.ofRows
private theorem box23072_5_gram1_left_eq : splitChild? row23072Orientation.signs box23072_5_gram1_run0 0 0 1 11 (65738790323292) false = box23072_5_gram1_left := by decide +kernel

private def box23072_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_5_gram1_run0 0 0 1 11 (65738790323292) true).map Grid.toRows)
private def box23072_5_gram1_right : Option (Grid 12) := box23072_5_gram1_rightRows.map Grid.ofRows
private theorem box23072_5_gram1_right_eq : splitChild? row23072Orientation.signs box23072_5_gram1_run0 0 0 1 11 (65738790323292) true = box23072_5_gram1_right := by decide +kernel

private def box23072_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_5_gram1_left.bind (run row23072Orientation.signs 1 0x7062))).map Grid.toRows)
private def box23072_5_gram2_run0 : Option (Grid 12) := box23072_5_gram2_run0Rows.map Grid.ofRows
private theorem box23072_5_gram2_run0_eq : (box23072_5_gram1_left.bind (run row23072Orientation.signs 1 0x7062)) = box23072_5_gram2_run0 := by decide +kernel

private theorem box23072_5_gram2_run : box23072_5_gram1_left.bind (run row23072Orientation.signs 1 0x7062) = box23072_5_gram2_run0 :=
  box23072_5_gram2_run0_eq

private def box23072_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_5_gram2_run0 0 0 0 5 (162939057227888) false).map Grid.toRows)
private def box23072_5_gram2_left : Option (Grid 12) := box23072_5_gram2_leftRows.map Grid.ofRows
private theorem box23072_5_gram2_left_eq : splitChild? row23072Orientation.signs box23072_5_gram2_run0 0 0 0 5 (162939057227888) false = box23072_5_gram2_left := by decide +kernel

private def box23072_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_5_gram2_run0 0 0 0 5 (162939057227888) true).map Grid.toRows)
private def box23072_5_gram2_right : Option (Grid 12) := box23072_5_gram2_rightRows.map Grid.ofRows
private theorem box23072_5_gram2_right_eq : splitChild? row23072Orientation.signs box23072_5_gram2_run0 0 0 0 5 (162939057227888) true = box23072_5_gram2_right := by decide +kernel

private def box23072_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_5_gram2_left.bind (run row23072Orientation.signs 17 0x21b661a46152b25121303210a1b8a8b7b781b7512130712032107153705321505310))).map Grid.toRows)
private def box23072_5_gram3_run0 : Option (Grid 12) := box23072_5_gram3_run0Rows.map Grid.ofRows
private theorem box23072_5_gram3_run0_eq : (box23072_5_gram2_left.bind (run row23072Orientation.signs 17 0x21b661a46152b25121303210a1b8a8b7b781b7512130712032107153705321505310)) = box23072_5_gram3_run0 := by decide +kernel

private theorem box23072_5_gram3_run : box23072_5_gram2_left.bind (run row23072Orientation.signs 17 0x21b661a46152b25121303210a1b8a8b7b781b7512130712032107153705321505310) = box23072_5_gram3_run0 :=
  box23072_5_gram3_run0_eq

def box23072_5_gram3 : Tree 12 := .close 17 0x21b661a46152b25121303210a1b8a8b7b781b7512130712032107153705321505310
private theorem box23072_5_gram3_checked : box23072_5_gram3.checkToFrom row23072Orientation.signs (fun _ => false) box23072_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box23072_5_gram3_run (by decide +kernel)

private theorem box23072_5_gram4_run : box23072_5_gram2_right.bind (run row23072Orientation.signs 0 0x0) = box23072_5_gram2_right :=
  run_from_zero row23072Orientation.signs 0 box23072_5_gram2_right

private def box23072_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_5_gram2_right 0 0 1 11 (42361172280489) false).map Grid.toRows)
private def box23072_5_gram4_left : Option (Grid 12) := box23072_5_gram4_leftRows.map Grid.ofRows
private theorem box23072_5_gram4_left_eq : splitChild? row23072Orientation.signs box23072_5_gram2_right 0 0 1 11 (42361172280489) false = box23072_5_gram4_left := by decide +kernel

private def box23072_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_5_gram2_right 0 0 1 11 (42361172280489) true).map Grid.toRows)
private def box23072_5_gram4_right : Option (Grid 12) := box23072_5_gram4_rightRows.map Grid.ofRows
private theorem box23072_5_gram4_right_eq : splitChild? row23072Orientation.signs box23072_5_gram2_right 0 0 1 11 (42361172280489) true = box23072_5_gram4_right := by decide +kernel

private def box23072_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_5_gram4_left.bind (run row23072Orientation.signs 7 0xb1a4b460a1b8a8b7b781b751b051))).map Grid.toRows)
private def box23072_5_gram5_run0 : Option (Grid 12) := box23072_5_gram5_run0Rows.map Grid.ofRows
private theorem box23072_5_gram5_run0_eq : (box23072_5_gram4_left.bind (run row23072Orientation.signs 7 0xb1a4b460a1b8a8b7b781b751b051)) = box23072_5_gram5_run0 := by decide +kernel

private theorem box23072_5_gram5_run : box23072_5_gram4_left.bind (run row23072Orientation.signs 7 0xb1a4b460a1b8a8b7b781b751b051) = box23072_5_gram5_run0 :=
  box23072_5_gram5_run0_eq

def box23072_5_gram5 : Tree 12 := .close 7 0xb1a4b460a1b8a8b7b781b751b051
private theorem box23072_5_gram5_checked : box23072_5_gram5.checkToFrom row23072Orientation.signs (fun _ => false) box23072_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box23072_5_gram5_run (by decide +kernel)

private def box23072_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_5_gram4_right.bind (run row23072Orientation.signs 11 0xb1a8a8b181baa1b8a861a164a1b461b0b46061b5b051))).map Grid.toRows)
private def box23072_5_gram6_run0 : Option (Grid 12) := box23072_5_gram6_run0Rows.map Grid.ofRows
private theorem box23072_5_gram6_run0_eq : (box23072_5_gram4_right.bind (run row23072Orientation.signs 11 0xb1a8a8b181baa1b8a861a164a1b461b0b46061b5b051)) = box23072_5_gram6_run0 := by decide +kernel

private theorem box23072_5_gram6_run : box23072_5_gram4_right.bind (run row23072Orientation.signs 11 0xb1a8a8b181baa1b8a861a164a1b461b0b46061b5b051) = box23072_5_gram6_run0 :=
  box23072_5_gram6_run0_eq

def box23072_5_gram6 : Tree 12 := .close 11 0xb1a8a8b181baa1b8a861a164a1b461b0b46061b5b051
private theorem box23072_5_gram6_checked : box23072_5_gram6.checkToFrom row23072Orientation.signs (fun _ => false) box23072_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box23072_5_gram6_run (by decide +kernel)

def box23072_5_gram4 : Tree 12 := .split 0 0x0 1 11 (42361172280489) box23072_5_gram5 box23072_5_gram6
private theorem box23072_5_gram4_checked : box23072_5_gram4.checkToFrom row23072Orientation.signs (fun _ => false) box23072_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box23072_5_gram4_run box23072_5_gram4_left_eq box23072_5_gram4_right_eq box23072_5_gram5_checked box23072_5_gram6_checked

def box23072_5_gram2 : Tree 12 := .split 1 0x7062 0 5 (162939057227888) box23072_5_gram3 box23072_5_gram4
private theorem box23072_5_gram2_checked : box23072_5_gram2.checkToFrom row23072Orientation.signs (fun _ => false) box23072_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box23072_5_gram2_run box23072_5_gram2_left_eq box23072_5_gram2_right_eq box23072_5_gram3_checked box23072_5_gram4_checked

private def box23072_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_5_gram1_right.bind (run row23072Orientation.signs 1 0x61b5))).map Grid.toRows)
private def box23072_5_gram7_run0 : Option (Grid 12) := box23072_5_gram7_run0Rows.map Grid.ofRows
private theorem box23072_5_gram7_run0_eq : (box23072_5_gram1_right.bind (run row23072Orientation.signs 1 0x61b5)) = box23072_5_gram7_run0 := by decide +kernel

private theorem box23072_5_gram7_run : box23072_5_gram1_right.bind (run row23072Orientation.signs 1 0x61b5) = box23072_5_gram7_run0 :=
  box23072_5_gram7_run0_eq

private def box23072_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_5_gram7_run0 0 0 0 5 (162939057227888) false).map Grid.toRows)
private def box23072_5_gram7_left : Option (Grid 12) := box23072_5_gram7_leftRows.map Grid.ofRows
private theorem box23072_5_gram7_left_eq : splitChild? row23072Orientation.signs box23072_5_gram7_run0 0 0 0 5 (162939057227888) false = box23072_5_gram7_left := by decide +kernel

private def box23072_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_5_gram7_run0 0 0 0 5 (162939057227888) true).map Grid.toRows)
private def box23072_5_gram7_right : Option (Grid 12) := box23072_5_gram7_rightRows.map Grid.ofRows
private theorem box23072_5_gram7_right_eq : splitChild? row23072Orientation.signs box23072_5_gram7_run0 0 0 0 5 (162939057227888) true = box23072_5_gram7_right := by decide +kernel

private def box23072_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_5_gram7_left.bind (run row23072Orientation.signs 32 0x21a3a273a372a2818231a821a321a3602150813021303210a287a1877385a164825380536352615275327132a861502165b061b0215021305310321061b57385a1647532b051502165b061b0a16021502130532032107385b0518051502121505310))).map Grid.toRows)
private def box23072_5_gram8_run0 : Option (Grid 12) := box23072_5_gram8_run0Rows.map Grid.ofRows
private theorem box23072_5_gram8_run0_eq : (box23072_5_gram7_left.bind (run row23072Orientation.signs 32 0x21a3a273a372a2818231a821a321a3602150813021303210a287a1877385a164825380536352615275327132a861502165b061b0215021305310321061b57385a1647532b051502165b061b0a16021502130532032107385b0518051502121505310)) = box23072_5_gram8_run0 := by decide +kernel

private def box23072_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_5_gram8_run0.bind (run row23072Orientation.signs 17 0x21a3a273a372a2818231a821a321a3602150813021303210a287a1877385a1648253))).map Grid.toRows)
private def box23072_5_gram8_run32 : Option (Grid 12) := box23072_5_gram8_run32Rows.map Grid.ofRows
private theorem box23072_5_gram8_run32_eq : (box23072_5_gram8_run0.bind (run row23072Orientation.signs 17 0x21a3a273a372a2818231a821a321a3602150813021303210a287a1877385a1648253)) = box23072_5_gram8_run32 := by decide +kernel

private theorem box23072_5_gram8_run : box23072_5_gram7_left.bind (run row23072Orientation.signs 49 0x21a3a273a372a2818231a821a321a3602150813021303210a287a1877385a164825380536352615275327132a861502165b061b0215021305310321061b57385a1647532b051502165b061b0a16021502130532032107385b0518051502121505310) = box23072_5_gram8_run32 :=
  run_from_eq row23072Orientation.signs 32 17 0x21a3a273a372a2818231a821a321a3602150813021303210a287a1877385a164825380536352615275327132a861502165b061b0215021305310321061b57385a1647532b051502165b061b0a16021502130532032107385b0518051502121505310 box23072_5_gram8_run0_eq (box23072_5_gram8_run32_eq)

def box23072_5_gram8 : Tree 12 := .close 49 0x21a3a273a372a2818231a821a321a3602150813021303210a287a1877385a164825380536352615275327132a861502165b061b0215021305310321061b57385a1647532b051502165b061b0a16021502130532032107385b0518051502121505310
private theorem box23072_5_gram8_checked : box23072_5_gram8.checkToFrom row23072Orientation.signs (fun _ => false) box23072_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box23072_5_gram8_run (by decide +kernel)

private theorem box23072_5_gram9_run : box23072_5_gram7_right.bind (run row23072Orientation.signs 0 0x0) = box23072_5_gram7_right :=
  run_from_zero row23072Orientation.signs 0 box23072_5_gram7_right

private def box23072_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_5_gram7_right 0 0 1 11 (89116408366095) false).map Grid.toRows)
private def box23072_5_gram9_left : Option (Grid 12) := box23072_5_gram9_leftRows.map Grid.ofRows
private theorem box23072_5_gram9_left_eq : splitChild? row23072Orientation.signs box23072_5_gram7_right 0 0 1 11 (89116408366095) false = box23072_5_gram9_left := by decide +kernel

private def box23072_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_5_gram7_right 0 0 1 11 (89116408366095) true).map Grid.toRows)
private def box23072_5_gram9_right : Option (Grid 12) := box23072_5_gram9_rightRows.map Grid.ofRows
private theorem box23072_5_gram9_right_eq : splitChild? row23072Orientation.signs box23072_5_gram7_right 0 0 1 11 (89116408366095) true = box23072_5_gram9_right := by decide +kernel

private def box23072_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_5_gram9_left.bind (run row23072Orientation.signs 6 0xa5b1a16461b0a16061b5b051))).map Grid.toRows)
private def box23072_5_gram10_run0 : Option (Grid 12) := box23072_5_gram10_run0Rows.map Grid.ofRows
private theorem box23072_5_gram10_run0_eq : (box23072_5_gram9_left.bind (run row23072Orientation.signs 6 0xa5b1a16461b0a16061b5b051)) = box23072_5_gram10_run0 := by decide +kernel

private theorem box23072_5_gram10_run : box23072_5_gram9_left.bind (run row23072Orientation.signs 6 0xa5b1a16461b0a16061b5b051) = box23072_5_gram10_run0 :=
  box23072_5_gram10_run0_eq

private def box23072_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_5_gram10_run0 0 0 0 5 (184471777903999) false).map Grid.toRows)
private def box23072_5_gram10_left : Option (Grid 12) := box23072_5_gram10_leftRows.map Grid.ofRows
private theorem box23072_5_gram10_left_eq : splitChild? row23072Orientation.signs box23072_5_gram10_run0 0 0 0 5 (184471777903999) false = box23072_5_gram10_left := by decide +kernel

private def box23072_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_5_gram10_run0 0 0 0 5 (184471777903999) true).map Grid.toRows)
private def box23072_5_gram10_right : Option (Grid 12) := box23072_5_gram10_rightRows.map Grid.ofRows
private theorem box23072_5_gram10_right_eq : splitChild? row23072Orientation.signs box23072_5_gram10_run0 0 0 0 5 (184471777903999) true = box23072_5_gram10_right := by decide +kernel

private def box23072_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_5_gram10_left.bind (run row23072Orientation.signs 27 0xba81a871a851a54181baa1b8a187a164715354b1a86161b0b4906490b960712061b573857053605265b0213032107032b05121505310))).map Grid.toRows)
private def box23072_5_gram11_run0 : Option (Grid 12) := box23072_5_gram11_run0Rows.map Grid.ofRows
private theorem box23072_5_gram11_run0_eq : (box23072_5_gram10_left.bind (run row23072Orientation.signs 27 0xba81a871a851a54181baa1b8a187a164715354b1a86161b0b4906490b960712061b573857053605265b0213032107032b05121505310)) = box23072_5_gram11_run0 := by decide +kernel

private theorem box23072_5_gram11_run : box23072_5_gram10_left.bind (run row23072Orientation.signs 27 0xba81a871a851a54181baa1b8a187a164715354b1a86161b0b4906490b960712061b573857053605265b0213032107032b05121505310) = box23072_5_gram11_run0 :=
  box23072_5_gram11_run0_eq

def box23072_5_gram11 : Tree 12 := .close 27 0xba81a871a851a54181baa1b8a187a164715354b1a86161b0b4906490b960712061b573857053605265b0213032107032b05121505310
private theorem box23072_5_gram11_checked : box23072_5_gram11.checkToFrom row23072Orientation.signs (fun _ => false) box23072_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box23072_5_gram11_run (by decide +kernel)

private def box23072_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_5_gram10_right.bind (run row23072Orientation.signs 9 0x41baa1b8a8b1a861a16461b0b490b960b051))).map Grid.toRows)
private def box23072_5_gram12_run0 : Option (Grid 12) := box23072_5_gram12_run0Rows.map Grid.ofRows
private theorem box23072_5_gram12_run0_eq : (box23072_5_gram10_right.bind (run row23072Orientation.signs 9 0x41baa1b8a8b1a861a16461b0b490b960b051)) = box23072_5_gram12_run0 := by decide +kernel

private theorem box23072_5_gram12_run : box23072_5_gram10_right.bind (run row23072Orientation.signs 9 0x41baa1b8a8b1a861a16461b0b490b960b051) = box23072_5_gram12_run0 :=
  box23072_5_gram12_run0_eq

def box23072_5_gram12 : Tree 12 := .close 9 0x41baa1b8a8b1a861a16461b0b490b960b051
private theorem box23072_5_gram12_checked : box23072_5_gram12.checkToFrom row23072Orientation.signs (fun _ => false) box23072_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box23072_5_gram12_run (by decide +kernel)

def box23072_5_gram10 : Tree 12 := .split 6 0xa5b1a16461b0a16061b5b051 0 5 (184471777903999) box23072_5_gram11 box23072_5_gram12
private theorem box23072_5_gram10_checked : box23072_5_gram10.checkToFrom row23072Orientation.signs (fun _ => false) box23072_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box23072_5_gram10_run box23072_5_gram10_left_eq box23072_5_gram10_right_eq box23072_5_gram11_checked box23072_5_gram12_checked

private def box23072_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_5_gram9_right.bind (run row23072Orientation.signs 8 0xa16461b5651054b161b0b460a160b051))).map Grid.toRows)
private def box23072_5_gram13_run0 : Option (Grid 12) := box23072_5_gram13_run0Rows.map Grid.ofRows
private theorem box23072_5_gram13_run0_eq : (box23072_5_gram9_right.bind (run row23072Orientation.signs 8 0xa16461b5651054b161b0b460a160b051)) = box23072_5_gram13_run0 := by decide +kernel

private theorem box23072_5_gram13_run : box23072_5_gram9_right.bind (run row23072Orientation.signs 8 0xa16461b5651054b161b0b460a160b051) = box23072_5_gram13_run0 :=
  box23072_5_gram13_run0_eq

private def box23072_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_5_gram13_run0 0 0 0 5 (184471777903999) false).map Grid.toRows)
private def box23072_5_gram13_left : Option (Grid 12) := box23072_5_gram13_leftRows.map Grid.ofRows
private theorem box23072_5_gram13_left_eq : splitChild? row23072Orientation.signs box23072_5_gram13_run0 0 0 0 5 (184471777903999) false = box23072_5_gram13_left := by decide +kernel

private def box23072_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_5_gram13_run0 0 0 0 5 (184471777903999) true).map Grid.toRows)
private def box23072_5_gram13_right : Option (Grid 12) := box23072_5_gram13_rightRows.map Grid.ofRows
private theorem box23072_5_gram13_right_eq : splitChild? row23072Orientation.signs box23072_5_gram13_run0 0 0 0 5 (184471777903999) true = box23072_5_gram13_right := by decide +kernel

private def box23072_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_5_gram13_left.bind (run row23072Orientation.signs 32 0xa1b8a185a875a5737532a5b1a321a3b021303210a3b8a287a1877385a164825371537532a861b35161b0649021307120b310321061b57385705365b260527032b251b051215065405310))).map Grid.toRows)
private def box23072_5_gram14_run0 : Option (Grid 12) := box23072_5_gram14_run0Rows.map Grid.ofRows
private theorem box23072_5_gram14_run0_eq : (box23072_5_gram13_left.bind (run row23072Orientation.signs 32 0xa1b8a185a875a5737532a5b1a321a3b021303210a3b8a287a1877385a164825371537532a861b35161b0649021307120b310321061b57385705365b260527032b251b051215065405310)) = box23072_5_gram14_run0 := by decide +kernel

private def box23072_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_5_gram14_run0.bind (run row23072Orientation.signs 5 0xa1b8a185a875a5737532))).map Grid.toRows)
private def box23072_5_gram14_run32 : Option (Grid 12) := box23072_5_gram14_run32Rows.map Grid.ofRows
private theorem box23072_5_gram14_run32_eq : (box23072_5_gram14_run0.bind (run row23072Orientation.signs 5 0xa1b8a185a875a5737532)) = box23072_5_gram14_run32 := by decide +kernel

private theorem box23072_5_gram14_run : box23072_5_gram13_left.bind (run row23072Orientation.signs 37 0xa1b8a185a875a5737532a5b1a321a3b021303210a3b8a287a1877385a164825371537532a861b35161b0649021307120b310321061b57385705365b260527032b251b051215065405310) = box23072_5_gram14_run32 :=
  run_from_eq row23072Orientation.signs 32 5 0xa1b8a185a875a5737532a5b1a321a3b021303210a3b8a287a1877385a164825371537532a861b35161b0649021307120b310321061b57385705365b260527032b251b051215065405310 box23072_5_gram14_run0_eq (box23072_5_gram14_run32_eq)

def box23072_5_gram14 : Tree 12 := .close 37 0xa1b8a185a875a5737532a5b1a321a3b021303210a3b8a287a1877385a164825371537532a861b35161b0649021307120b310321061b57385705365b260527032b251b051215065405310
private theorem box23072_5_gram14_checked : box23072_5_gram14.checkToFrom row23072Orientation.signs (fun _ => false) box23072_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box23072_5_gram14_run (by decide +kernel)

private def box23072_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_5_gram13_right.bind (run row23072Orientation.signs 32 0xa352a5b885a753a7a587a38773a5738575a3a573a273a8b1a5b1a821a32182a7a164a273a253a132a321321061b5a273a253a5b1a321a3b06510a3b8a287a16482532153a86161b0321061b573852153b351b051215065105310))).map Grid.toRows)
private def box23072_5_gram15_run0 : Option (Grid 12) := box23072_5_gram15_run0Rows.map Grid.ofRows
private theorem box23072_5_gram15_run0_eq : (box23072_5_gram13_right.bind (run row23072Orientation.signs 32 0xa352a5b885a753a7a587a38773a5738575a3a573a273a8b1a5b1a821a32182a7a164a273a253a132a321321061b5a273a253a5b1a321a3b06510a3b8a287a16482532153a86161b0321061b573852153b351b051215065105310)) = box23072_5_gram15_run0 := by decide +kernel

private def box23072_5_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_5_gram15_run0.bind (run row23072Orientation.signs 13 0xa352a5b885a753a7a587a38773a5738575a3a573a273a8b1a5b1))).map Grid.toRows)
private def box23072_5_gram15_run32 : Option (Grid 12) := box23072_5_gram15_run32Rows.map Grid.ofRows
private theorem box23072_5_gram15_run32_eq : (box23072_5_gram15_run0.bind (run row23072Orientation.signs 13 0xa352a5b885a753a7a587a38773a5738575a3a573a273a8b1a5b1)) = box23072_5_gram15_run32 := by decide +kernel

private theorem box23072_5_gram15_run : box23072_5_gram13_right.bind (run row23072Orientation.signs 45 0xa352a5b885a753a7a587a38773a5738575a3a573a273a8b1a5b1a821a32182a7a164a273a253a132a321321061b5a273a253a5b1a321a3b06510a3b8a287a16482532153a86161b0321061b573852153b351b051215065105310) = box23072_5_gram15_run32 :=
  run_from_eq row23072Orientation.signs 32 13 0xa352a5b885a753a7a587a38773a5738575a3a573a273a8b1a5b1a821a32182a7a164a273a253a132a321321061b5a273a253a5b1a321a3b06510a3b8a287a16482532153a86161b0321061b573852153b351b051215065105310 box23072_5_gram15_run0_eq (box23072_5_gram15_run32_eq)

def box23072_5_gram15 : Tree 12 := .close 45 0xa352a5b885a753a7a587a38773a5738575a3a573a273a8b1a5b1a821a32182a7a164a273a253a132a321321061b5a273a253a5b1a321a3b06510a3b8a287a16482532153a86161b0321061b573852153b351b051215065105310
private theorem box23072_5_gram15_checked : box23072_5_gram15.checkToFrom row23072Orientation.signs (fun _ => false) box23072_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box23072_5_gram15_run (by decide +kernel)

def box23072_5_gram13 : Tree 12 := .split 8 0xa16461b5651054b161b0b460a160b051 0 5 (184471777903999) box23072_5_gram14 box23072_5_gram15
private theorem box23072_5_gram13_checked : box23072_5_gram13.checkToFrom row23072Orientation.signs (fun _ => false) box23072_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box23072_5_gram13_run box23072_5_gram13_left_eq box23072_5_gram13_right_eq box23072_5_gram14_checked box23072_5_gram15_checked

def box23072_5_gram9 : Tree 12 := .split 0 0x0 1 11 (89116408366095) box23072_5_gram10 box23072_5_gram13
private theorem box23072_5_gram9_checked : box23072_5_gram9.checkToFrom row23072Orientation.signs (fun _ => false) box23072_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box23072_5_gram9_run box23072_5_gram9_left_eq box23072_5_gram9_right_eq box23072_5_gram10_checked box23072_5_gram13_checked

def box23072_5_gram7 : Tree 12 := .split 1 0x61b5 0 5 (162939057227888) box23072_5_gram8 box23072_5_gram9
private theorem box23072_5_gram7_checked : box23072_5_gram7.checkToFrom row23072Orientation.signs (fun _ => false) box23072_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box23072_5_gram7_run box23072_5_gram7_left_eq box23072_5_gram7_right_eq box23072_5_gram8_checked box23072_5_gram9_checked

def box23072_5_gram1 : Tree 12 := .split 14 0x50212130321021532130321021532130321021532130321021532130 1 11 (65738790323292) box23072_5_gram2 box23072_5_gram7
private theorem box23072_5_gram1_checked : box23072_5_gram1.checkToFrom row23072Orientation.signs (fun _ => false) box23072_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box23072_5_gram1_run box23072_5_gram1_left_eq box23072_5_gram1_right_eq box23072_5_gram2_checked box23072_5_gram7_checked

private def box23072_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_5_gram0_right.bind (run row23072Orientation.signs 13 0x2153502121303210215321303210215321303210215321303210))).map Grid.toRows)
private def box23072_5_gram16_run0 : Option (Grid 12) := box23072_5_gram16_run0Rows.map Grid.ofRows
private theorem box23072_5_gram16_run0_eq : (box23072_5_gram0_right.bind (run row23072Orientation.signs 13 0x2153502121303210215321303210215321303210215321303210)) = box23072_5_gram16_run0 := by decide +kernel

private theorem box23072_5_gram16_run : box23072_5_gram0_right.bind (run row23072Orientation.signs 13 0x2153502121303210215321303210215321303210215321303210) = box23072_5_gram16_run0 :=
  box23072_5_gram16_run0_eq

private def box23072_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_5_gram16_run0 0 0 1 11 (159249262494504) false).map Grid.toRows)
private def box23072_5_gram16_left : Option (Grid 12) := box23072_5_gram16_leftRows.map Grid.ofRows
private theorem box23072_5_gram16_left_eq : splitChild? row23072Orientation.signs box23072_5_gram16_run0 0 0 1 11 (159249262494504) false = box23072_5_gram16_left := by decide +kernel

private def box23072_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_5_gram16_run0 0 0 1 11 (159249262494504) true).map Grid.toRows)
private def box23072_5_gram16_right : Option (Grid 12) := box23072_5_gram16_rightRows.map Grid.ofRows
private theorem box23072_5_gram16_right_eq : splitChild? row23072Orientation.signs box23072_5_gram16_run0 0 0 1 11 (159249262494504) true = box23072_5_gram16_right := by decide +kernel

private def box23072_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_5_gram16_left.bind (run row23072Orientation.signs 6 0x54b161b0b460a16061b5b051))).map Grid.toRows)
private def box23072_5_gram17_run0 : Option (Grid 12) := box23072_5_gram17_run0Rows.map Grid.ofRows
private theorem box23072_5_gram17_run0_eq : (box23072_5_gram16_left.bind (run row23072Orientation.signs 6 0x54b161b0b460a16061b5b051)) = box23072_5_gram17_run0 := by decide +kernel

private theorem box23072_5_gram17_run : box23072_5_gram16_left.bind (run row23072Orientation.signs 6 0x54b161b0b460a16061b5b051) = box23072_5_gram17_run0 :=
  box23072_5_gram17_run0_eq

private def box23072_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_5_gram17_run0 0 0 0 5 (162939057227888) false).map Grid.toRows)
private def box23072_5_gram17_left : Option (Grid 12) := box23072_5_gram17_leftRows.map Grid.ofRows
private theorem box23072_5_gram17_left_eq : splitChild? row23072Orientation.signs box23072_5_gram17_run0 0 0 0 5 (162939057227888) false = box23072_5_gram17_left := by decide +kernel

private def box23072_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_5_gram17_run0 0 0 0 5 (162939057227888) true).map Grid.toRows)
private def box23072_5_gram17_right : Option (Grid 12) := box23072_5_gram17_rightRows.map Grid.ofRows
private theorem box23072_5_gram17_right_eq : splitChild? row23072Orientation.signs box23072_5_gram17_run0 0 0 0 5 (162939057227888) true = box23072_5_gram17_right := by decide +kernel

private def box23072_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_5_gram17_left.bind (run row23072Orientation.signs 32 0xa072a281a871a861a2612130712061203210a287a187a164a064825371536052a8614061502161b064902150213053207120321061b5a164705365b2706261526052b251b051502121506540))).map Grid.toRows)
private def box23072_5_gram18_run0 : Option (Grid 12) := box23072_5_gram18_run0Rows.map Grid.ofRows
private theorem box23072_5_gram18_run0_eq : (box23072_5_gram17_left.bind (run row23072Orientation.signs 32 0xa072a281a871a861a2612130712061203210a287a187a164a064825371536052a8614061502161b064902150213053207120321061b5a164705365b2706261526052b251b051502121506540)) = box23072_5_gram18_run0 := by decide +kernel

private def box23072_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_5_gram18_run0.bind (run row23072Orientation.signs 6 0xa072a281a871a861a2612130))).map Grid.toRows)
private def box23072_5_gram18_run32 : Option (Grid 12) := box23072_5_gram18_run32Rows.map Grid.ofRows
private theorem box23072_5_gram18_run32_eq : (box23072_5_gram18_run0.bind (run row23072Orientation.signs 6 0xa072a281a871a861a2612130)) = box23072_5_gram18_run32 := by decide +kernel

private theorem box23072_5_gram18_run : box23072_5_gram17_left.bind (run row23072Orientation.signs 38 0xa072a281a871a861a2612130712061203210a287a187a164a064825371536052a8614061502161b064902150213053207120321061b5a164705365b2706261526052b251b051502121506540) = box23072_5_gram18_run32 :=
  run_from_eq row23072Orientation.signs 32 6 0xa072a281a871a861a2612130712061203210a287a187a164a064825371536052a8614061502161b064902150213053207120321061b5a164705365b2706261526052b251b051502121506540 box23072_5_gram18_run0_eq (box23072_5_gram18_run32_eq)

def box23072_5_gram18 : Tree 12 := .close 38 0xa072a281a871a861a2612130712061203210a287a187a164a064825371536052a8614061502161b064902150213053207120321061b5a164705365b2706261526052b251b051502121506540
private theorem box23072_5_gram18_checked : box23072_5_gram18.checkToFrom row23072Orientation.signs (fun _ => false) box23072_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box23072_5_gram18_run (by decide +kernel)

private def box23072_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_5_gram17_right.bind (run row23072Orientation.signs 9 0xa164825361b52153651061b0b460b0515310))).map Grid.toRows)
private def box23072_5_gram19_run0 : Option (Grid 12) := box23072_5_gram19_run0Rows.map Grid.ofRows
private theorem box23072_5_gram19_run0_eq : (box23072_5_gram17_right.bind (run row23072Orientation.signs 9 0xa164825361b52153651061b0b460b0515310)) = box23072_5_gram19_run0 := by decide +kernel

private theorem box23072_5_gram19_run : box23072_5_gram17_right.bind (run row23072Orientation.signs 9 0xa164825361b52153651061b0b460b0515310) = box23072_5_gram19_run0 :=
  box23072_5_gram19_run0_eq

private def box23072_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_5_gram19_run0 0 0 1 11 (135871644451701) false).map Grid.toRows)
private def box23072_5_gram19_left : Option (Grid 12) := box23072_5_gram19_leftRows.map Grid.ofRows
private theorem box23072_5_gram19_left_eq : splitChild? row23072Orientation.signs box23072_5_gram19_run0 0 0 1 11 (135871644451701) false = box23072_5_gram19_left := by decide +kernel

private def box23072_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_5_gram19_run0 0 0 1 11 (135871644451701) true).map Grid.toRows)
private def box23072_5_gram19_right : Option (Grid 12) := box23072_5_gram19_rightRows.map Grid.ofRows
private theorem box23072_5_gram19_right_eq : splitChild? row23072Orientation.signs box23072_5_gram19_run0 0 0 1 11 (135871644451701) true = box23072_5_gram19_right := by decide +kernel

private def box23072_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_5_gram19_left.bind (run row23072Orientation.signs 32 0x76217640761074ba71bab7a861a886a7a185a875a164706476a2a5b174614061a851a587a287a1b561b576a2a5b1a8616510a587a287a164a86161b0b46061b5b051))).map Grid.toRows)
private def box23072_5_gram20_run0 : Option (Grid 12) := box23072_5_gram20_run0Rows.map Grid.ofRows
private theorem box23072_5_gram20_run0_eq : (box23072_5_gram19_left.bind (run row23072Orientation.signs 32 0x76217640761074ba71bab7a861a886a7a185a875a164706476a2a5b174614061a851a587a287a1b561b576a2a5b1a8616510a587a287a164a86161b0b46061b5b051)) = box23072_5_gram20_run0 := by decide +kernel

private def box23072_5_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_5_gram20_run0.bind (run row23072Orientation.signs 1 0x7621))).map Grid.toRows)
private def box23072_5_gram20_run32 : Option (Grid 12) := box23072_5_gram20_run32Rows.map Grid.ofRows
private theorem box23072_5_gram20_run32_eq : (box23072_5_gram20_run0.bind (run row23072Orientation.signs 1 0x7621)) = box23072_5_gram20_run32 := by decide +kernel

private theorem box23072_5_gram20_run : box23072_5_gram19_left.bind (run row23072Orientation.signs 33 0x76217640761074ba71bab7a861a886a7a185a875a164706476a2a5b174614061a851a587a287a1b561b576a2a5b1a8616510a587a287a164a86161b0b46061b5b051) = box23072_5_gram20_run32 :=
  run_from_eq row23072Orientation.signs 32 1 0x76217640761074ba71bab7a861a886a7a185a875a164706476a2a5b174614061a851a587a287a1b561b576a2a5b1a8616510a587a287a164a86161b0b46061b5b051 box23072_5_gram20_run0_eq (box23072_5_gram20_run32_eq)

def box23072_5_gram20 : Tree 12 := .close 33 0x76217640761074ba71bab7a861a886a7a185a875a164706476a2a5b174614061a851a587a287a1b561b576a2a5b1a8616510a587a287a164a86161b0b46061b5b051
private theorem box23072_5_gram20_checked : box23072_5_gram20.checkToFrom row23072Orientation.signs (fun _ => false) box23072_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box23072_5_gram20_run (by decide +kernel)

private def box23072_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_5_gram19_right.bind (run row23072Orientation.signs 30 0xa18781a571a5a185a87571a4a5b17461a587a18761b5a164716465b276a2a861746161b074ba71baa287a1b561b5b753b25365b2a861b351b251b051))).map Grid.toRows)
private def box23072_5_gram21_run0 : Option (Grid 12) := box23072_5_gram21_run0Rows.map Grid.ofRows
private theorem box23072_5_gram21_run0_eq : (box23072_5_gram19_right.bind (run row23072Orientation.signs 30 0xa18781a571a5a185a87571a4a5b17461a587a18761b5a164716465b276a2a861746161b074ba71baa287a1b561b5b753b25365b2a861b351b251b051)) = box23072_5_gram21_run0 := by decide +kernel

private theorem box23072_5_gram21_run : box23072_5_gram19_right.bind (run row23072Orientation.signs 30 0xa18781a571a5a185a87571a4a5b17461a587a18761b5a164716465b276a2a861746161b074ba71baa287a1b561b5b753b25365b2a861b351b251b051) = box23072_5_gram21_run0 :=
  box23072_5_gram21_run0_eq

def box23072_5_gram21 : Tree 12 := .close 30 0xa18781a571a5a185a87571a4a5b17461a587a18761b5a164716465b276a2a861746161b074ba71baa287a1b561b5b753b25365b2a861b351b251b051
private theorem box23072_5_gram21_checked : box23072_5_gram21.checkToFrom row23072Orientation.signs (fun _ => false) box23072_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box23072_5_gram21_run (by decide +kernel)

def box23072_5_gram19 : Tree 12 := .split 9 0xa164825361b52153651061b0b460b0515310 1 11 (135871644451701) box23072_5_gram20 box23072_5_gram21
private theorem box23072_5_gram19_checked : box23072_5_gram19.checkToFrom row23072Orientation.signs (fun _ => false) box23072_5_gram17_right = true :=
  Tree.checkToFrom_split_eq box23072_5_gram19_run box23072_5_gram19_left_eq box23072_5_gram19_right_eq box23072_5_gram20_checked box23072_5_gram21_checked

def box23072_5_gram17 : Tree 12 := .split 6 0x54b161b0b460a16061b5b051 0 5 (162939057227888) box23072_5_gram18 box23072_5_gram19
private theorem box23072_5_gram17_checked : box23072_5_gram17.checkToFrom row23072Orientation.signs (fun _ => false) box23072_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box23072_5_gram17_run box23072_5_gram17_left_eq box23072_5_gram17_right_eq box23072_5_gram18_checked box23072_5_gram19_checked

private def box23072_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_5_gram16_right.bind (run row23072Orientation.signs 26 0x764074ba40767064b751b45176215476716474ba61b571a4a16465b261b26152b46074baa1b5b753b25365b2b451b351b251b051))).map Grid.toRows)
private def box23072_5_gram22_run0 : Option (Grid 12) := box23072_5_gram22_run0Rows.map Grid.ofRows
private theorem box23072_5_gram22_run0_eq : (box23072_5_gram16_right.bind (run row23072Orientation.signs 26 0x764074ba40767064b751b45176215476716474ba61b571a4a16465b261b26152b46074baa1b5b753b25365b2b451b351b251b051)) = box23072_5_gram22_run0 := by decide +kernel

private theorem box23072_5_gram22_run : box23072_5_gram16_right.bind (run row23072Orientation.signs 26 0x764074ba40767064b751b45176215476716474ba61b571a4a16465b261b26152b46074baa1b5b753b25365b2b451b351b251b051) = box23072_5_gram22_run0 :=
  box23072_5_gram22_run0_eq

def box23072_5_gram22 : Tree 12 := .close 26 0x764074ba40767064b751b45176215476716474ba61b571a4a16465b261b26152b46074baa1b5b753b25365b2b451b351b251b051
private theorem box23072_5_gram22_checked : box23072_5_gram22.checkToFrom row23072Orientation.signs (fun _ => false) box23072_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box23072_5_gram22_run (by decide +kernel)

def box23072_5_gram16 : Tree 12 := .split 13 0x2153502121303210215321303210215321303210215321303210 1 11 (159249262494504) box23072_5_gram17 box23072_5_gram22
private theorem box23072_5_gram16_checked : box23072_5_gram16.checkToFrom row23072Orientation.signs (fun _ => false) box23072_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box23072_5_gram16_run box23072_5_gram16_left_eq box23072_5_gram16_right_eq box23072_5_gram17_checked box23072_5_gram22_checked

def box23072_5_gram0 : Tree 12 := .split 9 0x74607185718365727385a06476a2a0626490 1 11 (112494026408898) box23072_5_gram1 box23072_5_gram16
private theorem box23072_5_gram0_checked : box23072_5_gram0.checkToFrom row23072Orientation.signs (fun _ => false) box23072_5_start = true :=
  Tree.checkToFrom_split_eq box23072_5_gram0_run box23072_5_gram0_left_eq box23072_5_gram0_right_eq box23072_5_gram1_checked box23072_5_gram16_checked

def box23072_5 : CoherenceTree 12 := .box box23072_5_gram0

theorem box23072_5_checked : box23072_5.withAngles row23072Pattern row23072Orientation.signs row23072Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23072Pattern) (s := row23072Orientation.signs) (cuts := row23072Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box23072_5_gram0)
    box23072_5_start_eq box23072_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
