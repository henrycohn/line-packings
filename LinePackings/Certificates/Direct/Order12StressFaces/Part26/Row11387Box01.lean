module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11387 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11387_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11387Pattern row11387Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box11387_1_start : Option (Grid 12) := box11387_1_startRows.map Grid.ofRows
private theorem box11387_1_start_eq : (some (angleStart row11387Pattern row11387Cuts (204157319045446, 204526754952379))) = box11387_1_start := by decide +kernel

private def box11387_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_1_start.bind (run row11387Orientation.signs 7 0xa184648361838143a06260324381))).map Grid.toRows)
private def box11387_1_gram0_run0 : Option (Grid 12) := box11387_1_gram0_run0Rows.map Grid.ofRows
private theorem box11387_1_gram0_run0_eq : (box11387_1_start.bind (run row11387Orientation.signs 7 0xa184648361838143a06260324381)) = box11387_1_gram0_run0 := by decide +kernel

private theorem box11387_1_gram0_run : box11387_1_start.bind (run row11387Orientation.signs 7 0xa184648361838143a06260324381) = box11387_1_gram0_run0 :=
  box11387_1_gram0_run0_eq

private def box11387_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_1_gram0_run0 0 0 0 5 (109603744591009) false).map Grid.toRows)
private def box11387_1_gram0_left : Option (Grid 12) := box11387_1_gram0_leftRows.map Grid.ofRows
private theorem box11387_1_gram0_left_eq : splitChild? row11387Orientation.signs box11387_1_gram0_run0 0 0 0 5 (109603744591009) false = box11387_1_gram0_left := by decide +kernel

private def box11387_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_1_gram0_run0 0 0 0 5 (109603744591009) true).map Grid.toRows)
private def box11387_1_gram0_right : Option (Grid 12) := box11387_1_gram0_rightRows.map Grid.ofRows
private theorem box11387_1_gram0_right_eq : splitChild? row11387Orientation.signs box11387_1_gram0_run0 0 0 0 5 (109603744591009) true = box11387_1_gram0_right := by decide +kernel

private theorem box11387_1_gram1_run : box11387_1_gram0_left.bind (run row11387Orientation.signs 0 0x0) = box11387_1_gram0_left :=
  run_from_zero row11387Orientation.signs 0 box11387_1_gram0_left

private def box11387_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_1_gram0_left 0 0 3 5 (-110066802163414) false).map Grid.toRows)
private def box11387_1_gram1_left : Option (Grid 12) := box11387_1_gram1_leftRows.map Grid.ofRows
private theorem box11387_1_gram1_left_eq : splitChild? row11387Orientation.signs box11387_1_gram0_left 0 0 3 5 (-110066802163414) false = box11387_1_gram1_left := by decide +kernel

private def box11387_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_1_gram0_left 0 0 3 5 (-110066802163414) true).map Grid.toRows)
private def box11387_1_gram1_right : Option (Grid 12) := box11387_1_gram1_rightRows.map Grid.ofRows
private theorem box11387_1_gram1_right_eq : splitChild? row11387Orientation.signs box11387_1_gram0_left 0 0 3 5 (-110066802163414) true = box11387_1_gram1_right := by decide +kernel

private def box11387_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_1_gram1_left.bind (run row11387Orientation.signs 19 0x3241403121304320324140312130432032414031213032412130432032414031213032a54253))).map Grid.toRows)
private def box11387_1_gram2_run0 : Option (Grid 12) := box11387_1_gram2_run0Rows.map Grid.ofRows
private theorem box11387_1_gram2_run0_eq : (box11387_1_gram1_left.bind (run row11387Orientation.signs 19 0x3241403121304320324140312130432032414031213032412130432032414031213032a54253)) = box11387_1_gram2_run0 := by decide +kernel

private theorem box11387_1_gram2_run : box11387_1_gram1_left.bind (run row11387Orientation.signs 19 0x3241403121304320324140312130432032414031213032412130432032414031213032a54253) = box11387_1_gram2_run0 :=
  box11387_1_gram2_run0_eq

private def box11387_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_1_gram2_run0 0 0 0 5 (62142239410324) false).map Grid.toRows)
private def box11387_1_gram2_left : Option (Grid 12) := box11387_1_gram2_leftRows.map Grid.ofRows
private theorem box11387_1_gram2_left_eq : splitChild? row11387Orientation.signs box11387_1_gram2_run0 0 0 0 5 (62142239410324) false = box11387_1_gram2_left := by decide +kernel

private def box11387_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_1_gram2_run0 0 0 0 5 (62142239410324) true).map Grid.toRows)
private def box11387_1_gram2_right : Option (Grid 12) := box11387_1_gram2_rightRows.map Grid.ofRows
private theorem box11387_1_gram2_right_eq : splitChild? row11387Orientation.signs box11387_1_gram2_run0 0 0 0 5 (62142239410324) true = box11387_1_gram2_right := by decide +kernel

private def box11387_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_1_gram2_left.bind (run row11387Orientation.signs 32 0x61a881a681638143a1526132436121305120321061a88163216361322130321061a8816321638143613243612130321061a881638143a1526432613221304320512042103210645265324031613021304320321060324031215021304320))).map Grid.toRows)
private def box11387_1_gram3_run0 : Option (Grid 12) := box11387_1_gram3_run0Rows.map Grid.ofRows
private theorem box11387_1_gram3_run0_eq : (box11387_1_gram2_left.bind (run row11387Orientation.signs 32 0x61a881a681638143a1526132436121305120321061a88163216361322130321061a8816321638143613243612130321061a881638143a1526432613221304320512042103210645265324031613021304320321060324031215021304320)) = box11387_1_gram3_run0 := by decide +kernel

private def box11387_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_1_gram3_run0.bind (run row11387Orientation.signs 15 0x61a881a681638143a1526132436121305120321061a88163216361322130))).map Grid.toRows)
private def box11387_1_gram3_run32 : Option (Grid 12) := box11387_1_gram3_run32Rows.map Grid.ofRows
private theorem box11387_1_gram3_run32_eq : (box11387_1_gram3_run0.bind (run row11387Orientation.signs 15 0x61a881a681638143a1526132436121305120321061a88163216361322130)) = box11387_1_gram3_run32 := by decide +kernel

private theorem box11387_1_gram3_run : box11387_1_gram2_left.bind (run row11387Orientation.signs 47 0x61a881a681638143a1526132436121305120321061a88163216361322130321061a8816321638143613243612130321061a881638143a1526432613221304320512042103210645265324031613021304320321060324031215021304320) = box11387_1_gram3_run32 :=
  run_from_eq row11387Orientation.signs 32 15 0x61a881a681638143a1526132436121305120321061a88163216361322130321061a8816321638143613243612130321061a881638143a1526432613221304320512042103210645265324031613021304320321060324031215021304320 box11387_1_gram3_run0_eq (box11387_1_gram3_run32_eq)

def box11387_1_gram3 : Tree 12 := .close 47 0x61a881a681638143a1526132436121305120321061a88163216361322130321061a8816321638143613243612130321061a881638143a1526432613221304320512042103210645265324031613021304320321060324031215021304320
private theorem box11387_1_gram3_checked : box11387_1_gram3.checkToFrom row11387Orientation.signs (fun _ => false) box11387_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box11387_1_gram3_run (by decide +kernel)

private def box11387_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_1_gram2_right.bind (run row11387Orientation.signs 32 0x703232a170a1a731a721a32132402140a1302130a3104310a783a031a150a3403240a052a031403142504310a085a38487534053a452a152403143504250513021305310))).map Grid.toRows)
private def box11387_1_gram4_run0 : Option (Grid 12) := box11387_1_gram4_run0Rows.map Grid.ofRows
private theorem box11387_1_gram4_run0_eq : (box11387_1_gram2_right.bind (run row11387Orientation.signs 32 0x703232a170a1a731a721a32132402140a1302130a3104310a783a031a150a3403240a052a031403142504310a085a38487534053a452a152403143504250513021305310)) = box11387_1_gram4_run0 := by decide +kernel

private def box11387_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_1_gram4_run0.bind (run row11387Orientation.signs 2 0x703232a1))).map Grid.toRows)
private def box11387_1_gram4_run32 : Option (Grid 12) := box11387_1_gram4_run32Rows.map Grid.ofRows
private theorem box11387_1_gram4_run32_eq : (box11387_1_gram4_run0.bind (run row11387Orientation.signs 2 0x703232a1)) = box11387_1_gram4_run32 := by decide +kernel

private theorem box11387_1_gram4_run : box11387_1_gram2_right.bind (run row11387Orientation.signs 34 0x703232a170a1a731a721a32132402140a1302130a3104310a783a031a150a3403240a052a031403142504310a085a38487534053a452a152403143504250513021305310) = box11387_1_gram4_run32 :=
  run_from_eq row11387Orientation.signs 32 2 0x703232a170a1a731a721a32132402140a1302130a3104310a783a031a150a3403240a052a031403142504310a085a38487534053a452a152403143504250513021305310 box11387_1_gram4_run0_eq (box11387_1_gram4_run32_eq)

def box11387_1_gram4 : Tree 12 := .close 34 0x703232a170a1a731a721a32132402140a1302130a3104310a783a031a150a3403240a052a031403142504310a085a38487534053a452a152403143504250513021305310
private theorem box11387_1_gram4_checked : box11387_1_gram4.checkToFrom row11387Orientation.signs (fun _ => false) box11387_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box11387_1_gram4_run (by decide +kernel)

def box11387_1_gram2 : Tree 12 := .split 19 0x3241403121304320324140312130432032414031213032412130432032414031213032a54253 0 5 (62142239410324) box11387_1_gram3 box11387_1_gram4
private theorem box11387_1_gram2_checked : box11387_1_gram2.checkToFrom row11387Orientation.signs (fun _ => false) box11387_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box11387_1_gram2_run box11387_1_gram2_left_eq box11387_1_gram2_right_eq box11387_1_gram3_checked box11387_1_gram4_checked

private def box11387_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_1_gram1_right.bind (run row11387Orientation.signs 5 0x21303276768565838753))).map Grid.toRows)
private def box11387_1_gram5_run0 : Option (Grid 12) := box11387_1_gram5_run0Rows.map Grid.ofRows
private theorem box11387_1_gram5_run0_eq : (box11387_1_gram1_right.bind (run row11387Orientation.signs 5 0x21303276768565838753)) = box11387_1_gram5_run0 := by decide +kernel

private theorem box11387_1_gram5_run : box11387_1_gram1_right.bind (run row11387Orientation.signs 5 0x21303276768565838753) = box11387_1_gram5_run0 :=
  box11387_1_gram5_run0_eq

private def box11387_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_1_gram5_run0 0 0 0 5 (62142239410324) false).map Grid.toRows)
private def box11387_1_gram5_left : Option (Grid 12) := box11387_1_gram5_leftRows.map Grid.ofRows
private theorem box11387_1_gram5_left_eq : splitChild? row11387Orientation.signs box11387_1_gram5_run0 0 0 0 5 (62142239410324) false = box11387_1_gram5_left := by decide +kernel

private def box11387_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_1_gram5_run0 0 0 0 5 (62142239410324) true).map Grid.toRows)
private def box11387_1_gram5_right : Option (Grid 12) := box11387_1_gram5_rightRows.map Grid.ofRows
private theorem box11387_1_gram5_right_eq : splitChild? row11387Orientation.signs box11387_1_gram5_run0 0 0 0 5 (62142239410324) true = box11387_1_gram5_right := by decide +kernel

private def box11387_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_1_gram5_left.bind (run row11387Orientation.signs 12 0xa231a3212150321051a2a352a15221303210215051305120))).map Grid.toRows)
private def box11387_1_gram6_run0 : Option (Grid 12) := box11387_1_gram6_run0Rows.map Grid.ofRows
private theorem box11387_1_gram6_run0_eq : (box11387_1_gram5_left.bind (run row11387Orientation.signs 12 0xa231a3212150321051a2a352a15221303210215051305120)) = box11387_1_gram6_run0 := by decide +kernel

private theorem box11387_1_gram6_run : box11387_1_gram5_left.bind (run row11387Orientation.signs 12 0xa231a3212150321051a2a352a15221303210215051305120) = box11387_1_gram6_run0 :=
  box11387_1_gram6_run0_eq

def box11387_1_gram6 : Tree 12 := .close 12 0xa231a3212150321051a2a352a15221303210215051305120
private theorem box11387_1_gram6_checked : box11387_1_gram6.checkToFrom row11387Orientation.signs (fun _ => false) box11387_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box11387_1_gram6_run (by decide +kernel)

private def box11387_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_1_gram5_right.bind (run row11387Orientation.signs 11 0xa380a031a172a783a380a031a172a783a380a052a085))).map Grid.toRows)
private def box11387_1_gram7_run0 : Option (Grid 12) := box11387_1_gram7_run0Rows.map Grid.ofRows
private theorem box11387_1_gram7_run0_eq : (box11387_1_gram5_right.bind (run row11387Orientation.signs 11 0xa380a031a172a783a380a031a172a783a380a052a085)) = box11387_1_gram7_run0 := by decide +kernel

private theorem box11387_1_gram7_run : box11387_1_gram5_right.bind (run row11387Orientation.signs 11 0xa380a031a172a783a380a031a172a783a380a052a085) = box11387_1_gram7_run0 :=
  box11387_1_gram7_run0_eq

private def box11387_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_1_gram7_run0 0 0 3 5 (-69125666047086) false).map Grid.toRows)
private def box11387_1_gram7_left : Option (Grid 12) := box11387_1_gram7_leftRows.map Grid.ofRows
private theorem box11387_1_gram7_left_eq : splitChild? row11387Orientation.signs box11387_1_gram7_run0 0 0 3 5 (-69125666047086) false = box11387_1_gram7_left := by decide +kernel

private def box11387_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_1_gram7_run0 0 0 3 5 (-69125666047086) true).map Grid.toRows)
private def box11387_1_gram7_right : Option (Grid 12) := box11387_1_gram7_rightRows.map Grid.ofRows
private theorem box11387_1_gram7_right_eq : splitChild? row11387Orientation.signs box11387_1_gram7_run0 0 0 3 5 (-69125666047086) true = box11387_1_gram7_right := by decide +kernel

private def box11387_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_1_gram7_left.bind (run row11387Orientation.signs 20 0x21a02130321021a7a783a031a130a310a031a130a031a130a380a031a17221303276a78376838753))).map Grid.toRows)
private def box11387_1_gram8_run0 : Option (Grid 12) := box11387_1_gram8_run0Rows.map Grid.ofRows
private theorem box11387_1_gram8_run0_eq : (box11387_1_gram7_left.bind (run row11387Orientation.signs 20 0x21a02130321021a7a783a031a130a310a031a130a031a130a380a031a17221303276a78376838753)) = box11387_1_gram8_run0 := by decide +kernel

private theorem box11387_1_gram8_run : box11387_1_gram7_left.bind (run row11387Orientation.signs 20 0x21a02130321021a7a783a031a130a310a031a130a031a130a380a031a17221303276a78376838753) = box11387_1_gram8_run0 :=
  box11387_1_gram8_run0_eq

def box11387_1_gram8 : Tree 12 := .close 20 0x21a02130321021a7a783a031a130a310a031a130a031a130a380a031a17221303276a78376838753
private theorem box11387_1_gram8_checked : box11387_1_gram8.checkToFrom row11387Orientation.signs (fun _ => false) box11387_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box11387_1_gram8_run (by decide +kernel)

private def box11387_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_1_gram7_right.bind (run row11387Orientation.signs 2 0x80768753))).map Grid.toRows)
private def box11387_1_gram9_run0 : Option (Grid 12) := box11387_1_gram9_run0Rows.map Grid.ofRows
private theorem box11387_1_gram9_run0_eq : (box11387_1_gram7_right.bind (run row11387Orientation.signs 2 0x80768753)) = box11387_1_gram9_run0 := by decide +kernel

private theorem box11387_1_gram9_run : box11387_1_gram7_right.bind (run row11387Orientation.signs 2 0x80768753) = box11387_1_gram9_run0 :=
  box11387_1_gram9_run0_eq

def box11387_1_gram9 : Tree 12 := .close 2 0x80768753
private theorem box11387_1_gram9_checked : box11387_1_gram9.checkToFrom row11387Orientation.signs (fun _ => false) box11387_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box11387_1_gram9_run (by decide +kernel)

def box11387_1_gram7 : Tree 12 := .split 11 0xa380a031a172a783a380a031a172a783a380a052a085 3 5 (-69125666047086) box11387_1_gram8 box11387_1_gram9
private theorem box11387_1_gram7_checked : box11387_1_gram7.checkToFrom row11387Orientation.signs (fun _ => false) box11387_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box11387_1_gram7_run box11387_1_gram7_left_eq box11387_1_gram7_right_eq box11387_1_gram8_checked box11387_1_gram9_checked

def box11387_1_gram5 : Tree 12 := .split 5 0x21303276768565838753 0 5 (62142239410324) box11387_1_gram6 box11387_1_gram7
private theorem box11387_1_gram5_checked : box11387_1_gram5.checkToFrom row11387Orientation.signs (fun _ => false) box11387_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box11387_1_gram5_run box11387_1_gram5_left_eq box11387_1_gram5_right_eq box11387_1_gram6_checked box11387_1_gram7_checked

def box11387_1_gram1 : Tree 12 := .split 0 0x0 3 5 (-110066802163414) box11387_1_gram2 box11387_1_gram5
private theorem box11387_1_gram1_checked : box11387_1_gram1.checkToFrom row11387Orientation.signs (fun _ => false) box11387_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box11387_1_gram1_run box11387_1_gram1_left_eq box11387_1_gram1_right_eq box11387_1_gram2_checked box11387_1_gram5_checked

private def box11387_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_1_gram0_right.bind (run row11387Orientation.signs 9 0x81a6a186a1838163a3806130a05260526580))).map Grid.toRows)
private def box11387_1_gram10_run0 : Option (Grid 12) := box11387_1_gram10_run0Rows.map Grid.ofRows
private theorem box11387_1_gram10_run0_eq : (box11387_1_gram0_right.bind (run row11387Orientation.signs 9 0x81a6a186a1838163a3806130a05260526580)) = box11387_1_gram10_run0 := by decide +kernel

private theorem box11387_1_gram10_run : box11387_1_gram0_right.bind (run row11387Orientation.signs 9 0x81a6a186a1838163a3806130a05260526580) = box11387_1_gram10_run0 :=
  box11387_1_gram10_run0_eq

def box11387_1_gram10 : Tree 12 := .close 9 0x81a6a186a1838163a3806130a05260526580
private theorem box11387_1_gram10_checked : box11387_1_gram10.checkToFrom row11387Orientation.signs (fun _ => false) box11387_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box11387_1_gram10_run (by decide +kernel)

def box11387_1_gram0 : Tree 12 := .split 7 0xa184648361838143a06260324381 0 5 (109603744591009) box11387_1_gram1 box11387_1_gram10
private theorem box11387_1_gram0_checked : box11387_1_gram0.checkToFrom row11387Orientation.signs (fun _ => false) box11387_1_start = true :=
  Tree.checkToFrom_split_eq box11387_1_gram0_run box11387_1_gram0_left_eq box11387_1_gram0_right_eq box11387_1_gram1_checked box11387_1_gram10_checked

def box11387_1 : CoherenceTree 12 := .box box11387_1_gram0

theorem box11387_1_checked : box11387_1.withAngles row11387Pattern row11387Orientation.signs row11387Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11387Pattern) (s := row11387Orientation.signs) (cuts := row11387Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box11387_1_gram0)
    box11387_1_start_eq box11387_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
