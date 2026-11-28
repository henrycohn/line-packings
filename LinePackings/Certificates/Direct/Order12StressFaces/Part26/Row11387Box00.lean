module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11387 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11387_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11387Pattern row11387Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box11387_0_start : Option (Grid 12) := box11387_0_startRows.map Grid.ofRows
private theorem box11387_0_start_eq : (some (angleStart row11387Pattern row11387Cuts (203787883138514, 204157319045446))) = box11387_0_start := by decide +kernel

private def box11387_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_0_start.bind (run row11387Orientation.signs 5 0xa18461838143a0626032))).map Grid.toRows)
private def box11387_0_gram0_run0 : Option (Grid 12) := box11387_0_gram0_run0Rows.map Grid.ofRows
private theorem box11387_0_gram0_run0_eq : (box11387_0_start.bind (run row11387Orientation.signs 5 0xa18461838143a0626032)) = box11387_0_gram0_run0 := by decide +kernel

private theorem box11387_0_gram0_run : box11387_0_start.bind (run row11387Orientation.signs 5 0xa18461838143a0626032) = box11387_0_gram0_run0 :=
  box11387_0_gram0_run0_eq

private def box11387_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_0_gram0_run0 0 0 0 5 (108883598559678) false).map Grid.toRows)
private def box11387_0_gram0_left : Option (Grid 12) := box11387_0_gram0_leftRows.map Grid.ofRows
private theorem box11387_0_gram0_left_eq : splitChild? row11387Orientation.signs box11387_0_gram0_run0 0 0 0 5 (108883598559678) false = box11387_0_gram0_left := by decide +kernel

private def box11387_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_0_gram0_run0 0 0 0 5 (108883598559678) true).map Grid.toRows)
private def box11387_0_gram0_right : Option (Grid 12) := box11387_0_gram0_rightRows.map Grid.ofRows
private theorem box11387_0_gram0_right_eq : splitChild? row11387Orientation.signs box11387_0_gram0_run0 0 0 0 5 (108883598559678) true = box11387_0_gram0_right := by decide +kernel

private theorem box11387_0_gram1_run : box11387_0_gram0_left.bind (run row11387Orientation.signs 0 0x0) = box11387_0_gram0_left :=
  run_from_zero row11387Orientation.signs 0 box11387_0_gram0_left

private def box11387_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_0_gram0_left 0 0 3 5 (-109701639932315) false).map Grid.toRows)
private def box11387_0_gram1_left : Option (Grid 12) := box11387_0_gram1_leftRows.map Grid.ofRows
private theorem box11387_0_gram1_left_eq : splitChild? row11387Orientation.signs box11387_0_gram0_left 0 0 3 5 (-109701639932315) false = box11387_0_gram1_left := by decide +kernel

private def box11387_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_0_gram0_left 0 0 3 5 (-109701639932315) true).map Grid.toRows)
private def box11387_0_gram1_right : Option (Grid 12) := box11387_0_gram1_rightRows.map Grid.ofRows
private theorem box11387_0_gram1_right_eq : splitChild? row11387Orientation.signs box11387_0_gram0_left 0 0 3 5 (-109701639932315) true = box11387_0_gram1_right := by decide +kernel

private def box11387_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_0_gram1_left.bind (run row11387Orientation.signs 17 0x32414031213043203241403121304320324140312130432040314320403132a54253))).map Grid.toRows)
private def box11387_0_gram2_run0 : Option (Grid 12) := box11387_0_gram2_run0Rows.map Grid.ofRows
private theorem box11387_0_gram2_run0_eq : (box11387_0_gram1_left.bind (run row11387Orientation.signs 17 0x32414031213043203241403121304320324140312130432040314320403132a54253)) = box11387_0_gram2_run0 := by decide +kernel

private theorem box11387_0_gram2_run : box11387_0_gram1_left.bind (run row11387Orientation.signs 17 0x32414031213043203241403121304320324140312130432040314320403132a54253) = box11387_0_gram2_run0 :=
  box11387_0_gram2_run0_eq

private def box11387_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_0_gram2_run0 0 0 0 5 (61246738316794) false).map Grid.toRows)
private def box11387_0_gram2_left : Option (Grid 12) := box11387_0_gram2_leftRows.map Grid.ofRows
private theorem box11387_0_gram2_left_eq : splitChild? row11387Orientation.signs box11387_0_gram2_run0 0 0 0 5 (61246738316794) false = box11387_0_gram2_left := by decide +kernel

private def box11387_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_0_gram2_run0 0 0 0 5 (61246738316794) true).map Grid.toRows)
private def box11387_0_gram2_right : Option (Grid 12) := box11387_0_gram2_rightRows.map Grid.ofRows
private theorem box11387_0_gram2_right_eq : splitChild? row11387Orientation.signs box11387_0_gram2_run0 0 0 0 5 (61246738316794) true = box11387_0_gram2_right := by decide +kernel

private def box11387_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_0_gram2_left.bind (run row11387Orientation.signs 32 0x81a68163a1526132632121305120321061a88163216361322130321061a8816321636132321061a881638143a1526132213043203210613021305120321060322150))).map Grid.toRows)
private def box11387_0_gram3_run0 : Option (Grid 12) := box11387_0_gram3_run0Rows.map Grid.ofRows
private theorem box11387_0_gram3_run0_eq : (box11387_0_gram2_left.bind (run row11387Orientation.signs 32 0x81a68163a1526132632121305120321061a88163216361322130321061a8816321636132321061a881638143a1526132213043203210613021305120321060322150)) = box11387_0_gram3_run0 := by decide +kernel

private def box11387_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_0_gram3_run0.bind (run row11387Orientation.signs 1 0x81a6))).map Grid.toRows)
private def box11387_0_gram3_run32 : Option (Grid 12) := box11387_0_gram3_run32Rows.map Grid.ofRows
private theorem box11387_0_gram3_run32_eq : (box11387_0_gram3_run0.bind (run row11387Orientation.signs 1 0x81a6)) = box11387_0_gram3_run32 := by decide +kernel

private theorem box11387_0_gram3_run : box11387_0_gram2_left.bind (run row11387Orientation.signs 33 0x81a68163a1526132632121305120321061a88163216361322130321061a8816321636132321061a881638143a1526132213043203210613021305120321060322150) = box11387_0_gram3_run32 :=
  run_from_eq row11387Orientation.signs 32 1 0x81a68163a1526132632121305120321061a88163216361322130321061a8816321636132321061a881638143a1526132213043203210613021305120321060322150 box11387_0_gram3_run0_eq (box11387_0_gram3_run32_eq)

def box11387_0_gram3 : Tree 12 := .close 33 0x81a68163a1526132632121305120321061a88163216361322130321061a8816321636132321061a881638143a1526132213043203210613021305120321060322150
private theorem box11387_0_gram3_checked : box11387_0_gram3.checkToFrom row11387Orientation.signs (fun _ => false) box11387_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box11387_0_gram3_run (by decide +kernel)

private def box11387_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_0_gram2_right.bind (run row11387Orientation.signs 32 0x703232a170a1a731a72132402140a1302130a310a783a152a0314031a3804250a1503240214021304310a052a0314031425032404310a085a38487534053a452a152403143504250513021305310))).map Grid.toRows)
private def box11387_0_gram4_run0 : Option (Grid 12) := box11387_0_gram4_run0Rows.map Grid.ofRows
private theorem box11387_0_gram4_run0_eq : (box11387_0_gram2_right.bind (run row11387Orientation.signs 32 0x703232a170a1a731a72132402140a1302130a310a783a152a0314031a3804250a1503240214021304310a052a0314031425032404310a085a38487534053a452a152403143504250513021305310)) = box11387_0_gram4_run0 := by decide +kernel

private def box11387_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_0_gram4_run0.bind (run row11387Orientation.signs 7 0x703232a170a1a731a72132402140))).map Grid.toRows)
private def box11387_0_gram4_run32 : Option (Grid 12) := box11387_0_gram4_run32Rows.map Grid.ofRows
private theorem box11387_0_gram4_run32_eq : (box11387_0_gram4_run0.bind (run row11387Orientation.signs 7 0x703232a170a1a731a72132402140)) = box11387_0_gram4_run32 := by decide +kernel

private theorem box11387_0_gram4_run : box11387_0_gram2_right.bind (run row11387Orientation.signs 39 0x703232a170a1a731a72132402140a1302130a310a783a152a0314031a3804250a1503240214021304310a052a0314031425032404310a085a38487534053a452a152403143504250513021305310) = box11387_0_gram4_run32 :=
  run_from_eq row11387Orientation.signs 32 7 0x703232a170a1a731a72132402140a1302130a310a783a152a0314031a3804250a1503240214021304310a052a0314031425032404310a085a38487534053a452a152403143504250513021305310 box11387_0_gram4_run0_eq (box11387_0_gram4_run32_eq)

def box11387_0_gram4 : Tree 12 := .close 39 0x703232a170a1a731a72132402140a1302130a310a783a152a0314031a3804250a1503240214021304310a052a0314031425032404310a085a38487534053a452a152403143504250513021305310
private theorem box11387_0_gram4_checked : box11387_0_gram4.checkToFrom row11387Orientation.signs (fun _ => false) box11387_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box11387_0_gram4_run (by decide +kernel)

def box11387_0_gram2 : Tree 12 := .split 17 0x32414031213043203241403121304320324140312130432040314320403132a54253 0 5 (61246738316794) box11387_0_gram3 box11387_0_gram4
private theorem box11387_0_gram2_checked : box11387_0_gram2.checkToFrom row11387Orientation.signs (fun _ => false) box11387_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box11387_0_gram2_run box11387_0_gram2_left_eq box11387_0_gram2_right_eq box11387_0_gram3_checked box11387_0_gram4_checked

private def box11387_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_0_gram1_right.bind (run row11387Orientation.signs 6 0x213032767685875353766583))).map Grid.toRows)
private def box11387_0_gram5_run0 : Option (Grid 12) := box11387_0_gram5_run0Rows.map Grid.ofRows
private theorem box11387_0_gram5_run0_eq : (box11387_0_gram1_right.bind (run row11387Orientation.signs 6 0x213032767685875353766583)) = box11387_0_gram5_run0 := by decide +kernel

private theorem box11387_0_gram5_run : box11387_0_gram1_right.bind (run row11387Orientation.signs 6 0x213032767685875353766583) = box11387_0_gram5_run0 :=
  box11387_0_gram5_run0_eq

private def box11387_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_0_gram5_run0 0 0 0 5 (61246738316794) false).map Grid.toRows)
private def box11387_0_gram5_left : Option (Grid 12) := box11387_0_gram5_leftRows.map Grid.ofRows
private theorem box11387_0_gram5_left_eq : splitChild? row11387Orientation.signs box11387_0_gram5_run0 0 0 0 5 (61246738316794) false = box11387_0_gram5_left := by decide +kernel

private def box11387_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_0_gram5_run0 0 0 0 5 (61246738316794) true).map Grid.toRows)
private def box11387_0_gram5_right : Option (Grid 12) := box11387_0_gram5_rightRows.map Grid.ofRows
private theorem box11387_0_gram5_right_eq : splitChild? row11387Orientation.signs box11387_0_gram5_run0 0 0 0 5 (61246738316794) true = box11387_0_gram5_right := by decide +kernel

private def box11387_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_0_gram5_left.bind (run row11387Orientation.signs 11 0xa231a32121303210a352a15221303210215051305120))).map Grid.toRows)
private def box11387_0_gram6_run0 : Option (Grid 12) := box11387_0_gram6_run0Rows.map Grid.ofRows
private theorem box11387_0_gram6_run0_eq : (box11387_0_gram5_left.bind (run row11387Orientation.signs 11 0xa231a32121303210a352a15221303210215051305120)) = box11387_0_gram6_run0 := by decide +kernel

private theorem box11387_0_gram6_run : box11387_0_gram5_left.bind (run row11387Orientation.signs 11 0xa231a32121303210a352a15221303210215051305120) = box11387_0_gram6_run0 :=
  box11387_0_gram6_run0_eq

def box11387_0_gram6 : Tree 12 := .close 11 0xa231a32121303210a352a15221303210215051305120
private theorem box11387_0_gram6_checked : box11387_0_gram6.checkToFrom row11387Orientation.signs (fun _ => false) box11387_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box11387_0_gram6_run (by decide +kernel)

private def box11387_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_0_gram5_right.bind (run row11387Orientation.signs 15 0xa380a031a172a783a380a031a172a783a380a031a172a783a380a052a085))).map Grid.toRows)
private def box11387_0_gram7_run0 : Option (Grid 12) := box11387_0_gram7_run0Rows.map Grid.ofRows
private theorem box11387_0_gram7_run0_eq : (box11387_0_gram5_right.bind (run row11387Orientation.signs 15 0xa380a031a172a783a380a031a172a783a380a031a172a783a380a052a085)) = box11387_0_gram7_run0 := by decide +kernel

private theorem box11387_0_gram7_run : box11387_0_gram5_right.bind (run row11387Orientation.signs 15 0xa380a031a172a783a380a031a172a783a380a031a172a783a380a052a085) = box11387_0_gram7_run0 :=
  box11387_0_gram7_run0_eq

private def box11387_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_0_gram7_run0 0 0 3 5 (-67886009134715) false).map Grid.toRows)
private def box11387_0_gram7_left : Option (Grid 12) := box11387_0_gram7_leftRows.map Grid.ofRows
private theorem box11387_0_gram7_left_eq : splitChild? row11387Orientation.signs box11387_0_gram7_run0 0 0 3 5 (-67886009134715) false = box11387_0_gram7_left := by decide +kernel

private def box11387_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_0_gram7_run0 0 0 3 5 (-67886009134715) true).map Grid.toRows)
private def box11387_0_gram7_right : Option (Grid 12) := box11387_0_gram7_rightRows.map Grid.ofRows
private theorem box11387_0_gram7_right_eq : splitChild? row11387Orientation.signs box11387_0_gram7_run0 0 0 3 5 (-67886009134715) true = box11387_0_gram7_right := by decide +kernel

private def box11387_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_0_gram7_left.bind (run row11387Orientation.signs 13 0xa130a310a031a130a310a031a172213032767685a78365838753))).map Grid.toRows)
private def box11387_0_gram8_run0 : Option (Grid 12) := box11387_0_gram8_run0Rows.map Grid.ofRows
private theorem box11387_0_gram8_run0_eq : (box11387_0_gram7_left.bind (run row11387Orientation.signs 13 0xa130a310a031a130a310a031a172213032767685a78365838753)) = box11387_0_gram8_run0 := by decide +kernel

private theorem box11387_0_gram8_run : box11387_0_gram7_left.bind (run row11387Orientation.signs 13 0xa130a310a031a130a310a031a172213032767685a78365838753) = box11387_0_gram8_run0 :=
  box11387_0_gram8_run0_eq

def box11387_0_gram8 : Tree 12 := .close 13 0xa130a310a031a130a310a031a172213032767685a78365838753
private theorem box11387_0_gram8_checked : box11387_0_gram8.checkToFrom row11387Orientation.signs (fun _ => false) box11387_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box11387_0_gram8_run (by decide +kernel)

private def box11387_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_0_gram7_right.bind (run row11387Orientation.signs 2 0x80768753))).map Grid.toRows)
private def box11387_0_gram9_run0 : Option (Grid 12) := box11387_0_gram9_run0Rows.map Grid.ofRows
private theorem box11387_0_gram9_run0_eq : (box11387_0_gram7_right.bind (run row11387Orientation.signs 2 0x80768753)) = box11387_0_gram9_run0 := by decide +kernel

private theorem box11387_0_gram9_run : box11387_0_gram7_right.bind (run row11387Orientation.signs 2 0x80768753) = box11387_0_gram9_run0 :=
  box11387_0_gram9_run0_eq

def box11387_0_gram9 : Tree 12 := .close 2 0x80768753
private theorem box11387_0_gram9_checked : box11387_0_gram9.checkToFrom row11387Orientation.signs (fun _ => false) box11387_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box11387_0_gram9_run (by decide +kernel)

def box11387_0_gram7 : Tree 12 := .split 15 0xa380a031a172a783a380a031a172a783a380a031a172a783a380a052a085 3 5 (-67886009134715) box11387_0_gram8 box11387_0_gram9
private theorem box11387_0_gram7_checked : box11387_0_gram7.checkToFrom row11387Orientation.signs (fun _ => false) box11387_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box11387_0_gram7_run box11387_0_gram7_left_eq box11387_0_gram7_right_eq box11387_0_gram8_checked box11387_0_gram9_checked

def box11387_0_gram5 : Tree 12 := .split 6 0x213032767685875353766583 0 5 (61246738316794) box11387_0_gram6 box11387_0_gram7
private theorem box11387_0_gram5_checked : box11387_0_gram5.checkToFrom row11387Orientation.signs (fun _ => false) box11387_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box11387_0_gram5_run box11387_0_gram5_left_eq box11387_0_gram5_right_eq box11387_0_gram6_checked box11387_0_gram7_checked

def box11387_0_gram1 : Tree 12 := .split 0 0x0 3 5 (-109701639932315) box11387_0_gram2 box11387_0_gram5
private theorem box11387_0_gram1_checked : box11387_0_gram1.checkToFrom row11387Orientation.signs (fun _ => false) box11387_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box11387_0_gram1_run box11387_0_gram1_left_eq box11387_0_gram1_right_eq box11387_0_gram2_checked box11387_0_gram5_checked

private def box11387_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_0_gram0_right.bind (run row11387Orientation.signs 10 0x61a881a6a186a1838163a3806130a05260526580))).map Grid.toRows)
private def box11387_0_gram10_run0 : Option (Grid 12) := box11387_0_gram10_run0Rows.map Grid.ofRows
private theorem box11387_0_gram10_run0_eq : (box11387_0_gram0_right.bind (run row11387Orientation.signs 10 0x61a881a6a186a1838163a3806130a05260526580)) = box11387_0_gram10_run0 := by decide +kernel

private theorem box11387_0_gram10_run : box11387_0_gram0_right.bind (run row11387Orientation.signs 10 0x61a881a6a186a1838163a3806130a05260526580) = box11387_0_gram10_run0 :=
  box11387_0_gram10_run0_eq

def box11387_0_gram10 : Tree 12 := .close 10 0x61a881a6a186a1838163a3806130a05260526580
private theorem box11387_0_gram10_checked : box11387_0_gram10.checkToFrom row11387Orientation.signs (fun _ => false) box11387_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box11387_0_gram10_run (by decide +kernel)

def box11387_0_gram0 : Tree 12 := .split 5 0xa18461838143a0626032 0 5 (108883598559678) box11387_0_gram1 box11387_0_gram10
private theorem box11387_0_gram0_checked : box11387_0_gram0.checkToFrom row11387Orientation.signs (fun _ => false) box11387_0_start = true :=
  Tree.checkToFrom_split_eq box11387_0_gram0_run box11387_0_gram0_left_eq box11387_0_gram0_right_eq box11387_0_gram1_checked box11387_0_gram10_checked

def box11387_0 : CoherenceTree 12 := .box box11387_0_gram0

theorem box11387_0_checked : box11387_0.withAngles row11387Pattern row11387Orientation.signs row11387Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11387Pattern) (s := row11387Orientation.signs) (cuts := row11387Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box11387_0_gram0)
    box11387_0_start_eq box11387_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
