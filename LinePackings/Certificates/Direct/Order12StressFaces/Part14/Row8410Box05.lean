module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8410 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8410_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8410Pattern row8410Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box8410_5_start : Option (Grid 12) := box8410_5_startRows.map Grid.ofRows
private theorem box8410_5_start_eq : (some (angleStart row8410Pattern row8410Cuts (205635062673177, 206004498580110))) = box8410_5_start := by decide +kernel

private def box8410_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_5_start.bind (run row8410Orientation.signs 22 0x4371a265b574714340312130321065a8a285b475a86521303210a4b965a8a475a865b1946582437121303210))).map Grid.toRows)
private def box8410_5_gram0_run0 : Option (Grid 12) := box8410_5_gram0_run0Rows.map Grid.ofRows
private theorem box8410_5_gram0_run0_eq : (box8410_5_start.bind (run row8410Orientation.signs 22 0x4371a265b574714340312130321065a8a285b475a86521303210a4b965a8a475a865b1946582437121303210)) = box8410_5_gram0_run0 := by decide +kernel

private theorem box8410_5_gram0_run : box8410_5_start.bind (run row8410Orientation.signs 22 0x4371a265b574714340312130321065a8a285b475a86521303210a4b965a8a475a865b1946582437121303210) = box8410_5_gram0_run0 :=
  box8410_5_gram0_run0_eq

private def box8410_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_5_gram0_run0 0 0 1 11 (67782885107946) false).map Grid.toRows)
private def box8410_5_gram0_left : Option (Grid 12) := box8410_5_gram0_leftRows.map Grid.ofRows
private theorem box8410_5_gram0_left_eq : splitChild? row8410Orientation.signs box8410_5_gram0_run0 0 0 1 11 (67782885107946) false = box8410_5_gram0_left := by decide +kernel

private def box8410_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_5_gram0_run0 0 0 1 11 (67782885107946) true).map Grid.toRows)
private def box8410_5_gram0_right : Option (Grid 12) := box8410_5_gram0_rightRows.map Grid.ofRows
private theorem box8410_5_gram0_right_eq : splitChild? row8410Orientation.signs box8410_5_gram0_run0 0 0 1 11 (67782885107946) true = box8410_5_gram0_right := by decide +kernel

private theorem box8410_5_gram1_run : box8410_5_gram0_left.bind (run row8410Orientation.signs 0 0x0) = box8410_5_gram0_left :=
  run_from_zero row8410Orientation.signs 0 box8410_5_gram0_left

private def box8410_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_5_gram0_left 0 0 1 11 (-1327921628136) false).map Grid.toRows)
private def box8410_5_gram1_left : Option (Grid 12) := box8410_5_gram1_leftRows.map Grid.ofRows
private theorem box8410_5_gram1_left_eq : splitChild? row8410Orientation.signs box8410_5_gram0_left 0 0 1 11 (-1327921628136) false = box8410_5_gram1_left := by decide +kernel

private def box8410_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_5_gram0_left 0 0 1 11 (-1327921628136) true).map Grid.toRows)
private def box8410_5_gram1_right : Option (Grid 12) := box8410_5_gram1_rightRows.map Grid.ofRows
private theorem box8410_5_gram1_right_eq : splitChild? row8410Orientation.signs box8410_5_gram0_left 0 0 1 11 (-1327921628136) true = box8410_5_gram1_right := by decide +kernel

private def box8410_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_5_gram1_left.bind (run row8410Orientation.signs 8 0x7154754174b971b951b991b495b1b491))).map Grid.toRows)
private def box8410_5_gram2_run0 : Option (Grid 12) := box8410_5_gram2_run0Rows.map Grid.ofRows
private theorem box8410_5_gram2_run0_eq : (box8410_5_gram1_left.bind (run row8410Orientation.signs 8 0x7154754174b971b951b991b495b1b491)) = box8410_5_gram2_run0 := by decide +kernel

private theorem box8410_5_gram2_run : box8410_5_gram1_left.bind (run row8410Orientation.signs 8 0x7154754174b971b951b991b495b1b491) = box8410_5_gram2_run0 :=
  box8410_5_gram2_run0_eq

def box8410_5_gram2 : Tree 12 := .close 8 0x7154754174b971b951b991b495b1b491
private theorem box8410_5_gram2_checked : box8410_5_gram2.checkToFrom row8410Orientation.signs (fun _ => false) box8410_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box8410_5_gram2_run (by decide +kernel)

private def box8410_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_5_gram1_right.bind (run row8410Orientation.signs 4 0xa491a1b9a1b7b491))).map Grid.toRows)
private def box8410_5_gram3_run0 : Option (Grid 12) := box8410_5_gram3_run0Rows.map Grid.ofRows
private theorem box8410_5_gram3_run0_eq : (box8410_5_gram1_right.bind (run row8410Orientation.signs 4 0xa491a1b9a1b7b491)) = box8410_5_gram3_run0 := by decide +kernel

private theorem box8410_5_gram3_run : box8410_5_gram1_right.bind (run row8410Orientation.signs 4 0xa491a1b9a1b7b491) = box8410_5_gram3_run0 :=
  box8410_5_gram3_run0_eq

private def box8410_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_5_gram3_run0 0 0 4 11 (71731024129696) false).map Grid.toRows)
private def box8410_5_gram3_left : Option (Grid 12) := box8410_5_gram3_leftRows.map Grid.ofRows
private theorem box8410_5_gram3_left_eq : splitChild? row8410Orientation.signs box8410_5_gram3_run0 0 0 4 11 (71731024129696) false = box8410_5_gram3_left := by decide +kernel

private def box8410_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_5_gram3_run0 0 0 4 11 (71731024129696) true).map Grid.toRows)
private def box8410_5_gram3_right : Option (Grid 12) := box8410_5_gram3_rightRows.map Grid.ofRows
private theorem box8410_5_gram3_right_eq : splitChild? row8410Orientation.signs box8410_5_gram3_run0 0 0 4 11 (71731024129696) true = box8410_5_gram3_right := by decide +kernel

private def box8410_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_5_gram3_left.bind (run row8410Orientation.signs 14 0xb1a991b7a154715474a951a995a49574a154a4b951b974a9a4b7b574))).map Grid.toRows)
private def box8410_5_gram4_run0 : Option (Grid 12) := box8410_5_gram4_run0Rows.map Grid.ofRows
private theorem box8410_5_gram4_run0_eq : (box8410_5_gram3_left.bind (run row8410Orientation.signs 14 0xb1a991b7a154715474a951a995a49574a154a4b951b974a9a4b7b574)) = box8410_5_gram4_run0 := by decide +kernel

private theorem box8410_5_gram4_run : box8410_5_gram3_left.bind (run row8410Orientation.signs 14 0xb1a991b7a154715474a951a995a49574a154a4b951b974a9a4b7b574) = box8410_5_gram4_run0 :=
  box8410_5_gram4_run0_eq

def box8410_5_gram4 : Tree 12 := .close 14 0xb1a991b7a154715474a951a995a49574a154a4b951b974a9a4b7b574
private theorem box8410_5_gram4_checked : box8410_5_gram4.checkToFrom row8410Orientation.signs (fun _ => false) box8410_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box8410_5_gram4_run (by decide +kernel)

private def box8410_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_5_gram3_right.bind (run row8410Orientation.signs 11 0x41a551a4a154a4b9a1b951a9518787b495b491b481b4))).map Grid.toRows)
private def box8410_5_gram5_run0 : Option (Grid 12) := box8410_5_gram5_run0Rows.map Grid.ofRows
private theorem box8410_5_gram5_run0_eq : (box8410_5_gram3_right.bind (run row8410Orientation.signs 11 0x41a551a4a154a4b9a1b951a9518787b495b491b481b4)) = box8410_5_gram5_run0 := by decide +kernel

private theorem box8410_5_gram5_run : box8410_5_gram3_right.bind (run row8410Orientation.signs 11 0x41a551a4a154a4b9a1b951a9518787b495b491b481b4) = box8410_5_gram5_run0 :=
  box8410_5_gram5_run0_eq

def box8410_5_gram5 : Tree 12 := .close 11 0x41a551a4a154a4b9a1b951a9518787b495b491b481b4
private theorem box8410_5_gram5_checked : box8410_5_gram5.checkToFrom row8410Orientation.signs (fun _ => false) box8410_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box8410_5_gram5_run (by decide +kernel)

def box8410_5_gram3 : Tree 12 := .split 4 0xa491a1b9a1b7b491 4 11 (71731024129696) box8410_5_gram4 box8410_5_gram5
private theorem box8410_5_gram3_checked : box8410_5_gram3.checkToFrom row8410Orientation.signs (fun _ => false) box8410_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box8410_5_gram3_run box8410_5_gram3_left_eq box8410_5_gram3_right_eq box8410_5_gram4_checked box8410_5_gram5_checked

def box8410_5_gram1 : Tree 12 := .split 0 0x0 1 11 (-1327921628136) box8410_5_gram2 box8410_5_gram3
private theorem box8410_5_gram1_checked : box8410_5_gram1.checkToFrom row8410Orientation.signs (fun _ => false) box8410_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box8410_5_gram1_run box8410_5_gram1_left_eq box8410_5_gram1_right_eq box8410_5_gram2_checked box8410_5_gram3_checked

private theorem box8410_5_gram6_run : box8410_5_gram0_right.bind (run row8410Orientation.signs 0 0x0) = box8410_5_gram0_right :=
  run_from_zero row8410Orientation.signs 0 box8410_5_gram0_right

private def box8410_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_5_gram0_right 0 0 1 11 (136893691844028) false).map Grid.toRows)
private def box8410_5_gram6_left : Option (Grid 12) := box8410_5_gram6_leftRows.map Grid.ofRows
private theorem box8410_5_gram6_left_eq : splitChild? row8410Orientation.signs box8410_5_gram0_right 0 0 1 11 (136893691844028) false = box8410_5_gram6_left := by decide +kernel

private def box8410_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_5_gram0_right 0 0 1 11 (136893691844028) true).map Grid.toRows)
private def box8410_5_gram6_right : Option (Grid 12) := box8410_5_gram6_rightRows.map Grid.ofRows
private theorem box8410_5_gram6_right_eq : splitChild? row8410Orientation.signs box8410_5_gram0_right 0 0 1 11 (136893691844028) true = box8410_5_gram6_right := by decide +kernel

private def box8410_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_5_gram6_left.bind (run row8410Orientation.signs 16 0x42707240723072ba74a9b2a642a5a243a43232404320421040755074703171b9))).map Grid.toRows)
private def box8410_5_gram7_run0 : Option (Grid 12) := box8410_5_gram7_run0Rows.map Grid.ofRows
private theorem box8410_5_gram7_run0_eq : (box8410_5_gram6_left.bind (run row8410Orientation.signs 16 0x42707240723072ba74a9b2a642a5a243a43232404320421040755074703171b9)) = box8410_5_gram7_run0 := by decide +kernel

private theorem box8410_5_gram7_run : box8410_5_gram6_left.bind (run row8410Orientation.signs 16 0x42707240723072ba74a9b2a642a5a243a43232404320421040755074703171b9) = box8410_5_gram7_run0 :=
  box8410_5_gram7_run0_eq

def box8410_5_gram7 : Tree 12 := .close 16 0x42707240723072ba74a9b2a642a5a243a43232404320421040755074703171b9
private theorem box8410_5_gram7_checked : box8410_5_gram7.checkToFrom row8410Orientation.signs (fun _ => false) box8410_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box8410_5_gram7_run (by decide +kernel)

private def box8410_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_5_gram6_right.bind (run row8410Orientation.signs 2 0x93bab341))).map Grid.toRows)
private def box8410_5_gram8_run0 : Option (Grid 12) := box8410_5_gram8_run0Rows.map Grid.ofRows
private theorem box8410_5_gram8_run0_eq : (box8410_5_gram6_right.bind (run row8410Orientation.signs 2 0x93bab341)) = box8410_5_gram8_run0 := by decide +kernel

private theorem box8410_5_gram8_run : box8410_5_gram6_right.bind (run row8410Orientation.signs 2 0x93bab341) = box8410_5_gram8_run0 :=
  box8410_5_gram8_run0_eq

private def box8410_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_5_gram8_run0 0 0 4 11 (79473340402304) false).map Grid.toRows)
private def box8410_5_gram8_left : Option (Grid 12) := box8410_5_gram8_leftRows.map Grid.ofRows
private theorem box8410_5_gram8_left_eq : splitChild? row8410Orientation.signs box8410_5_gram8_run0 0 0 4 11 (79473340402304) false = box8410_5_gram8_left := by decide +kernel

private def box8410_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_5_gram8_run0 0 0 4 11 (79473340402304) true).map Grid.toRows)
private def box8410_5_gram8_right : Option (Grid 12) := box8410_5_gram8_rightRows.map Grid.ofRows
private theorem box8410_5_gram8_right_eq : splitChild? row8410Orientation.signs box8410_5_gram8_run0 0 0 4 11 (79473340402304) true = box8410_5_gram8_right := by decide +kernel

private def box8410_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_5_gram8_left.bind (run row8410Orientation.signs 10 0xb174b193714343b1b341b43143a9a4b793b7b341))).map Grid.toRows)
private def box8410_5_gram9_run0 : Option (Grid 12) := box8410_5_gram9_run0Rows.map Grid.ofRows
private theorem box8410_5_gram9_run0_eq : (box8410_5_gram8_left.bind (run row8410Orientation.signs 10 0xb174b193714343b1b341b43143a9a4b793b7b341)) = box8410_5_gram9_run0 := by decide +kernel

private theorem box8410_5_gram9_run : box8410_5_gram8_left.bind (run row8410Orientation.signs 10 0xb174b193714343b1b341b43143a9a4b793b7b341) = box8410_5_gram9_run0 :=
  box8410_5_gram9_run0_eq

def box8410_5_gram9 : Tree 12 := .close 10 0xb174b193714343b1b341b43143a9a4b793b7b341
private theorem box8410_5_gram9_checked : box8410_5_gram9.checkToFrom row8410Orientation.signs (fun _ => false) box8410_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box8410_5_gram9_run (by decide +kernel)

private def box8410_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_5_gram8_right.bind (run row8410Orientation.signs 23 0x403143214021324021304320427532a4a24343a2a4327241324140312130729676a432a442a964a542a5a4b964b9))).map Grid.toRows)
private def box8410_5_gram10_run0 : Option (Grid 12) := box8410_5_gram10_run0Rows.map Grid.ofRows
private theorem box8410_5_gram10_run0_eq : (box8410_5_gram8_right.bind (run row8410Orientation.signs 23 0x403143214021324021304320427532a4a24343a2a4327241324140312130729676a432a442a964a542a5a4b964b9)) = box8410_5_gram10_run0 := by decide +kernel

private theorem box8410_5_gram10_run : box8410_5_gram8_right.bind (run row8410Orientation.signs 23 0x403143214021324021304320427532a4a24343a2a4327241324140312130729676a432a442a964a542a5a4b964b9) = box8410_5_gram10_run0 :=
  box8410_5_gram10_run0_eq

def box8410_5_gram10 : Tree 12 := .close 23 0x403143214021324021304320427532a4a24343a2a4327241324140312130729676a432a442a964a542a5a4b964b9
private theorem box8410_5_gram10_checked : box8410_5_gram10.checkToFrom row8410Orientation.signs (fun _ => false) box8410_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box8410_5_gram10_run (by decide +kernel)

def box8410_5_gram8 : Tree 12 := .split 2 0x93bab341 4 11 (79473340402304) box8410_5_gram9 box8410_5_gram10
private theorem box8410_5_gram8_checked : box8410_5_gram8.checkToFrom row8410Orientation.signs (fun _ => false) box8410_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box8410_5_gram8_run box8410_5_gram8_left_eq box8410_5_gram8_right_eq box8410_5_gram9_checked box8410_5_gram10_checked

def box8410_5_gram6 : Tree 12 := .split 0 0x0 1 11 (136893691844028) box8410_5_gram7 box8410_5_gram8
private theorem box8410_5_gram6_checked : box8410_5_gram6.checkToFrom row8410Orientation.signs (fun _ => false) box8410_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box8410_5_gram6_run box8410_5_gram6_left_eq box8410_5_gram6_right_eq box8410_5_gram7_checked box8410_5_gram8_checked

def box8410_5_gram0 : Tree 12 := .split 22 0x4371a265b574714340312130321065a8a285b475a86521303210a4b965a8a475a865b1946582437121303210 1 11 (67782885107946) box8410_5_gram1 box8410_5_gram6
private theorem box8410_5_gram0_checked : box8410_5_gram0.checkToFrom row8410Orientation.signs (fun _ => false) box8410_5_start = true :=
  Tree.checkToFrom_split_eq box8410_5_gram0_run box8410_5_gram0_left_eq box8410_5_gram0_right_eq box8410_5_gram1_checked box8410_5_gram6_checked

def box8410_5 : CoherenceTree 12 := .box box8410_5_gram0

theorem box8410_5_checked : box8410_5.withAngles row8410Pattern row8410Orientation.signs row8410Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8410Pattern) (s := row8410Orientation.signs) (cuts := row8410Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box8410_5_gram0)
    box8410_5_start_eq box8410_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
