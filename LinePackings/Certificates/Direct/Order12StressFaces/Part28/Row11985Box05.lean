module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11985 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11985_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11985Pattern row11985Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box11985_5_start : Option (Grid 12) := box11985_5_startRows.map Grid.ofRows
private theorem box11985_5_start_eq : (some (angleStart row11985Pattern row11985Cuts (205635062673177, 206004498580110))) = box11985_5_start := by decide +kernel

private def box11985_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_start.bind (run row11985Orientation.signs 5 0x213092b6b37293723270))).map Grid.toRows)
private def box11985_5_gram0_run0 : Option (Grid 12) := box11985_5_gram0_run0Rows.map Grid.ofRows
private theorem box11985_5_gram0_run0_eq : (box11985_5_start.bind (run row11985Orientation.signs 5 0x213092b6b37293723270)) = box11985_5_gram0_run0 := by decide +kernel

private theorem box11985_5_gram0_run : box11985_5_start.bind (run row11985Orientation.signs 5 0x213092b6b37293723270) = box11985_5_gram0_run0 :=
  box11985_5_gram0_run0_eq

private def box11985_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram0_run0 0 0 5 11 (-112494026408898) false).map Grid.toRows)
private def box11985_5_gram0_left : Option (Grid 12) := box11985_5_gram0_leftRows.map Grid.ofRows
private theorem box11985_5_gram0_left_eq : splitChild? row11985Orientation.signs box11985_5_gram0_run0 0 0 5 11 (-112494026408898) false = box11985_5_gram0_left := by decide +kernel

private def box11985_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram0_run0 0 0 5 11 (-112494026408898) true).map Grid.toRows)
private def box11985_5_gram0_right : Option (Grid 12) := box11985_5_gram0_rightRows.map Grid.ofRows
private theorem box11985_5_gram0_right_eq : splitChild? row11985Orientation.signs box11985_5_gram0_run0 0 0 5 11 (-112494026408898) true = box11985_5_gram0_right := by decide +kernel

private def box11985_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram0_left.bind (run row11985Orientation.signs 2 0x53b8b495))).map Grid.toRows)
private def box11985_5_gram1_run0 : Option (Grid 12) := box11985_5_gram1_run0Rows.map Grid.ofRows
private theorem box11985_5_gram1_run0_eq : (box11985_5_gram0_left.bind (run row11985Orientation.signs 2 0x53b8b495)) = box11985_5_gram1_run0 := by decide +kernel

private theorem box11985_5_gram1_run : box11985_5_gram0_left.bind (run row11985Orientation.signs 2 0x53b8b495) = box11985_5_gram1_run0 :=
  box11985_5_gram1_run0_eq

private def box11985_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram1_run0 0 0 5 9 (-77946171322582) false).map Grid.toRows)
private def box11985_5_gram1_left : Option (Grid 12) := box11985_5_gram1_leftRows.map Grid.ofRows
private theorem box11985_5_gram1_left_eq : splitChild? row11985Orientation.signs box11985_5_gram1_run0 0 0 5 9 (-77946171322582) false = box11985_5_gram1_left := by decide +kernel

private def box11985_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram1_run0 0 0 5 9 (-77946171322582) true).map Grid.toRows)
private def box11985_5_gram1_right : Option (Grid 12) := box11985_5_gram1_rightRows.map Grid.ofRows
private theorem box11985_5_gram1_right_eq : splitChild? row11985Orientation.signs box11985_5_gram1_run0 0 0 5 9 (-77946171322582) true = box11985_5_gram1_right := by decide +kernel

private def box11985_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram1_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5))).map Grid.toRows)
private def box11985_5_gram2_run0 : Option (Grid 12) := box11985_5_gram2_run0Rows.map Grid.ofRows
private theorem box11985_5_gram2_run0_eq : (box11985_5_gram1_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5)) = box11985_5_gram2_run0 := by decide +kernel

private theorem box11985_5_gram2_run : box11985_5_gram1_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5) = box11985_5_gram2_run0 :=
  box11985_5_gram2_run0_eq

def box11985_5_gram2 : Tree 12 := .close 3 0x92b6b29692b5
private theorem box11985_5_gram2_checked : box11985_5_gram2.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box11985_5_gram2_run (by decide +kernel)

private theorem box11985_5_gram3_run : box11985_5_gram1_right.bind (run row11985Orientation.signs 0 0x0) = box11985_5_gram1_right :=
  run_from_zero row11985Orientation.signs 0 box11985_5_gram1_right

private def box11985_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram1_right 0 0 5 11 (-153897440570432) false).map Grid.toRows)
private def box11985_5_gram3_left : Option (Grid 12) := box11985_5_gram3_leftRows.map Grid.ofRows
private theorem box11985_5_gram3_left_eq : splitChild? row11985Orientation.signs box11985_5_gram1_right 0 0 5 11 (-153897440570432) false = box11985_5_gram3_left := by decide +kernel

private def box11985_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram1_right 0 0 5 11 (-153897440570432) true).map Grid.toRows)
private def box11985_5_gram3_right : Option (Grid 12) := box11985_5_gram3_rightRows.map Grid.ofRows
private theorem box11985_5_gram3_right_eq : splitChild? row11985Orientation.signs box11985_5_gram1_right 0 0 5 11 (-153897440570432) true = box11985_5_gram3_right := by decide +kernel

private def box11985_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram3_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5))).map Grid.toRows)
private def box11985_5_gram4_run0 : Option (Grid 12) := box11985_5_gram4_run0Rows.map Grid.ofRows
private theorem box11985_5_gram4_run0_eq : (box11985_5_gram3_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5)) = box11985_5_gram4_run0 := by decide +kernel

private theorem box11985_5_gram4_run : box11985_5_gram3_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5) = box11985_5_gram4_run0 :=
  box11985_5_gram4_run0_eq

def box11985_5_gram4 : Tree 12 := .close 3 0x92b6b29692b5
private theorem box11985_5_gram4_checked : box11985_5_gram4.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box11985_5_gram4_run (by decide +kernel)

private def box11985_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram3_right.bind (run row11985Orientation.signs 9 0xb173429674a5b37554ba53b792b6a7b5b285))).map Grid.toRows)
private def box11985_5_gram5_run0 : Option (Grid 12) := box11985_5_gram5_run0Rows.map Grid.ofRows
private theorem box11985_5_gram5_run0_eq : (box11985_5_gram3_right.bind (run row11985Orientation.signs 9 0xb173429674a5b37554ba53b792b6a7b5b285)) = box11985_5_gram5_run0 := by decide +kernel

private theorem box11985_5_gram5_run : box11985_5_gram3_right.bind (run row11985Orientation.signs 9 0xb173429674a5b37554ba53b792b6a7b5b285) = box11985_5_gram5_run0 :=
  box11985_5_gram5_run0_eq

private def box11985_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram5_run0 0 0 5 9 (-48464862780134) false).map Grid.toRows)
private def box11985_5_gram5_left : Option (Grid 12) := box11985_5_gram5_leftRows.map Grid.ofRows
private theorem box11985_5_gram5_left_eq : splitChild? row11985Orientation.signs box11985_5_gram5_run0 0 0 5 9 (-48464862780134) false = box11985_5_gram5_left := by decide +kernel

private def box11985_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram5_run0 0 0 5 9 (-48464862780134) true).map Grid.toRows)
private def box11985_5_gram5_right : Option (Grid 12) := box11985_5_gram5_rightRows.map Grid.ofRows
private theorem box11985_5_gram5_right_eq : splitChild? row11985Orientation.signs box11985_5_gram5_run0 0 0 5 9 (-48464862780134) true = box11985_5_gram5_right := by decide +kernel

private def box11985_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram5_left.bind (run row11985Orientation.signs 24 0xb17551b4b19471945194518381b2b172b4525142427142b974a6b29674958295b19476b2917254ba92b6b29692b5b495))).map Grid.toRows)
private def box11985_5_gram6_run0 : Option (Grid 12) := box11985_5_gram6_run0Rows.map Grid.ofRows
private theorem box11985_5_gram6_run0_eq : (box11985_5_gram5_left.bind (run row11985Orientation.signs 24 0xb17551b4b19471945194518381b2b172b4525142427142b974a6b29674958295b19476b2917254ba92b6b29692b5b495)) = box11985_5_gram6_run0 := by decide +kernel

private theorem box11985_5_gram6_run : box11985_5_gram5_left.bind (run row11985Orientation.signs 24 0xb17551b4b19471945194518381b2b172b4525142427142b974a6b29674958295b19476b2917254ba92b6b29692b5b495) = box11985_5_gram6_run0 :=
  box11985_5_gram6_run0_eq

def box11985_5_gram6 : Tree 12 := .close 24 0xb17551b4b19471945194518381b2b172b4525142427142b974a6b29674958295b19476b2917254ba92b6b29692b5b495
private theorem box11985_5_gram6_checked : box11985_5_gram6.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box11985_5_gram6_run (by decide +kernel)

private def box11985_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram5_right.bind (run row11985Orientation.signs 3 0x879574959385))).map Grid.toRows)
private def box11985_5_gram7_run0 : Option (Grid 12) := box11985_5_gram7_run0Rows.map Grid.ofRows
private theorem box11985_5_gram7_run0_eq : (box11985_5_gram5_right.bind (run row11985Orientation.signs 3 0x879574959385)) = box11985_5_gram7_run0 := by decide +kernel

private theorem box11985_5_gram7_run : box11985_5_gram5_right.bind (run row11985Orientation.signs 3 0x879574959385) = box11985_5_gram7_run0 :=
  box11985_5_gram7_run0_eq

private def box11985_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram7_run0 0 0 5 11 (-133195733489665) false).map Grid.toRows)
private def box11985_5_gram7_left : Option (Grid 12) := box11985_5_gram7_leftRows.map Grid.ofRows
private theorem box11985_5_gram7_left_eq : splitChild? row11985Orientation.signs box11985_5_gram7_run0 0 0 5 11 (-133195733489665) false = box11985_5_gram7_left := by decide +kernel

private def box11985_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram7_run0 0 0 5 11 (-133195733489665) true).map Grid.toRows)
private def box11985_5_gram7_right : Option (Grid 12) := box11985_5_gram7_rightRows.map Grid.ofRows
private theorem box11985_5_gram7_right_eq : splitChild? row11985Orientation.signs box11985_5_gram7_run0 0 0 5 11 (-133195733489665) true = box11985_5_gram7_right := by decide +kernel

private def box11985_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram7_left.bind (run row11985Orientation.signs 21 0x9154915351b2937291725142b1324271213054ba42b953b8329853b7429792b6b29692b582b5b495b375))).map Grid.toRows)
private def box11985_5_gram8_run0 : Option (Grid 12) := box11985_5_gram8_run0Rows.map Grid.ofRows
private theorem box11985_5_gram8_run0_eq : (box11985_5_gram7_left.bind (run row11985Orientation.signs 21 0x9154915351b2937291725142b1324271213054ba42b953b8329853b7429792b6b29692b582b5b495b375)) = box11985_5_gram8_run0 := by decide +kernel

private theorem box11985_5_gram8_run : box11985_5_gram7_left.bind (run row11985Orientation.signs 21 0x9154915351b2937291725142b1324271213054ba42b953b8329853b7429792b6b29692b582b5b495b375) = box11985_5_gram8_run0 :=
  box11985_5_gram8_run0_eq

def box11985_5_gram8 : Tree 12 := .close 21 0x9154915351b2937291725142b1324271213054ba42b953b8329853b7429792b6b29692b582b5b495b375
private theorem box11985_5_gram8_checked : box11985_5_gram8.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box11985_5_gram8_run (by decide +kernel)

private def box11985_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram7_right.bind (run row11985Orientation.signs 25 0x51b851b7b1a781a7a1975197b1a491a451a4a194a1729172213092b6a9b5b2953285a975a275b173a7b5a2b582b5b495b375))).map Grid.toRows)
private def box11985_5_gram9_run0 : Option (Grid 12) := box11985_5_gram9_run0Rows.map Grid.ofRows
private theorem box11985_5_gram9_run0_eq : (box11985_5_gram7_right.bind (run row11985Orientation.signs 25 0x51b851b7b1a781a7a1975197b1a491a451a4a194a1729172213092b6a9b5b2953285a975a275b173a7b5a2b582b5b495b375)) = box11985_5_gram9_run0 := by decide +kernel

private theorem box11985_5_gram9_run : box11985_5_gram7_right.bind (run row11985Orientation.signs 25 0x51b851b7b1a781a7a1975197b1a491a451a4a194a1729172213092b6a9b5b2953285a975a275b173a7b5a2b582b5b495b375) = box11985_5_gram9_run0 :=
  box11985_5_gram9_run0_eq

def box11985_5_gram9 : Tree 12 := .close 25 0x51b851b7b1a781a7a1975197b1a491a451a4a194a1729172213092b6a9b5b2953285a975a275b173a7b5a2b582b5b495b375
private theorem box11985_5_gram9_checked : box11985_5_gram9.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box11985_5_gram9_run (by decide +kernel)

def box11985_5_gram7 : Tree 12 := .split 3 0x879574959385 5 11 (-133195733489665) box11985_5_gram8 box11985_5_gram9
private theorem box11985_5_gram7_checked : box11985_5_gram7.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box11985_5_gram7_run box11985_5_gram7_left_eq box11985_5_gram7_right_eq box11985_5_gram8_checked box11985_5_gram9_checked

def box11985_5_gram5 : Tree 12 := .split 9 0xb173429674a5b37554ba53b792b6a7b5b285 5 9 (-48464862780134) box11985_5_gram6 box11985_5_gram7
private theorem box11985_5_gram5_checked : box11985_5_gram5.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box11985_5_gram5_run box11985_5_gram5_left_eq box11985_5_gram5_right_eq box11985_5_gram6_checked box11985_5_gram7_checked

def box11985_5_gram3 : Tree 12 := .split 0 0x0 5 11 (-153897440570432) box11985_5_gram4 box11985_5_gram5
private theorem box11985_5_gram3_checked : box11985_5_gram3.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box11985_5_gram3_run box11985_5_gram3_left_eq box11985_5_gram3_right_eq box11985_5_gram4_checked box11985_5_gram5_checked

def box11985_5_gram1 : Tree 12 := .split 2 0x53b8b495 5 9 (-77946171322582) box11985_5_gram2 box11985_5_gram3
private theorem box11985_5_gram1_checked : box11985_5_gram1.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box11985_5_gram1_run box11985_5_gram1_left_eq box11985_5_gram1_right_eq box11985_5_gram2_checked box11985_5_gram3_checked

private theorem box11985_5_gram10_run : box11985_5_gram0_right.bind (run row11985Orientation.signs 0 0x0) = box11985_5_gram0_right :=
  run_from_zero row11985Orientation.signs 0 box11985_5_gram0_right

private def box11985_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram0_right 0 0 5 9 (-104008834392724) false).map Grid.toRows)
private def box11985_5_gram10_left : Option (Grid 12) := box11985_5_gram10_leftRows.map Grid.ofRows
private theorem box11985_5_gram10_left_eq : splitChild? row11985Orientation.signs box11985_5_gram0_right 0 0 5 9 (-104008834392724) false = box11985_5_gram10_left := by decide +kernel

private def box11985_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram0_right 0 0 5 9 (-104008834392724) true).map Grid.toRows)
private def box11985_5_gram10_right : Option (Grid 12) := box11985_5_gram10_rightRows.map Grid.ofRows
private theorem box11985_5_gram10_right_eq : splitChild? row11985Orientation.signs box11985_5_gram0_right 0 0 5 9 (-104008834392724) true = box11985_5_gram10_right := by decide +kernel

private def box11985_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram10_left.bind (run row11985Orientation.signs 2 0xb4957495))).map Grid.toRows)
private def box11985_5_gram11_run0 : Option (Grid 12) := box11985_5_gram11_run0Rows.map Grid.ofRows
private theorem box11985_5_gram11_run0_eq : (box11985_5_gram10_left.bind (run row11985Orientation.signs 2 0xb4957495)) = box11985_5_gram11_run0 := by decide +kernel

private theorem box11985_5_gram11_run : box11985_5_gram10_left.bind (run row11985Orientation.signs 2 0xb4957495) = box11985_5_gram11_run0 :=
  box11985_5_gram11_run0_eq

private def box11985_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram11_run0 0 0 5 11 (-65738790323292) false).map Grid.toRows)
private def box11985_5_gram11_left : Option (Grid 12) := box11985_5_gram11_leftRows.map Grid.ofRows
private theorem box11985_5_gram11_left_eq : splitChild? row11985Orientation.signs box11985_5_gram11_run0 0 0 5 11 (-65738790323292) false = box11985_5_gram11_left := by decide +kernel

private def box11985_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram11_run0 0 0 5 11 (-65738790323292) true).map Grid.toRows)
private def box11985_5_gram11_right : Option (Grid 12) := box11985_5_gram11_rightRows.map Grid.ofRows
private theorem box11985_5_gram11_right_eq : splitChild? row11985Orientation.signs box11985_5_gram11_run0 0 0 5 11 (-65738790323292) true = box11985_5_gram11_right := by decide +kernel

private def box11985_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram11_left.bind (run row11985Orientation.signs 21 0x72412130321042b921b892b6b296829595b2b17292b6b296b194917274ba92b642b6b296a7b592b5b495))).map Grid.toRows)
private def box11985_5_gram12_run0 : Option (Grid 12) := box11985_5_gram12_run0Rows.map Grid.ofRows
private theorem box11985_5_gram12_run0_eq : (box11985_5_gram11_left.bind (run row11985Orientation.signs 21 0x72412130321042b921b892b6b296829595b2b17292b6b296b194917274ba92b642b6b296a7b592b5b495)) = box11985_5_gram12_run0 := by decide +kernel

private theorem box11985_5_gram12_run : box11985_5_gram11_left.bind (run row11985Orientation.signs 21 0x72412130321042b921b892b6b296829595b2b17292b6b296b194917274ba92b642b6b296a7b592b5b495) = box11985_5_gram12_run0 :=
  box11985_5_gram12_run0_eq

def box11985_5_gram12 : Tree 12 := .close 21 0x72412130321042b921b892b6b296829595b2b17292b6b296b194917274ba92b642b6b296a7b592b5b495
private theorem box11985_5_gram12_checked : box11985_5_gram12.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box11985_5_gram12_run (by decide +kernel)

private def box11985_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram11_right.bind (run row11985Orientation.signs 7 0x3120219792b6b296917474baa7b5))).map Grid.toRows)
private def box11985_5_gram13_run0 : Option (Grid 12) := box11985_5_gram13_run0Rows.map Grid.ofRows
private theorem box11985_5_gram13_run0_eq : (box11985_5_gram11_right.bind (run row11985Orientation.signs 7 0x3120219792b6b296917474baa7b5)) = box11985_5_gram13_run0 := by decide +kernel

private theorem box11985_5_gram13_run : box11985_5_gram11_right.bind (run row11985Orientation.signs 7 0x3120219792b6b296917474baa7b5) = box11985_5_gram13_run0 :=
  box11985_5_gram13_run0_eq

def box11985_5_gram13 : Tree 12 := .close 7 0x3120219792b6b296917474baa7b5
private theorem box11985_5_gram13_checked : box11985_5_gram13.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box11985_5_gram13_run (by decide +kernel)

def box11985_5_gram11 : Tree 12 := .split 2 0xb4957495 5 11 (-65738790323292) box11985_5_gram12 box11985_5_gram13
private theorem box11985_5_gram11_checked : box11985_5_gram11.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box11985_5_gram11_run box11985_5_gram11_left_eq box11985_5_gram11_right_eq box11985_5_gram12_checked box11985_5_gram13_checked

private theorem box11985_5_gram14_run : box11985_5_gram10_right.bind (run row11985Orientation.signs 0 0x0) = box11985_5_gram10_right :=
  run_from_zero row11985Orientation.signs 0 box11985_5_gram10_right

private def box11985_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram10_right 0 0 5 11 (-65738790323292) false).map Grid.toRows)
private def box11985_5_gram14_left : Option (Grid 12) := box11985_5_gram14_leftRows.map Grid.ofRows
private theorem box11985_5_gram14_left_eq : splitChild? row11985Orientation.signs box11985_5_gram10_right 0 0 5 11 (-65738790323292) false = box11985_5_gram14_left := by decide +kernel

private def box11985_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram10_right 0 0 5 11 (-65738790323292) true).map Grid.toRows)
private def box11985_5_gram14_right : Option (Grid 12) := box11985_5_gram14_rightRows.map Grid.ofRows
private theorem box11985_5_gram14_right_eq : splitChild? row11985Orientation.signs box11985_5_gram10_right 0 0 5 11 (-65738790323292) true = box11985_5_gram14_right := by decide +kernel

private theorem box11985_5_gram15_run : box11985_5_gram14_left.bind (run row11985Orientation.signs 0 0x0) = box11985_5_gram14_left :=
  run_from_zero row11985Orientation.signs 0 box11985_5_gram14_left

private def box11985_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram14_left 0 0 5 9 (-61496194315205) false).map Grid.toRows)
private def box11985_5_gram15_left : Option (Grid 12) := box11985_5_gram15_leftRows.map Grid.ofRows
private theorem box11985_5_gram15_left_eq : splitChild? row11985Orientation.signs box11985_5_gram14_left 0 0 5 9 (-61496194315205) false = box11985_5_gram15_left := by decide +kernel

private def box11985_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram14_left 0 0 5 9 (-61496194315205) true).map Grid.toRows)
private def box11985_5_gram15_right : Option (Grid 12) := box11985_5_gram15_rightRows.map Grid.ofRows
private theorem box11985_5_gram15_right_eq : splitChild? row11985Orientation.signs box11985_5_gram14_left 0 0 5 9 (-61496194315205) true = box11985_5_gram15_right := by decide +kernel

private def box11985_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram15_left.bind (run row11985Orientation.signs 1 0xb495))).map Grid.toRows)
private def box11985_5_gram16_run0 : Option (Grid 12) := box11985_5_gram16_run0Rows.map Grid.ofRows
private theorem box11985_5_gram16_run0_eq : (box11985_5_gram15_left.bind (run row11985Orientation.signs 1 0xb495)) = box11985_5_gram16_run0 := by decide +kernel

private theorem box11985_5_gram16_run : box11985_5_gram15_left.bind (run row11985Orientation.signs 1 0xb495) = box11985_5_gram16_run0 :=
  box11985_5_gram16_run0_eq

private def box11985_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram16_run0 0 0 5 11 (-89116408366095) false).map Grid.toRows)
private def box11985_5_gram16_left : Option (Grid 12) := box11985_5_gram16_leftRows.map Grid.ofRows
private theorem box11985_5_gram16_left_eq : splitChild? row11985Orientation.signs box11985_5_gram16_run0 0 0 5 11 (-89116408366095) false = box11985_5_gram16_left := by decide +kernel

private def box11985_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram16_run0 0 0 5 11 (-89116408366095) true).map Grid.toRows)
private def box11985_5_gram16_right : Option (Grid 12) := box11985_5_gram16_rightRows.map Grid.ofRows
private theorem box11985_5_gram16_right_eq : splitChild? row11985Orientation.signs box11985_5_gram16_run0 0 0 5 11 (-89116408366095) true = box11985_5_gram16_right := by decide +kernel

private def box11985_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram16_left.bind (run row11985Orientation.signs 18 0x92b6b29676b2917292b6b29692b6b29692b6b296429674ba54ba92b6b296a7b592b5b495))).map Grid.toRows)
private def box11985_5_gram17_run0 : Option (Grid 12) := box11985_5_gram17_run0Rows.map Grid.ofRows
private theorem box11985_5_gram17_run0_eq : (box11985_5_gram16_left.bind (run row11985Orientation.signs 18 0x92b6b29676b2917292b6b29692b6b29692b6b296429674ba54ba92b6b296a7b592b5b495)) = box11985_5_gram17_run0 := by decide +kernel

private theorem box11985_5_gram17_run : box11985_5_gram16_left.bind (run row11985Orientation.signs 18 0x92b6b29676b2917292b6b29692b6b29692b6b296429674ba54ba92b6b296a7b592b5b495) = box11985_5_gram17_run0 :=
  box11985_5_gram17_run0_eq

private def box11985_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram17_run0 0 0 5 9 (-82752514353965) false).map Grid.toRows)
private def box11985_5_gram17_left : Option (Grid 12) := box11985_5_gram17_leftRows.map Grid.ofRows
private theorem box11985_5_gram17_left_eq : splitChild? row11985Orientation.signs box11985_5_gram17_run0 0 0 5 9 (-82752514353965) false = box11985_5_gram17_left := by decide +kernel

private def box11985_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram17_run0 0 0 5 9 (-82752514353965) true).map Grid.toRows)
private def box11985_5_gram17_right : Option (Grid 12) := box11985_5_gram17_rightRows.map Grid.ofRows
private theorem box11985_5_gram17_right_eq : splitChild? row11985Orientation.signs box11985_5_gram17_run0 0 0 5 9 (-82752514353965) true = box11985_5_gram17_right := by decide +kernel

private def box11985_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram17_left.bind (run row11985Orientation.signs 8 0xb572724142b992b6b29692b5b4957495))).map Grid.toRows)
private def box11985_5_gram18_run0 : Option (Grid 12) := box11985_5_gram18_run0Rows.map Grid.ofRows
private theorem box11985_5_gram18_run0_eq : (box11985_5_gram17_left.bind (run row11985Orientation.signs 8 0xb572724142b992b6b29692b5b4957495)) = box11985_5_gram18_run0 := by decide +kernel

private theorem box11985_5_gram18_run : box11985_5_gram17_left.bind (run row11985Orientation.signs 8 0xb572724142b992b6b29692b5b4957495) = box11985_5_gram18_run0 :=
  box11985_5_gram18_run0_eq

def box11985_5_gram18 : Tree 12 := .close 8 0xb572724142b992b6b29692b5b4957495
private theorem box11985_5_gram18_checked : box11985_5_gram18.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box11985_5_gram18_run (by decide +kernel)

private def box11985_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram17_right.bind (run row11985Orientation.signs 6 0x7695a194719465b97495a975))).map Grid.toRows)
private def box11985_5_gram19_run0 : Option (Grid 12) := box11985_5_gram19_run0Rows.map Grid.ofRows
private theorem box11985_5_gram19_run0_eq : (box11985_5_gram17_right.bind (run row11985Orientation.signs 6 0x7695a194719465b97495a975)) = box11985_5_gram19_run0 := by decide +kernel

private theorem box11985_5_gram19_run : box11985_5_gram17_right.bind (run row11985Orientation.signs 6 0x7695a194719465b97495a975) = box11985_5_gram19_run0 :=
  box11985_5_gram19_run0_eq

private def box11985_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram19_run0 0 0 5 11 (-100805217387497) false).map Grid.toRows)
private def box11985_5_gram19_left : Option (Grid 12) := box11985_5_gram19_leftRows.map Grid.ofRows
private theorem box11985_5_gram19_left_eq : splitChild? row11985Orientation.signs box11985_5_gram19_run0 0 0 5 11 (-100805217387497) false = box11985_5_gram19_left := by decide +kernel

private def box11985_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram19_run0 0 0 5 11 (-100805217387497) true).map Grid.toRows)
private def box11985_5_gram19_right : Option (Grid 12) := box11985_5_gram19_rightRows.map Grid.ofRows
private theorem box11985_5_gram19_right_eq : splitChild? row11985Orientation.signs box11985_5_gram19_run0 0 0 5 11 (-100805217387497) true = box11985_5_gram19_right := by decide +kernel

private def box11985_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram19_left.bind (run row11985Orientation.signs 17 0xa752a271724174ba42b9a2974297a19792b674a6b296a9b5a7b597b5a2b592b5b495))).map Grid.toRows)
private def box11985_5_gram20_run0 : Option (Grid 12) := box11985_5_gram20_run0Rows.map Grid.ofRows
private theorem box11985_5_gram20_run0_eq : (box11985_5_gram19_left.bind (run row11985Orientation.signs 17 0xa752a271724174ba42b9a2974297a19792b674a6b296a9b5a7b597b5a2b592b5b495)) = box11985_5_gram20_run0 := by decide +kernel

private theorem box11985_5_gram20_run : box11985_5_gram19_left.bind (run row11985Orientation.signs 17 0xa752a271724174ba42b9a2974297a19792b674a6b296a9b5a7b597b5a2b592b5b495) = box11985_5_gram20_run0 :=
  box11985_5_gram20_run0_eq

def box11985_5_gram20 : Tree 12 := .close 17 0xa752a271724174ba42b9a2974297a19792b674a6b296a9b5a7b597b5a2b592b5b495
private theorem box11985_5_gram20_checked : box11985_5_gram20.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box11985_5_gram20_run (by decide +kernel)

private def box11985_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram19_right.bind (run row11985Orientation.signs 5 0x917474baa7b597b5b495))).map Grid.toRows)
private def box11985_5_gram21_run0 : Option (Grid 12) := box11985_5_gram21_run0Rows.map Grid.ofRows
private theorem box11985_5_gram21_run0_eq : (box11985_5_gram19_right.bind (run row11985Orientation.signs 5 0x917474baa7b597b5b495)) = box11985_5_gram21_run0 := by decide +kernel

private theorem box11985_5_gram21_run : box11985_5_gram19_right.bind (run row11985Orientation.signs 5 0x917474baa7b597b5b495) = box11985_5_gram21_run0 :=
  box11985_5_gram21_run0_eq

def box11985_5_gram21 : Tree 12 := .close 5 0x917474baa7b597b5b495
private theorem box11985_5_gram21_checked : box11985_5_gram21.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box11985_5_gram21_run (by decide +kernel)

def box11985_5_gram19 : Tree 12 := .split 6 0x7695a194719465b97495a975 5 11 (-100805217387497) box11985_5_gram20 box11985_5_gram21
private theorem box11985_5_gram19_checked : box11985_5_gram19.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram17_right = true :=
  Tree.checkToFrom_split_eq box11985_5_gram19_run box11985_5_gram19_left_eq box11985_5_gram19_right_eq box11985_5_gram20_checked box11985_5_gram21_checked

def box11985_5_gram17 : Tree 12 := .split 18 0x92b6b29676b2917292b6b29692b6b29692b6b296429674ba54ba92b6b296a7b592b5b495 5 9 (-82752514353965) box11985_5_gram18 box11985_5_gram19
private theorem box11985_5_gram17_checked : box11985_5_gram17.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box11985_5_gram17_run box11985_5_gram17_left_eq box11985_5_gram17_right_eq box11985_5_gram18_checked box11985_5_gram19_checked

private def box11985_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram16_right.bind (run row11985Orientation.signs 1 0xa7b5))).map Grid.toRows)
private def box11985_5_gram22_run0 : Option (Grid 12) := box11985_5_gram22_run0Rows.map Grid.ofRows
private theorem box11985_5_gram22_run0_eq : (box11985_5_gram16_right.bind (run row11985Orientation.signs 1 0xa7b5)) = box11985_5_gram22_run0 := by decide +kernel

private theorem box11985_5_gram22_run : box11985_5_gram16_right.bind (run row11985Orientation.signs 1 0xa7b5) = box11985_5_gram22_run0 :=
  box11985_5_gram22_run0_eq

private def box11985_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram22_run0 0 0 5 9 (-82752514353965) false).map Grid.toRows)
private def box11985_5_gram22_left : Option (Grid 12) := box11985_5_gram22_leftRows.map Grid.ofRows
private theorem box11985_5_gram22_left_eq : splitChild? row11985Orientation.signs box11985_5_gram22_run0 0 0 5 9 (-82752514353965) false = box11985_5_gram22_left := by decide +kernel

private def box11985_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram22_run0 0 0 5 9 (-82752514353965) true).map Grid.toRows)
private def box11985_5_gram22_right : Option (Grid 12) := box11985_5_gram22_rightRows.map Grid.ofRows
private theorem box11985_5_gram22_right_eq : splitChild? row11985Orientation.signs box11985_5_gram22_run0 0 0 5 9 (-82752514353965) true = box11985_5_gram22_right := by decide +kernel

private def box11985_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram22_left.bind (run row11985Orientation.signs 4 0x92b6b29692b5b495))).map Grid.toRows)
private def box11985_5_gram23_run0 : Option (Grid 12) := box11985_5_gram23_run0Rows.map Grid.ofRows
private theorem box11985_5_gram23_run0_eq : (box11985_5_gram22_left.bind (run row11985Orientation.signs 4 0x92b6b29692b5b495)) = box11985_5_gram23_run0 := by decide +kernel

private theorem box11985_5_gram23_run : box11985_5_gram22_left.bind (run row11985Orientation.signs 4 0x92b6b29692b5b495) = box11985_5_gram23_run0 :=
  box11985_5_gram23_run0_eq

private def box11985_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram23_run0 0 0 5 11 (-77427599344694) false).map Grid.toRows)
private def box11985_5_gram23_left : Option (Grid 12) := box11985_5_gram23_leftRows.map Grid.ofRows
private theorem box11985_5_gram23_left_eq : splitChild? row11985Orientation.signs box11985_5_gram23_run0 0 0 5 11 (-77427599344694) false = box11985_5_gram23_left := by decide +kernel

private def box11985_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram23_run0 0 0 5 11 (-77427599344694) true).map Grid.toRows)
private def box11985_5_gram23_right : Option (Grid 12) := box11985_5_gram23_rightRows.map Grid.ofRows
private theorem box11985_5_gram23_right_eq : splitChild? row11985Orientation.signs box11985_5_gram23_run0 0 0 5 11 (-77427599344694) true = box11985_5_gram23_right := by decide +kernel

private def box11985_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram23_left.bind (run row11985Orientation.signs 9 0x9174917274ba92b6b296a7b597b592b5b495))).map Grid.toRows)
private def box11985_5_gram24_run0 : Option (Grid 12) := box11985_5_gram24_run0Rows.map Grid.ofRows
private theorem box11985_5_gram24_run0_eq : (box11985_5_gram23_left.bind (run row11985Orientation.signs 9 0x9174917274ba92b6b296a7b597b592b5b495)) = box11985_5_gram24_run0 := by decide +kernel

private theorem box11985_5_gram24_run : box11985_5_gram23_left.bind (run row11985Orientation.signs 9 0x9174917274ba92b6b296a7b597b592b5b495) = box11985_5_gram24_run0 :=
  box11985_5_gram24_run0_eq

def box11985_5_gram24 : Tree 12 := .close 9 0x9174917274ba92b6b296a7b597b592b5b495
private theorem box11985_5_gram24_checked : box11985_5_gram24.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box11985_5_gram24_run (by decide +kernel)

private def box11985_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram23_right.bind (run row11985Orientation.signs 9 0x71949174917274ba92b6b296a7b597b592b5))).map Grid.toRows)
private def box11985_5_gram25_run0 : Option (Grid 12) := box11985_5_gram25_run0Rows.map Grid.ofRows
private theorem box11985_5_gram25_run0_eq : (box11985_5_gram23_right.bind (run row11985Orientation.signs 9 0x71949174917274ba92b6b296a7b597b592b5)) = box11985_5_gram25_run0 := by decide +kernel

private theorem box11985_5_gram25_run : box11985_5_gram23_right.bind (run row11985Orientation.signs 9 0x71949174917274ba92b6b296a7b597b592b5) = box11985_5_gram25_run0 :=
  box11985_5_gram25_run0_eq

def box11985_5_gram25 : Tree 12 := .close 9 0x71949174917274ba92b6b296a7b597b592b5
private theorem box11985_5_gram25_checked : box11985_5_gram25.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box11985_5_gram25_run (by decide +kernel)

def box11985_5_gram23 : Tree 12 := .split 4 0x92b6b29692b5b495 5 11 (-77427599344694) box11985_5_gram24 box11985_5_gram25
private theorem box11985_5_gram23_checked : box11985_5_gram23.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box11985_5_gram23_run box11985_5_gram23_left_eq box11985_5_gram23_right_eq box11985_5_gram24_checked box11985_5_gram25_checked

private def box11985_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram22_right.bind (run row11985Orientation.signs 3 0xb8958295a975))).map Grid.toRows)
private def box11985_5_gram26_run0 : Option (Grid 12) := box11985_5_gram26_run0Rows.map Grid.ofRows
private theorem box11985_5_gram26_run0_eq : (box11985_5_gram22_right.bind (run row11985Orientation.signs 3 0xb8958295a975)) = box11985_5_gram26_run0 := by decide +kernel

private theorem box11985_5_gram26_run : box11985_5_gram22_right.bind (run row11985Orientation.signs 3 0xb8958295a975) = box11985_5_gram26_run0 :=
  box11985_5_gram26_run0_eq

private def box11985_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram26_run0 0 0 5 11 (-77427599344694) false).map Grid.toRows)
private def box11985_5_gram26_left : Option (Grid 12) := box11985_5_gram26_leftRows.map Grid.ofRows
private theorem box11985_5_gram26_left_eq : splitChild? row11985Orientation.signs box11985_5_gram26_run0 0 0 5 11 (-77427599344694) false = box11985_5_gram26_left := by decide +kernel

private def box11985_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram26_run0 0 0 5 11 (-77427599344694) true).map Grid.toRows)
private def box11985_5_gram26_right : Option (Grid 12) := box11985_5_gram26_rightRows.map Grid.ofRows
private theorem box11985_5_gram26_right_eq : splitChild? row11985Orientation.signs box11985_5_gram26_run0 0 0 5 11 (-77427599344694) true = box11985_5_gram26_right := by decide +kernel

private def box11985_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram26_left.bind (run row11985Orientation.signs 14 0x974191a791a4a1947194917274bab4a992b6a9b5a7b597b5b495b285))).map Grid.toRows)
private def box11985_5_gram27_run0 : Option (Grid 12) := box11985_5_gram27_run0Rows.map Grid.ofRows
private theorem box11985_5_gram27_run0_eq : (box11985_5_gram26_left.bind (run row11985Orientation.signs 14 0x974191a791a4a1947194917274bab4a992b6a9b5a7b597b5b495b285)) = box11985_5_gram27_run0 := by decide +kernel

private theorem box11985_5_gram27_run : box11985_5_gram26_left.bind (run row11985Orientation.signs 14 0x974191a791a4a1947194917274bab4a992b6a9b5a7b597b5b495b285) = box11985_5_gram27_run0 :=
  box11985_5_gram27_run0_eq

def box11985_5_gram27 : Tree 12 := .close 14 0x974191a791a4a1947194917274bab4a992b6a9b5a7b597b5b495b285
private theorem box11985_5_gram27_checked : box11985_5_gram27.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram26_left = true :=
  Tree.checkToFrom_close_eq box11985_5_gram27_run (by decide +kernel)

private def box11985_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram26_right.bind (run row11985Orientation.signs 13 0x91749172213032102197926591a474ba65b9b4a9a9b5a7b597b5))).map Grid.toRows)
private def box11985_5_gram28_run0 : Option (Grid 12) := box11985_5_gram28_run0Rows.map Grid.ofRows
private theorem box11985_5_gram28_run0_eq : (box11985_5_gram26_right.bind (run row11985Orientation.signs 13 0x91749172213032102197926591a474ba65b9b4a9a9b5a7b597b5)) = box11985_5_gram28_run0 := by decide +kernel

private theorem box11985_5_gram28_run : box11985_5_gram26_right.bind (run row11985Orientation.signs 13 0x91749172213032102197926591a474ba65b9b4a9a9b5a7b597b5) = box11985_5_gram28_run0 :=
  box11985_5_gram28_run0_eq

def box11985_5_gram28 : Tree 12 := .close 13 0x91749172213032102197926591a474ba65b9b4a9a9b5a7b597b5
private theorem box11985_5_gram28_checked : box11985_5_gram28.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram26_right = true :=
  Tree.checkToFrom_close_eq box11985_5_gram28_run (by decide +kernel)

def box11985_5_gram26 : Tree 12 := .split 3 0xb8958295a975 5 11 (-77427599344694) box11985_5_gram27 box11985_5_gram28
private theorem box11985_5_gram26_checked : box11985_5_gram26.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram22_right = true :=
  Tree.checkToFrom_split_eq box11985_5_gram26_run box11985_5_gram26_left_eq box11985_5_gram26_right_eq box11985_5_gram27_checked box11985_5_gram28_checked

def box11985_5_gram22 : Tree 12 := .split 1 0xa7b5 5 9 (-82752514353965) box11985_5_gram23 box11985_5_gram26
private theorem box11985_5_gram22_checked : box11985_5_gram22.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box11985_5_gram22_run box11985_5_gram22_left_eq box11985_5_gram22_right_eq box11985_5_gram23_checked box11985_5_gram26_checked

def box11985_5_gram16 : Tree 12 := .split 1 0xb495 5 11 (-89116408366095) box11985_5_gram17 box11985_5_gram22
private theorem box11985_5_gram16_checked : box11985_5_gram16.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box11985_5_gram16_run box11985_5_gram16_left_eq box11985_5_gram16_right_eq box11985_5_gram17_checked box11985_5_gram22_checked

private theorem box11985_5_gram29_run : box11985_5_gram15_right.bind (run row11985Orientation.signs 0 0x0) = box11985_5_gram15_right :=
  run_from_zero row11985Orientation.signs 0 box11985_5_gram15_right

private def box11985_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram15_right 0 0 5 11 (-89116408366095) false).map Grid.toRows)
private def box11985_5_gram29_left : Option (Grid 12) := box11985_5_gram29_leftRows.map Grid.ofRows
private theorem box11985_5_gram29_left_eq : splitChild? row11985Orientation.signs box11985_5_gram15_right 0 0 5 11 (-89116408366095) false = box11985_5_gram29_left := by decide +kernel

private def box11985_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram15_right 0 0 5 11 (-89116408366095) true).map Grid.toRows)
private def box11985_5_gram29_right : Option (Grid 12) := box11985_5_gram29_rightRows.map Grid.ofRows
private theorem box11985_5_gram29_right_eq : splitChild? row11985Orientation.signs box11985_5_gram15_right 0 0 5 11 (-89116408366095) true = box11985_5_gram29_right := by decide +kernel

private def box11985_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram29_left.bind (run row11985Orientation.signs 4 0x54baa7b5a2b5b495))).map Grid.toRows)
private def box11985_5_gram30_run0 : Option (Grid 12) := box11985_5_gram30_run0Rows.map Grid.ofRows
private theorem box11985_5_gram30_run0_eq : (box11985_5_gram29_left.bind (run row11985Orientation.signs 4 0x54baa7b5a2b5b495)) = box11985_5_gram30_run0 := by decide +kernel

private theorem box11985_5_gram30_run : box11985_5_gram29_left.bind (run row11985Orientation.signs 4 0x54baa7b5a2b5b495) = box11985_5_gram30_run0 :=
  box11985_5_gram30_run0_eq

private def box11985_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram30_run0 0 0 5 9 (-40239874276446) false).map Grid.toRows)
private def box11985_5_gram30_left : Option (Grid 12) := box11985_5_gram30_leftRows.map Grid.ofRows
private theorem box11985_5_gram30_left_eq : splitChild? row11985Orientation.signs box11985_5_gram30_run0 0 0 5 9 (-40239874276446) false = box11985_5_gram30_left := by decide +kernel

private def box11985_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram30_run0 0 0 5 9 (-40239874276446) true).map Grid.toRows)
private def box11985_5_gram30_right : Option (Grid 12) := box11985_5_gram30_rightRows.map Grid.ofRows
private theorem box11985_5_gram30_right_eq : splitChild? row11985Orientation.signs box11985_5_gram30_run0 0 0 5 9 (-40239874276446) true = box11985_5_gram30_right := by decide +kernel

private def box11985_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram30_left.bind (run row11985Orientation.signs 10 0xa194917287ba54ba92b6b276a9b5b4957495a975))).map Grid.toRows)
private def box11985_5_gram31_run0 : Option (Grid 12) := box11985_5_gram31_run0Rows.map Grid.ofRows
private theorem box11985_5_gram31_run0_eq : (box11985_5_gram30_left.bind (run row11985Orientation.signs 10 0xa194917287ba54ba92b6b276a9b5b4957495a975)) = box11985_5_gram31_run0 := by decide +kernel

private theorem box11985_5_gram31_run : box11985_5_gram30_left.bind (run row11985Orientation.signs 10 0xa194917287ba54ba92b6b276a9b5b4957495a975) = box11985_5_gram31_run0 :=
  box11985_5_gram31_run0_eq

private def box11985_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram31_run0 0 0 5 11 (-100805217387497) false).map Grid.toRows)
private def box11985_5_gram31_left : Option (Grid 12) := box11985_5_gram31_leftRows.map Grid.ofRows
private theorem box11985_5_gram31_left_eq : splitChild? row11985Orientation.signs box11985_5_gram31_run0 0 0 5 11 (-100805217387497) false = box11985_5_gram31_left := by decide +kernel

private def box11985_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram31_run0 0 0 5 11 (-100805217387497) true).map Grid.toRows)
private def box11985_5_gram31_right : Option (Grid 12) := box11985_5_gram31_rightRows.map Grid.ofRows
private theorem box11985_5_gram31_right_eq : splitChild? row11985Orientation.signs box11985_5_gram31_run0 0 0 5 11 (-100805217387497) true = box11985_5_gram31_right := by decide +kernel

private def box11985_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram31_left.bind (run row11985Orientation.signs 11 0x9174718374ba91a781a7a9b5a7b597b587b5b895b495))).map Grid.toRows)
private def box11985_5_gram32_run0 : Option (Grid 12) := box11985_5_gram32_run0Rows.map Grid.ofRows
private theorem box11985_5_gram32_run0_eq : (box11985_5_gram31_left.bind (run row11985Orientation.signs 11 0x9174718374ba91a781a7a9b5a7b597b587b5b895b495)) = box11985_5_gram32_run0 := by decide +kernel

private theorem box11985_5_gram32_run : box11985_5_gram31_left.bind (run row11985Orientation.signs 11 0x9174718374ba91a781a7a9b5a7b597b587b5b895b495) = box11985_5_gram32_run0 :=
  box11985_5_gram32_run0_eq

def box11985_5_gram32 : Tree 12 := .close 11 0x9174718374ba91a781a7a9b5a7b597b587b5b895b495
private theorem box11985_5_gram32_checked : box11985_5_gram32.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram31_left = true :=
  Tree.checkToFrom_close_eq box11985_5_gram32_run (by decide +kernel)

private def box11985_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram31_right.bind (run row11985Orientation.signs 10 0x974191a791a4a194917274baa9b5a7b597b5b495))).map Grid.toRows)
private def box11985_5_gram33_run0 : Option (Grid 12) := box11985_5_gram33_run0Rows.map Grid.ofRows
private theorem box11985_5_gram33_run0_eq : (box11985_5_gram31_right.bind (run row11985Orientation.signs 10 0x974191a791a4a194917274baa9b5a7b597b5b495)) = box11985_5_gram33_run0 := by decide +kernel

private theorem box11985_5_gram33_run : box11985_5_gram31_right.bind (run row11985Orientation.signs 10 0x974191a791a4a194917274baa9b5a7b597b5b495) = box11985_5_gram33_run0 :=
  box11985_5_gram33_run0_eq

def box11985_5_gram33 : Tree 12 := .close 10 0x974191a791a4a194917274baa9b5a7b597b5b495
private theorem box11985_5_gram33_checked : box11985_5_gram33.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram31_right = true :=
  Tree.checkToFrom_close_eq box11985_5_gram33_run (by decide +kernel)

def box11985_5_gram31 : Tree 12 := .split 10 0xa194917287ba54ba92b6b276a9b5b4957495a975 5 11 (-100805217387497) box11985_5_gram32 box11985_5_gram33
private theorem box11985_5_gram31_checked : box11985_5_gram31.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram30_left = true :=
  Tree.checkToFrom_split_eq box11985_5_gram31_run box11985_5_gram31_left_eq box11985_5_gram31_right_eq box11985_5_gram32_checked box11985_5_gram33_checked

private def box11985_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram30_right.bind (run row11985Orientation.signs 27 0x72312130321071bab1a821a7b19772a5b194a1949172a271213032102197a975926591a4a194917265b992b6b276a9b597b5b495a975))).map Grid.toRows)
private def box11985_5_gram34_run0 : Option (Grid 12) := box11985_5_gram34_run0Rows.map Grid.ofRows
private theorem box11985_5_gram34_run0_eq : (box11985_5_gram30_right.bind (run row11985Orientation.signs 27 0x72312130321071bab1a821a7b19772a5b194a1949172a271213032102197a975926591a4a194917265b992b6b276a9b597b5b495a975)) = box11985_5_gram34_run0 := by decide +kernel

private theorem box11985_5_gram34_run : box11985_5_gram30_right.bind (run row11985Orientation.signs 27 0x72312130321071bab1a821a7b19772a5b194a1949172a271213032102197a975926591a4a194917265b992b6b276a9b597b5b495a975) = box11985_5_gram34_run0 :=
  box11985_5_gram34_run0_eq

def box11985_5_gram34 : Tree 12 := .close 27 0x72312130321071bab1a821a7b19772a5b194a1949172a271213032102197a975926591a4a194917265b992b6b276a9b597b5b495a975
private theorem box11985_5_gram34_checked : box11985_5_gram34.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram30_right = true :=
  Tree.checkToFrom_close_eq box11985_5_gram34_run (by decide +kernel)

def box11985_5_gram30 : Tree 12 := .split 4 0x54baa7b5a2b5b495 5 9 (-40239874276446) box11985_5_gram31 box11985_5_gram34
private theorem box11985_5_gram30_checked : box11985_5_gram30.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram29_left = true :=
  Tree.checkToFrom_split_eq box11985_5_gram30_run box11985_5_gram30_left_eq box11985_5_gram30_right_eq box11985_5_gram31_checked box11985_5_gram34_checked

private def box11985_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram29_right.bind (run row11985Orientation.signs 1 0xa7b5))).map Grid.toRows)
private def box11985_5_gram35_run0 : Option (Grid 12) := box11985_5_gram35_run0Rows.map Grid.ofRows
private theorem box11985_5_gram35_run0_eq : (box11985_5_gram29_right.bind (run row11985Orientation.signs 1 0xa7b5)) = box11985_5_gram35_run0 := by decide +kernel

private theorem box11985_5_gram35_run : box11985_5_gram29_right.bind (run row11985Orientation.signs 1 0xa7b5) = box11985_5_gram35_run0 :=
  box11985_5_gram35_run0_eq

private def box11985_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram35_run0 0 0 5 9 (-40239874276446) false).map Grid.toRows)
private def box11985_5_gram35_left : Option (Grid 12) := box11985_5_gram35_leftRows.map Grid.ofRows
private theorem box11985_5_gram35_left_eq : splitChild? row11985Orientation.signs box11985_5_gram35_run0 0 0 5 9 (-40239874276446) false = box11985_5_gram35_left := by decide +kernel

private def box11985_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram35_run0 0 0 5 9 (-40239874276446) true).map Grid.toRows)
private def box11985_5_gram35_right : Option (Grid 12) := box11985_5_gram35_rightRows.map Grid.ofRows
private theorem box11985_5_gram35_right_eq : splitChild? row11985Orientation.signs box11985_5_gram35_run0 0 0 5 9 (-40239874276446) true = box11985_5_gram35_right := by decide +kernel

private def box11985_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram35_left.bind (run row11985Orientation.signs 9 0xa1949172926591a465b9a9b597b5b495a975))).map Grid.toRows)
private def box11985_5_gram36_run0 : Option (Grid 12) := box11985_5_gram36_run0Rows.map Grid.ofRows
private theorem box11985_5_gram36_run0_eq : (box11985_5_gram35_left.bind (run row11985Orientation.signs 9 0xa1949172926591a465b9a9b597b5b495a975)) = box11985_5_gram36_run0 := by decide +kernel

private theorem box11985_5_gram36_run : box11985_5_gram35_left.bind (run row11985Orientation.signs 9 0xa1949172926591a465b9a9b597b5b495a975) = box11985_5_gram36_run0 :=
  box11985_5_gram36_run0_eq

private def box11985_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram36_run0 0 0 5 11 (-77427599344694) false).map Grid.toRows)
private def box11985_5_gram36_left : Option (Grid 12) := box11985_5_gram36_leftRows.map Grid.ofRows
private theorem box11985_5_gram36_left_eq : splitChild? row11985Orientation.signs box11985_5_gram36_run0 0 0 5 11 (-77427599344694) false = box11985_5_gram36_left := by decide +kernel

private def box11985_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram36_run0 0 0 5 11 (-77427599344694) true).map Grid.toRows)
private def box11985_5_gram36_right : Option (Grid 12) := box11985_5_gram36_rightRows.map Grid.ofRows
private theorem box11985_5_gram36_right_eq : splitChild? row11985Orientation.signs box11985_5_gram36_run0 0 0 5 11 (-77427599344694) true = box11985_5_gram36_right := by decide +kernel

private def box11985_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram36_left.bind (run row11985Orientation.signs 8 0x917474bab4a991a7a9b5a7b597b5b495))).map Grid.toRows)
private def box11985_5_gram37_run0 : Option (Grid 12) := box11985_5_gram37_run0Rows.map Grid.ofRows
private theorem box11985_5_gram37_run0_eq : (box11985_5_gram36_left.bind (run row11985Orientation.signs 8 0x917474bab4a991a7a9b5a7b597b5b495)) = box11985_5_gram37_run0 := by decide +kernel

private theorem box11985_5_gram37_run : box11985_5_gram36_left.bind (run row11985Orientation.signs 8 0x917474bab4a991a7a9b5a7b597b5b495) = box11985_5_gram37_run0 :=
  box11985_5_gram37_run0_eq

def box11985_5_gram37 : Tree 12 := .close 8 0x917474bab4a991a7a9b5a7b597b5b495
private theorem box11985_5_gram37_checked : box11985_5_gram37.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram36_left = true :=
  Tree.checkToFrom_close_eq box11985_5_gram37_run (by decide +kernel)

private def box11985_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram36_right.bind (run row11985Orientation.signs 8 0x9174974174bab4a991a7a9b5a7b597b5))).map Grid.toRows)
private def box11985_5_gram38_run0 : Option (Grid 12) := box11985_5_gram38_run0Rows.map Grid.ofRows
private theorem box11985_5_gram38_run0_eq : (box11985_5_gram36_right.bind (run row11985Orientation.signs 8 0x9174974174bab4a991a7a9b5a7b597b5)) = box11985_5_gram38_run0 := by decide +kernel

private theorem box11985_5_gram38_run : box11985_5_gram36_right.bind (run row11985Orientation.signs 8 0x9174974174bab4a991a7a9b5a7b597b5) = box11985_5_gram38_run0 :=
  box11985_5_gram38_run0_eq

def box11985_5_gram38 : Tree 12 := .close 8 0x9174974174bab4a991a7a9b5a7b597b5
private theorem box11985_5_gram38_checked : box11985_5_gram38.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram36_right = true :=
  Tree.checkToFrom_close_eq box11985_5_gram38_run (by decide +kernel)

def box11985_5_gram36 : Tree 12 := .split 9 0xa1949172926591a465b9a9b597b5b495a975 5 11 (-77427599344694) box11985_5_gram37 box11985_5_gram38
private theorem box11985_5_gram36_checked : box11985_5_gram36.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram35_left = true :=
  Tree.checkToFrom_split_eq box11985_5_gram36_run box11985_5_gram36_left_eq box11985_5_gram36_right_eq box11985_5_gram37_checked box11985_5_gram38_checked

private def box11985_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram35_right.bind (run row11985Orientation.signs 11 0x956292712130321021977295926591a465b9a9b5a975))).map Grid.toRows)
private def box11985_5_gram39_run0 : Option (Grid 12) := box11985_5_gram39_run0Rows.map Grid.ofRows
private theorem box11985_5_gram39_run0_eq : (box11985_5_gram35_right.bind (run row11985Orientation.signs 11 0x956292712130321021977295926591a465b9a9b5a975)) = box11985_5_gram39_run0 := by decide +kernel

private theorem box11985_5_gram39_run : box11985_5_gram35_right.bind (run row11985Orientation.signs 11 0x956292712130321021977295926591a465b9a9b5a975) = box11985_5_gram39_run0 :=
  box11985_5_gram39_run0_eq

def box11985_5_gram39 : Tree 12 := .close 11 0x956292712130321021977295926591a465b9a9b5a975
private theorem box11985_5_gram39_checked : box11985_5_gram39.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box11985_5_gram39_run (by decide +kernel)

def box11985_5_gram35 : Tree 12 := .split 1 0xa7b5 5 9 (-40239874276446) box11985_5_gram36 box11985_5_gram39
private theorem box11985_5_gram35_checked : box11985_5_gram35.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram29_right = true :=
  Tree.checkToFrom_split_eq box11985_5_gram35_run box11985_5_gram35_left_eq box11985_5_gram35_right_eq box11985_5_gram36_checked box11985_5_gram39_checked

def box11985_5_gram29 : Tree 12 := .split 0 0x0 5 11 (-89116408366095) box11985_5_gram30 box11985_5_gram35
private theorem box11985_5_gram29_checked : box11985_5_gram29.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box11985_5_gram29_run box11985_5_gram29_left_eq box11985_5_gram29_right_eq box11985_5_gram30_checked box11985_5_gram35_checked

def box11985_5_gram15 : Tree 12 := .split 0 0x0 5 9 (-61496194315205) box11985_5_gram16 box11985_5_gram29
private theorem box11985_5_gram15_checked : box11985_5_gram15.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box11985_5_gram15_run box11985_5_gram15_left_eq box11985_5_gram15_right_eq box11985_5_gram16_checked box11985_5_gram29_checked

private def box11985_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram14_right.bind (run row11985Orientation.signs 10 0xb5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5))).map Grid.toRows)
private def box11985_5_gram40_run0 : Option (Grid 12) := box11985_5_gram40_run0Rows.map Grid.ofRows
private theorem box11985_5_gram40_run0_eq : (box11985_5_gram14_right.bind (run row11985Orientation.signs 10 0xb5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5)) = box11985_5_gram40_run0 := by decide +kernel

private theorem box11985_5_gram40_run : box11985_5_gram14_right.bind (run row11985Orientation.signs 10 0xb5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5) = box11985_5_gram40_run0 :=
  box11985_5_gram40_run0_eq

private def box11985_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram40_run0 0 0 5 9 (-61496194315205) false).map Grid.toRows)
private def box11985_5_gram40_left : Option (Grid 12) := box11985_5_gram40_leftRows.map Grid.ofRows
private theorem box11985_5_gram40_left_eq : splitChild? row11985Orientation.signs box11985_5_gram40_run0 0 0 5 9 (-61496194315205) false = box11985_5_gram40_left := by decide +kernel

private def box11985_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_5_gram40_run0 0 0 5 9 (-61496194315205) true).map Grid.toRows)
private def box11985_5_gram40_right : Option (Grid 12) := box11985_5_gram40_rightRows.map Grid.ofRows
private theorem box11985_5_gram40_right_eq : splitChild? row11985Orientation.signs box11985_5_gram40_run0 0 0 5 9 (-61496194315205) true = box11985_5_gram40_right := by decide +kernel

private def box11985_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram40_left.bind (run row11985Orientation.signs 8 0x3120219792b6b276917474ba97b5b495))).map Grid.toRows)
private def box11985_5_gram41_run0 : Option (Grid 12) := box11985_5_gram41_run0Rows.map Grid.ofRows
private theorem box11985_5_gram41_run0_eq : (box11985_5_gram40_left.bind (run row11985Orientation.signs 8 0x3120219792b6b276917474ba97b5b495)) = box11985_5_gram41_run0 := by decide +kernel

private theorem box11985_5_gram41_run : box11985_5_gram40_left.bind (run row11985Orientation.signs 8 0x3120219792b6b276917474ba97b5b495) = box11985_5_gram41_run0 :=
  box11985_5_gram41_run0_eq

def box11985_5_gram41 : Tree 12 := .close 8 0x3120219792b6b276917474ba97b5b495
private theorem box11985_5_gram41_checked : box11985_5_gram41.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram40_left = true :=
  Tree.checkToFrom_close_eq box11985_5_gram41_run (by decide +kernel)

private def box11985_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_5_gram40_right.bind (run row11985Orientation.signs 19 0x219792b6b296b2959174927121303210219774a6927697b576b591a465b992b6b276a9b5a975))).map Grid.toRows)
private def box11985_5_gram42_run0 : Option (Grid 12) := box11985_5_gram42_run0Rows.map Grid.ofRows
private theorem box11985_5_gram42_run0_eq : (box11985_5_gram40_right.bind (run row11985Orientation.signs 19 0x219792b6b296b2959174927121303210219774a6927697b576b591a465b992b6b276a9b5a975)) = box11985_5_gram42_run0 := by decide +kernel

private theorem box11985_5_gram42_run : box11985_5_gram40_right.bind (run row11985Orientation.signs 19 0x219792b6b296b2959174927121303210219774a6927697b576b591a465b992b6b276a9b5a975) = box11985_5_gram42_run0 :=
  box11985_5_gram42_run0_eq

def box11985_5_gram42 : Tree 12 := .close 19 0x219792b6b296b2959174927121303210219774a6927697b576b591a465b992b6b276a9b5a975
private theorem box11985_5_gram42_checked : box11985_5_gram42.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram40_right = true :=
  Tree.checkToFrom_close_eq box11985_5_gram42_run (by decide +kernel)

def box11985_5_gram40 : Tree 12 := .split 10 0xb5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5 5 9 (-61496194315205) box11985_5_gram41 box11985_5_gram42
private theorem box11985_5_gram40_checked : box11985_5_gram40.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram14_right = true :=
  Tree.checkToFrom_split_eq box11985_5_gram40_run box11985_5_gram40_left_eq box11985_5_gram40_right_eq box11985_5_gram41_checked box11985_5_gram42_checked

def box11985_5_gram14 : Tree 12 := .split 0 0x0 5 11 (-65738790323292) box11985_5_gram15 box11985_5_gram40
private theorem box11985_5_gram14_checked : box11985_5_gram14.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box11985_5_gram14_run box11985_5_gram14_left_eq box11985_5_gram14_right_eq box11985_5_gram15_checked box11985_5_gram40_checked

def box11985_5_gram10 : Tree 12 := .split 0 0x0 5 9 (-104008834392724) box11985_5_gram11 box11985_5_gram14
private theorem box11985_5_gram10_checked : box11985_5_gram10.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box11985_5_gram10_run box11985_5_gram10_left_eq box11985_5_gram10_right_eq box11985_5_gram11_checked box11985_5_gram14_checked

def box11985_5_gram0 : Tree 12 := .split 5 0x213092b6b37293723270 5 11 (-112494026408898) box11985_5_gram1 box11985_5_gram10
private theorem box11985_5_gram0_checked : box11985_5_gram0.checkToFrom row11985Orientation.signs (fun _ => false) box11985_5_start = true :=
  Tree.checkToFrom_split_eq box11985_5_gram0_run box11985_5_gram0_left_eq box11985_5_gram0_right_eq box11985_5_gram1_checked box11985_5_gram10_checked

def box11985_5 : CoherenceTree 12 := .box box11985_5_gram0

theorem box11985_5_checked : box11985_5.withAngles row11985Pattern row11985Orientation.signs row11985Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11985Pattern) (s := row11985Orientation.signs) (cuts := row11985Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box11985_5_gram0)
    box11985_5_start_eq box11985_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
