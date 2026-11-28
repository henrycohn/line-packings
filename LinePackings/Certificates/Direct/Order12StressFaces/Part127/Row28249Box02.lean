module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28249 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28249_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28249Pattern row28249Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box28249_2_start : Option (Grid 12) := box28249_2_startRows.map Grid.ofRows
private theorem box28249_2_start_eq : (some (angleStart row28249Pattern row28249Cuts (204526754952379, 204896190859312))) = box28249_2_start := by decide +kernel

private def box28249_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_2_start.bind (run row28249Orientation.signs 3 0xa08390438230))).map Grid.toRows)
private def box28249_2_gram0_run0 : Option (Grid 12) := box28249_2_gram0_run0Rows.map Grid.ofRows
private theorem box28249_2_gram0_run0_eq : (box28249_2_start.bind (run row28249Orientation.signs 3 0xa08390438230)) = box28249_2_gram0_run0 := by decide +kernel

private theorem box28249_2_gram0_run : box28249_2_start.bind (run row28249Orientation.signs 3 0xa08390438230) = box28249_2_gram0_run0 :=
  box28249_2_gram0_run0_eq

private def box28249_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_2_gram0_run0 0 0 0 10 (-86061662133360) false).map Grid.toRows)
private def box28249_2_gram0_left : Option (Grid 12) := box28249_2_gram0_leftRows.map Grid.ofRows
private theorem box28249_2_gram0_left_eq : splitChild? row28249Orientation.signs box28249_2_gram0_run0 0 0 0 10 (-86061662133360) false = box28249_2_gram0_left := by decide +kernel

private def box28249_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_2_gram0_run0 0 0 0 10 (-86061662133360) true).map Grid.toRows)
private def box28249_2_gram0_right : Option (Grid 12) := box28249_2_gram0_rightRows.map Grid.ofRows
private theorem box28249_2_gram0_right_eq : splitChild? row28249Orientation.signs box28249_2_gram0_run0 0 0 0 10 (-86061662133360) true = box28249_2_gram0_right := by decide +kernel

private def box28249_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_2_gram0_left.bind (run row28249Orientation.signs 4 0xa091a981a190a981))).map Grid.toRows)
private def box28249_2_gram1_run0 : Option (Grid 12) := box28249_2_gram1_run0Rows.map Grid.ofRows
private theorem box28249_2_gram1_run0_eq : (box28249_2_gram0_left.bind (run row28249Orientation.signs 4 0xa091a981a190a981)) = box28249_2_gram1_run0 := by decide +kernel

private theorem box28249_2_gram1_run : box28249_2_gram0_left.bind (run row28249Orientation.signs 4 0xa091a981a190a981) = box28249_2_gram1_run0 :=
  box28249_2_gram1_run0_eq

private def box28249_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_2_gram1_run0 0 0 0 7 (77448641356741) false).map Grid.toRows)
private def box28249_2_gram1_left : Option (Grid 12) := box28249_2_gram1_leftRows.map Grid.ofRows
private theorem box28249_2_gram1_left_eq : splitChild? row28249Orientation.signs box28249_2_gram1_run0 0 0 0 7 (77448641356741) false = box28249_2_gram1_left := by decide +kernel

private def box28249_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_2_gram1_run0 0 0 0 7 (77448641356741) true).map Grid.toRows)
private def box28249_2_gram1_right : Option (Grid 12) := box28249_2_gram1_rightRows.map Grid.ofRows
private theorem box28249_2_gram1_right_eq : splitChild? row28249Orientation.signs box28249_2_gram1_run0 0 0 0 7 (77448641356741) true = box28249_2_gram1_right := by decide +kernel

private def box28249_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_2_gram1_left.bind (run row28249Orientation.signs 18 0xa198a197a983a971a341a190a970a370974073407140713070a88793a972a27092709740))).map Grid.toRows)
private def box28249_2_gram2_run0 : Option (Grid 12) := box28249_2_gram2_run0Rows.map Grid.ofRows
private theorem box28249_2_gram2_run0_eq : (box28249_2_gram1_left.bind (run row28249Orientation.signs 18 0xa198a197a983a971a341a190a970a370974073407140713070a88793a972a27092709740)) = box28249_2_gram2_run0 := by decide +kernel

private theorem box28249_2_gram2_run : box28249_2_gram1_left.bind (run row28249Orientation.signs 18 0xa198a197a983a971a341a190a970a370974073407140713070a88793a972a27092709740) = box28249_2_gram2_run0 :=
  box28249_2_gram2_run0_eq

def box28249_2_gram2 : Tree 12 := .close 18 0xa198a197a983a971a341a190a970a370974073407140713070a88793a972a27092709740
private theorem box28249_2_gram2_checked : box28249_2_gram2.checkToFrom row28249Orientation.signs (fun _ => false) box28249_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box28249_2_gram2_run (by decide +kernel)

private def box28249_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_2_gram1_right.bind (run row28249Orientation.signs 1 0x7032))).map Grid.toRows)
private def box28249_2_gram3_run0 : Option (Grid 12) := box28249_2_gram3_run0Rows.map Grid.ofRows
private theorem box28249_2_gram3_run0_eq : (box28249_2_gram1_right.bind (run row28249Orientation.signs 1 0x7032)) = box28249_2_gram3_run0 := by decide +kernel

private theorem box28249_2_gram3_run : box28249_2_gram1_right.bind (run row28249Orientation.signs 1 0x7032) = box28249_2_gram3_run0 :=
  box28249_2_gram3_run0_eq

private def box28249_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_2_gram3_run0 0 0 0 10 (-139170130362618) false).map Grid.toRows)
private def box28249_2_gram3_left : Option (Grid 12) := box28249_2_gram3_leftRows.map Grid.ofRows
private theorem box28249_2_gram3_left_eq : splitChild? row28249Orientation.signs box28249_2_gram3_run0 0 0 0 10 (-139170130362618) false = box28249_2_gram3_left := by decide +kernel

private def box28249_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_2_gram3_run0 0 0 0 10 (-139170130362618) true).map Grid.toRows)
private def box28249_2_gram3_right : Option (Grid 12) := box28249_2_gram3_rightRows.map Grid.ofRows
private theorem box28249_2_gram3_right_eq : splitChild? row28249Orientation.signs box28249_2_gram3_run0 0 0 0 10 (-139170130362618) true = box28249_2_gram3_right := by decide +kernel

private def box28249_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_2_gram3_left.bind (run row28249Orientation.signs 3 0xa981a190a940))).map Grid.toRows)
private def box28249_2_gram4_run0 : Option (Grid 12) := box28249_2_gram4_run0Rows.map Grid.ofRows
private theorem box28249_2_gram4_run0_eq : (box28249_2_gram3_left.bind (run row28249Orientation.signs 3 0xa981a190a940)) = box28249_2_gram4_run0 := by decide +kernel

private theorem box28249_2_gram4_run : box28249_2_gram3_left.bind (run row28249Orientation.signs 3 0xa981a190a940) = box28249_2_gram4_run0 :=
  box28249_2_gram4_run0_eq

private def box28249_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_2_gram4_run0 0 0 0 7 (107177237120715) false).map Grid.toRows)
private def box28249_2_gram4_left : Option (Grid 12) := box28249_2_gram4_leftRows.map Grid.ofRows
private theorem box28249_2_gram4_left_eq : splitChild? row28249Orientation.signs box28249_2_gram4_run0 0 0 0 7 (107177237120715) false = box28249_2_gram4_left := by decide +kernel

private def box28249_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_2_gram4_run0 0 0 0 7 (107177237120715) true).map Grid.toRows)
private def box28249_2_gram4_right : Option (Grid 12) := box28249_2_gram4_rightRows.map Grid.ofRows
private theorem box28249_2_gram4_right_eq : splitChild? row28249Orientation.signs box28249_2_gram4_run0 0 0 0 7 (107177237120715) true = box28249_2_gram4_right := by decide +kernel

private def box28249_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_2_gram4_left.bind (run row28249Orientation.signs 7 0xa981a971a190a970974071407130))).map Grid.toRows)
private def box28249_2_gram5_run0 : Option (Grid 12) := box28249_2_gram5_run0Rows.map Grid.ofRows
private theorem box28249_2_gram5_run0_eq : (box28249_2_gram4_left.bind (run row28249Orientation.signs 7 0xa981a971a190a970974071407130)) = box28249_2_gram5_run0 := by decide +kernel

private theorem box28249_2_gram5_run : box28249_2_gram4_left.bind (run row28249Orientation.signs 7 0xa981a971a190a970974071407130) = box28249_2_gram5_run0 :=
  box28249_2_gram5_run0_eq

def box28249_2_gram5 : Tree 12 := .close 7 0xa981a971a190a970974071407130
private theorem box28249_2_gram5_checked : box28249_2_gram5.checkToFrom row28249Orientation.signs (fun _ => false) box28249_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box28249_2_gram5_run (by decide +kernel)

private def box28249_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_2_gram4_right.bind (run row28249Orientation.signs 24 0x21402130321042872187718487a14281a190a97021302187718482739743703287a1a091a97187a03270974071407320))).map Grid.toRows)
private def box28249_2_gram6_run0 : Option (Grid 12) := box28249_2_gram6_run0Rows.map Grid.ofRows
private theorem box28249_2_gram6_run0_eq : (box28249_2_gram4_right.bind (run row28249Orientation.signs 24 0x21402130321042872187718487a14281a190a97021302187718482739743703287a1a091a97187a03270974071407320)) = box28249_2_gram6_run0 := by decide +kernel

private theorem box28249_2_gram6_run : box28249_2_gram4_right.bind (run row28249Orientation.signs 24 0x21402130321042872187718487a14281a190a97021302187718482739743703287a1a091a97187a03270974071407320) = box28249_2_gram6_run0 :=
  box28249_2_gram6_run0_eq

def box28249_2_gram6 : Tree 12 := .close 24 0x21402130321042872187718487a14281a190a97021302187718482739743703287a1a091a97187a03270974071407320
private theorem box28249_2_gram6_checked : box28249_2_gram6.checkToFrom row28249Orientation.signs (fun _ => false) box28249_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box28249_2_gram6_run (by decide +kernel)

def box28249_2_gram4 : Tree 12 := .split 3 0xa981a190a940 0 7 (107177237120715) box28249_2_gram5 box28249_2_gram6
private theorem box28249_2_gram4_checked : box28249_2_gram4.checkToFrom row28249Orientation.signs (fun _ => false) box28249_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box28249_2_gram4_run box28249_2_gram4_left_eq box28249_2_gram4_right_eq box28249_2_gram5_checked box28249_2_gram6_checked

private theorem box28249_2_gram7_run : box28249_2_gram3_right.bind (run row28249Orientation.signs 0 0x0) = box28249_2_gram3_right :=
  run_from_zero row28249Orientation.signs 0 box28249_2_gram3_right

private def box28249_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_2_gram3_right 0 0 0 7 (107177237120715) false).map Grid.toRows)
private def box28249_2_gram7_left : Option (Grid 12) := box28249_2_gram7_leftRows.map Grid.ofRows
private theorem box28249_2_gram7_left_eq : splitChild? row28249Orientation.signs box28249_2_gram3_right 0 0 0 7 (107177237120715) false = box28249_2_gram7_left := by decide +kernel

private def box28249_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_2_gram3_right 0 0 0 7 (107177237120715) true).map Grid.toRows)
private def box28249_2_gram7_right : Option (Grid 12) := box28249_2_gram7_rightRows.map Grid.ofRows
private theorem box28249_2_gram7_right_eq : splitChild? row28249Orientation.signs box28249_2_gram3_right 0 0 0 7 (107177237120715) true = box28249_2_gram7_right := by decide +kernel

private def box28249_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_2_gram7_left.bind (run row28249Orientation.signs 8 0xa074a083a481a490a390a190a9709740))).map Grid.toRows)
private def box28249_2_gram8_run0 : Option (Grid 12) := box28249_2_gram8_run0Rows.map Grid.ofRows
private theorem box28249_2_gram8_run0_eq : (box28249_2_gram7_left.bind (run row28249Orientation.signs 8 0xa074a083a481a490a390a190a9709740)) = box28249_2_gram8_run0 := by decide +kernel

private theorem box28249_2_gram8_run : box28249_2_gram7_left.bind (run row28249Orientation.signs 8 0xa074a083a481a490a390a190a9709740) = box28249_2_gram8_run0 :=
  box28249_2_gram8_run0_eq

def box28249_2_gram8 : Tree 12 := .close 8 0xa074a083a481a490a390a190a9709740
private theorem box28249_2_gram8_checked : box28249_2_gram8.checkToFrom row28249Orientation.signs (fun _ => false) box28249_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box28249_2_gram8_run (by decide +kernel)

private def box28249_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_2_gram7_right.bind (run row28249Orientation.signs 21 0x7194a983a273a3827032a490a390a970a2703270739497409743703232707340703282a0a27032707320))).map Grid.toRows)
private def box28249_2_gram9_run0 : Option (Grid 12) := box28249_2_gram9_run0Rows.map Grid.ofRows
private theorem box28249_2_gram9_run0_eq : (box28249_2_gram7_right.bind (run row28249Orientation.signs 21 0x7194a983a273a3827032a490a390a970a2703270739497409743703232707340703282a0a27032707320)) = box28249_2_gram9_run0 := by decide +kernel

private theorem box28249_2_gram9_run : box28249_2_gram7_right.bind (run row28249Orientation.signs 21 0x7194a983a273a3827032a490a390a970a2703270739497409743703232707340703282a0a27032707320) = box28249_2_gram9_run0 :=
  box28249_2_gram9_run0_eq

private def box28249_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_2_gram9_run0 0 0 0 10 (-112615896247989) false).map Grid.toRows)
private def box28249_2_gram9_left : Option (Grid 12) := box28249_2_gram9_leftRows.map Grid.ofRows
private theorem box28249_2_gram9_left_eq : splitChild? row28249Orientation.signs box28249_2_gram9_run0 0 0 0 10 (-112615896247989) false = box28249_2_gram9_left := by decide +kernel

private def box28249_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_2_gram9_run0 0 0 0 10 (-112615896247989) true).map Grid.toRows)
private def box28249_2_gram9_right : Option (Grid 12) := box28249_2_gram9_rightRows.map Grid.ofRows
private theorem box28249_2_gram9_right_eq : splitChild? row28249Orientation.signs box28249_2_gram9_run0 0 0 0 10 (-112615896247989) true = box28249_2_gram9_right := by decide +kernel

private def box28249_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_2_gram9_left.bind (run row28249Orientation.signs 19 0xa084a074a4938493a98398738073a38287a182a187a082a0a490a390a190a970a27097402130))).map Grid.toRows)
private def box28249_2_gram10_run0 : Option (Grid 12) := box28249_2_gram10_run0Rows.map Grid.ofRows
private theorem box28249_2_gram10_run0_eq : (box28249_2_gram9_left.bind (run row28249Orientation.signs 19 0xa084a074a4938493a98398738073a38287a182a187a082a0a490a390a190a970a27097402130)) = box28249_2_gram10_run0 := by decide +kernel

private theorem box28249_2_gram10_run : box28249_2_gram9_left.bind (run row28249Orientation.signs 19 0xa084a074a4938493a98398738073a38287a182a187a082a0a490a390a190a970a27097402130) = box28249_2_gram10_run0 :=
  box28249_2_gram10_run0_eq

def box28249_2_gram10 : Tree 12 := .close 19 0xa084a074a4938493a98398738073a38287a182a187a082a0a490a390a190a970a27097402130
private theorem box28249_2_gram10_checked : box28249_2_gram10.checkToFrom row28249Orientation.signs (fun _ => false) box28249_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box28249_2_gram10_run (by decide +kernel)

private def box28249_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_2_gram9_right.bind (run row28249Orientation.signs 17 0xa08480a384939873a38287a1a48187a082a032a0a390a190a970a470a370a2709740))).map Grid.toRows)
private def box28249_2_gram11_run0 : Option (Grid 12) := box28249_2_gram11_run0Rows.map Grid.ofRows
private theorem box28249_2_gram11_run0_eq : (box28249_2_gram9_right.bind (run row28249Orientation.signs 17 0xa08480a384939873a38287a1a48187a082a032a0a390a190a970a470a370a2709740)) = box28249_2_gram11_run0 := by decide +kernel

private theorem box28249_2_gram11_run : box28249_2_gram9_right.bind (run row28249Orientation.signs 17 0xa08480a384939873a38287a1a48187a082a032a0a390a190a970a470a370a2709740) = box28249_2_gram11_run0 :=
  box28249_2_gram11_run0_eq

def box28249_2_gram11 : Tree 12 := .close 17 0xa08480a384939873a38287a1a48187a082a032a0a390a190a970a470a370a2709740
private theorem box28249_2_gram11_checked : box28249_2_gram11.checkToFrom row28249Orientation.signs (fun _ => false) box28249_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box28249_2_gram11_run (by decide +kernel)

def box28249_2_gram9 : Tree 12 := .split 21 0x7194a983a273a3827032a490a390a970a2703270739497409743703232707340703282a0a27032707320 0 10 (-112615896247989) box28249_2_gram10 box28249_2_gram11
private theorem box28249_2_gram9_checked : box28249_2_gram9.checkToFrom row28249Orientation.signs (fun _ => false) box28249_2_gram7_right = true :=
  Tree.checkToFrom_split_eq box28249_2_gram9_run box28249_2_gram9_left_eq box28249_2_gram9_right_eq box28249_2_gram10_checked box28249_2_gram11_checked

def box28249_2_gram7 : Tree 12 := .split 0 0x0 0 7 (107177237120715) box28249_2_gram8 box28249_2_gram9
private theorem box28249_2_gram7_checked : box28249_2_gram7.checkToFrom row28249Orientation.signs (fun _ => false) box28249_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box28249_2_gram7_run box28249_2_gram7_left_eq box28249_2_gram7_right_eq box28249_2_gram8_checked box28249_2_gram9_checked

def box28249_2_gram3 : Tree 12 := .split 1 0x7032 0 10 (-139170130362618) box28249_2_gram4 box28249_2_gram7
private theorem box28249_2_gram3_checked : box28249_2_gram3.checkToFrom row28249Orientation.signs (fun _ => false) box28249_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box28249_2_gram3_run box28249_2_gram3_left_eq box28249_2_gram3_right_eq box28249_2_gram4_checked box28249_2_gram7_checked

def box28249_2_gram1 : Tree 12 := .split 4 0xa091a981a190a981 0 7 (77448641356741) box28249_2_gram2 box28249_2_gram3
private theorem box28249_2_gram1_checked : box28249_2_gram1.checkToFrom row28249Orientation.signs (fun _ => false) box28249_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box28249_2_gram1_run box28249_2_gram1_left_eq box28249_2_gram1_right_eq box28249_2_gram2_checked box28249_2_gram3_checked

private def box28249_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_2_gram0_right.bind (run row28249Orientation.signs 1 0xa930))).map Grid.toRows)
private def box28249_2_gram12_run0 : Option (Grid 12) := box28249_2_gram12_run0Rows.map Grid.ofRows
private theorem box28249_2_gram12_run0_eq : (box28249_2_gram0_right.bind (run row28249Orientation.signs 1 0xa930)) = box28249_2_gram12_run0 := by decide +kernel

private theorem box28249_2_gram12_run : box28249_2_gram0_right.bind (run row28249Orientation.signs 1 0xa930) = box28249_2_gram12_run0 :=
  box28249_2_gram12_run0_eq

private def box28249_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_2_gram12_run0 0 0 0 7 (77448641356741) false).map Grid.toRows)
private def box28249_2_gram12_left : Option (Grid 12) := box28249_2_gram12_leftRows.map Grid.ofRows
private theorem box28249_2_gram12_left_eq : splitChild? row28249Orientation.signs box28249_2_gram12_run0 0 0 0 7 (77448641356741) false = box28249_2_gram12_left := by decide +kernel

private def box28249_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_2_gram12_run0 0 0 0 7 (77448641356741) true).map Grid.toRows)
private def box28249_2_gram12_right : Option (Grid 12) := box28249_2_gram12_rightRows.map Grid.ofRows
private theorem box28249_2_gram12_right_eq : splitChild? row28249Orientation.signs box28249_2_gram12_run0 0 0 0 7 (77448641356741) true = box28249_2_gram12_right := by decide +kernel

private def box28249_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_2_gram12_left.bind (run row28249Orientation.signs 5 0xa084a470a490a9709740))).map Grid.toRows)
private def box28249_2_gram13_run0 : Option (Grid 12) := box28249_2_gram13_run0Rows.map Grid.ofRows
private theorem box28249_2_gram13_run0_eq : (box28249_2_gram12_left.bind (run row28249Orientation.signs 5 0xa084a470a490a9709740)) = box28249_2_gram13_run0 := by decide +kernel

private theorem box28249_2_gram13_run : box28249_2_gram12_left.bind (run row28249Orientation.signs 5 0xa084a470a490a9709740) = box28249_2_gram13_run0 :=
  box28249_2_gram13_run0_eq

private def box28249_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_2_gram13_run0 0 0 0 10 (-30076286492610) false).map Grid.toRows)
private def box28249_2_gram13_left : Option (Grid 12) := box28249_2_gram13_leftRows.map Grid.ofRows
private theorem box28249_2_gram13_left_eq : splitChild? row28249Orientation.signs box28249_2_gram13_run0 0 0 0 10 (-30076286492610) false = box28249_2_gram13_left := by decide +kernel

private def box28249_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_2_gram13_run0 0 0 0 10 (-30076286492610) true).map Grid.toRows)
private def box28249_2_gram13_right : Option (Grid 12) := box28249_2_gram13_rightRows.map Grid.ofRows
private theorem box28249_2_gram13_right_eq : splitChild? row28249Orientation.signs box28249_2_gram13_run0 0 0 0 10 (-30076286492610) true = box28249_2_gram13_right := by decide +kernel

private def box28249_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_2_gram13_left.bind (run row28249Orientation.signs 3 0xa083a390a970))).map Grid.toRows)
private def box28249_2_gram14_run0 : Option (Grid 12) := box28249_2_gram14_run0Rows.map Grid.ofRows
private theorem box28249_2_gram14_run0_eq : (box28249_2_gram13_left.bind (run row28249Orientation.signs 3 0xa083a390a970)) = box28249_2_gram14_run0 := by decide +kernel

private theorem box28249_2_gram14_run : box28249_2_gram13_left.bind (run row28249Orientation.signs 3 0xa083a390a970) = box28249_2_gram14_run0 :=
  box28249_2_gram14_run0_eq

def box28249_2_gram14 : Tree 12 := .close 3 0xa083a390a970
private theorem box28249_2_gram14_checked : box28249_2_gram14.checkToFrom row28249Orientation.signs (fun _ => false) box28249_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box28249_2_gram14_run (by decide +kernel)

private def box28249_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_2_gram13_right.bind (run row28249Orientation.signs 4 0x40a880a3a083a340))).map Grid.toRows)
private def box28249_2_gram15_run0 : Option (Grid 12) := box28249_2_gram15_run0Rows.map Grid.ofRows
private theorem box28249_2_gram15_run0_eq : (box28249_2_gram13_right.bind (run row28249Orientation.signs 4 0x40a880a3a083a340)) = box28249_2_gram15_run0 := by decide +kernel

private theorem box28249_2_gram15_run : box28249_2_gram13_right.bind (run row28249Orientation.signs 4 0x40a880a3a083a340) = box28249_2_gram15_run0 :=
  box28249_2_gram15_run0_eq

def box28249_2_gram15 : Tree 12 := .close 4 0x40a880a3a083a340
private theorem box28249_2_gram15_checked : box28249_2_gram15.checkToFrom row28249Orientation.signs (fun _ => false) box28249_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box28249_2_gram15_run (by decide +kernel)

def box28249_2_gram13 : Tree 12 := .split 5 0xa084a470a490a9709740 0 10 (-30076286492610) box28249_2_gram14 box28249_2_gram15
private theorem box28249_2_gram13_checked : box28249_2_gram13.checkToFrom row28249Orientation.signs (fun _ => false) box28249_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box28249_2_gram13_run box28249_2_gram13_left_eq box28249_2_gram13_right_eq box28249_2_gram14_checked box28249_2_gram15_checked

private def box28249_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_2_gram12_right.bind (run row28249Orientation.signs 1 0x7032))).map Grid.toRows)
private def box28249_2_gram16_run0 : Option (Grid 12) := box28249_2_gram16_run0Rows.map Grid.ofRows
private theorem box28249_2_gram16_run0_eq : (box28249_2_gram12_right.bind (run row28249Orientation.signs 1 0x7032)) = box28249_2_gram16_run0 := by decide +kernel

private theorem box28249_2_gram16_run : box28249_2_gram12_right.bind (run row28249Orientation.signs 1 0x7032) = box28249_2_gram16_run0 :=
  box28249_2_gram16_run0_eq

private def box28249_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_2_gram16_run0 0 0 0 10 (-32249945073771) false).map Grid.toRows)
private def box28249_2_gram16_left : Option (Grid 12) := box28249_2_gram16_leftRows.map Grid.ofRows
private theorem box28249_2_gram16_left_eq : splitChild? row28249Orientation.signs box28249_2_gram16_run0 0 0 0 10 (-32249945073771) false = box28249_2_gram16_left := by decide +kernel

private def box28249_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_2_gram16_run0 0 0 0 10 (-32249945073771) true).map Grid.toRows)
private def box28249_2_gram16_right : Option (Grid 12) := box28249_2_gram16_rightRows.map Grid.ofRows
private theorem box28249_2_gram16_right_eq : splitChild? row28249Orientation.signs box28249_2_gram16_run0 0 0 0 10 (-32249945073771) true = box28249_2_gram16_right := by decide +kernel

private def box28249_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_2_gram16_left.bind (run row28249Orientation.signs 1 0xb0a8))).map Grid.toRows)
private def box28249_2_gram17_run0 : Option (Grid 12) := box28249_2_gram17_run0Rows.map Grid.ofRows
private theorem box28249_2_gram17_run0_eq : (box28249_2_gram16_left.bind (run row28249Orientation.signs 1 0xb0a8)) = box28249_2_gram17_run0 := by decide +kernel

private theorem box28249_2_gram17_run : box28249_2_gram16_left.bind (run row28249Orientation.signs 1 0xb0a8) = box28249_2_gram17_run0 :=
  box28249_2_gram17_run0_eq

private def box28249_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_2_gram17_run0 0 0 0 7 (107177237120715) false).map Grid.toRows)
private def box28249_2_gram17_left : Option (Grid 12) := box28249_2_gram17_leftRows.map Grid.ofRows
private theorem box28249_2_gram17_left_eq : splitChild? row28249Orientation.signs box28249_2_gram17_run0 0 0 0 7 (107177237120715) false = box28249_2_gram17_left := by decide +kernel

private def box28249_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_2_gram17_run0 0 0 0 7 (107177237120715) true).map Grid.toRows)
private def box28249_2_gram17_right : Option (Grid 12) := box28249_2_gram17_rightRows.map Grid.ofRows
private theorem box28249_2_gram17_right_eq : splitChild? row28249Orientation.signs box28249_2_gram17_run0 0 0 0 7 (107177237120715) true = box28249_2_gram17_right := by decide +kernel

private def box28249_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_2_gram17_left.bind (run row28249Orientation.signs 7 0x73a88741a390a970974071407130))).map Grid.toRows)
private def box28249_2_gram18_run0 : Option (Grid 12) := box28249_2_gram18_run0Rows.map Grid.ofRows
private theorem box28249_2_gram18_run0_eq : (box28249_2_gram17_left.bind (run row28249Orientation.signs 7 0x73a88741a390a970974071407130)) = box28249_2_gram18_run0 := by decide +kernel

private theorem box28249_2_gram18_run : box28249_2_gram17_left.bind (run row28249Orientation.signs 7 0x73a88741a390a970974071407130) = box28249_2_gram18_run0 :=
  box28249_2_gram18_run0_eq

def box28249_2_gram18 : Tree 12 := .close 7 0x73a88741a390a970974071407130
private theorem box28249_2_gram18_checked : box28249_2_gram18.checkToFrom row28249Orientation.signs (fun _ => false) box28249_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box28249_2_gram18_run (by decide +kernel)

private def box28249_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_2_gram17_right.bind (run row28249Orientation.signs 32 0x639776327032ba8132707140639773947194b0627632a490a970a3709740a6206397609776927032a270927032709740734097437032639032707340703232707320))).map Grid.toRows)
private def box28249_2_gram19_run0 : Option (Grid 12) := box28249_2_gram19_run0Rows.map Grid.ofRows
private theorem box28249_2_gram19_run0_eq : (box28249_2_gram17_right.bind (run row28249Orientation.signs 32 0x639776327032ba8132707140639773947194b0627632a490a970a3709740a6206397609776927032a270927032709740734097437032639032707340703232707320)) = box28249_2_gram19_run0 := by decide +kernel

private def box28249_2_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_2_gram19_run0.bind (run row28249Orientation.signs 1 0x6397))).map Grid.toRows)
private def box28249_2_gram19_run32 : Option (Grid 12) := box28249_2_gram19_run32Rows.map Grid.ofRows
private theorem box28249_2_gram19_run32_eq : (box28249_2_gram19_run0.bind (run row28249Orientation.signs 1 0x6397)) = box28249_2_gram19_run32 := by decide +kernel

private theorem box28249_2_gram19_run : box28249_2_gram17_right.bind (run row28249Orientation.signs 33 0x639776327032ba8132707140639773947194b0627632a490a970a3709740a6206397609776927032a270927032709740734097437032639032707340703232707320) = box28249_2_gram19_run32 :=
  run_from_eq row28249Orientation.signs 32 1 0x639776327032ba8132707140639773947194b0627632a490a970a3709740a6206397609776927032a270927032709740734097437032639032707340703232707320 box28249_2_gram19_run0_eq (box28249_2_gram19_run32_eq)

private def box28249_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_2_gram19_run32 0 0 0 10 (-59155803603566) false).map Grid.toRows)
private def box28249_2_gram19_left : Option (Grid 12) := box28249_2_gram19_leftRows.map Grid.ofRows
private theorem box28249_2_gram19_left_eq : splitChild? row28249Orientation.signs box28249_2_gram19_run32 0 0 0 10 (-59155803603566) false = box28249_2_gram19_left := by decide +kernel

private def box28249_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_2_gram19_run32 0 0 0 10 (-59155803603566) true).map Grid.toRows)
private def box28249_2_gram19_right : Option (Grid 12) := box28249_2_gram19_rightRows.map Grid.ofRows
private theorem box28249_2_gram19_right_eq : splitChild? row28249Orientation.signs box28249_2_gram19_run32 0 0 0 10 (-59155803603566) true = box28249_2_gram19_right := by decide +kernel

private def box28249_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_2_gram19_left.bind (run row28249Orientation.signs 32 0x32a882a7a296a376a6b573948793a98365737563a382a632763282a032a0ba90a970a2709740a3409210b0a86397739475a3a2732173a38276327032ba8182a032a0a390a190a970a470a27097402130))).map Grid.toRows)
private def box28249_2_gram20_run0 : Option (Grid 12) := box28249_2_gram20_run0Rows.map Grid.ofRows
private theorem box28249_2_gram20_run0_eq : (box28249_2_gram19_left.bind (run row28249Orientation.signs 32 0x32a882a7a296a376a6b573948793a98365737563a382a632763282a032a0ba90a970a2709740a3409210b0a86397739475a3a2732173a38276327032ba8182a032a0a390a190a970a470a27097402130)) = box28249_2_gram20_run0 := by decide +kernel

private def box28249_2_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_2_gram20_run0.bind (run row28249Orientation.signs 8 0x32a882a7a296a376a6b573948793a983))).map Grid.toRows)
private def box28249_2_gram20_run32 : Option (Grid 12) := box28249_2_gram20_run32Rows.map Grid.ofRows
private theorem box28249_2_gram20_run32_eq : (box28249_2_gram20_run0.bind (run row28249Orientation.signs 8 0x32a882a7a296a376a6b573948793a983)) = box28249_2_gram20_run32 := by decide +kernel

private theorem box28249_2_gram20_run : box28249_2_gram19_left.bind (run row28249Orientation.signs 40 0x32a882a7a296a376a6b573948793a98365737563a382a632763282a032a0ba90a970a2709740a3409210b0a86397739475a3a2732173a38276327032ba8182a032a0a390a190a970a470a27097402130) = box28249_2_gram20_run32 :=
  run_from_eq row28249Orientation.signs 32 8 0x32a882a7a296a376a6b573948793a98365737563a382a632763282a032a0ba90a970a2709740a3409210b0a86397739475a3a2732173a38276327032ba8182a032a0a390a190a970a470a27097402130 box28249_2_gram20_run0_eq (box28249_2_gram20_run32_eq)

def box28249_2_gram20 : Tree 12 := .close 40 0x32a882a7a296a376a6b573948793a98365737563a382a632763282a032a0ba90a970a2709740a3409210b0a86397739475a3a2732173a38276327032ba8182a032a0a390a190a970a470a27097402130
private theorem box28249_2_gram20_checked : box28249_2_gram20.checkToFrom row28249Orientation.signs (fun _ => false) box28249_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box28249_2_gram20_run (by decide +kernel)

private def box28249_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_2_gram19_right.bind (run row28249Orientation.signs 15 0x312032a6a376a6b565732173a632763275a132a0ba90a190a970a370a270))).map Grid.toRows)
private def box28249_2_gram21_run0 : Option (Grid 12) := box28249_2_gram21_run0Rows.map Grid.ofRows
private theorem box28249_2_gram21_run0_eq : (box28249_2_gram19_right.bind (run row28249Orientation.signs 15 0x312032a6a376a6b565732173a632763275a132a0ba90a190a970a370a270)) = box28249_2_gram21_run0 := by decide +kernel

private theorem box28249_2_gram21_run : box28249_2_gram19_right.bind (run row28249Orientation.signs 15 0x312032a6a376a6b565732173a632763275a132a0ba90a190a970a370a270) = box28249_2_gram21_run0 :=
  box28249_2_gram21_run0_eq

def box28249_2_gram21 : Tree 12 := .close 15 0x312032a6a376a6b565732173a632763275a132a0ba90a190a970a370a270
private theorem box28249_2_gram21_checked : box28249_2_gram21.checkToFrom row28249Orientation.signs (fun _ => false) box28249_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box28249_2_gram21_run (by decide +kernel)

def box28249_2_gram19 : Tree 12 := .split 33 0x639776327032ba8132707140639773947194b0627632a490a970a3709740a6206397609776927032a270927032709740734097437032639032707340703232707320 0 10 (-59155803603566) box28249_2_gram20 box28249_2_gram21
private theorem box28249_2_gram19_checked : box28249_2_gram19.checkToFrom row28249Orientation.signs (fun _ => false) box28249_2_gram17_right = true :=
  Tree.checkToFrom_split_eq box28249_2_gram19_run box28249_2_gram19_left_eq box28249_2_gram19_right_eq box28249_2_gram20_checked box28249_2_gram21_checked

def box28249_2_gram17 : Tree 12 := .split 1 0xb0a8 0 7 (107177237120715) box28249_2_gram18 box28249_2_gram19
private theorem box28249_2_gram17_checked : box28249_2_gram17.checkToFrom row28249Orientation.signs (fun _ => false) box28249_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box28249_2_gram17_run box28249_2_gram17_left_eq box28249_2_gram17_right_eq box28249_2_gram18_checked box28249_2_gram19_checked

private def box28249_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_2_gram16_right.bind (run row28249Orientation.signs 24 0x7032b781b7a8b1a5719487a3ba8187a0a19032709740a983703232709840a3408430813080a397a0a470a370a940a430))).map Grid.toRows)
private def box28249_2_gram22_run0 : Option (Grid 12) := box28249_2_gram22_run0Rows.map Grid.ofRows
private theorem box28249_2_gram22_run0_eq : (box28249_2_gram16_right.bind (run row28249Orientation.signs 24 0x7032b781b7a8b1a5719487a3ba8187a0a19032709740a983703232709840a3408430813080a397a0a470a370a940a430)) = box28249_2_gram22_run0 := by decide +kernel

private theorem box28249_2_gram22_run : box28249_2_gram16_right.bind (run row28249Orientation.signs 24 0x7032b781b7a8b1a5719487a3ba8187a0a19032709740a983703232709840a3408430813080a397a0a470a370a940a430) = box28249_2_gram22_run0 :=
  box28249_2_gram22_run0_eq

private def box28249_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_2_gram22_run0 0 0 0 7 (107177115325155) false).map Grid.toRows)
private def box28249_2_gram22_left : Option (Grid 12) := box28249_2_gram22_leftRows.map Grid.ofRows
private theorem box28249_2_gram22_left_eq : splitChild? row28249Orientation.signs box28249_2_gram22_run0 0 0 0 7 (107177115325155) false = box28249_2_gram22_left := by decide +kernel

private def box28249_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_2_gram22_run0 0 0 0 7 (107177115325155) true).map Grid.toRows)
private def box28249_2_gram22_right : Option (Grid 12) := box28249_2_gram22_rightRows.map Grid.ofRows
private theorem box28249_2_gram22_right_eq : splitChild? row28249Orientation.signs box28249_2_gram22_run0 0 0 0 7 (107177115325155) true = box28249_2_gram22_right := by decide +kernel

private def box28249_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_2_gram22_left.bind (run row28249Orientation.signs 7 0xb198819398b1b981b97197407140))).map Grid.toRows)
private def box28249_2_gram23_run0 : Option (Grid 12) := box28249_2_gram23_run0Rows.map Grid.ofRows
private theorem box28249_2_gram23_run0_eq : (box28249_2_gram22_left.bind (run row28249Orientation.signs 7 0xb198819398b1b981b97197407140)) = box28249_2_gram23_run0 := by decide +kernel

private theorem box28249_2_gram23_run : box28249_2_gram22_left.bind (run row28249Orientation.signs 7 0xb198819398b1b981b97197407140) = box28249_2_gram23_run0 :=
  box28249_2_gram23_run0_eq

def box28249_2_gram23 : Tree 12 := .close 7 0xb198819398b1b981b97197407140
private theorem box28249_2_gram23_checked : box28249_2_gram23.checkToFrom row28249Orientation.signs (fun _ => false) box28249_2_gram22_left = true :=
  Tree.checkToFrom_close_eq box28249_2_gram23_run (by decide +kernel)

private def box28249_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_2_gram22_right.bind (run row28249Orientation.signs 13 0xb091b081b051b198b1a550a3ba81b971a190a970a37097407140))).map Grid.toRows)
private def box28249_2_gram24_run0 : Option (Grid 12) := box28249_2_gram24_run0Rows.map Grid.ofRows
private theorem box28249_2_gram24_run0_eq : (box28249_2_gram22_right.bind (run row28249Orientation.signs 13 0xb091b081b051b198b1a550a3ba81b971a190a970a37097407140)) = box28249_2_gram24_run0 := by decide +kernel

private theorem box28249_2_gram24_run : box28249_2_gram22_right.bind (run row28249Orientation.signs 13 0xb091b081b051b198b1a550a3ba81b971a190a970a37097407140) = box28249_2_gram24_run0 :=
  box28249_2_gram24_run0_eq

def box28249_2_gram24 : Tree 12 := .close 13 0xb091b081b051b198b1a550a3ba81b971a190a970a37097407140
private theorem box28249_2_gram24_checked : box28249_2_gram24.checkToFrom row28249Orientation.signs (fun _ => false) box28249_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box28249_2_gram24_run (by decide +kernel)

def box28249_2_gram22 : Tree 12 := .split 24 0x7032b781b7a8b1a5719487a3ba8187a0a19032709740a983703232709840a3408430813080a397a0a470a370a940a430 0 7 (107177115325155) box28249_2_gram23 box28249_2_gram24
private theorem box28249_2_gram22_checked : box28249_2_gram22.checkToFrom row28249Orientation.signs (fun _ => false) box28249_2_gram16_right = true :=
  Tree.checkToFrom_split_eq box28249_2_gram22_run box28249_2_gram22_left_eq box28249_2_gram22_right_eq box28249_2_gram23_checked box28249_2_gram24_checked

def box28249_2_gram16 : Tree 12 := .split 1 0x7032 0 10 (-32249945073771) box28249_2_gram17 box28249_2_gram22
private theorem box28249_2_gram16_checked : box28249_2_gram16.checkToFrom row28249Orientation.signs (fun _ => false) box28249_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box28249_2_gram16_run box28249_2_gram16_left_eq box28249_2_gram16_right_eq box28249_2_gram17_checked box28249_2_gram22_checked

def box28249_2_gram12 : Tree 12 := .split 1 0xa930 0 7 (77448641356741) box28249_2_gram13 box28249_2_gram16
private theorem box28249_2_gram12_checked : box28249_2_gram12.checkToFrom row28249Orientation.signs (fun _ => false) box28249_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box28249_2_gram12_run box28249_2_gram12_left_eq box28249_2_gram12_right_eq box28249_2_gram13_checked box28249_2_gram16_checked

def box28249_2_gram0 : Tree 12 := .split 3 0xa08390438230 0 10 (-86061662133360) box28249_2_gram1 box28249_2_gram12
private theorem box28249_2_gram0_checked : box28249_2_gram0.checkToFrom row28249Orientation.signs (fun _ => false) box28249_2_start = true :=
  Tree.checkToFrom_split_eq box28249_2_gram0_run box28249_2_gram0_left_eq box28249_2_gram0_right_eq box28249_2_gram1_checked box28249_2_gram12_checked

def box28249_2 : CoherenceTree 12 := .box box28249_2_gram0

theorem box28249_2_checked : box28249_2.withAngles row28249Pattern row28249Orientation.signs row28249Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28249Pattern) (s := row28249Orientation.signs) (cuts := row28249Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box28249_2_gram0)
    box28249_2_start_eq box28249_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
