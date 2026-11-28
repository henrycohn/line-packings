module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28249 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28249_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28249Pattern row28249Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box28249_1_start : Option (Grid 12) := box28249_1_startRows.map Grid.ofRows
private theorem box28249_1_start_eq : (some (angleStart row28249Pattern row28249Cuts (204157319045446, 204526754952379))) = box28249_1_start := by decide +kernel

private def box28249_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_1_start.bind (run row28249Orientation.signs 3 0xa08390318230))).map Grid.toRows)
private def box28249_1_gram0_run0 : Option (Grid 12) := box28249_1_gram0_run0Rows.map Grid.ofRows
private theorem box28249_1_gram0_run0_eq : (box28249_1_start.bind (run row28249Orientation.signs 3 0xa08390318230)) = box28249_1_gram0_run0 := by decide +kernel

private theorem box28249_1_gram0_run : box28249_1_start.bind (run row28249Orientation.signs 3 0xa08390318230) = box28249_1_gram0_run0 :=
  box28249_1_gram0_run0_eq

private def box28249_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_1_gram0_run0 0 0 0 10 (-86475080088582) false).map Grid.toRows)
private def box28249_1_gram0_left : Option (Grid 12) := box28249_1_gram0_leftRows.map Grid.ofRows
private theorem box28249_1_gram0_left_eq : splitChild? row28249Orientation.signs box28249_1_gram0_run0 0 0 0 10 (-86475080088582) false = box28249_1_gram0_left := by decide +kernel

private def box28249_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_1_gram0_run0 0 0 0 10 (-86475080088582) true).map Grid.toRows)
private def box28249_1_gram0_right : Option (Grid 12) := box28249_1_gram0_rightRows.map Grid.ofRows
private theorem box28249_1_gram0_right_eq : splitChild? row28249Orientation.signs box28249_1_gram0_run0 0 0 0 10 (-86475080088582) true = box28249_1_gram0_right := by decide +kernel

private def box28249_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_1_gram0_left.bind (run row28249Orientation.signs 5 0xa091a981a190a940a981))).map Grid.toRows)
private def box28249_1_gram1_run0 : Option (Grid 12) := box28249_1_gram1_run0Rows.map Grid.ofRows
private theorem box28249_1_gram1_run0_eq : (box28249_1_gram0_left.bind (run row28249Orientation.signs 5 0xa091a981a190a940a981)) = box28249_1_gram1_run0 := by decide +kernel

private theorem box28249_1_gram1_run : box28249_1_gram0_left.bind (run row28249Orientation.signs 5 0xa091a981a190a940a981) = box28249_1_gram1_run0 :=
  box28249_1_gram1_run0_eq

private def box28249_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_1_gram1_run0 0 0 0 7 (77004252111439) false).map Grid.toRows)
private def box28249_1_gram1_left : Option (Grid 12) := box28249_1_gram1_leftRows.map Grid.ofRows
private theorem box28249_1_gram1_left_eq : splitChild? row28249Orientation.signs box28249_1_gram1_run0 0 0 0 7 (77004252111439) false = box28249_1_gram1_left := by decide +kernel

private def box28249_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_1_gram1_run0 0 0 0 7 (77004252111439) true).map Grid.toRows)
private def box28249_1_gram1_right : Option (Grid 12) := box28249_1_gram1_rightRows.map Grid.ofRows
private theorem box28249_1_gram1_right_eq : splitChild? row28249Orientation.signs box28249_1_gram1_run0 0 0 0 7 (77004252111439) true = box28249_1_gram1_right := by decide +kernel

private def box28249_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_1_gram1_left.bind (run row28249Orientation.signs 21 0x80a7a0978793a98398a1a091a971a341a190a970a370974073407140713070a88793a972a27092709740))).map Grid.toRows)
private def box28249_1_gram2_run0 : Option (Grid 12) := box28249_1_gram2_run0Rows.map Grid.ofRows
private theorem box28249_1_gram2_run0_eq : (box28249_1_gram1_left.bind (run row28249Orientation.signs 21 0x80a7a0978793a98398a1a091a971a341a190a970a370974073407140713070a88793a972a27092709740)) = box28249_1_gram2_run0 := by decide +kernel

private theorem box28249_1_gram2_run : box28249_1_gram1_left.bind (run row28249Orientation.signs 21 0x80a7a0978793a98398a1a091a971a341a190a970a370974073407140713070a88793a972a27092709740) = box28249_1_gram2_run0 :=
  box28249_1_gram2_run0_eq

def box28249_1_gram2 : Tree 12 := .close 21 0x80a7a0978793a98398a1a091a971a341a190a970a370974073407140713070a88793a972a27092709740
private theorem box28249_1_gram2_checked : box28249_1_gram2.checkToFrom row28249Orientation.signs (fun _ => false) box28249_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box28249_1_gram2_run (by decide +kernel)

private def box28249_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_1_gram1_right.bind (run row28249Orientation.signs 4 0x7032327070323270))).map Grid.toRows)
private def box28249_1_gram3_run0 : Option (Grid 12) := box28249_1_gram3_run0Rows.map Grid.ofRows
private theorem box28249_1_gram3_run0_eq : (box28249_1_gram1_right.bind (run row28249Orientation.signs 4 0x7032327070323270)) = box28249_1_gram3_run0 := by decide +kernel

private theorem box28249_1_gram3_run : box28249_1_gram1_right.bind (run row28249Orientation.signs 4 0x7032327070323270) = box28249_1_gram3_run0 :=
  box28249_1_gram3_run0_eq

private def box28249_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_1_gram3_run0 0 0 0 10 (-140047518890401) false).map Grid.toRows)
private def box28249_1_gram3_left : Option (Grid 12) := box28249_1_gram3_leftRows.map Grid.ofRows
private theorem box28249_1_gram3_left_eq : splitChild? row28249Orientation.signs box28249_1_gram3_run0 0 0 0 10 (-140047518890401) false = box28249_1_gram3_left := by decide +kernel

private def box28249_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_1_gram3_run0 0 0 0 10 (-140047518890401) true).map Grid.toRows)
private def box28249_1_gram3_right : Option (Grid 12) := box28249_1_gram3_rightRows.map Grid.ofRows
private theorem box28249_1_gram3_right_eq : splitChild? row28249Orientation.signs box28249_1_gram3_run0 0 0 0 10 (-140047518890401) true = box28249_1_gram3_right := by decide +kernel

private def box28249_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_1_gram3_left.bind (run row28249Orientation.signs 2 0xa981a190))).map Grid.toRows)
private def box28249_1_gram4_run0 : Option (Grid 12) := box28249_1_gram4_run0Rows.map Grid.ofRows
private theorem box28249_1_gram4_run0_eq : (box28249_1_gram3_left.bind (run row28249Orientation.signs 2 0xa981a190)) = box28249_1_gram4_run0 := by decide +kernel

private theorem box28249_1_gram4_run : box28249_1_gram3_left.bind (run row28249Orientation.signs 2 0xa981a190) = box28249_1_gram4_run0 :=
  box28249_1_gram4_run0_eq

private def box28249_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_1_gram4_run0 0 0 0 7 (107078263431287) false).map Grid.toRows)
private def box28249_1_gram4_left : Option (Grid 12) := box28249_1_gram4_leftRows.map Grid.ofRows
private theorem box28249_1_gram4_left_eq : splitChild? row28249Orientation.signs box28249_1_gram4_run0 0 0 0 7 (107078263431287) false = box28249_1_gram4_left := by decide +kernel

private def box28249_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_1_gram4_run0 0 0 0 7 (107078263431287) true).map Grid.toRows)
private def box28249_1_gram4_right : Option (Grid 12) := box28249_1_gram4_rightRows.map Grid.ofRows
private theorem box28249_1_gram4_right_eq : splitChild? row28249Orientation.signs box28249_1_gram4_run0 0 0 0 7 (107078263431287) true = box28249_1_gram4_right := by decide +kernel

private def box28249_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_1_gram4_left.bind (run row28249Orientation.signs 4 0xa981a190a9709740))).map Grid.toRows)
private def box28249_1_gram5_run0 : Option (Grid 12) := box28249_1_gram5_run0Rows.map Grid.ofRows
private theorem box28249_1_gram5_run0_eq : (box28249_1_gram4_left.bind (run row28249Orientation.signs 4 0xa981a190a9709740)) = box28249_1_gram5_run0 := by decide +kernel

private theorem box28249_1_gram5_run : box28249_1_gram4_left.bind (run row28249Orientation.signs 4 0xa981a190a9709740) = box28249_1_gram5_run0 :=
  box28249_1_gram5_run0_eq

def box28249_1_gram5 : Tree 12 := .close 4 0xa981a190a9709740
private theorem box28249_1_gram5_checked : box28249_1_gram5.checkToFrom row28249Orientation.signs (fun _ => false) box28249_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box28249_1_gram5_run (by decide +kernel)

private def box28249_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_1_gram4_right.bind (run row28249Orientation.signs 17 0xa981a9719871a1907190a9709740718497839743703287a187a03270734071407320))).map Grid.toRows)
private def box28249_1_gram6_run0 : Option (Grid 12) := box28249_1_gram6_run0Rows.map Grid.ofRows
private theorem box28249_1_gram6_run0_eq : (box28249_1_gram4_right.bind (run row28249Orientation.signs 17 0xa981a9719871a1907190a9709740718497839743703287a187a03270734071407320)) = box28249_1_gram6_run0 := by decide +kernel

private theorem box28249_1_gram6_run : box28249_1_gram4_right.bind (run row28249Orientation.signs 17 0xa981a9719871a1907190a9709740718497839743703287a187a03270734071407320) = box28249_1_gram6_run0 :=
  box28249_1_gram6_run0_eq

def box28249_1_gram6 : Tree 12 := .close 17 0xa981a9719871a1907190a9709740718497839743703287a187a03270734071407320
private theorem box28249_1_gram6_checked : box28249_1_gram6.checkToFrom row28249Orientation.signs (fun _ => false) box28249_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box28249_1_gram6_run (by decide +kernel)

def box28249_1_gram4 : Tree 12 := .split 2 0xa981a190 0 7 (107078263431287) box28249_1_gram5 box28249_1_gram6
private theorem box28249_1_gram4_checked : box28249_1_gram4.checkToFrom row28249Orientation.signs (fun _ => false) box28249_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box28249_1_gram4_run box28249_1_gram4_left_eq box28249_1_gram4_right_eq box28249_1_gram5_checked box28249_1_gram6_checked

private def box28249_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_1_gram3_right.bind (run row28249Orientation.signs 1 0xa940))).map Grid.toRows)
private def box28249_1_gram7_run0 : Option (Grid 12) := box28249_1_gram7_run0Rows.map Grid.ofRows
private theorem box28249_1_gram7_run0_eq : (box28249_1_gram3_right.bind (run row28249Orientation.signs 1 0xa940)) = box28249_1_gram7_run0 := by decide +kernel

private theorem box28249_1_gram7_run : box28249_1_gram3_right.bind (run row28249Orientation.signs 1 0xa940) = box28249_1_gram7_run0 :=
  box28249_1_gram7_run0_eq

private def box28249_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_1_gram7_run0 0 0 0 7 (107078263431287) false).map Grid.toRows)
private def box28249_1_gram7_left : Option (Grid 12) := box28249_1_gram7_leftRows.map Grid.ofRows
private theorem box28249_1_gram7_left_eq : splitChild? row28249Orientation.signs box28249_1_gram7_run0 0 0 0 7 (107078263431287) false = box28249_1_gram7_left := by decide +kernel

private def box28249_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_1_gram7_run0 0 0 0 7 (107078263431287) true).map Grid.toRows)
private def box28249_1_gram7_right : Option (Grid 12) := box28249_1_gram7_rightRows.map Grid.ofRows
private theorem box28249_1_gram7_right_eq : splitChild? row28249Orientation.signs box28249_1_gram7_run0 0 0 0 7 (107078263431287) true = box28249_1_gram7_right := by decide +kernel

private def box28249_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_1_gram7_left.bind (run row28249Orientation.signs 10 0xa083804384a1a491a391a981a390a190a9709740))).map Grid.toRows)
private def box28249_1_gram8_run0 : Option (Grid 12) := box28249_1_gram8_run0Rows.map Grid.ofRows
private theorem box28249_1_gram8_run0_eq : (box28249_1_gram7_left.bind (run row28249Orientation.signs 10 0xa083804384a1a491a391a981a390a190a9709740)) = box28249_1_gram8_run0 := by decide +kernel

private theorem box28249_1_gram8_run : box28249_1_gram7_left.bind (run row28249Orientation.signs 10 0xa083804384a1a491a391a981a390a190a9709740) = box28249_1_gram8_run0 :=
  box28249_1_gram8_run0_eq

def box28249_1_gram8 : Tree 12 := .close 10 0xa083804384a1a491a391a981a390a190a9709740
private theorem box28249_1_gram8_checked : box28249_1_gram8.checkToFrom row28249Orientation.signs (fun _ => false) box28249_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box28249_1_gram8_run (by decide +kernel)

private def box28249_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_1_gram7_right.bind (run row28249Orientation.signs 25 0x73a88793a37073a8879370323270974073a887937032a390a970327097407394703232709740734097437032327073407320))).map Grid.toRows)
private def box28249_1_gram9_run0 : Option (Grid 12) := box28249_1_gram9_run0Rows.map Grid.ofRows
private theorem box28249_1_gram9_run0_eq : (box28249_1_gram7_right.bind (run row28249Orientation.signs 25 0x73a88793a37073a8879370323270974073a887937032a390a970327097407394703232709740734097437032327073407320)) = box28249_1_gram9_run0 := by decide +kernel

private theorem box28249_1_gram9_run : box28249_1_gram7_right.bind (run row28249Orientation.signs 25 0x73a88793a37073a8879370323270974073a887937032a390a970327097407394703232709740734097437032327073407320) = box28249_1_gram9_run0 :=
  box28249_1_gram9_run0_eq

def box28249_1_gram9 : Tree 12 := .close 25 0x73a88793a37073a8879370323270974073a887937032a390a970327097407394703232709740734097437032327073407320
private theorem box28249_1_gram9_checked : box28249_1_gram9.checkToFrom row28249Orientation.signs (fun _ => false) box28249_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box28249_1_gram9_run (by decide +kernel)

def box28249_1_gram7 : Tree 12 := .split 1 0xa940 0 7 (107078263431287) box28249_1_gram8 box28249_1_gram9
private theorem box28249_1_gram7_checked : box28249_1_gram7.checkToFrom row28249Orientation.signs (fun _ => false) box28249_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box28249_1_gram7_run box28249_1_gram7_left_eq box28249_1_gram7_right_eq box28249_1_gram8_checked box28249_1_gram9_checked

def box28249_1_gram3 : Tree 12 := .split 4 0x7032327070323270 0 10 (-140047518890401) box28249_1_gram4 box28249_1_gram7
private theorem box28249_1_gram3_checked : box28249_1_gram3.checkToFrom row28249Orientation.signs (fun _ => false) box28249_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box28249_1_gram3_run box28249_1_gram3_left_eq box28249_1_gram3_right_eq box28249_1_gram4_checked box28249_1_gram7_checked

def box28249_1_gram1 : Tree 12 := .split 5 0xa091a981a190a940a981 0 7 (77004252111439) box28249_1_gram2 box28249_1_gram3
private theorem box28249_1_gram1_checked : box28249_1_gram1.checkToFrom row28249Orientation.signs (fun _ => false) box28249_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box28249_1_gram1_run box28249_1_gram1_left_eq box28249_1_gram1_right_eq box28249_1_gram2_checked box28249_1_gram3_checked

private def box28249_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_1_gram0_right.bind (run row28249Orientation.signs 1 0xa930))).map Grid.toRows)
private def box28249_1_gram10_run0 : Option (Grid 12) := box28249_1_gram10_run0Rows.map Grid.ofRows
private theorem box28249_1_gram10_run0_eq : (box28249_1_gram0_right.bind (run row28249Orientation.signs 1 0xa930)) = box28249_1_gram10_run0 := by decide +kernel

private theorem box28249_1_gram10_run : box28249_1_gram0_right.bind (run row28249Orientation.signs 1 0xa930) = box28249_1_gram10_run0 :=
  box28249_1_gram10_run0_eq

private def box28249_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_1_gram10_run0 0 0 0 7 (77004252111439) false).map Grid.toRows)
private def box28249_1_gram10_left : Option (Grid 12) := box28249_1_gram10_leftRows.map Grid.ofRows
private theorem box28249_1_gram10_left_eq : splitChild? row28249Orientation.signs box28249_1_gram10_run0 0 0 0 7 (77004252111439) false = box28249_1_gram10_left := by decide +kernel

private def box28249_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_1_gram10_run0 0 0 0 7 (77004252111439) true).map Grid.toRows)
private def box28249_1_gram10_right : Option (Grid 12) := box28249_1_gram10_rightRows.map Grid.ofRows
private theorem box28249_1_gram10_right_eq : splitChild? row28249Orientation.signs box28249_1_gram10_run0 0 0 0 7 (77004252111439) true = box28249_1_gram10_right := by decide +kernel

private def box28249_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_1_gram10_left.bind (run row28249Orientation.signs 5 0xa084a470a490a9709740))).map Grid.toRows)
private def box28249_1_gram11_run0 : Option (Grid 12) := box28249_1_gram11_run0Rows.map Grid.ofRows
private theorem box28249_1_gram11_run0_eq : (box28249_1_gram10_left.bind (run row28249Orientation.signs 5 0xa084a470a490a9709740)) = box28249_1_gram11_run0 := by decide +kernel

private theorem box28249_1_gram11_run : box28249_1_gram10_left.bind (run row28249Orientation.signs 5 0xa084a470a490a9709740) = box28249_1_gram11_run0 :=
  box28249_1_gram11_run0_eq

private def box28249_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_1_gram11_run0 0 0 0 10 (-27849120814995) false).map Grid.toRows)
private def box28249_1_gram11_left : Option (Grid 12) := box28249_1_gram11_leftRows.map Grid.ofRows
private theorem box28249_1_gram11_left_eq : splitChild? row28249Orientation.signs box28249_1_gram11_run0 0 0 0 10 (-27849120814995) false = box28249_1_gram11_left := by decide +kernel

private def box28249_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_1_gram11_run0 0 0 0 10 (-27849120814995) true).map Grid.toRows)
private def box28249_1_gram11_right : Option (Grid 12) := box28249_1_gram11_rightRows.map Grid.ofRows
private theorem box28249_1_gram11_right_eq : splitChild? row28249Orientation.signs box28249_1_gram11_run0 0 0 0 10 (-27849120814995) true = box28249_1_gram11_right := by decide +kernel

private def box28249_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_1_gram11_left.bind (run row28249Orientation.signs 3 0xa083a390a970))).map Grid.toRows)
private def box28249_1_gram12_run0 : Option (Grid 12) := box28249_1_gram12_run0Rows.map Grid.ofRows
private theorem box28249_1_gram12_run0_eq : (box28249_1_gram11_left.bind (run row28249Orientation.signs 3 0xa083a390a970)) = box28249_1_gram12_run0 := by decide +kernel

private theorem box28249_1_gram12_run : box28249_1_gram11_left.bind (run row28249Orientation.signs 3 0xa083a390a970) = box28249_1_gram12_run0 :=
  box28249_1_gram12_run0_eq

def box28249_1_gram12 : Tree 12 := .close 3 0xa083a390a970
private theorem box28249_1_gram12_checked : box28249_1_gram12.checkToFrom row28249Orientation.signs (fun _ => false) box28249_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box28249_1_gram12_run (by decide +kernel)

private def box28249_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_1_gram11_right.bind (run row28249Orientation.signs 4 0x40a880a3a083a340))).map Grid.toRows)
private def box28249_1_gram13_run0 : Option (Grid 12) := box28249_1_gram13_run0Rows.map Grid.ofRows
private theorem box28249_1_gram13_run0_eq : (box28249_1_gram11_right.bind (run row28249Orientation.signs 4 0x40a880a3a083a340)) = box28249_1_gram13_run0 := by decide +kernel

private theorem box28249_1_gram13_run : box28249_1_gram11_right.bind (run row28249Orientation.signs 4 0x40a880a3a083a340) = box28249_1_gram13_run0 :=
  box28249_1_gram13_run0_eq

def box28249_1_gram13 : Tree 12 := .close 4 0x40a880a3a083a340
private theorem box28249_1_gram13_checked : box28249_1_gram13.checkToFrom row28249Orientation.signs (fun _ => false) box28249_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box28249_1_gram13_run (by decide +kernel)

def box28249_1_gram11 : Tree 12 := .split 5 0xa084a470a490a9709740 0 10 (-27849120814995) box28249_1_gram12 box28249_1_gram13
private theorem box28249_1_gram11_checked : box28249_1_gram11.checkToFrom row28249Orientation.signs (fun _ => false) box28249_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box28249_1_gram11_run box28249_1_gram11_left_eq box28249_1_gram11_right_eq box28249_1_gram12_checked box28249_1_gram13_checked

private def box28249_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_1_gram10_right.bind (run row28249Orientation.signs 4 0x7032327070323270))).map Grid.toRows)
private def box28249_1_gram14_run0 : Option (Grid 12) := box28249_1_gram14_run0Rows.map Grid.ofRows
private theorem box28249_1_gram14_run0_eq : (box28249_1_gram10_right.bind (run row28249Orientation.signs 4 0x7032327070323270)) = box28249_1_gram14_run0 := by decide +kernel

private theorem box28249_1_gram14_run : box28249_1_gram10_right.bind (run row28249Orientation.signs 4 0x7032327070323270) = box28249_1_gram14_run0 :=
  box28249_1_gram14_run0_eq

private def box28249_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_1_gram14_run0 0 0 0 10 (-32209790317829) false).map Grid.toRows)
private def box28249_1_gram14_left : Option (Grid 12) := box28249_1_gram14_leftRows.map Grid.ofRows
private theorem box28249_1_gram14_left_eq : splitChild? row28249Orientation.signs box28249_1_gram14_run0 0 0 0 10 (-32209790317829) false = box28249_1_gram14_left := by decide +kernel

private def box28249_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_1_gram14_run0 0 0 0 10 (-32209790317829) true).map Grid.toRows)
private def box28249_1_gram14_right : Option (Grid 12) := box28249_1_gram14_rightRows.map Grid.ofRows
private theorem box28249_1_gram14_right_eq : splitChild? row28249Orientation.signs box28249_1_gram14_run0 0 0 0 10 (-32209790317829) true = box28249_1_gram14_right := by decide +kernel

private def box28249_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_1_gram14_left.bind (run row28249Orientation.signs 2 0xb0a8a430))).map Grid.toRows)
private def box28249_1_gram15_run0 : Option (Grid 12) := box28249_1_gram15_run0Rows.map Grid.ofRows
private theorem box28249_1_gram15_run0_eq : (box28249_1_gram14_left.bind (run row28249Orientation.signs 2 0xb0a8a430)) = box28249_1_gram15_run0 := by decide +kernel

private theorem box28249_1_gram15_run : box28249_1_gram14_left.bind (run row28249Orientation.signs 2 0xb0a8a430) = box28249_1_gram15_run0 :=
  box28249_1_gram15_run0_eq

private def box28249_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_1_gram15_run0 0 0 0 7 (107078263431287) false).map Grid.toRows)
private def box28249_1_gram15_left : Option (Grid 12) := box28249_1_gram15_leftRows.map Grid.ofRows
private theorem box28249_1_gram15_left_eq : splitChild? row28249Orientation.signs box28249_1_gram15_run0 0 0 0 7 (107078263431287) false = box28249_1_gram15_left := by decide +kernel

private def box28249_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_1_gram15_run0 0 0 0 7 (107078263431287) true).map Grid.toRows)
private def box28249_1_gram15_right : Option (Grid 12) := box28249_1_gram15_rightRows.map Grid.ofRows
private theorem box28249_1_gram15_right_eq : splitChild? row28249Orientation.signs box28249_1_gram15_run0 0 0 0 7 (107078263431287) true = box28249_1_gram15_right := by decide +kernel

private def box28249_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_1_gram15_left.bind (run row28249Orientation.signs 6 0x40a8a083a390a970a4709740))).map Grid.toRows)
private def box28249_1_gram16_run0 : Option (Grid 12) := box28249_1_gram16_run0Rows.map Grid.ofRows
private theorem box28249_1_gram16_run0_eq : (box28249_1_gram15_left.bind (run row28249Orientation.signs 6 0x40a8a083a390a970a4709740)) = box28249_1_gram16_run0 := by decide +kernel

private theorem box28249_1_gram16_run : box28249_1_gram15_left.bind (run row28249Orientation.signs 6 0x40a8a083a390a970a4709740) = box28249_1_gram16_run0 :=
  box28249_1_gram16_run0_eq

def box28249_1_gram16 : Tree 12 := .close 6 0x40a8a083a390a970a4709740
private theorem box28249_1_gram16_checked : box28249_1_gram16.checkToFrom row28249Orientation.signs (fun _ => false) box28249_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box28249_1_gram16_run (by decide +kernel)

private def box28249_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_1_gram15_right.bind (run row28249Orientation.signs 32 0x7394974071406397b06276327032ba813270974063977394719476327032a37032709740a620612063976097739476927032a4906390a190a970a470927032709740734097437032a270327073407320))).map Grid.toRows)
private def box28249_1_gram17_run0 : Option (Grid 12) := box28249_1_gram17_run0Rows.map Grid.ofRows
private theorem box28249_1_gram17_run0_eq : (box28249_1_gram15_right.bind (run row28249Orientation.signs 32 0x7394974071406397b06276327032ba813270974063977394719476327032a37032709740a620612063976097739476927032a4906390a190a970a470927032709740734097437032a270327073407320)) = box28249_1_gram17_run0 := by decide +kernel

private def box28249_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_1_gram17_run0.bind (run row28249Orientation.signs 8 0x7394974071406397b06276327032ba81))).map Grid.toRows)
private def box28249_1_gram17_run32 : Option (Grid 12) := box28249_1_gram17_run32Rows.map Grid.ofRows
private theorem box28249_1_gram17_run32_eq : (box28249_1_gram17_run0.bind (run row28249Orientation.signs 8 0x7394974071406397b06276327032ba81)) = box28249_1_gram17_run32 := by decide +kernel

private theorem box28249_1_gram17_run : box28249_1_gram15_right.bind (run row28249Orientation.signs 40 0x7394974071406397b06276327032ba813270974063977394719476327032a37032709740a620612063976097739476927032a4906390a190a970a470927032709740734097437032a270327073407320) = box28249_1_gram17_run32 :=
  run_from_eq row28249Orientation.signs 32 8 0x7394974071406397b06276327032ba813270974063977394719476327032a37032709740a620612063976097739476927032a4906390a190a970a470927032709740734097437032a270327073407320 box28249_1_gram17_run0_eq (box28249_1_gram17_run32_eq)

private def box28249_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_1_gram17_run32 0 0 0 10 (-59342435203206) false).map Grid.toRows)
private def box28249_1_gram17_left : Option (Grid 12) := box28249_1_gram17_leftRows.map Grid.ofRows
private theorem box28249_1_gram17_left_eq : splitChild? row28249Orientation.signs box28249_1_gram17_run32 0 0 0 10 (-59342435203206) false = box28249_1_gram17_left := by decide +kernel

private def box28249_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_1_gram17_run32 0 0 0 10 (-59342435203206) true).map Grid.toRows)
private def box28249_1_gram17_right : Option (Grid 12) := box28249_1_gram17_rightRows.map Grid.ofRows
private theorem box28249_1_gram17_right_eq : splitChild? row28249Orientation.signs box28249_1_gram17_run32 0 0 0 10 (-59342435203206) true = box28249_1_gram17_right := by decide +kernel

private def box28249_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_1_gram17_left.bind (run row28249Orientation.signs 32 0xa176a6b561a5657361737563a632763232a0ba90a190a270a34071406397a6b575a3a9836573a273a3827632703275a1ba8182a032a0a390a190a970a470a270a940))).map Grid.toRows)
private def box28249_1_gram18_run0 : Option (Grid 12) := box28249_1_gram18_run0Rows.map Grid.ofRows
private theorem box28249_1_gram18_run0_eq : (box28249_1_gram17_left.bind (run row28249Orientation.signs 32 0xa176a6b561a5657361737563a632763232a0ba90a190a270a34071406397a6b575a3a9836573a273a3827632703275a1ba8182a032a0a390a190a970a470a270a940)) = box28249_1_gram18_run0 := by decide +kernel

private def box28249_1_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_1_gram18_run0.bind (run row28249Orientation.signs 1 0xa176))).map Grid.toRows)
private def box28249_1_gram18_run32 : Option (Grid 12) := box28249_1_gram18_run32Rows.map Grid.ofRows
private theorem box28249_1_gram18_run32_eq : (box28249_1_gram18_run0.bind (run row28249Orientation.signs 1 0xa176)) = box28249_1_gram18_run32 := by decide +kernel

private theorem box28249_1_gram18_run : box28249_1_gram17_left.bind (run row28249Orientation.signs 33 0xa176a6b561a5657361737563a632763232a0ba90a190a270a34071406397a6b575a3a9836573a273a3827632703275a1ba8182a032a0a390a190a970a470a270a940) = box28249_1_gram18_run32 :=
  run_from_eq row28249Orientation.signs 32 1 0xa176a6b561a5657361737563a632763232a0ba90a190a270a34071406397a6b575a3a9836573a273a3827632703275a1ba8182a032a0a390a190a970a470a270a940 box28249_1_gram18_run0_eq (box28249_1_gram18_run32_eq)

def box28249_1_gram18 : Tree 12 := .close 33 0xa176a6b561a5657361737563a632763232a0ba90a190a270a34071406397a6b575a3a9836573a273a3827632703275a1ba8182a032a0a390a190a970a470a270a940
private theorem box28249_1_gram18_checked : box28249_1_gram18.checkToFrom row28249Orientation.signs (fun _ => false) box28249_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box28249_1_gram18_run (by decide +kernel)

private def box28249_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_1_gram17_right.bind (run row28249Orientation.signs 13 0x32a6a296a376a6b56573a632763275a132a0ba90a190a370a270))).map Grid.toRows)
private def box28249_1_gram19_run0 : Option (Grid 12) := box28249_1_gram19_run0Rows.map Grid.ofRows
private theorem box28249_1_gram19_run0_eq : (box28249_1_gram17_right.bind (run row28249Orientation.signs 13 0x32a6a296a376a6b56573a632763275a132a0ba90a190a370a270)) = box28249_1_gram19_run0 := by decide +kernel

private theorem box28249_1_gram19_run : box28249_1_gram17_right.bind (run row28249Orientation.signs 13 0x32a6a296a376a6b56573a632763275a132a0ba90a190a370a270) = box28249_1_gram19_run0 :=
  box28249_1_gram19_run0_eq

def box28249_1_gram19 : Tree 12 := .close 13 0x32a6a296a376a6b56573a632763275a132a0ba90a190a370a270
private theorem box28249_1_gram19_checked : box28249_1_gram19.checkToFrom row28249Orientation.signs (fun _ => false) box28249_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box28249_1_gram19_run (by decide +kernel)

def box28249_1_gram17 : Tree 12 := .split 40 0x7394974071406397b06276327032ba813270974063977394719476327032a37032709740a620612063976097739476927032a4906390a190a970a470927032709740734097437032a270327073407320 0 10 (-59342435203206) box28249_1_gram18 box28249_1_gram19
private theorem box28249_1_gram17_checked : box28249_1_gram17.checkToFrom row28249Orientation.signs (fun _ => false) box28249_1_gram15_right = true :=
  Tree.checkToFrom_split_eq box28249_1_gram17_run box28249_1_gram17_left_eq box28249_1_gram17_right_eq box28249_1_gram18_checked box28249_1_gram19_checked

def box28249_1_gram15 : Tree 12 := .split 2 0xb0a8a430 0 7 (107078263431287) box28249_1_gram16 box28249_1_gram17
private theorem box28249_1_gram15_checked : box28249_1_gram15.checkToFrom row28249Orientation.signs (fun _ => false) box28249_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box28249_1_gram15_run box28249_1_gram15_left_eq box28249_1_gram15_right_eq box28249_1_gram16_checked box28249_1_gram17_checked

private def box28249_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_1_gram14_right.bind (run row28249Orientation.signs 21 0xb7a8b1a5ba81b78187a0a19098308130719487a3a98398409740a34080a397a0a470a370a940a430a130))).map Grid.toRows)
private def box28249_1_gram20_run0 : Option (Grid 12) := box28249_1_gram20_run0Rows.map Grid.ofRows
private theorem box28249_1_gram20_run0_eq : (box28249_1_gram14_right.bind (run row28249Orientation.signs 21 0xb7a8b1a5ba81b78187a0a19098308130719487a3a98398409740a34080a397a0a470a370a940a430a130)) = box28249_1_gram20_run0 := by decide +kernel

private theorem box28249_1_gram20_run : box28249_1_gram14_right.bind (run row28249Orientation.signs 21 0xb7a8b1a5ba81b78187a0a19098308130719487a3a98398409740a34080a397a0a470a370a940a430a130) = box28249_1_gram20_run0 :=
  box28249_1_gram20_run0_eq

private def box28249_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_1_gram20_run0 0 0 0 7 (107054979004115) false).map Grid.toRows)
private def box28249_1_gram20_left : Option (Grid 12) := box28249_1_gram20_leftRows.map Grid.ofRows
private theorem box28249_1_gram20_left_eq : splitChild? row28249Orientation.signs box28249_1_gram20_run0 0 0 0 7 (107054979004115) false = box28249_1_gram20_left := by decide +kernel

private def box28249_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_1_gram20_run0 0 0 0 7 (107054979004115) true).map Grid.toRows)
private def box28249_1_gram20_right : Option (Grid 12) := box28249_1_gram20_rightRows.map Grid.ofRows
private theorem box28249_1_gram20_right_eq : splitChild? row28249Orientation.signs box28249_1_gram20_run0 0 0 0 7 (107054979004115) true = box28249_1_gram20_right := by decide +kernel

private def box28249_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_1_gram20_left.bind (run row28249Orientation.signs 6 0xb19898b1b981b97197407140))).map Grid.toRows)
private def box28249_1_gram21_run0 : Option (Grid 12) := box28249_1_gram21_run0Rows.map Grid.ofRows
private theorem box28249_1_gram21_run0_eq : (box28249_1_gram20_left.bind (run row28249Orientation.signs 6 0xb19898b1b981b97197407140)) = box28249_1_gram21_run0 := by decide +kernel

private theorem box28249_1_gram21_run : box28249_1_gram20_left.bind (run row28249Orientation.signs 6 0xb19898b1b981b97197407140) = box28249_1_gram21_run0 :=
  box28249_1_gram21_run0_eq

def box28249_1_gram21 : Tree 12 := .close 6 0xb19898b1b981b97197407140
private theorem box28249_1_gram21_checked : box28249_1_gram21.checkToFrom row28249Orientation.signs (fun _ => false) box28249_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box28249_1_gram21_run (by decide +kernel)

private def box28249_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_1_gram20_right.bind (run row28249Orientation.signs 12 0xb091b081b051b198b1a550a3b971a190a970a37097407140))).map Grid.toRows)
private def box28249_1_gram22_run0 : Option (Grid 12) := box28249_1_gram22_run0Rows.map Grid.ofRows
private theorem box28249_1_gram22_run0_eq : (box28249_1_gram20_right.bind (run row28249Orientation.signs 12 0xb091b081b051b198b1a550a3b971a190a970a37097407140)) = box28249_1_gram22_run0 := by decide +kernel

private theorem box28249_1_gram22_run : box28249_1_gram20_right.bind (run row28249Orientation.signs 12 0xb091b081b051b198b1a550a3b971a190a970a37097407140) = box28249_1_gram22_run0 :=
  box28249_1_gram22_run0_eq

def box28249_1_gram22 : Tree 12 := .close 12 0xb091b081b051b198b1a550a3b971a190a970a37097407140
private theorem box28249_1_gram22_checked : box28249_1_gram22.checkToFrom row28249Orientation.signs (fun _ => false) box28249_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box28249_1_gram22_run (by decide +kernel)

def box28249_1_gram20 : Tree 12 := .split 21 0xb7a8b1a5ba81b78187a0a19098308130719487a3a98398409740a34080a397a0a470a370a940a430a130 0 7 (107054979004115) box28249_1_gram21 box28249_1_gram22
private theorem box28249_1_gram20_checked : box28249_1_gram20.checkToFrom row28249Orientation.signs (fun _ => false) box28249_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box28249_1_gram20_run box28249_1_gram20_left_eq box28249_1_gram20_right_eq box28249_1_gram21_checked box28249_1_gram22_checked

def box28249_1_gram14 : Tree 12 := .split 4 0x7032327070323270 0 10 (-32209790317829) box28249_1_gram15 box28249_1_gram20
private theorem box28249_1_gram14_checked : box28249_1_gram14.checkToFrom row28249Orientation.signs (fun _ => false) box28249_1_gram10_right = true :=
  Tree.checkToFrom_split_eq box28249_1_gram14_run box28249_1_gram14_left_eq box28249_1_gram14_right_eq box28249_1_gram15_checked box28249_1_gram20_checked

def box28249_1_gram10 : Tree 12 := .split 1 0xa930 0 7 (77004252111439) box28249_1_gram11 box28249_1_gram14
private theorem box28249_1_gram10_checked : box28249_1_gram10.checkToFrom row28249Orientation.signs (fun _ => false) box28249_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box28249_1_gram10_run box28249_1_gram10_left_eq box28249_1_gram10_right_eq box28249_1_gram11_checked box28249_1_gram14_checked

def box28249_1_gram0 : Tree 12 := .split 3 0xa08390318230 0 10 (-86475080088582) box28249_1_gram1 box28249_1_gram10
private theorem box28249_1_gram0_checked : box28249_1_gram0.checkToFrom row28249Orientation.signs (fun _ => false) box28249_1_start = true :=
  Tree.checkToFrom_split_eq box28249_1_gram0_run box28249_1_gram0_left_eq box28249_1_gram0_right_eq box28249_1_gram1_checked box28249_1_gram10_checked

def box28249_1 : CoherenceTree 12 := .box box28249_1_gram0

theorem box28249_1_checked : box28249_1.withAngles row28249Pattern row28249Orientation.signs row28249Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28249Pattern) (s := row28249Orientation.signs) (cuts := row28249Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box28249_1_gram0)
    box28249_1_start_eq box28249_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
