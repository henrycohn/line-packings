module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26397 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26397_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26397Pattern row26397Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box26397_2_start : Option (Grid 12) := box26397_2_startRows.map Grid.ofRows
private theorem box26397_2_start_eq : (some (angleStart row26397Pattern row26397Cuts (204526754952379, 204896190859312))) = box26397_2_start := by decide +kernel

private def box26397_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_start.bind (run row26397Orientation.signs 5 0x3210216095a390435261))).map Grid.toRows)
private def box26397_2_gram0_run0 : Option (Grid 12) := box26397_2_gram0_run0Rows.map Grid.ofRows
private theorem box26397_2_gram0_run0_eq : (box26397_2_start.bind (run row26397Orientation.signs 5 0x3210216095a390435261)) = box26397_2_gram0_run0 := by decide +kernel

private theorem box26397_2_gram0_run : box26397_2_start.bind (run row26397Orientation.signs 5 0x3210216095a390435261) = box26397_2_gram0_run0 :=
  box26397_2_gram0_run0_eq

private def box26397_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram0_run0 0 0 4 7 (-110324860391599) false).map Grid.toRows)
private def box26397_2_gram0_left : Option (Grid 12) := box26397_2_gram0_leftRows.map Grid.ofRows
private theorem box26397_2_gram0_left_eq : splitChild? row26397Orientation.signs box26397_2_gram0_run0 0 0 4 7 (-110324860391599) false = box26397_2_gram0_left := by decide +kernel

private def box26397_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram0_run0 0 0 4 7 (-110324860391599) true).map Grid.toRows)
private def box26397_2_gram0_right : Option (Grid 12) := box26397_2_gram0_rightRows.map Grid.ofRows
private theorem box26397_2_gram0_right_eq : splitChild? row26397Orientation.signs box26397_2_gram0_run0 0 0 4 7 (-110324860391599) true = box26397_2_gram0_right := by decide +kernel

private def box26397_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram0_left.bind (run row26397Orientation.signs 1 0xa784))).map Grid.toRows)
private def box26397_2_gram1_run0 : Option (Grid 12) := box26397_2_gram1_run0Rows.map Grid.ofRows
private theorem box26397_2_gram1_run0_eq : (box26397_2_gram0_left.bind (run row26397Orientation.signs 1 0xa784)) = box26397_2_gram1_run0 := by decide +kernel

private theorem box26397_2_gram1_run : box26397_2_gram0_left.bind (run row26397Orientation.signs 1 0xa784) = box26397_2_gram1_run0 :=
  box26397_2_gram1_run0_eq

private def box26397_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram1_run0 0 0 2 4 (-108853672070459) false).map Grid.toRows)
private def box26397_2_gram1_left : Option (Grid 12) := box26397_2_gram1_leftRows.map Grid.ofRows
private theorem box26397_2_gram1_left_eq : splitChild? row26397Orientation.signs box26397_2_gram1_run0 0 0 2 4 (-108853672070459) false = box26397_2_gram1_left := by decide +kernel

private def box26397_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram1_run0 0 0 2 4 (-108853672070459) true).map Grid.toRows)
private def box26397_2_gram1_right : Option (Grid 12) := box26397_2_gram1_rightRows.map Grid.ofRows
private theorem box26397_2_gram1_right_eq : splitChild? row26397Orientation.signs box26397_2_gram1_run0 0 0 2 4 (-108853672070459) true = box26397_2_gram1_right := by decide +kernel

private def box26397_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram1_left.bind (run row26397Orientation.signs 2 0x32402140))).map Grid.toRows)
private def box26397_2_gram2_run0 : Option (Grid 12) := box26397_2_gram2_run0Rows.map Grid.ofRows
private theorem box26397_2_gram2_run0_eq : (box26397_2_gram1_left.bind (run row26397Orientation.signs 2 0x32402140)) = box26397_2_gram2_run0 := by decide +kernel

private theorem box26397_2_gram2_run : box26397_2_gram1_left.bind (run row26397Orientation.signs 2 0x32402140) = box26397_2_gram2_run0 :=
  box26397_2_gram2_run0_eq

private def box26397_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram2_run0 0 0 4 7 (-157610525625456) false).map Grid.toRows)
private def box26397_2_gram2_left : Option (Grid 12) := box26397_2_gram2_leftRows.map Grid.ofRows
private theorem box26397_2_gram2_left_eq : splitChild? row26397Orientation.signs box26397_2_gram2_run0 0 0 4 7 (-157610525625456) false = box26397_2_gram2_left := by decide +kernel

private def box26397_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram2_run0 0 0 4 7 (-157610525625456) true).map Grid.toRows)
private def box26397_2_gram2_right : Option (Grid 12) := box26397_2_gram2_rightRows.map Grid.ofRows
private theorem box26397_2_gram2_right_eq : splitChild? row26397Orientation.signs box26397_2_gram2_run0 0 0 4 7 (-157610525625456) true = box26397_2_gram2_right := by decide +kernel

private def box26397_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram2_left.bind (run row26397Orientation.signs 3 0x704373a9a784))).map Grid.toRows)
private def box26397_2_gram3_run0 : Option (Grid 12) := box26397_2_gram3_run0Rows.map Grid.ofRows
private theorem box26397_2_gram3_run0_eq : (box26397_2_gram2_left.bind (run row26397Orientation.signs 3 0x704373a9a784)) = box26397_2_gram3_run0 := by decide +kernel

private theorem box26397_2_gram3_run : box26397_2_gram2_left.bind (run row26397Orientation.signs 3 0x704373a9a784) = box26397_2_gram3_run0 :=
  box26397_2_gram3_run0_eq

def box26397_2_gram3 : Tree 12 := .close 3 0x704373a9a784
private theorem box26397_2_gram3_checked : box26397_2_gram3.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box26397_2_gram3_run (by decide +kernel)

private theorem box26397_2_gram4_run : box26397_2_gram2_right.bind (run row26397Orientation.signs 0 0x0) = box26397_2_gram2_right :=
  run_from_zero row26397Orientation.signs 0 box26397_2_gram2_right

private def box26397_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram2_right 0 0 2 4 (-148836822076674) false).map Grid.toRows)
private def box26397_2_gram4_left : Option (Grid 12) := box26397_2_gram4_leftRows.map Grid.ofRows
private theorem box26397_2_gram4_left_eq : splitChild? row26397Orientation.signs box26397_2_gram2_right 0 0 2 4 (-148836822076674) false = box26397_2_gram4_left := by decide +kernel

private def box26397_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram2_right 0 0 2 4 (-148836822076674) true).map Grid.toRows)
private def box26397_2_gram4_right : Option (Grid 12) := box26397_2_gram4_rightRows.map Grid.ofRows
private theorem box26397_2_gram4_right_eq : splitChild? row26397Orientation.signs box26397_2_gram2_right 0 0 2 4 (-148836822076674) true = box26397_2_gram4_right := by decide +kernel

private def box26397_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram4_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_2_gram5_run0 : Option (Grid 12) := box26397_2_gram5_run0Rows.map Grid.ofRows
private theorem box26397_2_gram5_run0_eq : (box26397_2_gram4_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_2_gram5_run0 := by decide +kernel

private theorem box26397_2_gram5_run : box26397_2_gram4_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_2_gram5_run0 :=
  box26397_2_gram5_run0_eq

def box26397_2_gram5 : Tree 12 := .close 1 0x4120
private theorem box26397_2_gram5_checked : box26397_2_gram5.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box26397_2_gram5_run (by decide +kernel)

private def box26397_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram4_right.bind (run row26397Orientation.signs 6 0x5432719452939132a2979274))).map Grid.toRows)
private def box26397_2_gram6_run0 : Option (Grid 12) := box26397_2_gram6_run0Rows.map Grid.ofRows
private theorem box26397_2_gram6_run0_eq : (box26397_2_gram4_right.bind (run row26397Orientation.signs 6 0x5432719452939132a2979274)) = box26397_2_gram6_run0 := by decide +kernel

private theorem box26397_2_gram6_run : box26397_2_gram4_right.bind (run row26397Orientation.signs 6 0x5432719452939132a2979274) = box26397_2_gram6_run0 :=
  box26397_2_gram6_run0_eq

private def box26397_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram6_run0 0 0 4 7 (-133967693008528) false).map Grid.toRows)
private def box26397_2_gram6_left : Option (Grid 12) := box26397_2_gram6_leftRows.map Grid.ofRows
private theorem box26397_2_gram6_left_eq : splitChild? row26397Orientation.signs box26397_2_gram6_run0 0 0 4 7 (-133967693008528) false = box26397_2_gram6_left := by decide +kernel

private def box26397_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram6_run0 0 0 4 7 (-133967693008528) true).map Grid.toRows)
private def box26397_2_gram6_right : Option (Grid 12) := box26397_2_gram6_rightRows.map Grid.ofRows
private theorem box26397_2_gram6_right_eq : splitChild? row26397Orientation.signs box26397_2_gram6_run0 0 0 4 7 (-133967693008528) true = box26397_2_gram6_right := by decide +kernel

private def box26397_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram6_left.bind (run row26397Orientation.signs 29 0xb2949274b264b462b261b2512140b497429721b5b9a5ba85b975b175719485747593529392539532753291327594329475849274736476428471))).map Grid.toRows)
private def box26397_2_gram7_run0 : Option (Grid 12) := box26397_2_gram7_run0Rows.map Grid.ofRows
private theorem box26397_2_gram7_run0_eq : (box26397_2_gram6_left.bind (run row26397Orientation.signs 29 0xb2949274b264b462b261b2512140b497429721b5b9a5ba85b975b175719485747593529392539532753291327594329475849274736476428471)) = box26397_2_gram7_run0 := by decide +kernel

private theorem box26397_2_gram7_run : box26397_2_gram6_left.bind (run row26397Orientation.signs 29 0xb2949274b264b462b261b2512140b497429721b5b9a5ba85b975b175719485747593529392539532753291327594329475849274736476428471) = box26397_2_gram7_run0 :=
  box26397_2_gram7_run0_eq

def box26397_2_gram7 : Tree 12 := .close 29 0xb2949274b264b462b261b2512140b497429721b5b9a5ba85b975b175719485747593529392539532753291327594329475849274736476428471
private theorem box26397_2_gram7_checked : box26397_2_gram7.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box26397_2_gram7_run (by decide +kernel)

private def box26397_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram6_right.bind (run row26397Orientation.signs 32 0xb1757594a293529375323290964054107364543265b16340b165719470947584916465935293509392536092904284716340a4976394719460949674927471647642))).map Grid.toRows)
private def box26397_2_gram8_run0 : Option (Grid 12) := box26397_2_gram8_run0Rows.map Grid.ofRows
private theorem box26397_2_gram8_run0_eq : (box26397_2_gram6_right.bind (run row26397Orientation.signs 32 0xb1757594a293529375323290964054107364543265b16340b165719470947584916465935293509392536092904284716340a4976394719460949674927471647642)) = box26397_2_gram8_run0 := by decide +kernel

private def box26397_2_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram8_run0.bind (run row26397Orientation.signs 1 0xb175))).map Grid.toRows)
private def box26397_2_gram8_run32 : Option (Grid 12) := box26397_2_gram8_run32Rows.map Grid.ofRows
private theorem box26397_2_gram8_run32_eq : (box26397_2_gram8_run0.bind (run row26397Orientation.signs 1 0xb175)) = box26397_2_gram8_run32 := by decide +kernel

private theorem box26397_2_gram8_run : box26397_2_gram6_right.bind (run row26397Orientation.signs 33 0xb1757594a293529375323290964054107364543265b16340b165719470947584916465935293509392536092904284716340a4976394719460949674927471647642) = box26397_2_gram8_run32 :=
  run_from_eq row26397Orientation.signs 32 1 0xb1757594a293529375323290964054107364543265b16340b165719470947584916465935293509392536092904284716340a4976394719460949674927471647642 box26397_2_gram8_run0_eq (box26397_2_gram8_run32_eq)

private def box26397_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram8_run32 0 0 2 4 (-128845247073567) false).map Grid.toRows)
private def box26397_2_gram8_left : Option (Grid 12) := box26397_2_gram8_leftRows.map Grid.ofRows
private theorem box26397_2_gram8_left_eq : splitChild? row26397Orientation.signs box26397_2_gram8_run32 0 0 2 4 (-128845247073567) false = box26397_2_gram8_left := by decide +kernel

private def box26397_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram8_run32 0 0 2 4 (-128845247073567) true).map Grid.toRows)
private def box26397_2_gram8_right : Option (Grid 12) := box26397_2_gram8_rightRows.map Grid.ofRows
private theorem box26397_2_gram8_right_eq : splitChild? row26397Orientation.signs box26397_2_gram8_run32 0 0 2 4 (-128845247073567) true = box26397_2_gram8_right := by decide +kernel

private def box26397_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram8_left.bind (run row26397Orientation.signs 27 0x7651714075b965b974b965b7b976b476b9a57094ba74b9749674a753b962b4627642904295327532a4327132b261b251732132402140))).map Grid.toRows)
private def box26397_2_gram9_run0 : Option (Grid 12) := box26397_2_gram9_run0Rows.map Grid.ofRows
private theorem box26397_2_gram9_run0_eq : (box26397_2_gram8_left.bind (run row26397Orientation.signs 27 0x7651714075b965b974b965b7b976b476b9a57094ba74b9749674a753b962b4627642904295327532a4327132b261b251732132402140)) = box26397_2_gram9_run0 := by decide +kernel

private theorem box26397_2_gram9_run : box26397_2_gram8_left.bind (run row26397Orientation.signs 27 0x7651714075b965b974b965b7b976b476b9a57094ba74b9749674a753b962b4627642904295327532a4327132b261b251732132402140) = box26397_2_gram9_run0 :=
  box26397_2_gram9_run0_eq

def box26397_2_gram9 : Tree 12 := .close 27 0x7651714075b965b974b965b7b976b476b9a57094ba74b9749674a753b962b4627642904295327532a4327132b261b251732132402140
private theorem box26397_2_gram9_checked : box26397_2_gram9.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box26397_2_gram9_run (by decide +kernel)

private def box26397_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram8_right.bind (run row26397Orientation.signs 24 0x96b5b9a5ba74b974b9646593a753953275323290634065b7b476907696749274736492536072b462764270429532b251))).map Grid.toRows)
private def box26397_2_gram10_run0 : Option (Grid 12) := box26397_2_gram10_run0Rows.map Grid.ofRows
private theorem box26397_2_gram10_run0_eq : (box26397_2_gram8_right.bind (run row26397Orientation.signs 24 0x96b5b9a5ba74b974b9646593a753953275323290634065b7b476907696749274736492536072b462764270429532b251)) = box26397_2_gram10_run0 := by decide +kernel

private theorem box26397_2_gram10_run : box26397_2_gram8_right.bind (run row26397Orientation.signs 24 0x96b5b9a5ba74b974b9646593a753953275323290634065b7b476907696749274736492536072b462764270429532b251) = box26397_2_gram10_run0 :=
  box26397_2_gram10_run0_eq

def box26397_2_gram10 : Tree 12 := .close 24 0x96b5b9a5ba74b974b9646593a753953275323290634065b7b476907696749274736492536072b462764270429532b251
private theorem box26397_2_gram10_checked : box26397_2_gram10.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box26397_2_gram10_run (by decide +kernel)

def box26397_2_gram8 : Tree 12 := .split 33 0xb1757594a293529375323290964054107364543265b16340b165719470947584916465935293509392536092904284716340a4976394719460949674927471647642 2 4 (-128845247073567) box26397_2_gram9 box26397_2_gram10
private theorem box26397_2_gram8_checked : box26397_2_gram8.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box26397_2_gram8_run box26397_2_gram8_left_eq box26397_2_gram8_right_eq box26397_2_gram9_checked box26397_2_gram10_checked

def box26397_2_gram6 : Tree 12 := .split 6 0x5432719452939132a2979274 4 7 (-133967693008528) box26397_2_gram7 box26397_2_gram8
private theorem box26397_2_gram6_checked : box26397_2_gram6.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box26397_2_gram6_run box26397_2_gram6_left_eq box26397_2_gram6_right_eq box26397_2_gram7_checked box26397_2_gram8_checked

def box26397_2_gram4 : Tree 12 := .split 0 0x0 2 4 (-148836822076674) box26397_2_gram5 box26397_2_gram6
private theorem box26397_2_gram4_checked : box26397_2_gram4.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box26397_2_gram4_run box26397_2_gram4_left_eq box26397_2_gram4_right_eq box26397_2_gram5_checked box26397_2_gram6_checked

def box26397_2_gram2 : Tree 12 := .split 2 0x32402140 4 7 (-157610525625456) box26397_2_gram3 box26397_2_gram4
private theorem box26397_2_gram2_checked : box26397_2_gram2.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box26397_2_gram2_run box26397_2_gram2_left_eq box26397_2_gram2_right_eq box26397_2_gram3_checked box26397_2_gram4_checked

private theorem box26397_2_gram11_run : box26397_2_gram1_right.bind (run row26397Orientation.signs 0 0x0) = box26397_2_gram1_right :=
  run_from_zero row26397Orientation.signs 0 box26397_2_gram1_right

private def box26397_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram1_right 0 0 4 7 (-157610525625456) false).map Grid.toRows)
private def box26397_2_gram11_left : Option (Grid 12) := box26397_2_gram11_leftRows.map Grid.ofRows
private theorem box26397_2_gram11_left_eq : splitChild? row26397Orientation.signs box26397_2_gram1_right 0 0 4 7 (-157610525625456) false = box26397_2_gram11_left := by decide +kernel

private def box26397_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram1_right 0 0 4 7 (-157610525625456) true).map Grid.toRows)
private def box26397_2_gram11_right : Option (Grid 12) := box26397_2_gram11_rightRows.map Grid.ofRows
private theorem box26397_2_gram11_right_eq : splitChild? row26397Orientation.signs box26397_2_gram1_right 0 0 4 7 (-157610525625456) true = box26397_2_gram11_right := by decide +kernel

private def box26397_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram11_left.bind (run row26397Orientation.signs 3 0x704373a9a784))).map Grid.toRows)
private def box26397_2_gram12_run0 : Option (Grid 12) := box26397_2_gram12_run0Rows.map Grid.ofRows
private theorem box26397_2_gram12_run0_eq : (box26397_2_gram11_left.bind (run row26397Orientation.signs 3 0x704373a9a784)) = box26397_2_gram12_run0 := by decide +kernel

private theorem box26397_2_gram12_run : box26397_2_gram11_left.bind (run row26397Orientation.signs 3 0x704373a9a784) = box26397_2_gram12_run0 :=
  box26397_2_gram12_run0_eq

def box26397_2_gram12 : Tree 12 := .close 3 0x704373a9a784
private theorem box26397_2_gram12_checked : box26397_2_gram12.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box26397_2_gram12_run (by decide +kernel)

private def box26397_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram11_right.bind (run row26397Orientation.signs 1 0x9674))).map Grid.toRows)
private def box26397_2_gram13_run0 : Option (Grid 12) := box26397_2_gram13_run0Rows.map Grid.ofRows
private theorem box26397_2_gram13_run0_eq : (box26397_2_gram11_right.bind (run row26397Orientation.signs 1 0x9674)) = box26397_2_gram13_run0 := by decide +kernel

private theorem box26397_2_gram13_run : box26397_2_gram11_right.bind (run row26397Orientation.signs 1 0x9674) = box26397_2_gram13_run0 :=
  box26397_2_gram13_run0_eq

private def box26397_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram13_run0 0 0 2 4 (-62303600997173) false).map Grid.toRows)
private def box26397_2_gram13_left : Option (Grid 12) := box26397_2_gram13_leftRows.map Grid.ofRows
private theorem box26397_2_gram13_left_eq : splitChild? row26397Orientation.signs box26397_2_gram13_run0 0 0 2 4 (-62303600997173) false = box26397_2_gram13_left := by decide +kernel

private def box26397_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram13_run0 0 0 2 4 (-62303600997173) true).map Grid.toRows)
private def box26397_2_gram13_right : Option (Grid 12) := box26397_2_gram13_rightRows.map Grid.ofRows
private theorem box26397_2_gram13_right_eq : splitChild? row26397Orientation.signs box26397_2_gram13_run0 0 0 2 4 (-62303600997173) true = box26397_2_gram13_right := by decide +kernel

private def box26397_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram13_left.bind (run row26397Orientation.signs 2 0x52939274))).map Grid.toRows)
private def box26397_2_gram14_run0 : Option (Grid 12) := box26397_2_gram14_run0Rows.map Grid.ofRows
private theorem box26397_2_gram14_run0_eq : (box26397_2_gram13_left.bind (run row26397Orientation.signs 2 0x52939274)) = box26397_2_gram14_run0 := by decide +kernel

private theorem box26397_2_gram14_run : box26397_2_gram13_left.bind (run row26397Orientation.signs 2 0x52939274) = box26397_2_gram14_run0 :=
  box26397_2_gram14_run0_eq

private def box26397_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram14_run0 0 0 4 7 (-133967693008528) false).map Grid.toRows)
private def box26397_2_gram14_left : Option (Grid 12) := box26397_2_gram14_leftRows.map Grid.ofRows
private theorem box26397_2_gram14_left_eq : splitChild? row26397Orientation.signs box26397_2_gram14_run0 0 0 4 7 (-133967693008528) false = box26397_2_gram14_left := by decide +kernel

private def box26397_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram14_run0 0 0 4 7 (-133967693008528) true).map Grid.toRows)
private def box26397_2_gram14_right : Option (Grid 12) := box26397_2_gram14_rightRows.map Grid.ofRows
private theorem box26397_2_gram14_right_eq : splitChild? row26397Orientation.signs box26397_2_gram14_run0 0 0 4 7 (-133967693008528) true = box26397_2_gram14_right := by decide +kernel

private def box26397_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram14_left.bind (run row26397Orientation.signs 16 0x90747064609290727032325132412140213073a932957394a784967492747642))).map Grid.toRows)
private def box26397_2_gram15_run0 : Option (Grid 12) := box26397_2_gram15_run0Rows.map Grid.ofRows
private theorem box26397_2_gram15_run0_eq : (box26397_2_gram14_left.bind (run row26397Orientation.signs 16 0x90747064609290727032325132412140213073a932957394a784967492747642)) = box26397_2_gram15_run0 := by decide +kernel

private theorem box26397_2_gram15_run : box26397_2_gram14_left.bind (run row26397Orientation.signs 16 0x90747064609290727032325132412140213073a932957394a784967492747642) = box26397_2_gram15_run0 :=
  box26397_2_gram15_run0_eq

def box26397_2_gram15 : Tree 12 := .close 16 0x90747064609290727032325132412140213073a932957394a784967492747642
private theorem box26397_2_gram15_checked : box26397_2_gram15.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box26397_2_gram15_run (by decide +kernel)

private def box26397_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram14_right.bind (run row26397Orientation.signs 20 0x42979253324032102194925332646340631060727042709491647064609290426094967492747642))).map Grid.toRows)
private def box26397_2_gram16_run0 : Option (Grid 12) := box26397_2_gram16_run0Rows.map Grid.ofRows
private theorem box26397_2_gram16_run0_eq : (box26397_2_gram14_right.bind (run row26397Orientation.signs 20 0x42979253324032102194925332646340631060727042709491647064609290426094967492747642)) = box26397_2_gram16_run0 := by decide +kernel

private theorem box26397_2_gram16_run : box26397_2_gram14_right.bind (run row26397Orientation.signs 20 0x42979253324032102194925332646340631060727042709491647064609290426094967492747642) = box26397_2_gram16_run0 :=
  box26397_2_gram16_run0_eq

def box26397_2_gram16 : Tree 12 := .close 20 0x42979253324032102194925332646340631060727042709491647064609290426094967492747642
private theorem box26397_2_gram16_checked : box26397_2_gram16.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box26397_2_gram16_run (by decide +kernel)

def box26397_2_gram14 : Tree 12 := .split 2 0x52939274 4 7 (-133967693008528) box26397_2_gram15 box26397_2_gram16
private theorem box26397_2_gram14_checked : box26397_2_gram14.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box26397_2_gram14_run box26397_2_gram14_left_eq box26397_2_gram14_right_eq box26397_2_gram15_checked box26397_2_gram16_checked

private def box26397_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram13_right.bind (run row26397Orientation.signs 9 0x429792533240329090629640609490429274))).map Grid.toRows)
private def box26397_2_gram17_run0 : Option (Grid 12) := box26397_2_gram17_run0Rows.map Grid.ofRows
private theorem box26397_2_gram17_run0_eq : (box26397_2_gram13_right.bind (run row26397Orientation.signs 9 0x429792533240329090629640609490429274)) = box26397_2_gram17_run0 := by decide +kernel

private theorem box26397_2_gram17_run : box26397_2_gram13_right.bind (run row26397Orientation.signs 9 0x429792533240329090629640609490429274) = box26397_2_gram17_run0 :=
  box26397_2_gram17_run0_eq

def box26397_2_gram17 : Tree 12 := .close 9 0x429792533240329090629640609490429274
private theorem box26397_2_gram17_checked : box26397_2_gram17.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box26397_2_gram17_run (by decide +kernel)

def box26397_2_gram13 : Tree 12 := .split 1 0x9674 2 4 (-62303600997173) box26397_2_gram14 box26397_2_gram17
private theorem box26397_2_gram13_checked : box26397_2_gram13.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box26397_2_gram13_run box26397_2_gram13_left_eq box26397_2_gram13_right_eq box26397_2_gram14_checked box26397_2_gram17_checked

def box26397_2_gram11 : Tree 12 := .split 0 0x0 4 7 (-157610525625456) box26397_2_gram12 box26397_2_gram13
private theorem box26397_2_gram11_checked : box26397_2_gram11.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box26397_2_gram11_run box26397_2_gram11_left_eq box26397_2_gram11_right_eq box26397_2_gram12_checked box26397_2_gram13_checked

def box26397_2_gram1 : Tree 12 := .split 1 0xa784 2 4 (-108853672070459) box26397_2_gram2 box26397_2_gram11
private theorem box26397_2_gram1_checked : box26397_2_gram1.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box26397_2_gram1_run box26397_2_gram1_left_eq box26397_2_gram1_right_eq box26397_2_gram2_checked box26397_2_gram11_checked

private theorem box26397_2_gram18_run : box26397_2_gram0_right.bind (run row26397Orientation.signs 0 0x0) = box26397_2_gram0_right :=
  run_from_zero row26397Orientation.signs 0 box26397_2_gram0_right

private def box26397_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram0_right 0 0 2 4 (-108853672070459) false).map Grid.toRows)
private def box26397_2_gram18_left : Option (Grid 12) := box26397_2_gram18_leftRows.map Grid.ofRows
private theorem box26397_2_gram18_left_eq : splitChild? row26397Orientation.signs box26397_2_gram0_right 0 0 2 4 (-108853672070459) false = box26397_2_gram18_left := by decide +kernel

private def box26397_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram0_right 0 0 2 4 (-108853672070459) true).map Grid.toRows)
private def box26397_2_gram18_right : Option (Grid 12) := box26397_2_gram18_rightRows.map Grid.ofRows
private theorem box26397_2_gram18_right_eq : splitChild? row26397Orientation.signs box26397_2_gram0_right 0 0 2 4 (-108853672070459) true = box26397_2_gram18_right := by decide +kernel

private def box26397_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram18_left.bind (run row26397Orientation.signs 2 0x32402140))).map Grid.toRows)
private def box26397_2_gram19_run0 : Option (Grid 12) := box26397_2_gram19_run0Rows.map Grid.ofRows
private theorem box26397_2_gram19_run0_eq : (box26397_2_gram18_left.bind (run row26397Orientation.signs 2 0x32402140)) = box26397_2_gram19_run0 := by decide +kernel

private theorem box26397_2_gram19_run : box26397_2_gram18_left.bind (run row26397Orientation.signs 2 0x32402140) = box26397_2_gram19_run0 :=
  box26397_2_gram19_run0_eq

private def box26397_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram19_run0 0 0 4 7 (-63039195157743) false).map Grid.toRows)
private def box26397_2_gram19_left : Option (Grid 12) := box26397_2_gram19_leftRows.map Grid.ofRows
private theorem box26397_2_gram19_left_eq : splitChild? row26397Orientation.signs box26397_2_gram19_run0 0 0 4 7 (-63039195157743) false = box26397_2_gram19_left := by decide +kernel

private def box26397_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram19_run0 0 0 4 7 (-63039195157743) true).map Grid.toRows)
private def box26397_2_gram19_right : Option (Grid 12) := box26397_2_gram19_rightRows.map Grid.ofRows
private theorem box26397_2_gram19_right_eq : splitChild? row26397Orientation.signs box26397_2_gram19_run0 0 0 4 7 (-63039195157743) true = box26397_2_gram19_right := by decide +kernel

private theorem box26397_2_gram20_run : box26397_2_gram19_left.bind (run row26397Orientation.signs 0 0x0) = box26397_2_gram19_left :=
  run_from_zero row26397Orientation.signs 0 box26397_2_gram19_left

private def box26397_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram19_left 0 0 2 4 (-148836822076674) false).map Grid.toRows)
private def box26397_2_gram20_left : Option (Grid 12) := box26397_2_gram20_leftRows.map Grid.ofRows
private theorem box26397_2_gram20_left_eq : splitChild? row26397Orientation.signs box26397_2_gram19_left 0 0 2 4 (-148836822076674) false = box26397_2_gram20_left := by decide +kernel

private def box26397_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram19_left 0 0 2 4 (-148836822076674) true).map Grid.toRows)
private def box26397_2_gram20_right : Option (Grid 12) := box26397_2_gram20_rightRows.map Grid.ofRows
private theorem box26397_2_gram20_right_eq : splitChild? row26397Orientation.signs box26397_2_gram19_left 0 0 2 4 (-148836822076674) true = box26397_2_gram20_right := by decide +kernel

private def box26397_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram20_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_2_gram21_run0 : Option (Grid 12) := box26397_2_gram21_run0Rows.map Grid.ofRows
private theorem box26397_2_gram21_run0_eq : (box26397_2_gram20_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_2_gram21_run0 := by decide +kernel

private theorem box26397_2_gram21_run : box26397_2_gram20_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_2_gram21_run0 :=
  box26397_2_gram21_run0_eq

def box26397_2_gram21 : Tree 12 := .close 1 0x4120
private theorem box26397_2_gram21_checked : box26397_2_gram21.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box26397_2_gram21_run (by decide +kernel)

private def box26397_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram20_right.bind (run row26397Orientation.signs 3 0x906496747642))).map Grid.toRows)
private def box26397_2_gram22_run0 : Option (Grid 12) := box26397_2_gram22_run0Rows.map Grid.ofRows
private theorem box26397_2_gram22_run0_eq : (box26397_2_gram20_right.bind (run row26397Orientation.signs 3 0x906496747642)) = box26397_2_gram22_run0 := by decide +kernel

private theorem box26397_2_gram22_run : box26397_2_gram20_right.bind (run row26397Orientation.signs 3 0x906496747642) = box26397_2_gram22_run0 :=
  box26397_2_gram22_run0_eq

private def box26397_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram22_run0 0 0 4 7 (-86682027774671) false).map Grid.toRows)
private def box26397_2_gram22_left : Option (Grid 12) := box26397_2_gram22_leftRows.map Grid.ofRows
private theorem box26397_2_gram22_left_eq : splitChild? row26397Orientation.signs box26397_2_gram22_run0 0 0 4 7 (-86682027774671) false = box26397_2_gram22_left := by decide +kernel

private def box26397_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram22_run0 0 0 4 7 (-86682027774671) true).map Grid.toRows)
private def box26397_2_gram22_right : Option (Grid 12) := box26397_2_gram22_rightRows.map Grid.ofRows
private theorem box26397_2_gram22_right_eq : splitChild? row26397Orientation.signs box26397_2_gram22_run0 0 0 4 7 (-86682027774671) true = box26397_2_gram22_right := by decide +kernel

private def box26397_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram22_left.bind (run row26397Orientation.signs 16 0x7594709490725461709491649064659352936340709663946094967492747642))).map Grid.toRows)
private def box26397_2_gram23_run0 : Option (Grid 12) := box26397_2_gram23_run0Rows.map Grid.ofRows
private theorem box26397_2_gram23_run0_eq : (box26397_2_gram22_left.bind (run row26397Orientation.signs 16 0x7594709490725461709491649064659352936340709663946094967492747642)) = box26397_2_gram23_run0 := by decide +kernel

private theorem box26397_2_gram23_run : box26397_2_gram22_left.bind (run row26397Orientation.signs 16 0x7594709490725461709491649064659352936340709663946094967492747642) = box26397_2_gram23_run0 :=
  box26397_2_gram23_run0_eq

private def box26397_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram23_run0 0 0 2 4 (-128845247073567) false).map Grid.toRows)
private def box26397_2_gram23_left : Option (Grid 12) := box26397_2_gram23_leftRows.map Grid.ofRows
private theorem box26397_2_gram23_left_eq : splitChild? row26397Orientation.signs box26397_2_gram23_run0 0 0 2 4 (-128845247073567) false = box26397_2_gram23_left := by decide +kernel

private def box26397_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram23_run0 0 0 2 4 (-128845247073567) true).map Grid.toRows)
private def box26397_2_gram23_right : Option (Grid 12) := box26397_2_gram23_rightRows.map Grid.ofRows
private theorem box26397_2_gram23_right_eq : splitChild? row26397Orientation.signs box26397_2_gram23_run0 0 0 2 4 (-128845247073567) true = box26397_2_gram23_right := by decide +kernel

private def box26397_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram23_left.bind (run row26397Orientation.signs 5 0x61b5b176719471647642))).map Grid.toRows)
private def box26397_2_gram24_run0 : Option (Grid 12) := box26397_2_gram24_run0Rows.map Grid.ofRows
private theorem box26397_2_gram24_run0_eq : (box26397_2_gram23_left.bind (run row26397Orientation.signs 5 0x61b5b176719471647642)) = box26397_2_gram24_run0 := by decide +kernel

private theorem box26397_2_gram24_run : box26397_2_gram23_left.bind (run row26397Orientation.signs 5 0x61b5b176719471647642) = box26397_2_gram24_run0 :=
  box26397_2_gram24_run0_eq

def box26397_2_gram24 : Tree 12 := .close 5 0x61b5b176719471647642
private theorem box26397_2_gram24_checked : box26397_2_gram24.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box26397_2_gram24_run (by decide +kernel)

private def box26397_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram23_right.bind (run row26397Orientation.signs 32 0xb942b261b951b2519540914061405410b476b176b175b165509490745293b962604275325432b471b2617531734071402140712032109076219492747364607276427042))).map Grid.toRows)
private def box26397_2_gram25_run0 : Option (Grid 12) := box26397_2_gram25_run0Rows.map Grid.ofRows
private theorem box26397_2_gram25_run0_eq : (box26397_2_gram23_right.bind (run row26397Orientation.signs 32 0xb942b261b951b2519540914061405410b476b176b175b165509490745293b962604275325432b471b2617531734071402140712032109076219492747364607276427042)) = box26397_2_gram25_run0 := by decide +kernel

private def box26397_2_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram25_run0.bind (run row26397Orientation.signs 2 0xb942b261))).map Grid.toRows)
private def box26397_2_gram25_run32 : Option (Grid 12) := box26397_2_gram25_run32Rows.map Grid.ofRows
private theorem box26397_2_gram25_run32_eq : (box26397_2_gram25_run0.bind (run row26397Orientation.signs 2 0xb942b261)) = box26397_2_gram25_run32 := by decide +kernel

private theorem box26397_2_gram25_run : box26397_2_gram23_right.bind (run row26397Orientation.signs 34 0xb942b261b951b2519540914061405410b476b176b175b165509490745293b962604275325432b471b2617531734071402140712032109076219492747364607276427042) = box26397_2_gram25_run32 :=
  run_from_eq row26397Orientation.signs 32 2 0xb942b261b951b2519540914061405410b476b176b175b165509490745293b962604275325432b471b2617531734071402140712032109076219492747364607276427042 box26397_2_gram25_run0_eq (box26397_2_gram25_run32_eq)

def box26397_2_gram25 : Tree 12 := .close 34 0xb942b261b951b2519540914061405410b476b176b175b165509490745293b962604275325432b471b2617531734071402140712032109076219492747364607276427042
private theorem box26397_2_gram25_checked : box26397_2_gram25.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box26397_2_gram25_run (by decide +kernel)

def box26397_2_gram23 : Tree 12 := .split 16 0x7594709490725461709491649064659352936340709663946094967492747642 2 4 (-128845247073567) box26397_2_gram24 box26397_2_gram25
private theorem box26397_2_gram23_checked : box26397_2_gram23.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram22_left = true :=
  Tree.checkToFrom_split_eq box26397_2_gram23_run box26397_2_gram23_left_eq box26397_2_gram23_right_eq box26397_2_gram24_checked box26397_2_gram25_checked

private def box26397_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram22_right.bind (run row26397Orientation.signs 13 0x7130709450939072709673649072709663946094967492747642))).map Grid.toRows)
private def box26397_2_gram26_run0 : Option (Grid 12) := box26397_2_gram26_run0Rows.map Grid.ofRows
private theorem box26397_2_gram26_run0_eq : (box26397_2_gram22_right.bind (run row26397Orientation.signs 13 0x7130709450939072709673649072709663946094967492747642)) = box26397_2_gram26_run0 := by decide +kernel

private theorem box26397_2_gram26_run : box26397_2_gram22_right.bind (run row26397Orientation.signs 13 0x7130709450939072709673649072709663946094967492747642) = box26397_2_gram26_run0 :=
  box26397_2_gram26_run0_eq

private def box26397_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram26_run0 0 0 2 4 (-128845247073567) false).map Grid.toRows)
private def box26397_2_gram26_left : Option (Grid 12) := box26397_2_gram26_leftRows.map Grid.ofRows
private theorem box26397_2_gram26_left_eq : splitChild? row26397Orientation.signs box26397_2_gram26_run0 0 0 2 4 (-128845247073567) false = box26397_2_gram26_left := by decide +kernel

private def box26397_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram26_run0 0 0 2 4 (-128845247073567) true).map Grid.toRows)
private def box26397_2_gram26_right : Option (Grid 12) := box26397_2_gram26_rightRows.map Grid.ofRows
private theorem box26397_2_gram26_right_eq : splitChild? row26397Orientation.signs box26397_2_gram26_run0 0 0 2 4 (-128845247073567) true = box26397_2_gram26_right := by decide +kernel

private def box26397_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram26_left.bind (run row26397Orientation.signs 9 0x61b565936340b17663947194609496747642))).map Grid.toRows)
private def box26397_2_gram27_run0 : Option (Grid 12) := box26397_2_gram27_run0Rows.map Grid.ofRows
private theorem box26397_2_gram27_run0_eq : (box26397_2_gram26_left.bind (run row26397Orientation.signs 9 0x61b565936340b17663947194609496747642)) = box26397_2_gram27_run0 := by decide +kernel

private theorem box26397_2_gram27_run : box26397_2_gram26_left.bind (run row26397Orientation.signs 9 0x61b565936340b17663947194609496747642) = box26397_2_gram27_run0 :=
  box26397_2_gram27_run0_eq

def box26397_2_gram27 : Tree 12 := .close 9 0x61b565936340b17663947194609496747642
private theorem box26397_2_gram27_checked : box26397_2_gram27.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram26_left = true :=
  Tree.checkToFrom_close_eq box26397_2_gram27_run (by decide +kernel)

private def box26397_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram26_right.bind (run row26397Orientation.signs 13 0x61b5b140b1767194b0746593b043b05163407130b47673647642))).map Grid.toRows)
private def box26397_2_gram28_run0 : Option (Grid 12) := box26397_2_gram28_run0Rows.map Grid.ofRows
private theorem box26397_2_gram28_run0_eq : (box26397_2_gram26_right.bind (run row26397Orientation.signs 13 0x61b5b140b1767194b0746593b043b05163407130b47673647642)) = box26397_2_gram28_run0 := by decide +kernel

private theorem box26397_2_gram28_run : box26397_2_gram26_right.bind (run row26397Orientation.signs 13 0x61b5b140b1767194b0746593b043b05163407130b47673647642) = box26397_2_gram28_run0 :=
  box26397_2_gram28_run0_eq

def box26397_2_gram28 : Tree 12 := .close 13 0x61b5b140b1767194b0746593b043b05163407130b47673647642
private theorem box26397_2_gram28_checked : box26397_2_gram28.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram26_right = true :=
  Tree.checkToFrom_close_eq box26397_2_gram28_run (by decide +kernel)

def box26397_2_gram26 : Tree 12 := .split 13 0x7130709450939072709673649072709663946094967492747642 2 4 (-128845247073567) box26397_2_gram27 box26397_2_gram28
private theorem box26397_2_gram26_checked : box26397_2_gram26.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram22_right = true :=
  Tree.checkToFrom_split_eq box26397_2_gram26_run box26397_2_gram26_left_eq box26397_2_gram26_right_eq box26397_2_gram27_checked box26397_2_gram28_checked

def box26397_2_gram22 : Tree 12 := .split 3 0x906496747642 4 7 (-86682027774671) box26397_2_gram23 box26397_2_gram26
private theorem box26397_2_gram22_checked : box26397_2_gram22.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram20_right = true :=
  Tree.checkToFrom_split_eq box26397_2_gram22_run box26397_2_gram22_left_eq box26397_2_gram22_right_eq box26397_2_gram23_checked box26397_2_gram26_checked

def box26397_2_gram20 : Tree 12 := .split 0 0x0 2 4 (-148836822076674) box26397_2_gram21 box26397_2_gram22
private theorem box26397_2_gram20_checked : box26397_2_gram20.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box26397_2_gram20_run box26397_2_gram20_left_eq box26397_2_gram20_right_eq box26397_2_gram21_checked box26397_2_gram22_checked

private theorem box26397_2_gram29_run : box26397_2_gram19_right.bind (run row26397Orientation.signs 0 0x0) = box26397_2_gram19_right :=
  run_from_zero row26397Orientation.signs 0 box26397_2_gram19_right

private def box26397_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram19_right 0 0 2 4 (-148836822076674) false).map Grid.toRows)
private def box26397_2_gram29_left : Option (Grid 12) := box26397_2_gram29_leftRows.map Grid.ofRows
private theorem box26397_2_gram29_left_eq : splitChild? row26397Orientation.signs box26397_2_gram19_right 0 0 2 4 (-148836822076674) false = box26397_2_gram29_left := by decide +kernel

private def box26397_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram19_right 0 0 2 4 (-148836822076674) true).map Grid.toRows)
private def box26397_2_gram29_right : Option (Grid 12) := box26397_2_gram29_rightRows.map Grid.ofRows
private theorem box26397_2_gram29_right_eq : splitChild? row26397Orientation.signs box26397_2_gram19_right 0 0 2 4 (-148836822076674) true = box26397_2_gram29_right := by decide +kernel

private def box26397_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram29_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_2_gram30_run0 : Option (Grid 12) := box26397_2_gram30_run0Rows.map Grid.ofRows
private theorem box26397_2_gram30_run0_eq : (box26397_2_gram29_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_2_gram30_run0 := by decide +kernel

private theorem box26397_2_gram30_run : box26397_2_gram29_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_2_gram30_run0 :=
  box26397_2_gram30_run0_eq

def box26397_2_gram30 : Tree 12 := .close 1 0x4120
private theorem box26397_2_gram30_checked : box26397_2_gram30.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram29_left = true :=
  Tree.checkToFrom_close_eq box26397_2_gram30_run (by decide +kernel)

private def box26397_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram29_right.bind (run row26397Orientation.signs 4 0xb064b043b4767642))).map Grid.toRows)
private def box26397_2_gram31_run0 : Option (Grid 12) := box26397_2_gram31_run0Rows.map Grid.ofRows
private theorem box26397_2_gram31_run0_eq : (box26397_2_gram29_right.bind (run row26397Orientation.signs 4 0xb064b043b4767642)) = box26397_2_gram31_run0 := by decide +kernel

private theorem box26397_2_gram31_run : box26397_2_gram29_right.bind (run row26397Orientation.signs 4 0xb064b043b4767642) = box26397_2_gram31_run0 :=
  box26397_2_gram31_run0_eq

private def box26397_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram31_run0 0 0 4 7 (-39396362540815) false).map Grid.toRows)
private def box26397_2_gram31_left : Option (Grid 12) := box26397_2_gram31_leftRows.map Grid.ofRows
private theorem box26397_2_gram31_left_eq : splitChild? row26397Orientation.signs box26397_2_gram31_run0 0 0 4 7 (-39396362540815) false = box26397_2_gram31_left := by decide +kernel

private def box26397_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram31_run0 0 0 4 7 (-39396362540815) true).map Grid.toRows)
private def box26397_2_gram31_right : Option (Grid 12) := box26397_2_gram31_rightRows.map Grid.ofRows
private theorem box26397_2_gram31_right_eq : splitChild? row26397Orientation.signs box26397_2_gram31_run0 0 0 4 7 (-39396362540815) true = box26397_2_gram31_right := by decide +kernel

private def box26397_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram31_left.bind (run row26397Orientation.signs 17 0x61b56593634161b5b140b143b043b340b07465936340b47663946094967460747642))).map Grid.toRows)
private def box26397_2_gram32_run0 : Option (Grid 12) := box26397_2_gram32_run0Rows.map Grid.ofRows
private theorem box26397_2_gram32_run0_eq : (box26397_2_gram31_left.bind (run row26397Orientation.signs 17 0x61b56593634161b5b140b143b043b340b07465936340b47663946094967460747642)) = box26397_2_gram32_run0 := by decide +kernel

private theorem box26397_2_gram32_run : box26397_2_gram31_left.bind (run row26397Orientation.signs 17 0x61b56593634161b5b140b143b043b340b07465936340b47663946094967460747642) = box26397_2_gram32_run0 :=
  box26397_2_gram32_run0_eq

def box26397_2_gram32 : Tree 12 := .close 17 0x61b56593634161b5b140b143b043b340b07465936340b47663946094967460747642
private theorem box26397_2_gram32_checked : box26397_2_gram32.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram31_left = true :=
  Tree.checkToFrom_close_eq box26397_2_gram32_run (by decide +kernel)

private def box26397_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram31_right.bind (run row26397Orientation.signs 21 0xb953b940b340b094b953b043b340b3a8b9a5b074b964ba83ba5390729642b340b4769274b07476427042))).map Grid.toRows)
private def box26397_2_gram33_run0 : Option (Grid 12) := box26397_2_gram33_run0Rows.map Grid.ofRows
private theorem box26397_2_gram33_run0_eq : (box26397_2_gram31_right.bind (run row26397Orientation.signs 21 0xb953b940b340b094b953b043b340b3a8b9a5b074b964ba83ba5390729642b340b4769274b07476427042)) = box26397_2_gram33_run0 := by decide +kernel

private theorem box26397_2_gram33_run : box26397_2_gram31_right.bind (run row26397Orientation.signs 21 0xb953b940b340b094b953b043b340b3a8b9a5b074b964ba83ba5390729642b340b4769274b07476427042) = box26397_2_gram33_run0 :=
  box26397_2_gram33_run0_eq

def box26397_2_gram33 : Tree 12 := .close 21 0xb953b940b340b094b953b043b340b3a8b9a5b074b964ba83ba5390729642b340b4769274b07476427042
private theorem box26397_2_gram33_checked : box26397_2_gram33.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram31_right = true :=
  Tree.checkToFrom_close_eq box26397_2_gram33_run (by decide +kernel)

def box26397_2_gram31 : Tree 12 := .split 4 0xb064b043b4767642 4 7 (-39396362540815) box26397_2_gram32 box26397_2_gram33
private theorem box26397_2_gram31_checked : box26397_2_gram31.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram29_right = true :=
  Tree.checkToFrom_split_eq box26397_2_gram31_run box26397_2_gram31_left_eq box26397_2_gram31_right_eq box26397_2_gram32_checked box26397_2_gram33_checked

def box26397_2_gram29 : Tree 12 := .split 0 0x0 2 4 (-148836822076674) box26397_2_gram30 box26397_2_gram31
private theorem box26397_2_gram29_checked : box26397_2_gram29.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram19_right = true :=
  Tree.checkToFrom_split_eq box26397_2_gram29_run box26397_2_gram29_left_eq box26397_2_gram29_right_eq box26397_2_gram30_checked box26397_2_gram31_checked

def box26397_2_gram19 : Tree 12 := .split 2 0x32402140 4 7 (-63039195157743) box26397_2_gram20 box26397_2_gram29
private theorem box26397_2_gram19_checked : box26397_2_gram19.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box26397_2_gram19_run box26397_2_gram19_left_eq box26397_2_gram19_right_eq box26397_2_gram20_checked box26397_2_gram29_checked

private theorem box26397_2_gram34_run : box26397_2_gram18_right.bind (run row26397Orientation.signs 0 0x0) = box26397_2_gram18_right :=
  run_from_zero row26397Orientation.signs 0 box26397_2_gram18_right

private def box26397_2_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram18_right 0 0 4 7 (-63039195157743) false).map Grid.toRows)
private def box26397_2_gram34_left : Option (Grid 12) := box26397_2_gram34_leftRows.map Grid.ofRows
private theorem box26397_2_gram34_left_eq : splitChild? row26397Orientation.signs box26397_2_gram18_right 0 0 4 7 (-63039195157743) false = box26397_2_gram34_left := by decide +kernel

private def box26397_2_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram18_right 0 0 4 7 (-63039195157743) true).map Grid.toRows)
private def box26397_2_gram34_right : Option (Grid 12) := box26397_2_gram34_rightRows.map Grid.ofRows
private theorem box26397_2_gram34_right_eq : splitChild? row26397Orientation.signs box26397_2_gram18_right 0 0 4 7 (-63039195157743) true = box26397_2_gram34_right := by decide +kernel

private theorem box26397_2_gram35_run : box26397_2_gram34_left.bind (run row26397Orientation.signs 0 0x0) = box26397_2_gram34_left :=
  run_from_zero row26397Orientation.signs 0 box26397_2_gram34_left

private def box26397_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram34_left 0 0 2 4 (-62303600997173) false).map Grid.toRows)
private def box26397_2_gram35_left : Option (Grid 12) := box26397_2_gram35_leftRows.map Grid.ofRows
private theorem box26397_2_gram35_left_eq : splitChild? row26397Orientation.signs box26397_2_gram34_left 0 0 2 4 (-62303600997173) false = box26397_2_gram35_left := by decide +kernel

private def box26397_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram34_left 0 0 2 4 (-62303600997173) true).map Grid.toRows)
private def box26397_2_gram35_right : Option (Grid 12) := box26397_2_gram35_rightRows.map Grid.ofRows
private theorem box26397_2_gram35_right_eq : splitChild? row26397Orientation.signs box26397_2_gram34_left 0 0 2 4 (-62303600997173) true = box26397_2_gram35_right := by decide +kernel

private theorem box26397_2_gram36_run : box26397_2_gram35_left.bind (run row26397Orientation.signs 0 0x0) = box26397_2_gram35_left :=
  run_from_zero row26397Orientation.signs 0 box26397_2_gram35_left

private def box26397_2_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram35_left 0 0 4 7 (-86682027774671) false).map Grid.toRows)
private def box26397_2_gram36_left : Option (Grid 12) := box26397_2_gram36_leftRows.map Grid.ofRows
private theorem box26397_2_gram36_left_eq : splitChild? row26397Orientation.signs box26397_2_gram35_left 0 0 4 7 (-86682027774671) false = box26397_2_gram36_left := by decide +kernel

private def box26397_2_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram35_left 0 0 4 7 (-86682027774671) true).map Grid.toRows)
private def box26397_2_gram36_right : Option (Grid 12) := box26397_2_gram36_rightRows.map Grid.ofRows
private theorem box26397_2_gram36_right_eq : splitChild? row26397Orientation.signs box26397_2_gram35_left 0 0 4 7 (-86682027774671) true = box26397_2_gram36_right := by decide +kernel

private def box26397_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram36_left.bind (run row26397Orientation.signs 7 0x6092916490646094967492747642))).map Grid.toRows)
private def box26397_2_gram37_run0 : Option (Grid 12) := box26397_2_gram37_run0Rows.map Grid.ofRows
private theorem box26397_2_gram37_run0_eq : (box26397_2_gram36_left.bind (run row26397Orientation.signs 7 0x6092916490646094967492747642)) = box26397_2_gram37_run0 := by decide +kernel

private theorem box26397_2_gram37_run : box26397_2_gram36_left.bind (run row26397Orientation.signs 7 0x6092916490646094967492747642) = box26397_2_gram37_run0 :=
  box26397_2_gram37_run0_eq

private def box26397_2_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram37_run0 0 0 2 4 (-85578636533816) false).map Grid.toRows)
private def box26397_2_gram37_left : Option (Grid 12) := box26397_2_gram37_leftRows.map Grid.ofRows
private theorem box26397_2_gram37_left_eq : splitChild? row26397Orientation.signs box26397_2_gram37_run0 0 0 2 4 (-85578636533816) false = box26397_2_gram37_left := by decide +kernel

private def box26397_2_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram37_run0 0 0 2 4 (-85578636533816) true).map Grid.toRows)
private def box26397_2_gram37_right : Option (Grid 12) := box26397_2_gram37_rightRows.map Grid.ofRows
private theorem box26397_2_gram37_right_eq : splitChild? row26397Orientation.signs box26397_2_gram37_run0 0 0 2 4 (-85578636533816) true = box26397_2_gram37_right := by decide +kernel

private def box26397_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram37_left.bind (run row26397Orientation.signs 12 0x329592745293324074203210219470949274706490422140))).map Grid.toRows)
private def box26397_2_gram38_run0 : Option (Grid 12) := box26397_2_gram38_run0Rows.map Grid.ofRows
private theorem box26397_2_gram38_run0_eq : (box26397_2_gram37_left.bind (run row26397Orientation.signs 12 0x329592745293324074203210219470949274706490422140)) = box26397_2_gram38_run0 := by decide +kernel

private theorem box26397_2_gram38_run : box26397_2_gram37_left.bind (run row26397Orientation.signs 12 0x329592745293324074203210219470949274706490422140) = box26397_2_gram38_run0 :=
  box26397_2_gram38_run0_eq

def box26397_2_gram38 : Tree 12 := .close 12 0x329592745293324074203210219470949274706490422140
private theorem box26397_2_gram38_checked : box26397_2_gram38.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram37_left = true :=
  Tree.checkToFrom_close_eq box26397_2_gram38_run (by decide +kernel)

private def box26397_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram37_right.bind (run row26397Orientation.signs 3 0x742070647642))).map Grid.toRows)
private def box26397_2_gram39_run0 : Option (Grid 12) := box26397_2_gram39_run0Rows.map Grid.ofRows
private theorem box26397_2_gram39_run0_eq : (box26397_2_gram37_right.bind (run row26397Orientation.signs 3 0x742070647642)) = box26397_2_gram39_run0 := by decide +kernel

private theorem box26397_2_gram39_run : box26397_2_gram37_right.bind (run row26397Orientation.signs 3 0x742070647642) = box26397_2_gram39_run0 :=
  box26397_2_gram39_run0_eq

def box26397_2_gram39 : Tree 12 := .close 3 0x742070647642
private theorem box26397_2_gram39_checked : box26397_2_gram39.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram37_right = true :=
  Tree.checkToFrom_close_eq box26397_2_gram39_run (by decide +kernel)

def box26397_2_gram37 : Tree 12 := .split 7 0x6092916490646094967492747642 2 4 (-85578636533816) box26397_2_gram38 box26397_2_gram39
private theorem box26397_2_gram37_checked : box26397_2_gram37.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram36_left = true :=
  Tree.checkToFrom_split_eq box26397_2_gram37_run box26397_2_gram37_left_eq box26397_2_gram37_right_eq box26397_2_gram38_checked box26397_2_gram39_checked

private def box26397_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram36_right.bind (run row26397Orientation.signs 4 0x6094967492747642))).map Grid.toRows)
private def box26397_2_gram40_run0 : Option (Grid 12) := box26397_2_gram40_run0Rows.map Grid.ofRows
private theorem box26397_2_gram40_run0_eq : (box26397_2_gram36_right.bind (run row26397Orientation.signs 4 0x6094967492747642)) = box26397_2_gram40_run0 := by decide +kernel

private theorem box26397_2_gram40_run : box26397_2_gram36_right.bind (run row26397Orientation.signs 4 0x6094967492747642) = box26397_2_gram40_run0 :=
  box26397_2_gram40_run0_eq

private def box26397_2_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram40_run0 0 0 2 4 (-85578636533816) false).map Grid.toRows)
private def box26397_2_gram40_left : Option (Grid 12) := box26397_2_gram40_leftRows.map Grid.ofRows
private theorem box26397_2_gram40_left_eq : splitChild? row26397Orientation.signs box26397_2_gram40_run0 0 0 2 4 (-85578636533816) false = box26397_2_gram40_left := by decide +kernel

private def box26397_2_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram40_run0 0 0 2 4 (-85578636533816) true).map Grid.toRows)
private def box26397_2_gram40_right : Option (Grid 12) := box26397_2_gram40_rightRows.map Grid.ofRows
private theorem box26397_2_gram40_right_eq : splitChild? row26397Orientation.signs box26397_2_gram40_run0 0 0 2 4 (-85578636533816) true = box26397_2_gram40_right := by decide +kernel

private def box26397_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram40_left.bind (run row26397Orientation.signs 6 0x706460929072764290427042))).map Grid.toRows)
private def box26397_2_gram41_run0 : Option (Grid 12) := box26397_2_gram41_run0Rows.map Grid.ofRows
private theorem box26397_2_gram41_run0_eq : (box26397_2_gram40_left.bind (run row26397Orientation.signs 6 0x706460929072764290427042)) = box26397_2_gram41_run0 := by decide +kernel

private theorem box26397_2_gram41_run : box26397_2_gram40_left.bind (run row26397Orientation.signs 6 0x706460929072764290427042) = box26397_2_gram41_run0 :=
  box26397_2_gram41_run0_eq

def box26397_2_gram41 : Tree 12 := .close 6 0x706460929072764290427042
private theorem box26397_2_gram41_checked : box26397_2_gram41.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram40_left = true :=
  Tree.checkToFrom_close_eq box26397_2_gram41_run (by decide +kernel)

private def box26397_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram40_right.bind (run row26397Orientation.signs 4 0x9072706290427042))).map Grid.toRows)
private def box26397_2_gram42_run0 : Option (Grid 12) := box26397_2_gram42_run0Rows.map Grid.ofRows
private theorem box26397_2_gram42_run0_eq : (box26397_2_gram40_right.bind (run row26397Orientation.signs 4 0x9072706290427042)) = box26397_2_gram42_run0 := by decide +kernel

private theorem box26397_2_gram42_run : box26397_2_gram40_right.bind (run row26397Orientation.signs 4 0x9072706290427042) = box26397_2_gram42_run0 :=
  box26397_2_gram42_run0_eq

def box26397_2_gram42 : Tree 12 := .close 4 0x9072706290427042
private theorem box26397_2_gram42_checked : box26397_2_gram42.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram40_right = true :=
  Tree.checkToFrom_close_eq box26397_2_gram42_run (by decide +kernel)

def box26397_2_gram40 : Tree 12 := .split 4 0x6094967492747642 2 4 (-85578636533816) box26397_2_gram41 box26397_2_gram42
private theorem box26397_2_gram40_checked : box26397_2_gram40.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram36_right = true :=
  Tree.checkToFrom_split_eq box26397_2_gram40_run box26397_2_gram40_left_eq box26397_2_gram40_right_eq box26397_2_gram41_checked box26397_2_gram42_checked

def box26397_2_gram36 : Tree 12 := .split 0 0x0 4 7 (-86682027774671) box26397_2_gram37 box26397_2_gram40
private theorem box26397_2_gram36_checked : box26397_2_gram36.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram35_left = true :=
  Tree.checkToFrom_split_eq box26397_2_gram36_run box26397_2_gram36_left_eq box26397_2_gram36_right_eq box26397_2_gram37_checked box26397_2_gram40_checked

private def box26397_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram35_right.bind (run row26397Orientation.signs 3 0x529390429274))).map Grid.toRows)
private def box26397_2_gram43_run0 : Option (Grid 12) := box26397_2_gram43_run0Rows.map Grid.ofRows
private theorem box26397_2_gram43_run0_eq : (box26397_2_gram35_right.bind (run row26397Orientation.signs 3 0x529390429274)) = box26397_2_gram43_run0 := by decide +kernel

private theorem box26397_2_gram43_run : box26397_2_gram35_right.bind (run row26397Orientation.signs 3 0x529390429274) = box26397_2_gram43_run0 :=
  box26397_2_gram43_run0_eq

private def box26397_2_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram43_run0 0 0 4 7 (-86682027774671) false).map Grid.toRows)
private def box26397_2_gram43_left : Option (Grid 12) := box26397_2_gram43_leftRows.map Grid.ofRows
private theorem box26397_2_gram43_left_eq : splitChild? row26397Orientation.signs box26397_2_gram43_run0 0 0 4 7 (-86682027774671) false = box26397_2_gram43_left := by decide +kernel

private def box26397_2_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram43_run0 0 0 4 7 (-86682027774671) true).map Grid.toRows)
private def box26397_2_gram43_right : Option (Grid 12) := box26397_2_gram43_rightRows.map Grid.ofRows
private theorem box26397_2_gram43_right_eq : splitChild? row26397Orientation.signs box26397_2_gram43_run0 0 0 4 7 (-86682027774671) true = box26397_2_gram43_right := by decide +kernel

private def box26397_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram43_left.bind (run row26397Orientation.signs 6 0x914291322140213032959274))).map Grid.toRows)
private def box26397_2_gram44_run0 : Option (Grid 12) := box26397_2_gram44_run0Rows.map Grid.ofRows
private theorem box26397_2_gram44_run0_eq : (box26397_2_gram43_left.bind (run row26397Orientation.signs 6 0x914291322140213032959274)) = box26397_2_gram44_run0 := by decide +kernel

private theorem box26397_2_gram44_run : box26397_2_gram43_left.bind (run row26397Orientation.signs 6 0x914291322140213032959274) = box26397_2_gram44_run0 :=
  box26397_2_gram44_run0_eq

def box26397_2_gram44 : Tree 12 := .close 6 0x914291322140213032959274
private theorem box26397_2_gram44_checked : box26397_2_gram44.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram43_left = true :=
  Tree.checkToFrom_close_eq box26397_2_gram44_run (by decide +kernel)

private def box26397_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram43_right.bind (run row26397Orientation.signs 2 0x90727042))).map Grid.toRows)
private def box26397_2_gram45_run0 : Option (Grid 12) := box26397_2_gram45_run0Rows.map Grid.ofRows
private theorem box26397_2_gram45_run0_eq : (box26397_2_gram43_right.bind (run row26397Orientation.signs 2 0x90727042)) = box26397_2_gram45_run0 := by decide +kernel

private theorem box26397_2_gram45_run : box26397_2_gram43_right.bind (run row26397Orientation.signs 2 0x90727042) = box26397_2_gram45_run0 :=
  box26397_2_gram45_run0_eq

def box26397_2_gram45 : Tree 12 := .close 2 0x90727042
private theorem box26397_2_gram45_checked : box26397_2_gram45.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram43_right = true :=
  Tree.checkToFrom_close_eq box26397_2_gram45_run (by decide +kernel)

def box26397_2_gram43 : Tree 12 := .split 3 0x529390429274 4 7 (-86682027774671) box26397_2_gram44 box26397_2_gram45
private theorem box26397_2_gram43_checked : box26397_2_gram43.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram35_right = true :=
  Tree.checkToFrom_split_eq box26397_2_gram43_run box26397_2_gram43_left_eq box26397_2_gram43_right_eq box26397_2_gram44_checked box26397_2_gram45_checked

def box26397_2_gram35 : Tree 12 := .split 0 0x0 2 4 (-62303600997173) box26397_2_gram36 box26397_2_gram43
private theorem box26397_2_gram35_checked : box26397_2_gram35.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram34_left = true :=
  Tree.checkToFrom_split_eq box26397_2_gram35_run box26397_2_gram35_left_eq box26397_2_gram35_right_eq box26397_2_gram36_checked box26397_2_gram43_checked

private theorem box26397_2_gram46_run : box26397_2_gram34_right.bind (run row26397Orientation.signs 0 0x0) = box26397_2_gram34_right :=
  run_from_zero row26397Orientation.signs 0 box26397_2_gram34_right

private def box26397_2_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram34_right 0 0 2 4 (-62303600997173) false).map Grid.toRows)
private def box26397_2_gram46_left : Option (Grid 12) := box26397_2_gram46_leftRows.map Grid.ofRows
private theorem box26397_2_gram46_left_eq : splitChild? row26397Orientation.signs box26397_2_gram34_right 0 0 2 4 (-62303600997173) false = box26397_2_gram46_left := by decide +kernel

private def box26397_2_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram34_right 0 0 2 4 (-62303600997173) true).map Grid.toRows)
private def box26397_2_gram46_right : Option (Grid 12) := box26397_2_gram46_rightRows.map Grid.ofRows
private theorem box26397_2_gram46_right_eq : splitChild? row26397Orientation.signs box26397_2_gram34_right 0 0 2 4 (-62303600997173) true = box26397_2_gram46_right := by decide +kernel

private theorem box26397_2_gram47_run : box26397_2_gram46_left.bind (run row26397Orientation.signs 0 0x0) = box26397_2_gram46_left :=
  run_from_zero row26397Orientation.signs 0 box26397_2_gram46_left

private def box26397_2_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram46_left 0 0 4 7 (-39396362540815) false).map Grid.toRows)
private def box26397_2_gram47_left : Option (Grid 12) := box26397_2_gram47_leftRows.map Grid.ofRows
private theorem box26397_2_gram47_left_eq : splitChild? row26397Orientation.signs box26397_2_gram46_left 0 0 4 7 (-39396362540815) false = box26397_2_gram47_left := by decide +kernel

private def box26397_2_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_2_gram46_left 0 0 4 7 (-39396362540815) true).map Grid.toRows)
private def box26397_2_gram47_right : Option (Grid 12) := box26397_2_gram47_rightRows.map Grid.ofRows
private theorem box26397_2_gram47_right_eq : splitChild? row26397Orientation.signs box26397_2_gram46_left 0 0 4 7 (-39396362540815) true = box26397_2_gram47_right := by decide +kernel

private def box26397_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram47_left.bind (run row26397Orientation.signs 9 0x906296406094967492749074607476427042))).map Grid.toRows)
private def box26397_2_gram48_run0 : Option (Grid 12) := box26397_2_gram48_run0Rows.map Grid.ofRows
private theorem box26397_2_gram48_run0_eq : (box26397_2_gram47_left.bind (run row26397Orientation.signs 9 0x906296406094967492749074607476427042)) = box26397_2_gram48_run0 := by decide +kernel

private theorem box26397_2_gram48_run : box26397_2_gram47_left.bind (run row26397Orientation.signs 9 0x906296406094967492749074607476427042) = box26397_2_gram48_run0 :=
  box26397_2_gram48_run0_eq

def box26397_2_gram48 : Tree 12 := .close 9 0x906296406094967492749074607476427042
private theorem box26397_2_gram48_checked : box26397_2_gram48.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram47_left = true :=
  Tree.checkToFrom_close_eq box26397_2_gram48_run (by decide +kernel)

private def box26397_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram47_right.bind (run row26397Orientation.signs 7 0xba83ba53b340b074b47676427042))).map Grid.toRows)
private def box26397_2_gram49_run0 : Option (Grid 12) := box26397_2_gram49_run0Rows.map Grid.ofRows
private theorem box26397_2_gram49_run0_eq : (box26397_2_gram47_right.bind (run row26397Orientation.signs 7 0xba83ba53b340b074b47676427042)) = box26397_2_gram49_run0 := by decide +kernel

private theorem box26397_2_gram49_run : box26397_2_gram47_right.bind (run row26397Orientation.signs 7 0xba83ba53b340b074b47676427042) = box26397_2_gram49_run0 :=
  box26397_2_gram49_run0_eq

def box26397_2_gram49 : Tree 12 := .close 7 0xba83ba53b340b074b47676427042
private theorem box26397_2_gram49_checked : box26397_2_gram49.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram47_right = true :=
  Tree.checkToFrom_close_eq box26397_2_gram49_run (by decide +kernel)

def box26397_2_gram47 : Tree 12 := .split 0 0x0 4 7 (-39396362540815) box26397_2_gram48 box26397_2_gram49
private theorem box26397_2_gram47_checked : box26397_2_gram47.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram46_left = true :=
  Tree.checkToFrom_split_eq box26397_2_gram47_run box26397_2_gram47_left_eq box26397_2_gram47_right_eq box26397_2_gram48_checked box26397_2_gram49_checked

private def box26397_2_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_2_gram46_right.bind (run row26397Orientation.signs 9 0x324042303210217432707140713073207042))).map Grid.toRows)
private def box26397_2_gram50_run0 : Option (Grid 12) := box26397_2_gram50_run0Rows.map Grid.ofRows
private theorem box26397_2_gram50_run0_eq : (box26397_2_gram46_right.bind (run row26397Orientation.signs 9 0x324042303210217432707140713073207042)) = box26397_2_gram50_run0 := by decide +kernel

private theorem box26397_2_gram50_run : box26397_2_gram46_right.bind (run row26397Orientation.signs 9 0x324042303210217432707140713073207042) = box26397_2_gram50_run0 :=
  box26397_2_gram50_run0_eq

def box26397_2_gram50 : Tree 12 := .close 9 0x324042303210217432707140713073207042
private theorem box26397_2_gram50_checked : box26397_2_gram50.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram46_right = true :=
  Tree.checkToFrom_close_eq box26397_2_gram50_run (by decide +kernel)

def box26397_2_gram46 : Tree 12 := .split 0 0x0 2 4 (-62303600997173) box26397_2_gram47 box26397_2_gram50
private theorem box26397_2_gram46_checked : box26397_2_gram46.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram34_right = true :=
  Tree.checkToFrom_split_eq box26397_2_gram46_run box26397_2_gram46_left_eq box26397_2_gram46_right_eq box26397_2_gram47_checked box26397_2_gram50_checked

def box26397_2_gram34 : Tree 12 := .split 0 0x0 4 7 (-63039195157743) box26397_2_gram35 box26397_2_gram46
private theorem box26397_2_gram34_checked : box26397_2_gram34.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box26397_2_gram34_run box26397_2_gram34_left_eq box26397_2_gram34_right_eq box26397_2_gram35_checked box26397_2_gram46_checked

def box26397_2_gram18 : Tree 12 := .split 0 0x0 2 4 (-108853672070459) box26397_2_gram19 box26397_2_gram34
private theorem box26397_2_gram18_checked : box26397_2_gram18.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box26397_2_gram18_run box26397_2_gram18_left_eq box26397_2_gram18_right_eq box26397_2_gram19_checked box26397_2_gram34_checked

def box26397_2_gram0 : Tree 12 := .split 5 0x3210216095a390435261 4 7 (-110324860391599) box26397_2_gram1 box26397_2_gram18
private theorem box26397_2_gram0_checked : box26397_2_gram0.checkToFrom row26397Orientation.signs (fun _ => false) box26397_2_start = true :=
  Tree.checkToFrom_split_eq box26397_2_gram0_run box26397_2_gram0_left_eq box26397_2_gram0_right_eq box26397_2_gram1_checked box26397_2_gram18_checked

def box26397_2 : CoherenceTree 12 := .box box26397_2_gram0

theorem box26397_2_checked : box26397_2.withAngles row26397Pattern row26397Orientation.signs row26397Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26397Pattern) (s := row26397Orientation.signs) (cuts := row26397Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box26397_2_gram0)
    box26397_2_start_eq box26397_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
