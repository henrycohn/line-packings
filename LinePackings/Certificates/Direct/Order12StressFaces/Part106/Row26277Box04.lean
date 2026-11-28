module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26277 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26277_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26277Pattern row26277Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box26277_4_start : Option (Grid 12) := box26277_4_startRows.map Grid.ofRows
private theorem box26277_4_start_eq : (some (angleStart row26277Pattern row26277Cuts (205265626766245, 205635062673177))) = box26277_4_start := by decide +kernel

private def box26277_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_start.bind (run row26277Orientation.signs 5 0x54737153853150212150))).map Grid.toRows)
private def box26277_4_gram0_run0 : Option (Grid 12) := box26277_4_gram0_run0Rows.map Grid.ofRows
private theorem box26277_4_gram0_run0_eq : (box26277_4_start.bind (run row26277Orientation.signs 5 0x54737153853150212150)) = box26277_4_gram0_run0 := by decide +kernel

private theorem box26277_4_gram0_run : box26277_4_start.bind (run row26277Orientation.signs 5 0x54737153853150212150) = box26277_4_gram0_run0 :=
  box26277_4_gram0_run0_eq

private def box26277_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram0_run0 0 0 0 11 (66127997691749) false).map Grid.toRows)
private def box26277_4_gram0_left : Option (Grid 12) := box26277_4_gram0_leftRows.map Grid.ofRows
private theorem box26277_4_gram0_left_eq : splitChild? row26277Orientation.signs box26277_4_gram0_run0 0 0 0 11 (66127997691749) false = box26277_4_gram0_left := by decide +kernel

private def box26277_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram0_run0 0 0 0 11 (66127997691749) true).map Grid.toRows)
private def box26277_4_gram0_right : Option (Grid 12) := box26277_4_gram0_rightRows.map Grid.ofRows
private theorem box26277_4_gram0_right_eq : splitChild? row26277Orientation.signs box26277_4_gram0_run0 0 0 0 11 (66127997691749) true = box26277_4_gram0_right := by decide +kernel

private def box26277_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram0_left.bind (run row26277Orientation.signs 9 0xb175b540b043b375b540b340b043714070b4))).map Grid.toRows)
private def box26277_4_gram1_run0 : Option (Grid 12) := box26277_4_gram1_run0Rows.map Grid.ofRows
private theorem box26277_4_gram1_run0_eq : (box26277_4_gram0_left.bind (run row26277Orientation.signs 9 0xb175b540b043b375b540b340b043714070b4)) = box26277_4_gram1_run0 := by decide +kernel

private theorem box26277_4_gram1_run : box26277_4_gram0_left.bind (run row26277Orientation.signs 9 0xb175b540b043b375b540b340b043714070b4) = box26277_4_gram1_run0 :=
  box26277_4_gram1_run0_eq

private def box26277_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram1_run0 0 0 0 11 (5382545180525) false).map Grid.toRows)
private def box26277_4_gram1_left : Option (Grid 12) := box26277_4_gram1_leftRows.map Grid.ofRows
private theorem box26277_4_gram1_left_eq : splitChild? row26277Orientation.signs box26277_4_gram1_run0 0 0 0 11 (5382545180525) false = box26277_4_gram1_left := by decide +kernel

private def box26277_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram1_run0 0 0 0 11 (5382545180525) true).map Grid.toRows)
private def box26277_4_gram1_right : Option (Grid 12) := box26277_4_gram1_rightRows.map Grid.ofRows
private theorem box26277_4_gram1_right_eq : splitChild? row26277Orientation.signs box26277_4_gram1_run0 0 0 0 11 (5382545180525) true = box26277_4_gram1_right := by decide +kernel

private def box26277_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram1_left.bind (run row26277Orientation.signs 8 0xb054504354b1b04154b0b470b140b120))).map Grid.toRows)
private def box26277_4_gram2_run0 : Option (Grid 12) := box26277_4_gram2_run0Rows.map Grid.ofRows
private theorem box26277_4_gram2_run0_eq : (box26277_4_gram1_left.bind (run row26277Orientation.signs 8 0xb054504354b1b04154b0b470b140b120)) = box26277_4_gram2_run0 := by decide +kernel

private theorem box26277_4_gram2_run : box26277_4_gram1_left.bind (run row26277Orientation.signs 8 0xb054504354b1b04154b0b470b140b120) = box26277_4_gram2_run0 :=
  box26277_4_gram2_run0_eq

def box26277_4_gram2 : Tree 12 := .close 8 0xb054504354b1b04154b0b470b140b120
private theorem box26277_4_gram2_checked : box26277_4_gram2.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box26277_4_gram2_run (by decide +kernel)

private def box26277_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram1_right.bind (run row26277Orientation.signs 32 0xb410b17571b4b541b0415470b1407140b41050b7b17571b470b4b541b0415470b1407140b41050b7b17571b470b4b541b041b1407140b410b17571b470b4b541b0415470b140714050b7b17571b470b4b541b041b1407140b17570b4b541b041b17571b4b541b140b130))).map Grid.toRows)
private def box26277_4_gram3_run0 : Option (Grid 12) := box26277_4_gram3_run0Rows.map Grid.ofRows
private theorem box26277_4_gram3_run0_eq : (box26277_4_gram1_right.bind (run row26277Orientation.signs 32 0xb410b17571b4b541b0415470b1407140b41050b7b17571b470b4b541b0415470b1407140b41050b7b17571b470b4b541b041b1407140b410b17571b470b4b541b0415470b140714050b7b17571b470b4b541b041b1407140b17570b4b541b041b17571b4b541b140b130)) = box26277_4_gram3_run0 := by decide +kernel

private def box26277_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram3_run0.bind (run row26277Orientation.signs 21 0xb410b17571b4b541b0415470b1407140b41050b7b17571b470b4b541b0415470b1407140b41050b7b175))).map Grid.toRows)
private def box26277_4_gram3_run32 : Option (Grid 12) := box26277_4_gram3_run32Rows.map Grid.ofRows
private theorem box26277_4_gram3_run32_eq : (box26277_4_gram3_run0.bind (run row26277Orientation.signs 21 0xb410b17571b4b541b0415470b1407140b41050b7b17571b470b4b541b0415470b1407140b41050b7b175)) = box26277_4_gram3_run32 := by decide +kernel

private theorem box26277_4_gram3_run : box26277_4_gram1_right.bind (run row26277Orientation.signs 53 0xb410b17571b4b541b0415470b1407140b41050b7b17571b470b4b541b0415470b1407140b41050b7b17571b470b4b541b041b1407140b410b17571b470b4b541b0415470b140714050b7b17571b470b4b541b041b1407140b17570b4b541b041b17571b4b541b140b130) = box26277_4_gram3_run32 :=
  run_from_eq row26277Orientation.signs 32 21 0xb410b17571b4b541b0415470b1407140b41050b7b17571b470b4b541b0415470b1407140b41050b7b17571b470b4b541b041b1407140b410b17571b470b4b541b0415470b140714050b7b17571b470b4b541b041b1407140b17570b4b541b041b17571b4b541b140b130 box26277_4_gram3_run0_eq (box26277_4_gram3_run32_eq)

def box26277_4_gram3 : Tree 12 := .close 53 0xb410b17571b4b541b0415470b1407140b41050b7b17571b470b4b541b0415470b1407140b41050b7b17571b470b4b541b041b1407140b410b17571b470b4b541b0415470b140714050b7b17571b470b4b541b041b1407140b17570b4b541b041b17571b4b541b140b130
private theorem box26277_4_gram3_checked : box26277_4_gram3.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box26277_4_gram3_run (by decide +kernel)

def box26277_4_gram1 : Tree 12 := .split 9 0xb175b540b043b375b540b340b043714070b4 0 11 (5382545180525) box26277_4_gram2 box26277_4_gram3
private theorem box26277_4_gram1_checked : box26277_4_gram1.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box26277_4_gram1_run box26277_4_gram1_left_eq box26277_4_gram1_right_eq box26277_4_gram2_checked box26277_4_gram3_checked

private theorem box26277_4_gram4_run : box26277_4_gram0_right.bind (run row26277Orientation.signs 0 0x0) = box26277_4_gram0_right :=
  run_from_zero row26277Orientation.signs 0 box26277_4_gram0_right

private def box26277_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram0_right 0 0 0 11 (135881530182463) false).map Grid.toRows)
private def box26277_4_gram4_left : Option (Grid 12) := box26277_4_gram4_leftRows.map Grid.ofRows
private theorem box26277_4_gram4_left_eq : splitChild? row26277Orientation.signs box26277_4_gram0_right 0 0 0 11 (135881530182463) false = box26277_4_gram4_left := by decide +kernel

private def box26277_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram0_right 0 0 0 11 (135881530182463) true).map Grid.toRows)
private def box26277_4_gram4_right : Option (Grid 12) := box26277_4_gram4_rightRows.map Grid.ofRows
private theorem box26277_4_gram4_right_eq : splitChild? row26277Orientation.signs box26277_4_gram0_right 0 0 0 11 (135881530182463) true = box26277_4_gram4_right := by decide +kernel

private def box26277_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram4_left.bind (run row26277Orientation.signs 2 0xb130b340))).map Grid.toRows)
private def box26277_4_gram5_run0 : Option (Grid 12) := box26277_4_gram5_run0Rows.map Grid.ofRows
private theorem box26277_4_gram5_run0_eq : (box26277_4_gram4_left.bind (run row26277Orientation.signs 2 0xb130b340)) = box26277_4_gram5_run0 := by decide +kernel

private theorem box26277_4_gram5_run : box26277_4_gram4_left.bind (run row26277Orientation.signs 2 0xb130b340) = box26277_4_gram5_run0 :=
  box26277_4_gram5_run0_eq

private def box26277_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram5_run0 0 0 0 7 (78329575373334) false).map Grid.toRows)
private def box26277_4_gram5_left : Option (Grid 12) := box26277_4_gram5_leftRows.map Grid.ofRows
private theorem box26277_4_gram5_left_eq : splitChild? row26277Orientation.signs box26277_4_gram5_run0 0 0 0 7 (78329575373334) false = box26277_4_gram5_left := by decide +kernel

private def box26277_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram5_run0 0 0 0 7 (78329575373334) true).map Grid.toRows)
private def box26277_4_gram5_right : Option (Grid 12) := box26277_4_gram5_rightRows.map Grid.ofRows
private theorem box26277_4_gram5_right_eq : splitChild? row26277Orientation.signs box26277_4_gram5_run0 0 0 0 7 (78329575373334) true = box26277_4_gram5_right := by decide +kernel

private def box26277_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram5_left.bind (run row26277Orientation.signs 2 0x71407130))).map Grid.toRows)
private def box26277_4_gram6_run0 : Option (Grid 12) := box26277_4_gram6_run0Rows.map Grid.ofRows
private theorem box26277_4_gram6_run0_eq : (box26277_4_gram5_left.bind (run row26277Orientation.signs 2 0x71407130)) = box26277_4_gram6_run0 := by decide +kernel

private theorem box26277_4_gram6_run : box26277_4_gram5_left.bind (run row26277Orientation.signs 2 0x71407130) = box26277_4_gram6_run0 :=
  box26277_4_gram6_run0_eq

private def box26277_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram6_run0 0 0 0 11 (101004763937106) false).map Grid.toRows)
private def box26277_4_gram6_left : Option (Grid 12) := box26277_4_gram6_leftRows.map Grid.ofRows
private theorem box26277_4_gram6_left_eq : splitChild? row26277Orientation.signs box26277_4_gram6_run0 0 0 0 11 (101004763937106) false = box26277_4_gram6_left := by decide +kernel

private def box26277_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram6_run0 0 0 0 11 (101004763937106) true).map Grid.toRows)
private def box26277_4_gram6_right : Option (Grid 12) := box26277_4_gram6_rightRows.map Grid.ofRows
private theorem box26277_4_gram6_right_eq : splitChild? row26277Orientation.signs box26277_4_gram6_run0 0 0 0 11 (101004763937106) true = box26277_4_gram6_right := by decide +kernel

private def box26277_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram6_left.bind (run row26277Orientation.signs 19 0x85b7804354b187b084b0b175804384b0b540541050b78043b54184b0b17580b3b540b340b140))).map Grid.toRows)
private def box26277_4_gram7_run0 : Option (Grid 12) := box26277_4_gram7_run0Rows.map Grid.ofRows
private theorem box26277_4_gram7_run0_eq : (box26277_4_gram6_left.bind (run row26277Orientation.signs 19 0x85b7804354b187b084b0b175804384b0b540541050b78043b54184b0b17580b3b540b340b140)) = box26277_4_gram7_run0 := by decide +kernel

private theorem box26277_4_gram7_run : box26277_4_gram6_left.bind (run row26277Orientation.signs 19 0x85b7804354b187b084b0b175804384b0b540541050b78043b54184b0b17580b3b540b340b140) = box26277_4_gram7_run0 :=
  box26277_4_gram7_run0_eq

private def box26277_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram7_run0 0 0 0 7 (48117257650622) false).map Grid.toRows)
private def box26277_4_gram7_left : Option (Grid 12) := box26277_4_gram7_leftRows.map Grid.ofRows
private theorem box26277_4_gram7_left_eq : splitChild? row26277Orientation.signs box26277_4_gram7_run0 0 0 0 7 (48117257650622) false = box26277_4_gram7_left := by decide +kernel

private def box26277_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram7_run0 0 0 0 7 (48117257650622) true).map Grid.toRows)
private def box26277_4_gram7_right : Option (Grid 12) := box26277_4_gram7_rightRows.map Grid.ofRows
private theorem box26277_4_gram7_right_eq : splitChild? row26277Orientation.signs box26277_4_gram7_run0 0 0 0 7 (48117257650622) true = box26277_4_gram7_right := by decide +kernel

private def box26277_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram7_left.bind (run row26277Orientation.signs 7 0x108380b78175857387b073407140))).map Grid.toRows)
private def box26277_4_gram8_run0 : Option (Grid 12) := box26277_4_gram8_run0Rows.map Grid.ofRows
private theorem box26277_4_gram8_run0_eq : (box26277_4_gram7_left.bind (run row26277Orientation.signs 7 0x108380b78175857387b073407140)) = box26277_4_gram8_run0 := by decide +kernel

private theorem box26277_4_gram8_run : box26277_4_gram7_left.bind (run row26277Orientation.signs 7 0x108380b78175857387b073407140) = box26277_4_gram8_run0 :=
  box26277_4_gram8_run0_eq

def box26277_4_gram8 : Tree 12 := .close 7 0x108380b78175857387b073407140
private theorem box26277_4_gram8_checked : box26277_4_gram8.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box26277_4_gram8_run (by decide +kernel)

private def box26277_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram7_right.bind (run row26277Orientation.signs 13 0x503153b885b750b7b387b3758573b5415341504187b054707340))).map Grid.toRows)
private def box26277_4_gram9_run0 : Option (Grid 12) := box26277_4_gram9_run0Rows.map Grid.ofRows
private theorem box26277_4_gram9_run0_eq : (box26277_4_gram7_right.bind (run row26277Orientation.signs 13 0x503153b885b750b7b387b3758573b5415341504187b054707340)) = box26277_4_gram9_run0 := by decide +kernel

private theorem box26277_4_gram9_run : box26277_4_gram7_right.bind (run row26277Orientation.signs 13 0x503153b885b750b7b387b3758573b5415341504187b054707340) = box26277_4_gram9_run0 :=
  box26277_4_gram9_run0_eq

def box26277_4_gram9 : Tree 12 := .close 13 0x503153b885b750b7b387b3758573b5415341504187b054707340
private theorem box26277_4_gram9_checked : box26277_4_gram9.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box26277_4_gram9_run (by decide +kernel)

def box26277_4_gram7 : Tree 12 := .split 19 0x85b7804354b187b084b0b175804384b0b540541050b78043b54184b0b17580b3b540b340b140 0 7 (48117257650622) box26277_4_gram8 box26277_4_gram9
private theorem box26277_4_gram7_checked : box26277_4_gram7.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box26277_4_gram7_run box26277_4_gram7_left_eq box26277_4_gram7_right_eq box26277_4_gram8_checked box26277_4_gram9_checked

private def box26277_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram6_right.bind (run row26277Orientation.signs 25 0x804384b070b880b7804387b084b070b880b7804387b084b080b7804387b084b080b7804387b084b080b780b387b0b340b140))).map Grid.toRows)
private def box26277_4_gram10_run0 : Option (Grid 12) := box26277_4_gram10_run0Rows.map Grid.ofRows
private theorem box26277_4_gram10_run0_eq : (box26277_4_gram6_right.bind (run row26277Orientation.signs 25 0x804384b070b880b7804387b084b070b880b7804387b084b080b7804387b084b080b7804387b084b080b780b387b0b340b140)) = box26277_4_gram10_run0 := by decide +kernel

private theorem box26277_4_gram10_run : box26277_4_gram6_right.bind (run row26277Orientation.signs 25 0x804384b070b880b7804387b084b070b880b7804387b084b080b7804387b084b080b7804387b084b080b780b387b0b340b140) = box26277_4_gram10_run0 :=
  box26277_4_gram10_run0_eq

private def box26277_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram10_run0 0 0 0 7 (49894208369021) false).map Grid.toRows)
private def box26277_4_gram10_left : Option (Grid 12) := box26277_4_gram10_leftRows.map Grid.ofRows
private theorem box26277_4_gram10_left_eq : splitChild? row26277Orientation.signs box26277_4_gram10_run0 0 0 0 7 (49894208369021) false = box26277_4_gram10_left := by decide +kernel

private def box26277_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram10_run0 0 0 0 7 (49894208369021) true).map Grid.toRows)
private def box26277_4_gram10_right : Option (Grid 12) := box26277_4_gram10_rightRows.map Grid.ofRows
private theorem box26277_4_gram10_right_eq : splitChild? row26277Orientation.signs box26277_4_gram10_run0 0 0 0 7 (49894208369021) true = box26277_4_gram10_right := by decide +kernel

private def box26277_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram10_left.bind (run row26277Orientation.signs 9 0x87b08740843070b880b7804387b084b0b470))).map Grid.toRows)
private def box26277_4_gram11_run0 : Option (Grid 12) := box26277_4_gram11_run0Rows.map Grid.ofRows
private theorem box26277_4_gram11_run0_eq : (box26277_4_gram10_left.bind (run row26277Orientation.signs 9 0x87b08740843070b880b7804387b084b0b470)) = box26277_4_gram11_run0 := by decide +kernel

private theorem box26277_4_gram11_run : box26277_4_gram10_left.bind (run row26277Orientation.signs 9 0x87b08740843070b880b7804387b084b0b470) = box26277_4_gram11_run0 :=
  box26277_4_gram11_run0_eq

def box26277_4_gram11 : Tree 12 := .close 9 0x87b08740843070b880b7804387b084b0b470
private theorem box26277_4_gram11_checked : box26277_4_gram11.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box26277_4_gram11_run (by decide +kernel)

private def box26277_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram10_right.bind (run row26277Orientation.signs 32 0x803180b7817581438751b04184318430b13085b780b7b387b1758175b573857381438043b541b341534187b084b0843085b780b7b387b17580435471b54187b084b0b470547073407140))).map Grid.toRows)
private def box26277_4_gram12_run0 : Option (Grid 12) := box26277_4_gram12_run0Rows.map Grid.ofRows
private theorem box26277_4_gram12_run0_eq : (box26277_4_gram10_right.bind (run row26277Orientation.signs 32 0x803180b7817581438751b04184318430b13085b780b7b387b1758175b573857381438043b541b341534187b084b0843085b780b7b387b17580435471b54187b084b0b470547073407140)) = box26277_4_gram12_run0 := by decide +kernel

private def box26277_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram12_run0.bind (run row26277Orientation.signs 5 0x803180b7817581438751))).map Grid.toRows)
private def box26277_4_gram12_run32 : Option (Grid 12) := box26277_4_gram12_run32Rows.map Grid.ofRows
private theorem box26277_4_gram12_run32_eq : (box26277_4_gram12_run0.bind (run row26277Orientation.signs 5 0x803180b7817581438751)) = box26277_4_gram12_run32 := by decide +kernel

private theorem box26277_4_gram12_run : box26277_4_gram10_right.bind (run row26277Orientation.signs 37 0x803180b7817581438751b04184318430b13085b780b7b387b1758175b573857381438043b541b341534187b084b0843085b780b7b387b17580435471b54187b084b0b470547073407140) = box26277_4_gram12_run32 :=
  run_from_eq row26277Orientation.signs 32 5 0x803180b7817581438751b04184318430b13085b780b7b387b1758175b573857381438043b541b341534187b084b0843085b780b7b387b17580435471b54187b084b0b470547073407140 box26277_4_gram12_run0_eq (box26277_4_gram12_run32_eq)

def box26277_4_gram12 : Tree 12 := .close 37 0x803180b7817581438751b04184318430b13085b780b7b387b1758175b573857381438043b541b341534187b084b0843085b780b7b387b17580435471b54187b084b0b470547073407140
private theorem box26277_4_gram12_checked : box26277_4_gram12.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box26277_4_gram12_run (by decide +kernel)

def box26277_4_gram10 : Tree 12 := .split 25 0x804384b070b880b7804387b084b070b880b7804387b084b080b7804387b084b080b7804387b084b080b780b387b0b340b140 0 7 (49894208369021) box26277_4_gram11 box26277_4_gram12
private theorem box26277_4_gram10_checked : box26277_4_gram10.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box26277_4_gram10_run box26277_4_gram10_left_eq box26277_4_gram10_right_eq box26277_4_gram11_checked box26277_4_gram12_checked

def box26277_4_gram6 : Tree 12 := .split 2 0x71407130 0 11 (101004763937106) box26277_4_gram7 box26277_4_gram10
private theorem box26277_4_gram6_checked : box26277_4_gram6.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box26277_4_gram6_run box26277_4_gram6_left_eq box26277_4_gram6_right_eq box26277_4_gram7_checked box26277_4_gram10_checked

private def box26277_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram5_right.bind (run row26277Orientation.signs 5 0x71407032504154703270))).map Grid.toRows)
private def box26277_4_gram13_run0 : Option (Grid 12) := box26277_4_gram13_run0Rows.map Grid.ofRows
private theorem box26277_4_gram13_run0_eq : (box26277_4_gram5_right.bind (run row26277Orientation.signs 5 0x71407032504154703270)) = box26277_4_gram13_run0 := by decide +kernel

private theorem box26277_4_gram13_run : box26277_4_gram5_right.bind (run row26277Orientation.signs 5 0x71407032504154703270) = box26277_4_gram13_run0 :=
  box26277_4_gram13_run0_eq

private def box26277_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram13_run0 0 0 0 11 (101004763937106) false).map Grid.toRows)
private def box26277_4_gram13_left : Option (Grid 12) := box26277_4_gram13_leftRows.map Grid.ofRows
private theorem box26277_4_gram13_left_eq : splitChild? row26277Orientation.signs box26277_4_gram13_run0 0 0 0 11 (101004763937106) false = box26277_4_gram13_left := by decide +kernel

private def box26277_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram13_run0 0 0 0 11 (101004763937106) true).map Grid.toRows)
private def box26277_4_gram13_right : Option (Grid 12) := box26277_4_gram13_rightRows.map Grid.ofRows
private theorem box26277_4_gram13_right_eq : splitChild? row26277Orientation.signs box26277_4_gram13_run0 0 0 0 11 (101004763937106) true = box26277_4_gram13_right := by decide +kernel

private def box26277_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram13_left.bind (run row26277Orientation.signs 10 0x71b5b17571b4b541b140b410b17571b4b541b140))).map Grid.toRows)
private def box26277_4_gram14_run0 : Option (Grid 12) := box26277_4_gram14_run0Rows.map Grid.ofRows
private theorem box26277_4_gram14_run0_eq : (box26277_4_gram13_left.bind (run row26277Orientation.signs 10 0x71b5b17571b4b541b140b410b17571b4b541b140)) = box26277_4_gram14_run0 := by decide +kernel

private theorem box26277_4_gram14_run : box26277_4_gram13_left.bind (run row26277Orientation.signs 10 0x71b5b17571b4b541b140b410b17571b4b541b140) = box26277_4_gram14_run0 :=
  box26277_4_gram14_run0_eq

def box26277_4_gram14 : Tree 12 := .close 10 0x71b5b17571b4b541b140b410b17571b4b541b140
private theorem box26277_4_gram14_checked : box26277_4_gram14.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box26277_4_gram14_run (by decide +kernel)

private def box26277_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram13_right.bind (run row26277Orientation.signs 10 0x8043b54184b08073804384b080b3b273b340b140))).map Grid.toRows)
private def box26277_4_gram15_run0 : Option (Grid 12) := box26277_4_gram15_run0Rows.map Grid.ofRows
private theorem box26277_4_gram15_run0_eq : (box26277_4_gram13_right.bind (run row26277Orientation.signs 10 0x8043b54184b08073804384b080b3b273b340b140)) = box26277_4_gram15_run0 := by decide +kernel

private theorem box26277_4_gram15_run : box26277_4_gram13_right.bind (run row26277Orientation.signs 10 0x8043b54184b08073804384b080b3b273b340b140) = box26277_4_gram15_run0 :=
  box26277_4_gram15_run0_eq

private def box26277_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram15_run0 0 0 0 7 (106977794161467) false).map Grid.toRows)
private def box26277_4_gram15_left : Option (Grid 12) := box26277_4_gram15_leftRows.map Grid.ofRows
private theorem box26277_4_gram15_left_eq : splitChild? row26277Orientation.signs box26277_4_gram15_run0 0 0 0 7 (106977794161467) false = box26277_4_gram15_left := by decide +kernel

private def box26277_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram15_run0 0 0 0 7 (106977794161467) true).map Grid.toRows)
private def box26277_4_gram15_right : Option (Grid 12) := box26277_4_gram15_rightRows.map Grid.ofRows
private theorem box26277_4_gram15_right_eq : splitChild? row26277Orientation.signs box26277_4_gram15_run0 0 0 0 7 (106977794161467) true = box26277_4_gram15_right := by decide +kernel

private def box26277_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram15_left.bind (run row26277Orientation.signs 32 0x875385b998b79785987385739753875398715341541093b898b785b793b750b7b387918797b5b5738573817387b1b3415341b04150415470541050b7b387b175817387b073407140))).map Grid.toRows)
private def box26277_4_gram16_run0 : Option (Grid 12) := box26277_4_gram16_run0Rows.map Grid.ofRows
private theorem box26277_4_gram16_run0_eq : (box26277_4_gram15_left.bind (run row26277Orientation.signs 32 0x875385b998b79785987385739753875398715341541093b898b785b793b750b7b387918797b5b5738573817387b1b3415341b04150415470541050b7b387b175817387b073407140)) = box26277_4_gram16_run0 := by decide +kernel

private def box26277_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram16_run0.bind (run row26277Orientation.signs 4 0x875385b998b79785))).map Grid.toRows)
private def box26277_4_gram16_run32 : Option (Grid 12) := box26277_4_gram16_run32Rows.map Grid.ofRows
private theorem box26277_4_gram16_run32_eq : (box26277_4_gram16_run0.bind (run row26277Orientation.signs 4 0x875385b998b79785)) = box26277_4_gram16_run32 := by decide +kernel

private theorem box26277_4_gram16_run : box26277_4_gram15_left.bind (run row26277Orientation.signs 36 0x875385b998b79785987385739753875398715341541093b898b785b793b750b7b387918797b5b5738573817387b1b3415341b04150415470541050b7b387b175817387b073407140) = box26277_4_gram16_run32 :=
  run_from_eq row26277Orientation.signs 32 4 0x875385b998b79785987385739753875398715341541093b898b785b793b750b7b387918797b5b5738573817387b1b3415341b04150415470541050b7b387b175817387b073407140 box26277_4_gram16_run0_eq (box26277_4_gram16_run32_eq)

def box26277_4_gram16 : Tree 12 := .close 36 0x875385b998b79785987385739753875398715341541093b898b785b793b750b7b387918797b5b5738573817387b1b3415341b04150415470541050b7b387b175817387b073407140
private theorem box26277_4_gram16_checked : box26277_4_gram16.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box26277_4_gram16_run (by decide +kernel)

private def box26277_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram15_right.bind (run row26277Orientation.signs 32 0xb08680b460b4b064804386b1b6818460b640b1758643814380436072b68184b076406340b140714061408430861063108073715360727032534132b0b4705470b370b27076407320))).map Grid.toRows)
private def box26277_4_gram17_run0 : Option (Grid 12) := box26277_4_gram17_run0Rows.map Grid.ofRows
private theorem box26277_4_gram17_run0_eq : (box26277_4_gram15_right.bind (run row26277Orientation.signs 32 0xb08680b460b4b064804386b1b6818460b640b1758643814380436072b68184b076406340b140714061408430861063108073715360727032534132b0b4705470b370b27076407320)) = box26277_4_gram17_run0 := by decide +kernel

private def box26277_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram17_run0.bind (run row26277Orientation.signs 4 0xb08680b460b4b064))).map Grid.toRows)
private def box26277_4_gram17_run32 : Option (Grid 12) := box26277_4_gram17_run32Rows.map Grid.ofRows
private theorem box26277_4_gram17_run32_eq : (box26277_4_gram17_run0.bind (run row26277Orientation.signs 4 0xb08680b460b4b064)) = box26277_4_gram17_run32 := by decide +kernel

private theorem box26277_4_gram17_run : box26277_4_gram15_right.bind (run row26277Orientation.signs 36 0xb08680b460b4b064804386b1b6818460b640b1758643814380436072b68184b076406340b140714061408430861063108073715360727032534132b0b4705470b370b27076407320) = box26277_4_gram17_run32 :=
  run_from_eq row26277Orientation.signs 32 4 0xb08680b460b4b064804386b1b6818460b640b1758643814380436072b68184b076406340b140714061408430861063108073715360727032534132b0b4705470b370b27076407320 box26277_4_gram17_run0_eq (box26277_4_gram17_run32_eq)

def box26277_4_gram17 : Tree 12 := .close 36 0xb08680b460b4b064804386b1b6818460b640b1758643814380436072b68184b076406340b140714061408430861063108073715360727032534132b0b4705470b370b27076407320
private theorem box26277_4_gram17_checked : box26277_4_gram17.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box26277_4_gram17_run (by decide +kernel)

def box26277_4_gram15 : Tree 12 := .split 10 0x8043b54184b08073804384b080b3b273b340b140 0 7 (106977794161467) box26277_4_gram16 box26277_4_gram17
private theorem box26277_4_gram15_checked : box26277_4_gram15.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box26277_4_gram15_run box26277_4_gram15_left_eq box26277_4_gram15_right_eq box26277_4_gram16_checked box26277_4_gram17_checked

def box26277_4_gram13 : Tree 12 := .split 5 0x71407032504154703270 0 11 (101004763937106) box26277_4_gram14 box26277_4_gram15
private theorem box26277_4_gram13_checked : box26277_4_gram13.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box26277_4_gram13_run box26277_4_gram13_left_eq box26277_4_gram13_right_eq box26277_4_gram14_checked box26277_4_gram15_checked

def box26277_4_gram5 : Tree 12 := .split 2 0xb130b340 0 7 (78329575373334) box26277_4_gram6 box26277_4_gram13
private theorem box26277_4_gram5_checked : box26277_4_gram5.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box26277_4_gram5_run box26277_4_gram5_left_eq box26277_4_gram5_right_eq box26277_4_gram6_checked box26277_4_gram13_checked

private theorem box26277_4_gram18_run : box26277_4_gram4_right.bind (run row26277Orientation.signs 0 0x0) = box26277_4_gram4_right :=
  run_from_zero row26277Orientation.signs 0 box26277_4_gram4_right

private def box26277_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram4_right 0 0 0 7 (78329575373334) false).map Grid.toRows)
private def box26277_4_gram18_left : Option (Grid 12) := box26277_4_gram18_leftRows.map Grid.ofRows
private theorem box26277_4_gram18_left_eq : splitChild? row26277Orientation.signs box26277_4_gram4_right 0 0 0 7 (78329575373334) false = box26277_4_gram18_left := by decide +kernel

private def box26277_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram4_right 0 0 0 7 (78329575373334) true).map Grid.toRows)
private def box26277_4_gram18_right : Option (Grid 12) := box26277_4_gram18_rightRows.map Grid.ofRows
private theorem box26277_4_gram18_right_eq : splitChild? row26277Orientation.signs box26277_4_gram4_right 0 0 0 7 (78329575373334) true = box26277_4_gram18_right := by decide +kernel

private theorem box26277_4_gram19_run : box26277_4_gram18_left.bind (run row26277Orientation.signs 0 0x0) = box26277_4_gram18_left :=
  run_from_zero row26277Orientation.signs 0 box26277_4_gram18_left

private def box26277_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram18_left 0 0 0 11 (170758296427820) false).map Grid.toRows)
private def box26277_4_gram19_left : Option (Grid 12) := box26277_4_gram19_leftRows.map Grid.ofRows
private theorem box26277_4_gram19_left_eq : splitChild? row26277Orientation.signs box26277_4_gram18_left 0 0 0 11 (170758296427820) false = box26277_4_gram19_left := by decide +kernel

private def box26277_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram18_left 0 0 0 11 (170758296427820) true).map Grid.toRows)
private def box26277_4_gram19_right : Option (Grid 12) := box26277_4_gram19_rightRows.map Grid.ofRows
private theorem box26277_4_gram19_right_eq : splitChild? row26277Orientation.signs box26277_4_gram18_left 0 0 0 11 (170758296427820) true = box26277_4_gram19_right := by decide +kernel

private def box26277_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram19_left.bind (run row26277Orientation.signs 10 0x80b7847387b073b880b780b3b340b370b140b130))).map Grid.toRows)
private def box26277_4_gram20_run0 : Option (Grid 12) := box26277_4_gram20_run0Rows.map Grid.ofRows
private theorem box26277_4_gram20_run0_eq : (box26277_4_gram19_left.bind (run row26277Orientation.signs 10 0x80b7847387b073b880b780b3b340b370b140b130)) = box26277_4_gram20_run0 := by decide +kernel

private theorem box26277_4_gram20_run : box26277_4_gram19_left.bind (run row26277Orientation.signs 10 0x80b7847387b073b880b780b3b340b370b140b130) = box26277_4_gram20_run0 :=
  box26277_4_gram20_run0_eq

private def box26277_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram20_run0 0 0 0 7 (48117257650622) false).map Grid.toRows)
private def box26277_4_gram20_left : Option (Grid 12) := box26277_4_gram20_leftRows.map Grid.ofRows
private theorem box26277_4_gram20_left_eq : splitChild? row26277Orientation.signs box26277_4_gram20_run0 0 0 0 7 (48117257650622) false = box26277_4_gram20_left := by decide +kernel

private def box26277_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram20_run0 0 0 0 7 (48117257650622) true).map Grid.toRows)
private def box26277_4_gram20_right : Option (Grid 12) := box26277_4_gram20_rightRows.map Grid.ofRows
private theorem box26277_4_gram20_right_eq : splitChild? row26277Orientation.signs box26277_4_gram20_run0 0 0 0 7 (48117257650622) true = box26277_4_gram20_right := by decide +kernel

private def box26277_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram20_left.bind (run row26277Orientation.signs 10 0x80b7804387b084b0873080b7804384b187b0b470))).map Grid.toRows)
private def box26277_4_gram21_run0 : Option (Grid 12) := box26277_4_gram21_run0Rows.map Grid.ofRows
private theorem box26277_4_gram21_run0_eq : (box26277_4_gram20_left.bind (run row26277Orientation.signs 10 0x80b7804387b084b0873080b7804384b187b0b470)) = box26277_4_gram21_run0 := by decide +kernel

private theorem box26277_4_gram21_run : box26277_4_gram20_left.bind (run row26277Orientation.signs 10 0x80b7804387b084b0873080b7804384b187b0b470) = box26277_4_gram21_run0 :=
  box26277_4_gram21_run0_eq

def box26277_4_gram21 : Tree 12 := .close 10 0x80b7804387b084b0873080b7804384b187b0b470
private theorem box26277_4_gram21_checked : box26277_4_gram21.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box26277_4_gram21_run (by decide +kernel)

private def box26277_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram20_right.bind (run row26277Orientation.signs 15 0x70b880b7804384b08740843080b7804387b084b080b7804384b187b0b470))).map Grid.toRows)
private def box26277_4_gram22_run0 : Option (Grid 12) := box26277_4_gram22_run0Rows.map Grid.ofRows
private theorem box26277_4_gram22_run0_eq : (box26277_4_gram20_right.bind (run row26277Orientation.signs 15 0x70b880b7804384b08740843080b7804387b084b080b7804384b187b0b470)) = box26277_4_gram22_run0 := by decide +kernel

private theorem box26277_4_gram22_run : box26277_4_gram20_right.bind (run row26277Orientation.signs 15 0x70b880b7804384b08740843080b7804387b084b080b7804384b187b0b470) = box26277_4_gram22_run0 :=
  box26277_4_gram22_run0_eq

def box26277_4_gram22 : Tree 12 := .close 15 0x70b880b7804384b08740843080b7804387b084b080b7804384b187b0b470
private theorem box26277_4_gram22_checked : box26277_4_gram22.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box26277_4_gram22_run (by decide +kernel)

def box26277_4_gram20 : Tree 12 := .split 10 0x80b7847387b073b880b780b3b340b370b140b130 0 7 (48117257650622) box26277_4_gram21 box26277_4_gram22
private theorem box26277_4_gram20_checked : box26277_4_gram20.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram19_left = true :=
  Tree.checkToFrom_split_eq box26277_4_gram20_run box26277_4_gram20_left_eq box26277_4_gram20_right_eq box26277_4_gram21_checked box26277_4_gram22_checked

private theorem box26277_4_gram23_run : box26277_4_gram19_right.bind (run row26277Orientation.signs 0 0x0) = box26277_4_gram19_right :=
  run_from_zero row26277Orientation.signs 0 box26277_4_gram19_right

private def box26277_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram19_right 0 0 0 7 (48117257650622) false).map Grid.toRows)
private def box26277_4_gram23_left : Option (Grid 12) := box26277_4_gram23_leftRows.map Grid.ofRows
private theorem box26277_4_gram23_left_eq : splitChild? row26277Orientation.signs box26277_4_gram19_right 0 0 0 7 (48117257650622) false = box26277_4_gram23_left := by decide +kernel

private def box26277_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram19_right 0 0 0 7 (48117257650622) true).map Grid.toRows)
private def box26277_4_gram23_right : Option (Grid 12) := box26277_4_gram23_rightRows.map Grid.ofRows
private theorem box26277_4_gram23_right_eq : splitChild? row26277Orientation.signs box26277_4_gram19_right 0 0 0 7 (48117257650622) true = box26277_4_gram23_right := by decide +kernel

private def box26277_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram23_left.bind (run row26277Orientation.signs 19 0x30b880b7b387807387b282b1b270b340b14082b7b172b0728741b370b2702170734071407130))).map Grid.toRows)
private def box26277_4_gram24_run0 : Option (Grid 12) := box26277_4_gram24_run0Rows.map Grid.ofRows
private theorem box26277_4_gram24_run0_eq : (box26277_4_gram23_left.bind (run row26277Orientation.signs 19 0x30b880b7b387807387b282b1b270b340b14082b7b172b0728741b370b2702170734071407130)) = box26277_4_gram24_run0 := by decide +kernel

private theorem box26277_4_gram24_run : box26277_4_gram23_left.bind (run row26277Orientation.signs 19 0x30b880b7b387807387b282b1b270b340b14082b7b172b0728741b370b2702170734071407130) = box26277_4_gram24_run0 :=
  box26277_4_gram24_run0_eq

def box26277_4_gram24 : Tree 12 := .close 19 0x30b880b7b387807387b282b1b270b340b14082b7b172b0728741b370b2702170734071407130
private theorem box26277_4_gram24_checked : box26277_4_gram24.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box26277_4_gram24_run (by decide +kernel)

private def box26277_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram23_right.bind (run row26277Orientation.signs 6 0x80b7b3702170734071407130))).map Grid.toRows)
private def box26277_4_gram25_run0 : Option (Grid 12) := box26277_4_gram25_run0Rows.map Grid.ofRows
private theorem box26277_4_gram25_run0_eq : (box26277_4_gram23_right.bind (run row26277Orientation.signs 6 0x80b7b3702170734071407130)) = box26277_4_gram25_run0 := by decide +kernel

private theorem box26277_4_gram25_run : box26277_4_gram23_right.bind (run row26277Orientation.signs 6 0x80b7b3702170734071407130) = box26277_4_gram25_run0 :=
  box26277_4_gram25_run0_eq

private def box26277_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram25_run0 0 0 0 11 (188196679550498) false).map Grid.toRows)
private def box26277_4_gram25_left : Option (Grid 12) := box26277_4_gram25_leftRows.map Grid.ofRows
private theorem box26277_4_gram25_left_eq : splitChild? row26277Orientation.signs box26277_4_gram25_run0 0 0 0 11 (188196679550498) false = box26277_4_gram25_left := by decide +kernel

private def box26277_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram25_run0 0 0 0 11 (188196679550498) true).map Grid.toRows)
private def box26277_4_gram25_right : Option (Grid 12) := box26277_4_gram25_rightRows.map Grid.ofRows
private theorem box26277_4_gram25_right_eq : splitChild? row26277Orientation.signs box26277_4_gram25_run0 0 0 0 11 (188196679550498) true = box26277_4_gram25_right := by decide +kernel

private def box26277_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram25_left.bind (run row26277Orientation.signs 8 0xb38787b0873073b880b787b380b3b340))).map Grid.toRows)
private def box26277_4_gram26_run0 : Option (Grid 12) := box26277_4_gram26_run0Rows.map Grid.ofRows
private theorem box26277_4_gram26_run0_eq : (box26277_4_gram25_left.bind (run row26277Orientation.signs 8 0xb38787b0873073b880b787b380b3b340)) = box26277_4_gram26_run0 := by decide +kernel

private theorem box26277_4_gram26_run : box26277_4_gram25_left.bind (run row26277Orientation.signs 8 0xb38787b0873073b880b787b380b3b340) = box26277_4_gram26_run0 :=
  box26277_4_gram26_run0_eq

def box26277_4_gram26 : Tree 12 := .close 8 0xb38787b0873073b880b787b380b3b340
private theorem box26277_4_gram26_checked : box26277_4_gram26.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box26277_4_gram26_run (by decide +kernel)

private def box26277_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram25_right.bind (run row26277Orientation.signs 11 0xb28782b18730b13073b882b780b787b382b0b270b340))).map Grid.toRows)
private def box26277_4_gram27_run0 : Option (Grid 12) := box26277_4_gram27_run0Rows.map Grid.ofRows
private theorem box26277_4_gram27_run0_eq : (box26277_4_gram25_right.bind (run row26277Orientation.signs 11 0xb28782b18730b13073b882b780b787b382b0b270b340)) = box26277_4_gram27_run0 := by decide +kernel

private theorem box26277_4_gram27_run : box26277_4_gram25_right.bind (run row26277Orientation.signs 11 0xb28782b18730b13073b882b780b787b382b0b270b340) = box26277_4_gram27_run0 :=
  box26277_4_gram27_run0_eq

def box26277_4_gram27 : Tree 12 := .close 11 0xb28782b18730b13073b882b780b787b382b0b270b340
private theorem box26277_4_gram27_checked : box26277_4_gram27.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box26277_4_gram27_run (by decide +kernel)

def box26277_4_gram25 : Tree 12 := .split 6 0x80b7b3702170734071407130 0 11 (188196679550498) box26277_4_gram26 box26277_4_gram27
private theorem box26277_4_gram25_checked : box26277_4_gram25.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram23_right = true :=
  Tree.checkToFrom_split_eq box26277_4_gram25_run box26277_4_gram25_left_eq box26277_4_gram25_right_eq box26277_4_gram26_checked box26277_4_gram27_checked

def box26277_4_gram23 : Tree 12 := .split 0 0x0 0 7 (48117257650622) box26277_4_gram24 box26277_4_gram25
private theorem box26277_4_gram23_checked : box26277_4_gram23.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram19_right = true :=
  Tree.checkToFrom_split_eq box26277_4_gram23_run box26277_4_gram23_left_eq box26277_4_gram23_right_eq box26277_4_gram24_checked box26277_4_gram25_checked

def box26277_4_gram19 : Tree 12 := .split 0 0x0 0 11 (170758296427820) box26277_4_gram20 box26277_4_gram23
private theorem box26277_4_gram19_checked : box26277_4_gram19.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram18_left = true :=
  Tree.checkToFrom_split_eq box26277_4_gram19_run box26277_4_gram19_left_eq box26277_4_gram19_right_eq box26277_4_gram20_checked box26277_4_gram23_checked

private def box26277_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram18_right.bind (run row26277Orientation.signs 4 0x6072703254707640))).map Grid.toRows)
private def box26277_4_gram28_run0 : Option (Grid 12) := box26277_4_gram28_run0Rows.map Grid.ofRows
private theorem box26277_4_gram28_run0_eq : (box26277_4_gram18_right.bind (run row26277Orientation.signs 4 0x6072703254707640)) = box26277_4_gram28_run0 := by decide +kernel

private theorem box26277_4_gram28_run : box26277_4_gram18_right.bind (run row26277Orientation.signs 4 0x6072703254707640) = box26277_4_gram28_run0 :=
  box26277_4_gram28_run0_eq

private def box26277_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram28_run0 0 0 0 11 (170758296427820) false).map Grid.toRows)
private def box26277_4_gram28_left : Option (Grid 12) := box26277_4_gram28_leftRows.map Grid.ofRows
private theorem box26277_4_gram28_left_eq : splitChild? row26277Orientation.signs box26277_4_gram28_run0 0 0 0 11 (170758296427820) false = box26277_4_gram28_left := by decide +kernel

private def box26277_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram28_run0 0 0 0 11 (170758296427820) true).map Grid.toRows)
private def box26277_4_gram28_right : Option (Grid 12) := box26277_4_gram28_rightRows.map Grid.ofRows
private theorem box26277_4_gram28_right_eq : splitChild? row26277Orientation.signs box26277_4_gram28_run0 0 0 0 11 (170758296427820) true = box26277_4_gram28_right := by decide +kernel

private def box26277_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram28_left.bind (run row26277Orientation.signs 14 0x86b1b640b6727032327073b8b2738041b34084b1b541b341b140b130))).map Grid.toRows)
private def box26277_4_gram29_run0 : Option (Grid 12) := box26277_4_gram29_run0Rows.map Grid.ofRows
private theorem box26277_4_gram29_run0_eq : (box26277_4_gram28_left.bind (run row26277Orientation.signs 14 0x86b1b640b6727032327073b8b2738041b34084b1b541b341b140b130)) = box26277_4_gram29_run0 := by decide +kernel

private theorem box26277_4_gram29_run : box26277_4_gram28_left.bind (run row26277Orientation.signs 14 0x86b1b640b6727032327073b8b2738041b34084b1b541b341b140b130) = box26277_4_gram29_run0 :=
  box26277_4_gram29_run0_eq

private def box26277_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram29_run0 0 0 0 7 (106789364936073) false).map Grid.toRows)
private def box26277_4_gram29_left : Option (Grid 12) := box26277_4_gram29_leftRows.map Grid.ofRows
private theorem box26277_4_gram29_left_eq : splitChild? row26277Orientation.signs box26277_4_gram29_run0 0 0 0 7 (106789364936073) false = box26277_4_gram29_left := by decide +kernel

private def box26277_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram29_run0 0 0 0 7 (106789364936073) true).map Grid.toRows)
private def box26277_4_gram29_right : Option (Grid 12) := box26277_4_gram29_rightRows.map Grid.ofRows
private theorem box26277_4_gram29_right_eq : splitChild? row26277Orientation.signs box26277_4_gram29_run0 0 0 0 7 (106789364936073) true = box26277_4_gram29_right := by decide +kernel

private def box26277_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram29_left.bind (run row26277Orientation.signs 24 0x80b7b387807387b165212140b130b38787b142704250b130b387527387b153415041b175547187b03270764073407140))).map Grid.toRows)
private def box26277_4_gram30_run0 : Option (Grid 12) := box26277_4_gram30_run0Rows.map Grid.ofRows
private theorem box26277_4_gram30_run0_eq : (box26277_4_gram29_left.bind (run row26277Orientation.signs 24 0x80b7b387807387b165212140b130b38787b142704250b130b387527387b153415041b175547187b03270764073407140)) = box26277_4_gram30_run0 := by decide +kernel

private theorem box26277_4_gram30_run : box26277_4_gram29_left.bind (run row26277Orientation.signs 24 0x80b7b387807387b165212140b130b38787b142704250b130b387527387b153415041b175547187b03270764073407140) = box26277_4_gram30_run0 :=
  box26277_4_gram30_run0_eq

private def box26277_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram30_run0 0 0 0 11 (153319913305141) false).map Grid.toRows)
private def box26277_4_gram30_left : Option (Grid 12) := box26277_4_gram30_leftRows.map Grid.ofRows
private theorem box26277_4_gram30_left_eq : splitChild? row26277Orientation.signs box26277_4_gram30_run0 0 0 0 11 (153319913305141) false = box26277_4_gram30_left := by decide +kernel

private def box26277_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram30_run0 0 0 0 11 (153319913305141) true).map Grid.toRows)
private def box26277_4_gram30_right : Option (Grid 12) := box26277_4_gram30_rightRows.map Grid.ofRows
private theorem box26277_4_gram30_right_eq : splitChild? row26277Orientation.signs box26277_4_gram30_run0 0 0 0 11 (153319913305141) true = box26277_4_gram30_right := by decide +kernel

private def box26277_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram30_left.bind (run row26277Orientation.signs 32 0x975397b153419350b13093b853b891b898b785b793b790b7b387908790a697b597859165a0846574b5738573814387b176815481987187b084b08430b13073b885b780b7b3879187a48697b591656574a083b57385738143804387b186b184b0b470b640b340b5308430b130))).map Grid.toRows)
private def box26277_4_gram31_run0 : Option (Grid 12) := box26277_4_gram31_run0Rows.map Grid.ofRows
private theorem box26277_4_gram31_run0_eq : (box26277_4_gram30_left.bind (run row26277Orientation.signs 32 0x975397b153419350b13093b853b891b898b785b793b790b7b387908790a697b597859165a0846574b5738573814387b176815481987187b084b08430b13073b885b780b7b3879187a48697b591656574a083b57385738143804387b186b184b0b470b640b340b5308430b130)) = box26277_4_gram31_run0 := by decide +kernel

private def box26277_4_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram31_run0.bind (run row26277Orientation.signs 22 0x975397b153419350b13093b853b891b898b785b793b790b7b387908790a697b597859165a0846574b5738573))).map Grid.toRows)
private def box26277_4_gram31_run32 : Option (Grid 12) := box26277_4_gram31_run32Rows.map Grid.ofRows
private theorem box26277_4_gram31_run32_eq : (box26277_4_gram31_run0.bind (run row26277Orientation.signs 22 0x975397b153419350b13093b853b891b898b785b793b790b7b387908790a697b597859165a0846574b5738573)) = box26277_4_gram31_run32 := by decide +kernel

private theorem box26277_4_gram31_run : box26277_4_gram30_left.bind (run row26277Orientation.signs 54 0x975397b153419350b13093b853b891b898b785b793b790b7b387908790a697b597859165a0846574b5738573814387b176815481987187b084b08430b13073b885b780b7b3879187a48697b591656574a083b57385738143804387b186b184b0b470b640b340b5308430b130) = box26277_4_gram31_run32 :=
  run_from_eq row26277Orientation.signs 32 22 0x975397b153419350b13093b853b891b898b785b793b790b7b387908790a697b597859165a0846574b5738573814387b176815481987187b084b08430b13073b885b780b7b3879187a48697b591656574a083b57385738143804387b186b184b0b470b640b340b5308430b130 box26277_4_gram31_run0_eq (box26277_4_gram31_run32_eq)

def box26277_4_gram31 : Tree 12 := .close 54 0x975397b153419350b13093b853b891b898b785b793b790b7b387908790a697b597859165a0846574b5738573814387b176815481987187b084b08430b13073b885b780b7b3879187a48697b591656574a083b57385738143804387b186b184b0b470b640b340b5308430b130
private theorem box26277_4_gram31_checked : box26277_4_gram31.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram30_left = true :=
  Tree.checkToFrom_close_eq box26277_4_gram31_run (by decide +kernel)

private def box26277_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram30_right.bind (run row26277Orientation.signs 10 0xb38787b08740b340843080b7804387b184b1b130))).map Grid.toRows)
private def box26277_4_gram32_run0 : Option (Grid 12) := box26277_4_gram32_run0Rows.map Grid.ofRows
private theorem box26277_4_gram32_run0_eq : (box26277_4_gram30_right.bind (run row26277Orientation.signs 10 0xb38787b08740b340843080b7804387b184b1b130)) = box26277_4_gram32_run0 := by decide +kernel

private theorem box26277_4_gram32_run : box26277_4_gram30_right.bind (run row26277Orientation.signs 10 0xb38787b08740b340843080b7804387b184b1b130) = box26277_4_gram32_run0 :=
  box26277_4_gram32_run0_eq

def box26277_4_gram32 : Tree 12 := .close 10 0xb38787b08740b340843080b7804387b184b1b130
private theorem box26277_4_gram32_checked : box26277_4_gram32.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram30_right = true :=
  Tree.checkToFrom_close_eq box26277_4_gram32_run (by decide +kernel)

def box26277_4_gram30 : Tree 12 := .split 24 0x80b7b387807387b165212140b130b38787b142704250b130b387527387b153415041b175547187b03270764073407140 0 11 (153319913305141) box26277_4_gram31 box26277_4_gram32
private theorem box26277_4_gram30_checked : box26277_4_gram30.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram29_left = true :=
  Tree.checkToFrom_split_eq box26277_4_gram30_run box26277_4_gram30_left_eq box26277_4_gram30_right_eq box26277_4_gram31_checked box26277_4_gram32_checked

private def box26277_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram29_right.bind (run row26277Orientation.signs 32 0x90a6a09590b4a061a5609460965090a6a165a08480b3a083846396b184b1a0618061654063406140b130b38790b6a486a386b175a1659165736480b3817384636072a15287b186b184b1b681b640764065407340634071406140b1306310a5b9b3876574817371536072703287b1b5415341504187b05470327076407140))).map Grid.toRows)
private def box26277_4_gram33_run0 : Option (Grid 12) := box26277_4_gram33_run0Rows.map Grid.ofRows
private theorem box26277_4_gram33_run0_eq : (box26277_4_gram29_right.bind (run row26277Orientation.signs 32 0x90a6a09590b4a061a5609460965090a6a165a08480b3a083846396b184b1a0618061654063406140b130b38790b6a486a386b175a1659165736480b3817384636072a15287b186b184b1b681b640764065407340634071406140b1306310a5b9b3876574817371536072703287b1b5415341504187b05470327076407140)) = box26277_4_gram33_run0 := by decide +kernel

private def box26277_4_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram33_run0.bind (run row26277Orientation.signs 31 0x90a6a09590b4a061a5609460965090a6a165a08480b3a083846396b184b1a0618061654063406140b130b38790b6a486a386b175a1659165736480b38173))).map Grid.toRows)
private def box26277_4_gram33_run32 : Option (Grid 12) := box26277_4_gram33_run32Rows.map Grid.ofRows
private theorem box26277_4_gram33_run32_eq : (box26277_4_gram33_run0.bind (run row26277Orientation.signs 31 0x90a6a09590b4a061a5609460965090a6a165a08480b3a083846396b184b1a0618061654063406140b130b38790b6a486a386b175a1659165736480b38173)) = box26277_4_gram33_run32 := by decide +kernel

private theorem box26277_4_gram33_run : box26277_4_gram29_right.bind (run row26277Orientation.signs 63 0x90a6a09590b4a061a5609460965090a6a165a08480b3a083846396b184b1a0618061654063406140b130b38790b6a486a386b175a1659165736480b3817384636072a15287b186b184b1b681b640764065407340634071406140b1306310a5b9b3876574817371536072703287b1b5415341504187b05470327076407140) = box26277_4_gram33_run32 :=
  run_from_eq row26277Orientation.signs 32 31 0x90a6a09590b4a061a5609460965090a6a165a08480b3a083846396b184b1a0618061654063406140b130b38790b6a486a386b175a1659165736480b3817384636072a15287b186b184b1b681b640764065407340634071406140b1306310a5b9b3876574817371536072703287b1b5415341504187b05470327076407140 box26277_4_gram33_run0_eq (box26277_4_gram33_run32_eq)

def box26277_4_gram33 : Tree 12 := .close 63 0x90a6a09590b4a061a5609460965090a6a165a08480b3a083846396b184b1a0618061654063406140b130b38790b6a486a386b175a1659165736480b3817384636072a15287b186b184b1b681b640764065407340634071406140b1306310a5b9b3876574817371536072703287b1b5415341504187b05470327076407140
private theorem box26277_4_gram33_checked : box26277_4_gram33.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box26277_4_gram33_run (by decide +kernel)

def box26277_4_gram29 : Tree 12 := .split 14 0x86b1b640b6727032327073b8b2738041b34084b1b541b341b140b130 0 7 (106789364936073) box26277_4_gram30 box26277_4_gram33
private theorem box26277_4_gram29_checked : box26277_4_gram29.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram28_left = true :=
  Tree.checkToFrom_split_eq box26277_4_gram29_run box26277_4_gram29_left_eq box26277_4_gram29_right_eq box26277_4_gram30_checked box26277_4_gram33_checked

private def box26277_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram28_right.bind (run row26277Orientation.signs 1 0xb640))).map Grid.toRows)
private def box26277_4_gram34_run0 : Option (Grid 12) := box26277_4_gram34_run0Rows.map Grid.ofRows
private theorem box26277_4_gram34_run0_eq : (box26277_4_gram28_right.bind (run row26277Orientation.signs 1 0xb640)) = box26277_4_gram34_run0 := by decide +kernel

private theorem box26277_4_gram34_run : box26277_4_gram28_right.bind (run row26277Orientation.signs 1 0xb640) = box26277_4_gram34_run0 :=
  box26277_4_gram34_run0_eq

private def box26277_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram34_run0 0 0 0 7 (106977794161467) false).map Grid.toRows)
private def box26277_4_gram34_left : Option (Grid 12) := box26277_4_gram34_leftRows.map Grid.ofRows
private theorem box26277_4_gram34_left_eq : splitChild? row26277Orientation.signs box26277_4_gram34_run0 0 0 0 7 (106977794161467) false = box26277_4_gram34_left := by decide +kernel

private def box26277_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram34_run0 0 0 0 7 (106977794161467) true).map Grid.toRows)
private def box26277_4_gram34_right : Option (Grid 12) := box26277_4_gram34_rightRows.map Grid.ofRows
private theorem box26277_4_gram34_right_eq : splitChild? row26277Orientation.signs box26277_4_gram34_run0 0 0 0 7 (106977794161467) true = box26277_4_gram34_right := by decide +kernel

private def box26277_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram34_left.bind (run row26277Orientation.signs 20 0x826121404270425080b787b3527386b15041b340b140b130b6725471b370b2703270764073407140))).map Grid.toRows)
private def box26277_4_gram35_run0 : Option (Grid 12) := box26277_4_gram35_run0Rows.map Grid.ofRows
private theorem box26277_4_gram35_run0_eq : (box26277_4_gram34_left.bind (run row26277Orientation.signs 20 0x826121404270425080b787b3527386b15041b340b140b130b6725471b370b2703270764073407140)) = box26277_4_gram35_run0 := by decide +kernel

private theorem box26277_4_gram35_run : box26277_4_gram34_left.bind (run row26277Orientation.signs 20 0x826121404270425080b787b3527386b15041b340b140b130b6725471b370b2703270764073407140) = box26277_4_gram35_run0 :=
  box26277_4_gram35_run0_eq

private def box26277_4_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram35_run0 0 0 0 11 (188196679550498) false).map Grid.toRows)
private def box26277_4_gram35_left : Option (Grid 12) := box26277_4_gram35_leftRows.map Grid.ofRows
private theorem box26277_4_gram35_left_eq : splitChild? row26277Orientation.signs box26277_4_gram35_run0 0 0 0 11 (188196679550498) false = box26277_4_gram35_left := by decide +kernel

private def box26277_4_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_4_gram35_run0 0 0 0 11 (188196679550498) true).map Grid.toRows)
private def box26277_4_gram35_right : Option (Grid 12) := box26277_4_gram35_rightRows.map Grid.ofRows
private theorem box26277_4_gram35_right_eq : splitChild? row26277Orientation.signs box26277_4_gram35_run0 0 0 0 11 (188196679550498) true = box26277_4_gram35_right := by decide +kernel

private def box26277_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram35_left.bind (run row26277Orientation.signs 8 0xb387873073b880b787b187b0b340b140))).map Grid.toRows)
private def box26277_4_gram36_run0 : Option (Grid 12) := box26277_4_gram36_run0Rows.map Grid.ofRows
private theorem box26277_4_gram36_run0_eq : (box26277_4_gram35_left.bind (run row26277Orientation.signs 8 0xb387873073b880b787b187b0b340b140)) = box26277_4_gram36_run0 := by decide +kernel

private theorem box26277_4_gram36_run : box26277_4_gram35_left.bind (run row26277Orientation.signs 8 0xb387873073b880b787b187b0b340b140) = box26277_4_gram36_run0 :=
  box26277_4_gram36_run0_eq

def box26277_4_gram36 : Tree 12 := .close 8 0xb387873073b880b787b187b0b340b140
private theorem box26277_4_gram36_checked : box26277_4_gram36.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram35_left = true :=
  Tree.checkToFrom_close_eq box26277_4_gram36_run (by decide +kernel)

private def box26277_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram35_right.bind (run row26277Orientation.signs 13 0x30b880b7b38787b380b3873282b1b370b13073b882b7b270b340))).map Grid.toRows)
private def box26277_4_gram37_run0 : Option (Grid 12) := box26277_4_gram37_run0Rows.map Grid.ofRows
private theorem box26277_4_gram37_run0_eq : (box26277_4_gram35_right.bind (run row26277Orientation.signs 13 0x30b880b7b38787b380b3873282b1b370b13073b882b7b270b340)) = box26277_4_gram37_run0 := by decide +kernel

private theorem box26277_4_gram37_run : box26277_4_gram35_right.bind (run row26277Orientation.signs 13 0x30b880b7b38787b380b3873282b1b370b13073b882b7b270b340) = box26277_4_gram37_run0 :=
  box26277_4_gram37_run0_eq

def box26277_4_gram37 : Tree 12 := .close 13 0x30b880b7b38787b380b3873282b1b370b13073b882b7b270b340
private theorem box26277_4_gram37_checked : box26277_4_gram37.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram35_right = true :=
  Tree.checkToFrom_close_eq box26277_4_gram37_run (by decide +kernel)

def box26277_4_gram35 : Tree 12 := .split 20 0x826121404270425080b787b3527386b15041b340b140b130b6725471b370b2703270764073407140 0 11 (188196679550498) box26277_4_gram36 box26277_4_gram37
private theorem box26277_4_gram35_checked : box26277_4_gram35.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram34_left = true :=
  Tree.checkToFrom_split_eq box26277_4_gram35_run box26277_4_gram35_left_eq box26277_4_gram35_right_eq box26277_4_gram36_checked box26277_4_gram37_checked

private def box26277_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram34_right.bind (run row26277Orientation.signs 32 0x80535382325085b982b780b79873975387b182b1987193717140b230b13093b893b7b38797b5b57352738173b532703287b198713250b230b130b3875273817387b1b130b3879165736487b1764065406340714061406072873282b18261b2707640703286b1b6813250b640b340b1406140b1302130b320631065747153b6726072534150415470b270327076407320))).map Grid.toRows)
private def box26277_4_gram38_run0 : Option (Grid 12) := box26277_4_gram38_run0Rows.map Grid.ofRows
private theorem box26277_4_gram38_run0_eq : (box26277_4_gram34_right.bind (run row26277Orientation.signs 32 0x80535382325085b982b780b79873975387b182b1987193717140b230b13093b893b7b38797b5b57352738173b532703287b198713250b230b130b3875273817387b1b130b3879165736487b1764065406340714061406072873282b18261b2707640703286b1b6813250b640b340b1406140b1302130b320631065747153b6726072534150415470b270327076407320)) = box26277_4_gram38_run0 := by decide +kernel

private def box26277_4_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram38_run0.bind (run row26277Orientation.signs 32 0x80535382325085b982b780b79873975387b182b1987193717140b230b13093b893b7b38797b5b57352738173b532703287b198713250b230b130b3875273817387b1b130b3879165736487b176406540))).map Grid.toRows)
private def box26277_4_gram38_run32 : Option (Grid 12) := box26277_4_gram38_run32Rows.map Grid.ofRows
private theorem box26277_4_gram38_run32_eq : (box26277_4_gram38_run0.bind (run row26277Orientation.signs 32 0x80535382325085b982b780b79873975387b182b1987193717140b230b13093b893b7b38797b5b57352738173b532703287b198713250b230b130b3875273817387b1b130b3879165736487b176406540)) = box26277_4_gram38_run32 := by decide +kernel

private def box26277_4_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_4_gram38_run32.bind (run row26277Orientation.signs 8 0x80535382325085b982b780b798739753))).map Grid.toRows)
private def box26277_4_gram38_run64 : Option (Grid 12) := box26277_4_gram38_run64Rows.map Grid.ofRows
private theorem box26277_4_gram38_run64_eq : (box26277_4_gram38_run32.bind (run row26277Orientation.signs 8 0x80535382325085b982b780b798739753)) = box26277_4_gram38_run64 := by decide +kernel

private theorem box26277_4_gram38_run : box26277_4_gram34_right.bind (run row26277Orientation.signs 72 0x80535382325085b982b780b79873975387b182b1987193717140b230b13093b893b7b38797b5b57352738173b532703287b198713250b230b130b3875273817387b1b130b3879165736487b1764065406340714061406072873282b18261b2707640703286b1b6813250b640b340b1406140b1302130b320631065747153b6726072534150415470b270327076407320) = box26277_4_gram38_run64 :=
  run_from_eq row26277Orientation.signs 32 40 0x80535382325085b982b780b79873975387b182b1987193717140b230b13093b893b7b38797b5b57352738173b532703287b198713250b230b130b3875273817387b1b130b3879165736487b1764065406340714061406072873282b18261b2707640703286b1b6813250b640b340b1406140b1302130b320631065747153b6726072534150415470b270327076407320 box26277_4_gram38_run0_eq (run_from_eq row26277Orientation.signs 32 8 0x80535382325085b982b780b79873975387b182b1987193717140b230b13093b893b7b38797b5b57352738173b532703287b198713250b230b130b3875273817387b1b130b3879165736487b176406540 box26277_4_gram38_run32_eq (box26277_4_gram38_run64_eq))

def box26277_4_gram38 : Tree 12 := .close 72 0x80535382325085b982b780b79873975387b182b1987193717140b230b13093b893b7b38797b5b57352738173b532703287b198713250b230b130b3875273817387b1b130b3879165736487b1764065406340714061406072873282b18261b2707640703286b1b6813250b640b340b1406140b1302130b320631065747153b6726072534150415470b270327076407320
private theorem box26277_4_gram38_checked : box26277_4_gram38.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram34_right = true :=
  Tree.checkToFrom_close_eq box26277_4_gram38_run (by decide +kernel)

def box26277_4_gram34 : Tree 12 := .split 1 0xb640 0 7 (106977794161467) box26277_4_gram35 box26277_4_gram38
private theorem box26277_4_gram34_checked : box26277_4_gram34.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram28_right = true :=
  Tree.checkToFrom_split_eq box26277_4_gram34_run box26277_4_gram34_left_eq box26277_4_gram34_right_eq box26277_4_gram35_checked box26277_4_gram38_checked

def box26277_4_gram28 : Tree 12 := .split 4 0x6072703254707640 0 11 (170758296427820) box26277_4_gram29 box26277_4_gram34
private theorem box26277_4_gram28_checked : box26277_4_gram28.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram18_right = true :=
  Tree.checkToFrom_split_eq box26277_4_gram28_run box26277_4_gram28_left_eq box26277_4_gram28_right_eq box26277_4_gram29_checked box26277_4_gram34_checked

def box26277_4_gram18 : Tree 12 := .split 0 0x0 0 7 (78329575373334) box26277_4_gram19 box26277_4_gram28
private theorem box26277_4_gram18_checked : box26277_4_gram18.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box26277_4_gram18_run box26277_4_gram18_left_eq box26277_4_gram18_right_eq box26277_4_gram19_checked box26277_4_gram28_checked

def box26277_4_gram4 : Tree 12 := .split 0 0x0 0 11 (135881530182463) box26277_4_gram5 box26277_4_gram18
private theorem box26277_4_gram4_checked : box26277_4_gram4.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box26277_4_gram4_run box26277_4_gram4_left_eq box26277_4_gram4_right_eq box26277_4_gram5_checked box26277_4_gram18_checked

def box26277_4_gram0 : Tree 12 := .split 5 0x54737153853150212150 0 11 (66127997691749) box26277_4_gram1 box26277_4_gram4
private theorem box26277_4_gram0_checked : box26277_4_gram0.checkToFrom row26277Orientation.signs (fun _ => false) box26277_4_start = true :=
  Tree.checkToFrom_split_eq box26277_4_gram0_run box26277_4_gram0_left_eq box26277_4_gram0_right_eq box26277_4_gram1_checked box26277_4_gram4_checked

def box26277_4 : CoherenceTree 12 := .box box26277_4_gram0

theorem box26277_4_checked : box26277_4.withAngles row26277Pattern row26277Orientation.signs row26277Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26277Pattern) (s := row26277Orientation.signs) (cuts := row26277Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box26277_4_gram0)
    box26277_4_start_eq box26277_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
