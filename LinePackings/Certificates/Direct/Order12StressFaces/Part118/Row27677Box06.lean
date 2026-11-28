module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27677Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27677Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27677 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27677_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27677Pattern row27677Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27677_6_start : Option (Grid 12) := box27677_6_startRows.map Grid.ofRows
private theorem box27677_6_start_eq : (some (angleStart row27677Pattern row27677Cuts (206004498580110, 206373934487043))) = box27677_6_start := by decide +kernel

private def box27677_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_6_start.bind (run row27677Orientation.signs 5 0xb2a7a287847243903280))).map Grid.toRows)
private def box27677_6_gram0_run0 : Option (Grid 12) := box27677_6_gram0_run0Rows.map Grid.ofRows
private theorem box27677_6_gram0_run0_eq : (box27677_6_start.bind (run row27677Orientation.signs 5 0xb2a7a287847243903280)) = box27677_6_gram0_run0 := by decide +kernel

private theorem box27677_6_gram0_run : box27677_6_start.bind (run row27677Orientation.signs 5 0xb2a7a287847243903280) = box27677_6_gram0_run0 :=
  box27677_6_gram0_run0_eq

private def box27677_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_6_gram0_run0 0 0 3 4 (125815610414990) false).map Grid.toRows)
private def box27677_6_gram0_left : Option (Grid 12) := box27677_6_gram0_leftRows.map Grid.ofRows
private theorem box27677_6_gram0_left_eq : splitChild? row27677Orientation.signs box27677_6_gram0_run0 0 0 3 4 (125815610414990) false = box27677_6_gram0_left := by decide +kernel

private def box27677_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_6_gram0_run0 0 0 3 4 (125815610414990) true).map Grid.toRows)
private def box27677_6_gram0_right : Option (Grid 12) := box27677_6_gram0_rightRows.map Grid.ofRows
private theorem box27677_6_gram0_right_eq : splitChild? row27677Orientation.signs box27677_6_gram0_run0 0 0 3 4 (125815610414990) true = box27677_6_gram0_right := by decide +kernel

private def box27677_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_6_gram0_left.bind (run row27677Orientation.signs 9 0x974292b79742924092319230213091433240))).map Grid.toRows)
private def box27677_6_gram1_run0 : Option (Grid 12) := box27677_6_gram1_run0Rows.map Grid.ofRows
private theorem box27677_6_gram1_run0_eq : (box27677_6_gram0_left.bind (run row27677Orientation.signs 9 0x974292b79742924092319230213091433240)) = box27677_6_gram1_run0 := by decide +kernel

private theorem box27677_6_gram1_run : box27677_6_gram0_left.bind (run row27677Orientation.signs 9 0x974292b79742924092319230213091433240) = box27677_6_gram1_run0 :=
  box27677_6_gram1_run0_eq

private def box27677_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_6_gram1_run0 0 0 3 4 (85536448378964) false).map Grid.toRows)
private def box27677_6_gram1_left : Option (Grid 12) := box27677_6_gram1_leftRows.map Grid.ofRows
private theorem box27677_6_gram1_left_eq : splitChild? row27677Orientation.signs box27677_6_gram1_run0 0 0 3 4 (85536448378964) false = box27677_6_gram1_left := by decide +kernel

private def box27677_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_6_gram1_run0 0 0 3 4 (85536448378964) true).map Grid.toRows)
private def box27677_6_gram1_right : Option (Grid 12) := box27677_6_gram1_rightRows.map Grid.ofRows
private theorem box27677_6_gram1_right_eq : splitChild? row27677Orientation.signs box27677_6_gram1_run0 0 0 3 4 (85536448378964) true = box27677_6_gram1_right := by decide +kernel

private def box27677_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_6_gram1_left.bind (run row27677Orientation.signs 32 0x92b7b294b473b25352439742b37173414290324092b77194b174b25352439742b37197417341403143909240324092b7b2757194b174524391439043974297414031439092407194914340313240))).map Grid.toRows)
private def box27677_6_gram2_run0 : Option (Grid 12) := box27677_6_gram2_run0Rows.map Grid.ofRows
private theorem box27677_6_gram2_run0_eq : (box27677_6_gram1_left.bind (run row27677Orientation.signs 32 0x92b7b294b473b25352439742b37173414290324092b77194b174b25352439742b37197417341403143909240324092b7b2757194b174524391439043974297414031439092407194914340313240)) = box27677_6_gram2_run0 := by decide +kernel

private def box27677_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_6_gram2_run0.bind (run row27677Orientation.signs 7 0x92b7b294b473b25352439742b371))).map Grid.toRows)
private def box27677_6_gram2_run32 : Option (Grid 12) := box27677_6_gram2_run32Rows.map Grid.ofRows
private theorem box27677_6_gram2_run32_eq : (box27677_6_gram2_run0.bind (run row27677Orientation.signs 7 0x92b7b294b473b25352439742b371)) = box27677_6_gram2_run32 := by decide +kernel

private theorem box27677_6_gram2_run : box27677_6_gram1_left.bind (run row27677Orientation.signs 39 0x92b7b294b473b25352439742b37173414290324092b77194b174b25352439742b37197417341403143909240324092b7b2757194b174524391439043974297414031439092407194914340313240) = box27677_6_gram2_run32 :=
  run_from_eq row27677Orientation.signs 32 7 0x92b7b294b473b25352439742b37173414290324092b77194b174b25352439742b37197417341403143909240324092b7b2757194b174524391439043974297414031439092407194914340313240 box27677_6_gram2_run0_eq (box27677_6_gram2_run32_eq)

def box27677_6_gram2 : Tree 12 := .close 39 0x92b7b294b473b25352439742b37173414290324092b77194b174b25352439742b37197417341403143909240324092b7b2757194b174524391439043974297414031439092407194914340313240
private theorem box27677_6_gram2_checked : box27677_6_gram2.checkToFrom row27677Orientation.signs (fun _ => false) box27677_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box27677_6_gram2_run (by decide +kernel)

private def box27677_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_6_gram1_right.bind (run row27677Orientation.signs 23 0x92b7b253974291329240324092b797424231213092b77194b2535243214397429240324042312130324091434031))).map Grid.toRows)
private def box27677_6_gram3_run0 : Option (Grid 12) := box27677_6_gram3_run0Rows.map Grid.ofRows
private theorem box27677_6_gram3_run0_eq : (box27677_6_gram1_right.bind (run row27677Orientation.signs 23 0x92b7b253974291329240324092b797424231213092b77194b2535243214397429240324042312130324091434031)) = box27677_6_gram3_run0 := by decide +kernel

private theorem box27677_6_gram3_run : box27677_6_gram1_right.bind (run row27677Orientation.signs 23 0x92b7b253974291329240324092b797424231213092b77194b2535243214397429240324042312130324091434031) = box27677_6_gram3_run0 :=
  box27677_6_gram3_run0_eq

private def box27677_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_6_gram3_run0 0 0 1 7 (-45414448168250) false).map Grid.toRows)
private def box27677_6_gram3_left : Option (Grid 12) := box27677_6_gram3_leftRows.map Grid.ofRows
private theorem box27677_6_gram3_left_eq : splitChild? row27677Orientation.signs box27677_6_gram3_run0 0 0 1 7 (-45414448168250) false = box27677_6_gram3_left := by decide +kernel

private def box27677_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_6_gram3_run0 0 0 1 7 (-45414448168250) true).map Grid.toRows)
private def box27677_6_gram3_right : Option (Grid 12) := box27677_6_gram3_rightRows.map Grid.ofRows
private theorem box27677_6_gram3_right_eq : splitChild? row27677Orientation.signs box27677_6_gram3_run0 0 0 1 7 (-45414448168250) true = box27677_6_gram3_right := by decide +kernel

private def box27677_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_6_gram3_left.bind (run row27677Orientation.signs 4 0x2194927491749741))).map Grid.toRows)
private def box27677_6_gram4_run0 : Option (Grid 12) := box27677_6_gram4_run0Rows.map Grid.ofRows
private theorem box27677_6_gram4_run0_eq : (box27677_6_gram3_left.bind (run row27677Orientation.signs 4 0x2194927491749741)) = box27677_6_gram4_run0 := by decide +kernel

private theorem box27677_6_gram4_run : box27677_6_gram3_left.bind (run row27677Orientation.signs 4 0x2194927491749741) = box27677_6_gram4_run0 :=
  box27677_6_gram4_run0_eq

def box27677_6_gram4 : Tree 12 := .close 4 0x2194927491749741
private theorem box27677_6_gram4_checked : box27677_6_gram4.checkToFrom row27677Orientation.signs (fun _ => false) box27677_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box27677_6_gram4_run (by decide +kernel)

private def box27677_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_6_gram3_right.bind (run row27677Orientation.signs 27 0x92b7b294b473b25352439742b371974173414321429092b72194b25397429132b37197419240324092b7b17491329741734142312130))).map Grid.toRows)
private def box27677_6_gram5_run0 : Option (Grid 12) := box27677_6_gram5_run0Rows.map Grid.ofRows
private theorem box27677_6_gram5_run0_eq : (box27677_6_gram3_right.bind (run row27677Orientation.signs 27 0x92b7b294b473b25352439742b371974173414321429092b72194b25397429132b37197419240324092b7b17491329741734142312130)) = box27677_6_gram5_run0 := by decide +kernel

private theorem box27677_6_gram5_run : box27677_6_gram3_right.bind (run row27677Orientation.signs 27 0x92b7b294b473b25352439742b371974173414321429092b72194b25397429132b37197419240324092b7b17491329741734142312130) = box27677_6_gram5_run0 :=
  box27677_6_gram5_run0_eq

def box27677_6_gram5 : Tree 12 := .close 27 0x92b7b294b473b25352439742b371974173414321429092b72194b25397429132b37197419240324092b7b17491329741734142312130
private theorem box27677_6_gram5_checked : box27677_6_gram5.checkToFrom row27677Orientation.signs (fun _ => false) box27677_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box27677_6_gram5_run (by decide +kernel)

def box27677_6_gram3 : Tree 12 := .split 23 0x92b7b253974291329240324092b797424231213092b77194b2535243214397429240324042312130324091434031 1 7 (-45414448168250) box27677_6_gram4 box27677_6_gram5
private theorem box27677_6_gram3_checked : box27677_6_gram3.checkToFrom row27677Orientation.signs (fun _ => false) box27677_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27677_6_gram3_run box27677_6_gram3_left_eq box27677_6_gram3_right_eq box27677_6_gram4_checked box27677_6_gram5_checked

def box27677_6_gram1 : Tree 12 := .split 9 0x974292b79742924092319230213091433240 3 4 (85536448378964) box27677_6_gram2 box27677_6_gram3
private theorem box27677_6_gram1_checked : box27677_6_gram1.checkToFrom row27677Orientation.signs (fun _ => false) box27677_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27677_6_gram1_run box27677_6_gram1_left_eq box27677_6_gram1_right_eq box27677_6_gram2_checked box27677_6_gram3_checked

private def box27677_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_6_gram0_right.bind (run row27677Orientation.signs 2 0x21304031))).map Grid.toRows)
private def box27677_6_gram6_run0 : Option (Grid 12) := box27677_6_gram6_run0Rows.map Grid.ofRows
private theorem box27677_6_gram6_run0_eq : (box27677_6_gram0_right.bind (run row27677Orientation.signs 2 0x21304031)) = box27677_6_gram6_run0 := by decide +kernel

private theorem box27677_6_gram6_run : box27677_6_gram0_right.bind (run row27677Orientation.signs 2 0x21304031) = box27677_6_gram6_run0 :=
  box27677_6_gram6_run0_eq

private def box27677_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_6_gram6_run0 0 0 1 7 (-100332104379002) false).map Grid.toRows)
private def box27677_6_gram6_left : Option (Grid 12) := box27677_6_gram6_leftRows.map Grid.ofRows
private theorem box27677_6_gram6_left_eq : splitChild? row27677Orientation.signs box27677_6_gram6_run0 0 0 1 7 (-100332104379002) false = box27677_6_gram6_left := by decide +kernel

private def box27677_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_6_gram6_run0 0 0 1 7 (-100332104379002) true).map Grid.toRows)
private def box27677_6_gram6_right : Option (Grid 12) := box27677_6_gram6_rightRows.map Grid.ofRows
private theorem box27677_6_gram6_right_eq : splitChild? row27677Orientation.signs box27677_6_gram6_run0 0 0 1 7 (-100332104379002) true = box27677_6_gram6_right := by decide +kernel

private def box27677_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_6_gram6_left.bind (run row27677Orientation.signs 4 0x3280807270418721))).map Grid.toRows)
private def box27677_6_gram7_run0 : Option (Grid 12) := box27677_6_gram7_run0Rows.map Grid.ofRows
private theorem box27677_6_gram7_run0_eq : (box27677_6_gram6_left.bind (run row27677Orientation.signs 4 0x3280807270418721)) = box27677_6_gram7_run0 := by decide +kernel

private theorem box27677_6_gram7_run : box27677_6_gram6_left.bind (run row27677Orientation.signs 4 0x3280807270418721) = box27677_6_gram7_run0 :=
  box27677_6_gram7_run0_eq

private def box27677_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_6_gram7_run0 0 0 3 4 (166094772451016) false).map Grid.toRows)
private def box27677_6_gram7_left : Option (Grid 12) := box27677_6_gram7_leftRows.map Grid.ofRows
private theorem box27677_6_gram7_left_eq : splitChild? row27677Orientation.signs box27677_6_gram7_run0 0 0 3 4 (166094772451016) false = box27677_6_gram7_left := by decide +kernel

private def box27677_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_6_gram7_run0 0 0 3 4 (166094772451016) true).map Grid.toRows)
private def box27677_6_gram7_right : Option (Grid 12) := box27677_6_gram7_rightRows.map Grid.ofRows
private theorem box27677_6_gram7_right_eq : splitChild? row27677Orientation.signs box27677_6_gram7_run0 0 0 3 4 (166094772451016) true = box27677_6_gram7_right := by decide +kernel

private def box27677_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_6_gram7_left.bind (run row27677Orientation.signs 12 0x874087208420807280427042843242312130704140313240))).map Grid.toRows)
private def box27677_6_gram8_run0 : Option (Grid 12) := box27677_6_gram8_run0Rows.map Grid.ofRows
private theorem box27677_6_gram8_run0_eq : (box27677_6_gram7_left.bind (run row27677Orientation.signs 12 0x874087208420807280427042843242312130704140313240)) = box27677_6_gram8_run0 := by decide +kernel

private theorem box27677_6_gram8_run : box27677_6_gram7_left.bind (run row27677Orientation.signs 12 0x874087208420807280427042843242312130704140313240) = box27677_6_gram8_run0 :=
  box27677_6_gram8_run0_eq

def box27677_6_gram8 : Tree 12 := .close 12 0x874087208420807280427042843242312130704140313240
private theorem box27677_6_gram8_checked : box27677_6_gram8.checkToFrom row27677Orientation.signs (fun _ => false) box27677_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box27677_6_gram8_run (by decide +kernel)

private def box27677_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_6_gram7_right.bind (run row27677Orientation.signs 8 0x31202184843232412130321021848432))).map Grid.toRows)
private def box27677_6_gram9_run0 : Option (Grid 12) := box27677_6_gram9_run0Rows.map Grid.ofRows
private theorem box27677_6_gram9_run0_eq : (box27677_6_gram7_right.bind (run row27677Orientation.signs 8 0x31202184843232412130321021848432)) = box27677_6_gram9_run0 := by decide +kernel

private theorem box27677_6_gram9_run : box27677_6_gram7_right.bind (run row27677Orientation.signs 8 0x31202184843232412130321021848432) = box27677_6_gram9_run0 :=
  box27677_6_gram9_run0_eq

def box27677_6_gram9 : Tree 12 := .close 8 0x31202184843232412130321021848432
private theorem box27677_6_gram9_checked : box27677_6_gram9.checkToFrom row27677Orientation.signs (fun _ => false) box27677_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box27677_6_gram9_run (by decide +kernel)

def box27677_6_gram7 : Tree 12 := .split 4 0x3280807270418721 3 4 (166094772451016) box27677_6_gram8 box27677_6_gram9
private theorem box27677_6_gram7_checked : box27677_6_gram7.checkToFrom row27677Orientation.signs (fun _ => false) box27677_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box27677_6_gram7_run box27677_6_gram7_left_eq box27677_6_gram7_right_eq box27677_6_gram8_checked box27677_6_gram9_checked

private theorem box27677_6_gram10_run : box27677_6_gram6_right.bind (run row27677Orientation.signs 0 0x0) = box27677_6_gram6_right :=
  run_from_zero row27677Orientation.signs 0 box27677_6_gram6_right

private def box27677_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_6_gram6_right 0 0 3 4 (166094772451016) false).map Grid.toRows)
private def box27677_6_gram10_left : Option (Grid 12) := box27677_6_gram10_leftRows.map Grid.ofRows
private theorem box27677_6_gram10_left_eq : splitChild? row27677Orientation.signs box27677_6_gram6_right 0 0 3 4 (166094772451016) false = box27677_6_gram10_left := by decide +kernel

private def box27677_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_6_gram6_right 0 0 3 4 (166094772451016) true).map Grid.toRows)
private def box27677_6_gram10_right : Option (Grid 12) := box27677_6_gram10_rightRows.map Grid.ofRows
private theorem box27677_6_gram10_right_eq : splitChild? row27677Orientation.signs box27677_6_gram6_right 0 0 3 4 (166094772451016) true = box27677_6_gram10_right := by decide +kernel

private def box27677_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_6_gram10_left.bind (run row27677Orientation.signs 19 0x42b992b7b493b473b2539243b372974273427341324142314321924092302130214332404031))).map Grid.toRows)
private def box27677_6_gram11_run0 : Option (Grid 12) := box27677_6_gram11_run0Rows.map Grid.ofRows
private theorem box27677_6_gram11_run0_eq : (box27677_6_gram10_left.bind (run row27677Orientation.signs 19 0x42b992b7b493b473b2539243b372974273427341324142314321924092302130214332404031)) = box27677_6_gram11_run0 := by decide +kernel

private theorem box27677_6_gram11_run : box27677_6_gram10_left.bind (run row27677Orientation.signs 19 0x42b992b7b493b473b2539243b372974273427341324142314321924092302130214332404031) = box27677_6_gram11_run0 :=
  box27677_6_gram11_run0_eq

def box27677_6_gram11 : Tree 12 := .close 19 0x42b992b7b493b473b2539243b372974273427341324142314321924092302130214332404031
private theorem box27677_6_gram11_checked : box27677_6_gram11.checkToFrom row27677Orientation.signs (fun _ => false) box27677_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box27677_6_gram11_run (by decide +kernel)

private def box27677_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_6_gram10_right.bind (run row27677Orientation.signs 8 0x31202184843232412130321021848432))).map Grid.toRows)
private def box27677_6_gram12_run0 : Option (Grid 12) := box27677_6_gram12_run0Rows.map Grid.ofRows
private theorem box27677_6_gram12_run0_eq : (box27677_6_gram10_right.bind (run row27677Orientation.signs 8 0x31202184843232412130321021848432)) = box27677_6_gram12_run0 := by decide +kernel

private theorem box27677_6_gram12_run : box27677_6_gram10_right.bind (run row27677Orientation.signs 8 0x31202184843232412130321021848432) = box27677_6_gram12_run0 :=
  box27677_6_gram12_run0_eq

def box27677_6_gram12 : Tree 12 := .close 8 0x31202184843232412130321021848432
private theorem box27677_6_gram12_checked : box27677_6_gram12.checkToFrom row27677Orientation.signs (fun _ => false) box27677_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box27677_6_gram12_run (by decide +kernel)

def box27677_6_gram10 : Tree 12 := .split 0 0x0 3 4 (166094772451016) box27677_6_gram11 box27677_6_gram12
private theorem box27677_6_gram10_checked : box27677_6_gram10.checkToFrom row27677Orientation.signs (fun _ => false) box27677_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box27677_6_gram10_run box27677_6_gram10_left_eq box27677_6_gram10_right_eq box27677_6_gram11_checked box27677_6_gram12_checked

def box27677_6_gram6 : Tree 12 := .split 2 0x21304031 1 7 (-100332104379002) box27677_6_gram7 box27677_6_gram10
private theorem box27677_6_gram6_checked : box27677_6_gram6.checkToFrom row27677Orientation.signs (fun _ => false) box27677_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27677_6_gram6_run box27677_6_gram6_left_eq box27677_6_gram6_right_eq box27677_6_gram7_checked box27677_6_gram10_checked

def box27677_6_gram0 : Tree 12 := .split 5 0xb2a7a287847243903280 3 4 (125815610414990) box27677_6_gram1 box27677_6_gram6
private theorem box27677_6_gram0_checked : box27677_6_gram0.checkToFrom row27677Orientation.signs (fun _ => false) box27677_6_start = true :=
  Tree.checkToFrom_split_eq box27677_6_gram0_run box27677_6_gram0_left_eq box27677_6_gram0_right_eq box27677_6_gram1_checked box27677_6_gram6_checked

def box27677_6 : CoherenceTree 12 := .box box27677_6_gram0

theorem box27677_6_checked : box27677_6.withAngles row27677Pattern row27677Orientation.signs row27677Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27677Pattern) (s := row27677Orientation.signs) (cuts := row27677Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27677_6_gram0)
    box27677_6_start_eq box27677_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
