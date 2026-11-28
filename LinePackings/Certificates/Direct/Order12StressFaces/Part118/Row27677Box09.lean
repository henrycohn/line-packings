module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27677Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27677Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27677 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27677_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27677Pattern row27677Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27677_9_start : Option (Grid 12) := box27677_9_startRows.map Grid.ofRows
private theorem box27677_9_start_eq : (some (angleStart row27677Pattern row27677Cuts (207112806300908, 207482242207841))) = box27677_9_start := by decide +kernel

private def box27677_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_9_start.bind (run row27677Orientation.signs 5 0x71828472439032802130))).map Grid.toRows)
private def box27677_9_gram0_run0 : Option (Grid 12) := box27677_9_gram0_run0Rows.map Grid.ofRows
private theorem box27677_9_gram0_run0_eq : (box27677_9_start.bind (run row27677Orientation.signs 5 0x71828472439032802130)) = box27677_9_gram0_run0 := by decide +kernel

private theorem box27677_9_gram0_run : box27677_9_start.bind (run row27677Orientation.signs 5 0x71828472439032802130) = box27677_9_gram0_run0 :=
  box27677_9_gram0_run0_eq

private def box27677_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_9_gram0_run0 0 0 3 4 (127510025313595) false).map Grid.toRows)
private def box27677_9_gram0_left : Option (Grid 12) := box27677_9_gram0_leftRows.map Grid.ofRows
private theorem box27677_9_gram0_left_eq : splitChild? row27677Orientation.signs box27677_9_gram0_run0 0 0 3 4 (127510025313595) false = box27677_9_gram0_left := by decide +kernel

private def box27677_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_9_gram0_run0 0 0 3 4 (127510025313595) true).map Grid.toRows)
private def box27677_9_gram0_right : Option (Grid 12) := box27677_9_gram0_rightRows.map Grid.ofRows
private theorem box27677_9_gram0_right_eq : splitChild? row27677Orientation.signs box27677_9_gram0_run0 0 0 3 4 (127510025313595) true = box27677_9_gram0_right := by decide +kernel

private def box27677_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_9_gram0_left.bind (run row27677Orientation.signs 4 0x9230213091433240))).map Grid.toRows)
private def box27677_9_gram1_run0 : Option (Grid 12) := box27677_9_gram1_run0Rows.map Grid.ofRows
private theorem box27677_9_gram1_run0_eq : (box27677_9_gram0_left.bind (run row27677Orientation.signs 4 0x9230213091433240)) = box27677_9_gram1_run0 := by decide +kernel

private theorem box27677_9_gram1_run : box27677_9_gram0_left.bind (run row27677Orientation.signs 4 0x9230213091433240) = box27677_9_gram1_run0 :=
  box27677_9_gram1_run0_eq

private def box27677_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_9_gram1_run0 0 0 1 7 (-99105104960547) false).map Grid.toRows)
private def box27677_9_gram1_left : Option (Grid 12) := box27677_9_gram1_leftRows.map Grid.ofRows
private theorem box27677_9_gram1_left_eq : splitChild? row27677Orientation.signs box27677_9_gram1_run0 0 0 1 7 (-99105104960547) false = box27677_9_gram1_left := by decide +kernel

private def box27677_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_9_gram1_run0 0 0 1 7 (-99105104960547) true).map Grid.toRows)
private def box27677_9_gram1_right : Option (Grid 12) := box27677_9_gram1_rightRows.map Grid.ofRows
private theorem box27677_9_gram1_right_eq : splitChild? row27677Orientation.signs box27677_9_gram1_run0 0 0 1 7 (-99105104960547) true = box27677_9_gram1_right := by decide +kernel

private theorem box27677_9_gram2_run : box27677_9_gram1_left.bind (run row27677Orientation.signs 0 0x0) = box27677_9_gram1_left :=
  run_from_zero row27677Orientation.signs 0 box27677_9_gram1_left

private def box27677_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_9_gram1_left 0 0 3 4 (87523916866472) false).map Grid.toRows)
private def box27677_9_gram2_left : Option (Grid 12) := box27677_9_gram2_leftRows.map Grid.ofRows
private theorem box27677_9_gram2_left_eq : splitChild? row27677Orientation.signs box27677_9_gram1_left 0 0 3 4 (87523916866472) false = box27677_9_gram2_left := by decide +kernel

private def box27677_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_9_gram1_left 0 0 3 4 (87523916866472) true).map Grid.toRows)
private def box27677_9_gram2_right : Option (Grid 12) := box27677_9_gram2_rightRows.map Grid.ofRows
private theorem box27677_9_gram2_right_eq : splitChild? row27677Orientation.signs box27677_9_gram1_left 0 0 3 4 (87523916866472) true = box27677_9_gram2_right := by decide +kernel

private def box27677_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_9_gram2_left.bind (run row27677Orientation.signs 4 0x2075524375415431))).map Grid.toRows)
private def box27677_9_gram3_run0 : Option (Grid 12) := box27677_9_gram3_run0Rows.map Grid.ofRows
private theorem box27677_9_gram3_run0_eq : (box27677_9_gram2_left.bind (run row27677Orientation.signs 4 0x2075524375415431)) = box27677_9_gram3_run0 := by decide +kernel

private theorem box27677_9_gram3_run : box27677_9_gram2_left.bind (run row27677Orientation.signs 4 0x2075524375415431) = box27677_9_gram3_run0 :=
  box27677_9_gram3_run0_eq

def box27677_9_gram3 : Tree 12 := .close 4 0x2075524375415431
private theorem box27677_9_gram3_checked : box27677_9_gram3.checkToFrom row27677Orientation.signs (fun _ => false) box27677_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box27677_9_gram3_run (by decide +kernel)

private def box27677_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_9_gram2_right.bind (run row27677Orientation.signs 5 0x91749742924092314031))).map Grid.toRows)
private def box27677_9_gram4_run0 : Option (Grid 12) := box27677_9_gram4_run0Rows.map Grid.ofRows
private theorem box27677_9_gram4_run0_eq : (box27677_9_gram2_right.bind (run row27677Orientation.signs 5 0x91749742924092314031)) = box27677_9_gram4_run0 := by decide +kernel

private theorem box27677_9_gram4_run : box27677_9_gram2_right.bind (run row27677Orientation.signs 5 0x91749742924092314031) = box27677_9_gram4_run0 :=
  box27677_9_gram4_run0_eq

def box27677_9_gram4 : Tree 12 := .close 5 0x91749742924092314031
private theorem box27677_9_gram4_checked : box27677_9_gram4.checkToFrom row27677Orientation.signs (fun _ => false) box27677_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box27677_9_gram4_run (by decide +kernel)

def box27677_9_gram2 : Tree 12 := .split 0 0x0 3 4 (87523916866472) box27677_9_gram3 box27677_9_gram4
private theorem box27677_9_gram2_checked : box27677_9_gram2.checkToFrom row27677Orientation.signs (fun _ => false) box27677_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27677_9_gram2_run box27677_9_gram2_left_eq box27677_9_gram2_right_eq box27677_9_gram3_checked box27677_9_gram4_checked

private theorem box27677_9_gram5_run : box27677_9_gram1_right.bind (run row27677Orientation.signs 0 0x0) = box27677_9_gram1_right :=
  run_from_zero row27677Orientation.signs 0 box27677_9_gram1_right

private def box27677_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_9_gram1_right 0 0 3 4 (87523916866472) false).map Grid.toRows)
private def box27677_9_gram5_left : Option (Grid 12) := box27677_9_gram5_leftRows.map Grid.ofRows
private theorem box27677_9_gram5_left_eq : splitChild? row27677Orientation.signs box27677_9_gram1_right 0 0 3 4 (87523916866472) false = box27677_9_gram5_left := by decide +kernel

private def box27677_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_9_gram1_right 0 0 3 4 (87523916866472) true).map Grid.toRows)
private def box27677_9_gram5_right : Option (Grid 12) := box27677_9_gram5_rightRows.map Grid.ofRows
private theorem box27677_9_gram5_right_eq : splitChild? row27677Orientation.signs box27677_9_gram1_right 0 0 3 4 (87523916866472) true = box27677_9_gram5_right := by decide +kernel

private def box27677_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_9_gram5_left.bind (run row27677Orientation.signs 32 0x92b7b294b473b2539742b371974173414290924092b77194b25352439742b371974173414031439042909240324092b7b2757194b17452439143904397429741403143909240324092b7b27571945243914397429741403143909240324092b7b275719491439043974297414031439092409243524391435431923140313240))).map Grid.toRows)
private def box27677_9_gram6_run0 : Option (Grid 12) := box27677_9_gram6_run0Rows.map Grid.ofRows
private theorem box27677_9_gram6_run0_eq : (box27677_9_gram5_left.bind (run row27677Orientation.signs 32 0x92b7b294b473b2539742b371974173414290924092b77194b25352439742b371974173414031439042909240324092b7b2757194b17452439143904397429741403143909240324092b7b27571945243914397429741403143909240324092b7b275719491439043974297414031439092409243524391435431923140313240)) = box27677_9_gram6_run0 := by decide +kernel

private def box27677_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_9_gram6_run0.bind (run row27677Orientation.signs 32 0x92b7b294b473b2539742b371974173414290924092b77194b25352439742b371974173414031439042909240324092b7b2757194b17452439143904397429741))).map Grid.toRows)
private def box27677_9_gram6_run32 : Option (Grid 12) := box27677_9_gram6_run32Rows.map Grid.ofRows
private theorem box27677_9_gram6_run32_eq : (box27677_9_gram6_run0.bind (run row27677Orientation.signs 32 0x92b7b294b473b2539742b371974173414290924092b77194b25352439742b371974173414031439042909240324092b7b2757194b17452439143904397429741)) = box27677_9_gram6_run32 := by decide +kernel

private theorem box27677_9_gram6_run : box27677_9_gram5_left.bind (run row27677Orientation.signs 64 0x92b7b294b473b2539742b371974173414290924092b77194b25352439742b371974173414031439042909240324092b7b2757194b17452439143904397429741403143909240324092b7b27571945243914397429741403143909240324092b7b275719491439043974297414031439092409243524391435431923140313240) = box27677_9_gram6_run32 :=
  run_from_eq row27677Orientation.signs 32 32 0x92b7b294b473b2539742b371974173414290924092b77194b25352439742b371974173414031439042909240324092b7b2757194b17452439143904397429741403143909240324092b7b27571945243914397429741403143909240324092b7b275719491439043974297414031439092409243524391435431923140313240 box27677_9_gram6_run0_eq (box27677_9_gram6_run32_eq)

def box27677_9_gram6 : Tree 12 := .close 64 0x92b7b294b473b2539742b371974173414290924092b77194b25352439742b371974173414031439042909240324092b7b2757194b17452439143904397429741403143909240324092b7b27571945243914397429741403143909240324092b7b275719491439043974297414031439092409243524391435431923140313240
private theorem box27677_9_gram6_checked : box27677_9_gram6.checkToFrom row27677Orientation.signs (fun _ => false) box27677_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box27677_9_gram6_run (by decide +kernel)

private def box27677_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_9_gram5_right.bind (run row27677Orientation.signs 19 0x7194b17497429240324092b7b2a7a28771949742423121309240324091438742843292314031))).map Grid.toRows)
private def box27677_9_gram7_run0 : Option (Grid 12) := box27677_9_gram7_run0Rows.map Grid.ofRows
private theorem box27677_9_gram7_run0_eq : (box27677_9_gram5_right.bind (run row27677Orientation.signs 19 0x7194b17497429240324092b7b2a7a28771949742423121309240324091438742843292314031)) = box27677_9_gram7_run0 := by decide +kernel

private theorem box27677_9_gram7_run : box27677_9_gram5_right.bind (run row27677Orientation.signs 19 0x7194b17497429240324092b7b2a7a28771949742423121309240324091438742843292314031) = box27677_9_gram7_run0 :=
  box27677_9_gram7_run0_eq

private def box27677_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_9_gram7_run0 0 0 1 7 (-52379075704446) false).map Grid.toRows)
private def box27677_9_gram7_left : Option (Grid 12) := box27677_9_gram7_leftRows.map Grid.ofRows
private theorem box27677_9_gram7_left_eq : splitChild? row27677Orientation.signs box27677_9_gram7_run0 0 0 1 7 (-52379075704446) false = box27677_9_gram7_left := by decide +kernel

private def box27677_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_9_gram7_run0 0 0 1 7 (-52379075704446) true).map Grid.toRows)
private def box27677_9_gram7_right : Option (Grid 12) := box27677_9_gram7_rightRows.map Grid.ofRows
private theorem box27677_9_gram7_right_eq : splitChild? row27677Orientation.signs box27677_9_gram7_run0 0 0 1 7 (-52379075704446) true = box27677_9_gram7_right := by decide +kernel

private def box27677_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_9_gram7_left.bind (run row27677Orientation.signs 11 0x92b7b2949274b473b2535243b3719741734142312130))).map Grid.toRows)
private def box27677_9_gram8_run0 : Option (Grid 12) := box27677_9_gram8_run0Rows.map Grid.ofRows
private theorem box27677_9_gram8_run0_eq : (box27677_9_gram7_left.bind (run row27677Orientation.signs 11 0x92b7b2949274b473b2535243b3719741734142312130)) = box27677_9_gram8_run0 := by decide +kernel

private theorem box27677_9_gram8_run : box27677_9_gram7_left.bind (run row27677Orientation.signs 11 0x92b7b2949274b473b2535243b3719741734142312130) = box27677_9_gram8_run0 :=
  box27677_9_gram8_run0_eq

def box27677_9_gram8 : Tree 12 := .close 11 0x92b7b2949274b473b2535243b3719741734142312130
private theorem box27677_9_gram8_checked : box27677_9_gram8.checkToFrom row27677Orientation.signs (fun _ => false) box27677_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box27677_9_gram8_run (by decide +kernel)

private def box27677_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_9_gram7_right.bind (run row27677Orientation.signs 1 0xb174))).map Grid.toRows)
private def box27677_9_gram9_run0 : Option (Grid 12) := box27677_9_gram9_run0Rows.map Grid.ofRows
private theorem box27677_9_gram9_run0_eq : (box27677_9_gram7_right.bind (run row27677Orientation.signs 1 0xb174)) = box27677_9_gram9_run0 := by decide +kernel

private theorem box27677_9_gram9_run : box27677_9_gram7_right.bind (run row27677Orientation.signs 1 0xb174) = box27677_9_gram9_run0 :=
  box27677_9_gram9_run0_eq

private def box27677_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_9_gram9_run0 0 0 3 4 (107516971090033) false).map Grid.toRows)
private def box27677_9_gram9_left : Option (Grid 12) := box27677_9_gram9_leftRows.map Grid.ofRows
private theorem box27677_9_gram9_left_eq : splitChild? row27677Orientation.signs box27677_9_gram9_run0 0 0 3 4 (107516971090033) false = box27677_9_gram9_left := by decide +kernel

private def box27677_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_9_gram9_run0 0 0 3 4 (107516971090033) true).map Grid.toRows)
private def box27677_9_gram9_right : Option (Grid 12) := box27677_9_gram9_rightRows.map Grid.ofRows
private theorem box27677_9_gram9_right_eq : splitChild? row27677Orientation.signs box27677_9_gram9_run0 0 0 3 4 (107516971090033) true = box27677_9_gram9_right := by decide +kernel

private def box27677_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_9_gram9_left.bind (run row27677Orientation.signs 23 0x429092b7b294b25352439742974142313240213092b7b394b4735273b2535243914373425432b371734140313240))).map Grid.toRows)
private def box27677_9_gram10_run0 : Option (Grid 12) := box27677_9_gram10_run0Rows.map Grid.ofRows
private theorem box27677_9_gram10_run0_eq : (box27677_9_gram9_left.bind (run row27677Orientation.signs 23 0x429092b7b294b25352439742974142313240213092b7b394b4735273b2535243914373425432b371734140313240)) = box27677_9_gram10_run0 := by decide +kernel

private theorem box27677_9_gram10_run : box27677_9_gram9_left.bind (run row27677Orientation.signs 23 0x429092b7b294b25352439742974142313240213092b7b394b4735273b2535243914373425432b371734140313240) = box27677_9_gram10_run0 :=
  box27677_9_gram10_run0_eq

def box27677_9_gram10 : Tree 12 := .close 23 0x429092b7b294b25352439742974142313240213092b7b394b4735273b2535243914373425432b371734140313240
private theorem box27677_9_gram10_checked : box27677_9_gram10.checkToFrom row27677Orientation.signs (fun _ => false) box27677_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box27677_9_gram10_run (by decide +kernel)

private def box27677_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_9_gram9_right.bind (run row27677Orientation.signs 13 0x92b79742423192402130321092b7219491439043974242314031))).map Grid.toRows)
private def box27677_9_gram11_run0 : Option (Grid 12) := box27677_9_gram11_run0Rows.map Grid.ofRows
private theorem box27677_9_gram11_run0_eq : (box27677_9_gram9_right.bind (run row27677Orientation.signs 13 0x92b79742423192402130321092b7219491439043974242314031)) = box27677_9_gram11_run0 := by decide +kernel

private theorem box27677_9_gram11_run : box27677_9_gram9_right.bind (run row27677Orientation.signs 13 0x92b79742423192402130321092b7219491439043974242314031) = box27677_9_gram11_run0 :=
  box27677_9_gram11_run0_eq

def box27677_9_gram11 : Tree 12 := .close 13 0x92b79742423192402130321092b7219491439043974242314031
private theorem box27677_9_gram11_checked : box27677_9_gram11.checkToFrom row27677Orientation.signs (fun _ => false) box27677_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box27677_9_gram11_run (by decide +kernel)

def box27677_9_gram9 : Tree 12 := .split 1 0xb174 3 4 (107516971090033) box27677_9_gram10 box27677_9_gram11
private theorem box27677_9_gram9_checked : box27677_9_gram9.checkToFrom row27677Orientation.signs (fun _ => false) box27677_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box27677_9_gram9_run box27677_9_gram9_left_eq box27677_9_gram9_right_eq box27677_9_gram10_checked box27677_9_gram11_checked

def box27677_9_gram7 : Tree 12 := .split 19 0x7194b17497429240324092b7b2a7a28771949742423121309240324091438742843292314031 1 7 (-52379075704446) box27677_9_gram8 box27677_9_gram9
private theorem box27677_9_gram7_checked : box27677_9_gram7.checkToFrom row27677Orientation.signs (fun _ => false) box27677_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box27677_9_gram7_run box27677_9_gram7_left_eq box27677_9_gram7_right_eq box27677_9_gram8_checked box27677_9_gram9_checked

def box27677_9_gram5 : Tree 12 := .split 0 0x0 3 4 (87523916866472) box27677_9_gram6 box27677_9_gram7
private theorem box27677_9_gram5_checked : box27677_9_gram5.checkToFrom row27677Orientation.signs (fun _ => false) box27677_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27677_9_gram5_run box27677_9_gram5_left_eq box27677_9_gram5_right_eq box27677_9_gram6_checked box27677_9_gram7_checked

def box27677_9_gram1 : Tree 12 := .split 4 0x9230213091433240 1 7 (-99105104960547) box27677_9_gram2 box27677_9_gram5
private theorem box27677_9_gram1_checked : box27677_9_gram1.checkToFrom row27677Orientation.signs (fun _ => false) box27677_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27677_9_gram1_run box27677_9_gram1_left_eq box27677_9_gram1_right_eq box27677_9_gram2_checked box27677_9_gram5_checked

private theorem box27677_9_gram12_run : box27677_9_gram0_right.bind (run row27677Orientation.signs 0 0x0) = box27677_9_gram0_right :=
  run_from_zero row27677Orientation.signs 0 box27677_9_gram0_right

private def box27677_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_9_gram0_right 0 0 1 7 (-99105104960547) false).map Grid.toRows)
private def box27677_9_gram12_left : Option (Grid 12) := box27677_9_gram12_leftRows.map Grid.ofRows
private theorem box27677_9_gram12_left_eq : splitChild? row27677Orientation.signs box27677_9_gram0_right 0 0 1 7 (-99105104960547) false = box27677_9_gram12_left := by decide +kernel

private def box27677_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_9_gram0_right 0 0 1 7 (-99105104960547) true).map Grid.toRows)
private def box27677_9_gram12_right : Option (Grid 12) := box27677_9_gram12_rightRows.map Grid.ofRows
private theorem box27677_9_gram12_right_eq : splitChild? row27677Orientation.signs box27677_9_gram0_right 0 0 1 7 (-99105104960547) true = box27677_9_gram12_right := by decide +kernel

private theorem box27677_9_gram13_run : box27677_9_gram12_left.bind (run row27677Orientation.signs 0 0x0) = box27677_9_gram12_left :=
  run_from_zero row27677Orientation.signs 0 box27677_9_gram12_left

private def box27677_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_9_gram12_left 0 0 3 4 (167496133760718) false).map Grid.toRows)
private def box27677_9_gram13_left : Option (Grid 12) := box27677_9_gram13_leftRows.map Grid.ofRows
private theorem box27677_9_gram13_left_eq : splitChild? row27677Orientation.signs box27677_9_gram12_left 0 0 3 4 (167496133760718) false = box27677_9_gram13_left := by decide +kernel

private def box27677_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_9_gram12_left 0 0 3 4 (167496133760718) true).map Grid.toRows)
private def box27677_9_gram13_right : Option (Grid 12) := box27677_9_gram13_rightRows.map Grid.ofRows
private theorem box27677_9_gram13_right_eq : splitChild? row27677Orientation.signs box27677_9_gram12_left 0 0 3 4 (167496133760718) true = box27677_9_gram13_right := by decide +kernel

private def box27677_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_9_gram13_left.bind (run row27677Orientation.signs 15 0x321032942194927492314231974092302130974132409140914370414031))).map Grid.toRows)
private def box27677_9_gram14_run0 : Option (Grid 12) := box27677_9_gram14_run0Rows.map Grid.ofRows
private theorem box27677_9_gram14_run0_eq : (box27677_9_gram13_left.bind (run row27677Orientation.signs 15 0x321032942194927492314231974092302130974132409140914370414031)) = box27677_9_gram14_run0 := by decide +kernel

private theorem box27677_9_gram14_run : box27677_9_gram13_left.bind (run row27677Orientation.signs 15 0x321032942194927492314231974092302130974132409140914370414031) = box27677_9_gram14_run0 :=
  box27677_9_gram14_run0_eq

def box27677_9_gram14 : Tree 12 := .close 15 0x321032942194927492314231974092302130974132409140914370414031
private theorem box27677_9_gram14_checked : box27677_9_gram14.checkToFrom row27677Orientation.signs (fun _ => false) box27677_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box27677_9_gram14_run (by decide +kernel)

private def box27677_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_9_gram13_right.bind (run row27677Orientation.signs 21 0x827187418421213032102184849371828432423198402130321021872184807287428042843270414031))).map Grid.toRows)
private def box27677_9_gram15_run0 : Option (Grid 12) := box27677_9_gram15_run0Rows.map Grid.ofRows
private theorem box27677_9_gram15_run0_eq : (box27677_9_gram13_right.bind (run row27677Orientation.signs 21 0x827187418421213032102184849371828432423198402130321021872184807287428042843270414031)) = box27677_9_gram15_run0 := by decide +kernel

private theorem box27677_9_gram15_run : box27677_9_gram13_right.bind (run row27677Orientation.signs 21 0x827187418421213032102184849371828432423198402130321021872184807287428042843270414031) = box27677_9_gram15_run0 :=
  box27677_9_gram15_run0_eq

def box27677_9_gram15 : Tree 12 := .close 21 0x827187418421213032102184849371828432423198402130321021872184807287428042843270414031
private theorem box27677_9_gram15_checked : box27677_9_gram15.checkToFrom row27677Orientation.signs (fun _ => false) box27677_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box27677_9_gram15_run (by decide +kernel)

def box27677_9_gram13 : Tree 12 := .split 0 0x0 3 4 (167496133760718) box27677_9_gram14 box27677_9_gram15
private theorem box27677_9_gram13_checked : box27677_9_gram13.checkToFrom row27677Orientation.signs (fun _ => false) box27677_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box27677_9_gram13_run box27677_9_gram13_left_eq box27677_9_gram13_right_eq box27677_9_gram14_checked box27677_9_gram15_checked

private theorem box27677_9_gram16_run : box27677_9_gram12_right.bind (run row27677Orientation.signs 0 0x0) = box27677_9_gram12_right :=
  run_from_zero row27677Orientation.signs 0 box27677_9_gram12_right

private def box27677_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_9_gram12_right 0 0 3 4 (167496133760718) false).map Grid.toRows)
private def box27677_9_gram16_left : Option (Grid 12) := box27677_9_gram16_leftRows.map Grid.ofRows
private theorem box27677_9_gram16_left_eq : splitChild? row27677Orientation.signs box27677_9_gram12_right 0 0 3 4 (167496133760718) false = box27677_9_gram16_left := by decide +kernel

private def box27677_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_9_gram12_right 0 0 3 4 (167496133760718) true).map Grid.toRows)
private def box27677_9_gram16_right : Option (Grid 12) := box27677_9_gram16_rightRows.map Grid.ofRows
private theorem box27677_9_gram16_right_eq : splitChild? row27677Orientation.signs box27677_9_gram12_right 0 0 3 4 (167496133760718) true = box27677_9_gram16_right := by decide +kernel

private def box27677_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_9_gram16_left.bind (run row27677Orientation.signs 24 0x913232412130321092b7b2a7a28791432143974287428432324143219240324092314231923021302143324091404031))).map Grid.toRows)
private def box27677_9_gram17_run0 : Option (Grid 12) := box27677_9_gram17_run0Rows.map Grid.ofRows
private theorem box27677_9_gram17_run0_eq : (box27677_9_gram16_left.bind (run row27677Orientation.signs 24 0x913232412130321092b7b2a7a28791432143974287428432324143219240324092314231923021302143324091404031)) = box27677_9_gram17_run0 := by decide +kernel

private theorem box27677_9_gram17_run : box27677_9_gram16_left.bind (run row27677Orientation.signs 24 0x913232412130321092b7b2a7a28791432143974287428432324143219240324092314231923021302143324091404031) = box27677_9_gram17_run0 :=
  box27677_9_gram17_run0_eq

def box27677_9_gram17 : Tree 12 := .close 24 0x913232412130321092b7b2a7a28791432143974287428432324143219240324092314231923021302143324091404031
private theorem box27677_9_gram17_checked : box27677_9_gram17.checkToFrom row27677Orientation.signs (fun _ => false) box27677_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box27677_9_gram17_run (by decide +kernel)

private def box27677_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_9_gram16_right.bind (run row27677Orientation.signs 14 0x31202184843232414231432121303210218484322130321021848432))).map Grid.toRows)
private def box27677_9_gram18_run0 : Option (Grid 12) := box27677_9_gram18_run0Rows.map Grid.ofRows
private theorem box27677_9_gram18_run0_eq : (box27677_9_gram16_right.bind (run row27677Orientation.signs 14 0x31202184843232414231432121303210218484322130321021848432)) = box27677_9_gram18_run0 := by decide +kernel

private theorem box27677_9_gram18_run : box27677_9_gram16_right.bind (run row27677Orientation.signs 14 0x31202184843232414231432121303210218484322130321021848432) = box27677_9_gram18_run0 :=
  box27677_9_gram18_run0_eq

def box27677_9_gram18 : Tree 12 := .close 14 0x31202184843232414231432121303210218484322130321021848432
private theorem box27677_9_gram18_checked : box27677_9_gram18.checkToFrom row27677Orientation.signs (fun _ => false) box27677_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box27677_9_gram18_run (by decide +kernel)

def box27677_9_gram16 : Tree 12 := .split 0 0x0 3 4 (167496133760718) box27677_9_gram17 box27677_9_gram18
private theorem box27677_9_gram16_checked : box27677_9_gram16.checkToFrom row27677Orientation.signs (fun _ => false) box27677_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box27677_9_gram16_run box27677_9_gram16_left_eq box27677_9_gram16_right_eq box27677_9_gram17_checked box27677_9_gram18_checked

def box27677_9_gram12 : Tree 12 := .split 0 0x0 1 7 (-99105104960547) box27677_9_gram13 box27677_9_gram16
private theorem box27677_9_gram12_checked : box27677_9_gram12.checkToFrom row27677Orientation.signs (fun _ => false) box27677_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27677_9_gram12_run box27677_9_gram12_left_eq box27677_9_gram12_right_eq box27677_9_gram13_checked box27677_9_gram16_checked

def box27677_9_gram0 : Tree 12 := .split 5 0x71828472439032802130 3 4 (127510025313595) box27677_9_gram1 box27677_9_gram12
private theorem box27677_9_gram0_checked : box27677_9_gram0.checkToFrom row27677Orientation.signs (fun _ => false) box27677_9_start = true :=
  Tree.checkToFrom_split_eq box27677_9_gram0_run box27677_9_gram0_left_eq box27677_9_gram0_right_eq box27677_9_gram1_checked box27677_9_gram12_checked

def box27677_9 : CoherenceTree 12 := .box box27677_9_gram0

theorem box27677_9_checked : box27677_9.withAngles row27677Pattern row27677Orientation.signs row27677Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27677Pattern) (s := row27677Orientation.signs) (cuts := row27677Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27677_9_gram0)
    box27677_9_start_eq box27677_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
