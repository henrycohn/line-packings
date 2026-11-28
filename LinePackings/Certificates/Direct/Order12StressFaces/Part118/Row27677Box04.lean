module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27677Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27677Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27677 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27677_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27677Pattern row27677Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27677_4_start : Option (Grid 12) := box27677_4_startRows.map Grid.ofRows
private theorem box27677_4_start_eq : (some (angleStart row27677Pattern row27677Cuts (205265626766245, 205635062673177))) = box27677_4_start := by decide +kernel

private def box27677_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_4_start.bind (run row27677Orientation.signs 5 0xb2a7a287847243903280))).map Grid.toRows)
private def box27677_4_gram0_run0 : Option (Grid 12) := box27677_4_gram0_run0Rows.map Grid.ofRows
private theorem box27677_4_gram0_run0_eq : (box27677_4_start.bind (run row27677Orientation.signs 5 0xb2a7a287847243903280)) = box27677_4_gram0_run0 := by decide +kernel

private theorem box27677_4_gram0_run : box27677_4_start.bind (run row27677Orientation.signs 5 0xb2a7a287847243903280) = box27677_4_gram0_run0 :=
  box27677_4_gram0_run0_eq

private def box27677_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_4_gram0_run0 0 0 1 7 (-101004760933428) false).map Grid.toRows)
private def box27677_4_gram0_left : Option (Grid 12) := box27677_4_gram0_leftRows.map Grid.ofRows
private theorem box27677_4_gram0_left_eq : splitChild? row27677Orientation.signs box27677_4_gram0_run0 0 0 1 7 (-101004760933428) false = box27677_4_gram0_left := by decide +kernel

private def box27677_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_4_gram0_run0 0 0 1 7 (-101004760933428) true).map Grid.toRows)
private def box27677_4_gram0_right : Option (Grid 12) := box27677_4_gram0_rightRows.map Grid.ofRows
private theorem box27677_4_gram0_right_eq : splitChild? row27677Orientation.signs box27677_4_gram0_run0 0 0 1 7 (-101004760933428) true = box27677_4_gram0_right := by decide +kernel

private theorem box27677_4_gram1_run : box27677_4_gram0_left.bind (run row27677Orientation.signs 0 0x0) = box27677_4_gram0_left :=
  run_from_zero row27677Orientation.signs 0 box27677_4_gram0_left

private def box27677_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_4_gram0_left 0 0 3 4 (124692501956672) false).map Grid.toRows)
private def box27677_4_gram1_left : Option (Grid 12) := box27677_4_gram1_leftRows.map Grid.ofRows
private theorem box27677_4_gram1_left_eq : splitChild? row27677Orientation.signs box27677_4_gram0_left 0 0 3 4 (124692501956672) false = box27677_4_gram1_left := by decide +kernel

private def box27677_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_4_gram0_left 0 0 3 4 (124692501956672) true).map Grid.toRows)
private def box27677_4_gram1_right : Option (Grid 12) := box27677_4_gram1_rightRows.map Grid.ofRows
private theorem box27677_4_gram1_right_eq : splitChild? row27677Orientation.signs box27677_4_gram0_left 0 0 3 4 (124692501956672) true = box27677_4_gram1_right := by decide +kernel

private def box27677_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_4_gram1_left.bind (run row27677Orientation.signs 8 0x91749742924092319230213091433240))).map Grid.toRows)
private def box27677_4_gram2_run0 : Option (Grid 12) := box27677_4_gram2_run0Rows.map Grid.ofRows
private theorem box27677_4_gram2_run0_eq : (box27677_4_gram1_left.bind (run row27677Orientation.signs 8 0x91749742924092319230213091433240)) = box27677_4_gram2_run0 := by decide +kernel

private theorem box27677_4_gram2_run : box27677_4_gram1_left.bind (run row27677Orientation.signs 8 0x91749742924092319230213091433240) = box27677_4_gram2_run0 :=
  box27677_4_gram2_run0_eq

def box27677_4_gram2 : Tree 12 := .close 8 0x91749742924092319230213091433240
private theorem box27677_4_gram2_checked : box27677_4_gram2.checkToFrom row27677Orientation.signs (fun _ => false) box27677_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box27677_4_gram2_run (by decide +kernel)

private def box27677_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_4_gram1_right.bind (run row27677Orientation.signs 1 0x2130))).map Grid.toRows)
private def box27677_4_gram3_run0 : Option (Grid 12) := box27677_4_gram3_run0Rows.map Grid.ofRows
private theorem box27677_4_gram3_run0_eq : (box27677_4_gram1_right.bind (run row27677Orientation.signs 1 0x2130)) = box27677_4_gram3_run0 := by decide +kernel

private theorem box27677_4_gram3_run : box27677_4_gram1_right.bind (run row27677Orientation.signs 1 0x2130) = box27677_4_gram3_run0 :=
  box27677_4_gram3_run0_eq

private def box27677_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_4_gram3_run0 0 0 1 7 (-142554671436187) false).map Grid.toRows)
private def box27677_4_gram3_left : Option (Grid 12) := box27677_4_gram3_leftRows.map Grid.ofRows
private theorem box27677_4_gram3_left_eq : splitChild? row27677Orientation.signs box27677_4_gram3_run0 0 0 1 7 (-142554671436187) false = box27677_4_gram3_left := by decide +kernel

private def box27677_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_4_gram3_run0 0 0 1 7 (-142554671436187) true).map Grid.toRows)
private def box27677_4_gram3_right : Option (Grid 12) := box27677_4_gram3_rightRows.map Grid.ofRows
private theorem box27677_4_gram3_right_eq : splitChild? row27677Orientation.signs box27677_4_gram3_run0 0 0 1 7 (-142554671436187) true = box27677_4_gram3_right := by decide +kernel

private def box27677_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_4_gram3_left.bind (run row27677Orientation.signs 10 0x1083814280428432803232414321321021878721))).map Grid.toRows)
private def box27677_4_gram4_run0 : Option (Grid 12) := box27677_4_gram4_run0Rows.map Grid.ofRows
private theorem box27677_4_gram4_run0_eq : (box27677_4_gram3_left.bind (run row27677Orientation.signs 10 0x1083814280428432803232414321321021878721)) = box27677_4_gram4_run0 := by decide +kernel

private theorem box27677_4_gram4_run : box27677_4_gram3_left.bind (run row27677Orientation.signs 10 0x1083814280428432803232414321321021878721) = box27677_4_gram4_run0 :=
  box27677_4_gram4_run0_eq

def box27677_4_gram4 : Tree 12 := .close 10 0x1083814280428432803232414321321021878721
private theorem box27677_4_gram4_checked : box27677_4_gram4.checkToFrom row27677Orientation.signs (fun _ => false) box27677_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box27677_4_gram4_run (by decide +kernel)

private theorem box27677_4_gram5_run : box27677_4_gram3_right.bind (run row27677Orientation.signs 0 0x0) = box27677_4_gram3_right :=
  run_from_zero row27677Orientation.signs 0 box27677_4_gram3_right

private def box27677_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_4_gram3_right 0 0 3 4 (165163782314924) false).map Grid.toRows)
private def box27677_4_gram5_left : Option (Grid 12) := box27677_4_gram5_leftRows.map Grid.ofRows
private theorem box27677_4_gram5_left_eq : splitChild? row27677Orientation.signs box27677_4_gram3_right 0 0 3 4 (165163782314924) false = box27677_4_gram5_left := by decide +kernel

private def box27677_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_4_gram3_right 0 0 3 4 (165163782314924) true).map Grid.toRows)
private def box27677_4_gram5_right : Option (Grid 12) := box27677_4_gram5_rightRows.map Grid.ofRows
private theorem box27677_4_gram5_right_eq : splitChild? row27677Orientation.signs box27677_4_gram3_right 0 0 3 4 (165163782314924) true = box27677_4_gram5_right := by decide +kernel

private def box27677_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_4_gram5_left.bind (run row27677Orientation.signs 8 0x32717341324143212173214373413240))).map Grid.toRows)
private def box27677_4_gram6_run0 : Option (Grid 12) := box27677_4_gram6_run0Rows.map Grid.ofRows
private theorem box27677_4_gram6_run0_eq : (box27677_4_gram5_left.bind (run row27677Orientation.signs 8 0x32717341324143212173214373413240)) = box27677_4_gram6_run0 := by decide +kernel

private theorem box27677_4_gram6_run : box27677_4_gram5_left.bind (run row27677Orientation.signs 8 0x32717341324143212173214373413240) = box27677_4_gram6_run0 :=
  box27677_4_gram6_run0_eq

def box27677_4_gram6 : Tree 12 := .close 8 0x32717341324143212173214373413240
private theorem box27677_4_gram6_checked : box27677_4_gram6.checkToFrom row27677Orientation.signs (fun _ => false) box27677_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box27677_4_gram6_run (by decide +kernel)

private def box27677_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_4_gram5_right.bind (run row27677Orientation.signs 14 0x32102184849384323241423198402130321021848072843270414031))).map Grid.toRows)
private def box27677_4_gram7_run0 : Option (Grid 12) := box27677_4_gram7_run0Rows.map Grid.ofRows
private theorem box27677_4_gram7_run0_eq : (box27677_4_gram5_right.bind (run row27677Orientation.signs 14 0x32102184849384323241423198402130321021848072843270414031)) = box27677_4_gram7_run0 := by decide +kernel

private theorem box27677_4_gram7_run : box27677_4_gram5_right.bind (run row27677Orientation.signs 14 0x32102184849384323241423198402130321021848072843270414031) = box27677_4_gram7_run0 :=
  box27677_4_gram7_run0_eq

def box27677_4_gram7 : Tree 12 := .close 14 0x32102184849384323241423198402130321021848072843270414031
private theorem box27677_4_gram7_checked : box27677_4_gram7.checkToFrom row27677Orientation.signs (fun _ => false) box27677_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box27677_4_gram7_run (by decide +kernel)

def box27677_4_gram5 : Tree 12 := .split 0 0x0 3 4 (165163782314924) box27677_4_gram6 box27677_4_gram7
private theorem box27677_4_gram5_checked : box27677_4_gram5.checkToFrom row27677Orientation.signs (fun _ => false) box27677_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box27677_4_gram5_run box27677_4_gram5_left_eq box27677_4_gram5_right_eq box27677_4_gram6_checked box27677_4_gram7_checked

def box27677_4_gram3 : Tree 12 := .split 1 0x2130 1 7 (-142554671436187) box27677_4_gram4 box27677_4_gram5
private theorem box27677_4_gram3_checked : box27677_4_gram3.checkToFrom row27677Orientation.signs (fun _ => false) box27677_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27677_4_gram3_run box27677_4_gram3_left_eq box27677_4_gram3_right_eq box27677_4_gram4_checked box27677_4_gram5_checked

def box27677_4_gram1 : Tree 12 := .split 0 0x0 3 4 (124692501956672) box27677_4_gram2 box27677_4_gram3
private theorem box27677_4_gram1_checked : box27677_4_gram1.checkToFrom row27677Orientation.signs (fun _ => false) box27677_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27677_4_gram1_run box27677_4_gram1_left_eq box27677_4_gram1_right_eq box27677_4_gram2_checked box27677_4_gram3_checked

private theorem box27677_4_gram8_run : box27677_4_gram0_right.bind (run row27677Orientation.signs 0 0x0) = box27677_4_gram0_right :=
  run_from_zero row27677Orientation.signs 0 box27677_4_gram0_right

private def box27677_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_4_gram0_right 0 0 3 4 (124692501956672) false).map Grid.toRows)
private def box27677_4_gram8_left : Option (Grid 12) := box27677_4_gram8_leftRows.map Grid.ofRows
private theorem box27677_4_gram8_left_eq : splitChild? row27677Orientation.signs box27677_4_gram0_right 0 0 3 4 (124692501956672) false = box27677_4_gram8_left := by decide +kernel

private def box27677_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_4_gram0_right 0 0 3 4 (124692501956672) true).map Grid.toRows)
private def box27677_4_gram8_right : Option (Grid 12) := box27677_4_gram8_rightRows.map Grid.ofRows
private theorem box27677_4_gram8_right_eq : splitChild? row27677Orientation.signs box27677_4_gram0_right 0 0 3 4 (124692501956672) true = box27677_4_gram8_right := by decide +kernel

private def box27677_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_4_gram8_left.bind (run row27677Orientation.signs 9 0x974292b79742924092319230213091433240))).map Grid.toRows)
private def box27677_4_gram9_run0 : Option (Grid 12) := box27677_4_gram9_run0Rows.map Grid.ofRows
private theorem box27677_4_gram9_run0_eq : (box27677_4_gram8_left.bind (run row27677Orientation.signs 9 0x974292b79742924092319230213091433240)) = box27677_4_gram9_run0 := by decide +kernel

private theorem box27677_4_gram9_run : box27677_4_gram8_left.bind (run row27677Orientation.signs 9 0x974292b79742924092319230213091433240) = box27677_4_gram9_run0 :=
  box27677_4_gram9_run0_eq

private def box27677_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_4_gram9_run0 0 0 3 4 (84221221598420) false).map Grid.toRows)
private def box27677_4_gram9_left : Option (Grid 12) := box27677_4_gram9_leftRows.map Grid.ofRows
private theorem box27677_4_gram9_left_eq : splitChild? row27677Orientation.signs box27677_4_gram9_run0 0 0 3 4 (84221221598420) false = box27677_4_gram9_left := by decide +kernel

private def box27677_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_4_gram9_run0 0 0 3 4 (84221221598420) true).map Grid.toRows)
private def box27677_4_gram9_right : Option (Grid 12) := box27677_4_gram9_rightRows.map Grid.ofRows
private theorem box27677_4_gram9_right_eq : splitChild? row27677Orientation.signs box27677_4_gram9_run0 0 0 3 4 (84221221598420) true = box27677_4_gram9_right := by decide +kernel

private def box27677_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_4_gram9_left.bind (run row27677Orientation.signs 31 0x92b7b25352439742b3719741734142909240324092b77194b174b25352439143974254329741403143909240324092b7b275719452439143904340313240))).map Grid.toRows)
private def box27677_4_gram10_run0 : Option (Grid 12) := box27677_4_gram10_run0Rows.map Grid.ofRows
private theorem box27677_4_gram10_run0_eq : (box27677_4_gram9_left.bind (run row27677Orientation.signs 31 0x92b7b25352439742b3719741734142909240324092b77194b174b25352439143974254329741403143909240324092b7b275719452439143904340313240)) = box27677_4_gram10_run0 := by decide +kernel

private theorem box27677_4_gram10_run : box27677_4_gram9_left.bind (run row27677Orientation.signs 31 0x92b7b25352439742b3719741734142909240324092b77194b174b25352439143974254329741403143909240324092b7b275719452439143904340313240) = box27677_4_gram10_run0 :=
  box27677_4_gram10_run0_eq

def box27677_4_gram10 : Tree 12 := .close 31 0x92b7b25352439742b3719741734142909240324092b77194b174b25352439143974254329741403143909240324092b7b275719452439143904340313240
private theorem box27677_4_gram10_checked : box27677_4_gram10.checkToFrom row27677Orientation.signs (fun _ => false) box27677_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box27677_4_gram10_run (by decide +kernel)

private def box27677_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_4_gram9_right.bind (run row27677Orientation.signs 32 0xb29797b5b294b473b25395437543439297427342753254329541734132414231432142902130321092b72194b2535243914397429042543291329741432192403240213092b771942194b253524391439742913242314031432192403240213092b7b253524321439742423192403240213092b7914340313240))).map Grid.toRows)
private def box27677_4_gram11_run0 : Option (Grid 12) := box27677_4_gram11_run0Rows.map Grid.ofRows
private theorem box27677_4_gram11_run0_eq : (box27677_4_gram9_right.bind (run row27677Orientation.signs 32 0xb29797b5b294b473b25395437543439297427342753254329541734132414231432142902130321092b72194b2535243914397429042543291329741432192403240213092b771942194b253524391439742913242314031432192403240213092b7b253524321439742423192403240213092b7914340313240)) = box27677_4_gram11_run0 := by decide +kernel

private def box27677_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_4_gram11_run0.bind (run row27677Orientation.signs 29 0xb29797b5b294b473b25395437543439297427342753254329541734132414231432142902130321092b72194b253524391439742904254329132))).map Grid.toRows)
private def box27677_4_gram11_run32 : Option (Grid 12) := box27677_4_gram11_run32Rows.map Grid.ofRows
private theorem box27677_4_gram11_run32_eq : (box27677_4_gram11_run0.bind (run row27677Orientation.signs 29 0xb29797b5b294b473b25395437543439297427342753254329541734132414231432142902130321092b72194b253524391439742904254329132)) = box27677_4_gram11_run32 := by decide +kernel

private theorem box27677_4_gram11_run : box27677_4_gram9_right.bind (run row27677Orientation.signs 61 0xb29797b5b294b473b25395437543439297427342753254329541734132414231432142902130321092b72194b2535243914397429042543291329741432192403240213092b771942194b253524391439742913242314031432192403240213092b7b253524321439742423192403240213092b7914340313240) = box27677_4_gram11_run32 :=
  run_from_eq row27677Orientation.signs 32 29 0xb29797b5b294b473b25395437543439297427342753254329541734132414231432142902130321092b72194b2535243914397429042543291329741432192403240213092b771942194b253524391439742913242314031432192403240213092b7b253524321439742423192403240213092b7914340313240 box27677_4_gram11_run0_eq (box27677_4_gram11_run32_eq)

def box27677_4_gram11 : Tree 12 := .close 61 0xb29797b5b294b473b25395437543439297427342753254329541734132414231432142902130321092b72194b2535243914397429042543291329741432192403240213092b771942194b253524391439742913242314031432192403240213092b7b253524321439742423192403240213092b7914340313240
private theorem box27677_4_gram11_checked : box27677_4_gram11.checkToFrom row27677Orientation.signs (fun _ => false) box27677_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box27677_4_gram11_run (by decide +kernel)

def box27677_4_gram9 : Tree 12 := .split 9 0x974292b79742924092319230213091433240 3 4 (84221221598420) box27677_4_gram10 box27677_4_gram11
private theorem box27677_4_gram9_checked : box27677_4_gram9.checkToFrom row27677Orientation.signs (fun _ => false) box27677_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box27677_4_gram9_run box27677_4_gram9_left_eq box27677_4_gram9_right_eq box27677_4_gram10_checked box27677_4_gram11_checked

private def box27677_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_4_gram8_right.bind (run row27677Orientation.signs 1 0x2130))).map Grid.toRows)
private def box27677_4_gram12_run0 : Option (Grid 12) := box27677_4_gram12_run0Rows.map Grid.ofRows
private theorem box27677_4_gram12_run0_eq : (box27677_4_gram8_right.bind (run row27677Orientation.signs 1 0x2130)) = box27677_4_gram12_run0 := by decide +kernel

private theorem box27677_4_gram12_run : box27677_4_gram8_right.bind (run row27677Orientation.signs 1 0x2130) = box27677_4_gram12_run0 :=
  box27677_4_gram12_run0_eq

private def box27677_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_4_gram12_run0 0 0 1 7 (-59454850430669) false).map Grid.toRows)
private def box27677_4_gram12_left : Option (Grid 12) := box27677_4_gram12_leftRows.map Grid.ofRows
private theorem box27677_4_gram12_left_eq : splitChild? row27677Orientation.signs box27677_4_gram12_run0 0 0 1 7 (-59454850430669) false = box27677_4_gram12_left := by decide +kernel

private def box27677_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_4_gram12_run0 0 0 1 7 (-59454850430669) true).map Grid.toRows)
private def box27677_4_gram12_right : Option (Grid 12) := box27677_4_gram12_rightRows.map Grid.ofRows
private theorem box27677_4_gram12_right_eq : splitChild? row27677Orientation.signs box27677_4_gram12_run0 0 0 1 7 (-59454850430669) true = box27677_4_gram12_right := by decide +kernel

private theorem box27677_4_gram13_run : box27677_4_gram12_left.bind (run row27677Orientation.signs 0 0x0) = box27677_4_gram12_left :=
  run_from_zero row27677Orientation.signs 0 box27677_4_gram12_left

private def box27677_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_4_gram12_left 0 0 3 4 (165163782314924) false).map Grid.toRows)
private def box27677_4_gram13_left : Option (Grid 12) := box27677_4_gram13_leftRows.map Grid.ofRows
private theorem box27677_4_gram13_left_eq : splitChild? row27677Orientation.signs box27677_4_gram12_left 0 0 3 4 (165163782314924) false = box27677_4_gram13_left := by decide +kernel

private def box27677_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_4_gram12_left 0 0 3 4 (165163782314924) true).map Grid.toRows)
private def box27677_4_gram13_right : Option (Grid 12) := box27677_4_gram13_rightRows.map Grid.ofRows
private theorem box27677_4_gram13_right_eq : splitChild? row27677Orientation.signs box27677_4_gram12_left 0 0 3 4 (165163782314924) true = box27677_4_gram13_right := by decide +kernel

private def box27677_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_4_gram13_left.bind (run row27677Orientation.signs 20 0xb193b1739143b3727342b281b371734132414231432132402130b174b473b1732143734140313240))).map Grid.toRows)
private def box27677_4_gram14_run0 : Option (Grid 12) := box27677_4_gram14_run0Rows.map Grid.ofRows
private theorem box27677_4_gram14_run0_eq : (box27677_4_gram13_left.bind (run row27677Orientation.signs 20 0xb193b1739143b3727342b281b371734132414231432132402130b174b473b1732143734140313240)) = box27677_4_gram14_run0 := by decide +kernel

private theorem box27677_4_gram14_run : box27677_4_gram13_left.bind (run row27677Orientation.signs 20 0xb193b1739143b3727342b281b371734132414231432132402130b174b473b1732143734140313240) = box27677_4_gram14_run0 :=
  box27677_4_gram14_run0_eq

def box27677_4_gram14 : Tree 12 := .close 20 0xb193b1739143b3727342b281b371734132414231432132402130b174b473b1732143734140313240
private theorem box27677_4_gram14_checked : box27677_4_gram14.checkToFrom row27677Orientation.signs (fun _ => false) box27677_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box27677_4_gram14_run (by decide +kernel)

private def box27677_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_4_gram13_right.bind (run row27677Orientation.signs 6 0x312032412130321021848432))).map Grid.toRows)
private def box27677_4_gram15_run0 : Option (Grid 12) := box27677_4_gram15_run0Rows.map Grid.ofRows
private theorem box27677_4_gram15_run0_eq : (box27677_4_gram13_right.bind (run row27677Orientation.signs 6 0x312032412130321021848432)) = box27677_4_gram15_run0 := by decide +kernel

private theorem box27677_4_gram15_run : box27677_4_gram13_right.bind (run row27677Orientation.signs 6 0x312032412130321021848432) = box27677_4_gram15_run0 :=
  box27677_4_gram15_run0_eq

def box27677_4_gram15 : Tree 12 := .close 6 0x312032412130321021848432
private theorem box27677_4_gram15_checked : box27677_4_gram15.checkToFrom row27677Orientation.signs (fun _ => false) box27677_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box27677_4_gram15_run (by decide +kernel)

def box27677_4_gram13 : Tree 12 := .split 0 0x0 3 4 (165163782314924) box27677_4_gram14 box27677_4_gram15
private theorem box27677_4_gram13_checked : box27677_4_gram13.checkToFrom row27677Orientation.signs (fun _ => false) box27677_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box27677_4_gram13_run box27677_4_gram13_left_eq box27677_4_gram13_right_eq box27677_4_gram14_checked box27677_4_gram15_checked

private theorem box27677_4_gram16_run : box27677_4_gram12_right.bind (run row27677Orientation.signs 0 0x0) = box27677_4_gram12_right :=
  run_from_zero row27677Orientation.signs 0 box27677_4_gram12_right

private def box27677_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_4_gram12_right 0 0 3 4 (165163782314924) false).map Grid.toRows)
private def box27677_4_gram16_left : Option (Grid 12) := box27677_4_gram16_leftRows.map Grid.ofRows
private theorem box27677_4_gram16_left_eq : splitChild? row27677Orientation.signs box27677_4_gram12_right 0 0 3 4 (165163782314924) false = box27677_4_gram16_left := by decide +kernel

private def box27677_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_4_gram12_right 0 0 3 4 (165163782314924) true).map Grid.toRows)
private def box27677_4_gram16_right : Option (Grid 12) := box27677_4_gram16_rightRows.map Grid.ofRows
private theorem box27677_4_gram16_right_eq : splitChild? row27677Orientation.signs box27677_4_gram12_right 0 0 3 4 (165163782314924) true = box27677_4_gram16_right := by decide +kernel

private def box27677_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_4_gram16_left.bind (run row27677Orientation.signs 6 0x432121303241213021433240))).map Grid.toRows)
private def box27677_4_gram17_run0 : Option (Grid 12) := box27677_4_gram17_run0Rows.map Grid.ofRows
private theorem box27677_4_gram17_run0_eq : (box27677_4_gram16_left.bind (run row27677Orientation.signs 6 0x432121303241213021433240)) = box27677_4_gram17_run0 := by decide +kernel

private theorem box27677_4_gram17_run : box27677_4_gram16_left.bind (run row27677Orientation.signs 6 0x432121303241213021433240) = box27677_4_gram17_run0 :=
  box27677_4_gram17_run0_eq

def box27677_4_gram17 : Tree 12 := .close 6 0x432121303241213021433240
private theorem box27677_4_gram17_checked : box27677_4_gram17.checkToFrom row27677Orientation.signs (fun _ => false) box27677_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box27677_4_gram17_run (by decide +kernel)

private def box27677_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_4_gram16_right.bind (run row27677Orientation.signs 6 0x312032412130321021848432))).map Grid.toRows)
private def box27677_4_gram18_run0 : Option (Grid 12) := box27677_4_gram18_run0Rows.map Grid.ofRows
private theorem box27677_4_gram18_run0_eq : (box27677_4_gram16_right.bind (run row27677Orientation.signs 6 0x312032412130321021848432)) = box27677_4_gram18_run0 := by decide +kernel

private theorem box27677_4_gram18_run : box27677_4_gram16_right.bind (run row27677Orientation.signs 6 0x312032412130321021848432) = box27677_4_gram18_run0 :=
  box27677_4_gram18_run0_eq

def box27677_4_gram18 : Tree 12 := .close 6 0x312032412130321021848432
private theorem box27677_4_gram18_checked : box27677_4_gram18.checkToFrom row27677Orientation.signs (fun _ => false) box27677_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box27677_4_gram18_run (by decide +kernel)

def box27677_4_gram16 : Tree 12 := .split 0 0x0 3 4 (165163782314924) box27677_4_gram17 box27677_4_gram18
private theorem box27677_4_gram16_checked : box27677_4_gram16.checkToFrom row27677Orientation.signs (fun _ => false) box27677_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box27677_4_gram16_run box27677_4_gram16_left_eq box27677_4_gram16_right_eq box27677_4_gram17_checked box27677_4_gram18_checked

def box27677_4_gram12 : Tree 12 := .split 1 0x2130 1 7 (-59454850430669) box27677_4_gram13 box27677_4_gram16
private theorem box27677_4_gram12_checked : box27677_4_gram12.checkToFrom row27677Orientation.signs (fun _ => false) box27677_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box27677_4_gram12_run box27677_4_gram12_left_eq box27677_4_gram12_right_eq box27677_4_gram13_checked box27677_4_gram16_checked

def box27677_4_gram8 : Tree 12 := .split 0 0x0 3 4 (124692501956672) box27677_4_gram9 box27677_4_gram12
private theorem box27677_4_gram8_checked : box27677_4_gram8.checkToFrom row27677Orientation.signs (fun _ => false) box27677_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27677_4_gram8_run box27677_4_gram8_left_eq box27677_4_gram8_right_eq box27677_4_gram9_checked box27677_4_gram12_checked

def box27677_4_gram0 : Tree 12 := .split 5 0xb2a7a287847243903280 1 7 (-101004760933428) box27677_4_gram1 box27677_4_gram8
private theorem box27677_4_gram0_checked : box27677_4_gram0.checkToFrom row27677Orientation.signs (fun _ => false) box27677_4_start = true :=
  Tree.checkToFrom_split_eq box27677_4_gram0_run box27677_4_gram0_left_eq box27677_4_gram0_right_eq box27677_4_gram1_checked box27677_4_gram8_checked

def box27677_4 : CoherenceTree 12 := .box box27677_4_gram0

theorem box27677_4_checked : box27677_4.withAngles row27677Pattern row27677Orientation.signs row27677Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27677Pattern) (s := row27677Orientation.signs) (cuts := row27677Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27677_4_gram0)
    box27677_4_start_eq box27677_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
