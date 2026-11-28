module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27677Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27677Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27677 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27677_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27677Pattern row27677Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27677_15_start : Option (Grid 12) := box27677_15_startRows.map Grid.ofRows
private theorem box27677_15_start_eq : (some (angleStart row27677Pattern row27677Cuts (209329421742506, 209698857649439))) = box27677_15_start := by decide +kernel

private def box27677_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_start.bind (run row27677Orientation.signs 9 0x2130a3b55263a38273827182847243903280))).map Grid.toRows)
private def box27677_15_gram0_run0 : Option (Grid 12) := box27677_15_gram0_run0Rows.map Grid.ofRows
private theorem box27677_15_gram0_run0_eq : (box27677_15_start.bind (run row27677Orientation.signs 9 0x2130a3b55263a38273827182847243903280)) = box27677_15_gram0_run0 := by decide +kernel

private theorem box27677_15_gram0_run : box27677_15_start.bind (run row27677Orientation.signs 9 0x2130a3b55263a38273827182847243903280) = box27677_15_gram0_run0 :=
  box27677_15_gram0_run0_eq

private def box27677_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_15_gram0_run0 0 0 3 4 (130934955505239) false).map Grid.toRows)
private def box27677_15_gram0_left : Option (Grid 12) := box27677_15_gram0_leftRows.map Grid.ofRows
private theorem box27677_15_gram0_left_eq : splitChild? row27677Orientation.signs box27677_15_gram0_run0 0 0 3 4 (130934955505239) false = box27677_15_gram0_left := by decide +kernel

private def box27677_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_15_gram0_run0 0 0 3 4 (130934955505239) true).map Grid.toRows)
private def box27677_15_gram0_right : Option (Grid 12) := box27677_15_gram0_rightRows.map Grid.ofRows
private theorem box27677_15_gram0_right_eq : splitChild? row27677Orientation.signs box27677_15_gram0_run0 0 0 3 4 (130934955505239) true = box27677_15_gram0_right := by decide +kernel

private def box27677_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram0_left.bind (run row27677Orientation.signs 4 0x9230213091433240))).map Grid.toRows)
private def box27677_15_gram1_run0 : Option (Grid 12) := box27677_15_gram1_run0Rows.map Grid.ofRows
private theorem box27677_15_gram1_run0_eq : (box27677_15_gram0_left.bind (run row27677Orientation.signs 4 0x9230213091433240)) = box27677_15_gram1_run0 := by decide +kernel

private theorem box27677_15_gram1_run : box27677_15_gram0_left.bind (run row27677Orientation.signs 4 0x9230213091433240) = box27677_15_gram1_run0 :=
  box27677_15_gram1_run0_eq

private def box27677_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_15_gram1_run0 0 0 1 7 (-95803758826657) false).map Grid.toRows)
private def box27677_15_gram1_left : Option (Grid 12) := box27677_15_gram1_leftRows.map Grid.ofRows
private theorem box27677_15_gram1_left_eq : splitChild? row27677Orientation.signs box27677_15_gram1_run0 0 0 1 7 (-95803758826657) false = box27677_15_gram1_left := by decide +kernel

private def box27677_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_15_gram1_run0 0 0 1 7 (-95803758826657) true).map Grid.toRows)
private def box27677_15_gram1_right : Option (Grid 12) := box27677_15_gram1_rightRows.map Grid.ofRows
private theorem box27677_15_gram1_right_eq : splitChild? row27677Orientation.signs box27677_15_gram1_run0 0 0 1 7 (-95803758826657) true = box27677_15_gram1_right := by decide +kernel

private def box27677_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram1_left.bind (run row27677Orientation.signs 2 0xa2878721))).map Grid.toRows)
private def box27677_15_gram2_run0 : Option (Grid 12) := box27677_15_gram2_run0Rows.map Grid.ofRows
private theorem box27677_15_gram2_run0_eq : (box27677_15_gram1_left.bind (run row27677Orientation.signs 2 0xa2878721)) = box27677_15_gram2_run0 := by decide +kernel

private theorem box27677_15_gram2_run : box27677_15_gram1_left.bind (run row27677Orientation.signs 2 0xa2878721) = box27677_15_gram2_run0 :=
  box27677_15_gram2_run0_eq

private def box27677_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_15_gram2_run0 0 0 3 4 (91553004433139) false).map Grid.toRows)
private def box27677_15_gram2_left : Option (Grid 12) := box27677_15_gram2_leftRows.map Grid.ofRows
private theorem box27677_15_gram2_left_eq : splitChild? row27677Orientation.signs box27677_15_gram2_run0 0 0 3 4 (91553004433139) false = box27677_15_gram2_left := by decide +kernel

private def box27677_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_15_gram2_run0 0 0 3 4 (91553004433139) true).map Grid.toRows)
private def box27677_15_gram2_right : Option (Grid 12) := box27677_15_gram2_rightRows.map Grid.ofRows
private theorem box27677_15_gram2_right_eq : splitChild? row27677Orientation.signs box27677_15_gram2_run0 0 0 3 4 (91553004433139) true = box27677_15_gram2_right := by decide +kernel

private def box27677_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram2_left.bind (run row27677Orientation.signs 15 0x54325471324052b771a5b275a174409352437532a4327541734154313240))).map Grid.toRows)
private def box27677_15_gram3_run0 : Option (Grid 12) := box27677_15_gram3_run0Rows.map Grid.ofRows
private theorem box27677_15_gram3_run0_eq : (box27677_15_gram2_left.bind (run row27677Orientation.signs 15 0x54325471324052b771a5b275a174409352437532a4327541734154313240)) = box27677_15_gram3_run0 := by decide +kernel

private theorem box27677_15_gram3_run : box27677_15_gram2_left.bind (run row27677Orientation.signs 15 0x54325471324052b771a5b275a174409352437532a4327541734154313240) = box27677_15_gram3_run0 :=
  box27677_15_gram3_run0_eq

def box27677_15_gram3 : Tree 12 := .close 15 0x54325471324052b771a5b275a174409352437532a4327541734154313240
private theorem box27677_15_gram3_checked : box27677_15_gram3.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box27677_15_gram3_run (by decide +kernel)

private def box27677_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram2_right.bind (run row27677Orientation.signs 7 0x9174974292409143923140313240))).map Grid.toRows)
private def box27677_15_gram4_run0 : Option (Grid 12) := box27677_15_gram4_run0Rows.map Grid.ofRows
private theorem box27677_15_gram4_run0_eq : (box27677_15_gram2_right.bind (run row27677Orientation.signs 7 0x9174974292409143923140313240)) = box27677_15_gram4_run0 := by decide +kernel

private theorem box27677_15_gram4_run : box27677_15_gram2_right.bind (run row27677Orientation.signs 7 0x9174974292409143923140313240) = box27677_15_gram4_run0 :=
  box27677_15_gram4_run0_eq

def box27677_15_gram4 : Tree 12 := .close 7 0x9174974292409143923140313240
private theorem box27677_15_gram4_checked : box27677_15_gram4.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_gram2_right = true :=
  Tree.checkToFrom_close_eq box27677_15_gram4_run (by decide +kernel)

def box27677_15_gram2 : Tree 12 := .split 2 0xa2878721 3 4 (91553004433139) box27677_15_gram3 box27677_15_gram4
private theorem box27677_15_gram2_checked : box27677_15_gram2.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27677_15_gram2_run box27677_15_gram2_left_eq box27677_15_gram2_right_eq box27677_15_gram3_checked box27677_15_gram4_checked

private theorem box27677_15_gram5_run : box27677_15_gram1_right.bind (run row27677Orientation.signs 0 0x0) = box27677_15_gram1_right :=
  run_from_zero row27677Orientation.signs 0 box27677_15_gram1_right

private def box27677_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_15_gram1_right 0 0 3 4 (91553004433139) false).map Grid.toRows)
private def box27677_15_gram5_left : Option (Grid 12) := box27677_15_gram5_leftRows.map Grid.ofRows
private theorem box27677_15_gram5_left_eq : splitChild? row27677Orientation.signs box27677_15_gram1_right 0 0 3 4 (91553004433139) false = box27677_15_gram5_left := by decide +kernel

private def box27677_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_15_gram1_right 0 0 3 4 (91553004433139) true).map Grid.toRows)
private def box27677_15_gram5_right : Option (Grid 12) := box27677_15_gram5_rightRows.map Grid.ofRows
private theorem box27677_15_gram5_right_eq : splitChild? row27677Orientation.signs box27677_15_gram1_right 0 0 3 4 (91553004433139) true = box27677_15_gram5_right := by decide +kernel

private def box27677_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram5_left.bind (run row27677Orientation.signs 32 0x92b7b2755243914390439742974143909240324092b771949742974140314390924092b7b27571945243914390439742403143909240324092b7904397429741403143909240b27592435243914390439231403143909043543140313240))).map Grid.toRows)
private def box27677_15_gram6_run0 : Option (Grid 12) := box27677_15_gram6_run0Rows.map Grid.ofRows
private theorem box27677_15_gram6_run0_eq : (box27677_15_gram5_left.bind (run row27677Orientation.signs 32 0x92b7b2755243914390439742974143909240324092b771949742974140314390924092b7b27571945243914390439742403143909240324092b7904397429741403143909240b27592435243914390439231403143909043543140313240)) = box27677_15_gram6_run0 := by decide +kernel

private def box27677_15_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram6_run0.bind (run row27677Orientation.signs 15 0x92b7b2755243914390439742974143909240324092b77194974297414031))).map Grid.toRows)
private def box27677_15_gram6_run32 : Option (Grid 12) := box27677_15_gram6_run32Rows.map Grid.ofRows
private theorem box27677_15_gram6_run32_eq : (box27677_15_gram6_run0.bind (run row27677Orientation.signs 15 0x92b7b2755243914390439742974143909240324092b77194974297414031)) = box27677_15_gram6_run32 := by decide +kernel

private theorem box27677_15_gram6_run : box27677_15_gram5_left.bind (run row27677Orientation.signs 47 0x92b7b2755243914390439742974143909240324092b771949742974140314390924092b7b27571945243914390439742403143909240324092b7904397429741403143909240b27592435243914390439231403143909043543140313240) = box27677_15_gram6_run32 :=
  run_from_eq row27677Orientation.signs 32 15 0x92b7b2755243914390439742974143909240324092b771949742974140314390924092b7b27571945243914390439742403143909240324092b7904397429741403143909240b27592435243914390439231403143909043543140313240 box27677_15_gram6_run0_eq (box27677_15_gram6_run32_eq)

private def box27677_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_15_gram6_run32 0 0 1 7 (-57574428973259) false).map Grid.toRows)
private def box27677_15_gram6_left : Option (Grid 12) := box27677_15_gram6_leftRows.map Grid.ofRows
private theorem box27677_15_gram6_left_eq : splitChild? row27677Orientation.signs box27677_15_gram6_run32 0 0 1 7 (-57574428973259) false = box27677_15_gram6_left := by decide +kernel

private def box27677_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_15_gram6_run32 0 0 1 7 (-57574428973259) true).map Grid.toRows)
private def box27677_15_gram6_right : Option (Grid 12) := box27677_15_gram6_rightRows.map Grid.ofRows
private theorem box27677_15_gram6_right_eq : splitChild? row27677Orientation.signs box27677_15_gram6_run32 0 0 1 7 (-57574428973259) true = box27677_15_gram6_right := by decide +kernel

private def box27677_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram6_left.bind (run row27677Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27677_15_gram7_run0 : Option (Grid 12) := box27677_15_gram7_run0Rows.map Grid.ofRows
private theorem box27677_15_gram7_run0_eq : (box27677_15_gram6_left.bind (run row27677Orientation.signs 1 0x9174)) = box27677_15_gram7_run0 := by decide +kernel

private theorem box27677_15_gram7_run : box27677_15_gram6_left.bind (run row27677Orientation.signs 1 0x9174) = box27677_15_gram7_run0 :=
  box27677_15_gram7_run0_eq

def box27677_15_gram7 : Tree 12 := .close 1 0x9174
private theorem box27677_15_gram7_checked : box27677_15_gram7.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box27677_15_gram7_run (by decide +kernel)

private def box27677_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram6_right.bind (run row27677Orientation.signs 20 0x21b7b297b197b19471949174b173b37297427342429092b7b294974292b7b4739742974173412130))).map Grid.toRows)
private def box27677_15_gram8_run0 : Option (Grid 12) := box27677_15_gram8_run0Rows.map Grid.ofRows
private theorem box27677_15_gram8_run0_eq : (box27677_15_gram6_right.bind (run row27677Orientation.signs 20 0x21b7b297b197b19471949174b173b37297427342429092b7b294974292b7b4739742974173412130)) = box27677_15_gram8_run0 := by decide +kernel

private theorem box27677_15_gram8_run : box27677_15_gram6_right.bind (run row27677Orientation.signs 20 0x21b7b297b197b19471949174b173b37297427342429092b7b294974292b7b4739742974173412130) = box27677_15_gram8_run0 :=
  box27677_15_gram8_run0_eq

def box27677_15_gram8 : Tree 12 := .close 20 0x21b7b297b197b19471949174b173b37297427342429092b7b294974292b7b4739742974173412130
private theorem box27677_15_gram8_checked : box27677_15_gram8.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box27677_15_gram8_run (by decide +kernel)

def box27677_15_gram6 : Tree 12 := .split 47 0x92b7b2755243914390439742974143909240324092b771949742974140314390924092b7b27571945243914390439742403143909240324092b7904397429741403143909240b27592435243914390439231403143909043543140313240 1 7 (-57574428973259) box27677_15_gram7 box27677_15_gram8
private theorem box27677_15_gram6_checked : box27677_15_gram6.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box27677_15_gram6_run box27677_15_gram6_left_eq box27677_15_gram6_right_eq box27677_15_gram7_checked box27677_15_gram8_checked

private def box27677_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram5_right.bind (run row27677Orientation.signs 18 0x974292b7974292b7974292b7b2a7a2879742874273428432924032409143923140313240))).map Grid.toRows)
private def box27677_15_gram9_run0 : Option (Grid 12) := box27677_15_gram9_run0Rows.map Grid.ofRows
private theorem box27677_15_gram9_run0_eq : (box27677_15_gram5_right.bind (run row27677Orientation.signs 18 0x974292b7974292b7974292b7b2a7a2879742874273428432924032409143923140313240)) = box27677_15_gram9_run0 := by decide +kernel

private theorem box27677_15_gram9_run : box27677_15_gram5_right.bind (run row27677Orientation.signs 18 0x974292b7974292b7974292b7b2a7a2879742874273428432924032409143923140313240) = box27677_15_gram9_run0 :=
  box27677_15_gram9_run0_eq

private def box27677_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_15_gram9_run0 0 0 1 7 (-62840065390130) false).map Grid.toRows)
private def box27677_15_gram9_left : Option (Grid 12) := box27677_15_gram9_leftRows.map Grid.ofRows
private theorem box27677_15_gram9_left_eq : splitChild? row27677Orientation.signs box27677_15_gram9_run0 0 0 1 7 (-62840065390130) false = box27677_15_gram9_left := by decide +kernel

private def box27677_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_15_gram9_run0 0 0 1 7 (-62840065390130) true).map Grid.toRows)
private def box27677_15_gram9_right : Option (Grid 12) := box27677_15_gram9_rightRows.map Grid.ofRows
private theorem box27677_15_gram9_right_eq : splitChild? row27677Orientation.signs box27677_15_gram9_run0 0 0 1 7 (-62840065390130) true = box27677_15_gram9_right := by decide +kernel

private def box27677_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram9_left.bind (run row27677Orientation.signs 16 0x32717341432142902130321092b7b27671942194927491742173768197417341))).map Grid.toRows)
private def box27677_15_gram10_run0 : Option (Grid 12) := box27677_15_gram10_run0Rows.map Grid.ofRows
private theorem box27677_15_gram10_run0_eq : (box27677_15_gram9_left.bind (run row27677Orientation.signs 16 0x32717341432142902130321092b7b27671942194927491742173768197417341)) = box27677_15_gram10_run0 := by decide +kernel

private theorem box27677_15_gram10_run : box27677_15_gram9_left.bind (run row27677Orientation.signs 16 0x32717341432142902130321092b7b27671942194927491742173768197417341) = box27677_15_gram10_run0 :=
  box27677_15_gram10_run0_eq

def box27677_15_gram10 : Tree 12 := .close 16 0x32717341432142902130321092b7b27671942194927491742173768197417341
private theorem box27677_15_gram10_checked : box27677_15_gram10.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box27677_15_gram10_run (by decide +kernel)

private theorem box27677_15_gram11_run : box27677_15_gram9_right.bind (run row27677Orientation.signs 0 0x0) = box27677_15_gram9_right :=
  run_from_zero row27677Orientation.signs 0 box27677_15_gram9_right

private def box27677_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_15_gram9_right 0 0 3 4 (111243979969189) false).map Grid.toRows)
private def box27677_15_gram11_left : Option (Grid 12) := box27677_15_gram11_leftRows.map Grid.ofRows
private theorem box27677_15_gram11_left_eq : splitChild? row27677Orientation.signs box27677_15_gram9_right 0 0 3 4 (111243979969189) false = box27677_15_gram11_left := by decide +kernel

private def box27677_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_15_gram9_right 0 0 3 4 (111243979969189) true).map Grid.toRows)
private def box27677_15_gram11_right : Option (Grid 12) := box27677_15_gram11_rightRows.map Grid.ofRows
private theorem box27677_15_gram11_right_eq : splitChild? row27677Orientation.signs box27677_15_gram9_right 0 0 3 4 (111243979969189) true = box27677_15_gram11_right := by decide +kernel

private def box27677_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram11_left.bind (run row27677Orientation.signs 12 0x92b7974292b7974192403240b27552439143543140313240))).map Grid.toRows)
private def box27677_15_gram12_run0 : Option (Grid 12) := box27677_15_gram12_run0Rows.map Grid.ofRows
private theorem box27677_15_gram12_run0_eq : (box27677_15_gram11_left.bind (run row27677Orientation.signs 12 0x92b7974292b7974192403240b27552439143543140313240)) = box27677_15_gram12_run0 := by decide +kernel

private theorem box27677_15_gram12_run : box27677_15_gram11_left.bind (run row27677Orientation.signs 12 0x92b7974292b7974192403240b27552439143543140313240) = box27677_15_gram12_run0 :=
  box27677_15_gram12_run0_eq

private def box27677_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_15_gram12_run0 0 0 1 7 (-46358218671866) false).map Grid.toRows)
private def box27677_15_gram12_left : Option (Grid 12) := box27677_15_gram12_leftRows.map Grid.ofRows
private theorem box27677_15_gram12_left_eq : splitChild? row27677Orientation.signs box27677_15_gram12_run0 0 0 1 7 (-46358218671866) false = box27677_15_gram12_left := by decide +kernel

private def box27677_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_15_gram12_run0 0 0 1 7 (-46358218671866) true).map Grid.toRows)
private def box27677_15_gram12_right : Option (Grid 12) := box27677_15_gram12_rightRows.map Grid.ofRows
private theorem box27677_15_gram12_right_eq : splitChild? row27677Orientation.signs box27677_15_gram12_run0 0 0 1 7 (-46358218671866) true = box27677_15_gram12_right := by decide +kernel

private def box27677_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram12_left.bind (run row27677Orientation.signs 6 0x219491742174427321737341))).map Grid.toRows)
private def box27677_15_gram13_run0 : Option (Grid 12) := box27677_15_gram13_run0Rows.map Grid.ofRows
private theorem box27677_15_gram13_run0_eq : (box27677_15_gram12_left.bind (run row27677Orientation.signs 6 0x219491742174427321737341)) = box27677_15_gram13_run0 := by decide +kernel

private theorem box27677_15_gram13_run : box27677_15_gram12_left.bind (run row27677Orientation.signs 6 0x219491742174427321737341) = box27677_15_gram13_run0 :=
  box27677_15_gram13_run0_eq

def box27677_15_gram13 : Tree 12 := .close 6 0x219491742174427321737341
private theorem box27677_15_gram13_checked : box27677_15_gram13.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box27677_15_gram13_run (by decide +kernel)

private def box27677_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram12_right.bind (run row27677Orientation.signs 12 0xb174b493b173b3727342429092b7b394b294b47397417341))).map Grid.toRows)
private def box27677_15_gram14_run0 : Option (Grid 12) := box27677_15_gram14_run0Rows.map Grid.ofRows
private theorem box27677_15_gram14_run0_eq : (box27677_15_gram12_right.bind (run row27677Orientation.signs 12 0xb174b493b173b3727342429092b7b394b294b47397417341)) = box27677_15_gram14_run0 := by decide +kernel

private theorem box27677_15_gram14_run : box27677_15_gram12_right.bind (run row27677Orientation.signs 12 0xb174b493b173b3727342429092b7b394b294b47397417341) = box27677_15_gram14_run0 :=
  box27677_15_gram14_run0_eq

def box27677_15_gram14 : Tree 12 := .close 12 0xb174b493b173b3727342429092b7b394b294b47397417341
private theorem box27677_15_gram14_checked : box27677_15_gram14.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box27677_15_gram14_run (by decide +kernel)

def box27677_15_gram12 : Tree 12 := .split 12 0x92b7974292b7974192403240b27552439143543140313240 1 7 (-46358218671866) box27677_15_gram13 box27677_15_gram14
private theorem box27677_15_gram12_checked : box27677_15_gram12.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box27677_15_gram12_run box27677_15_gram12_left_eq box27677_15_gram12_right_eq box27677_15_gram13_checked box27677_15_gram14_checked

private def box27677_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram11_right.bind (run row27677Orientation.signs 32 0x92b7b2944293b473b372974273427341923142312130321092b7b2a7a287719421949742913297414231872192402130321092b7b2a7a2877194219497429741423187219240213092b7b2a7a287719497424231872192403240213092b721439742974142319240324021309143904340313240))).map Grid.toRows)
private def box27677_15_gram15_run0 : Option (Grid 12) := box27677_15_gram15_run0Rows.map Grid.ofRows
private theorem box27677_15_gram15_run0_eq : (box27677_15_gram11_right.bind (run row27677Orientation.signs 32 0x92b7b2944293b473b372974273427341923142312130321092b7b2a7a287719421949742913297414231872192402130321092b7b2a7a2877194219497429741423187219240213092b7b2a7a287719497424231872192403240213092b721439742974142319240324021309143904340313240)) = box27677_15_gram15_run0 := by decide +kernel

private def box27677_15_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram15_run0.bind (run row27677Orientation.signs 26 0x92b7b2944293b473b372974273427341923142312130321092b7b2a7a287719421949742913297414231872192402130321092b7))).map Grid.toRows)
private def box27677_15_gram15_run32 : Option (Grid 12) := box27677_15_gram15_run32Rows.map Grid.ofRows
private theorem box27677_15_gram15_run32_eq : (box27677_15_gram15_run0.bind (run row27677Orientation.signs 26 0x92b7b2944293b473b372974273427341923142312130321092b7b2a7a287719421949742913297414231872192402130321092b7)) = box27677_15_gram15_run32 := by decide +kernel

private theorem box27677_15_gram15_run : box27677_15_gram11_right.bind (run row27677Orientation.signs 58 0x92b7b2944293b473b372974273427341923142312130321092b7b2a7a287719421949742913297414231872192402130321092b7b2a7a2877194219497429741423187219240213092b7b2a7a287719497424231872192403240213092b721439742974142319240324021309143904340313240) = box27677_15_gram15_run32 :=
  run_from_eq row27677Orientation.signs 32 26 0x92b7b2944293b473b372974273427341923142312130321092b7b2a7a287719421949742913297414231872192402130321092b7b2a7a2877194219497429741423187219240213092b7b2a7a287719497424231872192403240213092b721439742974142319240324021309143904340313240 box27677_15_gram15_run0_eq (box27677_15_gram15_run32_eq)

def box27677_15_gram15 : Tree 12 := .close 58 0x92b7b2944293b473b372974273427341923142312130321092b7b2a7a287719421949742913297414231872192402130321092b7b2a7a2877194219497429741423187219240213092b7b2a7a287719497424231872192403240213092b721439742974142319240324021309143904340313240
private theorem box27677_15_gram15_checked : box27677_15_gram15.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box27677_15_gram15_run (by decide +kernel)

def box27677_15_gram11 : Tree 12 := .split 0 0x0 3 4 (111243979969189) box27677_15_gram12 box27677_15_gram15
private theorem box27677_15_gram11_checked : box27677_15_gram11.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box27677_15_gram11_run box27677_15_gram11_left_eq box27677_15_gram11_right_eq box27677_15_gram12_checked box27677_15_gram15_checked

def box27677_15_gram9 : Tree 12 := .split 18 0x974292b7974292b7974292b7b2a7a2879742874273428432924032409143923140313240 1 7 (-62840065390130) box27677_15_gram10 box27677_15_gram11
private theorem box27677_15_gram9_checked : box27677_15_gram9.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box27677_15_gram9_run box27677_15_gram9_left_eq box27677_15_gram9_right_eq box27677_15_gram10_checked box27677_15_gram11_checked

def box27677_15_gram5 : Tree 12 := .split 0 0x0 3 4 (91553004433139) box27677_15_gram6 box27677_15_gram9
private theorem box27677_15_gram5_checked : box27677_15_gram5.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box27677_15_gram5_run box27677_15_gram5_left_eq box27677_15_gram5_right_eq box27677_15_gram6_checked box27677_15_gram9_checked

def box27677_15_gram1 : Tree 12 := .split 4 0x9230213091433240 1 7 (-95803758826657) box27677_15_gram2 box27677_15_gram5
private theorem box27677_15_gram1_checked : box27677_15_gram1.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27677_15_gram1_run box27677_15_gram1_left_eq box27677_15_gram1_right_eq box27677_15_gram2_checked box27677_15_gram5_checked

private theorem box27677_15_gram16_run : box27677_15_gram0_right.bind (run row27677Orientation.signs 0 0x0) = box27677_15_gram0_right :=
  run_from_zero row27677Orientation.signs 0 box27677_15_gram0_right

private def box27677_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_15_gram0_right 0 0 1 7 (-95803758826657) false).map Grid.toRows)
private def box27677_15_gram16_left : Option (Grid 12) := box27677_15_gram16_leftRows.map Grid.ofRows
private theorem box27677_15_gram16_left_eq : splitChild? row27677Orientation.signs box27677_15_gram0_right 0 0 1 7 (-95803758826657) false = box27677_15_gram16_left := by decide +kernel

private def box27677_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_15_gram0_right 0 0 1 7 (-95803758826657) true).map Grid.toRows)
private def box27677_15_gram16_right : Option (Grid 12) := box27677_15_gram16_rightRows.map Grid.ofRows
private theorem box27677_15_gram16_right_eq : splitChild? row27677Orientation.signs box27677_15_gram0_right 0 0 1 7 (-95803758826657) true = box27677_15_gram16_right := by decide +kernel

private def box27677_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram16_left.bind (run row27677Orientation.signs 2 0xb2767681))).map Grid.toRows)
private def box27677_15_gram17_run0 : Option (Grid 12) := box27677_15_gram17_run0Rows.map Grid.ofRows
private theorem box27677_15_gram17_run0_eq : (box27677_15_gram16_left.bind (run row27677Orientation.signs 2 0xb2767681)) = box27677_15_gram17_run0 := by decide +kernel

private theorem box27677_15_gram17_run : box27677_15_gram16_left.bind (run row27677Orientation.signs 2 0xb2767681) = box27677_15_gram17_run0 :=
  box27677_15_gram17_run0_eq

private def box27677_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_15_gram17_run0 0 0 3 4 (170316906577339) false).map Grid.toRows)
private def box27677_15_gram17_left : Option (Grid 12) := box27677_15_gram17_leftRows.map Grid.ofRows
private theorem box27677_15_gram17_left_eq : splitChild? row27677Orientation.signs box27677_15_gram17_run0 0 0 3 4 (170316906577339) false = box27677_15_gram17_left := by decide +kernel

private def box27677_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_15_gram17_run0 0 0 3 4 (170316906577339) true).map Grid.toRows)
private def box27677_15_gram17_right : Option (Grid 12) := box27677_15_gram17_rightRows.map Grid.ofRows
private theorem box27677_15_gram17_right_eq : splitChild? row27677Orientation.signs box27677_15_gram17_run0 0 0 3 4 (170316906577339) true = box27677_15_gram17_right := by decide +kernel

private def box27677_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram17_left.bind (run row27677Orientation.signs 13 0x429092b797429741924092314231923021303240914091434031))).map Grid.toRows)
private def box27677_15_gram18_run0 : Option (Grid 12) := box27677_15_gram18_run0Rows.map Grid.ofRows
private theorem box27677_15_gram18_run0_eq : (box27677_15_gram17_left.bind (run row27677Orientation.signs 13 0x429092b797429741924092314231923021303240914091434031)) = box27677_15_gram18_run0 := by decide +kernel

private theorem box27677_15_gram18_run : box27677_15_gram17_left.bind (run row27677Orientation.signs 13 0x429092b797429741924092314231923021303240914091434031) = box27677_15_gram18_run0 :=
  box27677_15_gram18_run0_eq

def box27677_15_gram18 : Tree 12 := .close 13 0x429092b797429741924092314231923021303240914091434031
private theorem box27677_15_gram18_checked : box27677_15_gram18.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box27677_15_gram18_run (by decide +kernel)

private def box27677_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram17_right.bind (run row27677Orientation.signs 23 0x43b9b4a2a472b372734243213210a287218721848493843242318721984032102187218480728742843270414031))).map Grid.toRows)
private def box27677_15_gram19_run0 : Option (Grid 12) := box27677_15_gram19_run0Rows.map Grid.ofRows
private theorem box27677_15_gram19_run0_eq : (box27677_15_gram17_right.bind (run row27677Orientation.signs 23 0x43b9b4a2a472b372734243213210a287218721848493843242318721984032102187218480728742843270414031)) = box27677_15_gram19_run0 := by decide +kernel

private theorem box27677_15_gram19_run : box27677_15_gram17_right.bind (run row27677Orientation.signs 23 0x43b9b4a2a472b372734243213210a287218721848493843242318721984032102187218480728742843270414031) = box27677_15_gram19_run0 :=
  box27677_15_gram19_run0_eq

def box27677_15_gram19 : Tree 12 := .close 23 0x43b9b4a2a472b372734243213210a287218721848493843242318721984032102187218480728742843270414031
private theorem box27677_15_gram19_checked : box27677_15_gram19.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box27677_15_gram19_run (by decide +kernel)

def box27677_15_gram17 : Tree 12 := .split 2 0xb2767681 3 4 (170316906577339) box27677_15_gram18 box27677_15_gram19
private theorem box27677_15_gram17_checked : box27677_15_gram17.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box27677_15_gram17_run box27677_15_gram17_left_eq box27677_15_gram17_right_eq box27677_15_gram18_checked box27677_15_gram19_checked

private theorem box27677_15_gram20_run : box27677_15_gram16_right.bind (run row27677Orientation.signs 0 0x0) = box27677_15_gram16_right :=
  run_from_zero row27677Orientation.signs 0 box27677_15_gram16_right

private def box27677_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_15_gram16_right 0 0 3 4 (170316906577339) false).map Grid.toRows)
private def box27677_15_gram20_left : Option (Grid 12) := box27677_15_gram20_leftRows.map Grid.ofRows
private theorem box27677_15_gram20_left_eq : splitChild? row27677Orientation.signs box27677_15_gram16_right 0 0 3 4 (170316906577339) false = box27677_15_gram20_left := by decide +kernel

private def box27677_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_15_gram16_right 0 0 3 4 (170316906577339) true).map Grid.toRows)
private def box27677_15_gram20_right : Option (Grid 12) := box27677_15_gram20_rightRows.map Grid.ofRows
private theorem box27677_15_gram20_right_eq : splitChild? row27677Orientation.signs box27677_15_gram16_right 0 0 3 4 (170316906577339) true = box27677_15_gram20_right := by decide +kernel

private def box27677_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram20_left.bind (run row27677Orientation.signs 32 0x92b7b2a7a287219497428742423192402130321092b7b2a7a2872194974287428432423192402130321092b721949742423192402130321092b7b2a7a287219497428742423192402130321092b7219497428432423192402130321092b7219497424231213092b797429240324092b7b2a7a287974287428432423121309240324092314231923021303240914091434031))).map Grid.toRows)
private def box27677_15_gram21_run0 : Option (Grid 12) := box27677_15_gram21_run0Rows.map Grid.ofRows
private theorem box27677_15_gram21_run0_eq : (box27677_15_gram20_left.bind (run row27677Orientation.signs 32 0x92b7b2a7a287219497428742423192402130321092b7b2a7a2872194974287428432423192402130321092b721949742423192402130321092b7b2a7a287219497428742423192402130321092b7219497428432423192402130321092b7219497424231213092b797429240324092b7b2a7a287974287428432423121309240324092314231923021303240914091434031)) = box27677_15_gram21_run0 := by decide +kernel

private def box27677_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram21_run0.bind (run row27677Orientation.signs 32 0x92b7b2a7a287219497428742423192402130321092b7b2a7a2872194974287428432423192402130321092b721949742423192402130321092b7b2a7a287219497428742423192402130321092b721949742))).map Grid.toRows)
private def box27677_15_gram21_run32 : Option (Grid 12) := box27677_15_gram21_run32Rows.map Grid.ofRows
private theorem box27677_15_gram21_run32_eq : (box27677_15_gram21_run0.bind (run row27677Orientation.signs 32 0x92b7b2a7a287219497428742423192402130321092b7b2a7a2872194974287428432423192402130321092b721949742423192402130321092b7b2a7a287219497428742423192402130321092b721949742)) = box27677_15_gram21_run32 := by decide +kernel

private def box27677_15_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram21_run32.bind (run row27677Orientation.signs 9 0x92b7b2a7a287219497428742423192402130))).map Grid.toRows)
private def box27677_15_gram21_run64 : Option (Grid 12) := box27677_15_gram21_run64Rows.map Grid.ofRows
private theorem box27677_15_gram21_run64_eq : (box27677_15_gram21_run32.bind (run row27677Orientation.signs 9 0x92b7b2a7a287219497428742423192402130)) = box27677_15_gram21_run64 := by decide +kernel

private theorem box27677_15_gram21_run : box27677_15_gram20_left.bind (run row27677Orientation.signs 73 0x92b7b2a7a287219497428742423192402130321092b7b2a7a2872194974287428432423192402130321092b721949742423192402130321092b7b2a7a287219497428742423192402130321092b7219497428432423192402130321092b7219497424231213092b797429240324092b7b2a7a287974287428432423121309240324092314231923021303240914091434031) = box27677_15_gram21_run64 :=
  run_from_eq row27677Orientation.signs 32 41 0x92b7b2a7a287219497428742423192402130321092b7b2a7a2872194974287428432423192402130321092b721949742423192402130321092b7b2a7a287219497428742423192402130321092b7219497428432423192402130321092b7219497424231213092b797429240324092b7b2a7a287974287428432423121309240324092314231923021303240914091434031 box27677_15_gram21_run0_eq (run_from_eq row27677Orientation.signs 32 9 0x92b7b2a7a287219497428742423192402130321092b7b2a7a2872194974287428432423192402130321092b721949742423192402130321092b7b2a7a287219497428742423192402130321092b721949742 box27677_15_gram21_run32_eq (box27677_15_gram21_run64_eq))

private def box27677_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_15_gram21_run64 0 0 1 7 (-62840065390130) false).map Grid.toRows)
private def box27677_15_gram21_left : Option (Grid 12) := box27677_15_gram21_leftRows.map Grid.ofRows
private theorem box27677_15_gram21_left_eq : splitChild? row27677Orientation.signs box27677_15_gram21_run64 0 0 1 7 (-62840065390130) false = box27677_15_gram21_left := by decide +kernel

private def box27677_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_15_gram21_run64 0 0 1 7 (-62840065390130) true).map Grid.toRows)
private def box27677_15_gram21_right : Option (Grid 12) := box27677_15_gram21_rightRows.map Grid.ofRows
private theorem box27677_15_gram21_right_eq : splitChild? row27677Orientation.signs box27677_15_gram21_run64 0 0 1 7 (-62840065390130) true = box27677_15_gram21_right := by decide +kernel

private def box27677_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram21_left.bind (run row27677Orientation.signs 8 0x43214290219092b7b276917476819741))).map Grid.toRows)
private def box27677_15_gram22_run0 : Option (Grid 12) := box27677_15_gram22_run0Rows.map Grid.ofRows
private theorem box27677_15_gram22_run0_eq : (box27677_15_gram21_left.bind (run row27677Orientation.signs 8 0x43214290219092b7b276917476819741)) = box27677_15_gram22_run0 := by decide +kernel

private theorem box27677_15_gram22_run : box27677_15_gram21_left.bind (run row27677Orientation.signs 8 0x43214290219092b7b276917476819741) = box27677_15_gram22_run0 :=
  box27677_15_gram22_run0_eq

def box27677_15_gram22 : Tree 12 := .close 8 0x43214290219092b7b276917476819741
private theorem box27677_15_gram22_checked : box27677_15_gram22.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box27677_15_gram22_run (by decide +kernel)

private def box27677_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram21_right.bind (run row27677Orientation.signs 32 0x2190924021309120321092b7b2a7a287219491439043974287429042843242314031432192402130321092b7b2a7a28721949143974287428432423140314321924091402130321092b7b2a7a287219491439742874242314031432192402130321092b7b2a7a2872194974287428432423192402130321092b7b2a7a2872194974287428432423192402130321092b7b2a7a2872194974287428432423192402130321092b7b2a7a287219497428742423192402130321092b7b2a7a28721949742874284324231924021303210))).map Grid.toRows)
private def box27677_15_gram23_run0 : Option (Grid 12) := box27677_15_gram23_run0Rows.map Grid.ofRows
private theorem box27677_15_gram23_run0_eq : (box27677_15_gram21_right.bind (run row27677Orientation.signs 32 0x2190924021309120321092b7b2a7a287219491439043974287429042843242314031432192402130321092b7b2a7a28721949143974287428432423140314321924091402130321092b7b2a7a287219491439742874242314031432192402130321092b7b2a7a2872194974287428432423192402130321092b7b2a7a2872194974287428432423192402130321092b7b2a7a2872194974287428432423192402130321092b7b2a7a287219497428742423192402130321092b7b2a7a28721949742874284324231924021303210)) = box27677_15_gram23_run0 := by decide +kernel

private def box27677_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram23_run0.bind (run row27677Orientation.signs 32 0x2190924021309120321092b7b2a7a287219491439043974287429042843242314031432192402130321092b7b2a7a28721949143974287428432423140314321924091402130321092b7b2a7a287219491439742874242314031432192402130321092b7b2a7a2872194974287428432423192402130321092b7b2a7a28721949742874284324231924021303210))).map Grid.toRows)
private def box27677_15_gram23_run32 : Option (Grid 12) := box27677_15_gram23_run32Rows.map Grid.ofRows
private theorem box27677_15_gram23_run32_eq : (box27677_15_gram23_run0.bind (run row27677Orientation.signs 32 0x2190924021309120321092b7b2a7a287219491439043974287429042843242314031432192402130321092b7b2a7a28721949143974287428432423140314321924091402130321092b7b2a7a287219491439742874242314031432192402130321092b7b2a7a2872194974287428432423192402130321092b7b2a7a28721949742874284324231924021303210)) = box27677_15_gram23_run32 := by decide +kernel

private def box27677_15_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram23_run32.bind (run row27677Orientation.signs 32 0x2190924021309120321092b7b2a7a287219491439043974287429042843242314031432192402130321092b7b2a7a28721949143974287428432423140314321924091402130321092b7b2a7a287))).map Grid.toRows)
private def box27677_15_gram23_run64 : Option (Grid 12) := box27677_15_gram23_run64Rows.map Grid.ofRows
private theorem box27677_15_gram23_run64_eq : (box27677_15_gram23_run32.bind (run row27677Orientation.signs 32 0x2190924021309120321092b7b2a7a287219491439043974287429042843242314031432192402130321092b7b2a7a28721949143974287428432423140314321924091402130321092b7b2a7a287)) = box27677_15_gram23_run64 := by decide +kernel

private def box27677_15_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram23_run64.bind (run row27677Orientation.signs 7 0x2190924021309120321092b7b2a7))).map Grid.toRows)
private def box27677_15_gram23_run96 : Option (Grid 12) := box27677_15_gram23_run96Rows.map Grid.ofRows
private theorem box27677_15_gram23_run96_eq : (box27677_15_gram23_run64.bind (run row27677Orientation.signs 7 0x2190924021309120321092b7b2a7)) = box27677_15_gram23_run96 := by decide +kernel

private theorem box27677_15_gram23_run : box27677_15_gram21_right.bind (run row27677Orientation.signs 103 0x2190924021309120321092b7b2a7a287219491439043974287429042843242314031432192402130321092b7b2a7a28721949143974287428432423140314321924091402130321092b7b2a7a287219491439742874242314031432192402130321092b7b2a7a2872194974287428432423192402130321092b7b2a7a2872194974287428432423192402130321092b7b2a7a2872194974287428432423192402130321092b7b2a7a287219497428742423192402130321092b7b2a7a28721949742874284324231924021303210) = box27677_15_gram23_run96 :=
  run_from_eq row27677Orientation.signs 32 71 0x2190924021309120321092b7b2a7a287219491439043974287429042843242314031432192402130321092b7b2a7a28721949143974287428432423140314321924091402130321092b7b2a7a287219491439742874242314031432192402130321092b7b2a7a2872194974287428432423192402130321092b7b2a7a2872194974287428432423192402130321092b7b2a7a2872194974287428432423192402130321092b7b2a7a287219497428742423192402130321092b7b2a7a28721949742874284324231924021303210 box27677_15_gram23_run0_eq (run_from_eq row27677Orientation.signs 32 39 0x2190924021309120321092b7b2a7a287219491439043974287429042843242314031432192402130321092b7b2a7a28721949143974287428432423140314321924091402130321092b7b2a7a287219491439742874242314031432192402130321092b7b2a7a2872194974287428432423192402130321092b7b2a7a28721949742874284324231924021303210 box27677_15_gram23_run32_eq (run_from_eq row27677Orientation.signs 32 7 0x2190924021309120321092b7b2a7a287219491439043974287429042843242314031432192402130321092b7b2a7a28721949143974287428432423140314321924091402130321092b7b2a7a287 box27677_15_gram23_run64_eq (box27677_15_gram23_run96_eq)))

def box27677_15_gram23 : Tree 12 := .close 103 0x2190924021309120321092b7b2a7a287219491439043974287429042843242314031432192402130321092b7b2a7a28721949143974287428432423140314321924091402130321092b7b2a7a287219491439742874242314031432192402130321092b7b2a7a2872194974287428432423192402130321092b7b2a7a2872194974287428432423192402130321092b7b2a7a2872194974287428432423192402130321092b7b2a7a287219497428742423192402130321092b7b2a7a28721949742874284324231924021303210
private theorem box27677_15_gram23_checked : box27677_15_gram23.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box27677_15_gram23_run (by decide +kernel)

def box27677_15_gram21 : Tree 12 := .split 73 0x92b7b2a7a287219497428742423192402130321092b7b2a7a2872194974287428432423192402130321092b721949742423192402130321092b7b2a7a287219497428742423192402130321092b7219497428432423192402130321092b7219497424231213092b797429240324092b7b2a7a287974287428432423121309240324092314231923021303240914091434031 1 7 (-62840065390130) box27677_15_gram22 box27677_15_gram23
private theorem box27677_15_gram21_checked : box27677_15_gram21.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_gram20_left = true :=
  Tree.checkToFrom_split_eq box27677_15_gram21_run box27677_15_gram21_left_eq box27677_15_gram21_right_eq box27677_15_gram22_checked box27677_15_gram23_checked

private def box27677_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram20_right.bind (run row27677Orientation.signs 15 0x921021848493928398403210218484328032213032102184914384324031))).map Grid.toRows)
private def box27677_15_gram24_run0 : Option (Grid 12) := box27677_15_gram24_run0Rows.map Grid.ofRows
private theorem box27677_15_gram24_run0_eq : (box27677_15_gram20_right.bind (run row27677Orientation.signs 15 0x921021848493928398403210218484328032213032102184914384324031)) = box27677_15_gram24_run0 := by decide +kernel

private theorem box27677_15_gram24_run : box27677_15_gram20_right.bind (run row27677Orientation.signs 15 0x921021848493928398403210218484328032213032102184914384324031) = box27677_15_gram24_run0 :=
  box27677_15_gram24_run0_eq

private def box27677_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_15_gram24_run0 0 0 1 7 (-62840065390130) false).map Grid.toRows)
private def box27677_15_gram24_left : Option (Grid 12) := box27677_15_gram24_leftRows.map Grid.ofRows
private theorem box27677_15_gram24_left_eq : splitChild? row27677Orientation.signs box27677_15_gram24_run0 0 0 1 7 (-62840065390130) false = box27677_15_gram24_left := by decide +kernel

private def box27677_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_15_gram24_run0 0 0 1 7 (-62840065390130) true).map Grid.toRows)
private def box27677_15_gram24_right : Option (Grid 12) := box27677_15_gram24_rightRows.map Grid.ofRows
private theorem box27677_15_gram24_right_eq : splitChild? row27677Orientation.signs box27677_15_gram24_run0 0 0 1 7 (-62840065390130) true = box27677_15_gram24_right := by decide +kernel

private def box27677_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram24_left.bind (run row27677Orientation.signs 32 0x423192402130321092b770942184b174b4a297428432423192402130321092b7218497428432423192402130321092b7423121303210a287b276218497428742843276814231924021303210))).map Grid.toRows)
private def box27677_15_gram25_run0 : Option (Grid 12) := box27677_15_gram25_run0Rows.map Grid.ofRows
private theorem box27677_15_gram25_run0_eq : (box27677_15_gram24_left.bind (run row27677Orientation.signs 32 0x423192402130321092b770942184b174b4a297428432423192402130321092b7218497428432423192402130321092b7423121303210a287b276218497428742843276814231924021303210)) = box27677_15_gram25_run0 := by decide +kernel

private def box27677_15_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram25_run0.bind (run row27677Orientation.signs 6 0x423192402130321092b77094))).map Grid.toRows)
private def box27677_15_gram25_run32 : Option (Grid 12) := box27677_15_gram25_run32Rows.map Grid.ofRows
private theorem box27677_15_gram25_run32_eq : (box27677_15_gram25_run0.bind (run row27677Orientation.signs 6 0x423192402130321092b77094)) = box27677_15_gram25_run32 := by decide +kernel

private theorem box27677_15_gram25_run : box27677_15_gram24_left.bind (run row27677Orientation.signs 38 0x423192402130321092b770942184b174b4a297428432423192402130321092b7218497428432423192402130321092b7423121303210a287b276218497428742843276814231924021303210) = box27677_15_gram25_run32 :=
  run_from_eq row27677Orientation.signs 32 6 0x423192402130321092b770942184b174b4a297428432423192402130321092b7218497428432423192402130321092b7423121303210a287b276218497428742843276814231924021303210 box27677_15_gram25_run0_eq (box27677_15_gram25_run32_eq)

private def box27677_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_15_gram25_run32 0 0 3 4 (190007882113389) false).map Grid.toRows)
private def box27677_15_gram25_left : Option (Grid 12) := box27677_15_gram25_leftRows.map Grid.ofRows
private theorem box27677_15_gram25_left_eq : splitChild? row27677Orientation.signs box27677_15_gram25_run32 0 0 3 4 (190007882113389) false = box27677_15_gram25_left := by decide +kernel

private def box27677_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_15_gram25_run32 0 0 3 4 (190007882113389) true).map Grid.toRows)
private def box27677_15_gram25_right : Option (Grid 12) := box27677_15_gram25_rightRows.map Grid.ofRows
private theorem box27677_15_gram25_right_eq : splitChild? row27677Orientation.signs box27677_15_gram25_run32 0 0 3 4 (190007882113389) true = box27677_15_gram25_right := by decide +kernel

private def box27677_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram25_left.bind (run row27677Orientation.signs 11 0x40b9b4739043b372b072734270427341704142314031))).map Grid.toRows)
private def box27677_15_gram26_run0 : Option (Grid 12) := box27677_15_gram26_run0Rows.map Grid.ofRows
private theorem box27677_15_gram26_run0_eq : (box27677_15_gram25_left.bind (run row27677Orientation.signs 11 0x40b9b4739043b372b072734270427341704142314031)) = box27677_15_gram26_run0 := by decide +kernel

private theorem box27677_15_gram26_run : box27677_15_gram25_left.bind (run row27677Orientation.signs 11 0x40b9b4739043b372b072734270427341704142314031) = box27677_15_gram26_run0 :=
  box27677_15_gram26_run0_eq

def box27677_15_gram26 : Tree 12 := .close 11 0x40b9b4739043b372b072734270427341704142314031
private theorem box27677_15_gram26_checked : box27677_15_gram26.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box27677_15_gram26_run (by decide +kernel)

private def box27677_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram25_right.bind (run row27677Orientation.signs 19 0x40b9b487b084b874b893b4938493b473b372b07298428742734284327032b071734170414031))).map Grid.toRows)
private def box27677_15_gram27_run0 : Option (Grid 12) := box27677_15_gram27_run0Rows.map Grid.ofRows
private theorem box27677_15_gram27_run0_eq : (box27677_15_gram25_right.bind (run row27677Orientation.signs 19 0x40b9b487b084b874b893b4938493b473b372b07298428742734284327032b071734170414031)) = box27677_15_gram27_run0 := by decide +kernel

private theorem box27677_15_gram27_run : box27677_15_gram25_right.bind (run row27677Orientation.signs 19 0x40b9b487b084b874b893b4938493b473b372b07298428742734284327032b071734170414031) = box27677_15_gram27_run0 :=
  box27677_15_gram27_run0_eq

def box27677_15_gram27 : Tree 12 := .close 19 0x40b9b487b084b874b893b4938493b473b372b07298428742734284327032b071734170414031
private theorem box27677_15_gram27_checked : box27677_15_gram27.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box27677_15_gram27_run (by decide +kernel)

def box27677_15_gram25 : Tree 12 := .split 38 0x423192402130321092b770942184b174b4a297428432423192402130321092b7218497428432423192402130321092b7423121303210a287b276218497428742843276814231924021303210 3 4 (190007882113389) box27677_15_gram26 box27677_15_gram27
private theorem box27677_15_gram25_checked : box27677_15_gram25.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box27677_15_gram25_run box27677_15_gram25_left_eq box27677_15_gram25_right_eq box27677_15_gram26_checked box27677_15_gram27_checked

private def box27677_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram24_right.bind (run row27677Orientation.signs 27 0x321092b72184974284324231703192402130321092b7b2a7a28721849742874273428432423192402130321021848432423121303210))).map Grid.toRows)
private def box27677_15_gram28_run0 : Option (Grid 12) := box27677_15_gram28_run0Rows.map Grid.ofRows
private theorem box27677_15_gram28_run0_eq : (box27677_15_gram24_right.bind (run row27677Orientation.signs 27 0x321092b72184974284324231703192402130321092b7b2a7a28721849742874273428432423192402130321021848432423121303210)) = box27677_15_gram28_run0 := by decide +kernel

private theorem box27677_15_gram28_run : box27677_15_gram24_right.bind (run row27677Orientation.signs 27 0x321092b72184974284324231703192402130321092b7b2a7a28721849742874273428432423192402130321021848432423121303210) = box27677_15_gram28_run0 :=
  box27677_15_gram28_run0_eq

private def box27677_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_15_gram28_run0 0 0 3 4 (190007882113389) false).map Grid.toRows)
private def box27677_15_gram28_left : Option (Grid 12) := box27677_15_gram28_leftRows.map Grid.ofRows
private theorem box27677_15_gram28_left_eq : splitChild? row27677Orientation.signs box27677_15_gram28_run0 0 0 3 4 (190007882113389) false = box27677_15_gram28_left := by decide +kernel

private def box27677_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_15_gram28_run0 0 0 3 4 (190007882113389) true).map Grid.toRows)
private def box27677_15_gram28_right : Option (Grid 12) := box27677_15_gram28_rightRows.map Grid.ofRows
private theorem box27677_15_gram28_right_eq : splitChild? row27677Orientation.signs box27677_15_gram28_run0 0 0 3 4 (190007882113389) true = box27677_15_gram28_right := by decide +kernel

private def box27677_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram28_left.bind (run row27677Orientation.signs 9 0x432121402130321021848493843242314031))).map Grid.toRows)
private def box27677_15_gram29_run0 : Option (Grid 12) := box27677_15_gram29_run0Rows.map Grid.ofRows
private theorem box27677_15_gram29_run0_eq : (box27677_15_gram28_left.bind (run row27677Orientation.signs 9 0x432121402130321021848493843242314031)) = box27677_15_gram29_run0 := by decide +kernel

private theorem box27677_15_gram29_run : box27677_15_gram28_left.bind (run row27677Orientation.signs 9 0x432121402130321021848493843242314031) = box27677_15_gram29_run0 :=
  box27677_15_gram29_run0_eq

def box27677_15_gram29 : Tree 12 := .close 9 0x432121402130321021848493843242314031
private theorem box27677_15_gram29_checked : box27677_15_gram29.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box27677_15_gram29_run (by decide +kernel)

private def box27677_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_15_gram28_right.bind (run row27677Orientation.signs 18 0x40b9b487b084b874b074b893b4938493b473b372b0729842874284327032734180414031))).map Grid.toRows)
private def box27677_15_gram30_run0 : Option (Grid 12) := box27677_15_gram30_run0Rows.map Grid.ofRows
private theorem box27677_15_gram30_run0_eq : (box27677_15_gram28_right.bind (run row27677Orientation.signs 18 0x40b9b487b084b874b074b893b4938493b473b372b0729842874284327032734180414031)) = box27677_15_gram30_run0 := by decide +kernel

private theorem box27677_15_gram30_run : box27677_15_gram28_right.bind (run row27677Orientation.signs 18 0x40b9b487b084b874b074b893b4938493b473b372b0729842874284327032734180414031) = box27677_15_gram30_run0 :=
  box27677_15_gram30_run0_eq

def box27677_15_gram30 : Tree 12 := .close 18 0x40b9b487b084b874b074b893b4938493b473b372b0729842874284327032734180414031
private theorem box27677_15_gram30_checked : box27677_15_gram30.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box27677_15_gram30_run (by decide +kernel)

def box27677_15_gram28 : Tree 12 := .split 27 0x321092b72184974284324231703192402130321092b7b2a7a28721849742874273428432423192402130321021848432423121303210 3 4 (190007882113389) box27677_15_gram29 box27677_15_gram30
private theorem box27677_15_gram28_checked : box27677_15_gram28.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box27677_15_gram28_run box27677_15_gram28_left_eq box27677_15_gram28_right_eq box27677_15_gram29_checked box27677_15_gram30_checked

def box27677_15_gram24 : Tree 12 := .split 15 0x921021848493928398403210218484328032213032102184914384324031 1 7 (-62840065390130) box27677_15_gram25 box27677_15_gram28
private theorem box27677_15_gram24_checked : box27677_15_gram24.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box27677_15_gram24_run box27677_15_gram24_left_eq box27677_15_gram24_right_eq box27677_15_gram25_checked box27677_15_gram28_checked

def box27677_15_gram20 : Tree 12 := .split 0 0x0 3 4 (170316906577339) box27677_15_gram21 box27677_15_gram24
private theorem box27677_15_gram20_checked : box27677_15_gram20.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box27677_15_gram20_run box27677_15_gram20_left_eq box27677_15_gram20_right_eq box27677_15_gram21_checked box27677_15_gram24_checked

def box27677_15_gram16 : Tree 12 := .split 0 0x0 1 7 (-95803758826657) box27677_15_gram17 box27677_15_gram20
private theorem box27677_15_gram16_checked : box27677_15_gram16.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27677_15_gram16_run box27677_15_gram16_left_eq box27677_15_gram16_right_eq box27677_15_gram17_checked box27677_15_gram20_checked

def box27677_15_gram0 : Tree 12 := .split 9 0x2130a3b55263a38273827182847243903280 3 4 (130934955505239) box27677_15_gram1 box27677_15_gram16
private theorem box27677_15_gram0_checked : box27677_15_gram0.checkToFrom row27677Orientation.signs (fun _ => false) box27677_15_start = true :=
  Tree.checkToFrom_split_eq box27677_15_gram0_run box27677_15_gram0_left_eq box27677_15_gram0_right_eq box27677_15_gram1_checked box27677_15_gram16_checked

def box27677_15 : CoherenceTree 12 := .box box27677_15_gram0

theorem box27677_15_checked : box27677_15.withAngles row27677Pattern row27677Orientation.signs row27677Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27677Pattern) (s := row27677Orientation.signs) (cuts := row27677Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27677_15_gram0)
    box27677_15_start_eq box27677_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
