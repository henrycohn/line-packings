module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11654 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11654_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11654Pattern row11654Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box11654_11_start : Option (Grid 12) := box11654_11_startRows.map Grid.ofRows
private theorem box11654_11_start_eq : (some (angleStart row11654Pattern row11654Cuts (207851678114774, 208221114021707))) = box11654_11_start := by decide +kernel

private def box11654_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_start.bind (run row11654Orientation.signs 3 0xb08360323260))).map Grid.toRows)
private def box11654_11_gram0_run0 : Option (Grid 12) := box11654_11_gram0_run0Rows.map Grid.ofRows
private theorem box11654_11_gram0_run0_eq : (box11654_11_start.bind (run row11654Orientation.signs 3 0xb08360323260)) = box11654_11_gram0_run0 := by decide +kernel

private theorem box11654_11_gram0_run : box11654_11_start.bind (run row11654Orientation.signs 3 0xb08360323260) = box11654_11_gram0_run0 :=
  box11654_11_gram0_run0_eq

private def box11654_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_11_gram0_run0 0 0 0 11 (77603728136695) false).map Grid.toRows)
private def box11654_11_gram0_left : Option (Grid 12) := box11654_11_gram0_leftRows.map Grid.ofRows
private theorem box11654_11_gram0_left_eq : splitChild? row11654Orientation.signs box11654_11_gram0_run0 0 0 0 11 (77603728136695) false = box11654_11_gram0_left := by decide +kernel

private def box11654_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_11_gram0_run0 0 0 0 11 (77603728136695) true).map Grid.toRows)
private def box11654_11_gram0_right : Option (Grid 12) := box11654_11_gram0_rightRows.map Grid.ofRows
private theorem box11654_11_gram0_right_eq : splitChild? row11654Orientation.signs box11654_11_gram0_run0 0 0 0 11 (77603728136695) true = box11654_11_gram0_right := by decide +kernel

private theorem box11654_11_gram1_run : box11654_11_gram0_left.bind (run row11654Orientation.signs 0 0x0) = box11654_11_gram0_left :=
  run_from_zero row11654Orientation.signs 0 box11654_11_gram0_left

private def box11654_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_11_gram0_left 0 0 0 11 (12295035194189) false).map Grid.toRows)
private def box11654_11_gram1_left : Option (Grid 12) := box11654_11_gram1_leftRows.map Grid.ofRows
private theorem box11654_11_gram1_left_eq : splitChild? row11654Orientation.signs box11654_11_gram0_left 0 0 0 11 (12295035194189) false = box11654_11_gram1_left := by decide +kernel

private def box11654_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_11_gram0_left 0 0 0 11 (12295035194189) true).map Grid.toRows)
private def box11654_11_gram1_right : Option (Grid 12) := box11654_11_gram1_rightRows.map Grid.ofRows
private theorem box11654_11_gram1_right_eq : splitChild? row11654Orientation.signs box11654_11_gram0_left 0 0 0 11 (12295035194189) true = box11654_11_gram1_right := by decide +kernel

private def box11654_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram1_left.bind (run row11654Orientation.signs 14 0x9031913093b8918381639380613063b890b860b890b680b360b3b380))).map Grid.toRows)
private def box11654_11_gram2_run0 : Option (Grid 12) := box11654_11_gram2_run0Rows.map Grid.ofRows
private theorem box11654_11_gram2_run0_eq : (box11654_11_gram1_left.bind (run row11654Orientation.signs 14 0x9031913093b8918381639380613063b890b860b890b680b360b3b380)) = box11654_11_gram2_run0 := by decide +kernel

private theorem box11654_11_gram2_run : box11654_11_gram1_left.bind (run row11654Orientation.signs 14 0x9031913093b8918381639380613063b890b860b890b680b360b3b380) = box11654_11_gram2_run0 :=
  box11654_11_gram2_run0_eq

def box11654_11_gram2 : Tree 12 := .close 14 0x9031913093b8918381639380613063b890b860b890b680b360b3b380
private theorem box11654_11_gram2_checked : box11654_11_gram2.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box11654_11_gram2_run (by decide +kernel)

private def box11654_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram1_right.bind (run row11654Orientation.signs 3 0x938090b890b6))).map Grid.toRows)
private def box11654_11_gram3_run0 : Option (Grid 12) := box11654_11_gram3_run0Rows.map Grid.ofRows
private theorem box11654_11_gram3_run0_eq : (box11654_11_gram1_right.bind (run row11654Orientation.signs 3 0x938090b890b6)) = box11654_11_gram3_run0 := by decide +kernel

private theorem box11654_11_gram3_run : box11654_11_gram1_right.bind (run row11654Orientation.signs 3 0x938090b890b6) = box11654_11_gram3_run0 :=
  box11654_11_gram3_run0_eq

private def box11654_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_11_gram3_run0 0 0 3 11 (76448685846037) false).map Grid.toRows)
private def box11654_11_gram3_left : Option (Grid 12) := box11654_11_gram3_leftRows.map Grid.ofRows
private theorem box11654_11_gram3_left_eq : splitChild? row11654Orientation.signs box11654_11_gram3_run0 0 0 3 11 (76448685846037) false = box11654_11_gram3_left := by decide +kernel

private def box11654_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_11_gram3_run0 0 0 3 11 (76448685846037) true).map Grid.toRows)
private def box11654_11_gram3_right : Option (Grid 12) := box11654_11_gram3_rightRows.map Grid.ofRows
private theorem box11654_11_gram3_right_eq : splitChild? row11654Orientation.signs box11654_11_gram3_run0 0 0 3 11 (76448685846037) true = box11654_11_gram3_right := by decide +kernel

private def box11654_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram3_left.bind (run row11654Orientation.signs 20 0x841084b981b980b940b9b194b4638491436190319130639861988193918393b893b681b361b3b130))).map Grid.toRows)
private def box11654_11_gram4_run0 : Option (Grid 12) := box11654_11_gram4_run0Rows.map Grid.ofRows
private theorem box11654_11_gram4_run0_eq : (box11654_11_gram3_left.bind (run row11654Orientation.signs 20 0x841084b981b980b940b9b194b4638491436190319130639861988193918393b893b681b361b3b130)) = box11654_11_gram4_run0 := by decide +kernel

private theorem box11654_11_gram4_run : box11654_11_gram3_left.bind (run row11654Orientation.signs 20 0x841084b981b980b940b9b194b4638491436190319130639861988193918393b893b681b361b3b130) = box11654_11_gram4_run0 :=
  box11654_11_gram4_run0_eq

def box11654_11_gram4 : Tree 12 := .close 20 0x841084b981b980b940b9b194b4638491436190319130639861988193918393b893b681b361b3b130
private theorem box11654_11_gram4_checked : box11654_11_gram4.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box11654_11_gram4_run (by decide +kernel)

private def box11654_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram3_right.bind (run row11654Orientation.signs 10 0x931090b880b39031b3809380913093b890b8b083))).map Grid.toRows)
private def box11654_11_gram5_run0 : Option (Grid 12) := box11654_11_gram5_run0Rows.map Grid.ofRows
private theorem box11654_11_gram5_run0_eq : (box11654_11_gram3_right.bind (run row11654Orientation.signs 10 0x931090b880b39031b3809380913093b890b8b083)) = box11654_11_gram5_run0 := by decide +kernel

private theorem box11654_11_gram5_run : box11654_11_gram3_right.bind (run row11654Orientation.signs 10 0x931090b880b39031b3809380913093b890b8b083) = box11654_11_gram5_run0 :=
  box11654_11_gram5_run0_eq

def box11654_11_gram5 : Tree 12 := .close 10 0x931090b880b39031b3809380913093b890b8b083
private theorem box11654_11_gram5_checked : box11654_11_gram5.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box11654_11_gram5_run (by decide +kernel)

def box11654_11_gram3 : Tree 12 := .split 3 0x938090b890b6 3 11 (76448685846037) box11654_11_gram4 box11654_11_gram5
private theorem box11654_11_gram3_checked : box11654_11_gram3.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box11654_11_gram3_run box11654_11_gram3_left_eq box11654_11_gram3_right_eq box11654_11_gram4_checked box11654_11_gram5_checked

def box11654_11_gram1 : Tree 12 := .split 0 0x0 0 11 (12295035194189) box11654_11_gram2 box11654_11_gram3
private theorem box11654_11_gram1_checked : box11654_11_gram1.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box11654_11_gram1_run box11654_11_gram1_left_eq box11654_11_gram1_right_eq box11654_11_gram2_checked box11654_11_gram3_checked

private theorem box11654_11_gram6_run : box11654_11_gram0_right.bind (run row11654Orientation.signs 0 0x0) = box11654_11_gram0_right :=
  run_from_zero row11654Orientation.signs 0 box11654_11_gram0_right

private def box11654_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_11_gram0_right 0 0 3 11 (94509924086677) false).map Grid.toRows)
private def box11654_11_gram6_left : Option (Grid 12) := box11654_11_gram6_leftRows.map Grid.ofRows
private theorem box11654_11_gram6_left_eq : splitChild? row11654Orientation.signs box11654_11_gram0_right 0 0 3 11 (94509924086677) false = box11654_11_gram6_left := by decide +kernel

private def box11654_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_11_gram0_right 0 0 3 11 (94509924086677) true).map Grid.toRows)
private def box11654_11_gram6_right : Option (Grid 12) := box11654_11_gram6_rightRows.map Grid.ofRows
private theorem box11654_11_gram6_right_eq : splitChild? row11654Orientation.signs box11654_11_gram0_right 0 0 3 11 (94509924086677) true = box11654_11_gram6_right := by decide +kernel

private def box11654_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram6_left.bind (run row11654Orientation.signs 1 0x93b6))).map Grid.toRows)
private def box11654_11_gram7_run0 : Option (Grid 12) := box11654_11_gram7_run0Rows.map Grid.ofRows
private theorem box11654_11_gram7_run0_eq : (box11654_11_gram6_left.bind (run row11654Orientation.signs 1 0x93b6)) = box11654_11_gram7_run0 := by decide +kernel

private theorem box11654_11_gram7_run : box11654_11_gram6_left.bind (run row11654Orientation.signs 1 0x93b6) = box11654_11_gram7_run0 :=
  box11654_11_gram7_run0_eq

private def box11654_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_11_gram7_run0 0 0 0 11 (142912421079201) false).map Grid.toRows)
private def box11654_11_gram7_left : Option (Grid 12) := box11654_11_gram7_leftRows.map Grid.ofRows
private theorem box11654_11_gram7_left_eq : splitChild? row11654Orientation.signs box11654_11_gram7_run0 0 0 0 11 (142912421079201) false = box11654_11_gram7_left := by decide +kernel

private def box11654_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_11_gram7_run0 0 0 0 11 (142912421079201) true).map Grid.toRows)
private def box11654_11_gram7_right : Option (Grid 12) := box11654_11_gram7_rightRows.map Grid.ofRows
private theorem box11654_11_gram7_right_eq : splitChild? row11654Orientation.signs box11654_11_gram7_run0 0 0 0 11 (142912421079201) true = box11654_11_gram7_right := by decide +kernel

private def box11654_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram7_left.bind (run row11654Orientation.signs 3 0x90b860b890b6))).map Grid.toRows)
private def box11654_11_gram8_run0 : Option (Grid 12) := box11654_11_gram8_run0Rows.map Grid.ofRows
private theorem box11654_11_gram8_run0_eq : (box11654_11_gram7_left.bind (run row11654Orientation.signs 3 0x90b860b890b6)) = box11654_11_gram8_run0 := by decide +kernel

private theorem box11654_11_gram8_run : box11654_11_gram7_left.bind (run row11654Orientation.signs 3 0x90b860b890b6) = box11654_11_gram8_run0 :=
  box11654_11_gram8_run0_eq

private def box11654_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_11_gram8_run0 0 0 3 11 (60002947245887) false).map Grid.toRows)
private def box11654_11_gram8_left : Option (Grid 12) := box11654_11_gram8_leftRows.map Grid.ofRows
private theorem box11654_11_gram8_left_eq : splitChild? row11654Orientation.signs box11654_11_gram8_run0 0 0 3 11 (60002947245887) false = box11654_11_gram8_left := by decide +kernel

private def box11654_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_11_gram8_run0 0 0 3 11 (60002947245887) true).map Grid.toRows)
private def box11654_11_gram8_right : Option (Grid 12) := box11654_11_gram8_rightRows.map Grid.ofRows
private theorem box11654_11_gram8_right_eq : splitChild? row11654Orientation.signs box11654_11_gram8_run0 0 0 3 11 (60002947245887) true = box11654_11_gram8_right := by decide +kernel

private def box11654_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram8_left.bind (run row11654Orientation.signs 32 0x309890b680b6b09680436043603243619041403132b0613084b943b86184816484b360b38493b463b263b06340636032436132b0613063984398619881939173b2636032326093b863b893b681b3b230b130))).map Grid.toRows)
private def box11654_11_gram9_run0 : Option (Grid 12) := box11654_11_gram9_run0Rows.map Grid.ofRows
private theorem box11654_11_gram9_run0_eq : (box11654_11_gram8_left.bind (run row11654Orientation.signs 32 0x309890b680b6b09680436043603243619041403132b0613084b943b86184816484b360b38493b463b263b06340636032436132b0613063984398619881939173b2636032326093b863b893b681b3b230b130)) = box11654_11_gram9_run0 := by decide +kernel

private def box11654_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram9_run0.bind (run row11654Orientation.signs 9 0x309890b680b6b09680436043603243619041))).map Grid.toRows)
private def box11654_11_gram9_run32 : Option (Grid 12) := box11654_11_gram9_run32Rows.map Grid.ofRows
private theorem box11654_11_gram9_run32_eq : (box11654_11_gram9_run0.bind (run row11654Orientation.signs 9 0x309890b680b6b09680436043603243619041)) = box11654_11_gram9_run32 := by decide +kernel

private theorem box11654_11_gram9_run : box11654_11_gram8_left.bind (run row11654Orientation.signs 41 0x309890b680b6b09680436043603243619041403132b0613084b943b86184816484b360b38493b463b263b06340636032436132b0613063984398619881939173b2636032326093b863b893b681b3b230b130) = box11654_11_gram9_run32 :=
  run_from_eq row11654Orientation.signs 32 9 0x309890b680b6b09680436043603243619041403132b0613084b943b86184816484b360b38493b463b263b06340636032436132b0613063984398619881939173b2636032326093b863b893b681b3b230b130 box11654_11_gram9_run0_eq (box11654_11_gram9_run32_eq)

def box11654_11_gram9 : Tree 12 := .close 41 0x309890b680b6b09680436043603243619041403132b0613084b943b86184816484b360b38493b463b263b06340636032436132b0613063984398619881939173b2636032326093b863b893b681b3b230b130
private theorem box11654_11_gram9_checked : box11654_11_gram9.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box11654_11_gram9_run (by decide +kernel)

private def box11654_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram8_right.bind (run row11654Orientation.signs 32 0x3296923193212130321092b6b296b2632163923132b021306193b263916332b061306198b26391638163603232b061306198b2638163603232606398609881936032903132609130613093b863b8))).map Grid.toRows)
private def box11654_11_gram10_run0 : Option (Grid 12) := box11654_11_gram10_run0Rows.map Grid.ofRows
private theorem box11654_11_gram10_run0_eq : (box11654_11_gram8_right.bind (run row11654Orientation.signs 32 0x3296923193212130321092b6b296b2632163923132b021306193b263916332b061306198b26391638163603232b061306198b2638163603232606398609881936032903132609130613093b863b8)) = box11654_11_gram10_run0 := by decide +kernel

private def box11654_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram10_run0.bind (run row11654Orientation.signs 7 0x3296923193212130321092b6b296))).map Grid.toRows)
private def box11654_11_gram10_run32 : Option (Grid 12) := box11654_11_gram10_run32Rows.map Grid.ofRows
private theorem box11654_11_gram10_run32_eq : (box11654_11_gram10_run0.bind (run row11654Orientation.signs 7 0x3296923193212130321092b6b296)) = box11654_11_gram10_run32 := by decide +kernel

private theorem box11654_11_gram10_run : box11654_11_gram8_right.bind (run row11654Orientation.signs 39 0x3296923193212130321092b6b296b2632163923132b021306193b263916332b061306198b26391638163603232b061306198b2638163603232606398609881936032903132609130613093b863b8) = box11654_11_gram10_run32 :=
  run_from_eq row11654Orientation.signs 32 7 0x3296923193212130321092b6b296b2632163923132b021306193b263916332b061306198b26391638163603232b061306198b2638163603232606398609881936032903132609130613093b863b8 box11654_11_gram10_run0_eq (box11654_11_gram10_run32_eq)

def box11654_11_gram10 : Tree 12 := .close 39 0x3296923193212130321092b6b296b2632163923132b021306193b263916332b061306198b26391638163603232b061306198b2638163603232606398609881936032903132609130613093b863b8
private theorem box11654_11_gram10_checked : box11654_11_gram10.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box11654_11_gram10_run (by decide +kernel)

def box11654_11_gram8 : Tree 12 := .split 3 0x90b860b890b6 3 11 (60002947245887) box11654_11_gram9 box11654_11_gram10
private theorem box11654_11_gram8_checked : box11654_11_gram8.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box11654_11_gram8_run box11654_11_gram8_left_eq box11654_11_gram8_right_eq box11654_11_gram9_checked box11654_11_gram10_checked

private def box11654_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram7_right.bind (run row11654Orientation.signs 2 0x82b9b230))).map Grid.toRows)
private def box11654_11_gram11_run0 : Option (Grid 12) := box11654_11_gram11_run0Rows.map Grid.ofRows
private theorem box11654_11_gram11_run0_eq : (box11654_11_gram7_right.bind (run row11654Orientation.signs 2 0x82b9b230)) = box11654_11_gram11_run0 := by decide +kernel

private theorem box11654_11_gram11_run : box11654_11_gram7_right.bind (run row11654Orientation.signs 2 0x82b9b230) = box11654_11_gram11_run0 :=
  box11654_11_gram11_run0_eq

private def box11654_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_11_gram11_run0 0 0 3 11 (60002947245887) false).map Grid.toRows)
private def box11654_11_gram11_left : Option (Grid 12) := box11654_11_gram11_leftRows.map Grid.ofRows
private theorem box11654_11_gram11_left_eq : splitChild? row11654Orientation.signs box11654_11_gram11_run0 0 0 3 11 (60002947245887) false = box11654_11_gram11_left := by decide +kernel

private def box11654_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_11_gram11_run0 0 0 3 11 (60002947245887) true).map Grid.toRows)
private def box11654_11_gram11_right : Option (Grid 12) := box11654_11_gram11_rightRows.map Grid.ofRows
private theorem box11654_11_gram11_right_eq : splitChild? row11654Orientation.signs box11654_11_gram11_run0 0 0 3 11 (60002947245887) true = box11654_11_gram11_right := by decide +kernel

private def box11654_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram11_left.bind (run row11654Orientation.signs 4 0xb320329893b682b6))).map Grid.toRows)
private def box11654_11_gram12_run0 : Option (Grid 12) := box11654_11_gram12_run0Rows.map Grid.ofRows
private theorem box11654_11_gram12_run0_eq : (box11654_11_gram11_left.bind (run row11654Orientation.signs 4 0xb320329893b682b6)) = box11654_11_gram12_run0 := by decide +kernel

private theorem box11654_11_gram12_run : box11654_11_gram11_left.bind (run row11654Orientation.signs 4 0xb320329893b682b6) = box11654_11_gram12_run0 :=
  box11654_11_gram12_run0_eq

def box11654_11_gram12 : Tree 12 := .close 4 0xb320329893b682b6
private theorem box11654_11_gram12_checked : box11654_11_gram12.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box11654_11_gram12_run (by decide +kernel)

private def box11654_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram11_right.bind (run row11654Orientation.signs 6 0x6320329882b660b393b863b8))).map Grid.toRows)
private def box11654_11_gram13_run0 : Option (Grid 12) := box11654_11_gram13_run0Rows.map Grid.ofRows
private theorem box11654_11_gram13_run0_eq : (box11654_11_gram11_right.bind (run row11654Orientation.signs 6 0x6320329882b660b393b863b8)) = box11654_11_gram13_run0 := by decide +kernel

private theorem box11654_11_gram13_run : box11654_11_gram11_right.bind (run row11654Orientation.signs 6 0x6320329882b660b393b863b8) = box11654_11_gram13_run0 :=
  box11654_11_gram13_run0_eq

def box11654_11_gram13 : Tree 12 := .close 6 0x6320329882b660b393b863b8
private theorem box11654_11_gram13_checked : box11654_11_gram13.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box11654_11_gram13_run (by decide +kernel)

def box11654_11_gram11 : Tree 12 := .split 2 0x82b9b230 3 11 (60002947245887) box11654_11_gram12 box11654_11_gram13
private theorem box11654_11_gram11_checked : box11654_11_gram11.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box11654_11_gram11_run box11654_11_gram11_left_eq box11654_11_gram11_right_eq box11654_11_gram12_checked box11654_11_gram13_checked

def box11654_11_gram7 : Tree 12 := .split 1 0x93b6 0 11 (142912421079201) box11654_11_gram8 box11654_11_gram11
private theorem box11654_11_gram7_checked : box11654_11_gram7.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box11654_11_gram7_run box11654_11_gram7_left_eq box11654_11_gram7_right_eq box11654_11_gram8_checked box11654_11_gram11_checked

private def box11654_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram6_right.bind (run row11654Orientation.signs 5 0x908382b9a3b893b8b263))).map Grid.toRows)
private def box11654_11_gram14_run0 : Option (Grid 12) := box11654_11_gram14_run0Rows.map Grid.ofRows
private theorem box11654_11_gram14_run0_eq : (box11654_11_gram6_right.bind (run row11654Orientation.signs 5 0x908382b9a3b893b8b263)) = box11654_11_gram14_run0 := by decide +kernel

private theorem box11654_11_gram14_run : box11654_11_gram6_right.bind (run row11654Orientation.signs 5 0x908382b9a3b893b8b263) = box11654_11_gram14_run0 :=
  box11654_11_gram14_run0_eq

private def box11654_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_11_gram14_run0 0 0 0 11 (142912421079201) false).map Grid.toRows)
private def box11654_11_gram14_left : Option (Grid 12) := box11654_11_gram14_leftRows.map Grid.ofRows
private theorem box11654_11_gram14_left_eq : splitChild? row11654Orientation.signs box11654_11_gram14_run0 0 0 0 11 (142912421079201) false = box11654_11_gram14_left := by decide +kernel

private def box11654_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_11_gram14_run0 0 0 0 11 (142912421079201) true).map Grid.toRows)
private def box11654_11_gram14_right : Option (Grid 12) := box11654_11_gram14_rightRows.map Grid.ofRows
private theorem box11654_11_gram14_right_eq : splitChild? row11654Orientation.signs box11654_11_gram14_run0 0 0 0 11 (142912421079201) true = box11654_11_gram14_right := by decide +kernel

private def box11654_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram14_left.bind (run row11654Orientation.signs 4 0x4391913090b890b6))).map Grid.toRows)
private def box11654_11_gram15_run0 : Option (Grid 12) := box11654_11_gram15_run0Rows.map Grid.ofRows
private theorem box11654_11_gram15_run0_eq : (box11654_11_gram14_left.bind (run row11654Orientation.signs 4 0x4391913090b890b6)) = box11654_11_gram15_run0 := by decide +kernel

private theorem box11654_11_gram15_run : box11654_11_gram14_left.bind (run row11654Orientation.signs 4 0x4391913090b890b6) = box11654_11_gram15_run0 :=
  box11654_11_gram15_run0_eq

private def box11654_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_11_gram15_run0 0 0 3 11 (128533434192186) false).map Grid.toRows)
private def box11654_11_gram15_left : Option (Grid 12) := box11654_11_gram15_leftRows.map Grid.ofRows
private theorem box11654_11_gram15_left_eq : splitChild? row11654Orientation.signs box11654_11_gram15_run0 0 0 3 11 (128533434192186) false = box11654_11_gram15_left := by decide +kernel

private def box11654_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_11_gram15_run0 0 0 3 11 (128533434192186) true).map Grid.toRows)
private def box11654_11_gram15_right : Option (Grid 12) := box11654_11_gram15_rightRows.map Grid.ofRows
private theorem box11654_11_gram15_right_eq : splitChild? row11654Orientation.signs box11654_11_gram15_run0 0 0 3 11 (128533434192186) true = box11654_11_gram15_right := by decide +kernel

private def box11654_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram15_left.bind (run row11654Orientation.signs 7 0x40314361619881b361b370b3b130))).map Grid.toRows)
private def box11654_11_gram16_run0 : Option (Grid 12) := box11654_11_gram16_run0Rows.map Grid.ofRows
private theorem box11654_11_gram16_run0_eq : (box11654_11_gram15_left.bind (run row11654Orientation.signs 7 0x40314361619881b361b370b3b130)) = box11654_11_gram16_run0 := by decide +kernel

private theorem box11654_11_gram16_run : box11654_11_gram15_left.bind (run row11654Orientation.signs 7 0x40314361619881b361b370b3b130) = box11654_11_gram16_run0 :=
  box11654_11_gram16_run0_eq

private def box11654_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_11_gram16_run0 0 0 0 11 (110258074607948) false).map Grid.toRows)
private def box11654_11_gram16_left : Option (Grid 12) := box11654_11_gram16_leftRows.map Grid.ofRows
private theorem box11654_11_gram16_left_eq : splitChild? row11654Orientation.signs box11654_11_gram16_run0 0 0 0 11 (110258074607948) false = box11654_11_gram16_left := by decide +kernel

private def box11654_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_11_gram16_run0 0 0 0 11 (110258074607948) true).map Grid.toRows)
private def box11654_11_gram16_right : Option (Grid 12) := box11654_11_gram16_rightRows.map Grid.ofRows
private theorem box11654_11_gram16_right_eq : splitChild? row11654Orientation.signs box11654_11_gram16_run0 0 0 0 11 (110258074607948) true = box11654_11_gram16_right := by decide +kernel

private def box11654_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram16_left.bind (run row11654Orientation.signs 23 0x60b9b0986032904140313290431092b6b28640934361903182b09380b260913090b860b8619881b361b380b3b130))).map Grid.toRows)
private def box11654_11_gram17_run0 : Option (Grid 12) := box11654_11_gram17_run0Rows.map Grid.ofRows
private theorem box11654_11_gram17_run0_eq : (box11654_11_gram16_left.bind (run row11654Orientation.signs 23 0x60b9b0986032904140313290431092b6b28640934361903182b09380b260913090b860b8619881b361b380b3b130)) = box11654_11_gram17_run0 := by decide +kernel

private theorem box11654_11_gram17_run : box11654_11_gram16_left.bind (run row11654Orientation.signs 23 0x60b9b0986032904140313290431092b6b28640934361903182b09380b260913090b860b8619881b361b380b3b130) = box11654_11_gram17_run0 :=
  box11654_11_gram17_run0_eq

def box11654_11_gram17 : Tree 12 := .close 23 0x60b9b0986032904140313290431092b6b28640934361903182b09380b260913090b860b8619881b361b380b3b130
private theorem box11654_11_gram17_checked : box11654_11_gram17.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box11654_11_gram17_run (by decide +kernel)

private def box11654_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram16_right.bind (run row11654Orientation.signs 32 0x84b9609892b690b6b2864093603243619041403132b082909340b43061b8609892b690b680b6b2868143a0926132603243619041403132b0a2908290213084b961b86398609892b690b680b6b28640938143613260324361904132b082909340b430213084b961b892b690b6b28663844093a0738143613260329041403132b082909340b430213084b992b690b6b286409343618290613260329041403132b09340b4302130431060b892b690b680b6b286409360324031436182b032b061b8619884b690b6b28682b093806170b260b430913090b860b890b680b670636032436176b032b0b260613060b881b361b3603232b0b130))).map Grid.toRows)
private def box11654_11_gram18_run0 : Option (Grid 12) := box11654_11_gram18_run0Rows.map Grid.ofRows
private theorem box11654_11_gram18_run0_eq : (box11654_11_gram16_right.bind (run row11654Orientation.signs 32 0x84b9609892b690b6b2864093603243619041403132b082909340b43061b8609892b690b680b6b2868143a0926132603243619041403132b0a2908290213084b961b86398609892b690b680b6b28640938143613260324361904132b082909340b430213084b961b892b690b6b28663844093a0738143613260329041403132b082909340b430213084b992b690b6b286409343618290613260329041403132b09340b4302130431060b892b690b680b6b286409360324031436182b032b061b8619884b690b6b28682b093806170b260b430913090b860b890b680b670636032436176b032b0b260613060b881b361b3603232b0b130)) = box11654_11_gram18_run0 := by decide +kernel

private def box11654_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram18_run0.bind (run row11654Orientation.signs 32 0x84b9609892b690b6b2864093603243619041403132b082909340b43061b8609892b690b680b6b2868143a0926132603243619041403132b0a2908290213084b961b86398609892b690b680b6b28640938143613260324361904132b082909340b430213084b961b892b690b6b28663844093a0738143613260329041403132b082909340b430213084b992b690b6b286409343618290613260329041403132b09340b4302130431060b892b690b680b6b28640936032))).map Grid.toRows)
private def box11654_11_gram18_run32 : Option (Grid 12) := box11654_11_gram18_run32Rows.map Grid.ofRows
private theorem box11654_11_gram18_run32_eq : (box11654_11_gram18_run0.bind (run row11654Orientation.signs 32 0x84b9609892b690b6b2864093603243619041403132b082909340b43061b8609892b690b680b6b2868143a0926132603243619041403132b0a2908290213084b961b86398609892b690b680b6b28640938143613260324361904132b082909340b430213084b961b892b690b6b28663844093a0738143613260329041403132b082909340b430213084b992b690b6b286409343618290613260329041403132b09340b4302130431060b892b690b680b6b28640936032)) = box11654_11_gram18_run32 := by decide +kernel

private def box11654_11_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram18_run32.bind (run row11654Orientation.signs 32 0x84b9609892b690b6b2864093603243619041403132b082909340b43061b8609892b690b680b6b2868143a0926132603243619041403132b0a2908290213084b961b86398609892b690b680b6b28640938143613260324361904132b082909340b430213084b961b892b690b6b28663844093a0738143))).map Grid.toRows)
private def box11654_11_gram18_run64 : Option (Grid 12) := box11654_11_gram18_run64Rows.map Grid.ofRows
private theorem box11654_11_gram18_run64_eq : (box11654_11_gram18_run32.bind (run row11654Orientation.signs 32 0x84b9609892b690b6b2864093603243619041403132b082909340b43061b8609892b690b680b6b2868143a0926132603243619041403132b0a2908290213084b961b86398609892b690b680b6b28640938143613260324361904132b082909340b430213084b961b892b690b6b28663844093a0738143)) = box11654_11_gram18_run64 := by decide +kernel

private def box11654_11_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram18_run64.bind (run row11654Orientation.signs 27 0x84b9609892b690b6b2864093603243619041403132b082909340b43061b8609892b690b680b6b2868143a09261326032436190414031))).map Grid.toRows)
private def box11654_11_gram18_run96 : Option (Grid 12) := box11654_11_gram18_run96Rows.map Grid.ofRows
private theorem box11654_11_gram18_run96_eq : (box11654_11_gram18_run64.bind (run row11654Orientation.signs 27 0x84b9609892b690b6b2864093603243619041403132b082909340b43061b8609892b690b680b6b2868143a09261326032436190414031)) = box11654_11_gram18_run96 := by decide +kernel

private theorem box11654_11_gram18_run : box11654_11_gram16_right.bind (run row11654Orientation.signs 123 0x84b9609892b690b6b2864093603243619041403132b082909340b43061b8609892b690b680b6b2868143a0926132603243619041403132b0a2908290213084b961b86398609892b690b680b6b28640938143613260324361904132b082909340b430213084b961b892b690b6b28663844093a0738143613260329041403132b082909340b430213084b992b690b6b286409343618290613260329041403132b09340b4302130431060b892b690b680b6b286409360324031436182b032b061b8619884b690b6b28682b093806170b260b430913090b860b890b680b670636032436176b032b0b260613060b881b361b3603232b0b130) = box11654_11_gram18_run96 :=
  run_from_eq row11654Orientation.signs 32 91 0x84b9609892b690b6b2864093603243619041403132b082909340b43061b8609892b690b680b6b2868143a0926132603243619041403132b0a2908290213084b961b86398609892b690b680b6b28640938143613260324361904132b082909340b430213084b961b892b690b6b28663844093a0738143613260329041403132b082909340b430213084b992b690b6b286409343618290613260329041403132b09340b4302130431060b892b690b680b6b286409360324031436182b032b061b8619884b690b6b28682b093806170b260b430913090b860b890b680b670636032436176b032b0b260613060b881b361b3603232b0b130 box11654_11_gram18_run0_eq (run_from_eq row11654Orientation.signs 32 59 0x84b9609892b690b6b2864093603243619041403132b082909340b43061b8609892b690b680b6b2868143a0926132603243619041403132b0a2908290213084b961b86398609892b690b680b6b28640938143613260324361904132b082909340b430213084b961b892b690b6b28663844093a0738143613260329041403132b082909340b430213084b992b690b6b286409343618290613260329041403132b09340b4302130431060b892b690b680b6b28640936032 box11654_11_gram18_run32_eq (run_from_eq row11654Orientation.signs 32 27 0x84b9609892b690b6b2864093603243619041403132b082909340b43061b8609892b690b680b6b2868143a0926132603243619041403132b0a2908290213084b961b86398609892b690b680b6b28640938143613260324361904132b082909340b430213084b961b892b690b6b28663844093a0738143 box11654_11_gram18_run64_eq (box11654_11_gram18_run96_eq)))

private def box11654_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_11_gram18_run96 0 0 3 11 (111521679139431) false).map Grid.toRows)
private def box11654_11_gram18_left : Option (Grid 12) := box11654_11_gram18_leftRows.map Grid.ofRows
private theorem box11654_11_gram18_left_eq : splitChild? row11654Orientation.signs box11654_11_gram18_run96 0 0 3 11 (111521679139431) false = box11654_11_gram18_left := by decide +kernel

private def box11654_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_11_gram18_run96 0 0 3 11 (111521679139431) true).map Grid.toRows)
private def box11654_11_gram18_right : Option (Grid 12) := box11654_11_gram18_rightRows.map Grid.ofRows
private theorem box11654_11_gram18_right_eq : splitChild? row11654Orientation.signs box11654_11_gram18_run96 0 0 3 11 (111521679139431) true = box11654_11_gram18_right := by decide +kernel

private def box11654_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram18_left.bind (run row11654Orientation.signs 32 0x42a5a254a4834263436132b0a290613084b964b963b861986098a387a08792b690b680b6b286a49587b381b370b38143a09260329041403187b032b0a2908290b430b1309130))).map Grid.toRows)
private def box11654_11_gram19_run0 : Option (Grid 12) := box11654_11_gram19_run0Rows.map Grid.ofRows
private theorem box11654_11_gram19_run0_eq : (box11654_11_gram18_left.bind (run row11654Orientation.signs 32 0x42a5a254a4834263436132b0a290613084b964b963b861986098a387a08792b690b680b6b286a49587b381b370b38143a09260329041403187b032b0a2908290b430b1309130)) = box11654_11_gram19_run0 := by decide +kernel

private def box11654_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram19_run0.bind (run row11654Orientation.signs 3 0x42a5a254a483))).map Grid.toRows)
private def box11654_11_gram19_run32 : Option (Grid 12) := box11654_11_gram19_run32Rows.map Grid.ofRows
private theorem box11654_11_gram19_run32_eq : (box11654_11_gram19_run0.bind (run row11654Orientation.signs 3 0x42a5a254a483)) = box11654_11_gram19_run32 := by decide +kernel

private theorem box11654_11_gram19_run : box11654_11_gram18_left.bind (run row11654Orientation.signs 35 0x42a5a254a4834263436132b0a290613084b964b963b861986098a387a08792b690b680b6b286a49587b381b370b38143a09260329041403187b032b0a2908290b430b1309130) = box11654_11_gram19_run32 :=
  run_from_eq row11654Orientation.signs 32 3 0x42a5a254a4834263436132b0a290613084b964b963b861986098a387a08792b690b680b6b286a49587b381b370b38143a09260329041403187b032b0a2908290b430b1309130 box11654_11_gram19_run0_eq (box11654_11_gram19_run32_eq)

def box11654_11_gram19 : Tree 12 := .close 35 0x42a5a254a4834263436132b0a290613084b964b963b861986098a387a08792b690b680b6b286a49587b381b370b38143a09260329041403187b032b0a2908290b430b1309130
private theorem box11654_11_gram19_checked : box11654_11_gram19.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box11654_11_gram19_run (by decide +kernel)

private def box11654_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram18_right.bind (run row11654Orientation.signs 32 0xa254a2934293a4839263436132b0b2809340613084b964b9a3b893b861b86098a3b763b782b690b642a5a49581b380b3a483b183b083b463b2638143a290b430b130))).map Grid.toRows)
private def box11654_11_gram20_run0 : Option (Grid 12) := box11654_11_gram20_run0Rows.map Grid.ofRows
private theorem box11654_11_gram20_run0_eq : (box11654_11_gram18_right.bind (run row11654Orientation.signs 32 0xa254a2934293a4839263436132b0b2809340613084b964b9a3b893b861b86098a3b763b782b690b642a5a49581b380b3a483b183b083b463b2638143a290b430b130)) = box11654_11_gram20_run0 := by decide +kernel

private def box11654_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram20_run0.bind (run row11654Orientation.signs 1 0xa254))).map Grid.toRows)
private def box11654_11_gram20_run32 : Option (Grid 12) := box11654_11_gram20_run32Rows.map Grid.ofRows
private theorem box11654_11_gram20_run32_eq : (box11654_11_gram20_run0.bind (run row11654Orientation.signs 1 0xa254)) = box11654_11_gram20_run32 := by decide +kernel

private theorem box11654_11_gram20_run : box11654_11_gram18_right.bind (run row11654Orientation.signs 33 0xa254a2934293a4839263436132b0b2809340613084b964b9a3b893b861b86098a3b763b782b690b642a5a49581b380b3a483b183b083b463b2638143a290b430b130) = box11654_11_gram20_run32 :=
  run_from_eq row11654Orientation.signs 32 1 0xa254a2934293a4839263436132b0b2809340613084b964b9a3b893b861b86098a3b763b782b690b642a5a49581b380b3a483b183b083b463b2638143a290b430b130 box11654_11_gram20_run0_eq (box11654_11_gram20_run32_eq)

def box11654_11_gram20 : Tree 12 := .close 33 0xa254a2934293a4839263436132b0b2809340613084b964b9a3b893b861b86098a3b763b782b690b642a5a49581b380b3a483b183b083b463b2638143a290b430b130
private theorem box11654_11_gram20_checked : box11654_11_gram20.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box11654_11_gram20_run (by decide +kernel)

def box11654_11_gram18 : Tree 12 := .split 123 0x84b9609892b690b6b2864093603243619041403132b082909340b43061b8609892b690b680b6b2868143a0926132603243619041403132b0a2908290213084b961b86398609892b690b680b6b28640938143613260324361904132b082909340b430213084b961b892b690b6b28663844093a0738143613260329041403132b082909340b430213084b992b690b6b286409343618290613260329041403132b09340b4302130431060b892b690b680b6b286409360324031436182b032b061b8619884b690b6b28682b093806170b260b430913090b860b890b680b670636032436176b032b0b260613060b881b361b3603232b0b130 3 11 (111521679139431) box11654_11_gram19 box11654_11_gram20
private theorem box11654_11_gram18_checked : box11654_11_gram18.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box11654_11_gram18_run box11654_11_gram18_left_eq box11654_11_gram18_right_eq box11654_11_gram19_checked box11654_11_gram20_checked

def box11654_11_gram16 : Tree 12 := .split 7 0x40314361619881b361b370b3b130 0 11 (110258074607948) box11654_11_gram17 box11654_11_gram18
private theorem box11654_11_gram16_checked : box11654_11_gram16.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box11654_11_gram16_run box11654_11_gram16_left_eq box11654_11_gram16_right_eq box11654_11_gram17_checked box11654_11_gram18_checked

private def box11654_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram15_right.bind (run row11654Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11654_11_gram21_run0 : Option (Grid 12) := box11654_11_gram21_run0Rows.map Grid.ofRows
private theorem box11654_11_gram21_run0_eq : (box11654_11_gram15_right.bind (run row11654Orientation.signs 1 0xb083)) = box11654_11_gram21_run0 := by decide +kernel

private theorem box11654_11_gram21_run : box11654_11_gram15_right.bind (run row11654Orientation.signs 1 0xb083) = box11654_11_gram21_run0 :=
  box11654_11_gram21_run0_eq

def box11654_11_gram21 : Tree 12 := .close 1 0xb083
private theorem box11654_11_gram21_checked : box11654_11_gram21.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box11654_11_gram21_run (by decide +kernel)

def box11654_11_gram15 : Tree 12 := .split 4 0x4391913090b890b6 3 11 (128533434192186) box11654_11_gram16 box11654_11_gram21
private theorem box11654_11_gram15_checked : box11654_11_gram15.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box11654_11_gram15_run box11654_11_gram15_left_eq box11654_11_gram15_right_eq box11654_11_gram16_checked box11654_11_gram21_checked

private theorem box11654_11_gram22_run : box11654_11_gram14_right.bind (run row11654Orientation.signs 0 0x0) = box11654_11_gram14_right :=
  run_from_zero row11654Orientation.signs 0 box11654_11_gram14_right

private def box11654_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_11_gram14_right 0 0 3 11 (128533434192186) false).map Grid.toRows)
private def box11654_11_gram22_left : Option (Grid 12) := box11654_11_gram22_leftRows.map Grid.ofRows
private theorem box11654_11_gram22_left_eq : splitChild? row11654Orientation.signs box11654_11_gram14_right 0 0 3 11 (128533434192186) false = box11654_11_gram22_left := by decide +kernel

private def box11654_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_11_gram14_right 0 0 3 11 (128533434192186) true).map Grid.toRows)
private def box11654_11_gram22_right : Option (Grid 12) := box11654_11_gram22_rightRows.map Grid.ofRows
private theorem box11654_11_gram22_right_eq : splitChild? row11654Orientation.signs box11654_11_gram14_right 0 0 3 11 (128533434192186) true = box11654_11_gram22_right := by decide +kernel

private theorem box11654_11_gram23_run : box11654_11_gram22_left.bind (run row11654Orientation.signs 0 0x0) = box11654_11_gram22_left :=
  run_from_zero row11654Orientation.signs 0 box11654_11_gram22_left

private def box11654_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_11_gram22_left 0 0 0 11 (175566767550454) false).map Grid.toRows)
private def box11654_11_gram23_left : Option (Grid 12) := box11654_11_gram23_leftRows.map Grid.ofRows
private theorem box11654_11_gram23_left_eq : splitChild? row11654Orientation.signs box11654_11_gram22_left 0 0 0 11 (175566767550454) false = box11654_11_gram23_left := by decide +kernel

private def box11654_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_11_gram22_left 0 0 0 11 (175566767550454) true).map Grid.toRows)
private def box11654_11_gram23_right : Option (Grid 12) := box11654_11_gram23_rightRows.map Grid.ofRows
private theorem box11654_11_gram23_right_eq : splitChild? row11654Orientation.signs box11654_11_gram22_left 0 0 0 11 (175566767550454) true = box11654_11_gram23_right := by decide +kernel

private def box11654_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram23_left.bind (run row11654Orientation.signs 27 0x4031421043614031213061b840636132436132b0b260813061302130632060b880b6603232b0b26060b8609890b681b3603232b0b130))).map Grid.toRows)
private def box11654_11_gram24_run0 : Option (Grid 12) := box11654_11_gram24_run0Rows.map Grid.ofRows
private theorem box11654_11_gram24_run0_eq : (box11654_11_gram23_left.bind (run row11654Orientation.signs 27 0x4031421043614031213061b840636132436132b0b260813061302130632060b880b6603232b0b26060b8609890b681b3603232b0b130)) = box11654_11_gram24_run0 := by decide +kernel

private theorem box11654_11_gram24_run : box11654_11_gram23_left.bind (run row11654Orientation.signs 27 0x4031421043614031213061b840636132436132b0b260813061302130632060b880b6603232b0b26060b8609890b681b3603232b0b130) = box11654_11_gram24_run0 :=
  box11654_11_gram24_run0_eq

private def box11654_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_11_gram24_run0 0 0 3 11 (111521679139431) false).map Grid.toRows)
private def box11654_11_gram24_left : Option (Grid 12) := box11654_11_gram24_leftRows.map Grid.ofRows
private theorem box11654_11_gram24_left_eq : splitChild? row11654Orientation.signs box11654_11_gram24_run0 0 0 3 11 (111521679139431) false = box11654_11_gram24_left := by decide +kernel

private def box11654_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_11_gram24_run0 0 0 3 11 (111521679139431) true).map Grid.toRows)
private def box11654_11_gram24_right : Option (Grid 12) := box11654_11_gram24_rightRows.map Grid.ofRows
private theorem box11654_11_gram24_right_eq : splitChild? row11654Orientation.signs box11654_11_gram24_run0 0 0 3 11 (111521679139431) true = box11654_11_gram24_right := by decide +kernel

private def box11654_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram24_left.bind (run row11654Orientation.signs 7 0x632032b882b6b28682b332b0b230))).map Grid.toRows)
private def box11654_11_gram25_run0 : Option (Grid 12) := box11654_11_gram25_run0Rows.map Grid.ofRows
private theorem box11654_11_gram25_run0_eq : (box11654_11_gram24_left.bind (run row11654Orientation.signs 7 0x632032b882b6b28682b332b0b230)) = box11654_11_gram25_run0 := by decide +kernel

private theorem box11654_11_gram25_run : box11654_11_gram24_left.bind (run row11654Orientation.signs 7 0x632032b882b6b28682b332b0b230) = box11654_11_gram25_run0 :=
  box11654_11_gram25_run0_eq

def box11654_11_gram25 : Tree 12 := .close 7 0x632032b882b6b28682b332b0b230
private theorem box11654_11_gram25_checked : box11654_11_gram25.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box11654_11_gram25_run (by decide +kernel)

private def box11654_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram24_right.bind (run row11654Orientation.signs 27 0x42a5a254a293a48392634263436132909340613084b964b9a3b893b861b890b8a3b763b792b690b680b6b463b263603232b0b430b130))).map Grid.toRows)
private def box11654_11_gram26_run0 : Option (Grid 12) := box11654_11_gram26_run0Rows.map Grid.ofRows
private theorem box11654_11_gram26_run0_eq : (box11654_11_gram24_right.bind (run row11654Orientation.signs 27 0x42a5a254a293a48392634263436132909340613084b964b9a3b893b861b890b8a3b763b792b690b680b6b463b263603232b0b430b130)) = box11654_11_gram26_run0 := by decide +kernel

private theorem box11654_11_gram26_run : box11654_11_gram24_right.bind (run row11654Orientation.signs 27 0x42a5a254a293a48392634263436132909340613084b964b9a3b893b861b890b8a3b763b792b690b680b6b463b263603232b0b430b130) = box11654_11_gram26_run0 :=
  box11654_11_gram26_run0_eq

def box11654_11_gram26 : Tree 12 := .close 27 0x42a5a254a293a48392634263436132909340613084b964b9a3b893b861b890b8a3b763b792b690b680b6b463b263603232b0b430b130
private theorem box11654_11_gram26_checked : box11654_11_gram26.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box11654_11_gram26_run (by decide +kernel)

def box11654_11_gram24 : Tree 12 := .split 27 0x4031421043614031213061b840636132436132b0b260813061302130632060b880b6603232b0b26060b8609890b681b3603232b0b130 3 11 (111521679139431) box11654_11_gram25 box11654_11_gram26
private theorem box11654_11_gram24_checked : box11654_11_gram24.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box11654_11_gram24_run box11654_11_gram24_left_eq box11654_11_gram24_right_eq box11654_11_gram25_checked box11654_11_gram26_checked

private def box11654_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram23_right.bind (run row11654Orientation.signs 3 0x32b0b2302130))).map Grid.toRows)
private def box11654_11_gram27_run0 : Option (Grid 12) := box11654_11_gram27_run0Rows.map Grid.ofRows
private theorem box11654_11_gram27_run0_eq : (box11654_11_gram23_right.bind (run row11654Orientation.signs 3 0x32b0b2302130)) = box11654_11_gram27_run0 := by decide +kernel

private theorem box11654_11_gram27_run : box11654_11_gram23_right.bind (run row11654Orientation.signs 3 0x32b0b2302130) = box11654_11_gram27_run0 :=
  box11654_11_gram27_run0_eq

private def box11654_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_11_gram27_run0 0 0 3 11 (111521679139431) false).map Grid.toRows)
private def box11654_11_gram27_left : Option (Grid 12) := box11654_11_gram27_leftRows.map Grid.ofRows
private theorem box11654_11_gram27_left_eq : splitChild? row11654Orientation.signs box11654_11_gram27_run0 0 0 3 11 (111521679139431) false = box11654_11_gram27_left := by decide +kernel

private def box11654_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_11_gram27_run0 0 0 3 11 (111521679139431) true).map Grid.toRows)
private def box11654_11_gram27_right : Option (Grid 12) := box11654_11_gram27_rightRows.map Grid.ofRows
private theorem box11654_11_gram27_right_eq : splitChild? row11654Orientation.signs box11654_11_gram27_run0 0 0 3 11 (111521679139431) true = box11654_11_gram27_right := by decide +kernel

private def box11654_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram27_left.bind (run row11654Orientation.signs 10 0xb821b2802130321021b882b681b380b3b230b130))).map Grid.toRows)
private def box11654_11_gram28_run0 : Option (Grid 12) := box11654_11_gram28_run0Rows.map Grid.ofRows
private theorem box11654_11_gram28_run0_eq : (box11654_11_gram27_left.bind (run row11654Orientation.signs 10 0xb821b2802130321021b882b681b380b3b230b130)) = box11654_11_gram28_run0 := by decide +kernel

private theorem box11654_11_gram28_run : box11654_11_gram27_left.bind (run row11654Orientation.signs 10 0xb821b2802130321021b882b681b380b3b230b130) = box11654_11_gram28_run0 :=
  box11654_11_gram28_run0_eq

def box11654_11_gram28 : Tree 12 := .close 10 0xb821b2802130321021b882b681b380b3b230b130
private theorem box11654_11_gram28_checked : box11654_11_gram28.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box11654_11_gram28_run (by decide +kernel)

private def box11654_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram27_right.bind (run row11654Orientation.signs 10 0x632060b832b680b660b3b263b06363b7603232b0))).map Grid.toRows)
private def box11654_11_gram29_run0 : Option (Grid 12) := box11654_11_gram29_run0Rows.map Grid.ofRows
private theorem box11654_11_gram29_run0_eq : (box11654_11_gram27_right.bind (run row11654Orientation.signs 10 0x632060b832b680b660b3b263b06363b7603232b0)) = box11654_11_gram29_run0 := by decide +kernel

private theorem box11654_11_gram29_run : box11654_11_gram27_right.bind (run row11654Orientation.signs 10 0x632060b832b680b660b3b263b06363b7603232b0) = box11654_11_gram29_run0 :=
  box11654_11_gram29_run0_eq

def box11654_11_gram29 : Tree 12 := .close 10 0x632060b832b680b660b3b263b06363b7603232b0
private theorem box11654_11_gram29_checked : box11654_11_gram29.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box11654_11_gram29_run (by decide +kernel)

def box11654_11_gram27 : Tree 12 := .split 3 0x32b0b2302130 3 11 (111521679139431) box11654_11_gram28 box11654_11_gram29
private theorem box11654_11_gram27_checked : box11654_11_gram27.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box11654_11_gram27_run box11654_11_gram27_left_eq box11654_11_gram27_right_eq box11654_11_gram28_checked box11654_11_gram29_checked

def box11654_11_gram23 : Tree 12 := .split 0 0x0 0 11 (175566767550454) box11654_11_gram24 box11654_11_gram27
private theorem box11654_11_gram23_checked : box11654_11_gram23.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box11654_11_gram23_run box11654_11_gram23_left_eq box11654_11_gram23_right_eq box11654_11_gram24_checked box11654_11_gram27_checked

private def box11654_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_11_gram22_right.bind (run row11654Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box11654_11_gram30_run0 : Option (Grid 12) := box11654_11_gram30_run0Rows.map Grid.ofRows
private theorem box11654_11_gram30_run0_eq : (box11654_11_gram22_right.bind (run row11654Orientation.signs 1 0x63b7)) = box11654_11_gram30_run0 := by decide +kernel

private theorem box11654_11_gram30_run : box11654_11_gram22_right.bind (run row11654Orientation.signs 1 0x63b7) = box11654_11_gram30_run0 :=
  box11654_11_gram30_run0_eq

def box11654_11_gram30 : Tree 12 := .close 1 0x63b7
private theorem box11654_11_gram30_checked : box11654_11_gram30.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box11654_11_gram30_run (by decide +kernel)

def box11654_11_gram22 : Tree 12 := .split 0 0x0 3 11 (128533434192186) box11654_11_gram23 box11654_11_gram30
private theorem box11654_11_gram22_checked : box11654_11_gram22.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box11654_11_gram22_run box11654_11_gram22_left_eq box11654_11_gram22_right_eq box11654_11_gram23_checked box11654_11_gram30_checked

def box11654_11_gram14 : Tree 12 := .split 5 0x908382b9a3b893b8b263 0 11 (142912421079201) box11654_11_gram15 box11654_11_gram22
private theorem box11654_11_gram14_checked : box11654_11_gram14.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box11654_11_gram14_run box11654_11_gram14_left_eq box11654_11_gram14_right_eq box11654_11_gram15_checked box11654_11_gram22_checked

def box11654_11_gram6 : Tree 12 := .split 0 0x0 3 11 (94509924086677) box11654_11_gram7 box11654_11_gram14
private theorem box11654_11_gram6_checked : box11654_11_gram6.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box11654_11_gram6_run box11654_11_gram6_left_eq box11654_11_gram6_right_eq box11654_11_gram7_checked box11654_11_gram14_checked

def box11654_11_gram0 : Tree 12 := .split 3 0xb08360323260 0 11 (77603728136695) box11654_11_gram1 box11654_11_gram6
private theorem box11654_11_gram0_checked : box11654_11_gram0.checkToFrom row11654Orientation.signs (fun _ => false) box11654_11_start = true :=
  Tree.checkToFrom_split_eq box11654_11_gram0_run box11654_11_gram0_left_eq box11654_11_gram0_right_eq box11654_11_gram1_checked box11654_11_gram6_checked

def box11654_11 : CoherenceTree 12 := .box box11654_11_gram0

theorem box11654_11_checked : box11654_11.withAngles row11654Pattern row11654Orientation.signs row11654Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11654Pattern) (s := row11654Orientation.signs) (cuts := row11654Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box11654_11_gram0)
    box11654_11_start_eq box11654_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
