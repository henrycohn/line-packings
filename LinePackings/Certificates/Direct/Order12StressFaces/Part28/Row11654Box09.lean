module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11654 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11654_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11654Pattern row11654Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box11654_9_start : Option (Grid 12) := box11654_9_startRows.map Grid.ofRows
private theorem box11654_9_start_eq : (some (angleStart row11654Pattern row11654Cuts (207112806300908, 207482242207841))) = box11654_9_start := by decide +kernel

private def box11654_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_start.bind (run row11654Orientation.signs 2 0xb0836032))).map Grid.toRows)
private def box11654_9_gram0_run0 : Option (Grid 12) := box11654_9_gram0_run0Rows.map Grid.ofRows
private theorem box11654_9_gram0_run0_eq : (box11654_9_start.bind (run row11654Orientation.signs 2 0xb0836032)) = box11654_9_gram0_run0 := by decide +kernel

private theorem box11654_9_gram0_run : box11654_9_start.bind (run row11654Orientation.signs 2 0xb0836032) = box11654_9_gram0_run0 :=
  box11654_9_gram0_run0_eq

private def box11654_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_9_gram0_run0 0 0 0 11 (74258262961043) false).map Grid.toRows)
private def box11654_9_gram0_left : Option (Grid 12) := box11654_9_gram0_leftRows.map Grid.ofRows
private theorem box11654_9_gram0_left_eq : splitChild? row11654Orientation.signs box11654_9_gram0_run0 0 0 0 11 (74258262961043) false = box11654_9_gram0_left := by decide +kernel

private def box11654_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_9_gram0_run0 0 0 0 11 (74258262961043) true).map Grid.toRows)
private def box11654_9_gram0_right : Option (Grid 12) := box11654_9_gram0_rightRows.map Grid.ofRows
private theorem box11654_9_gram0_right_eq : splitChild? row11654Orientation.signs box11654_9_gram0_run0 0 0 0 11 (74258262961043) true = box11654_9_gram0_right := by decide +kernel

private theorem box11654_9_gram1_run : box11654_9_gram0_left.bind (run row11654Orientation.signs 0 0x0) = box11654_9_gram0_left :=
  run_from_zero row11654Orientation.signs 0 box11654_9_gram0_left

private def box11654_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_9_gram0_left 0 0 0 11 (7646273337644) false).map Grid.toRows)
private def box11654_9_gram1_left : Option (Grid 12) := box11654_9_gram1_leftRows.map Grid.ofRows
private theorem box11654_9_gram1_left_eq : splitChild? row11654Orientation.signs box11654_9_gram0_left 0 0 0 11 (7646273337644) false = box11654_9_gram1_left := by decide +kernel

private def box11654_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_9_gram0_left 0 0 0 11 (7646273337644) true).map Grid.toRows)
private def box11654_9_gram1_right : Option (Grid 12) := box11654_9_gram1_rightRows.map Grid.ofRows
private theorem box11654_9_gram1_right_eq : splitChild? row11654Orientation.signs box11654_9_gram0_left 0 0 0 11 (7646273337644) true = box11654_9_gram1_right := by decide +kernel

private def box11654_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram1_left.bind (run row11654Orientation.signs 14 0x9310918381639031613093b863b890b860b893b690b680b360b3b380))).map Grid.toRows)
private def box11654_9_gram2_run0 : Option (Grid 12) := box11654_9_gram2_run0Rows.map Grid.ofRows
private theorem box11654_9_gram2_run0_eq : (box11654_9_gram1_left.bind (run row11654Orientation.signs 14 0x9310918381639031613093b863b890b860b893b690b680b360b3b380)) = box11654_9_gram2_run0 := by decide +kernel

private theorem box11654_9_gram2_run : box11654_9_gram1_left.bind (run row11654Orientation.signs 14 0x9310918381639031613093b863b890b860b893b690b680b360b3b380) = box11654_9_gram2_run0 :=
  box11654_9_gram2_run0_eq

def box11654_9_gram2 : Tree 12 := .close 14 0x9310918381639031613093b863b890b860b893b690b680b360b3b380
private theorem box11654_9_gram2_checked : box11654_9_gram2.checkToFrom row11654Orientation.signs (fun _ => false) box11654_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box11654_9_gram2_run (by decide +kernel)

private def box11654_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram1_right.bind (run row11654Orientation.signs 2 0x90b890b6))).map Grid.toRows)
private def box11654_9_gram3_run0 : Option (Grid 12) := box11654_9_gram3_run0Rows.map Grid.ofRows
private theorem box11654_9_gram3_run0_eq : (box11654_9_gram1_right.bind (run row11654Orientation.signs 2 0x90b890b6)) = box11654_9_gram3_run0 := by decide +kernel

private theorem box11654_9_gram3_run : box11654_9_gram1_right.bind (run row11654Orientation.signs 2 0x90b890b6) = box11654_9_gram3_run0 :=
  box11654_9_gram3_run0_eq

private def box11654_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_9_gram3_run0 0 0 3 11 (74866082713711) false).map Grid.toRows)
private def box11654_9_gram3_left : Option (Grid 12) := box11654_9_gram3_leftRows.map Grid.ofRows
private theorem box11654_9_gram3_left_eq : splitChild? row11654Orientation.signs box11654_9_gram3_run0 0 0 3 11 (74866082713711) false = box11654_9_gram3_left := by decide +kernel

private def box11654_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_9_gram3_run0 0 0 3 11 (74866082713711) true).map Grid.toRows)
private def box11654_9_gram3_right : Option (Grid 12) := box11654_9_gram3_rightRows.map Grid.ofRows
private theorem box11654_9_gram3_right_eq : splitChild? row11654Orientation.signs box11654_9_gram3_run0 0 0 3 11 (74866082713711) true = box11654_9_gram3_right := by decide +kernel

private def box11654_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram3_left.bind (run row11654Orientation.signs 18 0x841081b980b940b9b1948493b46343619031913061988193918393b893b681b361b3b130))).map Grid.toRows)
private def box11654_9_gram4_run0 : Option (Grid 12) := box11654_9_gram4_run0Rows.map Grid.ofRows
private theorem box11654_9_gram4_run0_eq : (box11654_9_gram3_left.bind (run row11654Orientation.signs 18 0x841081b980b940b9b1948493b46343619031913061988193918393b893b681b361b3b130)) = box11654_9_gram4_run0 := by decide +kernel

private theorem box11654_9_gram4_run : box11654_9_gram3_left.bind (run row11654Orientation.signs 18 0x841081b980b940b9b1948493b46343619031913061988193918393b893b681b361b3b130) = box11654_9_gram4_run0 :=
  box11654_9_gram4_run0_eq

def box11654_9_gram4 : Tree 12 := .close 18 0x841081b980b940b9b1948493b46343619031913061988193918393b893b681b361b3b130
private theorem box11654_9_gram4_checked : box11654_9_gram4.checkToFrom row11654Orientation.signs (fun _ => false) box11654_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box11654_9_gram4_run (by decide +kernel)

private def box11654_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram3_right.bind (run row11654Orientation.signs 7 0x931090319380913093b890b8b083))).map Grid.toRows)
private def box11654_9_gram5_run0 : Option (Grid 12) := box11654_9_gram5_run0Rows.map Grid.ofRows
private theorem box11654_9_gram5_run0_eq : (box11654_9_gram3_right.bind (run row11654Orientation.signs 7 0x931090319380913093b890b8b083)) = box11654_9_gram5_run0 := by decide +kernel

private theorem box11654_9_gram5_run : box11654_9_gram3_right.bind (run row11654Orientation.signs 7 0x931090319380913093b890b8b083) = box11654_9_gram5_run0 :=
  box11654_9_gram5_run0_eq

def box11654_9_gram5 : Tree 12 := .close 7 0x931090319380913093b890b8b083
private theorem box11654_9_gram5_checked : box11654_9_gram5.checkToFrom row11654Orientation.signs (fun _ => false) box11654_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box11654_9_gram5_run (by decide +kernel)

def box11654_9_gram3 : Tree 12 := .split 2 0x90b890b6 3 11 (74866082713711) box11654_9_gram4 box11654_9_gram5
private theorem box11654_9_gram3_checked : box11654_9_gram3.checkToFrom row11654Orientation.signs (fun _ => false) box11654_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box11654_9_gram3_run box11654_9_gram3_left_eq box11654_9_gram3_right_eq box11654_9_gram4_checked box11654_9_gram5_checked

def box11654_9_gram1 : Tree 12 := .split 0 0x0 0 11 (7646273337644) box11654_9_gram2 box11654_9_gram3
private theorem box11654_9_gram1_checked : box11654_9_gram1.checkToFrom row11654Orientation.signs (fun _ => false) box11654_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box11654_9_gram1_run box11654_9_gram1_left_eq box11654_9_gram1_right_eq box11654_9_gram2_checked box11654_9_gram3_checked

private theorem box11654_9_gram6_run : box11654_9_gram0_right.bind (run row11654Orientation.signs 0 0x0) = box11654_9_gram0_right :=
  run_from_zero row11654Orientation.signs 0 box11654_9_gram0_right

private def box11654_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_9_gram0_right 0 0 3 11 (94791783171388) false).map Grid.toRows)
private def box11654_9_gram6_left : Option (Grid 12) := box11654_9_gram6_leftRows.map Grid.ofRows
private theorem box11654_9_gram6_left_eq : splitChild? row11654Orientation.signs box11654_9_gram0_right 0 0 3 11 (94791783171388) false = box11654_9_gram6_left := by decide +kernel

private def box11654_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_9_gram0_right 0 0 3 11 (94791783171388) true).map Grid.toRows)
private def box11654_9_gram6_right : Option (Grid 12) := box11654_9_gram6_rightRows.map Grid.ofRows
private theorem box11654_9_gram6_right_eq : splitChild? row11654Orientation.signs box11654_9_gram0_right 0 0 3 11 (94791783171388) true = box11654_9_gram6_right := by decide +kernel

private def box11654_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram6_left.bind (run row11654Orientation.signs 1 0x93b6))).map Grid.toRows)
private def box11654_9_gram7_run0 : Option (Grid 12) := box11654_9_gram7_run0Rows.map Grid.ofRows
private theorem box11654_9_gram7_run0_eq : (box11654_9_gram6_left.bind (run row11654Orientation.signs 1 0x93b6)) = box11654_9_gram7_run0 := by decide +kernel

private theorem box11654_9_gram7_run : box11654_9_gram6_left.bind (run row11654Orientation.signs 1 0x93b6) = box11654_9_gram7_run0 :=
  box11654_9_gram7_run0_eq

private def box11654_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_9_gram7_run0 0 0 0 11 (140870252584442) false).map Grid.toRows)
private def box11654_9_gram7_left : Option (Grid 12) := box11654_9_gram7_leftRows.map Grid.ofRows
private theorem box11654_9_gram7_left_eq : splitChild? row11654Orientation.signs box11654_9_gram7_run0 0 0 0 11 (140870252584442) false = box11654_9_gram7_left := by decide +kernel

private def box11654_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_9_gram7_run0 0 0 0 11 (140870252584442) true).map Grid.toRows)
private def box11654_9_gram7_right : Option (Grid 12) := box11654_9_gram7_rightRows.map Grid.ofRows
private theorem box11654_9_gram7_right_eq : splitChild? row11654Orientation.signs box11654_9_gram7_run0 0 0 0 11 (140870252584442) true = box11654_9_gram7_right := by decide +kernel

private def box11654_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram7_left.bind (run row11654Orientation.signs 5 0x6032326090b860b890b6))).map Grid.toRows)
private def box11654_9_gram8_run0 : Option (Grid 12) := box11654_9_gram8_run0Rows.map Grid.ofRows
private theorem box11654_9_gram8_run0_eq : (box11654_9_gram7_left.bind (run row11654Orientation.signs 5 0x6032326090b860b890b6)) = box11654_9_gram8_run0 := by decide +kernel

private theorem box11654_9_gram8_run : box11654_9_gram7_left.bind (run row11654Orientation.signs 5 0x6032326090b860b890b6) = box11654_9_gram8_run0 :=
  box11654_9_gram8_run0_eq

private def box11654_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_9_gram8_run0 0 0 3 11 (59054595016651) false).map Grid.toRows)
private def box11654_9_gram8_left : Option (Grid 12) := box11654_9_gram8_leftRows.map Grid.ofRows
private theorem box11654_9_gram8_left_eq : splitChild? row11654Orientation.signs box11654_9_gram8_run0 0 0 3 11 (59054595016651) false = box11654_9_gram8_left := by decide +kernel

private def box11654_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_9_gram8_run0 0 0 3 11 (59054595016651) true).map Grid.toRows)
private def box11654_9_gram8_right : Option (Grid 12) := box11654_9_gram8_rightRows.map Grid.ofRows
private theorem box11654_9_gram8_right_eq : splitChild? row11654Orientation.signs box11654_9_gram8_run0 0 0 3 11 (59054595016651) true = box11654_9_gram8_right := by decide +kernel

private def box11654_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram8_left.bind (run row11654Orientation.signs 18 0x304143b884b38493b46340636032436161306398439861988193917393b893b681b3b130))).map Grid.toRows)
private def box11654_9_gram9_run0 : Option (Grid 12) := box11654_9_gram9_run0Rows.map Grid.ofRows
private theorem box11654_9_gram9_run0_eq : (box11654_9_gram8_left.bind (run row11654Orientation.signs 18 0x304143b884b38493b46340636032436161306398439861988193917393b893b681b3b130)) = box11654_9_gram9_run0 := by decide +kernel

private theorem box11654_9_gram9_run : box11654_9_gram8_left.bind (run row11654Orientation.signs 18 0x304143b884b38493b46340636032436161306398439861988193917393b893b681b3b130) = box11654_9_gram9_run0 :=
  box11654_9_gram9_run0_eq

def box11654_9_gram9 : Tree 12 := .close 18 0x304143b884b38493b46340636032436161306398439861988193917393b893b681b3b130
private theorem box11654_9_gram9_checked : box11654_9_gram9.checkToFrom row11654Orientation.signs (fun _ => false) box11654_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box11654_9_gram9_run (by decide +kernel)

private def box11654_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram8_right.bind (run row11654Orientation.signs 32 0x9062603232919231903193212130321092b6b296916321639063923121306193916332b0613061986098b2639163816391326032903132b09130613021306398619881939183b2636032326093b863b881b3b130))).map Grid.toRows)
private def box11654_9_gram10_run0 : Option (Grid 12) := box11654_9_gram10_run0Rows.map Grid.ofRows
private theorem box11654_9_gram10_run0_eq : (box11654_9_gram8_right.bind (run row11654Orientation.signs 32 0x9062603232919231903193212130321092b6b296916321639063923121306193916332b0613061986098b2639163816391326032903132b09130613021306398619881939183b2636032326093b863b881b3b130)) = box11654_9_gram10_run0 := by decide +kernel

private def box11654_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram10_run0.bind (run row11654Orientation.signs 10 0x9062603232919231903193212130321092b6b296))).map Grid.toRows)
private def box11654_9_gram10_run32 : Option (Grid 12) := box11654_9_gram10_run32Rows.map Grid.ofRows
private theorem box11654_9_gram10_run32_eq : (box11654_9_gram10_run0.bind (run row11654Orientation.signs 10 0x9062603232919231903193212130321092b6b296)) = box11654_9_gram10_run32 := by decide +kernel

private theorem box11654_9_gram10_run : box11654_9_gram8_right.bind (run row11654Orientation.signs 42 0x9062603232919231903193212130321092b6b296916321639063923121306193916332b0613061986098b2639163816391326032903132b09130613021306398619881939183b2636032326093b863b881b3b130) = box11654_9_gram10_run32 :=
  run_from_eq row11654Orientation.signs 32 10 0x9062603232919231903193212130321092b6b296916321639063923121306193916332b0613061986098b2639163816391326032903132b09130613021306398619881939183b2636032326093b863b881b3b130 box11654_9_gram10_run0_eq (box11654_9_gram10_run32_eq)

def box11654_9_gram10 : Tree 12 := .close 42 0x9062603232919231903193212130321092b6b296916321639063923121306193916332b0613061986098b2639163816391326032903132b09130613021306398619881939183b2636032326093b863b881b3b130
private theorem box11654_9_gram10_checked : box11654_9_gram10.checkToFrom row11654Orientation.signs (fun _ => false) box11654_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box11654_9_gram10_run (by decide +kernel)

def box11654_9_gram8 : Tree 12 := .split 5 0x6032326090b860b890b6 3 11 (59054595016651) box11654_9_gram9 box11654_9_gram10
private theorem box11654_9_gram8_checked : box11654_9_gram8.checkToFrom row11654Orientation.signs (fun _ => false) box11654_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box11654_9_gram8_run box11654_9_gram8_left_eq box11654_9_gram8_right_eq box11654_9_gram9_checked box11654_9_gram10_checked

private def box11654_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram7_right.bind (run row11654Orientation.signs 5 0x82b6b230326082b9b230))).map Grid.toRows)
private def box11654_9_gram11_run0 : Option (Grid 12) := box11654_9_gram11_run0Rows.map Grid.ofRows
private theorem box11654_9_gram11_run0_eq : (box11654_9_gram7_right.bind (run row11654Orientation.signs 5 0x82b6b230326082b9b230)) = box11654_9_gram11_run0 := by decide +kernel

private theorem box11654_9_gram11_run : box11654_9_gram7_right.bind (run row11654Orientation.signs 5 0x82b6b230326082b9b230) = box11654_9_gram11_run0 :=
  box11654_9_gram11_run0_eq

private def box11654_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_9_gram11_run0 0 0 3 11 (59054595016651) false).map Grid.toRows)
private def box11654_9_gram11_left : Option (Grid 12) := box11654_9_gram11_leftRows.map Grid.ofRows
private theorem box11654_9_gram11_left_eq : splitChild? row11654Orientation.signs box11654_9_gram11_run0 0 0 3 11 (59054595016651) false = box11654_9_gram11_left := by decide +kernel

private def box11654_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_9_gram11_run0 0 0 3 11 (59054595016651) true).map Grid.toRows)
private def box11654_9_gram11_right : Option (Grid 12) := box11654_9_gram11_rightRows.map Grid.ofRows
private theorem box11654_9_gram11_right_eq : splitChild? row11654Orientation.signs box11654_9_gram11_run0 0 0 3 11 (59054595016651) true = box11654_9_gram11_right := by decide +kernel

private def box11654_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram11_left.bind (run row11654Orientation.signs 3 0xb320329893b6))).map Grid.toRows)
private def box11654_9_gram12_run0 : Option (Grid 12) := box11654_9_gram12_run0Rows.map Grid.ofRows
private theorem box11654_9_gram12_run0_eq : (box11654_9_gram11_left.bind (run row11654Orientation.signs 3 0xb320329893b6)) = box11654_9_gram12_run0 := by decide +kernel

private theorem box11654_9_gram12_run : box11654_9_gram11_left.bind (run row11654Orientation.signs 3 0xb320329893b6) = box11654_9_gram12_run0 :=
  box11654_9_gram12_run0_eq

def box11654_9_gram12 : Tree 12 := .close 3 0xb320329893b6
private theorem box11654_9_gram12_checked : box11654_9_gram12.checkToFrom row11654Orientation.signs (fun _ => false) box11654_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box11654_9_gram12_run (by decide +kernel)

private def box11654_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram11_right.bind (run row11654Orientation.signs 12 0x209892b682b690b660b3b263b063603232b0b23063b832b8))).map Grid.toRows)
private def box11654_9_gram13_run0 : Option (Grid 12) := box11654_9_gram13_run0Rows.map Grid.ofRows
private theorem box11654_9_gram13_run0_eq : (box11654_9_gram11_right.bind (run row11654Orientation.signs 12 0x209892b682b690b660b3b263b063603232b0b23063b832b8)) = box11654_9_gram13_run0 := by decide +kernel

private theorem box11654_9_gram13_run : box11654_9_gram11_right.bind (run row11654Orientation.signs 12 0x209892b682b690b660b3b263b063603232b0b23063b832b8) = box11654_9_gram13_run0 :=
  box11654_9_gram13_run0_eq

def box11654_9_gram13 : Tree 12 := .close 12 0x209892b682b690b660b3b263b063603232b0b23063b832b8
private theorem box11654_9_gram13_checked : box11654_9_gram13.checkToFrom row11654Orientation.signs (fun _ => false) box11654_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box11654_9_gram13_run (by decide +kernel)

def box11654_9_gram11 : Tree 12 := .split 5 0x82b6b230326082b9b230 3 11 (59054595016651) box11654_9_gram12 box11654_9_gram13
private theorem box11654_9_gram11_checked : box11654_9_gram11.checkToFrom row11654Orientation.signs (fun _ => false) box11654_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box11654_9_gram11_run box11654_9_gram11_left_eq box11654_9_gram11_right_eq box11654_9_gram12_checked box11654_9_gram13_checked

def box11654_9_gram7 : Tree 12 := .split 1 0x93b6 0 11 (140870252584442) box11654_9_gram8 box11654_9_gram11
private theorem box11654_9_gram7_checked : box11654_9_gram7.checkToFrom row11654Orientation.signs (fun _ => false) box11654_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box11654_9_gram7_run box11654_9_gram7_left_eq box11654_9_gram7_right_eq box11654_9_gram8_checked box11654_9_gram11_checked

private def box11654_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram6_right.bind (run row11654Orientation.signs 6 0x82b6908382b9a3b893b8b263))).map Grid.toRows)
private def box11654_9_gram14_run0 : Option (Grid 12) := box11654_9_gram14_run0Rows.map Grid.ofRows
private theorem box11654_9_gram14_run0_eq : (box11654_9_gram6_right.bind (run row11654Orientation.signs 6 0x82b6908382b9a3b893b8b263)) = box11654_9_gram14_run0 := by decide +kernel

private theorem box11654_9_gram14_run : box11654_9_gram6_right.bind (run row11654Orientation.signs 6 0x82b6908382b9a3b893b8b263) = box11654_9_gram14_run0 :=
  box11654_9_gram14_run0_eq

private def box11654_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_9_gram14_run0 0 0 0 11 (140870252584442) false).map Grid.toRows)
private def box11654_9_gram14_left : Option (Grid 12) := box11654_9_gram14_leftRows.map Grid.ofRows
private theorem box11654_9_gram14_left_eq : splitChild? row11654Orientation.signs box11654_9_gram14_run0 0 0 0 11 (140870252584442) false = box11654_9_gram14_left := by decide +kernel

private def box11654_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_9_gram14_run0 0 0 0 11 (140870252584442) true).map Grid.toRows)
private def box11654_9_gram14_right : Option (Grid 12) := box11654_9_gram14_rightRows.map Grid.ofRows
private theorem box11654_9_gram14_right_eq : splitChild? row11654Orientation.signs box11654_9_gram14_run0 0 0 0 11 (140870252584442) true = box11654_9_gram14_right := by decide +kernel

private def box11654_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram14_left.bind (run row11654Orientation.signs 5 0x4391913090b860b890b6))).map Grid.toRows)
private def box11654_9_gram15_run0 : Option (Grid 12) := box11654_9_gram15_run0Rows.map Grid.ofRows
private theorem box11654_9_gram15_run0_eq : (box11654_9_gram14_left.bind (run row11654Orientation.signs 5 0x4391913090b860b890b6)) = box11654_9_gram15_run0 := by decide +kernel

private theorem box11654_9_gram15_run : box11654_9_gram14_left.bind (run row11654Orientation.signs 5 0x4391913090b860b890b6) = box11654_9_gram15_run0 :=
  box11654_9_gram15_run0_eq

private def box11654_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_9_gram15_run0 0 0 3 11 (130234361849636) false).map Grid.toRows)
private def box11654_9_gram15_left : Option (Grid 12) := box11654_9_gram15_leftRows.map Grid.ofRows
private theorem box11654_9_gram15_left_eq : splitChild? row11654Orientation.signs box11654_9_gram15_run0 0 0 3 11 (130234361849636) false = box11654_9_gram15_left := by decide +kernel

private def box11654_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_9_gram15_run0 0 0 3 11 (130234361849636) true).map Grid.toRows)
private def box11654_9_gram15_right : Option (Grid 12) := box11654_9_gram15_rightRows.map Grid.ofRows
private theorem box11654_9_gram15_right_eq : splitChild? row11654Orientation.signs box11654_9_gram15_run0 0 0 3 11 (130234361849636) true = box11654_9_gram15_right := by decide +kernel

private def box11654_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram15_left.bind (run row11654Orientation.signs 2 0x76b370b3))).map Grid.toRows)
private def box11654_9_gram16_run0 : Option (Grid 12) := box11654_9_gram16_run0Rows.map Grid.ofRows
private theorem box11654_9_gram16_run0_eq : (box11654_9_gram15_left.bind (run row11654Orientation.signs 2 0x76b370b3)) = box11654_9_gram16_run0 := by decide +kernel

private theorem box11654_9_gram16_run : box11654_9_gram15_left.bind (run row11654Orientation.signs 2 0x76b370b3) = box11654_9_gram16_run0 :=
  box11654_9_gram16_run0_eq

private def box11654_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_9_gram16_run0 0 0 0 11 (107564257772742) false).map Grid.toRows)
private def box11654_9_gram16_left : Option (Grid 12) := box11654_9_gram16_leftRows.map Grid.ofRows
private theorem box11654_9_gram16_left_eq : splitChild? row11654Orientation.signs box11654_9_gram16_run0 0 0 0 11 (107564257772742) false = box11654_9_gram16_left := by decide +kernel

private def box11654_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_9_gram16_run0 0 0 0 11 (107564257772742) true).map Grid.toRows)
private def box11654_9_gram16_right : Option (Grid 12) := box11654_9_gram16_rightRows.map Grid.ofRows
private theorem box11654_9_gram16_right_eq : splitChild? row11654Orientation.signs box11654_9_gram16_run0 0 0 0 11 (107564257772742) true = box11654_9_gram16_right := by decide +kernel

private def box11654_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram16_left.bind (run row11654Orientation.signs 15 0x90434091403191309310436190319380913090b8619881b361b380b3b130))).map Grid.toRows)
private def box11654_9_gram17_run0 : Option (Grid 12) := box11654_9_gram17_run0Rows.map Grid.ofRows
private theorem box11654_9_gram17_run0_eq : (box11654_9_gram16_left.bind (run row11654Orientation.signs 15 0x90434091403191309310436190319380913090b8619881b361b380b3b130)) = box11654_9_gram17_run0 := by decide +kernel

private theorem box11654_9_gram17_run : box11654_9_gram16_left.bind (run row11654Orientation.signs 15 0x90434091403191309310436190319380913090b8619881b361b380b3b130) = box11654_9_gram17_run0 :=
  box11654_9_gram17_run0_eq

def box11654_9_gram17 : Tree 12 := .close 15 0x90434091403191309310436190319380913090b8619881b361b380b3b130
private theorem box11654_9_gram17_checked : box11654_9_gram17.checkToFrom row11654Orientation.signs (fun _ => false) box11654_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box11654_9_gram17_run (by decide +kernel)

private def box11654_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram16_right.bind (run row11654Orientation.signs 32 0x924191302130321042b992b690b6b296b286928642a5219482646493a483426392438243439293426432603243619041a2903290934084b963986198609890b680b6928642a5a25442934093a07370638143603290414031a490a290829032909340b430913021304310609890b680b6928642a5a49563844093a0737063a092603290414031a4908490a29082903290934063204310609892b690b680b6b2864093a0737063a092613260329041403182b032b0934090b6b286409360324361403182b032b093802130431061b890b860b8619892b690b680b6b286a2934093613260324361403182b032b09380617091302130a0b890b860b8619890b680b6b28670636032436176b082b032b06170b260613091b860b880b681b3603232b0b260b130))).map Grid.toRows)
private def box11654_9_gram18_run0 : Option (Grid 12) := box11654_9_gram18_run0Rows.map Grid.ofRows
private theorem box11654_9_gram18_run0_eq : (box11654_9_gram16_right.bind (run row11654Orientation.signs 32 0x924191302130321042b992b690b6b296b286928642a5219482646493a483426392438243439293426432603243619041a2903290934084b963986198609890b680b6928642a5a25442934093a07370638143603290414031a490a290829032909340b430913021304310609890b680b6928642a5a49563844093a0737063a092603290414031a4908490a29082903290934063204310609892b690b680b6b2864093a0737063a092613260329041403182b032b0934090b6b286409360324361403182b032b093802130431061b890b860b8619892b690b680b6b286a2934093613260324361403182b032b09380617091302130a0b890b860b8619890b680b6b28670636032436176b082b032b06170b260613091b860b880b681b3603232b0b260b130)) = box11654_9_gram18_run0 := by decide +kernel

private def box11654_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram18_run0.bind (run row11654Orientation.signs 32 0x924191302130321042b992b690b6b296b286928642a5219482646493a483426392438243439293426432603243619041a2903290934084b963986198609890b680b6928642a5a25442934093a07370638143603290414031a490a290829032909340b430913021304310609890b680b6928642a5a49563844093a0737063a092603290414031a4908490a29082903290934063204310609892b690b680b6b2864093a0737063a092613260329041403182b032b0934090b6b286409360324361403182b032b093802130431061b890b860b8619892b690b680b6b286a293409361326032))).map Grid.toRows)
private def box11654_9_gram18_run32 : Option (Grid 12) := box11654_9_gram18_run32Rows.map Grid.ofRows
private theorem box11654_9_gram18_run32_eq : (box11654_9_gram18_run0.bind (run row11654Orientation.signs 32 0x924191302130321042b992b690b6b296b286928642a5219482646493a483426392438243439293426432603243619041a2903290934084b963986198609890b680b6928642a5a25442934093a07370638143603290414031a490a290829032909340b430913021304310609890b680b6928642a5a49563844093a0737063a092603290414031a4908490a29082903290934063204310609892b690b680b6b2864093a0737063a092613260329041403182b032b0934090b6b286409360324361403182b032b093802130431061b890b860b8619892b690b680b6b286a293409361326032)) = box11654_9_gram18_run32 := by decide +kernel

private def box11654_9_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram18_run32.bind (run row11654Orientation.signs 32 0x924191302130321042b992b690b6b296b286928642a5219482646493a483426392438243439293426432603243619041a2903290934084b963986198609890b680b6928642a5a25442934093a07370638143603290414031a490a290829032909340b430913021304310609890b680b6928642a5a49563844093a0737063a092603290414031a4908490a29082903290934063204310609892b690b680b6b2864093a073))).map Grid.toRows)
private def box11654_9_gram18_run64 : Option (Grid 12) := box11654_9_gram18_run64Rows.map Grid.ofRows
private theorem box11654_9_gram18_run64_eq : (box11654_9_gram18_run32.bind (run row11654Orientation.signs 32 0x924191302130321042b992b690b6b296b286928642a5219482646493a483426392438243439293426432603243619041a2903290934084b963986198609890b680b6928642a5a25442934093a07370638143603290414031a490a290829032909340b430913021304310609890b680b6928642a5a49563844093a0737063a092603290414031a4908490a29082903290934063204310609892b690b680b6b2864093a073)) = box11654_9_gram18_run64 := by decide +kernel

private def box11654_9_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram18_run64.bind (run row11654Orientation.signs 32 0x924191302130321042b992b690b6b296b286928642a5219482646493a483426392438243439293426432603243619041a2903290934084b963986198609890b680b6928642a5a25442934093a07370638143603290414031a490a290829032909340b430))).map Grid.toRows)
private def box11654_9_gram18_run96 : Option (Grid 12) := box11654_9_gram18_run96Rows.map Grid.ofRows
private theorem box11654_9_gram18_run96_eq : (box11654_9_gram18_run64.bind (run row11654Orientation.signs 32 0x924191302130321042b992b690b6b296b286928642a5219482646493a483426392438243439293426432603243619041a2903290934084b963986198609890b680b6928642a5a25442934093a07370638143603290414031a490a290829032909340b430)) = box11654_9_gram18_run96 := by decide +kernel

private def box11654_9_gram18_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram18_run96.bind (run row11654Orientation.signs 18 0x924191302130321042b992b690b6b296b286928642a5219482646493a483426392438243))).map Grid.toRows)
private def box11654_9_gram18_run128 : Option (Grid 12) := box11654_9_gram18_run128Rows.map Grid.ofRows
private theorem box11654_9_gram18_run128_eq : (box11654_9_gram18_run96.bind (run row11654Orientation.signs 18 0x924191302130321042b992b690b6b296b286928642a5219482646493a483426392438243)) = box11654_9_gram18_run128 := by decide +kernel

private theorem box11654_9_gram18_run : box11654_9_gram16_right.bind (run row11654Orientation.signs 146 0x924191302130321042b992b690b6b296b286928642a5219482646493a483426392438243439293426432603243619041a2903290934084b963986198609890b680b6928642a5a25442934093a07370638143603290414031a490a290829032909340b430913021304310609890b680b6928642a5a49563844093a0737063a092603290414031a4908490a29082903290934063204310609892b690b680b6b2864093a0737063a092613260329041403182b032b0934090b6b286409360324361403182b032b093802130431061b890b860b8619892b690b680b6b286a2934093613260324361403182b032b09380617091302130a0b890b860b8619890b680b6b28670636032436176b082b032b06170b260613091b860b880b681b3603232b0b260b130) = box11654_9_gram18_run128 :=
  run_from_eq row11654Orientation.signs 32 114 0x924191302130321042b992b690b6b296b286928642a5219482646493a483426392438243439293426432603243619041a2903290934084b963986198609890b680b6928642a5a25442934093a07370638143603290414031a490a290829032909340b430913021304310609890b680b6928642a5a49563844093a0737063a092603290414031a4908490a29082903290934063204310609892b690b680b6b2864093a0737063a092613260329041403182b032b0934090b6b286409360324361403182b032b093802130431061b890b860b8619892b690b680b6b286a2934093613260324361403182b032b09380617091302130a0b890b860b8619890b680b6b28670636032436176b082b032b06170b260613091b860b880b681b3603232b0b260b130 box11654_9_gram18_run0_eq (run_from_eq row11654Orientation.signs 32 82 0x924191302130321042b992b690b6b296b286928642a5219482646493a483426392438243439293426432603243619041a2903290934084b963986198609890b680b6928642a5a25442934093a07370638143603290414031a490a290829032909340b430913021304310609890b680b6928642a5a49563844093a0737063a092603290414031a4908490a29082903290934063204310609892b690b680b6b2864093a0737063a092613260329041403182b032b0934090b6b286409360324361403182b032b093802130431061b890b860b8619892b690b680b6b286a293409361326032 box11654_9_gram18_run32_eq (run_from_eq row11654Orientation.signs 32 50 0x924191302130321042b992b690b6b296b286928642a5219482646493a483426392438243439293426432603243619041a2903290934084b963986198609890b680b6928642a5a25442934093a07370638143603290414031a490a290829032909340b430913021304310609890b680b6928642a5a49563844093a0737063a092603290414031a4908490a29082903290934063204310609892b690b680b6b2864093a073 box11654_9_gram18_run64_eq (run_from_eq row11654Orientation.signs 32 18 0x924191302130321042b992b690b6b296b286928642a5219482646493a483426392438243439293426432603243619041a2903290934084b963986198609890b680b6928642a5a25442934093a07370638143603290414031a490a290829032909340b430 box11654_9_gram18_run96_eq (box11654_9_gram18_run128_eq))))

def box11654_9_gram18 : Tree 12 := .close 146 0x924191302130321042b992b690b6b296b286928642a5219482646493a483426392438243439293426432603243619041a2903290934084b963986198609890b680b6928642a5a25442934093a07370638143603290414031a490a290829032909340b430913021304310609890b680b6928642a5a49563844093a0737063a092603290414031a4908490a29082903290934063204310609892b690b680b6b2864093a0737063a092613260329041403182b032b0934090b6b286409360324361403182b032b093802130431061b890b860b8619892b690b680b6b286a2934093613260324361403182b032b09380617091302130a0b890b860b8619890b680b6b28670636032436176b082b032b06170b260613091b860b880b681b3603232b0b260b130
private theorem box11654_9_gram18_checked : box11654_9_gram18.checkToFrom row11654Orientation.signs (fun _ => false) box11654_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box11654_9_gram18_run (by decide +kernel)

def box11654_9_gram16 : Tree 12 := .split 2 0x76b370b3 0 11 (107564257772742) box11654_9_gram17 box11654_9_gram18
private theorem box11654_9_gram16_checked : box11654_9_gram16.checkToFrom row11654Orientation.signs (fun _ => false) box11654_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box11654_9_gram16_run box11654_9_gram16_left_eq box11654_9_gram16_right_eq box11654_9_gram17_checked box11654_9_gram18_checked

private def box11654_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram15_right.bind (run row11654Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11654_9_gram19_run0 : Option (Grid 12) := box11654_9_gram19_run0Rows.map Grid.ofRows
private theorem box11654_9_gram19_run0_eq : (box11654_9_gram15_right.bind (run row11654Orientation.signs 1 0xb083)) = box11654_9_gram19_run0 := by decide +kernel

private theorem box11654_9_gram19_run : box11654_9_gram15_right.bind (run row11654Orientation.signs 1 0xb083) = box11654_9_gram19_run0 :=
  box11654_9_gram19_run0_eq

def box11654_9_gram19 : Tree 12 := .close 1 0xb083
private theorem box11654_9_gram19_checked : box11654_9_gram19.checkToFrom row11654Orientation.signs (fun _ => false) box11654_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box11654_9_gram19_run (by decide +kernel)

def box11654_9_gram15 : Tree 12 := .split 5 0x4391913090b860b890b6 3 11 (130234361849636) box11654_9_gram16 box11654_9_gram19
private theorem box11654_9_gram15_checked : box11654_9_gram15.checkToFrom row11654Orientation.signs (fun _ => false) box11654_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box11654_9_gram15_run box11654_9_gram15_left_eq box11654_9_gram15_right_eq box11654_9_gram16_checked box11654_9_gram19_checked

private theorem box11654_9_gram20_run : box11654_9_gram14_right.bind (run row11654Orientation.signs 0 0x0) = box11654_9_gram14_right :=
  run_from_zero row11654Orientation.signs 0 box11654_9_gram14_right

private def box11654_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_9_gram14_right 0 0 3 11 (130252729238703) false).map Grid.toRows)
private def box11654_9_gram20_left : Option (Grid 12) := box11654_9_gram20_leftRows.map Grid.ofRows
private theorem box11654_9_gram20_left_eq : splitChild? row11654Orientation.signs box11654_9_gram14_right 0 0 3 11 (130252729238703) false = box11654_9_gram20_left := by decide +kernel

private def box11654_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_9_gram14_right 0 0 3 11 (130252729238703) true).map Grid.toRows)
private def box11654_9_gram20_right : Option (Grid 12) := box11654_9_gram20_rightRows.map Grid.ofRows
private theorem box11654_9_gram20_right_eq : splitChild? row11654Orientation.signs box11654_9_gram14_right 0 0 3 11 (130252729238703) true = box11654_9_gram20_right := by decide +kernel

private def box11654_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram20_left.bind (run row11654Orientation.signs 2 0x32b0b230))).map Grid.toRows)
private def box11654_9_gram21_run0 : Option (Grid 12) := box11654_9_gram21_run0Rows.map Grid.ofRows
private theorem box11654_9_gram21_run0_eq : (box11654_9_gram20_left.bind (run row11654Orientation.signs 2 0x32b0b230)) = box11654_9_gram21_run0 := by decide +kernel

private theorem box11654_9_gram21_run : box11654_9_gram20_left.bind (run row11654Orientation.signs 2 0x32b0b230) = box11654_9_gram21_run0 :=
  box11654_9_gram21_run0_eq

private def box11654_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_9_gram21_run0 0 0 0 11 (174176247396141) false).map Grid.toRows)
private def box11654_9_gram21_left : Option (Grid 12) := box11654_9_gram21_leftRows.map Grid.ofRows
private theorem box11654_9_gram21_left_eq : splitChild? row11654Orientation.signs box11654_9_gram21_run0 0 0 0 11 (174176247396141) false = box11654_9_gram21_left := by decide +kernel

private def box11654_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_9_gram21_run0 0 0 0 11 (174176247396141) true).map Grid.toRows)
private def box11654_9_gram21_right : Option (Grid 12) := box11654_9_gram21_rightRows.map Grid.ofRows
private theorem box11654_9_gram21_right_eq : splitChild? row11654Orientation.signs box11654_9_gram21_run0 0 0 0 11 (174176247396141) true = box11654_9_gram21_right := by decide +kernel

private def box11654_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram21_left.bind (run row11654Orientation.signs 32 0xa254a293a4834263a3924392a452934264324321a2902130321084b992b6b496b28642a52194a2546493a48342638243a45293426432436184b9b496b48642a5a254426364324361a490a290214092b6b28642a5a495a0926432a490a29082909540a2544093a09292b6b28642a5a25450424031a4908490a290829092b6b28642a5a49595a44263a09243614031a490a290829091b861b892b690b6b286a49595a4a0737063a092613243614031829081302130632061b890b860b892b690b680b6b28661326032436132b0a2908290b26091308130613021306320a0b890b860b892b690b680b6a073603232b0b26060b8609890b681b370b3603232b0b130))).map Grid.toRows)
private def box11654_9_gram22_run0 : Option (Grid 12) := box11654_9_gram22_run0Rows.map Grid.ofRows
private theorem box11654_9_gram22_run0_eq : (box11654_9_gram21_left.bind (run row11654Orientation.signs 32 0xa254a293a4834263a3924392a452934264324321a2902130321084b992b6b496b28642a52194a2546493a48342638243a45293426432436184b9b496b48642a5a254426364324361a490a290214092b6b28642a5a495a0926432a490a29082909540a2544093a09292b6b28642a5a25450424031a4908490a290829092b6b28642a5a49595a44263a09243614031a490a290829091b861b892b690b6b286a49595a4a0737063a092613243614031829081302130632061b890b860b892b690b680b6b28661326032436132b0a2908290b26091308130613021306320a0b890b860b892b690b680b6a073603232b0b26060b8609890b681b370b3603232b0b130)) = box11654_9_gram22_run0 := by decide +kernel

private def box11654_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram22_run0.bind (run row11654Orientation.signs 32 0xa254a293a4834263a3924392a452934264324321a2902130321084b992b6b496b28642a52194a2546493a48342638243a45293426432436184b9b496b48642a5a254426364324361a490a290214092b6b28642a5a495a0926432a490a29082909540a2544093a09292b6b28642a5a25450424031a4908490a290829092b6b28642a5a49595a44263a09243614031a490a290829091b861b892b690b6b286a49595a4a0737063a092613243614031829081302130632061b890b860b892b690b6))).map Grid.toRows)
private def box11654_9_gram22_run32 : Option (Grid 12) := box11654_9_gram22_run32Rows.map Grid.ofRows
private theorem box11654_9_gram22_run32_eq : (box11654_9_gram22_run0.bind (run row11654Orientation.signs 32 0xa254a293a4834263a3924392a452934264324321a2902130321084b992b6b496b28642a52194a2546493a48342638243a45293426432436184b9b496b48642a5a254426364324361a490a290214092b6b28642a5a495a0926432a490a29082909540a2544093a09292b6b28642a5a25450424031a4908490a290829092b6b28642a5a49595a44263a09243614031a490a290829091b861b892b690b6b286a49595a4a0737063a092613243614031829081302130632061b890b860b892b690b6)) = box11654_9_gram22_run32 := by decide +kernel

private def box11654_9_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram22_run32.bind (run row11654Orientation.signs 32 0xa254a293a4834263a3924392a452934264324321a2902130321084b992b6b496b28642a52194a2546493a48342638243a45293426432436184b9b496b48642a5a254426364324361a490a290214092b6b28642a5a495a0926432a490a29082909540a2544093a09292b6b28642a5a25450424031a4908490a290829092b6b286))).map Grid.toRows)
private def box11654_9_gram22_run64 : Option (Grid 12) := box11654_9_gram22_run64Rows.map Grid.ofRows
private theorem box11654_9_gram22_run64_eq : (box11654_9_gram22_run32.bind (run row11654Orientation.signs 32 0xa254a293a4834263a3924392a452934264324321a2902130321084b992b6b496b28642a52194a2546493a48342638243a45293426432436184b9b496b48642a5a254426364324361a490a290214092b6b28642a5a495a0926432a490a29082909540a2544093a09292b6b28642a5a25450424031a4908490a290829092b6b286)) = box11654_9_gram22_run64 := by decide +kernel

private def box11654_9_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram22_run64.bind (run row11654Orientation.signs 32 0xa254a293a4834263a3924392a452934264324321a2902130321084b992b6b496b28642a52194a2546493a48342638243a45293426432436184b9b496b48642a5))).map Grid.toRows)
private def box11654_9_gram22_run96 : Option (Grid 12) := box11654_9_gram22_run96Rows.map Grid.ofRows
private theorem box11654_9_gram22_run96_eq : (box11654_9_gram22_run64.bind (run row11654Orientation.signs 32 0xa254a293a4834263a3924392a452934264324321a2902130321084b992b6b496b28642a52194a2546493a48342638243a45293426432436184b9b496b48642a5)) = box11654_9_gram22_run96 := by decide +kernel

private theorem box11654_9_gram22_run : box11654_9_gram21_left.bind (run row11654Orientation.signs 128 0xa254a293a4834263a3924392a452934264324321a2902130321084b992b6b496b28642a52194a2546493a48342638243a45293426432436184b9b496b48642a5a254426364324361a490a290214092b6b28642a5a495a0926432a490a29082909540a2544093a09292b6b28642a5a25450424031a4908490a290829092b6b28642a5a49595a44263a09243614031a490a290829091b861b892b690b6b286a49595a4a0737063a092613243614031829081302130632061b890b860b892b690b680b6b28661326032436132b0a2908290b26091308130613021306320a0b890b860b892b690b680b6a073603232b0b26060b8609890b681b370b3603232b0b130) = box11654_9_gram22_run96 :=
  run_from_eq row11654Orientation.signs 32 96 0xa254a293a4834263a3924392a452934264324321a2902130321084b992b6b496b28642a52194a2546493a48342638243a45293426432436184b9b496b48642a5a254426364324361a490a290214092b6b28642a5a495a0926432a490a29082909540a2544093a09292b6b28642a5a25450424031a4908490a290829092b6b28642a5a49595a44263a09243614031a490a290829091b861b892b690b6b286a49595a4a0737063a092613243614031829081302130632061b890b860b892b690b680b6b28661326032436132b0a2908290b26091308130613021306320a0b890b860b892b690b680b6a073603232b0b26060b8609890b681b370b3603232b0b130 box11654_9_gram22_run0_eq (run_from_eq row11654Orientation.signs 32 64 0xa254a293a4834263a3924392a452934264324321a2902130321084b992b6b496b28642a52194a2546493a48342638243a45293426432436184b9b496b48642a5a254426364324361a490a290214092b6b28642a5a495a0926432a490a29082909540a2544093a09292b6b28642a5a25450424031a4908490a290829092b6b28642a5a49595a44263a09243614031a490a290829091b861b892b690b6b286a49595a4a0737063a092613243614031829081302130632061b890b860b892b690b6 box11654_9_gram22_run32_eq (run_from_eq row11654Orientation.signs 32 32 0xa254a293a4834263a3924392a452934264324321a2902130321084b992b6b496b28642a52194a2546493a48342638243a45293426432436184b9b496b48642a5a254426364324361a490a290214092b6b28642a5a495a0926432a490a29082909540a2544093a09292b6b28642a5a25450424031a4908490a290829092b6b286 box11654_9_gram22_run64_eq (box11654_9_gram22_run96_eq)))

def box11654_9_gram22 : Tree 12 := .close 128 0xa254a293a4834263a3924392a452934264324321a2902130321084b992b6b496b28642a52194a2546493a48342638243a45293426432436184b9b496b48642a5a254426364324361a490a290214092b6b28642a5a495a0926432a490a29082909540a2544093a09292b6b28642a5a25450424031a4908490a290829092b6b28642a5a49595a44263a09243614031a490a290829091b861b892b690b6b286a49595a4a0737063a092613243614031829081302130632061b890b860b892b690b680b6b28661326032436132b0a2908290b26091308130613021306320a0b890b860b892b690b680b6a073603232b0b26060b8609890b681b370b3603232b0b130
private theorem box11654_9_gram22_checked : box11654_9_gram22.checkToFrom row11654Orientation.signs (fun _ => false) box11654_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box11654_9_gram22_run (by decide +kernel)

private def box11654_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram21_right.bind (run row11654Orientation.signs 4 0x213082b632b0b230))).map Grid.toRows)
private def box11654_9_gram23_run0 : Option (Grid 12) := box11654_9_gram23_run0Rows.map Grid.ofRows
private theorem box11654_9_gram23_run0_eq : (box11654_9_gram21_right.bind (run row11654Orientation.signs 4 0x213082b632b0b230)) = box11654_9_gram23_run0 := by decide +kernel

private theorem box11654_9_gram23_run : box11654_9_gram21_right.bind (run row11654Orientation.signs 4 0x213082b632b0b230) = box11654_9_gram23_run0 :=
  box11654_9_gram23_run0_eq

private def box11654_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_9_gram23_run0 0 0 3 11 (112522256205045) false).map Grid.toRows)
private def box11654_9_gram23_left : Option (Grid 12) := box11654_9_gram23_leftRows.map Grid.ofRows
private theorem box11654_9_gram23_left_eq : splitChild? row11654Orientation.signs box11654_9_gram23_run0 0 0 3 11 (112522256205045) false = box11654_9_gram23_left := by decide +kernel

private def box11654_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_9_gram23_run0 0 0 3 11 (112522256205045) true).map Grid.toRows)
private def box11654_9_gram23_right : Option (Grid 12) := box11654_9_gram23_rightRows.map Grid.ofRows
private theorem box11654_9_gram23_right_eq : splitChild? row11654Orientation.signs box11654_9_gram23_run0 0 0 3 11 (112522256205045) true = box11654_9_gram23_right := by decide +kernel

private def box11654_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram23_left.bind (run row11654Orientation.signs 9 0xb280b230321021b882b681b380b3b230b130))).map Grid.toRows)
private def box11654_9_gram24_run0 : Option (Grid 12) := box11654_9_gram24_run0Rows.map Grid.ofRows
private theorem box11654_9_gram24_run0_eq : (box11654_9_gram23_left.bind (run row11654Orientation.signs 9 0xb280b230321021b882b681b380b3b230b130)) = box11654_9_gram24_run0 := by decide +kernel

private theorem box11654_9_gram24_run : box11654_9_gram23_left.bind (run row11654Orientation.signs 9 0xb280b230321021b882b681b380b3b230b130) = box11654_9_gram24_run0 :=
  box11654_9_gram24_run0_eq

def box11654_9_gram24 : Tree 12 := .close 9 0xb280b230321021b882b681b380b3b230b130
private theorem box11654_9_gram24_checked : box11654_9_gram24.checkToFrom row11654Orientation.signs (fun _ => false) box11654_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box11654_9_gram24_run (by decide +kernel)

private def box11654_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram23_right.bind (run row11654Orientation.signs 10 0x312021b882b632b6b263321021b863b781b3b130))).map Grid.toRows)
private def box11654_9_gram25_run0 : Option (Grid 12) := box11654_9_gram25_run0Rows.map Grid.ofRows
private theorem box11654_9_gram25_run0_eq : (box11654_9_gram23_right.bind (run row11654Orientation.signs 10 0x312021b882b632b6b263321021b863b781b3b130)) = box11654_9_gram25_run0 := by decide +kernel

private theorem box11654_9_gram25_run : box11654_9_gram23_right.bind (run row11654Orientation.signs 10 0x312021b882b632b6b263321021b863b781b3b130) = box11654_9_gram25_run0 :=
  box11654_9_gram25_run0_eq

def box11654_9_gram25 : Tree 12 := .close 10 0x312021b882b632b6b263321021b863b781b3b130
private theorem box11654_9_gram25_checked : box11654_9_gram25.checkToFrom row11654Orientation.signs (fun _ => false) box11654_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box11654_9_gram25_run (by decide +kernel)

def box11654_9_gram23 : Tree 12 := .split 4 0x213082b632b0b230 3 11 (112522256205045) box11654_9_gram24 box11654_9_gram25
private theorem box11654_9_gram23_checked : box11654_9_gram23.checkToFrom row11654Orientation.signs (fun _ => false) box11654_9_gram21_right = true :=
  Tree.checkToFrom_split_eq box11654_9_gram23_run box11654_9_gram23_left_eq box11654_9_gram23_right_eq box11654_9_gram24_checked box11654_9_gram25_checked

def box11654_9_gram21 : Tree 12 := .split 2 0x32b0b230 0 11 (174176247396141) box11654_9_gram22 box11654_9_gram23
private theorem box11654_9_gram21_checked : box11654_9_gram21.checkToFrom row11654Orientation.signs (fun _ => false) box11654_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box11654_9_gram21_run box11654_9_gram21_left_eq box11654_9_gram21_right_eq box11654_9_gram22_checked box11654_9_gram23_checked

private def box11654_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_9_gram20_right.bind (run row11654Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box11654_9_gram26_run0 : Option (Grid 12) := box11654_9_gram26_run0Rows.map Grid.ofRows
private theorem box11654_9_gram26_run0_eq : (box11654_9_gram20_right.bind (run row11654Orientation.signs 1 0x63b7)) = box11654_9_gram26_run0 := by decide +kernel

private theorem box11654_9_gram26_run : box11654_9_gram20_right.bind (run row11654Orientation.signs 1 0x63b7) = box11654_9_gram26_run0 :=
  box11654_9_gram26_run0_eq

def box11654_9_gram26 : Tree 12 := .close 1 0x63b7
private theorem box11654_9_gram26_checked : box11654_9_gram26.checkToFrom row11654Orientation.signs (fun _ => false) box11654_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box11654_9_gram26_run (by decide +kernel)

def box11654_9_gram20 : Tree 12 := .split 0 0x0 3 11 (130252729238703) box11654_9_gram21 box11654_9_gram26
private theorem box11654_9_gram20_checked : box11654_9_gram20.checkToFrom row11654Orientation.signs (fun _ => false) box11654_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box11654_9_gram20_run box11654_9_gram20_left_eq box11654_9_gram20_right_eq box11654_9_gram21_checked box11654_9_gram26_checked

def box11654_9_gram14 : Tree 12 := .split 6 0x82b6908382b9a3b893b8b263 0 11 (140870252584442) box11654_9_gram15 box11654_9_gram20
private theorem box11654_9_gram14_checked : box11654_9_gram14.checkToFrom row11654Orientation.signs (fun _ => false) box11654_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box11654_9_gram14_run box11654_9_gram14_left_eq box11654_9_gram14_right_eq box11654_9_gram15_checked box11654_9_gram20_checked

def box11654_9_gram6 : Tree 12 := .split 0 0x0 3 11 (94791783171388) box11654_9_gram7 box11654_9_gram14
private theorem box11654_9_gram6_checked : box11654_9_gram6.checkToFrom row11654Orientation.signs (fun _ => false) box11654_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box11654_9_gram6_run box11654_9_gram6_left_eq box11654_9_gram6_right_eq box11654_9_gram7_checked box11654_9_gram14_checked

def box11654_9_gram0 : Tree 12 := .split 2 0xb0836032 0 11 (74258262961043) box11654_9_gram1 box11654_9_gram6
private theorem box11654_9_gram0_checked : box11654_9_gram0.checkToFrom row11654Orientation.signs (fun _ => false) box11654_9_start = true :=
  Tree.checkToFrom_split_eq box11654_9_gram0_run box11654_9_gram0_left_eq box11654_9_gram0_right_eq box11654_9_gram1_checked box11654_9_gram6_checked

def box11654_9 : CoherenceTree 12 := .box box11654_9_gram0

theorem box11654_9_checked : box11654_9.withAngles row11654Pattern row11654Orientation.signs row11654Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11654Pattern) (s := row11654Orientation.signs) (cuts := row11654Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box11654_9_gram0)
    box11654_9_start_eq box11654_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
