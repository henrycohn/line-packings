module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11654 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11654_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11654Pattern row11654Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box11654_10_start : Option (Grid 12) := box11654_10_startRows.map Grid.ofRows
private theorem box11654_10_start_eq : (some (angleStart row11654Pattern row11654Cuts (207482242207841, 207851678114774))) = box11654_10_start := by decide +kernel

private def box11654_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_start.bind (run row11654Orientation.signs 3 0x32606032b083))).map Grid.toRows)
private def box11654_10_gram0_run0 : Option (Grid 12) := box11654_10_gram0_run0Rows.map Grid.ofRows
private theorem box11654_10_gram0_run0_eq : (box11654_10_start.bind (run row11654Orientation.signs 3 0x32606032b083)) = box11654_10_gram0_run0 := by decide +kernel

private theorem box11654_10_gram0_run : box11654_10_start.bind (run row11654Orientation.signs 3 0x32606032b083) = box11654_10_gram0_run0 :=
  box11654_10_gram0_run0_eq

private def box11654_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_10_gram0_run0 0 0 0 11 (75921625536200) false).map Grid.toRows)
private def box11654_10_gram0_left : Option (Grid 12) := box11654_10_gram0_leftRows.map Grid.ofRows
private theorem box11654_10_gram0_left_eq : splitChild? row11654Orientation.signs box11654_10_gram0_run0 0 0 0 11 (75921625536200) false = box11654_10_gram0_left := by decide +kernel

private def box11654_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_10_gram0_run0 0 0 0 11 (75921625536200) true).map Grid.toRows)
private def box11654_10_gram0_right : Option (Grid 12) := box11654_10_gram0_rightRows.map Grid.ofRows
private theorem box11654_10_gram0_right_eq : splitChild? row11654Orientation.signs box11654_10_gram0_run0 0 0 0 11 (75921625536200) true = box11654_10_gram0_right := by decide +kernel

private theorem box11654_10_gram1_run : box11654_10_gram0_left.bind (run row11654Orientation.signs 0 0x0) = box11654_10_gram0_left :=
  run_from_zero row11654Orientation.signs 0 box11654_10_gram0_left

private def box11654_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_10_gram0_left 0 0 0 11 (9956599246913) false).map Grid.toRows)
private def box11654_10_gram1_left : Option (Grid 12) := box11654_10_gram1_leftRows.map Grid.ofRows
private theorem box11654_10_gram1_left_eq : splitChild? row11654Orientation.signs box11654_10_gram0_left 0 0 0 11 (9956599246913) false = box11654_10_gram1_left := by decide +kernel

private def box11654_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_10_gram0_left 0 0 0 11 (9956599246913) true).map Grid.toRows)
private def box11654_10_gram1_right : Option (Grid 12) := box11654_10_gram1_rightRows.map Grid.ofRows
private theorem box11654_10_gram1_right_eq : splitChild? row11654Orientation.signs box11654_10_gram0_left 0 0 0 11 (9956599246913) true = box11654_10_gram1_right := by decide +kernel

private def box11654_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram1_left.bind (run row11654Orientation.signs 14 0x9031913093b8918381639380613063b890b860b890b680b360b3b380))).map Grid.toRows)
private def box11654_10_gram2_run0 : Option (Grid 12) := box11654_10_gram2_run0Rows.map Grid.ofRows
private theorem box11654_10_gram2_run0_eq : (box11654_10_gram1_left.bind (run row11654Orientation.signs 14 0x9031913093b8918381639380613063b890b860b890b680b360b3b380)) = box11654_10_gram2_run0 := by decide +kernel

private theorem box11654_10_gram2_run : box11654_10_gram1_left.bind (run row11654Orientation.signs 14 0x9031913093b8918381639380613063b890b860b890b680b360b3b380) = box11654_10_gram2_run0 :=
  box11654_10_gram2_run0_eq

def box11654_10_gram2 : Tree 12 := .close 14 0x9031913093b8918381639380613063b890b860b890b680b360b3b380
private theorem box11654_10_gram2_checked : box11654_10_gram2.checkToFrom row11654Orientation.signs (fun _ => false) box11654_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box11654_10_gram2_run (by decide +kernel)

private def box11654_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram1_right.bind (run row11654Orientation.signs 2 0x90b890b6))).map Grid.toRows)
private def box11654_10_gram3_run0 : Option (Grid 12) := box11654_10_gram3_run0Rows.map Grid.ofRows
private theorem box11654_10_gram3_run0_eq : (box11654_10_gram1_right.bind (run row11654Orientation.signs 2 0x90b890b6)) = box11654_10_gram3_run0 := by decide +kernel

private theorem box11654_10_gram3_run : box11654_10_gram1_right.bind (run row11654Orientation.signs 2 0x90b890b6) = box11654_10_gram3_run0 :=
  box11654_10_gram3_run0_eq

private def box11654_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_10_gram3_run0 0 0 3 11 (75659039662193) false).map Grid.toRows)
private def box11654_10_gram3_left : Option (Grid 12) := box11654_10_gram3_leftRows.map Grid.ofRows
private theorem box11654_10_gram3_left_eq : splitChild? row11654Orientation.signs box11654_10_gram3_run0 0 0 3 11 (75659039662193) false = box11654_10_gram3_left := by decide +kernel

private def box11654_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_10_gram3_run0 0 0 3 11 (75659039662193) true).map Grid.toRows)
private def box11654_10_gram3_right : Option (Grid 12) := box11654_10_gram3_rightRows.map Grid.ofRows
private theorem box11654_10_gram3_right_eq : splitChild? row11654Orientation.signs box11654_10_gram3_run0 0 0 3 11 (75659039662193) true = box11654_10_gram3_right := by decide +kernel

private def box11654_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram3_left.bind (run row11654Orientation.signs 18 0x841081b980b940b9b1948493b46343619031913061988193918393b893b681b361b3b130))).map Grid.toRows)
private def box11654_10_gram4_run0 : Option (Grid 12) := box11654_10_gram4_run0Rows.map Grid.ofRows
private theorem box11654_10_gram4_run0_eq : (box11654_10_gram3_left.bind (run row11654Orientation.signs 18 0x841081b980b940b9b1948493b46343619031913061988193918393b893b681b361b3b130)) = box11654_10_gram4_run0 := by decide +kernel

private theorem box11654_10_gram4_run : box11654_10_gram3_left.bind (run row11654Orientation.signs 18 0x841081b980b940b9b1948493b46343619031913061988193918393b893b681b361b3b130) = box11654_10_gram4_run0 :=
  box11654_10_gram4_run0_eq

def box11654_10_gram4 : Tree 12 := .close 18 0x841081b980b940b9b1948493b46343619031913061988193918393b893b681b361b3b130
private theorem box11654_10_gram4_checked : box11654_10_gram4.checkToFrom row11654Orientation.signs (fun _ => false) box11654_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box11654_10_gram4_run (by decide +kernel)

private def box11654_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram3_right.bind (run row11654Orientation.signs 10 0x931090b880b39031b3809380913093b890b8b083))).map Grid.toRows)
private def box11654_10_gram5_run0 : Option (Grid 12) := box11654_10_gram5_run0Rows.map Grid.ofRows
private theorem box11654_10_gram5_run0_eq : (box11654_10_gram3_right.bind (run row11654Orientation.signs 10 0x931090b880b39031b3809380913093b890b8b083)) = box11654_10_gram5_run0 := by decide +kernel

private theorem box11654_10_gram5_run : box11654_10_gram3_right.bind (run row11654Orientation.signs 10 0x931090b880b39031b3809380913093b890b8b083) = box11654_10_gram5_run0 :=
  box11654_10_gram5_run0_eq

def box11654_10_gram5 : Tree 12 := .close 10 0x931090b880b39031b3809380913093b890b8b083
private theorem box11654_10_gram5_checked : box11654_10_gram5.checkToFrom row11654Orientation.signs (fun _ => false) box11654_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box11654_10_gram5_run (by decide +kernel)

def box11654_10_gram3 : Tree 12 := .split 2 0x90b890b6 3 11 (75659039662193) box11654_10_gram4 box11654_10_gram5
private theorem box11654_10_gram3_checked : box11654_10_gram3.checkToFrom row11654Orientation.signs (fun _ => false) box11654_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box11654_10_gram3_run box11654_10_gram3_left_eq box11654_10_gram3_right_eq box11654_10_gram4_checked box11654_10_gram5_checked

def box11654_10_gram1 : Tree 12 := .split 0 0x0 0 11 (9956599246913) box11654_10_gram2 box11654_10_gram3
private theorem box11654_10_gram1_checked : box11654_10_gram1.checkToFrom row11654Orientation.signs (fun _ => false) box11654_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box11654_10_gram1_run box11654_10_gram1_left_eq box11654_10_gram1_right_eq box11654_10_gram2_checked box11654_10_gram3_checked

private theorem box11654_10_gram6_run : box11654_10_gram0_right.bind (run row11654Orientation.signs 0 0x0) = box11654_10_gram0_right :=
  run_from_zero row11654Orientation.signs 0 box11654_10_gram0_right

private def box11654_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_10_gram0_right 0 0 3 11 (94652287532808) false).map Grid.toRows)
private def box11654_10_gram6_left : Option (Grid 12) := box11654_10_gram6_leftRows.map Grid.ofRows
private theorem box11654_10_gram6_left_eq : splitChild? row11654Orientation.signs box11654_10_gram0_right 0 0 3 11 (94652287532808) false = box11654_10_gram6_left := by decide +kernel

private def box11654_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_10_gram0_right 0 0 3 11 (94652287532808) true).map Grid.toRows)
private def box11654_10_gram6_right : Option (Grid 12) := box11654_10_gram6_rightRows.map Grid.ofRows
private theorem box11654_10_gram6_right_eq : splitChild? row11654Orientation.signs box11654_10_gram0_right 0 0 3 11 (94652287532808) true = box11654_10_gram6_right := by decide +kernel

private def box11654_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram6_left.bind (run row11654Orientation.signs 1 0x93b6))).map Grid.toRows)
private def box11654_10_gram7_run0 : Option (Grid 12) := box11654_10_gram7_run0Rows.map Grid.ofRows
private theorem box11654_10_gram7_run0_eq : (box11654_10_gram6_left.bind (run row11654Orientation.signs 1 0x93b6)) = box11654_10_gram7_run0 := by decide +kernel

private theorem box11654_10_gram7_run : box11654_10_gram6_left.bind (run row11654Orientation.signs 1 0x93b6) = box11654_10_gram7_run0 :=
  box11654_10_gram7_run0_eq

private def box11654_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_10_gram7_run0 0 0 0 11 (141886651825487) false).map Grid.toRows)
private def box11654_10_gram7_left : Option (Grid 12) := box11654_10_gram7_leftRows.map Grid.ofRows
private theorem box11654_10_gram7_left_eq : splitChild? row11654Orientation.signs box11654_10_gram7_run0 0 0 0 11 (141886651825487) false = box11654_10_gram7_left := by decide +kernel

private def box11654_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_10_gram7_run0 0 0 0 11 (141886651825487) true).map Grid.toRows)
private def box11654_10_gram7_right : Option (Grid 12) := box11654_10_gram7_rightRows.map Grid.ofRows
private theorem box11654_10_gram7_right_eq : splitChild? row11654Orientation.signs box11654_10_gram7_run0 0 0 0 11 (141886651825487) true = box11654_10_gram7_right := by decide +kernel

private def box11654_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram7_left.bind (run row11654Orientation.signs 5 0x6032326090b860b890b6))).map Grid.toRows)
private def box11654_10_gram8_run0 : Option (Grid 12) := box11654_10_gram8_run0Rows.map Grid.ofRows
private theorem box11654_10_gram8_run0_eq : (box11654_10_gram7_left.bind (run row11654Orientation.signs 5 0x6032326090b860b890b6)) = box11654_10_gram8_run0 := by decide +kernel

private theorem box11654_10_gram8_run : box11654_10_gram7_left.bind (run row11654Orientation.signs 5 0x6032326090b860b890b6) = box11654_10_gram8_run0 :=
  box11654_10_gram8_run0_eq

private def box11654_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_10_gram8_run0 0 0 3 11 (59529003198529) false).map Grid.toRows)
private def box11654_10_gram8_left : Option (Grid 12) := box11654_10_gram8_leftRows.map Grid.ofRows
private theorem box11654_10_gram8_left_eq : splitChild? row11654Orientation.signs box11654_10_gram8_run0 0 0 3 11 (59529003198529) false = box11654_10_gram8_left := by decide +kernel

private def box11654_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_10_gram8_run0 0 0 3 11 (59529003198529) true).map Grid.toRows)
private def box11654_10_gram8_right : Option (Grid 12) := box11654_10_gram8_rightRows.map Grid.ofRows
private theorem box11654_10_gram8_right_eq : splitChild? row11654Orientation.signs box11654_10_gram8_run0 0 0 3 11 (59529003198529) true = box11654_10_gram8_right := by decide +kernel

private def box11654_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram8_left.bind (run row11654Orientation.signs 22 0x304143b884b38493b4634063603243613260613063984398619881939173816360323260613093b863b893b6))).map Grid.toRows)
private def box11654_10_gram9_run0 : Option (Grid 12) := box11654_10_gram9_run0Rows.map Grid.ofRows
private theorem box11654_10_gram9_run0_eq : (box11654_10_gram8_left.bind (run row11654Orientation.signs 22 0x304143b884b38493b4634063603243613260613063984398619881939173816360323260613093b863b893b6)) = box11654_10_gram9_run0 := by decide +kernel

private theorem box11654_10_gram9_run : box11654_10_gram8_left.bind (run row11654Orientation.signs 22 0x304143b884b38493b4634063603243613260613063984398619881939173816360323260613093b863b893b6) = box11654_10_gram9_run0 :=
  box11654_10_gram9_run0_eq

def box11654_10_gram9 : Tree 12 := .close 22 0x304143b884b38493b4634063603243613260613063984398619881939173816360323260613093b863b893b6
private theorem box11654_10_gram9_checked : box11654_10_gram9.checkToFrom row11654Orientation.signs (fun _ => false) box11654_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box11654_10_gram9_run (by decide +kernel)

private def box11654_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram8_right.bind (run row11654Orientation.signs 32 0x932121303296928621639231932132b0213082b992b6b2969286619321939163923132b0613021306198609882b6b263916381636032903132b061306198b26381639132603232b02130639881939173b2633260613093b863b8))).map Grid.toRows)
private def box11654_10_gram10_run0 : Option (Grid 12) := box11654_10_gram10_run0Rows.map Grid.ofRows
private theorem box11654_10_gram10_run0_eq : (box11654_10_gram8_right.bind (run row11654Orientation.signs 32 0x932121303296928621639231932132b0213082b992b6b2969286619321939163923132b0613021306198609882b6b263916381636032903132b061306198b26381639132603232b02130639881939173b2633260613093b863b8)) = box11654_10_gram10_run0 := by decide +kernel

private def box11654_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram10_run0.bind (run row11654Orientation.signs 13 0x932121303296928621639231932132b0213082b992b6b2969286))).map Grid.toRows)
private def box11654_10_gram10_run32 : Option (Grid 12) := box11654_10_gram10_run32Rows.map Grid.ofRows
private theorem box11654_10_gram10_run32_eq : (box11654_10_gram10_run0.bind (run row11654Orientation.signs 13 0x932121303296928621639231932132b0213082b992b6b2969286)) = box11654_10_gram10_run32 := by decide +kernel

private theorem box11654_10_gram10_run : box11654_10_gram8_right.bind (run row11654Orientation.signs 45 0x932121303296928621639231932132b0213082b992b6b2969286619321939163923132b0613021306198609882b6b263916381636032903132b061306198b26381639132603232b02130639881939173b2633260613093b863b8) = box11654_10_gram10_run32 :=
  run_from_eq row11654Orientation.signs 32 13 0x932121303296928621639231932132b0213082b992b6b2969286619321939163923132b0613021306198609882b6b263916381636032903132b061306198b26381639132603232b02130639881939173b2633260613093b863b8 box11654_10_gram10_run0_eq (box11654_10_gram10_run32_eq)

def box11654_10_gram10 : Tree 12 := .close 45 0x932121303296928621639231932132b0213082b992b6b2969286619321939163923132b0613021306198609882b6b263916381636032903132b061306198b26381639132603232b02130639881939173b2633260613093b863b8
private theorem box11654_10_gram10_checked : box11654_10_gram10.checkToFrom row11654Orientation.signs (fun _ => false) box11654_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box11654_10_gram10_run (by decide +kernel)

def box11654_10_gram8 : Tree 12 := .split 5 0x6032326090b860b890b6 3 11 (59529003198529) box11654_10_gram9 box11654_10_gram10
private theorem box11654_10_gram8_checked : box11654_10_gram8.checkToFrom row11654Orientation.signs (fun _ => false) box11654_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box11654_10_gram8_run box11654_10_gram8_left_eq box11654_10_gram8_right_eq box11654_10_gram9_checked box11654_10_gram10_checked

private def box11654_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram7_right.bind (run row11654Orientation.signs 3 0x82b682b9b230))).map Grid.toRows)
private def box11654_10_gram11_run0 : Option (Grid 12) := box11654_10_gram11_run0Rows.map Grid.ofRows
private theorem box11654_10_gram11_run0_eq : (box11654_10_gram7_right.bind (run row11654Orientation.signs 3 0x82b682b9b230)) = box11654_10_gram11_run0 := by decide +kernel

private theorem box11654_10_gram11_run : box11654_10_gram7_right.bind (run row11654Orientation.signs 3 0x82b682b9b230) = box11654_10_gram11_run0 :=
  box11654_10_gram11_run0_eq

private def box11654_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_10_gram11_run0 0 0 3 11 (59529003198529) false).map Grid.toRows)
private def box11654_10_gram11_left : Option (Grid 12) := box11654_10_gram11_leftRows.map Grid.ofRows
private theorem box11654_10_gram11_left_eq : splitChild? row11654Orientation.signs box11654_10_gram11_run0 0 0 3 11 (59529003198529) false = box11654_10_gram11_left := by decide +kernel

private def box11654_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_10_gram11_run0 0 0 3 11 (59529003198529) true).map Grid.toRows)
private def box11654_10_gram11_right : Option (Grid 12) := box11654_10_gram11_rightRows.map Grid.ofRows
private theorem box11654_10_gram11_right_eq : splitChild? row11654Orientation.signs box11654_10_gram11_run0 0 0 3 11 (59529003198529) true = box11654_10_gram11_right := by decide +kernel

private def box11654_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram11_left.bind (run row11654Orientation.signs 3 0xb320329893b6))).map Grid.toRows)
private def box11654_10_gram12_run0 : Option (Grid 12) := box11654_10_gram12_run0Rows.map Grid.ofRows
private theorem box11654_10_gram12_run0_eq : (box11654_10_gram11_left.bind (run row11654Orientation.signs 3 0xb320329893b6)) = box11654_10_gram12_run0 := by decide +kernel

private theorem box11654_10_gram12_run : box11654_10_gram11_left.bind (run row11654Orientation.signs 3 0xb320329893b6) = box11654_10_gram12_run0 :=
  box11654_10_gram12_run0_eq

def box11654_10_gram12 : Tree 12 := .close 3 0xb320329893b6
private theorem box11654_10_gram12_checked : box11654_10_gram12.checkToFrom row11654Orientation.signs (fun _ => false) box11654_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box11654_10_gram12_run (by decide +kernel)

private def box11654_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram11_right.bind (run row11654Orientation.signs 13 0x209892b682b690b680b660b3b263b063603232b0b23063b832b8))).map Grid.toRows)
private def box11654_10_gram13_run0 : Option (Grid 12) := box11654_10_gram13_run0Rows.map Grid.ofRows
private theorem box11654_10_gram13_run0_eq : (box11654_10_gram11_right.bind (run row11654Orientation.signs 13 0x209892b682b690b680b660b3b263b063603232b0b23063b832b8)) = box11654_10_gram13_run0 := by decide +kernel

private theorem box11654_10_gram13_run : box11654_10_gram11_right.bind (run row11654Orientation.signs 13 0x209892b682b690b680b660b3b263b063603232b0b23063b832b8) = box11654_10_gram13_run0 :=
  box11654_10_gram13_run0_eq

def box11654_10_gram13 : Tree 12 := .close 13 0x209892b682b690b680b660b3b263b063603232b0b23063b832b8
private theorem box11654_10_gram13_checked : box11654_10_gram13.checkToFrom row11654Orientation.signs (fun _ => false) box11654_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box11654_10_gram13_run (by decide +kernel)

def box11654_10_gram11 : Tree 12 := .split 3 0x82b682b9b230 3 11 (59529003198529) box11654_10_gram12 box11654_10_gram13
private theorem box11654_10_gram11_checked : box11654_10_gram11.checkToFrom row11654Orientation.signs (fun _ => false) box11654_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box11654_10_gram11_run box11654_10_gram11_left_eq box11654_10_gram11_right_eq box11654_10_gram12_checked box11654_10_gram13_checked

def box11654_10_gram7 : Tree 12 := .split 1 0x93b6 0 11 (141886651825487) box11654_10_gram8 box11654_10_gram11
private theorem box11654_10_gram7_checked : box11654_10_gram7.checkToFrom row11654Orientation.signs (fun _ => false) box11654_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box11654_10_gram7_run box11654_10_gram7_left_eq box11654_10_gram7_right_eq box11654_10_gram8_checked box11654_10_gram11_checked

private def box11654_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram6_right.bind (run row11654Orientation.signs 7 0x82b6908382b9a3b893b863b7b263))).map Grid.toRows)
private def box11654_10_gram14_run0 : Option (Grid 12) := box11654_10_gram14_run0Rows.map Grid.ofRows
private theorem box11654_10_gram14_run0_eq : (box11654_10_gram6_right.bind (run row11654Orientation.signs 7 0x82b6908382b9a3b893b863b7b263)) = box11654_10_gram14_run0 := by decide +kernel

private theorem box11654_10_gram14_run : box11654_10_gram6_right.bind (run row11654Orientation.signs 7 0x82b6908382b9a3b893b863b7b263) = box11654_10_gram14_run0 :=
  box11654_10_gram14_run0_eq

private def box11654_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_10_gram14_run0 0 0 0 11 (141886651825487) false).map Grid.toRows)
private def box11654_10_gram14_left : Option (Grid 12) := box11654_10_gram14_leftRows.map Grid.ofRows
private theorem box11654_10_gram14_left_eq : splitChild? row11654Orientation.signs box11654_10_gram14_run0 0 0 0 11 (141886651825487) false = box11654_10_gram14_left := by decide +kernel

private def box11654_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_10_gram14_run0 0 0 0 11 (141886651825487) true).map Grid.toRows)
private def box11654_10_gram14_right : Option (Grid 12) := box11654_10_gram14_rightRows.map Grid.ofRows
private theorem box11654_10_gram14_right_eq : splitChild? row11654Orientation.signs box11654_10_gram14_run0 0 0 0 11 (141886651825487) true = box11654_10_gram14_right := by decide +kernel

private def box11654_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram14_left.bind (run row11654Orientation.signs 4 0x4391913090b890b6))).map Grid.toRows)
private def box11654_10_gram15_run0 : Option (Grid 12) := box11654_10_gram15_run0Rows.map Grid.ofRows
private theorem box11654_10_gram15_run0_eq : (box11654_10_gram14_left.bind (run row11654Orientation.signs 4 0x4391913090b890b6)) = box11654_10_gram15_run0 := by decide +kernel

private theorem box11654_10_gram15_run : box11654_10_gram14_left.bind (run row11654Orientation.signs 4 0x4391913090b890b6) = box11654_10_gram15_run0 :=
  box11654_10_gram15_run0_eq

private def box11654_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_10_gram15_run0 0 0 3 11 (129395662375743) false).map Grid.toRows)
private def box11654_10_gram15_left : Option (Grid 12) := box11654_10_gram15_leftRows.map Grid.ofRows
private theorem box11654_10_gram15_left_eq : splitChild? row11654Orientation.signs box11654_10_gram15_run0 0 0 3 11 (129395662375743) false = box11654_10_gram15_left := by decide +kernel

private def box11654_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_10_gram15_run0 0 0 3 11 (129395662375743) true).map Grid.toRows)
private def box11654_10_gram15_right : Option (Grid 12) := box11654_10_gram15_rightRows.map Grid.ofRows
private theorem box11654_10_gram15_right_eq : splitChild? row11654Orientation.signs box11654_10_gram15_run0 0 0 3 11 (129395662375743) true = box11654_10_gram15_right := by decide +kernel

private def box11654_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram15_left.bind (run row11654Orientation.signs 12 0x4031436161706198603260b8708387b376b381b370b3b130))).map Grid.toRows)
private def box11654_10_gram16_run0 : Option (Grid 12) := box11654_10_gram16_run0Rows.map Grid.ofRows
private theorem box11654_10_gram16_run0_eq : (box11654_10_gram15_left.bind (run row11654Orientation.signs 12 0x4031436161706198603260b8708387b376b381b370b3b130)) = box11654_10_gram16_run0 := by decide +kernel

private theorem box11654_10_gram16_run : box11654_10_gram15_left.bind (run row11654Orientation.signs 12 0x4031436161706198603260b8708387b376b381b370b3b130) = box11654_10_gram16_run0 :=
  box11654_10_gram16_run0_eq

private def box11654_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_10_gram16_run0 0 0 0 11 (108904138680843) false).map Grid.toRows)
private def box11654_10_gram16_left : Option (Grid 12) := box11654_10_gram16_leftRows.map Grid.ofRows
private theorem box11654_10_gram16_left_eq : splitChild? row11654Orientation.signs box11654_10_gram16_run0 0 0 0 11 (108904138680843) false = box11654_10_gram16_left := by decide +kernel

private def box11654_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_10_gram16_run0 0 0 0 11 (108904138680843) true).map Grid.toRows)
private def box11654_10_gram16_right : Option (Grid 12) := box11654_10_gram16_rightRows.map Grid.ofRows
private theorem box11654_10_gram16_right_eq : splitChild? row11654Orientation.signs box11654_10_gram16_run0 0 0 0 11 (108904138680843) true = box11654_10_gram16_right := by decide +kernel

private def box11654_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram16_left.bind (run row11654Orientation.signs 18 0x904340919041403191309310431091b84093436190319380913090b8619881b380b3b130))).map Grid.toRows)
private def box11654_10_gram17_run0 : Option (Grid 12) := box11654_10_gram17_run0Rows.map Grid.ofRows
private theorem box11654_10_gram17_run0_eq : (box11654_10_gram16_left.bind (run row11654Orientation.signs 18 0x904340919041403191309310431091b84093436190319380913090b8619881b380b3b130)) = box11654_10_gram17_run0 := by decide +kernel

private theorem box11654_10_gram17_run : box11654_10_gram16_left.bind (run row11654Orientation.signs 18 0x904340919041403191309310431091b84093436190319380913090b8619881b380b3b130) = box11654_10_gram17_run0 :=
  box11654_10_gram17_run0_eq

def box11654_10_gram17 : Tree 12 := .close 18 0x904340919041403191309310431091b84093436190319380913090b8619881b380b3b130
private theorem box11654_10_gram17_checked : box11654_10_gram17.checkToFrom row11654Orientation.signs (fun _ => false) box11654_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box11654_10_gram17_run (by decide +kernel)

private def box11654_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram16_right.bind (run row11654Orientation.signs 32 0x219492646493429343929342634264324321213032106398928642a521944263824364324361a490a29032909340213084b96398619890b6928642a5a095a25442934093a073706381435042643261326032436190414031a490a2908290329095409340b4309130213084b963986198609892b690b680b6b28642a542934093a07370638143a0925092504261326032436190414031a490a290829032909340b430913084b963986198609892b690b680b6b28642a5a25442934093a07370638143a0926132603243619041403132b0a490a29082909340b43091302130431084b963986198609892b690b680b6b28642a5a49595a44093a07370638143a092613260329041403132b0a490a29082909340b43091302130431084b96398609892b690b680b6b286a49595a44093a0737063a092603290414031a4908490a290829032909340b4304310609892b690b680b6b2864093a0737063a09260329041403182b032b0934060b892b690b680b6b286409360324361403182b032b0a2909380431061b890b860b8619890b680b6b2864093a073613260324361403182b032b09380617091302130a0b890b860b8619890b680b6b2866032436182b032b0b260613091b860b880b681b3603232b0b260b130))).map Grid.toRows)
private def box11654_10_gram18_run0 : Option (Grid 12) := box11654_10_gram18_run0Rows.map Grid.ofRows
private theorem box11654_10_gram18_run0_eq : (box11654_10_gram16_right.bind (run row11654Orientation.signs 32 0x219492646493429343929342634264324321213032106398928642a521944263824364324361a490a29032909340213084b96398619890b6928642a5a095a25442934093a073706381435042643261326032436190414031a490a2908290329095409340b4309130213084b963986198609892b690b680b6b28642a542934093a07370638143a0925092504261326032436190414031a490a290829032909340b430913084b963986198609892b690b680b6b28642a5a25442934093a07370638143a0926132603243619041403132b0a490a29082909340b43091302130431084b963986198609892b690b680b6b28642a5a49595a44093a07370638143a092613260329041403132b0a490a29082909340b43091302130431084b96398609892b690b680b6b286a49595a44093a0737063a092603290414031a4908490a290829032909340b4304310609892b690b680b6b2864093a0737063a09260329041403182b032b0934060b892b690b680b6b286409360324361403182b032b0a2909380431061b890b860b8619890b680b6b2864093a073613260324361403182b032b09380617091302130a0b890b860b8619890b680b6b2866032436182b032b0b260613091b860b880b681b3603232b0b260b130)) = box11654_10_gram18_run0 := by decide +kernel

private def box11654_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram18_run0.bind (run row11654Orientation.signs 32 0x219492646493429343929342634264324321213032106398928642a521944263824364324361a490a29032909340213084b96398619890b6928642a5a095a25442934093a073706381435042643261326032436190414031a490a2908290329095409340b4309130213084b963986198609892b690b680b6b28642a542934093a07370638143a0925092504261326032436190414031a490a290829032909340b430913084b963986198609892b690b680b6b28642a5a25442934093a07370638143a0926132603243619041403132b0a490a29082909340b43091302130431084b963986198609892b690b680b6b28642a5a49595a44093a07370638143a092613260329041403132b0a490a29082909340b43091302130431084b96398609892b690b680b6b286a49595a44093a0737063a092603290414031a4908490a290829032909340b4304310609892b690b680b6b2864093a0737063a09260329041403182b032b0934060b892b690b680b6b286409360324361403182b032b0a2909380431061b890b860b8619890b680b6b2864093))).map Grid.toRows)
private def box11654_10_gram18_run32 : Option (Grid 12) := box11654_10_gram18_run32Rows.map Grid.ofRows
private theorem box11654_10_gram18_run32_eq : (box11654_10_gram18_run0.bind (run row11654Orientation.signs 32 0x219492646493429343929342634264324321213032106398928642a521944263824364324361a490a29032909340213084b96398619890b6928642a5a095a25442934093a073706381435042643261326032436190414031a490a2908290329095409340b4309130213084b963986198609892b690b680b6b28642a542934093a07370638143a0925092504261326032436190414031a490a290829032909340b430913084b963986198609892b690b680b6b28642a5a25442934093a07370638143a0926132603243619041403132b0a490a29082909340b43091302130431084b963986198609892b690b680b6b28642a5a49595a44093a07370638143a092613260329041403132b0a490a29082909340b43091302130431084b96398609892b690b680b6b286a49595a44093a0737063a092603290414031a4908490a290829032909340b4304310609892b690b680b6b2864093a0737063a09260329041403182b032b0934060b892b690b680b6b286409360324361403182b032b0a2909380431061b890b860b8619890b680b6b2864093)) = box11654_10_gram18_run32 := by decide +kernel

private def box11654_10_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram18_run32.bind (run row11654Orientation.signs 32 0x219492646493429343929342634264324321213032106398928642a521944263824364324361a490a29032909340213084b96398619890b6928642a5a095a25442934093a073706381435042643261326032436190414031a490a2908290329095409340b4309130213084b963986198609892b690b680b6b28642a542934093a07370638143a0925092504261326032436190414031a490a290829032909340b430913084b963986198609892b690b680b6b28642a5a25442934093a07370638143a0926132603243619041403132b0a490a29082909340b43091302130431084b963986198609892b690b680b6b28642a5a49595a44093a07370638143a092613260329041403132b0a490a29082909340b43091302130431084b96398609892b690b680b6b286a49595a44093a0737063a092603290414031a4908490a290829032909340b4304310609892b690b680b6b286))).map Grid.toRows)
private def box11654_10_gram18_run64 : Option (Grid 12) := box11654_10_gram18_run64Rows.map Grid.ofRows
private theorem box11654_10_gram18_run64_eq : (box11654_10_gram18_run32.bind (run row11654Orientation.signs 32 0x219492646493429343929342634264324321213032106398928642a521944263824364324361a490a29032909340213084b96398619890b6928642a5a095a25442934093a073706381435042643261326032436190414031a490a2908290329095409340b4309130213084b963986198609892b690b680b6b28642a542934093a07370638143a0925092504261326032436190414031a490a290829032909340b430913084b963986198609892b690b680b6b28642a5a25442934093a07370638143a0926132603243619041403132b0a490a29082909340b43091302130431084b963986198609892b690b680b6b28642a5a49595a44093a07370638143a092613260329041403132b0a490a29082909340b43091302130431084b96398609892b690b680b6b286a49595a44093a0737063a092603290414031a4908490a290829032909340b4304310609892b690b680b6b286)) = box11654_10_gram18_run64 := by decide +kernel

private def box11654_10_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram18_run64.bind (run row11654Orientation.signs 32 0x219492646493429343929342634264324321213032106398928642a521944263824364324361a490a29032909340213084b96398619890b6928642a5a095a25442934093a073706381435042643261326032436190414031a490a2908290329095409340b4309130213084b963986198609892b690b680b6b28642a542934093a07370638143a0925092504261326032436190414031a490a290829032909340b430913084b963986198609892b690b680b6b28642a5a25442934093a07370638143a0926132603243619041403132b0a490a29082909340b43091302130431084b963986198609892b690b680b6b28642a5a49595a44093a07370638143a092613260329041403132b0a490a29082909340b430))).map Grid.toRows)
private def box11654_10_gram18_run96 : Option (Grid 12) := box11654_10_gram18_run96Rows.map Grid.ofRows
private theorem box11654_10_gram18_run96_eq : (box11654_10_gram18_run64.bind (run row11654Orientation.signs 32 0x219492646493429343929342634264324321213032106398928642a521944263824364324361a490a29032909340213084b96398619890b6928642a5a095a25442934093a073706381435042643261326032436190414031a490a2908290329095409340b4309130213084b963986198609892b690b680b6b28642a542934093a07370638143a0925092504261326032436190414031a490a290829032909340b430913084b963986198609892b690b680b6b28642a5a25442934093a07370638143a0926132603243619041403132b0a490a29082909340b43091302130431084b963986198609892b690b680b6b28642a5a49595a44093a07370638143a092613260329041403132b0a490a29082909340b430)) = box11654_10_gram18_run96 := by decide +kernel

private def box11654_10_gram18_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram18_run96.bind (run row11654Orientation.signs 32 0x219492646493429343929342634264324321213032106398928642a521944263824364324361a490a29032909340213084b96398619890b6928642a5a095a25442934093a073706381435042643261326032436190414031a490a2908290329095409340b4309130213084b963986198609892b690b680b6b28642a542934093a07370638143a0925092504261326032436190414031a490a290829032909340b430913084b963986198609892b690b680b6b28642a5a25442934093a07370638143a0926132603243619041403132b0a490a290))).map Grid.toRows)
private def box11654_10_gram18_run128 : Option (Grid 12) := box11654_10_gram18_run128Rows.map Grid.ofRows
private theorem box11654_10_gram18_run128_eq : (box11654_10_gram18_run96.bind (run row11654Orientation.signs 32 0x219492646493429343929342634264324321213032106398928642a521944263824364324361a490a29032909340213084b96398619890b6928642a5a095a25442934093a073706381435042643261326032436190414031a490a2908290329095409340b4309130213084b963986198609892b690b680b6b28642a542934093a07370638143a0925092504261326032436190414031a490a290829032909340b430913084b963986198609892b690b680b6b28642a5a25442934093a07370638143a0926132603243619041403132b0a490a290)) = box11654_10_gram18_run128 := by decide +kernel

private def box11654_10_gram18_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram18_run128.bind (run row11654Orientation.signs 32 0x219492646493429343929342634264324321213032106398928642a521944263824364324361a490a29032909340213084b96398619890b6928642a5a095a25442934093a073706381435042643261326032436190414031a490a2908290329095409340b4309130213084b963986198609892b690b680b6b28642a542934093a07370638143a092509250426132603243619041))).map Grid.toRows)
private def box11654_10_gram18_run160 : Option (Grid 12) := box11654_10_gram18_run160Rows.map Grid.ofRows
private theorem box11654_10_gram18_run160_eq : (box11654_10_gram18_run128.bind (run row11654Orientation.signs 32 0x219492646493429343929342634264324321213032106398928642a521944263824364324361a490a29032909340213084b96398619890b6928642a5a095a25442934093a073706381435042643261326032436190414031a490a2908290329095409340b4309130213084b963986198609892b690b680b6b28642a542934093a07370638143a092509250426132603243619041)) = box11654_10_gram18_run160 := by decide +kernel

private def box11654_10_gram18_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram18_run160.bind (run row11654Orientation.signs 32 0x219492646493429343929342634264324321213032106398928642a521944263824364324361a490a29032909340213084b96398619890b6928642a5a095a25442934093a0737063814350426432613260324361))).map Grid.toRows)
private def box11654_10_gram18_run192 : Option (Grid 12) := box11654_10_gram18_run192Rows.map Grid.ofRows
private theorem box11654_10_gram18_run192_eq : (box11654_10_gram18_run160.bind (run row11654Orientation.signs 32 0x219492646493429343929342634264324321213032106398928642a521944263824364324361a490a29032909340213084b96398619890b6928642a5a095a25442934093a0737063814350426432613260324361)) = box11654_10_gram18_run192 := by decide +kernel

private def box11654_10_gram18_run224Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram18_run192.bind (run row11654Orientation.signs 10 0x2194926464934293439293426342643243212130))).map Grid.toRows)
private def box11654_10_gram18_run224 : Option (Grid 12) := box11654_10_gram18_run224Rows.map Grid.ofRows
private theorem box11654_10_gram18_run224_eq : (box11654_10_gram18_run192.bind (run row11654Orientation.signs 10 0x2194926464934293439293426342643243212130)) = box11654_10_gram18_run224 := by decide +kernel

private theorem box11654_10_gram18_run : box11654_10_gram16_right.bind (run row11654Orientation.signs 234 0x219492646493429343929342634264324321213032106398928642a521944263824364324361a490a29032909340213084b96398619890b6928642a5a095a25442934093a073706381435042643261326032436190414031a490a2908290329095409340b4309130213084b963986198609892b690b680b6b28642a542934093a07370638143a0925092504261326032436190414031a490a290829032909340b430913084b963986198609892b690b680b6b28642a5a25442934093a07370638143a0926132603243619041403132b0a490a29082909340b43091302130431084b963986198609892b690b680b6b28642a5a49595a44093a07370638143a092613260329041403132b0a490a29082909340b43091302130431084b96398609892b690b680b6b286a49595a44093a0737063a092603290414031a4908490a290829032909340b4304310609892b690b680b6b2864093a0737063a09260329041403182b032b0934060b892b690b680b6b286409360324361403182b032b0a2909380431061b890b860b8619890b680b6b2864093a073613260324361403182b032b09380617091302130a0b890b860b8619890b680b6b2866032436182b032b0b260613091b860b880b681b3603232b0b260b130) = box11654_10_gram18_run224 :=
  run_from_eq row11654Orientation.signs 32 202 0x219492646493429343929342634264324321213032106398928642a521944263824364324361a490a29032909340213084b96398619890b6928642a5a095a25442934093a073706381435042643261326032436190414031a490a2908290329095409340b4309130213084b963986198609892b690b680b6b28642a542934093a07370638143a0925092504261326032436190414031a490a290829032909340b430913084b963986198609892b690b680b6b28642a5a25442934093a07370638143a0926132603243619041403132b0a490a29082909340b43091302130431084b963986198609892b690b680b6b28642a5a49595a44093a07370638143a092613260329041403132b0a490a29082909340b43091302130431084b96398609892b690b680b6b286a49595a44093a0737063a092603290414031a4908490a290829032909340b4304310609892b690b680b6b2864093a0737063a09260329041403182b032b0934060b892b690b680b6b286409360324361403182b032b0a2909380431061b890b860b8619890b680b6b2864093a073613260324361403182b032b09380617091302130a0b890b860b8619890b680b6b2866032436182b032b0b260613091b860b880b681b3603232b0b260b130 box11654_10_gram18_run0_eq (run_from_eq row11654Orientation.signs 32 170 0x219492646493429343929342634264324321213032106398928642a521944263824364324361a490a29032909340213084b96398619890b6928642a5a095a25442934093a073706381435042643261326032436190414031a490a2908290329095409340b4309130213084b963986198609892b690b680b6b28642a542934093a07370638143a0925092504261326032436190414031a490a290829032909340b430913084b963986198609892b690b680b6b28642a5a25442934093a07370638143a0926132603243619041403132b0a490a29082909340b43091302130431084b963986198609892b690b680b6b28642a5a49595a44093a07370638143a092613260329041403132b0a490a29082909340b43091302130431084b96398609892b690b680b6b286a49595a44093a0737063a092603290414031a4908490a290829032909340b4304310609892b690b680b6b2864093a0737063a09260329041403182b032b0934060b892b690b680b6b286409360324361403182b032b0a2909380431061b890b860b8619890b680b6b2864093 box11654_10_gram18_run32_eq (run_from_eq row11654Orientation.signs 32 138 0x219492646493429343929342634264324321213032106398928642a521944263824364324361a490a29032909340213084b96398619890b6928642a5a095a25442934093a073706381435042643261326032436190414031a490a2908290329095409340b4309130213084b963986198609892b690b680b6b28642a542934093a07370638143a0925092504261326032436190414031a490a290829032909340b430913084b963986198609892b690b680b6b28642a5a25442934093a07370638143a0926132603243619041403132b0a490a29082909340b43091302130431084b963986198609892b690b680b6b28642a5a49595a44093a07370638143a092613260329041403132b0a490a29082909340b43091302130431084b96398609892b690b680b6b286a49595a44093a0737063a092603290414031a4908490a290829032909340b4304310609892b690b680b6b286 box11654_10_gram18_run64_eq (run_from_eq row11654Orientation.signs 32 106 0x219492646493429343929342634264324321213032106398928642a521944263824364324361a490a29032909340213084b96398619890b6928642a5a095a25442934093a073706381435042643261326032436190414031a490a2908290329095409340b4309130213084b963986198609892b690b680b6b28642a542934093a07370638143a0925092504261326032436190414031a490a290829032909340b430913084b963986198609892b690b680b6b28642a5a25442934093a07370638143a0926132603243619041403132b0a490a29082909340b43091302130431084b963986198609892b690b680b6b28642a5a49595a44093a07370638143a092613260329041403132b0a490a29082909340b430 box11654_10_gram18_run96_eq (run_from_eq row11654Orientation.signs 32 74 0x219492646493429343929342634264324321213032106398928642a521944263824364324361a490a29032909340213084b96398619890b6928642a5a095a25442934093a073706381435042643261326032436190414031a490a2908290329095409340b4309130213084b963986198609892b690b680b6b28642a542934093a07370638143a0925092504261326032436190414031a490a290829032909340b430913084b963986198609892b690b680b6b28642a5a25442934093a07370638143a0926132603243619041403132b0a490a290 box11654_10_gram18_run128_eq (run_from_eq row11654Orientation.signs 32 42 0x219492646493429343929342634264324321213032106398928642a521944263824364324361a490a29032909340213084b96398619890b6928642a5a095a25442934093a073706381435042643261326032436190414031a490a2908290329095409340b4309130213084b963986198609892b690b680b6b28642a542934093a07370638143a092509250426132603243619041 box11654_10_gram18_run160_eq (run_from_eq row11654Orientation.signs 32 10 0x219492646493429343929342634264324321213032106398928642a521944263824364324361a490a29032909340213084b96398619890b6928642a5a095a25442934093a0737063814350426432613260324361 box11654_10_gram18_run192_eq (box11654_10_gram18_run224_eq)))))))

def box11654_10_gram18 : Tree 12 := .close 234 0x219492646493429343929342634264324321213032106398928642a521944263824364324361a490a29032909340213084b96398619890b6928642a5a095a25442934093a073706381435042643261326032436190414031a490a2908290329095409340b4309130213084b963986198609892b690b680b6b28642a542934093a07370638143a0925092504261326032436190414031a490a290829032909340b430913084b963986198609892b690b680b6b28642a5a25442934093a07370638143a0926132603243619041403132b0a490a29082909340b43091302130431084b963986198609892b690b680b6b28642a5a49595a44093a07370638143a092613260329041403132b0a490a29082909340b43091302130431084b96398609892b690b680b6b286a49595a44093a0737063a092603290414031a4908490a290829032909340b4304310609892b690b680b6b2864093a0737063a09260329041403182b032b0934060b892b690b680b6b286409360324361403182b032b0a2909380431061b890b860b8619890b680b6b2864093a073613260324361403182b032b09380617091302130a0b890b860b8619890b680b6b2866032436182b032b0b260613091b860b880b681b3603232b0b260b130
private theorem box11654_10_gram18_checked : box11654_10_gram18.checkToFrom row11654Orientation.signs (fun _ => false) box11654_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box11654_10_gram18_run (by decide +kernel)

def box11654_10_gram16 : Tree 12 := .split 12 0x4031436161706198603260b8708387b376b381b370b3b130 0 11 (108904138680843) box11654_10_gram17 box11654_10_gram18
private theorem box11654_10_gram16_checked : box11654_10_gram16.checkToFrom row11654Orientation.signs (fun _ => false) box11654_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box11654_10_gram16_run box11654_10_gram16_left_eq box11654_10_gram16_right_eq box11654_10_gram17_checked box11654_10_gram18_checked

private def box11654_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram15_right.bind (run row11654Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11654_10_gram19_run0 : Option (Grid 12) := box11654_10_gram19_run0Rows.map Grid.ofRows
private theorem box11654_10_gram19_run0_eq : (box11654_10_gram15_right.bind (run row11654Orientation.signs 1 0xb083)) = box11654_10_gram19_run0 := by decide +kernel

private theorem box11654_10_gram19_run : box11654_10_gram15_right.bind (run row11654Orientation.signs 1 0xb083) = box11654_10_gram19_run0 :=
  box11654_10_gram19_run0_eq

def box11654_10_gram19 : Tree 12 := .close 1 0xb083
private theorem box11654_10_gram19_checked : box11654_10_gram19.checkToFrom row11654Orientation.signs (fun _ => false) box11654_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box11654_10_gram19_run (by decide +kernel)

def box11654_10_gram15 : Tree 12 := .split 4 0x4391913090b890b6 3 11 (129395662375743) box11654_10_gram16 box11654_10_gram19
private theorem box11654_10_gram15_checked : box11654_10_gram15.checkToFrom row11654Orientation.signs (fun _ => false) box11654_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box11654_10_gram15_run box11654_10_gram15_left_eq box11654_10_gram15_right_eq box11654_10_gram16_checked box11654_10_gram19_checked

private theorem box11654_10_gram20_run : box11654_10_gram14_right.bind (run row11654Orientation.signs 0 0x0) = box11654_10_gram14_right :=
  run_from_zero row11654Orientation.signs 0 box11654_10_gram14_right

private def box11654_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_10_gram14_right 0 0 3 11 (129395662375743) false).map Grid.toRows)
private def box11654_10_gram20_left : Option (Grid 12) := box11654_10_gram20_leftRows.map Grid.ofRows
private theorem box11654_10_gram20_left_eq : splitChild? row11654Orientation.signs box11654_10_gram14_right 0 0 3 11 (129395662375743) false = box11654_10_gram20_left := by decide +kernel

private def box11654_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_10_gram14_right 0 0 3 11 (129395662375743) true).map Grid.toRows)
private def box11654_10_gram20_right : Option (Grid 12) := box11654_10_gram20_rightRows.map Grid.ofRows
private theorem box11654_10_gram20_right_eq : splitChild? row11654Orientation.signs box11654_10_gram14_right 0 0 3 11 (129395662375743) true = box11654_10_gram20_right := by decide +kernel

private theorem box11654_10_gram21_run : box11654_10_gram20_left.bind (run row11654Orientation.signs 0 0x0) = box11654_10_gram20_left :=
  run_from_zero row11654Orientation.signs 0 box11654_10_gram20_left

private def box11654_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_10_gram20_left 0 0 0 11 (174869164970130) false).map Grid.toRows)
private def box11654_10_gram21_left : Option (Grid 12) := box11654_10_gram21_leftRows.map Grid.ofRows
private theorem box11654_10_gram21_left_eq : splitChild? row11654Orientation.signs box11654_10_gram20_left 0 0 0 11 (174869164970130) false = box11654_10_gram21_left := by decide +kernel

private def box11654_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_10_gram20_left 0 0 0 11 (174869164970130) true).map Grid.toRows)
private def box11654_10_gram21_right : Option (Grid 12) := box11654_10_gram21_rightRows.map Grid.ofRows
private theorem box11654_10_gram21_right_eq : splitChild? row11654Orientation.signs box11654_10_gram20_left 0 0 0 11 (174869164970130) true = box11654_10_gram21_right := by decide +kernel

private def box11654_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram21_left.bind (run row11654Orientation.signs 19 0x4031436161b8613232b0b260813061302130632060b880b660b8609890b681b3603232b0b130))).map Grid.toRows)
private def box11654_10_gram22_run0 : Option (Grid 12) := box11654_10_gram22_run0Rows.map Grid.ofRows
private theorem box11654_10_gram22_run0_eq : (box11654_10_gram21_left.bind (run row11654Orientation.signs 19 0x4031436161b8613232b0b260813061302130632060b880b660b8609890b681b3603232b0b130)) = box11654_10_gram22_run0 := by decide +kernel

private theorem box11654_10_gram22_run : box11654_10_gram21_left.bind (run row11654Orientation.signs 19 0x4031436161b8613232b0b260813061302130632060b880b660b8609890b681b3603232b0b130) = box11654_10_gram22_run0 :=
  box11654_10_gram22_run0_eq

private def box11654_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_10_gram22_run0 0 0 3 11 (112023974954275) false).map Grid.toRows)
private def box11654_10_gram22_left : Option (Grid 12) := box11654_10_gram22_leftRows.map Grid.ofRows
private theorem box11654_10_gram22_left_eq : splitChild? row11654Orientation.signs box11654_10_gram22_run0 0 0 3 11 (112023974954275) false = box11654_10_gram22_left := by decide +kernel

private def box11654_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_10_gram22_run0 0 0 3 11 (112023974954275) true).map Grid.toRows)
private def box11654_10_gram22_right : Option (Grid 12) := box11654_10_gram22_rightRows.map Grid.ofRows
private theorem box11654_10_gram22_right_eq : splitChild? row11654Orientation.signs box11654_10_gram22_run0 0 0 3 11 (112023974954275) true = box11654_10_gram22_right := by decide +kernel

private def box11654_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram22_left.bind (run row11654Orientation.signs 7 0x632032b882b6b28682b332b0b230))).map Grid.toRows)
private def box11654_10_gram23_run0 : Option (Grid 12) := box11654_10_gram23_run0Rows.map Grid.ofRows
private theorem box11654_10_gram23_run0_eq : (box11654_10_gram22_left.bind (run row11654Orientation.signs 7 0x632032b882b6b28682b332b0b230)) = box11654_10_gram23_run0 := by decide +kernel

private theorem box11654_10_gram23_run : box11654_10_gram22_left.bind (run row11654Orientation.signs 7 0x632032b882b6b28682b332b0b230) = box11654_10_gram23_run0 :=
  box11654_10_gram23_run0_eq

def box11654_10_gram23 : Tree 12 := .close 7 0x632032b882b6b28682b332b0b230
private theorem box11654_10_gram23_checked : box11654_10_gram23.checkToFrom row11654Orientation.signs (fun _ => false) box11654_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box11654_10_gram23_run (by decide +kernel)

private def box11654_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram22_right.bind (run row11654Orientation.signs 25 0x42a5a254a293a48392634263436132909340613084b964b9a3b893b861b890b8a3b763b792b690b6a495b463b263b430b130))).map Grid.toRows)
private def box11654_10_gram24_run0 : Option (Grid 12) := box11654_10_gram24_run0Rows.map Grid.ofRows
private theorem box11654_10_gram24_run0_eq : (box11654_10_gram22_right.bind (run row11654Orientation.signs 25 0x42a5a254a293a48392634263436132909340613084b964b9a3b893b861b890b8a3b763b792b690b6a495b463b263b430b130)) = box11654_10_gram24_run0 := by decide +kernel

private theorem box11654_10_gram24_run : box11654_10_gram22_right.bind (run row11654Orientation.signs 25 0x42a5a254a293a48392634263436132909340613084b964b9a3b893b861b890b8a3b763b792b690b6a495b463b263b430b130) = box11654_10_gram24_run0 :=
  box11654_10_gram24_run0_eq

def box11654_10_gram24 : Tree 12 := .close 25 0x42a5a254a293a48392634263436132909340613084b964b9a3b893b861b890b8a3b763b792b690b6a495b463b263b430b130
private theorem box11654_10_gram24_checked : box11654_10_gram24.checkToFrom row11654Orientation.signs (fun _ => false) box11654_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box11654_10_gram24_run (by decide +kernel)

def box11654_10_gram22 : Tree 12 := .split 19 0x4031436161b8613232b0b260813061302130632060b880b660b8609890b681b3603232b0b130 3 11 (112023974954275) box11654_10_gram23 box11654_10_gram24
private theorem box11654_10_gram22_checked : box11654_10_gram22.checkToFrom row11654Orientation.signs (fun _ => false) box11654_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box11654_10_gram22_run box11654_10_gram22_left_eq box11654_10_gram22_right_eq box11654_10_gram23_checked box11654_10_gram24_checked

private def box11654_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram21_right.bind (run row11654Orientation.signs 4 0x213082b632b0b230))).map Grid.toRows)
private def box11654_10_gram25_run0 : Option (Grid 12) := box11654_10_gram25_run0Rows.map Grid.ofRows
private theorem box11654_10_gram25_run0_eq : (box11654_10_gram21_right.bind (run row11654Orientation.signs 4 0x213082b632b0b230)) = box11654_10_gram25_run0 := by decide +kernel

private theorem box11654_10_gram25_run : box11654_10_gram21_right.bind (run row11654Orientation.signs 4 0x213082b632b0b230) = box11654_10_gram25_run0 :=
  box11654_10_gram25_run0_eq

private def box11654_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_10_gram25_run0 0 0 3 11 (112023974954275) false).map Grid.toRows)
private def box11654_10_gram25_left : Option (Grid 12) := box11654_10_gram25_leftRows.map Grid.ofRows
private theorem box11654_10_gram25_left_eq : splitChild? row11654Orientation.signs box11654_10_gram25_run0 0 0 3 11 (112023974954275) false = box11654_10_gram25_left := by decide +kernel

private def box11654_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_10_gram25_run0 0 0 3 11 (112023974954275) true).map Grid.toRows)
private def box11654_10_gram25_right : Option (Grid 12) := box11654_10_gram25_rightRows.map Grid.ofRows
private theorem box11654_10_gram25_right_eq : splitChild? row11654Orientation.signs box11654_10_gram25_run0 0 0 3 11 (112023974954275) true = box11654_10_gram25_right := by decide +kernel

private def box11654_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram25_left.bind (run row11654Orientation.signs 11 0xb280b230321021b882b681b380b3b26332b0b230b130))).map Grid.toRows)
private def box11654_10_gram26_run0 : Option (Grid 12) := box11654_10_gram26_run0Rows.map Grid.ofRows
private theorem box11654_10_gram26_run0_eq : (box11654_10_gram25_left.bind (run row11654Orientation.signs 11 0xb280b230321021b882b681b380b3b26332b0b230b130)) = box11654_10_gram26_run0 := by decide +kernel

private theorem box11654_10_gram26_run : box11654_10_gram25_left.bind (run row11654Orientation.signs 11 0xb280b230321021b882b681b380b3b26332b0b230b130) = box11654_10_gram26_run0 :=
  box11654_10_gram26_run0_eq

def box11654_10_gram26 : Tree 12 := .close 11 0xb280b230321021b882b681b380b3b26332b0b230b130
private theorem box11654_10_gram26_checked : box11654_10_gram26.checkToFrom row11654Orientation.signs (fun _ => false) box11654_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box11654_10_gram26_run (by decide +kernel)

private def box11654_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram25_right.bind (run row11654Orientation.signs 12 0x312021b882b632b6b26381322130321021b863b781b3b130))).map Grid.toRows)
private def box11654_10_gram27_run0 : Option (Grid 12) := box11654_10_gram27_run0Rows.map Grid.ofRows
private theorem box11654_10_gram27_run0_eq : (box11654_10_gram25_right.bind (run row11654Orientation.signs 12 0x312021b882b632b6b26381322130321021b863b781b3b130)) = box11654_10_gram27_run0 := by decide +kernel

private theorem box11654_10_gram27_run : box11654_10_gram25_right.bind (run row11654Orientation.signs 12 0x312021b882b632b6b26381322130321021b863b781b3b130) = box11654_10_gram27_run0 :=
  box11654_10_gram27_run0_eq

def box11654_10_gram27 : Tree 12 := .close 12 0x312021b882b632b6b26381322130321021b863b781b3b130
private theorem box11654_10_gram27_checked : box11654_10_gram27.checkToFrom row11654Orientation.signs (fun _ => false) box11654_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box11654_10_gram27_run (by decide +kernel)

def box11654_10_gram25 : Tree 12 := .split 4 0x213082b632b0b230 3 11 (112023974954275) box11654_10_gram26 box11654_10_gram27
private theorem box11654_10_gram25_checked : box11654_10_gram25.checkToFrom row11654Orientation.signs (fun _ => false) box11654_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box11654_10_gram25_run box11654_10_gram25_left_eq box11654_10_gram25_right_eq box11654_10_gram26_checked box11654_10_gram27_checked

def box11654_10_gram21 : Tree 12 := .split 0 0x0 0 11 (174869164970130) box11654_10_gram22 box11654_10_gram25
private theorem box11654_10_gram21_checked : box11654_10_gram21.checkToFrom row11654Orientation.signs (fun _ => false) box11654_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box11654_10_gram21_run box11654_10_gram21_left_eq box11654_10_gram21_right_eq box11654_10_gram22_checked box11654_10_gram25_checked

private def box11654_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_10_gram20_right.bind (run row11654Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box11654_10_gram28_run0 : Option (Grid 12) := box11654_10_gram28_run0Rows.map Grid.ofRows
private theorem box11654_10_gram28_run0_eq : (box11654_10_gram20_right.bind (run row11654Orientation.signs 1 0x63b7)) = box11654_10_gram28_run0 := by decide +kernel

private theorem box11654_10_gram28_run : box11654_10_gram20_right.bind (run row11654Orientation.signs 1 0x63b7) = box11654_10_gram28_run0 :=
  box11654_10_gram28_run0_eq

def box11654_10_gram28 : Tree 12 := .close 1 0x63b7
private theorem box11654_10_gram28_checked : box11654_10_gram28.checkToFrom row11654Orientation.signs (fun _ => false) box11654_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box11654_10_gram28_run (by decide +kernel)

def box11654_10_gram20 : Tree 12 := .split 0 0x0 3 11 (129395662375743) box11654_10_gram21 box11654_10_gram28
private theorem box11654_10_gram20_checked : box11654_10_gram20.checkToFrom row11654Orientation.signs (fun _ => false) box11654_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box11654_10_gram20_run box11654_10_gram20_left_eq box11654_10_gram20_right_eq box11654_10_gram21_checked box11654_10_gram28_checked

def box11654_10_gram14 : Tree 12 := .split 7 0x82b6908382b9a3b893b863b7b263 0 11 (141886651825487) box11654_10_gram15 box11654_10_gram20
private theorem box11654_10_gram14_checked : box11654_10_gram14.checkToFrom row11654Orientation.signs (fun _ => false) box11654_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box11654_10_gram14_run box11654_10_gram14_left_eq box11654_10_gram14_right_eq box11654_10_gram15_checked box11654_10_gram20_checked

def box11654_10_gram6 : Tree 12 := .split 0 0x0 3 11 (94652287532808) box11654_10_gram7 box11654_10_gram14
private theorem box11654_10_gram6_checked : box11654_10_gram6.checkToFrom row11654Orientation.signs (fun _ => false) box11654_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box11654_10_gram6_run box11654_10_gram6_left_eq box11654_10_gram6_right_eq box11654_10_gram7_checked box11654_10_gram14_checked

def box11654_10_gram0 : Tree 12 := .split 3 0x32606032b083 0 11 (75921625536200) box11654_10_gram1 box11654_10_gram6
private theorem box11654_10_gram0_checked : box11654_10_gram0.checkToFrom row11654Orientation.signs (fun _ => false) box11654_10_start = true :=
  Tree.checkToFrom_split_eq box11654_10_gram0_run box11654_10_gram0_left_eq box11654_10_gram0_right_eq box11654_10_gram1_checked box11654_10_gram6_checked

def box11654_10 : CoherenceTree 12 := .box box11654_10_gram0

theorem box11654_10_checked : box11654_10.withAngles row11654Pattern row11654Orientation.signs row11654Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11654Pattern) (s := row11654Orientation.signs) (cuts := row11654Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box11654_10_gram0)
    box11654_10_start_eq box11654_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
