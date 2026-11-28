module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11654 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11654_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11654Pattern row11654Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box11654_13_start : Option (Grid 12) := box11654_13_startRows.map Grid.ofRows
private theorem box11654_13_start_eq : (some (angleStart row11654Pattern row11654Cuts (208590549928640, 208959985835573))) = box11654_13_start := by decide +kernel

private def box11654_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_start.bind (run row11654Orientation.signs 3 0xb08360323260))).map Grid.toRows)
private def box11654_13_gram0_run0 : Option (Grid 12) := box11654_13_gram0_run0Rows.map Grid.ofRows
private theorem box11654_13_gram0_run0_eq : (box11654_13_start.bind (run row11654Orientation.signs 3 0xb08360323260)) = box11654_13_gram0_run0 := by decide +kernel

private theorem box11654_13_gram0_run : box11654_13_start.bind (run row11654Orientation.signs 3 0xb08360323260) = box11654_13_gram0_run0 :=
  box11654_13_gram0_run0_eq

private def box11654_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram0_run0 0 0 0 11 (81026243720294) false).map Grid.toRows)
private def box11654_13_gram0_left : Option (Grid 12) := box11654_13_gram0_leftRows.map Grid.ofRows
private theorem box11654_13_gram0_left_eq : splitChild? row11654Orientation.signs box11654_13_gram0_run0 0 0 0 11 (81026243720294) false = box11654_13_gram0_left := by decide +kernel

private def box11654_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram0_run0 0 0 0 11 (81026243720294) true).map Grid.toRows)
private def box11654_13_gram0_right : Option (Grid 12) := box11654_13_gram0_rightRows.map Grid.ofRows
private theorem box11654_13_gram0_right_eq : splitChild? row11654Orientation.signs box11654_13_gram0_run0 0 0 0 11 (81026243720294) true = box11654_13_gram0_right := by decide +kernel

private theorem box11654_13_gram1_run : box11654_13_gram0_left.bind (run row11654Orientation.signs 0 0x0) = box11654_13_gram0_left :=
  run_from_zero row11654Orientation.signs 0 box11654_13_gram0_left

private def box11654_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram0_left 0 0 0 11 (17059372662654) false).map Grid.toRows)
private def box11654_13_gram1_left : Option (Grid 12) := box11654_13_gram1_leftRows.map Grid.ofRows
private theorem box11654_13_gram1_left_eq : splitChild? row11654Orientation.signs box11654_13_gram0_left 0 0 0 11 (17059372662654) false = box11654_13_gram1_left := by decide +kernel

private def box11654_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram0_left 0 0 0 11 (17059372662654) true).map Grid.toRows)
private def box11654_13_gram1_right : Option (Grid 12) := box11654_13_gram1_rightRows.map Grid.ofRows
private theorem box11654_13_gram1_right_eq : splitChild? row11654Orientation.signs box11654_13_gram0_left 0 0 0 11 (17059372662654) true = box11654_13_gram1_right := by decide +kernel

private def box11654_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram1_left.bind (run row11654Orientation.signs 15 0x9031913093b891838163b3809380613063b890b860b890b680b360b3b380))).map Grid.toRows)
private def box11654_13_gram2_run0 : Option (Grid 12) := box11654_13_gram2_run0Rows.map Grid.ofRows
private theorem box11654_13_gram2_run0_eq : (box11654_13_gram1_left.bind (run row11654Orientation.signs 15 0x9031913093b891838163b3809380613063b890b860b890b680b360b3b380)) = box11654_13_gram2_run0 := by decide +kernel

private theorem box11654_13_gram2_run : box11654_13_gram1_left.bind (run row11654Orientation.signs 15 0x9031913093b891838163b3809380613063b890b860b890b680b360b3b380) = box11654_13_gram2_run0 :=
  box11654_13_gram2_run0_eq

def box11654_13_gram2 : Tree 12 := .close 15 0x9031913093b891838163b3809380613063b890b860b890b680b360b3b380
private theorem box11654_13_gram2_checked : box11654_13_gram2.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box11654_13_gram2_run (by decide +kernel)

private def box11654_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram1_right.bind (run row11654Orientation.signs 6 0x6032326090b860b890b6b380))).map Grid.toRows)
private def box11654_13_gram3_run0 : Option (Grid 12) := box11654_13_gram3_run0Rows.map Grid.ofRows
private theorem box11654_13_gram3_run0_eq : (box11654_13_gram1_right.bind (run row11654Orientation.signs 6 0x6032326090b860b890b6b380)) = box11654_13_gram3_run0 := by decide +kernel

private theorem box11654_13_gram3_run : box11654_13_gram1_right.bind (run row11654Orientation.signs 6 0x6032326090b860b890b6b380) = box11654_13_gram3_run0 :=
  box11654_13_gram3_run0_eq

private def box11654_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram3_run0 0 0 3 11 (78017307110706) false).map Grid.toRows)
private def box11654_13_gram3_left : Option (Grid 12) := box11654_13_gram3_leftRows.map Grid.ofRows
private theorem box11654_13_gram3_left_eq : splitChild? row11654Orientation.signs box11654_13_gram3_run0 0 0 3 11 (78017307110706) false = box11654_13_gram3_left := by decide +kernel

private def box11654_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram3_run0 0 0 3 11 (78017307110706) true).map Grid.toRows)
private def box11654_13_gram3_right : Option (Grid 12) := box11654_13_gram3_rightRows.map Grid.ofRows
private theorem box11654_13_gram3_right_eq : splitChild? row11654Orientation.signs box11654_13_gram3_run0 0 0 3 11 (78017307110706) true = box11654_13_gram3_right := by decide +kernel

private def box11654_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram3_left.bind (run row11654Orientation.signs 19 0x804184b981b940b9b1948493b4634361903191306130639861988193918393b893b681b3b130))).map Grid.toRows)
private def box11654_13_gram4_run0 : Option (Grid 12) := box11654_13_gram4_run0Rows.map Grid.ofRows
private theorem box11654_13_gram4_run0_eq : (box11654_13_gram3_left.bind (run row11654Orientation.signs 19 0x804184b981b940b9b1948493b4634361903191306130639861988193918393b893b681b3b130)) = box11654_13_gram4_run0 := by decide +kernel

private theorem box11654_13_gram4_run : box11654_13_gram3_left.bind (run row11654Orientation.signs 19 0x804184b981b940b9b1948493b4634361903191306130639861988193918393b893b681b3b130) = box11654_13_gram4_run0 :=
  box11654_13_gram4_run0_eq

def box11654_13_gram4 : Tree 12 := .close 19 0x804184b981b940b9b1948493b4634361903191306130639861988193918393b893b681b3b130
private theorem box11654_13_gram4_checked : box11654_13_gram4.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box11654_13_gram4_run (by decide +kernel)

private def box11654_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram3_right.bind (run row11654Orientation.signs 11 0x931090b880b39031b3809380913093b890b880b3b083))).map Grid.toRows)
private def box11654_13_gram5_run0 : Option (Grid 12) := box11654_13_gram5_run0Rows.map Grid.ofRows
private theorem box11654_13_gram5_run0_eq : (box11654_13_gram3_right.bind (run row11654Orientation.signs 11 0x931090b880b39031b3809380913093b890b880b3b083)) = box11654_13_gram5_run0 := by decide +kernel

private theorem box11654_13_gram5_run : box11654_13_gram3_right.bind (run row11654Orientation.signs 11 0x931090b880b39031b3809380913093b890b880b3b083) = box11654_13_gram5_run0 :=
  box11654_13_gram5_run0_eq

def box11654_13_gram5 : Tree 12 := .close 11 0x931090b880b39031b3809380913093b890b880b3b083
private theorem box11654_13_gram5_checked : box11654_13_gram5.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box11654_13_gram5_run (by decide +kernel)

def box11654_13_gram3 : Tree 12 := .split 6 0x6032326090b860b890b6b380 3 11 (78017307110706) box11654_13_gram4 box11654_13_gram5
private theorem box11654_13_gram3_checked : box11654_13_gram3.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box11654_13_gram3_run box11654_13_gram3_left_eq box11654_13_gram3_right_eq box11654_13_gram4_checked box11654_13_gram5_checked

def box11654_13_gram1 : Tree 12 := .split 0 0x0 0 11 (17059372662654) box11654_13_gram2 box11654_13_gram3
private theorem box11654_13_gram1_checked : box11654_13_gram1.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box11654_13_gram1_run box11654_13_gram1_left_eq box11654_13_gram1_right_eq box11654_13_gram2_checked box11654_13_gram3_checked

private theorem box11654_13_gram6_run : box11654_13_gram0_right.bind (run row11654Orientation.signs 0 0x0) = box11654_13_gram0_right :=
  run_from_zero row11654Orientation.signs 0 box11654_13_gram0_right

private def box11654_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram0_right 0 0 3 11 (94216566905445) false).map Grid.toRows)
private def box11654_13_gram6_left : Option (Grid 12) := box11654_13_gram6_leftRows.map Grid.ofRows
private theorem box11654_13_gram6_left_eq : splitChild? row11654Orientation.signs box11654_13_gram0_right 0 0 3 11 (94216566905445) false = box11654_13_gram6_left := by decide +kernel

private def box11654_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram0_right 0 0 3 11 (94216566905445) true).map Grid.toRows)
private def box11654_13_gram6_right : Option (Grid 12) := box11654_13_gram6_rightRows.map Grid.ofRows
private theorem box11654_13_gram6_right_eq : splitChild? row11654Orientation.signs box11654_13_gram0_right 0 0 3 11 (94216566905445) true = box11654_13_gram6_right := by decide +kernel

private def box11654_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram6_left.bind (run row11654Orientation.signs 2 0x93b663b8))).map Grid.toRows)
private def box11654_13_gram7_run0 : Option (Grid 12) := box11654_13_gram7_run0Rows.map Grid.ofRows
private theorem box11654_13_gram7_run0_eq : (box11654_13_gram6_left.bind (run row11654Orientation.signs 2 0x93b663b8)) = box11654_13_gram7_run0 := by decide +kernel

private theorem box11654_13_gram7_run : box11654_13_gram6_left.bind (run row11654Orientation.signs 2 0x93b663b8) = box11654_13_gram7_run0 :=
  box11654_13_gram7_run0_eq

private def box11654_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram7_run0 0 0 0 11 (144993114777933) false).map Grid.toRows)
private def box11654_13_gram7_left : Option (Grid 12) := box11654_13_gram7_leftRows.map Grid.ofRows
private theorem box11654_13_gram7_left_eq : splitChild? row11654Orientation.signs box11654_13_gram7_run0 0 0 0 11 (144993114777933) false = box11654_13_gram7_left := by decide +kernel

private def box11654_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram7_run0 0 0 0 11 (144993114777933) true).map Grid.toRows)
private def box11654_13_gram7_right : Option (Grid 12) := box11654_13_gram7_rightRows.map Grid.ofRows
private theorem box11654_13_gram7_right_eq : splitChild? row11654Orientation.signs box11654_13_gram7_run0 0 0 0 11 (144993114777933) true = box11654_13_gram7_right := by decide +kernel

private def box11654_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram7_left.bind (run row11654Orientation.signs 5 0x6032326090b860b890b6))).map Grid.toRows)
private def box11654_13_gram8_run0 : Option (Grid 12) := box11654_13_gram8_run0Rows.map Grid.ofRows
private theorem box11654_13_gram8_run0_eq : (box11654_13_gram7_left.bind (run row11654Orientation.signs 5 0x6032326090b860b890b6)) = box11654_13_gram8_run0 := by decide +kernel

private theorem box11654_13_gram8_run : box11654_13_gram7_left.bind (run row11654Orientation.signs 5 0x6032326090b860b890b6) = box11654_13_gram8_run0 :=
  box11654_13_gram8_run0_eq

private def box11654_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram8_run0 0 0 3 11 (60949429503886) false).map Grid.toRows)
private def box11654_13_gram8_left : Option (Grid 12) := box11654_13_gram8_leftRows.map Grid.ofRows
private theorem box11654_13_gram8_left_eq : splitChild? row11654Orientation.signs box11654_13_gram8_run0 0 0 3 11 (60949429503886) false = box11654_13_gram8_left := by decide +kernel

private def box11654_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram8_run0 0 0 3 11 (60949429503886) true).map Grid.toRows)
private def box11654_13_gram8_right : Option (Grid 12) := box11654_13_gram8_rightRows.map Grid.ofRows
private theorem box11654_13_gram8_right_eq : splitChild? row11654Orientation.signs box11654_13_gram8_run0 0 0 3 11 (60949429503886) true = box11654_13_gram8_right := by decide +kernel

private def box11654_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram8_left.bind (run row11654Orientation.signs 32 0x93212130321093b821b892b682b6b194b384816484b3b483b2639163436132b061302130321084b964b961b821b860b882b6b194b4638463b2638163b0636032436132b0613021306398619881939173b2636032326093b863b881b3b230b130))).map Grid.toRows)
private def box11654_13_gram9_run0 : Option (Grid 12) := box11654_13_gram9_run0Rows.map Grid.ofRows
private theorem box11654_13_gram9_run0_eq : (box11654_13_gram8_left.bind (run row11654Orientation.signs 32 0x93212130321093b821b892b682b6b194b384816484b3b483b2639163436132b061302130321084b964b961b821b860b882b6b194b4638463b2638163b0636032436132b0613021306398619881939173b2636032326093b863b881b3b230b130)) = box11654_13_gram9_run0 := by decide +kernel

private def box11654_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram9_run0.bind (run row11654Orientation.signs 16 0x93212130321093b821b892b682b6b194b384816484b3b483b2639163436132b0))).map Grid.toRows)
private def box11654_13_gram9_run32 : Option (Grid 12) := box11654_13_gram9_run32Rows.map Grid.ofRows
private theorem box11654_13_gram9_run32_eq : (box11654_13_gram9_run0.bind (run row11654Orientation.signs 16 0x93212130321093b821b892b682b6b194b384816484b3b483b2639163436132b0)) = box11654_13_gram9_run32 := by decide +kernel

private theorem box11654_13_gram9_run : box11654_13_gram8_left.bind (run row11654Orientation.signs 48 0x93212130321093b821b892b682b6b194b384816484b3b483b2639163436132b061302130321084b964b961b821b860b882b6b194b4638463b2638163b0636032436132b0613021306398619881939173b2636032326093b863b881b3b230b130) = box11654_13_gram9_run32 :=
  run_from_eq row11654Orientation.signs 32 16 0x93212130321093b821b892b682b6b194b384816484b3b483b2639163436132b061302130321084b964b961b821b860b882b6b194b4638463b2638163b0636032436132b0613021306398619881939173b2636032326093b863b881b3b230b130 box11654_13_gram9_run0_eq (box11654_13_gram9_run32_eq)

def box11654_13_gram9 : Tree 12 := .close 48 0x93212130321093b821b892b682b6b194b384816484b3b483b2639163436132b061302130321084b964b961b821b860b882b6b194b4638463b2638163b0636032436132b0613021306398619881939173b2636032326093b863b881b3b230b130
private theorem box11654_13_gram9_checked : box11654_13_gram9.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box11654_13_gram9_run (by decide +kernel)

private def box11654_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram8_right.bind (run row11654Orientation.signs 32 0x61989286b26391638163403132b061306198609882b6b263916381639063406360324361903132b06198b263916332b0613061986098b263816390636032903132b0b26332b0b263326091306130639860988493819343919031913093b8))).map Grid.toRows)
private def box11654_13_gram10_run0 : Option (Grid 12) := box11654_13_gram10_run0Rows.map Grid.ofRows
private theorem box11654_13_gram10_run0_eq : (box11654_13_gram8_right.bind (run row11654Orientation.signs 32 0x61989286b26391638163403132b061306198609882b6b263916381639063406360324361903132b06198b263916332b0613061986098b263816390636032903132b0b26332b0b263326091306130639860988493819343919031913093b8)) = box11654_13_gram10_run0 := by decide +kernel

private def box11654_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram10_run0.bind (run row11654Orientation.signs 15 0x61989286b26391638163403132b061306198609882b6b263916381639063))).map Grid.toRows)
private def box11654_13_gram10_run32 : Option (Grid 12) := box11654_13_gram10_run32Rows.map Grid.ofRows
private theorem box11654_13_gram10_run32_eq : (box11654_13_gram10_run0.bind (run row11654Orientation.signs 15 0x61989286b26391638163403132b061306198609882b6b263916381639063)) = box11654_13_gram10_run32 := by decide +kernel

private theorem box11654_13_gram10_run : box11654_13_gram8_right.bind (run row11654Orientation.signs 47 0x61989286b26391638163403132b061306198609882b6b263916381639063406360324361903132b06198b263916332b0613061986098b263816390636032903132b0b26332b0b263326091306130639860988493819343919031913093b8) = box11654_13_gram10_run32 :=
  run_from_eq row11654Orientation.signs 32 15 0x61989286b26391638163403132b061306198609882b6b263916381639063406360324361903132b06198b263916332b0613061986098b263816390636032903132b0b26332b0b263326091306130639860988493819343919031913093b8 box11654_13_gram10_run0_eq (box11654_13_gram10_run32_eq)

private def box11654_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram10_run32 0 0 0 11 (113009679249113) false).map Grid.toRows)
private def box11654_13_gram10_left : Option (Grid 12) := box11654_13_gram10_leftRows.map Grid.ofRows
private theorem box11654_13_gram10_left_eq : splitChild? row11654Orientation.signs box11654_13_gram10_run32 0 0 0 11 (113009679249113) false = box11654_13_gram10_left := by decide +kernel

private def box11654_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram10_run32 0 0 0 11 (113009679249113) true).map Grid.toRows)
private def box11654_13_gram10_right : Option (Grid 12) := box11654_13_gram10_rightRows.map Grid.ofRows
private theorem box11654_13_gram10_right_eq : splitChild? row11654Orientation.signs box11654_13_gram10_run32 0 0 0 11 (113009679249113) true = box11654_13_gram10_right := by decide +kernel

private def box11654_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram10_left.bind (run row11654Orientation.signs 30 0x632121303298619892b691b6b29682968164926321636132923132b0213084b964b981b961b982b691b6b1946193b2639132613232b0b430b1302130))).map Grid.toRows)
private def box11654_13_gram11_run0 : Option (Grid 12) := box11654_13_gram11_run0Rows.map Grid.ofRows
private theorem box11654_13_gram11_run0_eq : (box11654_13_gram10_left.bind (run row11654Orientation.signs 30 0x632121303298619892b691b6b29682968164926321636132923132b0213084b964b981b961b982b691b6b1946193b2639132613232b0b430b1302130)) = box11654_13_gram11_run0 := by decide +kernel

private theorem box11654_13_gram11_run : box11654_13_gram10_left.bind (run row11654Orientation.signs 30 0x632121303298619892b691b6b29682968164926321636132923132b0213084b964b981b961b982b691b6b1946193b2639132613232b0b430b1302130) = box11654_13_gram11_run0 :=
  box11654_13_gram11_run0_eq

def box11654_13_gram11 : Tree 12 := .close 30 0x632121303298619892b691b6b29682968164926321636132923132b0213084b964b981b961b982b691b6b1946193b2639132613232b0b430b1302130
private theorem box11654_13_gram11_checked : box11654_13_gram11.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box11654_13_gram11_run (by decide +kernel)

private def box11654_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram10_right.bind (run row11654Orientation.signs 8 0x329692319321213092b6b26332b0b230))).map Grid.toRows)
private def box11654_13_gram12_run0 : Option (Grid 12) := box11654_13_gram12_run0Rows.map Grid.ofRows
private theorem box11654_13_gram12_run0_eq : (box11654_13_gram10_right.bind (run row11654Orientation.signs 8 0x329692319321213092b6b26332b0b230)) = box11654_13_gram12_run0 := by decide +kernel

private theorem box11654_13_gram12_run : box11654_13_gram10_right.bind (run row11654Orientation.signs 8 0x329692319321213092b6b26332b0b230) = box11654_13_gram12_run0 :=
  box11654_13_gram12_run0_eq

def box11654_13_gram12 : Tree 12 := .close 8 0x329692319321213092b6b26332b0b230
private theorem box11654_13_gram12_checked : box11654_13_gram12.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box11654_13_gram12_run (by decide +kernel)

def box11654_13_gram10 : Tree 12 := .split 47 0x61989286b26391638163403132b061306198609882b6b263916381639063406360324361903132b06198b263916332b0613061986098b263816390636032903132b0b26332b0b263326091306130639860988493819343919031913093b8 0 11 (113009679249113) box11654_13_gram11 box11654_13_gram12
private theorem box11654_13_gram10_checked : box11654_13_gram10.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box11654_13_gram10_run box11654_13_gram10_left_eq box11654_13_gram10_right_eq box11654_13_gram11_checked box11654_13_gram12_checked

def box11654_13_gram8 : Tree 12 := .split 5 0x6032326090b860b890b6 3 11 (60949429503886) box11654_13_gram9 box11654_13_gram10
private theorem box11654_13_gram8_checked : box11654_13_gram8.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box11654_13_gram8_run box11654_13_gram8_left_eq box11654_13_gram8_right_eq box11654_13_gram9_checked box11654_13_gram10_checked

private def box11654_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram7_right.bind (run row11654Orientation.signs 2 0x82b9b230))).map Grid.toRows)
private def box11654_13_gram13_run0 : Option (Grid 12) := box11654_13_gram13_run0Rows.map Grid.ofRows
private theorem box11654_13_gram13_run0_eq : (box11654_13_gram7_right.bind (run row11654Orientation.signs 2 0x82b9b230)) = box11654_13_gram13_run0 := by decide +kernel

private theorem box11654_13_gram13_run : box11654_13_gram7_right.bind (run row11654Orientation.signs 2 0x82b9b230) = box11654_13_gram13_run0 :=
  box11654_13_gram13_run0_eq

private def box11654_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram13_run0 0 0 3 11 (60949429503886) false).map Grid.toRows)
private def box11654_13_gram13_left : Option (Grid 12) := box11654_13_gram13_leftRows.map Grid.ofRows
private theorem box11654_13_gram13_left_eq : splitChild? row11654Orientation.signs box11654_13_gram13_run0 0 0 3 11 (60949429503886) false = box11654_13_gram13_left := by decide +kernel

private def box11654_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram13_run0 0 0 3 11 (60949429503886) true).map Grid.toRows)
private def box11654_13_gram13_right : Option (Grid 12) := box11654_13_gram13_rightRows.map Grid.ofRows
private theorem box11654_13_gram13_right_eq : splitChild? row11654Orientation.signs box11654_13_gram13_run0 0 0 3 11 (60949429503886) true = box11654_13_gram13_right := by decide +kernel

private def box11654_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram13_left.bind (run row11654Orientation.signs 4 0xb320329893b682b6))).map Grid.toRows)
private def box11654_13_gram14_run0 : Option (Grid 12) := box11654_13_gram14_run0Rows.map Grid.ofRows
private theorem box11654_13_gram14_run0_eq : (box11654_13_gram13_left.bind (run row11654Orientation.signs 4 0xb320329893b682b6)) = box11654_13_gram14_run0 := by decide +kernel

private theorem box11654_13_gram14_run : box11654_13_gram13_left.bind (run row11654Orientation.signs 4 0xb320329893b682b6) = box11654_13_gram14_run0 :=
  box11654_13_gram14_run0_eq

def box11654_13_gram14 : Tree 12 := .close 4 0xb320329893b682b6
private theorem box11654_13_gram14_checked : box11654_13_gram14.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box11654_13_gram14_run (by decide +kernel)

private def box11654_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram13_right.bind (run row11654Orientation.signs 6 0x6320329882b660b393b863b8))).map Grid.toRows)
private def box11654_13_gram15_run0 : Option (Grid 12) := box11654_13_gram15_run0Rows.map Grid.ofRows
private theorem box11654_13_gram15_run0_eq : (box11654_13_gram13_right.bind (run row11654Orientation.signs 6 0x6320329882b660b393b863b8)) = box11654_13_gram15_run0 := by decide +kernel

private theorem box11654_13_gram15_run : box11654_13_gram13_right.bind (run row11654Orientation.signs 6 0x6320329882b660b393b863b8) = box11654_13_gram15_run0 :=
  box11654_13_gram15_run0_eq

def box11654_13_gram15 : Tree 12 := .close 6 0x6320329882b660b393b863b8
private theorem box11654_13_gram15_checked : box11654_13_gram15.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box11654_13_gram15_run (by decide +kernel)

def box11654_13_gram13 : Tree 12 := .split 2 0x82b9b230 3 11 (60949429503886) box11654_13_gram14 box11654_13_gram15
private theorem box11654_13_gram13_checked : box11654_13_gram13.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box11654_13_gram13_run box11654_13_gram13_left_eq box11654_13_gram13_right_eq box11654_13_gram14_checked box11654_13_gram15_checked

def box11654_13_gram7 : Tree 12 := .split 2 0x93b663b8 0 11 (144993114777933) box11654_13_gram8 box11654_13_gram13
private theorem box11654_13_gram7_checked : box11654_13_gram7.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box11654_13_gram7_run box11654_13_gram7_left_eq box11654_13_gram7_right_eq box11654_13_gram8_checked box11654_13_gram13_checked

private def box11654_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram6_right.bind (run row11654Orientation.signs 5 0x82b682b9a3b893b8b263))).map Grid.toRows)
private def box11654_13_gram16_run0 : Option (Grid 12) := box11654_13_gram16_run0Rows.map Grid.ofRows
private theorem box11654_13_gram16_run0_eq : (box11654_13_gram6_right.bind (run row11654Orientation.signs 5 0x82b682b9a3b893b8b263)) = box11654_13_gram16_run0 := by decide +kernel

private theorem box11654_13_gram16_run : box11654_13_gram6_right.bind (run row11654Orientation.signs 5 0x82b682b9a3b893b8b263) = box11654_13_gram16_run0 :=
  box11654_13_gram16_run0_eq

private def box11654_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram16_run0 0 0 0 11 (144993114777933) false).map Grid.toRows)
private def box11654_13_gram16_left : Option (Grid 12) := box11654_13_gram16_leftRows.map Grid.ofRows
private theorem box11654_13_gram16_left_eq : splitChild? row11654Orientation.signs box11654_13_gram16_run0 0 0 0 11 (144993114777933) false = box11654_13_gram16_left := by decide +kernel

private def box11654_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram16_run0 0 0 0 11 (144993114777933) true).map Grid.toRows)
private def box11654_13_gram16_right : Option (Grid 12) := box11654_13_gram16_rightRows.map Grid.ofRows
private theorem box11654_13_gram16_right_eq : splitChild? row11654Orientation.signs box11654_13_gram16_run0 0 0 0 11 (144993114777933) true = box11654_13_gram16_right := by decide +kernel

private def box11654_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram16_left.bind (run row11654Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11654_13_gram17_run0 : Option (Grid 12) := box11654_13_gram17_run0Rows.map Grid.ofRows
private theorem box11654_13_gram17_run0_eq : (box11654_13_gram16_left.bind (run row11654Orientation.signs 1 0x90b6)) = box11654_13_gram17_run0 := by decide +kernel

private theorem box11654_13_gram17_run : box11654_13_gram16_left.bind (run row11654Orientation.signs 1 0x90b6) = box11654_13_gram17_run0 :=
  box11654_13_gram17_run0_eq

private def box11654_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram17_run0 0 0 3 11 (126793497402254) false).map Grid.toRows)
private def box11654_13_gram17_left : Option (Grid 12) := box11654_13_gram17_leftRows.map Grid.ofRows
private theorem box11654_13_gram17_left_eq : splitChild? row11654Orientation.signs box11654_13_gram17_run0 0 0 3 11 (126793497402254) false = box11654_13_gram17_left := by decide +kernel

private def box11654_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram17_run0 0 0 3 11 (126793497402254) true).map Grid.toRows)
private def box11654_13_gram17_right : Option (Grid 12) := box11654_13_gram17_rightRows.map Grid.ofRows
private theorem box11654_13_gram17_right_eq : splitChild? row11654Orientation.signs box11654_13_gram17_run0 0 0 3 11 (126793497402254) true = box11654_13_gram17_right := by decide +kernel

private def box11654_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram17_left.bind (run row11654Orientation.signs 6 0x913090b87083807387b370b3))).map Grid.toRows)
private def box11654_13_gram18_run0 : Option (Grid 12) := box11654_13_gram18_run0Rows.map Grid.ofRows
private theorem box11654_13_gram18_run0_eq : (box11654_13_gram17_left.bind (run row11654Orientation.signs 6 0x913090b87083807387b370b3)) = box11654_13_gram18_run0 := by decide +kernel

private theorem box11654_13_gram18_run : box11654_13_gram17_left.bind (run row11654Orientation.signs 6 0x913090b87083807387b370b3) = box11654_13_gram18_run0 :=
  box11654_13_gram18_run0_eq

private def box11654_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram18_run0 0 0 0 11 (113009679249113) false).map Grid.toRows)
private def box11654_13_gram18_left : Option (Grid 12) := box11654_13_gram18_leftRows.map Grid.ofRows
private theorem box11654_13_gram18_left_eq : splitChild? row11654Orientation.signs box11654_13_gram18_run0 0 0 0 11 (113009679249113) false = box11654_13_gram18_left := by decide +kernel

private def box11654_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram18_run0 0 0 0 11 (113009679249113) true).map Grid.toRows)
private def box11654_13_gram18_right : Option (Grid 12) := box11654_13_gram18_rightRows.map Grid.ofRows
private theorem box11654_13_gram18_right_eq : splitChild? row11654Orientation.signs box11654_13_gram18_run0 0 0 0 11 (113009679249113) true = box11654_13_gram18_right := by decide +kernel

private def box11654_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram18_left.bind (run row11654Orientation.signs 17 0xb82080b990414031b2864093436182b09380b26090b860b8619881b361b380b3b130))).map Grid.toRows)
private def box11654_13_gram19_run0 : Option (Grid 12) := box11654_13_gram19_run0Rows.map Grid.ofRows
private theorem box11654_13_gram19_run0_eq : (box11654_13_gram18_left.bind (run row11654Orientation.signs 17 0xb82080b990414031b2864093436182b09380b26090b860b8619881b361b380b3b130)) = box11654_13_gram19_run0 := by decide +kernel

private theorem box11654_13_gram19_run : box11654_13_gram18_left.bind (run row11654Orientation.signs 17 0xb82080b990414031b2864093436182b09380b26090b860b8619881b361b380b3b130) = box11654_13_gram19_run0 :=
  box11654_13_gram19_run0_eq

def box11654_13_gram19 : Tree 12 := .close 17 0xb82080b990414031b2864093436182b09380b26090b860b8619881b361b380b3b130
private theorem box11654_13_gram19_checked : box11654_13_gram19.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box11654_13_gram19_run (by decide +kernel)

private def box11654_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram18_right.bind (run row11654Orientation.signs 32 0x90b64093603232b0b260934060b890b680b6409340316032436132b06170b26061b890b860b8619880b67063603276b032b0b26091b860b881b3603232b0b130))).map Grid.toRows)
private def box11654_13_gram20_run0 : Option (Grid 12) := box11654_13_gram20_run0Rows.map Grid.ofRows
private theorem box11654_13_gram20_run0_eq : (box11654_13_gram18_right.bind (run row11654Orientation.signs 32 0x90b64093603232b0b260934060b890b680b6409340316032436132b06170b26061b890b860b8619880b67063603276b032b0b26091b860b881b3603232b0b130)) = box11654_13_gram20_run0 := by decide +kernel

private theorem box11654_13_gram20_run : box11654_13_gram18_right.bind (run row11654Orientation.signs 32 0x90b64093603232b0b260934060b890b680b6409340316032436132b06170b26061b890b860b8619880b67063603276b032b0b26091b860b881b3603232b0b130) = box11654_13_gram20_run0 :=
  box11654_13_gram20_run0_eq

private def box11654_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram20_run0 0 0 3 11 (110505032153849) false).map Grid.toRows)
private def box11654_13_gram20_left : Option (Grid 12) := box11654_13_gram20_leftRows.map Grid.ofRows
private theorem box11654_13_gram20_left_eq : splitChild? row11654Orientation.signs box11654_13_gram20_run0 0 0 3 11 (110505032153849) false = box11654_13_gram20_left := by decide +kernel

private def box11654_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram20_run0 0 0 3 11 (110505032153849) true).map Grid.toRows)
private def box11654_13_gram20_right : Option (Grid 12) := box11654_13_gram20_rightRows.map Grid.ofRows
private theorem box11654_13_gram20_right_eq : splitChild? row11654Orientation.signs box11654_13_gram20_run0 0 0 3 11 (110505032153849) true = box11654_13_gram20_right := by decide +kernel

private def box11654_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram20_left.bind (run row11654Orientation.signs 32 0x42a5a4834263436132b0a290613084b964936193b463b2639263a09260324361903132b0a290b43091306130a9b893b863b8a387a08792b687b3ba73a07387b09340))).map Grid.toRows)
private def box11654_13_gram21_run0 : Option (Grid 12) := box11654_13_gram21_run0Rows.map Grid.ofRows
private theorem box11654_13_gram21_run0_eq : (box11654_13_gram20_left.bind (run row11654Orientation.signs 32 0x42a5a4834263436132b0a290613084b964936193b463b2639263a09260324361903132b0a290b43091306130a9b893b863b8a387a08792b687b3ba73a07387b09340)) = box11654_13_gram21_run0 := by decide +kernel

private def box11654_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram21_run0.bind (run row11654Orientation.signs 1 0x42a5))).map Grid.toRows)
private def box11654_13_gram21_run32 : Option (Grid 12) := box11654_13_gram21_run32Rows.map Grid.ofRows
private theorem box11654_13_gram21_run32_eq : (box11654_13_gram21_run0.bind (run row11654Orientation.signs 1 0x42a5)) = box11654_13_gram21_run32 := by decide +kernel

private theorem box11654_13_gram21_run : box11654_13_gram20_left.bind (run row11654Orientation.signs 33 0x42a5a4834263436132b0a290613084b964936193b463b2639263a09260324361903132b0a290b43091306130a9b893b863b8a387a08792b687b3ba73a07387b09340) = box11654_13_gram21_run32 :=
  run_from_eq row11654Orientation.signs 32 1 0x42a5a4834263436132b0a290613084b964936193b463b2639263a09260324361903132b0a290b43091306130a9b893b863b8a387a08792b687b3ba73a07387b09340 box11654_13_gram21_run0_eq (box11654_13_gram21_run32_eq)

def box11654_13_gram21 : Tree 12 := .close 33 0x42a5a4834263436132b0a290613084b964936193b463b2639263a09260324361903132b0a290b43091306130a9b893b863b8a387a08792b687b3ba73a07387b09340
private theorem box11654_13_gram21_checked : box11654_13_gram21.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box11654_13_gram21_run (by decide +kernel)

private def box11654_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram20_right.bind (run row11654Orientation.signs 27 0x42a5a254a2934293a4839263436132b0b2809340613084b9a9b8a3b893b861b8a3b763b782b690b6a495b183b083ba73b463b263b430))).map Grid.toRows)
private def box11654_13_gram22_run0 : Option (Grid 12) := box11654_13_gram22_run0Rows.map Grid.ofRows
private theorem box11654_13_gram22_run0_eq : (box11654_13_gram20_right.bind (run row11654Orientation.signs 27 0x42a5a254a2934293a4839263436132b0b2809340613084b9a9b8a3b893b861b8a3b763b782b690b6a495b183b083ba73b463b263b430)) = box11654_13_gram22_run0 := by decide +kernel

private theorem box11654_13_gram22_run : box11654_13_gram20_right.bind (run row11654Orientation.signs 27 0x42a5a254a2934293a4839263436132b0b2809340613084b9a9b8a3b893b861b8a3b763b782b690b6a495b183b083ba73b463b263b430) = box11654_13_gram22_run0 :=
  box11654_13_gram22_run0_eq

def box11654_13_gram22 : Tree 12 := .close 27 0x42a5a254a2934293a4839263436132b0b2809340613084b9a9b8a3b893b861b8a3b763b782b690b6a495b183b083ba73b463b263b430
private theorem box11654_13_gram22_checked : box11654_13_gram22.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box11654_13_gram22_run (by decide +kernel)

def box11654_13_gram20 : Tree 12 := .split 32 0x90b64093603232b0b260934060b890b680b6409340316032436132b06170b26061b890b860b8619880b67063603276b032b0b26091b860b881b3603232b0b130 3 11 (110505032153849) box11654_13_gram21 box11654_13_gram22
private theorem box11654_13_gram20_checked : box11654_13_gram20.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box11654_13_gram20_run box11654_13_gram20_left_eq box11654_13_gram20_right_eq box11654_13_gram21_checked box11654_13_gram22_checked

def box11654_13_gram18 : Tree 12 := .split 6 0x913090b87083807387b370b3 0 11 (113009679249113) box11654_13_gram19 box11654_13_gram20
private theorem box11654_13_gram18_checked : box11654_13_gram18.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box11654_13_gram18_run box11654_13_gram18_left_eq box11654_13_gram18_right_eq box11654_13_gram19_checked box11654_13_gram20_checked

private def box11654_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram17_right.bind (run row11654Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11654_13_gram23_run0 : Option (Grid 12) := box11654_13_gram23_run0Rows.map Grid.ofRows
private theorem box11654_13_gram23_run0_eq : (box11654_13_gram17_right.bind (run row11654Orientation.signs 1 0xb083)) = box11654_13_gram23_run0 := by decide +kernel

private theorem box11654_13_gram23_run : box11654_13_gram17_right.bind (run row11654Orientation.signs 1 0xb083) = box11654_13_gram23_run0 :=
  box11654_13_gram23_run0_eq

def box11654_13_gram23 : Tree 12 := .close 1 0xb083
private theorem box11654_13_gram23_checked : box11654_13_gram23.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box11654_13_gram23_run (by decide +kernel)

def box11654_13_gram17 : Tree 12 := .split 1 0x90b6 3 11 (126793497402254) box11654_13_gram18 box11654_13_gram23
private theorem box11654_13_gram17_checked : box11654_13_gram17.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box11654_13_gram17_run box11654_13_gram17_left_eq box11654_13_gram17_right_eq box11654_13_gram18_checked box11654_13_gram23_checked

private def box11654_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram16_right.bind (run row11654Orientation.signs 1 0x90b8))).map Grid.toRows)
private def box11654_13_gram24_run0 : Option (Grid 12) := box11654_13_gram24_run0Rows.map Grid.ofRows
private theorem box11654_13_gram24_run0_eq : (box11654_13_gram16_right.bind (run row11654Orientation.signs 1 0x90b8)) = box11654_13_gram24_run0 := by decide +kernel

private theorem box11654_13_gram24_run : box11654_13_gram16_right.bind (run row11654Orientation.signs 1 0x90b8) = box11654_13_gram24_run0 :=
  box11654_13_gram24_run0_eq

private def box11654_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram24_run0 0 0 3 11 (126793497402254) false).map Grid.toRows)
private def box11654_13_gram24_left : Option (Grid 12) := box11654_13_gram24_leftRows.map Grid.ofRows
private theorem box11654_13_gram24_left_eq : splitChild? row11654Orientation.signs box11654_13_gram24_run0 0 0 3 11 (126793497402254) false = box11654_13_gram24_left := by decide +kernel

private def box11654_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram24_run0 0 0 3 11 (126793497402254) true).map Grid.toRows)
private def box11654_13_gram24_right : Option (Grid 12) := box11654_13_gram24_rightRows.map Grid.ofRows
private theorem box11654_13_gram24_right_eq : splitChild? row11654Orientation.signs box11654_13_gram24_run0 0 0 3 11 (126793497402254) true = box11654_13_gram24_right := by decide +kernel

private def box11654_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram24_left.bind (run row11654Orientation.signs 2 0xba73b230))).map Grid.toRows)
private def box11654_13_gram25_run0 : Option (Grid 12) := box11654_13_gram25_run0Rows.map Grid.ofRows
private theorem box11654_13_gram25_run0_eq : (box11654_13_gram24_left.bind (run row11654Orientation.signs 2 0xba73b230)) = box11654_13_gram25_run0 := by decide +kernel

private theorem box11654_13_gram25_run : box11654_13_gram24_left.bind (run row11654Orientation.signs 2 0xba73b230) = box11654_13_gram25_run0 :=
  box11654_13_gram25_run0_eq

private def box11654_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram25_run0 0 0 0 11 (176976550306753) false).map Grid.toRows)
private def box11654_13_gram25_left : Option (Grid 12) := box11654_13_gram25_leftRows.map Grid.ofRows
private theorem box11654_13_gram25_left_eq : splitChild? row11654Orientation.signs box11654_13_gram25_run0 0 0 0 11 (176976550306753) false = box11654_13_gram25_left := by decide +kernel

private def box11654_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram25_run0 0 0 0 11 (176976550306753) true).map Grid.toRows)
private def box11654_13_gram25_right : Option (Grid 12) := box11654_13_gram25_rightRows.map Grid.ofRows
private theorem box11654_13_gram25_right_eq : splitChild? row11654Orientation.signs box11654_13_gram25_run0 0 0 0 11 (176976550306753) true = box11654_13_gram25_right := by decide +kernel

private def box11654_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram25_left.bind (run row11654Orientation.signs 32 0x92b680b6b28640314361829061b892b690b6613260322130632032b0b286a1838290813090b860b892b690b680b6603232b0b2606130632060b880b6603232b0b26060b8609890b681b3603232b0b130))).map Grid.toRows)
private def box11654_13_gram26_run0 : Option (Grid 12) := box11654_13_gram26_run0Rows.map Grid.ofRows
private theorem box11654_13_gram26_run0_eq : (box11654_13_gram25_left.bind (run row11654Orientation.signs 32 0x92b680b6b28640314361829061b892b690b6613260322130632032b0b286a1838290813090b860b892b690b680b6603232b0b2606130632060b880b6603232b0b26060b8609890b681b3603232b0b130)) = box11654_13_gram26_run0 := by decide +kernel

private def box11654_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram26_run0.bind (run row11654Orientation.signs 8 0x92b680b6b28640314361829061b892b6))).map Grid.toRows)
private def box11654_13_gram26_run32 : Option (Grid 12) := box11654_13_gram26_run32Rows.map Grid.ofRows
private theorem box11654_13_gram26_run32_eq : (box11654_13_gram26_run0.bind (run row11654Orientation.signs 8 0x92b680b6b28640314361829061b892b6)) = box11654_13_gram26_run32 := by decide +kernel

private theorem box11654_13_gram26_run : box11654_13_gram25_left.bind (run row11654Orientation.signs 40 0x92b680b6b28640314361829061b892b690b6613260322130632032b0b286a1838290813090b860b892b690b680b6603232b0b2606130632060b880b6603232b0b26060b8609890b681b3603232b0b130) = box11654_13_gram26_run32 :=
  run_from_eq row11654Orientation.signs 32 8 0x92b680b6b28640314361829061b892b690b6613260322130632032b0b286a1838290813090b860b892b690b680b6603232b0b2606130632060b880b6603232b0b26060b8609890b681b3603232b0b130 box11654_13_gram26_run0_eq (box11654_13_gram26_run32_eq)

private def box11654_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram26_run32 0 0 3 11 (110505032153849) false).map Grid.toRows)
private def box11654_13_gram26_left : Option (Grid 12) := box11654_13_gram26_leftRows.map Grid.ofRows
private theorem box11654_13_gram26_left_eq : splitChild? row11654Orientation.signs box11654_13_gram26_run32 0 0 3 11 (110505032153849) false = box11654_13_gram26_left := by decide +kernel

private def box11654_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram26_run32 0 0 3 11 (110505032153849) true).map Grid.toRows)
private def box11654_13_gram26_right : Option (Grid 12) := box11654_13_gram26_rightRows.map Grid.ofRows
private theorem box11654_13_gram26_right_eq : splitChild? row11654Orientation.signs box11654_13_gram26_run32 0 0 3 11 (110505032153849) true = box11654_13_gram26_right := by decide +kernel

private def box11654_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram26_left.bind (run row11654Orientation.signs 11 0xb28682b332b0b280b23032b882b6b28682b332b0b230))).map Grid.toRows)
private def box11654_13_gram27_run0 : Option (Grid 12) := box11654_13_gram27_run0Rows.map Grid.ofRows
private theorem box11654_13_gram27_run0_eq : (box11654_13_gram26_left.bind (run row11654Orientation.signs 11 0xb28682b332b0b280b23032b882b6b28682b332b0b230)) = box11654_13_gram27_run0 := by decide +kernel

private theorem box11654_13_gram27_run : box11654_13_gram26_left.bind (run row11654Orientation.signs 11 0xb28682b332b0b280b23032b882b6b28682b332b0b230) = box11654_13_gram27_run0 :=
  box11654_13_gram27_run0_eq

def box11654_13_gram27 : Tree 12 := .close 11 0xb28682b332b0b280b23032b882b6b28682b332b0b230
private theorem box11654_13_gram27_checked : box11654_13_gram27.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box11654_13_gram27_run (by decide +kernel)

private def box11654_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram26_right.bind (run row11654Orientation.signs 32 0x206464934263406360434362406293426042643243614031329093b692b690b642a5a2546493a293a483b2639263426340639043603243613290613084b964b9a9b8a3b893b861b890b860b8a3b763b792b690b680b6b286a49595a4b463b2636032ba7132b08290b430b1308130))).map Grid.toRows)
private def box11654_13_gram28_run0 : Option (Grid 12) := box11654_13_gram28_run0Rows.map Grid.ofRows
private theorem box11654_13_gram28_run0_eq : (box11654_13_gram26_right.bind (run row11654Orientation.signs 32 0x206464934263406360434362406293426042643243614031329093b692b690b642a5a2546493a293a483b2639263426340639043603243613290613084b964b9a9b8a3b893b861b890b860b8a3b763b792b690b680b6b286a49595a4b463b2636032ba7132b08290b430b1308130)) = box11654_13_gram28_run0 := by decide +kernel

private def box11654_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram28_run0.bind (run row11654Orientation.signs 23 0x206464934263406360434362406293426042643243614031329093b692b690b642a5a2546493a293a483b2639263))).map Grid.toRows)
private def box11654_13_gram28_run32 : Option (Grid 12) := box11654_13_gram28_run32Rows.map Grid.ofRows
private theorem box11654_13_gram28_run32_eq : (box11654_13_gram28_run0.bind (run row11654Orientation.signs 23 0x206464934263406360434362406293426042643243614031329093b692b690b642a5a2546493a293a483b2639263)) = box11654_13_gram28_run32 := by decide +kernel

private theorem box11654_13_gram28_run : box11654_13_gram26_right.bind (run row11654Orientation.signs 55 0x206464934263406360434362406293426042643243614031329093b692b690b642a5a2546493a293a483b2639263426340639043603243613290613084b964b9a9b8a3b893b861b890b860b8a3b763b792b690b680b6b286a49595a4b463b2636032ba7132b08290b430b1308130) = box11654_13_gram28_run32 :=
  run_from_eq row11654Orientation.signs 32 23 0x206464934263406360434362406293426042643243614031329093b692b690b642a5a2546493a293a483b2639263426340639043603243613290613084b964b9a9b8a3b893b861b890b860b8a3b763b792b690b680b6b286a49595a4b463b2636032ba7132b08290b430b1308130 box11654_13_gram28_run0_eq (box11654_13_gram28_run32_eq)

def box11654_13_gram28 : Tree 12 := .close 55 0x206464934263406360434362406293426042643243614031329093b692b690b642a5a2546493a293a483b2639263426340639043603243613290613084b964b9a9b8a3b893b861b890b860b8a3b763b792b690b680b6b286a49595a4b463b2636032ba7132b08290b430b1308130
private theorem box11654_13_gram28_checked : box11654_13_gram28.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box11654_13_gram28_run (by decide +kernel)

def box11654_13_gram26 : Tree 12 := .split 40 0x92b680b6b28640314361829061b892b690b6613260322130632032b0b286a1838290813090b860b892b690b680b6603232b0b2606130632060b880b6603232b0b26060b8609890b681b3603232b0b130 3 11 (110505032153849) box11654_13_gram27 box11654_13_gram28
private theorem box11654_13_gram26_checked : box11654_13_gram26.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box11654_13_gram26_run box11654_13_gram26_left_eq box11654_13_gram26_right_eq box11654_13_gram27_checked box11654_13_gram28_checked

private theorem box11654_13_gram29_run : box11654_13_gram25_right.bind (run row11654Orientation.signs 0 0x0) = box11654_13_gram25_right :=
  run_from_zero row11654Orientation.signs 0 box11654_13_gram25_right

private def box11654_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram25_right 0 0 3 11 (110505032153849) false).map Grid.toRows)
private def box11654_13_gram29_left : Option (Grid 12) := box11654_13_gram29_leftRows.map Grid.ofRows
private theorem box11654_13_gram29_left_eq : splitChild? row11654Orientation.signs box11654_13_gram25_right 0 0 3 11 (110505032153849) false = box11654_13_gram29_left := by decide +kernel

private def box11654_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_13_gram25_right 0 0 3 11 (110505032153849) true).map Grid.toRows)
private def box11654_13_gram29_right : Option (Grid 12) := box11654_13_gram29_rightRows.map Grid.ofRows
private theorem box11654_13_gram29_right_eq : splitChild? row11654Orientation.signs box11654_13_gram25_right 0 0 3 11 (110505032153849) true = box11654_13_gram29_right := by decide +kernel

private def box11654_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram29_left.bind (run row11654Orientation.signs 4 0xb06363b8603232b0))).map Grid.toRows)
private def box11654_13_gram30_run0 : Option (Grid 12) := box11654_13_gram30_run0Rows.map Grid.ofRows
private theorem box11654_13_gram30_run0_eq : (box11654_13_gram29_left.bind (run row11654Orientation.signs 4 0xb06363b8603232b0)) = box11654_13_gram30_run0 := by decide +kernel

private theorem box11654_13_gram30_run : box11654_13_gram29_left.bind (run row11654Orientation.signs 4 0xb06363b8603232b0) = box11654_13_gram30_run0 :=
  box11654_13_gram30_run0_eq

def box11654_13_gram30 : Tree 12 := .close 4 0xb06363b8603232b0
private theorem box11654_13_gram30_checked : box11654_13_gram30.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box11654_13_gram30_run (by decide +kernel)

private def box11654_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram29_right.bind (run row11654Orientation.signs 21 0x312021b882b632b68172873272b132b0b280b230b130213082b672b676b3b263b063603232b0b23063b7))).map Grid.toRows)
private def box11654_13_gram31_run0 : Option (Grid 12) := box11654_13_gram31_run0Rows.map Grid.ofRows
private theorem box11654_13_gram31_run0_eq : (box11654_13_gram29_right.bind (run row11654Orientation.signs 21 0x312021b882b632b68172873272b132b0b280b230b130213082b672b676b3b263b063603232b0b23063b7)) = box11654_13_gram31_run0 := by decide +kernel

private theorem box11654_13_gram31_run : box11654_13_gram29_right.bind (run row11654Orientation.signs 21 0x312021b882b632b68172873272b132b0b280b230b130213082b672b676b3b263b063603232b0b23063b7) = box11654_13_gram31_run0 :=
  box11654_13_gram31_run0_eq

def box11654_13_gram31 : Tree 12 := .close 21 0x312021b882b632b68172873272b132b0b280b230b130213082b672b676b3b263b063603232b0b23063b7
private theorem box11654_13_gram31_checked : box11654_13_gram31.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box11654_13_gram31_run (by decide +kernel)

def box11654_13_gram29 : Tree 12 := .split 0 0x0 3 11 (110505032153849) box11654_13_gram30 box11654_13_gram31
private theorem box11654_13_gram29_checked : box11654_13_gram29.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box11654_13_gram29_run box11654_13_gram29_left_eq box11654_13_gram29_right_eq box11654_13_gram30_checked box11654_13_gram31_checked

def box11654_13_gram25 : Tree 12 := .split 2 0xba73b230 0 11 (176976550306753) box11654_13_gram26 box11654_13_gram29
private theorem box11654_13_gram25_checked : box11654_13_gram25.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box11654_13_gram25_run box11654_13_gram25_left_eq box11654_13_gram25_right_eq box11654_13_gram26_checked box11654_13_gram29_checked

private def box11654_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_13_gram24_right.bind (run row11654Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box11654_13_gram32_run0 : Option (Grid 12) := box11654_13_gram32_run0Rows.map Grid.ofRows
private theorem box11654_13_gram32_run0_eq : (box11654_13_gram24_right.bind (run row11654Orientation.signs 1 0x63b7)) = box11654_13_gram32_run0 := by decide +kernel

private theorem box11654_13_gram32_run : box11654_13_gram24_right.bind (run row11654Orientation.signs 1 0x63b7) = box11654_13_gram32_run0 :=
  box11654_13_gram32_run0_eq

def box11654_13_gram32 : Tree 12 := .close 1 0x63b7
private theorem box11654_13_gram32_checked : box11654_13_gram32.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box11654_13_gram32_run (by decide +kernel)

def box11654_13_gram24 : Tree 12 := .split 1 0x90b8 3 11 (126793497402254) box11654_13_gram25 box11654_13_gram32
private theorem box11654_13_gram24_checked : box11654_13_gram24.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box11654_13_gram24_run box11654_13_gram24_left_eq box11654_13_gram24_right_eq box11654_13_gram25_checked box11654_13_gram32_checked

def box11654_13_gram16 : Tree 12 := .split 5 0x82b682b9a3b893b8b263 0 11 (144993114777933) box11654_13_gram17 box11654_13_gram24
private theorem box11654_13_gram16_checked : box11654_13_gram16.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box11654_13_gram16_run box11654_13_gram16_left_eq box11654_13_gram16_right_eq box11654_13_gram17_checked box11654_13_gram24_checked

def box11654_13_gram6 : Tree 12 := .split 0 0x0 3 11 (94216566905445) box11654_13_gram7 box11654_13_gram16
private theorem box11654_13_gram6_checked : box11654_13_gram6.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box11654_13_gram6_run box11654_13_gram6_left_eq box11654_13_gram6_right_eq box11654_13_gram7_checked box11654_13_gram16_checked

def box11654_13_gram0 : Tree 12 := .split 3 0xb08360323260 0 11 (81026243720294) box11654_13_gram1 box11654_13_gram6
private theorem box11654_13_gram0_checked : box11654_13_gram0.checkToFrom row11654Orientation.signs (fun _ => false) box11654_13_start = true :=
  Tree.checkToFrom_split_eq box11654_13_gram0_run box11654_13_gram0_left_eq box11654_13_gram0_right_eq box11654_13_gram1_checked box11654_13_gram6_checked

def box11654_13 : CoherenceTree 12 := .box box11654_13_gram0

theorem box11654_13_checked : box11654_13.withAngles row11654Pattern row11654Orientation.signs row11654Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11654Pattern) (s := row11654Orientation.signs) (cuts := row11654Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11654_13_gram0)
    box11654_13_start_eq box11654_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
