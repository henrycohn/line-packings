module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11654 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11654_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11654Pattern row11654Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box11654_14_start : Option (Grid 12) := box11654_14_startRows.map Grid.ofRows
private theorem box11654_14_start_eq : (some (angleStart row11654Pattern row11654Cuts (208959985835573, 209329421742506))) = box11654_14_start := by decide +kernel

private def box11654_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_start.bind (run row11654Orientation.signs 5 0x90836032326093b8b083))).map Grid.toRows)
private def box11654_14_gram0_run0 : Option (Grid 12) := box11654_14_gram0_run0Rows.map Grid.ofRows
private theorem box11654_14_gram0_run0_eq : (box11654_14_start.bind (run row11654Orientation.signs 5 0x90836032326093b8b083)) = box11654_14_gram0_run0 := by decide +kernel

private theorem box11654_14_gram0_run : box11654_14_start.bind (run row11654Orientation.signs 5 0x90836032326093b8b083) = box11654_14_gram0_run0 :=
  box11654_14_gram0_run0_eq

private def box11654_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram0_run0 0 0 0 11 (82767783511165) false).map Grid.toRows)
private def box11654_14_gram0_left : Option (Grid 12) := box11654_14_gram0_leftRows.map Grid.ofRows
private theorem box11654_14_gram0_left_eq : splitChild? row11654Orientation.signs box11654_14_gram0_run0 0 0 0 11 (82767783511165) false = box11654_14_gram0_left := by decide +kernel

private def box11654_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram0_run0 0 0 0 11 (82767783511165) true).map Grid.toRows)
private def box11654_14_gram0_right : Option (Grid 12) := box11654_14_gram0_rightRows.map Grid.ofRows
private theorem box11654_14_gram0_right_eq : splitChild? row11654Orientation.signs box11654_14_gram0_run0 0 0 0 11 (82767783511165) true = box11654_14_gram0_right := by decide +kernel

private theorem box11654_14_gram1_run : box11654_14_gram0_left.bind (run row11654Orientation.signs 0 0x0) = box11654_14_gram0_left :=
  run_from_zero row11654Orientation.signs 0 box11654_14_gram0_left

private def box11654_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram0_left 0 0 0 11 (19486964395494) false).map Grid.toRows)
private def box11654_14_gram1_left : Option (Grid 12) := box11654_14_gram1_leftRows.map Grid.ofRows
private theorem box11654_14_gram1_left_eq : splitChild? row11654Orientation.signs box11654_14_gram0_left 0 0 0 11 (19486964395494) false = box11654_14_gram1_left := by decide +kernel

private def box11654_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram0_left 0 0 0 11 (19486964395494) true).map Grid.toRows)
private def box11654_14_gram1_right : Option (Grid 12) := box11654_14_gram1_rightRows.map Grid.ofRows
private theorem box11654_14_gram1_right_eq : splitChild? row11654Orientation.signs box11654_14_gram0_left 0 0 0 11 (19486964395494) true = box11654_14_gram1_right := by decide +kernel

private def box11654_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram1_left.bind (run row11654Orientation.signs 13 0x90319130918381639380613063b890b860b890b680b360b3b380))).map Grid.toRows)
private def box11654_14_gram2_run0 : Option (Grid 12) := box11654_14_gram2_run0Rows.map Grid.ofRows
private theorem box11654_14_gram2_run0_eq : (box11654_14_gram1_left.bind (run row11654Orientation.signs 13 0x90319130918381639380613063b890b860b890b680b360b3b380)) = box11654_14_gram2_run0 := by decide +kernel

private theorem box11654_14_gram2_run : box11654_14_gram1_left.bind (run row11654Orientation.signs 13 0x90319130918381639380613063b890b860b890b680b360b3b380) = box11654_14_gram2_run0 :=
  box11654_14_gram2_run0_eq

def box11654_14_gram2 : Tree 12 := .close 13 0x90319130918381639380613063b890b860b890b680b360b3b380
private theorem box11654_14_gram2_checked : box11654_14_gram2.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box11654_14_gram2_run (by decide +kernel)

private def box11654_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram1_right.bind (run row11654Orientation.signs 3 0x90b890b6b380))).map Grid.toRows)
private def box11654_14_gram3_run0 : Option (Grid 12) := box11654_14_gram3_run0Rows.map Grid.ofRows
private theorem box11654_14_gram3_run0_eq : (box11654_14_gram1_right.bind (run row11654Orientation.signs 3 0x90b890b6b380)) = box11654_14_gram3_run0 := by decide +kernel

private theorem box11654_14_gram3_run : box11654_14_gram1_right.bind (run row11654Orientation.signs 3 0x90b890b6b380) = box11654_14_gram3_run0 :=
  box11654_14_gram3_run0_eq

private def box11654_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram3_run0 0 0 3 11 (78795890291842) false).map Grid.toRows)
private def box11654_14_gram3_left : Option (Grid 12) := box11654_14_gram3_leftRows.map Grid.ofRows
private theorem box11654_14_gram3_left_eq : splitChild? row11654Orientation.signs box11654_14_gram3_run0 0 0 3 11 (78795890291842) false = box11654_14_gram3_left := by decide +kernel

private def box11654_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram3_run0 0 0 3 11 (78795890291842) true).map Grid.toRows)
private def box11654_14_gram3_right : Option (Grid 12) := box11654_14_gram3_rightRows.map Grid.ofRows
private theorem box11654_14_gram3_right_eq : splitChild? row11654Orientation.signs box11654_14_gram3_run0 0 0 3 11 (78795890291842) true = box11654_14_gram3_right := by decide +kernel

private def box11654_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram3_left.bind (run row11654Orientation.signs 15 0x4091904140319130931040b9b46343919031913063989173903193b893b6))).map Grid.toRows)
private def box11654_14_gram4_run0 : Option (Grid 12) := box11654_14_gram4_run0Rows.map Grid.ofRows
private theorem box11654_14_gram4_run0_eq : (box11654_14_gram3_left.bind (run row11654Orientation.signs 15 0x4091904140319130931040b9b46343919031913063989173903193b893b6)) = box11654_14_gram4_run0 := by decide +kernel

private theorem box11654_14_gram4_run : box11654_14_gram3_left.bind (run row11654Orientation.signs 15 0x4091904140319130931040b9b46343919031913063989173903193b893b6) = box11654_14_gram4_run0 :=
  box11654_14_gram4_run0_eq

def box11654_14_gram4 : Tree 12 := .close 15 0x4091904140319130931040b9b46343919031913063989173903193b893b6
private theorem box11654_14_gram4_checked : box11654_14_gram4.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box11654_14_gram4_run (by decide +kernel)

private def box11654_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram3_right.bind (run row11654Orientation.signs 11 0x931090b880b39031b3809380913093b890b880b3b083))).map Grid.toRows)
private def box11654_14_gram5_run0 : Option (Grid 12) := box11654_14_gram5_run0Rows.map Grid.ofRows
private theorem box11654_14_gram5_run0_eq : (box11654_14_gram3_right.bind (run row11654Orientation.signs 11 0x931090b880b39031b3809380913093b890b880b3b083)) = box11654_14_gram5_run0 := by decide +kernel

private theorem box11654_14_gram5_run : box11654_14_gram3_right.bind (run row11654Orientation.signs 11 0x931090b880b39031b3809380913093b890b880b3b083) = box11654_14_gram5_run0 :=
  box11654_14_gram5_run0_eq

def box11654_14_gram5 : Tree 12 := .close 11 0x931090b880b39031b3809380913093b890b880b3b083
private theorem box11654_14_gram5_checked : box11654_14_gram5.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box11654_14_gram5_run (by decide +kernel)

def box11654_14_gram3 : Tree 12 := .split 3 0x90b890b6b380 3 11 (78795890291842) box11654_14_gram4 box11654_14_gram5
private theorem box11654_14_gram3_checked : box11654_14_gram3.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box11654_14_gram3_run box11654_14_gram3_left_eq box11654_14_gram3_right_eq box11654_14_gram4_checked box11654_14_gram5_checked

def box11654_14_gram1 : Tree 12 := .split 0 0x0 0 11 (19486964395494) box11654_14_gram2 box11654_14_gram3
private theorem box11654_14_gram1_checked : box11654_14_gram1.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box11654_14_gram1_run box11654_14_gram1_left_eq box11654_14_gram1_right_eq box11654_14_gram2_checked box11654_14_gram3_checked

private theorem box11654_14_gram6_run : box11654_14_gram0_right.bind (run row11654Orientation.signs 0 0x0) = box11654_14_gram0_right :=
  run_from_zero row11654Orientation.signs 0 box11654_14_gram0_right

private def box11654_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram0_right 0 0 3 11 (94065559810084) false).map Grid.toRows)
private def box11654_14_gram6_left : Option (Grid 12) := box11654_14_gram6_leftRows.map Grid.ofRows
private theorem box11654_14_gram6_left_eq : splitChild? row11654Orientation.signs box11654_14_gram0_right 0 0 3 11 (94065559810084) false = box11654_14_gram6_left := by decide +kernel

private def box11654_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram0_right 0 0 3 11 (94065559810084) true).map Grid.toRows)
private def box11654_14_gram6_right : Option (Grid 12) := box11654_14_gram6_rightRows.map Grid.ofRows
private theorem box11654_14_gram6_right_eq : splitChild? row11654Orientation.signs box11654_14_gram0_right 0 0 3 11 (94065559810084) true = box11654_14_gram6_right := by decide +kernel

private def box11654_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram6_left.bind (run row11654Orientation.signs 2 0x93b663b8))).map Grid.toRows)
private def box11654_14_gram7_run0 : Option (Grid 12) := box11654_14_gram7_run0Rows.map Grid.ofRows
private theorem box11654_14_gram7_run0_eq : (box11654_14_gram6_left.bind (run row11654Orientation.signs 2 0x93b663b8)) = box11654_14_gram7_run0 := by decide +kernel

private theorem box11654_14_gram7_run : box11654_14_gram6_left.bind (run row11654Orientation.signs 2 0x93b663b8) = box11654_14_gram7_run0 :=
  box11654_14_gram7_run0_eq

private def box11654_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram7_run0 0 0 0 11 (146048602626835) false).map Grid.toRows)
private def box11654_14_gram7_left : Option (Grid 12) := box11654_14_gram7_leftRows.map Grid.ofRows
private theorem box11654_14_gram7_left_eq : splitChild? row11654Orientation.signs box11654_14_gram7_run0 0 0 0 11 (146048602626835) false = box11654_14_gram7_left := by decide +kernel

private def box11654_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram7_run0 0 0 0 11 (146048602626835) true).map Grid.toRows)
private def box11654_14_gram7_right : Option (Grid 12) := box11654_14_gram7_rightRows.map Grid.ofRows
private theorem box11654_14_gram7_right_eq : splitChild? row11654Orientation.signs box11654_14_gram7_run0 0 0 0 11 (146048602626835) true = box11654_14_gram7_right := by decide +kernel

private def box11654_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram7_left.bind (run row11654Orientation.signs 5 0x6032326090b860b890b6))).map Grid.toRows)
private def box11654_14_gram8_run0 : Option (Grid 12) := box11654_14_gram8_run0Rows.map Grid.ofRows
private theorem box11654_14_gram8_run0_eq : (box11654_14_gram7_left.bind (run row11654Orientation.signs 5 0x6032326090b860b890b6)) = box11654_14_gram8_run0 := by decide +kernel

private theorem box11654_14_gram8_run : box11654_14_gram7_left.bind (run row11654Orientation.signs 5 0x6032326090b860b890b6) = box11654_14_gram8_run0 :=
  box11654_14_gram8_run0_eq

private def box11654_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram8_run0 0 0 3 11 (61421961034397) false).map Grid.toRows)
private def box11654_14_gram8_left : Option (Grid 12) := box11654_14_gram8_leftRows.map Grid.ofRows
private theorem box11654_14_gram8_left_eq : splitChild? row11654Orientation.signs box11654_14_gram8_run0 0 0 3 11 (61421961034397) false = box11654_14_gram8_left := by decide +kernel

private def box11654_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram8_run0 0 0 3 11 (61421961034397) true).map Grid.toRows)
private def box11654_14_gram8_right : Option (Grid 12) := box11654_14_gram8_rightRows.map Grid.ofRows
private theorem box11654_14_gram8_right_eq : splitChild? row11654Orientation.signs box11654_14_gram8_run0 0 0 3 11 (61421961034397) true = box11654_14_gram8_right := by decide +kernel

private def box11654_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram8_left.bind (run row11654Orientation.signs 32 0xb96292312130321021b892b682b6b194816484b36193b483b2639163436132b06130213084b960b8619880b3b4638463b2638163b06391326032436132b0613021306398619881939173b2636032326093b863b881b3b230b130))).map Grid.toRows)
private def box11654_14_gram9_run0 : Option (Grid 12) := box11654_14_gram9_run0Rows.map Grid.ofRows
private theorem box11654_14_gram9_run0_eq : (box11654_14_gram8_left.bind (run row11654Orientation.signs 32 0xb96292312130321021b892b682b6b194816484b36193b483b2639163436132b06130213084b960b8619880b3b4638463b2638163b06391326032436132b0613021306398619881939173b2636032326093b863b881b3b230b130)) = box11654_14_gram9_run0 := by decide +kernel

private def box11654_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram9_run0.bind (run row11654Orientation.signs 13 0xb96292312130321021b892b682b6b194816484b36193b483b263))).map Grid.toRows)
private def box11654_14_gram9_run32 : Option (Grid 12) := box11654_14_gram9_run32Rows.map Grid.ofRows
private theorem box11654_14_gram9_run32_eq : (box11654_14_gram9_run0.bind (run row11654Orientation.signs 13 0xb96292312130321021b892b682b6b194816484b36193b483b263)) = box11654_14_gram9_run32 := by decide +kernel

private theorem box11654_14_gram9_run : box11654_14_gram8_left.bind (run row11654Orientation.signs 45 0xb96292312130321021b892b682b6b194816484b36193b483b2639163436132b06130213084b960b8619880b3b4638463b2638163b06391326032436132b0613021306398619881939173b2636032326093b863b881b3b230b130) = box11654_14_gram9_run32 :=
  run_from_eq row11654Orientation.signs 32 13 0xb96292312130321021b892b682b6b194816484b36193b483b2639163436132b06130213084b960b8619880b3b4638463b2638163b06391326032436132b0613021306398619881939173b2636032326093b863b881b3b230b130 box11654_14_gram9_run0_eq (box11654_14_gram9_run32_eq)

def box11654_14_gram9 : Tree 12 := .close 45 0xb96292312130321021b892b682b6b194816484b36193b483b2639163436132b06130213084b960b8619880b3b4638463b2638163b06391326032436132b0613021306398619881939173b2636032326093b863b881b3b230b130
private theorem box11654_14_gram9_checked : box11654_14_gram9.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box11654_14_gram9_run (by decide +kernel)

private def box11654_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram8_right.bind (run row11654Orientation.signs 26 0x40636032b263403132b0b263436132b06198b2639163816332b061306198b26381636032329091306130639881939031913093b8))).map Grid.toRows)
private def box11654_14_gram10_run0 : Option (Grid 12) := box11654_14_gram10_run0Rows.map Grid.ofRows
private theorem box11654_14_gram10_run0_eq : (box11654_14_gram8_right.bind (run row11654Orientation.signs 26 0x40636032b263403132b0b263436132b06198b2639163816332b061306198b26381636032329091306130639881939031913093b8)) = box11654_14_gram10_run0 := by decide +kernel

private theorem box11654_14_gram10_run : box11654_14_gram8_right.bind (run row11654Orientation.signs 26 0x40636032b263403132b0b263436132b06198b2639163816332b061306198b26381636032329091306130639881939031913093b8) = box11654_14_gram10_run0 :=
  box11654_14_gram10_run0_eq

private def box11654_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram10_run0 0 0 0 11 (114408193069000) false).map Grid.toRows)
private def box11654_14_gram10_left : Option (Grid 12) := box11654_14_gram10_leftRows.map Grid.ofRows
private theorem box11654_14_gram10_left_eq : splitChild? row11654Orientation.signs box11654_14_gram10_run0 0 0 0 11 (114408193069000) false = box11654_14_gram10_left := by decide +kernel

private def box11654_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram10_run0 0 0 0 11 (114408193069000) true).map Grid.toRows)
private def box11654_14_gram10_right : Option (Grid 12) := box11654_14_gram10_rightRows.map Grid.ofRows
private theorem box11654_14_gram10_right_eq : splitChild? row11654Orientation.signs box11654_14_gram10_run0 0 0 0 11 (114408193069000) true = box11654_14_gram10_right := by decide +kernel

private def box11654_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram10_left.bind (run row11654Orientation.signs 21 0x93629231932132b02130321092b6b29692632163923132b0213061b991b8b19481b3b26332b0b430b130))).map Grid.toRows)
private def box11654_14_gram11_run0 : Option (Grid 12) := box11654_14_gram11_run0Rows.map Grid.ofRows
private theorem box11654_14_gram11_run0_eq : (box11654_14_gram10_left.bind (run row11654Orientation.signs 21 0x93629231932132b02130321092b6b29692632163923132b0213061b991b8b19481b3b26332b0b430b130)) = box11654_14_gram11_run0 := by decide +kernel

private theorem box11654_14_gram11_run : box11654_14_gram10_left.bind (run row11654Orientation.signs 21 0x93629231932132b02130321092b6b29692632163923132b0213061b991b8b19481b3b26332b0b430b130) = box11654_14_gram11_run0 :=
  box11654_14_gram11_run0_eq

def box11654_14_gram11 : Tree 12 := .close 21 0x93629231932132b02130321092b6b29692632163923132b0213061b991b8b19481b3b26332b0b430b130
private theorem box11654_14_gram11_checked : box11654_14_gram11.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box11654_14_gram11_run (by decide +kernel)

private def box11654_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram10_right.bind (run row11654Orientation.signs 9 0x82b6b2968296b2639231213082b632b0b230))).map Grid.toRows)
private def box11654_14_gram12_run0 : Option (Grid 12) := box11654_14_gram12_run0Rows.map Grid.ofRows
private theorem box11654_14_gram12_run0_eq : (box11654_14_gram10_right.bind (run row11654Orientation.signs 9 0x82b6b2968296b2639231213082b632b0b230)) = box11654_14_gram12_run0 := by decide +kernel

private theorem box11654_14_gram12_run : box11654_14_gram10_right.bind (run row11654Orientation.signs 9 0x82b6b2968296b2639231213082b632b0b230) = box11654_14_gram12_run0 :=
  box11654_14_gram12_run0_eq

def box11654_14_gram12 : Tree 12 := .close 9 0x82b6b2968296b2639231213082b632b0b230
private theorem box11654_14_gram12_checked : box11654_14_gram12.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box11654_14_gram12_run (by decide +kernel)

def box11654_14_gram10 : Tree 12 := .split 26 0x40636032b263403132b0b263436132b06198b2639163816332b061306198b26381636032329091306130639881939031913093b8 0 11 (114408193069000) box11654_14_gram11 box11654_14_gram12
private theorem box11654_14_gram10_checked : box11654_14_gram10.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box11654_14_gram10_run box11654_14_gram10_left_eq box11654_14_gram10_right_eq box11654_14_gram11_checked box11654_14_gram12_checked

def box11654_14_gram8 : Tree 12 := .split 5 0x6032326090b860b890b6 3 11 (61421961034397) box11654_14_gram9 box11654_14_gram10
private theorem box11654_14_gram8_checked : box11654_14_gram8.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box11654_14_gram8_run box11654_14_gram8_left_eq box11654_14_gram8_right_eq box11654_14_gram9_checked box11654_14_gram10_checked

private def box11654_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram7_right.bind (run row11654Orientation.signs 2 0x82b9b230))).map Grid.toRows)
private def box11654_14_gram13_run0 : Option (Grid 12) := box11654_14_gram13_run0Rows.map Grid.ofRows
private theorem box11654_14_gram13_run0_eq : (box11654_14_gram7_right.bind (run row11654Orientation.signs 2 0x82b9b230)) = box11654_14_gram13_run0 := by decide +kernel

private theorem box11654_14_gram13_run : box11654_14_gram7_right.bind (run row11654Orientation.signs 2 0x82b9b230) = box11654_14_gram13_run0 :=
  box11654_14_gram13_run0_eq

private def box11654_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram13_run0 0 0 3 11 (61421961034397) false).map Grid.toRows)
private def box11654_14_gram13_left : Option (Grid 12) := box11654_14_gram13_leftRows.map Grid.ofRows
private theorem box11654_14_gram13_left_eq : splitChild? row11654Orientation.signs box11654_14_gram13_run0 0 0 3 11 (61421961034397) false = box11654_14_gram13_left := by decide +kernel

private def box11654_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram13_run0 0 0 3 11 (61421961034397) true).map Grid.toRows)
private def box11654_14_gram13_right : Option (Grid 12) := box11654_14_gram13_rightRows.map Grid.ofRows
private theorem box11654_14_gram13_right_eq : splitChild? row11654Orientation.signs box11654_14_gram13_run0 0 0 3 11 (61421961034397) true = box11654_14_gram13_right := by decide +kernel

private def box11654_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram13_left.bind (run row11654Orientation.signs 4 0xb320329893b682b6))).map Grid.toRows)
private def box11654_14_gram14_run0 : Option (Grid 12) := box11654_14_gram14_run0Rows.map Grid.ofRows
private theorem box11654_14_gram14_run0_eq : (box11654_14_gram13_left.bind (run row11654Orientation.signs 4 0xb320329893b682b6)) = box11654_14_gram14_run0 := by decide +kernel

private theorem box11654_14_gram14_run : box11654_14_gram13_left.bind (run row11654Orientation.signs 4 0xb320329893b682b6) = box11654_14_gram14_run0 :=
  box11654_14_gram14_run0_eq

def box11654_14_gram14 : Tree 12 := .close 4 0xb320329893b682b6
private theorem box11654_14_gram14_checked : box11654_14_gram14.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box11654_14_gram14_run (by decide +kernel)

private def box11654_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram13_right.bind (run row11654Orientation.signs 7 0x6320329882b660b3b06393b863b8))).map Grid.toRows)
private def box11654_14_gram15_run0 : Option (Grid 12) := box11654_14_gram15_run0Rows.map Grid.ofRows
private theorem box11654_14_gram15_run0_eq : (box11654_14_gram13_right.bind (run row11654Orientation.signs 7 0x6320329882b660b3b06393b863b8)) = box11654_14_gram15_run0 := by decide +kernel

private theorem box11654_14_gram15_run : box11654_14_gram13_right.bind (run row11654Orientation.signs 7 0x6320329882b660b3b06393b863b8) = box11654_14_gram15_run0 :=
  box11654_14_gram15_run0_eq

def box11654_14_gram15 : Tree 12 := .close 7 0x6320329882b660b3b06393b863b8
private theorem box11654_14_gram15_checked : box11654_14_gram15.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box11654_14_gram15_run (by decide +kernel)

def box11654_14_gram13 : Tree 12 := .split 2 0x82b9b230 3 11 (61421961034397) box11654_14_gram14 box11654_14_gram15
private theorem box11654_14_gram13_checked : box11654_14_gram13.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box11654_14_gram13_run box11654_14_gram13_left_eq box11654_14_gram13_right_eq box11654_14_gram14_checked box11654_14_gram15_checked

def box11654_14_gram7 : Tree 12 := .split 2 0x93b663b8 0 11 (146048602626835) box11654_14_gram8 box11654_14_gram13
private theorem box11654_14_gram7_checked : box11654_14_gram7.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box11654_14_gram7_run box11654_14_gram7_left_eq box11654_14_gram7_right_eq box11654_14_gram8_checked box11654_14_gram13_checked

private def box11654_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram6_right.bind (run row11654Orientation.signs 6 0x82b682b9a3b893b863b7b263))).map Grid.toRows)
private def box11654_14_gram16_run0 : Option (Grid 12) := box11654_14_gram16_run0Rows.map Grid.ofRows
private theorem box11654_14_gram16_run0_eq : (box11654_14_gram6_right.bind (run row11654Orientation.signs 6 0x82b682b9a3b893b863b7b263)) = box11654_14_gram16_run0 := by decide +kernel

private theorem box11654_14_gram16_run : box11654_14_gram6_right.bind (run row11654Orientation.signs 6 0x82b682b9a3b893b863b7b263) = box11654_14_gram16_run0 :=
  box11654_14_gram16_run0_eq

private def box11654_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram16_run0 0 0 0 11 (146048602626835) false).map Grid.toRows)
private def box11654_14_gram16_left : Option (Grid 12) := box11654_14_gram16_leftRows.map Grid.ofRows
private theorem box11654_14_gram16_left_eq : splitChild? row11654Orientation.signs box11654_14_gram16_run0 0 0 0 11 (146048602626835) false = box11654_14_gram16_left := by decide +kernel

private def box11654_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram16_run0 0 0 0 11 (146048602626835) true).map Grid.toRows)
private def box11654_14_gram16_right : Option (Grid 12) := box11654_14_gram16_rightRows.map Grid.ofRows
private theorem box11654_14_gram16_right_eq : splitChild? row11654Orientation.signs box11654_14_gram16_run0 0 0 0 11 (146048602626835) true = box11654_14_gram16_right := by decide +kernel

private def box11654_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram16_left.bind (run row11654Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11654_14_gram17_run0 : Option (Grid 12) := box11654_14_gram17_run0Rows.map Grid.ofRows
private theorem box11654_14_gram17_run0_eq : (box11654_14_gram16_left.bind (run row11654Orientation.signs 1 0x90b6)) = box11654_14_gram17_run0 := by decide +kernel

private theorem box11654_14_gram17_run : box11654_14_gram16_left.bind (run row11654Orientation.signs 1 0x90b6) = box11654_14_gram17_run0 :=
  box11654_14_gram17_run0_eq

private def box11654_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram17_run0 0 0 3 11 (125915790894677) false).map Grid.toRows)
private def box11654_14_gram17_left : Option (Grid 12) := box11654_14_gram17_leftRows.map Grid.ofRows
private theorem box11654_14_gram17_left_eq : splitChild? row11654Orientation.signs box11654_14_gram17_run0 0 0 3 11 (125915790894677) false = box11654_14_gram17_left := by decide +kernel

private def box11654_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram17_run0 0 0 3 11 (125915790894677) true).map Grid.toRows)
private def box11654_14_gram17_right : Option (Grid 12) := box11654_14_gram17_rightRows.map Grid.ofRows
private theorem box11654_14_gram17_right_eq : splitChild? row11654Orientation.signs box11654_14_gram17_run0 0 0 3 11 (125915790894677) true = box11654_14_gram17_right := by decide +kernel

private def box11654_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram17_left.bind (run row11654Orientation.signs 3 0x913090b870b3))).map Grid.toRows)
private def box11654_14_gram18_run0 : Option (Grid 12) := box11654_14_gram18_run0Rows.map Grid.ofRows
private theorem box11654_14_gram18_run0_eq : (box11654_14_gram17_left.bind (run row11654Orientation.signs 3 0x913090b870b3)) = box11654_14_gram18_run0 := by decide +kernel

private theorem box11654_14_gram18_run : box11654_14_gram17_left.bind (run row11654Orientation.signs 3 0x913090b870b3) = box11654_14_gram18_run0 :=
  box11654_14_gram18_run0_eq

private def box11654_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram18_run0 0 0 0 11 (114408193069000) false).map Grid.toRows)
private def box11654_14_gram18_left : Option (Grid 12) := box11654_14_gram18_leftRows.map Grid.ofRows
private theorem box11654_14_gram18_left_eq : splitChild? row11654Orientation.signs box11654_14_gram18_run0 0 0 0 11 (114408193069000) false = box11654_14_gram18_left := by decide +kernel

private def box11654_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram18_run0 0 0 0 11 (114408193069000) true).map Grid.toRows)
private def box11654_14_gram18_right : Option (Grid 12) := box11654_14_gram18_rightRows.map Grid.ofRows
private theorem box11654_14_gram18_right_eq : splitChild? row11654Orientation.signs box11654_14_gram18_run0 0 0 0 11 (114408193069000) true = box11654_14_gram18_right := by decide +kernel

private def box11654_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram18_left.bind (run row11654Orientation.signs 20 0xb82080b9b098b2869041403182b04093436190319380b260913090b860b8619881b361b380b3b130))).map Grid.toRows)
private def box11654_14_gram19_run0 : Option (Grid 12) := box11654_14_gram19_run0Rows.map Grid.ofRows
private theorem box11654_14_gram19_run0_eq : (box11654_14_gram18_left.bind (run row11654Orientation.signs 20 0xb82080b9b098b2869041403182b04093436190319380b260913090b860b8619881b361b380b3b130)) = box11654_14_gram19_run0 := by decide +kernel

private theorem box11654_14_gram19_run : box11654_14_gram18_left.bind (run row11654Orientation.signs 20 0xb82080b9b098b2869041403182b04093436190319380b260913090b860b8619881b361b380b3b130) = box11654_14_gram19_run0 :=
  box11654_14_gram19_run0_eq

def box11654_14_gram19 : Tree 12 := .close 20 0xb82080b9b098b2869041403182b04093436190319380b260913090b860b8619881b361b380b3b130
private theorem box11654_14_gram19_checked : box11654_14_gram19.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box11654_14_gram19_run (by decide +kernel)

private def box11654_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram18_right.bind (run row11654Orientation.signs 32 0x40314361613232b06170b260213060b880b6409370636032436176b032b0b26061b890b860b8619890b680b67063603232b0b26091b860b881b3603232b0b130))).map Grid.toRows)
private def box11654_14_gram20_run0 : Option (Grid 12) := box11654_14_gram20_run0Rows.map Grid.ofRows
private theorem box11654_14_gram20_run0_eq : (box11654_14_gram18_right.bind (run row11654Orientation.signs 32 0x40314361613232b06170b260213060b880b6409370636032436176b032b0b26061b890b860b8619890b680b67063603232b0b26091b860b881b3603232b0b130)) = box11654_14_gram20_run0 := by decide +kernel

private theorem box11654_14_gram20_run : box11654_14_gram18_right.bind (run row11654Orientation.signs 32 0x40314361613232b06170b260213060b880b6409370636032436176b032b0b26061b890b860b8619890b680b67063603232b0b26091b860b881b3603232b0b130) = box11654_14_gram20_run0 :=
  box11654_14_gram20_run0_eq

private def box11654_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram20_run0 0 0 3 11 (109990675352380) false).map Grid.toRows)
private def box11654_14_gram20_left : Option (Grid 12) := box11654_14_gram20_leftRows.map Grid.ofRows
private theorem box11654_14_gram20_left_eq : splitChild? row11654Orientation.signs box11654_14_gram20_run0 0 0 3 11 (109990675352380) false = box11654_14_gram20_left := by decide +kernel

private def box11654_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram20_run0 0 0 3 11 (109990675352380) true).map Grid.toRows)
private def box11654_14_gram20_right : Option (Grid 12) := box11654_14_gram20_rightRows.map Grid.ofRows
private theorem box11654_14_gram20_right_eq : splitChild? row11654Orientation.signs box11654_14_gram20_run0 0 0 3 11 (109990675352380) true = box11654_14_gram20_right := by decide +kernel

private def box11654_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram20_left.bind (run row11654Orientation.signs 32 0x6432436132406130642042a56493a48342634063604360324361403132b0a290613084b9a387a08787b364936193a073b463b263926360324361903187b032b0b4309130613093b863b861b881b370b340939340b130))).map Grid.toRows)
private def box11654_14_gram21_run0 : Option (Grid 12) := box11654_14_gram21_run0Rows.map Grid.ofRows
private theorem box11654_14_gram21_run0_eq : (box11654_14_gram20_left.bind (run row11654Orientation.signs 32 0x6432436132406130642042a56493a48342634063604360324361403132b0a290613084b9a387a08787b364936193a073b463b263926360324361903187b032b0b4309130613093b863b861b881b370b340939340b130)) = box11654_14_gram21_run0 := by decide +kernel

private def box11654_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram21_run0.bind (run row11654Orientation.signs 11 0x6432436132406130642042a56493a483426340636043))).map Grid.toRows)
private def box11654_14_gram21_run32 : Option (Grid 12) := box11654_14_gram21_run32Rows.map Grid.ofRows
private theorem box11654_14_gram21_run32_eq : (box11654_14_gram21_run0.bind (run row11654Orientation.signs 11 0x6432436132406130642042a56493a483426340636043)) = box11654_14_gram21_run32 := by decide +kernel

private theorem box11654_14_gram21_run : box11654_14_gram20_left.bind (run row11654Orientation.signs 43 0x6432436132406130642042a56493a48342634063604360324361403132b0a290613084b9a387a08787b364936193a073b463b263926360324361903187b032b0b4309130613093b863b861b881b370b340939340b130) = box11654_14_gram21_run32 :=
  run_from_eq row11654Orientation.signs 32 11 0x6432436132406130642042a56493a48342634063604360324361403132b0a290613084b9a387a08787b364936193a073b463b263926360324361903187b032b0b4309130613093b863b861b881b370b340939340b130 box11654_14_gram21_run0_eq (box11654_14_gram21_run32_eq)

def box11654_14_gram21 : Tree 12 := .close 43 0x6432436132406130642042a56493a48342634063604360324361403132b0a290613084b9a387a08787b364936193a073b463b263926360324361903187b032b0b4309130613093b863b861b881b370b340939340b130
private theorem box11654_14_gram21_checked : box11654_14_gram21.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box11654_14_gram21_run (by decide +kernel)

private def box11654_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram20_right.bind (run row11654Orientation.signs 27 0x42a5a254a2934293a483926342634361843132b0b280b260934084b964b9a3b893b861b8a3b763b782b681b3b083b463b263b430b130))).map Grid.toRows)
private def box11654_14_gram22_run0 : Option (Grid 12) := box11654_14_gram22_run0Rows.map Grid.ofRows
private theorem box11654_14_gram22_run0_eq : (box11654_14_gram20_right.bind (run row11654Orientation.signs 27 0x42a5a254a2934293a483926342634361843132b0b280b260934084b964b9a3b893b861b8a3b763b782b681b3b083b463b263b430b130)) = box11654_14_gram22_run0 := by decide +kernel

private theorem box11654_14_gram22_run : box11654_14_gram20_right.bind (run row11654Orientation.signs 27 0x42a5a254a2934293a483926342634361843132b0b280b260934084b964b9a3b893b861b8a3b763b782b681b3b083b463b263b430b130) = box11654_14_gram22_run0 :=
  box11654_14_gram22_run0_eq

def box11654_14_gram22 : Tree 12 := .close 27 0x42a5a254a2934293a483926342634361843132b0b280b260934084b964b9a3b893b861b8a3b763b782b681b3b083b463b263b430b130
private theorem box11654_14_gram22_checked : box11654_14_gram22.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box11654_14_gram22_run (by decide +kernel)

def box11654_14_gram20 : Tree 12 := .split 32 0x40314361613232b06170b260213060b880b6409370636032436176b032b0b26061b890b860b8619890b680b67063603232b0b26091b860b881b3603232b0b130 3 11 (109990675352380) box11654_14_gram21 box11654_14_gram22
private theorem box11654_14_gram20_checked : box11654_14_gram20.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box11654_14_gram20_run box11654_14_gram20_left_eq box11654_14_gram20_right_eq box11654_14_gram21_checked box11654_14_gram22_checked

def box11654_14_gram18 : Tree 12 := .split 3 0x913090b870b3 0 11 (114408193069000) box11654_14_gram19 box11654_14_gram20
private theorem box11654_14_gram18_checked : box11654_14_gram18.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box11654_14_gram18_run box11654_14_gram18_left_eq box11654_14_gram18_right_eq box11654_14_gram19_checked box11654_14_gram20_checked

private def box11654_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram17_right.bind (run row11654Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11654_14_gram23_run0 : Option (Grid 12) := box11654_14_gram23_run0Rows.map Grid.ofRows
private theorem box11654_14_gram23_run0_eq : (box11654_14_gram17_right.bind (run row11654Orientation.signs 1 0xb083)) = box11654_14_gram23_run0 := by decide +kernel

private theorem box11654_14_gram23_run : box11654_14_gram17_right.bind (run row11654Orientation.signs 1 0xb083) = box11654_14_gram23_run0 :=
  box11654_14_gram23_run0_eq

def box11654_14_gram23 : Tree 12 := .close 1 0xb083
private theorem box11654_14_gram23_checked : box11654_14_gram23.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box11654_14_gram23_run (by decide +kernel)

def box11654_14_gram17 : Tree 12 := .split 1 0x90b6 3 11 (125915790894677) box11654_14_gram18 box11654_14_gram23
private theorem box11654_14_gram17_checked : box11654_14_gram17.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box11654_14_gram17_run box11654_14_gram17_left_eq box11654_14_gram17_right_eq box11654_14_gram18_checked box11654_14_gram23_checked

private def box11654_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram16_right.bind (run row11654Orientation.signs 1 0x90b8))).map Grid.toRows)
private def box11654_14_gram24_run0 : Option (Grid 12) := box11654_14_gram24_run0Rows.map Grid.ofRows
private theorem box11654_14_gram24_run0_eq : (box11654_14_gram16_right.bind (run row11654Orientation.signs 1 0x90b8)) = box11654_14_gram24_run0 := by decide +kernel

private theorem box11654_14_gram24_run : box11654_14_gram16_right.bind (run row11654Orientation.signs 1 0x90b8) = box11654_14_gram24_run0 :=
  box11654_14_gram24_run0_eq

private def box11654_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram24_run0 0 0 3 11 (125915790894677) false).map Grid.toRows)
private def box11654_14_gram24_left : Option (Grid 12) := box11654_14_gram24_leftRows.map Grid.ofRows
private theorem box11654_14_gram24_left_eq : splitChild? row11654Orientation.signs box11654_14_gram24_run0 0 0 3 11 (125915790894677) false = box11654_14_gram24_left := by decide +kernel

private def box11654_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram24_run0 0 0 3 11 (125915790894677) true).map Grid.toRows)
private def box11654_14_gram24_right : Option (Grid 12) := box11654_14_gram24_rightRows.map Grid.ofRows
private theorem box11654_14_gram24_right_eq : splitChild? row11654Orientation.signs box11654_14_gram24_run0 0 0 3 11 (125915790894677) true = box11654_14_gram24_right := by decide +kernel

private theorem box11654_14_gram25_run : box11654_14_gram24_left.bind (run row11654Orientation.signs 0 0x0) = box11654_14_gram24_left :=
  run_from_zero row11654Orientation.signs 0 box11654_14_gram24_left

private def box11654_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram24_left 0 0 0 11 (177689012184670) false).map Grid.toRows)
private def box11654_14_gram25_left : Option (Grid 12) := box11654_14_gram25_leftRows.map Grid.ofRows
private theorem box11654_14_gram25_left_eq : splitChild? row11654Orientation.signs box11654_14_gram24_left 0 0 0 11 (177689012184670) false = box11654_14_gram25_left := by decide +kernel

private def box11654_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram24_left 0 0 0 11 (177689012184670) true).map Grid.toRows)
private def box11654_14_gram25_right : Option (Grid 12) := box11654_14_gram25_rightRows.map Grid.ofRows
private theorem box11654_14_gram25_right_eq : splitChild? row11654Orientation.signs box11654_14_gram24_left 0 0 0 11 (177689012184670) true = box11654_14_gram25_right := by decide +kernel

private def box11654_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram25_left.bind (run row11654Orientation.signs 31 0x403143616132216332b0b26061302130632061b860b8619880b6603232b0b2609130813090b860b880b6603232b0b26060b8609890b681b3603232b0b130))).map Grid.toRows)
private def box11654_14_gram26_run0 : Option (Grid 12) := box11654_14_gram26_run0Rows.map Grid.ofRows
private theorem box11654_14_gram26_run0_eq : (box11654_14_gram25_left.bind (run row11654Orientation.signs 31 0x403143616132216332b0b26061302130632061b860b8619880b6603232b0b2609130813090b860b880b6603232b0b26060b8609890b681b3603232b0b130)) = box11654_14_gram26_run0 := by decide +kernel

private theorem box11654_14_gram26_run : box11654_14_gram25_left.bind (run row11654Orientation.signs 31 0x403143616132216332b0b26061302130632061b860b8619880b6603232b0b2609130813090b860b880b6603232b0b26060b8609890b681b3603232b0b130) = box11654_14_gram26_run0 :=
  box11654_14_gram26_run0_eq

private def box11654_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram26_run0 0 0 3 11 (109990675352380) false).map Grid.toRows)
private def box11654_14_gram26_left : Option (Grid 12) := box11654_14_gram26_leftRows.map Grid.ofRows
private theorem box11654_14_gram26_left_eq : splitChild? row11654Orientation.signs box11654_14_gram26_run0 0 0 3 11 (109990675352380) false = box11654_14_gram26_left := by decide +kernel

private def box11654_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram26_run0 0 0 3 11 (109990675352380) true).map Grid.toRows)
private def box11654_14_gram26_right : Option (Grid 12) := box11654_14_gram26_rightRows.map Grid.ofRows
private theorem box11654_14_gram26_right_eq : splitChild? row11654Orientation.signs box11654_14_gram26_run0 0 0 3 11 (109990675352380) true = box11654_14_gram26_right := by decide +kernel

private def box11654_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram26_left.bind (run row11654Orientation.signs 7 0x632032b882b6b26332b0b23063b8))).map Grid.toRows)
private def box11654_14_gram27_run0 : Option (Grid 12) := box11654_14_gram27_run0Rows.map Grid.ofRows
private theorem box11654_14_gram27_run0_eq : (box11654_14_gram26_left.bind (run row11654Orientation.signs 7 0x632032b882b6b26332b0b23063b8)) = box11654_14_gram27_run0 := by decide +kernel

private theorem box11654_14_gram27_run : box11654_14_gram26_left.bind (run row11654Orientation.signs 7 0x632032b882b6b26332b0b23063b8) = box11654_14_gram27_run0 :=
  box11654_14_gram27_run0_eq

def box11654_14_gram27 : Tree 12 := .close 7 0x632032b882b6b26332b0b23063b8
private theorem box11654_14_gram27_checked : box11654_14_gram27.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box11654_14_gram27_run (by decide +kernel)

private def box11654_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram26_right.bind (run row11654Orientation.signs 32 0x6432324042a5a254649342634063603243614031a490a29032906130a9b8a0b892b690b680b69386a49595a46493ba73a073b263904360324361329064b9a3b893b861b8a3b763b792b690b681b370b3b463b430b130))).map Grid.toRows)
private def box11654_14_gram28_run0 : Option (Grid 12) := box11654_14_gram28_run0Rows.map Grid.ofRows
private theorem box11654_14_gram28_run0_eq : (box11654_14_gram26_right.bind (run row11654Orientation.signs 32 0x6432324042a5a254649342634063603243614031a490a29032906130a9b8a0b892b690b680b69386a49595a46493ba73a073b263904360324361329064b9a3b893b861b8a3b763b792b690b681b370b3b463b430b130)) = box11654_14_gram28_run0 := by decide +kernel

private def box11654_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram28_run0.bind (run row11654Orientation.signs 11 0x6432324042a5a254649342634063603243614031a490))).map Grid.toRows)
private def box11654_14_gram28_run32 : Option (Grid 12) := box11654_14_gram28_run32Rows.map Grid.ofRows
private theorem box11654_14_gram28_run32_eq : (box11654_14_gram28_run0.bind (run row11654Orientation.signs 11 0x6432324042a5a254649342634063603243614031a490)) = box11654_14_gram28_run32 := by decide +kernel

private theorem box11654_14_gram28_run : box11654_14_gram26_right.bind (run row11654Orientation.signs 43 0x6432324042a5a254649342634063603243614031a490a29032906130a9b8a0b892b690b680b69386a49595a46493ba73a073b263904360324361329064b9a3b893b861b8a3b763b792b690b681b370b3b463b430b130) = box11654_14_gram28_run32 :=
  run_from_eq row11654Orientation.signs 32 11 0x6432324042a5a254649342634063603243614031a490a29032906130a9b8a0b892b690b680b69386a49595a46493ba73a073b263904360324361329064b9a3b893b861b8a3b763b792b690b681b370b3b463b430b130 box11654_14_gram28_run0_eq (box11654_14_gram28_run32_eq)

def box11654_14_gram28 : Tree 12 := .close 43 0x6432324042a5a254649342634063603243614031a490a29032906130a9b8a0b892b690b680b69386a49595a46493ba73a073b263904360324361329064b9a3b893b861b8a3b763b792b690b681b370b3b463b430b130
private theorem box11654_14_gram28_checked : box11654_14_gram28.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box11654_14_gram28_run (by decide +kernel)

def box11654_14_gram26 : Tree 12 := .split 31 0x403143616132216332b0b26061302130632061b860b8619880b6603232b0b2609130813090b860b880b6603232b0b26060b8609890b681b3603232b0b130 3 11 (109990675352380) box11654_14_gram27 box11654_14_gram28
private theorem box11654_14_gram26_checked : box11654_14_gram26.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box11654_14_gram26_run box11654_14_gram26_left_eq box11654_14_gram26_right_eq box11654_14_gram27_checked box11654_14_gram28_checked

private theorem box11654_14_gram29_run : box11654_14_gram25_right.bind (run row11654Orientation.signs 0 0x0) = box11654_14_gram25_right :=
  run_from_zero row11654Orientation.signs 0 box11654_14_gram25_right

private def box11654_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram25_right 0 0 3 11 (109990675352380) false).map Grid.toRows)
private def box11654_14_gram29_left : Option (Grid 12) := box11654_14_gram29_leftRows.map Grid.ofRows
private theorem box11654_14_gram29_left_eq : splitChild? row11654Orientation.signs box11654_14_gram25_right 0 0 3 11 (109990675352380) false = box11654_14_gram29_left := by decide +kernel

private def box11654_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_14_gram25_right 0 0 3 11 (109990675352380) true).map Grid.toRows)
private def box11654_14_gram29_right : Option (Grid 12) := box11654_14_gram29_rightRows.map Grid.ofRows
private theorem box11654_14_gram29_right_eq : splitChild? row11654Orientation.signs box11654_14_gram25_right 0 0 3 11 (109990675352380) true = box11654_14_gram29_right := by decide +kernel

private def box11654_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram29_left.bind (run row11654Orientation.signs 5 0xb063603232b0b23063b8))).map Grid.toRows)
private def box11654_14_gram30_run0 : Option (Grid 12) := box11654_14_gram30_run0Rows.map Grid.ofRows
private theorem box11654_14_gram30_run0_eq : (box11654_14_gram29_left.bind (run row11654Orientation.signs 5 0xb063603232b0b23063b8)) = box11654_14_gram30_run0 := by decide +kernel

private theorem box11654_14_gram30_run : box11654_14_gram29_left.bind (run row11654Orientation.signs 5 0xb063603232b0b23063b8) = box11654_14_gram30_run0 :=
  box11654_14_gram30_run0_eq

def box11654_14_gram30 : Tree 12 := .close 5 0xb063603232b0b23063b8
private theorem box11654_14_gram30_checked : box11654_14_gram30.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box11654_14_gram30_run (by decide +kernel)

private def box11654_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram29_right.bind (run row11654Orientation.signs 23 0x312021b882b632b6813232b0b280b230b1302130321021b882b6b263b063603232b0b230213063b781b332b0b130))).map Grid.toRows)
private def box11654_14_gram31_run0 : Option (Grid 12) := box11654_14_gram31_run0Rows.map Grid.ofRows
private theorem box11654_14_gram31_run0_eq : (box11654_14_gram29_right.bind (run row11654Orientation.signs 23 0x312021b882b632b6813232b0b280b230b1302130321021b882b6b263b063603232b0b230213063b781b332b0b130)) = box11654_14_gram31_run0 := by decide +kernel

private theorem box11654_14_gram31_run : box11654_14_gram29_right.bind (run row11654Orientation.signs 23 0x312021b882b632b6813232b0b280b230b1302130321021b882b6b263b063603232b0b230213063b781b332b0b130) = box11654_14_gram31_run0 :=
  box11654_14_gram31_run0_eq

def box11654_14_gram31 : Tree 12 := .close 23 0x312021b882b632b6813232b0b280b230b1302130321021b882b6b263b063603232b0b230213063b781b332b0b130
private theorem box11654_14_gram31_checked : box11654_14_gram31.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box11654_14_gram31_run (by decide +kernel)

def box11654_14_gram29 : Tree 12 := .split 0 0x0 3 11 (109990675352380) box11654_14_gram30 box11654_14_gram31
private theorem box11654_14_gram29_checked : box11654_14_gram29.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box11654_14_gram29_run box11654_14_gram29_left_eq box11654_14_gram29_right_eq box11654_14_gram30_checked box11654_14_gram31_checked

def box11654_14_gram25 : Tree 12 := .split 0 0x0 0 11 (177689012184670) box11654_14_gram26 box11654_14_gram29
private theorem box11654_14_gram25_checked : box11654_14_gram25.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box11654_14_gram25_run box11654_14_gram25_left_eq box11654_14_gram25_right_eq box11654_14_gram26_checked box11654_14_gram29_checked

private def box11654_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_14_gram24_right.bind (run row11654Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box11654_14_gram32_run0 : Option (Grid 12) := box11654_14_gram32_run0Rows.map Grid.ofRows
private theorem box11654_14_gram32_run0_eq : (box11654_14_gram24_right.bind (run row11654Orientation.signs 1 0x63b7)) = box11654_14_gram32_run0 := by decide +kernel

private theorem box11654_14_gram32_run : box11654_14_gram24_right.bind (run row11654Orientation.signs 1 0x63b7) = box11654_14_gram32_run0 :=
  box11654_14_gram32_run0_eq

def box11654_14_gram32 : Tree 12 := .close 1 0x63b7
private theorem box11654_14_gram32_checked : box11654_14_gram32.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box11654_14_gram32_run (by decide +kernel)

def box11654_14_gram24 : Tree 12 := .split 1 0x90b8 3 11 (125915790894677) box11654_14_gram25 box11654_14_gram32
private theorem box11654_14_gram24_checked : box11654_14_gram24.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box11654_14_gram24_run box11654_14_gram24_left_eq box11654_14_gram24_right_eq box11654_14_gram25_checked box11654_14_gram32_checked

def box11654_14_gram16 : Tree 12 := .split 6 0x82b682b9a3b893b863b7b263 0 11 (146048602626835) box11654_14_gram17 box11654_14_gram24
private theorem box11654_14_gram16_checked : box11654_14_gram16.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box11654_14_gram16_run box11654_14_gram16_left_eq box11654_14_gram16_right_eq box11654_14_gram17_checked box11654_14_gram24_checked

def box11654_14_gram6 : Tree 12 := .split 0 0x0 3 11 (94065559810084) box11654_14_gram7 box11654_14_gram16
private theorem box11654_14_gram6_checked : box11654_14_gram6.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box11654_14_gram6_run box11654_14_gram6_left_eq box11654_14_gram6_right_eq box11654_14_gram7_checked box11654_14_gram16_checked

def box11654_14_gram0 : Tree 12 := .split 5 0x90836032326093b8b083 0 11 (82767783511165) box11654_14_gram1 box11654_14_gram6
private theorem box11654_14_gram0_checked : box11654_14_gram0.checkToFrom row11654Orientation.signs (fun _ => false) box11654_14_start = true :=
  Tree.checkToFrom_split_eq box11654_14_gram0_run box11654_14_gram0_left_eq box11654_14_gram0_right_eq box11654_14_gram1_checked box11654_14_gram6_checked

def box11654_14 : CoherenceTree 12 := .box box11654_14_gram0

theorem box11654_14_checked : box11654_14.withAngles row11654Pattern row11654Orientation.signs row11654Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11654Pattern) (s := row11654Orientation.signs) (cuts := row11654Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box11654_14_gram0)
    box11654_14_start_eq box11654_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
