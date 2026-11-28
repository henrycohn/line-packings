module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11654 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11654_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11654Pattern row11654Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box11654_6_start : Option (Grid 12) := box11654_6_startRows.map Grid.ofRows
private theorem box11654_6_start_eq : (some (angleStart row11654Pattern row11654Cuts (206004498580110, 206373934487043))) = box11654_6_start := by decide +kernel

private def box11654_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_6_start.bind (run row11654Orientation.signs 7 0x3260a49595a4603232606032b083))).map Grid.toRows)
private def box11654_6_gram0_run0 : Option (Grid 12) := box11654_6_gram0_run0Rows.map Grid.ofRows
private theorem box11654_6_gram0_run0_eq : (box11654_6_start.bind (run row11654Orientation.signs 7 0x3260a49595a4603232606032b083)) = box11654_6_gram0_run0 := by decide +kernel

private theorem box11654_6_gram0_run : box11654_6_start.bind (run row11654Orientation.signs 7 0x3260a49595a4603232606032b083) = box11654_6_gram0_run0 :=
  box11654_6_gram0_run0_eq

private def box11654_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_6_gram0_run0 0 0 0 11 (69375888930234) false).map Grid.toRows)
private def box11654_6_gram0_left : Option (Grid 12) := box11654_6_gram0_leftRows.map Grid.ofRows
private theorem box11654_6_gram0_left_eq : splitChild? row11654Orientation.signs box11654_6_gram0_run0 0 0 0 11 (69375888930234) false = box11654_6_gram0_left := by decide +kernel

private def box11654_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_6_gram0_run0 0 0 0 11 (69375888930234) true).map Grid.toRows)
private def box11654_6_gram0_right : Option (Grid 12) := box11654_6_gram0_rightRows.map Grid.ofRows
private theorem box11654_6_gram0_right_eq : splitChild? row11654Orientation.signs box11654_6_gram0_run0 0 0 0 11 (69375888930234) true = box11654_6_gram0_right := by decide +kernel

private theorem box11654_6_gram1_run : box11654_6_gram0_left.bind (run row11654Orientation.signs 0 0x0) = box11654_6_gram0_left :=
  run_from_zero row11654Orientation.signs 0 box11654_6_gram0_left

private def box11654_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_6_gram0_left 0 0 0 11 (876866151830) false).map Grid.toRows)
private def box11654_6_gram1_left : Option (Grid 12) := box11654_6_gram1_leftRows.map Grid.ofRows
private theorem box11654_6_gram1_left_eq : splitChild? row11654Orientation.signs box11654_6_gram0_left 0 0 0 11 (876866151830) false = box11654_6_gram1_left := by decide +kernel

private def box11654_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_6_gram0_left 0 0 0 11 (876866151830) true).map Grid.toRows)
private def box11654_6_gram1_right : Option (Grid 12) := box11654_6_gram1_rightRows.map Grid.ofRows
private theorem box11654_6_gram1_right_eq : splitChild? row11654Orientation.signs box11654_6_gram0_left 0 0 0 11 (876866151830) true = box11654_6_gram1_right := by decide +kernel

private def box11654_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_6_gram1_left.bind (run row11654Orientation.signs 13 0x9310918381639031613093b863b890b860b893b690b660b3b380))).map Grid.toRows)
private def box11654_6_gram2_run0 : Option (Grid 12) := box11654_6_gram2_run0Rows.map Grid.ofRows
private theorem box11654_6_gram2_run0_eq : (box11654_6_gram1_left.bind (run row11654Orientation.signs 13 0x9310918381639031613093b863b890b860b893b690b660b3b380)) = box11654_6_gram2_run0 := by decide +kernel

private theorem box11654_6_gram2_run : box11654_6_gram1_left.bind (run row11654Orientation.signs 13 0x9310918381639031613093b863b890b860b893b690b660b3b380) = box11654_6_gram2_run0 :=
  box11654_6_gram2_run0_eq

def box11654_6_gram2 : Tree 12 := .close 13 0x9310918381639031613093b863b890b860b893b690b660b3b380
private theorem box11654_6_gram2_checked : box11654_6_gram2.checkToFrom row11654Orientation.signs (fun _ => false) box11654_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box11654_6_gram2_run (by decide +kernel)

private def box11654_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_6_gram1_right.bind (run row11654Orientation.signs 4 0x938090b890b6b380))).map Grid.toRows)
private def box11654_6_gram3_run0 : Option (Grid 12) := box11654_6_gram3_run0Rows.map Grid.ofRows
private theorem box11654_6_gram3_run0_eq : (box11654_6_gram1_right.bind (run row11654Orientation.signs 4 0x938090b890b6b380)) = box11654_6_gram3_run0 := by decide +kernel

private theorem box11654_6_gram3_run : box11654_6_gram1_right.bind (run row11654Orientation.signs 4 0x938090b890b6b380) = box11654_6_gram3_run0 :=
  box11654_6_gram3_run0_eq

private def box11654_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_6_gram3_run0 0 0 3 11 (72469054889726) false).map Grid.toRows)
private def box11654_6_gram3_left : Option (Grid 12) := box11654_6_gram3_leftRows.map Grid.ofRows
private theorem box11654_6_gram3_left_eq : splitChild? row11654Orientation.signs box11654_6_gram3_run0 0 0 3 11 (72469054889726) false = box11654_6_gram3_left := by decide +kernel

private def box11654_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_6_gram3_run0 0 0 3 11 (72469054889726) true).map Grid.toRows)
private def box11654_6_gram3_right : Option (Grid 12) := box11654_6_gram3_rightRows.map Grid.ofRows
private theorem box11654_6_gram3_right_eq : splitChild? row11654Orientation.signs box11654_6_gram3_run0 0 0 3 11 (72469054889726) true = box11654_6_gram3_right := by decide +kernel

private def box11654_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_6_gram3_left.bind (run row11654Orientation.signs 5 0x80b990319130917393b8))).map Grid.toRows)
private def box11654_6_gram4_run0 : Option (Grid 12) := box11654_6_gram4_run0Rows.map Grid.ofRows
private theorem box11654_6_gram4_run0_eq : (box11654_6_gram3_left.bind (run row11654Orientation.signs 5 0x80b990319130917393b8)) = box11654_6_gram4_run0 := by decide +kernel

private theorem box11654_6_gram4_run : box11654_6_gram3_left.bind (run row11654Orientation.signs 5 0x80b990319130917393b8) = box11654_6_gram4_run0 :=
  box11654_6_gram4_run0_eq

def box11654_6_gram4 : Tree 12 := .close 5 0x80b990319130917393b8
private theorem box11654_6_gram4_checked : box11654_6_gram4.checkToFrom row11654Orientation.signs (fun _ => false) box11654_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box11654_6_gram4_run (by decide +kernel)

private def box11654_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_6_gram3_right.bind (run row11654Orientation.signs 6 0x80b99031913093b890b8b083))).map Grid.toRows)
private def box11654_6_gram5_run0 : Option (Grid 12) := box11654_6_gram5_run0Rows.map Grid.ofRows
private theorem box11654_6_gram5_run0_eq : (box11654_6_gram3_right.bind (run row11654Orientation.signs 6 0x80b99031913093b890b8b083)) = box11654_6_gram5_run0 := by decide +kernel

private theorem box11654_6_gram5_run : box11654_6_gram3_right.bind (run row11654Orientation.signs 6 0x80b99031913093b890b8b083) = box11654_6_gram5_run0 :=
  box11654_6_gram5_run0_eq

def box11654_6_gram5 : Tree 12 := .close 6 0x80b99031913093b890b8b083
private theorem box11654_6_gram5_checked : box11654_6_gram5.checkToFrom row11654Orientation.signs (fun _ => false) box11654_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box11654_6_gram5_run (by decide +kernel)

def box11654_6_gram3 : Tree 12 := .split 4 0x938090b890b6b380 3 11 (72469054889726) box11654_6_gram4 box11654_6_gram5
private theorem box11654_6_gram3_checked : box11654_6_gram3.checkToFrom row11654Orientation.signs (fun _ => false) box11654_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box11654_6_gram3_run box11654_6_gram3_left_eq box11654_6_gram3_right_eq box11654_6_gram4_checked box11654_6_gram5_checked

def box11654_6_gram1 : Tree 12 := .split 0 0x0 0 11 (876866151830) box11654_6_gram2 box11654_6_gram3
private theorem box11654_6_gram1_checked : box11654_6_gram1.checkToFrom row11654Orientation.signs (fun _ => false) box11654_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11654_6_gram1_run box11654_6_gram1_left_eq box11654_6_gram1_right_eq box11654_6_gram2_checked box11654_6_gram3_checked

private theorem box11654_6_gram6_run : box11654_6_gram0_right.bind (run row11654Orientation.signs 0 0x0) = box11654_6_gram0_right :=
  run_from_zero row11654Orientation.signs 0 box11654_6_gram0_right

private def box11654_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_6_gram0_right 0 0 3 11 (95193130922285) false).map Grid.toRows)
private def box11654_6_gram6_left : Option (Grid 12) := box11654_6_gram6_leftRows.map Grid.ofRows
private theorem box11654_6_gram6_left_eq : splitChild? row11654Orientation.signs box11654_6_gram0_right 0 0 3 11 (95193130922285) false = box11654_6_gram6_left := by decide +kernel

private def box11654_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_6_gram0_right 0 0 3 11 (95193130922285) true).map Grid.toRows)
private def box11654_6_gram6_right : Option (Grid 12) := box11654_6_gram6_rightRows.map Grid.ofRows
private theorem box11654_6_gram6_right_eq : splitChild? row11654Orientation.signs box11654_6_gram0_right 0 0 3 11 (95193130922285) true = box11654_6_gram6_right := by decide +kernel

private def box11654_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_6_gram6_left.bind (run row11654Orientation.signs 1 0x93b6))).map Grid.toRows)
private def box11654_6_gram7_run0 : Option (Grid 12) := box11654_6_gram7_run0Rows.map Grid.ofRows
private theorem box11654_6_gram7_run0_eq : (box11654_6_gram6_left.bind (run row11654Orientation.signs 1 0x93b6)) = box11654_6_gram7_run0 := by decide +kernel

private theorem box11654_6_gram7_run : box11654_6_gram6_left.bind (run row11654Orientation.signs 1 0x93b6) = box11654_6_gram7_run0 :=
  box11654_6_gram7_run0_eq

private def box11654_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_6_gram7_run0 0 0 0 11 (137874911708638) false).map Grid.toRows)
private def box11654_6_gram7_left : Option (Grid 12) := box11654_6_gram7_leftRows.map Grid.ofRows
private theorem box11654_6_gram7_left_eq : splitChild? row11654Orientation.signs box11654_6_gram7_run0 0 0 0 11 (137874911708638) false = box11654_6_gram7_left := by decide +kernel

private def box11654_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_6_gram7_run0 0 0 0 11 (137874911708638) true).map Grid.toRows)
private def box11654_6_gram7_right : Option (Grid 12) := box11654_6_gram7_rightRows.map Grid.ofRows
private theorem box11654_6_gram7_right_eq : splitChild? row11654Orientation.signs box11654_6_gram7_run0 0 0 0 11 (137874911708638) true = box11654_6_gram7_right := by decide +kernel

private def box11654_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_6_gram7_left.bind (run row11654Orientation.signs 2 0x326060b8))).map Grid.toRows)
private def box11654_6_gram8_run0 : Option (Grid 12) := box11654_6_gram8_run0Rows.map Grid.ofRows
private theorem box11654_6_gram8_run0_eq : (box11654_6_gram7_left.bind (run row11654Orientation.signs 2 0x326060b8)) = box11654_6_gram8_run0 := by decide +kernel

private theorem box11654_6_gram8_run : box11654_6_gram7_left.bind (run row11654Orientation.signs 2 0x326060b8) = box11654_6_gram8_run0 :=
  box11654_6_gram8_run0_eq

private def box11654_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_6_gram8_run0 0 0 3 11 (57628619504131) false).map Grid.toRows)
private def box11654_6_gram8_left : Option (Grid 12) := box11654_6_gram8_leftRows.map Grid.ofRows
private theorem box11654_6_gram8_left_eq : splitChild? row11654Orientation.signs box11654_6_gram8_run0 0 0 3 11 (57628619504131) false = box11654_6_gram8_left := by decide +kernel

private def box11654_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_6_gram8_run0 0 0 3 11 (57628619504131) true).map Grid.toRows)
private def box11654_6_gram8_right : Option (Grid 12) := box11654_6_gram8_rightRows.map Grid.ofRows
private theorem box11654_6_gram8_right_eq : splitChild? row11654Orientation.signs box11654_6_gram8_run0 0 0 3 11 (57628619504131) true = box11654_6_gram8_right := by decide +kernel

private def box11654_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_6_gram8_left.bind (run row11654Orientation.signs 25 0x316061306384618484b384936032436132b0613060b863984398619880b381939183b26381633260613093b863b86032b230))).map Grid.toRows)
private def box11654_6_gram9_run0 : Option (Grid 12) := box11654_6_gram9_run0Rows.map Grid.ofRows
private theorem box11654_6_gram9_run0_eq : (box11654_6_gram8_left.bind (run row11654Orientation.signs 25 0x316061306384618484b384936032436132b0613060b863984398619880b381939183b26381633260613093b863b86032b230)) = box11654_6_gram9_run0 := by decide +kernel

private theorem box11654_6_gram9_run : box11654_6_gram8_left.bind (run row11654Orientation.signs 25 0x316061306384618484b384936032436132b0613060b863984398619880b381939183b26381633260613093b863b86032b230) = box11654_6_gram9_run0 :=
  box11654_6_gram9_run0_eq

def box11654_6_gram9 : Tree 12 := .close 25 0x316061306384618484b384936032436132b0613060b863984398619880b381939183b26381633260613093b863b86032b230
private theorem box11654_6_gram9_checked : box11654_6_gram9.checkToFrom row11654Orientation.signs (fun _ => false) box11654_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box11654_6_gram9_run (by decide +kernel)

private def box11654_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_6_gram8_right.bind (run row11654Orientation.signs 27 0x9321213032b892b6b296829692312130321082b62193b2639163913232b0613021306398619881939183b26381633260613093b863b8))).map Grid.toRows)
private def box11654_6_gram10_run0 : Option (Grid 12) := box11654_6_gram10_run0Rows.map Grid.ofRows
private theorem box11654_6_gram10_run0_eq : (box11654_6_gram8_right.bind (run row11654Orientation.signs 27 0x9321213032b892b6b296829692312130321082b62193b2639163913232b0613021306398619881939183b26381633260613093b863b8)) = box11654_6_gram10_run0 := by decide +kernel

private theorem box11654_6_gram10_run : box11654_6_gram8_right.bind (run row11654Orientation.signs 27 0x9321213032b892b6b296829692312130321082b62193b2639163913232b0613021306398619881939183b26381633260613093b863b8) = box11654_6_gram10_run0 :=
  box11654_6_gram10_run0_eq

def box11654_6_gram10 : Tree 12 := .close 27 0x9321213032b892b6b296829692312130321082b62193b2639163913232b0613021306398619881939183b26381633260613093b863b8
private theorem box11654_6_gram10_checked : box11654_6_gram10.checkToFrom row11654Orientation.signs (fun _ => false) box11654_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box11654_6_gram10_run (by decide +kernel)

def box11654_6_gram8 : Tree 12 := .split 2 0x326060b8 3 11 (57628619504131) box11654_6_gram9 box11654_6_gram10
private theorem box11654_6_gram8_checked : box11654_6_gram8.checkToFrom row11654Orientation.signs (fun _ => false) box11654_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box11654_6_gram8_run box11654_6_gram8_left_eq box11654_6_gram8_right_eq box11654_6_gram9_checked box11654_6_gram10_checked

private def box11654_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_6_gram7_right.bind (run row11654Orientation.signs 21 0xb06360b2b082b280b230b32063b832b882b6b230b320321032b882b6b2302130b32032b882b682b9b230))).map Grid.toRows)
private def box11654_6_gram11_run0 : Option (Grid 12) := box11654_6_gram11_run0Rows.map Grid.ofRows
private theorem box11654_6_gram11_run0_eq : (box11654_6_gram7_right.bind (run row11654Orientation.signs 21 0xb06360b2b082b280b230b32063b832b882b6b230b320321032b882b6b2302130b32032b882b682b9b230)) = box11654_6_gram11_run0 := by decide +kernel

private theorem box11654_6_gram11_run : box11654_6_gram7_right.bind (run row11654Orientation.signs 21 0xb06360b2b082b280b230b32063b832b882b6b230b320321032b882b6b2302130b32032b882b682b9b230) = box11654_6_gram11_run0 :=
  box11654_6_gram11_run0_eq

def box11654_6_gram11 : Tree 12 := .close 21 0xb06360b2b082b280b230b32063b832b882b6b230b320321032b882b6b2302130b32032b882b682b9b230
private theorem box11654_6_gram11_checked : box11654_6_gram11.checkToFrom row11654Orientation.signs (fun _ => false) box11654_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box11654_6_gram11_run (by decide +kernel)

def box11654_6_gram7 : Tree 12 := .split 1 0x93b6 0 11 (137874911708638) box11654_6_gram8 box11654_6_gram11
private theorem box11654_6_gram7_checked : box11654_6_gram7.checkToFrom row11654Orientation.signs (fun _ => false) box11654_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box11654_6_gram7_run box11654_6_gram7_left_eq box11654_6_gram7_right_eq box11654_6_gram8_checked box11654_6_gram11_checked

private def box11654_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_6_gram6_right.bind (run row11654Orientation.signs 4 0x82b9a3b893b8b263))).map Grid.toRows)
private def box11654_6_gram12_run0 : Option (Grid 12) := box11654_6_gram12_run0Rows.map Grid.ofRows
private theorem box11654_6_gram12_run0_eq : (box11654_6_gram6_right.bind (run row11654Orientation.signs 4 0x82b9a3b893b8b263)) = box11654_6_gram12_run0 := by decide +kernel

private theorem box11654_6_gram12_run : box11654_6_gram6_right.bind (run row11654Orientation.signs 4 0x82b9a3b893b8b263) = box11654_6_gram12_run0 :=
  box11654_6_gram12_run0_eq

private def box11654_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_6_gram12_run0 0 0 0 11 (137874911708638) false).map Grid.toRows)
private def box11654_6_gram12_left : Option (Grid 12) := box11654_6_gram12_leftRows.map Grid.ofRows
private theorem box11654_6_gram12_left_eq : splitChild? row11654Orientation.signs box11654_6_gram12_run0 0 0 0 11 (137874911708638) false = box11654_6_gram12_left := by decide +kernel

private def box11654_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_6_gram12_run0 0 0 0 11 (137874911708638) true).map Grid.toRows)
private def box11654_6_gram12_right : Option (Grid 12) := box11654_6_gram12_rightRows.map Grid.ofRows
private theorem box11654_6_gram12_right_eq : splitChild? row11654Orientation.signs box11654_6_gram12_run0 0 0 0 11 (137874911708638) true = box11654_6_gram12_right := by decide +kernel

private def box11654_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_6_gram12_left.bind (run row11654Orientation.signs 7 0x82b64391b260913090b860b890b6))).map Grid.toRows)
private def box11654_6_gram13_run0 : Option (Grid 12) := box11654_6_gram13_run0Rows.map Grid.ofRows
private theorem box11654_6_gram13_run0_eq : (box11654_6_gram12_left.bind (run row11654Orientation.signs 7 0x82b64391b260913090b860b890b6)) = box11654_6_gram13_run0 := by decide +kernel

private theorem box11654_6_gram13_run : box11654_6_gram12_left.bind (run row11654Orientation.signs 7 0x82b64391b260913090b860b890b6) = box11654_6_gram13_run0 :=
  box11654_6_gram13_run0_eq

private def box11654_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_6_gram13_run0 0 0 3 11 (131582607322014) false).map Grid.toRows)
private def box11654_6_gram13_left : Option (Grid 12) := box11654_6_gram13_leftRows.map Grid.ofRows
private theorem box11654_6_gram13_left_eq : splitChild? row11654Orientation.signs box11654_6_gram13_run0 0 0 3 11 (131582607322014) false = box11654_6_gram13_left := by decide +kernel

private def box11654_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_6_gram13_run0 0 0 3 11 (131582607322014) true).map Grid.toRows)
private def box11654_6_gram13_right : Option (Grid 12) := box11654_6_gram13_rightRows.map Grid.ofRows
private theorem box11654_6_gram13_right_eq : splitChild? row11654Orientation.signs box11654_6_gram13_run0 0 0 3 11 (131582607322014) true = box11654_6_gram13_right := by decide +kernel

private def box11654_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_6_gram13_left.bind (run row11654Orientation.signs 2 0x403170b3))).map Grid.toRows)
private def box11654_6_gram14_run0 : Option (Grid 12) := box11654_6_gram14_run0Rows.map Grid.ofRows
private theorem box11654_6_gram14_run0_eq : (box11654_6_gram13_left.bind (run row11654Orientation.signs 2 0x403170b3)) = box11654_6_gram14_run0 := by decide +kernel

private theorem box11654_6_gram14_run : box11654_6_gram13_left.bind (run row11654Orientation.signs 2 0x403170b3) = box11654_6_gram14_run0 :=
  box11654_6_gram14_run0_eq

private def box11654_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_6_gram14_run0 0 0 0 11 (103625400319436) false).map Grid.toRows)
private def box11654_6_gram14_left : Option (Grid 12) := box11654_6_gram14_leftRows.map Grid.ofRows
private theorem box11654_6_gram14_left_eq : splitChild? row11654Orientation.signs box11654_6_gram14_run0 0 0 0 11 (103625400319436) false = box11654_6_gram14_left := by decide +kernel

private def box11654_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_6_gram14_run0 0 0 0 11 (103625400319436) true).map Grid.toRows)
private def box11654_6_gram14_right : Option (Grid 12) := box11654_6_gram14_rightRows.map Grid.ofRows
private theorem box11654_6_gram14_right_eq : splitChild? row11654Orientation.signs box11654_6_gram14_run0 0 0 0 11 (103625400319436) true = box11654_6_gram14_right := by decide +kernel

private def box11654_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_6_gram14_left.bind (run row11654Orientation.signs 15 0x90414031439093104093436190319380913090b8619881b361b380b3b130))).map Grid.toRows)
private def box11654_6_gram15_run0 : Option (Grid 12) := box11654_6_gram15_run0Rows.map Grid.ofRows
private theorem box11654_6_gram15_run0_eq : (box11654_6_gram14_left.bind (run row11654Orientation.signs 15 0x90414031439093104093436190319380913090b8619881b361b380b3b130)) = box11654_6_gram15_run0 := by decide +kernel

private theorem box11654_6_gram15_run : box11654_6_gram14_left.bind (run row11654Orientation.signs 15 0x90414031439093104093436190319380913090b8619881b361b380b3b130) = box11654_6_gram15_run0 :=
  box11654_6_gram15_run0_eq

def box11654_6_gram15 : Tree 12 := .close 15 0x90414031439093104093436190319380913090b8619881b361b380b3b130
private theorem box11654_6_gram15_checked : box11654_6_gram15.checkToFrom row11654Orientation.signs (fun _ => false) box11654_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box11654_6_gram15_run (by decide +kernel)

private def box11654_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_6_gram14_right.bind (run row11654Orientation.signs 32 0x6432436132909340642063206198609890b680b6928642a5a254426381436132603290414031a4908490a2908290329091308130213063204310609890b692864093a0737063a09290414031431060b890b680b6409360324361403182b032b09380619890b680b6b2869286a2936032436182b032b06170b26091306130a0b890b860b890b680b681b3603276b032b0b260b130))).map Grid.toRows)
private def box11654_6_gram16_run0 : Option (Grid 12) := box11654_6_gram16_run0Rows.map Grid.ofRows
private theorem box11654_6_gram16_run0_eq : (box11654_6_gram14_right.bind (run row11654Orientation.signs 32 0x6432436132909340642063206198609890b680b6928642a5a254426381436132603290414031a4908490a2908290329091308130213063204310609890b692864093a0737063a09290414031431060b890b680b6409360324361403182b032b09380619890b680b6b2869286a2936032436182b032b06170b26091306130a0b890b860b890b680b681b3603276b032b0b260b130)) = box11654_6_gram16_run0 := by decide +kernel

private def box11654_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_6_gram16_run0.bind (run row11654Orientation.signs 32 0x6432436132909340642063206198609890b680b6928642a5a254426381436132603290414031a4908490a2908290329091308130213063204310609890b692864093a0737063a09290414031431060b890b680b6))).map Grid.toRows)
private def box11654_6_gram16_run32 : Option (Grid 12) := box11654_6_gram16_run32Rows.map Grid.ofRows
private theorem box11654_6_gram16_run32_eq : (box11654_6_gram16_run0.bind (run row11654Orientation.signs 32 0x6432436132909340642063206198609890b680b6928642a5a254426381436132603290414031a4908490a2908290329091308130213063204310609890b692864093a0737063a09290414031431060b890b680b6)) = box11654_6_gram16_run32 := by decide +kernel

private def box11654_6_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_6_gram16_run32.bind (run row11654Orientation.signs 10 0x6432436132909340642063206198609890b680b6))).map Grid.toRows)
private def box11654_6_gram16_run64 : Option (Grid 12) := box11654_6_gram16_run64Rows.map Grid.ofRows
private theorem box11654_6_gram16_run64_eq : (box11654_6_gram16_run32.bind (run row11654Orientation.signs 10 0x6432436132909340642063206198609890b680b6)) = box11654_6_gram16_run64 := by decide +kernel

private theorem box11654_6_gram16_run : box11654_6_gram14_right.bind (run row11654Orientation.signs 74 0x6432436132909340642063206198609890b680b6928642a5a254426381436132603290414031a4908490a2908290329091308130213063204310609890b692864093a0737063a09290414031431060b890b680b6409360324361403182b032b09380619890b680b6b2869286a2936032436182b032b06170b26091306130a0b890b860b890b680b681b3603276b032b0b260b130) = box11654_6_gram16_run64 :=
  run_from_eq row11654Orientation.signs 32 42 0x6432436132909340642063206198609890b680b6928642a5a254426381436132603290414031a4908490a2908290329091308130213063204310609890b692864093a0737063a09290414031431060b890b680b6409360324361403182b032b09380619890b680b6b2869286a2936032436182b032b06170b26091306130a0b890b860b890b680b681b3603276b032b0b260b130 box11654_6_gram16_run0_eq (run_from_eq row11654Orientation.signs 32 10 0x6432436132909340642063206198609890b680b6928642a5a254426381436132603290414031a4908490a2908290329091308130213063204310609890b692864093a0737063a09290414031431060b890b680b6 box11654_6_gram16_run32_eq (box11654_6_gram16_run64_eq))

def box11654_6_gram16 : Tree 12 := .close 74 0x6432436132909340642063206198609890b680b6928642a5a254426381436132603290414031a4908490a2908290329091308130213063204310609890b692864093a0737063a09290414031431060b890b680b6409360324361403182b032b09380619890b680b6b2869286a2936032436182b032b06170b26091306130a0b890b860b890b680b681b3603276b032b0b260b130
private theorem box11654_6_gram16_checked : box11654_6_gram16.checkToFrom row11654Orientation.signs (fun _ => false) box11654_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box11654_6_gram16_run (by decide +kernel)

def box11654_6_gram14 : Tree 12 := .split 2 0x403170b3 0 11 (103625400319436) box11654_6_gram15 box11654_6_gram16
private theorem box11654_6_gram14_checked : box11654_6_gram14.checkToFrom row11654Orientation.signs (fun _ => false) box11654_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box11654_6_gram14_run box11654_6_gram14_left_eq box11654_6_gram14_right_eq box11654_6_gram15_checked box11654_6_gram16_checked

private def box11654_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_6_gram13_right.bind (run row11654Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11654_6_gram17_run0 : Option (Grid 12) := box11654_6_gram17_run0Rows.map Grid.ofRows
private theorem box11654_6_gram17_run0_eq : (box11654_6_gram13_right.bind (run row11654Orientation.signs 1 0xb083)) = box11654_6_gram17_run0 := by decide +kernel

private theorem box11654_6_gram17_run : box11654_6_gram13_right.bind (run row11654Orientation.signs 1 0xb083) = box11654_6_gram17_run0 :=
  box11654_6_gram17_run0_eq

def box11654_6_gram17 : Tree 12 := .close 1 0xb083
private theorem box11654_6_gram17_checked : box11654_6_gram17.checkToFrom row11654Orientation.signs (fun _ => false) box11654_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box11654_6_gram17_run (by decide +kernel)

def box11654_6_gram13 : Tree 12 := .split 7 0x82b64391b260913090b860b890b6 3 11 (131582607322014) box11654_6_gram14 box11654_6_gram17
private theorem box11654_6_gram13_checked : box11654_6_gram13.checkToFrom row11654Orientation.signs (fun _ => false) box11654_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box11654_6_gram13_run box11654_6_gram13_left_eq box11654_6_gram13_right_eq box11654_6_gram14_checked box11654_6_gram17_checked

private theorem box11654_6_gram18_run : box11654_6_gram12_right.bind (run row11654Orientation.signs 0 0x0) = box11654_6_gram12_right :=
  run_from_zero row11654Orientation.signs 0 box11654_6_gram12_right

private def box11654_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_6_gram12_right 0 0 3 11 (132757642340438) false).map Grid.toRows)
private def box11654_6_gram18_left : Option (Grid 12) := box11654_6_gram18_leftRows.map Grid.ofRows
private theorem box11654_6_gram18_left_eq : splitChild? row11654Orientation.signs box11654_6_gram12_right 0 0 3 11 (132757642340438) false = box11654_6_gram18_left := by decide +kernel

private def box11654_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_6_gram12_right 0 0 3 11 (132757642340438) true).map Grid.toRows)
private def box11654_6_gram18_right : Option (Grid 12) := box11654_6_gram18_rightRows.map Grid.ofRows
private theorem box11654_6_gram18_right_eq : splitChild? row11654Orientation.signs box11654_6_gram12_right 0 0 3 11 (132757642340438) true = box11654_6_gram18_right := by decide +kernel

private def box11654_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_6_gram18_left.bind (run row11654Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11654_6_gram19_run0 : Option (Grid 12) := box11654_6_gram19_run0Rows.map Grid.ofRows
private theorem box11654_6_gram19_run0_eq : (box11654_6_gram18_left.bind (run row11654Orientation.signs 1 0xb230)) = box11654_6_gram19_run0 := by decide +kernel

private theorem box11654_6_gram19_run : box11654_6_gram18_left.bind (run row11654Orientation.signs 1 0xb230) = box11654_6_gram19_run0 :=
  box11654_6_gram19_run0_eq

private def box11654_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_6_gram19_run0 0 0 0 11 (172124423097840) false).map Grid.toRows)
private def box11654_6_gram19_left : Option (Grid 12) := box11654_6_gram19_leftRows.map Grid.ofRows
private theorem box11654_6_gram19_left_eq : splitChild? row11654Orientation.signs box11654_6_gram19_run0 0 0 0 11 (172124423097840) false = box11654_6_gram19_left := by decide +kernel

private def box11654_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_6_gram19_run0 0 0 0 11 (172124423097840) true).map Grid.toRows)
private def box11654_6_gram19_right : Option (Grid 12) := box11654_6_gram19_rightRows.map Grid.ofRows
private theorem box11654_6_gram19_right_eq : splitChild? row11654Orientation.signs box11654_6_gram19_run0 0 0 0 11 (172124423097840) true = box11654_6_gram19_right := by decide +kernel

private def box11654_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_6_gram19_left.bind (run row11654Orientation.signs 32 0x431043a840a880b68496b086a0946493a073706343924062a4529342643260324361843132b0a2908130632061b890b860b892b690b680b6b286b08642a5a25470b3a07342637063a0926032436132b0a4908490a290829081306320421061b890b860b892b690b680b6b286b086a0737063a09261324031a290829081302130632090b860b892b690b680b6a07370636032436132b0b2606130632060b8609890b681b370b3603232b0b130))).map Grid.toRows)
private def box11654_6_gram20_run0 : Option (Grid 12) := box11654_6_gram20_run0Rows.map Grid.ofRows
private theorem box11654_6_gram20_run0_eq : (box11654_6_gram19_left.bind (run row11654Orientation.signs 32 0x431043a840a880b68496b086a0946493a073706343924062a4529342643260324361843132b0a2908130632061b890b860b892b690b680b6b286b08642a5a25470b3a07342637063a0926032436132b0a4908490a290829081306320421061b890b860b892b690b680b6b286b086a0737063a09261324031a290829081302130632090b860b892b690b680b6a07370636032436132b0b2606130632060b8609890b681b370b3603232b0b130)) = box11654_6_gram20_run0 := by decide +kernel

private def box11654_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_6_gram20_run0.bind (run row11654Orientation.signs 32 0x431043a840a880b68496b086a0946493a073706343924062a4529342643260324361843132b0a2908130632061b890b860b892b690b680b6b286b08642a5a25470b3a07342637063a0926032436132b0a4908490a290829081306320421061b890b860b892b690b680b6b286))).map Grid.toRows)
private def box11654_6_gram20_run32 : Option (Grid 12) := box11654_6_gram20_run32Rows.map Grid.ofRows
private theorem box11654_6_gram20_run32_eq : (box11654_6_gram20_run0.bind (run row11654Orientation.signs 32 0x431043a840a880b68496b086a0946493a073706343924062a4529342643260324361843132b0a2908130632061b890b860b892b690b680b6b286b08642a5a25470b3a07342637063a0926032436132b0a4908490a290829081306320421061b890b860b892b690b680b6b286)) = box11654_6_gram20_run32 := by decide +kernel

private def box11654_6_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_6_gram20_run32.bind (run row11654Orientation.signs 22 0x431043a840a880b68496b086a0946493a073706343924062a4529342643260324361843132b0a29081306320))).map Grid.toRows)
private def box11654_6_gram20_run64 : Option (Grid 12) := box11654_6_gram20_run64Rows.map Grid.ofRows
private theorem box11654_6_gram20_run64_eq : (box11654_6_gram20_run32.bind (run row11654Orientation.signs 22 0x431043a840a880b68496b086a0946493a073706343924062a4529342643260324361843132b0a29081306320)) = box11654_6_gram20_run64 := by decide +kernel

private theorem box11654_6_gram20_run : box11654_6_gram19_left.bind (run row11654Orientation.signs 86 0x431043a840a880b68496b086a0946493a073706343924062a4529342643260324361843132b0a2908130632061b890b860b892b690b680b6b286b08642a5a25470b3a07342637063a0926032436132b0a4908490a290829081306320421061b890b860b892b690b680b6b286b086a0737063a09261324031a290829081302130632090b860b892b690b680b6a07370636032436132b0b2606130632060b8609890b681b370b3603232b0b130) = box11654_6_gram20_run64 :=
  run_from_eq row11654Orientation.signs 32 54 0x431043a840a880b68496b086a0946493a073706343924062a4529342643260324361843132b0a2908130632061b890b860b892b690b680b6b286b08642a5a25470b3a07342637063a0926032436132b0a4908490a290829081306320421061b890b860b892b690b680b6b286b086a0737063a09261324031a290829081302130632090b860b892b690b680b6a07370636032436132b0b2606130632060b8609890b681b370b3603232b0b130 box11654_6_gram20_run0_eq (run_from_eq row11654Orientation.signs 32 22 0x431043a840a880b68496b086a0946493a073706343924062a4529342643260324361843132b0a2908130632061b890b860b892b690b680b6b286b08642a5a25470b3a07342637063a0926032436132b0a4908490a290829081306320421061b890b860b892b690b680b6b286 box11654_6_gram20_run32_eq (box11654_6_gram20_run64_eq))

def box11654_6_gram20 : Tree 12 := .close 86 0x431043a840a880b68496b086a0946493a073706343924062a4529342643260324361843132b0a2908130632061b890b860b892b690b680b6b286b08642a5a25470b3a07342637063a0926032436132b0a4908490a290829081306320421061b890b860b892b690b680b6b286b086a0737063a09261324031a290829081302130632090b860b892b690b680b6a07370636032436132b0b2606130632060b8609890b681b370b3603232b0b130
private theorem box11654_6_gram20_checked : box11654_6_gram20.checkToFrom row11654Orientation.signs (fun _ => false) box11654_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box11654_6_gram20_run (by decide +kernel)

private def box11654_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_6_gram19_right.bind (run row11654Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11654_6_gram21_run0 : Option (Grid 12) := box11654_6_gram21_run0Rows.map Grid.ofRows
private theorem box11654_6_gram21_run0_eq : (box11654_6_gram19_right.bind (run row11654Orientation.signs 1 0xb230)) = box11654_6_gram21_run0 := by decide +kernel

private theorem box11654_6_gram21_run : box11654_6_gram19_right.bind (run row11654Orientation.signs 1 0xb230) = box11654_6_gram21_run0 :=
  box11654_6_gram21_run0_eq

private def box11654_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_6_gram21_run0 0 0 3 11 (113975386631361) false).map Grid.toRows)
private def box11654_6_gram21_left : Option (Grid 12) := box11654_6_gram21_leftRows.map Grid.ofRows
private theorem box11654_6_gram21_left_eq : splitChild? row11654Orientation.signs box11654_6_gram21_run0 0 0 3 11 (113975386631361) false = box11654_6_gram21_left := by decide +kernel

private def box11654_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_6_gram21_run0 0 0 3 11 (113975386631361) true).map Grid.toRows)
private def box11654_6_gram21_right : Option (Grid 12) := box11654_6_gram21_rightRows.map Grid.ofRows
private theorem box11654_6_gram21_right_eq : splitChild? row11654Orientation.signs box11654_6_gram21_run0 0 0 3 11 (113975386631361) true = box11654_6_gram21_right := by decide +kernel

private def box11654_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_6_gram21_left.bind (run row11654Orientation.signs 6 0xb280b23082b680b332b0b230))).map Grid.toRows)
private def box11654_6_gram22_run0 : Option (Grid 12) := box11654_6_gram22_run0Rows.map Grid.ofRows
private theorem box11654_6_gram22_run0_eq : (box11654_6_gram21_left.bind (run row11654Orientation.signs 6 0xb280b23082b680b332b0b230)) = box11654_6_gram22_run0 := by decide +kernel

private theorem box11654_6_gram22_run : box11654_6_gram21_left.bind (run row11654Orientation.signs 6 0xb280b23082b680b332b0b230) = box11654_6_gram22_run0 :=
  box11654_6_gram22_run0_eq

def box11654_6_gram22 : Tree 12 := .close 6 0xb280b23082b680b332b0b230
private theorem box11654_6_gram22_checked : box11654_6_gram22.checkToFrom row11654Orientation.signs (fun _ => false) box11654_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box11654_6_gram22_run (by decide +kernel)

private def box11654_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_6_gram21_right.bind (run row11654Orientation.signs 9 0x312021b882b632b6b26363b781b332b0b130))).map Grid.toRows)
private def box11654_6_gram23_run0 : Option (Grid 12) := box11654_6_gram23_run0Rows.map Grid.ofRows
private theorem box11654_6_gram23_run0_eq : (box11654_6_gram21_right.bind (run row11654Orientation.signs 9 0x312021b882b632b6b26363b781b332b0b130)) = box11654_6_gram23_run0 := by decide +kernel

private theorem box11654_6_gram23_run : box11654_6_gram21_right.bind (run row11654Orientation.signs 9 0x312021b882b632b6b26363b781b332b0b130) = box11654_6_gram23_run0 :=
  box11654_6_gram23_run0_eq

def box11654_6_gram23 : Tree 12 := .close 9 0x312021b882b632b6b26363b781b332b0b130
private theorem box11654_6_gram23_checked : box11654_6_gram23.checkToFrom row11654Orientation.signs (fun _ => false) box11654_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box11654_6_gram23_run (by decide +kernel)

def box11654_6_gram21 : Tree 12 := .split 1 0xb230 3 11 (113975386631361) box11654_6_gram22 box11654_6_gram23
private theorem box11654_6_gram21_checked : box11654_6_gram21.checkToFrom row11654Orientation.signs (fun _ => false) box11654_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box11654_6_gram21_run box11654_6_gram21_left_eq box11654_6_gram21_right_eq box11654_6_gram22_checked box11654_6_gram23_checked

def box11654_6_gram19 : Tree 12 := .split 1 0xb230 0 11 (172124423097840) box11654_6_gram20 box11654_6_gram21
private theorem box11654_6_gram19_checked : box11654_6_gram19.checkToFrom row11654Orientation.signs (fun _ => false) box11654_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box11654_6_gram19_run box11654_6_gram19_left_eq box11654_6_gram19_right_eq box11654_6_gram20_checked box11654_6_gram21_checked

private def box11654_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_6_gram18_right.bind (run row11654Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box11654_6_gram24_run0 : Option (Grid 12) := box11654_6_gram24_run0Rows.map Grid.ofRows
private theorem box11654_6_gram24_run0_eq : (box11654_6_gram18_right.bind (run row11654Orientation.signs 1 0x63b7)) = box11654_6_gram24_run0 := by decide +kernel

private theorem box11654_6_gram24_run : box11654_6_gram18_right.bind (run row11654Orientation.signs 1 0x63b7) = box11654_6_gram24_run0 :=
  box11654_6_gram24_run0_eq

def box11654_6_gram24 : Tree 12 := .close 1 0x63b7
private theorem box11654_6_gram24_checked : box11654_6_gram24.checkToFrom row11654Orientation.signs (fun _ => false) box11654_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box11654_6_gram24_run (by decide +kernel)

def box11654_6_gram18 : Tree 12 := .split 0 0x0 3 11 (132757642340438) box11654_6_gram19 box11654_6_gram24
private theorem box11654_6_gram18_checked : box11654_6_gram18.checkToFrom row11654Orientation.signs (fun _ => false) box11654_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box11654_6_gram18_run box11654_6_gram18_left_eq box11654_6_gram18_right_eq box11654_6_gram19_checked box11654_6_gram24_checked

def box11654_6_gram12 : Tree 12 := .split 4 0x82b9a3b893b8b263 0 11 (137874911708638) box11654_6_gram13 box11654_6_gram18
private theorem box11654_6_gram12_checked : box11654_6_gram12.checkToFrom row11654Orientation.signs (fun _ => false) box11654_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box11654_6_gram12_run box11654_6_gram12_left_eq box11654_6_gram12_right_eq box11654_6_gram13_checked box11654_6_gram18_checked

def box11654_6_gram6 : Tree 12 := .split 0 0x0 3 11 (95193130922285) box11654_6_gram7 box11654_6_gram12
private theorem box11654_6_gram6_checked : box11654_6_gram6.checkToFrom row11654Orientation.signs (fun _ => false) box11654_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box11654_6_gram6_run box11654_6_gram6_left_eq box11654_6_gram6_right_eq box11654_6_gram7_checked box11654_6_gram12_checked

def box11654_6_gram0 : Tree 12 := .split 7 0x3260a49595a4603232606032b083 0 11 (69375888930234) box11654_6_gram1 box11654_6_gram6
private theorem box11654_6_gram0_checked : box11654_6_gram0.checkToFrom row11654Orientation.signs (fun _ => false) box11654_6_start = true :=
  Tree.checkToFrom_split_eq box11654_6_gram0_run box11654_6_gram0_left_eq box11654_6_gram0_right_eq box11654_6_gram1_checked box11654_6_gram6_checked

def box11654_6 : CoherenceTree 12 := .box box11654_6_gram0

theorem box11654_6_checked : box11654_6.withAngles row11654Pattern row11654Orientation.signs row11654Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11654Pattern) (s := row11654Orientation.signs) (cuts := row11654Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11654_6_gram0)
    box11654_6_start_eq box11654_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
