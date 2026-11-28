module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box01.Bounds

/-! # Gram checks for row 22839 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram0_left.bind (run row22839Orientation.signs 18 0x502121303210215332109564213032102153654021303210215321303210215321303210))).map Grid.toRows)
private def box22839_1_gram1_run0 : Option (Grid 12) := box22839_1_gram1_run0Rows.map Grid.ofRows
private theorem box22839_1_gram1_run0_eq : (box22839_1_gram0_left.bind (run row22839Orientation.signs 18 0x502121303210215332109564213032102153654021303210215321303210215321303210)) = box22839_1_gram1_run0 := by decide +kernel

private theorem box22839_1_gram1_run : box22839_1_gram0_left.bind (run row22839Orientation.signs 18 0x502121303210215332109564213032102153654021303210215321303210215321303210) = box22839_1_gram1_run0 :=
  box22839_1_gram1_run0_eq

private def box22839_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram1_run0 0 0 4 5 (65744366799136) false).map Grid.toRows)
private def box22839_1_gram1_left : Option (Grid 12) := box22839_1_gram1_leftRows.map Grid.ofRows
private theorem box22839_1_gram1_left_eq : splitChild? row22839Orientation.signs box22839_1_gram1_run0 0 0 4 5 (65744366799136) false = box22839_1_gram1_left := by decide +kernel

private def box22839_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram1_run0 0 0 4 5 (65744366799136) true).map Grid.toRows)
private def box22839_1_gram1_right : Option (Grid 12) := box22839_1_gram1_rightRows.map Grid.ofRows
private theorem box22839_1_gram1_right_eq : splitChild? row22839Orientation.signs box22839_1_gram1_run0 0 0 4 5 (65744366799136) true = box22839_1_gram1_right := by decide +kernel

private def box22839_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram1_left.bind (run row22839Orientation.signs 11 0x54bab465a574654054bab465a5745064a74343516540))).map Grid.toRows)
private def box22839_1_gram2_run0 : Option (Grid 12) := box22839_1_gram2_run0Rows.map Grid.ofRows
private theorem box22839_1_gram2_run0_eq : (box22839_1_gram1_left.bind (run row22839Orientation.signs 11 0x54bab465a574654054bab465a5745064a74343516540)) = box22839_1_gram2_run0 := by decide +kernel

private theorem box22839_1_gram2_run : box22839_1_gram1_left.bind (run row22839Orientation.signs 11 0x54bab465a574654054bab465a5745064a74343516540) = box22839_1_gram2_run0 :=
  box22839_1_gram2_run0_eq

def box22839_1_gram2 : Tree 12 := .close 11 0x54bab465a574654054bab465a5745064a74343516540
private theorem box22839_1_gram2_checked : box22839_1_gram2.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box22839_1_gram2_run (by decide +kernel)

private theorem box22839_1_gram3_run : box22839_1_gram1_right.bind (run row22839Orientation.signs 0 0x0) = box22839_1_gram1_right :=
  run_from_zero row22839Orientation.signs 0 box22839_1_gram1_right

private def box22839_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram1_right 0 0 0 5 (161330786046403) false).map Grid.toRows)
private def box22839_1_gram3_left : Option (Grid 12) := box22839_1_gram3_leftRows.map Grid.ofRows
private theorem box22839_1_gram3_left_eq : splitChild? row22839Orientation.signs box22839_1_gram1_right 0 0 0 5 (161330786046403) false = box22839_1_gram3_left := by decide +kernel

private def box22839_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram1_right 0 0 0 5 (161330786046403) true).map Grid.toRows)
private def box22839_1_gram3_right : Option (Grid 12) := box22839_1_gram3_rightRows.map Grid.ofRows
private theorem box22839_1_gram3_right_eq : splitChild? row22839Orientation.signs box22839_1_gram1_right 0 0 0 5 (161330786046403) true = box22839_1_gram3_right := by decide +kernel

private def box22839_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram3_left.bind (run row22839Orientation.signs 32 0xa6b5a674a5747654a753764275327351649054604260654053103210a5b6a6b5a674a573a74360527642753273514351405142315021649042602150654021305320321073856052435185315021215065405310))).map Grid.toRows)
private def box22839_1_gram4_run0 : Option (Grid 12) := box22839_1_gram4_run0Rows.map Grid.ofRows
private theorem box22839_1_gram4_run0_eq : (box22839_1_gram3_left.bind (run row22839Orientation.signs 32 0xa6b5a674a5747654a753764275327351649054604260654053103210a5b6a6b5a674a573a74360527642753273514351405142315021649042602150654021305320321073856052435185315021215065405310)) = box22839_1_gram4_run0 := by decide +kernel

private def box22839_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram4_run0.bind (run row22839Orientation.signs 10 0xa6b5a674a5747654a75376427532735164905460))).map Grid.toRows)
private def box22839_1_gram4_run32 : Option (Grid 12) := box22839_1_gram4_run32Rows.map Grid.ofRows
private theorem box22839_1_gram4_run32_eq : (box22839_1_gram4_run0.bind (run row22839Orientation.signs 10 0xa6b5a674a5747654a75376427532735164905460)) = box22839_1_gram4_run32 := by decide +kernel

private theorem box22839_1_gram4_run : box22839_1_gram3_left.bind (run row22839Orientation.signs 42 0xa6b5a674a5747654a753764275327351649054604260654053103210a5b6a6b5a674a573a74360527642753273514351405142315021649042602150654021305320321073856052435185315021215065405310) = box22839_1_gram4_run32 :=
  run_from_eq row22839Orientation.signs 32 10 0xa6b5a674a5747654a753764275327351649054604260654053103210a5b6a6b5a674a573a74360527642753273514351405142315021649042602150654021305320321073856052435185315021215065405310 box22839_1_gram4_run0_eq (box22839_1_gram4_run32_eq)

def box22839_1_gram4 : Tree 12 := .close 42 0xa6b5a674a5747654a753764275327351649054604260654053103210a5b6a6b5a674a573a74360527642753273514351405142315021649042602150654021305320321073856052435185315021215065405310
private theorem box22839_1_gram4_checked : box22839_1_gram4.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box22839_1_gram4_run (by decide +kernel)

private theorem box22839_1_gram5_run : box22839_1_gram3_right.bind (run row22839Orientation.signs 0 0x0) = box22839_1_gram3_right :=
  run_from_zero row22839Orientation.signs 0 box22839_1_gram3_right

private def box22839_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram3_right 0 0 4 5 (88874764824676) false).map Grid.toRows)
private def box22839_1_gram5_left : Option (Grid 12) := box22839_1_gram5_leftRows.map Grid.ofRows
private theorem box22839_1_gram5_left_eq : splitChild? row22839Orientation.signs box22839_1_gram3_right 0 0 4 5 (88874764824676) false = box22839_1_gram5_left := by decide +kernel

private def box22839_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram3_right 0 0 4 5 (88874764824676) true).map Grid.toRows)
private def box22839_1_gram5_right : Option (Grid 12) := box22839_1_gram5_rightRows.map Grid.ofRows
private theorem box22839_1_gram5_right_eq : splitChild? row22839Orientation.signs box22839_1_gram3_right 0 0 4 5 (88874764824676) true = box22839_1_gram5_right := by decide +kernel

private def box22839_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram5_left.bind (run row22839Orientation.signs 2 0x64904051))).map Grid.toRows)
private def box22839_1_gram6_run0 : Option (Grid 12) := box22839_1_gram6_run0Rows.map Grid.ofRows
private theorem box22839_1_gram6_run0_eq : (box22839_1_gram5_left.bind (run row22839Orientation.signs 2 0x64904051)) = box22839_1_gram6_run0 := by decide +kernel

private theorem box22839_1_gram6_run : box22839_1_gram5_left.bind (run row22839Orientation.signs 2 0x64904051) = box22839_1_gram6_run0 :=
  box22839_1_gram6_run0_eq

private def box22839_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram6_run0 0 0 0 5 (182928770499391) false).map Grid.toRows)
private def box22839_1_gram6_left : Option (Grid 12) := box22839_1_gram6_leftRows.map Grid.ofRows
private theorem box22839_1_gram6_left_eq : splitChild? row22839Orientation.signs box22839_1_gram6_run0 0 0 0 5 (182928770499391) false = box22839_1_gram6_left := by decide +kernel

private def box22839_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram6_run0 0 0 0 5 (182928770499391) true).map Grid.toRows)
private def box22839_1_gram6_right : Option (Grid 12) := box22839_1_gram6_rightRows.map Grid.ofRows
private theorem box22839_1_gram6_right_eq : splitChild? row22839Orientation.signs box22839_1_gram6_run0 0 0 0 5 (182928770499391) true = box22839_1_gram6_right := by decide +kernel

private def box22839_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram6_left.bind (run row22839Orientation.signs 7 0x54bab465a574a743435165405310))).map Grid.toRows)
private def box22839_1_gram7_run0 : Option (Grid 12) := box22839_1_gram7_run0Rows.map Grid.ofRows
private theorem box22839_1_gram7_run0_eq : (box22839_1_gram6_left.bind (run row22839Orientation.signs 7 0x54bab465a574a743435165405310)) = box22839_1_gram7_run0 := by decide +kernel

private theorem box22839_1_gram7_run : box22839_1_gram6_left.bind (run row22839Orientation.signs 7 0x54bab465a574a743435165405310) = box22839_1_gram7_run0 :=
  box22839_1_gram7_run0_eq

def box22839_1_gram7 : Tree 12 := .close 7 0x54bab465a574a743435165405310
private theorem box22839_1_gram7_checked : box22839_1_gram7.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box22839_1_gram7_run (by decide +kernel)

private def box22839_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram6_right.bind (run row22839Orientation.signs 15 0x54baa574a78484bab895b960b460b054b06260529540b465b26540516540))).map Grid.toRows)
private def box22839_1_gram8_run0 : Option (Grid 12) := box22839_1_gram8_run0Rows.map Grid.ofRows
private theorem box22839_1_gram8_run0_eq : (box22839_1_gram6_right.bind (run row22839Orientation.signs 15 0x54baa574a78484bab895b960b460b054b06260529540b465b26540516540)) = box22839_1_gram8_run0 := by decide +kernel

private theorem box22839_1_gram8_run : box22839_1_gram6_right.bind (run row22839Orientation.signs 15 0x54baa574a78484bab895b960b460b054b06260529540b465b26540516540) = box22839_1_gram8_run0 :=
  box22839_1_gram8_run0_eq

def box22839_1_gram8 : Tree 12 := .close 15 0x54baa574a78484bab895b960b460b054b06260529540b465b26540516540
private theorem box22839_1_gram8_checked : box22839_1_gram8.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box22839_1_gram8_run (by decide +kernel)

def box22839_1_gram6 : Tree 12 := .split 2 0x64904051 0 5 (182928770499391) box22839_1_gram7 box22839_1_gram8
private theorem box22839_1_gram6_checked : box22839_1_gram6.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box22839_1_gram6_run box22839_1_gram6_left_eq box22839_1_gram6_right_eq box22839_1_gram7_checked box22839_1_gram8_checked

private def box22839_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram5_right.bind (run row22839Orientation.signs 1 0x4051))).map Grid.toRows)
private def box22839_1_gram9_run0 : Option (Grid 12) := box22839_1_gram9_run0Rows.map Grid.ofRows
private theorem box22839_1_gram9_run0_eq : (box22839_1_gram5_right.bind (run row22839Orientation.signs 1 0x4051)) = box22839_1_gram9_run0 := by decide +kernel

private theorem box22839_1_gram9_run : box22839_1_gram5_right.bind (run row22839Orientation.signs 1 0x4051) = box22839_1_gram9_run0 :=
  box22839_1_gram9_run0_eq

private def box22839_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram9_run0 0 0 0 5 (182928770499391) false).map Grid.toRows)
private def box22839_1_gram9_left : Option (Grid 12) := box22839_1_gram9_leftRows.map Grid.ofRows
private theorem box22839_1_gram9_left_eq : splitChild? row22839Orientation.signs box22839_1_gram9_run0 0 0 0 5 (182928770499391) false = box22839_1_gram9_left := by decide +kernel

private def box22839_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram9_run0 0 0 0 5 (182928770499391) true).map Grid.toRows)
private def box22839_1_gram9_right : Option (Grid 12) := box22839_1_gram9_rightRows.map Grid.ofRows
private theorem box22839_1_gram9_right_eq : splitChild? row22839Orientation.signs box22839_1_gram9_run0 0 0 0 5 (182928770499391) true = box22839_1_gram9_right := by decide +kernel

private def box22839_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram9_left.bind (run row22839Orientation.signs 32 0x54baa587b485b8a4a78485748541b46084bab895b054b8906490b960b460b054b06260526490954065408475b465b26560527532735180514051853165405310))).map Grid.toRows)
private def box22839_1_gram10_run0 : Option (Grid 12) := box22839_1_gram10_run0Rows.map Grid.ofRows
private theorem box22839_1_gram10_run0_eq : (box22839_1_gram9_left.bind (run row22839Orientation.signs 32 0x54baa587b485b8a4a78485748541b46084bab895b054b8906490b960b460b054b06260526490954065408475b465b26560527532735180514051853165405310)) = box22839_1_gram10_run0 := by decide +kernel

private theorem box22839_1_gram10_run : box22839_1_gram9_left.bind (run row22839Orientation.signs 32 0x54baa587b485b8a4a78485748541b46084bab895b054b8906490b960b460b054b06260526490954065408475b465b26560527532735180514051853165405310) = box22839_1_gram10_run0 :=
  box22839_1_gram10_run0_eq

def box22839_1_gram10 : Tree 12 := .close 32 0x54baa587b485b8a4a78485748541b46084bab895b054b8906490b960b460b054b06260526490954065408475b465b26560527532735180514051853165405310
private theorem box22839_1_gram10_checked : box22839_1_gram10.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box22839_1_gram10_run (by decide +kernel)

private def box22839_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram9_right.bind (run row22839Orientation.signs 1 0x4051))).map Grid.toRows)
private def box22839_1_gram11_run0 : Option (Grid 12) := box22839_1_gram11_run0Rows.map Grid.ofRows
private theorem box22839_1_gram11_run0_eq : (box22839_1_gram9_right.bind (run row22839Orientation.signs 1 0x4051)) = box22839_1_gram11_run0 := by decide +kernel

private theorem box22839_1_gram11_run : box22839_1_gram9_right.bind (run row22839Orientation.signs 1 0x4051) = box22839_1_gram11_run0 :=
  box22839_1_gram11_run0_eq

private def box22839_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram11_run0 0 0 4 5 (100439963837446) false).map Grid.toRows)
private def box22839_1_gram11_left : Option (Grid 12) := box22839_1_gram11_leftRows.map Grid.ofRows
private theorem box22839_1_gram11_left_eq : splitChild? row22839Orientation.signs box22839_1_gram11_run0 0 0 4 5 (100439963837446) false = box22839_1_gram11_left := by decide +kernel

private def box22839_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram11_run0 0 0 4 5 (100439963837446) true).map Grid.toRows)
private def box22839_1_gram11_right : Option (Grid 12) := box22839_1_gram11_rightRows.map Grid.ofRows
private theorem box22839_1_gram11_right_eq : splitChild? row22839Orientation.signs box22839_1_gram11_run0 0 0 4 5 (100439963837446) true = box22839_1_gram11_right := by decide +kernel

private def box22839_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram11_left.bind (run row22839Orientation.signs 16 0x54baa587a7848574854184bab895b960b460b054b062b465b265405195406540))).map Grid.toRows)
private def box22839_1_gram12_run0 : Option (Grid 12) := box22839_1_gram12_run0Rows.map Grid.ofRows
private theorem box22839_1_gram12_run0_eq : (box22839_1_gram11_left.bind (run row22839Orientation.signs 16 0x54baa587a7848574854184bab895b960b460b054b062b465b265405195406540)) = box22839_1_gram12_run0 := by decide +kernel

private theorem box22839_1_gram12_run : box22839_1_gram11_left.bind (run row22839Orientation.signs 16 0x54baa587a7848574854184bab895b960b460b054b062b465b265405195406540) = box22839_1_gram12_run0 :=
  box22839_1_gram12_run0_eq

def box22839_1_gram12 : Tree 12 := .close 16 0x54baa587a7848574854184bab895b960b460b054b062b465b265405195406540
private theorem box22839_1_gram12_checked : box22839_1_gram12.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box22839_1_gram12_run (by decide +kernel)

private def box22839_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram11_right.bind (run row22839Orientation.signs 5 0xb2656540649071544051))).map Grid.toRows)
private def box22839_1_gram13_run0 : Option (Grid 12) := box22839_1_gram13_run0Rows.map Grid.ofRows
private theorem box22839_1_gram13_run0_eq : (box22839_1_gram11_right.bind (run row22839Orientation.signs 5 0xb2656540649071544051)) = box22839_1_gram13_run0 := by decide +kernel

private theorem box22839_1_gram13_run : box22839_1_gram11_right.bind (run row22839Orientation.signs 5 0xb2656540649071544051) = box22839_1_gram13_run0 :=
  box22839_1_gram13_run0_eq

private def box22839_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram13_run0 0 0 0 5 (193727762725885) false).map Grid.toRows)
private def box22839_1_gram13_left : Option (Grid 12) := box22839_1_gram13_leftRows.map Grid.ofRows
private theorem box22839_1_gram13_left_eq : splitChild? row22839Orientation.signs box22839_1_gram13_run0 0 0 0 5 (193727762725885) false = box22839_1_gram13_left := by decide +kernel

private def box22839_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram13_run0 0 0 0 5 (193727762725885) true).map Grid.toRows)
private def box22839_1_gram13_right : Option (Grid 12) := box22839_1_gram13_rightRows.map Grid.ofRows
private theorem box22839_1_gram13_right_eq : splitChild? row22839Orientation.signs box22839_1_gram13_run0 0 0 0 5 (193727762725885) true = box22839_1_gram13_right := by decide +kernel

private def box22839_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram13_left.bind (run row22839Orientation.signs 23 0x8043438280424281824084bab895425385328271b960b4603210b054b06260524351805140512150954065405310))).map Grid.toRows)
private def box22839_1_gram14_run0 : Option (Grid 12) := box22839_1_gram14_run0Rows.map Grid.ofRows
private theorem box22839_1_gram14_run0_eq : (box22839_1_gram13_left.bind (run row22839Orientation.signs 23 0x8043438280424281824084bab895425385328271b960b4603210b054b06260524351805140512150954065405310)) = box22839_1_gram14_run0 := by decide +kernel

private theorem box22839_1_gram14_run : box22839_1_gram13_left.bind (run row22839Orientation.signs 23 0x8043438280424281824084bab895425385328271b960b4603210b054b06260524351805140512150954065405310) = box22839_1_gram14_run0 :=
  box22839_1_gram14_run0_eq

def box22839_1_gram14 : Tree 12 := .close 23 0x8043438280424281824084bab895425385328271b960b4603210b054b06260524351805140512150954065405310
private theorem box22839_1_gram14_checked : box22839_1_gram14.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box22839_1_gram14_run (by decide +kernel)

private def box22839_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram13_right.bind (run row22839Orientation.signs 32 0x854185ba84baa5b9a5b6a6b5b895b8a4a532853284328271b960b46084303210a398b095a674a274b05442532153a243b06260527642802164903210b9a6a795b265a6749754425321538271954065403210a7952153605276428032827143514051425032502150954065405310))).map Grid.toRows)
private def box22839_1_gram15_run0 : Option (Grid 12) := box22839_1_gram15_run0Rows.map Grid.ofRows
private theorem box22839_1_gram15_run0_eq : (box22839_1_gram13_right.bind (run row22839Orientation.signs 32 0x854185ba84baa5b9a5b6a6b5b895b8a4a532853284328271b960b46084303210a398b095a674a274b05442532153a243b06260527642802164903210b9a6a795b265a6749754425321538271954065403210a7952153605276428032827143514051425032502150954065405310)) = box22839_1_gram15_run0 := by decide +kernel

private def box22839_1_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram15_run0.bind (run row22839Orientation.signs 23 0x854185ba84baa5b9a5b6a6b5b895b8a4a532853284328271b960b46084303210a398b095a674a274b05442532153))).map Grid.toRows)
private def box22839_1_gram15_run32 : Option (Grid 12) := box22839_1_gram15_run32Rows.map Grid.ofRows
private theorem box22839_1_gram15_run32_eq : (box22839_1_gram15_run0.bind (run row22839Orientation.signs 23 0x854185ba84baa5b9a5b6a6b5b895b8a4a532853284328271b960b46084303210a398b095a674a274b05442532153)) = box22839_1_gram15_run32 := by decide +kernel

private theorem box22839_1_gram15_run : box22839_1_gram13_right.bind (run row22839Orientation.signs 55 0x854185ba84baa5b9a5b6a6b5b895b8a4a532853284328271b960b46084303210a398b095a674a274b05442532153a243b06260527642802164903210b9a6a795b265a6749754425321538271954065403210a7952153605276428032827143514051425032502150954065405310) = box22839_1_gram15_run32 :=
  run_from_eq row22839Orientation.signs 32 23 0x854185ba84baa5b9a5b6a6b5b895b8a4a532853284328271b960b46084303210a398b095a674a274b05442532153a243b06260527642802164903210b9a6a795b265a6749754425321538271954065403210a7952153605276428032827143514051425032502150954065405310 box22839_1_gram15_run0_eq (box22839_1_gram15_run32_eq)

def box22839_1_gram15 : Tree 12 := .close 55 0x854185ba84baa5b9a5b6a6b5b895b8a4a532853284328271b960b46084303210a398b095a674a274b05442532153a243b06260527642802164903210b9a6a795b265a6749754425321538271954065403210a7952153605276428032827143514051425032502150954065405310
private theorem box22839_1_gram15_checked : box22839_1_gram15.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box22839_1_gram15_run (by decide +kernel)

def box22839_1_gram13 : Tree 12 := .split 5 0xb2656540649071544051 0 5 (193727762725885) box22839_1_gram14 box22839_1_gram15
private theorem box22839_1_gram13_checked : box22839_1_gram13.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box22839_1_gram13_run box22839_1_gram13_left_eq box22839_1_gram13_right_eq box22839_1_gram14_checked box22839_1_gram15_checked

def box22839_1_gram11 : Tree 12 := .split 1 0x4051 4 5 (100439963837446) box22839_1_gram12 box22839_1_gram13
private theorem box22839_1_gram11_checked : box22839_1_gram11.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box22839_1_gram11_run box22839_1_gram11_left_eq box22839_1_gram11_right_eq box22839_1_gram12_checked box22839_1_gram13_checked

def box22839_1_gram9 : Tree 12 := .split 1 0x4051 0 5 (182928770499391) box22839_1_gram10 box22839_1_gram11
private theorem box22839_1_gram9_checked : box22839_1_gram9.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box22839_1_gram9_run box22839_1_gram9_left_eq box22839_1_gram9_right_eq box22839_1_gram10_checked box22839_1_gram11_checked

def box22839_1_gram5 : Tree 12 := .split 0 0x0 4 5 (88874764824676) box22839_1_gram6 box22839_1_gram9
private theorem box22839_1_gram5_checked : box22839_1_gram5.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box22839_1_gram5_run box22839_1_gram5_left_eq box22839_1_gram5_right_eq box22839_1_gram6_checked box22839_1_gram9_checked

def box22839_1_gram3 : Tree 12 := .split 0 0x0 0 5 (161330786046403) box22839_1_gram4 box22839_1_gram5
private theorem box22839_1_gram3_checked : box22839_1_gram3.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box22839_1_gram3_run box22839_1_gram3_left_eq box22839_1_gram3_right_eq box22839_1_gram4_checked box22839_1_gram5_checked

def box22839_1_gram1 : Tree 12 := .split 18 0x502121303210215332109564213032102153654021303210215321303210215321303210 4 5 (65744366799136) box22839_1_gram2 box22839_1_gram3
theorem box22839_1_gram1_checked : box22839_1_gram1.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box22839_1_gram1_run box22839_1_gram1_left_eq box22839_1_gram1_right_eq box22839_1_gram2_checked box22839_1_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
