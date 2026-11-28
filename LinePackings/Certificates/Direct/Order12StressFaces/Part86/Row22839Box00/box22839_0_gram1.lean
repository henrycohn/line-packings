module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box00.Bounds

/-! # Gram checks for row 22839 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram0_left.bind (run row22839Orientation.signs 14 0x50212130321095642153213032102153654021303210215321303210))).map Grid.toRows)
private def box22839_0_gram1_run0 : Option (Grid 12) := box22839_0_gram1_run0Rows.map Grid.ofRows
private theorem box22839_0_gram1_run0_eq : (box22839_0_gram0_left.bind (run row22839Orientation.signs 14 0x50212130321095642153213032102153654021303210215321303210)) = box22839_0_gram1_run0 := by decide +kernel

private theorem box22839_0_gram1_run : box22839_0_gram0_left.bind (run row22839Orientation.signs 14 0x50212130321095642153213032102153654021303210215321303210) = box22839_0_gram1_run0 :=
  box22839_0_gram1_run0_eq

private def box22839_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram1_run0 0 0 4 5 (64902393225976) false).map Grid.toRows)
private def box22839_0_gram1_left : Option (Grid 12) := box22839_0_gram1_leftRows.map Grid.ofRows
private theorem box22839_0_gram1_left_eq : splitChild? row22839Orientation.signs box22839_0_gram1_run0 0 0 4 5 (64902393225976) false = box22839_0_gram1_left := by decide +kernel

private def box22839_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram1_run0 0 0 4 5 (64902393225976) true).map Grid.toRows)
private def box22839_0_gram1_right : Option (Grid 12) := box22839_0_gram1_rightRows.map Grid.ofRows
private theorem box22839_0_gram1_right_eq : splitChild? row22839Orientation.signs box22839_0_gram1_run0 0 0 4 5 (64902393225976) true = box22839_0_gram1_right := by decide +kernel

private def box22839_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram1_left.bind (run row22839Orientation.signs 8 0x54bab46554bab465a574a74343516540))).map Grid.toRows)
private def box22839_0_gram2_run0 : Option (Grid 12) := box22839_0_gram2_run0Rows.map Grid.ofRows
private theorem box22839_0_gram2_run0_eq : (box22839_0_gram1_left.bind (run row22839Orientation.signs 8 0x54bab46554bab465a574a74343516540)) = box22839_0_gram2_run0 := by decide +kernel

private theorem box22839_0_gram2_run : box22839_0_gram1_left.bind (run row22839Orientation.signs 8 0x54bab46554bab465a574a74343516540) = box22839_0_gram2_run0 :=
  box22839_0_gram2_run0_eq

def box22839_0_gram2 : Tree 12 := .close 8 0x54bab46554bab465a574a74343516540
private theorem box22839_0_gram2_checked : box22839_0_gram2.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box22839_0_gram2_run (by decide +kernel)

private theorem box22839_0_gram3_run : box22839_0_gram1_right.bind (run row22839Orientation.signs 0 0x0) = box22839_0_gram1_right :=
  run_from_zero row22839Orientation.signs 0 box22839_0_gram1_right

private def box22839_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram1_right 0 0 0 5 (160921300411226) false).map Grid.toRows)
private def box22839_0_gram3_left : Option (Grid 12) := box22839_0_gram3_leftRows.map Grid.ofRows
private theorem box22839_0_gram3_left_eq : splitChild? row22839Orientation.signs box22839_0_gram1_right 0 0 0 5 (160921300411226) false = box22839_0_gram3_left := by decide +kernel

private def box22839_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram1_right 0 0 0 5 (160921300411226) true).map Grid.toRows)
private def box22839_0_gram3_right : Option (Grid 12) := box22839_0_gram3_rightRows.map Grid.ofRows
private theorem box22839_0_gram3_right_eq : splitChild? row22839Orientation.signs box22839_0_gram1_right 0 0 0 5 (160921300411226) true = box22839_0_gram3_right := by decide +kernel

private def box22839_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram3_left.bind (run row22839Orientation.signs 32 0xb4a5b465a574a7537532735164905460654053103210a5b6a6b5a674a573a743605276427532735143514051423150216490546042602150654021305320321073856052435185315021215065405310))).map Grid.toRows)
private def box22839_0_gram4_run0 : Option (Grid 12) := box22839_0_gram4_run0Rows.map Grid.ofRows
private theorem box22839_0_gram4_run0_eq : (box22839_0_gram3_left.bind (run row22839Orientation.signs 32 0xb4a5b465a574a7537532735164905460654053103210a5b6a6b5a674a573a743605276427532735143514051423150216490546042602150654021305320321073856052435185315021215065405310)) = box22839_0_gram4_run0 := by decide +kernel

private def box22839_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram4_run0.bind (run row22839Orientation.signs 8 0xb4a5b465a574a7537532735164905460))).map Grid.toRows)
private def box22839_0_gram4_run32 : Option (Grid 12) := box22839_0_gram4_run32Rows.map Grid.ofRows
private theorem box22839_0_gram4_run32_eq : (box22839_0_gram4_run0.bind (run row22839Orientation.signs 8 0xb4a5b465a574a7537532735164905460)) = box22839_0_gram4_run32 := by decide +kernel

private theorem box22839_0_gram4_run : box22839_0_gram3_left.bind (run row22839Orientation.signs 40 0xb4a5b465a574a7537532735164905460654053103210a5b6a6b5a674a573a743605276427532735143514051423150216490546042602150654021305320321073856052435185315021215065405310) = box22839_0_gram4_run32 :=
  run_from_eq row22839Orientation.signs 32 8 0xb4a5b465a574a7537532735164905460654053103210a5b6a6b5a674a573a743605276427532735143514051423150216490546042602150654021305320321073856052435185315021215065405310 box22839_0_gram4_run0_eq (box22839_0_gram4_run32_eq)

def box22839_0_gram4 : Tree 12 := .close 40 0xb4a5b465a574a7537532735164905460654053103210a5b6a6b5a674a573a743605276427532735143514051423150216490546042602150654021305320321073856052435185315021215065405310
private theorem box22839_0_gram4_checked : box22839_0_gram4.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box22839_0_gram4_run (by decide +kernel)

private theorem box22839_0_gram5_run : box22839_0_gram3_right.bind (run row22839Orientation.signs 0 0x0) = box22839_0_gram3_right :=
  run_from_zero row22839Orientation.signs 0 box22839_0_gram3_right

private def box22839_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram3_right 0 0 4 5 (88111547529221) false).map Grid.toRows)
private def box22839_0_gram5_left : Option (Grid 12) := box22839_0_gram5_leftRows.map Grid.ofRows
private theorem box22839_0_gram5_left_eq : splitChild? row22839Orientation.signs box22839_0_gram3_right 0 0 4 5 (88111547529221) false = box22839_0_gram5_left := by decide +kernel

private def box22839_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram3_right 0 0 4 5 (88111547529221) true).map Grid.toRows)
private def box22839_0_gram5_right : Option (Grid 12) := box22839_0_gram5_rightRows.map Grid.ofRows
private theorem box22839_0_gram5_right_eq : splitChild? row22839Orientation.signs box22839_0_gram3_right 0 0 4 5 (88111547529221) true = box22839_0_gram5_right := by decide +kernel

private def box22839_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram5_left.bind (run row22839Orientation.signs 5 0xb062b465b26565404051))).map Grid.toRows)
private def box22839_0_gram6_run0 : Option (Grid 12) := box22839_0_gram6_run0Rows.map Grid.ofRows
private theorem box22839_0_gram6_run0_eq : (box22839_0_gram5_left.bind (run row22839Orientation.signs 5 0xb062b465b26565404051)) = box22839_0_gram6_run0 := by decide +kernel

private theorem box22839_0_gram6_run : box22839_0_gram5_left.bind (run row22839Orientation.signs 5 0xb062b465b26565404051) = box22839_0_gram6_run0 :=
  box22839_0_gram6_run0_eq

private def box22839_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram6_run0 0 0 0 5 (182539309728336) false).map Grid.toRows)
private def box22839_0_gram6_left : Option (Grid 12) := box22839_0_gram6_leftRows.map Grid.ofRows
private theorem box22839_0_gram6_left_eq : splitChild? row22839Orientation.signs box22839_0_gram6_run0 0 0 0 5 (182539309728336) false = box22839_0_gram6_left := by decide +kernel

private def box22839_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram6_run0 0 0 0 5 (182539309728336) true).map Grid.toRows)
private def box22839_0_gram6_right : Option (Grid 12) := box22839_0_gram6_rightRows.map Grid.ofRows
private theorem box22839_0_gram6_right_eq : splitChild? row22839Orientation.signs box22839_0_gram6_run0 0 0 0 5 (182539309728336) true = box22839_0_gram6_right := by decide +kernel

private def box22839_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram6_left.bind (run row22839Orientation.signs 9 0x54bab465a574a573a7437351435165405310))).map Grid.toRows)
private def box22839_0_gram7_run0 : Option (Grid 12) := box22839_0_gram7_run0Rows.map Grid.ofRows
private theorem box22839_0_gram7_run0_eq : (box22839_0_gram6_left.bind (run row22839Orientation.signs 9 0x54bab465a574a573a7437351435165405310)) = box22839_0_gram7_run0 := by decide +kernel

private theorem box22839_0_gram7_run : box22839_0_gram6_left.bind (run row22839Orientation.signs 9 0x54bab465a574a573a7437351435165405310) = box22839_0_gram7_run0 :=
  box22839_0_gram7_run0_eq

def box22839_0_gram7 : Tree 12 := .close 9 0x54bab465a574a573a7437351435165405310
private theorem box22839_0_gram7_checked : box22839_0_gram7.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box22839_0_gram7_run (by decide +kernel)

private def box22839_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram6_right.bind (run row22839Orientation.signs 20 0xa5b9a5b6a6b5a674a5747642a78484bab895b96042606540b0546490b46042509540b05460524051))).map Grid.toRows)
private def box22839_0_gram8_run0 : Option (Grid 12) := box22839_0_gram8_run0Rows.map Grid.ofRows
private theorem box22839_0_gram8_run0_eq : (box22839_0_gram6_right.bind (run row22839Orientation.signs 20 0xa5b9a5b6a6b5a674a5747642a78484bab895b96042606540b0546490b46042509540b05460524051)) = box22839_0_gram8_run0 := by decide +kernel

private theorem box22839_0_gram8_run : box22839_0_gram6_right.bind (run row22839Orientation.signs 20 0xa5b9a5b6a6b5a674a5747642a78484bab895b96042606540b0546490b46042509540b05460524051) = box22839_0_gram8_run0 :=
  box22839_0_gram8_run0_eq

def box22839_0_gram8 : Tree 12 := .close 20 0xa5b9a5b6a6b5a674a5747642a78484bab895b96042606540b0546490b46042509540b05460524051
private theorem box22839_0_gram8_checked : box22839_0_gram8.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box22839_0_gram8_run (by decide +kernel)

def box22839_0_gram6 : Tree 12 := .split 5 0xb062b465b26565404051 0 5 (182539309728336) box22839_0_gram7 box22839_0_gram8
private theorem box22839_0_gram6_checked : box22839_0_gram6.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box22839_0_gram6_run box22839_0_gram6_left_eq box22839_0_gram6_right_eq box22839_0_gram7_checked box22839_0_gram8_checked

private def box22839_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram5_right.bind (run row22839Orientation.signs 2 0x64904051))).map Grid.toRows)
private def box22839_0_gram9_run0 : Option (Grid 12) := box22839_0_gram9_run0Rows.map Grid.ofRows
private theorem box22839_0_gram9_run0_eq : (box22839_0_gram5_right.bind (run row22839Orientation.signs 2 0x64904051)) = box22839_0_gram9_run0 := by decide +kernel

private theorem box22839_0_gram9_run : box22839_0_gram5_right.bind (run row22839Orientation.signs 2 0x64904051) = box22839_0_gram9_run0 :=
  box22839_0_gram9_run0_eq

private def box22839_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram9_run0 0 0 0 5 (182539309728336) false).map Grid.toRows)
private def box22839_0_gram9_left : Option (Grid 12) := box22839_0_gram9_leftRows.map Grid.ofRows
private theorem box22839_0_gram9_left_eq : splitChild? row22839Orientation.signs box22839_0_gram9_run0 0 0 0 5 (182539309728336) false = box22839_0_gram9_left := by decide +kernel

private def box22839_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram9_run0 0 0 0 5 (182539309728336) true).map Grid.toRows)
private def box22839_0_gram9_right : Option (Grid 12) := box22839_0_gram9_rightRows.map Grid.ofRows
private theorem box22839_0_gram9_right_eq : splitChild? row22839Orientation.signs box22839_0_gram9_run0 0 0 0 5 (182539309728336) true = box22839_0_gram9_right := by decide +kernel

private def box22839_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram9_left.bind (run row22839Orientation.signs 32 0x41b5b485b1858475b175b8a4b7a4a7848574b8548541b46084bab895b054b8906490b9609560b4608475b054b0526052649095406540b465b26560524051853165405310))).map Grid.toRows)
private def box22839_0_gram10_run0 : Option (Grid 12) := box22839_0_gram10_run0Rows.map Grid.ofRows
private theorem box22839_0_gram10_run0_eq : (box22839_0_gram9_left.bind (run row22839Orientation.signs 32 0x41b5b485b1858475b175b8a4b7a4a7848574b8548541b46084bab895b054b8906490b9609560b4608475b054b0526052649095406540b465b26560524051853165405310)) = box22839_0_gram10_run0 := by decide +kernel

private def box22839_0_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram10_run0.bind (run row22839Orientation.signs 2 0x41b5b485))).map Grid.toRows)
private def box22839_0_gram10_run32 : Option (Grid 12) := box22839_0_gram10_run32Rows.map Grid.ofRows
private theorem box22839_0_gram10_run32_eq : (box22839_0_gram10_run0.bind (run row22839Orientation.signs 2 0x41b5b485)) = box22839_0_gram10_run32 := by decide +kernel

private theorem box22839_0_gram10_run : box22839_0_gram9_left.bind (run row22839Orientation.signs 34 0x41b5b485b1858475b175b8a4b7a4a7848574b8548541b46084bab895b054b8906490b9609560b4608475b054b0526052649095406540b465b26560524051853165405310) = box22839_0_gram10_run32 :=
  run_from_eq row22839Orientation.signs 32 2 0x41b5b485b1858475b175b8a4b7a4a7848574b8548541b46084bab895b054b8906490b9609560b4608475b054b0526052649095406540b465b26560524051853165405310 box22839_0_gram10_run0_eq (box22839_0_gram10_run32_eq)

def box22839_0_gram10 : Tree 12 := .close 34 0x41b5b485b1858475b175b8a4b7a4a7848574b8548541b46084bab895b054b8906490b9609560b4608475b054b0526052649095406540b465b26560524051853165405310
private theorem box22839_0_gram10_checked : box22839_0_gram10.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box22839_0_gram10_run (by decide +kernel)

private def box22839_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram9_right.bind (run row22839Orientation.signs 6 0xb460b054b062b26565404051))).map Grid.toRows)
private def box22839_0_gram11_run0 : Option (Grid 12) := box22839_0_gram11_run0Rows.map Grid.ofRows
private theorem box22839_0_gram11_run0_eq : (box22839_0_gram9_right.bind (run row22839Orientation.signs 6 0xb460b054b062b26565404051)) = box22839_0_gram11_run0 := by decide +kernel

private theorem box22839_0_gram11_run : box22839_0_gram9_right.bind (run row22839Orientation.signs 6 0xb460b054b062b26565404051) = box22839_0_gram11_run0 :=
  box22839_0_gram11_run0_eq

private def box22839_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram11_run0 0 0 4 5 (99716124680843) false).map Grid.toRows)
private def box22839_0_gram11_left : Option (Grid 12) := box22839_0_gram11_leftRows.map Grid.ofRows
private theorem box22839_0_gram11_left_eq : splitChild? row22839Orientation.signs box22839_0_gram11_run0 0 0 4 5 (99716124680843) false = box22839_0_gram11_left := by decide +kernel

private def box22839_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram11_run0 0 0 4 5 (99716124680843) true).map Grid.toRows)
private def box22839_0_gram11_right : Option (Grid 12) := box22839_0_gram11_rightRows.map Grid.ofRows
private theorem box22839_0_gram11_right_eq : splitChild? row22839Orientation.signs box22839_0_gram11_run0 0 0 4 5 (99716124680843) true = box22839_0_gram11_right := by decide +kernel

private def box22839_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram11_left.bind (run row22839Orientation.signs 31 0x41b5b485b1858475b175b8a4b7a4a78475848574b8548541b46084bab895b05460526490b960b4606540b054b062605295408475b465b265715440516540))).map Grid.toRows)
private def box22839_0_gram12_run0 : Option (Grid 12) := box22839_0_gram12_run0Rows.map Grid.ofRows
private theorem box22839_0_gram12_run0_eq : (box22839_0_gram11_left.bind (run row22839Orientation.signs 31 0x41b5b485b1858475b175b8a4b7a4a78475848574b8548541b46084bab895b05460526490b960b4606540b054b062605295408475b465b265715440516540)) = box22839_0_gram12_run0 := by decide +kernel

private theorem box22839_0_gram12_run : box22839_0_gram11_left.bind (run row22839Orientation.signs 31 0x41b5b485b1858475b175b8a4b7a4a78475848574b8548541b46084bab895b05460526490b960b4606540b054b062605295408475b465b265715440516540) = box22839_0_gram12_run0 :=
  box22839_0_gram12_run0_eq

def box22839_0_gram12 : Tree 12 := .close 31 0x41b5b485b1858475b175b8a4b7a4a78475848574b8548541b46084bab895b05460526490b960b4606540b054b062605295408475b465b265715440516540
private theorem box22839_0_gram12_checked : box22839_0_gram12.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box22839_0_gram12_run (by decide +kernel)

private def box22839_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram11_right.bind (run row22839Orientation.signs 10 0xa795b465b2656540605297549540654071544051))).map Grid.toRows)
private def box22839_0_gram13_run0 : Option (Grid 12) := box22839_0_gram13_run0Rows.map Grid.ofRows
private theorem box22839_0_gram13_run0_eq : (box22839_0_gram11_right.bind (run row22839Orientation.signs 10 0xa795b465b2656540605297549540654071544051)) = box22839_0_gram13_run0 := by decide +kernel

private theorem box22839_0_gram13_run : box22839_0_gram11_right.bind (run row22839Orientation.signs 10 0xa795b465b2656540605297549540654071544051) = box22839_0_gram13_run0 :=
  box22839_0_gram13_run0_eq

private def box22839_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram13_run0 0 0 0 5 (193348314386891) false).map Grid.toRows)
private def box22839_0_gram13_left : Option (Grid 12) := box22839_0_gram13_leftRows.map Grid.ofRows
private theorem box22839_0_gram13_left_eq : splitChild? row22839Orientation.signs box22839_0_gram13_run0 0 0 0 5 (193348314386891) false = box22839_0_gram13_left := by decide +kernel

private def box22839_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram13_run0 0 0 0 5 (193348314386891) true).map Grid.toRows)
private def box22839_0_gram13_right : Option (Grid 12) := box22839_0_gram13_rightRows.map Grid.ofRows
private theorem box22839_0_gram13_right_eq : splitChild? row22839Orientation.signs box22839_0_gram13_run0 0 0 0 5 (193348314386891) true = box22839_0_gram13_right := by decide +kernel

private def box22839_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram13_left.bind (run row22839Orientation.signs 26 0x854185ba84baa5b9b895a5b4a5328532b960b46095403210a274b0544253a243b062605282714351405142503250215065405310))).map Grid.toRows)
private def box22839_0_gram14_run0 : Option (Grid 12) := box22839_0_gram14_run0Rows.map Grid.ofRows
private theorem box22839_0_gram14_run0_eq : (box22839_0_gram13_left.bind (run row22839Orientation.signs 26 0x854185ba84baa5b9b895a5b4a5328532b960b46095403210a274b0544253a243b062605282714351405142503250215065405310)) = box22839_0_gram14_run0 := by decide +kernel

private theorem box22839_0_gram14_run : box22839_0_gram13_left.bind (run row22839Orientation.signs 26 0x854185ba84baa5b9b895a5b4a5328532b960b46095403210a274b0544253a243b062605282714351405142503250215065405310) = box22839_0_gram14_run0 :=
  box22839_0_gram14_run0_eq

def box22839_0_gram14 : Tree 12 := .close 26 0x854185ba84baa5b9b895a5b4a5328532b960b46095403210a274b0544253a243b062605282714351405142503250215065405310
private theorem box22839_0_gram14_checked : box22839_0_gram14.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box22839_0_gram14_run (by decide +kernel)

private def box22839_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram13_right.bind (run row22839Orientation.signs 23 0x84bab4a8b895b8a4853284328271b960b460954084303210b05442532153b0626052803243514051325021505310))).map Grid.toRows)
private def box22839_0_gram15_run0 : Option (Grid 12) := box22839_0_gram15_run0Rows.map Grid.ofRows
private theorem box22839_0_gram15_run0_eq : (box22839_0_gram13_right.bind (run row22839Orientation.signs 23 0x84bab4a8b895b8a4853284328271b960b460954084303210b05442532153b0626052803243514051325021505310)) = box22839_0_gram15_run0 := by decide +kernel

private theorem box22839_0_gram15_run : box22839_0_gram13_right.bind (run row22839Orientation.signs 23 0x84bab4a8b895b8a4853284328271b960b460954084303210b05442532153b0626052803243514051325021505310) = box22839_0_gram15_run0 :=
  box22839_0_gram15_run0_eq

def box22839_0_gram15 : Tree 12 := .close 23 0x84bab4a8b895b8a4853284328271b960b460954084303210b05442532153b0626052803243514051325021505310
private theorem box22839_0_gram15_checked : box22839_0_gram15.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box22839_0_gram15_run (by decide +kernel)

def box22839_0_gram13 : Tree 12 := .split 10 0xa795b465b2656540605297549540654071544051 0 5 (193348314386891) box22839_0_gram14 box22839_0_gram15
private theorem box22839_0_gram13_checked : box22839_0_gram13.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box22839_0_gram13_run box22839_0_gram13_left_eq box22839_0_gram13_right_eq box22839_0_gram14_checked box22839_0_gram15_checked

def box22839_0_gram11 : Tree 12 := .split 6 0xb460b054b062b26565404051 4 5 (99716124680843) box22839_0_gram12 box22839_0_gram13
private theorem box22839_0_gram11_checked : box22839_0_gram11.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box22839_0_gram11_run box22839_0_gram11_left_eq box22839_0_gram11_right_eq box22839_0_gram12_checked box22839_0_gram13_checked

def box22839_0_gram9 : Tree 12 := .split 2 0x64904051 0 5 (182539309728336) box22839_0_gram10 box22839_0_gram11
private theorem box22839_0_gram9_checked : box22839_0_gram9.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box22839_0_gram9_run box22839_0_gram9_left_eq box22839_0_gram9_right_eq box22839_0_gram10_checked box22839_0_gram11_checked

def box22839_0_gram5 : Tree 12 := .split 0 0x0 4 5 (88111547529221) box22839_0_gram6 box22839_0_gram9
private theorem box22839_0_gram5_checked : box22839_0_gram5.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box22839_0_gram5_run box22839_0_gram5_left_eq box22839_0_gram5_right_eq box22839_0_gram6_checked box22839_0_gram9_checked

def box22839_0_gram3 : Tree 12 := .split 0 0x0 0 5 (160921300411226) box22839_0_gram4 box22839_0_gram5
private theorem box22839_0_gram3_checked : box22839_0_gram3.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box22839_0_gram3_run box22839_0_gram3_left_eq box22839_0_gram3_right_eq box22839_0_gram4_checked box22839_0_gram5_checked

def box22839_0_gram1 : Tree 12 := .split 14 0x50212130321095642153213032102153654021303210215321303210 4 5 (64902393225976) box22839_0_gram2 box22839_0_gram3
theorem box22839_0_gram1_checked : box22839_0_gram1.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box22839_0_gram1_run box22839_0_gram1_left_eq box22839_0_gram1_right_eq box22839_0_gram2_checked box22839_0_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
