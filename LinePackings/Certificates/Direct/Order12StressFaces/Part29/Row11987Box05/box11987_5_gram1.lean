module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box05.Bounds

/-! # Gram checks for row 11987 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11987_5_gram1_run : box11987_5_gram0_left.bind (run row11987Orientation.signs 0 0x0) = box11987_5_gram0_left :=
  run_from_zero row11987Orientation.signs 0 box11987_5_gram0_left

private def box11987_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_5_gram0_left 0 0 0 7 (114756288986714) false).map Grid.toRows)
private def box11987_5_gram1_left : Option (Grid 12) := box11987_5_gram1_leftRows.map Grid.ofRows
private theorem box11987_5_gram1_left_eq : splitChild? row11987Orientation.signs box11987_5_gram0_left 0 0 0 7 (114756288986714) false = box11987_5_gram1_left := by decide +kernel

private def box11987_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_5_gram0_left 0 0 0 7 (114756288986714) true).map Grid.toRows)
private def box11987_5_gram1_right : Option (Grid 12) := box11987_5_gram1_rightRows.map Grid.ofRows
private theorem box11987_5_gram1_right_eq : splitChild? row11987Orientation.signs box11987_5_gram0_left 0 0 0 7 (114756288986714) true = box11987_5_gram1_right := by decide +kernel

private def box11987_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_5_gram1_left.bind (run row11987Orientation.signs 1 0x4071))).map Grid.toRows)
private def box11987_5_gram2_run0 : Option (Grid 12) := box11987_5_gram2_run0Rows.map Grid.ofRows
private theorem box11987_5_gram2_run0_eq : (box11987_5_gram1_left.bind (run row11987Orientation.signs 1 0x4071)) = box11987_5_gram2_run0 := by decide +kernel

private theorem box11987_5_gram2_run : box11987_5_gram1_left.bind (run row11987Orientation.signs 1 0x4071) = box11987_5_gram2_run0 :=
  box11987_5_gram2_run0_eq

private def box11987_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_5_gram2_run0 0 0 0 5 (65738790323292) false).map Grid.toRows)
private def box11987_5_gram2_left : Option (Grid 12) := box11987_5_gram2_leftRows.map Grid.ofRows
private theorem box11987_5_gram2_left_eq : splitChild? row11987Orientation.signs box11987_5_gram2_run0 0 0 0 5 (65738790323292) false = box11987_5_gram2_left := by decide +kernel

private def box11987_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_5_gram2_run0 0 0 0 5 (65738790323292) true).map Grid.toRows)
private def box11987_5_gram2_right : Option (Grid 12) := box11987_5_gram2_rightRows.map Grid.ofRows
private theorem box11987_5_gram2_right_eq : splitChild? row11987Orientation.signs box11987_5_gram2_run0 0 0 0 5 (65738790323292) true = box11987_5_gram2_right := by decide +kernel

private def box11987_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_5_gram2_left.bind (run row11987Orientation.signs 1 0xb052))).map Grid.toRows)
private def box11987_5_gram3_run0 : Option (Grid 12) := box11987_5_gram3_run0Rows.map Grid.ofRows
private theorem box11987_5_gram3_run0_eq : (box11987_5_gram2_left.bind (run row11987Orientation.signs 1 0xb052)) = box11987_5_gram3_run0 := by decide +kernel

private theorem box11987_5_gram3_run : box11987_5_gram2_left.bind (run row11987Orientation.signs 1 0xb052) = box11987_5_gram3_run0 :=
  box11987_5_gram3_run0_eq

private def box11987_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_5_gram3_run0 0 0 0 7 (69132184190016) false).map Grid.toRows)
private def box11987_5_gram3_left : Option (Grid 12) := box11987_5_gram3_leftRows.map Grid.ofRows
private theorem box11987_5_gram3_left_eq : splitChild? row11987Orientation.signs box11987_5_gram3_run0 0 0 0 7 (69132184190016) false = box11987_5_gram3_left := by decide +kernel

private def box11987_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_5_gram3_run0 0 0 0 7 (69132184190016) true).map Grid.toRows)
private def box11987_5_gram3_right : Option (Grid 12) := box11987_5_gram3_rightRows.map Grid.ofRows
private theorem box11987_5_gram3_right_eq : splitChild? row11987Orientation.signs box11987_5_gram3_run0 0 0 0 7 (69132184190016) true = box11987_5_gram3_right := by decide +kernel

private def box11987_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_5_gram3_left.bind (run row11987Orientation.signs 4 0x5480847054708750))).map Grid.toRows)
private def box11987_5_gram4_run0 : Option (Grid 12) := box11987_5_gram4_run0Rows.map Grid.ofRows
private theorem box11987_5_gram4_run0_eq : (box11987_5_gram3_left.bind (run row11987Orientation.signs 4 0x5480847054708750)) = box11987_5_gram4_run0 := by decide +kernel

private theorem box11987_5_gram4_run : box11987_5_gram3_left.bind (run row11987Orientation.signs 4 0x5480847054708750) = box11987_5_gram4_run0 :=
  box11987_5_gram4_run0_eq

def box11987_5_gram4 : Tree 12 := .close 4 0x5480847054708750
private theorem box11987_5_gram4_checked : box11987_5_gram4.checkToFrom row11987Orientation.signs (fun _ => false) box11987_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box11987_5_gram4_run (by decide +kernel)

private def box11987_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_5_gram3_right.bind (run row11987Orientation.signs 11 0x54a05470a087a0b5a085b05440715480847087508740))).map Grid.toRows)
private def box11987_5_gram5_run0 : Option (Grid 12) := box11987_5_gram5_run0Rows.map Grid.ofRows
private theorem box11987_5_gram5_run0_eq : (box11987_5_gram3_right.bind (run row11987Orientation.signs 11 0x54a05470a087a0b5a085b05440715480847087508740)) = box11987_5_gram5_run0 := by decide +kernel

private theorem box11987_5_gram5_run : box11987_5_gram3_right.bind (run row11987Orientation.signs 11 0x54a05470a087a0b5a085b05440715480847087508740) = box11987_5_gram5_run0 :=
  box11987_5_gram5_run0_eq

def box11987_5_gram5 : Tree 12 := .close 11 0x54a05470a087a0b5a085b05440715480847087508740
private theorem box11987_5_gram5_checked : box11987_5_gram5.checkToFrom row11987Orientation.signs (fun _ => false) box11987_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box11987_5_gram5_run (by decide +kernel)

def box11987_5_gram3 : Tree 12 := .split 1 0xb052 0 7 (69132184190016) box11987_5_gram4 box11987_5_gram5
private theorem box11987_5_gram3_checked : box11987_5_gram3.checkToFrom row11987Orientation.signs (fun _ => false) box11987_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box11987_5_gram3_run box11987_5_gram3_left_eq box11987_5_gram3_right_eq box11987_5_gram4_checked box11987_5_gram5_checked

private theorem box11987_5_gram6_run : box11987_5_gram2_right.bind (run row11987Orientation.signs 0 0x0) = box11987_5_gram2_right :=
  run_from_zero row11987Orientation.signs 0 box11987_5_gram2_right

private def box11987_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_5_gram2_right 0 0 0 7 (69132184190016) false).map Grid.toRows)
private def box11987_5_gram6_left : Option (Grid 12) := box11987_5_gram6_leftRows.map Grid.ofRows
private theorem box11987_5_gram6_left_eq : splitChild? row11987Orientation.signs box11987_5_gram2_right 0 0 0 7 (69132184190016) false = box11987_5_gram6_left := by decide +kernel

private def box11987_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_5_gram2_right 0 0 0 7 (69132184190016) true).map Grid.toRows)
private def box11987_5_gram6_right : Option (Grid 12) := box11987_5_gram6_rightRows.map Grid.ofRows
private theorem box11987_5_gram6_right_eq : splitChild? row11987Orientation.signs box11987_5_gram2_right 0 0 0 7 (69132184190016) true = box11987_5_gram6_right := by decide +kernel

private def box11987_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_5_gram6_left.bind (run row11987Orientation.signs 7 0x51a454705120a183407181702170))).map Grid.toRows)
private def box11987_5_gram7_run0 : Option (Grid 12) := box11987_5_gram7_run0Rows.map Grid.ofRows
private theorem box11987_5_gram7_run0_eq : (box11987_5_gram6_left.bind (run row11987Orientation.signs 7 0x51a454705120a183407181702170)) = box11987_5_gram7_run0 := by decide +kernel

private theorem box11987_5_gram7_run : box11987_5_gram6_left.bind (run row11987Orientation.signs 7 0x51a454705120a183407181702170) = box11987_5_gram7_run0 :=
  box11987_5_gram7_run0_eq

def box11987_5_gram7 : Tree 12 := .close 7 0x51a454705120a183407181702170
private theorem box11987_5_gram7_checked : box11987_5_gram7.checkToFrom row11987Orientation.signs (fun _ => false) box11987_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box11987_5_gram7_run (by decide +kernel)

private def box11987_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_5_gram6_right.bind (run row11987Orientation.signs 4 0x4210b07240712170))).map Grid.toRows)
private def box11987_5_gram8_run0 : Option (Grid 12) := box11987_5_gram8_run0Rows.map Grid.ofRows
private theorem box11987_5_gram8_run0_eq : (box11987_5_gram6_right.bind (run row11987Orientation.signs 4 0x4210b07240712170)) = box11987_5_gram8_run0 := by decide +kernel

private theorem box11987_5_gram8_run : box11987_5_gram6_right.bind (run row11987Orientation.signs 4 0x4210b07240712170) = box11987_5_gram8_run0 :=
  box11987_5_gram8_run0_eq

private def box11987_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_5_gram8_run0 0 0 0 5 (89116408366095) false).map Grid.toRows)
private def box11987_5_gram8_left : Option (Grid 12) := box11987_5_gram8_leftRows.map Grid.ofRows
private theorem box11987_5_gram8_left_eq : splitChild? row11987Orientation.signs box11987_5_gram8_run0 0 0 0 5 (89116408366095) false = box11987_5_gram8_left := by decide +kernel

private def box11987_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_5_gram8_run0 0 0 0 5 (89116408366095) true).map Grid.toRows)
private def box11987_5_gram8_right : Option (Grid 12) := box11987_5_gram8_rightRows.map Grid.ofRows
private theorem box11987_5_gram8_right_eq : splitChild? row11987Orientation.signs box11987_5_gram8_run0 0 0 0 5 (89116408366095) true = box11987_5_gram8_right := by decide +kernel

private theorem box11987_5_gram9_run : box11987_5_gram8_left.bind (run row11987Orientation.signs 0 0x0) = box11987_5_gram8_left :=
  run_from_zero row11987Orientation.signs 0 box11987_5_gram8_left

private def box11987_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_5_gram8_left 0 0 0 7 (91944236588365) false).map Grid.toRows)
private def box11987_5_gram9_left : Option (Grid 12) := box11987_5_gram9_leftRows.map Grid.ofRows
private theorem box11987_5_gram9_left_eq : splitChild? row11987Orientation.signs box11987_5_gram8_left 0 0 0 7 (91944236588365) false = box11987_5_gram9_left := by decide +kernel

private def box11987_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_5_gram8_left 0 0 0 7 (91944236588365) true).map Grid.toRows)
private def box11987_5_gram9_right : Option (Grid 12) := box11987_5_gram9_rightRows.map Grid.ofRows
private theorem box11987_5_gram9_right_eq : splitChild? row11987Orientation.signs box11987_5_gram8_left 0 0 0 7 (91944236588365) true = box11987_5_gram9_right := by decide +kernel

private def box11987_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_5_gram9_left.bind (run row11987Orientation.signs 4 0x5480847054708750))).map Grid.toRows)
private def box11987_5_gram10_run0 : Option (Grid 12) := box11987_5_gram10_run0Rows.map Grid.ofRows
private theorem box11987_5_gram10_run0_eq : (box11987_5_gram9_left.bind (run row11987Orientation.signs 4 0x5480847054708750)) = box11987_5_gram10_run0 := by decide +kernel

private theorem box11987_5_gram10_run : box11987_5_gram9_left.bind (run row11987Orientation.signs 4 0x5480847054708750) = box11987_5_gram10_run0 :=
  box11987_5_gram10_run0_eq

def box11987_5_gram10 : Tree 12 := .close 4 0x5480847054708750
private theorem box11987_5_gram10_checked : box11987_5_gram10.checkToFrom row11987Orientation.signs (fun _ => false) box11987_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box11987_5_gram10_run (by decide +kernel)

private def box11987_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_5_gram9_right.bind (run row11987Orientation.signs 25 0x403154a043704310a07482a340314370431040314370a2504310a0b7b054403154a043704310a0b7a0744071327051707130))).map Grid.toRows)
private def box11987_5_gram11_run0 : Option (Grid 12) := box11987_5_gram11_run0Rows.map Grid.ofRows
private theorem box11987_5_gram11_run0_eq : (box11987_5_gram9_right.bind (run row11987Orientation.signs 25 0x403154a043704310a07482a340314370431040314370a2504310a0b7b054403154a043704310a0b7a0744071327051707130)) = box11987_5_gram11_run0 := by decide +kernel

private theorem box11987_5_gram11_run : box11987_5_gram9_right.bind (run row11987Orientation.signs 25 0x403154a043704310a07482a340314370431040314370a2504310a0b7b054403154a043704310a0b7a0744071327051707130) = box11987_5_gram11_run0 :=
  box11987_5_gram11_run0_eq

private def box11987_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_5_gram11_run0 0 0 0 5 (77427599344693) false).map Grid.toRows)
private def box11987_5_gram11_left : Option (Grid 12) := box11987_5_gram11_leftRows.map Grid.ofRows
private theorem box11987_5_gram11_left_eq : splitChild? row11987Orientation.signs box11987_5_gram11_run0 0 0 0 5 (77427599344693) false = box11987_5_gram11_left := by decide +kernel

private def box11987_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_5_gram11_run0 0 0 0 5 (77427599344693) true).map Grid.toRows)
private def box11987_5_gram11_right : Option (Grid 12) := box11987_5_gram11_rightRows.map Grid.ofRows
private theorem box11987_5_gram11_right_eq : splitChild? row11987Orientation.signs box11987_5_gram11_run0 0 0 0 5 (77427599344693) true = box11987_5_gram11_right := by decide +kernel

private def box11987_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_5_gram11_left.bind (run row11987Orientation.signs 5 0x43104075745074304310))).map Grid.toRows)
private def box11987_5_gram12_run0 : Option (Grid 12) := box11987_5_gram12_run0Rows.map Grid.ofRows
private theorem box11987_5_gram12_run0_eq : (box11987_5_gram11_left.bind (run row11987Orientation.signs 5 0x43104075745074304310)) = box11987_5_gram12_run0 := by decide +kernel

private theorem box11987_5_gram12_run : box11987_5_gram11_left.bind (run row11987Orientation.signs 5 0x43104075745074304310) = box11987_5_gram12_run0 :=
  box11987_5_gram12_run0_eq

def box11987_5_gram12 : Tree 12 := .close 5 0x43104075745074304310
private theorem box11987_5_gram12_checked : box11987_5_gram12.checkToFrom row11987Orientation.signs (fun _ => false) box11987_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box11987_5_gram12_run (by decide +kernel)

private def box11987_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_5_gram11_right.bind (run row11987Orientation.signs 32 0xa0b5b2859384b054403184a054a043708450825021502130a0b55174b05480733210b27687b5403154a04370b850b4502150743021304310a0b55174b054403154a04310a085403143708750b450))).map Grid.toRows)
private def box11987_5_gram13_run0 : Option (Grid 12) := box11987_5_gram13_run0Rows.map Grid.ofRows
private theorem box11987_5_gram13_run0_eq : (box11987_5_gram11_right.bind (run row11987Orientation.signs 32 0xa0b5b2859384b054403184a054a043708450825021502130a0b55174b05480733210b27687b5403154a04370b850b4502150743021304310a0b55174b054403154a04310a085403143708750b450)) = box11987_5_gram13_run0 := by decide +kernel

private def box11987_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_5_gram13_run0.bind (run row11987Orientation.signs 7 0xa0b5b2859384b054403184a054a0))).map Grid.toRows)
private def box11987_5_gram13_run32 : Option (Grid 12) := box11987_5_gram13_run32Rows.map Grid.ofRows
private theorem box11987_5_gram13_run32_eq : (box11987_5_gram13_run0.bind (run row11987Orientation.signs 7 0xa0b5b2859384b054403184a054a0)) = box11987_5_gram13_run32 := by decide +kernel

private theorem box11987_5_gram13_run : box11987_5_gram11_right.bind (run row11987Orientation.signs 39 0xa0b5b2859384b054403184a054a043708450825021502130a0b55174b05480733210b27687b5403154a04370b850b4502150743021304310a0b55174b054403154a04310a085403143708750b450) = box11987_5_gram13_run32 :=
  run_from_eq row11987Orientation.signs 32 7 0xa0b5b2859384b054403184a054a043708450825021502130a0b55174b05480733210b27687b5403154a04370b850b4502150743021304310a0b55174b054403154a04310a085403143708750b450 box11987_5_gram13_run0_eq (box11987_5_gram13_run32_eq)

private def box11987_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_5_gram13_run32 0 0 0 7 (103350262787539) false).map Grid.toRows)
private def box11987_5_gram13_left : Option (Grid 12) := box11987_5_gram13_leftRows.map Grid.ofRows
private theorem box11987_5_gram13_left_eq : splitChild? row11987Orientation.signs box11987_5_gram13_run32 0 0 0 7 (103350262787539) false = box11987_5_gram13_left := by decide +kernel

private def box11987_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_5_gram13_run32 0 0 0 7 (103350262787539) true).map Grid.toRows)
private def box11987_5_gram13_right : Option (Grid 12) := box11987_5_gram13_rightRows.map Grid.ofRows
private theorem box11987_5_gram13_right_eq : splitChild? row11987Orientation.signs box11987_5_gram13_run32 0 0 0 7 (103350262787539) true = box11987_5_gram13_right := by decide +kernel

private def box11987_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_5_gram13_left.bind (run row11987Orientation.signs 5 0x75415470517071305120))).map Grid.toRows)
private def box11987_5_gram14_run0 : Option (Grid 12) := box11987_5_gram14_run0Rows.map Grid.ofRows
private theorem box11987_5_gram14_run0_eq : (box11987_5_gram13_left.bind (run row11987Orientation.signs 5 0x75415470517071305120)) = box11987_5_gram14_run0 := by decide +kernel

private theorem box11987_5_gram14_run : box11987_5_gram13_left.bind (run row11987Orientation.signs 5 0x75415470517071305120) = box11987_5_gram14_run0 :=
  box11987_5_gram14_run0_eq

def box11987_5_gram14 : Tree 12 := .close 5 0x75415470517071305120
private theorem box11987_5_gram14_checked : box11987_5_gram14.checkToFrom row11987Orientation.signs (fun _ => false) box11987_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box11987_5_gram14_run (by decide +kernel)

private def box11987_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_5_gram13_right.bind (run row11987Orientation.signs 32 0xb263b25363b26372b362634276b163b042506150324061205120431054bab4a7b0a742b6b276b285b475b375a075b1a463946094938490845374a1745174a0746074b0548073874376b290624271403184a054704370b85084508250215053407430213064204310321054bab4a7b276b28590a45174a074b0548073924376b2a17260724271403154a0b47043702170b85087504250743072307130213043103210))).map Grid.toRows)
private def box11987_5_gram15_run0 : Option (Grid 12) := box11987_5_gram15_run0Rows.map Grid.ofRows
private theorem box11987_5_gram15_run0_eq : (box11987_5_gram13_right.bind (run row11987Orientation.signs 32 0xb263b25363b26372b362634276b163b042506150324061205120431054bab4a7b0a742b6b276b285b475b375a075b1a463946094938490845374a1745174a0746074b0548073874376b290624271403184a054704370b85084508250215053407430213064204310321054bab4a7b276b28590a45174a074b0548073924376b2a17260724271403154a0b47043702170b85087504250743072307130213043103210)) = box11987_5_gram15_run0 := by decide +kernel

private def box11987_5_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_5_gram15_run0.bind (run row11987Orientation.signs 32 0xb263b25363b26372b362634276b163b042506150324061205120431054bab4a7b0a742b6b276b285b475b375a075b1a463946094938490845374a1745174a0746074b0548073874376b290624271403184a054704370b85084508250215053407430))).map Grid.toRows)
private def box11987_5_gram15_run32 : Option (Grid 12) := box11987_5_gram15_run32Rows.map Grid.ofRows
private theorem box11987_5_gram15_run32_eq : (box11987_5_gram15_run0.bind (run row11987Orientation.signs 32 0xb263b25363b26372b362634276b163b042506150324061205120431054bab4a7b0a742b6b276b285b475b375a075b1a463946094938490845374a1745174a0746074b0548073874376b290624271403184a054704370b85084508250215053407430)) = box11987_5_gram15_run32 := by decide +kernel

private def box11987_5_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_5_gram15_run32.bind (run row11987Orientation.signs 17 0xb263b25363b26372b362634276b163b042506150324061205120431054bab4a7b0a7))).map Grid.toRows)
private def box11987_5_gram15_run64 : Option (Grid 12) := box11987_5_gram15_run64Rows.map Grid.ofRows
private theorem box11987_5_gram15_run64_eq : (box11987_5_gram15_run32.bind (run row11987Orientation.signs 17 0xb263b25363b26372b362634276b163b042506150324061205120431054bab4a7b0a7)) = box11987_5_gram15_run64 := by decide +kernel

private theorem box11987_5_gram15_run : box11987_5_gram13_right.bind (run row11987Orientation.signs 81 0xb263b25363b26372b362634276b163b042506150324061205120431054bab4a7b0a742b6b276b285b475b375a075b1a463946094938490845374a1745174a0746074b0548073874376b290624271403184a054704370b85084508250215053407430213064204310321054bab4a7b276b28590a45174a074b0548073924376b2a17260724271403154a0b47043702170b85087504250743072307130213043103210) = box11987_5_gram15_run64 :=
  run_from_eq row11987Orientation.signs 32 49 0xb263b25363b26372b362634276b163b042506150324061205120431054bab4a7b0a742b6b276b285b475b375a075b1a463946094938490845374a1745174a0746074b0548073874376b290624271403184a054704370b85084508250215053407430213064204310321054bab4a7b276b28590a45174a074b0548073924376b2a17260724271403154a0b47043702170b85087504250743072307130213043103210 box11987_5_gram15_run0_eq (run_from_eq row11987Orientation.signs 32 17 0xb263b25363b26372b362634276b163b042506150324061205120431054bab4a7b0a742b6b276b285b475b375a075b1a463946094938490845374a1745174a0746074b0548073874376b290624271403184a054704370b85084508250215053407430 box11987_5_gram15_run32_eq (box11987_5_gram15_run64_eq))

def box11987_5_gram15 : Tree 12 := .close 81 0xb263b25363b26372b362634276b163b042506150324061205120431054bab4a7b0a742b6b276b285b475b375a075b1a463946094938490845374a1745174a0746074b0548073874376b290624271403184a054704370b85084508250215053407430213064204310321054bab4a7b276b28590a45174a074b0548073924376b2a17260724271403154a0b47043702170b85087504250743072307130213043103210
private theorem box11987_5_gram15_checked : box11987_5_gram15.checkToFrom row11987Orientation.signs (fun _ => false) box11987_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box11987_5_gram15_run (by decide +kernel)

def box11987_5_gram13 : Tree 12 := .split 39 0xa0b5b2859384b054403184a054a043708450825021502130a0b55174b05480733210b27687b5403154a04370b850b4502150743021304310a0b55174b054403154a04310a085403143708750b450 0 7 (103350262787539) box11987_5_gram14 box11987_5_gram15
private theorem box11987_5_gram13_checked : box11987_5_gram13.checkToFrom row11987Orientation.signs (fun _ => false) box11987_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box11987_5_gram13_run box11987_5_gram13_left_eq box11987_5_gram13_right_eq box11987_5_gram14_checked box11987_5_gram15_checked

def box11987_5_gram11 : Tree 12 := .split 25 0x403154a043704310a07482a340314370431040314370a2504310a0b7b054403154a043704310a0b7a0744071327051707130 0 5 (77427599344693) box11987_5_gram12 box11987_5_gram13
private theorem box11987_5_gram11_checked : box11987_5_gram11.checkToFrom row11987Orientation.signs (fun _ => false) box11987_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box11987_5_gram11_run box11987_5_gram11_left_eq box11987_5_gram11_right_eq box11987_5_gram12_checked box11987_5_gram13_checked

def box11987_5_gram9 : Tree 12 := .split 0 0x0 0 7 (91944236588365) box11987_5_gram10 box11987_5_gram11
private theorem box11987_5_gram9_checked : box11987_5_gram9.checkToFrom row11987Orientation.signs (fun _ => false) box11987_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box11987_5_gram9_run box11987_5_gram9_left_eq box11987_5_gram9_right_eq box11987_5_gram10_checked box11987_5_gram11_checked

private def box11987_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_5_gram8_right.bind (run row11987Orientation.signs 2 0xa0858750))).map Grid.toRows)
private def box11987_5_gram16_run0 : Option (Grid 12) := box11987_5_gram16_run0Rows.map Grid.ofRows
private theorem box11987_5_gram16_run0_eq : (box11987_5_gram8_right.bind (run row11987Orientation.signs 2 0xa0858750)) = box11987_5_gram16_run0 := by decide +kernel

private theorem box11987_5_gram16_run : box11987_5_gram8_right.bind (run row11987Orientation.signs 2 0xa0858750) = box11987_5_gram16_run0 :=
  box11987_5_gram16_run0_eq

private def box11987_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_5_gram16_run0 0 0 0 7 (91944236588365) false).map Grid.toRows)
private def box11987_5_gram16_left : Option (Grid 12) := box11987_5_gram16_leftRows.map Grid.ofRows
private theorem box11987_5_gram16_left_eq : splitChild? row11987Orientation.signs box11987_5_gram16_run0 0 0 0 7 (91944236588365) false = box11987_5_gram16_left := by decide +kernel

private def box11987_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_5_gram16_run0 0 0 0 7 (91944236588365) true).map Grid.toRows)
private def box11987_5_gram16_right : Option (Grid 12) := box11987_5_gram16_rightRows.map Grid.ofRows
private theorem box11987_5_gram16_right_eq : splitChild? row11987Orientation.signs box11987_5_gram16_run0 0 0 0 7 (91944236588365) true = box11987_5_gram16_right := by decide +kernel

private def box11987_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_5_gram16_left.bind (run row11987Orientation.signs 8 0xb4708470825442714071847021707130))).map Grid.toRows)
private def box11987_5_gram17_run0 : Option (Grid 12) := box11987_5_gram17_run0Rows.map Grid.ofRows
private theorem box11987_5_gram17_run0_eq : (box11987_5_gram16_left.bind (run row11987Orientation.signs 8 0xb4708470825442714071847021707130)) = box11987_5_gram17_run0 := by decide +kernel

private theorem box11987_5_gram17_run : box11987_5_gram16_left.bind (run row11987Orientation.signs 8 0xb4708470825442714071847021707130) = box11987_5_gram17_run0 :=
  box11987_5_gram17_run0_eq

private def box11987_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_5_gram17_run0 0 0 0 5 (100805217387496) false).map Grid.toRows)
private def box11987_5_gram17_left : Option (Grid 12) := box11987_5_gram17_leftRows.map Grid.ofRows
private theorem box11987_5_gram17_left_eq : splitChild? row11987Orientation.signs box11987_5_gram17_run0 0 0 0 5 (100805217387496) false = box11987_5_gram17_left := by decide +kernel

private def box11987_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_5_gram17_run0 0 0 0 5 (100805217387496) true).map Grid.toRows)
private def box11987_5_gram17_right : Option (Grid 12) := box11987_5_gram17_rightRows.map Grid.ofRows
private theorem box11987_5_gram17_right_eq : splitChild? row11987Orientation.signs box11987_5_gram17_run0 0 0 0 5 (100805217387496) true = box11987_5_gram17_right := by decide +kernel

private def box11987_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_5_gram17_left.bind (run row11987Orientation.signs 3 0x741040755480))).map Grid.toRows)
private def box11987_5_gram18_run0 : Option (Grid 12) := box11987_5_gram18_run0Rows.map Grid.ofRows
private theorem box11987_5_gram18_run0_eq : (box11987_5_gram17_left.bind (run row11987Orientation.signs 3 0x741040755480)) = box11987_5_gram18_run0 := by decide +kernel

private theorem box11987_5_gram18_run : box11987_5_gram17_left.bind (run row11987Orientation.signs 3 0x741040755480) = box11987_5_gram18_run0 :=
  box11987_5_gram18_run0_eq

def box11987_5_gram18 : Tree 12 := .close 3 0x741040755480
private theorem box11987_5_gram18_checked : box11987_5_gram18.checkToFrom row11987Orientation.signs (fun _ => false) box11987_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box11987_5_gram18_run (by decide +kernel)

private def box11987_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_5_gram17_right.bind (run row11987Orientation.signs 28 0x905295429042429892b6b98592859580b8508450825095a8b2a7a8759084b054807354a0a25087b5a07590a4b8508450a0b5b085b0545480))).map Grid.toRows)
private def box11987_5_gram19_run0 : Option (Grid 12) := box11987_5_gram19_run0Rows.map Grid.ofRows
private theorem box11987_5_gram19_run0_eq : (box11987_5_gram17_right.bind (run row11987Orientation.signs 28 0x905295429042429892b6b98592859580b8508450825095a8b2a7a8759084b054807354a0a25087b5a07590a4b8508450a0b5b085b0545480)) = box11987_5_gram19_run0 := by decide +kernel

private theorem box11987_5_gram19_run : box11987_5_gram17_right.bind (run row11987Orientation.signs 28 0x905295429042429892b6b98592859580b8508450825095a8b2a7a8759084b054807354a0a25087b5a07590a4b8508450a0b5b085b0545480) = box11987_5_gram19_run0 :=
  box11987_5_gram19_run0_eq

def box11987_5_gram19 : Tree 12 := .close 28 0x905295429042429892b6b98592859580b8508450825095a8b2a7a8759084b054807354a0a25087b5a07590a4b8508450a0b5b085b0545480
private theorem box11987_5_gram19_checked : box11987_5_gram19.checkToFrom row11987Orientation.signs (fun _ => false) box11987_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box11987_5_gram19_run (by decide +kernel)

def box11987_5_gram17 : Tree 12 := .split 8 0xb4708470825442714071847021707130 0 5 (100805217387496) box11987_5_gram18 box11987_5_gram19
private theorem box11987_5_gram17_checked : box11987_5_gram17.checkToFrom row11987Orientation.signs (fun _ => false) box11987_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box11987_5_gram17_run box11987_5_gram17_left_eq box11987_5_gram17_right_eq box11987_5_gram18_checked box11987_5_gram19_checked

private def box11987_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_5_gram16_right.bind (run row11987Orientation.signs 30 0x403154a043704310b27676b2403143704310b27676b2403143704310b276b2854031437082504310b875a07482738073607240713270517087507130))).map Grid.toRows)
private def box11987_5_gram20_run0 : Option (Grid 12) := box11987_5_gram20_run0Rows.map Grid.ofRows
private theorem box11987_5_gram20_run0_eq : (box11987_5_gram16_right.bind (run row11987Orientation.signs 30 0x403154a043704310b27676b2403143704310b27676b2403143704310b276b2854031437082504310b875a07482738073607240713270517087507130)) = box11987_5_gram20_run0 := by decide +kernel

private theorem box11987_5_gram20_run : box11987_5_gram16_right.bind (run row11987Orientation.signs 30 0x403154a043704310b27676b2403143704310b27676b2403143704310b276b2854031437082504310b875a07482738073607240713270517087507130) = box11987_5_gram20_run0 :=
  box11987_5_gram20_run0_eq

private def box11987_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_5_gram20_run0 0 0 0 5 (100805217387496) false).map Grid.toRows)
private def box11987_5_gram20_left : Option (Grid 12) := box11987_5_gram20_leftRows.map Grid.ofRows
private theorem box11987_5_gram20_left_eq : splitChild? row11987Orientation.signs box11987_5_gram20_run0 0 0 0 5 (100805217387496) false = box11987_5_gram20_left := by decide +kernel

private def box11987_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_5_gram20_run0 0 0 0 5 (100805217387496) true).map Grid.toRows)
private def box11987_5_gram20_right : Option (Grid 12) := box11987_5_gram20_rightRows.map Grid.ofRows
private theorem box11987_5_gram20_right_eq : splitChild? row11987Orientation.signs box11987_5_gram20_run0 0 0 0 5 (100805217387496) true = box11987_5_gram20_right := by decide +kernel

private def box11987_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_5_gram20_left.bind (run row11987Orientation.signs 2 0xb2858250))).map Grid.toRows)
private def box11987_5_gram21_run0 : Option (Grid 12) := box11987_5_gram21_run0Rows.map Grid.ofRows
private theorem box11987_5_gram21_run0_eq : (box11987_5_gram20_left.bind (run row11987Orientation.signs 2 0xb2858250)) = box11987_5_gram21_run0 := by decide +kernel

private theorem box11987_5_gram21_run : box11987_5_gram20_left.bind (run row11987Orientation.signs 2 0xb2858250) = box11987_5_gram21_run0 :=
  box11987_5_gram21_run0_eq

private def box11987_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_5_gram21_run0 0 0 0 7 (103350262787539) false).map Grid.toRows)
private def box11987_5_gram21_left : Option (Grid 12) := box11987_5_gram21_leftRows.map Grid.ofRows
private theorem box11987_5_gram21_left_eq : splitChild? row11987Orientation.signs box11987_5_gram21_run0 0 0 0 7 (103350262787539) false = box11987_5_gram21_left := by decide +kernel

private def box11987_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_5_gram21_run0 0 0 0 7 (103350262787539) true).map Grid.toRows)
private def box11987_5_gram21_right : Option (Grid 12) := box11987_5_gram21_rightRows.map Grid.ofRows
private theorem box11987_5_gram21_right_eq : splitChild? row11987Orientation.signs box11987_5_gram21_run0 0 0 0 7 (103350262787539) true = box11987_5_gram21_right := by decide +kernel

private def box11987_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_5_gram21_left.bind (run row11987Orientation.signs 32 0xb296b985b2859243b96295804370b850425093849084b0549243403154a0b47084704370845074304310b0a7a07590a493844271403184704370327084504250))).map Grid.toRows)
private def box11987_5_gram22_run0 : Option (Grid 12) := box11987_5_gram22_run0Rows.map Grid.ofRows
private theorem box11987_5_gram22_run0_eq : (box11987_5_gram21_left.bind (run row11987Orientation.signs 32 0xb296b985b2859243b96295804370b850425093849084b0549243403154a0b47084704370845074304310b0a7a07590a493844271403184704370327084504250)) = box11987_5_gram22_run0 := by decide +kernel

private theorem box11987_5_gram22_run : box11987_5_gram21_left.bind (run row11987Orientation.signs 32 0xb296b985b2859243b96295804370b850425093849084b0549243403154a0b47084704370845074304310b0a7a07590a493844271403184704370327084504250) = box11987_5_gram22_run0 :=
  box11987_5_gram22_run0_eq

def box11987_5_gram22 : Tree 12 := .close 32 0xb296b985b2859243b96295804370b850425093849084b0549243403154a0b47084704370845074304310b0a7a07590a493844271403184704370327084504250
private theorem box11987_5_gram22_checked : box11987_5_gram22.checkToFrom row11987Orientation.signs (fun _ => false) box11987_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box11987_5_gram22_run (by decide +kernel)

private def box11987_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_5_gram21_right.bind (run row11987Orientation.signs 32 0x32b6b285b375639493845374637284a0437084508250534074306420431054baa0b7b4a7b875b0756074807376b242714031b470647043703270875042507430723071302130))).map Grid.toRows)
private def box11987_5_gram23_run0 : Option (Grid 12) := box11987_5_gram23_run0Rows.map Grid.ofRows
private theorem box11987_5_gram23_run0_eq : (box11987_5_gram21_right.bind (run row11987Orientation.signs 32 0x32b6b285b375639493845374637284a0437084508250534074306420431054baa0b7b4a7b875b0756074807376b242714031b470647043703270875042507430723071302130)) = box11987_5_gram23_run0 := by decide +kernel

private def box11987_5_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_5_gram23_run0.bind (run row11987Orientation.signs 3 0x32b6b285b375))).map Grid.toRows)
private def box11987_5_gram23_run32 : Option (Grid 12) := box11987_5_gram23_run32Rows.map Grid.ofRows
private theorem box11987_5_gram23_run32_eq : (box11987_5_gram23_run0.bind (run row11987Orientation.signs 3 0x32b6b285b375)) = box11987_5_gram23_run32 := by decide +kernel

private theorem box11987_5_gram23_run : box11987_5_gram21_right.bind (run row11987Orientation.signs 35 0x32b6b285b375639493845374637284a0437084508250534074306420431054baa0b7b4a7b875b0756074807376b242714031b470647043703270875042507430723071302130) = box11987_5_gram23_run32 :=
  run_from_eq row11987Orientation.signs 32 3 0x32b6b285b375639493845374637284a0437084508250534074306420431054baa0b7b4a7b875b0756074807376b242714031b470647043703270875042507430723071302130 box11987_5_gram23_run0_eq (box11987_5_gram23_run32_eq)

def box11987_5_gram23 : Tree 12 := .close 35 0x32b6b285b375639493845374637284a0437084508250534074306420431054baa0b7b4a7b875b0756074807376b242714031b470647043703270875042507430723071302130
private theorem box11987_5_gram23_checked : box11987_5_gram23.checkToFrom row11987Orientation.signs (fun _ => false) box11987_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box11987_5_gram23_run (by decide +kernel)

def box11987_5_gram21 : Tree 12 := .split 2 0xb2858250 0 7 (103350262787539) box11987_5_gram22 box11987_5_gram23
private theorem box11987_5_gram21_checked : box11987_5_gram21.checkToFrom row11987Orientation.signs (fun _ => false) box11987_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box11987_5_gram21_run box11987_5_gram21_left_eq box11987_5_gram21_right_eq box11987_5_gram22_checked box11987_5_gram23_checked

private def box11987_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_5_gram20_right.bind (run row11987Orientation.signs 32 0xb096b9856094908460b2b96290629271403197a09780958043708450645021506520431051b792b6b276b285728591849084607476b260b2403184a04370b170817084508250b1306420431095a890a8b2857285b085a085b875a875b075a07590a48073403143708750825042504310))).map Grid.toRows)
private def box11987_5_gram24_run0 : Option (Grid 12) := box11987_5_gram24_run0Rows.map Grid.ofRows
private theorem box11987_5_gram24_run0_eq : (box11987_5_gram20_right.bind (run row11987Orientation.signs 32 0xb096b9856094908460b2b96290629271403197a09780958043708450645021506520431051b792b6b276b285728591849084607476b260b2403184a04370b170817084508250b1306420431095a890a8b2857285b085a085b875a875b075a07590a48073403143708750825042504310)) = box11987_5_gram24_run0 := by decide +kernel

private def box11987_5_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_5_gram24_run0.bind (run row11987Orientation.signs 24 0xb096b9856094908460b2b96290629271403197a09780958043708450645021506520431051b792b6b276b28572859184))).map Grid.toRows)
private def box11987_5_gram24_run32 : Option (Grid 12) := box11987_5_gram24_run32Rows.map Grid.ofRows
private theorem box11987_5_gram24_run32_eq : (box11987_5_gram24_run0.bind (run row11987Orientation.signs 24 0xb096b9856094908460b2b96290629271403197a09780958043708450645021506520431051b792b6b276b28572859184)) = box11987_5_gram24_run32 := by decide +kernel

private theorem box11987_5_gram24_run : box11987_5_gram20_right.bind (run row11987Orientation.signs 56 0xb096b9856094908460b2b96290629271403197a09780958043708450645021506520431051b792b6b276b285728591849084607476b260b2403184a04370b170817084508250b1306420431095a890a8b2857285b085a085b875a875b075a07590a48073403143708750825042504310) = box11987_5_gram24_run32 :=
  run_from_eq row11987Orientation.signs 32 24 0xb096b9856094908460b2b96290629271403197a09780958043708450645021506520431051b792b6b276b285728591849084607476b260b2403184a04370b170817084508250b1306420431095a890a8b2857285b085a085b875a875b075a07590a48073403143708750825042504310 box11987_5_gram24_run0_eq (box11987_5_gram24_run32_eq)

def box11987_5_gram24 : Tree 12 := .close 56 0xb096b9856094908460b2b96290629271403197a09780958043708450645021506520431051b792b6b276b285728591849084607476b260b2403184a04370b170817084508250b1306420431095a890a8b2857285b085a085b875a875b075a07590a48073403143708750825042504310
private theorem box11987_5_gram24_checked : box11987_5_gram24.checkToFrom row11987Orientation.signs (fun _ => false) box11987_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box11987_5_gram24_run (by decide +kernel)

def box11987_5_gram20 : Tree 12 := .split 30 0x403154a043704310b27676b2403143704310b27676b2403143704310b276b2854031437082504310b875a07482738073607240713270517087507130 0 5 (100805217387496) box11987_5_gram21 box11987_5_gram24
private theorem box11987_5_gram20_checked : box11987_5_gram20.checkToFrom row11987Orientation.signs (fun _ => false) box11987_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box11987_5_gram20_run box11987_5_gram20_left_eq box11987_5_gram20_right_eq box11987_5_gram21_checked box11987_5_gram24_checked

def box11987_5_gram16 : Tree 12 := .split 2 0xa0858750 0 7 (91944236588365) box11987_5_gram17 box11987_5_gram20
private theorem box11987_5_gram16_checked : box11987_5_gram16.checkToFrom row11987Orientation.signs (fun _ => false) box11987_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box11987_5_gram16_run box11987_5_gram16_left_eq box11987_5_gram16_right_eq box11987_5_gram17_checked box11987_5_gram20_checked

def box11987_5_gram8 : Tree 12 := .split 4 0x4210b07240712170 0 5 (89116408366095) box11987_5_gram9 box11987_5_gram16
private theorem box11987_5_gram8_checked : box11987_5_gram8.checkToFrom row11987Orientation.signs (fun _ => false) box11987_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box11987_5_gram8_run box11987_5_gram8_left_eq box11987_5_gram8_right_eq box11987_5_gram9_checked box11987_5_gram16_checked

def box11987_5_gram6 : Tree 12 := .split 0 0x0 0 7 (69132184190016) box11987_5_gram7 box11987_5_gram8
private theorem box11987_5_gram6_checked : box11987_5_gram6.checkToFrom row11987Orientation.signs (fun _ => false) box11987_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box11987_5_gram6_run box11987_5_gram6_left_eq box11987_5_gram6_right_eq box11987_5_gram7_checked box11987_5_gram8_checked

def box11987_5_gram2 : Tree 12 := .split 1 0x4071 0 5 (65738790323292) box11987_5_gram3 box11987_5_gram6
private theorem box11987_5_gram2_checked : box11987_5_gram2.checkToFrom row11987Orientation.signs (fun _ => false) box11987_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box11987_5_gram2_run box11987_5_gram2_left_eq box11987_5_gram2_right_eq box11987_5_gram3_checked box11987_5_gram6_checked

private def box11987_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_5_gram1_right.bind (run row11987Orientation.signs 32 0x703242714031437043104210321070324031437021707130213043103210703240712170713021303210703221707130213032107032217071302130321070322170713021303210703221707130213032107032217071303210703232702170713021307032327070323270703232707230))).map Grid.toRows)
private def box11987_5_gram25_run0 : Option (Grid 12) := box11987_5_gram25_run0Rows.map Grid.ofRows
private theorem box11987_5_gram25_run0_eq : (box11987_5_gram1_right.bind (run row11987Orientation.signs 32 0x703242714031437043104210321070324031437021707130213043103210703240712170713021303210703221707130213032107032217071302130321070322170713021303210703221707130213032107032217071303210703232702170713021307032327070323270703232707230)) = box11987_5_gram25_run0 := by decide +kernel

private def box11987_5_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_5_gram25_run0.bind (run row11987Orientation.signs 25 0x7032427140314370431042103210703240314370217071302130431032107032407121707130213032107032217071302130))).map Grid.toRows)
private def box11987_5_gram25_run32 : Option (Grid 12) := box11987_5_gram25_run32Rows.map Grid.ofRows
private theorem box11987_5_gram25_run32_eq : (box11987_5_gram25_run0.bind (run row11987Orientation.signs 25 0x7032427140314370431042103210703240314370217071302130431032107032407121707130213032107032217071302130)) = box11987_5_gram25_run32 := by decide +kernel

private theorem box11987_5_gram25_run : box11987_5_gram1_right.bind (run row11987Orientation.signs 57 0x703242714031437043104210321070324031437021707130213043103210703240712170713021303210703221707130213032107032217071302130321070322170713021303210703221707130213032107032217071303210703232702170713021307032327070323270703232707230) = box11987_5_gram25_run32 :=
  run_from_eq row11987Orientation.signs 32 25 0x703242714031437043104210321070324031437021707130213043103210703240712170713021303210703221707130213032107032217071302130321070322170713021303210703221707130213032107032217071303210703232702170713021307032327070323270703232707230 box11987_5_gram25_run0_eq (box11987_5_gram25_run32_eq)

private def box11987_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_5_gram25_run32 0 0 0 5 (66518274603948) false).map Grid.toRows)
private def box11987_5_gram25_left : Option (Grid 12) := box11987_5_gram25_leftRows.map Grid.ofRows
private theorem box11987_5_gram25_left_eq : splitChild? row11987Orientation.signs box11987_5_gram25_run32 0 0 0 5 (66518274603948) false = box11987_5_gram25_left := by decide +kernel

private def box11987_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_5_gram25_run32 0 0 0 5 (66518274603948) true).map Grid.toRows)
private def box11987_5_gram25_right : Option (Grid 12) := box11987_5_gram25_rightRows.map Grid.ofRows
private theorem box11987_5_gram25_right_eq : splitChild? row11987Orientation.signs box11987_5_gram25_run32 0 0 0 5 (66518274603948) true = box11987_5_gram25_right := by decide +kernel

private def box11987_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_5_gram25_left.bind (run row11987Orientation.signs 15 0x40755074547340737043437053407430431054a740314370743054204310))).map Grid.toRows)
private def box11987_5_gram26_run0 : Option (Grid 12) := box11987_5_gram26_run0Rows.map Grid.ofRows
private theorem box11987_5_gram26_run0_eq : (box11987_5_gram25_left.bind (run row11987Orientation.signs 15 0x40755074547340737043437053407430431054a740314370743054204310)) = box11987_5_gram26_run0 := by decide +kernel

private theorem box11987_5_gram26_run : box11987_5_gram25_left.bind (run row11987Orientation.signs 15 0x40755074547340737043437053407430431054a740314370743054204310) = box11987_5_gram26_run0 :=
  box11987_5_gram26_run0_eq

def box11987_5_gram26 : Tree 12 := .close 15 0x40755074547340737043437053407430431054a740314370743054204310
private theorem box11987_5_gram26_checked : box11987_5_gram26.checkToFrom row11987Orientation.signs (fun _ => false) box11987_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box11987_5_gram26_run (by decide +kernel)

private def box11987_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_5_gram25_right.bind (run row11987Orientation.signs 7 0x7043431040734310403143704310))).map Grid.toRows)
private def box11987_5_gram27_run0 : Option (Grid 12) := box11987_5_gram27_run0Rows.map Grid.ofRows
private theorem box11987_5_gram27_run0_eq : (box11987_5_gram25_right.bind (run row11987Orientation.signs 7 0x7043431040734310403143704310)) = box11987_5_gram27_run0 := by decide +kernel

private theorem box11987_5_gram27_run : box11987_5_gram25_right.bind (run row11987Orientation.signs 7 0x7043431040734310403143704310) = box11987_5_gram27_run0 :=
  box11987_5_gram27_run0_eq

def box11987_5_gram27 : Tree 12 := .close 7 0x7043431040734310403143704310
private theorem box11987_5_gram27_checked : box11987_5_gram27.checkToFrom row11987Orientation.signs (fun _ => false) box11987_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box11987_5_gram27_run (by decide +kernel)

def box11987_5_gram25 : Tree 12 := .split 57 0x703242714031437043104210321070324031437021707130213043103210703240712170713021303210703221707130213032107032217071302130321070322170713021303210703221707130213032107032217071303210703232702170713021307032327070323270703232707230 0 5 (66518274603948) box11987_5_gram26 box11987_5_gram27
private theorem box11987_5_gram25_checked : box11987_5_gram25.checkToFrom row11987Orientation.signs (fun _ => false) box11987_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box11987_5_gram25_run box11987_5_gram25_left_eq box11987_5_gram25_right_eq box11987_5_gram26_checked box11987_5_gram27_checked

def box11987_5_gram1 : Tree 12 := .split 0 0x0 0 7 (114756288986714) box11987_5_gram2 box11987_5_gram25
theorem box11987_5_gram1_checked : box11987_5_gram1.checkToFrom row11987Orientation.signs (fun _ => false) box11987_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box11987_5_gram1_run box11987_5_gram1_left_eq box11987_5_gram1_right_eq box11987_5_gram2_checked box11987_5_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
