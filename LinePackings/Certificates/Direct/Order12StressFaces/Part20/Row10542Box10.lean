module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10542 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10542_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10542Pattern row10542Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box10542_10_start : Option (Grid 12) := box10542_10_startRows.map Grid.ofRows
private theorem box10542_10_start_eq : (some (angleStart row10542Pattern row10542Cuts (207482242207841, 207851678114774))) = box10542_10_start := by decide +kernel

private def box10542_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_start.bind (run row10542Orientation.signs 20 0x2130321021303210213032102130321021303210b0919031403121303210a9b4b194a08390834391))).map Grid.toRows)
private def box10542_10_gram0_run0 : Option (Grid 12) := box10542_10_gram0_run0Rows.map Grid.ofRows
private theorem box10542_10_gram0_run0_eq : (box10542_10_start.bind (run row10542Orientation.signs 20 0x2130321021303210213032102130321021303210b0919031403121303210a9b4b194a08390834391)) = box10542_10_gram0_run0 := by decide +kernel

private theorem box10542_10_gram0_run : box10542_10_start.bind (run row10542Orientation.signs 20 0x2130321021303210213032102130321021303210b0919031403121303210a9b4b194a08390834391) = box10542_10_gram0_run0 :=
  box10542_10_gram0_run0_eq

private def box10542_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_10_gram0_run0 0 0 1 10 (125033311641218) false).map Grid.toRows)
private def box10542_10_gram0_left : Option (Grid 12) := box10542_10_gram0_leftRows.map Grid.ofRows
private theorem box10542_10_gram0_left_eq : splitChild? row10542Orientation.signs box10542_10_gram0_run0 0 0 1 10 (125033311641218) false = box10542_10_gram0_left := by decide +kernel

private def box10542_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_10_gram0_run0 0 0 1 10 (125033311641218) true).map Grid.toRows)
private def box10542_10_gram0_right : Option (Grid 12) := box10542_10_gram0_rightRows.map Grid.ofRows
private theorem box10542_10_gram0_right_eq : splitChild? row10542Orientation.signs box10542_10_gram0_run0 0 0 1 10 (125033311641218) true = box10542_10_gram0_right := by decide +kernel

private def box10542_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_gram0_left.bind (run row10542Orientation.signs 11 0x81434310403143104031431040314310b1a440314310))).map Grid.toRows)
private def box10542_10_gram1_run0 : Option (Grid 12) := box10542_10_gram1_run0Rows.map Grid.ofRows
private theorem box10542_10_gram1_run0_eq : (box10542_10_gram0_left.bind (run row10542Orientation.signs 11 0x81434310403143104031431040314310b1a440314310)) = box10542_10_gram1_run0 := by decide +kernel

private theorem box10542_10_gram1_run : box10542_10_gram0_left.bind (run row10542Orientation.signs 11 0x81434310403143104031431040314310b1a440314310) = box10542_10_gram1_run0 :=
  box10542_10_gram1_run0_eq

private def box10542_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_10_gram1_run0 0 0 1 8 (152036890760348) false).map Grid.toRows)
private def box10542_10_gram1_left : Option (Grid 12) := box10542_10_gram1_leftRows.map Grid.ofRows
private theorem box10542_10_gram1_left_eq : splitChild? row10542Orientation.signs box10542_10_gram1_run0 0 0 1 8 (152036890760348) false = box10542_10_gram1_left := by decide +kernel

private def box10542_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_10_gram1_run0 0 0 1 8 (152036890760348) true).map Grid.toRows)
private def box10542_10_gram1_right : Option (Grid 12) := box10542_10_gram1_rightRows.map Grid.ofRows
private theorem box10542_10_gram1_right_eq : splitChild? row10542Orientation.signs box10542_10_gram1_run0 0 0 1 8 (152036890760348) true = box10542_10_gram1_right := by decide +kernel

private def box10542_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_gram1_left.bind (run row10542Orientation.signs 23 0x312021baa286a894b1848143b2a14391ba41a941a6808230a21060a8a1b4a0b4b1849184b08481434381a0818041))).map Grid.toRows)
private def box10542_10_gram2_run0 : Option (Grid 12) := box10542_10_gram2_run0Rows.map Grid.ofRows
private theorem box10542_10_gram2_run0_eq : (box10542_10_gram1_left.bind (run row10542Orientation.signs 23 0x312021baa286a894b1848143b2a14391ba41a941a6808230a21060a8a1b4a0b4b1849184b08481434381a0818041)) = box10542_10_gram2_run0 := by decide +kernel

private theorem box10542_10_gram2_run : box10542_10_gram1_left.bind (run row10542Orientation.signs 23 0x312021baa286a894b1848143b2a14391ba41a941a6808230a21060a8a1b4a0b4b1849184b08481434381a0818041) = box10542_10_gram2_run0 :=
  box10542_10_gram2_run0_eq

def box10542_10_gram2 : Tree 12 := .close 23 0x312021baa286a894b1848143b2a14391ba41a941a6808230a21060a8a1b4a0b4b1849184b08481434381a0818041
private theorem box10542_10_gram2_checked : box10542_10_gram2.checkToFrom row10542Orientation.signs (fun _ => false) box10542_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box10542_10_gram2_run (by decide +kernel)

private def box10542_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_gram1_right.bind (run row10542Orientation.signs 6 0xa0b4b0844391a1b4b1849184))).map Grid.toRows)
private def box10542_10_gram3_run0 : Option (Grid 12) := box10542_10_gram3_run0Rows.map Grid.ofRows
private theorem box10542_10_gram3_run0_eq : (box10542_10_gram1_right.bind (run row10542Orientation.signs 6 0xa0b4b0844391a1b4b1849184)) = box10542_10_gram3_run0 := by decide +kernel

private theorem box10542_10_gram3_run : box10542_10_gram1_right.bind (run row10542Orientation.signs 6 0xa0b4b0844391a1b4b1849184) = box10542_10_gram3_run0 :=
  box10542_10_gram3_run0_eq

private def box10542_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_10_gram3_run0 0 0 1 10 (83753558319195) false).map Grid.toRows)
private def box10542_10_gram3_left : Option (Grid 12) := box10542_10_gram3_leftRows.map Grid.ofRows
private theorem box10542_10_gram3_left_eq : splitChild? row10542Orientation.signs box10542_10_gram3_run0 0 0 1 10 (83753558319195) false = box10542_10_gram3_left := by decide +kernel

private def box10542_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_10_gram3_run0 0 0 1 10 (83753558319195) true).map Grid.toRows)
private def box10542_10_gram3_right : Option (Grid 12) := box10542_10_gram3_rightRows.map Grid.ofRows
private theorem box10542_10_gram3_right_eq : splitChild? row10542Orientation.signs box10542_10_gram3_run0 0 0 1 10 (83753558319195) true = box10542_10_gram3_right := by decide +kernel

private def box10542_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_gram3_left.bind (run row10542Orientation.signs 32 0xa2312130321021baba98a387a187a2b581a4ba8487a37183a87387a1b2a1a387a28687a37183a87387a1a68060a8a687a38787a3a87387a1a894a391ba41a941a0414031))).map Grid.toRows)
private def box10542_10_gram4_run0 : Option (Grid 12) := box10542_10_gram4_run0Rows.map Grid.ofRows
private theorem box10542_10_gram4_run0_eq : (box10542_10_gram3_left.bind (run row10542Orientation.signs 32 0xa2312130321021baba98a387a187a2b581a4ba8487a37183a87387a1b2a1a387a28687a37183a87387a1a68060a8a687a38787a3a87387a1a894a391ba41a941a0414031)) = box10542_10_gram4_run0 := by decide +kernel

private def box10542_10_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_gram4_run0.bind (run row10542Orientation.signs 2 0xa2312130))).map Grid.toRows)
private def box10542_10_gram4_run32 : Option (Grid 12) := box10542_10_gram4_run32Rows.map Grid.ofRows
private theorem box10542_10_gram4_run32_eq : (box10542_10_gram4_run0.bind (run row10542Orientation.signs 2 0xa2312130)) = box10542_10_gram4_run32 := by decide +kernel

private theorem box10542_10_gram4_run : box10542_10_gram3_left.bind (run row10542Orientation.signs 34 0xa2312130321021baba98a387a187a2b581a4ba8487a37183a87387a1b2a1a387a28687a37183a87387a1a68060a8a687a38787a3a87387a1a894a391ba41a941a0414031) = box10542_10_gram4_run32 :=
  run_from_eq row10542Orientation.signs 32 2 0xa2312130321021baba98a387a187a2b581a4ba8487a37183a87387a1b2a1a387a28687a37183a87387a1a68060a8a687a38787a3a87387a1a894a391ba41a941a0414031 box10542_10_gram4_run0_eq (box10542_10_gram4_run32_eq)

def box10542_10_gram4 : Tree 12 := .close 34 0xa2312130321021baba98a387a187a2b581a4ba8487a37183a87387a1b2a1a387a28687a37183a87387a1a68060a8a687a38787a3a87387a1a894a391ba41a941a0414031
private theorem box10542_10_gram4_checked : box10542_10_gram4.checkToFrom row10542Orientation.signs (fun _ => false) box10542_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box10542_10_gram4_run (by decide +kernel)

private def box10542_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_gram3_right.bind (run row10542Orientation.signs 1 0xa041))).map Grid.toRows)
private def box10542_10_gram5_run0 : Option (Grid 12) := box10542_10_gram5_run0Rows.map Grid.ofRows
private theorem box10542_10_gram5_run0_eq : (box10542_10_gram3_right.bind (run row10542Orientation.signs 1 0xa041)) = box10542_10_gram5_run0 := by decide +kernel

private theorem box10542_10_gram5_run : box10542_10_gram3_right.bind (run row10542Orientation.signs 1 0xa041) = box10542_10_gram5_run0 :=
  box10542_10_gram5_run0_eq

private def box10542_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_10_gram5_run0 0 0 1 8 (179944284437561) false).map Grid.toRows)
private def box10542_10_gram5_left : Option (Grid 12) := box10542_10_gram5_leftRows.map Grid.ofRows
private theorem box10542_10_gram5_left_eq : splitChild? row10542Orientation.signs box10542_10_gram5_run0 0 0 1 8 (179944284437561) false = box10542_10_gram5_left := by decide +kernel

private def box10542_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_10_gram5_run0 0 0 1 8 (179944284437561) true).map Grid.toRows)
private def box10542_10_gram5_right : Option (Grid 12) := box10542_10_gram5_rightRows.map Grid.ofRows
private theorem box10542_10_gram5_right_eq : splitChild? row10542Orientation.signs box10542_10_gram5_run0 0 0 1 8 (179944284437561) true = box10542_10_gram5_right := by decide +kernel

private def box10542_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_gram5_left.bind (run row10542Orientation.signs 22 0xb2a1b29192312130321021baa28682b1b2a1a680a286a086a894ba41a941a680823060a8b1849184a0818031))).map Grid.toRows)
private def box10542_10_gram6_run0 : Option (Grid 12) := box10542_10_gram6_run0Rows.map Grid.ofRows
private theorem box10542_10_gram6_run0_eq : (box10542_10_gram5_left.bind (run row10542Orientation.signs 22 0xb2a1b29192312130321021baa28682b1b2a1a680a286a086a894ba41a941a680823060a8b1849184a0818031)) = box10542_10_gram6_run0 := by decide +kernel

private theorem box10542_10_gram6_run : box10542_10_gram5_left.bind (run row10542Orientation.signs 22 0xb2a1b29192312130321021baa28682b1b2a1a680a286a086a894ba41a941a680823060a8b1849184a0818031) = box10542_10_gram6_run0 :=
  box10542_10_gram6_run0_eq

def box10542_10_gram6 : Tree 12 := .close 22 0xb2a1b29192312130321021baa28682b1b2a1a680a286a086a894ba41a941a680823060a8b1849184a0818031
private theorem box10542_10_gram6_checked : box10542_10_gram6.checkToFrom row10542Orientation.signs (fun _ => false) box10542_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box10542_10_gram6_run (by decide +kernel)

private def box10542_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_gram5_right.bind (run row10542Orientation.signs 14 0x903193b8b384403143b8b39193b8b384b39143918230b18491848031))).map Grid.toRows)
private def box10542_10_gram7_run0 : Option (Grid 12) := box10542_10_gram7_run0Rows.map Grid.ofRows
private theorem box10542_10_gram7_run0_eq : (box10542_10_gram5_right.bind (run row10542Orientation.signs 14 0x903193b8b384403143b8b39193b8b384b39143918230b18491848031)) = box10542_10_gram7_run0 := by decide +kernel

private theorem box10542_10_gram7_run : box10542_10_gram5_right.bind (run row10542Orientation.signs 14 0x903193b8b384403143b8b39193b8b384b39143918230b18491848031) = box10542_10_gram7_run0 :=
  box10542_10_gram7_run0_eq

private def box10542_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_10_gram7_run0 0 0 1 10 (104393434980206) false).map Grid.toRows)
private def box10542_10_gram7_left : Option (Grid 12) := box10542_10_gram7_leftRows.map Grid.ofRows
private theorem box10542_10_gram7_left_eq : splitChild? row10542Orientation.signs box10542_10_gram7_run0 0 0 1 10 (104393434980206) false = box10542_10_gram7_left := by decide +kernel

private def box10542_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_10_gram7_run0 0 0 1 10 (104393434980206) true).map Grid.toRows)
private def box10542_10_gram7_right : Option (Grid 12) := box10542_10_gram7_rightRows.map Grid.ofRows
private theorem box10542_10_gram7_right_eq : splitChild? row10542Orientation.signs box10542_10_gram7_run0 0 0 1 10 (104393434980206) true = box10542_10_gram7_right := by decide +kernel

private def box10542_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_gram7_left.bind (run row10542Orientation.signs 24 0x10b990b8b098b0948094906292312130321021baa2b5b2a160a8a2b5b2a1a2b5b2a1a286a68060a8a894a081ba41a941))).map Grid.toRows)
private def box10542_10_gram8_run0 : Option (Grid 12) := box10542_10_gram8_run0Rows.map Grid.ofRows
private theorem box10542_10_gram8_run0_eq : (box10542_10_gram7_left.bind (run row10542Orientation.signs 24 0x10b990b8b098b0948094906292312130321021baa2b5b2a160a8a2b5b2a1a2b5b2a1a286a68060a8a894a081ba41a941)) = box10542_10_gram8_run0 := by decide +kernel

private theorem box10542_10_gram8_run : box10542_10_gram7_left.bind (run row10542Orientation.signs 24 0x10b990b8b098b0948094906292312130321021baa2b5b2a160a8a2b5b2a1a2b5b2a1a286a68060a8a894a081ba41a941) = box10542_10_gram8_run0 :=
  box10542_10_gram8_run0_eq

def box10542_10_gram8 : Tree 12 := .close 24 0x10b990b8b098b0948094906292312130321021baa2b5b2a160a8a2b5b2a1a2b5b2a1a286a68060a8a894a081ba41a941
private theorem box10542_10_gram8_checked : box10542_10_gram8.checkToFrom row10542Orientation.signs (fun _ => false) box10542_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box10542_10_gram8_run (by decide +kernel)

private def box10542_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_gram7_right.bind (run row10542Orientation.signs 6 0xa680a083a391a941a841a041))).map Grid.toRows)
private def box10542_10_gram9_run0 : Option (Grid 12) := box10542_10_gram9_run0Rows.map Grid.ofRows
private theorem box10542_10_gram9_run0_eq : (box10542_10_gram7_right.bind (run row10542Orientation.signs 6 0xa680a083a391a941a841a041)) = box10542_10_gram9_run0 := by decide +kernel

private theorem box10542_10_gram9_run : box10542_10_gram7_right.bind (run row10542Orientation.signs 6 0xa680a083a391a941a841a041) = box10542_10_gram9_run0 :=
  box10542_10_gram9_run0_eq

private def box10542_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_10_gram9_run0 0 0 1 8 (193897981276167) false).map Grid.toRows)
private def box10542_10_gram9_left : Option (Grid 12) := box10542_10_gram9_leftRows.map Grid.ofRows
private theorem box10542_10_gram9_left_eq : splitChild? row10542Orientation.signs box10542_10_gram9_run0 0 0 1 8 (193897981276167) false = box10542_10_gram9_left := by decide +kernel

private def box10542_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_10_gram9_run0 0 0 1 8 (193897981276167) true).map Grid.toRows)
private def box10542_10_gram9_right : Option (Grid 12) := box10542_10_gram9_rightRows.map Grid.ofRows
private theorem box10542_10_gram9_right_eq : splitChild? row10542Orientation.signs box10542_10_gram9_run0 0 0 1 8 (193897981276167) true = box10542_10_gram9_right := by decide +kernel

private def box10542_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_gram9_left.bind (run row10542Orientation.signs 18 0x92b1b29192312130b210321021baa2b5b084b2a1ba414031a286b18491844381a8418031))).map Grid.toRows)
private def box10542_10_gram10_run0 : Option (Grid 12) := box10542_10_gram10_run0Rows.map Grid.ofRows
private theorem box10542_10_gram10_run0_eq : (box10542_10_gram9_left.bind (run row10542Orientation.signs 18 0x92b1b29192312130b210321021baa2b5b084b2a1ba414031a286b18491844381a8418031)) = box10542_10_gram10_run0 := by decide +kernel

private theorem box10542_10_gram10_run : box10542_10_gram9_left.bind (run row10542Orientation.signs 18 0x92b1b29192312130b210321021baa2b5b084b2a1ba414031a286b18491844381a8418031) = box10542_10_gram10_run0 :=
  box10542_10_gram10_run0_eq

def box10542_10_gram10 : Tree 12 := .close 18 0x92b1b29192312130b210321021baa2b5b084b2a1ba414031a286b18491844381a8418031
private theorem box10542_10_gram10_checked : box10542_10_gram10.checkToFrom row10542Orientation.signs (fun _ => false) box10542_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box10542_10_gram10_run (by decide +kernel)

private def box10542_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_gram9_right.bind (run row10542Orientation.signs 20 0x9062923190312130321021ba93b860a8a2b5b384b2a1b3914391ba41a286b1849184a081a8418031))).map Grid.toRows)
private def box10542_10_gram11_run0 : Option (Grid 12) := box10542_10_gram11_run0Rows.map Grid.ofRows
private theorem box10542_10_gram11_run0_eq : (box10542_10_gram9_right.bind (run row10542Orientation.signs 20 0x9062923190312130321021ba93b860a8a2b5b384b2a1b3914391ba41a286b1849184a081a8418031)) = box10542_10_gram11_run0 := by decide +kernel

private theorem box10542_10_gram11_run : box10542_10_gram9_right.bind (run row10542Orientation.signs 20 0x9062923190312130321021ba93b860a8a2b5b384b2a1b3914391ba41a286b1849184a081a8418031) = box10542_10_gram11_run0 :=
  box10542_10_gram11_run0_eq

def box10542_10_gram11 : Tree 12 := .close 20 0x9062923190312130321021ba93b860a8a2b5b384b2a1b3914391ba41a286b1849184a081a8418031
private theorem box10542_10_gram11_checked : box10542_10_gram11.checkToFrom row10542Orientation.signs (fun _ => false) box10542_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box10542_10_gram11_run (by decide +kernel)

def box10542_10_gram9 : Tree 12 := .split 6 0xa680a083a391a941a841a041 1 8 (193897981276167) box10542_10_gram10 box10542_10_gram11
private theorem box10542_10_gram9_checked : box10542_10_gram9.checkToFrom row10542Orientation.signs (fun _ => false) box10542_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box10542_10_gram9_run box10542_10_gram9_left_eq box10542_10_gram9_right_eq box10542_10_gram10_checked box10542_10_gram11_checked

def box10542_10_gram7 : Tree 12 := .split 14 0x903193b8b384403143b8b39193b8b384b39143918230b18491848031 1 10 (104393434980206) box10542_10_gram8 box10542_10_gram9
private theorem box10542_10_gram7_checked : box10542_10_gram7.checkToFrom row10542Orientation.signs (fun _ => false) box10542_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box10542_10_gram7_run box10542_10_gram7_left_eq box10542_10_gram7_right_eq box10542_10_gram8_checked box10542_10_gram9_checked

def box10542_10_gram5 : Tree 12 := .split 1 0xa041 1 8 (179944284437561) box10542_10_gram6 box10542_10_gram7
private theorem box10542_10_gram5_checked : box10542_10_gram5.checkToFrom row10542Orientation.signs (fun _ => false) box10542_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box10542_10_gram5_run box10542_10_gram5_left_eq box10542_10_gram5_right_eq box10542_10_gram6_checked box10542_10_gram7_checked

def box10542_10_gram3 : Tree 12 := .split 6 0xa0b4b0844391a1b4b1849184 1 10 (83753558319195) box10542_10_gram4 box10542_10_gram5
private theorem box10542_10_gram3_checked : box10542_10_gram3.checkToFrom row10542Orientation.signs (fun _ => false) box10542_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box10542_10_gram3_run box10542_10_gram3_left_eq box10542_10_gram3_right_eq box10542_10_gram4_checked box10542_10_gram5_checked

def box10542_10_gram1 : Tree 12 := .split 11 0x81434310403143104031431040314310b1a440314310 1 8 (152036890760348) box10542_10_gram2 box10542_10_gram3
private theorem box10542_10_gram1_checked : box10542_10_gram1.checkToFrom row10542Orientation.signs (fun _ => false) box10542_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box10542_10_gram1_run box10542_10_gram1_left_eq box10542_10_gram1_right_eq box10542_10_gram2_checked box10542_10_gram3_checked

private def box10542_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_gram0_right.bind (run row10542Orientation.signs 7 0x4310814340314310a04140314310))).map Grid.toRows)
private def box10542_10_gram12_run0 : Option (Grid 12) := box10542_10_gram12_run0Rows.map Grid.ofRows
private theorem box10542_10_gram12_run0_eq : (box10542_10_gram0_right.bind (run row10542Orientation.signs 7 0x4310814340314310a04140314310)) = box10542_10_gram12_run0 := by decide +kernel

private theorem box10542_10_gram12_run : box10542_10_gram0_right.bind (run row10542Orientation.signs 7 0x4310814340314310a04140314310) = box10542_10_gram12_run0 :=
  box10542_10_gram12_run0_eq

private def box10542_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_10_gram12_run0 0 0 1 8 (152036890760348) false).map Grid.toRows)
private def box10542_10_gram12_left : Option (Grid 12) := box10542_10_gram12_leftRows.map Grid.ofRows
private theorem box10542_10_gram12_left_eq : splitChild? row10542Orientation.signs box10542_10_gram12_run0 0 0 1 8 (152036890760348) false = box10542_10_gram12_left := by decide +kernel

private def box10542_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_10_gram12_run0 0 0 1 8 (152036890760348) true).map Grid.toRows)
private def box10542_10_gram12_right : Option (Grid 12) := box10542_10_gram12_rightRows.map Grid.ofRows
private theorem box10542_10_gram12_right_eq : splitChild? row10542Orientation.signs box10542_10_gram12_run0 0 0 1 8 (152036890760348) true = box10542_10_gram12_right := by decide +kernel

private def box10542_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_gram12_left.bind (run row10542Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10542_10_gram13_run0 : Option (Grid 12) := box10542_10_gram13_run0Rows.map Grid.ofRows
private theorem box10542_10_gram13_run0_eq : (box10542_10_gram12_left.bind (run row10542Orientation.signs 5 0x30414380804140314381)) = box10542_10_gram13_run0 := by decide +kernel

private theorem box10542_10_gram13_run : box10542_10_gram12_left.bind (run row10542Orientation.signs 5 0x30414380804140314381) = box10542_10_gram13_run0 :=
  box10542_10_gram13_run0_eq

def box10542_10_gram13 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10542_10_gram13_checked : box10542_10_gram13.checkToFrom row10542Orientation.signs (fun _ => false) box10542_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box10542_10_gram13_run (by decide +kernel)

private theorem box10542_10_gram14_run : box10542_10_gram12_right.bind (run row10542Orientation.signs 0 0x0) = box10542_10_gram12_right :=
  run_from_zero row10542Orientation.signs 0 box10542_10_gram12_right

private def box10542_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_10_gram12_right 0 0 1 10 (166442494877996) false).map Grid.toRows)
private def box10542_10_gram14_left : Option (Grid 12) := box10542_10_gram14_leftRows.map Grid.ofRows
private theorem box10542_10_gram14_left_eq : splitChild? row10542Orientation.signs box10542_10_gram12_right 0 0 1 10 (166442494877996) false = box10542_10_gram14_left := by decide +kernel

private def box10542_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_10_gram12_right 0 0 1 10 (166442494877996) true).map Grid.toRows)
private def box10542_10_gram14_right : Option (Grid 12) := box10542_10_gram14_rightRows.map Grid.ofRows
private theorem box10542_10_gram14_right_eq : splitChild? row10542Orientation.signs box10542_10_gram12_right 0 0 1 10 (166442494877996) true = box10542_10_gram14_right := by decide +kernel

private theorem box10542_10_gram15_run : box10542_10_gram14_left.bind (run row10542Orientation.signs 0 0x0) = box10542_10_gram14_left :=
  run_from_zero row10542Orientation.signs 0 box10542_10_gram14_left

private def box10542_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_10_gram14_left 0 0 1 8 (179944284437561) false).map Grid.toRows)
private def box10542_10_gram15_left : Option (Grid 12) := box10542_10_gram15_leftRows.map Grid.ofRows
private theorem box10542_10_gram15_left_eq : splitChild? row10542Orientation.signs box10542_10_gram14_left 0 0 1 8 (179944284437561) false = box10542_10_gram15_left := by decide +kernel

private def box10542_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_10_gram14_left 0 0 1 8 (179944284437561) true).map Grid.toRows)
private def box10542_10_gram15_right : Option (Grid 12) := box10542_10_gram15_rightRows.map Grid.ofRows
private theorem box10542_10_gram15_right_eq : splitChild? row10542Orientation.signs box10542_10_gram14_left 0 0 1 8 (179944284437561) true = box10542_10_gram15_right := by decide +kernel

private def box10542_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_gram15_left.bind (run row10542Orientation.signs 21 0x906292319031324042969231403164804310421060a893844031431040314310403143919184a0838031))).map Grid.toRows)
private def box10542_10_gram16_run0 : Option (Grid 12) := box10542_10_gram16_run0Rows.map Grid.ofRows
private theorem box10542_10_gram16_run0_eq : (box10542_10_gram15_left.bind (run row10542Orientation.signs 21 0x906292319031324042969231403164804310421060a893844031431040314310403143919184a0838031)) = box10542_10_gram16_run0 := by decide +kernel

private theorem box10542_10_gram16_run : box10542_10_gram15_left.bind (run row10542Orientation.signs 21 0x906292319031324042969231403164804310421060a893844031431040314310403143919184a0838031) = box10542_10_gram16_run0 :=
  box10542_10_gram16_run0_eq

def box10542_10_gram16 : Tree 12 := .close 21 0x906292319031324042969231403164804310421060a893844031431040314310403143919184a0838031
private theorem box10542_10_gram16_checked : box10542_10_gram16.checkToFrom row10542Orientation.signs (fun _ => false) box10542_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box10542_10_gram16_run (by decide +kernel)

private def box10542_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_gram15_right.bind (run row10542Orientation.signs 3 0x4391b1849184))).map Grid.toRows)
private def box10542_10_gram17_run0 : Option (Grid 12) := box10542_10_gram17_run0Rows.map Grid.ofRows
private theorem box10542_10_gram17_run0_eq : (box10542_10_gram15_right.bind (run row10542Orientation.signs 3 0x4391b1849184)) = box10542_10_gram17_run0 := by decide +kernel

private theorem box10542_10_gram17_run : box10542_10_gram15_right.bind (run row10542Orientation.signs 3 0x4391b1849184) = box10542_10_gram17_run0 :=
  box10542_10_gram17_run0_eq

private def box10542_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_10_gram17_run0 0 0 1 10 (145737903259607) false).map Grid.toRows)
private def box10542_10_gram17_left : Option (Grid 12) := box10542_10_gram17_leftRows.map Grid.ofRows
private theorem box10542_10_gram17_left_eq : splitChild? row10542Orientation.signs box10542_10_gram17_run0 0 0 1 10 (145737903259607) false = box10542_10_gram17_left := by decide +kernel

private def box10542_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_10_gram17_run0 0 0 1 10 (145737903259607) true).map Grid.toRows)
private def box10542_10_gram17_right : Option (Grid 12) := box10542_10_gram17_rightRows.map Grid.ofRows
private theorem box10542_10_gram17_right_eq : splitChild? row10542Orientation.signs box10542_10_gram17_run0 0 0 1 10 (145737903259607) true = box10542_10_gram17_right := by decide +kernel

private def box10542_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_gram17_left.bind (run row10542Orientation.signs 10 0xba8585baba8585baba8585baba8585baba41a841))).map Grid.toRows)
private def box10542_10_gram18_run0 : Option (Grid 12) := box10542_10_gram18_run0Rows.map Grid.ofRows
private theorem box10542_10_gram18_run0_eq : (box10542_10_gram17_left.bind (run row10542Orientation.signs 10 0xba8585baba8585baba8585baba8585baba41a841)) = box10542_10_gram18_run0 := by decide +kernel

private theorem box10542_10_gram18_run : box10542_10_gram17_left.bind (run row10542Orientation.signs 10 0xba8585baba8585baba8585baba8585baba41a841) = box10542_10_gram18_run0 :=
  box10542_10_gram18_run0_eq

private def box10542_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_10_gram18_run0 0 0 1 8 (193897981276167) false).map Grid.toRows)
private def box10542_10_gram18_left : Option (Grid 12) := box10542_10_gram18_leftRows.map Grid.ofRows
private theorem box10542_10_gram18_left_eq : splitChild? row10542Orientation.signs box10542_10_gram18_run0 0 0 1 8 (193897981276167) false = box10542_10_gram18_left := by decide +kernel

private def box10542_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_10_gram18_run0 0 0 1 8 (193897981276167) true).map Grid.toRows)
private def box10542_10_gram18_right : Option (Grid 12) := box10542_10_gram18_rightRows.map Grid.ofRows
private theorem box10542_10_gram18_right_eq : splitChild? row10542Orientation.signs box10542_10_gram18_run0 0 0 1 8 (193897981276167) true = box10542_10_gram18_right := by decide +kernel

private def box10542_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_gram18_left.bind (run row10542Orientation.signs 28 0xb291923121b02130b210321021baa2b5ba85b084b2a1403185baa296ba854391ba41a9419231a68085ba60a8b18491844381a081a8418031))).map Grid.toRows)
private def box10542_10_gram19_run0 : Option (Grid 12) := box10542_10_gram19_run0Rows.map Grid.ofRows
private theorem box10542_10_gram19_run0_eq : (box10542_10_gram18_left.bind (run row10542Orientation.signs 28 0xb291923121b02130b210321021baa2b5ba85b084b2a1403185baa296ba854391ba41a9419231a68085ba60a8b18491844381a081a8418031)) = box10542_10_gram19_run0 := by decide +kernel

private theorem box10542_10_gram19_run : box10542_10_gram18_left.bind (run row10542Orientation.signs 28 0xb291923121b02130b210321021baa2b5ba85b084b2a1403185baa296ba854391ba41a9419231a68085ba60a8b18491844381a081a8418031) = box10542_10_gram19_run0 :=
  box10542_10_gram19_run0_eq

def box10542_10_gram19 : Tree 12 := .close 28 0xb291923121b02130b210321021baa2b5ba85b084b2a1403185baa296ba854391ba41a9419231a68085ba60a8b18491844381a081a8418031
private theorem box10542_10_gram19_checked : box10542_10_gram19.checkToFrom row10542Orientation.signs (fun _ => false) box10542_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box10542_10_gram19_run (by decide +kernel)

private def box10542_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_gram18_right.bind (run row10542Orientation.signs 29 0x906292312130321021ba60a8a2b5ba85b2a1a2b5b2a1a296a68085baba85a083a391ba41a9419231903185ba93b8b384b18491844381a8418031))).map Grid.toRows)
private def box10542_10_gram20_run0 : Option (Grid 12) := box10542_10_gram20_run0Rows.map Grid.ofRows
private theorem box10542_10_gram20_run0_eq : (box10542_10_gram18_right.bind (run row10542Orientation.signs 29 0x906292312130321021ba60a8a2b5ba85b2a1a2b5b2a1a296a68085baba85a083a391ba41a9419231903185ba93b8b384b18491844381a8418031)) = box10542_10_gram20_run0 := by decide +kernel

private theorem box10542_10_gram20_run : box10542_10_gram18_right.bind (run row10542Orientation.signs 29 0x906292312130321021ba60a8a2b5ba85b2a1a2b5b2a1a296a68085baba85a083a391ba41a9419231903185ba93b8b384b18491844381a8418031) = box10542_10_gram20_run0 :=
  box10542_10_gram20_run0_eq

def box10542_10_gram20 : Tree 12 := .close 29 0x906292312130321021ba60a8a2b5ba85b2a1a2b5b2a1a296a68085baba85a083a391ba41a9419231903185ba93b8b384b18491844381a8418031
private theorem box10542_10_gram20_checked : box10542_10_gram20.checkToFrom row10542Orientation.signs (fun _ => false) box10542_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box10542_10_gram20_run (by decide +kernel)

def box10542_10_gram18 : Tree 12 := .split 10 0xba8585baba8585baba8585baba8585baba41a841 1 8 (193897981276167) box10542_10_gram19 box10542_10_gram20
private theorem box10542_10_gram18_checked : box10542_10_gram18.checkToFrom row10542Orientation.signs (fun _ => false) box10542_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box10542_10_gram18_run box10542_10_gram18_left_eq box10542_10_gram18_right_eq box10542_10_gram19_checked box10542_10_gram20_checked

private def box10542_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_gram17_right.bind (run row10542Orientation.signs 6 0xba8585baba8551a4ba41a041))).map Grid.toRows)
private def box10542_10_gram21_run0 : Option (Grid 12) := box10542_10_gram21_run0Rows.map Grid.ofRows
private theorem box10542_10_gram21_run0_eq : (box10542_10_gram17_right.bind (run row10542Orientation.signs 6 0xba8585baba8551a4ba41a041)) = box10542_10_gram21_run0 := by decide +kernel

private theorem box10542_10_gram21_run : box10542_10_gram17_right.bind (run row10542Orientation.signs 6 0xba8585baba8551a4ba41a041) = box10542_10_gram21_run0 :=
  box10542_10_gram21_run0_eq

private def box10542_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_10_gram21_run0 0 0 1 8 (193897981276167) false).map Grid.toRows)
private def box10542_10_gram21_left : Option (Grid 12) := box10542_10_gram21_leftRows.map Grid.ofRows
private theorem box10542_10_gram21_left_eq : splitChild? row10542Orientation.signs box10542_10_gram21_run0 0 0 1 8 (193897981276167) false = box10542_10_gram21_left := by decide +kernel

private def box10542_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_10_gram21_run0 0 0 1 8 (193897981276167) true).map Grid.toRows)
private def box10542_10_gram21_right : Option (Grid 12) := box10542_10_gram21_rightRows.map Grid.ofRows
private theorem box10542_10_gram21_right_eq : splitChild? row10542Orientation.signs box10542_10_gram21_run0 0 0 1 8 (193897981276167) true = box10542_10_gram21_right := by decide +kernel

private def box10542_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_gram21_left.bind (run row10542Orientation.signs 32 0x9062923132403210429621a56480421051ba60a8ba85519392319031403185ba53ba93b853a8ba85b384b391a3914391ba41a94185bab1849184a0834381a8418031))).map Grid.toRows)
private def box10542_10_gram22_run0 : Option (Grid 12) := box10542_10_gram22_run0Rows.map Grid.ofRows
private theorem box10542_10_gram22_run0_eq : (box10542_10_gram21_left.bind (run row10542Orientation.signs 32 0x9062923132403210429621a56480421051ba60a8ba85519392319031403185ba53ba93b853a8ba85b384b391a3914391ba41a94185bab1849184a0834381a8418031)) = box10542_10_gram22_run0 := by decide +kernel

private def box10542_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_gram22_run0.bind (run row10542Orientation.signs 1 0x9062))).map Grid.toRows)
private def box10542_10_gram22_run32 : Option (Grid 12) := box10542_10_gram22_run32Rows.map Grid.ofRows
private theorem box10542_10_gram22_run32_eq : (box10542_10_gram22_run0.bind (run row10542Orientation.signs 1 0x9062)) = box10542_10_gram22_run32 := by decide +kernel

private theorem box10542_10_gram22_run : box10542_10_gram21_left.bind (run row10542Orientation.signs 33 0x9062923132403210429621a56480421051ba60a8ba85519392319031403185ba53ba93b853a8ba85b384b391a3914391ba41a94185bab1849184a0834381a8418031) = box10542_10_gram22_run32 :=
  run_from_eq row10542Orientation.signs 32 1 0x9062923132403210429621a56480421051ba60a8ba85519392319031403185ba53ba93b853a8ba85b384b391a3914391ba41a94185bab1849184a0834381a8418031 box10542_10_gram22_run0_eq (box10542_10_gram22_run32_eq)

def box10542_10_gram22 : Tree 12 := .close 33 0x9062923132403210429621a56480421051ba60a8ba85519392319031403185ba53ba93b853a8ba85b384b391a3914391ba41a94185bab1849184a0834381a8418031
private theorem box10542_10_gram22_checked : box10542_10_gram22.checkToFrom row10542Orientation.signs (fun _ => false) box10542_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box10542_10_gram22_run (by decide +kernel)

private def box10542_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_gram21_right.bind (run row10542Orientation.signs 32 0x50ba95b8ba8585baba8595a3903185ba51b993b895a853a850a8ba85b384b084403185ba53b843b8a8b5b391a3914391ba41a941923193b8b384b184918443818031))).map Grid.toRows)
private def box10542_10_gram23_run0 : Option (Grid 12) := box10542_10_gram23_run0Rows.map Grid.ofRows
private theorem box10542_10_gram23_run0_eq : (box10542_10_gram21_right.bind (run row10542Orientation.signs 32 0x50ba95b8ba8585baba8595a3903185ba51b993b895a853a850a8ba85b384b084403185ba53b843b8a8b5b391a3914391ba41a941923193b8b384b184918443818031)) = box10542_10_gram23_run0 := by decide +kernel

private def box10542_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_gram23_run0.bind (run row10542Orientation.signs 1 0x50ba))).map Grid.toRows)
private def box10542_10_gram23_run32 : Option (Grid 12) := box10542_10_gram23_run32Rows.map Grid.ofRows
private theorem box10542_10_gram23_run32_eq : (box10542_10_gram23_run0.bind (run row10542Orientation.signs 1 0x50ba)) = box10542_10_gram23_run32 := by decide +kernel

private theorem box10542_10_gram23_run : box10542_10_gram21_right.bind (run row10542Orientation.signs 33 0x50ba95b8ba8585baba8595a3903185ba51b993b895a853a850a8ba85b384b084403185ba53b843b8a8b5b391a3914391ba41a941923193b8b384b184918443818031) = box10542_10_gram23_run32 :=
  run_from_eq row10542Orientation.signs 32 1 0x50ba95b8ba8585baba8595a3903185ba51b993b895a853a850a8ba85b384b084403185ba53b843b8a8b5b391a3914391ba41a941923193b8b384b184918443818031 box10542_10_gram23_run0_eq (box10542_10_gram23_run32_eq)

private def box10542_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_10_gram23_run32 0 0 1 10 (156090199068801) false).map Grid.toRows)
private def box10542_10_gram23_left : Option (Grid 12) := box10542_10_gram23_leftRows.map Grid.ofRows
private theorem box10542_10_gram23_left_eq : splitChild? row10542Orientation.signs box10542_10_gram23_run32 0 0 1 10 (156090199068801) false = box10542_10_gram23_left := by decide +kernel

private def box10542_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_10_gram23_run32 0 0 1 10 (156090199068801) true).map Grid.toRows)
private def box10542_10_gram23_right : Option (Grid 12) := box10542_10_gram23_rightRows.map Grid.ofRows
private theorem box10542_10_gram23_right_eq : splitChild? row10542Orientation.signs box10542_10_gram23_run32 0 0 1 10 (156090199068801) true = box10542_10_gram23_right := by decide +kernel

private def box10542_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_gram23_left.bind (run row10542Orientation.signs 16 0x932121b0b240b230213042103210b2a521a5a29051baa0839052a391ba41a941))).map Grid.toRows)
private def box10542_10_gram24_run0 : Option (Grid 12) := box10542_10_gram24_run0Rows.map Grid.ofRows
private theorem box10542_10_gram24_run0_eq : (box10542_10_gram23_left.bind (run row10542Orientation.signs 16 0x932121b0b240b230213042103210b2a521a5a29051baa0839052a391ba41a941)) = box10542_10_gram24_run0 := by decide +kernel

private theorem box10542_10_gram24_run : box10542_10_gram23_left.bind (run row10542Orientation.signs 16 0x932121b0b240b230213042103210b2a521a5a29051baa0839052a391ba41a941) = box10542_10_gram24_run0 :=
  box10542_10_gram24_run0_eq

def box10542_10_gram24 : Tree 12 := .close 16 0x932121b0b240b230213042103210b2a521a5a29051baa0839052a391ba41a941
private theorem box10542_10_gram24_checked : box10542_10_gram24.checkToFrom row10542Orientation.signs (fun _ => false) box10542_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box10542_10_gram24_run (by decide +kernel)

private def box10542_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_gram23_right.bind (run row10542Orientation.signs 11 0x312032a521a5a271a29053ba51ba9052a391a941a041))).map Grid.toRows)
private def box10542_10_gram25_run0 : Option (Grid 12) := box10542_10_gram25_run0Rows.map Grid.ofRows
private theorem box10542_10_gram25_run0_eq : (box10542_10_gram23_right.bind (run row10542Orientation.signs 11 0x312032a521a5a271a29053ba51ba9052a391a941a041)) = box10542_10_gram25_run0 := by decide +kernel

private theorem box10542_10_gram25_run : box10542_10_gram23_right.bind (run row10542Orientation.signs 11 0x312032a521a5a271a29053ba51ba9052a391a941a041) = box10542_10_gram25_run0 :=
  box10542_10_gram25_run0_eq

def box10542_10_gram25 : Tree 12 := .close 11 0x312032a521a5a271a29053ba51ba9052a391a941a041
private theorem box10542_10_gram25_checked : box10542_10_gram25.checkToFrom row10542Orientation.signs (fun _ => false) box10542_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box10542_10_gram25_run (by decide +kernel)

def box10542_10_gram23 : Tree 12 := .split 33 0x50ba95b8ba8585baba8595a3903185ba51b993b895a853a850a8ba85b384b084403185ba53b843b8a8b5b391a3914391ba41a941923193b8b384b184918443818031 1 10 (156090199068801) box10542_10_gram24 box10542_10_gram25
private theorem box10542_10_gram23_checked : box10542_10_gram23.checkToFrom row10542Orientation.signs (fun _ => false) box10542_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box10542_10_gram23_run box10542_10_gram23_left_eq box10542_10_gram23_right_eq box10542_10_gram24_checked box10542_10_gram25_checked

def box10542_10_gram21 : Tree 12 := .split 6 0xba8585baba8551a4ba41a041 1 8 (193897981276167) box10542_10_gram22 box10542_10_gram23
private theorem box10542_10_gram21_checked : box10542_10_gram21.checkToFrom row10542Orientation.signs (fun _ => false) box10542_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box10542_10_gram21_run box10542_10_gram21_left_eq box10542_10_gram21_right_eq box10542_10_gram22_checked box10542_10_gram23_checked

def box10542_10_gram17 : Tree 12 := .split 3 0x4391b1849184 1 10 (145737903259607) box10542_10_gram18 box10542_10_gram21
private theorem box10542_10_gram17_checked : box10542_10_gram17.checkToFrom row10542Orientation.signs (fun _ => false) box10542_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box10542_10_gram17_run box10542_10_gram17_left_eq box10542_10_gram17_right_eq box10542_10_gram18_checked box10542_10_gram21_checked

def box10542_10_gram15 : Tree 12 := .split 0 0x0 1 8 (179944284437561) box10542_10_gram16 box10542_10_gram17
private theorem box10542_10_gram15_checked : box10542_10_gram15.checkToFrom row10542Orientation.signs (fun _ => false) box10542_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box10542_10_gram15_run box10542_10_gram15_left_eq box10542_10_gram15_right_eq box10542_10_gram16_checked box10542_10_gram17_checked

private def box10542_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_gram14_right.bind (run row10542Orientation.signs 22 0x4310a2714031a680431071a380a3a39140314310ba85a9b44391ba4140314310b184918481a3a391a0414031))).map Grid.toRows)
private def box10542_10_gram26_run0 : Option (Grid 12) := box10542_10_gram26_run0Rows.map Grid.ofRows
private theorem box10542_10_gram26_run0_eq : (box10542_10_gram14_right.bind (run row10542Orientation.signs 22 0x4310a2714031a680431071a380a3a39140314310ba85a9b44391ba4140314310b184918481a3a391a0414031)) = box10542_10_gram26_run0 := by decide +kernel

private theorem box10542_10_gram26_run : box10542_10_gram14_right.bind (run row10542Orientation.signs 22 0x4310a2714031a680431071a380a3a39140314310ba85a9b44391ba4140314310b184918481a3a391a0414031) = box10542_10_gram26_run0 :=
  box10542_10_gram26_run0_eq

private def box10542_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_10_gram26_run0 0 0 1 8 (180001368390729) false).map Grid.toRows)
private def box10542_10_gram26_left : Option (Grid 12) := box10542_10_gram26_leftRows.map Grid.ofRows
private theorem box10542_10_gram26_left_eq : splitChild? row10542Orientation.signs box10542_10_gram26_run0 0 0 1 8 (180001368390729) false = box10542_10_gram26_left := by decide +kernel

private def box10542_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_10_gram26_run0 0 0 1 8 (180001368390729) true).map Grid.toRows)
private def box10542_10_gram26_right : Option (Grid 12) := box10542_10_gram26_rightRows.map Grid.ofRows
private theorem box10542_10_gram26_right_eq : splitChild? row10542Orientation.signs box10542_10_gram26_run0 0 0 1 8 (180001368390729) true = box10542_10_gram26_right := by decide +kernel

private def box10542_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_gram26_left.bind (run row10542Orientation.signs 11 0x4098809490629231403132a060a89184a08343818031))).map Grid.toRows)
private def box10542_10_gram27_run0 : Option (Grid 12) := box10542_10_gram27_run0Rows.map Grid.ofRows
private theorem box10542_10_gram27_run0_eq : (box10542_10_gram26_left.bind (run row10542Orientation.signs 11 0x4098809490629231403132a060a89184a08343818031)) = box10542_10_gram27_run0 := by decide +kernel

private theorem box10542_10_gram27_run : box10542_10_gram26_left.bind (run row10542Orientation.signs 11 0x4098809490629231403132a060a89184a08343818031) = box10542_10_gram27_run0 :=
  box10542_10_gram27_run0_eq

def box10542_10_gram27 : Tree 12 := .close 11 0x4098809490629231403132a060a89184a08343818031
private theorem box10542_10_gram27_checked : box10542_10_gram27.checkToFrom row10542Orientation.signs (fun _ => false) box10542_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box10542_10_gram27_run (by decide +kernel)

private def box10542_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_gram26_right.bind (run row10542Orientation.signs 32 0xb291923121b0b2a0b190a2802130321082b9b098b2a5b09421939062ba41923132a0a2902170a2b5b2a372a370a3a19370839062a391a271ba41a94192319031403132a093b843b8ba85b384b08487a3a193b391a271a94185ba93b843b860a8b38471a3a193b391a3914391ba41a941b184918443818031))).map Grid.toRows)
private def box10542_10_gram28_run0 : Option (Grid 12) := box10542_10_gram28_run0Rows.map Grid.ofRows
private theorem box10542_10_gram28_run0_eq : (box10542_10_gram26_right.bind (run row10542Orientation.signs 32 0xb291923121b0b2a0b190a2802130321082b9b098b2a5b09421939062ba41923132a0a2902170a2b5b2a372a370a3a19370839062a391a271ba41a94192319031403132a093b843b8ba85b384b08487a3a193b391a271a94185ba93b843b860a8b38471a3a193b391a3914391ba41a941b184918443818031)) = box10542_10_gram28_run0 := by decide +kernel

private def box10542_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_10_gram28_run0.bind (run row10542Orientation.signs 28 0xb291923121b0b2a0b190a2802130321082b9b098b2a5b09421939062ba41923132a0a2902170a2b5b2a372a370a3a19370839062a391a271))).map Grid.toRows)
private def box10542_10_gram28_run32 : Option (Grid 12) := box10542_10_gram28_run32Rows.map Grid.ofRows
private theorem box10542_10_gram28_run32_eq : (box10542_10_gram28_run0.bind (run row10542Orientation.signs 28 0xb291923121b0b2a0b190a2802130321082b9b098b2a5b09421939062ba41923132a0a2902170a2b5b2a372a370a3a19370839062a391a271)) = box10542_10_gram28_run32 := by decide +kernel

private theorem box10542_10_gram28_run : box10542_10_gram26_right.bind (run row10542Orientation.signs 60 0xb291923121b0b2a0b190a2802130321082b9b098b2a5b09421939062ba41923132a0a2902170a2b5b2a372a370a3a19370839062a391a271ba41a94192319031403132a093b843b8ba85b384b08487a3a193b391a271a94185ba93b843b860a8b38471a3a193b391a3914391ba41a941b184918443818031) = box10542_10_gram28_run32 :=
  run_from_eq row10542Orientation.signs 32 28 0xb291923121b0b2a0b190a2802130321082b9b098b2a5b09421939062ba41923132a0a2902170a2b5b2a372a370a3a19370839062a391a271ba41a94192319031403132a093b843b8ba85b384b08487a3a193b391a271a94185ba93b843b860a8b38471a3a193b391a3914391ba41a941b184918443818031 box10542_10_gram28_run0_eq (box10542_10_gram28_run32_eq)

def box10542_10_gram28 : Tree 12 := .close 60 0xb291923121b0b2a0b190a2802130321082b9b098b2a5b09421939062ba41923132a0a2902170a2b5b2a372a370a3a19370839062a391a271ba41a94192319031403132a093b843b8ba85b384b08487a3a193b391a271a94185ba93b843b860a8b38471a3a193b391a3914391ba41a941b184918443818031
private theorem box10542_10_gram28_checked : box10542_10_gram28.checkToFrom row10542Orientation.signs (fun _ => false) box10542_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box10542_10_gram28_run (by decide +kernel)

def box10542_10_gram26 : Tree 12 := .split 22 0x4310a2714031a680431071a380a3a39140314310ba85a9b44391ba4140314310b184918481a3a391a0414031 1 8 (180001368390729) box10542_10_gram27 box10542_10_gram28
private theorem box10542_10_gram26_checked : box10542_10_gram26.checkToFrom row10542Orientation.signs (fun _ => false) box10542_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box10542_10_gram26_run box10542_10_gram26_left_eq box10542_10_gram26_right_eq box10542_10_gram27_checked box10542_10_gram28_checked

def box10542_10_gram14 : Tree 12 := .split 0 0x0 1 10 (166442494877996) box10542_10_gram15 box10542_10_gram26
private theorem box10542_10_gram14_checked : box10542_10_gram14.checkToFrom row10542Orientation.signs (fun _ => false) box10542_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box10542_10_gram14_run box10542_10_gram14_left_eq box10542_10_gram14_right_eq box10542_10_gram15_checked box10542_10_gram26_checked

def box10542_10_gram12 : Tree 12 := .split 7 0x4310814340314310a04140314310 1 8 (152036890760348) box10542_10_gram13 box10542_10_gram14
private theorem box10542_10_gram12_checked : box10542_10_gram12.checkToFrom row10542Orientation.signs (fun _ => false) box10542_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box10542_10_gram12_run box10542_10_gram12_left_eq box10542_10_gram12_right_eq box10542_10_gram13_checked box10542_10_gram14_checked

def box10542_10_gram0 : Tree 12 := .split 20 0x2130321021303210213032102130321021303210b0919031403121303210a9b4b194a08390834391 1 10 (125033311641218) box10542_10_gram1 box10542_10_gram12
private theorem box10542_10_gram0_checked : box10542_10_gram0.checkToFrom row10542Orientation.signs (fun _ => false) box10542_10_start = true :=
  Tree.checkToFrom_split_eq box10542_10_gram0_run box10542_10_gram0_left_eq box10542_10_gram0_right_eq box10542_10_gram1_checked box10542_10_gram12_checked

def box10542_10 : CoherenceTree 12 := .box box10542_10_gram0

theorem box10542_10_checked : box10542_10.withAngles row10542Pattern row10542Orientation.signs row10542Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10542Pattern) (s := row10542Orientation.signs) (cuts := row10542Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box10542_10_gram0)
    box10542_10_start_eq box10542_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
