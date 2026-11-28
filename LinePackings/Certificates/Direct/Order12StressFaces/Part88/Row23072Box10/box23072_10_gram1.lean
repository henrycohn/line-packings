module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box10.Bounds

/-! # Gram checks for row 23072 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23072_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram0_left.bind (run row23072Orientation.signs 17 0x50212130321021532130321021532130321021532130321021533210215321303210))).map Grid.toRows)
private def box23072_10_gram1_run0 : Option (Grid 12) := box23072_10_gram1_run0Rows.map Grid.ofRows
private theorem box23072_10_gram1_run0_eq : (box23072_10_gram0_left.bind (run row23072Orientation.signs 17 0x50212130321021532130321021532130321021532130321021533210215321303210)) = box23072_10_gram1_run0 := by decide +kernel

private theorem box23072_10_gram1_run : box23072_10_gram0_left.bind (run row23072Orientation.signs 17 0x50212130321021532130321021532130321021532130321021533210215321303210) = box23072_10_gram1_run0 :=
  box23072_10_gram1_run0_eq

private def box23072_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram1_run0 0 0 1 11 (69685450903131) false).map Grid.toRows)
private def box23072_10_gram1_left : Option (Grid 12) := box23072_10_gram1_leftRows.map Grid.ofRows
private theorem box23072_10_gram1_left_eq : splitChild? row23072Orientation.signs box23072_10_gram1_run0 0 0 1 11 (69685450903131) false = box23072_10_gram1_left := by decide +kernel

private def box23072_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram1_run0 0 0 1 11 (69685450903131) true).map Grid.toRows)
private def box23072_10_gram1_right : Option (Grid 12) := box23072_10_gram1_rightRows.map Grid.ofRows
private theorem box23072_10_gram1_right_eq : splitChild? row23072Orientation.signs box23072_10_gram1_run0 0 0 1 11 (69685450903131) true = box23072_10_gram1_right := by decide +kernel

private theorem box23072_10_gram2_run : box23072_10_gram1_left.bind (run row23072Orientation.signs 0 0x0) = box23072_10_gram1_left :=
  run_from_zero row23072Orientation.signs 0 box23072_10_gram1_left

private def box23072_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram1_left 0 0 0 5 (164877039078830) false).map Grid.toRows)
private def box23072_10_gram2_left : Option (Grid 12) := box23072_10_gram2_leftRows.map Grid.ofRows
private theorem box23072_10_gram2_left_eq : splitChild? row23072Orientation.signs box23072_10_gram1_left 0 0 0 5 (164877039078830) false = box23072_10_gram2_left := by decide +kernel

private def box23072_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram1_left 0 0 0 5 (164877039078830) true).map Grid.toRows)
private def box23072_10_gram2_right : Option (Grid 12) := box23072_10_gram2_rightRows.map Grid.ofRows
private theorem box23072_10_gram2_right_eq : splitChild? row23072Orientation.signs box23072_10_gram1_left 0 0 0 5 (164877039078830) true = box23072_10_gram2_right := by decide +kernel

private def box23072_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram2_left.bind (run row23072Orientation.signs 20 0x31202153325153212150213053203210502121502130321021535021215021305320321050212150))).map Grid.toRows)
private def box23072_10_gram3_run0 : Option (Grid 12) := box23072_10_gram3_run0Rows.map Grid.ofRows
private theorem box23072_10_gram3_run0_eq : (box23072_10_gram2_left.bind (run row23072Orientation.signs 20 0x31202153325153212150213053203210502121502130321021535021215021305320321050212150)) = box23072_10_gram3_run0 := by decide +kernel

private theorem box23072_10_gram3_run : box23072_10_gram2_left.bind (run row23072Orientation.signs 20 0x31202153325153212150213053203210502121502130321021535021215021305320321050212150) = box23072_10_gram3_run0 :=
  box23072_10_gram3_run0_eq

def box23072_10_gram3 : Tree 12 := .close 20 0x31202153325153212150213053203210502121502130321021535021215021305320321050212150
private theorem box23072_10_gram3_checked : box23072_10_gram3.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box23072_10_gram3_run (by decide +kernel)

private def box23072_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram2_right.bind (run row23072Orientation.signs 2 0x706276a2))).map Grid.toRows)
private def box23072_10_gram4_run0 : Option (Grid 12) := box23072_10_gram4_run0Rows.map Grid.ofRows
private theorem box23072_10_gram4_run0_eq : (box23072_10_gram2_right.bind (run row23072Orientation.signs 2 0x706276a2)) = box23072_10_gram4_run0 := by decide +kernel

private theorem box23072_10_gram4_run : box23072_10_gram2_right.bind (run row23072Orientation.signs 2 0x706276a2) = box23072_10_gram4_run0 :=
  box23072_10_gram4_run0_eq

private def box23072_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram4_run0 0 0 1 11 (47045584883690) false).map Grid.toRows)
private def box23072_10_gram4_left : Option (Grid 12) := box23072_10_gram4_leftRows.map Grid.ofRows
private theorem box23072_10_gram4_left_eq : splitChild? row23072Orientation.signs box23072_10_gram4_run0 0 0 1 11 (47045584883690) false = box23072_10_gram4_left := by decide +kernel

private def box23072_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram4_run0 0 0 1 11 (47045584883690) true).map Grid.toRows)
private def box23072_10_gram4_right : Option (Grid 12) := box23072_10_gram4_rightRows.map Grid.ofRows
private theorem box23072_10_gram4_right_eq : splitChild? row23072Orientation.signs box23072_10_gram4_run0 0 0 1 11 (47045584883690) true = box23072_10_gram4_right := by decide +kernel

private def box23072_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram4_left.bind (run row23072Orientation.signs 14 0x21b661b5b1a461a4b460a1b8a8b7a1b5b052b781b751b251b0517120))).map Grid.toRows)
private def box23072_10_gram5_run0 : Option (Grid 12) := box23072_10_gram5_run0Rows.map Grid.ofRows
private theorem box23072_10_gram5_run0_eq : (box23072_10_gram4_left.bind (run row23072Orientation.signs 14 0x21b661b5b1a461a4b460a1b8a8b7a1b5b052b781b751b251b0517120)) = box23072_10_gram5_run0 := by decide +kernel

private theorem box23072_10_gram5_run : box23072_10_gram4_left.bind (run row23072Orientation.signs 14 0x21b661b5b1a461a4b460a1b8a8b7a1b5b052b781b751b251b0517120) = box23072_10_gram5_run0 :=
  box23072_10_gram5_run0_eq

def box23072_10_gram5 : Tree 12 := .close 14 0x21b661b5b1a461a4b460a1b8a8b7a1b5b052b781b751b251b0517120
private theorem box23072_10_gram5_checked : box23072_10_gram5.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box23072_10_gram5_run (by decide +kernel)

private def box23072_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram4_right.bind (run row23072Orientation.signs 5 0xb960b940b46061b5b051))).map Grid.toRows)
private def box23072_10_gram6_run0 : Option (Grid 12) := box23072_10_gram6_run0Rows.map Grid.ofRows
private theorem box23072_10_gram6_run0_eq : (box23072_10_gram4_right.bind (run row23072Orientation.signs 5 0xb960b940b46061b5b051)) = box23072_10_gram6_run0 := by decide +kernel

private theorem box23072_10_gram6_run : box23072_10_gram4_right.bind (run row23072Orientation.signs 5 0xb960b940b46061b5b051) = box23072_10_gram6_run0 :=
  box23072_10_gram6_run0_eq

private def box23072_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram6_run0 0 0 0 5 (186364358596802) false).map Grid.toRows)
private def box23072_10_gram6_left : Option (Grid 12) := box23072_10_gram6_leftRows.map Grid.ofRows
private theorem box23072_10_gram6_left_eq : splitChild? row23072Orientation.signs box23072_10_gram6_run0 0 0 0 5 (186364358596802) false = box23072_10_gram6_left := by decide +kernel

private def box23072_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram6_run0 0 0 0 5 (186364358596802) true).map Grid.toRows)
private def box23072_10_gram6_right : Option (Grid 12) := box23072_10_gram6_rightRows.map Grid.ofRows
private theorem box23072_10_gram6_right_eq : splitChild? row23072Orientation.signs box23072_10_gram6_run0 0 0 0 5 (186364358596802) true = box23072_10_gram6_right := by decide +kernel

private def box23072_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram6_left.bind (run row23072Orientation.signs 12 0x7120b72071537032b251b490213032107385b05121505310))).map Grid.toRows)
private def box23072_10_gram7_run0 : Option (Grid 12) := box23072_10_gram7_run0Rows.map Grid.ofRows
private theorem box23072_10_gram7_run0_eq : (box23072_10_gram6_left.bind (run row23072Orientation.signs 12 0x7120b72071537032b251b490213032107385b05121505310)) = box23072_10_gram7_run0 := by decide +kernel

private theorem box23072_10_gram7_run : box23072_10_gram6_left.bind (run row23072Orientation.signs 12 0x7120b72071537032b251b490213032107385b05121505310) = box23072_10_gram7_run0 :=
  box23072_10_gram7_run0_eq

private def box23072_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram7_run0 0 0 1 11 (58365517893410) false).map Grid.toRows)
private def box23072_10_gram7_left : Option (Grid 12) := box23072_10_gram7_leftRows.map Grid.ofRows
private theorem box23072_10_gram7_left_eq : splitChild? row23072Orientation.signs box23072_10_gram7_run0 0 0 1 11 (58365517893410) false = box23072_10_gram7_left := by decide +kernel

private def box23072_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram7_run0 0 0 1 11 (58365517893410) true).map Grid.toRows)
private def box23072_10_gram7_right : Option (Grid 12) := box23072_10_gram7_rightRows.map Grid.ofRows
private theorem box23072_10_gram7_right_eq : splitChild? row23072Orientation.signs box23072_10_gram7_run0 0 0 1 11 (58365517893410) true = box23072_10_gram7_right := by decide +kernel

private def box23072_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram7_left.bind (run row23072Orientation.signs 8 0x21b661a4a1b8a8b7a1b4b781b25161b0))).map Grid.toRows)
private def box23072_10_gram8_run0 : Option (Grid 12) := box23072_10_gram8_run0Rows.map Grid.ofRows
private theorem box23072_10_gram8_run0_eq : (box23072_10_gram7_left.bind (run row23072Orientation.signs 8 0x21b661a4a1b8a8b7a1b4b781b25161b0)) = box23072_10_gram8_run0 := by decide +kernel

private theorem box23072_10_gram8_run : box23072_10_gram7_left.bind (run row23072Orientation.signs 8 0x21b661a4a1b8a8b7a1b4b781b25161b0) = box23072_10_gram8_run0 :=
  box23072_10_gram8_run0_eq

def box23072_10_gram8 : Tree 12 := .close 8 0x21b661a4a1b8a8b7a1b4b781b25161b0
private theorem box23072_10_gram8_checked : box23072_10_gram8.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box23072_10_gram8_run (by decide +kernel)

private def box23072_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram7_right.bind (run row23072Orientation.signs 27 0x10b5b094b06440b1b4a1b490b960a1b8a1646052a861405165b061b06490a1b4605286b154b1405165b061b0b490b960b46054b1b051))).map Grid.toRows)
private def box23072_10_gram9_run0 : Option (Grid 12) := box23072_10_gram9_run0Rows.map Grid.ofRows
private theorem box23072_10_gram9_run0_eq : (box23072_10_gram7_right.bind (run row23072Orientation.signs 27 0x10b5b094b06440b1b4a1b490b960a1b8a1646052a861405165b061b06490a1b4605286b154b1405165b061b0b490b960b46054b1b051)) = box23072_10_gram9_run0 := by decide +kernel

private theorem box23072_10_gram9_run : box23072_10_gram7_right.bind (run row23072Orientation.signs 27 0x10b5b094b06440b1b4a1b490b960a1b8a1646052a861405165b061b06490a1b4605286b154b1405165b061b0b490b960b46054b1b051) = box23072_10_gram9_run0 :=
  box23072_10_gram9_run0_eq

def box23072_10_gram9 : Tree 12 := .close 27 0x10b5b094b06440b1b4a1b490b960a1b8a1646052a861405165b061b06490a1b4605286b154b1405165b061b0b490b960b46054b1b051
private theorem box23072_10_gram9_checked : box23072_10_gram9.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box23072_10_gram9_run (by decide +kernel)

def box23072_10_gram7 : Tree 12 := .split 12 0x7120b72071537032b251b490213032107385b05121505310 1 11 (58365517893410) box23072_10_gram8 box23072_10_gram9
private theorem box23072_10_gram7_checked : box23072_10_gram7.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box23072_10_gram7_run box23072_10_gram7_left_eq box23072_10_gram7_right_eq box23072_10_gram8_checked box23072_10_gram9_checked

private def box23072_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram6_right.bind (run row23072Orientation.signs 3 0xa1b4b460b051))).map Grid.toRows)
private def box23072_10_gram10_run0 : Option (Grid 12) := box23072_10_gram10_run0Rows.map Grid.ofRows
private theorem box23072_10_gram10_run0_eq : (box23072_10_gram6_right.bind (run row23072Orientation.signs 3 0xa1b4b460b051)) = box23072_10_gram10_run0 := by decide +kernel

private theorem box23072_10_gram10_run : box23072_10_gram6_right.bind (run row23072Orientation.signs 3 0xa1b4b460b051) = box23072_10_gram10_run0 :=
  box23072_10_gram10_run0_eq

private def box23072_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram10_run0 0 0 1 11 (58365517893410) false).map Grid.toRows)
private def box23072_10_gram10_left : Option (Grid 12) := box23072_10_gram10_leftRows.map Grid.ofRows
private theorem box23072_10_gram10_left_eq : splitChild? row23072Orientation.signs box23072_10_gram10_run0 0 0 1 11 (58365517893410) false = box23072_10_gram10_left := by decide +kernel

private def box23072_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram10_run0 0 0 1 11 (58365517893410) true).map Grid.toRows)
private def box23072_10_gram10_right : Option (Grid 12) := box23072_10_gram10_rightRows.map Grid.ofRows
private theorem box23072_10_gram10_right_eq : splitChild? row23072Orientation.signs box23072_10_gram10_run0 0 0 1 11 (58365517893410) true = box23072_10_gram10_right := by decide +kernel

private def box23072_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram10_left.bind (run row23072Orientation.signs 7 0xb1a4b490b960a1b8a8b2b251b051))).map Grid.toRows)
private def box23072_10_gram11_run0 : Option (Grid 12) := box23072_10_gram11_run0Rows.map Grid.ofRows
private theorem box23072_10_gram11_run0_eq : (box23072_10_gram10_left.bind (run row23072Orientation.signs 7 0xb1a4b490b960a1b8a8b2b251b051)) = box23072_10_gram11_run0 := by decide +kernel

private theorem box23072_10_gram11_run : box23072_10_gram10_left.bind (run row23072Orientation.signs 7 0xb1a4b490b960a1b8a8b2b251b051) = box23072_10_gram11_run0 :=
  box23072_10_gram11_run0_eq

def box23072_10_gram11 : Tree 12 := .close 7 0xb1a4b490b960a1b8a8b2b251b051
private theorem box23072_10_gram11_checked : box23072_10_gram11.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box23072_10_gram11_run (by decide +kernel)

private def box23072_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram10_right.bind (run row23072Orientation.signs 10 0x8051803181baa1b8a8b1a861a16461b080b1b051))).map Grid.toRows)
private def box23072_10_gram12_run0 : Option (Grid 12) := box23072_10_gram12_run0Rows.map Grid.ofRows
private theorem box23072_10_gram12_run0_eq : (box23072_10_gram10_right.bind (run row23072Orientation.signs 10 0x8051803181baa1b8a8b1a861a16461b080b1b051)) = box23072_10_gram12_run0 := by decide +kernel

private theorem box23072_10_gram12_run : box23072_10_gram10_right.bind (run row23072Orientation.signs 10 0x8051803181baa1b8a8b1a861a16461b080b1b051) = box23072_10_gram12_run0 :=
  box23072_10_gram12_run0_eq

def box23072_10_gram12 : Tree 12 := .close 10 0x8051803181baa1b8a8b1a861a16461b080b1b051
private theorem box23072_10_gram12_checked : box23072_10_gram12.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box23072_10_gram12_run (by decide +kernel)

def box23072_10_gram10 : Tree 12 := .split 3 0xa1b4b460b051 1 11 (58365517893410) box23072_10_gram11 box23072_10_gram12
private theorem box23072_10_gram10_checked : box23072_10_gram10.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box23072_10_gram10_run box23072_10_gram10_left_eq box23072_10_gram10_right_eq box23072_10_gram11_checked box23072_10_gram12_checked

def box23072_10_gram6 : Tree 12 := .split 5 0xb960b940b46061b5b051 0 5 (186364358596802) box23072_10_gram7 box23072_10_gram10
private theorem box23072_10_gram6_checked : box23072_10_gram6.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box23072_10_gram6_run box23072_10_gram6_left_eq box23072_10_gram6_right_eq box23072_10_gram7_checked box23072_10_gram10_checked

def box23072_10_gram4 : Tree 12 := .split 2 0x706276a2 1 11 (47045584883690) box23072_10_gram5 box23072_10_gram6
private theorem box23072_10_gram4_checked : box23072_10_gram4.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box23072_10_gram4_run box23072_10_gram4_left_eq box23072_10_gram4_right_eq box23072_10_gram5_checked box23072_10_gram6_checked

def box23072_10_gram2 : Tree 12 := .split 0 0x0 0 5 (164877039078830) box23072_10_gram3 box23072_10_gram4
private theorem box23072_10_gram2_checked : box23072_10_gram2.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box23072_10_gram2_run box23072_10_gram2_left_eq box23072_10_gram2_right_eq box23072_10_gram3_checked box23072_10_gram4_checked

private theorem box23072_10_gram13_run : box23072_10_gram1_right.bind (run row23072Orientation.signs 0 0x0) = box23072_10_gram1_right :=
  run_from_zero row23072Orientation.signs 0 box23072_10_gram1_right

private def box23072_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram1_right 0 0 0 5 (164877039078830) false).map Grid.toRows)
private def box23072_10_gram13_left : Option (Grid 12) := box23072_10_gram13_leftRows.map Grid.ofRows
private theorem box23072_10_gram13_left_eq : splitChild? row23072Orientation.signs box23072_10_gram1_right 0 0 0 5 (164877039078830) false = box23072_10_gram13_left := by decide +kernel

private def box23072_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram1_right 0 0 0 5 (164877039078830) true).map Grid.toRows)
private def box23072_10_gram13_right : Option (Grid 12) := box23072_10_gram13_rightRows.map Grid.ofRows
private theorem box23072_10_gram13_right_eq : splitChild? row23072Orientation.signs box23072_10_gram1_right 0 0 0 5 (164877039078830) true = box23072_10_gram13_right := by decide +kernel

private def box23072_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram13_left.bind (run row23072Orientation.signs 20 0x31202153325153212150213053203210502121502130321021535021215021305320321050212150))).map Grid.toRows)
private def box23072_10_gram14_run0 : Option (Grid 12) := box23072_10_gram14_run0Rows.map Grid.ofRows
private theorem box23072_10_gram14_run0_eq : (box23072_10_gram13_left.bind (run row23072Orientation.signs 20 0x31202153325153212150213053203210502121502130321021535021215021305320321050212150)) = box23072_10_gram14_run0 := by decide +kernel

private theorem box23072_10_gram14_run : box23072_10_gram13_left.bind (run row23072Orientation.signs 20 0x31202153325153212150213053203210502121502130321021535021215021305320321050212150) = box23072_10_gram14_run0 :=
  box23072_10_gram14_run0_eq

def box23072_10_gram14 : Tree 12 := .close 20 0x31202153325153212150213053203210502121502130321021535021215021305320321050212150
private theorem box23072_10_gram14_checked : box23072_10_gram14.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box23072_10_gram14_run (by decide +kernel)

private theorem box23072_10_gram15_run : box23072_10_gram13_right.bind (run row23072Orientation.signs 0 0x0) = box23072_10_gram13_right :=
  run_from_zero row23072Orientation.signs 0 box23072_10_gram13_right

private def box23072_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram13_right 0 0 1 11 (92325316922571) false).map Grid.toRows)
private def box23072_10_gram15_left : Option (Grid 12) := box23072_10_gram15_leftRows.map Grid.ofRows
private theorem box23072_10_gram15_left_eq : splitChild? row23072Orientation.signs box23072_10_gram13_right 0 0 1 11 (92325316922571) false = box23072_10_gram15_left := by decide +kernel

private def box23072_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram13_right 0 0 1 11 (92325316922571) true).map Grid.toRows)
private def box23072_10_gram15_right : Option (Grid 12) := box23072_10_gram15_rightRows.map Grid.ofRows
private theorem box23072_10_gram15_right_eq : splitChild? row23072Orientation.signs box23072_10_gram13_right 0 0 1 11 (92325316922571) true = box23072_10_gram15_right := by decide +kernel

private def box23072_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram15_left.bind (run row23072Orientation.signs 1 0x61b5))).map Grid.toRows)
private def box23072_10_gram16_run0 : Option (Grid 12) := box23072_10_gram16_run0Rows.map Grid.ofRows
private theorem box23072_10_gram16_run0_eq : (box23072_10_gram15_left.bind (run row23072Orientation.signs 1 0x61b5)) = box23072_10_gram16_run0 := by decide +kernel

private theorem box23072_10_gram16_run : box23072_10_gram15_left.bind (run row23072Orientation.signs 1 0x61b5) = box23072_10_gram16_run0 :=
  box23072_10_gram16_run0_eq

private def box23072_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram16_run0 0 0 0 5 (186364358596802) false).map Grid.toRows)
private def box23072_10_gram16_left : Option (Grid 12) := box23072_10_gram16_leftRows.map Grid.ofRows
private theorem box23072_10_gram16_left_eq : splitChild? row23072Orientation.signs box23072_10_gram16_run0 0 0 0 5 (186364358596802) false = box23072_10_gram16_left := by decide +kernel

private def box23072_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram16_run0 0 0 0 5 (186364358596802) true).map Grid.toRows)
private def box23072_10_gram16_right : Option (Grid 12) := box23072_10_gram16_rightRows.map Grid.ofRows
private theorem box23072_10_gram16_right_eq : splitChild? row23072Orientation.signs box23072_10_gram16_run0 0 0 0 5 (186364358596802) true = box23072_10_gram16_right := by decide +kernel

private def box23072_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram16_left.bind (run row23072Orientation.signs 7 0xb4906490b960b460605265b0b051))).map Grid.toRows)
private def box23072_10_gram17_run0 : Option (Grid 12) := box23072_10_gram17_run0Rows.map Grid.ofRows
private theorem box23072_10_gram17_run0_eq : (box23072_10_gram16_left.bind (run row23072Orientation.signs 7 0xb4906490b960b460605265b0b051)) = box23072_10_gram17_run0 := by decide +kernel

private theorem box23072_10_gram17_run : box23072_10_gram16_left.bind (run row23072Orientation.signs 7 0xb4906490b960b460605265b0b051) = box23072_10_gram17_run0 :=
  box23072_10_gram17_run0_eq

private def box23072_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram17_run0 0 0 1 11 (81005383912851) false).map Grid.toRows)
private def box23072_10_gram17_left : Option (Grid 12) := box23072_10_gram17_leftRows.map Grid.ofRows
private theorem box23072_10_gram17_left_eq : splitChild? row23072Orientation.signs box23072_10_gram17_run0 0 0 1 11 (81005383912851) false = box23072_10_gram17_left := by decide +kernel

private def box23072_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram17_run0 0 0 1 11 (81005383912851) true).map Grid.toRows)
private def box23072_10_gram17_right : Option (Grid 12) := box23072_10_gram17_rightRows.map Grid.ofRows
private theorem box23072_10_gram17_right_eq : splitChild? row23072Orientation.signs box23072_10_gram17_run0 0 0 1 11 (81005383912851) true = box23072_10_gram17_right := by decide +kernel

private def box23072_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram17_left.bind (run row23072Orientation.signs 19 0xb09440b1b4a1b490b960a1b8a1646052a8616490651061b5a164605286b165b061b0a1b4b051))).map Grid.toRows)
private def box23072_10_gram18_run0 : Option (Grid 12) := box23072_10_gram18_run0Rows.map Grid.ofRows
private theorem box23072_10_gram18_run0_eq : (box23072_10_gram17_left.bind (run row23072Orientation.signs 19 0xb09440b1b4a1b490b960a1b8a1646052a8616490651061b5a164605286b165b061b0a1b4b051)) = box23072_10_gram18_run0 := by decide +kernel

private theorem box23072_10_gram18_run : box23072_10_gram17_left.bind (run row23072Orientation.signs 19 0xb09440b1b4a1b490b960a1b8a1646052a8616490651061b5a164605286b165b061b0a1b4b051) = box23072_10_gram18_run0 :=
  box23072_10_gram18_run0_eq

def box23072_10_gram18 : Tree 12 := .close 19 0xb09440b1b4a1b490b960a1b8a1646052a8616490651061b5a164605286b165b061b0a1b4b051
private theorem box23072_10_gram18_checked : box23072_10_gram18.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box23072_10_gram18_run (by decide +kernel)

private def box23072_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram17_right.bind (run row23072Orientation.signs 25 0xb481b461846184ba61b4b4a1b4906490b960a1b861b5a1646052a86140616490651061b5a164605286b165b061b061b5b051))).map Grid.toRows)
private def box23072_10_gram19_run0 : Option (Grid 12) := box23072_10_gram19_run0Rows.map Grid.ofRows
private theorem box23072_10_gram19_run0_eq : (box23072_10_gram17_right.bind (run row23072Orientation.signs 25 0xb481b461846184ba61b4b4a1b4906490b960a1b861b5a1646052a86140616490651061b5a164605286b165b061b061b5b051)) = box23072_10_gram19_run0 := by decide +kernel

private theorem box23072_10_gram19_run : box23072_10_gram17_right.bind (run row23072Orientation.signs 25 0xb481b461846184ba61b4b4a1b4906490b960a1b861b5a1646052a86140616490651061b5a164605286b165b061b061b5b051) = box23072_10_gram19_run0 :=
  box23072_10_gram19_run0_eq

def box23072_10_gram19 : Tree 12 := .close 25 0xb481b461846184ba61b4b4a1b4906490b960a1b861b5a1646052a86140616490651061b5a164605286b165b061b061b5b051
private theorem box23072_10_gram19_checked : box23072_10_gram19.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box23072_10_gram19_run (by decide +kernel)

def box23072_10_gram17 : Tree 12 := .split 7 0xb4906490b960b460605265b0b051 1 11 (81005383912851) box23072_10_gram18 box23072_10_gram19
private theorem box23072_10_gram17_checked : box23072_10_gram17.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box23072_10_gram17_run box23072_10_gram17_left_eq box23072_10_gram17_right_eq box23072_10_gram18_checked box23072_10_gram19_checked

private theorem box23072_10_gram20_run : box23072_10_gram16_right.bind (run row23072Orientation.signs 0 0x0) = box23072_10_gram16_right :=
  run_from_zero row23072Orientation.signs 0 box23072_10_gram16_right

private def box23072_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram16_right 0 0 1 11 (81005383912851) false).map Grid.toRows)
private def box23072_10_gram20_left : Option (Grid 12) := box23072_10_gram20_leftRows.map Grid.ofRows
private theorem box23072_10_gram20_left_eq : splitChild? row23072Orientation.signs box23072_10_gram16_right 0 0 1 11 (81005383912851) false = box23072_10_gram20_left := by decide +kernel

private def box23072_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram16_right 0 0 1 11 (81005383912851) true).map Grid.toRows)
private def box23072_10_gram20_right : Option (Grid 12) := box23072_10_gram20_rightRows.map Grid.ofRows
private theorem box23072_10_gram20_right_eq : splitChild? row23072Orientation.signs box23072_10_gram16_right 0 0 1 11 (81005383912851) true = box23072_10_gram20_right := by decide +kernel

private def box23072_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram20_left.bind (run row23072Orientation.signs 13 0xb094b06440b1b4a1a1b8a861a164a19486b191b061b0b960b051))).map Grid.toRows)
private def box23072_10_gram21_run0 : Option (Grid 12) := box23072_10_gram21_run0Rows.map Grid.ofRows
private theorem box23072_10_gram21_run0_eq : (box23072_10_gram20_left.bind (run row23072Orientation.signs 13 0xb094b06440b1b4a1a1b8a861a164a19486b191b061b0b960b051)) = box23072_10_gram21_run0 := by decide +kernel

private theorem box23072_10_gram21_run : box23072_10_gram20_left.bind (run row23072Orientation.signs 13 0xb094b06440b1b4a1a1b8a861a164a19486b191b061b0b960b051) = box23072_10_gram21_run0 :=
  box23072_10_gram21_run0_eq

def box23072_10_gram21 : Tree 12 := .close 13 0xb094b06440b1b4a1a1b8a861a164a19486b191b061b0b960b051
private theorem box23072_10_gram21_checked : box23072_10_gram21.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box23072_10_gram21_run (by decide +kernel)

private def box23072_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram20_right.bind (run row23072Orientation.signs 4 0xa19491b0b960b051))).map Grid.toRows)
private def box23072_10_gram22_run0 : Option (Grid 12) := box23072_10_gram22_run0Rows.map Grid.ofRows
private theorem box23072_10_gram22_run0_eq : (box23072_10_gram20_right.bind (run row23072Orientation.signs 4 0xa19491b0b960b051)) = box23072_10_gram22_run0 := by decide +kernel

private theorem box23072_10_gram22_run : box23072_10_gram20_right.bind (run row23072Orientation.signs 4 0xa19491b0b960b051) = box23072_10_gram22_run0 :=
  box23072_10_gram22_run0_eq

private def box23072_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram22_run0 0 0 0 5 (197108018355788) false).map Grid.toRows)
private def box23072_10_gram22_left : Option (Grid 12) := box23072_10_gram22_leftRows.map Grid.ofRows
private theorem box23072_10_gram22_left_eq : splitChild? row23072Orientation.signs box23072_10_gram22_run0 0 0 0 5 (197108018355788) false = box23072_10_gram22_left := by decide +kernel

private def box23072_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram22_run0 0 0 0 5 (197108018355788) true).map Grid.toRows)
private def box23072_10_gram22_right : Option (Grid 12) := box23072_10_gram22_rightRows.map Grid.ofRows
private theorem box23072_10_gram22_right_eq : splitChild? row23072Orientation.signs box23072_10_gram22_run0 0 0 0 5 (197108018355788) true = box23072_10_gram22_right := by decide +kernel

private def box23072_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram22_left.bind (run row23072Orientation.signs 18 0x41baa1b8b1a481baa1b8a164a8b1a86161b0b4906490b960a164605286b165b061b0b051))).map Grid.toRows)
private def box23072_10_gram23_run0 : Option (Grid 12) := box23072_10_gram23_run0Rows.map Grid.ofRows
private theorem box23072_10_gram23_run0_eq : (box23072_10_gram22_left.bind (run row23072Orientation.signs 18 0x41baa1b8b1a481baa1b8a164a8b1a86161b0b4906490b960a164605286b165b061b0b051)) = box23072_10_gram23_run0 := by decide +kernel

private theorem box23072_10_gram23_run : box23072_10_gram22_left.bind (run row23072Orientation.signs 18 0x41baa1b8b1a481baa1b8a164a8b1a86161b0b4906490b960a164605286b165b061b0b051) = box23072_10_gram23_run0 :=
  box23072_10_gram23_run0_eq

def box23072_10_gram23 : Tree 12 := .close 18 0x41baa1b8b1a481baa1b8a164a8b1a86161b0b4906490b960a164605286b165b061b0b051
private theorem box23072_10_gram23_checked : box23072_10_gram23.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box23072_10_gram23_run (by decide +kernel)

private def box23072_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram22_right.bind (run row23072Orientation.signs 28 0x53a773a57385a5b454a354b1b4a1a351a531853181baa3b8a1b8a587a8b1a5b1a8614351a16486b154b143b061b0b490b960b351b0515310))).map Grid.toRows)
private def box23072_10_gram24_run0 : Option (Grid 12) := box23072_10_gram24_run0Rows.map Grid.ofRows
private theorem box23072_10_gram24_run0_eq : (box23072_10_gram22_right.bind (run row23072Orientation.signs 28 0x53a773a57385a5b454a354b1b4a1a351a531853181baa3b8a1b8a587a8b1a5b1a8614351a16486b154b143b061b0b490b960b351b0515310)) = box23072_10_gram24_run0 := by decide +kernel

private theorem box23072_10_gram24_run : box23072_10_gram22_right.bind (run row23072Orientation.signs 28 0x53a773a57385a5b454a354b1b4a1a351a531853181baa3b8a1b8a587a8b1a5b1a8614351a16486b154b143b061b0b490b960b351b0515310) = box23072_10_gram24_run0 :=
  box23072_10_gram24_run0_eq

def box23072_10_gram24 : Tree 12 := .close 28 0x53a773a57385a5b454a354b1b4a1a351a531853181baa3b8a1b8a587a8b1a5b1a8614351a16486b154b143b061b0b490b960b351b0515310
private theorem box23072_10_gram24_checked : box23072_10_gram24.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box23072_10_gram24_run (by decide +kernel)

def box23072_10_gram22 : Tree 12 := .split 4 0xa19491b0b960b051 0 5 (197108018355788) box23072_10_gram23 box23072_10_gram24
private theorem box23072_10_gram22_checked : box23072_10_gram22.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box23072_10_gram22_run box23072_10_gram22_left_eq box23072_10_gram22_right_eq box23072_10_gram23_checked box23072_10_gram24_checked

def box23072_10_gram20 : Tree 12 := .split 0 0x0 1 11 (81005383912851) box23072_10_gram21 box23072_10_gram22
private theorem box23072_10_gram20_checked : box23072_10_gram20.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box23072_10_gram20_run box23072_10_gram20_left_eq box23072_10_gram20_right_eq box23072_10_gram21_checked box23072_10_gram22_checked

def box23072_10_gram16 : Tree 12 := .split 1 0x61b5 0 5 (186364358596802) box23072_10_gram17 box23072_10_gram20
private theorem box23072_10_gram16_checked : box23072_10_gram16.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box23072_10_gram16_run box23072_10_gram16_left_eq box23072_10_gram16_right_eq box23072_10_gram17_checked box23072_10_gram20_checked

private theorem box23072_10_gram25_run : box23072_10_gram15_right.bind (run row23072Orientation.signs 0 0x0) = box23072_10_gram15_right :=
  run_from_zero row23072Orientation.signs 0 box23072_10_gram15_right

private def box23072_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram15_right 0 0 0 5 (186364358596802) false).map Grid.toRows)
private def box23072_10_gram25_left : Option (Grid 12) := box23072_10_gram25_leftRows.map Grid.ofRows
private theorem box23072_10_gram25_left_eq : splitChild? row23072Orientation.signs box23072_10_gram15_right 0 0 0 5 (186364358596802) false = box23072_10_gram25_left := by decide +kernel

private def box23072_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram15_right 0 0 0 5 (186364358596802) true).map Grid.toRows)
private def box23072_10_gram25_right : Option (Grid 12) := box23072_10_gram25_rightRows.map Grid.ofRows
private theorem box23072_10_gram25_right_eq : splitChild? row23072Orientation.signs box23072_10_gram15_right 0 0 0 5 (186364358596802) true = box23072_10_gram25_right := by decide +kernel

private def box23072_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram25_left.bind (run row23072Orientation.signs 23 0x712021303210a164649021304061649061b560526510321071537053703261b0213061b57385b051325021505310))).map Grid.toRows)
private def box23072_10_gram26_run0 : Option (Grid 12) := box23072_10_gram26_run0Rows.map Grid.ofRows
private theorem box23072_10_gram26_run0_eq : (box23072_10_gram25_left.bind (run row23072Orientation.signs 23 0x712021303210a164649021304061649061b560526510321071537053703261b0213061b57385b051325021505310)) = box23072_10_gram26_run0 := by decide +kernel

private theorem box23072_10_gram26_run : box23072_10_gram25_left.bind (run row23072Orientation.signs 23 0x712021303210a164649021304061649061b560526510321071537053703261b0213061b57385b051325021505310) = box23072_10_gram26_run0 :=
  box23072_10_gram26_run0_eq

private def box23072_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram26_run0 0 0 1 11 (103645249932291) false).map Grid.toRows)
private def box23072_10_gram26_left : Option (Grid 12) := box23072_10_gram26_leftRows.map Grid.ofRows
private theorem box23072_10_gram26_left_eq : splitChild? row23072Orientation.signs box23072_10_gram26_run0 0 0 1 11 (103645249932291) false = box23072_10_gram26_left := by decide +kernel

private def box23072_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram26_run0 0 0 1 11 (103645249932291) true).map Grid.toRows)
private def box23072_10_gram26_right : Option (Grid 12) := box23072_10_gram26_rightRows.map Grid.ofRows
private theorem box23072_10_gram26_right_eq : splitChild? row23072Orientation.signs box23072_10_gram26_run0 0 0 1 11 (103645249932291) true = box23072_10_gram26_right := by decide +kernel

private def box23072_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram26_left.bind (run row23072Orientation.signs 12 0xa875a8b1a5b185b181baa1b8a587a164a8b1a86161b586b1))).map Grid.toRows)
private def box23072_10_gram27_run0 : Option (Grid 12) := box23072_10_gram27_run0Rows.map Grid.ofRows
private theorem box23072_10_gram27_run0_eq : (box23072_10_gram26_left.bind (run row23072Orientation.signs 12 0xa875a8b1a5b185b181baa1b8a587a164a8b1a86161b586b1)) = box23072_10_gram27_run0 := by decide +kernel

private theorem box23072_10_gram27_run : box23072_10_gram26_left.bind (run row23072Orientation.signs 12 0xa875a8b1a5b185b181baa1b8a587a164a8b1a86161b586b1) = box23072_10_gram27_run0 :=
  box23072_10_gram27_run0_eq

def box23072_10_gram27 : Tree 12 := .close 12 0xa875a8b1a5b185b181baa1b8a587a164a8b1a86161b586b1
private theorem box23072_10_gram27_checked : box23072_10_gram27.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box23072_10_gram27_run (by decide +kernel)

private def box23072_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram26_right.bind (run row23072Orientation.signs 32 0x71a881a7a875a164a8b1a5b1649081ba71baa1b8b7a8a587a187a8b1a871a86171baa187a16486b1a861b761406161b0649071ba61b5b7818671b7614061b05161b0))).map Grid.toRows)
private def box23072_10_gram28_run0 : Option (Grid 12) := box23072_10_gram28_run0Rows.map Grid.ofRows
private theorem box23072_10_gram28_run0_eq : (box23072_10_gram26_right.bind (run row23072Orientation.signs 32 0x71a881a7a875a164a8b1a5b1649081ba71baa1b8b7a8a587a187a8b1a871a86171baa187a16486b1a861b761406161b0649071ba61b5b7818671b7614061b05161b0)) = box23072_10_gram28_run0 := by decide +kernel

private def box23072_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram28_run0.bind (run row23072Orientation.signs 1 0x71a8))).map Grid.toRows)
private def box23072_10_gram28_run32 : Option (Grid 12) := box23072_10_gram28_run32Rows.map Grid.ofRows
private theorem box23072_10_gram28_run32_eq : (box23072_10_gram28_run0.bind (run row23072Orientation.signs 1 0x71a8)) = box23072_10_gram28_run32 := by decide +kernel

private theorem box23072_10_gram28_run : box23072_10_gram26_right.bind (run row23072Orientation.signs 33 0x71a881a7a875a164a8b1a5b1649081ba71baa1b8b7a8a587a187a8b1a871a86171baa187a16486b1a861b761406161b0649071ba61b5b7818671b7614061b05161b0) = box23072_10_gram28_run32 :=
  run_from_eq row23072Orientation.signs 32 1 0x71a881a7a875a164a8b1a5b1649081ba71baa1b8b7a8a587a187a8b1a871a86171baa187a16486b1a861b761406161b0649071ba61b5b7818671b7614061b05161b0 box23072_10_gram28_run0_eq (box23072_10_gram28_run32_eq)

def box23072_10_gram28 : Tree 12 := .close 33 0x71a881a7a875a164a8b1a5b1649081ba71baa1b8b7a8a587a187a8b1a871a86171baa187a16486b1a861b761406161b0649071ba61b5b7818671b7614061b05161b0
private theorem box23072_10_gram28_checked : box23072_10_gram28.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box23072_10_gram28_run (by decide +kernel)

def box23072_10_gram26 : Tree 12 := .split 23 0x712021303210a164649021304061649061b560526510321071537053703261b0213061b57385b051325021505310 1 11 (103645249932291) box23072_10_gram27 box23072_10_gram28
private theorem box23072_10_gram26_checked : box23072_10_gram26.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram25_left = true :=
  Tree.checkToFrom_split_eq box23072_10_gram26_run box23072_10_gram26_left_eq box23072_10_gram26_right_eq box23072_10_gram27_checked box23072_10_gram28_checked

private def box23072_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram25_right.bind (run row23072Orientation.signs 3 0x7385b0515310))).map Grid.toRows)
private def box23072_10_gram29_run0 : Option (Grid 12) := box23072_10_gram29_run0Rows.map Grid.ofRows
private theorem box23072_10_gram29_run0_eq : (box23072_10_gram25_right.bind (run row23072Orientation.signs 3 0x7385b0515310)) = box23072_10_gram29_run0 := by decide +kernel

private theorem box23072_10_gram29_run : box23072_10_gram25_right.bind (run row23072Orientation.signs 3 0x7385b0515310) = box23072_10_gram29_run0 :=
  box23072_10_gram29_run0_eq

private def box23072_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram29_run0 0 0 1 11 (103645249932291) false).map Grid.toRows)
private def box23072_10_gram29_left : Option (Grid 12) := box23072_10_gram29_leftRows.map Grid.ofRows
private theorem box23072_10_gram29_left_eq : splitChild? row23072Orientation.signs box23072_10_gram29_run0 0 0 1 11 (103645249932291) false = box23072_10_gram29_left := by decide +kernel

private def box23072_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram29_run0 0 0 1 11 (103645249932291) true).map Grid.toRows)
private def box23072_10_gram29_right : Option (Grid 12) := box23072_10_gram29_rightRows.map Grid.ofRows
private theorem box23072_10_gram29_right_eq : splitChild? row23072Orientation.signs box23072_10_gram29_run0 0 0 1 11 (103645249932291) true = box23072_10_gram29_right := by decide +kernel

private def box23072_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram29_left.bind (run row23072Orientation.signs 6 0xa19491b061b0b96061b5b051))).map Grid.toRows)
private def box23072_10_gram30_run0 : Option (Grid 12) := box23072_10_gram30_run0Rows.map Grid.ofRows
private theorem box23072_10_gram30_run0_eq : (box23072_10_gram29_left.bind (run row23072Orientation.signs 6 0xa19491b061b0b96061b5b051)) = box23072_10_gram30_run0 := by decide +kernel

private theorem box23072_10_gram30_run : box23072_10_gram29_left.bind (run row23072Orientation.signs 6 0xa19491b061b0b96061b5b051) = box23072_10_gram30_run0 :=
  box23072_10_gram30_run0_eq

private def box23072_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram30_run0 0 0 0 5 (197108018355788) false).map Grid.toRows)
private def box23072_10_gram30_left : Option (Grid 12) := box23072_10_gram30_leftRows.map Grid.ofRows
private theorem box23072_10_gram30_left_eq : splitChild? row23072Orientation.signs box23072_10_gram30_run0 0 0 0 5 (197108018355788) false = box23072_10_gram30_left := by decide +kernel

private def box23072_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram30_run0 0 0 0 5 (197108018355788) true).map Grid.toRows)
private def box23072_10_gram30_right : Option (Grid 12) := box23072_10_gram30_rightRows.map Grid.ofRows
private theorem box23072_10_gram30_right_eq : splitChild? row23072Orientation.signs box23072_10_gram30_run0 0 0 0 5 (197108018355788) true = box23072_10_gram30_right := by decide +kernel

private def box23072_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram30_left.bind (run row23072Orientation.signs 32 0xb0a4b064a07240b1b481a271b490649084ba81ba71baa1b4a273a253a8b1a5b140b1b4a1b7818461a351b490649084ba81baa3b8a1b8b7a8a587a164a8b1a5b1a86140616490b960a164605286b161b064907120321061b57385705365b260527032b351b251b0513250215065105310))).map Grid.toRows)
private def box23072_10_gram31_run0 : Option (Grid 12) := box23072_10_gram31_run0Rows.map Grid.ofRows
private theorem box23072_10_gram31_run0_eq : (box23072_10_gram30_left.bind (run row23072Orientation.signs 32 0xb0a4b064a07240b1b481a271b490649084ba81ba71baa1b4a273a253a8b1a5b140b1b4a1b7818461a351b490649084ba81baa3b8a1b8b7a8a587a164a8b1a5b1a86140616490b960a164605286b161b064907120321061b57385705365b260527032b351b251b0513250215065105310)) = box23072_10_gram31_run0 := by decide +kernel

private def box23072_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram31_run0.bind (run row23072Orientation.signs 24 0xb0a4b064a07240b1b481a271b490649084ba81ba71baa1b4a273a253a8b1a5b140b1b4a1b7818461a351b490649084ba))).map Grid.toRows)
private def box23072_10_gram31_run32 : Option (Grid 12) := box23072_10_gram31_run32Rows.map Grid.ofRows
private theorem box23072_10_gram31_run32_eq : (box23072_10_gram31_run0.bind (run row23072Orientation.signs 24 0xb0a4b064a07240b1b481a271b490649084ba81ba71baa1b4a273a253a8b1a5b140b1b4a1b7818461a351b490649084ba)) = box23072_10_gram31_run32 := by decide +kernel

private theorem box23072_10_gram31_run : box23072_10_gram30_left.bind (run row23072Orientation.signs 56 0xb0a4b064a07240b1b481a271b490649084ba81ba71baa1b4a273a253a8b1a5b140b1b4a1b7818461a351b490649084ba81baa3b8a1b8b7a8a587a164a8b1a5b1a86140616490b960a164605286b161b064907120321061b57385705365b260527032b351b251b0513250215065105310) = box23072_10_gram31_run32 :=
  run_from_eq row23072Orientation.signs 32 24 0xb0a4b064a07240b1b481a271b490649084ba81ba71baa1b4a273a253a8b1a5b140b1b4a1b7818461a351b490649084ba81baa3b8a1b8b7a8a587a164a8b1a5b1a86140616490b960a164605286b161b064907120321061b57385705365b260527032b351b251b0513250215065105310 box23072_10_gram31_run0_eq (box23072_10_gram31_run32_eq)

def box23072_10_gram31 : Tree 12 := .close 56 0xb0a4b064a07240b1b481a271b490649084ba81ba71baa1b4a273a253a8b1a5b140b1b4a1b7818461a351b490649084ba81baa3b8a1b8b7a8a587a164a8b1a5b1a86140616490b960a164605286b161b064907120321061b57385705365b260527032b351b251b0513250215065105310
private theorem box23072_10_gram31_checked : box23072_10_gram31.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram30_left = true :=
  Tree.checkToFrom_close_eq box23072_10_gram31_run (by decide +kernel)

private def box23072_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram30_right.bind (run row23072Orientation.signs 16 0xb4607120a3b821537032a861b490a164b960321061b5b351b051215065105310))).map Grid.toRows)
private def box23072_10_gram32_run0 : Option (Grid 12) := box23072_10_gram32_run0Rows.map Grid.ofRows
private theorem box23072_10_gram32_run0_eq : (box23072_10_gram30_right.bind (run row23072Orientation.signs 16 0xb4607120a3b821537032a861b490a164b960321061b5b351b051215065105310)) = box23072_10_gram32_run0 := by decide +kernel

private theorem box23072_10_gram32_run : box23072_10_gram30_right.bind (run row23072Orientation.signs 16 0xb4607120a3b821537032a861b490a164b960321061b5b351b051215065105310) = box23072_10_gram32_run0 :=
  box23072_10_gram32_run0_eq

private def box23072_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram32_run0 0 0 1 11 (97985283427431) false).map Grid.toRows)
private def box23072_10_gram32_left : Option (Grid 12) := box23072_10_gram32_leftRows.map Grid.ofRows
private theorem box23072_10_gram32_left_eq : splitChild? row23072Orientation.signs box23072_10_gram32_run0 0 0 1 11 (97985283427431) false = box23072_10_gram32_left := by decide +kernel

private def box23072_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram32_run0 0 0 1 11 (97985283427431) true).map Grid.toRows)
private def box23072_10_gram32_right : Option (Grid 12) := box23072_10_gram32_rightRows.map Grid.ofRows
private theorem box23072_10_gram32_right_eq : splitChild? row23072Orientation.signs box23072_10_gram32_run0 0 0 1 11 (97985283427431) true = box23072_10_gram32_right := by decide +kernel

private def box23072_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram32_left.bind (run row23072Orientation.signs 32 0xa175a5b4a1b475a471a4a58454a3a5b185b184b174b154b1b4a1a3514351a341b49084ba74ba81ba71baa1b8b7a8a164a8b1a5b154b140b1a86161b0b4a0b4906490b960a3b8a164a0b386b140b1a861b351b05161b0))).map Grid.toRows)
private def box23072_10_gram33_run0 : Option (Grid 12) := box23072_10_gram33_run0Rows.map Grid.ofRows
private theorem box23072_10_gram33_run0_eq : (box23072_10_gram32_left.bind (run row23072Orientation.signs 32 0xa175a5b4a1b475a471a4a58454a3a5b185b184b174b154b1b4a1a3514351a341b49084ba74ba81ba71baa1b8b7a8a164a8b1a5b154b140b1a86161b0b4a0b4906490b960a3b8a164a0b386b140b1a861b351b05161b0)) = box23072_10_gram33_run0 := by decide +kernel

private def box23072_10_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram33_run0.bind (run row23072Orientation.signs 11 0xa175a5b4a1b475a471a4a58454a3a5b185b184b174b1))).map Grid.toRows)
private def box23072_10_gram33_run32 : Option (Grid 12) := box23072_10_gram33_run32Rows.map Grid.ofRows
private theorem box23072_10_gram33_run32_eq : (box23072_10_gram33_run0.bind (run row23072Orientation.signs 11 0xa175a5b4a1b475a471a4a58454a3a5b185b184b174b1)) = box23072_10_gram33_run32 := by decide +kernel

private theorem box23072_10_gram33_run : box23072_10_gram32_left.bind (run row23072Orientation.signs 43 0xa175a5b4a1b475a471a4a58454a3a5b185b184b174b154b1b4a1a3514351a341b49084ba74ba81ba71baa1b8b7a8a164a8b1a5b154b140b1a86161b0b4a0b4906490b960a3b8a164a0b386b140b1a861b351b05161b0) = box23072_10_gram33_run32 :=
  run_from_eq row23072Orientation.signs 32 11 0xa175a5b4a1b475a471a4a58454a3a5b185b184b174b154b1b4a1a3514351a341b49084ba74ba81ba71baa1b8b7a8a164a8b1a5b154b140b1a86161b0b4a0b4906490b960a3b8a164a0b386b140b1a861b351b05161b0 box23072_10_gram33_run0_eq (box23072_10_gram33_run32_eq)

def box23072_10_gram33 : Tree 12 := .close 43 0xa175a5b4a1b475a471a4a58454a3a5b185b184b174b154b1b4a1a3514351a341b49084ba74ba81ba71baa1b8b7a8a164a8b1a5b154b140b1a86161b0b4a0b4906490b960a3b8a164a0b386b140b1a861b351b05161b0
private theorem box23072_10_gram33_checked : box23072_10_gram33.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box23072_10_gram33_run (by decide +kernel)

private def box23072_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram32_right.bind (run row23072Orientation.signs 32 0xa072a0b170b1a271b051a231503171bab7a853a77385a375a1b4a354a253a8b1a5b185b154b1b4a1b7814351b49081baa1b8a58743a6a164a8b154b140b1a861a3b0a1b061b0b4906490b960b460a3b87385a0b3635286b185b165b1a0b140b1b351b05161b0))).map Grid.toRows)
private def box23072_10_gram34_run0 : Option (Grid 12) := box23072_10_gram34_run0Rows.map Grid.ofRows
private theorem box23072_10_gram34_run0_eq : (box23072_10_gram32_right.bind (run row23072Orientation.signs 32 0xa072a0b170b1a271b051a231503171bab7a853a77385a375a1b4a354a253a8b1a5b185b154b1b4a1b7814351b49081baa1b8a58743a6a164a8b154b140b1a861a3b0a1b061b0b4906490b960b460a3b87385a0b3635286b185b165b1a0b140b1b351b05161b0)) = box23072_10_gram34_run0 := by decide +kernel

private def box23072_10_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram34_run0.bind (run row23072Orientation.signs 19 0xa072a0b170b1a271b051a231503171bab7a853a77385a375a1b4a354a253a8b1a5b185b154b1))).map Grid.toRows)
private def box23072_10_gram34_run32 : Option (Grid 12) := box23072_10_gram34_run32Rows.map Grid.ofRows
private theorem box23072_10_gram34_run32_eq : (box23072_10_gram34_run0.bind (run row23072Orientation.signs 19 0xa072a0b170b1a271b051a231503171bab7a853a77385a375a1b4a354a253a8b1a5b185b154b1)) = box23072_10_gram34_run32 := by decide +kernel

private theorem box23072_10_gram34_run : box23072_10_gram32_right.bind (run row23072Orientation.signs 51 0xa072a0b170b1a271b051a231503171bab7a853a77385a375a1b4a354a253a8b1a5b185b154b1b4a1b7814351b49081baa1b8a58743a6a164a8b154b140b1a861a3b0a1b061b0b4906490b960b460a3b87385a0b3635286b185b165b1a0b140b1b351b05161b0) = box23072_10_gram34_run32 :=
  run_from_eq row23072Orientation.signs 32 19 0xa072a0b170b1a271b051a231503171bab7a853a77385a375a1b4a354a253a8b1a5b185b154b1b4a1b7814351b49081baa1b8a58743a6a164a8b154b140b1a861a3b0a1b061b0b4906490b960b460a3b87385a0b3635286b185b165b1a0b140b1b351b05161b0 box23072_10_gram34_run0_eq (box23072_10_gram34_run32_eq)

def box23072_10_gram34 : Tree 12 := .close 51 0xa072a0b170b1a271b051a231503171bab7a853a77385a375a1b4a354a253a8b1a5b185b154b1b4a1b7814351b49081baa1b8a58743a6a164a8b154b140b1a861a3b0a1b061b0b4906490b960b460a3b87385a0b3635286b185b165b1a0b140b1b351b05161b0
private theorem box23072_10_gram34_checked : box23072_10_gram34.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box23072_10_gram34_run (by decide +kernel)

def box23072_10_gram32 : Tree 12 := .split 16 0xb4607120a3b821537032a861b490a164b960321061b5b351b051215065105310 1 11 (97985283427431) box23072_10_gram33 box23072_10_gram34
private theorem box23072_10_gram32_checked : box23072_10_gram32.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram30_right = true :=
  Tree.checkToFrom_split_eq box23072_10_gram32_run box23072_10_gram32_left_eq box23072_10_gram32_right_eq box23072_10_gram33_checked box23072_10_gram34_checked

def box23072_10_gram30 : Tree 12 := .split 6 0xa19491b061b0b96061b5b051 0 5 (197108018355788) box23072_10_gram31 box23072_10_gram32
private theorem box23072_10_gram30_checked : box23072_10_gram30.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram29_left = true :=
  Tree.checkToFrom_split_eq box23072_10_gram30_run box23072_10_gram30_left_eq box23072_10_gram30_right_eq box23072_10_gram31_checked box23072_10_gram32_checked

private def box23072_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram29_right.bind (run row23072Orientation.signs 11 0xa86161b5a164a160651061b561b0651061b5b05161b0))).map Grid.toRows)
private def box23072_10_gram35_run0 : Option (Grid 12) := box23072_10_gram35_run0Rows.map Grid.ofRows
private theorem box23072_10_gram35_run0_eq : (box23072_10_gram29_right.bind (run row23072Orientation.signs 11 0xa86161b5a164a160651061b561b0651061b5b05161b0)) = box23072_10_gram35_run0 := by decide +kernel

private theorem box23072_10_gram35_run : box23072_10_gram29_right.bind (run row23072Orientation.signs 11 0xa86161b5a164a160651061b561b0651061b5b05161b0) = box23072_10_gram35_run0 :=
  box23072_10_gram35_run0_eq

private def box23072_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram35_run0 0 0 0 5 (197108018355788) false).map Grid.toRows)
private def box23072_10_gram35_left : Option (Grid 12) := box23072_10_gram35_leftRows.map Grid.ofRows
private theorem box23072_10_gram35_left_eq : splitChild? row23072Orientation.signs box23072_10_gram35_run0 0 0 0 5 (197108018355788) false = box23072_10_gram35_left := by decide +kernel

private def box23072_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram35_run0 0 0 0 5 (197108018355788) true).map Grid.toRows)
private def box23072_10_gram35_right : Option (Grid 12) := box23072_10_gram35_rightRows.map Grid.ofRows
private theorem box23072_10_gram35_right_eq : splitChild? row23072Orientation.signs box23072_10_gram35_run0 0 0 0 5 (197108018355788) true = box23072_10_gram35_right := by decide +kernel

private def box23072_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram35_left.bind (run row23072Orientation.signs 32 0x41baa187a87571a4a5b185a7a587a18771a4a164a8b1a5b1a871a86174617621649074ba71baa187b7a4a164716474614061b4906490b46074bab7818671a861406161b0b4906490b9607120705376a260527032a261b051325021505310))).map Grid.toRows)
private def box23072_10_gram36_run0 : Option (Grid 12) := box23072_10_gram36_run0Rows.map Grid.ofRows
private theorem box23072_10_gram36_run0_eq : (box23072_10_gram35_left.bind (run row23072Orientation.signs 32 0x41baa187a87571a4a5b185a7a587a18771a4a164a8b1a5b1a871a86174617621649074ba71baa187b7a4a164716474614061b4906490b46074bab7818671a861406161b0b4906490b9607120705376a260527032a261b051325021505310)) = box23072_10_gram36_run0 := by decide +kernel

private def box23072_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram36_run0.bind (run row23072Orientation.signs 15 0x41baa187a87571a4a5b185a7a587a18771a4a164a8b1a5b1a871a8617461))).map Grid.toRows)
private def box23072_10_gram36_run32 : Option (Grid 12) := box23072_10_gram36_run32Rows.map Grid.ofRows
private theorem box23072_10_gram36_run32_eq : (box23072_10_gram36_run0.bind (run row23072Orientation.signs 15 0x41baa187a87571a4a5b185a7a587a18771a4a164a8b1a5b1a871a8617461)) = box23072_10_gram36_run32 := by decide +kernel

private theorem box23072_10_gram36_run : box23072_10_gram35_left.bind (run row23072Orientation.signs 47 0x41baa187a87571a4a5b185a7a587a18771a4a164a8b1a5b1a871a86174617621649074ba71baa187b7a4a164716474614061b4906490b46074bab7818671a861406161b0b4906490b9607120705376a260527032a261b051325021505310) = box23072_10_gram36_run32 :=
  run_from_eq row23072Orientation.signs 32 15 0x41baa187a87571a4a5b185a7a587a18771a4a164a8b1a5b1a871a86174617621649074ba71baa187b7a4a164716474614061b4906490b46074bab7818671a861406161b0b4906490b9607120705376a260527032a261b051325021505310 box23072_10_gram36_run0_eq (box23072_10_gram36_run32_eq)

def box23072_10_gram36 : Tree 12 := .close 47 0x41baa187a87571a4a5b185a7a587a18771a4a164a8b1a5b1a871a86174617621649074ba71baa187b7a4a164716474614061b4906490b46074bab7818671a861406161b0b4906490b9607120705376a260527032a261b051325021505310
private theorem box23072_10_gram36_checked : box23072_10_gram36.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box23072_10_gram36_run (by decide +kernel)

private def box23072_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram35_right.bind (run row23072Orientation.signs 23 0x71203210a164825321537032b490b72032102153703240b1b490b960b4603210a3b87385b351b251b05121505310))).map Grid.toRows)
private def box23072_10_gram37_run0 : Option (Grid 12) := box23072_10_gram37_run0Rows.map Grid.ofRows
private theorem box23072_10_gram37_run0_eq : (box23072_10_gram35_right.bind (run row23072Orientation.signs 23 0x71203210a164825321537032b490b72032102153703240b1b490b960b4603210a3b87385b351b251b05121505310)) = box23072_10_gram37_run0 := by decide +kernel

private theorem box23072_10_gram37_run : box23072_10_gram35_right.bind (run row23072Orientation.signs 23 0x71203210a164825321537032b490b72032102153703240b1b490b960b4603210a3b87385b351b251b05121505310) = box23072_10_gram37_run0 :=
  box23072_10_gram37_run0_eq

private def box23072_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram37_run0 0 0 1 11 (109305216437151) false).map Grid.toRows)
private def box23072_10_gram37_left : Option (Grid 12) := box23072_10_gram37_leftRows.map Grid.ofRows
private theorem box23072_10_gram37_left_eq : splitChild? row23072Orientation.signs box23072_10_gram37_run0 0 0 1 11 (109305216437151) false = box23072_10_gram37_left := by decide +kernel

private def box23072_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram37_run0 0 0 1 11 (109305216437151) true).map Grid.toRows)
private def box23072_10_gram37_right : Option (Grid 12) := box23072_10_gram37_rightRows.map Grid.ofRows
private theorem box23072_10_gram37_right_eq : splitChild? row23072Orientation.signs box23072_10_gram37_run0 0 0 1 11 (109305216437151) true = box23072_10_gram37_right := by decide +kernel

private def box23072_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram37_left.bind (run row23072Orientation.signs 32 0xb0a4a07240b1b481a271b4a0b49084ba81baa1b571a4a2738453a253a153a0728132a5b154b140b1b4a17461a351435184ba74ba54baa1b882a7a587a287a164a253a8b1a5b154b1b781a861b4906490a164a15376a286b1a5b140b1a3b0a1b061b0b4906490b960b460a3b861b57385a5b3a2b3a0b385b1a0b140b1a861b351b051))).map Grid.toRows)
private def box23072_10_gram38_run0 : Option (Grid 12) := box23072_10_gram38_run0Rows.map Grid.ofRows
private theorem box23072_10_gram38_run0_eq : (box23072_10_gram37_left.bind (run row23072Orientation.signs 32 0xb0a4a07240b1b481a271b4a0b49084ba81baa1b571a4a2738453a253a153a0728132a5b154b140b1b4a17461a351435184ba74ba54baa1b882a7a587a287a164a253a8b1a5b154b1b781a861b4906490a164a15376a286b1a5b140b1a3b0a1b061b0b4906490b960b460a3b861b57385a5b3a2b3a0b385b1a0b140b1a861b351b051)) = box23072_10_gram38_run0 := by decide +kernel

private def box23072_10_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram38_run0.bind (run row23072Orientation.signs 32 0xb0a4a07240b1b481a271b4a0b49084ba81baa1b571a4a2738453a253a153a0728132a5b154b140b1b4a17461a351435184ba74ba54baa1b882a7a587a287a164a253))).map Grid.toRows)
private def box23072_10_gram38_run32 : Option (Grid 12) := box23072_10_gram38_run32Rows.map Grid.ofRows
private theorem box23072_10_gram38_run32_eq : (box23072_10_gram38_run0.bind (run row23072Orientation.signs 32 0xb0a4a07240b1b481a271b4a0b49084ba81baa1b571a4a2738453a253a153a0728132a5b154b140b1b4a17461a351435184ba74ba54baa1b882a7a587a287a164a253)) = box23072_10_gram38_run32 := by decide +kernel

private def box23072_10_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram38_run32.bind (run row23072Orientation.signs 1 0xb0a4))).map Grid.toRows)
private def box23072_10_gram38_run64 : Option (Grid 12) := box23072_10_gram38_run64Rows.map Grid.ofRows
private theorem box23072_10_gram38_run64_eq : (box23072_10_gram38_run32.bind (run row23072Orientation.signs 1 0xb0a4)) = box23072_10_gram38_run64 := by decide +kernel

private theorem box23072_10_gram38_run : box23072_10_gram37_left.bind (run row23072Orientation.signs 65 0xb0a4a07240b1b481a271b4a0b49084ba81baa1b571a4a2738453a253a153a0728132a5b154b140b1b4a17461a351435184ba74ba54baa1b882a7a587a287a164a253a8b1a5b154b1b781a861b4906490a164a15376a286b1a5b140b1a3b0a1b061b0b4906490b960b460a3b861b57385a5b3a2b3a0b385b1a0b140b1a861b351b051) = box23072_10_gram38_run64 :=
  run_from_eq row23072Orientation.signs 32 33 0xb0a4a07240b1b481a271b4a0b49084ba81baa1b571a4a2738453a253a153a0728132a5b154b140b1b4a17461a351435184ba74ba54baa1b882a7a587a287a164a253a8b1a5b154b1b781a861b4906490a164a15376a286b1a5b140b1a3b0a1b061b0b4906490b960b460a3b861b57385a5b3a2b3a0b385b1a0b140b1a861b351b051 box23072_10_gram38_run0_eq (run_from_eq row23072Orientation.signs 32 1 0xb0a4a07240b1b481a271b4a0b49084ba81baa1b571a4a2738453a253a153a0728132a5b154b140b1b4a17461a351435184ba74ba54baa1b882a7a587a287a164a253 box23072_10_gram38_run32_eq (box23072_10_gram38_run64_eq))

def box23072_10_gram38 : Tree 12 := .close 65 0xb0a4a07240b1b481a271b4a0b49084ba81baa1b571a4a2738453a253a153a0728132a5b154b140b1b4a17461a351435184ba74ba54baa1b882a7a587a287a164a253a8b1a5b154b1b781a861b4906490a164a15376a286b1a5b140b1a3b0a1b061b0b4906490b960b460a3b861b57385a5b3a2b3a0b385b1a0b140b1a861b351b051
private theorem box23072_10_gram38_checked : box23072_10_gram38.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram37_left = true :=
  Tree.checkToFrom_close_eq box23072_10_gram38_run (by decide +kernel)

private def box23072_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram37_right.bind (run row23072Orientation.signs 32 0xb0a4a07240b1a271b4a0b49071baa187b7a471a4a164a273a25340b17461b7517621b4a0b490649074ba73a5a37571a4a164a354a072a5b154b140b1b4a17461b75143517621b490649074baa18743a5a1647164a253a5b154b140b17461a2617621b4906490b46074baa187a1647164a5b340b174617621a3b061b0b4906490b960b46074ba71baa3b861b576a2a0b140b1b781a861b351b05161b0))).map Grid.toRows)
private def box23072_10_gram39_run0 : Option (Grid 12) := box23072_10_gram39_run0Rows.map Grid.ofRows
private theorem box23072_10_gram39_run0_eq : (box23072_10_gram37_right.bind (run row23072Orientation.signs 32 0xb0a4a07240b1a271b4a0b49071baa187b7a471a4a164a273a25340b17461b7517621b4a0b490649074ba73a5a37571a4a164a354a072a5b154b140b1b4a17461b75143517621b490649074baa18743a5a1647164a253a5b154b140b17461a2617621b4906490b46074baa187a1647164a5b340b174617621a3b061b0b4906490b960b46074ba71baa3b861b576a2a0b140b1b781a861b351b05161b0)) = box23072_10_gram39_run0 := by decide +kernel

private def box23072_10_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram39_run0.bind (run row23072Orientation.signs 32 0xb0a4a07240b1a271b4a0b49071baa187b7a471a4a164a273a25340b17461b7517621b4a0b490649074ba73a5a37571a4a164a354a072a5b154b140b1b4a17461b75143517621b490649074baa18743a5a1647164a253a5b154b140b1))).map Grid.toRows)
private def box23072_10_gram39_run32 : Option (Grid 12) := box23072_10_gram39_run32Rows.map Grid.ofRows
private theorem box23072_10_gram39_run32_eq : (box23072_10_gram39_run0.bind (run row23072Orientation.signs 32 0xb0a4a07240b1a271b4a0b49071baa187b7a471a4a164a273a25340b17461b7517621b4a0b490649074ba73a5a37571a4a164a354a072a5b154b140b1b4a17461b75143517621b490649074baa18743a5a1647164a253a5b154b140b1)) = box23072_10_gram39_run32 := by decide +kernel

private def box23072_10_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram39_run32.bind (run row23072Orientation.signs 14 0xb0a4a07240b1a271b4a0b49071baa187b7a471a4a164a273a25340b1))).map Grid.toRows)
private def box23072_10_gram39_run64 : Option (Grid 12) := box23072_10_gram39_run64Rows.map Grid.ofRows
private theorem box23072_10_gram39_run64_eq : (box23072_10_gram39_run32.bind (run row23072Orientation.signs 14 0xb0a4a07240b1a271b4a0b49071baa187b7a471a4a164a273a25340b1)) = box23072_10_gram39_run64 := by decide +kernel

private theorem box23072_10_gram39_run : box23072_10_gram37_right.bind (run row23072Orientation.signs 78 0xb0a4a07240b1a271b4a0b49071baa187b7a471a4a164a273a25340b17461b7517621b4a0b490649074ba73a5a37571a4a164a354a072a5b154b140b1b4a17461b75143517621b490649074baa18743a5a1647164a253a5b154b140b17461a2617621b4906490b46074baa187a1647164a5b340b174617621a3b061b0b4906490b960b46074ba71baa3b861b576a2a0b140b1b781a861b351b05161b0) = box23072_10_gram39_run64 :=
  run_from_eq row23072Orientation.signs 32 46 0xb0a4a07240b1a271b4a0b49071baa187b7a471a4a164a273a25340b17461b7517621b4a0b490649074ba73a5a37571a4a164a354a072a5b154b140b1b4a17461b75143517621b490649074baa18743a5a1647164a253a5b154b140b17461a2617621b4906490b46074baa187a1647164a5b340b174617621a3b061b0b4906490b960b46074ba71baa3b861b576a2a0b140b1b781a861b351b05161b0 box23072_10_gram39_run0_eq (run_from_eq row23072Orientation.signs 32 14 0xb0a4a07240b1a271b4a0b49071baa187b7a471a4a164a273a25340b17461b7517621b4a0b490649074ba73a5a37571a4a164a354a072a5b154b140b1b4a17461b75143517621b490649074baa18743a5a1647164a253a5b154b140b1 box23072_10_gram39_run32_eq (box23072_10_gram39_run64_eq))

def box23072_10_gram39 : Tree 12 := .close 78 0xb0a4a07240b1a271b4a0b49071baa187b7a471a4a164a273a25340b17461b7517621b4a0b490649074ba73a5a37571a4a164a354a072a5b154b140b1b4a17461b75143517621b490649074baa18743a5a1647164a253a5b154b140b17461a2617621b4906490b46074baa187a1647164a5b340b174617621a3b061b0b4906490b960b46074ba71baa3b861b576a2a0b140b1b781a861b351b05161b0
private theorem box23072_10_gram39_checked : box23072_10_gram39.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box23072_10_gram39_run (by decide +kernel)

def box23072_10_gram37 : Tree 12 := .split 23 0x71203210a164825321537032b490b72032102153703240b1b490b960b4603210a3b87385b351b251b05121505310 1 11 (109305216437151) box23072_10_gram38 box23072_10_gram39
private theorem box23072_10_gram37_checked : box23072_10_gram37.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram35_right = true :=
  Tree.checkToFrom_split_eq box23072_10_gram37_run box23072_10_gram37_left_eq box23072_10_gram37_right_eq box23072_10_gram38_checked box23072_10_gram39_checked

def box23072_10_gram35 : Tree 12 := .split 11 0xa86161b5a164a160651061b561b0651061b5b05161b0 0 5 (197108018355788) box23072_10_gram36 box23072_10_gram37
private theorem box23072_10_gram35_checked : box23072_10_gram35.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box23072_10_gram35_run box23072_10_gram35_left_eq box23072_10_gram35_right_eq box23072_10_gram36_checked box23072_10_gram37_checked

def box23072_10_gram29 : Tree 12 := .split 3 0x7385b0515310 1 11 (103645249932291) box23072_10_gram30 box23072_10_gram35
private theorem box23072_10_gram29_checked : box23072_10_gram29.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram25_right = true :=
  Tree.checkToFrom_split_eq box23072_10_gram29_run box23072_10_gram29_left_eq box23072_10_gram29_right_eq box23072_10_gram30_checked box23072_10_gram35_checked

def box23072_10_gram25 : Tree 12 := .split 0 0x0 0 5 (186364358596802) box23072_10_gram26 box23072_10_gram29
private theorem box23072_10_gram25_checked : box23072_10_gram25.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box23072_10_gram25_run box23072_10_gram25_left_eq box23072_10_gram25_right_eq box23072_10_gram26_checked box23072_10_gram29_checked

def box23072_10_gram15 : Tree 12 := .split 0 0x0 1 11 (92325316922571) box23072_10_gram16 box23072_10_gram25
private theorem box23072_10_gram15_checked : box23072_10_gram15.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box23072_10_gram15_run box23072_10_gram15_left_eq box23072_10_gram15_right_eq box23072_10_gram16_checked box23072_10_gram25_checked

def box23072_10_gram13 : Tree 12 := .split 0 0x0 0 5 (164877039078830) box23072_10_gram14 box23072_10_gram15
private theorem box23072_10_gram13_checked : box23072_10_gram13.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box23072_10_gram13_run box23072_10_gram13_left_eq box23072_10_gram13_right_eq box23072_10_gram14_checked box23072_10_gram15_checked

def box23072_10_gram1 : Tree 12 := .split 17 0x50212130321021532130321021532130321021532130321021533210215321303210 1 11 (69685450903131) box23072_10_gram2 box23072_10_gram13
theorem box23072_10_gram1_checked : box23072_10_gram1.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box23072_10_gram1_run box23072_10_gram1_left_eq box23072_10_gram1_right_eq box23072_10_gram2_checked box23072_10_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
