module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13233 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13233_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13233Pattern row13233Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box13233_10_start : Option (Grid 12) := box13233_10_startRows.map Grid.ofRows
private theorem box13233_10_start_eq : (some (angleStart row13233Pattern row13233Cuts (207482242207841, 207851678114774))) = box13233_10_start := by decide +kernel

private def box13233_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_10_start.bind (run row13233Orientation.signs 4 0x21303210a9b69174))).map Grid.toRows)
private def box13233_10_gram0_run0 : Option (Grid 12) := box13233_10_gram0_run0Rows.map Grid.ofRows
private theorem box13233_10_gram0_run0_eq : (box13233_10_start.bind (run row13233Orientation.signs 4 0x21303210a9b69174)) = box13233_10_gram0_run0 := by decide +kernel

private theorem box13233_10_gram0_run : box13233_10_start.bind (run row13233Orientation.signs 4 0x21303210a9b69174) = box13233_10_gram0_run0 :=
  box13233_10_gram0_run0_eq

private def box13233_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_10_gram0_run0 0 0 4 8 (113443577209828) false).map Grid.toRows)
private def box13233_10_gram0_left : Option (Grid 12) := box13233_10_gram0_leftRows.map Grid.ofRows
private theorem box13233_10_gram0_left_eq : splitChild? row13233Orientation.signs box13233_10_gram0_run0 0 0 4 8 (113443577209828) false = box13233_10_gram0_left := by decide +kernel

private def box13233_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_10_gram0_run0 0 0 4 8 (113443577209828) true).map Grid.toRows)
private def box13233_10_gram0_right : Option (Grid 12) := box13233_10_gram0_rightRows.map Grid.ofRows
private theorem box13233_10_gram0_right_eq : splitChild? row13233Orientation.signs box13233_10_gram0_run0 0 0 4 8 (113443577209828) true = box13233_10_gram0_right := by decide +kernel

private def box13233_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_10_gram0_left.bind (run row13233Orientation.signs 1 0x4387))).map Grid.toRows)
private def box13233_10_gram1_run0 : Option (Grid 12) := box13233_10_gram1_run0Rows.map Grid.ofRows
private theorem box13233_10_gram1_run0_eq : (box13233_10_gram0_left.bind (run row13233Orientation.signs 1 0x4387)) = box13233_10_gram1_run0 := by decide +kernel

private theorem box13233_10_gram1_run : box13233_10_gram0_left.bind (run row13233Orientation.signs 1 0x4387) = box13233_10_gram1_run0 :=
  box13233_10_gram1_run0_eq

private def box13233_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_10_gram1_run0 0 0 8 10 (-104133627546558) false).map Grid.toRows)
private def box13233_10_gram1_left : Option (Grid 12) := box13233_10_gram1_leftRows.map Grid.ofRows
private theorem box13233_10_gram1_left_eq : splitChild? row13233Orientation.signs box13233_10_gram1_run0 0 0 8 10 (-104133627546558) false = box13233_10_gram1_left := by decide +kernel

private def box13233_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_10_gram1_run0 0 0 8 10 (-104133627546558) true).map Grid.toRows)
private def box13233_10_gram1_right : Option (Grid 12) := box13233_10_gram1_rightRows.map Grid.ofRows
private theorem box13233_10_gram1_right_eq : splitChild? row13233Orientation.signs box13233_10_gram1_run0 0 0 8 10 (-104133627546558) true = box13233_10_gram1_right := by decide +kernel

private def box13233_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_10_gram1_left.bind (run row13233Orientation.signs 1 0x83a7))).map Grid.toRows)
private def box13233_10_gram2_run0 : Option (Grid 12) := box13233_10_gram2_run0Rows.map Grid.ofRows
private theorem box13233_10_gram2_run0_eq : (box13233_10_gram1_left.bind (run row13233Orientation.signs 1 0x83a7)) = box13233_10_gram2_run0 := by decide +kernel

private theorem box13233_10_gram2_run : box13233_10_gram1_left.bind (run row13233Orientation.signs 1 0x83a7) = box13233_10_gram2_run0 :=
  box13233_10_gram2_run0_eq

def box13233_10_gram2 : Tree 12 := .close 1 0x83a7
private theorem box13233_10_gram2_checked : box13233_10_gram2.checkToFrom row13233Orientation.signs (fun _ => false) box13233_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box13233_10_gram2_run (by decide +kernel)

private def box13233_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_10_gram1_right.bind (run row13233Orientation.signs 2 0x43104031))).map Grid.toRows)
private def box13233_10_gram3_run0 : Option (Grid 12) := box13233_10_gram3_run0Rows.map Grid.ofRows
private theorem box13233_10_gram3_run0_eq : (box13233_10_gram1_right.bind (run row13233Orientation.signs 2 0x43104031)) = box13233_10_gram3_run0 := by decide +kernel

private theorem box13233_10_gram3_run : box13233_10_gram1_right.bind (run row13233Orientation.signs 2 0x43104031) = box13233_10_gram3_run0 :=
  box13233_10_gram3_run0_eq

private def box13233_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_10_gram3_run0 0 0 4 8 (68924648037039) false).map Grid.toRows)
private def box13233_10_gram3_left : Option (Grid 12) := box13233_10_gram3_leftRows.map Grid.ofRows
private theorem box13233_10_gram3_left_eq : splitChild? row13233Orientation.signs box13233_10_gram3_run0 0 0 4 8 (68924648037039) false = box13233_10_gram3_left := by decide +kernel

private def box13233_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_10_gram3_run0 0 0 4 8 (68924648037039) true).map Grid.toRows)
private def box13233_10_gram3_right : Option (Grid 12) := box13233_10_gram3_rightRows.map Grid.ofRows
private theorem box13233_10_gram3_right_eq : splitChild? row13233Orientation.signs box13233_10_gram3_run0 0 0 4 8 (68924648037039) true = box13233_10_gram3_right := by decide +kernel

private def box13233_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_10_gram3_left.bind (run row13233Orientation.signs 8 0x84734310438774834031431040314387))).map Grid.toRows)
private def box13233_10_gram4_run0 : Option (Grid 12) := box13233_10_gram4_run0Rows.map Grid.ofRows
private theorem box13233_10_gram4_run0_eq : (box13233_10_gram3_left.bind (run row13233Orientation.signs 8 0x84734310438774834031431040314387)) = box13233_10_gram4_run0 := by decide +kernel

private theorem box13233_10_gram4_run : box13233_10_gram3_left.bind (run row13233Orientation.signs 8 0x84734310438774834031431040314387) = box13233_10_gram4_run0 :=
  box13233_10_gram4_run0_eq

def box13233_10_gram4 : Tree 12 := .close 8 0x84734310438774834031431040314387
private theorem box13233_10_gram4_checked : box13233_10_gram4.checkToFrom row13233Orientation.signs (fun _ => false) box13233_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box13233_10_gram4_run (by decide +kernel)

private def box13233_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_10_gram3_right.bind (run row13233Orientation.signs 2 0x90414387))).map Grid.toRows)
private def box13233_10_gram5_run0 : Option (Grid 12) := box13233_10_gram5_run0Rows.map Grid.ofRows
private theorem box13233_10_gram5_run0_eq : (box13233_10_gram3_right.bind (run row13233Orientation.signs 2 0x90414387)) = box13233_10_gram5_run0 := by decide +kernel

private theorem box13233_10_gram5_run : box13233_10_gram3_right.bind (run row13233Orientation.signs 2 0x90414387) = box13233_10_gram5_run0 :=
  box13233_10_gram5_run0_eq

private def box13233_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_10_gram5_run0 0 0 8 10 (-64269673205404) false).map Grid.toRows)
private def box13233_10_gram5_left : Option (Grid 12) := box13233_10_gram5_leftRows.map Grid.ofRows
private theorem box13233_10_gram5_left_eq : splitChild? row13233Orientation.signs box13233_10_gram5_run0 0 0 8 10 (-64269673205404) false = box13233_10_gram5_left := by decide +kernel

private def box13233_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_10_gram5_run0 0 0 8 10 (-64269673205404) true).map Grid.toRows)
private def box13233_10_gram5_right : Option (Grid 12) := box13233_10_gram5_rightRows.map Grid.ofRows
private theorem box13233_10_gram5_right_eq : splitChild? row13233Orientation.signs box13233_10_gram5_run0 0 0 8 10 (-64269673205404) true = box13233_10_gram5_right := by decide +kernel

private def box13233_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_10_gram5_left.bind (run row13233Orientation.signs 5 0x8041403181a781a3a387))).map Grid.toRows)
private def box13233_10_gram6_run0 : Option (Grid 12) := box13233_10_gram6_run0Rows.map Grid.ofRows
private theorem box13233_10_gram6_run0_eq : (box13233_10_gram5_left.bind (run row13233Orientation.signs 5 0x8041403181a781a3a387)) = box13233_10_gram6_run0 := by decide +kernel

private theorem box13233_10_gram6_run : box13233_10_gram5_left.bind (run row13233Orientation.signs 5 0x8041403181a781a3a387) = box13233_10_gram6_run0 :=
  box13233_10_gram6_run0_eq

def box13233_10_gram6 : Tree 12 := .close 5 0x8041403181a781a3a387
private theorem box13233_10_gram6_checked : box13233_10_gram6.checkToFrom row13233Orientation.signs (fun _ => false) box13233_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box13233_10_gram6_run (by decide +kernel)

private def box13233_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_10_gram5_right.bind (run row13233Orientation.signs 7 0x43104031431040314310a0414031))).map Grid.toRows)
private def box13233_10_gram7_run0 : Option (Grid 12) := box13233_10_gram7_run0Rows.map Grid.ofRows
private theorem box13233_10_gram7_run0_eq : (box13233_10_gram5_right.bind (run row13233Orientation.signs 7 0x43104031431040314310a0414031)) = box13233_10_gram7_run0 := by decide +kernel

private theorem box13233_10_gram7_run : box13233_10_gram5_right.bind (run row13233Orientation.signs 7 0x43104031431040314310a0414031) = box13233_10_gram7_run0 :=
  box13233_10_gram7_run0_eq

private def box13233_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_10_gram7_run0 0 0 4 8 (91184112623433) false).map Grid.toRows)
private def box13233_10_gram7_left : Option (Grid 12) := box13233_10_gram7_leftRows.map Grid.ofRows
private theorem box13233_10_gram7_left_eq : splitChild? row13233Orientation.signs box13233_10_gram7_run0 0 0 4 8 (91184112623433) false = box13233_10_gram7_left := by decide +kernel

private def box13233_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_10_gram7_run0 0 0 4 8 (91184112623433) true).map Grid.toRows)
private def box13233_10_gram7_right : Option (Grid 12) := box13233_10_gram7_rightRows.map Grid.ofRows
private theorem box13233_10_gram7_right_eq : splitChild? row13233Orientation.signs box13233_10_gram7_run0 0 0 4 8 (91184112623433) true = box13233_10_gram7_right := by decide +kernel

private def box13233_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_10_gram7_left.bind (run row13233Orientation.signs 8 0x83744310403143104387748340314387))).map Grid.toRows)
private def box13233_10_gram8_run0 : Option (Grid 12) := box13233_10_gram8_run0Rows.map Grid.ofRows
private theorem box13233_10_gram8_run0_eq : (box13233_10_gram7_left.bind (run row13233Orientation.signs 8 0x83744310403143104387748340314387)) = box13233_10_gram8_run0 := by decide +kernel

private theorem box13233_10_gram8_run : box13233_10_gram7_left.bind (run row13233Orientation.signs 8 0x83744310403143104387748340314387) = box13233_10_gram8_run0 :=
  box13233_10_gram8_run0_eq

def box13233_10_gram8 : Tree 12 := .close 8 0x83744310403143104387748340314387
private theorem box13233_10_gram8_checked : box13233_10_gram8.checkToFrom row13233Orientation.signs (fun _ => false) box13233_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box13233_10_gram8_run (by decide +kernel)

private def box13233_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_10_gram7_right.bind (run row13233Orientation.signs 1 0x64a8))).map Grid.toRows)
private def box13233_10_gram9_run0 : Option (Grid 12) := box13233_10_gram9_run0Rows.map Grid.ofRows
private theorem box13233_10_gram9_run0_eq : (box13233_10_gram7_right.bind (run row13233Orientation.signs 1 0x64a8)) = box13233_10_gram9_run0 := by decide +kernel

private theorem box13233_10_gram9_run : box13233_10_gram7_right.bind (run row13233Orientation.signs 1 0x64a8) = box13233_10_gram9_run0 :=
  box13233_10_gram9_run0_eq

private def box13233_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_10_gram9_run0 0 0 8 10 (-44337696034827) false).map Grid.toRows)
private def box13233_10_gram9_left : Option (Grid 12) := box13233_10_gram9_leftRows.map Grid.ofRows
private theorem box13233_10_gram9_left_eq : splitChild? row13233Orientation.signs box13233_10_gram9_run0 0 0 8 10 (-44337696034827) false = box13233_10_gram9_left := by decide +kernel

private def box13233_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_10_gram9_run0 0 0 8 10 (-44337696034827) true).map Grid.toRows)
private def box13233_10_gram9_right : Option (Grid 12) := box13233_10_gram9_rightRows.map Grid.ofRows
private theorem box13233_10_gram9_right_eq : splitChild? row13233Orientation.signs box13233_10_gram9_run0 0 0 8 10 (-44337696034827) true = box13233_10_gram9_right := by decide +kernel

private def box13233_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_10_gram9_left.bind (run row13233Orientation.signs 3 0x304143a8a387))).map Grid.toRows)
private def box13233_10_gram10_run0 : Option (Grid 12) := box13233_10_gram10_run0Rows.map Grid.ofRows
private theorem box13233_10_gram10_run0_eq : (box13233_10_gram9_left.bind (run row13233Orientation.signs 3 0x304143a8a387)) = box13233_10_gram10_run0 := by decide +kernel

private theorem box13233_10_gram10_run : box13233_10_gram9_left.bind (run row13233Orientation.signs 3 0x304143a8a387) = box13233_10_gram10_run0 :=
  box13233_10_gram10_run0_eq

def box13233_10_gram10 : Tree 12 := .close 3 0x304143a8a387
private theorem box13233_10_gram10_checked : box13233_10_gram10.checkToFrom row13233Orientation.signs (fun _ => false) box13233_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box13233_10_gram10_run (by decide +kernel)

private def box13233_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_10_gram9_right.bind (run row13233Orientation.signs 5 0x40314310403143a8a387))).map Grid.toRows)
private def box13233_10_gram11_run0 : Option (Grid 12) := box13233_10_gram11_run0Rows.map Grid.ofRows
private theorem box13233_10_gram11_run0_eq : (box13233_10_gram9_right.bind (run row13233Orientation.signs 5 0x40314310403143a8a387)) = box13233_10_gram11_run0 := by decide +kernel

private theorem box13233_10_gram11_run : box13233_10_gram9_right.bind (run row13233Orientation.signs 5 0x40314310403143a8a387) = box13233_10_gram11_run0 :=
  box13233_10_gram11_run0_eq

private def box13233_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_10_gram11_run0 0 0 4 8 (102313844916630) false).map Grid.toRows)
private def box13233_10_gram11_left : Option (Grid 12) := box13233_10_gram11_leftRows.map Grid.ofRows
private theorem box13233_10_gram11_left_eq : splitChild? row13233Orientation.signs box13233_10_gram11_run0 0 0 4 8 (102313844916630) false = box13233_10_gram11_left := by decide +kernel

private def box13233_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_10_gram11_run0 0 0 4 8 (102313844916630) true).map Grid.toRows)
private def box13233_10_gram11_right : Option (Grid 12) := box13233_10_gram11_rightRows.map Grid.ofRows
private theorem box13233_10_gram11_right_eq : splitChild? row13233Orientation.signs box13233_10_gram11_run0 0 0 4 8 (102313844916630) true = box13233_10_gram11_right := by decide +kernel

private def box13233_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_10_gram11_left.bind (run row13233Orientation.signs 16 0xa096a086a084908460848043403186b964a94387b9a4b8a48694a98474834310))).map Grid.toRows)
private def box13233_10_gram12_run0 : Option (Grid 12) := box13233_10_gram12_run0Rows.map Grid.ofRows
private theorem box13233_10_gram12_run0_eq : (box13233_10_gram11_left.bind (run row13233Orientation.signs 16 0xa096a086a084908460848043403186b964a94387b9a4b8a48694a98474834310)) = box13233_10_gram12_run0 := by decide +kernel

private theorem box13233_10_gram12_run : box13233_10_gram11_left.bind (run row13233Orientation.signs 16 0xa096a086a084908460848043403186b964a94387b9a4b8a48694a98474834310) = box13233_10_gram12_run0 :=
  box13233_10_gram12_run0_eq

def box13233_10_gram12 : Tree 12 := .close 16 0xa096a086a084908460848043403186b964a94387b9a4b8a48694a98474834310
private theorem box13233_10_gram12_checked : box13233_10_gram12.checkToFrom row13233Orientation.signs (fun _ => false) box13233_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box13233_10_gram12_run (by decide +kernel)

private def box13233_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_10_gram11_right.bind (run row13233Orientation.signs 16 0x4310409890a6a086a08460848043403186b964a943a8b9a4b8a48694a9844310))).map Grid.toRows)
private def box13233_10_gram13_run0 : Option (Grid 12) := box13233_10_gram13_run0Rows.map Grid.ofRows
private theorem box13233_10_gram13_run0_eq : (box13233_10_gram11_right.bind (run row13233Orientation.signs 16 0x4310409890a6a086a08460848043403186b964a943a8b9a4b8a48694a9844310)) = box13233_10_gram13_run0 := by decide +kernel

private theorem box13233_10_gram13_run : box13233_10_gram11_right.bind (run row13233Orientation.signs 16 0x4310409890a6a086a08460848043403186b964a943a8b9a4b8a48694a9844310) = box13233_10_gram13_run0 :=
  box13233_10_gram13_run0_eq

def box13233_10_gram13 : Tree 12 := .close 16 0x4310409890a6a086a08460848043403186b964a943a8b9a4b8a48694a9844310
private theorem box13233_10_gram13_checked : box13233_10_gram13.checkToFrom row13233Orientation.signs (fun _ => false) box13233_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box13233_10_gram13_run (by decide +kernel)

def box13233_10_gram11 : Tree 12 := .split 5 0x40314310403143a8a387 4 8 (102313844916630) box13233_10_gram12 box13233_10_gram13
private theorem box13233_10_gram11_checked : box13233_10_gram11.checkToFrom row13233Orientation.signs (fun _ => false) box13233_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box13233_10_gram11_run box13233_10_gram11_left_eq box13233_10_gram11_right_eq box13233_10_gram12_checked box13233_10_gram13_checked

def box13233_10_gram9 : Tree 12 := .split 1 0x64a8 8 10 (-44337696034827) box13233_10_gram10 box13233_10_gram11
private theorem box13233_10_gram9_checked : box13233_10_gram9.checkToFrom row13233Orientation.signs (fun _ => false) box13233_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box13233_10_gram9_run box13233_10_gram9_left_eq box13233_10_gram9_right_eq box13233_10_gram10_checked box13233_10_gram11_checked

def box13233_10_gram7 : Tree 12 := .split 7 0x43104031431040314310a0414031 4 8 (91184112623433) box13233_10_gram8 box13233_10_gram9
private theorem box13233_10_gram7_checked : box13233_10_gram7.checkToFrom row13233Orientation.signs (fun _ => false) box13233_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box13233_10_gram7_run box13233_10_gram7_left_eq box13233_10_gram7_right_eq box13233_10_gram8_checked box13233_10_gram9_checked

def box13233_10_gram5 : Tree 12 := .split 2 0x90414387 8 10 (-64269673205404) box13233_10_gram6 box13233_10_gram7
private theorem box13233_10_gram5_checked : box13233_10_gram5.checkToFrom row13233Orientation.signs (fun _ => false) box13233_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box13233_10_gram5_run box13233_10_gram5_left_eq box13233_10_gram5_right_eq box13233_10_gram6_checked box13233_10_gram7_checked

def box13233_10_gram3 : Tree 12 := .split 2 0x43104031 4 8 (68924648037039) box13233_10_gram4 box13233_10_gram5
private theorem box13233_10_gram3_checked : box13233_10_gram3.checkToFrom row13233Orientation.signs (fun _ => false) box13233_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box13233_10_gram3_run box13233_10_gram3_left_eq box13233_10_gram3_right_eq box13233_10_gram4_checked box13233_10_gram5_checked

def box13233_10_gram1 : Tree 12 := .split 1 0x4387 8 10 (-104133627546558) box13233_10_gram2 box13233_10_gram3
private theorem box13233_10_gram1_checked : box13233_10_gram1.checkToFrom row13233Orientation.signs (fun _ => false) box13233_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box13233_10_gram1_run box13233_10_gram1_left_eq box13233_10_gram1_right_eq box13233_10_gram2_checked box13233_10_gram3_checked

private def box13233_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_10_gram0_right.bind (run row13233Orientation.signs 1 0x5487))).map Grid.toRows)
private def box13233_10_gram14_run0 : Option (Grid 12) := box13233_10_gram14_run0Rows.map Grid.ofRows
private theorem box13233_10_gram14_run0_eq : (box13233_10_gram0_right.bind (run row13233Orientation.signs 1 0x5487)) = box13233_10_gram14_run0 := by decide +kernel

private theorem box13233_10_gram14_run : box13233_10_gram0_right.bind (run row13233Orientation.signs 1 0x5487) = box13233_10_gram14_run0 :=
  box13233_10_gram14_run0_eq

private def box13233_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_10_gram14_run0 0 0 8 10 (-82977914064285) false).map Grid.toRows)
private def box13233_10_gram14_left : Option (Grid 12) := box13233_10_gram14_leftRows.map Grid.ofRows
private theorem box13233_10_gram14_left_eq : splitChild? row13233Orientation.signs box13233_10_gram14_run0 0 0 8 10 (-82977914064285) false = box13233_10_gram14_left := by decide +kernel

private def box13233_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_10_gram14_run0 0 0 8 10 (-82977914064285) true).map Grid.toRows)
private def box13233_10_gram14_right : Option (Grid 12) := box13233_10_gram14_rightRows.map Grid.ofRows
private theorem box13233_10_gram14_right_eq : splitChild? row13233Orientation.signs box13233_10_gram14_run0 0 0 8 10 (-82977914064285) true = box13233_10_gram14_right := by decide +kernel

private def box13233_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_10_gram14_left.bind (run row13233Orientation.signs 8 0x918393a1a387a8b4b8a491a481a4a984))).map Grid.toRows)
private def box13233_10_gram15_run0 : Option (Grid 12) := box13233_10_gram15_run0Rows.map Grid.ofRows
private theorem box13233_10_gram15_run0_eq : (box13233_10_gram14_left.bind (run row13233Orientation.signs 8 0x918393a1a387a8b4b8a491a481a4a984)) = box13233_10_gram15_run0 := by decide +kernel

private theorem box13233_10_gram15_run : box13233_10_gram14_left.bind (run row13233Orientation.signs 8 0x918393a1a387a8b4b8a491a481a4a984) = box13233_10_gram15_run0 :=
  box13233_10_gram15_run0_eq

def box13233_10_gram15 : Tree 12 := .close 8 0x918393a1a387a8b4b8a491a481a4a984
private theorem box13233_10_gram15_checked : box13233_10_gram15.checkToFrom row13233Orientation.signs (fun _ => false) box13233_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box13233_10_gram15_run (by decide +kernel)

private theorem box13233_10_gram16_run : box13233_10_gram14_right.bind (run row13233Orientation.signs 0 0x0) = box13233_10_gram14_right :=
  run_from_zero row13233Orientation.signs 0 box13233_10_gram14_right

private def box13233_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_10_gram14_right 0 0 8 10 (-53691816464268) false).map Grid.toRows)
private def box13233_10_gram16_left : Option (Grid 12) := box13233_10_gram16_leftRows.map Grid.ofRows
private theorem box13233_10_gram16_left_eq : splitChild? row13233Orientation.signs box13233_10_gram14_right 0 0 8 10 (-53691816464268) false = box13233_10_gram16_left := by decide +kernel

private def box13233_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_10_gram14_right 0 0 8 10 (-53691816464268) true).map Grid.toRows)
private def box13233_10_gram16_right : Option (Grid 12) := box13233_10_gram16_rightRows.map Grid.ofRows
private theorem box13233_10_gram16_right_eq : splitChild? row13233Orientation.signs box13233_10_gram14_right 0 0 8 10 (-53691816464268) true = box13233_10_gram16_right := by decide +kernel

private def box13233_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_10_gram16_left.bind (run row13233Orientation.signs 3 0xa831a38781a4))).map Grid.toRows)
private def box13233_10_gram17_run0 : Option (Grid 12) := box13233_10_gram17_run0Rows.map Grid.ofRows
private theorem box13233_10_gram17_run0_eq : (box13233_10_gram16_left.bind (run row13233Orientation.signs 3 0xa831a38781a4)) = box13233_10_gram17_run0 := by decide +kernel

private theorem box13233_10_gram17_run : box13233_10_gram16_left.bind (run row13233Orientation.signs 3 0xa831a38781a4) = box13233_10_gram17_run0 :=
  box13233_10_gram17_run0_eq

def box13233_10_gram17 : Tree 12 := .close 3 0xa831a38781a4
private theorem box13233_10_gram17_checked : box13233_10_gram17.checkToFrom row13233Orientation.signs (fun _ => false) box13233_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box13233_10_gram17_run (by decide +kernel)

private def box13233_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_10_gram16_right.bind (run row13233Orientation.signs 2 0x84baa387))).map Grid.toRows)
private def box13233_10_gram18_run0 : Option (Grid 12) := box13233_10_gram18_run0Rows.map Grid.ofRows
private theorem box13233_10_gram18_run0_eq : (box13233_10_gram16_right.bind (run row13233Orientation.signs 2 0x84baa387)) = box13233_10_gram18_run0 := by decide +kernel

private theorem box13233_10_gram18_run : box13233_10_gram16_right.bind (run row13233Orientation.signs 2 0x84baa387) = box13233_10_gram18_run0 :=
  box13233_10_gram18_run0_eq

private def box13233_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_10_gram18_run0 0 0 4 8 (137342854458510) false).map Grid.toRows)
private def box13233_10_gram18_left : Option (Grid 12) := box13233_10_gram18_leftRows.map Grid.ofRows
private theorem box13233_10_gram18_left_eq : splitChild? row13233Orientation.signs box13233_10_gram18_run0 0 0 4 8 (137342854458510) false = box13233_10_gram18_left := by decide +kernel

private def box13233_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_10_gram18_run0 0 0 4 8 (137342854458510) true).map Grid.toRows)
private def box13233_10_gram18_right : Option (Grid 12) := box13233_10_gram18_rightRows.map Grid.ofRows
private theorem box13233_10_gram18_right_eq : splitChild? row13233Orientation.signs box13233_10_gram18_run0 0 0 4 8 (137342854458510) true = box13233_10_gram18_right := by decide +kernel

private theorem box13233_10_gram19_run : box13233_10_gram18_left.bind (run row13233Orientation.signs 0 0x0) = box13233_10_gram18_left :=
  run_from_zero row13233Orientation.signs 0 box13233_10_gram18_left

private def box13233_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_10_gram18_left 0 0 8 10 (-39048767664259) false).map Grid.toRows)
private def box13233_10_gram19_left : Option (Grid 12) := box13233_10_gram19_leftRows.map Grid.ofRows
private theorem box13233_10_gram19_left_eq : splitChild? row13233Orientation.signs box13233_10_gram18_left 0 0 8 10 (-39048767664259) false = box13233_10_gram19_left := by decide +kernel

private def box13233_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_10_gram18_left 0 0 8 10 (-39048767664259) true).map Grid.toRows)
private def box13233_10_gram19_right : Option (Grid 12) := box13233_10_gram19_rightRows.map Grid.ofRows
private theorem box13233_10_gram19_right_eq : splitChild? row13233Orientation.signs box13233_10_gram18_left 0 0 8 10 (-39048767664259) true = box13233_10_gram19_right := by decide +kernel

private def box13233_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_10_gram19_left.bind (run row13233Orientation.signs 3 0xa831a38781a4))).map Grid.toRows)
private def box13233_10_gram20_run0 : Option (Grid 12) := box13233_10_gram20_run0Rows.map Grid.ofRows
private theorem box13233_10_gram20_run0_eq : (box13233_10_gram19_left.bind (run row13233Orientation.signs 3 0xa831a38781a4)) = box13233_10_gram20_run0 := by decide +kernel

private theorem box13233_10_gram20_run : box13233_10_gram19_left.bind (run row13233Orientation.signs 3 0xa831a38781a4) = box13233_10_gram20_run0 :=
  box13233_10_gram20_run0_eq

def box13233_10_gram20 : Tree 12 := .close 3 0xa831a38781a4
private theorem box13233_10_gram20_checked : box13233_10_gram20.checkToFrom row13233Orientation.signs (fun _ => false) box13233_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box13233_10_gram20_run (by decide +kernel)

private def box13233_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_10_gram19_right.bind (run row13233Orientation.signs 1 0xa387))).map Grid.toRows)
private def box13233_10_gram21_run0 : Option (Grid 12) := box13233_10_gram21_run0Rows.map Grid.ofRows
private theorem box13233_10_gram21_run0_eq : (box13233_10_gram19_right.bind (run row13233Orientation.signs 1 0xa387)) = box13233_10_gram21_run0 := by decide +kernel

private theorem box13233_10_gram21_run : box13233_10_gram19_right.bind (run row13233Orientation.signs 1 0xa387) = box13233_10_gram21_run0 :=
  box13233_10_gram21_run0_eq

private def box13233_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_10_gram21_run0 0 0 4 8 (125393215834169) false).map Grid.toRows)
private def box13233_10_gram21_left : Option (Grid 12) := box13233_10_gram21_leftRows.map Grid.ofRows
private theorem box13233_10_gram21_left_eq : splitChild? row13233Orientation.signs box13233_10_gram21_run0 0 0 4 8 (125393215834169) false = box13233_10_gram21_left := by decide +kernel

private def box13233_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_10_gram21_run0 0 0 4 8 (125393215834169) true).map Grid.toRows)
private def box13233_10_gram21_right : Option (Grid 12) := box13233_10_gram21_rightRows.map Grid.ofRows
private theorem box13233_10_gram21_right_eq : splitChild? row13233Orientation.signs box13233_10_gram21_run0 0 0 4 8 (125393215834169) true = box13233_10_gram21_right := by decide +kernel

private def box13233_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_10_gram21_left.bind (run row13233Orientation.signs 18 0xa94090a6a096a0849084608480434031431086b9a0419041403164a943a8b9a4b8a4a984))).map Grid.toRows)
private def box13233_10_gram22_run0 : Option (Grid 12) := box13233_10_gram22_run0Rows.map Grid.ofRows
private theorem box13233_10_gram22_run0_eq : (box13233_10_gram21_left.bind (run row13233Orientation.signs 18 0xa94090a6a096a0849084608480434031431086b9a0419041403164a943a8b9a4b8a4a984)) = box13233_10_gram22_run0 := by decide +kernel

private theorem box13233_10_gram22_run : box13233_10_gram21_left.bind (run row13233Orientation.signs 18 0xa94090a6a096a0849084608480434031431086b9a0419041403164a943a8b9a4b8a4a984) = box13233_10_gram22_run0 :=
  box13233_10_gram22_run0_eq

def box13233_10_gram22 : Tree 12 := .close 18 0xa94090a6a096a0849084608480434031431086b9a0419041403164a943a8b9a4b8a4a984
private theorem box13233_10_gram22_checked : box13233_10_gram22.checkToFrom row13233Orientation.signs (fun _ => false) box13233_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box13233_10_gram22_run (by decide +kernel)

private def box13233_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_10_gram21_right.bind (run row13233Orientation.signs 32 0x216021306120321061a860a82197a08672859184618481a380a37183814372a1a03182a081a021a06130431086b9b6a864a863a872a8a29682969286a086a0846084a041403186b964a943a892a64385b9a4b8a4a9847584))).map Grid.toRows)
private def box13233_10_gram23_run0 : Option (Grid 12) := box13233_10_gram23_run0Rows.map Grid.ofRows
private theorem box13233_10_gram23_run0_eq : (box13233_10_gram21_right.bind (run row13233Orientation.signs 32 0x216021306120321061a860a82197a08672859184618481a380a37183814372a1a03182a081a021a06130431086b9b6a864a863a872a8a29682969286a086a0846084a041403186b964a943a892a64385b9a4b8a4a9847584)) = box13233_10_gram23_run0 := by decide +kernel

private def box13233_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_10_gram23_run0.bind (run row13233Orientation.signs 12 0x216021306120321061a860a82197a08672859184618481a3))).map Grid.toRows)
private def box13233_10_gram23_run32 : Option (Grid 12) := box13233_10_gram23_run32Rows.map Grid.ofRows
private theorem box13233_10_gram23_run32_eq : (box13233_10_gram23_run0.bind (run row13233Orientation.signs 12 0x216021306120321061a860a82197a08672859184618481a3)) = box13233_10_gram23_run32 := by decide +kernel

private theorem box13233_10_gram23_run : box13233_10_gram21_right.bind (run row13233Orientation.signs 44 0x216021306120321061a860a82197a08672859184618481a380a37183814372a1a03182a081a021a06130431086b9b6a864a863a872a8a29682969286a086a0846084a041403186b964a943a892a64385b9a4b8a4a9847584) = box13233_10_gram23_run32 :=
  run_from_eq row13233Orientation.signs 32 12 0x216021306120321061a860a82197a08672859184618481a380a37183814372a1a03182a081a021a06130431086b9b6a864a863a872a8a29682969286a086a0846084a041403186b964a943a892a64385b9a4b8a4a9847584 box13233_10_gram23_run0_eq (box13233_10_gram23_run32_eq)

def box13233_10_gram23 : Tree 12 := .close 44 0x216021306120321061a860a82197a08672859184618481a380a37183814372a1a03182a081a021a06130431086b9b6a864a863a872a8a29682969286a086a0846084a041403186b964a943a892a64385b9a4b8a4a9847584
private theorem box13233_10_gram23_checked : box13233_10_gram23.checkToFrom row13233Orientation.signs (fun _ => false) box13233_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box13233_10_gram23_run (by decide +kernel)

def box13233_10_gram21 : Tree 12 := .split 1 0xa387 4 8 (125393215834169) box13233_10_gram22 box13233_10_gram23
private theorem box13233_10_gram21_checked : box13233_10_gram21.checkToFrom row13233Orientation.signs (fun _ => false) box13233_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box13233_10_gram21_run box13233_10_gram21_left_eq box13233_10_gram21_right_eq box13233_10_gram22_checked box13233_10_gram23_checked

def box13233_10_gram19 : Tree 12 := .split 0 0x0 8 10 (-39048767664259) box13233_10_gram20 box13233_10_gram21
private theorem box13233_10_gram19_checked : box13233_10_gram19.checkToFrom row13233Orientation.signs (fun _ => false) box13233_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box13233_10_gram19_run box13233_10_gram19_left_eq box13233_10_gram19_right_eq box13233_10_gram20_checked box13233_10_gram21_checked

private def box13233_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_10_gram18_right.bind (run row13233Orientation.signs 32 0x3210219792a632a6a2857285a5b4a3548254a971425021304310321054ba63b9b3a5a5b4b9a493845384508471835043a941b3414031431054ba4385a5b4918481a381434031431054ba42a84385a5b44031431054ba63984385a5b493844031b1a754874387b385438581a4b894a984b784a5847584))).map Grid.toRows)
private def box13233_10_gram24_run0 : Option (Grid 12) := box13233_10_gram24_run0Rows.map Grid.ofRows
private theorem box13233_10_gram24_run0_eq : (box13233_10_gram18_right.bind (run row13233Orientation.signs 32 0x3210219792a632a6a2857285a5b4a3548254a971425021304310321054ba63b9b3a5a5b4b9a493845384508471835043a941b3414031431054ba4385a5b4918481a381434031431054ba42a84385a5b44031431054ba63984385a5b493844031b1a754874387b385438581a4b894a984b784a5847584)) = box13233_10_gram24_run0 := by decide +kernel

private def box13233_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_10_gram24_run0.bind (run row13233Orientation.signs 27 0x3210219792a632a6a2857285a5b4a3548254a971425021304310321054ba63b9b3a5a5b4b9a493845384508471835043a941b3414031))).map Grid.toRows)
private def box13233_10_gram24_run32 : Option (Grid 12) := box13233_10_gram24_run32Rows.map Grid.ofRows
private theorem box13233_10_gram24_run32_eq : (box13233_10_gram24_run0.bind (run row13233Orientation.signs 27 0x3210219792a632a6a2857285a5b4a3548254a971425021304310321054ba63b9b3a5a5b4b9a493845384508471835043a941b3414031)) = box13233_10_gram24_run32 := by decide +kernel

private theorem box13233_10_gram24_run : box13233_10_gram18_right.bind (run row13233Orientation.signs 59 0x3210219792a632a6a2857285a5b4a3548254a971425021304310321054ba63b9b3a5a5b4b9a493845384508471835043a941b3414031431054ba4385a5b4918481a381434031431054ba42a84385a5b44031431054ba63984385a5b493844031b1a754874387b385438581a4b894a984b784a5847584) = box13233_10_gram24_run32 :=
  run_from_eq row13233Orientation.signs 32 27 0x3210219792a632a6a2857285a5b4a3548254a971425021304310321054ba63b9b3a5a5b4b9a493845384508471835043a941b3414031431054ba4385a5b4918481a381434031431054ba42a84385a5b44031431054ba63984385a5b493844031b1a754874387b385438581a4b894a984b784a5847584 box13233_10_gram24_run0_eq (box13233_10_gram24_run32_eq)

def box13233_10_gram24 : Tree 12 := .close 59 0x3210219792a632a6a2857285a5b4a3548254a971425021304310321054ba63b9b3a5a5b4b9a493845384508471835043a941b3414031431054ba4385a5b4918481a381434031431054ba42a84385a5b44031431054ba63984385a5b493844031b1a754874387b385438581a4b894a984b784a5847584
private theorem box13233_10_gram24_checked : box13233_10_gram24.checkToFrom row13233Orientation.signs (fun _ => false) box13233_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box13233_10_gram24_run (by decide +kernel)

def box13233_10_gram18 : Tree 12 := .split 2 0x84baa387 4 8 (137342854458510) box13233_10_gram19 box13233_10_gram24
private theorem box13233_10_gram18_checked : box13233_10_gram18.checkToFrom row13233Orientation.signs (fun _ => false) box13233_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box13233_10_gram18_run box13233_10_gram18_left_eq box13233_10_gram18_right_eq box13233_10_gram19_checked box13233_10_gram24_checked

def box13233_10_gram16 : Tree 12 := .split 0 0x0 8 10 (-53691816464268) box13233_10_gram17 box13233_10_gram18
private theorem box13233_10_gram16_checked : box13233_10_gram16.checkToFrom row13233Orientation.signs (fun _ => false) box13233_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box13233_10_gram16_run box13233_10_gram16_left_eq box13233_10_gram16_right_eq box13233_10_gram17_checked box13233_10_gram18_checked

def box13233_10_gram14 : Tree 12 := .split 1 0x5487 8 10 (-82977914064285) box13233_10_gram15 box13233_10_gram16
private theorem box13233_10_gram14_checked : box13233_10_gram14.checkToFrom row13233Orientation.signs (fun _ => false) box13233_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box13233_10_gram14_run box13233_10_gram14_left_eq box13233_10_gram14_right_eq box13233_10_gram15_checked box13233_10_gram16_checked

def box13233_10_gram0 : Tree 12 := .split 4 0x21303210a9b69174 4 8 (113443577209828) box13233_10_gram1 box13233_10_gram14
private theorem box13233_10_gram0_checked : box13233_10_gram0.checkToFrom row13233Orientation.signs (fun _ => false) box13233_10_start = true :=
  Tree.checkToFrom_split_eq box13233_10_gram0_run box13233_10_gram0_left_eq box13233_10_gram0_right_eq box13233_10_gram1_checked box13233_10_gram14_checked

def box13233_10 : CoherenceTree 12 := .box box13233_10_gram0

theorem box13233_10_checked : box13233_10.withAngles row13233Pattern row13233Orientation.signs row13233Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13233Pattern) (s := row13233Orientation.signs) (cuts := row13233Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box13233_10_gram0)
    box13233_10_start_eq box13233_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
