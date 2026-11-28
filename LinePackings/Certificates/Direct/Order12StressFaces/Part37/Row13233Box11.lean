module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13233 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13233_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13233Pattern row13233Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box13233_11_start : Option (Grid 12) := box13233_11_startRows.map Grid.ofRows
private theorem box13233_11_start_eq : (some (angleStart row13233Pattern row13233Cuts (207851678114774, 208221114021707))) = box13233_11_start := by decide +kernel

private def box13233_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_11_start.bind (run row13233Orientation.signs 6 0x2130321021303210a9b69174))).map Grid.toRows)
private def box13233_11_gram0_run0 : Option (Grid 12) := box13233_11_gram0_run0Rows.map Grid.ofRows
private theorem box13233_11_gram0_run0_eq : (box13233_11_start.bind (run row13233Orientation.signs 6 0x2130321021303210a9b69174)) = box13233_11_gram0_run0 := by decide +kernel

private theorem box13233_11_gram0_run : box13233_11_start.bind (run row13233Orientation.signs 6 0x2130321021303210a9b69174) = box13233_11_gram0_run0 :=
  box13233_11_gram0_run0_eq

private def box13233_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_11_gram0_run0 0 0 4 8 (113166386034491) false).map Grid.toRows)
private def box13233_11_gram0_left : Option (Grid 12) := box13233_11_gram0_leftRows.map Grid.ofRows
private theorem box13233_11_gram0_left_eq : splitChild? row13233Orientation.signs box13233_11_gram0_run0 0 0 4 8 (113166386034491) false = box13233_11_gram0_left := by decide +kernel

private def box13233_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_11_gram0_run0 0 0 4 8 (113166386034491) true).map Grid.toRows)
private def box13233_11_gram0_right : Option (Grid 12) := box13233_11_gram0_rightRows.map Grid.ofRows
private theorem box13233_11_gram0_right_eq : splitChild? row13233Orientation.signs box13233_11_gram0_run0 0 0 4 8 (113166386034491) true = box13233_11_gram0_right := by decide +kernel

private def box13233_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_11_gram0_left.bind (run row13233Orientation.signs 1 0x8194))).map Grid.toRows)
private def box13233_11_gram1_run0 : Option (Grid 12) := box13233_11_gram1_run0Rows.map Grid.ofRows
private theorem box13233_11_gram1_run0_eq : (box13233_11_gram0_left.bind (run row13233Orientation.signs 1 0x8194)) = box13233_11_gram1_run0 := by decide +kernel

private theorem box13233_11_gram1_run : box13233_11_gram0_left.bind (run row13233Orientation.signs 1 0x8194) = box13233_11_gram1_run0 :=
  box13233_11_gram1_run0_eq

private def box13233_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_11_gram1_run0 0 0 8 10 (-104621508048947) false).map Grid.toRows)
private def box13233_11_gram1_left : Option (Grid 12) := box13233_11_gram1_leftRows.map Grid.ofRows
private theorem box13233_11_gram1_left_eq : splitChild? row13233Orientation.signs box13233_11_gram1_run0 0 0 8 10 (-104621508048947) false = box13233_11_gram1_left := by decide +kernel

private def box13233_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_11_gram1_run0 0 0 8 10 (-104621508048947) true).map Grid.toRows)
private def box13233_11_gram1_right : Option (Grid 12) := box13233_11_gram1_rightRows.map Grid.ofRows
private theorem box13233_11_gram1_right_eq : splitChild? row13233Orientation.signs box13233_11_gram1_run0 0 0 8 10 (-104621508048947) true = box13233_11_gram1_right := by decide +kernel

private def box13233_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_11_gram1_left.bind (run row13233Orientation.signs 1 0x83a7))).map Grid.toRows)
private def box13233_11_gram2_run0 : Option (Grid 12) := box13233_11_gram2_run0Rows.map Grid.ofRows
private theorem box13233_11_gram2_run0_eq : (box13233_11_gram1_left.bind (run row13233Orientation.signs 1 0x83a7)) = box13233_11_gram2_run0 := by decide +kernel

private theorem box13233_11_gram2_run : box13233_11_gram1_left.bind (run row13233Orientation.signs 1 0x83a7) = box13233_11_gram2_run0 :=
  box13233_11_gram2_run0_eq

def box13233_11_gram2 : Tree 12 := .close 1 0x83a7
private theorem box13233_11_gram2_checked : box13233_11_gram2.checkToFrom row13233Orientation.signs (fun _ => false) box13233_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box13233_11_gram2_run (by decide +kernel)

private theorem box13233_11_gram3_run : box13233_11_gram1_right.bind (run row13233Orientation.signs 0 0x0) = box13233_11_gram1_right :=
  run_from_zero row13233Orientation.signs 0 box13233_11_gram1_right

private def box13233_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_11_gram1_right 0 0 4 8 (69331178219794) false).map Grid.toRows)
private def box13233_11_gram3_left : Option (Grid 12) := box13233_11_gram3_leftRows.map Grid.ofRows
private theorem box13233_11_gram3_left_eq : splitChild? row13233Orientation.signs box13233_11_gram1_right 0 0 4 8 (69331178219794) false = box13233_11_gram3_left := by decide +kernel

private def box13233_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_11_gram1_right 0 0 4 8 (69331178219794) true).map Grid.toRows)
private def box13233_11_gram3_right : Option (Grid 12) := box13233_11_gram3_rightRows.map Grid.ofRows
private theorem box13233_11_gram3_right_eq : splitChild? row13233Orientation.signs box13233_11_gram1_right 0 0 4 8 (69331178219794) true = box13233_11_gram3_right := by decide +kernel

private def box13233_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_11_gram3_left.bind (run row13233Orientation.signs 7 0x8374748343104031431040314387))).map Grid.toRows)
private def box13233_11_gram4_run0 : Option (Grid 12) := box13233_11_gram4_run0Rows.map Grid.ofRows
private theorem box13233_11_gram4_run0_eq : (box13233_11_gram3_left.bind (run row13233Orientation.signs 7 0x8374748343104031431040314387)) = box13233_11_gram4_run0 := by decide +kernel

private theorem box13233_11_gram4_run : box13233_11_gram3_left.bind (run row13233Orientation.signs 7 0x8374748343104031431040314387) = box13233_11_gram4_run0 :=
  box13233_11_gram4_run0_eq

def box13233_11_gram4 : Tree 12 := .close 7 0x8374748343104031431040314387
private theorem box13233_11_gram4_checked : box13233_11_gram4.checkToFrom row13233Orientation.signs (fun _ => false) box13233_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box13233_11_gram4_run (by decide +kernel)

private def box13233_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_11_gram3_right.bind (run row13233Orientation.signs 3 0x904140314387))).map Grid.toRows)
private def box13233_11_gram5_run0 : Option (Grid 12) := box13233_11_gram5_run0Rows.map Grid.ofRows
private theorem box13233_11_gram5_run0_eq : (box13233_11_gram3_right.bind (run row13233Orientation.signs 3 0x904140314387)) = box13233_11_gram5_run0 := by decide +kernel

private theorem box13233_11_gram5_run : box13233_11_gram3_right.bind (run row13233Orientation.signs 3 0x904140314387) = box13233_11_gram5_run0 :=
  box13233_11_gram5_run0_eq

private def box13233_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_11_gram5_run0 0 0 8 10 (-65058739227023) false).map Grid.toRows)
private def box13233_11_gram5_left : Option (Grid 12) := box13233_11_gram5_leftRows.map Grid.ofRows
private theorem box13233_11_gram5_left_eq : splitChild? row13233Orientation.signs box13233_11_gram5_run0 0 0 8 10 (-65058739227023) false = box13233_11_gram5_left := by decide +kernel

private def box13233_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_11_gram5_run0 0 0 8 10 (-65058739227023) true).map Grid.toRows)
private def box13233_11_gram5_right : Option (Grid 12) := box13233_11_gram5_rightRows.map Grid.ofRows
private theorem box13233_11_gram5_right_eq : splitChild? row13233Orientation.signs box13233_11_gram5_run0 0 0 8 10 (-65058739227023) true = box13233_11_gram5_right := by decide +kernel

private def box13233_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_11_gram5_left.bind (run row13233Orientation.signs 4 0x804181a781a3a387))).map Grid.toRows)
private def box13233_11_gram6_run0 : Option (Grid 12) := box13233_11_gram6_run0Rows.map Grid.ofRows
private theorem box13233_11_gram6_run0_eq : (box13233_11_gram5_left.bind (run row13233Orientation.signs 4 0x804181a781a3a387)) = box13233_11_gram6_run0 := by decide +kernel

private theorem box13233_11_gram6_run : box13233_11_gram5_left.bind (run row13233Orientation.signs 4 0x804181a781a3a387) = box13233_11_gram6_run0 :=
  box13233_11_gram6_run0_eq

def box13233_11_gram6 : Tree 12 := .close 4 0x804181a781a3a387
private theorem box13233_11_gram6_checked : box13233_11_gram6.checkToFrom row13233Orientation.signs (fun _ => false) box13233_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box13233_11_gram6_run (by decide +kernel)

private def box13233_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_11_gram5_right.bind (run row13233Orientation.signs 6 0x431040314310a04140314310))).map Grid.toRows)
private def box13233_11_gram7_run0 : Option (Grid 12) := box13233_11_gram7_run0Rows.map Grid.ofRows
private theorem box13233_11_gram7_run0_eq : (box13233_11_gram5_right.bind (run row13233Orientation.signs 6 0x431040314310a04140314310)) = box13233_11_gram7_run0 := by decide +kernel

private theorem box13233_11_gram7_run : box13233_11_gram5_right.bind (run row13233Orientation.signs 6 0x431040314310a04140314310) = box13233_11_gram7_run0 :=
  box13233_11_gram7_run0_eq

private def box13233_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_11_gram7_run0 0 0 4 8 (91248782127142) false).map Grid.toRows)
private def box13233_11_gram7_left : Option (Grid 12) := box13233_11_gram7_leftRows.map Grid.ofRows
private theorem box13233_11_gram7_left_eq : splitChild? row13233Orientation.signs box13233_11_gram7_run0 0 0 4 8 (91248782127142) false = box13233_11_gram7_left := by decide +kernel

private def box13233_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_11_gram7_run0 0 0 4 8 (91248782127142) true).map Grid.toRows)
private def box13233_11_gram7_right : Option (Grid 12) := box13233_11_gram7_rightRows.map Grid.ofRows
private theorem box13233_11_gram7_right_eq : splitChild? row13233Orientation.signs box13233_11_gram7_run0 0 0 4 8 (91248782127142) true = box13233_11_gram7_right := by decide +kernel

private def box13233_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_11_gram7_left.bind (run row13233Orientation.signs 32 0xa096a0b4a9849084a974a874b07474838473807370434031a940431060b9b0a74387b7a490847084a074748380737043403143104387a08470847483403143104031b7a84387b8a4))).map Grid.toRows)
private def box13233_11_gram8_run0 : Option (Grid 12) := box13233_11_gram8_run0Rows.map Grid.ofRows
private theorem box13233_11_gram8_run0_eq : (box13233_11_gram7_left.bind (run row13233Orientation.signs 32 0xa096a0b4a9849084a974a874b07474838473807370434031a940431060b9b0a74387b7a490847084a074748380737043403143104387a08470847483403143104031b7a84387b8a4)) = box13233_11_gram8_run0 := by decide +kernel

private def box13233_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_11_gram8_run0.bind (run row13233Orientation.signs 4 0xa096a0b4a9849084))).map Grid.toRows)
private def box13233_11_gram8_run32 : Option (Grid 12) := box13233_11_gram8_run32Rows.map Grid.ofRows
private theorem box13233_11_gram8_run32_eq : (box13233_11_gram8_run0.bind (run row13233Orientation.signs 4 0xa096a0b4a9849084)) = box13233_11_gram8_run32 := by decide +kernel

private theorem box13233_11_gram8_run : box13233_11_gram7_left.bind (run row13233Orientation.signs 36 0xa096a0b4a9849084a974a874b07474838473807370434031a940431060b9b0a74387b7a490847084a074748380737043403143104387a08470847483403143104031b7a84387b8a4) = box13233_11_gram8_run32 :=
  run_from_eq row13233Orientation.signs 32 4 0xa096a0b4a9849084a974a874b07474838473807370434031a940431060b9b0a74387b7a490847084a074748380737043403143104387a08470847483403143104031b7a84387b8a4 box13233_11_gram8_run0_eq (box13233_11_gram8_run32_eq)

def box13233_11_gram8 : Tree 12 := .close 36 0xa096a0b4a9849084a974a874b07474838473807370434031a940431060b9b0a74387b7a490847084a074748380737043403143104387a08470847483403143104031b7a84387b8a4
private theorem box13233_11_gram8_checked : box13233_11_gram8.checkToFrom row13233Orientation.signs (fun _ => false) box13233_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box13233_11_gram8_run (by decide +kernel)

private def box13233_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_11_gram7_right.bind (run row13233Orientation.signs 1 0x64a8))).map Grid.toRows)
private def box13233_11_gram9_run0 : Option (Grid 12) := box13233_11_gram9_run0Rows.map Grid.ofRows
private theorem box13233_11_gram9_run0_eq : (box13233_11_gram7_right.bind (run row13233Orientation.signs 1 0x64a8)) = box13233_11_gram9_run0 := by decide +kernel

private theorem box13233_11_gram9_run : box13233_11_gram7_right.bind (run row13233Orientation.signs 1 0x64a8) = box13233_11_gram9_run0 :=
  box13233_11_gram9_run0_eq

private def box13233_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_11_gram9_run0 0 0 8 10 (-45277354816061) false).map Grid.toRows)
private def box13233_11_gram9_left : Option (Grid 12) := box13233_11_gram9_leftRows.map Grid.ofRows
private theorem box13233_11_gram9_left_eq : splitChild? row13233Orientation.signs box13233_11_gram9_run0 0 0 8 10 (-45277354816061) false = box13233_11_gram9_left := by decide +kernel

private def box13233_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_11_gram9_run0 0 0 8 10 (-45277354816061) true).map Grid.toRows)
private def box13233_11_gram9_right : Option (Grid 12) := box13233_11_gram9_rightRows.map Grid.ofRows
private theorem box13233_11_gram9_right_eq : splitChild? row13233Orientation.signs box13233_11_gram9_run0 0 0 8 10 (-45277354816061) true = box13233_11_gram9_right := by decide +kernel

private def box13233_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_11_gram9_left.bind (run row13233Orientation.signs 3 0x304143a8a387))).map Grid.toRows)
private def box13233_11_gram10_run0 : Option (Grid 12) := box13233_11_gram10_run0Rows.map Grid.ofRows
private theorem box13233_11_gram10_run0_eq : (box13233_11_gram9_left.bind (run row13233Orientation.signs 3 0x304143a8a387)) = box13233_11_gram10_run0 := by decide +kernel

private theorem box13233_11_gram10_run : box13233_11_gram9_left.bind (run row13233Orientation.signs 3 0x304143a8a387) = box13233_11_gram10_run0 :=
  box13233_11_gram10_run0_eq

def box13233_11_gram10 : Tree 12 := .close 3 0x304143a8a387
private theorem box13233_11_gram10_checked : box13233_11_gram10.checkToFrom row13233Orientation.signs (fun _ => false) box13233_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box13233_11_gram10_run (by decide +kernel)

private def box13233_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_11_gram9_right.bind (run row13233Orientation.signs 5 0x40314310403143a8a387))).map Grid.toRows)
private def box13233_11_gram11_run0 : Option (Grid 12) := box13233_11_gram11_run0Rows.map Grid.ofRows
private theorem box13233_11_gram11_run0_eq : (box13233_11_gram9_right.bind (run row13233Orientation.signs 5 0x40314310403143a8a387)) = box13233_11_gram11_run0 := by decide +kernel

private theorem box13233_11_gram11_run : box13233_11_gram9_right.bind (run row13233Orientation.signs 5 0x40314310403143a8a387) = box13233_11_gram11_run0 :=
  box13233_11_gram11_run0_eq

private def box13233_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_11_gram11_run0 0 0 4 8 (102207584080816) false).map Grid.toRows)
private def box13233_11_gram11_left : Option (Grid 12) := box13233_11_gram11_leftRows.map Grid.ofRows
private theorem box13233_11_gram11_left_eq : splitChild? row13233Orientation.signs box13233_11_gram11_run0 0 0 4 8 (102207584080816) false = box13233_11_gram11_left := by decide +kernel

private def box13233_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_11_gram11_run0 0 0 4 8 (102207584080816) true).map Grid.toRows)
private def box13233_11_gram11_right : Option (Grid 12) := box13233_11_gram11_rightRows.map Grid.ofRows
private theorem box13233_11_gram11_right_eq : splitChild? row13233Orientation.signs box13233_11_gram11_run0 0 0 4 8 (102207584080816) true = box13233_11_gram11_right := by decide +kernel

private def box13233_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_11_gram11_left.bind (run row13233Orientation.signs 20 0x43104098438790a6a0846084748380434031431086b964a94387b9a4b8a48694a984748340314310))).map Grid.toRows)
private def box13233_11_gram12_run0 : Option (Grid 12) := box13233_11_gram12_run0Rows.map Grid.ofRows
private theorem box13233_11_gram12_run0_eq : (box13233_11_gram11_left.bind (run row13233Orientation.signs 20 0x43104098438790a6a0846084748380434031431086b964a94387b9a4b8a48694a984748340314310)) = box13233_11_gram12_run0 := by decide +kernel

private theorem box13233_11_gram12_run : box13233_11_gram11_left.bind (run row13233Orientation.signs 20 0x43104098438790a6a0846084748380434031431086b964a94387b9a4b8a48694a984748340314310) = box13233_11_gram12_run0 :=
  box13233_11_gram12_run0_eq

def box13233_11_gram12 : Tree 12 := .close 20 0x43104098438790a6a0846084748380434031431086b964a94387b9a4b8a48694a984748340314310
private theorem box13233_11_gram12_checked : box13233_11_gram12.checkToFrom row13233Orientation.signs (fun _ => false) box13233_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box13233_11_gram12_run (by decide +kernel)

private def box13233_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_11_gram11_right.bind (run row13233Orientation.signs 26 0x409890a6a094809480a34031a310431090a6a096a086a0849084608480434031431086b964a943a8b9a4b8a48694a98440314310))).map Grid.toRows)
private def box13233_11_gram13_run0 : Option (Grid 12) := box13233_11_gram13_run0Rows.map Grid.ofRows
private theorem box13233_11_gram13_run0_eq : (box13233_11_gram11_right.bind (run row13233Orientation.signs 26 0x409890a6a094809480a34031a310431090a6a096a086a0849084608480434031431086b964a943a8b9a4b8a48694a98440314310)) = box13233_11_gram13_run0 := by decide +kernel

private theorem box13233_11_gram13_run : box13233_11_gram11_right.bind (run row13233Orientation.signs 26 0x409890a6a094809480a34031a310431090a6a096a086a0849084608480434031431086b964a943a8b9a4b8a48694a98440314310) = box13233_11_gram13_run0 :=
  box13233_11_gram13_run0_eq

def box13233_11_gram13 : Tree 12 := .close 26 0x409890a6a094809480a34031a310431090a6a096a086a0849084608480434031431086b964a943a8b9a4b8a48694a98440314310
private theorem box13233_11_gram13_checked : box13233_11_gram13.checkToFrom row13233Orientation.signs (fun _ => false) box13233_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box13233_11_gram13_run (by decide +kernel)

def box13233_11_gram11 : Tree 12 := .split 5 0x40314310403143a8a387 4 8 (102207584080816) box13233_11_gram12 box13233_11_gram13
private theorem box13233_11_gram11_checked : box13233_11_gram11.checkToFrom row13233Orientation.signs (fun _ => false) box13233_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box13233_11_gram11_run box13233_11_gram11_left_eq box13233_11_gram11_right_eq box13233_11_gram12_checked box13233_11_gram13_checked

def box13233_11_gram9 : Tree 12 := .split 1 0x64a8 8 10 (-45277354816061) box13233_11_gram10 box13233_11_gram11
private theorem box13233_11_gram9_checked : box13233_11_gram9.checkToFrom row13233Orientation.signs (fun _ => false) box13233_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box13233_11_gram9_run box13233_11_gram9_left_eq box13233_11_gram9_right_eq box13233_11_gram10_checked box13233_11_gram11_checked

def box13233_11_gram7 : Tree 12 := .split 6 0x431040314310a04140314310 4 8 (91248782127142) box13233_11_gram8 box13233_11_gram9
private theorem box13233_11_gram7_checked : box13233_11_gram7.checkToFrom row13233Orientation.signs (fun _ => false) box13233_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box13233_11_gram7_run box13233_11_gram7_left_eq box13233_11_gram7_right_eq box13233_11_gram8_checked box13233_11_gram9_checked

def box13233_11_gram5 : Tree 12 := .split 3 0x904140314387 8 10 (-65058739227023) box13233_11_gram6 box13233_11_gram7
private theorem box13233_11_gram5_checked : box13233_11_gram5.checkToFrom row13233Orientation.signs (fun _ => false) box13233_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box13233_11_gram5_run box13233_11_gram5_left_eq box13233_11_gram5_right_eq box13233_11_gram6_checked box13233_11_gram7_checked

def box13233_11_gram3 : Tree 12 := .split 0 0x0 4 8 (69331178219794) box13233_11_gram4 box13233_11_gram5
private theorem box13233_11_gram3_checked : box13233_11_gram3.checkToFrom row13233Orientation.signs (fun _ => false) box13233_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box13233_11_gram3_run box13233_11_gram3_left_eq box13233_11_gram3_right_eq box13233_11_gram4_checked box13233_11_gram5_checked

def box13233_11_gram1 : Tree 12 := .split 1 0x8194 8 10 (-104621508048947) box13233_11_gram2 box13233_11_gram3
private theorem box13233_11_gram1_checked : box13233_11_gram1.checkToFrom row13233Orientation.signs (fun _ => false) box13233_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box13233_11_gram1_run box13233_11_gram1_left_eq box13233_11_gram1_right_eq box13233_11_gram2_checked box13233_11_gram3_checked

private theorem box13233_11_gram14_run : box13233_11_gram0_right.bind (run row13233Orientation.signs 0 0x0) = box13233_11_gram0_right :=
  run_from_zero row13233Orientation.signs 0 box13233_11_gram0_right

private def box13233_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_11_gram0_right 0 0 8 10 (-83989308891783) false).map Grid.toRows)
private def box13233_11_gram14_left : Option (Grid 12) := box13233_11_gram14_leftRows.map Grid.ofRows
private theorem box13233_11_gram14_left_eq : splitChild? row13233Orientation.signs box13233_11_gram0_right 0 0 8 10 (-83989308891783) false = box13233_11_gram14_left := by decide +kernel

private def box13233_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_11_gram0_right 0 0 8 10 (-83989308891783) true).map Grid.toRows)
private def box13233_11_gram14_right : Option (Grid 12) := box13233_11_gram14_rightRows.map Grid.ofRows
private theorem box13233_11_gram14_right_eq : splitChild? row13233Orientation.signs box13233_11_gram0_right 0 0 8 10 (-83989308891783) true = box13233_11_gram14_right := by decide +kernel

private def box13233_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_11_gram14_left.bind (run row13233Orientation.signs 8 0x918393a1a387a8b4b8a491a481a4a984))).map Grid.toRows)
private def box13233_11_gram15_run0 : Option (Grid 12) := box13233_11_gram15_run0Rows.map Grid.ofRows
private theorem box13233_11_gram15_run0_eq : (box13233_11_gram14_left.bind (run row13233Orientation.signs 8 0x918393a1a387a8b4b8a491a481a4a984)) = box13233_11_gram15_run0 := by decide +kernel

private theorem box13233_11_gram15_run : box13233_11_gram14_left.bind (run row13233Orientation.signs 8 0x918393a1a387a8b4b8a491a481a4a984) = box13233_11_gram15_run0 :=
  box13233_11_gram15_run0_eq

def box13233_11_gram15 : Tree 12 := .close 8 0x918393a1a387a8b4b8a491a481a4a984
private theorem box13233_11_gram15_checked : box13233_11_gram15.checkToFrom row13233Orientation.signs (fun _ => false) box13233_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box13233_11_gram15_run (by decide +kernel)

private theorem box13233_11_gram16_run : box13233_11_gram14_right.bind (run row13233Orientation.signs 0 0x0) = box13233_11_gram14_right :=
  run_from_zero row13233Orientation.signs 0 box13233_11_gram14_right

private def box13233_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_11_gram14_right 0 0 8 10 (-54742639648441) false).map Grid.toRows)
private def box13233_11_gram16_left : Option (Grid 12) := box13233_11_gram16_leftRows.map Grid.ofRows
private theorem box13233_11_gram16_left_eq : splitChild? row13233Orientation.signs box13233_11_gram14_right 0 0 8 10 (-54742639648441) false = box13233_11_gram16_left := by decide +kernel

private def box13233_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_11_gram14_right 0 0 8 10 (-54742639648441) true).map Grid.toRows)
private def box13233_11_gram16_right : Option (Grid 12) := box13233_11_gram16_rightRows.map Grid.ofRows
private theorem box13233_11_gram16_right_eq : splitChild? row13233Orientation.signs box13233_11_gram14_right 0 0 8 10 (-54742639648441) true = box13233_11_gram16_right := by decide +kernel

private def box13233_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_11_gram16_left.bind (run row13233Orientation.signs 3 0xa831a38781a4))).map Grid.toRows)
private def box13233_11_gram17_run0 : Option (Grid 12) := box13233_11_gram17_run0Rows.map Grid.ofRows
private theorem box13233_11_gram17_run0_eq : (box13233_11_gram16_left.bind (run row13233Orientation.signs 3 0xa831a38781a4)) = box13233_11_gram17_run0 := by decide +kernel

private theorem box13233_11_gram17_run : box13233_11_gram16_left.bind (run row13233Orientation.signs 3 0xa831a38781a4) = box13233_11_gram17_run0 :=
  box13233_11_gram17_run0_eq

def box13233_11_gram17 : Tree 12 := .close 3 0xa831a38781a4
private theorem box13233_11_gram17_checked : box13233_11_gram17.checkToFrom row13233Orientation.signs (fun _ => false) box13233_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box13233_11_gram17_run (by decide +kernel)

private def box13233_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_11_gram16_right.bind (run row13233Orientation.signs 2 0x84baa387))).map Grid.toRows)
private def box13233_11_gram18_run0 : Option (Grid 12) := box13233_11_gram18_run0Rows.map Grid.ofRows
private theorem box13233_11_gram18_run0_eq : (box13233_11_gram16_right.bind (run row13233Orientation.signs 2 0x84baa387)) = box13233_11_gram18_run0 := by decide +kernel

private theorem box13233_11_gram18_run : box13233_11_gram16_right.bind (run row13233Orientation.signs 2 0x84baa387) = box13233_11_gram18_run0 :=
  box13233_11_gram18_run0_eq

private def box13233_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_11_gram18_run0 0 0 4 8 (136508272476668) false).map Grid.toRows)
private def box13233_11_gram18_left : Option (Grid 12) := box13233_11_gram18_leftRows.map Grid.ofRows
private theorem box13233_11_gram18_left_eq : splitChild? row13233Orientation.signs box13233_11_gram18_run0 0 0 4 8 (136508272476668) false = box13233_11_gram18_left := by decide +kernel

private def box13233_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_11_gram18_run0 0 0 4 8 (136508272476668) true).map Grid.toRows)
private def box13233_11_gram18_right : Option (Grid 12) := box13233_11_gram18_rightRows.map Grid.ofRows
private theorem box13233_11_gram18_right_eq : splitChild? row13233Orientation.signs box13233_11_gram18_run0 0 0 4 8 (136508272476668) true = box13233_11_gram18_right := by decide +kernel

private theorem box13233_11_gram19_run : box13233_11_gram18_left.bind (run row13233Orientation.signs 0 0x0) = box13233_11_gram18_left :=
  run_from_zero row13233Orientation.signs 0 box13233_11_gram18_left

private def box13233_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_11_gram18_left 0 0 8 10 (-40119305026770) false).map Grid.toRows)
private def box13233_11_gram19_left : Option (Grid 12) := box13233_11_gram19_leftRows.map Grid.ofRows
private theorem box13233_11_gram19_left_eq : splitChild? row13233Orientation.signs box13233_11_gram18_left 0 0 8 10 (-40119305026770) false = box13233_11_gram19_left := by decide +kernel

private def box13233_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_11_gram18_left 0 0 8 10 (-40119305026770) true).map Grid.toRows)
private def box13233_11_gram19_right : Option (Grid 12) := box13233_11_gram19_rightRows.map Grid.ofRows
private theorem box13233_11_gram19_right_eq : splitChild? row13233Orientation.signs box13233_11_gram18_left 0 0 8 10 (-40119305026770) true = box13233_11_gram19_right := by decide +kernel

private def box13233_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_11_gram19_left.bind (run row13233Orientation.signs 3 0xa831a38781a4))).map Grid.toRows)
private def box13233_11_gram20_run0 : Option (Grid 12) := box13233_11_gram20_run0Rows.map Grid.ofRows
private theorem box13233_11_gram20_run0_eq : (box13233_11_gram19_left.bind (run row13233Orientation.signs 3 0xa831a38781a4)) = box13233_11_gram20_run0 := by decide +kernel

private theorem box13233_11_gram20_run : box13233_11_gram19_left.bind (run row13233Orientation.signs 3 0xa831a38781a4) = box13233_11_gram20_run0 :=
  box13233_11_gram20_run0_eq

def box13233_11_gram20 : Tree 12 := .close 3 0xa831a38781a4
private theorem box13233_11_gram20_checked : box13233_11_gram20.checkToFrom row13233Orientation.signs (fun _ => false) box13233_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box13233_11_gram20_run (by decide +kernel)

private def box13233_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_11_gram19_right.bind (run row13233Orientation.signs 3 0x54a8a587a387))).map Grid.toRows)
private def box13233_11_gram21_run0 : Option (Grid 12) := box13233_11_gram21_run0Rows.map Grid.ofRows
private theorem box13233_11_gram21_run0_eq : (box13233_11_gram19_right.bind (run row13233Orientation.signs 3 0x54a8a587a387)) = box13233_11_gram21_run0 := by decide +kernel

private theorem box13233_11_gram21_run : box13233_11_gram19_right.bind (run row13233Orientation.signs 3 0x54a8a587a387) = box13233_11_gram21_run0 :=
  box13233_11_gram21_run0_eq

private def box13233_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_11_gram21_run0 0 0 4 8 (124837329255579) false).map Grid.toRows)
private def box13233_11_gram21_left : Option (Grid 12) := box13233_11_gram21_leftRows.map Grid.ofRows
private theorem box13233_11_gram21_left_eq : splitChild? row13233Orientation.signs box13233_11_gram21_run0 0 0 4 8 (124837329255579) false = box13233_11_gram21_left := by decide +kernel

private def box13233_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_11_gram21_run0 0 0 4 8 (124837329255579) true).map Grid.toRows)
private def box13233_11_gram21_right : Option (Grid 12) := box13233_11_gram21_rightRows.map Grid.ofRows
private theorem box13233_11_gram21_right_eq : splitChild? row13233Orientation.signs box13233_11_gram21_run0 0 0 4 8 (124837329255579) true = box13233_11_gram21_right := by decide +kernel

private def box13233_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_11_gram21_left.bind (run row13233Orientation.signs 32 0xa35232a1a29192a091a0a940a1302130a310321021a990a6a0969184a084908481a381438043403192a04310a2969286a086a08490846084a0419041403186b964a9a5b843a892a6b9a4b8a4a984))).map Grid.toRows)
private def box13233_11_gram22_run0 : Option (Grid 12) := box13233_11_gram22_run0Rows.map Grid.ofRows
private theorem box13233_11_gram22_run0_eq : (box13233_11_gram21_left.bind (run row13233Orientation.signs 32 0xa35232a1a29192a091a0a940a1302130a310321021a990a6a0969184a084908481a381438043403192a04310a2969286a086a08490846084a0419041403186b964a9a5b843a892a6b9a4b8a4a984)) = box13233_11_gram22_run0 := by decide +kernel

private def box13233_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_11_gram22_run0.bind (run row13233Orientation.signs 7 0xa35232a1a29192a091a0a940a130))).map Grid.toRows)
private def box13233_11_gram22_run32 : Option (Grid 12) := box13233_11_gram22_run32Rows.map Grid.ofRows
private theorem box13233_11_gram22_run32_eq : (box13233_11_gram22_run0.bind (run row13233Orientation.signs 7 0xa35232a1a29192a091a0a940a130)) = box13233_11_gram22_run32 := by decide +kernel

private theorem box13233_11_gram22_run : box13233_11_gram21_left.bind (run row13233Orientation.signs 39 0xa35232a1a29192a091a0a940a1302130a310321021a990a6a0969184a084908481a381438043403192a04310a2969286a086a08490846084a0419041403186b964a9a5b843a892a6b9a4b8a4a984) = box13233_11_gram22_run32 :=
  run_from_eq row13233Orientation.signs 32 7 0xa35232a1a29192a091a0a940a1302130a310321021a990a6a0969184a084908481a381438043403192a04310a2969286a086a08490846084a0419041403186b964a9a5b843a892a6b9a4b8a4a984 box13233_11_gram22_run0_eq (box13233_11_gram22_run32_eq)

def box13233_11_gram22 : Tree 12 := .close 39 0xa35232a1a29192a091a0a940a1302130a310321021a990a6a0969184a084908481a381438043403192a04310a2969286a086a08490846084a0419041403186b964a9a5b843a892a6b9a4b8a4a984
private theorem box13233_11_gram22_checked : box13233_11_gram22.checkToFrom row13233Orientation.signs (fun _ => false) box13233_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box13233_11_gram22_run (by decide +kernel)

private def box13233_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_11_gram21_right.bind (run row13233Orientation.signs 32 0xb35232a1a291a961b3414321a18021306120321021a9b296a29642969286a08691a4b194a1849184618481a380a38143a03182a021a06130431086b9b6a864a863a8a2969286a086a0846084a041403186b964a943a892a64385b9a4b8a481a4a984))).map Grid.toRows)
private def box13233_11_gram23_run0 : Option (Grid 12) := box13233_11_gram23_run0Rows.map Grid.ofRows
private theorem box13233_11_gram23_run0_eq : (box13233_11_gram21_right.bind (run row13233Orientation.signs 32 0xb35232a1a291a961b3414321a18021306120321021a9b296a29642969286a08691a4b194a1849184618481a380a38143a03182a021a06130431086b9b6a864a863a8a2969286a086a0846084a041403186b964a943a892a64385b9a4b8a481a4a984)) = box13233_11_gram23_run0 := by decide +kernel

private def box13233_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_11_gram23_run0.bind (run row13233Orientation.signs 17 0xb35232a1a291a961b3414321a18021306120321021a9b296a29642969286a08691a4))).map Grid.toRows)
private def box13233_11_gram23_run32 : Option (Grid 12) := box13233_11_gram23_run32Rows.map Grid.ofRows
private theorem box13233_11_gram23_run32_eq : (box13233_11_gram23_run0.bind (run row13233Orientation.signs 17 0xb35232a1a291a961b3414321a18021306120321021a9b296a29642969286a08691a4)) = box13233_11_gram23_run32 := by decide +kernel

private theorem box13233_11_gram23_run : box13233_11_gram21_right.bind (run row13233Orientation.signs 49 0xb35232a1a291a961b3414321a18021306120321021a9b296a29642969286a08691a4b194a1849184618481a380a38143a03182a021a06130431086b9b6a864a863a8a2969286a086a0846084a041403186b964a943a892a64385b9a4b8a481a4a984) = box13233_11_gram23_run32 :=
  run_from_eq row13233Orientation.signs 32 17 0xb35232a1a291a961b3414321a18021306120321021a9b296a29642969286a08691a4b194a1849184618481a380a38143a03182a021a06130431086b9b6a864a863a8a2969286a086a0846084a041403186b964a943a892a64385b9a4b8a481a4a984 box13233_11_gram23_run0_eq (box13233_11_gram23_run32_eq)

def box13233_11_gram23 : Tree 12 := .close 49 0xb35232a1a291a961b3414321a18021306120321021a9b296a29642969286a08691a4b194a1849184618481a380a38143a03182a021a06130431086b9b6a864a863a8a2969286a086a0846084a041403186b964a943a892a64385b9a4b8a481a4a984
private theorem box13233_11_gram23_checked : box13233_11_gram23.checkToFrom row13233Orientation.signs (fun _ => false) box13233_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box13233_11_gram23_run (by decide +kernel)

def box13233_11_gram21 : Tree 12 := .split 3 0x54a8a587a387 4 8 (124837329255579) box13233_11_gram22 box13233_11_gram23
private theorem box13233_11_gram21_checked : box13233_11_gram21.checkToFrom row13233Orientation.signs (fun _ => false) box13233_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box13233_11_gram21_run box13233_11_gram21_left_eq box13233_11_gram21_right_eq box13233_11_gram22_checked box13233_11_gram23_checked

def box13233_11_gram19 : Tree 12 := .split 0 0x0 8 10 (-40119305026770) box13233_11_gram20 box13233_11_gram21
private theorem box13233_11_gram19_checked : box13233_11_gram19.checkToFrom row13233Orientation.signs (fun _ => false) box13233_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box13233_11_gram19_run box13233_11_gram19_left_eq box13233_11_gram19_right_eq box13233_11_gram20_checked box13233_11_gram21_checked

private def box13233_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_11_gram18_right.bind (run row13233Orientation.signs 32 0x3210219792a632a6a2857285a5b4a3548254a97142502130431054ba63b963b8b3a5a5b4b9a4938453845084a354718350434251a941b341403132a0431054ba4385a285a5b49184a354a05481a3814351435043a0314031431054ba4385a5b4a0414031431054ba4385a5b451b4b1a491a4a183403163bab1a75487538743875187b3854385b8a481a4a984b784a5847584))).map Grid.toRows)
private def box13233_11_gram24_run0 : Option (Grid 12) := box13233_11_gram24_run0Rows.map Grid.ofRows
private theorem box13233_11_gram24_run0_eq : (box13233_11_gram18_right.bind (run row13233Orientation.signs 32 0x3210219792a632a6a2857285a5b4a3548254a97142502130431054ba63b963b8b3a5a5b4b9a4938453845084a354718350434251a941b341403132a0431054ba4385a285a5b49184a354a05481a3814351435043a0314031431054ba4385a5b4a0414031431054ba4385a5b451b4b1a491a4a183403163bab1a75487538743875187b3854385b8a481a4a984b784a5847584)) = box13233_11_gram24_run0 := by decide +kernel

private def box13233_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_11_gram24_run0.bind (run row13233Orientation.signs 32 0x3210219792a632a6a2857285a5b4a3548254a97142502130431054ba63b963b8b3a5a5b4b9a4938453845084a354718350434251a941b341403132a0431054ba4385a285a5b49184a354a05481a381435143))).map Grid.toRows)
private def box13233_11_gram24_run32 : Option (Grid 12) := box13233_11_gram24_run32Rows.map Grid.ofRows
private theorem box13233_11_gram24_run32_eq : (box13233_11_gram24_run0.bind (run row13233Orientation.signs 32 0x3210219792a632a6a2857285a5b4a3548254a97142502130431054ba63b963b8b3a5a5b4b9a4938453845084a354718350434251a941b341403132a0431054ba4385a285a5b49184a354a05481a381435143)) = box13233_11_gram24_run32 := by decide +kernel

private def box13233_11_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_11_gram24_run32.bind (run row13233Orientation.signs 9 0x3210219792a632a6a2857285a5b4a3548254))).map Grid.toRows)
private def box13233_11_gram24_run64 : Option (Grid 12) := box13233_11_gram24_run64Rows.map Grid.ofRows
private theorem box13233_11_gram24_run64_eq : (box13233_11_gram24_run32.bind (run row13233Orientation.signs 9 0x3210219792a632a6a2857285a5b4a3548254)) = box13233_11_gram24_run64 := by decide +kernel

private theorem box13233_11_gram24_run : box13233_11_gram18_right.bind (run row13233Orientation.signs 73 0x3210219792a632a6a2857285a5b4a3548254a97142502130431054ba63b963b8b3a5a5b4b9a4938453845084a354718350434251a941b341403132a0431054ba4385a285a5b49184a354a05481a3814351435043a0314031431054ba4385a5b4a0414031431054ba4385a5b451b4b1a491a4a183403163bab1a75487538743875187b3854385b8a481a4a984b784a5847584) = box13233_11_gram24_run64 :=
  run_from_eq row13233Orientation.signs 32 41 0x3210219792a632a6a2857285a5b4a3548254a97142502130431054ba63b963b8b3a5a5b4b9a4938453845084a354718350434251a941b341403132a0431054ba4385a285a5b49184a354a05481a3814351435043a0314031431054ba4385a5b4a0414031431054ba4385a5b451b4b1a491a4a183403163bab1a75487538743875187b3854385b8a481a4a984b784a5847584 box13233_11_gram24_run0_eq (run_from_eq row13233Orientation.signs 32 9 0x3210219792a632a6a2857285a5b4a3548254a97142502130431054ba63b963b8b3a5a5b4b9a4938453845084a354718350434251a941b341403132a0431054ba4385a285a5b49184a354a05481a381435143 box13233_11_gram24_run32_eq (box13233_11_gram24_run64_eq))

def box13233_11_gram24 : Tree 12 := .close 73 0x3210219792a632a6a2857285a5b4a3548254a97142502130431054ba63b963b8b3a5a5b4b9a4938453845084a354718350434251a941b341403132a0431054ba4385a285a5b49184a354a05481a3814351435043a0314031431054ba4385a5b4a0414031431054ba4385a5b451b4b1a491a4a183403163bab1a75487538743875187b3854385b8a481a4a984b784a5847584
private theorem box13233_11_gram24_checked : box13233_11_gram24.checkToFrom row13233Orientation.signs (fun _ => false) box13233_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box13233_11_gram24_run (by decide +kernel)

def box13233_11_gram18 : Tree 12 := .split 2 0x84baa387 4 8 (136508272476668) box13233_11_gram19 box13233_11_gram24
private theorem box13233_11_gram18_checked : box13233_11_gram18.checkToFrom row13233Orientation.signs (fun _ => false) box13233_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box13233_11_gram18_run box13233_11_gram18_left_eq box13233_11_gram18_right_eq box13233_11_gram19_checked box13233_11_gram24_checked

def box13233_11_gram16 : Tree 12 := .split 0 0x0 8 10 (-54742639648441) box13233_11_gram17 box13233_11_gram18
private theorem box13233_11_gram16_checked : box13233_11_gram16.checkToFrom row13233Orientation.signs (fun _ => false) box13233_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box13233_11_gram16_run box13233_11_gram16_left_eq box13233_11_gram16_right_eq box13233_11_gram17_checked box13233_11_gram18_checked

def box13233_11_gram14 : Tree 12 := .split 0 0x0 8 10 (-83989308891783) box13233_11_gram15 box13233_11_gram16
private theorem box13233_11_gram14_checked : box13233_11_gram14.checkToFrom row13233Orientation.signs (fun _ => false) box13233_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box13233_11_gram14_run box13233_11_gram14_left_eq box13233_11_gram14_right_eq box13233_11_gram15_checked box13233_11_gram16_checked

def box13233_11_gram0 : Tree 12 := .split 6 0x2130321021303210a9b69174 4 8 (113166386034491) box13233_11_gram1 box13233_11_gram14
private theorem box13233_11_gram0_checked : box13233_11_gram0.checkToFrom row13233Orientation.signs (fun _ => false) box13233_11_start = true :=
  Tree.checkToFrom_split_eq box13233_11_gram0_run box13233_11_gram0_left_eq box13233_11_gram0_right_eq box13233_11_gram1_checked box13233_11_gram14_checked

def box13233_11 : CoherenceTree 12 := .box box13233_11_gram0

theorem box13233_11_checked : box13233_11.withAngles row13233Pattern row13233Orientation.signs row13233Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13233Pattern) (s := row13233Orientation.signs) (cuts := row13233Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box13233_11_gram0)
    box13233_11_start_eq box13233_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
