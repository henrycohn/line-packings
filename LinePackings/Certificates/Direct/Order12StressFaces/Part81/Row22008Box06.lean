module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22008 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22008_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22008Pattern row22008Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box22008_6_start : Option (Grid 12) := box22008_6_startRows.map Grid.ofRows
private theorem box22008_6_start_eq : (some (angleStart row22008Pattern row22008Cuts (206743370393976, 207112806300908))) = box22008_6_start := by decide +kernel

private def box22008_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_start.bind (run row22008Orientation.signs 16 0x718521538051502121303210b375215374902130321073857094946021303210))).map Grid.toRows)
private def box22008_6_gram0_run0 : Option (Grid 12) := box22008_6_gram0_run0Rows.map Grid.ofRows
private theorem box22008_6_gram0_run0_eq : (box22008_6_start.bind (run row22008Orientation.signs 16 0x718521538051502121303210b375215374902130321073857094946021303210)) = box22008_6_gram0_run0 := by decide +kernel

private theorem box22008_6_gram0_run : box22008_6_start.bind (run row22008Orientation.signs 16 0x718521538051502121303210b375215374902130321073857094946021303210) = box22008_6_gram0_run0 :=
  box22008_6_gram0_run0_eq

private def box22008_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram0_run0 0 0 1 11 (114671920349500) false).map Grid.toRows)
private def box22008_6_gram0_left : Option (Grid 12) := box22008_6_gram0_leftRows.map Grid.ofRows
private theorem box22008_6_gram0_left_eq : splitChild? row22008Orientation.signs box22008_6_gram0_run0 0 0 1 11 (114671920349500) false = box22008_6_gram0_left := by decide +kernel

private def box22008_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram0_run0 0 0 1 11 (114671920349500) true).map Grid.toRows)
private def box22008_6_gram0_right : Option (Grid 12) := box22008_6_gram0_rightRows.map Grid.ofRows
private theorem box22008_6_gram0_right_eq : splitChild? row22008Orientation.signs box22008_6_gram0_run0 0 0 1 11 (114671920349500) true = box22008_6_gram0_right := by decide +kernel

private def box22008_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram0_left.bind (run row22008Orientation.signs 8 0x21303210215332102153502121303210))).map Grid.toRows)
private def box22008_6_gram1_run0 : Option (Grid 12) := box22008_6_gram1_run0Rows.map Grid.ofRows
private theorem box22008_6_gram1_run0_eq : (box22008_6_gram0_left.bind (run row22008Orientation.signs 8 0x21303210215332102153502121303210)) = box22008_6_gram1_run0 := by decide +kernel

private theorem box22008_6_gram1_run : box22008_6_gram0_left.bind (run row22008Orientation.signs 8 0x21303210215332102153502121303210) = box22008_6_gram1_run0 :=
  box22008_6_gram1_run0_eq

private def box22008_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram1_run0 0 0 3 11 (-136384787158443) false).map Grid.toRows)
private def box22008_6_gram1_left : Option (Grid 12) := box22008_6_gram1_leftRows.map Grid.ofRows
private theorem box22008_6_gram1_left_eq : splitChild? row22008Orientation.signs box22008_6_gram1_run0 0 0 3 11 (-136384787158443) false = box22008_6_gram1_left := by decide +kernel

private def box22008_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram1_run0 0 0 3 11 (-136384787158443) true).map Grid.toRows)
private def box22008_6_gram1_right : Option (Grid 12) := box22008_6_gram1_rightRows.map Grid.ofRows
private theorem box22008_6_gram1_right_eq : splitChild? row22008Orientation.signs box22008_6_gram1_run0 0 0 3 11 (-136384787158443) true = box22008_6_gram1_right := by decide +kernel

private def box22008_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram1_left.bind (run row22008Orientation.signs 1 0x7120))).map Grid.toRows)
private def box22008_6_gram2_run0 : Option (Grid 12) := box22008_6_gram2_run0Rows.map Grid.ofRows
private theorem box22008_6_gram2_run0_eq : (box22008_6_gram1_left.bind (run row22008Orientation.signs 1 0x7120)) = box22008_6_gram2_run0 := by decide +kernel

private theorem box22008_6_gram2_run : box22008_6_gram1_left.bind (run row22008Orientation.signs 1 0x7120) = box22008_6_gram2_run0 :=
  box22008_6_gram2_run0_eq

private def box22008_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram2_run0 0 0 1 11 (65292518199634) false).map Grid.toRows)
private def box22008_6_gram2_left : Option (Grid 12) := box22008_6_gram2_leftRows.map Grid.ofRows
private theorem box22008_6_gram2_left_eq : splitChild? row22008Orientation.signs box22008_6_gram2_run0 0 0 1 11 (65292518199634) false = box22008_6_gram2_left := by decide +kernel

private def box22008_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram2_run0 0 0 1 11 (65292518199634) true).map Grid.toRows)
private def box22008_6_gram2_right : Option (Grid 12) := box22008_6_gram2_rightRows.map Grid.ofRows
private theorem box22008_6_gram2_right_eq : splitChild? row22008Orientation.signs box22008_6_gram2_run0 0 0 1 11 (65292518199634) true = box22008_6_gram2_right := by decide +kernel

private def box22008_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram2_left.bind (run row22008Orientation.signs 4 0xa2b5a5b1a1b8b251))).map Grid.toRows)
private def box22008_6_gram3_run0 : Option (Grid 12) := box22008_6_gram3_run0Rows.map Grid.ofRows
private theorem box22008_6_gram3_run0_eq : (box22008_6_gram2_left.bind (run row22008Orientation.signs 4 0xa2b5a5b1a1b8b251)) = box22008_6_gram3_run0 := by decide +kernel

private theorem box22008_6_gram3_run : box22008_6_gram2_left.bind (run row22008Orientation.signs 4 0xa2b5a5b1a1b8b251) = box22008_6_gram3_run0 :=
  box22008_6_gram3_run0_eq

private def box22008_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram3_run0 0 0 3 11 (-171748796729676) false).map Grid.toRows)
private def box22008_6_gram3_left : Option (Grid 12) := box22008_6_gram3_leftRows.map Grid.ofRows
private theorem box22008_6_gram3_left_eq : splitChild? row22008Orientation.signs box22008_6_gram3_run0 0 0 3 11 (-171748796729676) false = box22008_6_gram3_left := by decide +kernel

private def box22008_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram3_run0 0 0 3 11 (-171748796729676) true).map Grid.toRows)
private def box22008_6_gram3_right : Option (Grid 12) := box22008_6_gram3_rightRows.map Grid.ofRows
private theorem box22008_6_gram3_right_eq : splitChild? row22008Orientation.signs box22008_6_gram3_run0 0 0 3 11 (-171748796729676) true = box22008_6_gram3_right := by decide +kernel

private def box22008_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram3_left.bind (run row22008Orientation.signs 21 0xb783b731712073b970b9b7a8b3977385a783b083a7532153753253b1321073b9a3b87385b183215353b1))).map Grid.toRows)
private def box22008_6_gram4_run0 : Option (Grid 12) := box22008_6_gram4_run0Rows.map Grid.ofRows
private theorem box22008_6_gram4_run0_eq : (box22008_6_gram3_left.bind (run row22008Orientation.signs 21 0xb783b731712073b970b9b7a8b3977385a783b083a7532153753253b1321073b9a3b87385b183215353b1)) = box22008_6_gram4_run0 := by decide +kernel

private theorem box22008_6_gram4_run : box22008_6_gram3_left.bind (run row22008Orientation.signs 21 0xb783b731712073b970b9b7a8b3977385a783b083a7532153753253b1321073b9a3b87385b183215353b1) = box22008_6_gram4_run0 :=
  box22008_6_gram4_run0_eq

def box22008_6_gram4 : Tree 12 := .close 21 0xb783b731712073b970b9b7a8b3977385a783b083a7532153753253b1321073b9a3b87385b183215353b1
private theorem box22008_6_gram4_checked : box22008_6_gram4.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box22008_6_gram4_run (by decide +kernel)

private def box22008_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram3_right.bind (run row22008Orientation.signs 5 0x98a373b9a3b898b3b083))).map Grid.toRows)
private def box22008_6_gram5_run0 : Option (Grid 12) := box22008_6_gram5_run0Rows.map Grid.ofRows
private theorem box22008_6_gram5_run0_eq : (box22008_6_gram3_right.bind (run row22008Orientation.signs 5 0x98a373b9a3b898b3b083)) = box22008_6_gram5_run0 := by decide +kernel

private theorem box22008_6_gram5_run : box22008_6_gram3_right.bind (run row22008Orientation.signs 5 0x98a373b9a3b898b3b083) = box22008_6_gram5_run0 :=
  box22008_6_gram5_run0_eq

private def box22008_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram5_run0 0 0 1 11 (43761776298863) false).map Grid.toRows)
private def box22008_6_gram5_left : Option (Grid 12) := box22008_6_gram5_leftRows.map Grid.ofRows
private theorem box22008_6_gram5_left_eq : splitChild? row22008Orientation.signs box22008_6_gram5_run0 0 0 1 11 (43761776298863) false = box22008_6_gram5_left := by decide +kernel

private def box22008_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram5_run0 0 0 1 11 (43761776298863) true).map Grid.toRows)
private def box22008_6_gram5_right : Option (Grid 12) := box22008_6_gram5_rightRows.map Grid.ofRows
private theorem box22008_6_gram5_right_eq : splitChild? row22008Orientation.signs box22008_6_gram5_run0 0 0 1 11 (43761776298863) true = box22008_6_gram5_right := by decide +kernel

private def box22008_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram5_left.bind (run row22008Orientation.signs 9 0xa051a1b4a5b1b4a1a1b4b4a1a1b4b4a1a1b8))).map Grid.toRows)
private def box22008_6_gram6_run0 : Option (Grid 12) := box22008_6_gram6_run0Rows.map Grid.ofRows
private theorem box22008_6_gram6_run0_eq : (box22008_6_gram5_left.bind (run row22008Orientation.signs 9 0xa051a1b4a5b1b4a1a1b4b4a1a1b4b4a1a1b8)) = box22008_6_gram6_run0 := by decide +kernel

private theorem box22008_6_gram6_run : box22008_6_gram5_left.bind (run row22008Orientation.signs 9 0xa051a1b4a5b1b4a1a1b4b4a1a1b4b4a1a1b8) = box22008_6_gram6_run0 :=
  box22008_6_gram6_run0_eq

private def box22008_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram6_run0 0 0 3 11 (-154066791944060) false).map Grid.toRows)
private def box22008_6_gram6_left : Option (Grid 12) := box22008_6_gram6_leftRows.map Grid.ofRows
private theorem box22008_6_gram6_left_eq : splitChild? row22008Orientation.signs box22008_6_gram6_run0 0 0 3 11 (-154066791944060) false = box22008_6_gram6_left := by decide +kernel

private def box22008_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram6_run0 0 0 3 11 (-154066791944060) true).map Grid.toRows)
private def box22008_6_gram6_right : Option (Grid 12) := box22008_6_gram6_rightRows.map Grid.ofRows
private theorem box22008_6_gram6_right_eq : splitChild? row22008Orientation.signs box22008_6_gram6_run0 0 0 3 11 (-154066791944060) true = box22008_6_gram6_right := by decide +kernel

private def box22008_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram6_left.bind (run row22008Orientation.signs 27 0xa043439143a091a4a094a164a064a64161b094a0b690a6909460a9b861a498a390a39183a690a9b8a3b8a09898b391b3b08380b1b031))).map Grid.toRows)
private def box22008_6_gram7_run0 : Option (Grid 12) := box22008_6_gram7_run0Rows.map Grid.ofRows
private theorem box22008_6_gram7_run0_eq : (box22008_6_gram6_left.bind (run row22008Orientation.signs 27 0xa043439143a091a4a094a164a064a64161b094a0b690a6909460a9b861a498a390a39183a690a9b8a3b8a09898b391b3b08380b1b031)) = box22008_6_gram7_run0 := by decide +kernel

private theorem box22008_6_gram7_run : box22008_6_gram6_left.bind (run row22008Orientation.signs 27 0xa043439143a091a4a094a164a064a64161b094a0b690a6909460a9b861a498a390a39183a690a9b8a3b8a09898b391b3b08380b1b031) = box22008_6_gram7_run0 :=
  box22008_6_gram7_run0_eq

def box22008_6_gram7 : Tree 12 := .close 27 0xa043439143a091a4a094a164a064a64161b094a0b690a6909460a9b861a498a390a39183a690a9b8a3b8a09898b391b3b08380b1b031
private theorem box22008_6_gram7_checked : box22008_6_gram7.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box22008_6_gram7_run (by decide +kernel)

private def box22008_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram6_right.bind (run row22008Orientation.signs 25 0xa16461b0b690a690a094a064b061a64161b0a690946061a490a3b690a690a9b8a0b398a390a3b031a9b8a3b8a09898b3b083))).map Grid.toRows)
private def box22008_6_gram8_run0 : Option (Grid 12) := box22008_6_gram8_run0Rows.map Grid.ofRows
private theorem box22008_6_gram8_run0_eq : (box22008_6_gram6_right.bind (run row22008Orientation.signs 25 0xa16461b0b690a690a094a064b061a64161b0a690946061a490a3b690a690a9b8a0b398a390a3b031a9b8a3b8a09898b3b083)) = box22008_6_gram8_run0 := by decide +kernel

private theorem box22008_6_gram8_run : box22008_6_gram6_right.bind (run row22008Orientation.signs 25 0xa16461b0b690a690a094a064b061a64161b0a690946061a490a3b690a690a9b8a0b398a390a3b031a9b8a3b8a09898b3b083) = box22008_6_gram8_run0 :=
  box22008_6_gram8_run0_eq

def box22008_6_gram8 : Tree 12 := .close 25 0xa16461b0b690a690a094a064b061a64161b0a690946061a490a3b690a690a9b8a0b398a390a3b031a9b8a3b8a09898b3b083
private theorem box22008_6_gram8_checked : box22008_6_gram8.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box22008_6_gram8_run (by decide +kernel)

def box22008_6_gram6 : Tree 12 := .split 9 0xa051a1b4a5b1b4a1a1b4b4a1a1b4b4a1a1b8 3 11 (-154066791944060) box22008_6_gram7 box22008_6_gram8
private theorem box22008_6_gram6_checked : box22008_6_gram6.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box22008_6_gram6_run box22008_6_gram6_left_eq box22008_6_gram6_right_eq box22008_6_gram7_checked box22008_6_gram8_checked

private def box22008_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram5_right.bind (run row22008Orientation.signs 5 0xa273a253a5b1a1b8a7b5))).map Grid.toRows)
private def box22008_6_gram9_run0 : Option (Grid 12) := box22008_6_gram9_run0Rows.map Grid.ofRows
private theorem box22008_6_gram9_run0_eq : (box22008_6_gram5_right.bind (run row22008Orientation.signs 5 0xa273a253a5b1a1b8a7b5)) = box22008_6_gram9_run0 := by decide +kernel

private theorem box22008_6_gram9_run : box22008_6_gram5_right.bind (run row22008Orientation.signs 5 0xa273a253a5b1a1b8a7b5) = box22008_6_gram9_run0 :=
  box22008_6_gram9_run0_eq

private def box22008_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram9_run0 0 0 3 11 (-154066791944060) false).map Grid.toRows)
private def box22008_6_gram9_left : Option (Grid 12) := box22008_6_gram9_leftRows.map Grid.ofRows
private theorem box22008_6_gram9_left_eq : splitChild? row22008Orientation.signs box22008_6_gram9_run0 0 0 3 11 (-154066791944060) false = box22008_6_gram9_left := by decide +kernel

private def box22008_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram9_run0 0 0 3 11 (-154066791944060) true).map Grid.toRows)
private def box22008_6_gram9_right : Option (Grid 12) := box22008_6_gram9_rightRows.map Grid.ofRows
private theorem box22008_6_gram9_right_eq : splitChild? row22008Orientation.signs box22008_6_gram9_run0 0 0 3 11 (-154066791944060) true = box22008_6_gram9_right := by decide +kernel

private def box22008_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram9_left.bind (run row22008Orientation.signs 32 0x21a88197219691a461a4a19471b394a392a3a693a193819391838273a2538253a24343a26372432194a0946021307120321073b970b9a9b8a3b843b8a098738598b391b3a0b3a0839083215353b180b1b031))).map Grid.toRows)
private def box22008_6_gram10_run0 : Option (Grid 12) := box22008_6_gram10_run0Rows.map Grid.ofRows
private theorem box22008_6_gram10_run0_eq : (box22008_6_gram9_left.bind (run row22008Orientation.signs 32 0x21a88197219691a461a4a19471b394a392a3a693a193819391838273a2538253a24343a26372432194a0946021307120321073b970b9a9b8a3b843b8a098738598b391b3a0b3a0839083215353b180b1b031)) = box22008_6_gram10_run0 := by decide +kernel

private def box22008_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram10_run0.bind (run row22008Orientation.signs 9 0x21a88197219691a461a4a19471b394a392a3))).map Grid.toRows)
private def box22008_6_gram10_run32 : Option (Grid 12) := box22008_6_gram10_run32Rows.map Grid.ofRows
private theorem box22008_6_gram10_run32_eq : (box22008_6_gram10_run0.bind (run row22008Orientation.signs 9 0x21a88197219691a461a4a19471b394a392a3)) = box22008_6_gram10_run32 := by decide +kernel

private theorem box22008_6_gram10_run : box22008_6_gram9_left.bind (run row22008Orientation.signs 41 0x21a88197219691a461a4a19471b394a392a3a693a193819391838273a2538253a24343a26372432194a0946021307120321073b970b9a9b8a3b843b8a098738598b391b3a0b3a0839083215353b180b1b031) = box22008_6_gram10_run32 :=
  run_from_eq row22008Orientation.signs 32 9 0x21a88197219691a461a4a19471b394a392a3a693a193819391838273a2538253a24343a26372432194a0946021307120321073b970b9a9b8a3b843b8a098738598b391b3a0b3a0839083215353b180b1b031 box22008_6_gram10_run0_eq (box22008_6_gram10_run32_eq)

def box22008_6_gram10 : Tree 12 := .close 41 0x21a88197219691a461a4a19471b394a392a3a693a193819391838273a2538253a24343a26372432194a0946021307120321073b970b9a9b8a3b843b8a098738598b391b3a0b3a0839083215353b180b1b031
private theorem box22008_6_gram10_checked : box22008_6_gram10.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box22008_6_gram10_run (by decide +kernel)

private def box22008_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram9_right.bind (run row22008Orientation.signs 7 0xa9b898a39183a3b8a09898b3a0b3))).map Grid.toRows)
private def box22008_6_gram11_run0 : Option (Grid 12) := box22008_6_gram11_run0Rows.map Grid.ofRows
private theorem box22008_6_gram11_run0_eq : (box22008_6_gram9_right.bind (run row22008Orientation.signs 7 0xa9b898a39183a3b8a09898b3a0b3)) = box22008_6_gram11_run0 := by decide +kernel

private theorem box22008_6_gram11_run : box22008_6_gram9_right.bind (run row22008Orientation.signs 7 0xa9b898a39183a3b8a09898b3a0b3) = box22008_6_gram11_run0 :=
  box22008_6_gram11_run0_eq

private def box22008_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram11_run0 0 0 1 11 (54527147249248) false).map Grid.toRows)
private def box22008_6_gram11_left : Option (Grid 12) := box22008_6_gram11_leftRows.map Grid.ofRows
private theorem box22008_6_gram11_left_eq : splitChild? row22008Orientation.signs box22008_6_gram11_run0 0 0 1 11 (54527147249248) false = box22008_6_gram11_left := by decide +kernel

private def box22008_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram11_run0 0 0 1 11 (54527147249248) true).map Grid.toRows)
private def box22008_6_gram11_right : Option (Grid 12) := box22008_6_gram11_rightRows.map Grid.ofRows
private theorem box22008_6_gram11_right_eq : splitChild? row22008Orientation.signs box22008_6_gram11_run0 0 0 1 11 (54527147249248) true = box22008_6_gram11_right := by decide +kernel

private def box22008_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram11_left.bind (run row22008Orientation.signs 12 0x946021a49083a253a5b180b1a1b4b08380b1b4a1a1b8b031))).map Grid.toRows)
private def box22008_6_gram12_run0 : Option (Grid 12) := box22008_6_gram12_run0Rows.map Grid.ofRows
private theorem box22008_6_gram12_run0_eq : (box22008_6_gram11_left.bind (run row22008Orientation.signs 12 0x946021a49083a253a5b180b1a1b4b08380b1b4a1a1b8b031)) = box22008_6_gram12_run0 := by decide +kernel

private theorem box22008_6_gram12_run : box22008_6_gram11_left.bind (run row22008Orientation.signs 12 0x946021a49083a253a5b180b1a1b4b08380b1b4a1a1b8b031) = box22008_6_gram12_run0 :=
  box22008_6_gram12_run0_eq

private def box22008_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram12_run0 0 0 3 11 (-145225789551252) false).map Grid.toRows)
private def box22008_6_gram12_left : Option (Grid 12) := box22008_6_gram12_leftRows.map Grid.ofRows
private theorem box22008_6_gram12_left_eq : splitChild? row22008Orientation.signs box22008_6_gram12_run0 0 0 3 11 (-145225789551252) false = box22008_6_gram12_left := by decide +kernel

private def box22008_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram12_run0 0 0 3 11 (-145225789551252) true).map Grid.toRows)
private def box22008_6_gram12_right : Option (Grid 12) := box22008_6_gram12_rightRows.map Grid.ofRows
private theorem box22008_6_gram12_right_eq : splitChild? row22008Orientation.signs box22008_6_gram12_run0 0 0 3 11 (-145225789551252) true = box22008_6_gram12_right := by decide +kernel

private def box22008_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram12_left.bind (run row22008Orientation.signs 31 0x906494a390a3a083a04343a240b14321b4a094a0b49094602130321040a9a9b8a3b843b8a09821a4a9b398b380b3b0839083a25353b180b1b03121303210))).map Grid.toRows)
private def box22008_6_gram13_run0 : Option (Grid 12) := box22008_6_gram13_run0Rows.map Grid.ofRows
private theorem box22008_6_gram13_run0_eq : (box22008_6_gram12_left.bind (run row22008Orientation.signs 31 0x906494a390a3a083a04343a240b14321b4a094a0b49094602130321040a9a9b8a3b843b8a09821a4a9b398b380b3b0839083a25353b180b1b03121303210)) = box22008_6_gram13_run0 := by decide +kernel

private theorem box22008_6_gram13_run : box22008_6_gram12_left.bind (run row22008Orientation.signs 31 0x906494a390a3a083a04343a240b14321b4a094a0b49094602130321040a9a9b8a3b843b8a09821a4a9b398b380b3b0839083a25353b180b1b03121303210) = box22008_6_gram13_run0 :=
  box22008_6_gram13_run0_eq

def box22008_6_gram13 : Tree 12 := .close 31 0x906494a390a3a083a04343a240b14321b4a094a0b49094602130321040a9a9b8a3b843b8a09821a4a9b398b380b3b0839083a25353b180b1b03121303210
private theorem box22008_6_gram13_checked : box22008_6_gram13.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box22008_6_gram13_run (by decide +kernel)

private def box22008_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram12_right.bind (run row22008Orientation.signs 28 0xb1a4a194a164a9b3a693a193637261b094a0b690b49094603210a9b8a3b891a421a4a9b398b391b3a0b39083a25380b1a051b03121303210))).map Grid.toRows)
private def box22008_6_gram14_run0 : Option (Grid 12) := box22008_6_gram14_run0Rows.map Grid.ofRows
private theorem box22008_6_gram14_run0_eq : (box22008_6_gram12_right.bind (run row22008Orientation.signs 28 0xb1a4a194a164a9b3a693a193637261b094a0b690b49094603210a9b8a3b891a421a4a9b398b391b3a0b39083a25380b1a051b03121303210)) = box22008_6_gram14_run0 := by decide +kernel

private theorem box22008_6_gram14_run : box22008_6_gram12_right.bind (run row22008Orientation.signs 28 0xb1a4a194a164a9b3a693a193637261b094a0b690b49094603210a9b8a3b891a421a4a9b398b391b3a0b39083a25380b1a051b03121303210) = box22008_6_gram14_run0 :=
  box22008_6_gram14_run0_eq

def box22008_6_gram14 : Tree 12 := .close 28 0xb1a4a194a164a9b3a693a193637261b094a0b690b49094603210a9b8a3b891a421a4a9b398b391b3a0b39083a25380b1a051b03121303210
private theorem box22008_6_gram14_checked : box22008_6_gram14.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box22008_6_gram14_run (by decide +kernel)

def box22008_6_gram12 : Tree 12 := .split 12 0x946021a49083a253a5b180b1a1b4b08380b1b4a1a1b8b031 3 11 (-145225789551252) box22008_6_gram13 box22008_6_gram14
private theorem box22008_6_gram12_checked : box22008_6_gram12.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box22008_6_gram12_run box22008_6_gram12_left_eq box22008_6_gram12_right_eq box22008_6_gram13_checked box22008_6_gram14_checked

private def box22008_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram11_right.bind (run row22008Orientation.signs 22 0xa194a16494a34391619043a991a4a16443a261b094a0b690a6909460a1b8a083908391b380b3b08380b1b031))).map Grid.toRows)
private def box22008_6_gram15_run0 : Option (Grid 12) := box22008_6_gram15_run0Rows.map Grid.ofRows
private theorem box22008_6_gram15_run0_eq : (box22008_6_gram11_right.bind (run row22008Orientation.signs 22 0xa194a16494a34391619043a991a4a16443a261b094a0b690a6909460a1b8a083908391b380b3b08380b1b031)) = box22008_6_gram15_run0 := by decide +kernel

private theorem box22008_6_gram15_run : box22008_6_gram11_right.bind (run row22008Orientation.signs 22 0xa194a16494a34391619043a991a4a16443a261b094a0b690a6909460a1b8a083908391b380b3b08380b1b031) = box22008_6_gram15_run0 :=
  box22008_6_gram15_run0_eq

def box22008_6_gram15 : Tree 12 := .close 22 0xa194a16494a34391619043a991a4a16443a261b094a0b690a6909460a1b8a083908391b380b3b08380b1b031
private theorem box22008_6_gram15_checked : box22008_6_gram15.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box22008_6_gram15_run (by decide +kernel)

def box22008_6_gram11 : Tree 12 := .split 7 0xa9b898a39183a3b8a09898b3a0b3 1 11 (54527147249248) box22008_6_gram12 box22008_6_gram15
private theorem box22008_6_gram11_checked : box22008_6_gram11.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box22008_6_gram11_run box22008_6_gram11_left_eq box22008_6_gram11_right_eq box22008_6_gram12_checked box22008_6_gram15_checked

def box22008_6_gram9 : Tree 12 := .split 5 0xa273a253a5b1a1b8a7b5 3 11 (-154066791944060) box22008_6_gram10 box22008_6_gram11
private theorem box22008_6_gram9_checked : box22008_6_gram9.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box22008_6_gram9_run box22008_6_gram9_left_eq box22008_6_gram9_right_eq box22008_6_gram10_checked box22008_6_gram11_checked

def box22008_6_gram5 : Tree 12 := .split 5 0x98a373b9a3b898b3b083 1 11 (43761776298863) box22008_6_gram6 box22008_6_gram9
private theorem box22008_6_gram5_checked : box22008_6_gram5.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box22008_6_gram5_run box22008_6_gram5_left_eq box22008_6_gram5_right_eq box22008_6_gram6_checked box22008_6_gram9_checked

def box22008_6_gram3 : Tree 12 := .split 4 0xa2b5a5b1a1b8b251 3 11 (-171748796729676) box22008_6_gram4 box22008_6_gram5
private theorem box22008_6_gram3_checked : box22008_6_gram3.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box22008_6_gram3_run box22008_6_gram3_left_eq box22008_6_gram3_right_eq box22008_6_gram4_checked box22008_6_gram5_checked

private def box22008_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram2_right.bind (run row22008Orientation.signs 16 0x73b9b37173b991b371b3b37173b971b3b37173b9b37195b771b373b971b5b381))).map Grid.toRows)
private def box22008_6_gram16_run0 : Option (Grid 12) := box22008_6_gram16_run0Rows.map Grid.ofRows
private theorem box22008_6_gram16_run0_eq : (box22008_6_gram2_right.bind (run row22008Orientation.signs 16 0x73b9b37173b991b371b3b37173b971b3b37173b9b37195b771b373b971b5b381)) = box22008_6_gram16_run0 := by decide +kernel

private theorem box22008_6_gram16_run : box22008_6_gram2_right.bind (run row22008Orientation.signs 16 0x73b9b37173b991b371b3b37173b971b3b37173b9b37195b771b373b971b5b381) = box22008_6_gram16_run0 :=
  box22008_6_gram16_run0_eq

private def box22008_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram16_run0 0 0 3 11 (-160642759048503) false).map Grid.toRows)
private def box22008_6_gram16_left : Option (Grid 12) := box22008_6_gram16_leftRows.map Grid.ofRows
private theorem box22008_6_gram16_left_eq : splitChild? row22008Orientation.signs box22008_6_gram16_run0 0 0 3 11 (-160642759048503) false = box22008_6_gram16_left := by decide +kernel

private def box22008_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram16_run0 0 0 3 11 (-160642759048503) true).map Grid.toRows)
private def box22008_6_gram16_right : Option (Grid 12) := box22008_6_gram16_rightRows.map Grid.ofRows
private theorem box22008_6_gram16_right_eq : splitChild? row22008Orientation.signs box22008_6_gram16_run0 0 0 3 11 (-160642759048503) true = box22008_6_gram16_right := by decide +kernel

private def box22008_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram16_left.bind (run row22008Orientation.signs 1 0xb031))).map Grid.toRows)
private def box22008_6_gram17_run0 : Option (Grid 12) := box22008_6_gram17_run0Rows.map Grid.ofRows
private theorem box22008_6_gram17_run0_eq : (box22008_6_gram16_left.bind (run row22008Orientation.signs 1 0xb031)) = box22008_6_gram17_run0 := by decide +kernel

private theorem box22008_6_gram17_run : box22008_6_gram16_left.bind (run row22008Orientation.signs 1 0xb031) = box22008_6_gram17_run0 :=
  box22008_6_gram17_run0_eq

def box22008_6_gram17 : Tree 12 := .close 1 0xb031
private theorem box22008_6_gram17_checked : box22008_6_gram17.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box22008_6_gram17_run (by decide +kernel)

private def box22008_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram16_right.bind (run row22008Orientation.signs 28 0x91a4a164a69061909460a9b8a098a08390834091987180319460a1b371b3b1938193918390838091987173b9a3b8917598b391b371b39571))).map Grid.toRows)
private def box22008_6_gram18_run0 : Option (Grid 12) := box22008_6_gram18_run0Rows.map Grid.ofRows
private theorem box22008_6_gram18_run0_eq : (box22008_6_gram16_right.bind (run row22008Orientation.signs 28 0x91a4a164a69061909460a9b8a098a08390834091987180319460a1b371b3b1938193918390838091987173b9a3b8917598b391b371b39571)) = box22008_6_gram18_run0 := by decide +kernel

private theorem box22008_6_gram18_run : box22008_6_gram16_right.bind (run row22008Orientation.signs 28 0x91a4a164a69061909460a9b8a098a08390834091987180319460a1b371b3b1938193918390838091987173b9a3b8917598b391b371b39571) = box22008_6_gram18_run0 :=
  box22008_6_gram18_run0_eq

def box22008_6_gram18 : Tree 12 := .close 28 0x91a4a164a69061909460a9b8a098a08390834091987180319460a1b371b3b1938193918390838091987173b9a3b8917598b391b371b39571
private theorem box22008_6_gram18_checked : box22008_6_gram18.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box22008_6_gram18_run (by decide +kernel)

def box22008_6_gram16 : Tree 12 := .split 16 0x73b9b37173b991b371b3b37173b971b3b37173b9b37195b771b373b971b5b381 3 11 (-160642759048503) box22008_6_gram17 box22008_6_gram18
private theorem box22008_6_gram16_checked : box22008_6_gram16.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box22008_6_gram16_run box22008_6_gram16_left_eq box22008_6_gram16_right_eq box22008_6_gram17_checked box22008_6_gram18_checked

def box22008_6_gram2 : Tree 12 := .split 1 0x7120 1 11 (65292518199634) box22008_6_gram3 box22008_6_gram16
private theorem box22008_6_gram2_checked : box22008_6_gram2.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box22008_6_gram2_run box22008_6_gram2_left_eq box22008_6_gram2_right_eq box22008_6_gram3_checked box22008_6_gram16_checked

private def box22008_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram1_right.bind (run row22008Orientation.signs 5 0x7120b3757064715373b8))).map Grid.toRows)
private def box22008_6_gram19_run0 : Option (Grid 12) := box22008_6_gram19_run0Rows.map Grid.ofRows
private theorem box22008_6_gram19_run0_eq : (box22008_6_gram1_right.bind (run row22008Orientation.signs 5 0x7120b3757064715373b8)) = box22008_6_gram19_run0 := by decide +kernel

private theorem box22008_6_gram19_run : box22008_6_gram1_right.bind (run row22008Orientation.signs 5 0x7120b3757064715373b8) = box22008_6_gram19_run0 :=
  box22008_6_gram19_run0_eq

private def box22008_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram19_run0 0 0 1 11 (68451477373796) false).map Grid.toRows)
private def box22008_6_gram19_left : Option (Grid 12) := box22008_6_gram19_leftRows.map Grid.ofRows
private theorem box22008_6_gram19_left_eq : splitChild? row22008Orientation.signs box22008_6_gram19_run0 0 0 1 11 (68451477373796) false = box22008_6_gram19_left := by decide +kernel

private def box22008_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram19_run0 0 0 1 11 (68451477373796) true).map Grid.toRows)
private def box22008_6_gram19_right : Option (Grid 12) := box22008_6_gram19_rightRows.map Grid.ofRows
private theorem box22008_6_gram19_right_eq : splitChild? row22008Orientation.signs box22008_6_gram19_run0 0 0 1 11 (68451477373796) true = box22008_6_gram19_right := by decide +kernel

private theorem box22008_6_gram20_run : box22008_6_gram19_left.bind (run row22008Orientation.signs 0 0x0) = box22008_6_gram19_left :=
  run_from_zero row22008Orientation.signs 0 box22008_6_gram19_left

private def box22008_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram19_left 0 0 3 11 (-103172979953299) false).map Grid.toRows)
private def box22008_6_gram20_left : Option (Grid 12) := box22008_6_gram20_leftRows.map Grid.ofRows
private theorem box22008_6_gram20_left_eq : splitChild? row22008Orientation.signs box22008_6_gram19_left 0 0 3 11 (-103172979953299) false = box22008_6_gram20_left := by decide +kernel

private def box22008_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram19_left 0 0 3 11 (-103172979953299) true).map Grid.toRows)
private def box22008_6_gram20_right : Option (Grid 12) := box22008_6_gram20_rightRows.map Grid.ofRows
private theorem box22008_6_gram20_right_eq : splitChild? row22008Orientation.signs box22008_6_gram19_left 0 0 3 11 (-103172979953299) true = box22008_6_gram20_right := by decide +kernel

private def box22008_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram20_left.bind (run row22008Orientation.signs 7 0x94609083a273a3b898b3a7b3b083))).map Grid.toRows)
private def box22008_6_gram21_run0 : Option (Grid 12) := box22008_6_gram21_run0Rows.map Grid.ofRows
private theorem box22008_6_gram21_run0_eq : (box22008_6_gram20_left.bind (run row22008Orientation.signs 7 0x94609083a273a3b898b3a7b3b083)) = box22008_6_gram21_run0 := by decide +kernel

private theorem box22008_6_gram21_run : box22008_6_gram20_left.bind (run row22008Orientation.signs 7 0x94609083a273a3b898b3a7b3b083) = box22008_6_gram21_run0 :=
  box22008_6_gram21_run0_eq

private def box22008_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram21_run0 0 0 1 11 (45341255885944) false).map Grid.toRows)
private def box22008_6_gram21_left : Option (Grid 12) := box22008_6_gram21_leftRows.map Grid.ofRows
private theorem box22008_6_gram21_left_eq : splitChild? row22008Orientation.signs box22008_6_gram21_run0 0 0 1 11 (45341255885944) false = box22008_6_gram21_left := by decide +kernel

private def box22008_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram21_run0 0 0 1 11 (45341255885944) true).map Grid.toRows)
private def box22008_6_gram21_right : Option (Grid 12) := box22008_6_gram21_rightRows.map Grid.ofRows
private theorem box22008_6_gram21_right_eq : splitChild? row22008Orientation.signs box22008_6_gram21_run0 0 0 1 11 (45341255885944) true = box22008_6_gram21_right := by decide +kernel

private def box22008_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram21_left.bind (run row22008Orientation.signs 20 0xa2b521303210a1b421a4a253b4a1b2513210a1b421a4a25321303210a5b1b4a1a1b891b7a1b571b3))).map Grid.toRows)
private def box22008_6_gram22_run0 : Option (Grid 12) := box22008_6_gram22_run0Rows.map Grid.ofRows
private theorem box22008_6_gram22_run0_eq : (box22008_6_gram21_left.bind (run row22008Orientation.signs 20 0xa2b521303210a1b421a4a253b4a1b2513210a1b421a4a25321303210a5b1b4a1a1b891b7a1b571b3)) = box22008_6_gram22_run0 := by decide +kernel

private theorem box22008_6_gram22_run : box22008_6_gram21_left.bind (run row22008Orientation.signs 20 0xa2b521303210a1b421a4a253b4a1b2513210a1b421a4a25321303210a5b1b4a1a1b891b7a1b571b3) = box22008_6_gram22_run0 :=
  box22008_6_gram22_run0_eq

private def box22008_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram22_run0 0 0 3 11 (-119778883555871) false).map Grid.toRows)
private def box22008_6_gram22_left : Option (Grid 12) := box22008_6_gram22_leftRows.map Grid.ofRows
private theorem box22008_6_gram22_left_eq : splitChild? row22008Orientation.signs box22008_6_gram22_run0 0 0 3 11 (-119778883555871) false = box22008_6_gram22_left := by decide +kernel

private def box22008_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram22_run0 0 0 3 11 (-119778883555871) true).map Grid.toRows)
private def box22008_6_gram22_right : Option (Grid 12) := box22008_6_gram22_rightRows.map Grid.ofRows
private theorem box22008_6_gram22_right_eq : splitChild? row22008Orientation.signs box22008_6_gram22_run0 0 0 3 11 (-119778883555871) true = box22008_6_gram22_right := by decide +kernel

private def box22008_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram22_left.bind (run row22008Orientation.signs 21 0xb1a4a194b4a3b493914343a2439194313210a9b8a3b8a2b521a498b3a1b391b3a25343a2b25121303210))).map Grid.toRows)
private def box22008_6_gram23_run0 : Option (Grid 12) := box22008_6_gram23_run0Rows.map Grid.ofRows
private theorem box22008_6_gram23_run0_eq : (box22008_6_gram22_left.bind (run row22008Orientation.signs 21 0xb1a4a194b4a3b493914343a2439194313210a9b8a3b8a2b521a498b3a1b391b3a25343a2b25121303210)) = box22008_6_gram23_run0 := by decide +kernel

private theorem box22008_6_gram23_run : box22008_6_gram22_left.bind (run row22008Orientation.signs 21 0xb1a4a194b4a3b493914343a2439194313210a9b8a3b8a2b521a498b3a1b391b3a25343a2b25121303210) = box22008_6_gram23_run0 :=
  box22008_6_gram23_run0_eq

def box22008_6_gram23 : Tree 12 := .close 21 0xb1a4a194b4a3b493914343a2439194313210a9b8a3b8a2b521a498b3a1b391b3a25343a2b25121303210
private theorem box22008_6_gram23_checked : box22008_6_gram23.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box22008_6_gram23_run (by decide +kernel)

private def box22008_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram22_right.bind (run row22008Orientation.signs 16 0xa34243b1b4a143913210a3b8a1b8a1b421a4a1b391b381b3a253b4a121303210))).map Grid.toRows)
private def box22008_6_gram24_run0 : Option (Grid 12) := box22008_6_gram24_run0Rows.map Grid.ofRows
private theorem box22008_6_gram24_run0_eq : (box22008_6_gram22_right.bind (run row22008Orientation.signs 16 0xa34243b1b4a143913210a3b8a1b8a1b421a4a1b391b381b3a253b4a121303210)) = box22008_6_gram24_run0 := by decide +kernel

private theorem box22008_6_gram24_run : box22008_6_gram22_right.bind (run row22008Orientation.signs 16 0xa34243b1b4a143913210a3b8a1b8a1b421a4a1b391b381b3a253b4a121303210) = box22008_6_gram24_run0 :=
  box22008_6_gram24_run0_eq

def box22008_6_gram24 : Tree 12 := .close 16 0xa34243b1b4a143913210a3b8a1b8a1b421a4a1b391b381b3a253b4a121303210
private theorem box22008_6_gram24_checked : box22008_6_gram24.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box22008_6_gram24_run (by decide +kernel)

def box22008_6_gram22 : Tree 12 := .split 20 0xa2b521303210a1b421a4a253b4a1b2513210a1b421a4a25321303210a5b1b4a1a1b891b7a1b571b3 3 11 (-119778883555871) box22008_6_gram23 box22008_6_gram24
private theorem box22008_6_gram22_checked : box22008_6_gram22.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box22008_6_gram22_run box22008_6_gram22_left_eq box22008_6_gram22_right_eq box22008_6_gram23_checked box22008_6_gram24_checked

private def box22008_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram21_right.bind (run row22008Orientation.signs 3 0xa5b1a1b8b051))).map Grid.toRows)
private def box22008_6_gram25_run0 : Option (Grid 12) := box22008_6_gram25_run0Rows.map Grid.ofRows
private theorem box22008_6_gram25_run0_eq : (box22008_6_gram21_right.bind (run row22008Orientation.signs 3 0xa5b1a1b8b051)) = box22008_6_gram25_run0 := by decide +kernel

private theorem box22008_6_gram25_run : box22008_6_gram21_right.bind (run row22008Orientation.signs 3 0xa5b1a1b8b051) = box22008_6_gram25_run0 :=
  box22008_6_gram25_run0_eq

private def box22008_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram25_run0 0 0 3 11 (-119778883555871) false).map Grid.toRows)
private def box22008_6_gram25_left : Option (Grid 12) := box22008_6_gram25_leftRows.map Grid.ofRows
private theorem box22008_6_gram25_left_eq : splitChild? row22008Orientation.signs box22008_6_gram25_run0 0 0 3 11 (-119778883555871) false = box22008_6_gram25_left := by decide +kernel

private def box22008_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram25_run0 0 0 3 11 (-119778883555871) true).map Grid.toRows)
private def box22008_6_gram25_right : Option (Grid 12) := box22008_6_gram25_rightRows.map Grid.ofRows
private theorem box22008_6_gram25_right_eq : splitChild? row22008Orientation.signs box22008_6_gram25_run0 0 0 3 11 (-119778883555871) true = box22008_6_gram25_right := by decide +kernel

private def box22008_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram25_left.bind (run row22008Orientation.signs 7 0x43a2a273a253a9b8a3b898b3b083))).map Grid.toRows)
private def box22008_6_gram26_run0 : Option (Grid 12) := box22008_6_gram26_run0Rows.map Grid.ofRows
private theorem box22008_6_gram26_run0_eq : (box22008_6_gram25_left.bind (run row22008Orientation.signs 7 0x43a2a273a253a9b8a3b898b3b083)) = box22008_6_gram26_run0 := by decide +kernel

private theorem box22008_6_gram26_run : box22008_6_gram25_left.bind (run row22008Orientation.signs 7 0x43a2a273a253a9b8a3b898b3b083) = box22008_6_gram26_run0 :=
  box22008_6_gram26_run0_eq

private def box22008_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram26_run0 0 0 1 11 (56896366629870) false).map Grid.toRows)
private def box22008_6_gram26_left : Option (Grid 12) := box22008_6_gram26_leftRows.map Grid.ofRows
private theorem box22008_6_gram26_left_eq : splitChild? row22008Orientation.signs box22008_6_gram26_run0 0 0 1 11 (56896366629870) false = box22008_6_gram26_left := by decide +kernel

private def box22008_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram26_run0 0 0 1 11 (56896366629870) true).map Grid.toRows)
private def box22008_6_gram26_right : Option (Grid 12) := box22008_6_gram26_rightRows.map Grid.ofRows
private theorem box22008_6_gram26_right_eq : splitChild? row22008Orientation.signs box22008_6_gram26_run0 0 0 1 11 (56896366629870) true = box22008_6_gram26_right := by decide +kernel

private def box22008_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram26_left.bind (run row22008Orientation.signs 11 0xa164a693a193634191b061b0b690908380b1b051b031))).map Grid.toRows)
private def box22008_6_gram27_run0 : Option (Grid 12) := box22008_6_gram27_run0Rows.map Grid.ofRows
private theorem box22008_6_gram27_run0_eq : (box22008_6_gram26_left.bind (run row22008Orientation.signs 11 0xa164a693a193634191b061b0b690908380b1b051b031)) = box22008_6_gram27_run0 := by decide +kernel

private theorem box22008_6_gram27_run : box22008_6_gram26_left.bind (run row22008Orientation.signs 11 0xa164a693a193634191b061b0b690908380b1b051b031) = box22008_6_gram27_run0 :=
  box22008_6_gram27_run0_eq

def box22008_6_gram27 : Tree 12 := .close 11 0xa164a693a193634191b061b0b690908380b1b051b031
private theorem box22008_6_gram27_checked : box22008_6_gram27.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box22008_6_gram27_run (by decide +kernel)

private def box22008_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram26_right.bind (run row22008Orientation.signs 20 0xb1a4a194a19391a4a16461b0b690a690b4909460a1b891b771b591b3a0b3b083a083908380b1b051))).map Grid.toRows)
private def box22008_6_gram28_run0 : Option (Grid 12) := box22008_6_gram28_run0Rows.map Grid.ofRows
private theorem box22008_6_gram28_run0_eq : (box22008_6_gram26_right.bind (run row22008Orientation.signs 20 0xb1a4a194a19391a4a16461b0b690a690b4909460a1b891b771b591b3a0b3b083a083908380b1b051)) = box22008_6_gram28_run0 := by decide +kernel

private theorem box22008_6_gram28_run : box22008_6_gram26_right.bind (run row22008Orientation.signs 20 0xb1a4a194a19391a4a16461b0b690a690b4909460a1b891b771b591b3a0b3b083a083908380b1b051) = box22008_6_gram28_run0 :=
  box22008_6_gram28_run0_eq

def box22008_6_gram28 : Tree 12 := .close 20 0xb1a4a194a19391a4a16461b0b690a690b4909460a1b891b771b591b3a0b3b083a083908380b1b051
private theorem box22008_6_gram28_checked : box22008_6_gram28.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box22008_6_gram28_run (by decide +kernel)

def box22008_6_gram26 : Tree 12 := .split 7 0x43a2a273a253a9b8a3b898b3b083 1 11 (56896366629870) box22008_6_gram27 box22008_6_gram28
private theorem box22008_6_gram26_checked : box22008_6_gram26.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram25_left = true :=
  Tree.checkToFrom_split_eq box22008_6_gram26_run box22008_6_gram26_left_eq box22008_6_gram26_right_eq box22008_6_gram27_checked box22008_6_gram28_checked

private def box22008_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram25_right.bind (run row22008Orientation.signs 16 0xa490a9609460a64040a9a094a0b3a08390839460a9b8a3b898b390b380b3b031))).map Grid.toRows)
private def box22008_6_gram29_run0 : Option (Grid 12) := box22008_6_gram29_run0Rows.map Grid.ofRows
private theorem box22008_6_gram29_run0_eq : (box22008_6_gram25_right.bind (run row22008Orientation.signs 16 0xa490a9609460a64040a9a094a0b3a08390839460a9b8a3b898b390b380b3b031)) = box22008_6_gram29_run0 := by decide +kernel

private theorem box22008_6_gram29_run : box22008_6_gram25_right.bind (run row22008Orientation.signs 16 0xa490a9609460a64040a9a094a0b3a08390839460a9b8a3b898b390b380b3b031) = box22008_6_gram29_run0 :=
  box22008_6_gram29_run0_eq

def box22008_6_gram29 : Tree 12 := .close 16 0xa490a9609460a64040a9a094a0b3a08390839460a9b8a3b898b390b380b3b031
private theorem box22008_6_gram29_checked : box22008_6_gram29.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box22008_6_gram29_run (by decide +kernel)

def box22008_6_gram25 : Tree 12 := .split 3 0xa5b1a1b8b051 3 11 (-119778883555871) box22008_6_gram26 box22008_6_gram29
private theorem box22008_6_gram25_checked : box22008_6_gram25.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram21_right = true :=
  Tree.checkToFrom_split_eq box22008_6_gram25_run box22008_6_gram25_left_eq box22008_6_gram25_right_eq box22008_6_gram26_checked box22008_6_gram29_checked

def box22008_6_gram21 : Tree 12 := .split 7 0x94609083a273a3b898b3a7b3b083 1 11 (45341255885944) box22008_6_gram22 box22008_6_gram25
private theorem box22008_6_gram21_checked : box22008_6_gram21.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box22008_6_gram21_run box22008_6_gram21_left_eq box22008_6_gram21_right_eq box22008_6_gram22_checked box22008_6_gram25_checked

private def box22008_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram20_right.bind (run row22008Orientation.signs 5 0x32b5b27575b3b753b231))).map Grid.toRows)
private def box22008_6_gram30_run0 : Option (Grid 12) := box22008_6_gram30_run0Rows.map Grid.ofRows
private theorem box22008_6_gram30_run0_eq : (box22008_6_gram20_right.bind (run row22008Orientation.signs 5 0x32b5b27575b3b753b231)) = box22008_6_gram30_run0 := by decide +kernel

private theorem box22008_6_gram30_run : box22008_6_gram20_right.bind (run row22008Orientation.signs 5 0x32b5b27575b3b753b231) = box22008_6_gram30_run0 :=
  box22008_6_gram30_run0_eq

def box22008_6_gram30 : Tree 12 := .close 5 0x32b5b27575b3b753b231
private theorem box22008_6_gram30_checked : box22008_6_gram30.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box22008_6_gram30_run (by decide +kernel)

def box22008_6_gram20 : Tree 12 := .split 0 0x0 3 11 (-103172979953299) box22008_6_gram21 box22008_6_gram30
private theorem box22008_6_gram20_checked : box22008_6_gram20.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram19_left = true :=
  Tree.checkToFrom_split_eq box22008_6_gram20_run box22008_6_gram20_left_eq box22008_6_gram20_right_eq box22008_6_gram21_checked box22008_6_gram30_checked

private def box22008_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram19_right.bind (run row22008Orientation.signs 4 0xa587a7b371b871b5))).map Grid.toRows)
private def box22008_6_gram31_run0 : Option (Grid 12) := box22008_6_gram31_run0Rows.map Grid.ofRows
private theorem box22008_6_gram31_run0_eq : (box22008_6_gram19_right.bind (run row22008Orientation.signs 4 0xa587a7b371b871b5)) = box22008_6_gram31_run0 := by decide +kernel

private theorem box22008_6_gram31_run : box22008_6_gram19_right.bind (run row22008Orientation.signs 4 0xa587a7b371b871b5) = box22008_6_gram31_run0 :=
  box22008_6_gram31_run0_eq

private def box22008_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram31_run0 0 0 3 11 (-103503083950713) false).map Grid.toRows)
private def box22008_6_gram31_left : Option (Grid 12) := box22008_6_gram31_leftRows.map Grid.ofRows
private theorem box22008_6_gram31_left_eq : splitChild? row22008Orientation.signs box22008_6_gram31_run0 0 0 3 11 (-103503083950713) false = box22008_6_gram31_left := by decide +kernel

private def box22008_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram31_run0 0 0 3 11 (-103503083950713) true).map Grid.toRows)
private def box22008_6_gram31_right : Option (Grid 12) := box22008_6_gram31_rightRows.map Grid.ofRows
private theorem box22008_6_gram31_right_eq : splitChild? row22008Orientation.signs box22008_6_gram31_run0 0 0 3 11 (-103503083950713) true = box22008_6_gram31_right := by decide +kernel

private def box22008_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram31_left.bind (run row22008Orientation.signs 6 0x94609083a3b8a2b598b3b273))).map Grid.toRows)
private def box22008_6_gram32_run0 : Option (Grid 12) := box22008_6_gram32_run0Rows.map Grid.ofRows
private theorem box22008_6_gram32_run0_eq : (box22008_6_gram31_left.bind (run row22008Orientation.signs 6 0x94609083a3b8a2b598b3b273)) = box22008_6_gram32_run0 := by decide +kernel

private theorem box22008_6_gram32_run : box22008_6_gram31_left.bind (run row22008Orientation.signs 6 0x94609083a3b8a2b598b3b273) = box22008_6_gram32_run0 :=
  box22008_6_gram32_run0_eq

private def box22008_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram32_run0 0 0 1 11 (91561698861648) false).map Grid.toRows)
private def box22008_6_gram32_left : Option (Grid 12) := box22008_6_gram32_leftRows.map Grid.ofRows
private theorem box22008_6_gram32_left_eq : splitChild? row22008Orientation.signs box22008_6_gram32_run0 0 0 1 11 (91561698861648) false = box22008_6_gram32_left := by decide +kernel

private def box22008_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram32_run0 0 0 1 11 (91561698861648) true).map Grid.toRows)
private def box22008_6_gram32_right : Option (Grid 12) := box22008_6_gram32_rightRows.map Grid.ofRows
private theorem box22008_6_gram32_right_eq : splitChild? row22008Orientation.signs box22008_6_gram32_run0 0 0 1 11 (91561698861648) true = box22008_6_gram32_right := by decide +kernel

private def box22008_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram32_left.bind (run row22008Orientation.signs 5 0xa7b8a1b891b7b781b051))).map Grid.toRows)
private def box22008_6_gram33_run0 : Option (Grid 12) := box22008_6_gram33_run0Rows.map Grid.ofRows
private theorem box22008_6_gram33_run0_eq : (box22008_6_gram32_left.bind (run row22008Orientation.signs 5 0xa7b8a1b891b7b781b051)) = box22008_6_gram33_run0 := by decide +kernel

private theorem box22008_6_gram33_run : box22008_6_gram32_left.bind (run row22008Orientation.signs 5 0xa7b8a1b891b7b781b051) = box22008_6_gram33_run0 :=
  box22008_6_gram33_run0_eq

private def box22008_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram33_run0 0 0 3 11 (-119943935554578) false).map Grid.toRows)
private def box22008_6_gram33_left : Option (Grid 12) := box22008_6_gram33_leftRows.map Grid.ofRows
private theorem box22008_6_gram33_left_eq : splitChild? row22008Orientation.signs box22008_6_gram33_run0 0 0 3 11 (-119943935554578) false = box22008_6_gram33_left := by decide +kernel

private def box22008_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_6_gram33_run0 0 0 3 11 (-119943935554578) true).map Grid.toRows)
private def box22008_6_gram33_right : Option (Grid 12) := box22008_6_gram33_rightRows.map Grid.ofRows
private theorem box22008_6_gram33_right_eq : splitChild? row22008Orientation.signs box22008_6_gram33_run0 0 0 3 11 (-119943935554578) true = box22008_6_gram33_right := by decide +kernel

private def box22008_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram33_left.bind (run row22008Orientation.signs 32 0x71a991a871a8a194a1649481a69061909184948184bab4a884bab4a8b490946084bab4a8a09784a381939183b083a083908343a2b4909460a0b380b39083a273a2538091a9b8a3b898b391b3b083))).map Grid.toRows)
private def box22008_6_gram34_run0 : Option (Grid 12) := box22008_6_gram34_run0Rows.map Grid.ofRows
private theorem box22008_6_gram34_run0_eq : (box22008_6_gram33_left.bind (run row22008Orientation.signs 32 0x71a991a871a8a194a1649481a69061909184948184bab4a884bab4a8b490946084bab4a8a09784a381939183b083a083908343a2b4909460a0b380b39083a273a2538091a9b8a3b898b391b3b083)) = box22008_6_gram34_run0 := by decide +kernel

private def box22008_6_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram34_run0.bind (run row22008Orientation.signs 7 0x71a991a871a8a194a1649481a690))).map Grid.toRows)
private def box22008_6_gram34_run32 : Option (Grid 12) := box22008_6_gram34_run32Rows.map Grid.ofRows
private theorem box22008_6_gram34_run32_eq : (box22008_6_gram34_run0.bind (run row22008Orientation.signs 7 0x71a991a871a8a194a1649481a690)) = box22008_6_gram34_run32 := by decide +kernel

private theorem box22008_6_gram34_run : box22008_6_gram33_left.bind (run row22008Orientation.signs 39 0x71a991a871a8a194a1649481a69061909184948184bab4a884bab4a8b490946084bab4a8a09784a381939183b083a083908343a2b4909460a0b380b39083a273a2538091a9b8a3b898b391b3b083) = box22008_6_gram34_run32 :=
  run_from_eq row22008Orientation.signs 32 7 0x71a991a871a8a194a1649481a69061909184948184bab4a884bab4a8b490946084bab4a8a09784a381939183b083a083908343a2b4909460a0b380b39083a273a2538091a9b8a3b898b391b3b083 box22008_6_gram34_run0_eq (box22008_6_gram34_run32_eq)

def box22008_6_gram34 : Tree 12 := .close 39 0x71a991a871a8a194a1649481a69061909184948184bab4a884bab4a8b490946084bab4a8a09784a381939183b083a083908343a2b4909460a0b380b39083a273a2538091a9b8a3b898b391b3b083
private theorem box22008_6_gram34_checked : box22008_6_gram34.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram33_left = true :=
  Tree.checkToFrom_close_eq box22008_6_gram34_run (by decide +kernel)

private def box22008_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram33_right.bind (run row22008Orientation.signs 25 0x76212130321061b771b661a421a4a164a273a25361b0b690a690a097a094a5b3a0b3a08390837083a9b8a3b898b380b3b083))).map Grid.toRows)
private def box22008_6_gram35_run0 : Option (Grid 12) := box22008_6_gram35_run0Rows.map Grid.ofRows
private theorem box22008_6_gram35_run0_eq : (box22008_6_gram33_right.bind (run row22008Orientation.signs 25 0x76212130321061b771b661a421a4a164a273a25361b0b690a690a097a094a5b3a0b3a08390837083a9b8a3b898b380b3b083)) = box22008_6_gram35_run0 := by decide +kernel

private theorem box22008_6_gram35_run : box22008_6_gram33_right.bind (run row22008Orientation.signs 25 0x76212130321061b771b661a421a4a164a273a25361b0b690a690a097a094a5b3a0b3a08390837083a9b8a3b898b380b3b083) = box22008_6_gram35_run0 :=
  box22008_6_gram35_run0_eq

def box22008_6_gram35 : Tree 12 := .close 25 0x76212130321061b771b661a421a4a164a273a25361b0b690a690a097a094a5b3a0b3a08390837083a9b8a3b898b380b3b083
private theorem box22008_6_gram35_checked : box22008_6_gram35.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram33_right = true :=
  Tree.checkToFrom_close_eq box22008_6_gram35_run (by decide +kernel)

def box22008_6_gram33 : Tree 12 := .split 5 0xa7b8a1b891b7b781b051 3 11 (-119943935554578) box22008_6_gram34 box22008_6_gram35
private theorem box22008_6_gram33_checked : box22008_6_gram33.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram32_left = true :=
  Tree.checkToFrom_split_eq box22008_6_gram33_run box22008_6_gram33_left_eq box22008_6_gram33_right_eq box22008_6_gram34_checked box22008_6_gram35_checked

private def box22008_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram32_right.bind (run row22008Orientation.signs 32 0x543254b143b142b1b4a1b37153714321b490321073b8a1b8a1b781b7b275b175217521a4b083a273a253a5b175b1b78153718031a7b8a1b871b881b771b5b781b051))).map Grid.toRows)
private def box22008_6_gram36_run0 : Option (Grid 12) := box22008_6_gram36_run0Rows.map Grid.ofRows
private theorem box22008_6_gram36_run0_eq : (box22008_6_gram32_right.bind (run row22008Orientation.signs 32 0x543254b143b142b1b4a1b37153714321b490321073b8a1b8a1b781b7b275b175217521a4b083a273a253a5b175b1b78153718031a7b8a1b871b881b771b5b781b051)) = box22008_6_gram36_run0 := by decide +kernel

private def box22008_6_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram36_run0.bind (run row22008Orientation.signs 1 0x5432))).map Grid.toRows)
private def box22008_6_gram36_run32 : Option (Grid 12) := box22008_6_gram36_run32Rows.map Grid.ofRows
private theorem box22008_6_gram36_run32_eq : (box22008_6_gram36_run0.bind (run row22008Orientation.signs 1 0x5432)) = box22008_6_gram36_run32 := by decide +kernel

private theorem box22008_6_gram36_run : box22008_6_gram32_right.bind (run row22008Orientation.signs 33 0x543254b143b142b1b4a1b37153714321b490321073b8a1b8a1b781b7b275b175217521a4b083a273a253a5b175b1b78153718031a7b8a1b871b881b771b5b781b051) = box22008_6_gram36_run32 :=
  run_from_eq row22008Orientation.signs 32 1 0x543254b143b142b1b4a1b37153714321b490321073b8a1b8a1b781b7b275b175217521a4b083a273a253a5b175b1b78153718031a7b8a1b871b881b771b5b781b051 box22008_6_gram36_run0_eq (box22008_6_gram36_run32_eq)

def box22008_6_gram36 : Tree 12 := .close 33 0x543254b143b142b1b4a1b37153714321b490321073b8a1b8a1b781b7b275b175217521a4b083a273a253a5b175b1b78153718031a7b8a1b871b881b771b5b781b051
private theorem box22008_6_gram36_checked : box22008_6_gram36.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram32_right = true :=
  Tree.checkToFrom_close_eq box22008_6_gram36_run (by decide +kernel)

def box22008_6_gram32 : Tree 12 := .split 6 0x94609083a3b8a2b598b3b273 1 11 (91561698861648) box22008_6_gram33 box22008_6_gram36
private theorem box22008_6_gram32_checked : box22008_6_gram32.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram31_left = true :=
  Tree.checkToFrom_split_eq box22008_6_gram32_run box22008_6_gram32_left_eq box22008_6_gram32_right_eq box22008_6_gram33_checked box22008_6_gram36_checked

private def box22008_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram31_right.bind (run row22008Orientation.signs 1 0x73b5))).map Grid.toRows)
private def box22008_6_gram37_run0 : Option (Grid 12) := box22008_6_gram37_run0Rows.map Grid.ofRows
private theorem box22008_6_gram37_run0_eq : (box22008_6_gram31_right.bind (run row22008Orientation.signs 1 0x73b5)) = box22008_6_gram37_run0 := by decide +kernel

private theorem box22008_6_gram37_run : box22008_6_gram31_right.bind (run row22008Orientation.signs 1 0x73b5) = box22008_6_gram37_run0 :=
  box22008_6_gram37_run0_eq

def box22008_6_gram37 : Tree 12 := .close 1 0x73b5
private theorem box22008_6_gram37_checked : box22008_6_gram37.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box22008_6_gram37_run (by decide +kernel)

def box22008_6_gram31 : Tree 12 := .split 4 0xa587a7b371b871b5 3 11 (-103503083950713) box22008_6_gram32 box22008_6_gram37
private theorem box22008_6_gram31_checked : box22008_6_gram31.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box22008_6_gram31_run box22008_6_gram31_left_eq box22008_6_gram31_right_eq box22008_6_gram32_checked box22008_6_gram37_checked

def box22008_6_gram19 : Tree 12 := .split 5 0x7120b3757064715373b8 1 11 (68451477373796) box22008_6_gram20 box22008_6_gram31
private theorem box22008_6_gram19_checked : box22008_6_gram19.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box22008_6_gram19_run box22008_6_gram19_left_eq box22008_6_gram19_right_eq box22008_6_gram20_checked box22008_6_gram31_checked

def box22008_6_gram1 : Tree 12 := .split 8 0x21303210215332102153502121303210 3 11 (-136384787158443) box22008_6_gram2 box22008_6_gram19
private theorem box22008_6_gram1_checked : box22008_6_gram1.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box22008_6_gram1_run box22008_6_gram1_left_eq box22008_6_gram1_right_eq box22008_6_gram2_checked box22008_6_gram19_checked

private def box22008_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_6_gram0_right.bind (run row22008Orientation.signs 5 0xb18771b5b153b3517120))).map Grid.toRows)
private def box22008_6_gram38_run0 : Option (Grid 12) := box22008_6_gram38_run0Rows.map Grid.ofRows
private theorem box22008_6_gram38_run0_eq : (box22008_6_gram0_right.bind (run row22008Orientation.signs 5 0xb18771b5b153b3517120)) = box22008_6_gram38_run0 := by decide +kernel

private theorem box22008_6_gram38_run : box22008_6_gram0_right.bind (run row22008Orientation.signs 5 0xb18771b5b153b3517120) = box22008_6_gram38_run0 :=
  box22008_6_gram38_run0_eq

def box22008_6_gram38 : Tree 12 := .close 5 0xb18771b5b153b3517120
private theorem box22008_6_gram38_checked : box22008_6_gram38.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box22008_6_gram38_run (by decide +kernel)

def box22008_6_gram0 : Tree 12 := .split 16 0x718521538051502121303210b375215374902130321073857094946021303210 1 11 (114671920349500) box22008_6_gram1 box22008_6_gram38
private theorem box22008_6_gram0_checked : box22008_6_gram0.checkToFrom row22008Orientation.signs (fun _ => false) box22008_6_start = true :=
  Tree.checkToFrom_split_eq box22008_6_gram0_run box22008_6_gram0_left_eq box22008_6_gram0_right_eq box22008_6_gram1_checked box22008_6_gram38_checked

def box22008_6 : CoherenceTree 12 := .box box22008_6_gram0

theorem box22008_6_checked : box22008_6.withAngles row22008Pattern row22008Orientation.signs row22008Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22008Pattern) (s := row22008Orientation.signs) (cuts := row22008Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box22008_6_gram0)
    box22008_6_start_eq box22008_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
