module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10542 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10542_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10542Pattern row10542Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box10542_11_start : Option (Grid 12) := box10542_11_startRows.map Grid.ofRows
private theorem box10542_11_start_eq : (some (angleStart row10542Pattern row10542Cuts (207851678114774, 208221114021707))) = box10542_11_start := by decide +kernel

private def box10542_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_start.bind (run row10542Orientation.signs 21 0x21303210213032102130321021303210b0919031403121303210a9b4a1b4b194a0839083439121303210))).map Grid.toRows)
private def box10542_11_gram0_run0 : Option (Grid 12) := box10542_11_gram0_run0Rows.map Grid.ofRows
private theorem box10542_11_gram0_run0_eq : (box10542_11_start.bind (run row10542Orientation.signs 21 0x21303210213032102130321021303210b0919031403121303210a9b4a1b4b194a0839083439121303210)) = box10542_11_gram0_run0 := by decide +kernel

private theorem box10542_11_gram0_run : box10542_11_start.bind (run row10542Orientation.signs 21 0x21303210213032102130321021303210b0919031403121303210a9b4a1b4b194a0839083439121303210) = box10542_11_gram0_run0 :=
  box10542_11_gram0_run0_eq

private def box10542_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram0_run0 0 0 1 10 (126123369481310) false).map Grid.toRows)
private def box10542_11_gram0_left : Option (Grid 12) := box10542_11_gram0_leftRows.map Grid.ofRows
private theorem box10542_11_gram0_left_eq : splitChild? row10542Orientation.signs box10542_11_gram0_run0 0 0 1 10 (126123369481310) false = box10542_11_gram0_left := by decide +kernel

private def box10542_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram0_run0 0 0 1 10 (126123369481310) true).map Grid.toRows)
private def box10542_11_gram0_right : Option (Grid 12) := box10542_11_gram0_rightRows.map Grid.ofRows
private theorem box10542_11_gram0_right_eq : splitChild? row10542Orientation.signs box10542_11_gram0_run0 0 0 1 10 (126123369481310) true = box10542_11_gram0_right := by decide +kernel

private def box10542_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram0_left.bind (run row10542Orientation.signs 11 0x81434310403143104031431040314310b1a440314310))).map Grid.toRows)
private def box10542_11_gram1_run0 : Option (Grid 12) := box10542_11_gram1_run0Rows.map Grid.ofRows
private theorem box10542_11_gram1_run0_eq : (box10542_11_gram0_left.bind (run row10542Orientation.signs 11 0x81434310403143104031431040314310b1a440314310)) = box10542_11_gram1_run0 := by decide +kernel

private theorem box10542_11_gram1_run : box10542_11_gram0_left.bind (run row10542Orientation.signs 11 0x81434310403143104031431040314310b1a440314310) = box10542_11_gram1_run0 :=
  box10542_11_gram1_run0_eq

private def box10542_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram1_run0 0 0 1 8 (152494108049877) false).map Grid.toRows)
private def box10542_11_gram1_left : Option (Grid 12) := box10542_11_gram1_leftRows.map Grid.ofRows
private theorem box10542_11_gram1_left_eq : splitChild? row10542Orientation.signs box10542_11_gram1_run0 0 0 1 8 (152494108049877) false = box10542_11_gram1_left := by decide +kernel

private def box10542_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram1_run0 0 0 1 8 (152494108049877) true).map Grid.toRows)
private def box10542_11_gram1_right : Option (Grid 12) := box10542_11_gram1_rightRows.map Grid.ofRows
private theorem box10542_11_gram1_right_eq : splitChild? row10542Orientation.signs box10542_11_gram1_run0 0 0 1 8 (152494108049877) true = box10542_11_gram1_right := by decide +kernel

private def box10542_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram1_left.bind (run row10542Orientation.signs 26 0x312021baa286a1b4a894b1848143b2a14391ba41a941a6808230a21060a8a1b4a0b4a894b1849184b0848143a9814381a0818041))).map Grid.toRows)
private def box10542_11_gram2_run0 : Option (Grid 12) := box10542_11_gram2_run0Rows.map Grid.ofRows
private theorem box10542_11_gram2_run0_eq : (box10542_11_gram1_left.bind (run row10542Orientation.signs 26 0x312021baa286a1b4a894b1848143b2a14391ba41a941a6808230a21060a8a1b4a0b4a894b1849184b0848143a9814381a0818041)) = box10542_11_gram2_run0 := by decide +kernel

private theorem box10542_11_gram2_run : box10542_11_gram1_left.bind (run row10542Orientation.signs 26 0x312021baa286a1b4a894b1848143b2a14391ba41a941a6808230a21060a8a1b4a0b4a894b1849184b0848143a9814381a0818041) = box10542_11_gram2_run0 :=
  box10542_11_gram2_run0_eq

def box10542_11_gram2 : Tree 12 := .close 26 0x312021baa286a1b4a894b1848143b2a14391ba41a941a6808230a21060a8a1b4a0b4a894b1849184b0848143a9814381a0818041
private theorem box10542_11_gram2_checked : box10542_11_gram2.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box10542_11_gram2_run (by decide +kernel)

private def box10542_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram1_right.bind (run row10542Orientation.signs 3 0xa1b4b1849184))).map Grid.toRows)
private def box10542_11_gram3_run0 : Option (Grid 12) := box10542_11_gram3_run0Rows.map Grid.ofRows
private theorem box10542_11_gram3_run0_eq : (box10542_11_gram1_right.bind (run row10542Orientation.signs 3 0xa1b4b1849184)) = box10542_11_gram3_run0 := by decide +kernel

private theorem box10542_11_gram3_run : box10542_11_gram1_right.bind (run row10542Orientation.signs 3 0xa1b4b1849184) = box10542_11_gram3_run0 :=
  box10542_11_gram3_run0_eq

private def box10542_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram3_run0 0 0 1 10 (85206494018334) false).map Grid.toRows)
private def box10542_11_gram3_left : Option (Grid 12) := box10542_11_gram3_leftRows.map Grid.ofRows
private theorem box10542_11_gram3_left_eq : splitChild? row10542Orientation.signs box10542_11_gram3_run0 0 0 1 10 (85206494018334) false = box10542_11_gram3_left := by decide +kernel

private def box10542_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram3_run0 0 0 1 10 (85206494018334) true).map Grid.toRows)
private def box10542_11_gram3_right : Option (Grid 12) := box10542_11_gram3_rightRows.map Grid.ofRows
private theorem box10542_11_gram3_right_eq : splitChild? row10542Orientation.signs box10542_11_gram3_run0 0 0 1 10 (85206494018334) true = box10542_11_gram3_right := by decide +kernel

private def box10542_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram3_left.bind (run row10542Orientation.signs 4 0xa89487a3a391a941))).map Grid.toRows)
private def box10542_11_gram4_run0 : Option (Grid 12) := box10542_11_gram4_run0Rows.map Grid.ofRows
private theorem box10542_11_gram4_run0_eq : (box10542_11_gram3_left.bind (run row10542Orientation.signs 4 0xa89487a3a391a941)) = box10542_11_gram4_run0 := by decide +kernel

private theorem box10542_11_gram4_run : box10542_11_gram3_left.bind (run row10542Orientation.signs 4 0xa89487a3a391a941) = box10542_11_gram4_run0 :=
  box10542_11_gram4_run0_eq

private def box10542_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram4_run0 0 0 1 8 (180357611035792) false).map Grid.toRows)
private def box10542_11_gram4_left : Option (Grid 12) := box10542_11_gram4_leftRows.map Grid.ofRows
private theorem box10542_11_gram4_left_eq : splitChild? row10542Orientation.signs box10542_11_gram4_run0 0 0 1 8 (180357611035792) false = box10542_11_gram4_left := by decide +kernel

private def box10542_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram4_run0 0 0 1 8 (180357611035792) true).map Grid.toRows)
private def box10542_11_gram4_right : Option (Grid 12) := box10542_11_gram4_rightRows.map Grid.ofRows
private theorem box10542_11_gram4_right_eq : splitChild? row10542Orientation.signs box10542_11_gram4_run0 0 0 1 8 (180357611035792) true = box10542_11_gram4_right := by decide +kernel

private def box10542_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram4_left.bind (run row10542Orientation.signs 7 0x91a79786a98491847183a87387a1))).map Grid.toRows)
private def box10542_11_gram5_run0 : Option (Grid 12) := box10542_11_gram5_run0Rows.map Grid.ofRows
private theorem box10542_11_gram5_run0_eq : (box10542_11_gram4_left.bind (run row10542Orientation.signs 7 0x91a79786a98491847183a87387a1)) = box10542_11_gram5_run0 := by decide +kernel

private theorem box10542_11_gram5_run : box10542_11_gram4_left.bind (run row10542Orientation.signs 7 0x91a79786a98491847183a87387a1) = box10542_11_gram5_run0 :=
  box10542_11_gram5_run0_eq

def box10542_11_gram5 : Tree 12 := .close 7 0x91a79786a98491847183a87387a1
private theorem box10542_11_gram5_checked : box10542_11_gram5.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box10542_11_gram5_run (by decide +kernel)

private def box10542_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram4_right.bind (run row10542Orientation.signs 4 0xa87387a1a3919184))).map Grid.toRows)
private def box10542_11_gram6_run0 : Option (Grid 12) := box10542_11_gram6_run0Rows.map Grid.ofRows
private theorem box10542_11_gram6_run0_eq : (box10542_11_gram4_right.bind (run row10542Orientation.signs 4 0xa87387a1a3919184)) = box10542_11_gram6_run0 := by decide +kernel

private theorem box10542_11_gram6_run : box10542_11_gram4_right.bind (run row10542Orientation.signs 4 0xa87387a1a3919184) = box10542_11_gram6_run0 :=
  box10542_11_gram6_run0_eq

def box10542_11_gram6 : Tree 12 := .close 4 0xa87387a1a3919184
private theorem box10542_11_gram6_checked : box10542_11_gram6.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box10542_11_gram6_run (by decide +kernel)

def box10542_11_gram4 : Tree 12 := .split 4 0xa89487a3a391a941 1 8 (180357611035792) box10542_11_gram5 box10542_11_gram6
private theorem box10542_11_gram4_checked : box10542_11_gram4.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box10542_11_gram4_run box10542_11_gram4_left_eq box10542_11_gram4_right_eq box10542_11_gram5_checked box10542_11_gram6_checked

private def box10542_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram3_right.bind (run row10542Orientation.signs 1 0xa041))).map Grid.toRows)
private def box10542_11_gram7_run0 : Option (Grid 12) := box10542_11_gram7_run0Rows.map Grid.ofRows
private theorem box10542_11_gram7_run0_eq : (box10542_11_gram3_right.bind (run row10542Orientation.signs 1 0xa041)) = box10542_11_gram7_run0 := by decide +kernel

private theorem box10542_11_gram7_run : box10542_11_gram3_right.bind (run row10542Orientation.signs 1 0xa041) = box10542_11_gram7_run0 :=
  box10542_11_gram7_run0_eq

private def box10542_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram7_run0 0 0 1 8 (180357611035792) false).map Grid.toRows)
private def box10542_11_gram7_left : Option (Grid 12) := box10542_11_gram7_leftRows.map Grid.ofRows
private theorem box10542_11_gram7_left_eq : splitChild? row10542Orientation.signs box10542_11_gram7_run0 0 0 1 8 (180357611035792) false = box10542_11_gram7_left := by decide +kernel

private def box10542_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram7_run0 0 0 1 8 (180357611035792) true).map Grid.toRows)
private def box10542_11_gram7_right : Option (Grid 12) := box10542_11_gram7_rightRows.map Grid.ofRows
private theorem box10542_11_gram7_right_eq : splitChild? row10542Orientation.signs box10542_11_gram7_run0 0 0 1 8 (180357611035792) true = box10542_11_gram7_right := by decide +kernel

private def box10542_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram7_left.bind (run row10542Orientation.signs 21 0x906292312130321021ba60a8a286908482b1b2a1a286a89493844391ba41a941a680b1849184a0818031))).map Grid.toRows)
private def box10542_11_gram8_run0 : Option (Grid 12) := box10542_11_gram8_run0Rows.map Grid.ofRows
private theorem box10542_11_gram8_run0_eq : (box10542_11_gram7_left.bind (run row10542Orientation.signs 21 0x906292312130321021ba60a8a286908482b1b2a1a286a89493844391ba41a941a680b1849184a0818031)) = box10542_11_gram8_run0 := by decide +kernel

private theorem box10542_11_gram8_run : box10542_11_gram7_left.bind (run row10542Orientation.signs 21 0x906292312130321021ba60a8a286908482b1b2a1a286a89493844391ba41a941a680b1849184a0818031) = box10542_11_gram8_run0 :=
  box10542_11_gram8_run0_eq

def box10542_11_gram8 : Tree 12 := .close 21 0x906292312130321021ba60a8a286908482b1b2a1a286a89493844391ba41a941a680b1849184a0818031
private theorem box10542_11_gram8_checked : box10542_11_gram8.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box10542_11_gram8_run (by decide +kernel)

private def box10542_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram7_right.bind (run row10542Orientation.signs 5 0x43918230b18491848031))).map Grid.toRows)
private def box10542_11_gram9_run0 : Option (Grid 12) := box10542_11_gram9_run0Rows.map Grid.ofRows
private theorem box10542_11_gram9_run0_eq : (box10542_11_gram7_right.bind (run row10542Orientation.signs 5 0x43918230b18491848031)) = box10542_11_gram9_run0 := by decide +kernel

private theorem box10542_11_gram9_run : box10542_11_gram7_right.bind (run row10542Orientation.signs 5 0x43918230b18491848031) = box10542_11_gram9_run0 :=
  box10542_11_gram9_run0_eq

private def box10542_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram9_run0 0 0 1 10 (105664931749822) false).map Grid.toRows)
private def box10542_11_gram9_left : Option (Grid 12) := box10542_11_gram9_leftRows.map Grid.ofRows
private theorem box10542_11_gram9_left_eq : splitChild? row10542Orientation.signs box10542_11_gram9_run0 0 0 1 10 (105664931749822) false = box10542_11_gram9_left := by decide +kernel

private def box10542_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram9_run0 0 0 1 10 (105664931749822) true).map Grid.toRows)
private def box10542_11_gram9_right : Option (Grid 12) := box10542_11_gram9_rightRows.map Grid.ofRows
private theorem box10542_11_gram9_right_eq : splitChild? row10542Orientation.signs box10542_11_gram9_run0 0 0 1 10 (105664931749822) true = box10542_11_gram9_right := by decide +kernel

private def box10542_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram9_left.bind (run row10542Orientation.signs 20 0xa2b5b2a1a2b5b2a1a2b5b2a1a2b5b2a1a2b5b2a1a2b5b2a1a2b5b2a1a286a680a894a081ba41a941))).map Grid.toRows)
private def box10542_11_gram10_run0 : Option (Grid 12) := box10542_11_gram10_run0Rows.map Grid.ofRows
private theorem box10542_11_gram10_run0_eq : (box10542_11_gram9_left.bind (run row10542Orientation.signs 20 0xa2b5b2a1a2b5b2a1a2b5b2a1a2b5b2a1a2b5b2a1a2b5b2a1a2b5b2a1a286a680a894a081ba41a941)) = box10542_11_gram10_run0 := by decide +kernel

private theorem box10542_11_gram10_run : box10542_11_gram9_left.bind (run row10542Orientation.signs 20 0xa2b5b2a1a2b5b2a1a2b5b2a1a2b5b2a1a2b5b2a1a2b5b2a1a2b5b2a1a286a680a894a081ba41a941) = box10542_11_gram10_run0 :=
  box10542_11_gram10_run0_eq

private def box10542_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram10_run0 0 0 1 8 (194289362528749) false).map Grid.toRows)
private def box10542_11_gram10_left : Option (Grid 12) := box10542_11_gram10_leftRows.map Grid.ofRows
private theorem box10542_11_gram10_left_eq : splitChild? row10542Orientation.signs box10542_11_gram10_run0 0 0 1 8 (194289362528749) false = box10542_11_gram10_left := by decide +kernel

private def box10542_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram10_run0 0 0 1 8 (194289362528749) true).map Grid.toRows)
private def box10542_11_gram10_right : Option (Grid 12) := box10542_11_gram10_rightRows.map Grid.ofRows
private theorem box10542_11_gram10_right_eq : splitChild? row10542Orientation.signs box10542_11_gram10_run0 0 0 1 8 (194289362528749) true = box10542_11_gram10_right := by decide +kernel

private def box10542_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram10_left.bind (run row10542Orientation.signs 15 0x9062923190312130321021ba93b860a8a2b5b384b1849184b2a14381a081))).map Grid.toRows)
private def box10542_11_gram11_run0 : Option (Grid 12) := box10542_11_gram11_run0Rows.map Grid.ofRows
private theorem box10542_11_gram11_run0_eq : (box10542_11_gram10_left.bind (run row10542Orientation.signs 15 0x9062923190312130321021ba93b860a8a2b5b384b1849184b2a14381a081)) = box10542_11_gram11_run0 := by decide +kernel

private theorem box10542_11_gram11_run : box10542_11_gram10_left.bind (run row10542Orientation.signs 15 0x9062923190312130321021ba93b860a8a2b5b384b1849184b2a14381a081) = box10542_11_gram11_run0 :=
  box10542_11_gram11_run0_eq

def box10542_11_gram11 : Tree 12 := .close 15 0x9062923190312130321021ba93b860a8a2b5b384b1849184b2a14381a081
private theorem box10542_11_gram11_checked : box10542_11_gram11.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box10542_11_gram11_run (by decide +kernel)

private def box10542_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram10_right.bind (run row10542Orientation.signs 10 0x9062923190312130321021ba60a8a2b5ba41b184))).map Grid.toRows)
private def box10542_11_gram12_run0 : Option (Grid 12) := box10542_11_gram12_run0Rows.map Grid.ofRows
private theorem box10542_11_gram12_run0_eq : (box10542_11_gram10_right.bind (run row10542Orientation.signs 10 0x9062923190312130321021ba60a8a2b5ba41b184)) = box10542_11_gram12_run0 := by decide +kernel

private theorem box10542_11_gram12_run : box10542_11_gram10_right.bind (run row10542Orientation.signs 10 0x9062923190312130321021ba60a8a2b5ba41b184) = box10542_11_gram12_run0 :=
  box10542_11_gram12_run0_eq

def box10542_11_gram12 : Tree 12 := .close 10 0x9062923190312130321021ba60a8a2b5ba41b184
private theorem box10542_11_gram12_checked : box10542_11_gram12.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box10542_11_gram12_run (by decide +kernel)

def box10542_11_gram10 : Tree 12 := .split 20 0xa2b5b2a1a2b5b2a1a2b5b2a1a2b5b2a1a2b5b2a1a2b5b2a1a2b5b2a1a286a680a894a081ba41a941 1 8 (194289362528749) box10542_11_gram11 box10542_11_gram12
private theorem box10542_11_gram10_checked : box10542_11_gram10.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box10542_11_gram10_run box10542_11_gram10_left_eq box10542_11_gram10_right_eq box10542_11_gram11_checked box10542_11_gram12_checked

private def box10542_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram9_right.bind (run row10542Orientation.signs 1 0xa041))).map Grid.toRows)
private def box10542_11_gram13_run0 : Option (Grid 12) := box10542_11_gram13_run0Rows.map Grid.ofRows
private theorem box10542_11_gram13_run0_eq : (box10542_11_gram9_right.bind (run row10542Orientation.signs 1 0xa041)) = box10542_11_gram13_run0 := by decide +kernel

private theorem box10542_11_gram13_run : box10542_11_gram9_right.bind (run row10542Orientation.signs 1 0xa041) = box10542_11_gram13_run0 :=
  box10542_11_gram13_run0_eq

private def box10542_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram13_run0 0 0 1 8 (194289362528749) false).map Grid.toRows)
private def box10542_11_gram13_left : Option (Grid 12) := box10542_11_gram13_leftRows.map Grid.ofRows
private theorem box10542_11_gram13_left_eq : splitChild? row10542Orientation.signs box10542_11_gram13_run0 0 0 1 8 (194289362528749) false = box10542_11_gram13_left := by decide +kernel

private def box10542_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram13_run0 0 0 1 8 (194289362528749) true).map Grid.toRows)
private def box10542_11_gram13_right : Option (Grid 12) := box10542_11_gram13_rightRows.map Grid.ofRows
private theorem box10542_11_gram13_right_eq : splitChild? row10542Orientation.signs box10542_11_gram13_run0 0 0 1 8 (194289362528749) true = box10542_11_gram13_right := by decide +kernel

private def box10542_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram13_left.bind (run row10542Orientation.signs 9 0x9062923190312130321021a060a89184a081))).map Grid.toRows)
private def box10542_11_gram14_run0 : Option (Grid 12) := box10542_11_gram14_run0Rows.map Grid.ofRows
private theorem box10542_11_gram14_run0_eq : (box10542_11_gram13_left.bind (run row10542Orientation.signs 9 0x9062923190312130321021a060a89184a081)) = box10542_11_gram14_run0 := by decide +kernel

private theorem box10542_11_gram14_run : box10542_11_gram13_left.bind (run row10542Orientation.signs 9 0x9062923190312130321021a060a89184a081) = box10542_11_gram14_run0 :=
  box10542_11_gram14_run0_eq

def box10542_11_gram14 : Tree 12 := .close 9 0x9062923190312130321021a060a89184a081
private theorem box10542_11_gram14_checked : box10542_11_gram14.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box10542_11_gram14_run (by decide +kernel)

private def box10542_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram13_right.bind (run row10542Orientation.signs 22 0x10b9b098b09490629231903140313240421093b843b860a8b384b3914391403142a0b18491844381a0818031))).map Grid.toRows)
private def box10542_11_gram15_run0 : Option (Grid 12) := box10542_11_gram15_run0Rows.map Grid.ofRows
private theorem box10542_11_gram15_run0_eq : (box10542_11_gram13_right.bind (run row10542Orientation.signs 22 0x10b9b098b09490629231903140313240421093b843b860a8b384b3914391403142a0b18491844381a0818031)) = box10542_11_gram15_run0 := by decide +kernel

private theorem box10542_11_gram15_run : box10542_11_gram13_right.bind (run row10542Orientation.signs 22 0x10b9b098b09490629231903140313240421093b843b860a8b384b3914391403142a0b18491844381a0818031) = box10542_11_gram15_run0 :=
  box10542_11_gram15_run0_eq

def box10542_11_gram15 : Tree 12 := .close 22 0x10b9b098b09490629231903140313240421093b843b860a8b384b3914391403142a0b18491844381a0818031
private theorem box10542_11_gram15_checked : box10542_11_gram15.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box10542_11_gram15_run (by decide +kernel)

def box10542_11_gram13 : Tree 12 := .split 1 0xa041 1 8 (194289362528749) box10542_11_gram14 box10542_11_gram15
private theorem box10542_11_gram13_checked : box10542_11_gram13.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box10542_11_gram13_run box10542_11_gram13_left_eq box10542_11_gram13_right_eq box10542_11_gram14_checked box10542_11_gram15_checked

def box10542_11_gram9 : Tree 12 := .split 5 0x43918230b18491848031 1 10 (105664931749822) box10542_11_gram10 box10542_11_gram13
private theorem box10542_11_gram9_checked : box10542_11_gram9.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box10542_11_gram9_run box10542_11_gram9_left_eq box10542_11_gram9_right_eq box10542_11_gram10_checked box10542_11_gram13_checked

def box10542_11_gram7 : Tree 12 := .split 1 0xa041 1 8 (180357611035792) box10542_11_gram8 box10542_11_gram9
private theorem box10542_11_gram7_checked : box10542_11_gram7.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box10542_11_gram7_run box10542_11_gram7_left_eq box10542_11_gram7_right_eq box10542_11_gram8_checked box10542_11_gram9_checked

def box10542_11_gram3 : Tree 12 := .split 3 0xa1b4b1849184 1 10 (85206494018334) box10542_11_gram4 box10542_11_gram7
private theorem box10542_11_gram3_checked : box10542_11_gram3.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box10542_11_gram3_run box10542_11_gram3_left_eq box10542_11_gram3_right_eq box10542_11_gram4_checked box10542_11_gram7_checked

def box10542_11_gram1 : Tree 12 := .split 11 0x81434310403143104031431040314310b1a440314310 1 8 (152494108049877) box10542_11_gram2 box10542_11_gram3
private theorem box10542_11_gram1_checked : box10542_11_gram1.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box10542_11_gram1_run box10542_11_gram1_left_eq box10542_11_gram1_right_eq box10542_11_gram2_checked box10542_11_gram3_checked

private def box10542_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram0_right.bind (run row10542Orientation.signs 5 0x81434310a04140314310))).map Grid.toRows)
private def box10542_11_gram16_run0 : Option (Grid 12) := box10542_11_gram16_run0Rows.map Grid.ofRows
private theorem box10542_11_gram16_run0_eq : (box10542_11_gram0_right.bind (run row10542Orientation.signs 5 0x81434310a04140314310)) = box10542_11_gram16_run0 := by decide +kernel

private theorem box10542_11_gram16_run : box10542_11_gram0_right.bind (run row10542Orientation.signs 5 0x81434310a04140314310) = box10542_11_gram16_run0 :=
  box10542_11_gram16_run0_eq

private def box10542_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram16_run0 0 0 1 8 (152494108049877) false).map Grid.toRows)
private def box10542_11_gram16_left : Option (Grid 12) := box10542_11_gram16_leftRows.map Grid.ofRows
private theorem box10542_11_gram16_left_eq : splitChild? row10542Orientation.signs box10542_11_gram16_run0 0 0 1 8 (152494108049877) false = box10542_11_gram16_left := by decide +kernel

private def box10542_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram16_run0 0 0 1 8 (152494108049877) true).map Grid.toRows)
private def box10542_11_gram16_right : Option (Grid 12) := box10542_11_gram16_rightRows.map Grid.ofRows
private theorem box10542_11_gram16_right_eq : splitChild? row10542Orientation.signs box10542_11_gram16_run0 0 0 1 8 (152494108049877) true = box10542_11_gram16_right := by decide +kernel

private def box10542_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram16_left.bind (run row10542Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10542_11_gram17_run0 : Option (Grid 12) := box10542_11_gram17_run0Rows.map Grid.ofRows
private theorem box10542_11_gram17_run0_eq : (box10542_11_gram16_left.bind (run row10542Orientation.signs 5 0x30414380804140314381)) = box10542_11_gram17_run0 := by decide +kernel

private theorem box10542_11_gram17_run : box10542_11_gram16_left.bind (run row10542Orientation.signs 5 0x30414380804140314381) = box10542_11_gram17_run0 :=
  box10542_11_gram17_run0_eq

def box10542_11_gram17 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10542_11_gram17_checked : box10542_11_gram17.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box10542_11_gram17_run (by decide +kernel)

private theorem box10542_11_gram18_run : box10542_11_gram16_right.bind (run row10542Orientation.signs 0 0x0) = box10542_11_gram16_right :=
  run_from_zero row10542Orientation.signs 0 box10542_11_gram16_right

private def box10542_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram16_right 0 0 1 10 (167172241751508) false).map Grid.toRows)
private def box10542_11_gram18_left : Option (Grid 12) := box10542_11_gram18_leftRows.map Grid.ofRows
private theorem box10542_11_gram18_left_eq : splitChild? row10542Orientation.signs box10542_11_gram16_right 0 0 1 10 (167172241751508) false = box10542_11_gram18_left := by decide +kernel

private def box10542_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram16_right 0 0 1 10 (167172241751508) true).map Grid.toRows)
private def box10542_11_gram18_right : Option (Grid 12) := box10542_11_gram18_rightRows.map Grid.ofRows
private theorem box10542_11_gram18_right_eq : splitChild? row10542Orientation.signs box10542_11_gram16_right 0 0 1 10 (167172241751508) true = box10542_11_gram18_right := by decide +kernel

private theorem box10542_11_gram19_run : box10542_11_gram18_left.bind (run row10542Orientation.signs 0 0x0) = box10542_11_gram18_left :=
  run_from_zero row10542Orientation.signs 0 box10542_11_gram18_left

private def box10542_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram18_left 0 0 1 8 (180357611035792) false).map Grid.toRows)
private def box10542_11_gram19_left : Option (Grid 12) := box10542_11_gram19_leftRows.map Grid.ofRows
private theorem box10542_11_gram19_left_eq : splitChild? row10542Orientation.signs box10542_11_gram18_left 0 0 1 8 (180357611035792) false = box10542_11_gram19_left := by decide +kernel

private def box10542_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram18_left 0 0 1 8 (180357611035792) true).map Grid.toRows)
private def box10542_11_gram19_right : Option (Grid 12) := box10542_11_gram19_rightRows.map Grid.ofRows
private theorem box10542_11_gram19_right_eq : splitChild? row10542Orientation.signs box10542_11_gram18_left 0 0 1 8 (180357611035792) true = box10542_11_gram19_right := by decide +kernel

private def box10542_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram19_left.bind (run row10542Orientation.signs 18 0xa286b0844031a680a84043104031431040314310439140318230b1849184a08343818031))).map Grid.toRows)
private def box10542_11_gram20_run0 : Option (Grid 12) := box10542_11_gram20_run0Rows.map Grid.ofRows
private theorem box10542_11_gram20_run0_eq : (box10542_11_gram19_left.bind (run row10542Orientation.signs 18 0xa286b0844031a680a84043104031431040314310439140318230b1849184a08343818031)) = box10542_11_gram20_run0 := by decide +kernel

private theorem box10542_11_gram20_run : box10542_11_gram19_left.bind (run row10542Orientation.signs 18 0xa286b0844031a680a84043104031431040314310439140318230b1849184a08343818031) = box10542_11_gram20_run0 :=
  box10542_11_gram20_run0_eq

private def box10542_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram20_run0 0 0 1 10 (146647805616409) false).map Grid.toRows)
private def box10542_11_gram20_left : Option (Grid 12) := box10542_11_gram20_leftRows.map Grid.ofRows
private theorem box10542_11_gram20_left_eq : splitChild? row10542Orientation.signs box10542_11_gram20_run0 0 0 1 10 (146647805616409) false = box10542_11_gram20_left := by decide +kernel

private def box10542_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram20_run0 0 0 1 10 (146647805616409) true).map Grid.toRows)
private def box10542_11_gram20_right : Option (Grid 12) := box10542_11_gram20_rightRows.map Grid.ofRows
private theorem box10542_11_gram20_right_eq : splitChild? row10542Orientation.signs box10542_11_gram20_run0 0 0 1 10 (146647805616409) true = box10542_11_gram20_right := by decide +kernel

private def box10542_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram20_left.bind (run row10542Orientation.signs 11 0x9062923190312130321021ba60a8a2b5b2a1ba41ba40))).map Grid.toRows)
private def box10542_11_gram21_run0 : Option (Grid 12) := box10542_11_gram21_run0Rows.map Grid.ofRows
private theorem box10542_11_gram21_run0_eq : (box10542_11_gram20_left.bind (run row10542Orientation.signs 11 0x9062923190312130321021ba60a8a2b5b2a1ba41ba40)) = box10542_11_gram21_run0 := by decide +kernel

private theorem box10542_11_gram21_run : box10542_11_gram20_left.bind (run row10542Orientation.signs 11 0x9062923190312130321021ba60a8a2b5b2a1ba41ba40) = box10542_11_gram21_run0 :=
  box10542_11_gram21_run0_eq

def box10542_11_gram21 : Tree 12 := .close 11 0x9062923190312130321021ba60a8a2b5b2a1ba41ba40
private theorem box10542_11_gram21_checked : box10542_11_gram21.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box10542_11_gram21_run (by decide +kernel)

private def box10542_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram20_right.bind (run row10542Orientation.signs 12 0x9062923190313240421060a8938442a3a391a94140314310))).map Grid.toRows)
private def box10542_11_gram22_run0 : Option (Grid 12) := box10542_11_gram22_run0Rows.map Grid.ofRows
private theorem box10542_11_gram22_run0_eq : (box10542_11_gram20_right.bind (run row10542Orientation.signs 12 0x9062923190313240421060a8938442a3a391a94140314310)) = box10542_11_gram22_run0 := by decide +kernel

private theorem box10542_11_gram22_run : box10542_11_gram20_right.bind (run row10542Orientation.signs 12 0x9062923190313240421060a8938442a3a391a94140314310) = box10542_11_gram22_run0 :=
  box10542_11_gram22_run0_eq

def box10542_11_gram22 : Tree 12 := .close 12 0x9062923190313240421060a8938442a3a391a94140314310
private theorem box10542_11_gram22_checked : box10542_11_gram22.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box10542_11_gram22_run (by decide +kernel)

def box10542_11_gram20 : Tree 12 := .split 18 0xa286b0844031a680a84043104031431040314310439140318230b1849184a08343818031 1 10 (146647805616409) box10542_11_gram21 box10542_11_gram22
private theorem box10542_11_gram20_checked : box10542_11_gram20.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box10542_11_gram20_run box10542_11_gram20_left_eq box10542_11_gram20_right_eq box10542_11_gram21_checked box10542_11_gram22_checked

private def box10542_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram19_right.bind (run row10542Orientation.signs 1 0xb184))).map Grid.toRows)
private def box10542_11_gram23_run0 : Option (Grid 12) := box10542_11_gram23_run0Rows.map Grid.ofRows
private theorem box10542_11_gram23_run0_eq : (box10542_11_gram19_right.bind (run row10542Orientation.signs 1 0xb184)) = box10542_11_gram23_run0 := by decide +kernel

private theorem box10542_11_gram23_run : box10542_11_gram19_right.bind (run row10542Orientation.signs 1 0xb184) = box10542_11_gram23_run0 :=
  box10542_11_gram23_run0_eq

private def box10542_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram23_run0 0 0 1 10 (146647805616409) false).map Grid.toRows)
private def box10542_11_gram23_left : Option (Grid 12) := box10542_11_gram23_leftRows.map Grid.ofRows
private theorem box10542_11_gram23_left_eq : splitChild? row10542Orientation.signs box10542_11_gram23_run0 0 0 1 10 (146647805616409) false = box10542_11_gram23_left := by decide +kernel

private def box10542_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram23_run0 0 0 1 10 (146647805616409) true).map Grid.toRows)
private def box10542_11_gram23_right : Option (Grid 12) := box10542_11_gram23_rightRows.map Grid.ofRows
private theorem box10542_11_gram23_right_eq : splitChild? row10542Orientation.signs box10542_11_gram23_run0 0 0 1 10 (146647805616409) true = box10542_11_gram23_right := by decide +kernel

private def box10542_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram23_left.bind (run row10542Orientation.signs 3 0xba8585baba41))).map Grid.toRows)
private def box10542_11_gram24_run0 : Option (Grid 12) := box10542_11_gram24_run0Rows.map Grid.ofRows
private theorem box10542_11_gram24_run0_eq : (box10542_11_gram23_left.bind (run row10542Orientation.signs 3 0xba8585baba41)) = box10542_11_gram24_run0 := by decide +kernel

private theorem box10542_11_gram24_run : box10542_11_gram23_left.bind (run row10542Orientation.signs 3 0xba8585baba41) = box10542_11_gram24_run0 :=
  box10542_11_gram24_run0_eq

private def box10542_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram24_run0 0 0 1 8 (194289362528749) false).map Grid.toRows)
private def box10542_11_gram24_left : Option (Grid 12) := box10542_11_gram24_leftRows.map Grid.ofRows
private theorem box10542_11_gram24_left_eq : splitChild? row10542Orientation.signs box10542_11_gram24_run0 0 0 1 8 (194289362528749) false = box10542_11_gram24_left := by decide +kernel

private def box10542_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram24_run0 0 0 1 8 (194289362528749) true).map Grid.toRows)
private def box10542_11_gram24_right : Option (Grid 12) := box10542_11_gram24_rightRows.map Grid.ofRows
private theorem box10542_11_gram24_right_eq : splitChild? row10542Orientation.signs box10542_11_gram24_run0 0 0 1 8 (194289362528749) true = box10542_11_gram24_right := by decide +kernel

private def box10542_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram24_left.bind (run row10542Orientation.signs 16 0x90629231321021ba60a8a2b5b2a19031a286a6808230b1849184a081a8418031))).map Grid.toRows)
private def box10542_11_gram25_run0 : Option (Grid 12) := box10542_11_gram25_run0Rows.map Grid.ofRows
private theorem box10542_11_gram25_run0_eq : (box10542_11_gram24_left.bind (run row10542Orientation.signs 16 0x90629231321021ba60a8a2b5b2a19031a286a6808230b1849184a081a8418031)) = box10542_11_gram25_run0 := by decide +kernel

private theorem box10542_11_gram25_run : box10542_11_gram24_left.bind (run row10542Orientation.signs 16 0x90629231321021ba60a8a2b5b2a19031a286a6808230b1849184a081a8418031) = box10542_11_gram25_run0 :=
  box10542_11_gram25_run0_eq

def box10542_11_gram25 : Tree 12 := .close 16 0x90629231321021ba60a8a2b5b2a19031a286a6808230b1849184a081a8418031
private theorem box10542_11_gram25_checked : box10542_11_gram25.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box10542_11_gram25_run (by decide +kernel)

private def box10542_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram24_right.bind (run row10542Orientation.signs 32 0x10b9b098b094906292312130321021baa2b5b2a1a2b5ba85b2a185ba60a8a296ba859031a68085ba60a8ba85a083a391403185ba93b843b8ba85b384b3914391ba41a941923185bab18491844381a8418031))).map Grid.toRows)
private def box10542_11_gram26_run0 : Option (Grid 12) := box10542_11_gram26_run0Rows.map Grid.ofRows
private theorem box10542_11_gram26_run0_eq : (box10542_11_gram24_right.bind (run row10542Orientation.signs 32 0x10b9b098b094906292312130321021baa2b5b2a1a2b5ba85b2a185ba60a8a296ba859031a68085ba60a8ba85a083a391403185ba93b843b8ba85b384b3914391ba41a941923185bab18491844381a8418031)) = box10542_11_gram26_run0 := by decide +kernel

private def box10542_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram26_run0.bind (run row10542Orientation.signs 9 0x10b9b098b094906292312130321021baa2b5))).map Grid.toRows)
private def box10542_11_gram26_run32 : Option (Grid 12) := box10542_11_gram26_run32Rows.map Grid.ofRows
private theorem box10542_11_gram26_run32_eq : (box10542_11_gram26_run0.bind (run row10542Orientation.signs 9 0x10b9b098b094906292312130321021baa2b5)) = box10542_11_gram26_run32 := by decide +kernel

private theorem box10542_11_gram26_run : box10542_11_gram24_right.bind (run row10542Orientation.signs 41 0x10b9b098b094906292312130321021baa2b5b2a1a2b5ba85b2a185ba60a8a296ba859031a68085ba60a8ba85a083a391403185ba93b843b8ba85b384b3914391ba41a941923185bab18491844381a8418031) = box10542_11_gram26_run32 :=
  run_from_eq row10542Orientation.signs 32 9 0x10b9b098b094906292312130321021baa2b5b2a1a2b5ba85b2a185ba60a8a296ba859031a68085ba60a8ba85a083a391403185ba93b843b8ba85b384b3914391ba41a941923185bab18491844381a8418031 box10542_11_gram26_run0_eq (box10542_11_gram26_run32_eq)

def box10542_11_gram26 : Tree 12 := .close 41 0x10b9b098b094906292312130321021baa2b5b2a1a2b5ba85b2a185ba60a8a296ba859031a68085ba60a8ba85a083a391403185ba93b843b8ba85b384b3914391ba41a941923185bab18491844381a8418031
private theorem box10542_11_gram26_checked : box10542_11_gram26.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box10542_11_gram26_run (by decide +kernel)

def box10542_11_gram24 : Tree 12 := .split 3 0xba8585baba41 1 8 (194289362528749) box10542_11_gram25 box10542_11_gram26
private theorem box10542_11_gram24_checked : box10542_11_gram24.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box10542_11_gram24_run box10542_11_gram24_left_eq box10542_11_gram24_right_eq box10542_11_gram25_checked box10542_11_gram26_checked

private def box10542_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram23_right.bind (run row10542Orientation.signs 9 0xba8585baba8585baba8551a4ba41a841a041))).map Grid.toRows)
private def box10542_11_gram27_run0 : Option (Grid 12) := box10542_11_gram27_run0Rows.map Grid.ofRows
private theorem box10542_11_gram27_run0_eq : (box10542_11_gram23_right.bind (run row10542Orientation.signs 9 0xba8585baba8585baba8551a4ba41a841a041)) = box10542_11_gram27_run0 := by decide +kernel

private theorem box10542_11_gram27_run : box10542_11_gram23_right.bind (run row10542Orientation.signs 9 0xba8585baba8585baba8551a4ba41a841a041) = box10542_11_gram27_run0 :=
  box10542_11_gram27_run0_eq

private def box10542_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram27_run0 0 0 1 8 (194289362528749) false).map Grid.toRows)
private def box10542_11_gram27_left : Option (Grid 12) := box10542_11_gram27_leftRows.map Grid.ofRows
private theorem box10542_11_gram27_left_eq : splitChild? row10542Orientation.signs box10542_11_gram27_run0 0 0 1 8 (194289362528749) false = box10542_11_gram27_left := by decide +kernel

private def box10542_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram27_run0 0 0 1 8 (194289362528749) true).map Grid.toRows)
private def box10542_11_gram27_right : Option (Grid 12) := box10542_11_gram27_rightRows.map Grid.ofRows
private theorem box10542_11_gram27_right_eq : splitChild? row10542Orientation.signs box10542_11_gram27_run0 0 0 1 8 (194289362528749) true = box10542_11_gram27_right := by decide +kernel

private def box10542_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram27_left.bind (run row10542Orientation.signs 25 0x51baba85b08451939031403185ba53ba93b853a8ba85b384b391a39143919381ba41a94185bab1849184a0834381a8418031))).map Grid.toRows)
private def box10542_11_gram28_run0 : Option (Grid 12) := box10542_11_gram28_run0Rows.map Grid.ofRows
private theorem box10542_11_gram28_run0_eq : (box10542_11_gram27_left.bind (run row10542Orientation.signs 25 0x51baba85b08451939031403185ba53ba93b853a8ba85b384b391a39143919381ba41a94185bab1849184a0834381a8418031)) = box10542_11_gram28_run0 := by decide +kernel

private theorem box10542_11_gram28_run : box10542_11_gram27_left.bind (run row10542Orientation.signs 25 0x51baba85b08451939031403185ba53ba93b853a8ba85b384b391a39143919381ba41a94185bab1849184a0834381a8418031) = box10542_11_gram28_run0 :=
  box10542_11_gram28_run0_eq

private def box10542_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram28_run0 0 0 1 10 (156910023683958) false).map Grid.toRows)
private def box10542_11_gram28_left : Option (Grid 12) := box10542_11_gram28_leftRows.map Grid.ofRows
private theorem box10542_11_gram28_left_eq : splitChild? row10542Orientation.signs box10542_11_gram28_run0 0 0 1 10 (156910023683958) false = box10542_11_gram28_left := by decide +kernel

private def box10542_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram28_run0 0 0 1 10 (156910023683958) true).map Grid.toRows)
private def box10542_11_gram28_right : Option (Grid 12) := box10542_11_gram28_rightRows.map Grid.ofRows
private theorem box10542_11_gram28_right_eq : splitChild? row10542Orientation.signs box10542_11_gram28_run0 0 0 1 10 (156910023683958) true = box10542_11_gram28_right := by decide +kernel

private def box10542_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram28_left.bind (run row10542Orientation.signs 5 0x90629231321060a821a5))).map Grid.toRows)
private def box10542_11_gram29_run0 : Option (Grid 12) := box10542_11_gram29_run0Rows.map Grid.ofRows
private theorem box10542_11_gram29_run0_eq : (box10542_11_gram28_left.bind (run row10542Orientation.signs 5 0x90629231321060a821a5)) = box10542_11_gram29_run0 := by decide +kernel

private theorem box10542_11_gram29_run : box10542_11_gram28_left.bind (run row10542Orientation.signs 5 0x90629231321060a821a5) = box10542_11_gram29_run0 :=
  box10542_11_gram29_run0_eq

def box10542_11_gram29 : Tree 12 := .close 5 0x90629231321060a821a5
private theorem box10542_11_gram29_checked : box10542_11_gram29.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box10542_11_gram29_run (by decide +kernel)

private def box10542_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram28_right.bind (run row10542Orientation.signs 15 0x90626052927150ba60a850a897a372a371a3a391ba41a941a841a041a680))).map Grid.toRows)
private def box10542_11_gram30_run0 : Option (Grid 12) := box10542_11_gram30_run0Rows.map Grid.ofRows
private theorem box10542_11_gram30_run0_eq : (box10542_11_gram28_right.bind (run row10542Orientation.signs 15 0x90626052927150ba60a850a897a372a371a3a391ba41a941a841a041a680)) = box10542_11_gram30_run0 := by decide +kernel

private theorem box10542_11_gram30_run : box10542_11_gram28_right.bind (run row10542Orientation.signs 15 0x90626052927150ba60a850a897a372a371a3a391ba41a941a841a041a680) = box10542_11_gram30_run0 :=
  box10542_11_gram30_run0_eq

def box10542_11_gram30 : Tree 12 := .close 15 0x90626052927150ba60a850a897a372a371a3a391ba41a941a841a041a680
private theorem box10542_11_gram30_checked : box10542_11_gram30.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box10542_11_gram30_run (by decide +kernel)

def box10542_11_gram28 : Tree 12 := .split 25 0x51baba85b08451939031403185ba53ba93b853a8ba85b384b391a39143919381ba41a94185bab1849184a0834381a8418031 1 10 (156910023683958) box10542_11_gram29 box10542_11_gram30
private theorem box10542_11_gram28_checked : box10542_11_gram28.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram27_left = true :=
  Tree.checkToFrom_split_eq box10542_11_gram28_run box10542_11_gram28_left_eq box10542_11_gram28_right_eq box10542_11_gram29_checked box10542_11_gram30_checked

private def box10542_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram27_right.bind (run row10542Orientation.signs 32 0x85ba50baba8585baba8585baba8585baba8585baba8585baba85903185ba51b995b893b895a850a8ba85b384b084403185ba43b8a8b5ba85b3914391ba41a941923185ba93b8b384b18491844381a8418031))).map Grid.toRows)
private def box10542_11_gram31_run0 : Option (Grid 12) := box10542_11_gram31_run0Rows.map Grid.ofRows
private theorem box10542_11_gram31_run0_eq : (box10542_11_gram27_right.bind (run row10542Orientation.signs 32 0x85ba50baba8585baba8585baba8585baba8585baba8585baba85903185ba51b995b893b895a850a8ba85b384b084403185ba43b8a8b5ba85b3914391ba41a941923185ba93b8b384b18491844381a8418031)) = box10542_11_gram31_run0 := by decide +kernel

private def box10542_11_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram31_run0.bind (run row10542Orientation.signs 9 0x85ba50baba8585baba8585baba8585baba85))).map Grid.toRows)
private def box10542_11_gram31_run32 : Option (Grid 12) := box10542_11_gram31_run32Rows.map Grid.ofRows
private theorem box10542_11_gram31_run32_eq : (box10542_11_gram31_run0.bind (run row10542Orientation.signs 9 0x85ba50baba8585baba8585baba8585baba85)) = box10542_11_gram31_run32 := by decide +kernel

private theorem box10542_11_gram31_run : box10542_11_gram27_right.bind (run row10542Orientation.signs 41 0x85ba50baba8585baba8585baba8585baba8585baba8585baba85903185ba51b995b893b895a850a8ba85b384b084403185ba43b8a8b5ba85b3914391ba41a941923185ba93b8b384b18491844381a8418031) = box10542_11_gram31_run32 :=
  run_from_eq row10542Orientation.signs 32 9 0x85ba50baba8585baba8585baba8585baba8585baba8585baba85903185ba51b995b893b895a850a8ba85b384b084403185ba43b8a8b5ba85b3914391ba41a941923185ba93b8b384b18491844381a8418031 box10542_11_gram31_run0_eq (box10542_11_gram31_run32_eq)

private def box10542_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram31_run32 0 0 1 10 (156910023683958) false).map Grid.toRows)
private def box10542_11_gram31_left : Option (Grid 12) := box10542_11_gram31_leftRows.map Grid.ofRows
private theorem box10542_11_gram31_left_eq : splitChild? row10542Orientation.signs box10542_11_gram31_run32 0 0 1 10 (156910023683958) false = box10542_11_gram31_left := by decide +kernel

private def box10542_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram31_run32 0 0 1 10 (156910023683958) true).map Grid.toRows)
private def box10542_11_gram31_right : Option (Grid 12) := box10542_11_gram31_rightRows.map Grid.ofRows
private theorem box10542_11_gram31_right_eq : splitChild? row10542Orientation.signs box10542_11_gram31_run32 0 0 1 10 (156910023683958) true = box10542_11_gram31_right := by decide +kernel

private def box10542_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram31_left.bind (run row10542Orientation.signs 20 0x9062605292312130321050ba60a821a5ba85a68085ba51ba60a8ba85a0836052a391ba41a941a841))).map Grid.toRows)
private def box10542_11_gram32_run0 : Option (Grid 12) := box10542_11_gram32_run0Rows.map Grid.ofRows
private theorem box10542_11_gram32_run0_eq : (box10542_11_gram31_left.bind (run row10542Orientation.signs 20 0x9062605292312130321050ba60a821a5ba85a68085ba51ba60a8ba85a0836052a391ba41a941a841)) = box10542_11_gram32_run0 := by decide +kernel

private theorem box10542_11_gram32_run : box10542_11_gram31_left.bind (run row10542Orientation.signs 20 0x9062605292312130321050ba60a821a5ba85a68085ba51ba60a8ba85a0836052a391ba41a941a841) = box10542_11_gram32_run0 :=
  box10542_11_gram32_run0_eq

def box10542_11_gram32 : Tree 12 := .close 20 0x9062605292312130321050ba60a821a5ba85a68085ba51ba60a8ba85a0836052a391ba41a941a841
private theorem box10542_11_gram32_checked : box10542_11_gram32.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box10542_11_gram32_run (by decide +kernel)

private def box10542_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram31_right.bind (run row10542Orientation.signs 24 0x402142b021b0b2a042a0a280b240b23082304210321082b5b2a521a5a271a29085ba51baa8b571a3a391ba41a941a041))).map Grid.toRows)
private def box10542_11_gram33_run0 : Option (Grid 12) := box10542_11_gram33_run0Rows.map Grid.ofRows
private theorem box10542_11_gram33_run0_eq : (box10542_11_gram31_right.bind (run row10542Orientation.signs 24 0x402142b021b0b2a042a0a280b240b23082304210321082b5b2a521a5a271a29085ba51baa8b571a3a391ba41a941a041)) = box10542_11_gram33_run0 := by decide +kernel

private theorem box10542_11_gram33_run : box10542_11_gram31_right.bind (run row10542Orientation.signs 24 0x402142b021b0b2a042a0a280b240b23082304210321082b5b2a521a5a271a29085ba51baa8b571a3a391ba41a941a041) = box10542_11_gram33_run0 :=
  box10542_11_gram33_run0_eq

def box10542_11_gram33 : Tree 12 := .close 24 0x402142b021b0b2a042a0a280b240b23082304210321082b5b2a521a5a271a29085ba51baa8b571a3a391ba41a941a041
private theorem box10542_11_gram33_checked : box10542_11_gram33.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box10542_11_gram33_run (by decide +kernel)

def box10542_11_gram31 : Tree 12 := .split 41 0x85ba50baba8585baba8585baba8585baba8585baba8585baba85903185ba51b995b893b895a850a8ba85b384b084403185ba43b8a8b5ba85b3914391ba41a941923185ba93b8b384b18491844381a8418031 1 10 (156910023683958) box10542_11_gram32 box10542_11_gram33
private theorem box10542_11_gram31_checked : box10542_11_gram31.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram27_right = true :=
  Tree.checkToFrom_split_eq box10542_11_gram31_run box10542_11_gram31_left_eq box10542_11_gram31_right_eq box10542_11_gram32_checked box10542_11_gram33_checked

def box10542_11_gram27 : Tree 12 := .split 9 0xba8585baba8585baba8551a4ba41a841a041 1 8 (194289362528749) box10542_11_gram28 box10542_11_gram31
private theorem box10542_11_gram27_checked : box10542_11_gram27.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box10542_11_gram27_run box10542_11_gram27_left_eq box10542_11_gram27_right_eq box10542_11_gram28_checked box10542_11_gram31_checked

def box10542_11_gram23 : Tree 12 := .split 1 0xb184 1 10 (146647805616409) box10542_11_gram24 box10542_11_gram27
private theorem box10542_11_gram23_checked : box10542_11_gram23.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box10542_11_gram23_run box10542_11_gram23_left_eq box10542_11_gram23_right_eq box10542_11_gram24_checked box10542_11_gram27_checked

def box10542_11_gram19 : Tree 12 := .split 0 0x0 1 8 (180357611035792) box10542_11_gram20 box10542_11_gram23
private theorem box10542_11_gram19_checked : box10542_11_gram19.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box10542_11_gram19_run box10542_11_gram19_left_eq box10542_11_gram19_right_eq box10542_11_gram20_checked box10542_11_gram23_checked

private def box10542_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram18_right.bind (run row10542Orientation.signs 21 0x32a0ba8571a3a391a271a931213085baba8532a0a680a3914391a271ba41b184918481a371a3a391a041))).map Grid.toRows)
private def box10542_11_gram34_run0 : Option (Grid 12) := box10542_11_gram34_run0Rows.map Grid.ofRows
private theorem box10542_11_gram34_run0_eq : (box10542_11_gram18_right.bind (run row10542Orientation.signs 21 0x32a0ba8571a3a391a271a931213085baba8532a0a680a3914391a271ba41b184918481a371a3a391a041)) = box10542_11_gram34_run0 := by decide +kernel

private theorem box10542_11_gram34_run : box10542_11_gram18_right.bind (run row10542Orientation.signs 21 0x32a0ba8571a3a391a271a931213085baba8532a0a680a3914391a271ba41b184918481a371a3a391a041) = box10542_11_gram34_run0 :=
  box10542_11_gram34_run0_eq

private def box10542_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram34_run0 0 0 1 8 (184533664715128) false).map Grid.toRows)
private def box10542_11_gram34_left : Option (Grid 12) := box10542_11_gram34_leftRows.map Grid.ofRows
private theorem box10542_11_gram34_left_eq : splitChild? row10542Orientation.signs box10542_11_gram34_run0 0 0 1 8 (184533664715128) false = box10542_11_gram34_left := by decide +kernel

private def box10542_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_11_gram34_run0 0 0 1 8 (184533664715128) true).map Grid.toRows)
private def box10542_11_gram34_right : Option (Grid 12) := box10542_11_gram34_rightRows.map Grid.ofRows
private theorem box10542_11_gram34_right_eq : splitChild? row10542Orientation.signs box10542_11_gram34_run0 0 0 1 8 (184533664715128) true = box10542_11_gram34_right := by decide +kernel

private def box10542_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram34_left.bind (run row10542Orientation.signs 8 0x90629231903132a060a89184a0838031))).map Grid.toRows)
private def box10542_11_gram35_run0 : Option (Grid 12) := box10542_11_gram35_run0Rows.map Grid.ofRows
private theorem box10542_11_gram35_run0_eq : (box10542_11_gram34_left.bind (run row10542Orientation.signs 8 0x90629231903132a060a89184a0838031)) = box10542_11_gram35_run0 := by decide +kernel

private theorem box10542_11_gram35_run : box10542_11_gram34_left.bind (run row10542Orientation.signs 8 0x90629231903132a060a89184a0838031) = box10542_11_gram35_run0 :=
  box10542_11_gram35_run0_eq

def box10542_11_gram35 : Tree 12 := .close 8 0x90629231903132a060a89184a0838031
private theorem box10542_11_gram35_checked : box10542_11_gram35.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram34_left = true :=
  Tree.checkToFrom_close_eq box10542_11_gram35_run (by decide +kernel)

private def box10542_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram34_right.bind (run row10542Orientation.signs 32 0x20b992b8b298b098b2a5b0949062ba41923190314031b2a082a0a290a8402130321082b993b8b0982197a2b5b094b38497a3b2a372a371a3a1939062b391a3914391ba41a94192319031403132a060a8b384b1849184a1834381a27180312130))).map Grid.toRows)
private def box10542_11_gram36_run0 : Option (Grid 12) := box10542_11_gram36_run0Rows.map Grid.ofRows
private theorem box10542_11_gram36_run0_eq : (box10542_11_gram34_right.bind (run row10542Orientation.signs 32 0x20b992b8b298b098b2a5b0949062ba41923190314031b2a082a0a290a8402130321082b993b8b0982197a2b5b094b38497a3b2a372a371a3a1939062b391a3914391ba41a94192319031403132a060a8b384b1849184a1834381a27180312130)) = box10542_11_gram36_run0 := by decide +kernel

private def box10542_11_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_11_gram36_run0.bind (run row10542Orientation.signs 16 0x20b992b8b298b098b2a5b0949062ba41923190314031b2a082a0a290a8402130))).map Grid.toRows)
private def box10542_11_gram36_run32 : Option (Grid 12) := box10542_11_gram36_run32Rows.map Grid.ofRows
private theorem box10542_11_gram36_run32_eq : (box10542_11_gram36_run0.bind (run row10542Orientation.signs 16 0x20b992b8b298b098b2a5b0949062ba41923190314031b2a082a0a290a8402130)) = box10542_11_gram36_run32 := by decide +kernel

private theorem box10542_11_gram36_run : box10542_11_gram34_right.bind (run row10542Orientation.signs 48 0x20b992b8b298b098b2a5b0949062ba41923190314031b2a082a0a290a8402130321082b993b8b0982197a2b5b094b38497a3b2a372a371a3a1939062b391a3914391ba41a94192319031403132a060a8b384b1849184a1834381a27180312130) = box10542_11_gram36_run32 :=
  run_from_eq row10542Orientation.signs 32 16 0x20b992b8b298b098b2a5b0949062ba41923190314031b2a082a0a290a8402130321082b993b8b0982197a2b5b094b38497a3b2a372a371a3a1939062b391a3914391ba41a94192319031403132a060a8b384b1849184a1834381a27180312130 box10542_11_gram36_run0_eq (box10542_11_gram36_run32_eq)

def box10542_11_gram36 : Tree 12 := .close 48 0x20b992b8b298b098b2a5b0949062ba41923190314031b2a082a0a290a8402130321082b993b8b0982197a2b5b094b38497a3b2a372a371a3a1939062b391a3914391ba41a94192319031403132a060a8b384b1849184a1834381a27180312130
private theorem box10542_11_gram36_checked : box10542_11_gram36.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram34_right = true :=
  Tree.checkToFrom_close_eq box10542_11_gram36_run (by decide +kernel)

def box10542_11_gram34 : Tree 12 := .split 21 0x32a0ba8571a3a391a271a931213085baba8532a0a680a3914391a271ba41b184918481a371a3a391a041 1 8 (184533664715128) box10542_11_gram35 box10542_11_gram36
private theorem box10542_11_gram34_checked : box10542_11_gram34.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box10542_11_gram34_run box10542_11_gram34_left_eq box10542_11_gram34_right_eq box10542_11_gram35_checked box10542_11_gram36_checked

def box10542_11_gram18 : Tree 12 := .split 0 0x0 1 10 (167172241751508) box10542_11_gram19 box10542_11_gram34
private theorem box10542_11_gram18_checked : box10542_11_gram18.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box10542_11_gram18_run box10542_11_gram18_left_eq box10542_11_gram18_right_eq box10542_11_gram19_checked box10542_11_gram34_checked

def box10542_11_gram16 : Tree 12 := .split 5 0x81434310a04140314310 1 8 (152494108049877) box10542_11_gram17 box10542_11_gram18
private theorem box10542_11_gram16_checked : box10542_11_gram16.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box10542_11_gram16_run box10542_11_gram16_left_eq box10542_11_gram16_right_eq box10542_11_gram17_checked box10542_11_gram18_checked

def box10542_11_gram0 : Tree 12 := .split 21 0x21303210213032102130321021303210b0919031403121303210a9b4a1b4b194a0839083439121303210 1 10 (126123369481310) box10542_11_gram1 box10542_11_gram16
private theorem box10542_11_gram0_checked : box10542_11_gram0.checkToFrom row10542Orientation.signs (fun _ => false) box10542_11_start = true :=
  Tree.checkToFrom_split_eq box10542_11_gram0_run box10542_11_gram0_left_eq box10542_11_gram0_right_eq box10542_11_gram1_checked box10542_11_gram16_checked

def box10542_11 : CoherenceTree 12 := .box box10542_11_gram0

theorem box10542_11_checked : box10542_11.withAngles row10542Pattern row10542Orientation.signs row10542Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10542Pattern) (s := row10542Orientation.signs) (cuts := row10542Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box10542_11_gram0)
    box10542_11_start_eq box10542_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
