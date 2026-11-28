module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10542 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10542_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10542Pattern row10542Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box10542_9_start : Option (Grid 12) := box10542_9_startRows.map Grid.ofRows
private theorem box10542_9_start_eq : (some (angleStart row10542Pattern row10542Cuts (207112806300908, 207482242207841))) = box10542_9_start := by decide +kernel

private def box10542_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_start.bind (run row10542Orientation.signs 17 0x213032102130321021303210b091903121303210a9b4b194a0839083439121303210))).map Grid.toRows)
private def box10542_9_gram0_run0 : Option (Grid 12) := box10542_9_gram0_run0Rows.map Grid.ofRows
private theorem box10542_9_gram0_run0_eq : (box10542_9_start.bind (run row10542Orientation.signs 17 0x213032102130321021303210b091903121303210a9b4b194a0839083439121303210)) = box10542_9_gram0_run0 := by decide +kernel

private theorem box10542_9_gram0_run : box10542_9_start.bind (run row10542Orientation.signs 17 0x213032102130321021303210b091903121303210a9b4b194a0839083439121303210) = box10542_9_gram0_run0 :=
  box10542_9_gram0_run0_eq

private def box10542_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_9_gram0_run0 0 0 1 10 (123955124046834) false).map Grid.toRows)
private def box10542_9_gram0_left : Option (Grid 12) := box10542_9_gram0_leftRows.map Grid.ofRows
private theorem box10542_9_gram0_left_eq : splitChild? row10542Orientation.signs box10542_9_gram0_run0 0 0 1 10 (123955124046834) false = box10542_9_gram0_left := by decide +kernel

private def box10542_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_9_gram0_run0 0 0 1 10 (123955124046834) true).map Grid.toRows)
private def box10542_9_gram0_right : Option (Grid 12) := box10542_9_gram0_rightRows.map Grid.ofRows
private theorem box10542_9_gram0_right_eq : splitChild? row10542Orientation.signs box10542_9_gram0_run0 0 0 1 10 (123955124046834) true = box10542_9_gram0_right := by decide +kernel

private def box10542_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_gram0_left.bind (run row10542Orientation.signs 10 0x81434310403143104031431040314310b1a44031))).map Grid.toRows)
private def box10542_9_gram1_run0 : Option (Grid 12) := box10542_9_gram1_run0Rows.map Grid.ofRows
private theorem box10542_9_gram1_run0_eq : (box10542_9_gram0_left.bind (run row10542Orientation.signs 10 0x81434310403143104031431040314310b1a44031)) = box10542_9_gram1_run0 := by decide +kernel

private theorem box10542_9_gram1_run : box10542_9_gram0_left.bind (run row10542Orientation.signs 10 0x81434310403143104031431040314310b1a44031) = box10542_9_gram1_run0 :=
  box10542_9_gram1_run0_eq

private def box10542_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_9_gram1_run0 0 0 1 8 (151579045612738) false).map Grid.toRows)
private def box10542_9_gram1_left : Option (Grid 12) := box10542_9_gram1_leftRows.map Grid.ofRows
private theorem box10542_9_gram1_left_eq : splitChild? row10542Orientation.signs box10542_9_gram1_run0 0 0 1 8 (151579045612738) false = box10542_9_gram1_left := by decide +kernel

private def box10542_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_9_gram1_run0 0 0 1 8 (151579045612738) true).map Grid.toRows)
private def box10542_9_gram1_right : Option (Grid 12) := box10542_9_gram1_rightRows.map Grid.ofRows
private theorem box10542_9_gram1_right_eq : splitChild? row10542Orientation.signs box10542_9_gram1_run0 0 0 1 8 (151579045612738) true = box10542_9_gram1_right := by decide +kernel

private def box10542_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_gram1_left.bind (run row10542Orientation.signs 25 0x312021baa286a894b1848143b2a14391ba41a941a6808230a21060a8a1b4a0b4a894b1849184b0848143a9814381a0818041))).map Grid.toRows)
private def box10542_9_gram2_run0 : Option (Grid 12) := box10542_9_gram2_run0Rows.map Grid.ofRows
private theorem box10542_9_gram2_run0_eq : (box10542_9_gram1_left.bind (run row10542Orientation.signs 25 0x312021baa286a894b1848143b2a14391ba41a941a6808230a21060a8a1b4a0b4a894b1849184b0848143a9814381a0818041)) = box10542_9_gram2_run0 := by decide +kernel

private theorem box10542_9_gram2_run : box10542_9_gram1_left.bind (run row10542Orientation.signs 25 0x312021baa286a894b1848143b2a14391ba41a941a6808230a21060a8a1b4a0b4a894b1849184b0848143a9814381a0818041) = box10542_9_gram2_run0 :=
  box10542_9_gram2_run0_eq

def box10542_9_gram2 : Tree 12 := .close 25 0x312021baa286a894b1848143b2a14391ba41a941a6808230a21060a8a1b4a0b4a894b1849184b0848143a9814381a0818041
private theorem box10542_9_gram2_checked : box10542_9_gram2.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box10542_9_gram2_run (by decide +kernel)

private def box10542_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_gram1_right.bind (run row10542Orientation.signs 2 0xa1b49184))).map Grid.toRows)
private def box10542_9_gram3_run0 : Option (Grid 12) := box10542_9_gram3_run0Rows.map Grid.ofRows
private theorem box10542_9_gram3_run0_eq : (box10542_9_gram1_right.bind (run row10542Orientation.signs 2 0xa1b49184)) = box10542_9_gram3_run0 := by decide +kernel

private theorem box10542_9_gram3_run : box10542_9_gram1_right.bind (run row10542Orientation.signs 2 0xa1b49184) = box10542_9_gram3_run0 :=
  box10542_9_gram3_run0_eq

private def box10542_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_9_gram3_run0 0 0 1 10 (82318448089247) false).map Grid.toRows)
private def box10542_9_gram3_left : Option (Grid 12) := box10542_9_gram3_leftRows.map Grid.ofRows
private theorem box10542_9_gram3_left_eq : splitChild? row10542Orientation.signs box10542_9_gram3_run0 0 0 1 10 (82318448089247) false = box10542_9_gram3_left := by decide +kernel

private def box10542_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_9_gram3_run0 0 0 1 10 (82318448089247) true).map Grid.toRows)
private def box10542_9_gram3_right : Option (Grid 12) := box10542_9_gram3_rightRows.map Grid.ofRows
private theorem box10542_9_gram3_right_eq : splitChild? row10542Orientation.signs box10542_9_gram3_run0 0 0 1 10 (82318448089247) true = box10542_9_gram3_right := by decide +kernel

private def box10542_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_gram3_left.bind (run row10542Orientation.signs 9 0xa87387a1a391a984a87387a1a894a391a941))).map Grid.toRows)
private def box10542_9_gram4_run0 : Option (Grid 12) := box10542_9_gram4_run0Rows.map Grid.ofRows
private theorem box10542_9_gram4_run0_eq : (box10542_9_gram3_left.bind (run row10542Orientation.signs 9 0xa87387a1a391a984a87387a1a894a391a941)) = box10542_9_gram4_run0 := by decide +kernel

private theorem box10542_9_gram4_run : box10542_9_gram3_left.bind (run row10542Orientation.signs 9 0xa87387a1a391a984a87387a1a894a391a941) = box10542_9_gram4_run0 :=
  box10542_9_gram4_run0_eq

def box10542_9_gram4 : Tree 12 := .close 9 0xa87387a1a391a984a87387a1a894a391a941
private theorem box10542_9_gram4_checked : box10542_9_gram4.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box10542_9_gram4_run (by decide +kernel)

private def box10542_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_gram3_right.bind (run row10542Orientation.signs 1 0xa041))).map Grid.toRows)
private def box10542_9_gram5_run0 : Option (Grid 12) := box10542_9_gram5_run0Rows.map Grid.ofRows
private theorem box10542_9_gram5_run0_eq : (box10542_9_gram3_right.bind (run row10542Orientation.signs 1 0xa041)) = box10542_9_gram5_run0 := by decide +kernel

private theorem box10542_9_gram5_run : box10542_9_gram3_right.bind (run row10542Orientation.signs 1 0xa041) = box10542_9_gram5_run0 :=
  box10542_9_gram5_run0_eq

private def box10542_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_9_gram5_run0 0 0 1 8 (179530643910289) false).map Grid.toRows)
private def box10542_9_gram5_left : Option (Grid 12) := box10542_9_gram5_leftRows.map Grid.ofRows
private theorem box10542_9_gram5_left_eq : splitChild? row10542Orientation.signs box10542_9_gram5_run0 0 0 1 8 (179530643910289) false = box10542_9_gram5_left := by decide +kernel

private def box10542_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_9_gram5_run0 0 0 1 8 (179530643910289) true).map Grid.toRows)
private def box10542_9_gram5_right : Option (Grid 12) := box10542_9_gram5_rightRows.map Grid.ofRows
private theorem box10542_9_gram5_right_eq : splitChild? row10542Orientation.signs box10542_9_gram5_run0 0 0 1 8 (179530643910289) true = box10542_9_gram5_right := by decide +kernel

private def box10542_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_gram5_left.bind (run row10542Orientation.signs 16 0x906292319031321021ba60a8a286a894ba41a941a6808230b1849184a0818031))).map Grid.toRows)
private def box10542_9_gram6_run0 : Option (Grid 12) := box10542_9_gram6_run0Rows.map Grid.ofRows
private theorem box10542_9_gram6_run0_eq : (box10542_9_gram5_left.bind (run row10542Orientation.signs 16 0x906292319031321021ba60a8a286a894ba41a941a6808230b1849184a0818031)) = box10542_9_gram6_run0 := by decide +kernel

private theorem box10542_9_gram6_run : box10542_9_gram5_left.bind (run row10542Orientation.signs 16 0x906292319031321021ba60a8a286a894ba41a941a6808230b1849184a0818031) = box10542_9_gram6_run0 :=
  box10542_9_gram6_run0_eq

def box10542_9_gram6 : Tree 12 := .close 16 0x906292319031321021ba60a8a286a894ba41a941a6808230b1849184a0818031
private theorem box10542_9_gram6_checked : box10542_9_gram6.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box10542_9_gram6_run (by decide +kernel)

private def box10542_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_gram5_right.bind (run row10542Orientation.signs 7 0x9031b3918230b1849184a0818031))).map Grid.toRows)
private def box10542_9_gram7_run0 : Option (Grid 12) := box10542_9_gram7_run0Rows.map Grid.ofRows
private theorem box10542_9_gram7_run0_eq : (box10542_9_gram5_right.bind (run row10542Orientation.signs 7 0x9031b3918230b1849184a0818031)) = box10542_9_gram7_run0 := by decide +kernel

private theorem box10542_9_gram7_run : box10542_9_gram5_right.bind (run row10542Orientation.signs 7 0x9031b3918230b1849184a0818031) = box10542_9_gram7_run0 :=
  box10542_9_gram7_run0_eq

private def box10542_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_9_gram7_run0 0 0 1 10 (103136786068040) false).map Grid.toRows)
private def box10542_9_gram7_left : Option (Grid 12) := box10542_9_gram7_leftRows.map Grid.ofRows
private theorem box10542_9_gram7_left_eq : splitChild? row10542Orientation.signs box10542_9_gram7_run0 0 0 1 10 (103136786068040) false = box10542_9_gram7_left := by decide +kernel

private def box10542_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_9_gram7_run0 0 0 1 10 (103136786068040) true).map Grid.toRows)
private def box10542_9_gram7_right : Option (Grid 12) := box10542_9_gram7_rightRows.map Grid.ofRows
private theorem box10542_9_gram7_right_eq : splitChild? row10542Orientation.signs box10542_9_gram7_run0 0 0 1 10 (103136786068040) true = box10542_9_gram7_right := by decide +kernel

private def box10542_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_gram7_left.bind (run row10542Orientation.signs 16 0x906292312130321021ba60a8a2b5b2a1a2b5b2a1a286a680a894a081ba41a941))).map Grid.toRows)
private def box10542_9_gram8_run0 : Option (Grid 12) := box10542_9_gram8_run0Rows.map Grid.ofRows
private theorem box10542_9_gram8_run0_eq : (box10542_9_gram7_left.bind (run row10542Orientation.signs 16 0x906292312130321021ba60a8a2b5b2a1a2b5b2a1a286a680a894a081ba41a941)) = box10542_9_gram8_run0 := by decide +kernel

private theorem box10542_9_gram8_run : box10542_9_gram7_left.bind (run row10542Orientation.signs 16 0x906292312130321021ba60a8a2b5b2a1a2b5b2a1a286a680a894a081ba41a941) = box10542_9_gram8_run0 :=
  box10542_9_gram8_run0_eq

def box10542_9_gram8 : Tree 12 := .close 16 0x906292312130321021ba60a8a2b5b2a1a2b5b2a1a286a680a894a081ba41a941
private theorem box10542_9_gram8_checked : box10542_9_gram8.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box10542_9_gram8_run (by decide +kernel)

private def box10542_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_gram7_right.bind (run row10542Orientation.signs 2 0xa680a041))).map Grid.toRows)
private def box10542_9_gram9_run0 : Option (Grid 12) := box10542_9_gram9_run0Rows.map Grid.ofRows
private theorem box10542_9_gram9_run0_eq : (box10542_9_gram7_right.bind (run row10542Orientation.signs 2 0xa680a041)) = box10542_9_gram9_run0 := by decide +kernel

private theorem box10542_9_gram9_run : box10542_9_gram7_right.bind (run row10542Orientation.signs 2 0xa680a041) = box10542_9_gram9_run0 :=
  box10542_9_gram9_run0_eq

private def box10542_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_9_gram9_run0 0 0 1 8 (193506443059065) false).map Grid.toRows)
private def box10542_9_gram9_left : Option (Grid 12) := box10542_9_gram9_leftRows.map Grid.ofRows
private theorem box10542_9_gram9_left_eq : splitChild? row10542Orientation.signs box10542_9_gram9_run0 0 0 1 8 (193506443059065) false = box10542_9_gram9_left := by decide +kernel

private def box10542_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_9_gram9_run0 0 0 1 8 (193506443059065) true).map Grid.toRows)
private def box10542_9_gram9_right : Option (Grid 12) := box10542_9_gram9_rightRows.map Grid.ofRows
private theorem box10542_9_gram9_right_eq : splitChild? row10542Orientation.signs box10542_9_gram9_run0 0 0 1 8 (193506443059065) true = box10542_9_gram9_right := by decide +kernel

private def box10542_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_gram9_left.bind (run row10542Orientation.signs 27 0xb02121b02130b120b210321021bab098a2b5b0949062b2a1ba4192319031403121a093b860a8a286b384b18491844381a081a8418031))).map Grid.toRows)
private def box10542_9_gram10_run0 : Option (Grid 12) := box10542_9_gram10_run0Rows.map Grid.ofRows
private theorem box10542_9_gram10_run0_eq : (box10542_9_gram9_left.bind (run row10542Orientation.signs 27 0xb02121b02130b120b210321021bab098a2b5b0949062b2a1ba4192319031403121a093b860a8a286b384b18491844381a081a8418031)) = box10542_9_gram10_run0 := by decide +kernel

private theorem box10542_9_gram10_run : box10542_9_gram9_left.bind (run row10542Orientation.signs 27 0xb02121b02130b120b210321021bab098a2b5b0949062b2a1ba4192319031403121a093b860a8a286b384b18491844381a081a8418031) = box10542_9_gram10_run0 :=
  box10542_9_gram10_run0_eq

def box10542_9_gram10 : Tree 12 := .close 27 0xb02121b02130b120b210321021bab098a2b5b0949062b2a1ba4192319031403121a093b860a8a286b384b18491844381a081a8418031
private theorem box10542_9_gram10_checked : box10542_9_gram10.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box10542_9_gram10_run (by decide +kernel)

private def box10542_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_gram9_right.bind (run row10542Orientation.signs 14 0x906292312130321021ba93b860a8a2b5b384b2a1ba41a286b184a841))).map Grid.toRows)
private def box10542_9_gram11_run0 : Option (Grid 12) := box10542_9_gram11_run0Rows.map Grid.ofRows
private theorem box10542_9_gram11_run0_eq : (box10542_9_gram9_right.bind (run row10542Orientation.signs 14 0x906292312130321021ba93b860a8a2b5b384b2a1ba41a286b184a841)) = box10542_9_gram11_run0 := by decide +kernel

private theorem box10542_9_gram11_run : box10542_9_gram9_right.bind (run row10542Orientation.signs 14 0x906292312130321021ba93b860a8a2b5b384b2a1ba41a286b184a841) = box10542_9_gram11_run0 :=
  box10542_9_gram11_run0_eq

def box10542_9_gram11 : Tree 12 := .close 14 0x906292312130321021ba93b860a8a2b5b384b2a1ba41a286b184a841
private theorem box10542_9_gram11_checked : box10542_9_gram11.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box10542_9_gram11_run (by decide +kernel)

def box10542_9_gram9 : Tree 12 := .split 2 0xa680a041 1 8 (193506443059065) box10542_9_gram10 box10542_9_gram11
private theorem box10542_9_gram9_checked : box10542_9_gram9.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box10542_9_gram9_run box10542_9_gram9_left_eq box10542_9_gram9_right_eq box10542_9_gram10_checked box10542_9_gram11_checked

def box10542_9_gram7 : Tree 12 := .split 7 0x9031b3918230b1849184a0818031 1 10 (103136786068040) box10542_9_gram8 box10542_9_gram9
private theorem box10542_9_gram7_checked : box10542_9_gram7.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box10542_9_gram7_run box10542_9_gram7_left_eq box10542_9_gram7_right_eq box10542_9_gram8_checked box10542_9_gram9_checked

def box10542_9_gram5 : Tree 12 := .split 1 0xa041 1 8 (179530643910289) box10542_9_gram6 box10542_9_gram7
private theorem box10542_9_gram5_checked : box10542_9_gram5.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box10542_9_gram5_run box10542_9_gram5_left_eq box10542_9_gram5_right_eq box10542_9_gram6_checked box10542_9_gram7_checked

def box10542_9_gram3 : Tree 12 := .split 2 0xa1b49184 1 10 (82318448089247) box10542_9_gram4 box10542_9_gram5
private theorem box10542_9_gram3_checked : box10542_9_gram3.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box10542_9_gram3_run box10542_9_gram3_left_eq box10542_9_gram3_right_eq box10542_9_gram4_checked box10542_9_gram5_checked

def box10542_9_gram1 : Tree 12 := .split 10 0x81434310403143104031431040314310b1a44031 1 8 (151579045612738) box10542_9_gram2 box10542_9_gram3
private theorem box10542_9_gram1_checked : box10542_9_gram1.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box10542_9_gram1_run box10542_9_gram1_left_eq box10542_9_gram1_right_eq box10542_9_gram2_checked box10542_9_gram3_checked

private def box10542_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_gram0_right.bind (run row10542Orientation.signs 7 0x4310814340314310403143104031))).map Grid.toRows)
private def box10542_9_gram12_run0 : Option (Grid 12) := box10542_9_gram12_run0Rows.map Grid.ofRows
private theorem box10542_9_gram12_run0_eq : (box10542_9_gram0_right.bind (run row10542Orientation.signs 7 0x4310814340314310403143104031)) = box10542_9_gram12_run0 := by decide +kernel

private theorem box10542_9_gram12_run : box10542_9_gram0_right.bind (run row10542Orientation.signs 7 0x4310814340314310403143104031) = box10542_9_gram12_run0 :=
  box10542_9_gram12_run0_eq

private def box10542_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_9_gram12_run0 0 0 1 8 (151579045612738) false).map Grid.toRows)
private def box10542_9_gram12_left : Option (Grid 12) := box10542_9_gram12_leftRows.map Grid.ofRows
private theorem box10542_9_gram12_left_eq : splitChild? row10542Orientation.signs box10542_9_gram12_run0 0 0 1 8 (151579045612738) false = box10542_9_gram12_left := by decide +kernel

private def box10542_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_9_gram12_run0 0 0 1 8 (151579045612738) true).map Grid.toRows)
private def box10542_9_gram12_right : Option (Grid 12) := box10542_9_gram12_rightRows.map Grid.ofRows
private theorem box10542_9_gram12_right_eq : splitChild? row10542Orientation.signs box10542_9_gram12_run0 0 0 1 8 (151579045612738) true = box10542_9_gram12_right := by decide +kernel

private def box10542_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_gram12_left.bind (run row10542Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10542_9_gram13_run0 : Option (Grid 12) := box10542_9_gram13_run0Rows.map Grid.ofRows
private theorem box10542_9_gram13_run0_eq : (box10542_9_gram12_left.bind (run row10542Orientation.signs 5 0x30414380804140314381)) = box10542_9_gram13_run0 := by decide +kernel

private theorem box10542_9_gram13_run : box10542_9_gram12_left.bind (run row10542Orientation.signs 5 0x30414380804140314381) = box10542_9_gram13_run0 :=
  box10542_9_gram13_run0_eq

def box10542_9_gram13 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10542_9_gram13_checked : box10542_9_gram13.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box10542_9_gram13_run (by decide +kernel)

private theorem box10542_9_gram14_run : box10542_9_gram12_right.bind (run row10542Orientation.signs 0 0x0) = box10542_9_gram12_right :=
  run_from_zero row10542Orientation.signs 0 box10542_9_gram12_right

private def box10542_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_9_gram12_right 0 0 1 10 (165718683127337) false).map Grid.toRows)
private def box10542_9_gram14_left : Option (Grid 12) := box10542_9_gram14_leftRows.map Grid.ofRows
private theorem box10542_9_gram14_left_eq : splitChild? row10542Orientation.signs box10542_9_gram12_right 0 0 1 10 (165718683127337) false = box10542_9_gram14_left := by decide +kernel

private def box10542_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_9_gram12_right 0 0 1 10 (165718683127337) true).map Grid.toRows)
private def box10542_9_gram14_right : Option (Grid 12) := box10542_9_gram14_rightRows.map Grid.ofRows
private theorem box10542_9_gram14_right_eq : splitChild? row10542Orientation.signs box10542_9_gram12_right 0 0 1 10 (165718683127337) true = box10542_9_gram14_right := by decide +kernel

private theorem box10542_9_gram15_run : box10542_9_gram14_left.bind (run row10542Orientation.signs 0 0x0) = box10542_9_gram14_left :=
  run_from_zero row10542Orientation.signs 0 box10542_9_gram14_left

private def box10542_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_9_gram14_left 0 0 1 8 (179530643910289) false).map Grid.toRows)
private def box10542_9_gram15_left : Option (Grid 12) := box10542_9_gram15_leftRows.map Grid.ofRows
private theorem box10542_9_gram15_left_eq : splitChild? row10542Orientation.signs box10542_9_gram14_left 0 0 1 8 (179530643910289) false = box10542_9_gram15_left := by decide +kernel

private def box10542_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_9_gram14_left 0 0 1 8 (179530643910289) true).map Grid.toRows)
private def box10542_9_gram15_right : Option (Grid 12) := box10542_9_gram15_rightRows.map Grid.ofRows
private theorem box10542_9_gram15_right_eq : splitChild? row10542Orientation.signs box10542_9_gram14_left 0 0 1 8 (179530643910289) true = box10542_9_gram15_right := by decide +kernel

private def box10542_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_gram15_left.bind (run row10542Orientation.signs 21 0x906292319031324043104210429692316480938440314310403143104391403160a891844381a0818031))).map Grid.toRows)
private def box10542_9_gram16_run0 : Option (Grid 12) := box10542_9_gram16_run0Rows.map Grid.ofRows
private theorem box10542_9_gram16_run0_eq : (box10542_9_gram15_left.bind (run row10542Orientation.signs 21 0x906292319031324043104210429692316480938440314310403143104391403160a891844381a0818031)) = box10542_9_gram16_run0 := by decide +kernel

private theorem box10542_9_gram16_run : box10542_9_gram15_left.bind (run row10542Orientation.signs 21 0x906292319031324043104210429692316480938440314310403143104391403160a891844381a0818031) = box10542_9_gram16_run0 :=
  box10542_9_gram16_run0_eq

def box10542_9_gram16 : Tree 12 := .close 21 0x906292319031324043104210429692316480938440314310403143104391403160a891844381a0818031
private theorem box10542_9_gram16_checked : box10542_9_gram16.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box10542_9_gram16_run (by decide +kernel)

private def box10542_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_gram15_right.bind (run row10542Orientation.signs 3 0x4391b1849184))).map Grid.toRows)
private def box10542_9_gram17_run0 : Option (Grid 12) := box10542_9_gram17_run0Rows.map Grid.ofRows
private theorem box10542_9_gram17_run0_eq : (box10542_9_gram15_right.bind (run row10542Orientation.signs 3 0x4391b1849184)) = box10542_9_gram17_run0 := by decide +kernel

private theorem box10542_9_gram17_run : box10542_9_gram15_right.bind (run row10542Orientation.signs 3 0x4391b1849184) = box10542_9_gram17_run0 :=
  box10542_9_gram17_run0_eq

private def box10542_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_9_gram17_run0 0 0 1 10 (144836903587085) false).map Grid.toRows)
private def box10542_9_gram17_left : Option (Grid 12) := box10542_9_gram17_leftRows.map Grid.ofRows
private theorem box10542_9_gram17_left_eq : splitChild? row10542Orientation.signs box10542_9_gram17_run0 0 0 1 10 (144836903587085) false = box10542_9_gram17_left := by decide +kernel

private def box10542_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_9_gram17_run0 0 0 1 10 (144836903587085) true).map Grid.toRows)
private def box10542_9_gram17_right : Option (Grid 12) := box10542_9_gram17_rightRows.map Grid.ofRows
private theorem box10542_9_gram17_right_eq : splitChild? row10542Orientation.signs box10542_9_gram17_run0 0 0 1 10 (144836903587085) true = box10542_9_gram17_right := by decide +kernel

private def box10542_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_gram17_left.bind (run row10542Orientation.signs 1 0xba41))).map Grid.toRows)
private def box10542_9_gram18_run0 : Option (Grid 12) := box10542_9_gram18_run0Rows.map Grid.ofRows
private theorem box10542_9_gram18_run0_eq : (box10542_9_gram17_left.bind (run row10542Orientation.signs 1 0xba41)) = box10542_9_gram18_run0 := by decide +kernel

private theorem box10542_9_gram18_run : box10542_9_gram17_left.bind (run row10542Orientation.signs 1 0xba41) = box10542_9_gram18_run0 :=
  box10542_9_gram18_run0_eq

private def box10542_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_9_gram18_run0 0 0 1 8 (193506443059065) false).map Grid.toRows)
private def box10542_9_gram18_left : Option (Grid 12) := box10542_9_gram18_leftRows.map Grid.ofRows
private theorem box10542_9_gram18_left_eq : splitChild? row10542Orientation.signs box10542_9_gram18_run0 0 0 1 8 (193506443059065) false = box10542_9_gram18_left := by decide +kernel

private def box10542_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_9_gram18_run0 0 0 1 8 (193506443059065) true).map Grid.toRows)
private def box10542_9_gram18_right : Option (Grid 12) := box10542_9_gram18_rightRows.map Grid.ofRows
private theorem box10542_9_gram18_right_eq : splitChild? row10542Orientation.signs box10542_9_gram18_run0 0 0 1 8 (193506443059065) true = box10542_9_gram18_right := by decide +kernel

private def box10542_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_gram18_left.bind (run row10542Orientation.signs 32 0x329121b02130b210321021baa2b5ba85b094b0849062b2a19231403185ba93b860a8a286ba85b384b3914391ba41a680823085baba85b18491844381a081a8418031))).map Grid.toRows)
private def box10542_9_gram19_run0 : Option (Grid 12) := box10542_9_gram19_run0Rows.map Grid.ofRows
private theorem box10542_9_gram19_run0_eq : (box10542_9_gram18_left.bind (run row10542Orientation.signs 32 0x329121b02130b210321021baa2b5ba85b094b0849062b2a19231403185ba93b860a8a286ba85b384b3914391ba41a680823085baba85b18491844381a081a8418031)) = box10542_9_gram19_run0 := by decide +kernel

private def box10542_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_gram19_run0.bind (run row10542Orientation.signs 1 0x3291))).map Grid.toRows)
private def box10542_9_gram19_run32 : Option (Grid 12) := box10542_9_gram19_run32Rows.map Grid.ofRows
private theorem box10542_9_gram19_run32_eq : (box10542_9_gram19_run0.bind (run row10542Orientation.signs 1 0x3291)) = box10542_9_gram19_run32 := by decide +kernel

private theorem box10542_9_gram19_run : box10542_9_gram18_left.bind (run row10542Orientation.signs 33 0x329121b02130b210321021baa2b5ba85b094b0849062b2a19231403185ba93b860a8a286ba85b384b3914391ba41a680823085baba85b18491844381a081a8418031) = box10542_9_gram19_run32 :=
  run_from_eq row10542Orientation.signs 32 1 0x329121b02130b210321021baa2b5ba85b094b0849062b2a19231403185ba93b860a8a286ba85b384b3914391ba41a680823085baba85b18491844381a081a8418031 box10542_9_gram19_run0_eq (box10542_9_gram19_run32_eq)

def box10542_9_gram19 : Tree 12 := .close 33 0x329121b02130b210321021baa2b5ba85b094b0849062b2a19231403185ba93b860a8a286ba85b384b3914391ba41a680823085baba85b18491844381a081a8418031
private theorem box10542_9_gram19_checked : box10542_9_gram19.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box10542_9_gram19_run (by decide +kernel)

private def box10542_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_gram18_right.bind (run row10542Orientation.signs 27 0x90629231321021ba60a8a2b5b2a1a2b5b2a19031a296a680ba85a083a391ba41a941923185ba93b8b384b18491844381a081a8418031))).map Grid.toRows)
private def box10542_9_gram20_run0 : Option (Grid 12) := box10542_9_gram20_run0Rows.map Grid.ofRows
private theorem box10542_9_gram20_run0_eq : (box10542_9_gram18_right.bind (run row10542Orientation.signs 27 0x90629231321021ba60a8a2b5b2a1a2b5b2a19031a296a680ba85a083a391ba41a941923185ba93b8b384b18491844381a081a8418031)) = box10542_9_gram20_run0 := by decide +kernel

private theorem box10542_9_gram20_run : box10542_9_gram18_right.bind (run row10542Orientation.signs 27 0x90629231321021ba60a8a2b5b2a1a2b5b2a19031a296a680ba85a083a391ba41a941923185ba93b8b384b18491844381a081a8418031) = box10542_9_gram20_run0 :=
  box10542_9_gram20_run0_eq

def box10542_9_gram20 : Tree 12 := .close 27 0x90629231321021ba60a8a2b5b2a1a2b5b2a19031a296a680ba85a083a391ba41a941923185ba93b8b384b18491844381a081a8418031
private theorem box10542_9_gram20_checked : box10542_9_gram20.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box10542_9_gram20_run (by decide +kernel)

def box10542_9_gram18 : Tree 12 := .split 1 0xba41 1 8 (193506443059065) box10542_9_gram19 box10542_9_gram20
private theorem box10542_9_gram18_checked : box10542_9_gram18.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box10542_9_gram18_run box10542_9_gram18_left_eq box10542_9_gram18_right_eq box10542_9_gram19_checked box10542_9_gram20_checked

private def box10542_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_gram17_right.bind (run row10542Orientation.signs 5 0xba8585baba85ba41a041))).map Grid.toRows)
private def box10542_9_gram21_run0 : Option (Grid 12) := box10542_9_gram21_run0Rows.map Grid.ofRows
private theorem box10542_9_gram21_run0_eq : (box10542_9_gram17_right.bind (run row10542Orientation.signs 5 0xba8585baba85ba41a041)) = box10542_9_gram21_run0 := by decide +kernel

private theorem box10542_9_gram21_run : box10542_9_gram17_right.bind (run row10542Orientation.signs 5 0xba8585baba85ba41a041) = box10542_9_gram21_run0 :=
  box10542_9_gram21_run0_eq

private def box10542_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_9_gram21_run0 0 0 1 8 (193506443059065) false).map Grid.toRows)
private def box10542_9_gram21_left : Option (Grid 12) := box10542_9_gram21_leftRows.map Grid.ofRows
private theorem box10542_9_gram21_left_eq : splitChild? row10542Orientation.signs box10542_9_gram21_run0 0 0 1 8 (193506443059065) false = box10542_9_gram21_left := by decide +kernel

private def box10542_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_9_gram21_run0 0 0 1 8 (193506443059065) true).map Grid.toRows)
private def box10542_9_gram21_right : Option (Grid 12) := box10542_9_gram21_rightRows.map Grid.ofRows
private theorem box10542_9_gram21_right_eq : splitChild? row10542Orientation.signs box10542_9_gram21_run0 0 0 1 8 (193506443059065) true = box10542_9_gram21_right := by decide +kernel

private def box10542_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_gram21_left.bind (run row10542Orientation.signs 27 0x906292312130321021a551ba60a8ba8551935183903185ba53ba95b853a8a391ba41a94185ba93b8b384b1849184a0834381a8418031))).map Grid.toRows)
private def box10542_9_gram22_run0 : Option (Grid 12) := box10542_9_gram22_run0Rows.map Grid.ofRows
private theorem box10542_9_gram22_run0_eq : (box10542_9_gram21_left.bind (run row10542Orientation.signs 27 0x906292312130321021a551ba60a8ba8551935183903185ba53ba95b853a8a391ba41a94185ba93b8b384b1849184a0834381a8418031)) = box10542_9_gram22_run0 := by decide +kernel

private theorem box10542_9_gram22_run : box10542_9_gram21_left.bind (run row10542Orientation.signs 27 0x906292312130321021a551ba60a8ba8551935183903185ba53ba95b853a8a391ba41a94185ba93b8b384b1849184a0834381a8418031) = box10542_9_gram22_run0 :=
  box10542_9_gram22_run0_eq

def box10542_9_gram22 : Tree 12 := .close 27 0x906292312130321021a551ba60a8ba8551935183903185ba53ba95b853a8a391ba41a94185ba93b8b384b1849184a0834381a8418031
private theorem box10542_9_gram22_checked : box10542_9_gram22.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box10542_9_gram22_run (by decide +kernel)

private def box10542_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_gram21_right.bind (run row10542Orientation.signs 32 0xa042a2b142b1b2a14291923121b0a2803210a28682b5b2a521a5b091a091a290ba85905285ba51ba50ba95b895a8ba85903185ba93b8ba85b384b0845193518350434031a68085ba54ba53ba95b843b853a8a8b5ba85b391a3914391ba41a9419231823085ba93b8b384b18491844381a8418031))).map Grid.toRows)
private def box10542_9_gram23_run0 : Option (Grid 12) := box10542_9_gram23_run0Rows.map Grid.ofRows
private theorem box10542_9_gram23_run0_eq : (box10542_9_gram21_right.bind (run row10542Orientation.signs 32 0xa042a2b142b1b2a14291923121b0a2803210a28682b5b2a521a5b091a091a290ba85905285ba51ba50ba95b895a8ba85903185ba93b8ba85b384b0845193518350434031a68085ba54ba53ba95b843b853a8a8b5ba85b391a3914391ba41a9419231823085ba93b8b384b18491844381a8418031)) = box10542_9_gram23_run0 := by decide +kernel

private def box10542_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_gram23_run0.bind (run row10542Orientation.signs 26 0xa042a2b142b1b2a14291923121b0a2803210a28682b5b2a521a5b091a091a290ba85905285ba51ba50ba95b895a8ba85903185ba))).map Grid.toRows)
private def box10542_9_gram23_run32 : Option (Grid 12) := box10542_9_gram23_run32Rows.map Grid.ofRows
private theorem box10542_9_gram23_run32_eq : (box10542_9_gram23_run0.bind (run row10542Orientation.signs 26 0xa042a2b142b1b2a14291923121b0a2803210a28682b5b2a521a5b091a091a290ba85905285ba51ba50ba95b895a8ba85903185ba)) = box10542_9_gram23_run32 := by decide +kernel

private theorem box10542_9_gram23_run : box10542_9_gram21_right.bind (run row10542Orientation.signs 58 0xa042a2b142b1b2a14291923121b0a2803210a28682b5b2a521a5b091a091a290ba85905285ba51ba50ba95b895a8ba85903185ba93b8ba85b384b0845193518350434031a68085ba54ba53ba95b843b853a8a8b5ba85b391a3914391ba41a9419231823085ba93b8b384b18491844381a8418031) = box10542_9_gram23_run32 :=
  run_from_eq row10542Orientation.signs 32 26 0xa042a2b142b1b2a14291923121b0a2803210a28682b5b2a521a5b091a091a290ba85905285ba51ba50ba95b895a8ba85903185ba93b8ba85b384b0845193518350434031a68085ba54ba53ba95b843b853a8a8b5ba85b391a3914391ba41a9419231823085ba93b8b384b18491844381a8418031 box10542_9_gram23_run0_eq (box10542_9_gram23_run32_eq)

def box10542_9_gram23 : Tree 12 := .close 58 0xa042a2b142b1b2a14291923121b0a2803210a28682b5b2a521a5b091a091a290ba85905285ba51ba50ba95b895a8ba85903185ba93b8ba85b384b0845193518350434031a68085ba54ba53ba95b843b853a8a8b5ba85b391a3914391ba41a9419231823085ba93b8b384b18491844381a8418031
private theorem box10542_9_gram23_checked : box10542_9_gram23.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box10542_9_gram23_run (by decide +kernel)

def box10542_9_gram21 : Tree 12 := .split 5 0xba8585baba85ba41a041 1 8 (193506443059065) box10542_9_gram22 box10542_9_gram23
private theorem box10542_9_gram21_checked : box10542_9_gram21.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box10542_9_gram21_run box10542_9_gram21_left_eq box10542_9_gram21_right_eq box10542_9_gram22_checked box10542_9_gram23_checked

def box10542_9_gram17 : Tree 12 := .split 3 0x4391b1849184 1 10 (144836903587085) box10542_9_gram18 box10542_9_gram21
private theorem box10542_9_gram17_checked : box10542_9_gram17.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box10542_9_gram17_run box10542_9_gram17_left_eq box10542_9_gram17_right_eq box10542_9_gram18_checked box10542_9_gram21_checked

def box10542_9_gram15 : Tree 12 := .split 0 0x0 1 8 (179530643910289) box10542_9_gram16 box10542_9_gram17
private theorem box10542_9_gram15_checked : box10542_9_gram15.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box10542_9_gram15_run box10542_9_gram15_left_eq box10542_9_gram15_right_eq box10542_9_gram16_checked box10542_9_gram17_checked

private def box10542_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_gram14_right.bind (run row10542Orientation.signs 2 0xa391a041))).map Grid.toRows)
private def box10542_9_gram24_run0 : Option (Grid 12) := box10542_9_gram24_run0Rows.map Grid.ofRows
private theorem box10542_9_gram24_run0_eq : (box10542_9_gram14_right.bind (run row10542Orientation.signs 2 0xa391a041)) = box10542_9_gram24_run0 := by decide +kernel

private theorem box10542_9_gram24_run : box10542_9_gram14_right.bind (run row10542Orientation.signs 2 0xa391a041) = box10542_9_gram24_run0 :=
  box10542_9_gram24_run0_eq

private def box10542_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_9_gram24_run0 0 0 1 8 (179530643910289) false).map Grid.toRows)
private def box10542_9_gram24_left : Option (Grid 12) := box10542_9_gram24_leftRows.map Grid.ofRows
private theorem box10542_9_gram24_left_eq : splitChild? row10542Orientation.signs box10542_9_gram24_run0 0 0 1 8 (179530643910289) false = box10542_9_gram24_left := by decide +kernel

private def box10542_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_9_gram24_run0 0 0 1 8 (179530643910289) true).map Grid.toRows)
private def box10542_9_gram24_right : Option (Grid 12) := box10542_9_gram24_rightRows.map Grid.ofRows
private theorem box10542_9_gram24_right_eq : splitChild? row10542Orientation.signs box10542_9_gram24_run0 0 0 1 8 (179530643910289) true = box10542_9_gram24_right := by decide +kernel

private def box10542_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_gram24_left.bind (run row10542Orientation.signs 15 0x90629231903132a09384a3914391a271a941a93160a89184a183a0838031))).map Grid.toRows)
private def box10542_9_gram25_run0 : Option (Grid 12) := box10542_9_gram25_run0Rows.map Grid.ofRows
private theorem box10542_9_gram25_run0_eq : (box10542_9_gram24_left.bind (run row10542Orientation.signs 15 0x90629231903132a09384a3914391a271a941a93160a89184a183a0838031)) = box10542_9_gram25_run0 := by decide +kernel

private theorem box10542_9_gram25_run : box10542_9_gram24_left.bind (run row10542Orientation.signs 15 0x90629231903132a09384a3914391a271a941a93160a89184a183a0838031) = box10542_9_gram25_run0 :=
  box10542_9_gram25_run0_eq

def box10542_9_gram25 : Tree 12 := .close 15 0x90629231903132a09384a3914391a271a941a93160a89184a183a0838031
private theorem box10542_9_gram25_checked : box10542_9_gram25.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box10542_9_gram25_run (by decide +kernel)

private def box10542_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_gram24_right.bind (run row10542Orientation.signs 14 0x903193b8b384b39193b843b860a8b384b3914391a680b18491848031))).map Grid.toRows)
private def box10542_9_gram26_run0 : Option (Grid 12) := box10542_9_gram26_run0Rows.map Grid.ofRows
private theorem box10542_9_gram26_run0_eq : (box10542_9_gram24_right.bind (run row10542Orientation.signs 14 0x903193b8b384b39193b843b860a8b384b3914391a680b18491848031)) = box10542_9_gram26_run0 := by decide +kernel

private theorem box10542_9_gram26_run : box10542_9_gram24_right.bind (run row10542Orientation.signs 14 0x903193b8b384b39193b843b860a8b384b3914391a680b18491848031) = box10542_9_gram26_run0 :=
  box10542_9_gram26_run0_eq

private def box10542_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_9_gram26_run0 0 0 1 10 (183377472954809) false).map Grid.toRows)
private def box10542_9_gram26_left : Option (Grid 12) := box10542_9_gram26_leftRows.map Grid.ofRows
private theorem box10542_9_gram26_left_eq : splitChild? row10542Orientation.signs box10542_9_gram26_run0 0 0 1 10 (183377472954809) false = box10542_9_gram26_left := by decide +kernel

private def box10542_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_9_gram26_run0 0 0 1 10 (183377472954809) true).map Grid.toRows)
private def box10542_9_gram26_right : Option (Grid 12) := box10542_9_gram26_rightRows.map Grid.ofRows
private theorem box10542_9_gram26_right_eq : splitChild? row10542Orientation.signs box10542_9_gram26_run0 0 0 1 10 (183377472954809) true = box10542_9_gram26_right := by decide +kernel

private def box10542_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_gram26_left.bind (run row10542Orientation.signs 21 0xba8572a3a2909062927185baba8572a3a29070839062a271927197a387a372a371a370a3a391ba41a941))).map Grid.toRows)
private def box10542_9_gram27_run0 : Option (Grid 12) := box10542_9_gram27_run0Rows.map Grid.ofRows
private theorem box10542_9_gram27_run0_eq : (box10542_9_gram26_left.bind (run row10542Orientation.signs 21 0xba8572a3a2909062927185baba8572a3a29070839062a271927197a387a372a371a370a3a391ba41a941)) = box10542_9_gram27_run0 := by decide +kernel

private theorem box10542_9_gram27_run : box10542_9_gram26_left.bind (run row10542Orientation.signs 21 0xba8572a3a2909062927185baba8572a3a29070839062a271927197a387a372a371a370a3a391ba41a941) = box10542_9_gram27_run0 :=
  box10542_9_gram27_run0_eq

private def box10542_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_9_gram27_run0 0 0 1 8 (193506443059065) false).map Grid.toRows)
private def box10542_9_gram27_left : Option (Grid 12) := box10542_9_gram27_leftRows.map Grid.ofRows
private theorem box10542_9_gram27_left_eq : splitChild? row10542Orientation.signs box10542_9_gram27_run0 0 0 1 8 (193506443059065) false = box10542_9_gram27_left := by decide +kernel

private def box10542_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_9_gram27_run0 0 0 1 8 (193506443059065) true).map Grid.toRows)
private def box10542_9_gram27_right : Option (Grid 12) := box10542_9_gram27_rightRows.map Grid.ofRows
private theorem box10542_9_gram27_right_eq : splitChild? row10542Orientation.signs box10542_9_gram27_run0 0 0 1 8 (193506443059065) true = box10542_9_gram27_right := by decide +kernel

private def box10542_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_gram27_left.bind (run row10542Orientation.signs 9 0x90629231903132a060a89184a083a8418031))).map Grid.toRows)
private def box10542_9_gram28_run0 : Option (Grid 12) := box10542_9_gram28_run0Rows.map Grid.ofRows
private theorem box10542_9_gram28_run0_eq : (box10542_9_gram27_left.bind (run row10542Orientation.signs 9 0x90629231903132a060a89184a083a8418031)) = box10542_9_gram28_run0 := by decide +kernel

private theorem box10542_9_gram28_run : box10542_9_gram27_left.bind (run row10542Orientation.signs 9 0x90629231903132a060a89184a083a8418031) = box10542_9_gram28_run0 :=
  box10542_9_gram28_run0_eq

def box10542_9_gram28 : Tree 12 := .close 9 0x90629231903132a060a89184a083a8418031
private theorem box10542_9_gram28_checked : box10542_9_gram28.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box10542_9_gram28_run (by decide +kernel)

private def box10542_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_gram27_right.bind (run row10542Orientation.signs 26 0xa2b1b2a1a271a2b021b0a28082a9a8b582b5b2a5ba85b084b2a3a391ba41a9414031a29085bab384b18491849062438180319270))).map Grid.toRows)
private def box10542_9_gram29_run0 : Option (Grid 12) := box10542_9_gram29_run0Rows.map Grid.ofRows
private theorem box10542_9_gram29_run0_eq : (box10542_9_gram27_right.bind (run row10542Orientation.signs 26 0xa2b1b2a1a271a2b021b0a28082a9a8b582b5b2a5ba85b084b2a3a391ba41a9414031a29085bab384b18491849062438180319270)) = box10542_9_gram29_run0 := by decide +kernel

private theorem box10542_9_gram29_run : box10542_9_gram27_right.bind (run row10542Orientation.signs 26 0xa2b1b2a1a271a2b021b0a28082a9a8b582b5b2a5ba85b084b2a3a391ba41a9414031a29085bab384b18491849062438180319270) = box10542_9_gram29_run0 :=
  box10542_9_gram29_run0_eq

def box10542_9_gram29 : Tree 12 := .close 26 0xa2b1b2a1a271a2b021b0a28082a9a8b582b5b2a5ba85b084b2a3a391ba41a9414031a29085bab384b18491849062438180319270
private theorem box10542_9_gram29_checked : box10542_9_gram29.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box10542_9_gram29_run (by decide +kernel)

def box10542_9_gram27 : Tree 12 := .split 21 0xba8572a3a2909062927185baba8572a3a29070839062a271927197a387a372a371a370a3a391ba41a941 1 8 (193506443059065) box10542_9_gram28 box10542_9_gram29
private theorem box10542_9_gram27_checked : box10542_9_gram27.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box10542_9_gram27_run box10542_9_gram27_left_eq box10542_9_gram27_right_eq box10542_9_gram28_checked box10542_9_gram29_checked

private def box10542_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_9_gram26_right.bind (run row10542Orientation.signs 1 0xa031))).map Grid.toRows)
private def box10542_9_gram30_run0 : Option (Grid 12) := box10542_9_gram30_run0Rows.map Grid.ofRows
private theorem box10542_9_gram30_run0_eq : (box10542_9_gram26_right.bind (run row10542Orientation.signs 1 0xa031)) = box10542_9_gram30_run0 := by decide +kernel

private theorem box10542_9_gram30_run : box10542_9_gram26_right.bind (run row10542Orientation.signs 1 0xa031) = box10542_9_gram30_run0 :=
  box10542_9_gram30_run0_eq

def box10542_9_gram30 : Tree 12 := .close 1 0xa031
private theorem box10542_9_gram30_checked : box10542_9_gram30.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box10542_9_gram30_run (by decide +kernel)

def box10542_9_gram26 : Tree 12 := .split 14 0x903193b8b384b39193b843b860a8b384b3914391a680b18491848031 1 10 (183377472954809) box10542_9_gram27 box10542_9_gram30
private theorem box10542_9_gram26_checked : box10542_9_gram26.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box10542_9_gram26_run box10542_9_gram26_left_eq box10542_9_gram26_right_eq box10542_9_gram27_checked box10542_9_gram30_checked

def box10542_9_gram24 : Tree 12 := .split 2 0xa391a041 1 8 (179530643910289) box10542_9_gram25 box10542_9_gram26
private theorem box10542_9_gram24_checked : box10542_9_gram24.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box10542_9_gram24_run box10542_9_gram24_left_eq box10542_9_gram24_right_eq box10542_9_gram25_checked box10542_9_gram26_checked

def box10542_9_gram14 : Tree 12 := .split 0 0x0 1 10 (165718683127337) box10542_9_gram15 box10542_9_gram24
private theorem box10542_9_gram14_checked : box10542_9_gram14.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box10542_9_gram14_run box10542_9_gram14_left_eq box10542_9_gram14_right_eq box10542_9_gram15_checked box10542_9_gram24_checked

def box10542_9_gram12 : Tree 12 := .split 7 0x4310814340314310403143104031 1 8 (151579045612738) box10542_9_gram13 box10542_9_gram14
private theorem box10542_9_gram12_checked : box10542_9_gram12.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box10542_9_gram12_run box10542_9_gram12_left_eq box10542_9_gram12_right_eq box10542_9_gram13_checked box10542_9_gram14_checked

def box10542_9_gram0 : Tree 12 := .split 17 0x213032102130321021303210b091903121303210a9b4b194a0839083439121303210 1 10 (123955124046834) box10542_9_gram1 box10542_9_gram12
private theorem box10542_9_gram0_checked : box10542_9_gram0.checkToFrom row10542Orientation.signs (fun _ => false) box10542_9_start = true :=
  Tree.checkToFrom_split_eq box10542_9_gram0_run box10542_9_gram0_left_eq box10542_9_gram0_right_eq box10542_9_gram1_checked box10542_9_gram12_checked

def box10542_9 : CoherenceTree 12 := .box box10542_9_gram0

theorem box10542_9_checked : box10542_9.withAngles row10542Pattern row10542Orientation.signs row10542Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10542Pattern) (s := row10542Orientation.signs) (cuts := row10542Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box10542_9_gram0)
    box10542_9_start_eq box10542_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
