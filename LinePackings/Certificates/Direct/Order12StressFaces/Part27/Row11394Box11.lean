module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11394 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11394_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11394Pattern row11394Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box11394_11_start : Option (Grid 12) := box11394_11_startRows.map Grid.ofRows
private theorem box11394_11_start_eq : (some (angleStart row11394Pattern row11394Cuts (207851678114774, 208221114021707))) = box11394_11_start := by decide +kernel

private def box11394_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_start.bind (run row11394Orientation.signs 21 0x40313270b4a9a2b6a4b9b4a9b27681434381a4b9b4a98143b0724381a4b9b384a384a1848143b372a372))).map Grid.toRows)
private def box11394_11_gram0_run0 : Option (Grid 12) := box11394_11_gram0_run0Rows.map Grid.ofRows
private theorem box11394_11_gram0_run0_eq : (box11394_11_start.bind (run row11394Orientation.signs 21 0x40313270b4a9a2b6a4b9b4a9b27681434381a4b9b4a98143b0724381a4b9b384a384a1848143b372a372)) = box11394_11_gram0_run0 := by decide +kernel

private theorem box11394_11_gram0_run : box11394_11_start.bind (run row11394Orientation.signs 21 0x40313270b4a9a2b6a4b9b4a9b27681434381a4b9b4a98143b0724381a4b9b384a384a1848143b372a372) = box11394_11_gram0_run0 :=
  box11394_11_gram0_run0_eq

private def box11394_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram0_run0 0 0 5 11 (-98304007815791) false).map Grid.toRows)
private def box11394_11_gram0_left : Option (Grid 12) := box11394_11_gram0_leftRows.map Grid.ofRows
private theorem box11394_11_gram0_left_eq : splitChild? row11394Orientation.signs box11394_11_gram0_run0 0 0 5 11 (-98304007815791) false = box11394_11_gram0_left := by decide +kernel

private def box11394_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram0_run0 0 0 5 11 (-98304007815791) true).map Grid.toRows)
private def box11394_11_gram0_right : Option (Grid 12) := box11394_11_gram0_rightRows.map Grid.ofRows
private theorem box11394_11_gram0_right_eq : splitChild? row11394Orientation.signs box11394_11_gram0_run0 0 0 5 11 (-98304007815791) true = box11394_11_gram0_right := by decide +kernel

private def box11394_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram0_left.bind (run row11394Orientation.signs 2 0x425353b8))).map Grid.toRows)
private def box11394_11_gram1_run0 : Option (Grid 12) := box11394_11_gram1_run0Rows.map Grid.ofRows
private theorem box11394_11_gram1_run0_eq : (box11394_11_gram0_left.bind (run row11394Orientation.signs 2 0x425353b8)) = box11394_11_gram1_run0 := by decide +kernel

private theorem box11394_11_gram1_run : box11394_11_gram0_left.bind (run row11394Orientation.signs 2 0x425353b8) = box11394_11_gram1_run0 :=
  box11394_11_gram1_run0_eq

private def box11394_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram1_run0 0 0 5 10 (86527587165556) false).map Grid.toRows)
private def box11394_11_gram1_left : Option (Grid 12) := box11394_11_gram1_leftRows.map Grid.ofRows
private theorem box11394_11_gram1_left_eq : splitChild? row11394Orientation.signs box11394_11_gram1_run0 0 0 5 10 (86527587165556) false = box11394_11_gram1_left := by decide +kernel

private def box11394_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram1_run0 0 0 5 10 (86527587165556) true).map Grid.toRows)
private def box11394_11_gram1_right : Option (Grid 12) := box11394_11_gram1_rightRows.map Grid.ofRows
private theorem box11394_11_gram1_right_eq : splitChild? row11394Orientation.signs box11394_11_gram1_run0 0 0 5 10 (86527587165556) true = box11394_11_gram1_right := by decide +kernel

private theorem box11394_11_gram2_run : box11394_11_gram1_left.bind (run row11394Orientation.signs 0 0x0) = box11394_11_gram1_left :=
  run_from_zero row11394Orientation.signs 0 box11394_11_gram1_left

private def box11394_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram1_left 0 0 5 11 (-134708026521138) false).map Grid.toRows)
private def box11394_11_gram2_left : Option (Grid 12) := box11394_11_gram2_leftRows.map Grid.ofRows
private theorem box11394_11_gram2_left_eq : splitChild? row11394Orientation.signs box11394_11_gram1_left 0 0 5 11 (-134708026521138) false = box11394_11_gram2_left := by decide +kernel

private def box11394_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram1_left 0 0 5 11 (-134708026521138) true).map Grid.toRows)
private def box11394_11_gram2_right : Option (Grid 12) := box11394_11_gram2_rightRows.map Grid.ofRows
private theorem box11394_11_gram2_right_eq : splitChild? row11394Orientation.signs box11394_11_gram1_left 0 0 5 11 (-134708026521138) true = box11394_11_gram2_right := by decide +kernel

private def box11394_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram2_left.bind (run row11394Orientation.signs 3 0x853253b882b5))).map Grid.toRows)
private def box11394_11_gram3_run0 : Option (Grid 12) := box11394_11_gram3_run0Rows.map Grid.ofRows
private theorem box11394_11_gram3_run0_eq : (box11394_11_gram2_left.bind (run row11394Orientation.signs 3 0x853253b882b5)) = box11394_11_gram3_run0 := by decide +kernel

private theorem box11394_11_gram3_run : box11394_11_gram2_left.bind (run row11394Orientation.signs 3 0x853253b882b5) = box11394_11_gram3_run0 :=
  box11394_11_gram3_run0_eq

def box11394_11_gram3 : Tree 12 := .close 3 0x853253b882b5
private theorem box11394_11_gram3_checked : box11394_11_gram3.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box11394_11_gram3_run (by decide +kernel)

private def box11394_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram2_right.bind (run row11394Orientation.signs 5 0xa1722130328574b582b5))).map Grid.toRows)
private def box11394_11_gram4_run0 : Option (Grid 12) := box11394_11_gram4_run0Rows.map Grid.ofRows
private theorem box11394_11_gram4_run0_eq : (box11394_11_gram2_right.bind (run row11394Orientation.signs 5 0xa1722130328574b582b5)) = box11394_11_gram4_run0 := by decide +kernel

private theorem box11394_11_gram4_run : box11394_11_gram2_right.bind (run row11394Orientation.signs 5 0xa1722130328574b582b5) = box11394_11_gram4_run0 :=
  box11394_11_gram4_run0_eq

private def box11394_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram4_run0 0 0 5 10 (56011778785327) false).map Grid.toRows)
private def box11394_11_gram4_left : Option (Grid 12) := box11394_11_gram4_leftRows.map Grid.ofRows
private theorem box11394_11_gram4_left_eq : splitChild? row11394Orientation.signs box11394_11_gram4_run0 0 0 5 10 (56011778785327) false = box11394_11_gram4_left := by decide +kernel

private def box11394_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram4_run0 0 0 5 10 (56011778785327) true).map Grid.toRows)
private def box11394_11_gram4_right : Option (Grid 12) := box11394_11_gram4_rightRows.map Grid.ofRows
private theorem box11394_11_gram4_right_eq : splitChild? row11394Orientation.signs box11394_11_gram4_run0 0 0 5 10 (56011778785327) true = box11394_11_gram4_right := by decide +kernel

private theorem box11394_11_gram5_run : box11394_11_gram4_left.bind (run row11394Orientation.signs 0 0x0) = box11394_11_gram4_left :=
  run_from_zero row11394Orientation.signs 0 box11394_11_gram4_left

private def box11394_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram4_left 0 0 5 11 (-116506017168465) false).map Grid.toRows)
private def box11394_11_gram5_left : Option (Grid 12) := box11394_11_gram5_leftRows.map Grid.ofRows
private theorem box11394_11_gram5_left_eq : splitChild? row11394Orientation.signs box11394_11_gram4_left 0 0 5 11 (-116506017168465) false = box11394_11_gram5_left := by decide +kernel

private def box11394_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram4_left 0 0 5 11 (-116506017168465) true).map Grid.toRows)
private def box11394_11_gram5_right : Option (Grid 12) := box11394_11_gram5_rightRows.map Grid.ofRows
private theorem box11394_11_gram5_right_eq : splitChild? row11394Orientation.signs box11394_11_gram4_left 0 0 5 11 (-116506017168465) true = box11394_11_gram5_right := by decide +kernel

private def box11394_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram5_left.bind (run row11394Orientation.signs 22 0x204140312130432032a8a2b6b2a6a29642a5a2549254425395ba92baa4b953b8a2b692b6b2a6a2b582b5b485))).map Grid.toRows)
private def box11394_11_gram6_run0 : Option (Grid 12) := box11394_11_gram6_run0Rows.map Grid.ofRows
private theorem box11394_11_gram6_run0_eq : (box11394_11_gram5_left.bind (run row11394Orientation.signs 22 0x204140312130432032a8a2b6b2a6a29642a5a2549254425395ba92baa4b953b8a2b692b6b2a6a2b582b5b485)) = box11394_11_gram6_run0 := by decide +kernel

private theorem box11394_11_gram6_run : box11394_11_gram5_left.bind (run row11394Orientation.signs 22 0x204140312130432032a8a2b6b2a6a29642a5a2549254425395ba92baa4b953b8a2b692b6b2a6a2b582b5b485) = box11394_11_gram6_run0 :=
  box11394_11_gram6_run0_eq

def box11394_11_gram6 : Tree 12 := .close 22 0x204140312130432032a8a2b6b2a6a29642a5a2549254425395ba92baa4b953b8a2b692b6b2a6a2b582b5b485
private theorem box11394_11_gram6_checked : box11394_11_gram6.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box11394_11_gram6_run (by decide +kernel)

private def box11394_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram5_right.bind (run row11394Orientation.signs 1 0x74b5))).map Grid.toRows)
private def box11394_11_gram7_run0 : Option (Grid 12) := box11394_11_gram7_run0Rows.map Grid.ofRows
private theorem box11394_11_gram7_run0_eq : (box11394_11_gram5_right.bind (run row11394Orientation.signs 1 0x74b5)) = box11394_11_gram7_run0 := by decide +kernel

private theorem box11394_11_gram7_run : box11394_11_gram5_right.bind (run row11394Orientation.signs 1 0x74b5) = box11394_11_gram7_run0 :=
  box11394_11_gram7_run0_eq

private def box11394_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram7_run0 0 0 5 10 (40753874595212) false).map Grid.toRows)
private def box11394_11_gram7_left : Option (Grid 12) := box11394_11_gram7_leftRows.map Grid.ofRows
private theorem box11394_11_gram7_left_eq : splitChild? row11394Orientation.signs box11394_11_gram7_run0 0 0 5 10 (40753874595212) false = box11394_11_gram7_left := by decide +kernel

private def box11394_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram7_run0 0 0 5 10 (40753874595212) true).map Grid.toRows)
private def box11394_11_gram7_right : Option (Grid 12) := box11394_11_gram7_rightRows.map Grid.ofRows
private theorem box11394_11_gram7_right_eq : splitChild? row11394Orientation.signs box11394_11_gram7_run0 0 0 5 10 (40753874595212) true = box11394_11_gram7_right := by decide +kernel

private def box11394_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram7_left.bind (run row11394Orientation.signs 12 0x908598649564645295ba65ba64baa4b964b9b4a986a5a485))).map Grid.toRows)
private def box11394_11_gram8_run0 : Option (Grid 12) := box11394_11_gram8_run0Rows.map Grid.ofRows
private theorem box11394_11_gram8_run0_eq : (box11394_11_gram7_left.bind (run row11394Orientation.signs 12 0x908598649564645295ba65ba64baa4b964b9b4a986a5a485)) = box11394_11_gram8_run0 := by decide +kernel

private theorem box11394_11_gram8_run : box11394_11_gram7_left.bind (run row11394Orientation.signs 12 0x908598649564645295ba65ba64baa4b964b9b4a986a5a485) = box11394_11_gram8_run0 :=
  box11394_11_gram8_run0_eq

def box11394_11_gram8 : Tree 12 := .close 12 0x908598649564645295ba65ba64baa4b964b9b4a986a5a485
private theorem box11394_11_gram8_checked : box11394_11_gram8.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box11394_11_gram8_run (by decide +kernel)

private def box11394_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram7_right.bind (run row11394Orientation.signs 18 0xba62a2b9b2a992a7a2b6b29697b5925495ba92ba42a7a2b692b6b2a6a7b5a2b574a5a475))).map Grid.toRows)
private def box11394_11_gram9_run0 : Option (Grid 12) := box11394_11_gram9_run0Rows.map Grid.ofRows
private theorem box11394_11_gram9_run0_eq : (box11394_11_gram7_right.bind (run row11394Orientation.signs 18 0xba62a2b9b2a992a7a2b6b29697b5925495ba92ba42a7a2b692b6b2a6a7b5a2b574a5a475)) = box11394_11_gram9_run0 := by decide +kernel

private theorem box11394_11_gram9_run : box11394_11_gram7_right.bind (run row11394Orientation.signs 18 0xba62a2b9b2a992a7a2b6b29697b5925495ba92ba42a7a2b692b6b2a6a7b5a2b574a5a475) = box11394_11_gram9_run0 :=
  box11394_11_gram9_run0_eq

def box11394_11_gram9 : Tree 12 := .close 18 0xba62a2b9b2a992a7a2b6b29697b5925495ba92ba42a7a2b692b6b2a6a7b5a2b574a5a475
private theorem box11394_11_gram9_checked : box11394_11_gram9.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box11394_11_gram9_run (by decide +kernel)

def box11394_11_gram7 : Tree 12 := .split 1 0x74b5 5 10 (40753874595212) box11394_11_gram8 box11394_11_gram9
private theorem box11394_11_gram7_checked : box11394_11_gram7.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box11394_11_gram7_run box11394_11_gram7_left_eq box11394_11_gram7_right_eq box11394_11_gram8_checked box11394_11_gram9_checked

def box11394_11_gram5 : Tree 12 := .split 0 0x0 5 11 (-116506017168465) box11394_11_gram6 box11394_11_gram7
private theorem box11394_11_gram5_checked : box11394_11_gram5.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box11394_11_gram5_run box11394_11_gram5_left_eq box11394_11_gram5_right_eq box11394_11_gram6_checked box11394_11_gram7_checked

private def box11394_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram4_right.bind (run row11394Orientation.signs 32 0xa074a043a4327432a032703232414031213043203210a4b9b4a921b8a2b6b2a674b582a542a5a254b1548143b1724031432042baa4b9b4a951a7a2b6b2a6a2b5b4a5b1a5a475))).map Grid.toRows)
private def box11394_11_gram10_run0 : Option (Grid 12) := box11394_11_gram10_run0Rows.map Grid.ofRows
private theorem box11394_11_gram10_run0_eq : (box11394_11_gram4_right.bind (run row11394Orientation.signs 32 0xa074a043a4327432a032703232414031213043203210a4b9b4a921b8a2b6b2a674b582a542a5a254b1548143b1724031432042baa4b9b4a951a7a2b6b2a6a2b5b4a5b1a5a475)) = box11394_11_gram10_run0 := by decide +kernel

private def box11394_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram10_run0.bind (run row11394Orientation.signs 3 0xa074a043a432))).map Grid.toRows)
private def box11394_11_gram10_run32 : Option (Grid 12) := box11394_11_gram10_run32Rows.map Grid.ofRows
private theorem box11394_11_gram10_run32_eq : (box11394_11_gram10_run0.bind (run row11394Orientation.signs 3 0xa074a043a432)) = box11394_11_gram10_run32 := by decide +kernel

private theorem box11394_11_gram10_run : box11394_11_gram4_right.bind (run row11394Orientation.signs 35 0xa074a043a4327432a032703232414031213043203210a4b9b4a921b8a2b6b2a674b582a542a5a254b1548143b1724031432042baa4b9b4a951a7a2b6b2a6a2b5b4a5b1a5a475) = box11394_11_gram10_run32 :=
  run_from_eq row11394Orientation.signs 32 3 0xa074a043a4327432a032703232414031213043203210a4b9b4a921b8a2b6b2a674b582a542a5a254b1548143b1724031432042baa4b9b4a951a7a2b6b2a6a2b5b4a5b1a5a475 box11394_11_gram10_run0_eq (box11394_11_gram10_run32_eq)

def box11394_11_gram10 : Tree 12 := .close 35 0xa074a043a4327432a032703232414031213043203210a4b9b4a921b8a2b6b2a674b582a542a5a254b1548143b1724031432042baa4b9b4a951a7a2b6b2a6a2b5b4a5b1a5a475
private theorem box11394_11_gram10_checked : box11394_11_gram10.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box11394_11_gram10_run (by decide +kernel)

def box11394_11_gram4 : Tree 12 := .split 5 0xa1722130328574b582b5 5 10 (56011778785327) box11394_11_gram5 box11394_11_gram10
private theorem box11394_11_gram4_checked : box11394_11_gram4.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box11394_11_gram4_run box11394_11_gram4_left_eq box11394_11_gram4_right_eq box11394_11_gram5_checked box11394_11_gram10_checked

def box11394_11_gram2 : Tree 12 := .split 0 0x0 5 11 (-134708026521138) box11394_11_gram3 box11394_11_gram4
private theorem box11394_11_gram2_checked : box11394_11_gram2.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box11394_11_gram2_run box11394_11_gram2_left_eq box11394_11_gram2_right_eq box11394_11_gram3_checked box11394_11_gram4_checked

private def box11394_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram1_right.bind (run row11394Orientation.signs 3 0xa2b6b2a6a2b5))).map Grid.toRows)
private def box11394_11_gram11_run0 : Option (Grid 12) := box11394_11_gram11_run0Rows.map Grid.ofRows
private theorem box11394_11_gram11_run0_eq : (box11394_11_gram1_right.bind (run row11394Orientation.signs 3 0xa2b6b2a6a2b5)) = box11394_11_gram11_run0 := by decide +kernel

private theorem box11394_11_gram11_run : box11394_11_gram1_right.bind (run row11394Orientation.signs 3 0xa2b6b2a6a2b5) = box11394_11_gram11_run0 :=
  box11394_11_gram11_run0_eq

def box11394_11_gram11 : Tree 12 := .close 3 0xa2b6b2a6a2b5
private theorem box11394_11_gram11_checked : box11394_11_gram11.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box11394_11_gram11_run (by decide +kernel)

def box11394_11_gram1 : Tree 12 := .split 2 0x425353b8 5 10 (86527587165556) box11394_11_gram2 box11394_11_gram11
private theorem box11394_11_gram1_checked : box11394_11_gram1.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box11394_11_gram1_run box11394_11_gram1_left_eq box11394_11_gram1_right_eq box11394_11_gram2_checked box11394_11_gram11_checked

private theorem box11394_11_gram12_run : box11394_11_gram0_right.bind (run row11394Orientation.signs 0 0x0) = box11394_11_gram0_right :=
  run_from_zero row11394Orientation.signs 0 box11394_11_gram0_right

private def box11394_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram0_right 0 0 5 10 (98098477259760) false).map Grid.toRows)
private def box11394_11_gram12_left : Option (Grid 12) := box11394_11_gram12_leftRows.map Grid.ofRows
private theorem box11394_11_gram12_left_eq : splitChild? row11394Orientation.signs box11394_11_gram0_right 0 0 5 10 (98098477259760) false = box11394_11_gram12_left := by decide +kernel

private def box11394_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram0_right 0 0 5 10 (98098477259760) true).map Grid.toRows)
private def box11394_11_gram12_right : Option (Grid 12) := box11394_11_gram12_rightRows.map Grid.ofRows
private theorem box11394_11_gram12_right_eq : splitChild? row11394Orientation.signs box11394_11_gram0_right 0 0 5 10 (98098477259760) true = box11394_11_gram12_right := by decide +kernel

private theorem box11394_11_gram13_run : box11394_11_gram12_left.bind (run row11394Orientation.signs 0 0x0) = box11394_11_gram12_left :=
  run_from_zero row11394Orientation.signs 0 box11394_11_gram12_left

private def box11394_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram12_left 0 0 5 11 (-61899989110445) false).map Grid.toRows)
private def box11394_11_gram13_left : Option (Grid 12) := box11394_11_gram13_leftRows.map Grid.ofRows
private theorem box11394_11_gram13_left_eq : splitChild? row11394Orientation.signs box11394_11_gram12_left 0 0 5 11 (-61899989110445) false = box11394_11_gram13_left := by decide +kernel

private def box11394_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram12_left 0 0 5 11 (-61899989110445) true).map Grid.toRows)
private def box11394_11_gram13_right : Option (Grid 12) := box11394_11_gram13_rightRows.map Grid.ofRows
private theorem box11394_11_gram13_right_eq : splitChild? row11394Orientation.signs box11394_11_gram12_left 0 0 5 11 (-61899989110445) true = box11394_11_gram13_right := by decide +kernel

private theorem box11394_11_gram14_run : box11394_11_gram13_left.bind (run row11394Orientation.signs 0 0x0) = box11394_11_gram13_left :=
  run_from_zero row11394Orientation.signs 0 box11394_11_gram13_left

private def box11394_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram13_left 0 0 5 10 (61797223832429) false).map Grid.toRows)
private def box11394_11_gram14_left : Option (Grid 12) := box11394_11_gram14_leftRows.map Grid.ofRows
private theorem box11394_11_gram14_left_eq : splitChild? row11394Orientation.signs box11394_11_gram13_left 0 0 5 10 (61797223832429) false = box11394_11_gram14_left := by decide +kernel

private def box11394_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram13_left 0 0 5 10 (61797223832429) true).map Grid.toRows)
private def box11394_11_gram14_right : Option (Grid 12) := box11394_11_gram14_rightRows.map Grid.ofRows
private theorem box11394_11_gram14_right_eq : splitChild? row11394Orientation.signs box11394_11_gram13_left 0 0 5 10 (61797223832429) true = box11394_11_gram14_right := by decide +kernel

private def box11394_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram14_left.bind (run row11394Orientation.signs 2 0x873282a5))).map Grid.toRows)
private def box11394_11_gram15_run0 : Option (Grid 12) := box11394_11_gram15_run0Rows.map Grid.ofRows
private theorem box11394_11_gram15_run0_eq : (box11394_11_gram14_left.bind (run row11394Orientation.signs 2 0x873282a5)) = box11394_11_gram15_run0 := by decide +kernel

private theorem box11394_11_gram15_run : box11394_11_gram14_left.bind (run row11394Orientation.signs 2 0x873282a5) = box11394_11_gram15_run0 :=
  box11394_11_gram15_run0_eq

private def box11394_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram15_run0 0 0 5 11 (-80101998463118) false).map Grid.toRows)
private def box11394_11_gram15_left : Option (Grid 12) := box11394_11_gram15_leftRows.map Grid.ofRows
private theorem box11394_11_gram15_left_eq : splitChild? row11394Orientation.signs box11394_11_gram15_run0 0 0 5 11 (-80101998463118) false = box11394_11_gram15_left := by decide +kernel

private def box11394_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram15_run0 0 0 5 11 (-80101998463118) true).map Grid.toRows)
private def box11394_11_gram15_right : Option (Grid 12) := box11394_11_gram15_rightRows.map Grid.ofRows
private theorem box11394_11_gram15_right_eq : splitChild? row11394Orientation.signs box11394_11_gram15_run0 0 0 5 11 (-80101998463118) true = box11394_11_gram15_right := by decide +kernel

private theorem box11394_11_gram16_run : box11394_11_gram15_left.bind (run row11394Orientation.signs 0 0x0) = box11394_11_gram15_left :=
  run_from_zero row11394Orientation.signs 0 box11394_11_gram15_left

private def box11394_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram15_left 0 0 5 10 (43646597118763) false).map Grid.toRows)
private def box11394_11_gram16_left : Option (Grid 12) := box11394_11_gram16_leftRows.map Grid.ofRows
private theorem box11394_11_gram16_left_eq : splitChild? row11394Orientation.signs box11394_11_gram15_left 0 0 5 10 (43646597118763) false = box11394_11_gram16_left := by decide +kernel

private def box11394_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram15_left 0 0 5 10 (43646597118763) true).map Grid.toRows)
private def box11394_11_gram16_right : Option (Grid 12) := box11394_11_gram16_rightRows.map Grid.ofRows
private theorem box11394_11_gram16_right_eq : splitChild? row11394Orientation.signs box11394_11_gram15_left 0 0 5 10 (43646597118763) true = box11394_11_gram16_right := by decide +kernel

private def box11394_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram16_left.bind (run row11394Orientation.signs 25 0x908598649564905464524031432064baa4b950b842a774b564b586a572a5b495a265b08495ba65baa4b9b4a9a7b574a5a485))).map Grid.toRows)
private def box11394_11_gram17_run0 : Option (Grid 12) := box11394_11_gram17_run0Rows.map Grid.ofRows
private theorem box11394_11_gram17_run0_eq : (box11394_11_gram16_left.bind (run row11394Orientation.signs 25 0x908598649564905464524031432064baa4b950b842a774b564b586a572a5b495a265b08495ba65baa4b9b4a9a7b574a5a485)) = box11394_11_gram17_run0 := by decide +kernel

private theorem box11394_11_gram17_run : box11394_11_gram16_left.bind (run row11394Orientation.signs 25 0x908598649564905464524031432064baa4b950b842a774b564b586a572a5b495a265b08495ba65baa4b9b4a9a7b574a5a485) = box11394_11_gram17_run0 :=
  box11394_11_gram17_run0_eq

def box11394_11_gram17 : Tree 12 := .close 25 0x908598649564905464524031432064baa4b950b842a774b564b586a572a5b495a265b08495ba65baa4b9b4a9a7b574a5a485
private theorem box11394_11_gram17_checked : box11394_11_gram17.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box11394_11_gram17_run (by decide +kernel)

private def box11394_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram16_right.bind (run row11394Orientation.signs 7 0x647574b576a5b495a26595ba65ba))).map Grid.toRows)
private def box11394_11_gram18_run0 : Option (Grid 12) := box11394_11_gram18_run0Rows.map Grid.ofRows
private theorem box11394_11_gram18_run0_eq : (box11394_11_gram16_right.bind (run row11394Orientation.signs 7 0x647574b576a5b495a26595ba65ba)) = box11394_11_gram18_run0 := by decide +kernel

private theorem box11394_11_gram18_run : box11394_11_gram16_right.bind (run row11394Orientation.signs 7 0x647574b576a5b495a26595ba65ba) = box11394_11_gram18_run0 :=
  box11394_11_gram18_run0_eq

private def box11394_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram18_run0 0 0 5 11 (-89203003139455) false).map Grid.toRows)
private def box11394_11_gram18_left : Option (Grid 12) := box11394_11_gram18_leftRows.map Grid.ofRows
private theorem box11394_11_gram18_left_eq : splitChild? row11394Orientation.signs box11394_11_gram18_run0 0 0 5 11 (-89203003139455) false = box11394_11_gram18_left := by decide +kernel

private def box11394_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram18_run0 0 0 5 11 (-89203003139455) true).map Grid.toRows)
private def box11394_11_gram18_right : Option (Grid 12) := box11394_11_gram18_rightRows.map Grid.ofRows
private theorem box11394_11_gram18_right_eq : splitChild? row11394Orientation.signs box11394_11_gram18_run0 0 0 5 11 (-89203003139455) true = box11394_11_gram18_right := by decide +kernel

private def box11394_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram18_left.bind (run row11394Orientation.signs 12 0x76949764645265ba64ba42a7a7b597b576b5a4b574b5b495))).map Grid.toRows)
private def box11394_11_gram19_run0 : Option (Grid 12) := box11394_11_gram19_run0Rows.map Grid.ofRows
private theorem box11394_11_gram19_run0_eq : (box11394_11_gram18_left.bind (run row11394Orientation.signs 12 0x76949764645265ba64ba42a7a7b597b576b5a4b574b5b495)) = box11394_11_gram19_run0 := by decide +kernel

private theorem box11394_11_gram19_run : box11394_11_gram18_left.bind (run row11394Orientation.signs 12 0x76949764645265ba64ba42a7a7b597b576b5a4b574b5b495) = box11394_11_gram19_run0 :=
  box11394_11_gram19_run0_eq

def box11394_11_gram19 : Tree 12 := .close 12 0x76949764645265ba64ba42a7a7b597b576b5a4b574b5b495
private theorem box11394_11_gram19_checked : box11394_11_gram19.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box11394_11_gram19_run (by decide +kernel)

private def box11394_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram18_right.bind (run row11394Orientation.signs 12 0x76949764645265ba64ba76b942a7a7b597b5a4b574b5b495))).map Grid.toRows)
private def box11394_11_gram20_run0 : Option (Grid 12) := box11394_11_gram20_run0Rows.map Grid.ofRows
private theorem box11394_11_gram20_run0_eq : (box11394_11_gram18_right.bind (run row11394Orientation.signs 12 0x76949764645265ba64ba76b942a7a7b597b5a4b574b5b495)) = box11394_11_gram20_run0 := by decide +kernel

private theorem box11394_11_gram20_run : box11394_11_gram18_right.bind (run row11394Orientation.signs 12 0x76949764645265ba64ba76b942a7a7b597b5a4b574b5b495) = box11394_11_gram20_run0 :=
  box11394_11_gram20_run0_eq

def box11394_11_gram20 : Tree 12 := .close 12 0x76949764645265ba64ba76b942a7a7b597b5a4b574b5b495
private theorem box11394_11_gram20_checked : box11394_11_gram20.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box11394_11_gram20_run (by decide +kernel)

def box11394_11_gram18 : Tree 12 := .split 7 0x647574b576a5b495a26595ba65ba 5 11 (-89203003139455) box11394_11_gram19 box11394_11_gram20
private theorem box11394_11_gram18_checked : box11394_11_gram18.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box11394_11_gram18_run box11394_11_gram18_left_eq box11394_11_gram18_right_eq box11394_11_gram19_checked box11394_11_gram20_checked

def box11394_11_gram16 : Tree 12 := .split 0 0x0 5 10 (43646597118763) box11394_11_gram17 box11394_11_gram18
private theorem box11394_11_gram16_checked : box11394_11_gram16.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box11394_11_gram16_run box11394_11_gram16_left_eq box11394_11_gram16_right_eq box11394_11_gram17_checked box11394_11_gram18_checked

private def box11394_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram15_right.bind (run row11394Orientation.signs 6 0x50626072708195ba65ba87b5))).map Grid.toRows)
private def box11394_11_gram21_run0 : Option (Grid 12) := box11394_11_gram21_run0Rows.map Grid.ofRows
private theorem box11394_11_gram21_run0_eq : (box11394_11_gram15_right.bind (run row11394Orientation.signs 6 0x50626072708195ba65ba87b5)) = box11394_11_gram21_run0 := by decide +kernel

private theorem box11394_11_gram21_run : box11394_11_gram15_right.bind (run row11394Orientation.signs 6 0x50626072708195ba65ba87b5) = box11394_11_gram21_run0 :=
  box11394_11_gram21_run0_eq

private def box11394_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram21_run0 0 0 5 10 (43646597118763) false).map Grid.toRows)
private def box11394_11_gram21_left : Option (Grid 12) := box11394_11_gram21_leftRows.map Grid.ofRows
private theorem box11394_11_gram21_left_eq : splitChild? row11394Orientation.signs box11394_11_gram21_run0 0 0 5 10 (43646597118763) false = box11394_11_gram21_left := by decide +kernel

private def box11394_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram21_run0 0 0 5 10 (43646597118763) true).map Grid.toRows)
private def box11394_11_gram21_right : Option (Grid 12) := box11394_11_gram21_rightRows.map Grid.ofRows
private theorem box11394_11_gram21_right_eq : splitChild? row11394Orientation.signs box11394_11_gram21_run0 0 0 5 10 (43646597118763) true = box11394_11_gram21_right := by decide +kernel

private def box11394_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram21_left.bind (run row11394Orientation.signs 32 0x936493826382937263729862865264529280432064ba32a8b49842a798a68296928697b5a4b574b564b586a572a5b495a26592549054827342535062327098ba95ba65baa4b953a8b49898a6b8a598a587a586a582a570a5a085))).map Grid.toRows)
private def box11394_11_gram22_run0 : Option (Grid 12) := box11394_11_gram22_run0Rows.map Grid.ofRows
private theorem box11394_11_gram22_run0_eq : (box11394_11_gram21_left.bind (run row11394Orientation.signs 32 0x936493826382937263729862865264529280432064ba32a8b49842a798a68296928697b5a4b574b564b586a572a5b495a26592549054827342535062327098ba95ba65baa4b953a8b49898a6b8a598a587a586a582a570a5a085)) = box11394_11_gram22_run0 := by decide +kernel

private def box11394_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram22_run0.bind (run row11394Orientation.signs 13 0x936493826382937263729862865264529280432064ba32a8b498))).map Grid.toRows)
private def box11394_11_gram22_run32 : Option (Grid 12) := box11394_11_gram22_run32Rows.map Grid.ofRows
private theorem box11394_11_gram22_run32_eq : (box11394_11_gram22_run0.bind (run row11394Orientation.signs 13 0x936493826382937263729862865264529280432064ba32a8b498)) = box11394_11_gram22_run32 := by decide +kernel

private theorem box11394_11_gram22_run : box11394_11_gram21_left.bind (run row11394Orientation.signs 45 0x936493826382937263729862865264529280432064ba32a8b49842a798a68296928697b5a4b574b564b586a572a5b495a26592549054827342535062327098ba95ba65baa4b953a8b49898a6b8a598a587a586a582a570a5a085) = box11394_11_gram22_run32 :=
  run_from_eq row11394Orientation.signs 32 13 0x936493826382937263729862865264529280432064ba32a8b49842a798a68296928697b5a4b574b564b586a572a5b495a26592549054827342535062327098ba95ba65baa4b953a8b49898a6b8a598a587a586a582a570a5a085 box11394_11_gram22_run0_eq (box11394_11_gram22_run32_eq)

def box11394_11_gram22 : Tree 12 := .close 45 0x936493826382937263729862865264529280432064ba32a8b49842a798a68296928697b5a4b574b564b586a572a5b495a26592549054827342535062327098ba95ba65baa4b953a8b49898a6b8a598a587a586a582a570a5a085
private theorem box11394_11_gram22_checked : box11394_11_gram22.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box11394_11_gram22_run (by decide +kernel)

private def box11394_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram21_right.bind (run row11394Orientation.signs 28 0xb2a992a8b296a2968296928698a586a5b2a582a5a265659498649254645264baa4b942a7a4b574b564b586a592a5b495a26595ba65baa7b5))).map Grid.toRows)
private def box11394_11_gram23_run0 : Option (Grid 12) := box11394_11_gram23_run0Rows.map Grid.ofRows
private theorem box11394_11_gram23_run0_eq : (box11394_11_gram21_right.bind (run row11394Orientation.signs 28 0xb2a992a8b296a2968296928698a586a5b2a582a5a265659498649254645264baa4b942a7a4b574b564b586a592a5b495a26595ba65baa7b5)) = box11394_11_gram23_run0 := by decide +kernel

private theorem box11394_11_gram23_run : box11394_11_gram21_right.bind (run row11394Orientation.signs 28 0xb2a992a8b296a2968296928698a586a5b2a582a5a265659498649254645264baa4b942a7a4b574b564b586a592a5b495a26595ba65baa7b5) = box11394_11_gram23_run0 :=
  box11394_11_gram23_run0_eq

def box11394_11_gram23 : Tree 12 := .close 28 0xb2a992a8b296a2968296928698a586a5b2a582a5a265659498649254645264baa4b942a7a4b574b564b586a592a5b495a26595ba65baa7b5
private theorem box11394_11_gram23_checked : box11394_11_gram23.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box11394_11_gram23_run (by decide +kernel)

def box11394_11_gram21 : Tree 12 := .split 6 0x50626072708195ba65ba87b5 5 10 (43646597118763) box11394_11_gram22 box11394_11_gram23
private theorem box11394_11_gram21_checked : box11394_11_gram21.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box11394_11_gram21_run box11394_11_gram21_left_eq box11394_11_gram21_right_eq box11394_11_gram22_checked box11394_11_gram23_checked

def box11394_11_gram15 : Tree 12 := .split 2 0x873282a5 5 11 (-80101998463118) box11394_11_gram16 box11394_11_gram21
private theorem box11394_11_gram15_checked : box11394_11_gram15.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box11394_11_gram15_run box11394_11_gram15_left_eq box11394_11_gram15_right_eq box11394_11_gram16_checked box11394_11_gram21_checked

private theorem box11394_11_gram24_run : box11394_11_gram14_right.bind (run row11394Orientation.signs 0 0x0) = box11394_11_gram14_right :=
  run_from_zero row11394Orientation.signs 0 box11394_11_gram14_right

private def box11394_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram14_right 0 0 5 11 (-80101998463118) false).map Grid.toRows)
private def box11394_11_gram24_left : Option (Grid 12) := box11394_11_gram24_leftRows.map Grid.ofRows
private theorem box11394_11_gram24_left_eq : splitChild? row11394Orientation.signs box11394_11_gram14_right 0 0 5 11 (-80101998463118) false = box11394_11_gram24_left := by decide +kernel

private def box11394_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram14_right 0 0 5 11 (-80101998463118) true).map Grid.toRows)
private def box11394_11_gram24_right : Option (Grid 12) := box11394_11_gram24_rightRows.map Grid.ofRows
private theorem box11394_11_gram24_right_eq : splitChild? row11394Orientation.signs box11394_11_gram14_right 0 0 5 11 (-80101998463118) true = box11394_11_gram24_right := by decide +kernel

private def box11394_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram24_left.bind (run row11394Orientation.signs 32 0x42a751a774b53241403121304320b4a942a7a475324140312130432042a774b5a4753241403121304320b4a942a7a2b6b2a674b5a4753241403121304320b4a942a774b5a4753241403121304320b4a942a7a2b6b2a674b5a4753241403121304320b4a964a942a7a2b6b2a674b53270a4b9b4a9a2b6b2a6a475a372a1727081a2b6b2a687b574b5a2b582b5b4a5))).map Grid.toRows)
private def box11394_11_gram25_run0 : Option (Grid 12) := box11394_11_gram25_run0Rows.map Grid.ofRows
private theorem box11394_11_gram25_run0_eq : (box11394_11_gram24_left.bind (run row11394Orientation.signs 32 0x42a751a774b53241403121304320b4a942a7a475324140312130432042a774b5a4753241403121304320b4a942a7a2b6b2a674b5a4753241403121304320b4a942a774b5a4753241403121304320b4a942a7a2b6b2a674b5a4753241403121304320b4a964a942a7a2b6b2a674b53270a4b9b4a9a2b6b2a6a475a372a1727081a2b6b2a687b574b5a2b582b5b4a5)) = box11394_11_gram25_run0 := by decide +kernel

private def box11394_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram25_run0.bind (run row11394Orientation.signs 32 0x42a751a774b53241403121304320b4a942a7a475324140312130432042a774b5a4753241403121304320b4a942a7a2b6b2a674b5a4753241403121304320b4a942a774b5a4753241403121304320))).map Grid.toRows)
private def box11394_11_gram25_run32 : Option (Grid 12) := box11394_11_gram25_run32Rows.map Grid.ofRows
private theorem box11394_11_gram25_run32_eq : (box11394_11_gram25_run0.bind (run row11394Orientation.signs 32 0x42a751a774b53241403121304320b4a942a7a475324140312130432042a774b5a4753241403121304320b4a942a7a2b6b2a674b5a4753241403121304320b4a942a774b5a4753241403121304320)) = box11394_11_gram25_run32 := by decide +kernel

private def box11394_11_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram25_run32.bind (run row11394Orientation.signs 7 0x42a751a774b53241403121304320))).map Grid.toRows)
private def box11394_11_gram25_run64 : Option (Grid 12) := box11394_11_gram25_run64Rows.map Grid.ofRows
private theorem box11394_11_gram25_run64_eq : (box11394_11_gram25_run32.bind (run row11394Orientation.signs 7 0x42a751a774b53241403121304320)) = box11394_11_gram25_run64 := by decide +kernel

private theorem box11394_11_gram25_run : box11394_11_gram24_left.bind (run row11394Orientation.signs 71 0x42a751a774b53241403121304320b4a942a7a475324140312130432042a774b5a4753241403121304320b4a942a7a2b6b2a674b5a4753241403121304320b4a942a774b5a4753241403121304320b4a942a7a2b6b2a674b5a4753241403121304320b4a964a942a7a2b6b2a674b53270a4b9b4a9a2b6b2a6a475a372a1727081a2b6b2a687b574b5a2b582b5b4a5) = box11394_11_gram25_run64 :=
  run_from_eq row11394Orientation.signs 32 39 0x42a751a774b53241403121304320b4a942a7a475324140312130432042a774b5a4753241403121304320b4a942a7a2b6b2a674b5a4753241403121304320b4a942a774b5a4753241403121304320b4a942a7a2b6b2a674b5a4753241403121304320b4a964a942a7a2b6b2a674b53270a4b9b4a9a2b6b2a6a475a372a1727081a2b6b2a687b574b5a2b582b5b4a5 box11394_11_gram25_run0_eq (run_from_eq row11394Orientation.signs 32 7 0x42a751a774b53241403121304320b4a942a7a475324140312130432042a774b5a4753241403121304320b4a942a7a2b6b2a674b5a4753241403121304320b4a942a774b5a4753241403121304320 box11394_11_gram25_run32_eq (box11394_11_gram25_run64_eq))

private def box11394_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram25_run64 0 0 5 10 (79947850546094) false).map Grid.toRows)
private def box11394_11_gram25_left : Option (Grid 12) := box11394_11_gram25_leftRows.map Grid.ofRows
private theorem box11394_11_gram25_left_eq : splitChild? row11394Orientation.signs box11394_11_gram25_run64 0 0 5 10 (79947850546094) false = box11394_11_gram25_left := by decide +kernel

private def box11394_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram25_run64 0 0 5 10 (79947850546094) true).map Grid.toRows)
private def box11394_11_gram25_right : Option (Grid 12) := box11394_11_gram25_rightRows.map Grid.ofRows
private theorem box11394_11_gram25_right_eq : splitChild? row11394Orientation.signs box11394_11_gram25_run64 0 0 5 10 (79947850546094) true = box11394_11_gram25_right := by decide +kernel

private def box11394_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram25_left.bind (run row11394Orientation.signs 13 0x659495646452421095ba65ba64baa4b942a7a7b5b4a574a52130))).map Grid.toRows)
private def box11394_11_gram26_run0 : Option (Grid 12) := box11394_11_gram26_run0Rows.map Grid.ofRows
private theorem box11394_11_gram26_run0_eq : (box11394_11_gram25_left.bind (run row11394Orientation.signs 13 0x659495646452421095ba65ba64baa4b942a7a7b5b4a574a52130)) = box11394_11_gram26_run0 := by decide +kernel

private theorem box11394_11_gram26_run : box11394_11_gram25_left.bind (run row11394Orientation.signs 13 0x659495646452421095ba65ba64baa4b942a7a7b5b4a574a52130) = box11394_11_gram26_run0 :=
  box11394_11_gram26_run0_eq

def box11394_11_gram26 : Tree 12 := .close 13 0x659495646452421095ba65ba64baa4b942a7a7b5b4a574a52130
private theorem box11394_11_gram26_checked : box11394_11_gram26.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box11394_11_gram26_run (by decide +kernel)

private def box11394_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram25_right.bind (run row11394Orientation.signs 28 0xa742a4327432728132418721213043204210321042baa4b9b4a921b8a2b6b2a6a2b587a5b4a582a5b1a5a475b1548143a172403121304320))).map Grid.toRows)
private def box11394_11_gram27_run0 : Option (Grid 12) := box11394_11_gram27_run0Rows.map Grid.ofRows
private theorem box11394_11_gram27_run0_eq : (box11394_11_gram25_right.bind (run row11394Orientation.signs 28 0xa742a4327432728132418721213043204210321042baa4b9b4a921b8a2b6b2a6a2b587a5b4a582a5b1a5a475b1548143a172403121304320)) = box11394_11_gram27_run0 := by decide +kernel

private theorem box11394_11_gram27_run : box11394_11_gram25_right.bind (run row11394Orientation.signs 28 0xa742a4327432728132418721213043204210321042baa4b9b4a921b8a2b6b2a6a2b587a5b4a582a5b1a5a475b1548143a172403121304320) = box11394_11_gram27_run0 :=
  box11394_11_gram27_run0_eq

def box11394_11_gram27 : Tree 12 := .close 28 0xa742a4327432728132418721213043204210321042baa4b9b4a921b8a2b6b2a6a2b587a5b4a582a5b1a5a475b1548143a172403121304320
private theorem box11394_11_gram27_checked : box11394_11_gram27.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box11394_11_gram27_run (by decide +kernel)

def box11394_11_gram25 : Tree 12 := .split 71 0x42a751a774b53241403121304320b4a942a7a475324140312130432042a774b5a4753241403121304320b4a942a7a2b6b2a674b5a4753241403121304320b4a942a774b5a4753241403121304320b4a942a7a2b6b2a674b5a4753241403121304320b4a964a942a7a2b6b2a674b53270a4b9b4a9a2b6b2a6a475a372a1727081a2b6b2a687b574b5a2b582b5b4a5 5 10 (79947850546094) box11394_11_gram26 box11394_11_gram27
private theorem box11394_11_gram25_checked : box11394_11_gram25.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box11394_11_gram25_run box11394_11_gram25_left_eq box11394_11_gram25_right_eq box11394_11_gram26_checked box11394_11_gram27_checked

private def box11394_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram24_right.bind (run row11394Orientation.signs 5 0x74b5b4a9a47574b582b5))).map Grid.toRows)
private def box11394_11_gram28_run0 : Option (Grid 12) := box11394_11_gram28_run0Rows.map Grid.ofRows
private theorem box11394_11_gram28_run0_eq : (box11394_11_gram24_right.bind (run row11394Orientation.signs 5 0x74b5b4a9a47574b582b5)) = box11394_11_gram28_run0 := by decide +kernel

private theorem box11394_11_gram28_run : box11394_11_gram24_right.bind (run row11394Orientation.signs 5 0x74b5b4a9a47574b582b5) = box11394_11_gram28_run0 :=
  box11394_11_gram28_run0_eq

private def box11394_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram28_run0 0 0 5 10 (79947850546094) false).map Grid.toRows)
private def box11394_11_gram28_left : Option (Grid 12) := box11394_11_gram28_leftRows.map Grid.ofRows
private theorem box11394_11_gram28_left_eq : splitChild? row11394Orientation.signs box11394_11_gram28_run0 0 0 5 10 (79947850546094) false = box11394_11_gram28_left := by decide +kernel

private def box11394_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram28_run0 0 0 5 10 (79947850546094) true).map Grid.toRows)
private def box11394_11_gram28_right : Option (Grid 12) := box11394_11_gram28_rightRows.map Grid.ofRows
private theorem box11394_11_gram28_right_eq : splitChild? row11394Orientation.signs box11394_11_gram28_run0 0 0 5 10 (79947850546094) true = box11394_11_gram28_right := by decide +kernel

private def box11394_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram28_left.bind (run row11394Orientation.signs 23 0xb2a992a7b296a296928697b598a59254956292baa296925442b8b285928598b586a582a5b495a26595ba65bab8a5))).map Grid.toRows)
private def box11394_11_gram29_run0 : Option (Grid 12) := box11394_11_gram29_run0Rows.map Grid.ofRows
private theorem box11394_11_gram29_run0_eq : (box11394_11_gram28_left.bind (run row11394Orientation.signs 23 0xb2a992a7b296a296928697b598a59254956292baa296925442b8b285928598b586a582a5b495a26595ba65bab8a5)) = box11394_11_gram29_run0 := by decide +kernel

private theorem box11394_11_gram29_run : box11394_11_gram28_left.bind (run row11394Orientation.signs 23 0xb2a992a7b296a296928697b598a59254956292baa296925442b8b285928598b586a582a5b495a26595ba65bab8a5) = box11394_11_gram29_run0 :=
  box11394_11_gram29_run0_eq

def box11394_11_gram29 : Tree 12 := .close 23 0xb2a992a7b296a296928697b598a59254956292baa296925442b8b285928598b586a582a5b495a26595ba65bab8a5
private theorem box11394_11_gram29_checked : box11394_11_gram29.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box11394_11_gram29_run (by decide +kernel)

private def box11394_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram28_right.bind (run row11394Orientation.signs 28 0x92a792a6a296928698b597b586a592a582a5a265659495649254645295ba65ba64baa4b9b4a964a942b8b2a6a7b5a2b5b8a5b4a582a5a475))).map Grid.toRows)
private def box11394_11_gram30_run0 : Option (Grid 12) := box11394_11_gram30_run0Rows.map Grid.ofRows
private theorem box11394_11_gram30_run0_eq : (box11394_11_gram28_right.bind (run row11394Orientation.signs 28 0x92a792a6a296928698b597b586a592a582a5a265659495649254645295ba65ba64baa4b9b4a964a942b8b2a6a7b5a2b5b8a5b4a582a5a475)) = box11394_11_gram30_run0 := by decide +kernel

private theorem box11394_11_gram30_run : box11394_11_gram28_right.bind (run row11394Orientation.signs 28 0x92a792a6a296928698b597b586a592a582a5a265659495649254645295ba65ba64baa4b9b4a964a942b8b2a6a7b5a2b5b8a5b4a582a5a475) = box11394_11_gram30_run0 :=
  box11394_11_gram30_run0_eq

def box11394_11_gram30 : Tree 12 := .close 28 0x92a792a6a296928698b597b586a592a582a5a265659495649254645295ba65ba64baa4b9b4a964a942b8b2a6a7b5a2b5b8a5b4a582a5a475
private theorem box11394_11_gram30_checked : box11394_11_gram30.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box11394_11_gram30_run (by decide +kernel)

def box11394_11_gram28 : Tree 12 := .split 5 0x74b5b4a9a47574b582b5 5 10 (79947850546094) box11394_11_gram29 box11394_11_gram30
private theorem box11394_11_gram28_checked : box11394_11_gram28.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box11394_11_gram28_run box11394_11_gram28_left_eq box11394_11_gram28_right_eq box11394_11_gram29_checked box11394_11_gram30_checked

def box11394_11_gram24 : Tree 12 := .split 0 0x0 5 11 (-80101998463118) box11394_11_gram25 box11394_11_gram28
private theorem box11394_11_gram24_checked : box11394_11_gram24.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box11394_11_gram24_run box11394_11_gram24_left_eq box11394_11_gram24_right_eq box11394_11_gram25_checked box11394_11_gram28_checked

def box11394_11_gram14 : Tree 12 := .split 0 0x0 5 10 (61797223832429) box11394_11_gram15 box11394_11_gram24
private theorem box11394_11_gram14_checked : box11394_11_gram14.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box11394_11_gram14_run box11394_11_gram14_left_eq box11394_11_gram14_right_eq box11394_11_gram15_checked box11394_11_gram24_checked

private theorem box11394_11_gram31_run : box11394_11_gram13_right.bind (run row11394Orientation.signs 0 0x0) = box11394_11_gram13_right :=
  run_from_zero row11394Orientation.signs 0 box11394_11_gram13_right

private def box11394_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram13_right 0 0 5 10 (61797223832429) false).map Grid.toRows)
private def box11394_11_gram31_left : Option (Grid 12) := box11394_11_gram31_leftRows.map Grid.ofRows
private theorem box11394_11_gram31_left_eq : splitChild? row11394Orientation.signs box11394_11_gram13_right 0 0 5 10 (61797223832429) false = box11394_11_gram31_left := by decide +kernel

private def box11394_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram13_right 0 0 5 10 (61797223832429) true).map Grid.toRows)
private def box11394_11_gram31_right : Option (Grid 12) := box11394_11_gram31_rightRows.map Grid.ofRows
private theorem box11394_11_gram31_right_eq : splitChild? row11394Orientation.signs box11394_11_gram13_right 0 0 5 10 (61797223832429) true = box11394_11_gram31_right := by decide +kernel

private def box11394_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram31_left.bind (run row11394Orientation.signs 6 0xb27676b997b576a595ba65ba))).map Grid.toRows)
private def box11394_11_gram32_run0 : Option (Grid 12) := box11394_11_gram32_run0Rows.map Grid.ofRows
private theorem box11394_11_gram32_run0_eq : (box11394_11_gram31_left.bind (run row11394Orientation.signs 6 0xb27676b997b576a595ba65ba)) = box11394_11_gram32_run0 := by decide +kernel

private theorem box11394_11_gram32_run : box11394_11_gram31_left.bind (run row11394Orientation.signs 6 0xb27676b997b576a595ba65ba) = box11394_11_gram32_run0 :=
  box11394_11_gram32_run0_eq

private def box11394_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram32_run0 0 0 5 11 (-43697979757772) false).map Grid.toRows)
private def box11394_11_gram32_left : Option (Grid 12) := box11394_11_gram32_leftRows.map Grid.ofRows
private theorem box11394_11_gram32_left_eq : splitChild? row11394Orientation.signs box11394_11_gram32_run0 0 0 5 11 (-43697979757772) false = box11394_11_gram32_left := by decide +kernel

private def box11394_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram32_run0 0 0 5 11 (-43697979757772) true).map Grid.toRows)
private def box11394_11_gram32_right : Option (Grid 12) := box11394_11_gram32_rightRows.map Grid.ofRows
private theorem box11394_11_gram32_right_eq : splitChild? row11394Orientation.signs box11394_11_gram32_run0 0 0 5 11 (-43697979757772) true = box11394_11_gram32_right := by decide +kernel

private def box11394_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram32_left.bind (run row11394Orientation.signs 13 0xa27676b997b59054958090549580905450626072708195ba87b5))).map Grid.toRows)
private def box11394_11_gram33_run0 : Option (Grid 12) := box11394_11_gram33_run0Rows.map Grid.ofRows
private theorem box11394_11_gram33_run0_eq : (box11394_11_gram32_left.bind (run row11394Orientation.signs 13 0xa27676b997b59054958090549580905450626072708195ba87b5)) = box11394_11_gram33_run0 := by decide +kernel

private theorem box11394_11_gram33_run : box11394_11_gram32_left.bind (run row11394Orientation.signs 13 0xa27676b997b59054958090549580905450626072708195ba87b5) = box11394_11_gram33_run0 :=
  box11394_11_gram33_run0_eq

private def box11394_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram33_run0 0 0 5 10 (43646597118763) false).map Grid.toRows)
private def box11394_11_gram33_left : Option (Grid 12) := box11394_11_gram33_leftRows.map Grid.ofRows
private theorem box11394_11_gram33_left_eq : splitChild? row11394Orientation.signs box11394_11_gram33_run0 0 0 5 10 (43646597118763) false = box11394_11_gram33_left := by decide +kernel

private def box11394_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram33_run0 0 0 5 10 (43646597118763) true).map Grid.toRows)
private def box11394_11_gram33_right : Option (Grid 12) := box11394_11_gram33_rightRows.map Grid.ofRows
private theorem box11394_11_gram33_right_eq : splitChild? row11394Orientation.signs box11394_11_gram33_run0 0 0 5 10 (43646597118763) true = box11394_11_gram33_right := by decide +kernel

private def box11394_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram33_left.bind (run row11394Orientation.signs 17 0x9864645298ba86ba65ba64baa4b942b8b49898a6a4b564b5b8a586a582a5b4959850))).map Grid.toRows)
private def box11394_11_gram34_run0 : Option (Grid 12) := box11394_11_gram34_run0Rows.map Grid.ofRows
private theorem box11394_11_gram34_run0_eq : (box11394_11_gram33_left.bind (run row11394Orientation.signs 17 0x9864645298ba86ba65ba64baa4b942b8b49898a6a4b564b5b8a586a582a5b4959850)) = box11394_11_gram34_run0 := by decide +kernel

private theorem box11394_11_gram34_run : box11394_11_gram33_left.bind (run row11394Orientation.signs 17 0x9864645298ba86ba65ba64baa4b942b8b49898a6a4b564b5b8a586a582a5b4959850) = box11394_11_gram34_run0 :=
  box11394_11_gram34_run0_eq

def box11394_11_gram34 : Tree 12 := .close 17 0x9864645298ba86ba65ba64baa4b942b8b49898a6a4b564b5b8a586a582a5b4959850
private theorem box11394_11_gram34_checked : box11394_11_gram34.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box11394_11_gram34_run (by decide +kernel)

private def box11394_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram33_right.bind (run row11394Orientation.signs 28 0x7065769497647692645264ba92baa4b942a7a296928674b586a582a5b495a265925495ba65baa4b942b8b27664b592a582a5b49595809850))).map Grid.toRows)
private def box11394_11_gram35_run0 : Option (Grid 12) := box11394_11_gram35_run0Rows.map Grid.ofRows
private theorem box11394_11_gram35_run0_eq : (box11394_11_gram33_right.bind (run row11394Orientation.signs 28 0x7065769497647692645264ba92baa4b942a7a296928674b586a582a5b495a265925495ba65baa4b942b8b27664b592a582a5b49595809850)) = box11394_11_gram35_run0 := by decide +kernel

private theorem box11394_11_gram35_run : box11394_11_gram33_right.bind (run row11394Orientation.signs 28 0x7065769497647692645264ba92baa4b942a7a296928674b586a582a5b495a265925495ba65baa4b942b8b27664b592a582a5b49595809850) = box11394_11_gram35_run0 :=
  box11394_11_gram35_run0_eq

def box11394_11_gram35 : Tree 12 := .close 28 0x7065769497647692645264ba92baa4b942a7a296928674b586a582a5b495a265925495ba65baa4b942b8b27664b592a582a5b49595809850
private theorem box11394_11_gram35_checked : box11394_11_gram35.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box11394_11_gram35_run (by decide +kernel)

def box11394_11_gram33 : Tree 12 := .split 13 0xa27676b997b59054958090549580905450626072708195ba87b5 5 10 (43646597118763) box11394_11_gram34 box11394_11_gram35
private theorem box11394_11_gram33_checked : box11394_11_gram33.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram32_left = true :=
  Tree.checkToFrom_split_eq box11394_11_gram33_run box11394_11_gram33_left_eq box11394_11_gram33_right_eq box11394_11_gram34_checked box11394_11_gram35_checked

private def box11394_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram32_right.bind (run row11394Orientation.signs 24 0x7692976292ba76b9b2a6a29672969286a27698b597b586a582a592859254425376ba95ba65baa5b795b753b7a7b582b5))).map Grid.toRows)
private def box11394_11_gram36_run0 : Option (Grid 12) := box11394_11_gram36_run0Rows.map Grid.ofRows
private theorem box11394_11_gram36_run0_eq : (box11394_11_gram32_right.bind (run row11394Orientation.signs 24 0x7692976292ba76b9b2a6a29672969286a27698b597b586a582a592859254425376ba95ba65baa5b795b753b7a7b582b5)) = box11394_11_gram36_run0 := by decide +kernel

private theorem box11394_11_gram36_run : box11394_11_gram32_right.bind (run row11394Orientation.signs 24 0x7692976292ba76b9b2a6a29672969286a27698b597b586a582a592859254425376ba95ba65baa5b795b753b7a7b582b5) = box11394_11_gram36_run0 :=
  box11394_11_gram36_run0_eq

def box11394_11_gram36 : Tree 12 := .close 24 0x7692976292ba76b9b2a6a29672969286a27698b597b586a582a592859254425376ba95ba65baa5b795b753b7a7b582b5
private theorem box11394_11_gram36_checked : box11394_11_gram36.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box11394_11_gram36_run (by decide +kernel)

def box11394_11_gram32 : Tree 12 := .split 6 0xb27676b997b576a595ba65ba 5 11 (-43697979757772) box11394_11_gram33 box11394_11_gram36
private theorem box11394_11_gram32_checked : box11394_11_gram32.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box11394_11_gram32_run box11394_11_gram32_left_eq box11394_11_gram32_right_eq box11394_11_gram33_checked box11394_11_gram36_checked

private def box11394_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram31_right.bind (run row11394Orientation.signs 2 0x425353a7))).map Grid.toRows)
private def box11394_11_gram37_run0 : Option (Grid 12) := box11394_11_gram37_run0Rows.map Grid.ofRows
private theorem box11394_11_gram37_run0_eq : (box11394_11_gram31_right.bind (run row11394Orientation.signs 2 0x425353a7)) = box11394_11_gram37_run0 := by decide +kernel

private theorem box11394_11_gram37_run : box11394_11_gram31_right.bind (run row11394Orientation.signs 2 0x425353a7) = box11394_11_gram37_run0 :=
  box11394_11_gram37_run0_eq

private def box11394_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram37_run0 0 0 5 11 (-43697979757772) false).map Grid.toRows)
private def box11394_11_gram37_left : Option (Grid 12) := box11394_11_gram37_leftRows.map Grid.ofRows
private theorem box11394_11_gram37_left_eq : splitChild? row11394Orientation.signs box11394_11_gram37_run0 0 0 5 11 (-43697979757772) false = box11394_11_gram37_left := by decide +kernel

private def box11394_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram37_run0 0 0 5 11 (-43697979757772) true).map Grid.toRows)
private def box11394_11_gram37_right : Option (Grid 12) := box11394_11_gram37_rightRows.map Grid.ofRows
private theorem box11394_11_gram37_right_eq : splitChild? row11394Orientation.signs box11394_11_gram37_run0 0 0 5 11 (-43697979757772) true = box11394_11_gram37_right := by decide +kernel

private def box11394_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram37_left.bind (run row11394Orientation.signs 4 0x87502130708187b5))).map Grid.toRows)
private def box11394_11_gram38_run0 : Option (Grid 12) := box11394_11_gram38_run0Rows.map Grid.ofRows
private theorem box11394_11_gram38_run0_eq : (box11394_11_gram37_left.bind (run row11394Orientation.signs 4 0x87502130708187b5)) = box11394_11_gram38_run0 := by decide +kernel

private theorem box11394_11_gram38_run : box11394_11_gram37_left.bind (run row11394Orientation.signs 4 0x87502130708187b5) = box11394_11_gram38_run0 :=
  box11394_11_gram38_run0_eq

private def box11394_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram38_run0 0 0 5 10 (79947850546094) false).map Grid.toRows)
private def box11394_11_gram38_left : Option (Grid 12) := box11394_11_gram38_leftRows.map Grid.ofRows
private theorem box11394_11_gram38_left_eq : splitChild? row11394Orientation.signs box11394_11_gram38_run0 0 0 5 10 (79947850546094) false = box11394_11_gram38_left := by decide +kernel

private def box11394_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram38_run0 0 0 5 10 (79947850546094) true).map Grid.toRows)
private def box11394_11_gram38_right : Option (Grid 12) := box11394_11_gram38_rightRows.map Grid.ofRows
private theorem box11394_11_gram38_right_eq : splitChild? row11394Orientation.signs box11394_11_gram38_run0 0 0 5 10 (79947850546094) true = box11394_11_gram38_right := by decide +kernel

private def box11394_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram38_left.bind (run row11394Orientation.signs 26 0x706576949764765476926592645264ba92baa4b942b8b2a6a296928698b597b574b564b586a592a582a5b495a265925495ba65ba))).map Grid.toRows)
private def box11394_11_gram39_run0 : Option (Grid 12) := box11394_11_gram39_run0Rows.map Grid.ofRows
private theorem box11394_11_gram39_run0_eq : (box11394_11_gram38_left.bind (run row11394Orientation.signs 26 0x706576949764765476926592645264ba92baa4b942b8b2a6a296928698b597b574b564b586a592a582a5b495a265925495ba65ba)) = box11394_11_gram39_run0 := by decide +kernel

private theorem box11394_11_gram39_run : box11394_11_gram38_left.bind (run row11394Orientation.signs 26 0x706576949764765476926592645264ba92baa4b942b8b2a6a296928698b597b574b564b586a592a582a5b495a265925495ba65ba) = box11394_11_gram39_run0 :=
  box11394_11_gram39_run0_eq

def box11394_11_gram39 : Tree 12 := .close 26 0x706576949764765476926592645264ba92baa4b942b8b2a6a296928698b597b574b564b586a592a582a5b495a265925495ba65ba
private theorem box11394_11_gram39_checked : box11394_11_gram39.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box11394_11_gram39_run (by decide +kernel)

private def box11394_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram38_right.bind (run row11394Orientation.signs 21 0xb2a9b296a29692869285925482712130321042b82187b27698b576b586a582a5b495a26595ba65bab8a5))).map Grid.toRows)
private def box11394_11_gram40_run0 : Option (Grid 12) := box11394_11_gram40_run0Rows.map Grid.ofRows
private theorem box11394_11_gram40_run0_eq : (box11394_11_gram38_right.bind (run row11394Orientation.signs 21 0xb2a9b296a29692869285925482712130321042b82187b27698b576b586a582a5b495a26595ba65bab8a5)) = box11394_11_gram40_run0 := by decide +kernel

private theorem box11394_11_gram40_run : box11394_11_gram38_right.bind (run row11394Orientation.signs 21 0xb2a9b296a29692869285925482712130321042b82187b27698b576b586a582a5b495a26595ba65bab8a5) = box11394_11_gram40_run0 :=
  box11394_11_gram40_run0_eq

def box11394_11_gram40 : Tree 12 := .close 21 0xb2a9b296a29692869285925482712130321042b82187b27698b576b586a582a5b495a26595ba65bab8a5
private theorem box11394_11_gram40_checked : box11394_11_gram40.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram38_right = true :=
  Tree.checkToFrom_close_eq box11394_11_gram40_run (by decide +kernel)

def box11394_11_gram38 : Tree 12 := .split 4 0x87502130708187b5 5 10 (79947850546094) box11394_11_gram39 box11394_11_gram40
private theorem box11394_11_gram38_checked : box11394_11_gram38.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram37_left = true :=
  Tree.checkToFrom_split_eq box11394_11_gram38_run box11394_11_gram38_left_eq box11394_11_gram38_right_eq box11394_11_gram39_checked box11394_11_gram40_checked

private def box11394_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram37_right.bind (run row11394Orientation.signs 14 0x51a7a17287502130b276a27676b997b576b5425395ba65ba53b787b5))).map Grid.toRows)
private def box11394_11_gram41_run0 : Option (Grid 12) := box11394_11_gram41_run0Rows.map Grid.ofRows
private theorem box11394_11_gram41_run0_eq : (box11394_11_gram37_right.bind (run row11394Orientation.signs 14 0x51a7a17287502130b276a27676b997b576b5425395ba65ba53b787b5)) = box11394_11_gram41_run0 := by decide +kernel

private theorem box11394_11_gram41_run : box11394_11_gram37_right.bind (run row11394Orientation.signs 14 0x51a7a17287502130b276a27676b997b576b5425395ba65ba53b787b5) = box11394_11_gram41_run0 :=
  box11394_11_gram41_run0_eq

private def box11394_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram41_run0 0 0 5 10 (79947850546094) false).map Grid.toRows)
private def box11394_11_gram41_left : Option (Grid 12) := box11394_11_gram41_leftRows.map Grid.ofRows
private theorem box11394_11_gram41_left_eq : splitChild? row11394Orientation.signs box11394_11_gram41_run0 0 0 5 10 (79947850546094) false = box11394_11_gram41_left := by decide +kernel

private def box11394_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram41_run0 0 0 5 10 (79947850546094) true).map Grid.toRows)
private def box11394_11_gram41_right : Option (Grid 12) := box11394_11_gram41_rightRows.map Grid.ofRows
private theorem box11394_11_gram41_right_eq : splitChild? row11394Orientation.signs box11394_11_gram41_run0 0 0 5 10 (79947850546094) true = box11394_11_gram41_right := by decide +kernel

private def box11394_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram41_left.bind (run row11394Orientation.signs 14 0x92b7b296927697b576b5925495ba65ba92baa2b692a6a276a7b5b2a5))).map Grid.toRows)
private def box11394_11_gram42_run0 : Option (Grid 12) := box11394_11_gram42_run0Rows.map Grid.ofRows
private theorem box11394_11_gram42_run0_eq : (box11394_11_gram41_left.bind (run row11394Orientation.signs 14 0x92b7b296927697b576b5925495ba65ba92baa2b692a6a276a7b5b2a5)) = box11394_11_gram42_run0 := by decide +kernel

private theorem box11394_11_gram42_run : box11394_11_gram41_left.bind (run row11394Orientation.signs 14 0x92b7b296927697b576b5925495ba65ba92baa2b692a6a276a7b5b2a5) = box11394_11_gram42_run0 :=
  box11394_11_gram42_run0_eq

def box11394_11_gram42 : Tree 12 := .close 14 0x92b7b296927697b576b5925495ba65ba92baa2b692a6a276a7b5b2a5
private theorem box11394_11_gram42_checked : box11394_11_gram42.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram41_left = true :=
  Tree.checkToFrom_close_eq box11394_11_gram42_run (by decide +kernel)

private def box11394_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram41_right.bind (run row11394Orientation.signs 19 0x8296928698b586a582a5a2659254865282712130321095ba65ba21b8b8a592a582a5b1a5b175))).map Grid.toRows)
private def box11394_11_gram43_run0 : Option (Grid 12) := box11394_11_gram43_run0Rows.map Grid.ofRows
private theorem box11394_11_gram43_run0_eq : (box11394_11_gram41_right.bind (run row11394Orientation.signs 19 0x8296928698b586a582a5a2659254865282712130321095ba65ba21b8b8a592a582a5b1a5b175)) = box11394_11_gram43_run0 := by decide +kernel

private theorem box11394_11_gram43_run : box11394_11_gram41_right.bind (run row11394Orientation.signs 19 0x8296928698b586a582a5a2659254865282712130321095ba65ba21b8b8a592a582a5b1a5b175) = box11394_11_gram43_run0 :=
  box11394_11_gram43_run0_eq

def box11394_11_gram43 : Tree 12 := .close 19 0x8296928698b586a582a5a2659254865282712130321095ba65ba21b8b8a592a582a5b1a5b175
private theorem box11394_11_gram43_checked : box11394_11_gram43.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram41_right = true :=
  Tree.checkToFrom_close_eq box11394_11_gram43_run (by decide +kernel)

def box11394_11_gram41 : Tree 12 := .split 14 0x51a7a17287502130b276a27676b997b576b5425395ba65ba53b787b5 5 10 (79947850546094) box11394_11_gram42 box11394_11_gram43
private theorem box11394_11_gram41_checked : box11394_11_gram41.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram37_right = true :=
  Tree.checkToFrom_split_eq box11394_11_gram41_run box11394_11_gram41_left_eq box11394_11_gram41_right_eq box11394_11_gram42_checked box11394_11_gram43_checked

def box11394_11_gram37 : Tree 12 := .split 2 0x425353a7 5 11 (-43697979757772) box11394_11_gram38 box11394_11_gram41
private theorem box11394_11_gram37_checked : box11394_11_gram37.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram31_right = true :=
  Tree.checkToFrom_split_eq box11394_11_gram37_run box11394_11_gram37_left_eq box11394_11_gram37_right_eq box11394_11_gram38_checked box11394_11_gram41_checked

def box11394_11_gram31 : Tree 12 := .split 0 0x0 5 10 (61797223832429) box11394_11_gram32 box11394_11_gram37
private theorem box11394_11_gram31_checked : box11394_11_gram31.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box11394_11_gram31_run box11394_11_gram31_left_eq box11394_11_gram31_right_eq box11394_11_gram32_checked box11394_11_gram37_checked

def box11394_11_gram13 : Tree 12 := .split 0 0x0 5 11 (-61899989110445) box11394_11_gram14 box11394_11_gram31
private theorem box11394_11_gram13_checked : box11394_11_gram13.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box11394_11_gram13_run box11394_11_gram13_left_eq box11394_11_gram13_right_eq box11394_11_gram14_checked box11394_11_gram31_checked

private def box11394_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram12_right.bind (run row11394Orientation.signs 3 0x875353a853a7))).map Grid.toRows)
private def box11394_11_gram44_run0 : Option (Grid 12) := box11394_11_gram44_run0Rows.map Grid.ofRows
private theorem box11394_11_gram44_run0_eq : (box11394_11_gram12_right.bind (run row11394Orientation.signs 3 0x875353a853a7)) = box11394_11_gram44_run0 := by decide +kernel

private theorem box11394_11_gram44_run : box11394_11_gram12_right.bind (run row11394Orientation.signs 3 0x875353a853a7) = box11394_11_gram44_run0 :=
  box11394_11_gram44_run0_eq

private def box11394_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram44_run0 0 0 5 11 (-61899989110445) false).map Grid.toRows)
private def box11394_11_gram44_left : Option (Grid 12) := box11394_11_gram44_leftRows.map Grid.ofRows
private theorem box11394_11_gram44_left_eq : splitChild? row11394Orientation.signs box11394_11_gram44_run0 0 0 5 11 (-61899989110445) false = box11394_11_gram44_left := by decide +kernel

private def box11394_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram44_run0 0 0 5 11 (-61899989110445) true).map Grid.toRows)
private def box11394_11_gram44_right : Option (Grid 12) := box11394_11_gram44_rightRows.map Grid.ofRows
private theorem box11394_11_gram44_right_eq : splitChild? row11394Orientation.signs box11394_11_gram44_run0 0 0 5 11 (-61899989110445) true = box11394_11_gram44_right := by decide +kernel

private def box11394_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram44_left.bind (run row11394Orientation.signs 32 0x817287328132713282713241872121304320321042baa4b9b4a921b8a2b6b2a682a5b1a5b1838143a5b2a17240312130432042baa4b9b4a9a2b6b2a687b5a4b5a2b582b5b4a5))).map Grid.toRows)
private def box11394_11_gram45_run0 : Option (Grid 12) := box11394_11_gram45_run0Rows.map Grid.ofRows
private theorem box11394_11_gram45_run0_eq : (box11394_11_gram44_left.bind (run row11394Orientation.signs 32 0x817287328132713282713241872121304320321042baa4b9b4a921b8a2b6b2a682a5b1a5b1838143a5b2a17240312130432042baa4b9b4a9a2b6b2a687b5a4b5a2b582b5b4a5)) = box11394_11_gram45_run0 := by decide +kernel

private def box11394_11_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram45_run0.bind (run row11394Orientation.signs 3 0x817287328132))).map Grid.toRows)
private def box11394_11_gram45_run32 : Option (Grid 12) := box11394_11_gram45_run32Rows.map Grid.ofRows
private theorem box11394_11_gram45_run32_eq : (box11394_11_gram45_run0.bind (run row11394Orientation.signs 3 0x817287328132)) = box11394_11_gram45_run32 := by decide +kernel

private theorem box11394_11_gram45_run : box11394_11_gram44_left.bind (run row11394Orientation.signs 35 0x817287328132713282713241872121304320321042baa4b9b4a921b8a2b6b2a682a5b1a5b1838143a5b2a17240312130432042baa4b9b4a9a2b6b2a687b5a4b5a2b582b5b4a5) = box11394_11_gram45_run32 :=
  run_from_eq row11394Orientation.signs 32 3 0x817287328132713282713241872121304320321042baa4b9b4a921b8a2b6b2a682a5b1a5b1838143a5b2a17240312130432042baa4b9b4a9a2b6b2a687b5a4b5a2b582b5b4a5 box11394_11_gram45_run0_eq (box11394_11_gram45_run32_eq)

def box11394_11_gram45 : Tree 12 := .close 35 0x817287328132713282713241872121304320321042baa4b9b4a921b8a2b6b2a682a5b1a5b1838143a5b2a17240312130432042baa4b9b4a9a2b6b2a687b5a4b5a2b582b5b4a5
private theorem box11394_11_gram45_checked : box11394_11_gram45.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram44_left = true :=
  Tree.checkToFrom_close_eq box11394_11_gram45_run (by decide +kernel)

private def box11394_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram44_right.bind (run row11394Orientation.signs 1 0x87b5))).map Grid.toRows)
private def box11394_11_gram46_run0 : Option (Grid 12) := box11394_11_gram46_run0Rows.map Grid.ofRows
private theorem box11394_11_gram46_run0_eq : (box11394_11_gram44_right.bind (run row11394Orientation.signs 1 0x87b5)) = box11394_11_gram46_run0 := by decide +kernel

private theorem box11394_11_gram46_run : box11394_11_gram44_right.bind (run row11394Orientation.signs 1 0x87b5) = box11394_11_gram46_run0 :=
  box11394_11_gram46_run0_eq

private def box11394_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram46_run0 0 0 5 10 (134231626597000) false).map Grid.toRows)
private def box11394_11_gram46_left : Option (Grid 12) := box11394_11_gram46_leftRows.map Grid.ofRows
private theorem box11394_11_gram46_left_eq : splitChild? row11394Orientation.signs box11394_11_gram46_run0 0 0 5 10 (134231626597000) false = box11394_11_gram46_left := by decide +kernel

private def box11394_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram46_run0 0 0 5 10 (134231626597000) true).map Grid.toRows)
private def box11394_11_gram46_right : Option (Grid 12) := box11394_11_gram46_rightRows.map Grid.ofRows
private theorem box11394_11_gram46_right_eq : splitChild? row11394Orientation.signs box11394_11_gram46_run0 0 0 5 10 (134231626597000) true = box11394_11_gram46_right := by decide +kernel

private def box11394_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram46_left.bind (run row11394Orientation.signs 11 0x327051a78143a17270324381817221303270708182a5))).map Grid.toRows)
private def box11394_11_gram47_run0 : Option (Grid 12) := box11394_11_gram47_run0Rows.map Grid.ofRows
private theorem box11394_11_gram47_run0_eq : (box11394_11_gram46_left.bind (run row11394Orientation.signs 11 0x327051a78143a17270324381817221303270708182a5)) = box11394_11_gram47_run0 := by decide +kernel

private theorem box11394_11_gram47_run : box11394_11_gram46_left.bind (run row11394Orientation.signs 11 0x327051a78143a17270324381817221303270708182a5) = box11394_11_gram47_run0 :=
  box11394_11_gram47_run0_eq

private def box11394_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram47_run0 0 0 5 11 (-43697979757772) false).map Grid.toRows)
private def box11394_11_gram47_left : Option (Grid 12) := box11394_11_gram47_leftRows.map Grid.ofRows
private theorem box11394_11_gram47_left_eq : splitChild? row11394Orientation.signs box11394_11_gram47_run0 0 0 5 11 (-43697979757772) false = box11394_11_gram47_left := by decide +kernel

private def box11394_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_11_gram47_run0 0 0 5 11 (-43697979757772) true).map Grid.toRows)
private def box11394_11_gram47_right : Option (Grid 12) := box11394_11_gram47_rightRows.map Grid.ofRows
private theorem box11394_11_gram47_right_eq : splitChild? row11394Orientation.signs box11394_11_gram47_run0 0 0 5 11 (-43697979757772) true = box11394_11_gram47_right := by decide +kernel

private def box11394_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram47_left.bind (run row11394Orientation.signs 32 0xb194b452b15291522130321092bab4a942b821b851a7a2b692b6b2a682a5b1a5a2858143a172817282712130321095baa4b9b4a92187a2b6b2a687b5a4b543b5a2b582b5b4a5b1752130))).map Grid.toRows)
private def box11394_11_gram48_run0 : Option (Grid 12) := box11394_11_gram48_run0Rows.map Grid.ofRows
private theorem box11394_11_gram48_run0_eq : (box11394_11_gram47_left.bind (run row11394Orientation.signs 32 0xb194b452b15291522130321092bab4a942b821b851a7a2b692b6b2a682a5b1a5a2858143a172817282712130321095baa4b9b4a92187a2b6b2a687b5a4b543b5a2b582b5b4a5b1752130)) = box11394_11_gram48_run0 := by decide +kernel

private def box11394_11_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram48_run0.bind (run row11394Orientation.signs 5 0xb194b452b15291522130))).map Grid.toRows)
private def box11394_11_gram48_run32 : Option (Grid 12) := box11394_11_gram48_run32Rows.map Grid.ofRows
private theorem box11394_11_gram48_run32_eq : (box11394_11_gram48_run0.bind (run row11394Orientation.signs 5 0xb194b452b15291522130)) = box11394_11_gram48_run32 := by decide +kernel

private theorem box11394_11_gram48_run : box11394_11_gram47_left.bind (run row11394Orientation.signs 37 0xb194b452b15291522130321092bab4a942b821b851a7a2b692b6b2a682a5b1a5a2858143a172817282712130321095baa4b9b4a92187a2b6b2a687b5a4b543b5a2b582b5b4a5b1752130) = box11394_11_gram48_run32 :=
  run_from_eq row11394Orientation.signs 32 5 0xb194b452b15291522130321092bab4a942b821b851a7a2b692b6b2a682a5b1a5a2858143a172817282712130321095baa4b9b4a92187a2b6b2a687b5a4b543b5a2b582b5b4a5b1752130 box11394_11_gram48_run0_eq (box11394_11_gram48_run32_eq)

def box11394_11_gram48 : Tree 12 := .close 37 0xb194b452b15291522130321092bab4a942b821b851a7a2b692b6b2a682a5b1a5a2858143a172817282712130321095baa4b9b4a92187a2b6b2a687b5a4b543b5a2b582b5b4a5b1752130
private theorem box11394_11_gram48_checked : box11394_11_gram48.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram47_left = true :=
  Tree.checkToFrom_close_eq box11394_11_gram48_run (by decide +kernel)

private def box11394_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram47_right.bind (run row11394Orientation.signs 17 0xb5212130321021b851a7b2a6b1a5a285a1728271213032102187a2b687b5b275b175))).map Grid.toRows)
private def box11394_11_gram49_run0 : Option (Grid 12) := box11394_11_gram49_run0Rows.map Grid.ofRows
private theorem box11394_11_gram49_run0_eq : (box11394_11_gram47_right.bind (run row11394Orientation.signs 17 0xb5212130321021b851a7b2a6b1a5a285a1728271213032102187a2b687b5b275b175)) = box11394_11_gram49_run0 := by decide +kernel

private theorem box11394_11_gram49_run : box11394_11_gram47_right.bind (run row11394Orientation.signs 17 0xb5212130321021b851a7b2a6b1a5a285a1728271213032102187a2b687b5b275b175) = box11394_11_gram49_run0 :=
  box11394_11_gram49_run0_eq

def box11394_11_gram49 : Tree 12 := .close 17 0xb5212130321021b851a7b2a6b1a5a285a1728271213032102187a2b687b5b275b175
private theorem box11394_11_gram49_checked : box11394_11_gram49.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram47_right = true :=
  Tree.checkToFrom_close_eq box11394_11_gram49_run (by decide +kernel)

def box11394_11_gram47 : Tree 12 := .split 11 0x327051a78143a17270324381817221303270708182a5 5 11 (-43697979757772) box11394_11_gram48 box11394_11_gram49
private theorem box11394_11_gram47_checked : box11394_11_gram47.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram46_left = true :=
  Tree.checkToFrom_split_eq box11394_11_gram47_run box11394_11_gram47_left_eq box11394_11_gram47_right_eq box11394_11_gram48_checked box11394_11_gram49_checked

private def box11394_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_11_gram46_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175))).map Grid.toRows)
private def box11394_11_gram50_run0 : Option (Grid 12) := box11394_11_gram50_run0Rows.map Grid.ofRows
private theorem box11394_11_gram50_run0_eq : (box11394_11_gram46_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175)) = box11394_11_gram50_run0 := by decide +kernel

private theorem box11394_11_gram50_run : box11394_11_gram46_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175) = box11394_11_gram50_run0 :=
  box11394_11_gram50_run0_eq

def box11394_11_gram50 : Tree 12 := .close 6 0x312021a7a2b6b2a6a275a175
private theorem box11394_11_gram50_checked : box11394_11_gram50.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box11394_11_gram50_run (by decide +kernel)

def box11394_11_gram46 : Tree 12 := .split 1 0x87b5 5 10 (134231626597000) box11394_11_gram47 box11394_11_gram50
private theorem box11394_11_gram46_checked : box11394_11_gram46.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram44_right = true :=
  Tree.checkToFrom_split_eq box11394_11_gram46_run box11394_11_gram46_left_eq box11394_11_gram46_right_eq box11394_11_gram47_checked box11394_11_gram50_checked

def box11394_11_gram44 : Tree 12 := .split 3 0x875353a853a7 5 11 (-61899989110445) box11394_11_gram45 box11394_11_gram46
private theorem box11394_11_gram44_checked : box11394_11_gram44.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box11394_11_gram44_run box11394_11_gram44_left_eq box11394_11_gram44_right_eq box11394_11_gram45_checked box11394_11_gram46_checked

def box11394_11_gram12 : Tree 12 := .split 0 0x0 5 10 (98098477259760) box11394_11_gram13 box11394_11_gram44
private theorem box11394_11_gram12_checked : box11394_11_gram12.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box11394_11_gram12_run box11394_11_gram12_left_eq box11394_11_gram12_right_eq box11394_11_gram13_checked box11394_11_gram44_checked

def box11394_11_gram0 : Tree 12 := .split 21 0x40313270b4a9a2b6a4b9b4a9b27681434381a4b9b4a98143b0724381a4b9b384a384a1848143b372a372 5 11 (-98304007815791) box11394_11_gram1 box11394_11_gram12
private theorem box11394_11_gram0_checked : box11394_11_gram0.checkToFrom row11394Orientation.signs (fun _ => false) box11394_11_start = true :=
  Tree.checkToFrom_split_eq box11394_11_gram0_run box11394_11_gram0_left_eq box11394_11_gram0_right_eq box11394_11_gram1_checked box11394_11_gram12_checked

def box11394_11 : CoherenceTree 12 := .box box11394_11_gram0

theorem box11394_11_checked : box11394_11.withAngles row11394Pattern row11394Orientation.signs row11394Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11394Pattern) (s := row11394Orientation.signs) (cuts := row11394Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box11394_11_gram0)
    box11394_11_start_eq box11394_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
