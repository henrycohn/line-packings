module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11394 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11394_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11394Pattern row11394Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box11394_12_start : Option (Grid 12) := box11394_12_startRows.map Grid.ofRows
private theorem box11394_12_start_eq : (some (angleStart row11394Pattern row11394Cuts (208221114021707, 208590549928640))) = box11394_12_start := by decide +kernel

private def box11394_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_start.bind (run row11394Orientation.signs 17 0x4031b4a94381a4b9b4a9a2b6b2768143b0724381a4b9b384a384a1848143b372a372))).map Grid.toRows)
private def box11394_12_gram0_run0 : Option (Grid 12) := box11394_12_gram0_run0Rows.map Grid.ofRows
private theorem box11394_12_gram0_run0_eq : (box11394_12_start.bind (run row11394Orientation.signs 17 0x4031b4a94381a4b9b4a9a2b6b2768143b0724381a4b9b384a384a1848143b372a372)) = box11394_12_gram0_run0 := by decide +kernel

private theorem box11394_12_gram0_run : box11394_12_start.bind (run row11394Orientation.signs 17 0x4031b4a94381a4b9b4a9a2b6b2768143b0724381a4b9b384a384a1848143b372a372) = box11394_12_gram0_run0 :=
  box11394_12_gram0_run0_eq

private def box11394_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram0_run0 0 0 5 11 (-98302558326429) false).map Grid.toRows)
private def box11394_12_gram0_left : Option (Grid 12) := box11394_12_gram0_leftRows.map Grid.ofRows
private theorem box11394_12_gram0_left_eq : splitChild? row11394Orientation.signs box11394_12_gram0_run0 0 0 5 11 (-98302558326429) false = box11394_12_gram0_left := by decide +kernel

private def box11394_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram0_run0 0 0 5 11 (-98302558326429) true).map Grid.toRows)
private def box11394_12_gram0_right : Option (Grid 12) := box11394_12_gram0_rightRows.map Grid.ofRows
private theorem box11394_12_gram0_right_eq : splitChild? row11394Orientation.signs box11394_12_gram0_run0 0 0 5 11 (-98302558326429) true = box11394_12_gram0_right := by decide +kernel

private def box11394_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram0_left.bind (run row11394Orientation.signs 6 0x32412130425353b853b7b085))).map Grid.toRows)
private def box11394_12_gram1_run0 : Option (Grid 12) := box11394_12_gram1_run0Rows.map Grid.ofRows
private theorem box11394_12_gram1_run0_eq : (box11394_12_gram0_left.bind (run row11394Orientation.signs 6 0x32412130425353b853b7b085)) = box11394_12_gram1_run0 := by decide +kernel

private theorem box11394_12_gram1_run : box11394_12_gram0_left.bind (run row11394Orientation.signs 6 0x32412130425353b853b7b085) = box11394_12_gram1_run0 :=
  box11394_12_gram1_run0_eq

private def box11394_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram1_run0 0 0 5 10 (86916181818033) false).map Grid.toRows)
private def box11394_12_gram1_left : Option (Grid 12) := box11394_12_gram1_leftRows.map Grid.ofRows
private theorem box11394_12_gram1_left_eq : splitChild? row11394Orientation.signs box11394_12_gram1_run0 0 0 5 10 (86916181818033) false = box11394_12_gram1_left := by decide +kernel

private def box11394_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram1_run0 0 0 5 10 (86916181818033) true).map Grid.toRows)
private def box11394_12_gram1_right : Option (Grid 12) := box11394_12_gram1_rightRows.map Grid.ofRows
private theorem box11394_12_gram1_right_eq : splitChild? row11394Orientation.signs box11394_12_gram1_run0 0 0 5 10 (86916181818033) true = box11394_12_gram1_right := by decide +kernel

private def box11394_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram1_left.bind (run row11394Orientation.signs 26 0x50b8b084403143204031432040314320403143204031432040314320403143204031432040314320403143204031432032412130))).map Grid.toRows)
private def box11394_12_gram2_run0 : Option (Grid 12) := box11394_12_gram2_run0Rows.map Grid.ofRows
private theorem box11394_12_gram2_run0_eq : (box11394_12_gram1_left.bind (run row11394Orientation.signs 26 0x50b8b084403143204031432040314320403143204031432040314320403143204031432040314320403143204031432032412130)) = box11394_12_gram2_run0 := by decide +kernel

private theorem box11394_12_gram2_run : box11394_12_gram1_left.bind (run row11394Orientation.signs 26 0x50b8b084403143204031432040314320403143204031432040314320403143204031432040314320403143204031432032412130) = box11394_12_gram2_run0 :=
  box11394_12_gram2_run0_eq

private def box11394_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram2_run0 0 0 5 11 (-133664270457897) false).map Grid.toRows)
private def box11394_12_gram2_left : Option (Grid 12) := box11394_12_gram2_leftRows.map Grid.ofRows
private theorem box11394_12_gram2_left_eq : splitChild? row11394Orientation.signs box11394_12_gram2_run0 0 0 5 11 (-133664270457897) false = box11394_12_gram2_left := by decide +kernel

private def box11394_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram2_run0 0 0 5 11 (-133664270457897) true).map Grid.toRows)
private def box11394_12_gram2_right : Option (Grid 12) := box11394_12_gram2_rightRows.map Grid.ofRows
private theorem box11394_12_gram2_right_eq : splitChild? row11394Orientation.signs box11394_12_gram2_run0 0 0 5 11 (-133664270457897) true = box11394_12_gram2_right := by decide +kernel

private def box11394_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram2_left.bind (run row11394Orientation.signs 4 0x53b853b7b580b850))).map Grid.toRows)
private def box11394_12_gram3_run0 : Option (Grid 12) := box11394_12_gram3_run0Rows.map Grid.ofRows
private theorem box11394_12_gram3_run0_eq : (box11394_12_gram2_left.bind (run row11394Orientation.signs 4 0x53b853b7b580b850)) = box11394_12_gram3_run0 := by decide +kernel

private theorem box11394_12_gram3_run : box11394_12_gram2_left.bind (run row11394Orientation.signs 4 0x53b853b7b580b850) = box11394_12_gram3_run0 :=
  box11394_12_gram3_run0_eq

def box11394_12_gram3 : Tree 12 := .close 4 0x53b853b7b580b850
private theorem box11394_12_gram3_checked : box11394_12_gram3.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box11394_12_gram3_run (by decide +kernel)

private def box11394_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram2_right.bind (run row11394Orientation.signs 6 0xb130213074b582b5b375a172))).map Grid.toRows)
private def box11394_12_gram4_run0 : Option (Grid 12) := box11394_12_gram4_run0Rows.map Grid.ofRows
private theorem box11394_12_gram4_run0_eq : (box11394_12_gram2_right.bind (run row11394Orientation.signs 6 0xb130213074b582b5b375a172)) = box11394_12_gram4_run0 := by decide +kernel

private theorem box11394_12_gram4_run : box11394_12_gram2_right.bind (run row11394Orientation.signs 6 0xb130213074b582b5b375a172) = box11394_12_gram4_run0 :=
  box11394_12_gram4_run0_eq

private def box11394_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram4_run0 0 0 5 10 (56752171651245) false).map Grid.toRows)
private def box11394_12_gram4_left : Option (Grid 12) := box11394_12_gram4_leftRows.map Grid.ofRows
private theorem box11394_12_gram4_left_eq : splitChild? row11394Orientation.signs box11394_12_gram4_run0 0 0 5 10 (56752171651245) false = box11394_12_gram4_left := by decide +kernel

private def box11394_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram4_run0 0 0 5 10 (56752171651245) true).map Grid.toRows)
private def box11394_12_gram4_right : Option (Grid 12) := box11394_12_gram4_rightRows.map Grid.ofRows
private theorem box11394_12_gram4_right_eq : splitChild? row11394Orientation.signs box11394_12_gram4_run0 0 0 5 10 (56752171651245) true = box11394_12_gram4_right := by decide +kernel

private theorem box11394_12_gram5_run : box11394_12_gram4_left.bind (run row11394Orientation.signs 0 0x0) = box11394_12_gram4_left :=
  run_from_zero row11394Orientation.signs 0 box11394_12_gram4_left

private def box11394_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram4_left 0 0 5 11 (-115983414392163) false).map Grid.toRows)
private def box11394_12_gram5_left : Option (Grid 12) := box11394_12_gram5_leftRows.map Grid.ofRows
private theorem box11394_12_gram5_left_eq : splitChild? row11394Orientation.signs box11394_12_gram4_left 0 0 5 11 (-115983414392163) false = box11394_12_gram5_left := by decide +kernel

private def box11394_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram4_left 0 0 5 11 (-115983414392163) true).map Grid.toRows)
private def box11394_12_gram5_right : Option (Grid 12) := box11394_12_gram5_rightRows.map Grid.ofRows
private theorem box11394_12_gram5_right_eq : splitChild? row11394Orientation.signs box11394_12_gram4_left 0 0 5 11 (-115983414392163) true = box11394_12_gram5_right := by decide +kernel

private def box11394_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram5_left.bind (run row11394Orientation.signs 15 0xa2b6b2a6a296a2549254425395ba92baa4b953b8a2b692b6b2a6a2b5b485))).map Grid.toRows)
private def box11394_12_gram6_run0 : Option (Grid 12) := box11394_12_gram6_run0Rows.map Grid.ofRows
private theorem box11394_12_gram6_run0_eq : (box11394_12_gram5_left.bind (run row11394Orientation.signs 15 0xa2b6b2a6a296a2549254425395ba92baa4b953b8a2b692b6b2a6a2b5b485)) = box11394_12_gram6_run0 := by decide +kernel

private theorem box11394_12_gram6_run : box11394_12_gram5_left.bind (run row11394Orientation.signs 15 0xa2b6b2a6a296a2549254425395ba92baa4b953b8a2b692b6b2a6a2b5b485) = box11394_12_gram6_run0 :=
  box11394_12_gram6_run0_eq

def box11394_12_gram6 : Tree 12 := .close 15 0xa2b6b2a6a296a2549254425395ba92baa4b953b8a2b692b6b2a6a2b5b485
private theorem box11394_12_gram6_checked : box11394_12_gram6.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box11394_12_gram6_run (by decide +kernel)

private def box11394_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram5_right.bind (run row11394Orientation.signs 1 0x74b5))).map Grid.toRows)
private def box11394_12_gram7_run0 : Option (Grid 12) := box11394_12_gram7_run0Rows.map Grid.ofRows
private theorem box11394_12_gram7_run0_eq : (box11394_12_gram5_right.bind (run row11394Orientation.signs 1 0x74b5)) = box11394_12_gram7_run0 := by decide +kernel

private theorem box11394_12_gram7_run : box11394_12_gram5_right.bind (run row11394Orientation.signs 1 0x74b5) = box11394_12_gram7_run0 :=
  box11394_12_gram7_run0_eq

private def box11394_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram7_run0 0 0 5 10 (41670166567851) false).map Grid.toRows)
private def box11394_12_gram7_left : Option (Grid 12) := box11394_12_gram7_leftRows.map Grid.ofRows
private theorem box11394_12_gram7_left_eq : splitChild? row11394Orientation.signs box11394_12_gram7_run0 0 0 5 10 (41670166567851) false = box11394_12_gram7_left := by decide +kernel

private def box11394_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram7_run0 0 0 5 10 (41670166567851) true).map Grid.toRows)
private def box11394_12_gram7_right : Option (Grid 12) := box11394_12_gram7_rightRows.map Grid.ofRows
private theorem box11394_12_gram7_right_eq : splitChild? row11394Orientation.signs box11394_12_gram7_run0 0 0 5 10 (41670166567851) true = box11394_12_gram7_right := by decide +kernel

private def box11394_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram7_left.bind (run row11394Orientation.signs 13 0x9085986495649054645295ba65ba64baa4b964b9b4a986a5a485))).map Grid.toRows)
private def box11394_12_gram8_run0 : Option (Grid 12) := box11394_12_gram8_run0Rows.map Grid.ofRows
private theorem box11394_12_gram8_run0_eq : (box11394_12_gram7_left.bind (run row11394Orientation.signs 13 0x9085986495649054645295ba65ba64baa4b964b9b4a986a5a485)) = box11394_12_gram8_run0 := by decide +kernel

private theorem box11394_12_gram8_run : box11394_12_gram7_left.bind (run row11394Orientation.signs 13 0x9085986495649054645295ba65ba64baa4b964b9b4a986a5a485) = box11394_12_gram8_run0 :=
  box11394_12_gram8_run0_eq

def box11394_12_gram8 : Tree 12 := .close 13 0x9085986495649054645295ba65ba64baa4b964b9b4a986a5a485
private theorem box11394_12_gram8_checked : box11394_12_gram8.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box11394_12_gram8_run (by decide +kernel)

private def box11394_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram7_right.bind (run row11394Orientation.signs 15 0x92a792a6a29697b5925495ba92ba42a7a2b692b6b2a6a7b5a2b574a5a475))).map Grid.toRows)
private def box11394_12_gram9_run0 : Option (Grid 12) := box11394_12_gram9_run0Rows.map Grid.ofRows
private theorem box11394_12_gram9_run0_eq : (box11394_12_gram7_right.bind (run row11394Orientation.signs 15 0x92a792a6a29697b5925495ba92ba42a7a2b692b6b2a6a7b5a2b574a5a475)) = box11394_12_gram9_run0 := by decide +kernel

private theorem box11394_12_gram9_run : box11394_12_gram7_right.bind (run row11394Orientation.signs 15 0x92a792a6a29697b5925495ba92ba42a7a2b692b6b2a6a7b5a2b574a5a475) = box11394_12_gram9_run0 :=
  box11394_12_gram9_run0_eq

def box11394_12_gram9 : Tree 12 := .close 15 0x92a792a6a29697b5925495ba92ba42a7a2b692b6b2a6a7b5a2b574a5a475
private theorem box11394_12_gram9_checked : box11394_12_gram9.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box11394_12_gram9_run (by decide +kernel)

def box11394_12_gram7 : Tree 12 := .split 1 0x74b5 5 10 (41670166567851) box11394_12_gram8 box11394_12_gram9
private theorem box11394_12_gram7_checked : box11394_12_gram7.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box11394_12_gram7_run box11394_12_gram7_left_eq box11394_12_gram7_right_eq box11394_12_gram8_checked box11394_12_gram9_checked

def box11394_12_gram5 : Tree 12 := .split 0 0x0 5 11 (-115983414392163) box11394_12_gram6 box11394_12_gram7
private theorem box11394_12_gram5_checked : box11394_12_gram5.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box11394_12_gram5_run box11394_12_gram5_left_eq box11394_12_gram5_right_eq box11394_12_gram6_checked box11394_12_gram7_checked

private def box11394_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram4_right.bind (run row11394Orientation.signs 24 0x2041403121304320321021b8b2a682a542a5a254b1548143b1724031432042baa4b9b4a951a7a2b6b2a6a2b5b4a5a475))).map Grid.toRows)
private def box11394_12_gram10_run0 : Option (Grid 12) := box11394_12_gram10_run0Rows.map Grid.ofRows
private theorem box11394_12_gram10_run0_eq : (box11394_12_gram4_right.bind (run row11394Orientation.signs 24 0x2041403121304320321021b8b2a682a542a5a254b1548143b1724031432042baa4b9b4a951a7a2b6b2a6a2b5b4a5a475)) = box11394_12_gram10_run0 := by decide +kernel

private theorem box11394_12_gram10_run : box11394_12_gram4_right.bind (run row11394Orientation.signs 24 0x2041403121304320321021b8b2a682a542a5a254b1548143b1724031432042baa4b9b4a951a7a2b6b2a6a2b5b4a5a475) = box11394_12_gram10_run0 :=
  box11394_12_gram10_run0_eq

def box11394_12_gram10 : Tree 12 := .close 24 0x2041403121304320321021b8b2a682a542a5a254b1548143b1724031432042baa4b9b4a951a7a2b6b2a6a2b5b4a5a475
private theorem box11394_12_gram10_checked : box11394_12_gram10.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box11394_12_gram10_run (by decide +kernel)

def box11394_12_gram4 : Tree 12 := .split 6 0xb130213074b582b5b375a172 5 10 (56752171651245) box11394_12_gram5 box11394_12_gram10
private theorem box11394_12_gram4_checked : box11394_12_gram4.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box11394_12_gram4_run box11394_12_gram4_left_eq box11394_12_gram4_right_eq box11394_12_gram5_checked box11394_12_gram10_checked

def box11394_12_gram2 : Tree 12 := .split 26 0x50b8b084403143204031432040314320403143204031432040314320403143204031432040314320403143204031432032412130 5 11 (-133664270457897) box11394_12_gram3 box11394_12_gram4
private theorem box11394_12_gram2_checked : box11394_12_gram2.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box11394_12_gram2_run box11394_12_gram2_left_eq box11394_12_gram2_right_eq box11394_12_gram3_checked box11394_12_gram4_checked

private def box11394_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram1_right.bind (run row11394Orientation.signs 3 0xa2b6b2a6a2b5))).map Grid.toRows)
private def box11394_12_gram11_run0 : Option (Grid 12) := box11394_12_gram11_run0Rows.map Grid.ofRows
private theorem box11394_12_gram11_run0_eq : (box11394_12_gram1_right.bind (run row11394Orientation.signs 3 0xa2b6b2a6a2b5)) = box11394_12_gram11_run0 := by decide +kernel

private theorem box11394_12_gram11_run : box11394_12_gram1_right.bind (run row11394Orientation.signs 3 0xa2b6b2a6a2b5) = box11394_12_gram11_run0 :=
  box11394_12_gram11_run0_eq

def box11394_12_gram11 : Tree 12 := .close 3 0xa2b6b2a6a2b5
private theorem box11394_12_gram11_checked : box11394_12_gram11.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box11394_12_gram11_run (by decide +kernel)

def box11394_12_gram1 : Tree 12 := .split 6 0x32412130425353b853b7b085 5 10 (86916181818033) box11394_12_gram2 box11394_12_gram11
private theorem box11394_12_gram1_checked : box11394_12_gram1.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box11394_12_gram1_run box11394_12_gram1_left_eq box11394_12_gram1_right_eq box11394_12_gram2_checked box11394_12_gram11_checked

private theorem box11394_12_gram12_run : box11394_12_gram0_right.bind (run row11394Orientation.signs 0 0x0) = box11394_12_gram0_right :=
  run_from_zero row11394Orientation.signs 0 box11394_12_gram0_right

private def box11394_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram0_right 0 0 5 10 (98073898597678) false).map Grid.toRows)
private def box11394_12_gram12_left : Option (Grid 12) := box11394_12_gram12_leftRows.map Grid.ofRows
private theorem box11394_12_gram12_left_eq : splitChild? row11394Orientation.signs box11394_12_gram0_right 0 0 5 10 (98073898597678) false = box11394_12_gram12_left := by decide +kernel

private def box11394_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram0_right 0 0 5 10 (98073898597678) true).map Grid.toRows)
private def box11394_12_gram12_right : Option (Grid 12) := box11394_12_gram12_rightRows.map Grid.ofRows
private theorem box11394_12_gram12_right_eq : splitChild? row11394Orientation.signs box11394_12_gram0_right 0 0 5 10 (98073898597678) true = box11394_12_gram12_right := by decide +kernel

private theorem box11394_12_gram13_run : box11394_12_gram12_left.bind (run row11394Orientation.signs 0 0x0) = box11394_12_gram12_left :=
  run_from_zero row11394Orientation.signs 0 box11394_12_gram12_left

private def box11394_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram12_left 0 0 5 11 (-62445359905444) false).map Grid.toRows)
private def box11394_12_gram13_left : Option (Grid 12) := box11394_12_gram13_leftRows.map Grid.ofRows
private theorem box11394_12_gram13_left_eq : splitChild? row11394Orientation.signs box11394_12_gram12_left 0 0 5 11 (-62445359905444) false = box11394_12_gram13_left := by decide +kernel

private def box11394_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram12_left 0 0 5 11 (-62445359905444) true).map Grid.toRows)
private def box11394_12_gram13_right : Option (Grid 12) := box11394_12_gram13_rightRows.map Grid.ofRows
private theorem box11394_12_gram13_right_eq : splitChild? row11394Orientation.signs box11394_12_gram12_left 0 0 5 11 (-62445359905444) true = box11394_12_gram13_right := by decide +kernel

private theorem box11394_12_gram14_run : box11394_12_gram13_left.bind (run row11394Orientation.signs 0 0x0) = box11394_12_gram13_left :=
  run_from_zero row11394Orientation.signs 0 box11394_12_gram13_left

private def box11394_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram13_left 0 0 5 10 (62331030041068) false).map Grid.toRows)
private def box11394_12_gram14_left : Option (Grid 12) := box11394_12_gram14_leftRows.map Grid.ofRows
private theorem box11394_12_gram14_left_eq : splitChild? row11394Orientation.signs box11394_12_gram13_left 0 0 5 10 (62331030041068) false = box11394_12_gram14_left := by decide +kernel

private def box11394_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram13_left 0 0 5 10 (62331030041068) true).map Grid.toRows)
private def box11394_12_gram14_right : Option (Grid 12) := box11394_12_gram14_rightRows.map Grid.ofRows
private theorem box11394_12_gram14_right_eq : splitChild? row11394Orientation.signs box11394_12_gram13_left 0 0 5 10 (62331030041068) true = box11394_12_gram14_right := by decide +kernel

private theorem box11394_12_gram15_run : box11394_12_gram14_left.bind (run row11394Orientation.signs 0 0x0) = box11394_12_gram14_left :=
  run_from_zero row11394Orientation.signs 0 box11394_12_gram14_left

private def box11394_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram14_left 0 0 5 11 (-80373959115937) false).map Grid.toRows)
private def box11394_12_gram15_left : Option (Grid 12) := box11394_12_gram15_leftRows.map Grid.ofRows
private theorem box11394_12_gram15_left_eq : splitChild? row11394Orientation.signs box11394_12_gram14_left 0 0 5 11 (-80373959115937) false = box11394_12_gram15_left := by decide +kernel

private def box11394_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram14_left 0 0 5 11 (-80373959115937) true).map Grid.toRows)
private def box11394_12_gram15_right : Option (Grid 12) := box11394_12_gram15_rightRows.map Grid.ofRows
private theorem box11394_12_gram15_right_eq : splitChild? row11394Orientation.signs box11394_12_gram14_left 0 0 5 11 (-80373959115937) true = box11394_12_gram15_right := by decide +kernel

private theorem box11394_12_gram16_run : box11394_12_gram15_left.bind (run row11394Orientation.signs 0 0x0) = box11394_12_gram15_left :=
  run_from_zero row11394Orientation.signs 0 box11394_12_gram15_left

private def box11394_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram15_left 0 0 5 10 (44459595762763) false).map Grid.toRows)
private def box11394_12_gram16_left : Option (Grid 12) := box11394_12_gram16_leftRows.map Grid.ofRows
private theorem box11394_12_gram16_left_eq : splitChild? row11394Orientation.signs box11394_12_gram15_left 0 0 5 10 (44459595762763) false = box11394_12_gram16_left := by decide +kernel

private def box11394_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram15_left 0 0 5 10 (44459595762763) true).map Grid.toRows)
private def box11394_12_gram16_right : Option (Grid 12) := box11394_12_gram16_rightRows.map Grid.ofRows
private theorem box11394_12_gram16_right_eq : splitChild? row11394Orientation.signs box11394_12_gram15_left 0 0 5 10 (44459595762763) true = box11394_12_gram16_right := by decide +kernel

private def box11394_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram16_left.bind (run row11394Orientation.signs 32 0x92b7b296927676a5b2a57285a265659497649254827376926452873264baa4b942a78296928697b5a4b574b564b598a586a576a572a532a5b495a26592548273425395ba65ba53a8a7b587a582a5))).map Grid.toRows)
private def box11394_12_gram17_run0 : Option (Grid 12) := box11394_12_gram17_run0Rows.map Grid.ofRows
private theorem box11394_12_gram17_run0_eq : (box11394_12_gram16_left.bind (run row11394Orientation.signs 32 0x92b7b296927676a5b2a57285a265659497649254827376926452873264baa4b942a78296928697b5a4b574b564b598a586a576a572a532a5b495a26592548273425395ba65ba53a8a7b587a582a5)) = box11394_12_gram17_run0 := by decide +kernel

private def box11394_12_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram17_run0.bind (run row11394Orientation.signs 7 0x92b7b296927676a5b2a57285a265))).map Grid.toRows)
private def box11394_12_gram17_run32 : Option (Grid 12) := box11394_12_gram17_run32Rows.map Grid.ofRows
private theorem box11394_12_gram17_run32_eq : (box11394_12_gram17_run0.bind (run row11394Orientation.signs 7 0x92b7b296927676a5b2a57285a265)) = box11394_12_gram17_run32 := by decide +kernel

private theorem box11394_12_gram17_run : box11394_12_gram16_left.bind (run row11394Orientation.signs 39 0x92b7b296927676a5b2a57285a265659497649254827376926452873264baa4b942a78296928697b5a4b574b564b598a586a576a572a532a5b495a26592548273425395ba65ba53a8a7b587a582a5) = box11394_12_gram17_run32 :=
  run_from_eq row11394Orientation.signs 32 7 0x92b7b296927676a5b2a57285a265659497649254827376926452873264baa4b942a78296928697b5a4b574b564b598a586a576a572a532a5b495a26592548273425395ba65ba53a8a7b587a582a5 box11394_12_gram17_run0_eq (box11394_12_gram17_run32_eq)

def box11394_12_gram17 : Tree 12 := .close 39 0x92b7b296927676a5b2a57285a265659497649254827376926452873264baa4b942a78296928697b5a4b574b564b598a586a576a572a532a5b495a26592548273425395ba65ba53a8a7b587a582a5
private theorem box11394_12_gram17_checked : box11394_12_gram17.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box11394_12_gram17_run (by decide +kernel)

private def box11394_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram16_right.bind (run row11394Orientation.signs 9 0xa475647574b576a5b495a26595ba65ba74a5))).map Grid.toRows)
private def box11394_12_gram18_run0 : Option (Grid 12) := box11394_12_gram18_run0Rows.map Grid.ofRows
private theorem box11394_12_gram18_run0_eq : (box11394_12_gram16_right.bind (run row11394Orientation.signs 9 0xa475647574b576a5b495a26595ba65ba74a5)) = box11394_12_gram18_run0 := by decide +kernel

private theorem box11394_12_gram18_run : box11394_12_gram16_right.bind (run row11394Orientation.signs 9 0xa475647574b576a5b495a26595ba65ba74a5) = box11394_12_gram18_run0 :=
  box11394_12_gram18_run0_eq

private def box11394_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram18_run0 0 0 5 11 (-89338258721183) false).map Grid.toRows)
private def box11394_12_gram18_left : Option (Grid 12) := box11394_12_gram18_leftRows.map Grid.ofRows
private theorem box11394_12_gram18_left_eq : splitChild? row11394Orientation.signs box11394_12_gram18_run0 0 0 5 11 (-89338258721183) false = box11394_12_gram18_left := by decide +kernel

private def box11394_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram18_run0 0 0 5 11 (-89338258721183) true).map Grid.toRows)
private def box11394_12_gram18_right : Option (Grid 12) := box11394_12_gram18_rightRows.map Grid.ofRows
private theorem box11394_12_gram18_right_eq : splitChild? row11394Orientation.signs box11394_12_gram18_run0 0 0 5 11 (-89338258721183) true = box11394_12_gram18_right := by decide +kernel

private def box11394_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram18_left.bind (run row11394Orientation.signs 12 0x76949764645265ba64ba42a7a7b597b576b5a4b574b5b495))).map Grid.toRows)
private def box11394_12_gram19_run0 : Option (Grid 12) := box11394_12_gram19_run0Rows.map Grid.ofRows
private theorem box11394_12_gram19_run0_eq : (box11394_12_gram18_left.bind (run row11394Orientation.signs 12 0x76949764645265ba64ba42a7a7b597b576b5a4b574b5b495)) = box11394_12_gram19_run0 := by decide +kernel

private theorem box11394_12_gram19_run : box11394_12_gram18_left.bind (run row11394Orientation.signs 12 0x76949764645265ba64ba42a7a7b597b576b5a4b574b5b495) = box11394_12_gram19_run0 :=
  box11394_12_gram19_run0_eq

def box11394_12_gram19 : Tree 12 := .close 12 0x76949764645265ba64ba42a7a7b597b576b5a4b574b5b495
private theorem box11394_12_gram19_checked : box11394_12_gram19.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box11394_12_gram19_run (by decide +kernel)

private def box11394_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram18_right.bind (run row11394Orientation.signs 12 0x706576946594645265ba64ba64a742a7a7b597b574b5b495))).map Grid.toRows)
private def box11394_12_gram20_run0 : Option (Grid 12) := box11394_12_gram20_run0Rows.map Grid.ofRows
private theorem box11394_12_gram20_run0_eq : (box11394_12_gram18_right.bind (run row11394Orientation.signs 12 0x706576946594645265ba64ba64a742a7a7b597b574b5b495)) = box11394_12_gram20_run0 := by decide +kernel

private theorem box11394_12_gram20_run : box11394_12_gram18_right.bind (run row11394Orientation.signs 12 0x706576946594645265ba64ba64a742a7a7b597b574b5b495) = box11394_12_gram20_run0 :=
  box11394_12_gram20_run0_eq

def box11394_12_gram20 : Tree 12 := .close 12 0x706576946594645265ba64ba64a742a7a7b597b574b5b495
private theorem box11394_12_gram20_checked : box11394_12_gram20.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box11394_12_gram20_run (by decide +kernel)

def box11394_12_gram18 : Tree 12 := .split 9 0xa475647574b576a5b495a26595ba65ba74a5 5 11 (-89338258721183) box11394_12_gram19 box11394_12_gram20
private theorem box11394_12_gram18_checked : box11394_12_gram18.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box11394_12_gram18_run box11394_12_gram18_left_eq box11394_12_gram18_right_eq box11394_12_gram19_checked box11394_12_gram20_checked

def box11394_12_gram16 : Tree 12 := .split 0 0x0 5 10 (44459595762763) box11394_12_gram17 box11394_12_gram18
private theorem box11394_12_gram16_checked : box11394_12_gram16.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box11394_12_gram16_run box11394_12_gram16_left_eq box11394_12_gram16_right_eq box11394_12_gram17_checked box11394_12_gram18_checked

private def box11394_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram15_right.bind (run row11394Orientation.signs 4 0x6072708195ba87b5))).map Grid.toRows)
private def box11394_12_gram21_run0 : Option (Grid 12) := box11394_12_gram21_run0Rows.map Grid.ofRows
private theorem box11394_12_gram21_run0_eq : (box11394_12_gram15_right.bind (run row11394Orientation.signs 4 0x6072708195ba87b5)) = box11394_12_gram21_run0 := by decide +kernel

private theorem box11394_12_gram21_run : box11394_12_gram15_right.bind (run row11394Orientation.signs 4 0x6072708195ba87b5) = box11394_12_gram21_run0 :=
  box11394_12_gram21_run0_eq

private def box11394_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram21_run0 0 0 5 10 (44459595762763) false).map Grid.toRows)
private def box11394_12_gram21_left : Option (Grid 12) := box11394_12_gram21_leftRows.map Grid.ofRows
private theorem box11394_12_gram21_left_eq : splitChild? row11394Orientation.signs box11394_12_gram21_run0 0 0 5 10 (44459595762763) false = box11394_12_gram21_left := by decide +kernel

private def box11394_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram21_run0 0 0 5 10 (44459595762763) true).map Grid.toRows)
private def box11394_12_gram21_right : Option (Grid 12) := box11394_12_gram21_rightRows.map Grid.ofRows
private theorem box11394_12_gram21_right_eq : splitChild? row11394Orientation.signs box11394_12_gram21_run0 0 0 5 10 (44459595762763) true = box11394_12_gram21_right := by decide +kernel

private def box11394_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram21_left.bind (run row11394Orientation.signs 19 0x9862865292808296928686a59254905482734253506298ba95ba65ba53a8b8a598a587a582a5))).map Grid.toRows)
private def box11394_12_gram22_run0 : Option (Grid 12) := box11394_12_gram22_run0Rows.map Grid.ofRows
private theorem box11394_12_gram22_run0_eq : (box11394_12_gram21_left.bind (run row11394Orientation.signs 19 0x9862865292808296928686a59254905482734253506298ba95ba65ba53a8b8a598a587a582a5)) = box11394_12_gram22_run0 := by decide +kernel

private theorem box11394_12_gram22_run : box11394_12_gram21_left.bind (run row11394Orientation.signs 19 0x9862865292808296928686a59254905482734253506298ba95ba65ba53a8b8a598a587a582a5) = box11394_12_gram22_run0 :=
  box11394_12_gram22_run0_eq

def box11394_12_gram22 : Tree 12 := .close 19 0x9862865292808296928686a59254905482734253506298ba95ba65ba53a8b8a598a587a582a5
private theorem box11394_12_gram22_checked : box11394_12_gram22.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box11394_12_gram22_run (by decide +kernel)

private def box11394_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram21_right.bind (run row11394Orientation.signs 29 0x765476926592976264ba92ba76b9a4b9b2a6b496a29697649254645264ba92ba42a7b27697b5a4b574b564b576a592a5b495a26595ba65baa7b5))).map Grid.toRows)
private def box11394_12_gram23_run0 : Option (Grid 12) := box11394_12_gram23_run0Rows.map Grid.ofRows
private theorem box11394_12_gram23_run0_eq : (box11394_12_gram21_right.bind (run row11394Orientation.signs 29 0x765476926592976264ba92ba76b9a4b9b2a6b496a29697649254645264ba92ba42a7b27697b5a4b574b564b576a592a5b495a26595ba65baa7b5)) = box11394_12_gram23_run0 := by decide +kernel

private theorem box11394_12_gram23_run : box11394_12_gram21_right.bind (run row11394Orientation.signs 29 0x765476926592976264ba92ba76b9a4b9b2a6b496a29697649254645264ba92ba42a7b27697b5a4b574b564b576a592a5b495a26595ba65baa7b5) = box11394_12_gram23_run0 :=
  box11394_12_gram23_run0_eq

def box11394_12_gram23 : Tree 12 := .close 29 0x765476926592976264ba92ba76b9a4b9b2a6b496a29697649254645264ba92ba42a7b27697b5a4b574b564b576a592a5b495a26595ba65baa7b5
private theorem box11394_12_gram23_checked : box11394_12_gram23.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box11394_12_gram23_run (by decide +kernel)

def box11394_12_gram21 : Tree 12 := .split 4 0x6072708195ba87b5 5 10 (44459595762763) box11394_12_gram22 box11394_12_gram23
private theorem box11394_12_gram21_checked : box11394_12_gram21.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box11394_12_gram21_run box11394_12_gram21_left_eq box11394_12_gram21_right_eq box11394_12_gram22_checked box11394_12_gram23_checked

def box11394_12_gram15 : Tree 12 := .split 0 0x0 5 11 (-80373959115937) box11394_12_gram16 box11394_12_gram21
private theorem box11394_12_gram15_checked : box11394_12_gram15.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box11394_12_gram15_run box11394_12_gram15_left_eq box11394_12_gram15_right_eq box11394_12_gram16_checked box11394_12_gram21_checked

private def box11394_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram14_right.bind (run row11394Orientation.signs 3 0x2130327074a5))).map Grid.toRows)
private def box11394_12_gram24_run0 : Option (Grid 12) := box11394_12_gram24_run0Rows.map Grid.ofRows
private theorem box11394_12_gram24_run0_eq : (box11394_12_gram14_right.bind (run row11394Orientation.signs 3 0x2130327074a5)) = box11394_12_gram24_run0 := by decide +kernel

private theorem box11394_12_gram24_run : box11394_12_gram14_right.bind (run row11394Orientation.signs 3 0x2130327074a5) = box11394_12_gram24_run0 :=
  box11394_12_gram24_run0_eq

private def box11394_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram24_run0 0 0 5 11 (-80373959115937) false).map Grid.toRows)
private def box11394_12_gram24_left : Option (Grid 12) := box11394_12_gram24_leftRows.map Grid.ofRows
private theorem box11394_12_gram24_left_eq : splitChild? row11394Orientation.signs box11394_12_gram24_run0 0 0 5 11 (-80373959115937) false = box11394_12_gram24_left := by decide +kernel

private def box11394_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram24_run0 0 0 5 11 (-80373959115937) true).map Grid.toRows)
private def box11394_12_gram24_right : Option (Grid 12) := box11394_12_gram24_rightRows.map Grid.ofRows
private theorem box11394_12_gram24_right_eq : splitChild? row11394Orientation.signs box11394_12_gram24_run0 0 0 5 11 (-80373959115937) true = box11394_12_gram24_right := by decide +kernel

private def box11394_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram24_left.bind (run row11394Orientation.signs 32 0xb84282b121304210321042baa4b9b4a921b8a2b6b2a682a5a274b1548143b482a472b17240318170213043204210a4b9b4a942b8a2b6b2a6b4a574a582a5a274a47270323241403121304320421042a751a7a2b6b2a674b5a27432414031213043204210b4a942a73241403121304320a2b6b2a63241403121304320a4b9b4a942a774b53241403121304320a4b9b4a942a73241403121304320a4b9b4a942a7a2b6b2a674b5b1a5a1723241403121304320a4b9b4a942a7a2b6b2a674b5324140314320a4b9b4a942a7a2b6b2a674b5a4b9b4a9a2b6b2a687b5a4b5a2b582b5b4a5))).map Grid.toRows)
private def box11394_12_gram25_run0 : Option (Grid 12) := box11394_12_gram25_run0Rows.map Grid.ofRows
private theorem box11394_12_gram25_run0_eq : (box11394_12_gram24_left.bind (run row11394Orientation.signs 32 0xb84282b121304210321042baa4b9b4a921b8a2b6b2a682a5a274b1548143b482a472b17240318170213043204210a4b9b4a942b8a2b6b2a6b4a574a582a5a274a47270323241403121304320421042a751a7a2b6b2a674b5a27432414031213043204210b4a942a73241403121304320a2b6b2a63241403121304320a4b9b4a942a774b53241403121304320a4b9b4a942a73241403121304320a4b9b4a942a7a2b6b2a674b5b1a5a1723241403121304320a4b9b4a942a7a2b6b2a674b5324140314320a4b9b4a942a7a2b6b2a674b5a4b9b4a9a2b6b2a687b5a4b5a2b582b5b4a5)) = box11394_12_gram25_run0 := by decide +kernel

private def box11394_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram25_run0.bind (run row11394Orientation.signs 32 0xb84282b121304210321042baa4b9b4a921b8a2b6b2a682a5a274b1548143b482a472b17240318170213043204210a4b9b4a942b8a2b6b2a6b4a574a582a5a274a47270323241403121304320421042a751a7a2b6b2a674b5a27432414031213043204210b4a942a73241403121304320a2b6b2a63241403121304320a4b9b4a942a774b53241403121304320a4b9b4a942a73241403121304320a4b9b4a942a7a2b6))).map Grid.toRows)
private def box11394_12_gram25_run32 : Option (Grid 12) := box11394_12_gram25_run32Rows.map Grid.ofRows
private theorem box11394_12_gram25_run32_eq : (box11394_12_gram25_run0.bind (run row11394Orientation.signs 32 0xb84282b121304210321042baa4b9b4a921b8a2b6b2a682a5a274b1548143b482a472b17240318170213043204210a4b9b4a942b8a2b6b2a6b4a574a582a5a274a47270323241403121304320421042a751a7a2b6b2a674b5a27432414031213043204210b4a942a73241403121304320a2b6b2a63241403121304320a4b9b4a942a774b53241403121304320a4b9b4a942a73241403121304320a4b9b4a942a7a2b6)) = box11394_12_gram25_run32 := by decide +kernel

private def box11394_12_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram25_run32.bind (run row11394Orientation.signs 32 0xb84282b121304210321042baa4b9b4a921b8a2b6b2a682a5a274b1548143b482a472b17240318170213043204210a4b9b4a942b8a2b6b2a6b4a574a582a5a274a47270323241403121304320421042a751a7a2b6b2a674b5a2743241403121304320))).map Grid.toRows)
private def box11394_12_gram25_run64 : Option (Grid 12) := box11394_12_gram25_run64Rows.map Grid.ofRows
private theorem box11394_12_gram25_run64_eq : (box11394_12_gram25_run32.bind (run row11394Orientation.signs 32 0xb84282b121304210321042baa4b9b4a921b8a2b6b2a682a5a274b1548143b482a472b17240318170213043204210a4b9b4a942b8a2b6b2a6b4a574a582a5a274a47270323241403121304320421042a751a7a2b6b2a674b5a2743241403121304320)) = box11394_12_gram25_run64 := by decide +kernel

private def box11394_12_gram25_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram25_run64.bind (run row11394Orientation.signs 17 0xb84282b121304210321042baa4b9b4a921b8a2b6b2a682a5a274b1548143b482a472))).map Grid.toRows)
private def box11394_12_gram25_run96 : Option (Grid 12) := box11394_12_gram25_run96Rows.map Grid.ofRows
private theorem box11394_12_gram25_run96_eq : (box11394_12_gram25_run64.bind (run row11394Orientation.signs 17 0xb84282b121304210321042baa4b9b4a921b8a2b6b2a682a5a274b1548143b482a472)) = box11394_12_gram25_run96 := by decide +kernel

private theorem box11394_12_gram25_run : box11394_12_gram24_left.bind (run row11394Orientation.signs 113 0xb84282b121304210321042baa4b9b4a921b8a2b6b2a682a5a274b1548143b482a472b17240318170213043204210a4b9b4a942b8a2b6b2a6b4a574a582a5a274a47270323241403121304320421042a751a7a2b6b2a674b5a27432414031213043204210b4a942a73241403121304320a2b6b2a63241403121304320a4b9b4a942a774b53241403121304320a4b9b4a942a73241403121304320a4b9b4a942a7a2b6b2a674b5b1a5a1723241403121304320a4b9b4a942a7a2b6b2a674b5324140314320a4b9b4a942a7a2b6b2a674b5a4b9b4a9a2b6b2a687b5a4b5a2b582b5b4a5) = box11394_12_gram25_run96 :=
  run_from_eq row11394Orientation.signs 32 81 0xb84282b121304210321042baa4b9b4a921b8a2b6b2a682a5a274b1548143b482a472b17240318170213043204210a4b9b4a942b8a2b6b2a6b4a574a582a5a274a47270323241403121304320421042a751a7a2b6b2a674b5a27432414031213043204210b4a942a73241403121304320a2b6b2a63241403121304320a4b9b4a942a774b53241403121304320a4b9b4a942a73241403121304320a4b9b4a942a7a2b6b2a674b5b1a5a1723241403121304320a4b9b4a942a7a2b6b2a674b5324140314320a4b9b4a942a7a2b6b2a674b5a4b9b4a9a2b6b2a687b5a4b5a2b582b5b4a5 box11394_12_gram25_run0_eq (run_from_eq row11394Orientation.signs 32 49 0xb84282b121304210321042baa4b9b4a921b8a2b6b2a682a5a274b1548143b482a472b17240318170213043204210a4b9b4a942b8a2b6b2a6b4a574a582a5a274a47270323241403121304320421042a751a7a2b6b2a674b5a27432414031213043204210b4a942a73241403121304320a2b6b2a63241403121304320a4b9b4a942a774b53241403121304320a4b9b4a942a73241403121304320a4b9b4a942a7a2b6 box11394_12_gram25_run32_eq (run_from_eq row11394Orientation.signs 32 17 0xb84282b121304210321042baa4b9b4a921b8a2b6b2a682a5a274b1548143b482a472b17240318170213043204210a4b9b4a942b8a2b6b2a6b4a574a582a5a274a47270323241403121304320421042a751a7a2b6b2a674b5a2743241403121304320 box11394_12_gram25_run64_eq (box11394_12_gram25_run96_eq)))

def box11394_12_gram25 : Tree 12 := .close 113 0xb84282b121304210321042baa4b9b4a921b8a2b6b2a682a5a274b1548143b482a472b17240318170213043204210a4b9b4a942b8a2b6b2a6b4a574a582a5a274a47270323241403121304320421042a751a7a2b6b2a674b5a27432414031213043204210b4a942a73241403121304320a2b6b2a63241403121304320a4b9b4a942a774b53241403121304320a4b9b4a942a73241403121304320a4b9b4a942a7a2b6b2a674b5b1a5a1723241403121304320a4b9b4a942a7a2b6b2a674b5324140314320a4b9b4a942a7a2b6b2a674b5a4b9b4a9a2b6b2a687b5a4b5a2b582b5b4a5
private theorem box11394_12_gram25_checked : box11394_12_gram25.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box11394_12_gram25_run (by decide +kernel)

private def box11394_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram24_right.bind (run row11394Orientation.signs 1 0x74b5))).map Grid.toRows)
private def box11394_12_gram26_run0 : Option (Grid 12) := box11394_12_gram26_run0Rows.map Grid.ofRows
private theorem box11394_12_gram26_run0_eq : (box11394_12_gram24_right.bind (run row11394Orientation.signs 1 0x74b5)) = box11394_12_gram26_run0 := by decide +kernel

private theorem box11394_12_gram26_run : box11394_12_gram24_right.bind (run row11394Orientation.signs 1 0x74b5) = box11394_12_gram26_run0 :=
  box11394_12_gram26_run0_eq

private def box11394_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram26_run0 0 0 5 10 (80202464319373) false).map Grid.toRows)
private def box11394_12_gram26_left : Option (Grid 12) := box11394_12_gram26_leftRows.map Grid.ofRows
private theorem box11394_12_gram26_left_eq : splitChild? row11394Orientation.signs box11394_12_gram26_run0 0 0 5 10 (80202464319373) false = box11394_12_gram26_left := by decide +kernel

private def box11394_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram26_run0 0 0 5 10 (80202464319373) true).map Grid.toRows)
private def box11394_12_gram26_right : Option (Grid 12) := box11394_12_gram26_rightRows.map Grid.ofRows
private theorem box11394_12_gram26_right_eq : splitChild? row11394Orientation.signs box11394_12_gram26_run0 0 0 5 10 (80202464319373) true = box11394_12_gram26_right := by decide +kernel

private def box11394_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram26_left.bind (run row11394Orientation.signs 3 0xa26595ba65ba))).map Grid.toRows)
private def box11394_12_gram27_run0 : Option (Grid 12) := box11394_12_gram27_run0Rows.map Grid.ofRows
private theorem box11394_12_gram27_run0_eq : (box11394_12_gram26_left.bind (run row11394Orientation.signs 3 0xa26595ba65ba)) = box11394_12_gram27_run0 := by decide +kernel

private theorem box11394_12_gram27_run : box11394_12_gram26_left.bind (run row11394Orientation.signs 3 0xa26595ba65ba) = box11394_12_gram27_run0 :=
  box11394_12_gram27_run0_eq

private def box11394_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram27_run0 0 0 5 11 (-71409659510691) false).map Grid.toRows)
private def box11394_12_gram27_left : Option (Grid 12) := box11394_12_gram27_leftRows.map Grid.ofRows
private theorem box11394_12_gram27_left_eq : splitChild? row11394Orientation.signs box11394_12_gram27_run0 0 0 5 11 (-71409659510691) false = box11394_12_gram27_left := by decide +kernel

private def box11394_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram27_run0 0 0 5 11 (-71409659510691) true).map Grid.toRows)
private def box11394_12_gram27_right : Option (Grid 12) := box11394_12_gram27_rightRows.map Grid.ofRows
private theorem box11394_12_gram27_right_eq : splitChild? row11394Orientation.signs box11394_12_gram27_run0 0 0 5 11 (-71409659510691) true = box11394_12_gram27_right := by decide +kernel

private def box11394_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram27_left.bind (run row11394Orientation.signs 13 0x9564645295ba65ba42a76497a7b597b576b5a4b574b564b5b495))).map Grid.toRows)
private def box11394_12_gram28_run0 : Option (Grid 12) := box11394_12_gram28_run0Rows.map Grid.ofRows
private theorem box11394_12_gram28_run0_eq : (box11394_12_gram27_left.bind (run row11394Orientation.signs 13 0x9564645295ba65ba42a76497a7b597b576b5a4b574b564b5b495)) = box11394_12_gram28_run0 := by decide +kernel

private theorem box11394_12_gram28_run : box11394_12_gram27_left.bind (run row11394Orientation.signs 13 0x9564645295ba65ba42a76497a7b597b576b5a4b574b564b5b495) = box11394_12_gram28_run0 :=
  box11394_12_gram28_run0_eq

def box11394_12_gram28 : Tree 12 := .close 13 0x9564645295ba65ba42a76497a7b597b576b5a4b574b564b5b495
private theorem box11394_12_gram28_checked : box11394_12_gram28.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram27_left = true :=
  Tree.checkToFrom_close_eq box11394_12_gram28_run (by decide +kernel)

private def box11394_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram27_right.bind (run row11394Orientation.signs 14 0x76949764645265ba64ba76b942a7a7b597b576b5a4b574b564b5b495))).map Grid.toRows)
private def box11394_12_gram29_run0 : Option (Grid 12) := box11394_12_gram29_run0Rows.map Grid.ofRows
private theorem box11394_12_gram29_run0_eq : (box11394_12_gram27_right.bind (run row11394Orientation.signs 14 0x76949764645265ba64ba76b942a7a7b597b576b5a4b574b564b5b495)) = box11394_12_gram29_run0 := by decide +kernel

private theorem box11394_12_gram29_run : box11394_12_gram27_right.bind (run row11394Orientation.signs 14 0x76949764645265ba64ba76b942a7a7b597b576b5a4b574b564b5b495) = box11394_12_gram29_run0 :=
  box11394_12_gram29_run0_eq

def box11394_12_gram29 : Tree 12 := .close 14 0x76949764645265ba64ba76b942a7a7b597b576b5a4b574b564b5b495
private theorem box11394_12_gram29_checked : box11394_12_gram29.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box11394_12_gram29_run (by decide +kernel)

def box11394_12_gram27 : Tree 12 := .split 3 0xa26595ba65ba 5 11 (-71409659510691) box11394_12_gram28 box11394_12_gram29
private theorem box11394_12_gram27_checked : box11394_12_gram27.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram26_left = true :=
  Tree.checkToFrom_split_eq box11394_12_gram27_run box11394_12_gram27_left_eq box11394_12_gram27_right_eq box11394_12_gram28_checked box11394_12_gram29_checked

private def box11394_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram26_right.bind (run row11394Orientation.signs 21 0x52969265659495649254645295ba65ba64ba92baa4b9b4a964a942b892b6b2a6a2b5b8a5b4a582a5a475))).map Grid.toRows)
private def box11394_12_gram30_run0 : Option (Grid 12) := box11394_12_gram30_run0Rows.map Grid.ofRows
private theorem box11394_12_gram30_run0_eq : (box11394_12_gram26_right.bind (run row11394Orientation.signs 21 0x52969265659495649254645295ba65ba64ba92baa4b9b4a964a942b892b6b2a6a2b5b8a5b4a582a5a475)) = box11394_12_gram30_run0 := by decide +kernel

private theorem box11394_12_gram30_run : box11394_12_gram26_right.bind (run row11394Orientation.signs 21 0x52969265659495649254645295ba65ba64ba92baa4b9b4a964a942b892b6b2a6a2b5b8a5b4a582a5a475) = box11394_12_gram30_run0 :=
  box11394_12_gram30_run0_eq

def box11394_12_gram30 : Tree 12 := .close 21 0x52969265659495649254645295ba65ba64ba92baa4b9b4a964a942b892b6b2a6a2b5b8a5b4a582a5a475
private theorem box11394_12_gram30_checked : box11394_12_gram30.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box11394_12_gram30_run (by decide +kernel)

def box11394_12_gram26 : Tree 12 := .split 1 0x74b5 5 10 (80202464319373) box11394_12_gram27 box11394_12_gram30
private theorem box11394_12_gram26_checked : box11394_12_gram26.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box11394_12_gram26_run box11394_12_gram26_left_eq box11394_12_gram26_right_eq box11394_12_gram27_checked box11394_12_gram30_checked

def box11394_12_gram24 : Tree 12 := .split 3 0x2130327074a5 5 11 (-80373959115937) box11394_12_gram25 box11394_12_gram26
private theorem box11394_12_gram24_checked : box11394_12_gram24.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box11394_12_gram24_run box11394_12_gram24_left_eq box11394_12_gram24_right_eq box11394_12_gram25_checked box11394_12_gram26_checked

def box11394_12_gram14 : Tree 12 := .split 0 0x0 5 10 (62331030041068) box11394_12_gram15 box11394_12_gram24
private theorem box11394_12_gram14_checked : box11394_12_gram14.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box11394_12_gram14_run box11394_12_gram14_left_eq box11394_12_gram14_right_eq box11394_12_gram15_checked box11394_12_gram24_checked

private def box11394_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram13_right.bind (run row11394Orientation.signs 1 0x8750))).map Grid.toRows)
private def box11394_12_gram31_run0 : Option (Grid 12) := box11394_12_gram31_run0Rows.map Grid.ofRows
private theorem box11394_12_gram31_run0_eq : (box11394_12_gram13_right.bind (run row11394Orientation.signs 1 0x8750)) = box11394_12_gram31_run0 := by decide +kernel

private theorem box11394_12_gram31_run : box11394_12_gram13_right.bind (run row11394Orientation.signs 1 0x8750) = box11394_12_gram31_run0 :=
  box11394_12_gram31_run0_eq

private def box11394_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram31_run0 0 0 5 10 (62331030041068) false).map Grid.toRows)
private def box11394_12_gram31_left : Option (Grid 12) := box11394_12_gram31_leftRows.map Grid.ofRows
private theorem box11394_12_gram31_left_eq : splitChild? row11394Orientation.signs box11394_12_gram31_run0 0 0 5 10 (62331030041068) false = box11394_12_gram31_left := by decide +kernel

private def box11394_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram31_run0 0 0 5 10 (62331030041068) true).map Grid.toRows)
private def box11394_12_gram31_right : Option (Grid 12) := box11394_12_gram31_rightRows.map Grid.ofRows
private theorem box11394_12_gram31_right_eq : splitChild? row11394Orientation.signs box11394_12_gram31_run0 0 0 5 10 (62331030041068) true = box11394_12_gram31_right := by decide +kernel

private def box11394_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram31_left.bind (run row11394Orientation.signs 22 0xa2b6b27676b997b59580905495809054506295809054607250627081607276528732708195ba65ba87a582a5))).map Grid.toRows)
private def box11394_12_gram32_run0 : Option (Grid 12) := box11394_12_gram32_run0Rows.map Grid.ofRows
private theorem box11394_12_gram32_run0_eq : (box11394_12_gram31_left.bind (run row11394Orientation.signs 22 0xa2b6b27676b997b59580905495809054506295809054607250627081607276528732708195ba65ba87a582a5)) = box11394_12_gram32_run0 := by decide +kernel

private theorem box11394_12_gram32_run : box11394_12_gram31_left.bind (run row11394Orientation.signs 22 0xa2b6b27676b997b59580905495809054506295809054607250627081607276528732708195ba65ba87a582a5) = box11394_12_gram32_run0 :=
  box11394_12_gram32_run0_eq

private def box11394_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram32_run0 0 0 5 11 (-44516760694951) false).map Grid.toRows)
private def box11394_12_gram32_left : Option (Grid 12) := box11394_12_gram32_leftRows.map Grid.ofRows
private theorem box11394_12_gram32_left_eq : splitChild? row11394Orientation.signs box11394_12_gram32_run0 0 0 5 11 (-44516760694951) false = box11394_12_gram32_left := by decide +kernel

private def box11394_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram32_run0 0 0 5 11 (-44516760694951) true).map Grid.toRows)
private def box11394_12_gram32_right : Option (Grid 12) := box11394_12_gram32_rightRows.map Grid.ofRows
private theorem box11394_12_gram32_right_eq : splitChild? row11394Orientation.signs box11394_12_gram32_run0 0 0 5 11 (-44516760694951) true = box11394_12_gram32_right := by decide +kernel

private def box11394_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram32_left.bind (run row11394Orientation.signs 25 0xa276b495827395803270985076b9a4b9b27697b5b4959054703295803270905450627032327076b96072708195ba97b587b5))).map Grid.toRows)
private def box11394_12_gram33_run0 : Option (Grid 12) := box11394_12_gram33_run0Rows.map Grid.ofRows
private theorem box11394_12_gram33_run0_eq : (box11394_12_gram32_left.bind (run row11394Orientation.signs 25 0xa276b495827395803270985076b9a4b9b27697b5b4959054703295803270905450627032327076b96072708195ba97b587b5)) = box11394_12_gram33_run0 := by decide +kernel

private theorem box11394_12_gram33_run : box11394_12_gram32_left.bind (run row11394Orientation.signs 25 0xa276b495827395803270985076b9a4b9b27697b5b4959054703295803270905450627032327076b96072708195ba97b587b5) = box11394_12_gram33_run0 :=
  box11394_12_gram33_run0_eq

private def box11394_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram33_run0 0 0 5 10 (44459595762763) false).map Grid.toRows)
private def box11394_12_gram33_left : Option (Grid 12) := box11394_12_gram33_leftRows.map Grid.ofRows
private theorem box11394_12_gram33_left_eq : splitChild? row11394Orientation.signs box11394_12_gram33_run0 0 0 5 10 (44459595762763) false = box11394_12_gram33_left := by decide +kernel

private def box11394_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram33_run0 0 0 5 10 (44459595762763) true).map Grid.toRows)
private def box11394_12_gram33_right : Option (Grid 12) := box11394_12_gram33_rightRows.map Grid.ofRows
private theorem box11394_12_gram33_right_eq : splitChild? row11394Orientation.signs box11394_12_gram33_run0 0 0 5 10 (44459595762763) true = box11394_12_gram33_right := by decide +kernel

private def box11394_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram33_left.bind (run row11394Orientation.signs 17 0x9864645298ba86ba65ba64baa4b964b9b4a942b8b49898a6a4b5b8a586a582a565a2))).map Grid.toRows)
private def box11394_12_gram34_run0 : Option (Grid 12) := box11394_12_gram34_run0Rows.map Grid.ofRows
private theorem box11394_12_gram34_run0_eq : (box11394_12_gram33_left.bind (run row11394Orientation.signs 17 0x9864645298ba86ba65ba64baa4b964b9b4a942b8b49898a6a4b5b8a586a582a565a2)) = box11394_12_gram34_run0 := by decide +kernel

private theorem box11394_12_gram34_run : box11394_12_gram33_left.bind (run row11394Orientation.signs 17 0x9864645298ba86ba65ba64baa4b964b9b4a942b8b49898a6a4b5b8a586a582a565a2) = box11394_12_gram34_run0 :=
  box11394_12_gram34_run0_eq

def box11394_12_gram34 : Tree 12 := .close 17 0x9864645298ba86ba65ba64baa4b964b9b4a942b8b49898a6a4b5b8a586a582a565a2
private theorem box11394_12_gram34_checked : box11394_12_gram34.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box11394_12_gram34_run (by decide +kernel)

private def box11394_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram33_right.bind (run row11394Orientation.signs 17 0x82968694986492546452985064baa4b942b864b586a582a5b495a265905495ba65ba))).map Grid.toRows)
private def box11394_12_gram35_run0 : Option (Grid 12) := box11394_12_gram35_run0Rows.map Grid.ofRows
private theorem box11394_12_gram35_run0_eq : (box11394_12_gram33_right.bind (run row11394Orientation.signs 17 0x82968694986492546452985064baa4b942b864b586a582a5b495a265905495ba65ba)) = box11394_12_gram35_run0 := by decide +kernel

private theorem box11394_12_gram35_run : box11394_12_gram33_right.bind (run row11394Orientation.signs 17 0x82968694986492546452985064baa4b942b864b586a582a5b495a265905495ba65ba) = box11394_12_gram35_run0 :=
  box11394_12_gram35_run0_eq

def box11394_12_gram35 : Tree 12 := .close 17 0x82968694986492546452985064baa4b942b864b586a582a5b495a265905495ba65ba
private theorem box11394_12_gram35_checked : box11394_12_gram35.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box11394_12_gram35_run (by decide +kernel)

def box11394_12_gram33 : Tree 12 := .split 25 0xa276b495827395803270985076b9a4b9b27697b5b4959054703295803270905450627032327076b96072708195ba97b587b5 5 10 (44459595762763) box11394_12_gram34 box11394_12_gram35
private theorem box11394_12_gram33_checked : box11394_12_gram33.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram32_left = true :=
  Tree.checkToFrom_split_eq box11394_12_gram33_run box11394_12_gram33_left_eq box11394_12_gram33_right_eq box11394_12_gram34_checked box11394_12_gram35_checked

private def box11394_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram32_right.bind (run row11394Orientation.signs 24 0x706576926592976292bab2a6a29672969286a27698b586a592859254425376ba95ba65ba95b753b7a7b597b582b5b2a5))).map Grid.toRows)
private def box11394_12_gram36_run0 : Option (Grid 12) := box11394_12_gram36_run0Rows.map Grid.ofRows
private theorem box11394_12_gram36_run0_eq : (box11394_12_gram32_right.bind (run row11394Orientation.signs 24 0x706576926592976292bab2a6a29672969286a27698b586a592859254425376ba95ba65ba95b753b7a7b597b582b5b2a5)) = box11394_12_gram36_run0 := by decide +kernel

private theorem box11394_12_gram36_run : box11394_12_gram32_right.bind (run row11394Orientation.signs 24 0x706576926592976292bab2a6a29672969286a27698b586a592859254425376ba95ba65ba95b753b7a7b597b582b5b2a5) = box11394_12_gram36_run0 :=
  box11394_12_gram36_run0_eq

def box11394_12_gram36 : Tree 12 := .close 24 0x706576926592976292bab2a6a29672969286a27698b586a592859254425376ba95ba65ba95b753b7a7b597b582b5b2a5
private theorem box11394_12_gram36_checked : box11394_12_gram36.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box11394_12_gram36_run (by decide +kernel)

def box11394_12_gram32 : Tree 12 := .split 22 0xa2b6b27676b997b59580905495809054506295809054607250627081607276528732708195ba65ba87a582a5 5 11 (-44516760694951) box11394_12_gram33 box11394_12_gram36
private theorem box11394_12_gram32_checked : box11394_12_gram32.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram31_left = true :=
  Tree.checkToFrom_split_eq box11394_12_gram32_run box11394_12_gram32_left_eq box11394_12_gram32_right_eq box11394_12_gram33_checked box11394_12_gram36_checked

private def box11394_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram31_right.bind (run row11394Orientation.signs 2 0x425353a7))).map Grid.toRows)
private def box11394_12_gram37_run0 : Option (Grid 12) := box11394_12_gram37_run0Rows.map Grid.ofRows
private theorem box11394_12_gram37_run0_eq : (box11394_12_gram31_right.bind (run row11394Orientation.signs 2 0x425353a7)) = box11394_12_gram37_run0 := by decide +kernel

private theorem box11394_12_gram37_run : box11394_12_gram31_right.bind (run row11394Orientation.signs 2 0x425353a7) = box11394_12_gram37_run0 :=
  box11394_12_gram37_run0_eq

private def box11394_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram37_run0 0 0 5 11 (-44516760694951) false).map Grid.toRows)
private def box11394_12_gram37_left : Option (Grid 12) := box11394_12_gram37_leftRows.map Grid.ofRows
private theorem box11394_12_gram37_left_eq : splitChild? row11394Orientation.signs box11394_12_gram37_run0 0 0 5 11 (-44516760694951) false = box11394_12_gram37_left := by decide +kernel

private def box11394_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram37_run0 0 0 5 11 (-44516760694951) true).map Grid.toRows)
private def box11394_12_gram37_right : Option (Grid 12) := box11394_12_gram37_rightRows.map Grid.ofRows
private theorem box11394_12_gram37_right_eq : splitChild? row11394Orientation.signs box11394_12_gram37_run0 0 0 5 11 (-44516760694951) true = box11394_12_gram37_right := by decide +kernel

private def box11394_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram37_left.bind (run row11394Orientation.signs 1 0x82b5))).map Grid.toRows)
private def box11394_12_gram38_run0 : Option (Grid 12) := box11394_12_gram38_run0Rows.map Grid.ofRows
private theorem box11394_12_gram38_run0_eq : (box11394_12_gram37_left.bind (run row11394Orientation.signs 1 0x82b5)) = box11394_12_gram38_run0 := by decide +kernel

private theorem box11394_12_gram38_run : box11394_12_gram37_left.bind (run row11394Orientation.signs 1 0x82b5) = box11394_12_gram38_run0 :=
  box11394_12_gram38_run0_eq

private def box11394_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram38_run0 0 0 5 10 (80202464319373) false).map Grid.toRows)
private def box11394_12_gram38_left : Option (Grid 12) := box11394_12_gram38_leftRows.map Grid.ofRows
private theorem box11394_12_gram38_left_eq : splitChild? row11394Orientation.signs box11394_12_gram38_run0 0 0 5 10 (80202464319373) false = box11394_12_gram38_left := by decide +kernel

private def box11394_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram38_run0 0 0 5 10 (80202464319373) true).map Grid.toRows)
private def box11394_12_gram38_right : Option (Grid 12) := box11394_12_gram38_rightRows.map Grid.ofRows
private theorem box11394_12_gram38_right_eq : splitChild? row11394Orientation.signs box11394_12_gram38_run0 0 0 5 10 (80202464319373) true = box11394_12_gram38_right := by decide +kernel

private def box11394_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram38_left.bind (run row11394Orientation.signs 16 0x70657692659292bab2a6a296928698b597b586a592a582a5a265925495ba65ba))).map Grid.toRows)
private def box11394_12_gram39_run0 : Option (Grid 12) := box11394_12_gram39_run0Rows.map Grid.ofRows
private theorem box11394_12_gram39_run0_eq : (box11394_12_gram38_left.bind (run row11394Orientation.signs 16 0x70657692659292bab2a6a296928698b597b586a592a582a5a265925495ba65ba)) = box11394_12_gram39_run0 := by decide +kernel

private theorem box11394_12_gram39_run : box11394_12_gram38_left.bind (run row11394Orientation.signs 16 0x70657692659292bab2a6a296928698b597b586a592a582a5a265925495ba65ba) = box11394_12_gram39_run0 :=
  box11394_12_gram39_run0_eq

def box11394_12_gram39 : Tree 12 := .close 16 0x70657692659292bab2a6a296928698b597b586a592a582a5a265925495ba65ba
private theorem box11394_12_gram39_checked : box11394_12_gram39.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram38_left = true :=
  Tree.checkToFrom_close_eq box11394_12_gram39_run (by decide +kernel)

private def box11394_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram38_right.bind (run row11394Orientation.signs 24 0xb2a9b296a296928698b59254956292ba92b842b89285b27698b576b586a582a5b495a2659254425395ba65ba53a7b8a5))).map Grid.toRows)
private def box11394_12_gram40_run0 : Option (Grid 12) := box11394_12_gram40_run0Rows.map Grid.ofRows
private theorem box11394_12_gram40_run0_eq : (box11394_12_gram38_right.bind (run row11394Orientation.signs 24 0xb2a9b296a296928698b59254956292ba92b842b89285b27698b576b586a582a5b495a2659254425395ba65ba53a7b8a5)) = box11394_12_gram40_run0 := by decide +kernel

private theorem box11394_12_gram40_run : box11394_12_gram38_right.bind (run row11394Orientation.signs 24 0xb2a9b296a296928698b59254956292ba92b842b89285b27698b576b586a582a5b495a2659254425395ba65ba53a7b8a5) = box11394_12_gram40_run0 :=
  box11394_12_gram40_run0_eq

def box11394_12_gram40 : Tree 12 := .close 24 0xb2a9b296a296928698b59254956292ba92b842b89285b27698b576b586a582a5b495a2659254425395ba65ba53a7b8a5
private theorem box11394_12_gram40_checked : box11394_12_gram40.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram38_right = true :=
  Tree.checkToFrom_close_eq box11394_12_gram40_run (by decide +kernel)

def box11394_12_gram38 : Tree 12 := .split 1 0x82b5 5 10 (80202464319373) box11394_12_gram39 box11394_12_gram40
private theorem box11394_12_gram38_checked : box11394_12_gram38.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram37_left = true :=
  Tree.checkToFrom_split_eq box11394_12_gram38_run box11394_12_gram38_left_eq box11394_12_gram38_right_eq box11394_12_gram39_checked box11394_12_gram40_checked

private def box11394_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram37_right.bind (run row11394Orientation.signs 13 0x2130a2763270875076b997b576b54253708195ba65ba53b787b5))).map Grid.toRows)
private def box11394_12_gram41_run0 : Option (Grid 12) := box11394_12_gram41_run0Rows.map Grid.ofRows
private theorem box11394_12_gram41_run0_eq : (box11394_12_gram37_right.bind (run row11394Orientation.signs 13 0x2130a2763270875076b997b576b54253708195ba65ba53b787b5)) = box11394_12_gram41_run0 := by decide +kernel

private theorem box11394_12_gram41_run : box11394_12_gram37_right.bind (run row11394Orientation.signs 13 0x2130a2763270875076b997b576b54253708195ba65ba53b787b5) = box11394_12_gram41_run0 :=
  box11394_12_gram41_run0_eq

private def box11394_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram41_run0 0 0 5 10 (80202464319373) false).map Grid.toRows)
private def box11394_12_gram41_left : Option (Grid 12) := box11394_12_gram41_leftRows.map Grid.ofRows
private theorem box11394_12_gram41_left_eq : splitChild? row11394Orientation.signs box11394_12_gram41_run0 0 0 5 10 (80202464319373) false = box11394_12_gram41_left := by decide +kernel

private def box11394_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram41_run0 0 0 5 10 (80202464319373) true).map Grid.toRows)
private def box11394_12_gram41_right : Option (Grid 12) := box11394_12_gram41_rightRows.map Grid.ofRows
private theorem box11394_12_gram41_right_eq : splitChild? row11394Orientation.signs box11394_12_gram41_run0 0 0 5 10 (80202464319373) true = box11394_12_gram41_right := by decide +kernel

private def box11394_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram41_left.bind (run row11394Orientation.signs 15 0xb2a992b7b296a2969286b27697b598a586a592a582a5a265925495ba65ba))).map Grid.toRows)
private def box11394_12_gram42_run0 : Option (Grid 12) := box11394_12_gram42_run0Rows.map Grid.ofRows
private theorem box11394_12_gram42_run0_eq : (box11394_12_gram41_left.bind (run row11394Orientation.signs 15 0xb2a992b7b296a2969286b27697b598a586a592a582a5a265925495ba65ba)) = box11394_12_gram42_run0 := by decide +kernel

private theorem box11394_12_gram42_run : box11394_12_gram41_left.bind (run row11394Orientation.signs 15 0xb2a992b7b296a2969286b27697b598a586a592a582a5a265925495ba65ba) = box11394_12_gram42_run0 :=
  box11394_12_gram42_run0_eq

def box11394_12_gram42 : Tree 12 := .close 15 0xb2a992b7b296a2969286b27697b598a586a592a582a5a265925495ba65ba
private theorem box11394_12_gram42_checked : box11394_12_gram42.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram41_left = true :=
  Tree.checkToFrom_close_eq box11394_12_gram42_run (by decide +kernel)

private def box11394_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram41_right.bind (run row11394Orientation.signs 17 0x829698b586a582a59285a26592548652827187212130321095ba65ba2187b8a582a5))).map Grid.toRows)
private def box11394_12_gram43_run0 : Option (Grid 12) := box11394_12_gram43_run0Rows.map Grid.ofRows
private theorem box11394_12_gram43_run0_eq : (box11394_12_gram41_right.bind (run row11394Orientation.signs 17 0x829698b586a582a59285a26592548652827187212130321095ba65ba2187b8a582a5)) = box11394_12_gram43_run0 := by decide +kernel

private theorem box11394_12_gram43_run : box11394_12_gram41_right.bind (run row11394Orientation.signs 17 0x829698b586a582a59285a26592548652827187212130321095ba65ba2187b8a582a5) = box11394_12_gram43_run0 :=
  box11394_12_gram43_run0_eq

def box11394_12_gram43 : Tree 12 := .close 17 0x829698b586a582a59285a26592548652827187212130321095ba65ba2187b8a582a5
private theorem box11394_12_gram43_checked : box11394_12_gram43.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box11394_12_gram43_run (by decide +kernel)

def box11394_12_gram41 : Tree 12 := .split 13 0x2130a2763270875076b997b576b54253708195ba65ba53b787b5 5 10 (80202464319373) box11394_12_gram42 box11394_12_gram43
private theorem box11394_12_gram41_checked : box11394_12_gram41.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram37_right = true :=
  Tree.checkToFrom_split_eq box11394_12_gram41_run box11394_12_gram41_left_eq box11394_12_gram41_right_eq box11394_12_gram42_checked box11394_12_gram43_checked

def box11394_12_gram37 : Tree 12 := .split 2 0x425353a7 5 11 (-44516760694951) box11394_12_gram38 box11394_12_gram41
private theorem box11394_12_gram37_checked : box11394_12_gram37.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram31_right = true :=
  Tree.checkToFrom_split_eq box11394_12_gram37_run box11394_12_gram37_left_eq box11394_12_gram37_right_eq box11394_12_gram38_checked box11394_12_gram41_checked

def box11394_12_gram31 : Tree 12 := .split 1 0x8750 5 10 (62331030041068) box11394_12_gram32 box11394_12_gram37
private theorem box11394_12_gram31_checked : box11394_12_gram31.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box11394_12_gram31_run box11394_12_gram31_left_eq box11394_12_gram31_right_eq box11394_12_gram32_checked box11394_12_gram37_checked

def box11394_12_gram13 : Tree 12 := .split 0 0x0 5 11 (-62445359905444) box11394_12_gram14 box11394_12_gram31
private theorem box11394_12_gram13_checked : box11394_12_gram13.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box11394_12_gram13_run box11394_12_gram13_left_eq box11394_12_gram13_right_eq box11394_12_gram14_checked box11394_12_gram31_checked

private def box11394_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram12_right.bind (run row11394Orientation.signs 20 0xa172324121303241213032412130324121303241213032412130324121308753425353a853a7a175))).map Grid.toRows)
private def box11394_12_gram44_run0 : Option (Grid 12) := box11394_12_gram44_run0Rows.map Grid.ofRows
private theorem box11394_12_gram44_run0_eq : (box11394_12_gram12_right.bind (run row11394Orientation.signs 20 0xa172324121303241213032412130324121303241213032412130324121308753425353a853a7a175)) = box11394_12_gram44_run0 := by decide +kernel

private theorem box11394_12_gram44_run : box11394_12_gram12_right.bind (run row11394Orientation.signs 20 0xa172324121303241213032412130324121303241213032412130324121308753425353a853a7a175) = box11394_12_gram44_run0 :=
  box11394_12_gram44_run0_eq

private def box11394_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram44_run0 0 0 5 11 (-62445359905444) false).map Grid.toRows)
private def box11394_12_gram44_left : Option (Grid 12) := box11394_12_gram44_leftRows.map Grid.ofRows
private theorem box11394_12_gram44_left_eq : splitChild? row11394Orientation.signs box11394_12_gram44_run0 0 0 5 11 (-62445359905444) false = box11394_12_gram44_left := by decide +kernel

private def box11394_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram44_run0 0 0 5 11 (-62445359905444) true).map Grid.toRows)
private def box11394_12_gram44_right : Option (Grid 12) := box11394_12_gram44_rightRows.map Grid.ofRows
private theorem box11394_12_gram44_right_eq : splitChild? row11394Orientation.signs box11394_12_gram44_run0 0 0 5 11 (-62445359905444) true = box11394_12_gram44_right := by decide +kernel

private def box11394_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram44_left.bind (run row11394Orientation.signs 30 0xb8212130321021b8b2a682a5b1948143a5b2b172915221304320321095ba92ba42baa4b9b4a951a721a7a2b692b6b2a6a4b5a2b5b4a5b1a5a5712130))).map Grid.toRows)
private def box11394_12_gram45_run0 : Option (Grid 12) := box11394_12_gram45_run0Rows.map Grid.ofRows
private theorem box11394_12_gram45_run0_eq : (box11394_12_gram44_left.bind (run row11394Orientation.signs 30 0xb8212130321021b8b2a682a5b1948143a5b2b172915221304320321095ba92ba42baa4b9b4a951a721a7a2b692b6b2a6a4b5a2b5b4a5b1a5a5712130)) = box11394_12_gram45_run0 := by decide +kernel

private theorem box11394_12_gram45_run : box11394_12_gram44_left.bind (run row11394Orientation.signs 30 0xb8212130321021b8b2a682a5b1948143a5b2b172915221304320321095ba92ba42baa4b9b4a951a721a7a2b692b6b2a6a4b5a2b5b4a5b1a5a5712130) = box11394_12_gram45_run0 :=
  box11394_12_gram45_run0_eq

def box11394_12_gram45 : Tree 12 := .close 30 0xb8212130321021b8b2a682a5b1948143a5b2b172915221304320321095ba92ba42baa4b9b4a951a721a7a2b692b6b2a6a4b5a2b5b4a5b1a5a5712130
private theorem box11394_12_gram45_checked : box11394_12_gram45.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box11394_12_gram45_run (by decide +kernel)

private def box11394_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram44_right.bind (run row11394Orientation.signs 1 0x87b5))).map Grid.toRows)
private def box11394_12_gram46_run0 : Option (Grid 12) := box11394_12_gram46_run0Rows.map Grid.ofRows
private theorem box11394_12_gram46_run0_eq : (box11394_12_gram44_right.bind (run row11394Orientation.signs 1 0x87b5)) = box11394_12_gram46_run0 := by decide +kernel

private theorem box11394_12_gram46_run : box11394_12_gram44_right.bind (run row11394Orientation.signs 1 0x87b5) = box11394_12_gram46_run0 :=
  box11394_12_gram46_run0_eq

private def box11394_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram46_run0 0 0 5 10 (132940121669252) false).map Grid.toRows)
private def box11394_12_gram46_left : Option (Grid 12) := box11394_12_gram46_leftRows.map Grid.ofRows
private theorem box11394_12_gram46_left_eq : splitChild? row11394Orientation.signs box11394_12_gram46_run0 0 0 5 10 (132940121669252) false = box11394_12_gram46_left := by decide +kernel

private def box11394_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram46_run0 0 0 5 10 (132940121669252) true).map Grid.toRows)
private def box11394_12_gram46_right : Option (Grid 12) := box11394_12_gram46_rightRows.map Grid.ofRows
private theorem box11394_12_gram46_right_eq : splitChild? row11394Orientation.signs box11394_12_gram46_run0 0 0 5 10 (132940121669252) true = box11394_12_gram46_right := by decide +kernel

private def box11394_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram46_left.bind (run row11394Orientation.signs 20 0x8143817221304320b1753241403121304320324140312130432051a782a5a1723241403121304320))).map Grid.toRows)
private def box11394_12_gram47_run0 : Option (Grid 12) := box11394_12_gram47_run0Rows.map Grid.ofRows
private theorem box11394_12_gram47_run0_eq : (box11394_12_gram46_left.bind (run row11394Orientation.signs 20 0x8143817221304320b1753241403121304320324140312130432051a782a5a1723241403121304320)) = box11394_12_gram47_run0 := by decide +kernel

private theorem box11394_12_gram47_run : box11394_12_gram46_left.bind (run row11394Orientation.signs 20 0x8143817221304320b1753241403121304320324140312130432051a782a5a1723241403121304320) = box11394_12_gram47_run0 :=
  box11394_12_gram47_run0_eq

private def box11394_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram47_run0 0 0 5 11 (-44516760694951) false).map Grid.toRows)
private def box11394_12_gram47_left : Option (Grid 12) := box11394_12_gram47_leftRows.map Grid.ofRows
private theorem box11394_12_gram47_left_eq : splitChild? row11394Orientation.signs box11394_12_gram47_run0 0 0 5 11 (-44516760694951) false = box11394_12_gram47_left := by decide +kernel

private def box11394_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_12_gram47_run0 0 0 5 11 (-44516760694951) true).map Grid.toRows)
private def box11394_12_gram47_right : Option (Grid 12) := box11394_12_gram47_rightRows.map Grid.ofRows
private theorem box11394_12_gram47_right_eq : splitChild? row11394Orientation.signs box11394_12_gram47_run0 0 0 5 11 (-44516760694951) true = box11394_12_gram47_right := by decide +kernel

private def box11394_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram47_left.bind (run row11394Orientation.signs 25 0xba62b281b8212130321021b8a2b6b2a682a5b1a5a2858143a17281728271213032102187a2b6b2a687b543b5a2b582b5b4a5))).map Grid.toRows)
private def box11394_12_gram48_run0 : Option (Grid 12) := box11394_12_gram48_run0Rows.map Grid.ofRows
private theorem box11394_12_gram48_run0_eq : (box11394_12_gram47_left.bind (run row11394Orientation.signs 25 0xba62b281b8212130321021b8a2b6b2a682a5b1a5a2858143a17281728271213032102187a2b6b2a687b543b5a2b582b5b4a5)) = box11394_12_gram48_run0 := by decide +kernel

private theorem box11394_12_gram48_run : box11394_12_gram47_left.bind (run row11394Orientation.signs 25 0xba62b281b8212130321021b8a2b6b2a682a5b1a5a2858143a17281728271213032102187a2b6b2a687b543b5a2b582b5b4a5) = box11394_12_gram48_run0 :=
  box11394_12_gram48_run0_eq

def box11394_12_gram48 : Tree 12 := .close 25 0xba62b281b8212130321021b8a2b6b2a682a5b1a5a2858143a17281728271213032102187a2b6b2a687b543b5a2b582b5b4a5
private theorem box11394_12_gram48_checked : box11394_12_gram48.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram47_left = true :=
  Tree.checkToFrom_close_eq box11394_12_gram48_run (by decide +kernel)

private def box11394_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram47_right.bind (run row11394Orientation.signs 20 0xb5212130321021b851a7b2a6b196a2859184a17281726172615282712130321065ba218787b5b175))).map Grid.toRows)
private def box11394_12_gram49_run0 : Option (Grid 12) := box11394_12_gram49_run0Rows.map Grid.ofRows
private theorem box11394_12_gram49_run0_eq : (box11394_12_gram47_right.bind (run row11394Orientation.signs 20 0xb5212130321021b851a7b2a6b196a2859184a17281726172615282712130321065ba218787b5b175)) = box11394_12_gram49_run0 := by decide +kernel

private theorem box11394_12_gram49_run : box11394_12_gram47_right.bind (run row11394Orientation.signs 20 0xb5212130321021b851a7b2a6b196a2859184a17281726172615282712130321065ba218787b5b175) = box11394_12_gram49_run0 :=
  box11394_12_gram49_run0_eq

def box11394_12_gram49 : Tree 12 := .close 20 0xb5212130321021b851a7b2a6b196a2859184a17281726172615282712130321065ba218787b5b175
private theorem box11394_12_gram49_checked : box11394_12_gram49.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram47_right = true :=
  Tree.checkToFrom_close_eq box11394_12_gram49_run (by decide +kernel)

def box11394_12_gram47 : Tree 12 := .split 20 0x8143817221304320b1753241403121304320324140312130432051a782a5a1723241403121304320 5 11 (-44516760694951) box11394_12_gram48 box11394_12_gram49
private theorem box11394_12_gram47_checked : box11394_12_gram47.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram46_left = true :=
  Tree.checkToFrom_split_eq box11394_12_gram47_run box11394_12_gram47_left_eq box11394_12_gram47_right_eq box11394_12_gram48_checked box11394_12_gram49_checked

private def box11394_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_12_gram46_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175))).map Grid.toRows)
private def box11394_12_gram50_run0 : Option (Grid 12) := box11394_12_gram50_run0Rows.map Grid.ofRows
private theorem box11394_12_gram50_run0_eq : (box11394_12_gram46_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175)) = box11394_12_gram50_run0 := by decide +kernel

private theorem box11394_12_gram50_run : box11394_12_gram46_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175) = box11394_12_gram50_run0 :=
  box11394_12_gram50_run0_eq

def box11394_12_gram50 : Tree 12 := .close 6 0x312021a7a2b6b2a6a275a175
private theorem box11394_12_gram50_checked : box11394_12_gram50.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram46_right = true :=
  Tree.checkToFrom_close_eq box11394_12_gram50_run (by decide +kernel)

def box11394_12_gram46 : Tree 12 := .split 1 0x87b5 5 10 (132940121669252) box11394_12_gram47 box11394_12_gram50
private theorem box11394_12_gram46_checked : box11394_12_gram46.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram44_right = true :=
  Tree.checkToFrom_split_eq box11394_12_gram46_run box11394_12_gram46_left_eq box11394_12_gram46_right_eq box11394_12_gram47_checked box11394_12_gram50_checked

def box11394_12_gram44 : Tree 12 := .split 20 0xa172324121303241213032412130324121303241213032412130324121308753425353a853a7a175 5 11 (-62445359905444) box11394_12_gram45 box11394_12_gram46
private theorem box11394_12_gram44_checked : box11394_12_gram44.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box11394_12_gram44_run box11394_12_gram44_left_eq box11394_12_gram44_right_eq box11394_12_gram45_checked box11394_12_gram46_checked

def box11394_12_gram12 : Tree 12 := .split 0 0x0 5 10 (98073898597678) box11394_12_gram13 box11394_12_gram44
private theorem box11394_12_gram12_checked : box11394_12_gram12.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box11394_12_gram12_run box11394_12_gram12_left_eq box11394_12_gram12_right_eq box11394_12_gram13_checked box11394_12_gram44_checked

def box11394_12_gram0 : Tree 12 := .split 17 0x4031b4a94381a4b9b4a9a2b6b2768143b0724381a4b9b384a384a1848143b372a372 5 11 (-98302558326429) box11394_12_gram1 box11394_12_gram12
private theorem box11394_12_gram0_checked : box11394_12_gram0.checkToFrom row11394Orientation.signs (fun _ => false) box11394_12_start = true :=
  Tree.checkToFrom_split_eq box11394_12_gram0_run box11394_12_gram0_left_eq box11394_12_gram0_right_eq box11394_12_gram1_checked box11394_12_gram12_checked

def box11394_12 : CoherenceTree 12 := .box box11394_12_gram0

theorem box11394_12_checked : box11394_12.withAngles row11394Pattern row11394Orientation.signs row11394Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11394Pattern) (s := row11394Orientation.signs) (cuts := row11394Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box11394_12_gram0)
    box11394_12_start_eq box11394_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
