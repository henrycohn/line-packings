module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23069 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23069_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23069Pattern row23069Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box23069_4_start : Option (Grid 12) := box23069_4_startRows.map Grid.ofRows
private theorem box23069_4_start_eq : (some (angleStart row23069Pattern row23069Cuts (206743370393976, 207112806300908))) = box23069_4_start := by decide +kernel

private def box23069_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_4_start.bind (run row23069Orientation.signs 32 0x71207094b0832153703221303210748587a3215321303210a3b8b3a8215321303210a3b8b3a821538051502121303210a96021303210a3b895b7b375a06482732153a06254813270))).map Grid.toRows)
private def box23069_4_gram0_run0 : Option (Grid 12) := box23069_4_gram0_run0Rows.map Grid.ofRows
private theorem box23069_4_gram0_run0_eq : (box23069_4_start.bind (run row23069Orientation.signs 32 0x71207094b0832153703221303210748587a3215321303210a3b8b3a8215321303210a3b8b3a821538051502121303210a96021303210a3b895b7b375a06482732153a06254813270)) = box23069_4_gram0_run0 := by decide +kernel

private def box23069_4_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_4_gram0_run0.bind (run row23069Orientation.signs 4 0x71207094b0832153))).map Grid.toRows)
private def box23069_4_gram0_run32 : Option (Grid 12) := box23069_4_gram0_run32Rows.map Grid.ofRows
private theorem box23069_4_gram0_run32_eq : (box23069_4_gram0_run0.bind (run row23069Orientation.signs 4 0x71207094b0832153)) = box23069_4_gram0_run32 := by decide +kernel

private theorem box23069_4_gram0_run : box23069_4_start.bind (run row23069Orientation.signs 36 0x71207094b0832153703221303210748587a3215321303210a3b8b3a8215321303210a3b8b3a821538051502121303210a96021303210a3b895b7b375a06482732153a06254813270) = box23069_4_gram0_run32 :=
  run_from_eq row23069Orientation.signs 32 4 0x71207094b0832153703221303210748587a3215321303210a3b8b3a8215321303210a3b8b3a821538051502121303210a96021303210a3b895b7b375a06482732153a06254813270 box23069_4_gram0_run0_eq (box23069_4_gram0_run32_eq)

private def box23069_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_4_gram0_run32 0 0 8 9 (112348336484162) false).map Grid.toRows)
private def box23069_4_gram0_left : Option (Grid 12) := box23069_4_gram0_leftRows.map Grid.ofRows
private theorem box23069_4_gram0_left_eq : splitChild? row23069Orientation.signs box23069_4_gram0_run32 0 0 8 9 (112348336484162) false = box23069_4_gram0_left := by decide +kernel

private def box23069_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_4_gram0_run32 0 0 8 9 (112348336484162) true).map Grid.toRows)
private def box23069_4_gram0_right : Option (Grid 12) := box23069_4_gram0_rightRows.map Grid.ofRows
private theorem box23069_4_gram0_right_eq : splitChild? row23069Orientation.signs box23069_4_gram0_run32 0 0 8 9 (112348336484162) true = box23069_4_gram0_right := by decide +kernel

private def box23069_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_4_gram0_left.bind (run row23069Orientation.signs 13 0xa273713221303210215321303210215332107194918321303210))).map Grid.toRows)
private def box23069_4_gram1_run0 : Option (Grid 12) := box23069_4_gram1_run0Rows.map Grid.ofRows
private theorem box23069_4_gram1_run0_eq : (box23069_4_gram0_left.bind (run row23069Orientation.signs 13 0xa273713221303210215321303210215332107194918321303210)) = box23069_4_gram1_run0 := by decide +kernel

private theorem box23069_4_gram1_run : box23069_4_gram0_left.bind (run row23069Orientation.signs 13 0xa273713221303210215321303210215332107194918321303210) = box23069_4_gram1_run0 :=
  box23069_4_gram1_run0_eq

private def box23069_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_4_gram1_run0 0 0 9 10 (97660041519898) false).map Grid.toRows)
private def box23069_4_gram1_left : Option (Grid 12) := box23069_4_gram1_leftRows.map Grid.ofRows
private theorem box23069_4_gram1_left_eq : splitChild? row23069Orientation.signs box23069_4_gram1_run0 0 0 9 10 (97660041519898) false = box23069_4_gram1_left := by decide +kernel

private def box23069_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_4_gram1_run0 0 0 9 10 (97660041519898) true).map Grid.toRows)
private def box23069_4_gram1_right : Option (Grid 12) := box23069_4_gram1_rightRows.map Grid.ofRows
private theorem box23069_4_gram1_right_eq : splitChild? row23069Orientation.signs box23069_4_gram1_run0 0 0 9 10 (97660041519898) true = box23069_4_gram1_right := by decide +kernel

private theorem box23069_4_gram2_run : box23069_4_gram1_left.bind (run row23069Orientation.signs 0 0x0) = box23069_4_gram1_left :=
  run_from_zero row23069Orientation.signs 0 box23069_4_gram1_left

private def box23069_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_4_gram1_left 0 0 8 9 (69451288041042) false).map Grid.toRows)
private def box23069_4_gram2_left : Option (Grid 12) := box23069_4_gram2_leftRows.map Grid.ofRows
private theorem box23069_4_gram2_left_eq : splitChild? row23069Orientation.signs box23069_4_gram1_left 0 0 8 9 (69451288041042) false = box23069_4_gram2_left := by decide +kernel

private def box23069_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_4_gram1_left 0 0 8 9 (69451288041042) true).map Grid.toRows)
private def box23069_4_gram2_right : Option (Grid 12) := box23069_4_gram2_rightRows.map Grid.ofRows
private theorem box23069_4_gram2_right_eq : splitChild? row23069Orientation.signs box23069_4_gram1_left 0 0 8 9 (69451288041042) true = box23069_4_gram2_right := by decide +kernel

private def box23069_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_4_gram2_left.bind (run row23069Orientation.signs 5 0x90719031719491849183))).map Grid.toRows)
private def box23069_4_gram3_run0 : Option (Grid 12) := box23069_4_gram3_run0Rows.map Grid.ofRows
private theorem box23069_4_gram3_run0_eq : (box23069_4_gram2_left.bind (run row23069Orientation.signs 5 0x90719031719491849183)) = box23069_4_gram3_run0 := by decide +kernel

private theorem box23069_4_gram3_run : box23069_4_gram2_left.bind (run row23069Orientation.signs 5 0x90719031719491849183) = box23069_4_gram3_run0 :=
  box23069_4_gram3_run0_eq

def box23069_4_gram3 : Tree 12 := .close 5 0x90719031719491849183
private theorem box23069_4_gram3_checked : box23069_4_gram3.checkToFrom row23069Orientation.signs (fun _ => false) box23069_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box23069_4_gram3_run (by decide +kernel)

private theorem box23069_4_gram4_run : box23069_4_gram2_right.bind (run row23069Orientation.signs 0 0x0) = box23069_4_gram2_right :=
  run_from_zero row23069Orientation.signs 0 box23069_4_gram2_right

private def box23069_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_4_gram2_right 0 0 9 10 (59945537958995) false).map Grid.toRows)
private def box23069_4_gram4_left : Option (Grid 12) := box23069_4_gram4_leftRows.map Grid.ofRows
private theorem box23069_4_gram4_left_eq : splitChild? row23069Orientation.signs box23069_4_gram2_right 0 0 9 10 (59945537958995) false = box23069_4_gram4_left := by decide +kernel

private def box23069_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_4_gram2_right 0 0 9 10 (59945537958995) true).map Grid.toRows)
private def box23069_4_gram4_right : Option (Grid 12) := box23069_4_gram4_rightRows.map Grid.ofRows
private theorem box23069_4_gram4_right_eq : splitChild? row23069Orientation.signs box23069_4_gram2_right 0 0 9 10 (59945537958995) true = box23069_4_gram4_right := by decide +kernel

private def box23069_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_4_gram4_left.bind (run row23069Orientation.signs 1 0xa794))).map Grid.toRows)
private def box23069_4_gram5_run0 : Option (Grid 12) := box23069_4_gram5_run0Rows.map Grid.ofRows
private theorem box23069_4_gram5_run0_eq : (box23069_4_gram4_left.bind (run row23069Orientation.signs 1 0xa794)) = box23069_4_gram5_run0 := by decide +kernel

private theorem box23069_4_gram5_run : box23069_4_gram4_left.bind (run row23069Orientation.signs 1 0xa794) = box23069_4_gram5_run0 :=
  box23069_4_gram5_run0_eq

def box23069_4_gram5 : Tree 12 := .close 1 0xa794
private theorem box23069_4_gram5_checked : box23069_4_gram5.checkToFrom row23069Orientation.signs (fun _ => false) box23069_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box23069_4_gram5_run (by decide +kernel)

private def box23069_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_4_gram4_right.bind (run row23069Orientation.signs 4 0x74a992a7a194a094))).map Grid.toRows)
private def box23069_4_gram6_run0 : Option (Grid 12) := box23069_4_gram6_run0Rows.map Grid.ofRows
private theorem box23069_4_gram6_run0_eq : (box23069_4_gram4_right.bind (run row23069Orientation.signs 4 0x74a992a7a194a094)) = box23069_4_gram6_run0 := by decide +kernel

private theorem box23069_4_gram6_run : box23069_4_gram4_right.bind (run row23069Orientation.signs 4 0x74a992a7a194a094) = box23069_4_gram6_run0 :=
  box23069_4_gram6_run0_eq

private def box23069_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_4_gram6_run0 0 0 8 9 (90899812262602) false).map Grid.toRows)
private def box23069_4_gram6_left : Option (Grid 12) := box23069_4_gram6_leftRows.map Grid.ofRows
private theorem box23069_4_gram6_left_eq : splitChild? row23069Orientation.signs box23069_4_gram6_run0 0 0 8 9 (90899812262602) false = box23069_4_gram6_left := by decide +kernel

private def box23069_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_4_gram6_run0 0 0 8 9 (90899812262602) true).map Grid.toRows)
private def box23069_4_gram6_right : Option (Grid 12) := box23069_4_gram6_rightRows.map Grid.ofRows
private theorem box23069_4_gram6_right_eq : splitChild? row23069Orientation.signs box23069_4_gram6_run0 0 0 8 9 (90899812262602) true = box23069_4_gram6_right := by decide +kernel

private def box23069_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_4_gram6_left.bind (run row23069Orientation.signs 9 0x702121702130321021737031719491849183))).map Grid.toRows)
private def box23069_4_gram7_run0 : Option (Grid 12) := box23069_4_gram7_run0Rows.map Grid.ofRows
private theorem box23069_4_gram7_run0_eq : (box23069_4_gram6_left.bind (run row23069Orientation.signs 9 0x702121702130321021737031719491849183)) = box23069_4_gram7_run0 := by decide +kernel

private theorem box23069_4_gram7_run : box23069_4_gram6_left.bind (run row23069Orientation.signs 9 0x702121702130321021737031719491849183) = box23069_4_gram7_run0 :=
  box23069_4_gram7_run0_eq

def box23069_4_gram7 : Tree 12 := .close 9 0x702121702130321021737031719491849183
private theorem box23069_4_gram7_checked : box23069_4_gram7.checkToFrom row23069Orientation.signs (fun _ => false) box23069_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box23069_4_gram7_run (by decide +kernel)

private def box23069_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_4_gram6_right.bind (run row23069Orientation.signs 32 0xa1b8b1a881b7b17571a4a174b7a387a3b17387537532a1327132b3717431732121303210a3b8b398b3754375b17571a4b983a27321737532a1327132b371732121303210a3b8b398a2974385b375b1759283b173217382535462753271324281b960654021303210b398b0984297829686939283217382536352b0515021b960654021303210b1758264b0a38693b1732173635271325021654021303210a3b8b398b09842a7a273217382515021b96021303210b0982173b9a871949184))).map Grid.toRows)
private def box23069_4_gram8_run0 : Option (Grid 12) := box23069_4_gram8_run0Rows.map Grid.ofRows
private theorem box23069_4_gram8_run0_eq : (box23069_4_gram6_right.bind (run row23069Orientation.signs 32 0xa1b8b1a881b7b17571a4a174b7a387a3b17387537532a1327132b3717431732121303210a3b8b398b3754375b17571a4b983a27321737532a1327132b371732121303210a3b8b398a2974385b375b1759283b173217382535462753271324281b960654021303210b398b0984297829686939283217382536352b0515021b960654021303210b1758264b0a38693b1732173635271325021654021303210a3b8b398b09842a7a273217382515021b96021303210b0982173b9a871949184)) = box23069_4_gram8_run0 := by decide +kernel

private def box23069_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_4_gram8_run0.bind (run row23069Orientation.signs 32 0xa1b8b1a881b7b17571a4a174b7a387a3b17387537532a1327132b3717431732121303210a3b8b398b3754375b17571a4b983a27321737532a1327132b371732121303210a3b8b398a2974385b375b1759283b173217382535462753271324281b960654021303210b398b0984297829686939283217382536352b0515021))).map Grid.toRows)
private def box23069_4_gram8_run32 : Option (Grid 12) := box23069_4_gram8_run32Rows.map Grid.ofRows
private theorem box23069_4_gram8_run32_eq : (box23069_4_gram8_run0.bind (run row23069Orientation.signs 32 0xa1b8b1a881b7b17571a4a174b7a387a3b17387537532a1327132b3717431732121303210a3b8b398b3754375b17571a4b983a27321737532a1327132b371732121303210a3b8b398a2974385b375b1759283b173217382535462753271324281b960654021303210b398b0984297829686939283217382536352b0515021)) = box23069_4_gram8_run32 := by decide +kernel

private def box23069_4_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_4_gram8_run32.bind (run row23069Orientation.signs 31 0xa1b8b1a881b7b17571a4a174b7a387a3b17387537532a1327132b3717431732121303210a3b8b398b3754375b17571a4b983a27321737532a1327132b371))).map Grid.toRows)
private def box23069_4_gram8_run64 : Option (Grid 12) := box23069_4_gram8_run64Rows.map Grid.ofRows
private theorem box23069_4_gram8_run64_eq : (box23069_4_gram8_run32.bind (run row23069Orientation.signs 31 0xa1b8b1a881b7b17571a4a174b7a387a3b17387537532a1327132b3717431732121303210a3b8b398b3754375b17571a4b983a27321737532a1327132b371)) = box23069_4_gram8_run64 := by decide +kernel

private theorem box23069_4_gram8_run : box23069_4_gram6_right.bind (run row23069Orientation.signs 95 0xa1b8b1a881b7b17571a4a174b7a387a3b17387537532a1327132b3717431732121303210a3b8b398b3754375b17571a4b983a27321737532a1327132b371732121303210a3b8b398a2974385b375b1759283b173217382535462753271324281b960654021303210b398b0984297829686939283217382536352b0515021b960654021303210b1758264b0a38693b1732173635271325021654021303210a3b8b398b09842a7a273217382515021b96021303210b0982173b9a871949184) = box23069_4_gram8_run64 :=
  run_from_eq row23069Orientation.signs 32 63 0xa1b8b1a881b7b17571a4a174b7a387a3b17387537532a1327132b3717431732121303210a3b8b398b3754375b17571a4b983a27321737532a1327132b371732121303210a3b8b398a2974385b375b1759283b173217382535462753271324281b960654021303210b398b0984297829686939283217382536352b0515021b960654021303210b1758264b0a38693b1732173635271325021654021303210a3b8b398b09842a7a273217382515021b96021303210b0982173b9a871949184 box23069_4_gram8_run0_eq (run_from_eq row23069Orientation.signs 32 31 0xa1b8b1a881b7b17571a4a174b7a387a3b17387537532a1327132b3717431732121303210a3b8b398b3754375b17571a4b983a27321737532a1327132b371732121303210a3b8b398a2974385b375b1759283b173217382535462753271324281b960654021303210b398b0984297829686939283217382536352b0515021 box23069_4_gram8_run32_eq (box23069_4_gram8_run64_eq))

def box23069_4_gram8 : Tree 12 := .close 95 0xa1b8b1a881b7b17571a4a174b7a387a3b17387537532a1327132b3717431732121303210a3b8b398b3754375b17571a4b983a27321737532a1327132b371732121303210a3b8b398a2974385b375b1759283b173217382535462753271324281b960654021303210b398b0984297829686939283217382536352b0515021b960654021303210b1758264b0a38693b1732173635271325021654021303210a3b8b398b09842a7a273217382515021b96021303210b0982173b9a871949184
private theorem box23069_4_gram8_checked : box23069_4_gram8.checkToFrom row23069Orientation.signs (fun _ => false) box23069_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box23069_4_gram8_run (by decide +kernel)

def box23069_4_gram6 : Tree 12 := .split 4 0x74a992a7a194a094 8 9 (90899812262602) box23069_4_gram7 box23069_4_gram8
private theorem box23069_4_gram6_checked : box23069_4_gram6.checkToFrom row23069Orientation.signs (fun _ => false) box23069_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box23069_4_gram6_run box23069_4_gram6_left_eq box23069_4_gram6_right_eq box23069_4_gram7_checked box23069_4_gram8_checked

def box23069_4_gram4 : Tree 12 := .split 0 0x0 9 10 (59945537958995) box23069_4_gram5 box23069_4_gram6
private theorem box23069_4_gram4_checked : box23069_4_gram4.checkToFrom row23069Orientation.signs (fun _ => false) box23069_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box23069_4_gram4_run box23069_4_gram4_left_eq box23069_4_gram4_right_eq box23069_4_gram5_checked box23069_4_gram6_checked

def box23069_4_gram2 : Tree 12 := .split 0 0x0 8 9 (69451288041042) box23069_4_gram3 box23069_4_gram4
private theorem box23069_4_gram2_checked : box23069_4_gram2.checkToFrom row23069Orientation.signs (fun _ => false) box23069_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box23069_4_gram2_run box23069_4_gram2_left_eq box23069_4_gram2_right_eq box23069_4_gram3_checked box23069_4_gram4_checked

private def box23069_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_4_gram1_right.bind (run row23069Orientation.signs 13 0xa231a3b8b3a8a29792a6a194a230a32091a7a29792a6a194a094))).map Grid.toRows)
private def box23069_4_gram9_run0 : Option (Grid 12) := box23069_4_gram9_run0Rows.map Grid.ofRows
private theorem box23069_4_gram9_run0_eq : (box23069_4_gram1_right.bind (run row23069Orientation.signs 13 0xa231a3b8b3a8a29792a6a194a230a32091a7a29792a6a194a094)) = box23069_4_gram9_run0 := by decide +kernel

private theorem box23069_4_gram9_run : box23069_4_gram1_right.bind (run row23069Orientation.signs 13 0xa231a3b8b3a8a29792a6a194a230a32091a7a29792a6a194a094) = box23069_4_gram9_run0 :=
  box23069_4_gram9_run0_eq

def box23069_4_gram9 : Tree 12 := .close 13 0xa231a3b8b3a8a29792a6a194a230a32091a7a29792a6a194a094
private theorem box23069_4_gram9_checked : box23069_4_gram9.checkToFrom row23069Orientation.signs (fun _ => false) box23069_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box23069_4_gram9_run (by decide +kernel)

def box23069_4_gram1 : Tree 12 := .split 13 0xa273713221303210215321303210215332107194918321303210 9 10 (97660041519898) box23069_4_gram2 box23069_4_gram9
private theorem box23069_4_gram1_checked : box23069_4_gram1.checkToFrom row23069Orientation.signs (fun _ => false) box23069_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box23069_4_gram1_run box23069_4_gram1_left_eq box23069_4_gram1_right_eq box23069_4_gram2_checked box23069_4_gram9_checked

private def box23069_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_4_gram0_right.bind (run row23069Orientation.signs 13 0x654021303210215363525021654032109184a273215321303210))).map Grid.toRows)
private def box23069_4_gram10_run0 : Option (Grid 12) := box23069_4_gram10_run0Rows.map Grid.ofRows
private theorem box23069_4_gram10_run0_eq : (box23069_4_gram0_right.bind (run row23069Orientation.signs 13 0x654021303210215363525021654032109184a273215321303210)) = box23069_4_gram10_run0 := by decide +kernel

private theorem box23069_4_gram10_run : box23069_4_gram0_right.bind (run row23069Orientation.signs 13 0x654021303210215363525021654032109184a273215321303210) = box23069_4_gram10_run0 :=
  box23069_4_gram10_run0_eq

private def box23069_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_4_gram10_run0 0 0 9 10 (76139286815316) false).map Grid.toRows)
private def box23069_4_gram10_left : Option (Grid 12) := box23069_4_gram10_leftRows.map Grid.ofRows
private theorem box23069_4_gram10_left_eq : splitChild? row23069Orientation.signs box23069_4_gram10_run0 0 0 9 10 (76139286815316) false = box23069_4_gram10_left := by decide +kernel

private def box23069_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_4_gram10_run0 0 0 9 10 (76139286815316) true).map Grid.toRows)
private def box23069_4_gram10_right : Option (Grid 12) := box23069_4_gram10_rightRows.map Grid.ofRows
private theorem box23069_4_gram10_right_eq : splitChild? row23069Orientation.signs box23069_4_gram10_run0 0 0 9 10 (76139286815316) true = box23069_4_gram10_right := by decide +kernel

private def box23069_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_4_gram10_left.bind (run row23069Orientation.signs 1 0x63a9))).map Grid.toRows)
private def box23069_4_gram11_run0 : Option (Grid 12) := box23069_4_gram11_run0Rows.map Grid.ofRows
private theorem box23069_4_gram11_run0_eq : (box23069_4_gram10_left.bind (run row23069Orientation.signs 1 0x63a9)) = box23069_4_gram11_run0 := by decide +kernel

private theorem box23069_4_gram11_run : box23069_4_gram10_left.bind (run row23069Orientation.signs 1 0x63a9) = box23069_4_gram11_run0 :=
  box23069_4_gram11_run0_eq

private def box23069_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_4_gram11_run0 0 0 8 9 (155245384927282) false).map Grid.toRows)
private def box23069_4_gram11_left : Option (Grid 12) := box23069_4_gram11_leftRows.map Grid.ofRows
private theorem box23069_4_gram11_left_eq : splitChild? row23069Orientation.signs box23069_4_gram11_run0 0 0 8 9 (155245384927282) false = box23069_4_gram11_left := by decide +kernel

private def box23069_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_4_gram11_run0 0 0 8 9 (155245384927282) true).map Grid.toRows)
private def box23069_4_gram11_right : Option (Grid 12) := box23069_4_gram11_rightRows.map Grid.ofRows
private theorem box23069_4_gram11_right_eq : splitChild? row23069Orientation.signs box23069_4_gram11_run0 0 0 8 9 (155245384927282) true = box23069_4_gram11_right := by decide +kernel

private def box23069_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_4_gram11_left.bind (run row23069Orientation.signs 1 0x9583))).map Grid.toRows)
private def box23069_4_gram12_run0 : Option (Grid 12) := box23069_4_gram12_run0Rows.map Grid.ofRows
private theorem box23069_4_gram12_run0_eq : (box23069_4_gram11_left.bind (run row23069Orientation.signs 1 0x9583)) = box23069_4_gram12_run0 := by decide +kernel

private theorem box23069_4_gram12_run : box23069_4_gram11_left.bind (run row23069Orientation.signs 1 0x9583) = box23069_4_gram12_run0 :=
  box23069_4_gram12_run0_eq

private def box23069_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_4_gram12_run0 0 0 8 9 (133796860705722) false).map Grid.toRows)
private def box23069_4_gram12_left : Option (Grid 12) := box23069_4_gram12_leftRows.map Grid.ofRows
private theorem box23069_4_gram12_left_eq : splitChild? row23069Orientation.signs box23069_4_gram12_run0 0 0 8 9 (133796860705722) false = box23069_4_gram12_left := by decide +kernel

private def box23069_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_4_gram12_run0 0 0 8 9 (133796860705722) true).map Grid.toRows)
private def box23069_4_gram12_right : Option (Grid 12) := box23069_4_gram12_rightRows.map Grid.ofRows
private theorem box23069_4_gram12_right_eq : splitChild? row23069Orientation.signs box23069_4_gram12_run0 0 0 8 9 (133796860705722) true = box23069_4_gram12_right := by decide +kernel

private theorem box23069_4_gram13_run : box23069_4_gram12_left.bind (run row23069Orientation.signs 0 0x0) = box23069_4_gram12_left :=
  run_from_zero row23069Orientation.signs 0 box23069_4_gram12_left

private def box23069_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_4_gram12_left 0 0 9 10 (57857409453629) false).map Grid.toRows)
private def box23069_4_gram13_left : Option (Grid 12) := box23069_4_gram13_leftRows.map Grid.ofRows
private theorem box23069_4_gram13_left_eq : splitChild? row23069Orientation.signs box23069_4_gram12_left 0 0 9 10 (57857409453629) false = box23069_4_gram13_left := by decide +kernel

private def box23069_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_4_gram12_left 0 0 9 10 (57857409453629) true).map Grid.toRows)
private def box23069_4_gram13_right : Option (Grid 12) := box23069_4_gram13_rightRows.map Grid.ofRows
private theorem box23069_4_gram13_right_eq : splitChild? row23069Orientation.signs box23069_4_gram12_left 0 0 9 10 (57857409453629) true = box23069_4_gram13_right := by decide +kernel

private def box23069_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_4_gram13_left.bind (run row23069Orientation.signs 1 0xa794))).map Grid.toRows)
private def box23069_4_gram14_run0 : Option (Grid 12) := box23069_4_gram14_run0Rows.map Grid.ofRows
private theorem box23069_4_gram14_run0_eq : (box23069_4_gram13_left.bind (run row23069Orientation.signs 1 0xa794)) = box23069_4_gram14_run0 := by decide +kernel

private theorem box23069_4_gram14_run : box23069_4_gram13_left.bind (run row23069Orientation.signs 1 0xa794) = box23069_4_gram14_run0 :=
  box23069_4_gram14_run0_eq

def box23069_4_gram14 : Tree 12 := .close 1 0xa794
private theorem box23069_4_gram14_checked : box23069_4_gram14.checkToFrom row23069Orientation.signs (fun _ => false) box23069_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box23069_4_gram14_run (by decide +kernel)

private def box23069_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_4_gram13_right.bind (run row23069Orientation.signs 18 0x9853534143a9a3b8b39843a7549795b6b983a3b8b375756276a9659895b676a474a9b9a8))).map Grid.toRows)
private def box23069_4_gram15_run0 : Option (Grid 12) := box23069_4_gram15_run0Rows.map Grid.ofRows
private theorem box23069_4_gram15_run0_eq : (box23069_4_gram13_right.bind (run row23069Orientation.signs 18 0x9853534143a9a3b8b39843a7549795b6b983a3b8b375756276a9659895b676a474a9b9a8)) = box23069_4_gram15_run0 := by decide +kernel

private theorem box23069_4_gram15_run : box23069_4_gram13_right.bind (run row23069Orientation.signs 18 0x9853534143a9a3b8b39843a7549795b6b983a3b8b375756276a9659895b676a474a9b9a8) = box23069_4_gram15_run0 :=
  box23069_4_gram15_run0_eq

def box23069_4_gram15 : Tree 12 := .close 18 0x9853534143a9a3b8b39843a7549795b6b983a3b8b375756276a9659895b676a474a9b9a8
private theorem box23069_4_gram15_checked : box23069_4_gram15.checkToFrom row23069Orientation.signs (fun _ => false) box23069_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box23069_4_gram15_run (by decide +kernel)

def box23069_4_gram13 : Tree 12 := .split 0 0x0 9 10 (57857409453629) box23069_4_gram14 box23069_4_gram15
private theorem box23069_4_gram13_checked : box23069_4_gram13.checkToFrom row23069Orientation.signs (fun _ => false) box23069_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box23069_4_gram13_run box23069_4_gram13_left_eq box23069_4_gram13_right_eq box23069_4_gram14_checked box23069_4_gram15_checked

private def box23069_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_4_gram12_right.bind (run row23069Orientation.signs 15 0xb185b175718485938193b18795b6b986718587947194918486938193b983))).map Grid.toRows)
private def box23069_4_gram16_run0 : Option (Grid 12) := box23069_4_gram16_run0Rows.map Grid.ofRows
private theorem box23069_4_gram16_run0_eq : (box23069_4_gram12_right.bind (run row23069Orientation.signs 15 0xb185b175718485938193b18795b6b986718587947194918486938193b983)) = box23069_4_gram16_run0 := by decide +kernel

private theorem box23069_4_gram16_run : box23069_4_gram12_right.bind (run row23069Orientation.signs 15 0xb185b175718485938193b18795b6b986718587947194918486938193b983) = box23069_4_gram16_run0 :=
  box23069_4_gram16_run0_eq

def box23069_4_gram16 : Tree 12 := .close 15 0xb185b175718485938193b18795b6b986718587947194918486938193b983
private theorem box23069_4_gram16_checked : box23069_4_gram16.checkToFrom row23069Orientation.signs (fun _ => false) box23069_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box23069_4_gram16_run (by decide +kernel)

def box23069_4_gram12 : Tree 12 := .split 1 0x9583 8 9 (133796860705722) box23069_4_gram13 box23069_4_gram16
private theorem box23069_4_gram12_checked : box23069_4_gram12.checkToFrom row23069Orientation.signs (fun _ => false) box23069_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box23069_4_gram12_run box23069_4_gram12_left_eq box23069_4_gram12_right_eq box23069_4_gram13_checked box23069_4_gram16_checked

private def box23069_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_4_gram11_right.bind (run row23069Orientation.signs 5 0x95b6b9868693b9839583))).map Grid.toRows)
private def box23069_4_gram17_run0 : Option (Grid 12) := box23069_4_gram17_run0Rows.map Grid.ofRows
private theorem box23069_4_gram17_run0_eq : (box23069_4_gram11_right.bind (run row23069Orientation.signs 5 0x95b6b9868693b9839583)) = box23069_4_gram17_run0 := by decide +kernel

private theorem box23069_4_gram17_run : box23069_4_gram11_right.bind (run row23069Orientation.signs 5 0x95b6b9868693b9839583) = box23069_4_gram17_run0 :=
  box23069_4_gram17_run0_eq

def box23069_4_gram17 : Tree 12 := .close 5 0x95b6b9868693b9839583
private theorem box23069_4_gram17_checked : box23069_4_gram17.checkToFrom row23069Orientation.signs (fun _ => false) box23069_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box23069_4_gram17_run (by decide +kernel)

def box23069_4_gram11 : Tree 12 := .split 1 0x63a9 8 9 (155245384927282) box23069_4_gram12 box23069_4_gram17
private theorem box23069_4_gram11_checked : box23069_4_gram11.checkToFrom row23069Orientation.signs (fun _ => false) box23069_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box23069_4_gram11_run box23069_4_gram11_left_eq box23069_4_gram11_right_eq box23069_4_gram12_checked box23069_4_gram17_checked

private def box23069_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_4_gram10_right.bind (run row23069Orientation.signs 8 0xa597a9859583956292a792a6a19498a3))).map Grid.toRows)
private def box23069_4_gram18_run0 : Option (Grid 12) := box23069_4_gram18_run0Rows.map Grid.ofRows
private theorem box23069_4_gram18_run0_eq : (box23069_4_gram10_right.bind (run row23069Orientation.signs 8 0xa597a9859583956292a792a6a19498a3)) = box23069_4_gram18_run0 := by decide +kernel

private theorem box23069_4_gram18_run : box23069_4_gram10_right.bind (run row23069Orientation.signs 8 0xa597a9859583956292a792a6a19498a3) = box23069_4_gram18_run0 :=
  box23069_4_gram18_run0_eq

private def box23069_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_4_gram18_run0 0 0 8 9 (150289947196329) false).map Grid.toRows)
private def box23069_4_gram18_left : Option (Grid 12) := box23069_4_gram18_leftRows.map Grid.ofRows
private theorem box23069_4_gram18_left_eq : splitChild? row23069Orientation.signs box23069_4_gram18_run0 0 0 8 9 (150289947196329) false = box23069_4_gram18_left := by decide +kernel

private def box23069_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_4_gram18_run0 0 0 8 9 (150289947196329) true).map Grid.toRows)
private def box23069_4_gram18_right : Option (Grid 12) := box23069_4_gram18_rightRows.map Grid.ofRows
private theorem box23069_4_gram18_right_eq : splitChild? row23069Orientation.signs box23069_4_gram18_run0 0 0 8 9 (150289947196329) true = box23069_4_gram18_right := by decide +kernel

private def box23069_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_4_gram18_left.bind (run row23069Orientation.signs 32 0x85a9a3b8b39891a7a597a297429782967485b975b375a1947194928321738253546275327132825142312130321085a995a891a7a597748591a4a19471948264869321735462635271322130321085a995a891a7a597429774854385a185927591a4719421735462713242312130321085a995a8a597429774854385a18591a4719421735462713242312130321085a995a8a59774854385a18591a471945462423185a995a86598a597429774854385a18591a485a995a8a597a185927595a8a59795a8a59795a8a597a5b3a3b895a8b398a597869387a9a9b8b9a895a8a598))).map Grid.toRows)
private def box23069_4_gram19_run0 : Option (Grid 12) := box23069_4_gram19_run0Rows.map Grid.ofRows
private theorem box23069_4_gram19_run0_eq : (box23069_4_gram18_left.bind (run row23069Orientation.signs 32 0x85a9a3b8b39891a7a597a297429782967485b975b375a1947194928321738253546275327132825142312130321085a995a891a7a597748591a4a19471948264869321735462635271322130321085a995a891a7a597429774854385a185927591a4719421735462713242312130321085a995a8a597429774854385a18591a4719421735462713242312130321085a995a8a59774854385a18591a471945462423185a995a86598a597429774854385a18591a485a995a8a597a185927595a8a59795a8a59795a8a597a5b3a3b895a8b398a597869387a9a9b8b9a895a8a598)) = box23069_4_gram19_run0 := by decide +kernel

private def box23069_4_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_4_gram19_run0.bind (run row23069Orientation.signs 32 0x85a9a3b8b39891a7a597a297429782967485b975b375a1947194928321738253546275327132825142312130321085a995a891a7a597748591a4a19471948264869321735462635271322130321085a995a891a7a597429774854385a185927591a4719421735462713242312130321085a995a8a597429774854385a18591a4719421735462713242312130321085a995a8a59774854385a18591a471945462))).map Grid.toRows)
private def box23069_4_gram19_run32 : Option (Grid 12) := box23069_4_gram19_run32Rows.map Grid.ofRows
private theorem box23069_4_gram19_run32_eq : (box23069_4_gram19_run0.bind (run row23069Orientation.signs 32 0x85a9a3b8b39891a7a597a297429782967485b975b375a1947194928321738253546275327132825142312130321085a995a891a7a597748591a4a19471948264869321735462635271322130321085a995a891a7a597429774854385a185927591a4719421735462713242312130321085a995a8a597429774854385a18591a4719421735462713242312130321085a995a8a59774854385a18591a471945462)) = box23069_4_gram19_run32 := by decide +kernel

private def box23069_4_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_4_gram19_run32.bind (run row23069Orientation.signs 32 0x85a9a3b8b39891a7a597a297429782967485b975b375a1947194928321738253546275327132825142312130321085a995a891a7a597748591a4a19471948264869321735462635271322130321085a995a891a7a597429774854385a1859275))).map Grid.toRows)
private def box23069_4_gram19_run64 : Option (Grid 12) := box23069_4_gram19_run64Rows.map Grid.ofRows
private theorem box23069_4_gram19_run64_eq : (box23069_4_gram19_run32.bind (run row23069Orientation.signs 32 0x85a9a3b8b39891a7a597a297429782967485b975b375a1947194928321738253546275327132825142312130321085a995a891a7a597748591a4a19471948264869321735462635271322130321085a995a891a7a597429774854385a1859275)) = box23069_4_gram19_run64 := by decide +kernel

private def box23069_4_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_4_gram19_run64.bind (run row23069Orientation.signs 16 0x85a9a3b8b39891a7a597a297429782967485b975b375a1947194928321738253))).map Grid.toRows)
private def box23069_4_gram19_run96 : Option (Grid 12) := box23069_4_gram19_run96Rows.map Grid.ofRows
private theorem box23069_4_gram19_run96_eq : (box23069_4_gram19_run64.bind (run row23069Orientation.signs 16 0x85a9a3b8b39891a7a597a297429782967485b975b375a1947194928321738253)) = box23069_4_gram19_run96 := by decide +kernel

private theorem box23069_4_gram19_run : box23069_4_gram18_left.bind (run row23069Orientation.signs 112 0x85a9a3b8b39891a7a597a297429782967485b975b375a1947194928321738253546275327132825142312130321085a995a891a7a597748591a4a19471948264869321735462635271322130321085a995a891a7a597429774854385a185927591a4719421735462713242312130321085a995a8a597429774854385a18591a4719421735462713242312130321085a995a8a59774854385a18591a471945462423185a995a86598a597429774854385a18591a485a995a8a597a185927595a8a59795a8a59795a8a597a5b3a3b895a8b398a597869387a9a9b8b9a895a8a598) = box23069_4_gram19_run96 :=
  run_from_eq row23069Orientation.signs 32 80 0x85a9a3b8b39891a7a597a297429782967485b975b375a1947194928321738253546275327132825142312130321085a995a891a7a597748591a4a19471948264869321735462635271322130321085a995a891a7a597429774854385a185927591a4719421735462713242312130321085a995a8a597429774854385a18591a4719421735462713242312130321085a995a8a59774854385a18591a471945462423185a995a86598a597429774854385a18591a485a995a8a597a185927595a8a59795a8a59795a8a597a5b3a3b895a8b398a597869387a9a9b8b9a895a8a598 box23069_4_gram19_run0_eq (run_from_eq row23069Orientation.signs 32 48 0x85a9a3b8b39891a7a597a297429782967485b975b375a1947194928321738253546275327132825142312130321085a995a891a7a597748591a4a19471948264869321735462635271322130321085a995a891a7a597429774854385a185927591a4719421735462713242312130321085a995a8a597429774854385a18591a4719421735462713242312130321085a995a8a59774854385a18591a471945462 box23069_4_gram19_run32_eq (run_from_eq row23069Orientation.signs 32 16 0x85a9a3b8b39891a7a597a297429782967485b975b375a1947194928321738253546275327132825142312130321085a995a891a7a597748591a4a19471948264869321735462635271322130321085a995a891a7a597429774854385a1859275 box23069_4_gram19_run64_eq (box23069_4_gram19_run96_eq)))

private def box23069_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_4_gram19_run96 0 0 9 10 (95432921392340) false).map Grid.toRows)
private def box23069_4_gram19_left : Option (Grid 12) := box23069_4_gram19_leftRows.map Grid.ofRows
private theorem box23069_4_gram19_left_eq : splitChild? row23069Orientation.signs box23069_4_gram19_run96 0 0 9 10 (95432921392340) false = box23069_4_gram19_left := by decide +kernel

private def box23069_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_4_gram19_run96 0 0 9 10 (95432921392340) true).map Grid.toRows)
private def box23069_4_gram19_right : Option (Grid 12) := box23069_4_gram19_rightRows.map Grid.ofRows
private theorem box23069_4_gram19_right_eq : splitChild? row23069Orientation.signs box23069_4_gram19_run96 0 0 9 10 (95432921392340) true = box23069_4_gram19_right := by decide +kernel

private def box23069_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_4_gram19_left.bind (run row23069Orientation.signs 20 0x21a881b7a29792a682968795b17592a471a4a194869381938253a182956263524281824121303210))).map Grid.toRows)
private def box23069_4_gram20_run0 : Option (Grid 12) := box23069_4_gram20_run0Rows.map Grid.ofRows
private theorem box23069_4_gram20_run0_eq : (box23069_4_gram19_left.bind (run row23069Orientation.signs 20 0x21a881b7a29792a682968795b17592a471a4a194869381938253a182956263524281824121303210)) = box23069_4_gram20_run0 := by decide +kernel

private theorem box23069_4_gram20_run : box23069_4_gram19_left.bind (run row23069Orientation.signs 20 0x21a881b7a29792a682968795b17592a471a4a194869381938253a182956263524281824121303210) = box23069_4_gram20_run0 :=
  box23069_4_gram20_run0_eq

def box23069_4_gram20 : Tree 12 := .close 20 0x21a881b7a29792a682968795b17592a471a4a194869381938253a182956263524281824121303210
private theorem box23069_4_gram20_checked : box23069_4_gram20.checkToFrom row23069Orientation.signs (fun _ => false) box23069_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box23069_4_gram20_run (by decide +kernel)

private def box23069_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_4_gram19_right.bind (run row23069Orientation.signs 16 0xa097a985a094a5b39083a07295628042a532703282a142818241703121303210))).map Grid.toRows)
private def box23069_4_gram21_run0 : Option (Grid 12) := box23069_4_gram21_run0Rows.map Grid.ofRows
private theorem box23069_4_gram21_run0_eq : (box23069_4_gram19_right.bind (run row23069Orientation.signs 16 0xa097a985a094a5b39083a07295628042a532703282a142818241703121303210)) = box23069_4_gram21_run0 := by decide +kernel

private theorem box23069_4_gram21_run : box23069_4_gram19_right.bind (run row23069Orientation.signs 16 0xa097a985a094a5b39083a07295628042a532703282a142818241703121303210) = box23069_4_gram21_run0 :=
  box23069_4_gram21_run0_eq

def box23069_4_gram21 : Tree 12 := .close 16 0xa097a985a094a5b39083a07295628042a532703282a142818241703121303210
private theorem box23069_4_gram21_checked : box23069_4_gram21.checkToFrom row23069Orientation.signs (fun _ => false) box23069_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box23069_4_gram21_run (by decide +kernel)

def box23069_4_gram19 : Tree 12 := .split 112 0x85a9a3b8b39891a7a597a297429782967485b975b375a1947194928321738253546275327132825142312130321085a995a891a7a597748591a4a19471948264869321735462635271322130321085a995a891a7a597429774854385a185927591a4719421735462713242312130321085a995a8a597429774854385a18591a4719421735462713242312130321085a995a8a59774854385a18591a471945462423185a995a86598a597429774854385a18591a485a995a8a597a185927595a8a59795a8a59795a8a597a5b3a3b895a8b398a597869387a9a9b8b9a895a8a598 9 10 (95432921392340) box23069_4_gram20 box23069_4_gram21
private theorem box23069_4_gram19_checked : box23069_4_gram19.checkToFrom row23069Orientation.signs (fun _ => false) box23069_4_gram18_left = true :=
  Tree.checkToFrom_split_eq box23069_4_gram19_run box23069_4_gram19_left_eq box23069_4_gram19_right_eq box23069_4_gram20_checked box23069_4_gram21_checked

private def box23069_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_4_gram18_right.bind (run row23069Orientation.signs 3 0xa985a5939583))).map Grid.toRows)
private def box23069_4_gram22_run0 : Option (Grid 12) := box23069_4_gram22_run0Rows.map Grid.ofRows
private theorem box23069_4_gram22_run0_eq : (box23069_4_gram18_right.bind (run row23069Orientation.signs 3 0xa985a5939583)) = box23069_4_gram22_run0 := by decide +kernel

private theorem box23069_4_gram22_run : box23069_4_gram18_right.bind (run row23069Orientation.signs 3 0xa985a5939583) = box23069_4_gram22_run0 :=
  box23069_4_gram22_run0_eq

def box23069_4_gram22 : Tree 12 := .close 3 0xa985a5939583
private theorem box23069_4_gram22_checked : box23069_4_gram22.checkToFrom row23069Orientation.signs (fun _ => false) box23069_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box23069_4_gram22_run (by decide +kernel)

def box23069_4_gram18 : Tree 12 := .split 8 0xa597a9859583956292a792a6a19498a3 8 9 (150289947196329) box23069_4_gram19 box23069_4_gram22
private theorem box23069_4_gram18_checked : box23069_4_gram18.checkToFrom row23069Orientation.signs (fun _ => false) box23069_4_gram10_right = true :=
  Tree.checkToFrom_split_eq box23069_4_gram18_run box23069_4_gram18_left_eq box23069_4_gram18_right_eq box23069_4_gram19_checked box23069_4_gram22_checked

def box23069_4_gram10 : Tree 12 := .split 13 0x654021303210215363525021654032109184a273215321303210 9 10 (76139286815316) box23069_4_gram11 box23069_4_gram18
private theorem box23069_4_gram10_checked : box23069_4_gram10.checkToFrom row23069Orientation.signs (fun _ => false) box23069_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box23069_4_gram10_run box23069_4_gram10_left_eq box23069_4_gram10_right_eq box23069_4_gram11_checked box23069_4_gram18_checked

def box23069_4_gram0 : Tree 12 := .split 36 0x71207094b0832153703221303210748587a3215321303210a3b8b3a8215321303210a3b8b3a821538051502121303210a96021303210a3b895b7b375a06482732153a06254813270 8 9 (112348336484162) box23069_4_gram1 box23069_4_gram10
private theorem box23069_4_gram0_checked : box23069_4_gram0.checkToFrom row23069Orientation.signs (fun _ => false) box23069_4_start = true :=
  Tree.checkToFrom_split_eq box23069_4_gram0_run box23069_4_gram0_left_eq box23069_4_gram0_right_eq box23069_4_gram1_checked box23069_4_gram10_checked

def box23069_4 : CoherenceTree 12 := .box box23069_4_gram0

theorem box23069_4_checked : box23069_4.withAngles row23069Pattern row23069Orientation.signs row23069Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23069Pattern) (s := row23069Orientation.signs) (cuts := row23069Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box23069_4_gram0)
    box23069_4_start_eq box23069_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
