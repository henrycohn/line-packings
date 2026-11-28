module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22827 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22827_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22827Pattern row22827Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box22827_8_start : Option (Grid 12) := box22827_8_startRows.map Grid.ofRows
private theorem box22827_8_start_eq : (some (angleStart row22827Pattern row22827Cuts (207482242207841, 207851678114774))) = box22827_8_start := by decide +kernel

private def box22827_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_8_start.bind (run row22827Orientation.signs 10 0x21533210b375b3a9b175a674a382738273516490))).map Grid.toRows)
private def box22827_8_gram0_run0 : Option (Grid 12) := box22827_8_gram0_run0Rows.map Grid.ofRows
private theorem box22827_8_gram0_run0_eq : (box22827_8_start.bind (run row22827Orientation.signs 10 0x21533210b375b3a9b175a674a382738273516490)) = box22827_8_gram0_run0 := by decide +kernel

private theorem box22827_8_gram0_run : box22827_8_start.bind (run row22827Orientation.signs 10 0x21533210b375b3a9b175a674a382738273516490) = box22827_8_gram0_run0 :=
  box22827_8_gram0_run0_eq

private def box22827_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_8_gram0_run0 0 0 6 10 (96722533614478) false).map Grid.toRows)
private def box22827_8_gram0_left : Option (Grid 12) := box22827_8_gram0_leftRows.map Grid.ofRows
private theorem box22827_8_gram0_left_eq : splitChild? row22827Orientation.signs box22827_8_gram0_run0 0 0 6 10 (96722533614478) false = box22827_8_gram0_left := by decide +kernel

private def box22827_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_8_gram0_run0 0 0 6 10 (96722533614478) true).map Grid.toRows)
private def box22827_8_gram0_right : Option (Grid 12) := box22827_8_gram0_rightRows.map Grid.ofRows
private theorem box22827_8_gram0_right_eq : splitChild? row22827Orientation.signs box22827_8_gram0_run0 0 0 6 10 (96722533614478) true = box22827_8_gram0_right := by decide +kernel

private def box22827_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_8_gram0_left.bind (run row22827Orientation.signs 18 0x321021538032502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box22827_8_gram1_run0 : Option (Grid 12) := box22827_8_gram1_run0Rows.map Grid.ofRows
private theorem box22827_8_gram1_run0_eq : (box22827_8_gram0_left.bind (run row22827Orientation.signs 18 0x321021538032502121303210215321303210215321303210215321303210215321303210)) = box22827_8_gram1_run0 := by decide +kernel

private theorem box22827_8_gram1_run : box22827_8_gram0_left.bind (run row22827Orientation.signs 18 0x321021538032502121303210215321303210215321303210215321303210215321303210) = box22827_8_gram1_run0 :=
  box22827_8_gram1_run0_eq

private def box22827_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_8_gram1_run0 0 0 6 10 (60564126239364) false).map Grid.toRows)
private def box22827_8_gram1_left : Option (Grid 12) := box22827_8_gram1_leftRows.map Grid.ofRows
private theorem box22827_8_gram1_left_eq : splitChild? row22827Orientation.signs box22827_8_gram1_run0 0 0 6 10 (60564126239364) false = box22827_8_gram1_left := by decide +kernel

private def box22827_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_8_gram1_run0 0 0 6 10 (60564126239364) true).map Grid.toRows)
private def box22827_8_gram1_right : Option (Grid 12) := box22827_8_gram1_rightRows.map Grid.ofRows
private theorem box22827_8_gram1_right_eq : splitChild? row22827Orientation.signs box22827_8_gram1_run0 0 0 6 10 (60564126239364) true = box22827_8_gram1_right := by decide +kernel

private def box22827_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_8_gram1_left.bind (run row22827Orientation.signs 1 0xb8a6))).map Grid.toRows)
private def box22827_8_gram2_run0 : Option (Grid 12) := box22827_8_gram2_run0Rows.map Grid.ofRows
private theorem box22827_8_gram2_run0_eq : (box22827_8_gram1_left.bind (run row22827Orientation.signs 1 0xb8a6)) = box22827_8_gram2_run0 := by decide +kernel

private theorem box22827_8_gram2_run : box22827_8_gram1_left.bind (run row22827Orientation.signs 1 0xb8a6) = box22827_8_gram2_run0 :=
  box22827_8_gram2_run0_eq

def box22827_8_gram2 : Tree 12 := .close 1 0xb8a6
private theorem box22827_8_gram2_checked : box22827_8_gram2.checkToFrom row22827Orientation.signs (fun _ => false) box22827_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box22827_8_gram2_run (by decide +kernel)

private def box22827_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_8_gram1_right.bind (run row22827Orientation.signs 2 0x98bab8a6))).map Grid.toRows)
private def box22827_8_gram3_run0 : Option (Grid 12) := box22827_8_gram3_run0Rows.map Grid.ofRows
private theorem box22827_8_gram3_run0_eq : (box22827_8_gram1_right.bind (run row22827Orientation.signs 2 0x98bab8a6)) = box22827_8_gram3_run0 := by decide +kernel

private theorem box22827_8_gram3_run : box22827_8_gram1_right.bind (run row22827Orientation.signs 2 0x98bab8a6) = box22827_8_gram3_run0 :=
  box22827_8_gram3_run0_eq

private def box22827_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_8_gram3_run0 0 0 4 6 (-54578645409167) false).map Grid.toRows)
private def box22827_8_gram3_left : Option (Grid 12) := box22827_8_gram3_leftRows.map Grid.ofRows
private theorem box22827_8_gram3_left_eq : splitChild? row22827Orientation.signs box22827_8_gram3_run0 0 0 4 6 (-54578645409167) false = box22827_8_gram3_left := by decide +kernel

private def box22827_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_8_gram3_run0 0 0 4 6 (-54578645409167) true).map Grid.toRows)
private def box22827_8_gram3_right : Option (Grid 12) := box22827_8_gram3_rightRows.map Grid.ofRows
private theorem box22827_8_gram3_right_eq : splitChild? row22827Orientation.signs box22827_8_gram3_run0 0 0 4 6 (-54578645409167) true = box22827_8_gram3_right := by decide +kernel

private theorem box22827_8_gram4_run : box22827_8_gram3_left.bind (run row22827Orientation.signs 0 0x0) = box22827_8_gram3_left :=
  run_from_zero row22827Orientation.signs 0 box22827_8_gram3_left

private def box22827_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_8_gram3_left 0 0 6 10 (78643329926921) false).map Grid.toRows)
private def box22827_8_gram4_left : Option (Grid 12) := box22827_8_gram4_leftRows.map Grid.ofRows
private theorem box22827_8_gram4_left_eq : splitChild? row22827Orientation.signs box22827_8_gram3_left 0 0 6 10 (78643329926921) false = box22827_8_gram4_left := by decide +kernel

private def box22827_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_8_gram3_left 0 0 6 10 (78643329926921) true).map Grid.toRows)
private def box22827_8_gram4_right : Option (Grid 12) := box22827_8_gram4_rightRows.map Grid.ofRows
private theorem box22827_8_gram4_right_eq : splitChild? row22827Orientation.signs box22827_8_gram3_left 0 0 6 10 (78643329926921) true = box22827_8_gram4_right := by decide +kernel

private def box22827_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_8_gram4_left.bind (run row22827Orientation.signs 4 0x85b665b7b8a676a4))).map Grid.toRows)
private def box22827_8_gram5_run0 : Option (Grid 12) := box22827_8_gram5_run0Rows.map Grid.ofRows
private theorem box22827_8_gram5_run0_eq : (box22827_8_gram4_left.bind (run row22827Orientation.signs 4 0x85b665b7b8a676a4)) = box22827_8_gram5_run0 := by decide +kernel

private theorem box22827_8_gram5_run : box22827_8_gram4_left.bind (run row22827Orientation.signs 4 0x85b665b7b8a676a4) = box22827_8_gram5_run0 :=
  box22827_8_gram5_run0_eq

private def box22827_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_8_gram5_run0 0 0 4 6 (-69665108681626) false).map Grid.toRows)
private def box22827_8_gram5_left : Option (Grid 12) := box22827_8_gram5_leftRows.map Grid.ofRows
private theorem box22827_8_gram5_left_eq : splitChild? row22827Orientation.signs box22827_8_gram5_run0 0 0 4 6 (-69665108681626) false = box22827_8_gram5_left := by decide +kernel

private def box22827_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_8_gram5_run0 0 0 4 6 (-69665108681626) true).map Grid.toRows)
private def box22827_8_gram5_right : Option (Grid 12) := box22827_8_gram5_rightRows.map Grid.ofRows
private theorem box22827_8_gram5_right_eq : splitChild? row22827Orientation.signs box22827_8_gram5_run0 0 0 4 6 (-69665108681626) true = box22827_8_gram5_right := by decide +kernel

private def box22827_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_8_gram5_left.bind (run row22827Orientation.signs 10 0x706470627642649042604096427676a460949064))).map Grid.toRows)
private def box22827_8_gram6_run0 : Option (Grid 12) := box22827_8_gram6_run0Rows.map Grid.ofRows
private theorem box22827_8_gram6_run0_eq : (box22827_8_gram5_left.bind (run row22827Orientation.signs 10 0x706470627642649042604096427676a460949064)) = box22827_8_gram6_run0 := by decide +kernel

private theorem box22827_8_gram6_run : box22827_8_gram5_left.bind (run row22827Orientation.signs 10 0x706470627642649042604096427676a460949064) = box22827_8_gram6_run0 :=
  box22827_8_gram6_run0_eq

def box22827_8_gram6 : Tree 12 := .close 10 0x706470627642649042604096427676a460949064
private theorem box22827_8_gram6_checked : box22827_8_gram6.checkToFrom row22827Orientation.signs (fun _ => false) box22827_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box22827_8_gram6_run (by decide +kernel)

private def box22827_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_8_gram5_right.bind (run row22827Orientation.signs 13 0x825353828532857185b7b7a48764826484bab4a6b486427676a4))).map Grid.toRows)
private def box22827_8_gram7_run0 : Option (Grid 12) := box22827_8_gram7_run0Rows.map Grid.ofRows
private theorem box22827_8_gram7_run0_eq : (box22827_8_gram5_right.bind (run row22827Orientation.signs 13 0x825353828532857185b7b7a48764826484bab4a6b486427676a4)) = box22827_8_gram7_run0 := by decide +kernel

private theorem box22827_8_gram7_run : box22827_8_gram5_right.bind (run row22827Orientation.signs 13 0x825353828532857185b7b7a48764826484bab4a6b486427676a4) = box22827_8_gram7_run0 :=
  box22827_8_gram7_run0_eq

def box22827_8_gram7 : Tree 12 := .close 13 0x825353828532857185b7b7a48764826484bab4a6b486427676a4
private theorem box22827_8_gram7_checked : box22827_8_gram7.checkToFrom row22827Orientation.signs (fun _ => false) box22827_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box22827_8_gram7_run (by decide +kernel)

def box22827_8_gram5 : Tree 12 := .split 4 0x85b665b7b8a676a4 4 6 (-69665108681626) box22827_8_gram6 box22827_8_gram7
private theorem box22827_8_gram5_checked : box22827_8_gram5.checkToFrom row22827Orientation.signs (fun _ => false) box22827_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box22827_8_gram5_run box22827_8_gram5_left_eq box22827_8_gram5_right_eq box22827_8_gram6_checked box22827_8_gram7_checked

private def box22827_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_8_gram4_right.bind (run row22827Orientation.signs 29 0x63b8b3a863a8a3b6b375b893753273b963b953b7b386a38673b5b375753273b963b9b386b37573b963b9b3a8a396b986976463a8b8a698a676a4))).map Grid.toRows)
private def box22827_8_gram8_run0 : Option (Grid 12) := box22827_8_gram8_run0Rows.map Grid.ofRows
private theorem box22827_8_gram8_run0_eq : (box22827_8_gram4_right.bind (run row22827Orientation.signs 29 0x63b8b3a863a8a3b6b375b893753273b963b953b7b386a38673b5b375753273b963b9b386b37573b963b9b3a8a396b986976463a8b8a698a676a4)) = box22827_8_gram8_run0 := by decide +kernel

private theorem box22827_8_gram8_run : box22827_8_gram4_right.bind (run row22827Orientation.signs 29 0x63b8b3a863a8a3b6b375b893753273b963b953b7b386a38673b5b375753273b963b9b386b37573b963b9b3a8a396b986976463a8b8a698a676a4) = box22827_8_gram8_run0 :=
  box22827_8_gram8_run0_eq

def box22827_8_gram8 : Tree 12 := .close 29 0x63b8b3a863a8a3b6b375b893753273b963b953b7b386a38673b5b375753273b963b9b386b37573b963b9b3a8a396b986976463a8b8a698a676a4
private theorem box22827_8_gram8_checked : box22827_8_gram8.checkToFrom row22827Orientation.signs (fun _ => false) box22827_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box22827_8_gram8_run (by decide +kernel)

def box22827_8_gram4 : Tree 12 := .split 0 0x0 6 10 (78643329926921) box22827_8_gram5 box22827_8_gram8
private theorem box22827_8_gram4_checked : box22827_8_gram4.checkToFrom row22827Orientation.signs (fun _ => false) box22827_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box22827_8_gram4_run box22827_8_gram4_left_eq box22827_8_gram4_right_eq box22827_8_gram5_checked box22827_8_gram8_checked

private def box22827_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_8_gram3_right.bind (run row22827Orientation.signs 3 0x65b7b4866194))).map Grid.toRows)
private def box22827_8_gram9_run0 : Option (Grid 12) := box22827_8_gram9_run0Rows.map Grid.ofRows
private theorem box22827_8_gram9_run0_eq : (box22827_8_gram3_right.bind (run row22827Orientation.signs 3 0x65b7b4866194)) = box22827_8_gram9_run0 := by decide +kernel

private theorem box22827_8_gram9_run : box22827_8_gram3_right.bind (run row22827Orientation.signs 3 0x65b7b4866194) = box22827_8_gram9_run0 :=
  box22827_8_gram9_run0_eq

private def box22827_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_8_gram9_run0 0 0 6 10 (78643329926921) false).map Grid.toRows)
private def box22827_8_gram9_left : Option (Grid 12) := box22827_8_gram9_leftRows.map Grid.ofRows
private theorem box22827_8_gram9_left_eq : splitChild? row22827Orientation.signs box22827_8_gram9_run0 0 0 6 10 (78643329926921) false = box22827_8_gram9_left := by decide +kernel

private def box22827_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_8_gram9_run0 0 0 6 10 (78643329926921) true).map Grid.toRows)
private def box22827_8_gram9_right : Option (Grid 12) := box22827_8_gram9_rightRows.map Grid.ofRows
private theorem box22827_8_gram9_right_eq : splitChild? row22827Orientation.signs box22827_8_gram9_run0 0 0 6 10 (78643329926921) true = box22827_8_gram9_right := by decide +kernel

private def box22827_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_8_gram9_left.bind (run row22827Orientation.signs 22 0x2153803250813210218521538032851080525081851085b785b698a68764806498ba84ba65b7b8a6b4a676a4))).map Grid.toRows)
private def box22827_8_gram10_run0 : Option (Grid 12) := box22827_8_gram10_run0Rows.map Grid.ofRows
private theorem box22827_8_gram10_run0_eq : (box22827_8_gram9_left.bind (run row22827Orientation.signs 22 0x2153803250813210218521538032851080525081851085b785b698a68764806498ba84ba65b7b8a6b4a676a4)) = box22827_8_gram10_run0 := by decide +kernel

private theorem box22827_8_gram10_run : box22827_8_gram9_left.bind (run row22827Orientation.signs 22 0x2153803250813210218521538032851080525081851085b785b698a68764806498ba84ba65b7b8a6b4a676a4) = box22827_8_gram10_run0 :=
  box22827_8_gram10_run0_eq

private def box22827_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_8_gram10_run0 0 0 4 6 (-39492182136709) false).map Grid.toRows)
private def box22827_8_gram10_left : Option (Grid 12) := box22827_8_gram10_leftRows.map Grid.ofRows
private theorem box22827_8_gram10_left_eq : splitChild? row22827Orientation.signs box22827_8_gram10_run0 0 0 4 6 (-39492182136709) false = box22827_8_gram10_left := by decide +kernel

private def box22827_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_8_gram10_run0 0 0 4 6 (-39492182136709) true).map Grid.toRows)
private def box22827_8_gram10_right : Option (Grid 12) := box22827_8_gram10_rightRows.map Grid.ofRows
private theorem box22827_8_gram10_right_eq : splitChild? row22827Orientation.signs box22827_8_gram10_run0 0 0 4 6 (-39492182136709) true = box22827_8_gram10_right := by decide +kernel

private def box22827_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_8_gram10_left.bind (run row22827Orientation.signs 21 0x835285b73285876482645382853285718761321084ba85b7b4a64276218576a461848764215385103210))).map Grid.toRows)
private def box22827_8_gram11_run0 : Option (Grid 12) := box22827_8_gram11_run0Rows.map Grid.ofRows
private theorem box22827_8_gram11_run0_eq : (box22827_8_gram10_left.bind (run row22827Orientation.signs 21 0x835285b73285876482645382853285718761321084ba85b7b4a64276218576a461848764215385103210)) = box22827_8_gram11_run0 := by decide +kernel

private theorem box22827_8_gram11_run : box22827_8_gram10_left.bind (run row22827Orientation.signs 21 0x835285b73285876482645382853285718761321084ba85b7b4a64276218576a461848764215385103210) = box22827_8_gram11_run0 :=
  box22827_8_gram11_run0_eq

def box22827_8_gram11 : Tree 12 := .close 21 0x835285b73285876482645382853285718761321084ba85b7b4a64276218576a461848764215385103210
private theorem box22827_8_gram11_checked : box22827_8_gram11.checkToFrom row22827Orientation.signs (fun _ => false) box22827_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box22827_8_gram11_run (by decide +kernel)

private def box22827_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_8_gram10_right.bind (run row22827Orientation.signs 8 0x82535382853285b78296876492644260))).map Grid.toRows)
private def box22827_8_gram12_run0 : Option (Grid 12) := box22827_8_gram12_run0Rows.map Grid.ofRows
private theorem box22827_8_gram12_run0_eq : (box22827_8_gram10_right.bind (run row22827Orientation.signs 8 0x82535382853285b78296876492644260)) = box22827_8_gram12_run0 := by decide +kernel

private theorem box22827_8_gram12_run : box22827_8_gram10_right.bind (run row22827Orientation.signs 8 0x82535382853285b78296876492644260) = box22827_8_gram12_run0 :=
  box22827_8_gram12_run0_eq

def box22827_8_gram12 : Tree 12 := .close 8 0x82535382853285b78296876492644260
private theorem box22827_8_gram12_checked : box22827_8_gram12.checkToFrom row22827Orientation.signs (fun _ => false) box22827_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box22827_8_gram12_run (by decide +kernel)

def box22827_8_gram10 : Tree 12 := .split 22 0x2153803250813210218521538032851080525081851085b785b698a68764806498ba84ba65b7b8a6b4a676a4 4 6 (-39492182136709) box22827_8_gram11 box22827_8_gram12
private theorem box22827_8_gram10_checked : box22827_8_gram10.checkToFrom row22827Orientation.signs (fun _ => false) box22827_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box22827_8_gram10_run box22827_8_gram10_left_eq box22827_8_gram10_right_eq box22827_8_gram11_checked box22827_8_gram12_checked

private def box22827_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_8_gram9_right.bind (run row22827Orientation.signs 7 0x85b66571618484bab8a6b4a676a4))).map Grid.toRows)
private def box22827_8_gram13_run0 : Option (Grid 12) := box22827_8_gram13_run0Rows.map Grid.ofRows
private theorem box22827_8_gram13_run0_eq : (box22827_8_gram9_right.bind (run row22827Orientation.signs 7 0x85b66571618484bab8a6b4a676a4)) = box22827_8_gram13_run0 := by decide +kernel

private theorem box22827_8_gram13_run : box22827_8_gram9_right.bind (run row22827Orientation.signs 7 0x85b66571618484bab8a6b4a676a4) = box22827_8_gram13_run0 :=
  box22827_8_gram13_run0_eq

private def box22827_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_8_gram13_run0 0 0 4 6 (-39492182136709) false).map Grid.toRows)
private def box22827_8_gram13_left : Option (Grid 12) := box22827_8_gram13_leftRows.map Grid.ofRows
private theorem box22827_8_gram13_left_eq : splitChild? row22827Orientation.signs box22827_8_gram13_run0 0 0 4 6 (-39492182136709) false = box22827_8_gram13_left := by decide +kernel

private def box22827_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_8_gram13_run0 0 0 4 6 (-39492182136709) true).map Grid.toRows)
private def box22827_8_gram13_right : Option (Grid 12) := box22827_8_gram13_rightRows.map Grid.ofRows
private theorem box22827_8_gram13_right_eq : splitChild? row22827Orientation.signs box22827_8_gram13_run0 0 0 4 6 (-39492182136709) true = box22827_8_gram13_right := by decide +kernel

private def box22827_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_8_gram13_left.bind (run row22827Orientation.signs 32 0xb753b38273825382753273212130b386b286738532857194825353828532851063b985b791b785b6b98698649764876482648064657184ba98a6b4a6427676a4))).map Grid.toRows)
private def box22827_8_gram14_run0 : Option (Grid 12) := box22827_8_gram14_run0Rows.map Grid.ofRows
private theorem box22827_8_gram14_run0_eq : (box22827_8_gram13_left.bind (run row22827Orientation.signs 32 0xb753b38273825382753273212130b386b286738532857194825353828532851063b985b791b785b6b98698649764876482648064657184ba98a6b4a6427676a4)) = box22827_8_gram14_run0 := by decide +kernel

private theorem box22827_8_gram14_run : box22827_8_gram13_left.bind (run row22827Orientation.signs 32 0xb753b38273825382753273212130b386b286738532857194825353828532851063b985b791b785b6b98698649764876482648064657184ba98a6b4a6427676a4) = box22827_8_gram14_run0 :=
  box22827_8_gram14_run0_eq

def box22827_8_gram14 : Tree 12 := .close 32 0xb753b38273825382753273212130b386b286738532857194825353828532851063b985b791b785b6b98698649764876482648064657184ba98a6b4a6427676a4
private theorem box22827_8_gram14_checked : box22827_8_gram14.checkToFrom row22827Orientation.signs (fun _ => false) box22827_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box22827_8_gram14_run (by decide +kernel)

private def box22827_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_8_gram13_right.bind (run row22827Orientation.signs 11 0x82535382853285b787648264851084a6427676a48064))).map Grid.toRows)
private def box22827_8_gram15_run0 : Option (Grid 12) := box22827_8_gram15_run0Rows.map Grid.ofRows
private theorem box22827_8_gram15_run0_eq : (box22827_8_gram13_right.bind (run row22827Orientation.signs 11 0x82535382853285b787648264851084a6427676a48064)) = box22827_8_gram15_run0 := by decide +kernel

private theorem box22827_8_gram15_run : box22827_8_gram13_right.bind (run row22827Orientation.signs 11 0x82535382853285b787648264851084a6427676a48064) = box22827_8_gram15_run0 :=
  box22827_8_gram15_run0_eq

def box22827_8_gram15 : Tree 12 := .close 11 0x82535382853285b787648264851084a6427676a48064
private theorem box22827_8_gram15_checked : box22827_8_gram15.checkToFrom row22827Orientation.signs (fun _ => false) box22827_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box22827_8_gram15_run (by decide +kernel)

def box22827_8_gram13 : Tree 12 := .split 7 0x85b66571618484bab8a6b4a676a4 4 6 (-39492182136709) box22827_8_gram14 box22827_8_gram15
private theorem box22827_8_gram13_checked : box22827_8_gram13.checkToFrom row22827Orientation.signs (fun _ => false) box22827_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box22827_8_gram13_run box22827_8_gram13_left_eq box22827_8_gram13_right_eq box22827_8_gram14_checked box22827_8_gram15_checked

def box22827_8_gram9 : Tree 12 := .split 3 0x65b7b4866194 6 10 (78643329926921) box22827_8_gram10 box22827_8_gram13
private theorem box22827_8_gram9_checked : box22827_8_gram9.checkToFrom row22827Orientation.signs (fun _ => false) box22827_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box22827_8_gram9_run box22827_8_gram9_left_eq box22827_8_gram9_right_eq box22827_8_gram10_checked box22827_8_gram13_checked

def box22827_8_gram3 : Tree 12 := .split 2 0x98bab8a6 4 6 (-54578645409167) box22827_8_gram4 box22827_8_gram9
private theorem box22827_8_gram3_checked : box22827_8_gram3.checkToFrom row22827Orientation.signs (fun _ => false) box22827_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box22827_8_gram3_run box22827_8_gram3_left_eq box22827_8_gram3_right_eq box22827_8_gram4_checked box22827_8_gram9_checked

def box22827_8_gram1 : Tree 12 := .split 18 0x321021538032502121303210215321303210215321303210215321303210215321303210 6 10 (60564126239364) box22827_8_gram2 box22827_8_gram3
private theorem box22827_8_gram1_checked : box22827_8_gram1.checkToFrom row22827Orientation.signs (fun _ => false) box22827_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box22827_8_gram1_run box22827_8_gram1_left_eq box22827_8_gram1_right_eq box22827_8_gram2_checked box22827_8_gram3_checked

private def box22827_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_8_gram0_right.bind (run row22827Orientation.signs 31 0x53a8a5b685b6a3b6a6b365b3b8936573986363a9b3a863a8a3b6a38673b5b89363a963a8a3b6b3869863b87187212130321063a963a876a4215321303210))).map Grid.toRows)
private def box22827_8_gram16_run0 : Option (Grid 12) := box22827_8_gram16_run0Rows.map Grid.ofRows
private theorem box22827_8_gram16_run0_eq : (box22827_8_gram0_right.bind (run row22827Orientation.signs 31 0x53a8a5b685b6a3b6a6b365b3b8936573986363a9b3a863a8a3b6a38673b5b89363a963a8a3b6b3869863b87187212130321063a963a876a4215321303210)) = box22827_8_gram16_run0 := by decide +kernel

private theorem box22827_8_gram16_run : box22827_8_gram0_right.bind (run row22827Orientation.signs 31 0x53a8a5b685b6a3b6a6b365b3b8936573986363a9b3a863a8a3b6a38673b5b89363a963a8a3b6b3869863b87187212130321063a963a876a4215321303210) = box22827_8_gram16_run0 :=
  box22827_8_gram16_run0_eq

def box22827_8_gram16 : Tree 12 := .close 31 0x53a8a5b685b6a3b6a6b365b3b8936573986363a9b3a863a8a3b6a38673b5b89363a963a8a3b6b3869863b87187212130321063a963a876a4215321303210
private theorem box22827_8_gram16_checked : box22827_8_gram16.checkToFrom row22827Orientation.signs (fun _ => false) box22827_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box22827_8_gram16_run (by decide +kernel)

def box22827_8_gram0 : Tree 12 := .split 10 0x21533210b375b3a9b175a674a382738273516490 6 10 (96722533614478) box22827_8_gram1 box22827_8_gram16
private theorem box22827_8_gram0_checked : box22827_8_gram0.checkToFrom row22827Orientation.signs (fun _ => false) box22827_8_start = true :=
  Tree.checkToFrom_split_eq box22827_8_gram0_run box22827_8_gram0_left_eq box22827_8_gram0_right_eq box22827_8_gram1_checked box22827_8_gram16_checked

def box22827_8 : CoherenceTree 12 := .box box22827_8_gram0

theorem box22827_8_checked : box22827_8.withAngles row22827Pattern row22827Orientation.signs row22827Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22827Pattern) (s := row22827Orientation.signs) (cuts := row22827Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box22827_8_gram0)
    box22827_8_start_eq box22827_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
