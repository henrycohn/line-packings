module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_3_gram241_run : box17503_3_gram1_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram1_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram1_right

private def box17503_3_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1_right 0 0 1 8 (96362820814061) false).map Grid.toRows)
private def box17503_3_gram241_left : Option (Grid 11) := box17503_3_gram241_leftRows.map Grid.ofRows
private theorem box17503_3_gram241_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1_right 0 0 1 8 (96362820814061) false = box17503_3_gram241_left := by decide +kernel

private def box17503_3_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1_right 0 0 1 8 (96362820814061) true).map Grid.toRows)
private def box17503_3_gram241_right : Option (Grid 11) := box17503_3_gram241_rightRows.map Grid.ofRows
private theorem box17503_3_gram241_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1_right 0 0 1 8 (96362820814061) true = box17503_3_gram241_right := by decide +kernel

private def box17503_3_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram241_left.bind (run row17503Orientation.signs 8 0x20a1a281a081a87181a7a18787a3a871a38787a3a871a38787a3a871a38787a3a38787a1a87187a1))).map Grid.toRows)
private def box17503_3_gram242_run0 : Option (Grid 11) := box17503_3_gram242_run0Rows.map Grid.ofRows
private theorem box17503_3_gram242_run0_eq : (box17503_3_gram241_left.bind (run row17503Orientation.signs 8 0x20a1a281a081a87181a7a18787a3a871a38787a3a871a38787a3a871a38787a3a38787a1a87187a1)) = box17503_3_gram242_run0 := by decide +kernel

private def box17503_3_gram242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram242_run0.bind (run row17503Orientation.signs 8 0x20a1a281a081a87181a7a18787a3a871a38787a3a871a387))).map Grid.toRows)
private def box17503_3_gram242_run8 : Option (Grid 11) := box17503_3_gram242_run8Rows.map Grid.ofRows
private theorem box17503_3_gram242_run8_eq : (box17503_3_gram242_run0.bind (run row17503Orientation.signs 8 0x20a1a281a081a87181a7a18787a3a871a38787a3a871a387)) = box17503_3_gram242_run8 := by decide +kernel

private def box17503_3_gram242_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram242_run8.bind (run row17503Orientation.signs 4 0x20a1a281a081a871))).map Grid.toRows)
private def box17503_3_gram242_run16 : Option (Grid 11) := box17503_3_gram242_run16Rows.map Grid.ofRows
private theorem box17503_3_gram242_run16_eq : (box17503_3_gram242_run8.bind (run row17503Orientation.signs 4 0x20a1a281a081a871)) = box17503_3_gram242_run16 := by decide +kernel

private theorem box17503_3_gram242_run : box17503_3_gram241_left.bind (run row17503Orientation.signs 20 0x20a1a281a081a87181a7a18787a3a871a38787a3a871a38787a3a871a38787a3a38787a1a87187a1) = box17503_3_gram242_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x20a1a281a081a87181a7a18787a3a871a38787a3a871a38787a3a871a38787a3a38787a1a87187a1 box17503_3_gram242_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x20a1a281a081a87181a7a18787a3a871a38787a3a871a387 box17503_3_gram242_run8_eq (box17503_3_gram242_run16_eq))

def box17503_3_gram242 : Tree 11 := .close 20 0x20a1a281a081a87181a7a18787a3a871a38787a3a871a38787a3a871a38787a3a38787a1a87187a1
private theorem box17503_3_gram242_checked : box17503_3_gram242.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram241_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram242_run (by decide +kernel)

private theorem box17503_3_gram243_run : box17503_3_gram241_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram241_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram241_right

private def box17503_3_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram241_right 0 0 8 10 (-41571745234832) false).map Grid.toRows)
private def box17503_3_gram243_left : Option (Grid 11) := box17503_3_gram243_leftRows.map Grid.ofRows
private theorem box17503_3_gram243_left_eq : splitChild? row17503Orientation.signs box17503_3_gram241_right 0 0 8 10 (-41571745234832) false = box17503_3_gram243_left := by decide +kernel

private def box17503_3_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram241_right 0 0 8 10 (-41571745234832) true).map Grid.toRows)
private def box17503_3_gram243_right : Option (Grid 11) := box17503_3_gram243_rightRows.map Grid.ofRows
private theorem box17503_3_gram243_right_eq : splitChild? row17503Orientation.signs box17503_3_gram241_right 0 0 8 10 (-41571745234832) true = box17503_3_gram243_right := by decide +kernel

private theorem box17503_3_gram244_run : box17503_3_gram243_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram243_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram243_left

private def box17503_3_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram243_left 0 0 1 10 (41571745234831) false).map Grid.toRows)
private def box17503_3_gram244_left : Option (Grid 11) := box17503_3_gram244_leftRows.map Grid.ofRows
private theorem box17503_3_gram244_left_eq : splitChild? row17503Orientation.signs box17503_3_gram243_left 0 0 1 10 (41571745234831) false = box17503_3_gram244_left := by decide +kernel

private def box17503_3_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram243_left 0 0 1 10 (41571745234831) true).map Grid.toRows)
private def box17503_3_gram244_right : Option (Grid 11) := box17503_3_gram244_rightRows.map Grid.ofRows
private theorem box17503_3_gram244_right_eq : splitChild? row17503Orientation.signs box17503_3_gram243_left 0 0 1 10 (41571745234831) true = box17503_3_gram244_right := by decide +kernel

private theorem box17503_3_gram245_run : box17503_3_gram244_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram244_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram244_left

private def box17503_3_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram244_left 0 0 1 8 (146150007504197) false).map Grid.toRows)
private def box17503_3_gram245_left : Option (Grid 11) := box17503_3_gram245_leftRows.map Grid.ofRows
private theorem box17503_3_gram245_left_eq : splitChild? row17503Orientation.signs box17503_3_gram244_left 0 0 1 8 (146150007504197) false = box17503_3_gram245_left := by decide +kernel

private def box17503_3_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram244_left 0 0 1 8 (146150007504197) true).map Grid.toRows)
private def box17503_3_gram245_right : Option (Grid 11) := box17503_3_gram245_rightRows.map Grid.ofRows
private theorem box17503_3_gram245_right_eq : splitChild? row17503Orientation.signs box17503_3_gram244_left 0 0 1 8 (146150007504197) true = box17503_3_gram245_right := by decide +kernel

private def box17503_3_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram245_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_3_gram246_run0 : Option (Grid 11) := box17503_3_gram246_run0Rows.map Grid.ofRows
private theorem box17503_3_gram246_run0_eq : (box17503_3_gram245_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_3_gram246_run0 := by decide +kernel

private theorem box17503_3_gram246_run : box17503_3_gram245_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_3_gram246_run0 :=
  box17503_3_gram246_run0_eq

def box17503_3_gram246 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_3_gram246_checked : box17503_3_gram246.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram245_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram246_run (by decide +kernel)

private theorem box17503_3_gram247_run : box17503_3_gram245_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram245_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram245_right

private def box17503_3_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram245_right 0 0 1 10 (15844170408247) false).map Grid.toRows)
private def box17503_3_gram247_left : Option (Grid 11) := box17503_3_gram247_leftRows.map Grid.ofRows
private theorem box17503_3_gram247_left_eq : splitChild? row17503Orientation.signs box17503_3_gram245_right 0 0 1 10 (15844170408247) false = box17503_3_gram247_left := by decide +kernel

private def box17503_3_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram245_right 0 0 1 10 (15844170408247) true).map Grid.toRows)
private def box17503_3_gram247_right : Option (Grid 11) := box17503_3_gram247_rightRows.map Grid.ofRows
private theorem box17503_3_gram247_right_eq : splitChild? row17503Orientation.signs box17503_3_gram245_right 0 0 1 10 (15844170408247) true = box17503_3_gram247_right := by decide +kernel

private def box17503_3_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram247_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_3_gram248_run0 : Option (Grid 11) := box17503_3_gram248_run0Rows.map Grid.ofRows
private theorem box17503_3_gram248_run0_eq : (box17503_3_gram247_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_3_gram248_run0 := by decide +kernel

private theorem box17503_3_gram248_run : box17503_3_gram247_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_3_gram248_run0 :=
  box17503_3_gram248_run0_eq

def box17503_3_gram248 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_3_gram248_checked : box17503_3_gram248.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram247_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram248_run (by decide +kernel)

private theorem box17503_3_gram249_run : box17503_3_gram247_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram247_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram247_right

private def box17503_3_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram247_right 0 0 8 10 (-67299320061416) false).map Grid.toRows)
private def box17503_3_gram249_left : Option (Grid 11) := box17503_3_gram249_leftRows.map Grid.ofRows
private theorem box17503_3_gram249_left_eq : splitChild? row17503Orientation.signs box17503_3_gram247_right 0 0 8 10 (-67299320061416) false = box17503_3_gram249_left := by decide +kernel

private def box17503_3_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram247_right 0 0 8 10 (-67299320061416) true).map Grid.toRows)
private def box17503_3_gram249_right : Option (Grid 11) := box17503_3_gram249_rightRows.map Grid.ofRows
private theorem box17503_3_gram249_right_eq : splitChild? row17503Orientation.signs box17503_3_gram247_right 0 0 8 10 (-67299320061416) true = box17503_3_gram249_right := by decide +kernel

private def box17503_3_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram249_left.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97484a174a19781748184318270723075a881a7a18791837083817387a171a887a3a381))).map Grid.toRows)
private def box17503_3_gram250_run0 : Option (Grid 11) := box17503_3_gram250_run0Rows.map Grid.ofRows
private theorem box17503_3_gram250_run0_eq : (box17503_3_gram249_left.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97484a174a19781748184318270723075a881a7a18791837083817387a171a887a3a381)) = box17503_3_gram250_run0 := by decide +kernel

private def box17503_3_gram250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram250_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97484a174a19781748184318270723075a881a7))).map Grid.toRows)
private def box17503_3_gram250_run8 : Option (Grid 11) := box17503_3_gram250_run8Rows.map Grid.ofRows
private theorem box17503_3_gram250_run8_eq : (box17503_3_gram250_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97484a174a19781748184318270723075a881a7)) = box17503_3_gram250_run8 := by decide +kernel

private def box17503_3_gram250_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram250_run8.bind (run row17503Orientation.signs 7 0x21a99276a28572859184a97484a1))).map Grid.toRows)
private def box17503_3_gram250_run16 : Option (Grid 11) := box17503_3_gram250_run16Rows.map Grid.ofRows
private theorem box17503_3_gram250_run16_eq : (box17503_3_gram250_run8.bind (run row17503Orientation.signs 7 0x21a99276a28572859184a97484a1)) = box17503_3_gram250_run16 := by decide +kernel

private theorem box17503_3_gram250_run : box17503_3_gram249_left.bind (run row17503Orientation.signs 23 0x21a99276a28572859184a97484a174a19781748184318270723075a881a7a18791837083817387a171a887a3a381) = box17503_3_gram250_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a99276a28572859184a97484a174a19781748184318270723075a881a7a18791837083817387a171a887a3a381 box17503_3_gram250_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a99276a28572859184a97484a174a19781748184318270723075a881a7 box17503_3_gram250_run8_eq (box17503_3_gram250_run16_eq))

def box17503_3_gram250 : Tree 11 := .close 23 0x21a99276a28572859184a97484a174a19781748184318270723075a881a7a18791837083817387a171a887a3a381
private theorem box17503_3_gram250_checked : box17503_3_gram250.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram249_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram250_run (by decide +kernel)

private def box17503_3_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram249_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_3_gram251_run0 : Option (Grid 11) := box17503_3_gram251_run0Rows.map Grid.ofRows
private theorem box17503_3_gram251_run0_eq : (box17503_3_gram249_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_3_gram251_run0 := by decide +kernel

private theorem box17503_3_gram251_run : box17503_3_gram249_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_3_gram251_run0 :=
  box17503_3_gram251_run0_eq

def box17503_3_gram251 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_3_gram251_checked : box17503_3_gram251.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram249_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram251_run (by decide +kernel)

def box17503_3_gram249 : Tree 11 := .split 0 0x0 8 10 (-67299320061416) box17503_3_gram250 box17503_3_gram251
private theorem box17503_3_gram249_checked : box17503_3_gram249.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram247_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram249_run box17503_3_gram249_left_eq box17503_3_gram249_right_eq box17503_3_gram250_checked box17503_3_gram251_checked

def box17503_3_gram247 : Tree 11 := .split 0 0x0 1 10 (15844170408247) box17503_3_gram248 box17503_3_gram249
private theorem box17503_3_gram247_checked : box17503_3_gram247.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram245_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram247_run box17503_3_gram247_left_eq box17503_3_gram247_right_eq box17503_3_gram248_checked box17503_3_gram249_checked

def box17503_3_gram245 : Tree 11 := .split 0 0x0 1 8 (146150007504197) box17503_3_gram246 box17503_3_gram247
private theorem box17503_3_gram245_checked : box17503_3_gram245.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram244_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram245_run box17503_3_gram245_left_eq box17503_3_gram245_right_eq box17503_3_gram246_checked box17503_3_gram247_checked

private theorem box17503_3_gram252_run : box17503_3_gram244_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram244_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram244_right

private def box17503_3_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram244_right 0 0 1 8 (146150007504197) false).map Grid.toRows)
private def box17503_3_gram252_left : Option (Grid 11) := box17503_3_gram252_leftRows.map Grid.ofRows
private theorem box17503_3_gram252_left_eq : splitChild? row17503Orientation.signs box17503_3_gram244_right 0 0 1 8 (146150007504197) false = box17503_3_gram252_left := by decide +kernel

private def box17503_3_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram244_right 0 0 1 8 (146150007504197) true).map Grid.toRows)
private def box17503_3_gram252_right : Option (Grid 11) := box17503_3_gram252_rightRows.map Grid.ofRows
private theorem box17503_3_gram252_right_eq : splitChild? row17503Orientation.signs box17503_3_gram244_right 0 0 1 8 (146150007504197) true = box17503_3_gram252_right := by decide +kernel

private theorem box17503_3_gram253_run : box17503_3_gram252_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram252_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram252_left

private def box17503_3_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram252_left 0 0 1 10 (67299320061414) false).map Grid.toRows)
private def box17503_3_gram253_left : Option (Grid 11) := box17503_3_gram253_leftRows.map Grid.ofRows
private theorem box17503_3_gram253_left_eq : splitChild? row17503Orientation.signs box17503_3_gram252_left 0 0 1 10 (67299320061414) false = box17503_3_gram253_left := by decide +kernel

private def box17503_3_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram252_left 0 0 1 10 (67299320061414) true).map Grid.toRows)
private def box17503_3_gram253_right : Option (Grid 11) := box17503_3_gram253_rightRows.map Grid.ofRows
private theorem box17503_3_gram253_right_eq : splitChild? row17503Orientation.signs box17503_3_gram252_left 0 0 1 10 (67299320061414) true = box17503_3_gram253_right := by decide +kernel

private def box17503_3_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram253_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_3_gram254_run0 : Option (Grid 11) := box17503_3_gram254_run0Rows.map Grid.ofRows
private theorem box17503_3_gram254_run0_eq : (box17503_3_gram253_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_3_gram254_run0 := by decide +kernel

private theorem box17503_3_gram254_run : box17503_3_gram253_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_3_gram254_run0 :=
  box17503_3_gram254_run0_eq

def box17503_3_gram254 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_3_gram254_checked : box17503_3_gram254.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram253_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram254_run (by decide +kernel)

private def box17503_3_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram253_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_3_gram255_run0 : Option (Grid 11) := box17503_3_gram255_run0Rows.map Grid.ofRows
private theorem box17503_3_gram255_run0_eq : (box17503_3_gram253_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_3_gram255_run0 := by decide +kernel

private theorem box17503_3_gram255_run : box17503_3_gram253_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_3_gram255_run0 :=
  box17503_3_gram255_run0_eq

private def box17503_3_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram255_run0 0 0 8 10 (-67299320061416) false).map Grid.toRows)
private def box17503_3_gram255_left : Option (Grid 11) := box17503_3_gram255_leftRows.map Grid.ofRows
private theorem box17503_3_gram255_left_eq : splitChild? row17503Orientation.signs box17503_3_gram255_run0 0 0 8 10 (-67299320061416) false = box17503_3_gram255_left := by decide +kernel

private def box17503_3_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram255_run0 0 0 8 10 (-67299320061416) true).map Grid.toRows)
private def box17503_3_gram255_right : Option (Grid 11) := box17503_3_gram255_rightRows.map Grid.ofRows
private theorem box17503_3_gram255_right_eq : splitChild? row17503Orientation.signs box17503_3_gram255_run0 0 0 8 10 (-67299320061416) true = box17503_3_gram255_right := by decide +kernel

private def box17503_3_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram255_left.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a25151a8518353a8a083a381))).map Grid.toRows)
private def box17503_3_gram256_run0 : Option (Grid 11) := box17503_3_gram256_run0Rows.map Grid.ofRows
private theorem box17503_3_gram256_run0_eq : (box17503_3_gram255_left.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a25151a8518353a8a083a381)) = box17503_3_gram256_run0 := by decide +kernel

private def box17503_3_gram256_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram256_run0.bind (run row17503Orientation.signs 2 0xa28582a1))).map Grid.toRows)
private def box17503_3_gram256_run8 : Option (Grid 11) := box17503_3_gram256_run8Rows.map Grid.ofRows
private theorem box17503_3_gram256_run8_eq : (box17503_3_gram256_run0.bind (run row17503Orientation.signs 2 0xa28582a1)) = box17503_3_gram256_run8 := by decide +kernel

private theorem box17503_3_gram256_run : box17503_3_gram255_left.bind (run row17503Orientation.signs 10 0xa28582a1a28582a1a25151a8518353a8a083a381) = box17503_3_gram256_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a1a28582a1a25151a8518353a8a083a381 box17503_3_gram256_run0_eq (box17503_3_gram256_run8_eq)

private def box17503_3_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram256_run8 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram256_left : Option (Grid 11) := box17503_3_gram256_leftRows.map Grid.ofRows
private theorem box17503_3_gram256_left_eq : splitChild? row17503Orientation.signs box17503_3_gram256_run8 0 0 1 8 (121256414159129) false = box17503_3_gram256_left := by decide +kernel

private def box17503_3_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram256_run8 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram256_right : Option (Grid 11) := box17503_3_gram256_rightRows.map Grid.ofRows
private theorem box17503_3_gram256_right_eq : splitChild? row17503Orientation.signs box17503_3_gram256_run8 0 0 1 8 (121256414159129) true = box17503_3_gram256_right := by decide +kernel

private def box17503_3_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram256_left.bind (run row17503Orientation.signs 3 0xa87387a18731))).map Grid.toRows)
private def box17503_3_gram257_run0 : Option (Grid 11) := box17503_3_gram257_run0Rows.map Grid.ofRows
private theorem box17503_3_gram257_run0_eq : (box17503_3_gram256_left.bind (run row17503Orientation.signs 3 0xa87387a18731)) = box17503_3_gram257_run0 := by decide +kernel

private theorem box17503_3_gram257_run : box17503_3_gram256_left.bind (run row17503Orientation.signs 3 0xa87387a18731) = box17503_3_gram257_run0 :=
  box17503_3_gram257_run0_eq

def box17503_3_gram257 : Tree 11 := .close 3 0xa87387a18731
private theorem box17503_3_gram257_checked : box17503_3_gram257.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram256_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram257_run (by decide +kernel)

private def box17503_3_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram256_right.bind (run row17503Orientation.signs 8 0x721021a99276a2857285a9747183708387a175a174a197817481873182a075a871a851a8a285918487a384a182a1a381a0818031))).map Grid.toRows)
private def box17503_3_gram258_run0 : Option (Grid 11) := box17503_3_gram258_run0Rows.map Grid.ofRows
private theorem box17503_3_gram258_run0_eq : (box17503_3_gram256_right.bind (run row17503Orientation.signs 8 0x721021a99276a2857285a9747183708387a175a174a197817481873182a075a871a851a8a285918487a384a182a1a381a0818031)) = box17503_3_gram258_run0 := by decide +kernel

private def box17503_3_gram258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram258_run0.bind (run row17503Orientation.signs 8 0x721021a99276a2857285a9747183708387a175a174a197817481873182a075a871a851a8))).map Grid.toRows)
private def box17503_3_gram258_run8 : Option (Grid 11) := box17503_3_gram258_run8Rows.map Grid.ofRows
private theorem box17503_3_gram258_run8_eq : (box17503_3_gram258_run0.bind (run row17503Orientation.signs 8 0x721021a99276a2857285a9747183708387a175a174a197817481873182a075a871a851a8)) = box17503_3_gram258_run8 := by decide +kernel

private def box17503_3_gram258_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram258_run8.bind (run row17503Orientation.signs 8 0x721021a99276a2857285a9747183708387a175a1))).map Grid.toRows)
private def box17503_3_gram258_run16 : Option (Grid 11) := box17503_3_gram258_run16Rows.map Grid.ofRows
private theorem box17503_3_gram258_run16_eq : (box17503_3_gram258_run8.bind (run row17503Orientation.signs 8 0x721021a99276a2857285a9747183708387a175a1)) = box17503_3_gram258_run16 := by decide +kernel

private def box17503_3_gram258_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram258_run16.bind (run row17503Orientation.signs 2 0x721021a9))).map Grid.toRows)
private def box17503_3_gram258_run24 : Option (Grid 11) := box17503_3_gram258_run24Rows.map Grid.ofRows
private theorem box17503_3_gram258_run24_eq : (box17503_3_gram258_run16.bind (run row17503Orientation.signs 2 0x721021a9)) = box17503_3_gram258_run24 := by decide +kernel

private theorem box17503_3_gram258_run : box17503_3_gram256_right.bind (run row17503Orientation.signs 26 0x721021a99276a2857285a9747183708387a175a174a197817481873182a075a871a851a8a285918487a384a182a1a381a0818031) = box17503_3_gram258_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x721021a99276a2857285a9747183708387a175a174a197817481873182a075a871a851a8a285918487a384a182a1a381a0818031 box17503_3_gram258_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x721021a99276a2857285a9747183708387a175a174a197817481873182a075a871a851a8 box17503_3_gram258_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x721021a99276a2857285a9747183708387a175a1 box17503_3_gram258_run16_eq (box17503_3_gram258_run24_eq)))

def box17503_3_gram258 : Tree 11 := .close 26 0x721021a99276a2857285a9747183708387a175a174a197817481873182a075a871a851a8a285918487a384a182a1a381a0818031
private theorem box17503_3_gram258_checked : box17503_3_gram258.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram256_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram258_run (by decide +kernel)

def box17503_3_gram256 : Tree 11 := .split 10 0xa28582a1a28582a1a25151a8518353a8a083a381 1 8 (121256414159129) box17503_3_gram257 box17503_3_gram258
private theorem box17503_3_gram256_checked : box17503_3_gram256.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram255_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram256_run box17503_3_gram256_left_eq box17503_3_gram256_right_eq box17503_3_gram257_checked box17503_3_gram258_checked

private def box17503_3_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram255_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_3_gram259_run0 : Option (Grid 11) := box17503_3_gram259_run0Rows.map Grid.ofRows
private theorem box17503_3_gram259_run0_eq : (box17503_3_gram255_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_3_gram259_run0 := by decide +kernel

private theorem box17503_3_gram259_run : box17503_3_gram255_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_3_gram259_run0 :=
  box17503_3_gram259_run0_eq

def box17503_3_gram259 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_3_gram259_checked : box17503_3_gram259.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram255_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram259_run (by decide +kernel)

def box17503_3_gram255 : Tree 11 := .split 1 0xa371 8 10 (-67299320061416) box17503_3_gram256 box17503_3_gram259
private theorem box17503_3_gram255_checked : box17503_3_gram255.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram253_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram255_run box17503_3_gram255_left_eq box17503_3_gram255_right_eq box17503_3_gram256_checked box17503_3_gram259_checked

def box17503_3_gram253 : Tree 11 := .split 0 0x0 1 10 (67299320061414) box17503_3_gram254 box17503_3_gram255
private theorem box17503_3_gram253_checked : box17503_3_gram253.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram252_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram253_run box17503_3_gram253_left_eq box17503_3_gram253_right_eq box17503_3_gram254_checked box17503_3_gram255_checked

private def box17503_3_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram252_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_3_gram260_run0 : Option (Grid 11) := box17503_3_gram260_run0Rows.map Grid.ofRows
private theorem box17503_3_gram260_run0_eq : (box17503_3_gram252_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_3_gram260_run0 := by decide +kernel

private theorem box17503_3_gram260_run : box17503_3_gram252_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_3_gram260_run0 :=
  box17503_3_gram260_run0_eq

private def box17503_3_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram260_run0 0 0 1 10 (67299320061414) false).map Grid.toRows)
private def box17503_3_gram260_left : Option (Grid 11) := box17503_3_gram260_leftRows.map Grid.ofRows
private theorem box17503_3_gram260_left_eq : splitChild? row17503Orientation.signs box17503_3_gram260_run0 0 0 1 10 (67299320061414) false = box17503_3_gram260_left := by decide +kernel

private def box17503_3_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram260_run0 0 0 1 10 (67299320061414) true).map Grid.toRows)
private def box17503_3_gram260_right : Option (Grid 11) := box17503_3_gram260_rightRows.map Grid.ofRows
private theorem box17503_3_gram260_right_eq : splitChild? row17503Orientation.signs box17503_3_gram260_run0 0 0 1 10 (67299320061414) true = box17503_3_gram260_right := by decide +kernel

private theorem box17503_3_gram261_run : box17503_3_gram260_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram260_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram260_left

private def box17503_3_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram260_left 0 0 8 10 (-67299320061416) false).map Grid.toRows)
private def box17503_3_gram261_left : Option (Grid 11) := box17503_3_gram261_leftRows.map Grid.ofRows
private theorem box17503_3_gram261_left_eq : splitChild? row17503Orientation.signs box17503_3_gram260_left 0 0 8 10 (-67299320061416) false = box17503_3_gram261_left := by decide +kernel

private def box17503_3_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram260_left 0 0 8 10 (-67299320061416) true).map Grid.toRows)
private def box17503_3_gram261_right : Option (Grid 11) := box17503_3_gram261_rightRows.map Grid.ofRows
private theorem box17503_3_gram261_right_eq : splitChild? row17503Orientation.signs box17503_3_gram260_left 0 0 8 10 (-67299320061416) true = box17503_3_gram261_right := by decide +kernel

private def box17503_3_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram261_left.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_3_gram262_run0 : Option (Grid 11) := box17503_3_gram262_run0Rows.map Grid.ofRows
private theorem box17503_3_gram262_run0_eq : (box17503_3_gram261_left.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_3_gram262_run0 := by decide +kernel

private theorem box17503_3_gram262_run : box17503_3_gram261_left.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_3_gram262_run0 :=
  box17503_3_gram262_run0_eq

private def box17503_3_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram262_run0 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram262_left : Option (Grid 11) := box17503_3_gram262_leftRows.map Grid.ofRows
private theorem box17503_3_gram262_left_eq : splitChild? row17503Orientation.signs box17503_3_gram262_run0 0 0 1 8 (171043600849265) false = box17503_3_gram262_left := by decide +kernel

private def box17503_3_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram262_run0 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram262_right : Option (Grid 11) := box17503_3_gram262_rightRows.map Grid.ofRows
private theorem box17503_3_gram262_right_eq : splitChild? row17503Orientation.signs box17503_3_gram262_run0 0 0 1 8 (171043600849265) true = box17503_3_gram262_right := by decide +kernel

private def box17503_3_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram262_left.bind (run row17503Orientation.signs 8 0xa21021a9a187a087927672859184a974708387a175a184a174a182a197817481a871a251873171a851a887a391835183a381))).map Grid.toRows)
private def box17503_3_gram263_run0 : Option (Grid 11) := box17503_3_gram263_run0Rows.map Grid.ofRows
private theorem box17503_3_gram263_run0_eq : (box17503_3_gram262_left.bind (run row17503Orientation.signs 8 0xa21021a9a187a087927672859184a974708387a175a184a174a182a197817481a871a251873171a851a887a391835183a381)) = box17503_3_gram263_run0 := by decide +kernel

private def box17503_3_gram263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram263_run0.bind (run row17503Orientation.signs 8 0xa21021a9a187a087927672859184a974708387a175a184a174a182a197817481a871))).map Grid.toRows)
private def box17503_3_gram263_run8 : Option (Grid 11) := box17503_3_gram263_run8Rows.map Grid.ofRows
private theorem box17503_3_gram263_run8_eq : (box17503_3_gram263_run0.bind (run row17503Orientation.signs 8 0xa21021a9a187a087927672859184a974708387a175a184a174a182a197817481a871)) = box17503_3_gram263_run8 := by decide +kernel

private def box17503_3_gram263_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram263_run8.bind (run row17503Orientation.signs 8 0xa21021a9a187a087927672859184a9747083))).map Grid.toRows)
private def box17503_3_gram263_run16 : Option (Grid 11) := box17503_3_gram263_run16Rows.map Grid.ofRows
private theorem box17503_3_gram263_run16_eq : (box17503_3_gram263_run8.bind (run row17503Orientation.signs 8 0xa21021a9a187a087927672859184a9747083)) = box17503_3_gram263_run16 := by decide +kernel

private def box17503_3_gram263_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram263_run16.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_3_gram263_run24 : Option (Grid 11) := box17503_3_gram263_run24Rows.map Grid.ofRows
private theorem box17503_3_gram263_run24_eq : (box17503_3_gram263_run16.bind (run row17503Orientation.signs 1 0xa210)) = box17503_3_gram263_run24 := by decide +kernel

private theorem box17503_3_gram263_run : box17503_3_gram262_left.bind (run row17503Orientation.signs 25 0xa21021a9a187a087927672859184a974708387a175a184a174a182a197817481a871a251873171a851a887a391835183a381) = box17503_3_gram263_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa21021a9a187a087927672859184a974708387a175a184a174a182a197817481a871a251873171a851a887a391835183a381 box17503_3_gram263_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa21021a9a187a087927672859184a974708387a175a184a174a182a197817481a871 box17503_3_gram263_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a9a187a087927672859184a9747083 box17503_3_gram263_run16_eq (box17503_3_gram263_run24_eq)))

def box17503_3_gram263 : Tree 11 := .close 25 0xa21021a9a187a087927672859184a974708387a175a184a174a182a197817481a871a251873171a851a887a391835183a381
private theorem box17503_3_gram263_checked : box17503_3_gram263.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram262_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram263_run (by decide +kernel)

private def box17503_3_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram262_right.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a251425121a0518742969276a97475a154a1a251725121a0518797a475a174a17481a25151a85187a0875183708387a1a08175a887a3a083a38184318031))).map Grid.toRows)
private def box17503_3_gram264_run0 : Option (Grid 11) := box17503_3_gram264_run0Rows.map Grid.ofRows
private theorem box17503_3_gram264_run0_eq : (box17503_3_gram262_right.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a251425121a0518742969276a97475a154a1a251725121a0518797a475a174a17481a25151a85187a0875183708387a1a08175a887a3a083a38184318031)) = box17503_3_gram264_run0 := by decide +kernel

private def box17503_3_gram264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram264_run0.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a251425121a0518742969276a97475a154a1a251725121a0518797a475a174a17481a25151a85187a08751837083))).map Grid.toRows)
private def box17503_3_gram264_run8 : Option (Grid 11) := box17503_3_gram264_run8Rows.map Grid.ofRows
private theorem box17503_3_gram264_run8_eq : (box17503_3_gram264_run0.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a251425121a0518742969276a97475a154a1a251725121a0518797a475a174a17481a25151a85187a08751837083)) = box17503_3_gram264_run8 := by decide +kernel

private def box17503_3_gram264_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram264_run8.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a251425121a0518742969276a97475a154a1a251725121a0518797a475a1))).map Grid.toRows)
private def box17503_3_gram264_run16 : Option (Grid 11) := box17503_3_gram264_run16Rows.map Grid.ofRows
private theorem box17503_3_gram264_run16_eq : (box17503_3_gram264_run8.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a251425121a0518742969276a97475a154a1a251725121a0518797a475a1)) = box17503_3_gram264_run16 := by decide +kernel

private def box17503_3_gram264_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram264_run16.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a251425121a0518742969276a974))).map Grid.toRows)
private def box17503_3_gram264_run24 : Option (Grid 11) := box17503_3_gram264_run24Rows.map Grid.ofRows
private theorem box17503_3_gram264_run24_eq : (box17503_3_gram264_run16.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a251425121a0518742969276a974)) = box17503_3_gram264_run24 := by decide +kernel

private def box17503_3_gram264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram264_run24.bind (run row17503Orientation.signs 3 0xa192a94292a1))).map Grid.toRows)
private def box17503_3_gram264_run32 : Option (Grid 11) := box17503_3_gram264_run32Rows.map Grid.ofRows
private theorem box17503_3_gram264_run32_eq : (box17503_3_gram264_run24.bind (run row17503Orientation.signs 3 0xa192a94292a1)) = box17503_3_gram264_run32 := by decide +kernel

private theorem box17503_3_gram264_run : box17503_3_gram262_right.bind (run row17503Orientation.signs 35 0xa192a94292a142a1a251425121a0518742969276a97475a154a1a251725121a0518797a475a174a17481a25151a85187a0875183708387a1a08175a887a3a083a38184318031) = box17503_3_gram264_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa192a94292a142a1a251425121a0518742969276a97475a154a1a251725121a0518797a475a174a17481a25151a85187a0875183708387a1a08175a887a3a083a38184318031 box17503_3_gram264_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa192a94292a142a1a251425121a0518742969276a97475a154a1a251725121a0518797a475a174a17481a25151a85187a08751837083 box17503_3_gram264_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa192a94292a142a1a251425121a0518742969276a97475a154a1a251725121a0518797a475a1 box17503_3_gram264_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa192a94292a142a1a251425121a0518742969276a974 box17503_3_gram264_run24_eq (box17503_3_gram264_run32_eq))))

def box17503_3_gram264 : Tree 11 := .close 35 0xa192a94292a142a1a251425121a0518742969276a97475a154a1a251725121a0518797a475a174a17481a25151a85187a0875183708387a1a08175a887a3a083a38184318031
private theorem box17503_3_gram264_checked : box17503_3_gram264.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram262_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram264_run (by decide +kernel)

def box17503_3_gram262 : Tree 11 := .split 2 0x53a8a381 1 8 (171043600849265) box17503_3_gram263 box17503_3_gram264
private theorem box17503_3_gram262_checked : box17503_3_gram262.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram261_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram262_run box17503_3_gram262_left_eq box17503_3_gram262_right_eq box17503_3_gram263_checked box17503_3_gram264_checked

private def box17503_3_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram261_right.bind (run row17503Orientation.signs 8 0x7296978592857285957475a174a154a1978174818270723075a871a851a881a7a18791837083817387a171a887a575a1518375a853a851a887a3a381))).map Grid.toRows)
private def box17503_3_gram265_run0 : Option (Grid 11) := box17503_3_gram265_run0Rows.map Grid.ofRows
private theorem box17503_3_gram265_run0_eq : (box17503_3_gram261_right.bind (run row17503Orientation.signs 8 0x7296978592857285957475a174a154a1978174818270723075a871a851a881a7a18791837083817387a171a887a575a1518375a853a851a887a3a381)) = box17503_3_gram265_run0 := by decide +kernel

private def box17503_3_gram265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram265_run0.bind (run row17503Orientation.signs 8 0x7296978592857285957475a174a154a1978174818270723075a871a851a881a7a18791837083817387a171a8))).map Grid.toRows)
private def box17503_3_gram265_run8 : Option (Grid 11) := box17503_3_gram265_run8Rows.map Grid.ofRows
private theorem box17503_3_gram265_run8_eq : (box17503_3_gram265_run0.bind (run row17503Orientation.signs 8 0x7296978592857285957475a174a154a1978174818270723075a871a851a881a7a18791837083817387a171a8)) = box17503_3_gram265_run8 := by decide +kernel

private def box17503_3_gram265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram265_run8.bind (run row17503Orientation.signs 8 0x7296978592857285957475a174a154a1978174818270723075a871a8))).map Grid.toRows)
private def box17503_3_gram265_run16 : Option (Grid 11) := box17503_3_gram265_run16Rows.map Grid.ofRows
private theorem box17503_3_gram265_run16_eq : (box17503_3_gram265_run8.bind (run row17503Orientation.signs 8 0x7296978592857285957475a174a154a1978174818270723075a871a8)) = box17503_3_gram265_run16 := by decide +kernel

private def box17503_3_gram265_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram265_run16.bind (run row17503Orientation.signs 6 0x7296978592857285957475a1))).map Grid.toRows)
private def box17503_3_gram265_run24 : Option (Grid 11) := box17503_3_gram265_run24Rows.map Grid.ofRows
private theorem box17503_3_gram265_run24_eq : (box17503_3_gram265_run16.bind (run row17503Orientation.signs 6 0x7296978592857285957475a1)) = box17503_3_gram265_run24 := by decide +kernel

private theorem box17503_3_gram265_run : box17503_3_gram261_right.bind (run row17503Orientation.signs 30 0x7296978592857285957475a174a154a1978174818270723075a871a851a881a7a18791837083817387a171a887a575a1518375a853a851a887a3a381) = box17503_3_gram265_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x7296978592857285957475a174a154a1978174818270723075a871a851a881a7a18791837083817387a171a887a575a1518375a853a851a887a3a381 box17503_3_gram265_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x7296978592857285957475a174a154a1978174818270723075a871a851a881a7a18791837083817387a171a8 box17503_3_gram265_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x7296978592857285957475a174a154a1978174818270723075a871a8 box17503_3_gram265_run16_eq (box17503_3_gram265_run24_eq)))

def box17503_3_gram265 : Tree 11 := .close 30 0x7296978592857285957475a174a154a1978174818270723075a871a851a881a7a18791837083817387a171a887a575a1518375a853a851a887a3a381
private theorem box17503_3_gram265_checked : box17503_3_gram265.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram261_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram265_run (by decide +kernel)

def box17503_3_gram261 : Tree 11 := .split 0 0x0 8 10 (-67299320061416) box17503_3_gram262 box17503_3_gram265
private theorem box17503_3_gram261_checked : box17503_3_gram261.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram260_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram261_run box17503_3_gram261_left_eq box17503_3_gram261_right_eq box17503_3_gram262_checked box17503_3_gram265_checked

private def box17503_3_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram260_right.bind (run row17503Orientation.signs 2 0x51a4a371))).map Grid.toRows)
private def box17503_3_gram266_run0 : Option (Grid 11) := box17503_3_gram266_run0Rows.map Grid.ofRows
private theorem box17503_3_gram266_run0_eq : (box17503_3_gram260_right.bind (run row17503Orientation.signs 2 0x51a4a371)) = box17503_3_gram266_run0 := by decide +kernel

private theorem box17503_3_gram266_run : box17503_3_gram260_right.bind (run row17503Orientation.signs 2 0x51a4a371) = box17503_3_gram266_run0 :=
  box17503_3_gram266_run0_eq

private def box17503_3_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram266_run0 0 0 8 10 (-67299320061416) false).map Grid.toRows)
private def box17503_3_gram266_left : Option (Grid 11) := box17503_3_gram266_leftRows.map Grid.ofRows
private theorem box17503_3_gram266_left_eq : splitChild? row17503Orientation.signs box17503_3_gram266_run0 0 0 8 10 (-67299320061416) false = box17503_3_gram266_left := by decide +kernel

private def box17503_3_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram266_run0 0 0 8 10 (-67299320061416) true).map Grid.toRows)
private def box17503_3_gram266_right : Option (Grid 11) := box17503_3_gram266_rightRows.map Grid.ofRows
private theorem box17503_3_gram266_right_eq : splitChild? row17503Orientation.signs box17503_3_gram266_run0 0 0 8 10 (-67299320061416) true = box17503_3_gram266_right := by decide +kernel

private theorem box17503_3_gram267_run : box17503_3_gram266_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram266_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram266_left

private def box17503_3_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram266_left 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram267_left : Option (Grid 11) := box17503_3_gram267_leftRows.map Grid.ofRows
private theorem box17503_3_gram267_left_eq : splitChild? row17503Orientation.signs box17503_3_gram266_left 0 0 1 8 (171043600849265) false = box17503_3_gram267_left := by decide +kernel

private def box17503_3_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram266_left 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram267_right : Option (Grid 11) := box17503_3_gram267_rightRows.map Grid.ofRows
private theorem box17503_3_gram267_right_eq : splitChild? row17503Orientation.signs box17503_3_gram266_left 0 0 1 8 (171043600849265) true = box17503_3_gram267_right := by decide +kernel

private def box17503_3_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram267_left.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a1978184a082a021a0a087a28571a487a140a1745182a0a08787a575a154a1a25151a870a8918351839381a08153a89183a08384a1a3818031))).map Grid.toRows)
private def box17503_3_gram268_run0 : Option (Grid 11) := box17503_3_gram268_run0Rows.map Grid.ofRows
private theorem box17503_3_gram268_run0_eq : (box17503_3_gram267_left.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a1978184a082a021a0a087a28571a487a140a1745182a0a08787a575a154a1a25151a870a8918351839381a08153a89183a08384a1a3818031)) = box17503_3_gram268_run0 := by decide +kernel

private def box17503_3_gram268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram268_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a1978184a082a021a0a087a28571a487a140a1745182a0a08787a575a154a1a25151a870a891835183))).map Grid.toRows)
private def box17503_3_gram268_run8 : Option (Grid 11) := box17503_3_gram268_run8Rows.map Grid.ofRows
private theorem box17503_3_gram268_run8_eq : (box17503_3_gram268_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a1978184a082a021a0a087a28571a487a140a1745182a0a08787a575a154a1a25151a870a891835183)) = box17503_3_gram268_run8 := by decide +kernel

private def box17503_3_gram268_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram268_run8.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a1978184a082a021a0a087a28571a487a140a1745182a0a087))).map Grid.toRows)
private def box17503_3_gram268_run16 : Option (Grid 11) := box17503_3_gram268_run16Rows.map Grid.ofRows
private theorem box17503_3_gram268_run16_eq : (box17503_3_gram268_run8.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a1978184a082a021a0a087a28571a487a140a1745182a0a087)) = box17503_3_gram268_run16 := by decide +kernel

private def box17503_3_gram268_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram268_run16.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a1978184a082a021a0))).map Grid.toRows)
private def box17503_3_gram268_run24 : Option (Grid 11) := box17503_3_gram268_run24Rows.map Grid.ofRows
private theorem box17503_3_gram268_run24_eq : (box17503_3_gram268_run16.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a1978184a082a021a0)) = box17503_3_gram268_run24 := by decide +kernel

private def box17503_3_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram268_run24.bind (run row17503Orientation.signs 3 0x21a99276a285))).map Grid.toRows)
private def box17503_3_gram268_run32 : Option (Grid 11) := box17503_3_gram268_run32Rows.map Grid.ofRows
private theorem box17503_3_gram268_run32_eq : (box17503_3_gram268_run24.bind (run row17503Orientation.signs 3 0x21a99276a285)) = box17503_3_gram268_run32 := by decide +kernel

private theorem box17503_3_gram268_run : box17503_3_gram267_left.bind (run row17503Orientation.signs 35 0x21a99276a28572859184a97474a1978184a082a021a0a087a28571a487a140a1745182a0a08787a575a154a1a25151a870a8918351839381a08153a89183a08384a1a3818031) = box17503_3_gram268_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x21a99276a28572859184a97474a1978184a082a021a0a087a28571a487a140a1745182a0a08787a575a154a1a25151a870a8918351839381a08153a89183a08384a1a3818031 box17503_3_gram268_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x21a99276a28572859184a97474a1978184a082a021a0a087a28571a487a140a1745182a0a08787a575a154a1a25151a870a891835183 box17503_3_gram268_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x21a99276a28572859184a97474a1978184a082a021a0a087a28571a487a140a1745182a0a087 box17503_3_gram268_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x21a99276a28572859184a97474a1978184a082a021a0 box17503_3_gram268_run24_eq (box17503_3_gram268_run32_eq))))

def box17503_3_gram268 : Tree 11 := .close 35 0x21a99276a28572859184a97474a1978184a082a021a0a087a28571a487a140a1745182a0a08787a575a154a1a25151a870a8918351839381a08153a89183a08384a1a3818031
private theorem box17503_3_gram268_checked : box17503_3_gram268.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram267_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram268_run (by decide +kernel)

private def box17503_3_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram267_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_3_gram269_run0 : Option (Grid 11) := box17503_3_gram269_run0Rows.map Grid.ofRows
private theorem box17503_3_gram269_run0_eq : (box17503_3_gram267_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_3_gram269_run0 := by decide +kernel

private theorem box17503_3_gram269_run : box17503_3_gram267_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_3_gram269_run0 :=
  box17503_3_gram269_run0_eq

private def box17503_3_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram269_run0 0 0 1 10 (80163107474706) false).map Grid.toRows)
private def box17503_3_gram269_left : Option (Grid 11) := box17503_3_gram269_leftRows.map Grid.ofRows
private theorem box17503_3_gram269_left_eq : splitChild? row17503Orientation.signs box17503_3_gram269_run0 0 0 1 10 (80163107474706) false = box17503_3_gram269_left := by decide +kernel

private def box17503_3_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram269_run0 0 0 1 10 (80163107474706) true).map Grid.toRows)
private def box17503_3_gram269_right : Option (Grid 11) := box17503_3_gram269_rightRows.map Grid.ofRows
private theorem box17503_3_gram269_right_eq : splitChild? row17503Orientation.signs box17503_3_gram269_run0 0 0 1 10 (80163107474706) true = box17503_3_gram269_right := by decide +kernel

private def box17503_3_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram269_left.bind (run row17503Orientation.signs 5 0x54a1438151a8a083a381))).map Grid.toRows)
private def box17503_3_gram270_run0 : Option (Grid 11) := box17503_3_gram270_run0Rows.map Grid.ofRows
private theorem box17503_3_gram270_run0_eq : (box17503_3_gram269_left.bind (run row17503Orientation.signs 5 0x54a1438151a8a083a381)) = box17503_3_gram270_run0 := by decide +kernel

private theorem box17503_3_gram270_run : box17503_3_gram269_left.bind (run row17503Orientation.signs 5 0x54a1438151a8a083a381) = box17503_3_gram270_run0 :=
  box17503_3_gram270_run0_eq

private def box17503_3_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram270_run0 0 0 8 10 (-80163107474708) false).map Grid.toRows)
private def box17503_3_gram270_left : Option (Grid 11) := box17503_3_gram270_leftRows.map Grid.ofRows
private theorem box17503_3_gram270_left_eq : splitChild? row17503Orientation.signs box17503_3_gram270_run0 0 0 8 10 (-80163107474708) false = box17503_3_gram270_left := by decide +kernel

private def box17503_3_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram270_run0 0 0 8 10 (-80163107474708) true).map Grid.toRows)
private def box17503_3_gram270_right : Option (Grid 11) := box17503_3_gram270_rightRows.map Grid.ofRows
private theorem box17503_3_gram270_right_eq : splitChild? row17503Orientation.signs box17503_3_gram270_run0 0 0 8 10 (-80163107474708) true = box17503_3_gram270_right := by decide +kernel

private def box17503_3_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram270_left.bind (run row17503Orientation.signs 8 0x512021a950a89276a974a251725121a0518797a471a475a174a17481a25151a85187a08787a175a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_3_gram271_run0 : Option (Grid 11) := box17503_3_gram271_run0Rows.map Grid.ofRows
private theorem box17503_3_gram271_run0_eq : (box17503_3_gram270_left.bind (run row17503Orientation.signs 8 0x512021a950a89276a974a251725121a0518797a471a475a174a17481a25151a85187a08787a175a8918487a384a1a381a081)) = box17503_3_gram271_run0 := by decide +kernel

private def box17503_3_gram271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram271_run0.bind (run row17503Orientation.signs 8 0x512021a950a89276a974a251725121a0518797a471a475a174a17481a25151a85187))).map Grid.toRows)
private def box17503_3_gram271_run8 : Option (Grid 11) := box17503_3_gram271_run8Rows.map Grid.ofRows
private theorem box17503_3_gram271_run8_eq : (box17503_3_gram271_run0.bind (run row17503Orientation.signs 8 0x512021a950a89276a974a251725121a0518797a471a475a174a17481a25151a85187)) = box17503_3_gram271_run8 := by decide +kernel

private def box17503_3_gram271_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram271_run8.bind (run row17503Orientation.signs 8 0x512021a950a89276a974a251725121a05187))).map Grid.toRows)
private def box17503_3_gram271_run16 : Option (Grid 11) := box17503_3_gram271_run16Rows.map Grid.ofRows
private theorem box17503_3_gram271_run16_eq : (box17503_3_gram271_run8.bind (run row17503Orientation.signs 8 0x512021a950a89276a974a251725121a05187)) = box17503_3_gram271_run16 := by decide +kernel

private def box17503_3_gram271_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram271_run16.bind (run row17503Orientation.signs 1 0x5120))).map Grid.toRows)
private def box17503_3_gram271_run24 : Option (Grid 11) := box17503_3_gram271_run24Rows.map Grid.ofRows
private theorem box17503_3_gram271_run24_eq : (box17503_3_gram271_run16.bind (run row17503Orientation.signs 1 0x5120)) = box17503_3_gram271_run24 := by decide +kernel

private theorem box17503_3_gram271_run : box17503_3_gram270_left.bind (run row17503Orientation.signs 25 0x512021a950a89276a974a251725121a0518797a471a475a174a17481a25151a85187a08787a175a8918487a384a1a381a081) = box17503_3_gram271_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x512021a950a89276a974a251725121a0518797a471a475a174a17481a25151a85187a08787a175a8918487a384a1a381a081 box17503_3_gram271_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x512021a950a89276a974a251725121a0518797a471a475a174a17481a25151a85187 box17503_3_gram271_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x512021a950a89276a974a251725121a05187 box17503_3_gram271_run16_eq (box17503_3_gram271_run24_eq)))

def box17503_3_gram271 : Tree 11 := .close 25 0x512021a950a89276a974a251725121a0518797a471a475a174a17481a25151a85187a08787a175a8918487a384a1a381a081
private theorem box17503_3_gram271_checked : box17503_3_gram271.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram270_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram271_run (by decide +kernel)

private def box17503_3_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram270_right.bind (run row17503Orientation.signs 8 0x21a99276a974976292a1a2517251a94121a05187a087927697a4918387a175a174a172a17451a25175a851a89384918487a384a1a081))).map Grid.toRows)
private def box17503_3_gram272_run0 : Option (Grid 11) := box17503_3_gram272_run0Rows.map Grid.ofRows
private theorem box17503_3_gram272_run0_eq : (box17503_3_gram270_right.bind (run row17503Orientation.signs 8 0x21a99276a974976292a1a2517251a94121a05187a087927697a4918387a175a174a172a17451a25175a851a89384918487a384a1a081)) = box17503_3_gram272_run0 := by decide +kernel

private def box17503_3_gram272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram272_run0.bind (run row17503Orientation.signs 8 0x21a99276a974976292a1a2517251a94121a05187a087927697a4918387a175a174a172a17451))).map Grid.toRows)
private def box17503_3_gram272_run8 : Option (Grid 11) := box17503_3_gram272_run8Rows.map Grid.ofRows
private theorem box17503_3_gram272_run8_eq : (box17503_3_gram272_run0.bind (run row17503Orientation.signs 8 0x21a99276a974976292a1a2517251a94121a05187a087927697a4918387a175a174a172a17451)) = box17503_3_gram272_run8 := by decide +kernel

private def box17503_3_gram272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram272_run8.bind (run row17503Orientation.signs 8 0x21a99276a974976292a1a2517251a94121a05187a087))).map Grid.toRows)
private def box17503_3_gram272_run16 : Option (Grid 11) := box17503_3_gram272_run16Rows.map Grid.ofRows
private theorem box17503_3_gram272_run16_eq : (box17503_3_gram272_run8.bind (run row17503Orientation.signs 8 0x21a99276a974976292a1a2517251a94121a05187a087)) = box17503_3_gram272_run16 := by decide +kernel

private def box17503_3_gram272_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram272_run16.bind (run row17503Orientation.signs 3 0x21a99276a974))).map Grid.toRows)
private def box17503_3_gram272_run24 : Option (Grid 11) := box17503_3_gram272_run24Rows.map Grid.ofRows
private theorem box17503_3_gram272_run24_eq : (box17503_3_gram272_run16.bind (run row17503Orientation.signs 3 0x21a99276a974)) = box17503_3_gram272_run24 := by decide +kernel

private theorem box17503_3_gram272_run : box17503_3_gram270_right.bind (run row17503Orientation.signs 27 0x21a99276a974976292a1a2517251a94121a05187a087927697a4918387a175a174a172a17451a25175a851a89384918487a384a1a081) = box17503_3_gram272_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21a99276a974976292a1a2517251a94121a05187a087927697a4918387a175a174a172a17451a25175a851a89384918487a384a1a081 box17503_3_gram272_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21a99276a974976292a1a2517251a94121a05187a087927697a4918387a175a174a172a17451 box17503_3_gram272_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21a99276a974976292a1a2517251a94121a05187a087 box17503_3_gram272_run16_eq (box17503_3_gram272_run24_eq)))

def box17503_3_gram272 : Tree 11 := .close 27 0x21a99276a974976292a1a2517251a94121a05187a087927697a4918387a175a174a172a17451a25175a851a89384918487a384a1a081
private theorem box17503_3_gram272_checked : box17503_3_gram272.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram270_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram272_run (by decide +kernel)

def box17503_3_gram270 : Tree 11 := .split 5 0x54a1438151a8a083a381 8 10 (-80163107474708) box17503_3_gram271 box17503_3_gram272
private theorem box17503_3_gram270_checked : box17503_3_gram270.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram269_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram270_run box17503_3_gram270_left_eq box17503_3_gram270_right_eq box17503_3_gram271_checked box17503_3_gram272_checked

private def box17503_3_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram269_right.bind (run row17503Orientation.signs 6 0x54a1438151a891a451a4a371))).map Grid.toRows)
private def box17503_3_gram273_run0 : Option (Grid 11) := box17503_3_gram273_run0Rows.map Grid.ofRows
private theorem box17503_3_gram273_run0_eq : (box17503_3_gram269_right.bind (run row17503Orientation.signs 6 0x54a1438151a891a451a4a371)) = box17503_3_gram273_run0 := by decide +kernel

private theorem box17503_3_gram273_run : box17503_3_gram269_right.bind (run row17503Orientation.signs 6 0x54a1438151a891a451a4a371) = box17503_3_gram273_run0 :=
  box17503_3_gram273_run0_eq

private def box17503_3_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram273_run0 0 0 8 10 (-80163107474708) false).map Grid.toRows)
private def box17503_3_gram273_left : Option (Grid 11) := box17503_3_gram273_leftRows.map Grid.ofRows
private theorem box17503_3_gram273_left_eq : splitChild? row17503Orientation.signs box17503_3_gram273_run0 0 0 8 10 (-80163107474708) false = box17503_3_gram273_left := by decide +kernel

private def box17503_3_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram273_run0 0 0 8 10 (-80163107474708) true).map Grid.toRows)
private def box17503_3_gram273_right : Option (Grid 11) := box17503_3_gram273_rightRows.map Grid.ofRows
private theorem box17503_3_gram273_right_eq : splitChild? row17503Orientation.signs box17503_3_gram273_run0 0 0 8 10 (-80163107474708) true = box17503_3_gram273_right := by decide +kernel

private def box17503_3_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram273_left.bind (run row17503Orientation.signs 8 0x429342534392934292a142a193814251a94121a0321021a942969276a28591a2725182a021a09276a285a97482a053a8a08797a474a1a07172518731703171a4708387a1745187a575a154a1a25151a8a081))).map Grid.toRows)
private def box17503_3_gram274_run0 : Option (Grid 11) := box17503_3_gram274_run0Rows.map Grid.ofRows
private theorem box17503_3_gram274_run0_eq : (box17503_3_gram273_left.bind (run row17503Orientation.signs 8 0x429342534392934292a142a193814251a94121a0321021a942969276a28591a2725182a021a09276a285a97482a053a8a08797a474a1a07172518731703171a4708387a1745187a575a154a1a25151a8a081)) = box17503_3_gram274_run0 := by decide +kernel

private def box17503_3_gram274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram274_run0.bind (run row17503Orientation.signs 8 0x429342534392934292a142a193814251a94121a0321021a942969276a28591a2725182a021a09276a285a97482a053a8a08797a474a1a07172518731703171a47083))).map Grid.toRows)
private def box17503_3_gram274_run8 : Option (Grid 11) := box17503_3_gram274_run8Rows.map Grid.ofRows
private theorem box17503_3_gram274_run8_eq : (box17503_3_gram274_run0.bind (run row17503Orientation.signs 8 0x429342534392934292a142a193814251a94121a0321021a942969276a28591a2725182a021a09276a285a97482a053a8a08797a474a1a07172518731703171a47083)) = box17503_3_gram274_run8 := by decide +kernel

private def box17503_3_gram274_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram274_run8.bind (run row17503Orientation.signs 8 0x429342534392934292a142a193814251a94121a0321021a942969276a28591a2725182a021a09276a285a97482a053a8a087))).map Grid.toRows)
private def box17503_3_gram274_run16 : Option (Grid 11) := box17503_3_gram274_run16Rows.map Grid.ofRows
private theorem box17503_3_gram274_run16_eq : (box17503_3_gram274_run8.bind (run row17503Orientation.signs 8 0x429342534392934292a142a193814251a94121a0321021a942969276a28591a2725182a021a09276a285a97482a053a8a087)) = box17503_3_gram274_run16 := by decide +kernel

private def box17503_3_gram274_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram274_run16.bind (run row17503Orientation.signs 8 0x429342534392934292a142a193814251a94121a0321021a942969276a28591a27251))).map Grid.toRows)
private def box17503_3_gram274_run24 : Option (Grid 11) := box17503_3_gram274_run24Rows.map Grid.ofRows
private theorem box17503_3_gram274_run24_eq : (box17503_3_gram274_run16.bind (run row17503Orientation.signs 8 0x429342534392934292a142a193814251a94121a0321021a942969276a28591a27251)) = box17503_3_gram274_run24 := by decide +kernel

private def box17503_3_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram274_run24.bind (run row17503Orientation.signs 8 0x429342534392934292a142a193814251a941))).map Grid.toRows)
private def box17503_3_gram274_run32 : Option (Grid 11) := box17503_3_gram274_run32Rows.map Grid.ofRows
private theorem box17503_3_gram274_run32_eq : (box17503_3_gram274_run24.bind (run row17503Orientation.signs 8 0x429342534392934292a142a193814251a941)) = box17503_3_gram274_run32 := by decide +kernel

private def box17503_3_gram274_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram274_run32.bind (run row17503Orientation.signs 1 0x4293))).map Grid.toRows)
private def box17503_3_gram274_run40 : Option (Grid 11) := box17503_3_gram274_run40Rows.map Grid.ofRows
private theorem box17503_3_gram274_run40_eq : (box17503_3_gram274_run32.bind (run row17503Orientation.signs 1 0x4293)) = box17503_3_gram274_run40 := by decide +kernel

private theorem box17503_3_gram274_run : box17503_3_gram273_left.bind (run row17503Orientation.signs 41 0x429342534392934292a142a193814251a94121a0321021a942969276a28591a2725182a021a09276a285a97482a053a8a08797a474a1a07172518731703171a4708387a1745187a575a154a1a25151a8a081) = box17503_3_gram274_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x429342534392934292a142a193814251a94121a0321021a942969276a28591a2725182a021a09276a285a97482a053a8a08797a474a1a07172518731703171a4708387a1745187a575a154a1a25151a8a081 box17503_3_gram274_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x429342534392934292a142a193814251a94121a0321021a942969276a28591a2725182a021a09276a285a97482a053a8a08797a474a1a07172518731703171a47083 box17503_3_gram274_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x429342534392934292a142a193814251a94121a0321021a942969276a28591a2725182a021a09276a285a97482a053a8a087 box17503_3_gram274_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x429342534392934292a142a193814251a94121a0321021a942969276a28591a27251 box17503_3_gram274_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x429342534392934292a142a193814251a941 box17503_3_gram274_run32_eq (box17503_3_gram274_run40_eq)))))

def box17503_3_gram274 : Tree 11 := .close 41 0x429342534392934292a142a193814251a94121a0321021a942969276a28591a2725182a021a09276a285a97482a053a8a08797a474a1a07172518731703171a4708387a1745187a575a154a1a25151a8a081
private theorem box17503_3_gram274_checked : box17503_3_gram274.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram273_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram274_run (by decide +kernel)

private def box17503_3_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram273_right.bind (run row17503Orientation.signs 8 0x9183934242a142512130321021a942969276a28597a4a97474a1725182a021a0a08797a471a487a175a174a1a0817451a25175a851a89384918487a3a08384a1a381))).map Grid.toRows)
private def box17503_3_gram275_run0 : Option (Grid 11) := box17503_3_gram275_run0Rows.map Grid.ofRows
private theorem box17503_3_gram275_run0_eq : (box17503_3_gram273_right.bind (run row17503Orientation.signs 8 0x9183934242a142512130321021a942969276a28597a4a97474a1725182a021a0a08797a471a487a175a174a1a0817451a25175a851a89384918487a3a08384a1a381)) = box17503_3_gram275_run0 := by decide +kernel

private def box17503_3_gram275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram275_run0.bind (run row17503Orientation.signs 8 0x9183934242a142512130321021a942969276a28597a4a97474a1725182a021a0a08797a471a487a175a174a1a0817451a251))).map Grid.toRows)
private def box17503_3_gram275_run8 : Option (Grid 11) := box17503_3_gram275_run8Rows.map Grid.ofRows
private theorem box17503_3_gram275_run8_eq : (box17503_3_gram275_run0.bind (run row17503Orientation.signs 8 0x9183934242a142512130321021a942969276a28597a4a97474a1725182a021a0a08797a471a487a175a174a1a0817451a251)) = box17503_3_gram275_run8 := by decide +kernel

private def box17503_3_gram275_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram275_run8.bind (run row17503Orientation.signs 8 0x9183934242a142512130321021a942969276a28597a4a97474a1725182a021a0a087))).map Grid.toRows)
private def box17503_3_gram275_run16 : Option (Grid 11) := box17503_3_gram275_run16Rows.map Grid.ofRows
private theorem box17503_3_gram275_run16_eq : (box17503_3_gram275_run8.bind (run row17503Orientation.signs 8 0x9183934242a142512130321021a942969276a28597a4a97474a1725182a021a0a087)) = box17503_3_gram275_run16 := by decide +kernel

private def box17503_3_gram275_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram275_run16.bind (run row17503Orientation.signs 8 0x9183934242a142512130321021a942969276))).map Grid.toRows)
private def box17503_3_gram275_run24 : Option (Grid 11) := box17503_3_gram275_run24Rows.map Grid.ofRows
private theorem box17503_3_gram275_run24_eq : (box17503_3_gram275_run16.bind (run row17503Orientation.signs 8 0x9183934242a142512130321021a942969276)) = box17503_3_gram275_run24 := by decide +kernel

private def box17503_3_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram275_run24.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_3_gram275_run32 : Option (Grid 11) := box17503_3_gram275_run32Rows.map Grid.ofRows
private theorem box17503_3_gram275_run32_eq : (box17503_3_gram275_run24.bind (run row17503Orientation.signs 1 0x9183)) = box17503_3_gram275_run32 := by decide +kernel

private theorem box17503_3_gram275_run : box17503_3_gram273_right.bind (run row17503Orientation.signs 33 0x9183934242a142512130321021a942969276a28597a4a97474a1725182a021a0a08797a471a487a175a174a1a0817451a25175a851a89384918487a3a08384a1a381) = box17503_3_gram275_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x9183934242a142512130321021a942969276a28597a4a97474a1725182a021a0a08797a471a487a175a174a1a0817451a25175a851a89384918487a3a08384a1a381 box17503_3_gram275_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x9183934242a142512130321021a942969276a28597a4a97474a1725182a021a0a08797a471a487a175a174a1a0817451a251 box17503_3_gram275_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x9183934242a142512130321021a942969276a28597a4a97474a1725182a021a0a087 box17503_3_gram275_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x9183934242a142512130321021a942969276 box17503_3_gram275_run24_eq (box17503_3_gram275_run32_eq))))

def box17503_3_gram275 : Tree 11 := .close 33 0x9183934242a142512130321021a942969276a28597a4a97474a1725182a021a0a08797a471a487a175a174a1a0817451a25175a851a89384918487a3a08384a1a381
private theorem box17503_3_gram275_checked : box17503_3_gram275.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram273_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram275_run (by decide +kernel)

def box17503_3_gram273 : Tree 11 := .split 6 0x54a1438151a891a451a4a371 8 10 (-80163107474708) box17503_3_gram274 box17503_3_gram275
private theorem box17503_3_gram273_checked : box17503_3_gram273.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram269_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram273_run box17503_3_gram273_left_eq box17503_3_gram273_right_eq box17503_3_gram274_checked box17503_3_gram275_checked

def box17503_3_gram269 : Tree 11 := .split 2 0x84318031 1 10 (80163107474706) box17503_3_gram270 box17503_3_gram273
private theorem box17503_3_gram269_checked : box17503_3_gram269.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram267_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram269_run box17503_3_gram269_left_eq box17503_3_gram269_right_eq box17503_3_gram270_checked box17503_3_gram273_checked

def box17503_3_gram267 : Tree 11 := .split 0 0x0 1 8 (171043600849265) box17503_3_gram268 box17503_3_gram269
private theorem box17503_3_gram267_checked : box17503_3_gram267.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram266_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram267_run box17503_3_gram267_left_eq box17503_3_gram267_right_eq box17503_3_gram268_checked box17503_3_gram269_checked

private theorem box17503_3_gram276_run : box17503_3_gram266_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram266_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram266_right

private def box17503_3_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram266_right 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram276_left : Option (Grid 11) := box17503_3_gram276_leftRows.map Grid.ofRows
private theorem box17503_3_gram276_left_eq : splitChild? row17503Orientation.signs box17503_3_gram266_right 0 0 1 8 (171043600849265) false = box17503_3_gram276_left := by decide +kernel

private def box17503_3_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram266_right 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram276_right : Option (Grid 11) := box17503_3_gram276_rightRows.map Grid.ofRows
private theorem box17503_3_gram276_right_eq : splitChild? row17503Orientation.signs box17503_3_gram266_right 0 0 1 8 (171043600849265) true = box17503_3_gram276_right := by decide +kernel

private def box17503_3_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram276_left.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97484a174a19781a8718270723075a871a8a187708387a17481873171a887a3a3818031))).map Grid.toRows)
private def box17503_3_gram277_run0 : Option (Grid 11) := box17503_3_gram277_run0Rows.map Grid.ofRows
private theorem box17503_3_gram277_run0_eq : (box17503_3_gram276_left.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97484a174a19781a8718270723075a871a8a187708387a17481873171a887a3a3818031)) = box17503_3_gram277_run0 := by decide +kernel

private def box17503_3_gram277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram277_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97484a174a19781a8718270723075a871a8a187))).map Grid.toRows)
private def box17503_3_gram277_run8 : Option (Grid 11) := box17503_3_gram277_run8Rows.map Grid.ofRows
private theorem box17503_3_gram277_run8_eq : (box17503_3_gram277_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97484a174a19781a8718270723075a871a8a187)) = box17503_3_gram277_run8 := by decide +kernel

private def box17503_3_gram277_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram277_run8.bind (run row17503Orientation.signs 7 0x21a99276a28572859184a97484a1))).map Grid.toRows)
private def box17503_3_gram277_run16 : Option (Grid 11) := box17503_3_gram277_run16Rows.map Grid.ofRows
private theorem box17503_3_gram277_run16_eq : (box17503_3_gram277_run8.bind (run row17503Orientation.signs 7 0x21a99276a28572859184a97484a1)) = box17503_3_gram277_run16 := by decide +kernel

private theorem box17503_3_gram277_run : box17503_3_gram276_left.bind (run row17503Orientation.signs 23 0x21a99276a28572859184a97484a174a19781a8718270723075a871a8a187708387a17481873171a887a3a3818031) = box17503_3_gram277_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a99276a28572859184a97484a174a19781a8718270723075a871a8a187708387a17481873171a887a3a3818031 box17503_3_gram277_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a99276a28572859184a97484a174a19781a8718270723075a871a8a187 box17503_3_gram277_run8_eq (box17503_3_gram277_run16_eq))

def box17503_3_gram277 : Tree 11 := .close 23 0x21a99276a28572859184a97484a174a19781a8718270723075a871a8a187708387a17481873171a887a3a3818031
private theorem box17503_3_gram277_checked : box17503_3_gram277.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram276_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram277_run (by decide +kernel)

private def box17503_3_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram276_right.bind (run row17503Orientation.signs 5 0xa083a381438184318031))).map Grid.toRows)
private def box17503_3_gram278_run0 : Option (Grid 11) := box17503_3_gram278_run0Rows.map Grid.ofRows
private theorem box17503_3_gram278_run0_eq : (box17503_3_gram276_right.bind (run row17503Orientation.signs 5 0xa083a381438184318031)) = box17503_3_gram278_run0 := by decide +kernel

private theorem box17503_3_gram278_run : box17503_3_gram276_right.bind (run row17503Orientation.signs 5 0xa083a381438184318031) = box17503_3_gram278_run0 :=
  box17503_3_gram278_run0_eq

private def box17503_3_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram278_run0 0 0 1 10 (80163107474706) false).map Grid.toRows)
private def box17503_3_gram278_left : Option (Grid 11) := box17503_3_gram278_leftRows.map Grid.ofRows
private theorem box17503_3_gram278_left_eq : splitChild? row17503Orientation.signs box17503_3_gram278_run0 0 0 1 10 (80163107474706) false = box17503_3_gram278_left := by decide +kernel

private def box17503_3_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram278_run0 0 0 1 10 (80163107474706) true).map Grid.toRows)
private def box17503_3_gram278_right : Option (Grid 11) := box17503_3_gram278_rightRows.map Grid.ofRows
private theorem box17503_3_gram278_right_eq : splitChild? row17503Orientation.signs box17503_3_gram278_run0 0 0 1 10 (80163107474706) true = box17503_3_gram278_right := by decide +kernel

private def box17503_3_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram278_left.bind (run row17503Orientation.signs 8 0x512021a991a8518750879276a97475a174a197817481a251725175a871a851a89183518387a1938153a8918487a3918384a1a381))).map Grid.toRows)
private def box17503_3_gram279_run0 : Option (Grid 11) := box17503_3_gram279_run0Rows.map Grid.ofRows
private theorem box17503_3_gram279_run0_eq : (box17503_3_gram278_left.bind (run row17503Orientation.signs 8 0x512021a991a8518750879276a97475a174a197817481a251725175a871a851a89183518387a1938153a8918487a3918384a1a381)) = box17503_3_gram279_run0 := by decide +kernel

private def box17503_3_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram279_run0.bind (run row17503Orientation.signs 8 0x512021a991a8518750879276a97475a174a197817481a251725175a871a851a891835183))).map Grid.toRows)
private def box17503_3_gram279_run8 : Option (Grid 11) := box17503_3_gram279_run8Rows.map Grid.ofRows
private theorem box17503_3_gram279_run8_eq : (box17503_3_gram279_run0.bind (run row17503Orientation.signs 8 0x512021a991a8518750879276a97475a174a197817481a251725175a871a851a891835183)) = box17503_3_gram279_run8 := by decide +kernel

private def box17503_3_gram279_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram279_run8.bind (run row17503Orientation.signs 8 0x512021a991a8518750879276a97475a174a19781))).map Grid.toRows)
private def box17503_3_gram279_run16 : Option (Grid 11) := box17503_3_gram279_run16Rows.map Grid.ofRows
private theorem box17503_3_gram279_run16_eq : (box17503_3_gram279_run8.bind (run row17503Orientation.signs 8 0x512021a991a8518750879276a97475a174a19781)) = box17503_3_gram279_run16 := by decide +kernel

private def box17503_3_gram279_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram279_run16.bind (run row17503Orientation.signs 2 0x512021a9))).map Grid.toRows)
private def box17503_3_gram279_run24 : Option (Grid 11) := box17503_3_gram279_run24Rows.map Grid.ofRows
private theorem box17503_3_gram279_run24_eq : (box17503_3_gram279_run16.bind (run row17503Orientation.signs 2 0x512021a9)) = box17503_3_gram279_run24 := by decide +kernel

private theorem box17503_3_gram279_run : box17503_3_gram278_left.bind (run row17503Orientation.signs 26 0x512021a991a8518750879276a97475a174a197817481a251725175a871a851a89183518387a1938153a8918487a3918384a1a381) = box17503_3_gram279_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x512021a991a8518750879276a97475a174a197817481a251725175a871a851a89183518387a1938153a8918487a3918384a1a381 box17503_3_gram279_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x512021a991a8518750879276a97475a174a197817481a251725175a871a851a891835183 box17503_3_gram279_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x512021a991a8518750879276a97475a174a19781 box17503_3_gram279_run16_eq (box17503_3_gram279_run24_eq)))

def box17503_3_gram279 : Tree 11 := .close 26 0x512021a991a8518750879276a97475a174a197817481a251725175a871a851a89183518387a1938153a8918487a3918384a1a381
private theorem box17503_3_gram279_checked : box17503_3_gram279.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram278_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram279_run (by decide +kernel)

private def box17503_3_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram278_right.bind (run row17503Orientation.signs 8 0x9183934292a142a19381a25121a0321021a9518742969276a285728597a4a974918375a174a1425182a021a0518797a471a475a174a154a17451a25175a851a85187a08787a175a154a175a851a851a4918487a384a1a081a371))).map Grid.toRows)
private def box17503_3_gram280_run0 : Option (Grid 11) := box17503_3_gram280_run0Rows.map Grid.ofRows
private theorem box17503_3_gram280_run0_eq : (box17503_3_gram278_right.bind (run row17503Orientation.signs 8 0x9183934292a142a19381a25121a0321021a9518742969276a285728597a4a974918375a174a1425182a021a0518797a471a475a174a154a17451a25175a851a85187a08787a175a154a175a851a851a4918487a384a1a081a371)) = box17503_3_gram280_run0 := by decide +kernel

private def box17503_3_gram280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram280_run0.bind (run row17503Orientation.signs 8 0x9183934292a142a19381a25121a0321021a9518742969276a285728597a4a974918375a174a1425182a021a0518797a471a475a174a154a17451a25175a851a85187a08787a175a154a1))).map Grid.toRows)
private def box17503_3_gram280_run8 : Option (Grid 11) := box17503_3_gram280_run8Rows.map Grid.ofRows
private theorem box17503_3_gram280_run8_eq : (box17503_3_gram280_run0.bind (run row17503Orientation.signs 8 0x9183934292a142a19381a25121a0321021a9518742969276a285728597a4a974918375a174a1425182a021a0518797a471a475a174a154a17451a25175a851a85187a08787a175a154a1)) = box17503_3_gram280_run8 := by decide +kernel

private def box17503_3_gram280_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram280_run8.bind (run row17503Orientation.signs 8 0x9183934292a142a19381a25121a0321021a9518742969276a285728597a4a974918375a174a1425182a021a0518797a471a475a174a154a17451))).map Grid.toRows)
private def box17503_3_gram280_run16 : Option (Grid 11) := box17503_3_gram280_run16Rows.map Grid.ofRows
private theorem box17503_3_gram280_run16_eq : (box17503_3_gram280_run8.bind (run row17503Orientation.signs 8 0x9183934292a142a19381a25121a0321021a9518742969276a285728597a4a974918375a174a1425182a021a0518797a471a475a174a154a17451)) = box17503_3_gram280_run16 := by decide +kernel

private def box17503_3_gram280_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram280_run16.bind (run row17503Orientation.signs 8 0x9183934292a142a19381a25121a0321021a9518742969276a285728597a4a974918375a174a1425182a0))).map Grid.toRows)
private def box17503_3_gram280_run24 : Option (Grid 11) := box17503_3_gram280_run24Rows.map Grid.ofRows
private theorem box17503_3_gram280_run24_eq : (box17503_3_gram280_run16.bind (run row17503Orientation.signs 8 0x9183934292a142a19381a25121a0321021a9518742969276a285728597a4a974918375a174a1425182a0)) = box17503_3_gram280_run24 := by decide +kernel

private def box17503_3_gram280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram280_run24.bind (run row17503Orientation.signs 8 0x9183934292a142a19381a25121a0321021a9518742969276a285))).map Grid.toRows)
private def box17503_3_gram280_run32 : Option (Grid 11) := box17503_3_gram280_run32Rows.map Grid.ofRows
private theorem box17503_3_gram280_run32_eq : (box17503_3_gram280_run24.bind (run row17503Orientation.signs 8 0x9183934292a142a19381a25121a0321021a9518742969276a285)) = box17503_3_gram280_run32 := by decide +kernel

private def box17503_3_gram280_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram280_run32.bind (run row17503Orientation.signs 5 0x9183934292a142a19381))).map Grid.toRows)
private def box17503_3_gram280_run40 : Option (Grid 11) := box17503_3_gram280_run40Rows.map Grid.ofRows
private theorem box17503_3_gram280_run40_eq : (box17503_3_gram280_run32.bind (run row17503Orientation.signs 5 0x9183934292a142a19381)) = box17503_3_gram280_run40 := by decide +kernel

private theorem box17503_3_gram280_run : box17503_3_gram278_right.bind (run row17503Orientation.signs 45 0x9183934292a142a19381a25121a0321021a9518742969276a285728597a4a974918375a174a1425182a021a0518797a471a475a174a154a17451a25175a851a85187a08787a175a154a175a851a851a4918487a384a1a081a371) = box17503_3_gram280_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x9183934292a142a19381a25121a0321021a9518742969276a285728597a4a974918375a174a1425182a021a0518797a471a475a174a154a17451a25175a851a85187a08787a175a154a175a851a851a4918487a384a1a081a371 box17503_3_gram280_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x9183934292a142a19381a25121a0321021a9518742969276a285728597a4a974918375a174a1425182a021a0518797a471a475a174a154a17451a25175a851a85187a08787a175a154a1 box17503_3_gram280_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x9183934292a142a19381a25121a0321021a9518742969276a285728597a4a974918375a174a1425182a021a0518797a471a475a174a154a17451 box17503_3_gram280_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x9183934292a142a19381a25121a0321021a9518742969276a285728597a4a974918375a174a1425182a0 box17503_3_gram280_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x9183934292a142a19381a25121a0321021a9518742969276a285 box17503_3_gram280_run32_eq (box17503_3_gram280_run40_eq)))))

def box17503_3_gram280 : Tree 11 := .close 45 0x9183934292a142a19381a25121a0321021a9518742969276a285728597a4a974918375a174a1425182a021a0518797a471a475a174a154a17451a25175a851a85187a08787a175a154a175a851a851a4918487a384a1a081a371
private theorem box17503_3_gram280_checked : box17503_3_gram280.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram278_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram280_run (by decide +kernel)

def box17503_3_gram278 : Tree 11 := .split 5 0xa083a381438184318031 1 10 (80163107474706) box17503_3_gram279 box17503_3_gram280
private theorem box17503_3_gram278_checked : box17503_3_gram278.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram276_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram278_run box17503_3_gram278_left_eq box17503_3_gram278_right_eq box17503_3_gram279_checked box17503_3_gram280_checked

def box17503_3_gram276 : Tree 11 := .split 0 0x0 1 8 (171043600849265) box17503_3_gram277 box17503_3_gram278
private theorem box17503_3_gram276_checked : box17503_3_gram276.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram266_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram276_run box17503_3_gram276_left_eq box17503_3_gram276_right_eq box17503_3_gram277_checked box17503_3_gram278_checked

def box17503_3_gram266 : Tree 11 := .split 2 0x51a4a371 8 10 (-67299320061416) box17503_3_gram267 box17503_3_gram276
private theorem box17503_3_gram266_checked : box17503_3_gram266.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram260_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram266_run box17503_3_gram266_left_eq box17503_3_gram266_right_eq box17503_3_gram267_checked box17503_3_gram276_checked

def box17503_3_gram260 : Tree 11 := .split 1 0x8431 1 10 (67299320061414) box17503_3_gram261 box17503_3_gram266
private theorem box17503_3_gram260_checked : box17503_3_gram260.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram252_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram260_run box17503_3_gram260_left_eq box17503_3_gram260_right_eq box17503_3_gram261_checked box17503_3_gram266_checked

def box17503_3_gram252 : Tree 11 := .split 0 0x0 1 8 (146150007504197) box17503_3_gram253 box17503_3_gram260
private theorem box17503_3_gram252_checked : box17503_3_gram252.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram244_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram252_run box17503_3_gram252_left_eq box17503_3_gram252_right_eq box17503_3_gram253_checked box17503_3_gram260_checked

def box17503_3_gram244 : Tree 11 := .split 0 0x0 1 10 (41571745234831) box17503_3_gram245 box17503_3_gram252
private theorem box17503_3_gram244_checked : box17503_3_gram244.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram243_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram244_run box17503_3_gram244_left_eq box17503_3_gram244_right_eq box17503_3_gram245_checked box17503_3_gram252_checked

private theorem box17503_3_gram281_run : box17503_3_gram243_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram243_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram243_right

private def box17503_3_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram243_right 0 0 1 10 (41571745234831) false).map Grid.toRows)
private def box17503_3_gram281_left : Option (Grid 11) := box17503_3_gram281_leftRows.map Grid.ofRows
private theorem box17503_3_gram281_left_eq : splitChild? row17503Orientation.signs box17503_3_gram243_right 0 0 1 10 (41571745234831) false = box17503_3_gram281_left := by decide +kernel

private def box17503_3_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram243_right 0 0 1 10 (41571745234831) true).map Grid.toRows)
private def box17503_3_gram281_right : Option (Grid 11) := box17503_3_gram281_rightRows.map Grid.ofRows
private theorem box17503_3_gram281_right_eq : splitChild? row17503Orientation.signs box17503_3_gram243_right 0 0 1 10 (41571745234831) true = box17503_3_gram281_right := by decide +kernel

private def box17503_3_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram281_left.bind (run row17503Orientation.signs 8 0x31a881a7a38787a3a87387a1a381a371))).map Grid.toRows)
private def box17503_3_gram282_run0 : Option (Grid 11) := box17503_3_gram282_run0Rows.map Grid.ofRows
private theorem box17503_3_gram282_run0_eq : (box17503_3_gram281_left.bind (run row17503Orientation.signs 8 0x31a881a7a38787a3a87387a1a381a371)) = box17503_3_gram282_run0 := by decide +kernel

private theorem box17503_3_gram282_run : box17503_3_gram281_left.bind (run row17503Orientation.signs 8 0x31a881a7a38787a3a87387a1a381a371) = box17503_3_gram282_run0 :=
  box17503_3_gram282_run0_eq

def box17503_3_gram282 : Tree 11 := .close 8 0x31a881a7a38787a3a87387a1a381a371
private theorem box17503_3_gram282_checked : box17503_3_gram282.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram281_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram282_run (by decide +kernel)

private theorem box17503_3_gram283_run : box17503_3_gram281_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram281_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram281_right

private def box17503_3_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram281_right 0 0 1 8 (146150007504197) false).map Grid.toRows)
private def box17503_3_gram283_left : Option (Grid 11) := box17503_3_gram283_leftRows.map Grid.ofRows
private theorem box17503_3_gram283_left_eq : splitChild? row17503Orientation.signs box17503_3_gram281_right 0 0 1 8 (146150007504197) false = box17503_3_gram283_left := by decide +kernel

private def box17503_3_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram281_right 0 0 1 8 (146150007504197) true).map Grid.toRows)
private def box17503_3_gram283_right : Option (Grid 11) := box17503_3_gram283_rightRows.map Grid.ofRows
private theorem box17503_3_gram283_right_eq : splitChild? row17503Orientation.signs box17503_3_gram281_right 0 0 1 8 (146150007504197) true = box17503_3_gram283_right := by decide +kernel

private def box17503_3_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram283_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_3_gram284_run0 : Option (Grid 11) := box17503_3_gram284_run0Rows.map Grid.ofRows
private theorem box17503_3_gram284_run0_eq : (box17503_3_gram283_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_3_gram284_run0 := by decide +kernel

private theorem box17503_3_gram284_run : box17503_3_gram283_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_3_gram284_run0 :=
  box17503_3_gram284_run0_eq

def box17503_3_gram284 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_3_gram284_checked : box17503_3_gram284.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram283_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram284_run (by decide +kernel)

private theorem box17503_3_gram285_run : box17503_3_gram283_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram283_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram283_right

private def box17503_3_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram283_right 0 0 8 10 (-15844170408248) false).map Grid.toRows)
private def box17503_3_gram285_left : Option (Grid 11) := box17503_3_gram285_leftRows.map Grid.ofRows
private theorem box17503_3_gram285_left_eq : splitChild? row17503Orientation.signs box17503_3_gram283_right 0 0 8 10 (-15844170408248) false = box17503_3_gram285_left := by decide +kernel

private def box17503_3_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram283_right 0 0 8 10 (-15844170408248) true).map Grid.toRows)
private def box17503_3_gram285_right : Option (Grid 11) := box17503_3_gram285_rightRows.map Grid.ofRows
private theorem box17503_3_gram285_right_eq : splitChild? row17503Orientation.signs box17503_3_gram283_right 0 0 8 10 (-15844170408248) true = box17503_3_gram285_right := by decide +kernel

private theorem box17503_3_gram286_run : box17503_3_gram285_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram285_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram285_left

private def box17503_3_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram285_left 0 0 1 10 (67299320061414) false).map Grid.toRows)
private def box17503_3_gram286_left : Option (Grid 11) := box17503_3_gram286_leftRows.map Grid.ofRows
private theorem box17503_3_gram286_left_eq : splitChild? row17503Orientation.signs box17503_3_gram285_left 0 0 1 10 (67299320061414) false = box17503_3_gram286_left := by decide +kernel

private def box17503_3_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram285_left 0 0 1 10 (67299320061414) true).map Grid.toRows)
private def box17503_3_gram286_right : Option (Grid 11) := box17503_3_gram286_rightRows.map Grid.ofRows
private theorem box17503_3_gram286_right_eq : splitChild? row17503Orientation.signs box17503_3_gram285_left 0 0 1 10 (67299320061414) true = box17503_3_gram286_right := by decide +kernel

private def box17503_3_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram286_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_3_gram287_run0 : Option (Grid 11) := box17503_3_gram287_run0Rows.map Grid.ofRows
private theorem box17503_3_gram287_run0_eq : (box17503_3_gram286_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_3_gram287_run0 := by decide +kernel

private theorem box17503_3_gram287_run : box17503_3_gram286_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_3_gram287_run0 :=
  box17503_3_gram287_run0_eq

def box17503_3_gram287 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_3_gram287_checked : box17503_3_gram287.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram286_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram287_run (by decide +kernel)

private def box17503_3_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram286_right.bind (run row17503Orientation.signs 3 0xa38787a3a381))).map Grid.toRows)
private def box17503_3_gram288_run0 : Option (Grid 11) := box17503_3_gram288_run0Rows.map Grid.ofRows
private theorem box17503_3_gram288_run0_eq : (box17503_3_gram286_right.bind (run row17503Orientation.signs 3 0xa38787a3a381)) = box17503_3_gram288_run0 := by decide +kernel

private theorem box17503_3_gram288_run : box17503_3_gram286_right.bind (run row17503Orientation.signs 3 0xa38787a3a381) = box17503_3_gram288_run0 :=
  box17503_3_gram288_run0_eq

private def box17503_3_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram288_run0 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram288_left : Option (Grid 11) := box17503_3_gram288_leftRows.map Grid.ofRows
private theorem box17503_3_gram288_left_eq : splitChild? row17503Orientation.signs box17503_3_gram288_run0 0 0 1 8 (171043600849265) false = box17503_3_gram288_left := by decide +kernel

private def box17503_3_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram288_run0 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram288_right : Option (Grid 11) := box17503_3_gram288_rightRows.map Grid.ofRows
private theorem box17503_3_gram288_right_eq : splitChild? row17503Orientation.signs box17503_3_gram288_run0 0 0 1 8 (171043600849265) true = box17503_3_gram288_right := by decide +kernel

private def box17503_3_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram288_left.bind (run row17503Orientation.signs 2 0xa87387a1))).map Grid.toRows)
private def box17503_3_gram289_run0 : Option (Grid 11) := box17503_3_gram289_run0Rows.map Grid.ofRows
private theorem box17503_3_gram289_run0_eq : (box17503_3_gram288_left.bind (run row17503Orientation.signs 2 0xa87387a1)) = box17503_3_gram289_run0 := by decide +kernel

private theorem box17503_3_gram289_run : box17503_3_gram288_left.bind (run row17503Orientation.signs 2 0xa87387a1) = box17503_3_gram289_run0 :=
  box17503_3_gram289_run0_eq

def box17503_3_gram289 : Tree 11 := .close 2 0xa87387a1
private theorem box17503_3_gram289_checked : box17503_3_gram289.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram288_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram289_run (by decide +kernel)

private def box17503_3_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram288_right.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a97474a19781a2517251215075a871a851a850a881a7a387a187a08791835183708387a174819381a871873153a871a8918487a3918384a1a38184318031))).map Grid.toRows)
private def box17503_3_gram290_run0 : Option (Grid 11) := box17503_3_gram290_run0Rows.map Grid.ofRows
private theorem box17503_3_gram290_run0_eq : (box17503_3_gram288_right.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a97474a19781a2517251215075a871a851a850a881a7a387a187a08791835183708387a174819381a871873153a871a8918487a3918384a1a38184318031)) = box17503_3_gram290_run0 := by decide +kernel

private def box17503_3_gram290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram290_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a97474a19781a2517251215075a871a851a850a881a7a387a187a08791835183708387a174819381a871873153a8))).map Grid.toRows)
private def box17503_3_gram290_run8 : Option (Grid 11) := box17503_3_gram290_run8Rows.map Grid.ofRows
private theorem box17503_3_gram290_run8_eq : (box17503_3_gram290_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a97474a19781a2517251215075a871a851a850a881a7a387a187a08791835183708387a174819381a871873153a8)) = box17503_3_gram290_run8 := by decide +kernel

private def box17503_3_gram290_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram290_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a97474a19781a2517251215075a871a851a850a881a7a387a187a0879183))).map Grid.toRows)
private def box17503_3_gram290_run16 : Option (Grid 11) := box17503_3_gram290_run16Rows.map Grid.ofRows
private theorem box17503_3_gram290_run16_eq : (box17503_3_gram290_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a97474a19781a2517251215075a871a851a850a881a7a387a187a0879183)) = box17503_3_gram290_run16 := by decide +kernel

private def box17503_3_gram290_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram290_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a97474a19781a2517251215075a8))).map Grid.toRows)
private def box17503_3_gram290_run24 : Option (Grid 11) := box17503_3_gram290_run24Rows.map Grid.ofRows
private theorem box17503_3_gram290_run24_eq : (box17503_3_gram290_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a97474a19781a2517251215075a8)) = box17503_3_gram290_run24 := by decide +kernel

private def box17503_3_gram290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram290_run24.bind (run row17503Orientation.signs 4 0x321032a921a993a8))).map Grid.toRows)
private def box17503_3_gram290_run32 : Option (Grid 11) := box17503_3_gram290_run32Rows.map Grid.ofRows
private theorem box17503_3_gram290_run32_eq : (box17503_3_gram290_run24.bind (run row17503Orientation.signs 4 0x321032a921a993a8)) = box17503_3_gram290_run32 := by decide +kernel

private theorem box17503_3_gram290_run : box17503_3_gram288_right.bind (run row17503Orientation.signs 36 0x321032a921a993a89276a97474a19781a2517251215075a871a851a850a881a7a387a187a08791835183708387a174819381a871873153a871a8918487a3918384a1a38184318031) = box17503_3_gram290_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x321032a921a993a89276a97474a19781a2517251215075a871a851a850a881a7a387a187a08791835183708387a174819381a871873153a871a8918487a3918384a1a38184318031 box17503_3_gram290_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x321032a921a993a89276a97474a19781a2517251215075a871a851a850a881a7a387a187a08791835183708387a174819381a871873153a8 box17503_3_gram290_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a921a993a89276a97474a19781a2517251215075a871a851a850a881a7a387a187a0879183 box17503_3_gram290_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a993a89276a97474a19781a2517251215075a8 box17503_3_gram290_run24_eq (box17503_3_gram290_run32_eq))))

def box17503_3_gram290 : Tree 11 := .close 36 0x321032a921a993a89276a97474a19781a2517251215075a871a851a850a881a7a387a187a08791835183708387a174819381a871873153a871a8918487a3918384a1a38184318031
private theorem box17503_3_gram290_checked : box17503_3_gram290.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram288_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram290_run (by decide +kernel)

def box17503_3_gram288 : Tree 11 := .split 3 0xa38787a3a381 1 8 (171043600849265) box17503_3_gram289 box17503_3_gram290
private theorem box17503_3_gram288_checked : box17503_3_gram288.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram286_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram288_run box17503_3_gram288_left_eq box17503_3_gram288_right_eq box17503_3_gram289_checked box17503_3_gram290_checked

def box17503_3_gram286 : Tree 11 := .split 0 0x0 1 10 (67299320061414) box17503_3_gram287 box17503_3_gram288
private theorem box17503_3_gram286_checked : box17503_3_gram286.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram285_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram286_run box17503_3_gram286_left_eq box17503_3_gram286_right_eq box17503_3_gram287_checked box17503_3_gram288_checked

private def box17503_3_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram285_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_3_gram291_run0 : Option (Grid 11) := box17503_3_gram291_run0Rows.map Grid.ofRows
private theorem box17503_3_gram291_run0_eq : (box17503_3_gram285_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_3_gram291_run0 := by decide +kernel

private theorem box17503_3_gram291_run : box17503_3_gram285_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_3_gram291_run0 :=
  box17503_3_gram291_run0_eq

def box17503_3_gram291 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_3_gram291_checked : box17503_3_gram291.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram285_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram291_run (by decide +kernel)

def box17503_3_gram285 : Tree 11 := .split 0 0x0 8 10 (-15844170408248) box17503_3_gram286 box17503_3_gram291
private theorem box17503_3_gram285_checked : box17503_3_gram285.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram283_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram285_run box17503_3_gram285_left_eq box17503_3_gram285_right_eq box17503_3_gram286_checked box17503_3_gram291_checked

def box17503_3_gram283 : Tree 11 := .split 0 0x0 1 8 (146150007504197) box17503_3_gram284 box17503_3_gram285
private theorem box17503_3_gram283_checked : box17503_3_gram283.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram281_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram283_run box17503_3_gram283_left_eq box17503_3_gram283_right_eq box17503_3_gram284_checked box17503_3_gram285_checked

def box17503_3_gram281 : Tree 11 := .split 0 0x0 1 10 (41571745234831) box17503_3_gram282 box17503_3_gram283
private theorem box17503_3_gram281_checked : box17503_3_gram281.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram243_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram281_run box17503_3_gram281_left_eq box17503_3_gram281_right_eq box17503_3_gram282_checked box17503_3_gram283_checked

def box17503_3_gram243 : Tree 11 := .split 0 0x0 8 10 (-41571745234832) box17503_3_gram244 box17503_3_gram281
private theorem box17503_3_gram243_checked : box17503_3_gram243.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram241_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram243_run box17503_3_gram243_left_eq box17503_3_gram243_right_eq box17503_3_gram244_checked box17503_3_gram281_checked

def box17503_3_gram241 : Tree 11 := .split 0 0x0 1 8 (96362820814061) box17503_3_gram242 box17503_3_gram243
theorem box17503_3_gram241_checked : box17503_3_gram241.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram241_run box17503_3_gram241_left_eq box17503_3_gram241_right_eq box17503_3_gram242_checked box17503_3_gram243_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
