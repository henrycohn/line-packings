module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

/-! # Gram checks for row 19941 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_28_gram234_run : box19941_28_gram204_right.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram204_right :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram204_right

private def box19941_28_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram204_right 0 0 1 11 (51324154950001) false).map Grid.toRows)
private def box19941_28_gram234_left : Option (Grid 12) := box19941_28_gram234_leftRows.map Grid.ofRows
private theorem box19941_28_gram234_left_eq : splitChild? row19941Orientation.signs box19941_28_gram204_right 0 0 1 11 (51324154950001) false = box19941_28_gram234_left := by decide +kernel

private def box19941_28_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram204_right 0 0 1 11 (51324154950001) true).map Grid.toRows)
private def box19941_28_gram234_right : Option (Grid 12) := box19941_28_gram234_rightRows.map Grid.ofRows
private theorem box19941_28_gram234_right_eq : splitChild? row19941Orientation.signs box19941_28_gram204_right 0 0 1 11 (51324154950001) true = box19941_28_gram234_right := by decide +kernel

private def box19941_28_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram234_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_28_gram235_run0 : Option (Grid 12) := box19941_28_gram235_run0Rows.map Grid.ofRows
private theorem box19941_28_gram235_run0_eq : (box19941_28_gram234_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_28_gram235_run0 := by decide +kernel

private theorem box19941_28_gram235_run : box19941_28_gram234_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_28_gram235_run0 :=
  box19941_28_gram235_run0_eq

private def box19941_28_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram235_run0 0 0 3 11 (-96415740332584) false).map Grid.toRows)
private def box19941_28_gram235_left : Option (Grid 12) := box19941_28_gram235_leftRows.map Grid.ofRows
private theorem box19941_28_gram235_left_eq : splitChild? row19941Orientation.signs box19941_28_gram235_run0 0 0 3 11 (-96415740332584) false = box19941_28_gram235_left := by decide +kernel

private def box19941_28_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram235_run0 0 0 3 11 (-96415740332584) true).map Grid.toRows)
private def box19941_28_gram235_right : Option (Grid 12) := box19941_28_gram235_rightRows.map Grid.ofRows
private theorem box19941_28_gram235_right_eq : splitChild? row19941Orientation.signs box19941_28_gram235_run0 0 0 3 11 (-96415740332584) true = box19941_28_gram235_right := by decide +kernel

private theorem box19941_28_gram236_run : box19941_28_gram235_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram235_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram235_left

private def box19941_28_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram235_left 0 0 4 11 (96415740332583) false).map Grid.toRows)
private def box19941_28_gram236_left : Option (Grid 12) := box19941_28_gram236_leftRows.map Grid.ofRows
private theorem box19941_28_gram236_left_eq : splitChild? row19941Orientation.signs box19941_28_gram235_left 0 0 4 11 (96415740332583) false = box19941_28_gram236_left := by decide +kernel

private def box19941_28_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram235_left 0 0 4 11 (96415740332583) true).map Grid.toRows)
private def box19941_28_gram236_right : Option (Grid 12) := box19941_28_gram236_rightRows.map Grid.ofRows
private theorem box19941_28_gram236_right_eq : splitChild? row19941Orientation.signs box19941_28_gram235_left 0 0 4 11 (96415740332583) true = box19941_28_gram236_right := by decide +kernel

private def box19941_28_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram236_left.bind (run row19941Orientation.signs 3 0x43baa3b1a1b4))).map Grid.toRows)
private def box19941_28_gram237_run0 : Option (Grid 12) := box19941_28_gram237_run0Rows.map Grid.ofRows
private theorem box19941_28_gram237_run0_eq : (box19941_28_gram236_left.bind (run row19941Orientation.signs 3 0x43baa3b1a1b4)) = box19941_28_gram237_run0 := by decide +kernel

private theorem box19941_28_gram237_run : box19941_28_gram236_left.bind (run row19941Orientation.signs 3 0x43baa3b1a1b4) = box19941_28_gram237_run0 :=
  box19941_28_gram237_run0_eq

private def box19941_28_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram237_run0 0 0 1 11 (40051258604355) false).map Grid.toRows)
private def box19941_28_gram237_left : Option (Grid 12) := box19941_28_gram237_leftRows.map Grid.ofRows
private theorem box19941_28_gram237_left_eq : splitChild? row19941Orientation.signs box19941_28_gram237_run0 0 0 1 11 (40051258604355) false = box19941_28_gram237_left := by decide +kernel

private def box19941_28_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram237_run0 0 0 1 11 (40051258604355) true).map Grid.toRows)
private def box19941_28_gram237_right : Option (Grid 12) := box19941_28_gram237_rightRows.map Grid.ofRows
private theorem box19941_28_gram237_right_eq : splitChild? row19941Orientation.signs box19941_28_gram237_run0 0 0 1 11 (40051258604355) true = box19941_28_gram237_right := by decide +kernel

private def box19941_28_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram237_left.bind (run row19941Orientation.signs 3 0x6571b251b031))).map Grid.toRows)
private def box19941_28_gram238_run0 : Option (Grid 12) := box19941_28_gram238_run0Rows.map Grid.ofRows
private theorem box19941_28_gram238_run0_eq : (box19941_28_gram237_left.bind (run row19941Orientation.signs 3 0x6571b251b031)) = box19941_28_gram238_run0 := by decide +kernel

private theorem box19941_28_gram238_run : box19941_28_gram237_left.bind (run row19941Orientation.signs 3 0x6571b251b031) = box19941_28_gram238_run0 :=
  box19941_28_gram238_run0_eq

private def box19941_28_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram238_run0 0 0 3 11 (-107688636678230) false).map Grid.toRows)
private def box19941_28_gram238_left : Option (Grid 12) := box19941_28_gram238_leftRows.map Grid.ofRows
private theorem box19941_28_gram238_left_eq : splitChild? row19941Orientation.signs box19941_28_gram238_run0 0 0 3 11 (-107688636678230) false = box19941_28_gram238_left := by decide +kernel

private def box19941_28_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram238_run0 0 0 3 11 (-107688636678230) true).map Grid.toRows)
private def box19941_28_gram238_right : Option (Grid 12) := box19941_28_gram238_rightRows.map Grid.ofRows
private theorem box19941_28_gram238_right_eq : splitChild? row19941Orientation.signs box19941_28_gram238_run0 0 0 3 11 (-107688636678230) true = box19941_28_gram238_right := by decide +kernel

private def box19941_28_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram238_left.bind (run row19941Orientation.signs 14 0xb052b21032102153b05221b0b2103210b05221b0b210b052b731b210))).map Grid.toRows)
private def box19941_28_gram239_run0 : Option (Grid 12) := box19941_28_gram239_run0Rows.map Grid.ofRows
private theorem box19941_28_gram239_run0_eq : (box19941_28_gram238_left.bind (run row19941Orientation.signs 14 0xb052b21032102153b05221b0b2103210b05221b0b210b052b731b210)) = box19941_28_gram239_run0 := by decide +kernel

private theorem box19941_28_gram239_run : box19941_28_gram238_left.bind (run row19941Orientation.signs 14 0xb052b21032102153b05221b0b2103210b05221b0b210b052b731b210) = box19941_28_gram239_run0 :=
  box19941_28_gram239_run0_eq

private def box19941_28_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram239_run0 0 0 4 11 (85142843986937) false).map Grid.toRows)
private def box19941_28_gram239_left : Option (Grid 12) := box19941_28_gram239_leftRows.map Grid.ofRows
private theorem box19941_28_gram239_left_eq : splitChild? row19941Orientation.signs box19941_28_gram239_run0 0 0 4 11 (85142843986937) false = box19941_28_gram239_left := by decide +kernel

private def box19941_28_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram239_run0 0 0 4 11 (85142843986937) true).map Grid.toRows)
private def box19941_28_gram239_right : Option (Grid 12) := box19941_28_gram239_rightRows.map Grid.ofRows
private theorem box19941_28_gram239_right_eq : splitChild? row19941Orientation.signs box19941_28_gram239_run0 0 0 4 11 (85142843986937) true = box19941_28_gram239_right := by decide +kernel

private def box19941_28_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram239_left.bind (run row19941Orientation.signs 1 0x6320))).map Grid.toRows)
private def box19941_28_gram240_run0 : Option (Grid 12) := box19941_28_gram240_run0Rows.map Grid.ofRows
private theorem box19941_28_gram240_run0_eq : (box19941_28_gram239_left.bind (run row19941Orientation.signs 1 0x6320)) = box19941_28_gram240_run0 := by decide +kernel

private theorem box19941_28_gram240_run : box19941_28_gram239_left.bind (run row19941Orientation.signs 1 0x6320) = box19941_28_gram240_run0 :=
  box19941_28_gram240_run0_eq

private def box19941_28_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram240_run0 0 0 1 11 (34414810431532) false).map Grid.toRows)
private def box19941_28_gram240_left : Option (Grid 12) := box19941_28_gram240_leftRows.map Grid.ofRows
private theorem box19941_28_gram240_left_eq : splitChild? row19941Orientation.signs box19941_28_gram240_run0 0 0 1 11 (34414810431532) false = box19941_28_gram240_left := by decide +kernel

private def box19941_28_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram240_run0 0 0 1 11 (34414810431532) true).map Grid.toRows)
private def box19941_28_gram240_right : Option (Grid 12) := box19941_28_gram240_rightRows.map Grid.ofRows
private theorem box19941_28_gram240_right_eq : splitChild? row19941Orientation.signs box19941_28_gram240_run0 0 0 1 11 (34414810431532) true = box19941_28_gram240_right := by decide +kernel

private def box19941_28_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram240_left.bind (run row19941Orientation.signs 8 0x312032b5215353626532321021b553b1))).map Grid.toRows)
private def box19941_28_gram241_run0 : Option (Grid 12) := box19941_28_gram241_run0Rows.map Grid.ofRows
private theorem box19941_28_gram241_run0_eq : (box19941_28_gram240_left.bind (run row19941Orientation.signs 8 0x312032b5215353626532321021b553b1)) = box19941_28_gram241_run0 := by decide +kernel

private theorem box19941_28_gram241_run : box19941_28_gram240_left.bind (run row19941Orientation.signs 8 0x312032b5215353626532321021b553b1) = box19941_28_gram241_run0 :=
  box19941_28_gram241_run0_eq

def box19941_28_gram241 : Tree 12 := .close 8 0x312032b5215353626532321021b553b1
private theorem box19941_28_gram241_checked : box19941_28_gram241.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram240_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram241_run (by decide +kernel)

private def box19941_28_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram240_right.bind (run row19941Orientation.signs 12 0x10535362653250b153415041324042b554b143b140b1b051))).map Grid.toRows)
private def box19941_28_gram242_run0 : Option (Grid 12) := box19941_28_gram242_run0Rows.map Grid.ofRows
private theorem box19941_28_gram242_run0_eq : (box19941_28_gram240_right.bind (run row19941Orientation.signs 12 0x10535362653250b153415041324042b554b143b140b1b051)) = box19941_28_gram242_run0 := by decide +kernel

private theorem box19941_28_gram242_run : box19941_28_gram240_right.bind (run row19941Orientation.signs 12 0x10535362653250b153415041324042b554b143b140b1b051) = box19941_28_gram242_run0 :=
  box19941_28_gram242_run0_eq

def box19941_28_gram242 : Tree 12 := .close 12 0x10535362653250b153415041324042b554b143b140b1b051
private theorem box19941_28_gram242_checked : box19941_28_gram242.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram240_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram242_run (by decide +kernel)

def box19941_28_gram240 : Tree 12 := .split 1 0x6320 1 11 (34414810431532) box19941_28_gram241 box19941_28_gram242
private theorem box19941_28_gram240_checked : box19941_28_gram240.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram239_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram240_run box19941_28_gram240_left_eq box19941_28_gram240_right_eq box19941_28_gram241_checked box19941_28_gram242_checked

private def box19941_28_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram239_right.bind (run row19941Orientation.signs 8 0x632071b36052b7a15041a1b454b140b1))).map Grid.toRows)
private def box19941_28_gram243_run0 : Option (Grid 12) := box19941_28_gram243_run0Rows.map Grid.ofRows
private theorem box19941_28_gram243_run0_eq : (box19941_28_gram239_right.bind (run row19941Orientation.signs 8 0x632071b36052b7a15041a1b454b140b1)) = box19941_28_gram243_run0 := by decide +kernel

private theorem box19941_28_gram243_run : box19941_28_gram239_right.bind (run row19941Orientation.signs 8 0x632071b36052b7a15041a1b454b140b1) = box19941_28_gram243_run0 :=
  box19941_28_gram243_run0_eq

private def box19941_28_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram243_run0 0 0 4 11 (90779292159760) false).map Grid.toRows)
private def box19941_28_gram243_left : Option (Grid 12) := box19941_28_gram243_leftRows.map Grid.ofRows
private theorem box19941_28_gram243_left_eq : splitChild? row19941Orientation.signs box19941_28_gram243_run0 0 0 4 11 (90779292159760) false = box19941_28_gram243_left := by decide +kernel

private def box19941_28_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram243_run0 0 0 4 11 (90779292159760) true).map Grid.toRows)
private def box19941_28_gram243_right : Option (Grid 12) := box19941_28_gram243_rightRows.map Grid.ofRows
private theorem box19941_28_gram243_right_eq : splitChild? row19941Orientation.signs box19941_28_gram243_run0 0 0 4 11 (90779292159760) true = box19941_28_gram243_right := by decide +kernel

private def box19941_28_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram243_left.bind (run row19941Orientation.signs 24 0x52b3b253536232102153536232102153536221b0324040b142535362b0523240b2534253536265323240425343b140b1))).map Grid.toRows)
private def box19941_28_gram244_run0 : Option (Grid 12) := box19941_28_gram244_run0Rows.map Grid.ofRows
private theorem box19941_28_gram244_run0_eq : (box19941_28_gram243_left.bind (run row19941Orientation.signs 24 0x52b3b253536232102153536232102153536221b0324040b142535362b0523240b2534253536265323240425343b140b1)) = box19941_28_gram244_run0 := by decide +kernel

private theorem box19941_28_gram244_run : box19941_28_gram243_left.bind (run row19941Orientation.signs 24 0x52b3b253536232102153536232102153536221b0324040b142535362b0523240b2534253536265323240425343b140b1) = box19941_28_gram244_run0 :=
  box19941_28_gram244_run0_eq

def box19941_28_gram244 : Tree 12 := .close 24 0x52b3b253536232102153536232102153536221b0324040b142535362b0523240b2534253536265323240425343b140b1
private theorem box19941_28_gram244_checked : box19941_28_gram244.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram243_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram244_run (by decide +kernel)

private def box19941_28_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram243_right.bind (run row19941Orientation.signs 32 0xb4535362543132102153536221b03210b25321535362b052503121b03210b073b25321535362b052b7a17031503121b0324071b3b073b2534253536270b1b7a13240a1b44253653254b143b140b1))).map Grid.toRows)
private def box19941_28_gram245_run0 : Option (Grid 12) := box19941_28_gram245_run0Rows.map Grid.ofRows
private theorem box19941_28_gram245_run0_eq : (box19941_28_gram243_right.bind (run row19941Orientation.signs 32 0xb4535362543132102153536221b03210b25321535362b052503121b03210b073b25321535362b052b7a17031503121b0324071b3b073b2534253536270b1b7a13240a1b44253653254b143b140b1)) = box19941_28_gram245_run0 := by decide +kernel

private def box19941_28_gram245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram245_run0.bind (run row19941Orientation.signs 7 0xb4535362543132102153536221b0))).map Grid.toRows)
private def box19941_28_gram245_run32 : Option (Grid 12) := box19941_28_gram245_run32Rows.map Grid.ofRows
private theorem box19941_28_gram245_run32_eq : (box19941_28_gram245_run0.bind (run row19941Orientation.signs 7 0xb4535362543132102153536221b0)) = box19941_28_gram245_run32 := by decide +kernel

private theorem box19941_28_gram245_run : box19941_28_gram243_right.bind (run row19941Orientation.signs 39 0xb4535362543132102153536221b03210b25321535362b052503121b03210b073b25321535362b052b7a17031503121b0324071b3b073b2534253536270b1b7a13240a1b44253653254b143b140b1) = box19941_28_gram245_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0xb4535362543132102153536221b03210b25321535362b052503121b03210b073b25321535362b052b7a17031503121b0324071b3b073b2534253536270b1b7a13240a1b44253653254b143b140b1 box19941_28_gram245_run0_eq (box19941_28_gram245_run32_eq)

def box19941_28_gram245 : Tree 12 := .close 39 0xb4535362543132102153536221b03210b25321535362b052503121b03210b073b25321535362b052b7a17031503121b0324071b3b073b2534253536270b1b7a13240a1b44253653254b143b140b1
private theorem box19941_28_gram245_checked : box19941_28_gram245.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram243_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram245_run (by decide +kernel)

def box19941_28_gram243 : Tree 12 := .split 8 0x632071b36052b7a15041a1b454b140b1 4 11 (90779292159760) box19941_28_gram244 box19941_28_gram245
private theorem box19941_28_gram243_checked : box19941_28_gram243.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram239_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram243_run box19941_28_gram243_left_eq box19941_28_gram243_right_eq box19941_28_gram244_checked box19941_28_gram245_checked

def box19941_28_gram239 : Tree 12 := .split 14 0xb052b21032102153b05221b0b2103210b05221b0b210b052b731b210 4 11 (85142843986937) box19941_28_gram240 box19941_28_gram243
private theorem box19941_28_gram239_checked : box19941_28_gram239.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram238_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram239_run box19941_28_gram239_left_eq box19941_28_gram239_right_eq box19941_28_gram240_checked box19941_28_gram243_checked

private def box19941_28_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram238_right.bind (run row19941Orientation.signs 13 0x52b3b25353626532325121b06320b253b052605250b1b031b210))).map Grid.toRows)
private def box19941_28_gram246_run0 : Option (Grid 12) := box19941_28_gram246_run0Rows.map Grid.ofRows
private theorem box19941_28_gram246_run0_eq : (box19941_28_gram238_right.bind (run row19941Orientation.signs 13 0x52b3b25353626532325121b06320b253b052605250b1b031b210)) = box19941_28_gram246_run0 := by decide +kernel

private theorem box19941_28_gram246_run : box19941_28_gram238_right.bind (run row19941Orientation.signs 13 0x52b3b25353626532325121b06320b253b052605250b1b031b210) = box19941_28_gram246_run0 :=
  box19941_28_gram246_run0_eq

def box19941_28_gram246 : Tree 12 := .close 13 0x52b3b25353626532325121b06320b253b052605250b1b031b210
private theorem box19941_28_gram246_checked : box19941_28_gram246.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram238_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram246_run (by decide +kernel)

def box19941_28_gram238 : Tree 12 := .split 3 0x6571b251b031 3 11 (-107688636678230) box19941_28_gram239 box19941_28_gram246
private theorem box19941_28_gram238_checked : box19941_28_gram238.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram237_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram238_run box19941_28_gram238_left_eq box19941_28_gram238_right_eq box19941_28_gram239_checked box19941_28_gram246_checked

private def box19941_28_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram237_right.bind (run row19941Orientation.signs 24 0x31b5b1535362653253b13240531043b542b554b3425343b150b14351405153416520b31050b454b143b140b1b051b031))).map Grid.toRows)
private def box19941_28_gram247_run0 : Option (Grid 12) := box19941_28_gram247_run0Rows.map Grid.ofRows
private theorem box19941_28_gram247_run0_eq : (box19941_28_gram237_right.bind (run row19941Orientation.signs 24 0x31b5b1535362653253b13240531043b542b554b3425343b150b14351405153416520b31050b454b143b140b1b051b031)) = box19941_28_gram247_run0 := by decide +kernel

private theorem box19941_28_gram247_run : box19941_28_gram237_right.bind (run row19941Orientation.signs 24 0x31b5b1535362653253b13240531043b542b554b3425343b150b14351405153416520b31050b454b143b140b1b051b031) = box19941_28_gram247_run0 :=
  box19941_28_gram247_run0_eq

def box19941_28_gram247 : Tree 12 := .close 24 0x31b5b1535362653253b13240531043b542b554b3425343b150b14351405153416520b31050b454b143b140b1b051b031
private theorem box19941_28_gram247_checked : box19941_28_gram247.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram237_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram247_run (by decide +kernel)

def box19941_28_gram237 : Tree 12 := .split 3 0x43baa3b1a1b4 1 11 (40051258604355) box19941_28_gram238 box19941_28_gram247
private theorem box19941_28_gram237_checked : box19941_28_gram237.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram236_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram237_run box19941_28_gram237_left_eq box19941_28_gram237_right_eq box19941_28_gram238_checked box19941_28_gram247_checked

private def box19941_28_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram236_right.bind (run row19941Orientation.signs 4 0x43b774b1b7a1a1b4))).map Grid.toRows)
private def box19941_28_gram248_run0 : Option (Grid 12) := box19941_28_gram248_run0Rows.map Grid.ofRows
private theorem box19941_28_gram248_run0_eq : (box19941_28_gram236_right.bind (run row19941Orientation.signs 4 0x43b774b1b7a1a1b4)) = box19941_28_gram248_run0 := by decide +kernel

private theorem box19941_28_gram248_run : box19941_28_gram236_right.bind (run row19941Orientation.signs 4 0x43b774b1b7a1a1b4) = box19941_28_gram248_run0 :=
  box19941_28_gram248_run0_eq

private def box19941_28_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram248_run0 0 0 1 11 (40051258604355) false).map Grid.toRows)
private def box19941_28_gram248_left : Option (Grid 12) := box19941_28_gram248_leftRows.map Grid.ofRows
private theorem box19941_28_gram248_left_eq : splitChild? row19941Orientation.signs box19941_28_gram248_run0 0 0 1 11 (40051258604355) false = box19941_28_gram248_left := by decide +kernel

private def box19941_28_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram248_run0 0 0 1 11 (40051258604355) true).map Grid.toRows)
private def box19941_28_gram248_right : Option (Grid 12) := box19941_28_gram248_rightRows.map Grid.ofRows
private theorem box19941_28_gram248_right_eq : splitChild? row19941Orientation.signs box19941_28_gram248_run0 0 0 1 11 (40051258604355) true = box19941_28_gram248_right := by decide +kernel

private def box19941_28_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram248_left.bind (run row19941Orientation.signs 10 0xb05265716320b210605254b150b140b1b251b031))).map Grid.toRows)
private def box19941_28_gram249_run0 : Option (Grid 12) := box19941_28_gram249_run0Rows.map Grid.ofRows
private theorem box19941_28_gram249_run0_eq : (box19941_28_gram248_left.bind (run row19941Orientation.signs 10 0xb05265716320b210605254b150b140b1b251b031)) = box19941_28_gram249_run0 := by decide +kernel

private theorem box19941_28_gram249_run : box19941_28_gram248_left.bind (run row19941Orientation.signs 10 0xb05265716320b210605254b150b140b1b251b031) = box19941_28_gram249_run0 :=
  box19941_28_gram249_run0_eq

private def box19941_28_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram249_run0 0 0 3 11 (-107688636678230) false).map Grid.toRows)
private def box19941_28_gram249_left : Option (Grid 12) := box19941_28_gram249_leftRows.map Grid.ofRows
private theorem box19941_28_gram249_left_eq : splitChild? row19941Orientation.signs box19941_28_gram249_run0 0 0 3 11 (-107688636678230) false = box19941_28_gram249_left := by decide +kernel

private def box19941_28_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram249_run0 0 0 3 11 (-107688636678230) true).map Grid.toRows)
private def box19941_28_gram249_right : Option (Grid 12) := box19941_28_gram249_rightRows.map Grid.ofRows
private theorem box19941_28_gram249_right_eq : splitChild? row19941Orientation.signs box19941_28_gram249_run0 0 0 3 11 (-107688636678230) true = box19941_28_gram249_right := by decide +kernel

private def box19941_28_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram249_left.bind (run row19941Orientation.signs 6 0x425363203240425343b1b731))).map Grid.toRows)
private def box19941_28_gram250_run0 : Option (Grid 12) := box19941_28_gram250_run0Rows.map Grid.ofRows
private theorem box19941_28_gram250_run0_eq : (box19941_28_gram249_left.bind (run row19941Orientation.signs 6 0x425363203240425343b1b731)) = box19941_28_gram250_run0 := by decide +kernel

private theorem box19941_28_gram250_run : box19941_28_gram249_left.bind (run row19941Orientation.signs 6 0x425363203240425343b1b731) = box19941_28_gram250_run0 :=
  box19941_28_gram250_run0_eq

private def box19941_28_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram250_run0 0 0 4 11 (107688636678228) false).map Grid.toRows)
private def box19941_28_gram250_left : Option (Grid 12) := box19941_28_gram250_leftRows.map Grid.ofRows
private theorem box19941_28_gram250_left_eq : splitChild? row19941Orientation.signs box19941_28_gram250_run0 0 0 4 11 (107688636678228) false = box19941_28_gram250_left := by decide +kernel

private def box19941_28_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram250_run0 0 0 4 11 (107688636678228) true).map Grid.toRows)
private def box19941_28_gram250_right : Option (Grid 12) := box19941_28_gram250_rightRows.map Grid.ofRows
private theorem box19941_28_gram250_right_eq : splitChild? row19941Orientation.signs box19941_28_gram250_run0 0 0 4 11 (107688636678228) true = box19941_28_gram250_right := by decide +kernel

private def box19941_28_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram250_left.bind (run row19941Orientation.signs 32 0xb45353625310321054b3215353625041503121b03210b25321535362b05240b1503121b03210b073b25321535362b05270b1503121b03210b073b25321535362b052b7a17031503121b0324071b3b073b25342535362b052b7a17031324071b3b25342535362653270b1b7a13240b210a1b44253215343b13240))).map Grid.toRows)
private def box19941_28_gram251_run0 : Option (Grid 12) := box19941_28_gram251_run0Rows.map Grid.ofRows
private theorem box19941_28_gram251_run0_eq : (box19941_28_gram250_left.bind (run row19941Orientation.signs 32 0xb45353625310321054b3215353625041503121b03210b25321535362b05240b1503121b03210b073b25321535362b05270b1503121b03210b073b25321535362b052b7a17031503121b0324071b3b073b25342535362b052b7a17031324071b3b25342535362653270b1b7a13240b210a1b44253215343b13240)) = box19941_28_gram251_run0 := by decide +kernel

private def box19941_28_gram251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram251_run0.bind (run row19941Orientation.signs 29 0xb45353625310321054b3215353625041503121b03210b25321535362b05240b1503121b03210b073b25321535362b05270b1503121b03210b073))).map Grid.toRows)
private def box19941_28_gram251_run32 : Option (Grid 12) := box19941_28_gram251_run32Rows.map Grid.ofRows
private theorem box19941_28_gram251_run32_eq : (box19941_28_gram251_run0.bind (run row19941Orientation.signs 29 0xb45353625310321054b3215353625041503121b03210b25321535362b05240b1503121b03210b073b25321535362b05270b1503121b03210b073)) = box19941_28_gram251_run32 := by decide +kernel

private theorem box19941_28_gram251_run : box19941_28_gram250_left.bind (run row19941Orientation.signs 61 0xb45353625310321054b3215353625041503121b03210b25321535362b05240b1503121b03210b073b25321535362b05270b1503121b03210b073b25321535362b052b7a17031503121b0324071b3b073b25342535362b052b7a17031324071b3b25342535362653270b1b7a13240b210a1b44253215343b13240) = box19941_28_gram251_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0xb45353625310321054b3215353625041503121b03210b25321535362b05240b1503121b03210b073b25321535362b05270b1503121b03210b073b25321535362b052b7a17031503121b0324071b3b073b25342535362b052b7a17031324071b3b25342535362653270b1b7a13240b210a1b44253215343b13240 box19941_28_gram251_run0_eq (box19941_28_gram251_run32_eq)

def box19941_28_gram251 : Tree 12 := .close 61 0xb45353625310321054b3215353625041503121b03210b25321535362b05240b1503121b03210b073b25321535362b05270b1503121b03210b073b25321535362b052b7a17031503121b0324071b3b073b25342535362b052b7a17031324071b3b25342535362653270b1b7a13240b210a1b44253215343b13240
private theorem box19941_28_gram251_checked : box19941_28_gram251.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram250_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram251_run (by decide +kernel)

private def box19941_28_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram250_right.bind (run row19941Orientation.signs 11 0xb4535362321021535362653221b0324042b554b143b1))).map Grid.toRows)
private def box19941_28_gram252_run0 : Option (Grid 12) := box19941_28_gram252_run0Rows.map Grid.ofRows
private theorem box19941_28_gram252_run0_eq : (box19941_28_gram250_right.bind (run row19941Orientation.signs 11 0xb4535362321021535362653221b0324042b554b143b1)) = box19941_28_gram252_run0 := by decide +kernel

private theorem box19941_28_gram252_run : box19941_28_gram250_right.bind (run row19941Orientation.signs 11 0xb4535362321021535362653221b0324042b554b143b1) = box19941_28_gram252_run0 :=
  box19941_28_gram252_run0_eq

def box19941_28_gram252 : Tree 12 := .close 11 0xb4535362321021535362653221b0324042b554b143b1
private theorem box19941_28_gram252_checked : box19941_28_gram252.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram250_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram252_run (by decide +kernel)

def box19941_28_gram250 : Tree 12 := .split 6 0x425363203240425343b1b731 4 11 (107688636678228) box19941_28_gram251 box19941_28_gram252
private theorem box19941_28_gram250_checked : box19941_28_gram250.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram249_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram250_run box19941_28_gram250_left_eq box19941_28_gram250_right_eq box19941_28_gram251_checked box19941_28_gram252_checked

private def box19941_28_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram249_right.bind (run row19941Orientation.signs 9 0x52b3b253536265323251532121b0b253b031))).map Grid.toRows)
private def box19941_28_gram253_run0 : Option (Grid 12) := box19941_28_gram253_run0Rows.map Grid.ofRows
private theorem box19941_28_gram253_run0_eq : (box19941_28_gram249_right.bind (run row19941Orientation.signs 9 0x52b3b253536265323251532121b0b253b031)) = box19941_28_gram253_run0 := by decide +kernel

private theorem box19941_28_gram253_run : box19941_28_gram249_right.bind (run row19941Orientation.signs 9 0x52b3b253536265323251532121b0b253b031) = box19941_28_gram253_run0 :=
  box19941_28_gram253_run0_eq

def box19941_28_gram253 : Tree 12 := .close 9 0x52b3b253536265323251532121b0b253b031
private theorem box19941_28_gram253_checked : box19941_28_gram253.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram249_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram253_run (by decide +kernel)

def box19941_28_gram249 : Tree 12 := .split 10 0xb05265716320b210605254b150b140b1b251b031 3 11 (-107688636678230) box19941_28_gram250 box19941_28_gram253
private theorem box19941_28_gram249_checked : box19941_28_gram249.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram248_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram249_run box19941_28_gram249_left_eq box19941_28_gram249_right_eq box19941_28_gram250_checked box19941_28_gram253_checked

private def box19941_28_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram248_right.bind (run row19941Orientation.signs 7 0xb74174ba71bab73070b1b051b031))).map Grid.toRows)
private def box19941_28_gram254_run0 : Option (Grid 12) := box19941_28_gram254_run0Rows.map Grid.ofRows
private theorem box19941_28_gram254_run0_eq : (box19941_28_gram248_right.bind (run row19941Orientation.signs 7 0xb74174ba71bab73070b1b051b031)) = box19941_28_gram254_run0 := by decide +kernel

private theorem box19941_28_gram254_run : box19941_28_gram248_right.bind (run row19941Orientation.signs 7 0xb74174ba71bab73070b1b051b031) = box19941_28_gram254_run0 :=
  box19941_28_gram254_run0_eq

def box19941_28_gram254 : Tree 12 := .close 7 0xb74174ba71bab73070b1b051b031
private theorem box19941_28_gram254_checked : box19941_28_gram254.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram248_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram254_run (by decide +kernel)

def box19941_28_gram248 : Tree 12 := .split 4 0x43b774b1b7a1a1b4 1 11 (40051258604355) box19941_28_gram249 box19941_28_gram254
private theorem box19941_28_gram248_checked : box19941_28_gram248.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram236_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram248_run box19941_28_gram248_left_eq box19941_28_gram248_right_eq box19941_28_gram249_checked box19941_28_gram254_checked

def box19941_28_gram236 : Tree 12 := .split 0 0x0 4 11 (96415740332583) box19941_28_gram237 box19941_28_gram248
private theorem box19941_28_gram236_checked : box19941_28_gram236.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram235_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram236_run box19941_28_gram236_left_eq box19941_28_gram236_right_eq box19941_28_gram237_checked box19941_28_gram248_checked

private def box19941_28_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram235_right.bind (run row19941Orientation.signs 4 0x5021213032b5b231))).map Grid.toRows)
private def box19941_28_gram255_run0 : Option (Grid 12) := box19941_28_gram255_run0Rows.map Grid.ofRows
private theorem box19941_28_gram255_run0_eq : (box19941_28_gram235_right.bind (run row19941Orientation.signs 4 0x5021213032b5b231)) = box19941_28_gram255_run0 := by decide +kernel

private theorem box19941_28_gram255_run : box19941_28_gram235_right.bind (run row19941Orientation.signs 4 0x5021213032b5b231) = box19941_28_gram255_run0 :=
  box19941_28_gram255_run0_eq

def box19941_28_gram255 : Tree 12 := .close 4 0x5021213032b5b231
private theorem box19941_28_gram255_checked : box19941_28_gram255.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram235_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram255_run (by decide +kernel)

def box19941_28_gram235 : Tree 12 := .split 1 0xb051 3 11 (-96415740332584) box19941_28_gram236 box19941_28_gram255
private theorem box19941_28_gram235_checked : box19941_28_gram235.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram234_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram235_run box19941_28_gram235_left_eq box19941_28_gram235_right_eq box19941_28_gram236_checked box19941_28_gram255_checked

private def box19941_28_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram234_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_28_gram256_run0 : Option (Grid 12) := box19941_28_gram256_run0Rows.map Grid.ofRows
private theorem box19941_28_gram256_run0_eq : (box19941_28_gram234_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_28_gram256_run0 := by decide +kernel

private theorem box19941_28_gram256_run : box19941_28_gram234_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_28_gram256_run0 :=
  box19941_28_gram256_run0_eq

private def box19941_28_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram256_run0 0 0 3 11 (-96415740332584) false).map Grid.toRows)
private def box19941_28_gram256_left : Option (Grid 12) := box19941_28_gram256_leftRows.map Grid.ofRows
private theorem box19941_28_gram256_left_eq : splitChild? row19941Orientation.signs box19941_28_gram256_run0 0 0 3 11 (-96415740332584) false = box19941_28_gram256_left := by decide +kernel

private def box19941_28_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram256_run0 0 0 3 11 (-96415740332584) true).map Grid.toRows)
private def box19941_28_gram256_right : Option (Grid 12) := box19941_28_gram256_rightRows.map Grid.ofRows
private theorem box19941_28_gram256_right_eq : splitChild? row19941Orientation.signs box19941_28_gram256_run0 0 0 3 11 (-96415740332584) true = box19941_28_gram256_right := by decide +kernel

private theorem box19941_28_gram257_run : box19941_28_gram256_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram256_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram256_left

private def box19941_28_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram256_left 0 0 4 11 (96415740332583) false).map Grid.toRows)
private def box19941_28_gram257_left : Option (Grid 12) := box19941_28_gram257_leftRows.map Grid.ofRows
private theorem box19941_28_gram257_left_eq : splitChild? row19941Orientation.signs box19941_28_gram256_left 0 0 4 11 (96415740332583) false = box19941_28_gram257_left := by decide +kernel

private def box19941_28_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram256_left 0 0 4 11 (96415740332583) true).map Grid.toRows)
private def box19941_28_gram257_right : Option (Grid 12) := box19941_28_gram257_rightRows.map Grid.ofRows
private theorem box19941_28_gram257_right_eq : splitChild? row19941Orientation.signs box19941_28_gram256_left 0 0 4 11 (96415740332583) true = box19941_28_gram257_right := by decide +kernel

private theorem box19941_28_gram258_run : box19941_28_gram257_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram257_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram257_left

private def box19941_28_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram257_left 0 0 1 11 (62597051295646) false).map Grid.toRows)
private def box19941_28_gram258_left : Option (Grid 12) := box19941_28_gram258_leftRows.map Grid.ofRows
private theorem box19941_28_gram258_left_eq : splitChild? row19941Orientation.signs box19941_28_gram257_left 0 0 1 11 (62597051295646) false = box19941_28_gram258_left := by decide +kernel

private def box19941_28_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram257_left 0 0 1 11 (62597051295646) true).map Grid.toRows)
private def box19941_28_gram258_right : Option (Grid 12) := box19941_28_gram258_rightRows.map Grid.ofRows
private theorem box19941_28_gram258_right_eq : splitChild? row19941Orientation.signs box19941_28_gram257_left 0 0 1 11 (62597051295646) true = box19941_28_gram258_right := by decide +kernel

private def box19941_28_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram258_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_28_gram259_run0 : Option (Grid 12) := box19941_28_gram259_run0Rows.map Grid.ofRows
private theorem box19941_28_gram259_run0_eq : (box19941_28_gram258_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_28_gram259_run0 := by decide +kernel

private theorem box19941_28_gram259_run : box19941_28_gram258_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_28_gram259_run0 :=
  box19941_28_gram259_run0_eq

private def box19941_28_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram259_run0 0 0 3 11 (-107688636678230) false).map Grid.toRows)
private def box19941_28_gram259_left : Option (Grid 12) := box19941_28_gram259_leftRows.map Grid.ofRows
private theorem box19941_28_gram259_left_eq : splitChild? row19941Orientation.signs box19941_28_gram259_run0 0 0 3 11 (-107688636678230) false = box19941_28_gram259_left := by decide +kernel

private def box19941_28_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram259_run0 0 0 3 11 (-107688636678230) true).map Grid.toRows)
private def box19941_28_gram259_right : Option (Grid 12) := box19941_28_gram259_rightRows.map Grid.ofRows
private theorem box19941_28_gram259_right_eq : splitChild? row19941Orientation.signs box19941_28_gram259_run0 0 0 3 11 (-107688636678230) true = box19941_28_gram259_right := by decide +kernel

private def box19941_28_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram259_left.bind (run row19941Orientation.signs 5 0xb15353b1531050b1b031))).map Grid.toRows)
private def box19941_28_gram260_run0 : Option (Grid 12) := box19941_28_gram260_run0Rows.map Grid.ofRows
private theorem box19941_28_gram260_run0_eq : (box19941_28_gram259_left.bind (run row19941Orientation.signs 5 0xb15353b1531050b1b031)) = box19941_28_gram260_run0 := by decide +kernel

private theorem box19941_28_gram260_run : box19941_28_gram259_left.bind (run row19941Orientation.signs 5 0xb15353b1531050b1b031) = box19941_28_gram260_run0 :=
  box19941_28_gram260_run0_eq

def box19941_28_gram260 : Tree 12 := .close 5 0xb15353b1531050b1b031
private theorem box19941_28_gram260_checked : box19941_28_gram260.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram259_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram260_run (by decide +kernel)

private def box19941_28_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram259_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_28_gram261_run0 : Option (Grid 12) := box19941_28_gram261_run0Rows.map Grid.ofRows
private theorem box19941_28_gram261_run0_eq : (box19941_28_gram259_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_28_gram261_run0 := by decide +kernel

private theorem box19941_28_gram261_run : box19941_28_gram259_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_28_gram261_run0 :=
  box19941_28_gram261_run0_eq

def box19941_28_gram261 : Tree 12 := .close 1 0xb031
private theorem box19941_28_gram261_checked : box19941_28_gram261.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram259_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram261_run (by decide +kernel)

def box19941_28_gram259 : Tree 12 := .split 1 0xb051 3 11 (-107688636678230) box19941_28_gram260 box19941_28_gram261
private theorem box19941_28_gram259_checked : box19941_28_gram259.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram258_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram259_run box19941_28_gram259_left_eq box19941_28_gram259_right_eq box19941_28_gram260_checked box19941_28_gram261_checked

private def box19941_28_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram258_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_28_gram262_run0 : Option (Grid 12) := box19941_28_gram262_run0Rows.map Grid.ofRows
private theorem box19941_28_gram262_run0_eq : (box19941_28_gram258_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_28_gram262_run0 := by decide +kernel

private theorem box19941_28_gram262_run : box19941_28_gram258_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_28_gram262_run0 :=
  box19941_28_gram262_run0_eq

private def box19941_28_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram262_run0 0 0 3 11 (-107688636678230) false).map Grid.toRows)
private def box19941_28_gram262_left : Option (Grid 12) := box19941_28_gram262_leftRows.map Grid.ofRows
private theorem box19941_28_gram262_left_eq : splitChild? row19941Orientation.signs box19941_28_gram262_run0 0 0 3 11 (-107688636678230) false = box19941_28_gram262_left := by decide +kernel

private def box19941_28_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram262_run0 0 0 3 11 (-107688636678230) true).map Grid.toRows)
private def box19941_28_gram262_right : Option (Grid 12) := box19941_28_gram262_rightRows.map Grid.ofRows
private theorem box19941_28_gram262_right_eq : splitChild? row19941Orientation.signs box19941_28_gram262_run0 0 0 3 11 (-107688636678230) true = box19941_28_gram262_right := by decide +kernel

private def box19941_28_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram262_left.bind (run row19941Orientation.signs 16 0x51b3b15353623210215353b121506520531050b1b031b073708187b381b3b731))).map Grid.toRows)
private def box19941_28_gram263_run0 : Option (Grid 12) := box19941_28_gram263_run0Rows.map Grid.ofRows
private theorem box19941_28_gram263_run0_eq : (box19941_28_gram262_left.bind (run row19941Orientation.signs 16 0x51b3b15353623210215353b121506520531050b1b031b073708187b381b3b731)) = box19941_28_gram263_run0 := by decide +kernel

private theorem box19941_28_gram263_run : box19941_28_gram262_left.bind (run row19941Orientation.signs 16 0x51b3b15353623210215353b121506520531050b1b031b073708187b381b3b731) = box19941_28_gram263_run0 :=
  box19941_28_gram263_run0_eq

def box19941_28_gram263 : Tree 12 := .close 16 0x51b3b15353623210215353b121506520531050b1b031b073708187b381b3b731
private theorem box19941_28_gram263_checked : box19941_28_gram263.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram262_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram263_run (by decide +kernel)

private def box19941_28_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram262_right.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_28_gram264_run0 : Option (Grid 12) := box19941_28_gram264_run0Rows.map Grid.ofRows
private theorem box19941_28_gram264_run0_eq : (box19941_28_gram262_right.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_28_gram264_run0 := by decide +kernel

private theorem box19941_28_gram264_run : box19941_28_gram262_right.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_28_gram264_run0 :=
  box19941_28_gram264_run0_eq

def box19941_28_gram264 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_28_gram264_checked : box19941_28_gram264.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram262_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram264_run (by decide +kernel)

def box19941_28_gram262 : Tree 12 := .split 1 0xb051 3 11 (-107688636678230) box19941_28_gram263 box19941_28_gram264
private theorem box19941_28_gram262_checked : box19941_28_gram262.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram258_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram262_run box19941_28_gram262_left_eq box19941_28_gram262_right_eq box19941_28_gram263_checked box19941_28_gram264_checked

def box19941_28_gram258 : Tree 12 := .split 0 0x0 1 11 (62597051295646) box19941_28_gram259 box19941_28_gram262
private theorem box19941_28_gram258_checked : box19941_28_gram258.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram257_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram258_run box19941_28_gram258_left_eq box19941_28_gram258_right_eq box19941_28_gram259_checked box19941_28_gram262_checked

private def box19941_28_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram257_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_28_gram265_run0 : Option (Grid 12) := box19941_28_gram265_run0Rows.map Grid.ofRows
private theorem box19941_28_gram265_run0_eq : (box19941_28_gram257_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_28_gram265_run0 := by decide +kernel

private theorem box19941_28_gram265_run : box19941_28_gram257_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_28_gram265_run0 :=
  box19941_28_gram265_run0_eq

private def box19941_28_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram265_run0 0 0 1 11 (62597051295646) false).map Grid.toRows)
private def box19941_28_gram265_left : Option (Grid 12) := box19941_28_gram265_leftRows.map Grid.ofRows
private theorem box19941_28_gram265_left_eq : splitChild? row19941Orientation.signs box19941_28_gram265_run0 0 0 1 11 (62597051295646) false = box19941_28_gram265_left := by decide +kernel

private def box19941_28_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram265_run0 0 0 1 11 (62597051295646) true).map Grid.toRows)
private def box19941_28_gram265_right : Option (Grid 12) := box19941_28_gram265_rightRows.map Grid.ofRows
private theorem box19941_28_gram265_right_eq : splitChild? row19941Orientation.signs box19941_28_gram265_run0 0 0 1 11 (62597051295646) true = box19941_28_gram265_right := by decide +kernel

private def box19941_28_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram265_left.bind (run row19941Orientation.signs 2 0xa1b4b051))).map Grid.toRows)
private def box19941_28_gram266_run0 : Option (Grid 12) := box19941_28_gram266_run0Rows.map Grid.ofRows
private theorem box19941_28_gram266_run0_eq : (box19941_28_gram265_left.bind (run row19941Orientation.signs 2 0xa1b4b051)) = box19941_28_gram266_run0 := by decide +kernel

private theorem box19941_28_gram266_run : box19941_28_gram265_left.bind (run row19941Orientation.signs 2 0xa1b4b051) = box19941_28_gram266_run0 :=
  box19941_28_gram266_run0_eq

private def box19941_28_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram266_run0 0 0 3 11 (-107688636678230) false).map Grid.toRows)
private def box19941_28_gram266_left : Option (Grid 12) := box19941_28_gram266_leftRows.map Grid.ofRows
private theorem box19941_28_gram266_left_eq : splitChild? row19941Orientation.signs box19941_28_gram266_run0 0 0 3 11 (-107688636678230) false = box19941_28_gram266_left := by decide +kernel

private def box19941_28_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram266_run0 0 0 3 11 (-107688636678230) true).map Grid.toRows)
private def box19941_28_gram266_right : Option (Grid 12) := box19941_28_gram266_rightRows.map Grid.ofRows
private theorem box19941_28_gram266_right_eq : splitChild? row19941Orientation.signs box19941_28_gram266_run0 0 0 3 11 (-107688636678230) true = box19941_28_gram266_right := by decide +kernel

private def box19941_28_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram266_left.bind (run row19941Orientation.signs 8 0xb7a1b741b731b31074ba71bab731b031))).map Grid.toRows)
private def box19941_28_gram267_run0 : Option (Grid 12) := box19941_28_gram267_run0Rows.map Grid.ofRows
private theorem box19941_28_gram267_run0_eq : (box19941_28_gram266_left.bind (run row19941Orientation.signs 8 0xb7a1b741b731b31074ba71bab731b031)) = box19941_28_gram267_run0 := by decide +kernel

private theorem box19941_28_gram267_run : box19941_28_gram266_left.bind (run row19941Orientation.signs 8 0xb7a1b741b731b31074ba71bab731b031) = box19941_28_gram267_run0 :=
  box19941_28_gram267_run0_eq

def box19941_28_gram267 : Tree 12 := .close 8 0xb7a1b741b731b31074ba71bab731b031
private theorem box19941_28_gram267_checked : box19941_28_gram267.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram266_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram267_run (by decide +kernel)

private def box19941_28_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram266_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_28_gram268_run0 : Option (Grid 12) := box19941_28_gram268_run0Rows.map Grid.ofRows
private theorem box19941_28_gram268_run0_eq : (box19941_28_gram266_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_28_gram268_run0 := by decide +kernel

private theorem box19941_28_gram268_run : box19941_28_gram266_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_28_gram268_run0 :=
  box19941_28_gram268_run0_eq

def box19941_28_gram268 : Tree 12 := .close 1 0xb031
private theorem box19941_28_gram268_checked : box19941_28_gram268.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram266_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram268_run (by decide +kernel)

def box19941_28_gram266 : Tree 12 := .split 2 0xa1b4b051 3 11 (-107688636678230) box19941_28_gram267 box19941_28_gram268
private theorem box19941_28_gram266_checked : box19941_28_gram266.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram265_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram266_run box19941_28_gram266_left_eq box19941_28_gram266_right_eq box19941_28_gram267_checked box19941_28_gram268_checked

private def box19941_28_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram265_right.bind (run row19941Orientation.signs 17 0xb7a474b1b7a1b74174bab74174ba71bab75474bab75474b175ba74baa5b154b1b731))).map Grid.toRows)
private def box19941_28_gram269_run0 : Option (Grid 12) := box19941_28_gram269_run0Rows.map Grid.ofRows
private theorem box19941_28_gram269_run0_eq : (box19941_28_gram265_right.bind (run row19941Orientation.signs 17 0xb7a474b1b7a1b74174bab74174ba71bab75474bab75474b175ba74baa5b154b1b731)) = box19941_28_gram269_run0 := by decide +kernel

private theorem box19941_28_gram269_run : box19941_28_gram265_right.bind (run row19941Orientation.signs 17 0xb7a474b1b7a1b74174bab74174ba71bab75474bab75474b175ba74baa5b154b1b731) = box19941_28_gram269_run0 :=
  box19941_28_gram269_run0_eq

def box19941_28_gram269 : Tree 12 := .close 17 0xb7a474b1b7a1b74174bab74174ba71bab75474bab75474b175ba74baa5b154b1b731
private theorem box19941_28_gram269_checked : box19941_28_gram269.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram265_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram269_run (by decide +kernel)

def box19941_28_gram265 : Tree 12 := .split 1 0xa1b4 1 11 (62597051295646) box19941_28_gram266 box19941_28_gram269
private theorem box19941_28_gram265_checked : box19941_28_gram265.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram257_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram265_run box19941_28_gram265_left_eq box19941_28_gram265_right_eq box19941_28_gram266_checked box19941_28_gram269_checked

def box19941_28_gram257 : Tree 12 := .split 0 0x0 4 11 (96415740332583) box19941_28_gram258 box19941_28_gram265
private theorem box19941_28_gram257_checked : box19941_28_gram257.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram256_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram257_run box19941_28_gram257_left_eq box19941_28_gram257_right_eq box19941_28_gram258_checked box19941_28_gram265_checked

private def box19941_28_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram256_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_28_gram270_run0 : Option (Grid 12) := box19941_28_gram270_run0Rows.map Grid.ofRows
private theorem box19941_28_gram270_run0_eq : (box19941_28_gram256_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_28_gram270_run0 := by decide +kernel

private theorem box19941_28_gram270_run : box19941_28_gram256_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_28_gram270_run0 :=
  box19941_28_gram270_run0_eq

def box19941_28_gram270 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_28_gram270_checked : box19941_28_gram270.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram256_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram270_run (by decide +kernel)

def box19941_28_gram256 : Tree 12 := .split 1 0xb051 3 11 (-96415740332584) box19941_28_gram257 box19941_28_gram270
private theorem box19941_28_gram256_checked : box19941_28_gram256.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram234_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram256_run box19941_28_gram256_left_eq box19941_28_gram256_right_eq box19941_28_gram257_checked box19941_28_gram270_checked

def box19941_28_gram234 : Tree 12 := .split 0 0x0 1 11 (51324154950001) box19941_28_gram235 box19941_28_gram256
theorem box19941_28_gram234_checked : box19941_28_gram234.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram204_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram234_run box19941_28_gram234_left_eq box19941_28_gram234_right_eq box19941_28_gram235_checked box19941_28_gram256_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
