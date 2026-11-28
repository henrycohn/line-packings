module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box07.Bounds

/-! # Gram checks for row 30378 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30378_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram10_right.bind (run row30378Orientation.signs 1 0x98b7))).map Grid.toRows)
private def box30378_7_gram28_run0 : Option (Grid 12) := box30378_7_gram28_run0Rows.map Grid.ofRows
private theorem box30378_7_gram28_run0_eq : (box30378_7_gram10_right.bind (run row30378Orientation.signs 1 0x98b7)) = box30378_7_gram28_run0 := by decide +kernel

private theorem box30378_7_gram28_run : box30378_7_gram10_right.bind (run row30378Orientation.signs 1 0x98b7) = box30378_7_gram28_run0 :=
  box30378_7_gram28_run0_eq

private def box30378_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram28_run0 0 0 7 11 (43503879797593) false).map Grid.toRows)
private def box30378_7_gram28_left : Option (Grid 12) := box30378_7_gram28_leftRows.map Grid.ofRows
private theorem box30378_7_gram28_left_eq : splitChild? row30378Orientation.signs box30378_7_gram28_run0 0 0 7 11 (43503879797593) false = box30378_7_gram28_left := by decide +kernel

private def box30378_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram28_run0 0 0 7 11 (43503879797593) true).map Grid.toRows)
private def box30378_7_gram28_right : Option (Grid 12) := box30378_7_gram28_rightRows.map Grid.ofRows
private theorem box30378_7_gram28_right_eq : splitChild? row30378Orientation.signs box30378_7_gram28_run0 0 0 7 11 (43503879797593) true = box30378_7_gram28_right := by decide +kernel

private def box30378_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram28_left.bind (run row30378Orientation.signs 1 0x75b8))).map Grid.toRows)
private def box30378_7_gram29_run0 : Option (Grid 12) := box30378_7_gram29_run0Rows.map Grid.ofRows
private theorem box30378_7_gram29_run0_eq : (box30378_7_gram28_left.bind (run row30378Orientation.signs 1 0x75b8)) = box30378_7_gram29_run0 := by decide +kernel

private theorem box30378_7_gram29_run : box30378_7_gram28_left.bind (run row30378Orientation.signs 1 0x75b8) = box30378_7_gram29_run0 :=
  box30378_7_gram29_run0_eq

private def box30378_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram29_run0 0 0 7 8 (185922303783873) false).map Grid.toRows)
private def box30378_7_gram29_left : Option (Grid 12) := box30378_7_gram29_leftRows.map Grid.ofRows
private theorem box30378_7_gram29_left_eq : splitChild? row30378Orientation.signs box30378_7_gram29_run0 0 0 7 8 (185922303783873) false = box30378_7_gram29_left := by decide +kernel

private def box30378_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram29_run0 0 0 7 8 (185922303783873) true).map Grid.toRows)
private def box30378_7_gram29_right : Option (Grid 12) := box30378_7_gram29_rightRows.map Grid.ofRows
private theorem box30378_7_gram29_right_eq : splitChild? row30378Orientation.signs box30378_7_gram29_run0 0 0 7 8 (185922303783873) true = box30378_7_gram29_right := by decide +kernel

private def box30378_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram29_left.bind (run row30378Orientation.signs 22 0x908698a7708680935093a083975375a8a5b798a7a597908675b853b875a8b3a896b786b7b3a7a597a3879783))).map Grid.toRows)
private def box30378_7_gram30_run0 : Option (Grid 12) := box30378_7_gram30_run0Rows.map Grid.ofRows
private theorem box30378_7_gram30_run0_eq : (box30378_7_gram29_left.bind (run row30378Orientation.signs 22 0x908698a7708680935093a083975375a8a5b798a7a597908675b853b875a8b3a896b786b7b3a7a597a3879783)) = box30378_7_gram30_run0 := by decide +kernel

private theorem box30378_7_gram30_run : box30378_7_gram29_left.bind (run row30378Orientation.signs 22 0x908698a7708680935093a083975375a8a5b798a7a597908675b853b875a8b3a896b786b7b3a7a597a3879783) = box30378_7_gram30_run0 :=
  box30378_7_gram30_run0_eq

private def box30378_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram30_run0 0 0 7 11 (32325240635186) false).map Grid.toRows)
private def box30378_7_gram30_left : Option (Grid 12) := box30378_7_gram30_leftRows.map Grid.ofRows
private theorem box30378_7_gram30_left_eq : splitChild? row30378Orientation.signs box30378_7_gram30_run0 0 0 7 11 (32325240635186) false = box30378_7_gram30_left := by decide +kernel

private def box30378_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram30_run0 0 0 7 11 (32325240635186) true).map Grid.toRows)
private def box30378_7_gram30_right : Option (Grid 12) := box30378_7_gram30_rightRows.map Grid.ofRows
private theorem box30378_7_gram30_right_eq : splitChild? row30378Orientation.signs box30378_7_gram30_run0 0 0 7 11 (32325240635186) true = box30378_7_gram30_right := by decide +kernel

private def box30378_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram30_left.bind (run row30378Orientation.signs 17 0x509371532153326095b790866082809398a7975363a775b8a6b796b786b795b763b7))).map Grid.toRows)
private def box30378_7_gram31_run0 : Option (Grid 12) := box30378_7_gram31_run0Rows.map Grid.ofRows
private theorem box30378_7_gram31_run0_eq : (box30378_7_gram30_left.bind (run row30378Orientation.signs 17 0x509371532153326095b790866082809398a7975363a775b8a6b796b786b795b763b7)) = box30378_7_gram31_run0 := by decide +kernel

private theorem box30378_7_gram31_run : box30378_7_gram30_left.bind (run row30378Orientation.signs 17 0x509371532153326095b790866082809398a7975363a775b8a6b796b786b795b763b7) = box30378_7_gram31_run0 :=
  box30378_7_gram31_run0_eq

private def box30378_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram31_run0 0 0 7 8 (175511770478821) false).map Grid.toRows)
private def box30378_7_gram31_left : Option (Grid 12) := box30378_7_gram31_leftRows.map Grid.ofRows
private theorem box30378_7_gram31_left_eq : splitChild? row30378Orientation.signs box30378_7_gram31_run0 0 0 7 8 (175511770478821) false = box30378_7_gram31_left := by decide +kernel

private def box30378_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram31_run0 0 0 7 8 (175511770478821) true).map Grid.toRows)
private def box30378_7_gram31_right : Option (Grid 12) := box30378_7_gram31_rightRows.map Grid.ofRows
private theorem box30378_7_gram31_right_eq : splitChild? row30378Orientation.signs box30378_7_gram31_run0 0 0 7 8 (175511770478821) true = box30378_7_gram31_right := by decide +kernel

private def box30378_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram31_left.bind (run row30378Orientation.signs 32 0xa0636082a0b1a1b063a0ba80a680638063a7b087b076b1758073a0b1705171b071ba7086b076b0a350936082a0b1a051a1b0a5b795b7a1b7b076b093809350939783a0637153a05153b875a8b3a8a6b7a5b795b7a1b798a7ba87b387a38771869783708361303120))).map Grid.toRows)
private def box30378_7_gram32_run0 : Option (Grid 12) := box30378_7_gram32_run0Rows.map Grid.ofRows
private theorem box30378_7_gram32_run0_eq : (box30378_7_gram31_left.bind (run row30378Orientation.signs 32 0xa0636082a0b1a1b063a0ba80a680638063a7b087b076b1758073a0b1705171b071ba7086b076b0a350936082a0b1a051a1b0a5b795b7a1b7b076b093809350939783a0637153a05153b875a8b3a8a6b7a5b795b7a1b798a7ba87b387a38771869783708361303120)) = box30378_7_gram32_run0 := by decide +kernel

private def box30378_7_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram32_run0.bind (run row30378Orientation.signs 20 0xa0636082a0b1a1b063a0ba80a680638063a7b087b076b1758073a0b1705171b071ba7086b076b0a3))).map Grid.toRows)
private def box30378_7_gram32_run32 : Option (Grid 12) := box30378_7_gram32_run32Rows.map Grid.ofRows
private theorem box30378_7_gram32_run32_eq : (box30378_7_gram32_run0.bind (run row30378Orientation.signs 20 0xa0636082a0b1a1b063a0ba80a680638063a7b087b076b1758073a0b1705171b071ba7086b076b0a3)) = box30378_7_gram32_run32 := by decide +kernel

private theorem box30378_7_gram32_run : box30378_7_gram31_left.bind (run row30378Orientation.signs 52 0xa0636082a0b1a1b063a0ba80a680638063a7b087b076b1758073a0b1705171b071ba7086b076b0a350936082a0b1a051a1b0a5b795b7a1b7b076b093809350939783a0637153a05153b875a8b3a8a6b7a5b795b7a1b798a7ba87b387a38771869783708361303120) = box30378_7_gram32_run32 :=
  run_from_eq row30378Orientation.signs 32 20 0xa0636082a0b1a1b063a0ba80a680638063a7b087b076b1758073a0b1705171b071ba7086b076b0a350936082a0b1a051a1b0a5b795b7a1b7b076b093809350939783a0637153a05153b875a8b3a8a6b7a5b795b7a1b798a7ba87b387a38771869783708361303120 box30378_7_gram32_run0_eq (box30378_7_gram32_run32_eq)

def box30378_7_gram32 : Tree 12 := .close 52 0xa0636082a0b1a1b063a0ba80a680638063a7b087b076b1758073a0b1705171b071ba7086b076b0a350936082a0b1a051a1b0a5b795b7a1b7b076b093809350939783a0637153a05153b875a8b3a8a6b7a5b795b7a1b798a7ba87b387a38771869783708361303120
private theorem box30378_7_gram32_checked : box30378_7_gram32.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box30378_7_gram32_run (by decide +kernel)

private def box30378_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram31_right.bind (run row30378Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30378_7_gram33_run0 : Option (Grid 12) := box30378_7_gram33_run0Rows.map Grid.ofRows
private theorem box30378_7_gram33_run0_eq : (box30378_7_gram31_right.bind (run row30378Orientation.signs 1 0x8076)) = box30378_7_gram33_run0 := by decide +kernel

private theorem box30378_7_gram33_run : box30378_7_gram31_right.bind (run row30378Orientation.signs 1 0x8076) = box30378_7_gram33_run0 :=
  box30378_7_gram33_run0_eq

def box30378_7_gram33 : Tree 12 := .close 1 0x8076
private theorem box30378_7_gram33_checked : box30378_7_gram33.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram31_right = true :=
  Tree.checkToFrom_close_eq box30378_7_gram33_run (by decide +kernel)

def box30378_7_gram31 : Tree 12 := .split 17 0x509371532153326095b790866082809398a7975363a775b8a6b796b786b795b763b7 7 8 (175511770478821) box30378_7_gram32 box30378_7_gram33
private theorem box30378_7_gram31_checked : box30378_7_gram31.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram30_left = true :=
  Tree.checkToFrom_split_eq box30378_7_gram31_run box30378_7_gram31_left_eq box30378_7_gram31_right_eq box30378_7_gram32_checked box30378_7_gram33_checked

private def box30378_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram30_right.bind (run row30378Orientation.signs 29 0xba10b0a9a9b898b7a1b790a6a096a086b07671a4a094a1847084b09397836082405174ba84a974a9a9b871b8549898b7a6b796b786b7b497ba87))).map Grid.toRows)
private def box30378_7_gram34_run0 : Option (Grid 12) := box30378_7_gram34_run0Rows.map Grid.ofRows
private theorem box30378_7_gram34_run0_eq : (box30378_7_gram30_right.bind (run row30378Orientation.signs 29 0xba10b0a9a9b898b7a1b790a6a096a086b07671a4a094a1847084b09397836082405174ba84a974a9a9b871b8549898b7a6b796b786b7b497ba87)) = box30378_7_gram34_run0 := by decide +kernel

private theorem box30378_7_gram34_run : box30378_7_gram30_right.bind (run row30378Orientation.signs 29 0xba10b0a9a9b898b7a1b790a6a096a086b07671a4a094a1847084b09397836082405174ba84a974a9a9b871b8549898b7a6b796b786b7b497ba87) = box30378_7_gram34_run0 :=
  box30378_7_gram34_run0_eq

def box30378_7_gram34 : Tree 12 := .close 29 0xba10b0a9a9b898b7a1b790a6a096a086b07671a4a094a1847084b09397836082405174ba84a974a9a9b871b8549898b7a6b796b786b7b497ba87
private theorem box30378_7_gram34_checked : box30378_7_gram34.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box30378_7_gram34_run (by decide +kernel)

def box30378_7_gram30 : Tree 12 := .split 22 0x908698a7708680935093a083975375a8a5b798a7a597908675b853b875a8b3a896b786b7b3a7a597a3879783 7 11 (32325240635186) box30378_7_gram31 box30378_7_gram34
private theorem box30378_7_gram30_checked : box30378_7_gram30.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box30378_7_gram30_run box30378_7_gram30_left_eq box30378_7_gram30_right_eq box30378_7_gram31_checked box30378_7_gram34_checked

private def box30378_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram29_right.bind (run row30378Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30378_7_gram35_run0 : Option (Grid 12) := box30378_7_gram35_run0Rows.map Grid.ofRows
private theorem box30378_7_gram35_run0_eq : (box30378_7_gram29_right.bind (run row30378Orientation.signs 1 0x8076)) = box30378_7_gram35_run0 := by decide +kernel

private theorem box30378_7_gram35_run : box30378_7_gram29_right.bind (run row30378Orientation.signs 1 0x8076) = box30378_7_gram35_run0 :=
  box30378_7_gram35_run0_eq

def box30378_7_gram35 : Tree 12 := .close 1 0x8076
private theorem box30378_7_gram35_checked : box30378_7_gram35.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram29_right = true :=
  Tree.checkToFrom_close_eq box30378_7_gram35_run (by decide +kernel)

def box30378_7_gram29 : Tree 12 := .split 1 0x75b8 7 8 (185922303783873) box30378_7_gram30 box30378_7_gram35
private theorem box30378_7_gram29_checked : box30378_7_gram29.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram28_left = true :=
  Tree.checkToFrom_split_eq box30378_7_gram29_run box30378_7_gram29_left_eq box30378_7_gram29_right_eq box30378_7_gram30_checked box30378_7_gram35_checked

private def box30378_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram28_right.bind (run row30378Orientation.signs 1 0xb087))).map Grid.toRows)
private def box30378_7_gram36_run0 : Option (Grid 12) := box30378_7_gram36_run0Rows.map Grid.ofRows
private theorem box30378_7_gram36_run0_eq : (box30378_7_gram28_right.bind (run row30378Orientation.signs 1 0xb087)) = box30378_7_gram36_run0 := by decide +kernel

private theorem box30378_7_gram36_run : box30378_7_gram28_right.bind (run row30378Orientation.signs 1 0xb087) = box30378_7_gram36_run0 :=
  box30378_7_gram36_run0_eq

def box30378_7_gram36 : Tree 12 := .close 1 0xb087
private theorem box30378_7_gram36_checked : box30378_7_gram36.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box30378_7_gram36_run (by decide +kernel)

def box30378_7_gram28 : Tree 12 := .split 1 0x98b7 7 11 (43503879797593) box30378_7_gram29 box30378_7_gram36
theorem box30378_7_gram28_checked : box30378_7_gram28.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box30378_7_gram28_run box30378_7_gram28_left_eq box30378_7_gram28_right_eq box30378_7_gram29_checked box30378_7_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
