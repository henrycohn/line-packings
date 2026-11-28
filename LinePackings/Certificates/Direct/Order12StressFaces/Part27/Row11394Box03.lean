module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11394 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11394_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11394Pattern row11394Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box11394_3_start : Option (Grid 12) := box11394_3_startRows.map Grid.ofRows
private theorem box11394_3_start_eq : (some (angleStart row11394Pattern row11394Cuts (204896190859312, 205265626766245))) = box11394_3_start := by decide +kernel

private def box11394_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_start.bind (run row11394Orientation.signs 21 0xb4a951a7a172b5802130a4b9b4a9b08440313270a4b9b4a94381a4b9b4a9a2b6b276a1738143b0724381))).map Grid.toRows)
private def box11394_3_gram0_run0 : Option (Grid 12) := box11394_3_gram0_run0Rows.map Grid.ofRows
private theorem box11394_3_gram0_run0_eq : (box11394_3_start.bind (run row11394Orientation.signs 21 0xb4a951a7a172b5802130a4b9b4a9b08440313270a4b9b4a94381a4b9b4a9a2b6b276a1738143b0724381)) = box11394_3_gram0_run0 := by decide +kernel

private theorem box11394_3_gram0_run : box11394_3_start.bind (run row11394Orientation.signs 21 0xb4a951a7a172b5802130a4b9b4a9b08440313270a4b9b4a94381a4b9b4a9a2b6b276a1738143b0724381) = box11394_3_gram0_run0 :=
  box11394_3_gram0_run0_eq

private def box11394_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram0_run0 0 0 5 11 (-98102528368348) false).map Grid.toRows)
private def box11394_3_gram0_left : Option (Grid 12) := box11394_3_gram0_leftRows.map Grid.ofRows
private theorem box11394_3_gram0_left_eq : splitChild? row11394Orientation.signs box11394_3_gram0_run0 0 0 5 11 (-98102528368348) false = box11394_3_gram0_left := by decide +kernel

private def box11394_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram0_run0 0 0 5 11 (-98102528368348) true).map Grid.toRows)
private def box11394_3_gram0_right : Option (Grid 12) := box11394_3_gram0_rightRows.map Grid.ofRows
private theorem box11394_3_gram0_right_eq : splitChild? row11394Orientation.signs box11394_3_gram0_run0 0 0 5 11 (-98102528368348) true = box11394_3_gram0_right := by decide +kernel

private def box11394_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram0_left.bind (run row11394Orientation.signs 3 0xa5b874b5b154))).map Grid.toRows)
private def box11394_3_gram1_run0 : Option (Grid 12) := box11394_3_gram1_run0Rows.map Grid.ofRows
private theorem box11394_3_gram1_run0_eq : (box11394_3_gram0_left.bind (run row11394Orientation.signs 3 0xa5b874b5b154)) = box11394_3_gram1_run0 := by decide +kernel

private theorem box11394_3_gram1_run : box11394_3_gram0_left.bind (run row11394Orientation.signs 3 0xa5b874b5b154) = box11394_3_gram1_run0 :=
  box11394_3_gram1_run0_eq

private def box11394_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram1_run0 0 0 5 10 (83417757336857) false).map Grid.toRows)
private def box11394_3_gram1_left : Option (Grid 12) := box11394_3_gram1_leftRows.map Grid.ofRows
private theorem box11394_3_gram1_left_eq : splitChild? row11394Orientation.signs box11394_3_gram1_run0 0 0 5 10 (83417757336857) false = box11394_3_gram1_left := by decide +kernel

private def box11394_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram1_run0 0 0 5 10 (83417757336857) true).map Grid.toRows)
private def box11394_3_gram1_right : Option (Grid 12) := box11394_3_gram1_rightRows.map Grid.ofRows
private theorem box11394_3_gram1_right_eq : splitChild? row11394Orientation.signs box11394_3_gram1_run0 0 0 5 10 (83417757336857) true = box11394_3_gram1_right := by decide +kernel

private theorem box11394_3_gram2_run : box11394_3_gram1_left.bind (run row11394Orientation.signs 0 0x0) = box11394_3_gram1_left :=
  run_from_zero row11394Orientation.signs 0 box11394_3_gram1_left

private def box11394_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram1_left 0 0 5 11 (-138739659974201) false).map Grid.toRows)
private def box11394_3_gram2_left : Option (Grid 12) := box11394_3_gram2_leftRows.map Grid.ofRows
private theorem box11394_3_gram2_left_eq : splitChild? row11394Orientation.signs box11394_3_gram1_left 0 0 5 11 (-138739659974201) false = box11394_3_gram2_left := by decide +kernel

private def box11394_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram1_left 0 0 5 11 (-138739659974201) true).map Grid.toRows)
private def box11394_3_gram2_right : Option (Grid 12) := box11394_3_gram2_rightRows.map Grid.ofRows
private theorem box11394_3_gram2_right_eq : splitChild? row11394Orientation.signs box11394_3_gram1_left 0 0 5 11 (-138739659974201) true = box11394_3_gram2_right := by decide +kernel

private def box11394_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram2_left.bind (run row11394Orientation.signs 7 0x74a2a4b9a2b6b2a674b5a2b5b485))).map Grid.toRows)
private def box11394_3_gram3_run0 : Option (Grid 12) := box11394_3_gram3_run0Rows.map Grid.ofRows
private theorem box11394_3_gram3_run0_eq : (box11394_3_gram2_left.bind (run row11394Orientation.signs 7 0x74a2a4b9a2b6b2a674b5a2b5b485)) = box11394_3_gram3_run0 := by decide +kernel

private theorem box11394_3_gram3_run : box11394_3_gram2_left.bind (run row11394Orientation.signs 7 0x74a2a4b9a2b6b2a674b5a2b5b485) = box11394_3_gram3_run0 :=
  box11394_3_gram3_run0_eq

def box11394_3_gram3 : Tree 12 := .close 7 0x74a2a4b9a2b6b2a674b5a2b5b485
private theorem box11394_3_gram3_checked : box11394_3_gram3.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box11394_3_gram3_run (by decide +kernel)

private def box11394_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram2_right.bind (run row11394Orientation.signs 5 0x21303270708474b582b5))).map Grid.toRows)
private def box11394_3_gram4_run0 : Option (Grid 12) := box11394_3_gram4_run0Rows.map Grid.ofRows
private theorem box11394_3_gram4_run0_eq : (box11394_3_gram2_right.bind (run row11394Orientation.signs 5 0x21303270708474b582b5)) = box11394_3_gram4_run0 := by decide +kernel

private theorem box11394_3_gram4_run : box11394_3_gram2_right.bind (run row11394Orientation.signs 5 0x21303270708474b582b5) = box11394_3_gram4_run0 :=
  box11394_3_gram4_run0_eq

private def box11394_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram4_run0 0 0 5 10 (50123011246749) false).map Grid.toRows)
private def box11394_3_gram4_left : Option (Grid 12) := box11394_3_gram4_leftRows.map Grid.ofRows
private theorem box11394_3_gram4_left_eq : splitChild? row11394Orientation.signs box11394_3_gram4_run0 0 0 5 10 (50123011246749) false = box11394_3_gram4_left := by decide +kernel

private def box11394_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram4_run0 0 0 5 10 (50123011246749) true).map Grid.toRows)
private def box11394_3_gram4_right : Option (Grid 12) := box11394_3_gram4_rightRows.map Grid.ofRows
private theorem box11394_3_gram4_right_eq : splitChild? row11394Orientation.signs box11394_3_gram4_run0 0 0 5 10 (50123011246749) true = box11394_3_gram4_right := by decide +kernel

private theorem box11394_3_gram5_run : box11394_3_gram4_left.bind (run row11394Orientation.signs 0 0x0) = box11394_3_gram4_left :=
  run_from_zero row11394Orientation.signs 0 box11394_3_gram4_left

private def box11394_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram4_left 0 0 5 11 (-118421094171275) false).map Grid.toRows)
private def box11394_3_gram5_left : Option (Grid 12) := box11394_3_gram5_leftRows.map Grid.ofRows
private theorem box11394_3_gram5_left_eq : splitChild? row11394Orientation.signs box11394_3_gram4_left 0 0 5 11 (-118421094171275) false = box11394_3_gram5_left := by decide +kernel

private def box11394_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram4_left 0 0 5 11 (-118421094171275) true).map Grid.toRows)
private def box11394_3_gram5_right : Option (Grid 12) := box11394_3_gram5_rightRows.map Grid.ofRows
private theorem box11394_3_gram5_right_eq : splitChild? row11394Orientation.signs box11394_3_gram4_left 0 0 5 11 (-118421094171275) true = box11394_3_gram5_right := by decide +kernel

private def box11394_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram5_left.bind (run row11394Orientation.signs 16 0x92baa2b9b2a9a2b692b6b2a6a2549254427195baa4b942a7a2b674b5b485b285))).map Grid.toRows)
private def box11394_3_gram6_run0 : Option (Grid 12) := box11394_3_gram6_run0Rows.map Grid.ofRows
private theorem box11394_3_gram6_run0_eq : (box11394_3_gram5_left.bind (run row11394Orientation.signs 16 0x92baa2b9b2a9a2b692b6b2a6a2549254427195baa4b942a7a2b674b5b485b285)) = box11394_3_gram6_run0 := by decide +kernel

private theorem box11394_3_gram6_run : box11394_3_gram5_left.bind (run row11394Orientation.signs 16 0x92baa2b9b2a9a2b692b6b2a6a2549254427195baa4b942a7a2b674b5b485b285) = box11394_3_gram6_run0 :=
  box11394_3_gram6_run0_eq

def box11394_3_gram6 : Tree 12 := .close 16 0x92baa2b9b2a9a2b692b6b2a6a2549254427195baa4b942a7a2b674b5b485b285
private theorem box11394_3_gram6_checked : box11394_3_gram6.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box11394_3_gram6_run (by decide +kernel)

private theorem box11394_3_gram7_run : box11394_3_gram5_right.bind (run row11394Orientation.signs 0 0x0) = box11394_3_gram5_right :=
  run_from_zero row11394Orientation.signs 0 box11394_3_gram5_right

private def box11394_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram5_right 0 0 5 10 (33475638201695) false).map Grid.toRows)
private def box11394_3_gram7_left : Option (Grid 12) := box11394_3_gram7_leftRows.map Grid.ofRows
private theorem box11394_3_gram7_left_eq : splitChild? row11394Orientation.signs box11394_3_gram5_right 0 0 5 10 (33475638201695) false = box11394_3_gram7_left := by decide +kernel

private def box11394_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram5_right 0 0 5 10 (33475638201695) true).map Grid.toRows)
private def box11394_3_gram7_right : Option (Grid 12) := box11394_3_gram7_rightRows.map Grid.ofRows
private theorem box11394_3_gram7_right_eq : splitChild? row11394Orientation.signs box11394_3_gram5_right 0 0 5 10 (33475638201695) true = box11394_3_gram7_right := by decide +kernel

private def box11394_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram7_left.bind (run row11394Orientation.signs 10 0x9654645295ba65ba64baa4b964b9b4a942a7a485))).map Grid.toRows)
private def box11394_3_gram8_run0 : Option (Grid 12) := box11394_3_gram8_run0Rows.map Grid.ofRows
private theorem box11394_3_gram8_run0_eq : (box11394_3_gram7_left.bind (run row11394Orientation.signs 10 0x9654645295ba65ba64baa4b964b9b4a942a7a485)) = box11394_3_gram8_run0 := by decide +kernel

private theorem box11394_3_gram8_run : box11394_3_gram7_left.bind (run row11394Orientation.signs 10 0x9654645295ba65ba64baa4b964b9b4a942a7a485) = box11394_3_gram8_run0 :=
  box11394_3_gram8_run0_eq

def box11394_3_gram8 : Tree 12 := .close 10 0x9654645295ba65ba64baa4b964b9b4a942a7a485
private theorem box11394_3_gram8_checked : box11394_3_gram8.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box11394_3_gram8_run (by decide +kernel)

private def box11394_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram7_right.bind (run row11394Orientation.signs 19 0x74b6b496b476b475647574657694645242a797b574b576a5b4956475a26595ba65baa7b574a5))).map Grid.toRows)
private def box11394_3_gram9_run0 : Option (Grid 12) := box11394_3_gram9_run0Rows.map Grid.ofRows
private theorem box11394_3_gram9_run0_eq : (box11394_3_gram7_right.bind (run row11394Orientation.signs 19 0x74b6b496b476b475647574657694645242a797b574b576a5b4956475a26595ba65baa7b574a5)) = box11394_3_gram9_run0 := by decide +kernel

private theorem box11394_3_gram9_run : box11394_3_gram7_right.bind (run row11394Orientation.signs 19 0x74b6b496b476b475647574657694645242a797b574b576a5b4956475a26595ba65baa7b574a5) = box11394_3_gram9_run0 :=
  box11394_3_gram9_run0_eq

def box11394_3_gram9 : Tree 12 := .close 19 0x74b6b496b476b475647574657694645242a797b574b576a5b4956475a26595ba65baa7b574a5
private theorem box11394_3_gram9_checked : box11394_3_gram9.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box11394_3_gram9_run (by decide +kernel)

def box11394_3_gram7 : Tree 12 := .split 0 0x0 5 10 (33475638201695) box11394_3_gram8 box11394_3_gram9
private theorem box11394_3_gram7_checked : box11394_3_gram7.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box11394_3_gram7_run box11394_3_gram7_left_eq box11394_3_gram7_right_eq box11394_3_gram8_checked box11394_3_gram9_checked

def box11394_3_gram5 : Tree 12 := .split 0 0x0 5 11 (-118421094171275) box11394_3_gram6 box11394_3_gram7
private theorem box11394_3_gram5_checked : box11394_3_gram5.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box11394_3_gram5_run box11394_3_gram5_left_eq box11394_3_gram5_right_eq box11394_3_gram6_checked box11394_3_gram7_checked

private def box11394_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram4_right.bind (run row11394Orientation.signs 32 0x4320321042baa4b9b4a921b8a2b6b2a682a5b475a274b154814381b2a472743282b1324140312130432042103210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143a1724031213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143b172a17240314320a4b9b4a942a751a7a2b6b2a674b5a2b5b4a574a5b1a5a475))).map Grid.toRows)
private def box11394_3_gram10_run0 : Option (Grid 12) := box11394_3_gram10_run0Rows.map Grid.ofRows
private theorem box11394_3_gram10_run0_eq : (box11394_3_gram4_right.bind (run row11394Orientation.signs 32 0x4320321042baa4b9b4a921b8a2b6b2a682a5b475a274b154814381b2a472743282b1324140312130432042103210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143a1724031213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143b172a17240314320a4b9b4a942a751a7a2b6b2a674b5a2b5b4a574a5b1a5a475)) = box11394_3_gram10_run0 := by decide +kernel

private def box11394_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram10_run0.bind (run row11394Orientation.signs 32 0x4320321042baa4b9b4a921b8a2b6b2a682a5b475a274b154814381b2a472743282b1324140312130432042103210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143))).map Grid.toRows)
private def box11394_3_gram10_run32 : Option (Grid 12) := box11394_3_gram10_run32Rows.map Grid.ofRows
private theorem box11394_3_gram10_run32_eq : (box11394_3_gram10_run0.bind (run row11394Orientation.signs 32 0x4320321042baa4b9b4a921b8a2b6b2a682a5b475a274b154814381b2a472743282b1324140312130432042103210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143)) = box11394_3_gram10_run32 := by decide +kernel

private def box11394_3_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram10_run32.bind (run row11394Orientation.signs 2 0x43203210))).map Grid.toRows)
private def box11394_3_gram10_run64 : Option (Grid 12) := box11394_3_gram10_run64Rows.map Grid.ofRows
private theorem box11394_3_gram10_run64_eq : (box11394_3_gram10_run32.bind (run row11394Orientation.signs 2 0x43203210)) = box11394_3_gram10_run64 := by decide +kernel

private theorem box11394_3_gram10_run : box11394_3_gram4_right.bind (run row11394Orientation.signs 66 0x4320321042baa4b9b4a921b8a2b6b2a682a5b475a274b154814381b2a472743282b1324140312130432042103210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143a1724031213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143b172a17240314320a4b9b4a942a751a7a2b6b2a674b5a2b5b4a574a5b1a5a475) = box11394_3_gram10_run64 :=
  run_from_eq row11394Orientation.signs 32 34 0x4320321042baa4b9b4a921b8a2b6b2a682a5b475a274b154814381b2a472743282b1324140312130432042103210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143a1724031213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143b172a17240314320a4b9b4a942a751a7a2b6b2a674b5a2b5b4a574a5b1a5a475 box11394_3_gram10_run0_eq (run_from_eq row11394Orientation.signs 32 2 0x4320321042baa4b9b4a921b8a2b6b2a682a5b475a274b154814381b2a472743282b1324140312130432042103210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143 box11394_3_gram10_run32_eq (box11394_3_gram10_run64_eq))

def box11394_3_gram10 : Tree 12 := .close 66 0x4320321042baa4b9b4a921b8a2b6b2a682a5b475a274b154814381b2a472743282b1324140312130432042103210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143a1724031213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143b172a17240314320a4b9b4a942a751a7a2b6b2a674b5a2b5b4a574a5b1a5a475
private theorem box11394_3_gram10_checked : box11394_3_gram10.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box11394_3_gram10_run (by decide +kernel)

def box11394_3_gram4 : Tree 12 := .split 5 0x21303270708474b582b5 5 10 (50123011246749) box11394_3_gram5 box11394_3_gram10
private theorem box11394_3_gram4_checked : box11394_3_gram4.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box11394_3_gram4_run box11394_3_gram4_left_eq box11394_3_gram4_right_eq box11394_3_gram5_checked box11394_3_gram10_checked

def box11394_3_gram2 : Tree 12 := .split 0 0x0 5 11 (-138739659974201) box11394_3_gram3 box11394_3_gram4
private theorem box11394_3_gram2_checked : box11394_3_gram2.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box11394_3_gram2_run box11394_3_gram2_left_eq box11394_3_gram2_right_eq box11394_3_gram3_checked box11394_3_gram4_checked

private def box11394_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram1_right.bind (run row11394Orientation.signs 19 0xa48343a2a372a342324121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a475))).map Grid.toRows)
private def box11394_3_gram11_run0 : Option (Grid 12) := box11394_3_gram11_run0Rows.map Grid.ofRows
private theorem box11394_3_gram11_run0_eq : (box11394_3_gram1_right.bind (run row11394Orientation.signs 19 0xa48343a2a372a342324121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a475)) = box11394_3_gram11_run0 := by decide +kernel

private theorem box11394_3_gram11_run : box11394_3_gram1_right.bind (run row11394Orientation.signs 19 0xa48343a2a372a342324121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a475) = box11394_3_gram11_run0 :=
  box11394_3_gram11_run0_eq

def box11394_3_gram11 : Tree 12 := .close 19 0xa48343a2a372a342324121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a475
private theorem box11394_3_gram11_checked : box11394_3_gram11.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box11394_3_gram11_run (by decide +kernel)

def box11394_3_gram1 : Tree 12 := .split 3 0xa5b874b5b154 5 10 (83417757336857) box11394_3_gram2 box11394_3_gram11
private theorem box11394_3_gram1_checked : box11394_3_gram1.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box11394_3_gram1_run box11394_3_gram1_left_eq box11394_3_gram1_right_eq box11394_3_gram2_checked box11394_3_gram11_checked

private theorem box11394_3_gram12_run : box11394_3_gram0_right.bind (run row11394Orientation.signs 0 0x0) = box11394_3_gram0_right :=
  run_from_zero row11394Orientation.signs 0 box11394_3_gram0_right

private def box11394_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram0_right 0 0 5 10 (97996273800848) false).map Grid.toRows)
private def box11394_3_gram12_left : Option (Grid 12) := box11394_3_gram12_leftRows.map Grid.ofRows
private theorem box11394_3_gram12_left_eq : splitChild? row11394Orientation.signs box11394_3_gram0_right 0 0 5 10 (97996273800848) false = box11394_3_gram12_left := by decide +kernel

private def box11394_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram0_right 0 0 5 10 (97996273800848) true).map Grid.toRows)
private def box11394_3_gram12_right : Option (Grid 12) := box11394_3_gram12_rightRows.map Grid.ofRows
private theorem box11394_3_gram12_right_eq : splitChild? row11394Orientation.signs box11394_3_gram0_right 0 0 5 10 (97996273800848) true = box11394_3_gram12_right := by decide +kernel

private theorem box11394_3_gram13_run : box11394_3_gram12_left.bind (run row11394Orientation.signs 0 0x0) = box11394_3_gram12_left :=
  run_from_zero row11394Orientation.signs 0 box11394_3_gram12_left

private def box11394_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram12_left 0 0 5 11 (-57465396762495) false).map Grid.toRows)
private def box11394_3_gram13_left : Option (Grid 12) := box11394_3_gram13_leftRows.map Grid.ofRows
private theorem box11394_3_gram13_left_eq : splitChild? row11394Orientation.signs box11394_3_gram12_left 0 0 5 11 (-57465396762495) false = box11394_3_gram13_left := by decide +kernel

private def box11394_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram12_left 0 0 5 11 (-57465396762495) true).map Grid.toRows)
private def box11394_3_gram13_right : Option (Grid 12) := box11394_3_gram13_rightRows.map Grid.ofRows
private theorem box11394_3_gram13_right_eq : splitChild? row11394Orientation.signs box11394_3_gram12_left 0 0 5 11 (-57465396762495) true = box11394_3_gram13_right := by decide +kernel

private theorem box11394_3_gram14_run : box11394_3_gram13_left.bind (run row11394Orientation.signs 0 0x0) = box11394_3_gram13_left :=
  run_from_zero row11394Orientation.signs 0 box11394_3_gram13_left

private def box11394_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram13_left 0 0 5 10 (57412269478745) false).map Grid.toRows)
private def box11394_3_gram14_left : Option (Grid 12) := box11394_3_gram14_leftRows.map Grid.ofRows
private theorem box11394_3_gram14_left_eq : splitChild? row11394Orientation.signs box11394_3_gram13_left 0 0 5 10 (57412269478745) false = box11394_3_gram14_left := by decide +kernel

private def box11394_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram13_left 0 0 5 10 (57412269478745) true).map Grid.toRows)
private def box11394_3_gram14_right : Option (Grid 12) := box11394_3_gram14_rightRows.map Grid.ofRows
private theorem box11394_3_gram14_right_eq : splitChild? row11394Orientation.signs box11394_3_gram13_left 0 0 5 10 (57412269478745) true = box11394_3_gram14_right := by decide +kernel

private theorem box11394_3_gram15_run : box11394_3_gram14_left.bind (run row11394Orientation.signs 0 0x0) = box11394_3_gram14_left :=
  run_from_zero row11394Orientation.signs 0 box11394_3_gram14_left

private def box11394_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram14_left 0 0 5 11 (-77783962565422) false).map Grid.toRows)
private def box11394_3_gram15_left : Option (Grid 12) := box11394_3_gram15_leftRows.map Grid.ofRows
private theorem box11394_3_gram15_left_eq : splitChild? row11394Orientation.signs box11394_3_gram14_left 0 0 5 11 (-77783962565422) false = box11394_3_gram15_left := by decide +kernel

private def box11394_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram14_left 0 0 5 11 (-77783962565422) true).map Grid.toRows)
private def box11394_3_gram15_right : Option (Grid 12) := box11394_3_gram15_rightRows.map Grid.ofRows
private theorem box11394_3_gram15_right_eq : splitChild? row11394Orientation.signs box11394_3_gram14_left 0 0 5 11 (-77783962565422) true = box11394_3_gram15_right := by decide +kernel

private def box11394_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram15_left.bind (run row11394Orientation.signs 1 0x74b5))).map Grid.toRows)
private def box11394_3_gram16_run0 : Option (Grid 12) := box11394_3_gram16_run0Rows.map Grid.ofRows
private theorem box11394_3_gram16_run0_eq : (box11394_3_gram15_left.bind (run row11394Orientation.signs 1 0x74b5)) = box11394_3_gram16_run0 := by decide +kernel

private theorem box11394_3_gram16_run : box11394_3_gram15_left.bind (run row11394Orientation.signs 1 0x74b5) = box11394_3_gram16_run0 :=
  box11394_3_gram16_run0_eq

private def box11394_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram16_run0 0 0 5 10 (37120267317693) false).map Grid.toRows)
private def box11394_3_gram16_left : Option (Grid 12) := box11394_3_gram16_leftRows.map Grid.ofRows
private theorem box11394_3_gram16_left_eq : splitChild? row11394Orientation.signs box11394_3_gram16_run0 0 0 5 10 (37120267317693) false = box11394_3_gram16_left := by decide +kernel

private def box11394_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram16_run0 0 0 5 10 (37120267317693) true).map Grid.toRows)
private def box11394_3_gram16_right : Option (Grid 12) := box11394_3_gram16_rightRows.map Grid.ofRows
private theorem box11394_3_gram16_right_eq : splitChild? row11394Orientation.signs box11394_3_gram16_run0 0 0 5 10 (37120267317693) true = box11394_3_gram16_right := by decide +kernel

private def box11394_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram16_left.bind (run row11394Orientation.signs 15 0xb065659495849864645295ba65ba64baa4b964b9b4a942a7a7b586a5a485))).map Grid.toRows)
private def box11394_3_gram17_run0 : Option (Grid 12) := box11394_3_gram17_run0Rows.map Grid.ofRows
private theorem box11394_3_gram17_run0_eq : (box11394_3_gram16_left.bind (run row11394Orientation.signs 15 0xb065659495849864645295ba65ba64baa4b964b9b4a942a7a7b586a5a485)) = box11394_3_gram17_run0 := by decide +kernel

private theorem box11394_3_gram17_run : box11394_3_gram16_left.bind (run row11394Orientation.signs 15 0xb065659495849864645295ba65ba64baa4b964b9b4a942a7a7b586a5a485) = box11394_3_gram17_run0 :=
  box11394_3_gram17_run0_eq

def box11394_3_gram17 : Tree 12 := .close 15 0xb065659495849864645295ba65ba64baa4b964b9b4a942a7a7b586a5a485
private theorem box11394_3_gram17_checked : box11394_3_gram17.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box11394_3_gram17_run (by decide +kernel)

private def box11394_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram16_right.bind (run row11394Orientation.signs 23 0x749664757465769497647692645292ba42a797b574b576a5b2a592a572a5b4956475a265925495ba65ba42a7a7b5))).map Grid.toRows)
private def box11394_3_gram18_run0 : Option (Grid 12) := box11394_3_gram18_run0Rows.map Grid.ofRows
private theorem box11394_3_gram18_run0_eq : (box11394_3_gram16_right.bind (run row11394Orientation.signs 23 0x749664757465769497647692645292ba42a797b574b576a5b2a592a572a5b4956475a265925495ba65ba42a7a7b5)) = box11394_3_gram18_run0 := by decide +kernel

private theorem box11394_3_gram18_run : box11394_3_gram16_right.bind (run row11394Orientation.signs 23 0x749664757465769497647692645292ba42a797b574b576a5b2a592a572a5b4956475a265925495ba65ba42a7a7b5) = box11394_3_gram18_run0 :=
  box11394_3_gram18_run0_eq

def box11394_3_gram18 : Tree 12 := .close 23 0x749664757465769497647692645292ba42a797b574b576a5b2a592a572a5b4956475a265925495ba65ba42a7a7b5
private theorem box11394_3_gram18_checked : box11394_3_gram18.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box11394_3_gram18_run (by decide +kernel)

def box11394_3_gram16 : Tree 12 := .split 1 0x74b5 5 10 (37120267317693) box11394_3_gram17 box11394_3_gram18
private theorem box11394_3_gram16_checked : box11394_3_gram16.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box11394_3_gram16_run box11394_3_gram16_left_eq box11394_3_gram16_right_eq box11394_3_gram17_checked box11394_3_gram18_checked

private def box11394_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram15_right.bind (run row11394Orientation.signs 2 0x95ba65ba))).map Grid.toRows)
private def box11394_3_gram19_run0 : Option (Grid 12) := box11394_3_gram19_run0Rows.map Grid.ofRows
private theorem box11394_3_gram19_run0_eq : (box11394_3_gram15_right.bind (run row11394Orientation.signs 2 0x95ba65ba)) = box11394_3_gram19_run0 := by decide +kernel

private theorem box11394_3_gram19_run : box11394_3_gram15_right.bind (run row11394Orientation.signs 2 0x95ba65ba) = box11394_3_gram19_run0 :=
  box11394_3_gram19_run0_eq

private def box11394_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram19_run0 0 0 5 10 (37120267317693) false).map Grid.toRows)
private def box11394_3_gram19_left : Option (Grid 12) := box11394_3_gram19_leftRows.map Grid.ofRows
private theorem box11394_3_gram19_left_eq : splitChild? row11394Orientation.signs box11394_3_gram19_run0 0 0 5 10 (37120267317693) false = box11394_3_gram19_left := by decide +kernel

private def box11394_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram19_run0 0 0 5 10 (37120267317693) true).map Grid.toRows)
private def box11394_3_gram19_right : Option (Grid 12) := box11394_3_gram19_rightRows.map Grid.ofRows
private theorem box11394_3_gram19_right_eq : splitChild? row11394Orientation.signs box11394_3_gram19_run0 0 0 5 10 (37120267317693) true = box11394_3_gram19_right := by decide +kernel

private def box11394_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram19_left.bind (run row11394Orientation.signs 13 0x9864645298ba65ba64baa4b964b942b8b49898a6b8a598a586a5))).map Grid.toRows)
private def box11394_3_gram20_run0 : Option (Grid 12) := box11394_3_gram20_run0Rows.map Grid.ofRows
private theorem box11394_3_gram20_run0_eq : (box11394_3_gram19_left.bind (run row11394Orientation.signs 13 0x9864645298ba65ba64baa4b964b942b8b49898a6b8a598a586a5)) = box11394_3_gram20_run0 := by decide +kernel

private theorem box11394_3_gram20_run : box11394_3_gram19_left.bind (run row11394Orientation.signs 13 0x9864645298ba65ba64baa4b964b942b8b49898a6b8a598a586a5) = box11394_3_gram20_run0 :=
  box11394_3_gram20_run0_eq

def box11394_3_gram20 : Tree 12 := .close 13 0x9864645298ba65ba64baa4b964b942b8b49898a6b8a598a586a5
private theorem box11394_3_gram20_checked : box11394_3_gram20.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box11394_3_gram20_run (by decide +kernel)

private def box11394_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram19_right.bind (run row11394Orientation.signs 24 0x9085986495649054506264524031432064baa4b9609842a798a6a4b574b564b598a586a5b4959085a265905495ba65ba))).map Grid.toRows)
private def box11394_3_gram21_run0 : Option (Grid 12) := box11394_3_gram21_run0Rows.map Grid.ofRows
private theorem box11394_3_gram21_run0_eq : (box11394_3_gram19_right.bind (run row11394Orientation.signs 24 0x9085986495649054506264524031432064baa4b9609842a798a6a4b574b564b598a586a5b4959085a265905495ba65ba)) = box11394_3_gram21_run0 := by decide +kernel

private theorem box11394_3_gram21_run : box11394_3_gram19_right.bind (run row11394Orientation.signs 24 0x9085986495649054506264524031432064baa4b9609842a798a6a4b574b564b598a586a5b4959085a265905495ba65ba) = box11394_3_gram21_run0 :=
  box11394_3_gram21_run0_eq

def box11394_3_gram21 : Tree 12 := .close 24 0x9085986495649054506264524031432064baa4b9609842a798a6a4b574b564b598a586a5b4959085a265905495ba65ba
private theorem box11394_3_gram21_checked : box11394_3_gram21.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box11394_3_gram21_run (by decide +kernel)

def box11394_3_gram19 : Tree 12 := .split 2 0x95ba65ba 5 10 (37120267317693) box11394_3_gram20 box11394_3_gram21
private theorem box11394_3_gram19_checked : box11394_3_gram19.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram15_right = true :=
  Tree.checkToFrom_split_eq box11394_3_gram19_run box11394_3_gram19_left_eq box11394_3_gram19_right_eq box11394_3_gram20_checked box11394_3_gram21_checked

def box11394_3_gram15 : Tree 12 := .split 0 0x0 5 11 (-77783962565422) box11394_3_gram16 box11394_3_gram19
private theorem box11394_3_gram15_checked : box11394_3_gram15.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box11394_3_gram15_run box11394_3_gram15_left_eq box11394_3_gram15_right_eq box11394_3_gram16_checked box11394_3_gram19_checked

private theorem box11394_3_gram22_run : box11394_3_gram14_right.bind (run row11394Orientation.signs 0 0x0) = box11394_3_gram14_right :=
  run_from_zero row11394Orientation.signs 0 box11394_3_gram14_right

private def box11394_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram14_right 0 0 5 11 (-77783962565422) false).map Grid.toRows)
private def box11394_3_gram22_left : Option (Grid 12) := box11394_3_gram22_leftRows.map Grid.ofRows
private theorem box11394_3_gram22_left_eq : splitChild? row11394Orientation.signs box11394_3_gram14_right 0 0 5 11 (-77783962565422) false = box11394_3_gram22_left := by decide +kernel

private def box11394_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram14_right 0 0 5 11 (-77783962565422) true).map Grid.toRows)
private def box11394_3_gram22_right : Option (Grid 12) := box11394_3_gram22_rightRows.map Grid.ofRows
private theorem box11394_3_gram22_right_eq : splitChild? row11394Orientation.signs box11394_3_gram14_right 0 0 5 11 (-77783962565422) true = box11394_3_gram22_right := by decide +kernel

private def box11394_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram22_left.bind (run row11394Orientation.signs 32 0xb4a942a7a475324140312130432042a7a2b674b5b2853241403121304320b4a942a782a5a47532414031432042a7a2b674b5b285b4a982a5a4754031432042a7a2b674b5b285b4a982a5a47595ba74b582b5))).map Grid.toRows)
private def box11394_3_gram23_run0 : Option (Grid 12) := box11394_3_gram23_run0Rows.map Grid.ofRows
private theorem box11394_3_gram23_run0_eq : (box11394_3_gram22_left.bind (run row11394Orientation.signs 32 0xb4a942a7a475324140312130432042a7a2b674b5b2853241403121304320b4a942a782a5a47532414031432042a7a2b674b5b285b4a982a5a4754031432042a7a2b674b5b285b4a982a5a47595ba74b582b5)) = box11394_3_gram23_run0 := by decide +kernel

private def box11394_3_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram23_run0.bind (run row11394Orientation.signs 9 0xb4a942a7a475324140312130432042a7a2b6))).map Grid.toRows)
private def box11394_3_gram23_run32 : Option (Grid 12) := box11394_3_gram23_run32Rows.map Grid.ofRows
private theorem box11394_3_gram23_run32_eq : (box11394_3_gram23_run0.bind (run row11394Orientation.signs 9 0xb4a942a7a475324140312130432042a7a2b6)) = box11394_3_gram23_run32 := by decide +kernel

private theorem box11394_3_gram23_run : box11394_3_gram22_left.bind (run row11394Orientation.signs 41 0xb4a942a7a475324140312130432042a7a2b674b5b2853241403121304320b4a942a782a5a47532414031432042a7a2b674b5b285b4a982a5a4754031432042a7a2b674b5b285b4a982a5a47595ba74b582b5) = box11394_3_gram23_run32 :=
  run_from_eq row11394Orientation.signs 32 9 0xb4a942a7a475324140312130432042a7a2b674b5b2853241403121304320b4a942a782a5a47532414031432042a7a2b674b5b285b4a982a5a4754031432042a7a2b674b5b285b4a982a5a47595ba74b582b5 box11394_3_gram23_run0_eq (box11394_3_gram23_run32_eq)

private def box11394_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram23_run32 0 0 5 10 (77704271639796) false).map Grid.toRows)
private def box11394_3_gram23_left : Option (Grid 12) := box11394_3_gram23_leftRows.map Grid.ofRows
private theorem box11394_3_gram23_left_eq : splitChild? row11394Orientation.signs box11394_3_gram23_run32 0 0 5 10 (77704271639796) false = box11394_3_gram23_left := by decide +kernel

private def box11394_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram23_run32 0 0 5 10 (77704271639796) true).map Grid.toRows)
private def box11394_3_gram23_right : Option (Grid 12) := box11394_3_gram23_rightRows.map Grid.ofRows
private theorem box11394_3_gram23_right_eq : splitChild? row11394Orientation.signs box11394_3_gram23_run32 0 0 5 10 (77704271639796) true = box11394_3_gram23_right := by decide +kernel

private def box11394_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram23_left.bind (run row11394Orientation.signs 22 0x746576946594645242a7a497649797b664757694645242a7a2b697b576a5b285647595ba65baa7b574a582a5))).map Grid.toRows)
private def box11394_3_gram24_run0 : Option (Grid 12) := box11394_3_gram24_run0Rows.map Grid.ofRows
private theorem box11394_3_gram24_run0_eq : (box11394_3_gram23_left.bind (run row11394Orientation.signs 22 0x746576946594645242a7a497649797b664757694645242a7a2b697b576a5b285647595ba65baa7b574a582a5)) = box11394_3_gram24_run0 := by decide +kernel

private theorem box11394_3_gram24_run : box11394_3_gram23_left.bind (run row11394Orientation.signs 22 0x746576946594645242a7a497649797b664757694645242a7a2b697b576a5b285647595ba65baa7b574a582a5) = box11394_3_gram24_run0 :=
  box11394_3_gram24_run0_eq

def box11394_3_gram24 : Tree 12 := .close 22 0x746576946594645242a7a497649797b664757694645242a7a2b697b576a5b285647595ba65baa7b574a582a5
private theorem box11394_3_gram24_checked : box11394_3_gram24.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram23_left = true :=
  Tree.checkToFrom_close_eq box11394_3_gram24_run (by decide +kernel)

private def box11394_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram23_right.bind (run row11394Orientation.signs 32 0x10959165906551b46594b194619495649054605450a26592b1726172645291526152a0524031402121304320321095ba65ba64ba92baa4b9b4a964a921b850b842a751a7a2b692b6b2a6a7b5a2b5a0b5b8a5b4a574a582a5b1a5a475b0849254b1548143403121304320))).map Grid.toRows)
private def box11394_3_gram25_run0 : Option (Grid 12) := box11394_3_gram25_run0Rows.map Grid.ofRows
private theorem box11394_3_gram25_run0_eq : (box11394_3_gram23_right.bind (run row11394Orientation.signs 32 0x10959165906551b46594b194619495649054605450a26592b1726172645291526152a0524031402121304320321095ba65ba64ba92baa4b9b4a964a921b850b842a751a7a2b692b6b2a6a7b5a2b5a0b5b8a5b4a574a582a5b1a5a475b0849254b1548143403121304320)) = box11394_3_gram25_run0 := by decide +kernel

private def box11394_3_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram25_run0.bind (run row11394Orientation.signs 21 0x10959165906551b46594b194619495649054605450a26592b1726172645291526152a052403140212130))).map Grid.toRows)
private def box11394_3_gram25_run32 : Option (Grid 12) := box11394_3_gram25_run32Rows.map Grid.ofRows
private theorem box11394_3_gram25_run32_eq : (box11394_3_gram25_run0.bind (run row11394Orientation.signs 21 0x10959165906551b46594b194619495649054605450a26592b1726172645291526152a052403140212130)) = box11394_3_gram25_run32 := by decide +kernel

private theorem box11394_3_gram25_run : box11394_3_gram23_right.bind (run row11394Orientation.signs 53 0x10959165906551b46594b194619495649054605450a26592b1726172645291526152a0524031402121304320321095ba65ba64ba92baa4b9b4a964a921b850b842a751a7a2b692b6b2a6a7b5a2b5a0b5b8a5b4a574a582a5b1a5a475b0849254b1548143403121304320) = box11394_3_gram25_run32 :=
  run_from_eq row11394Orientation.signs 32 21 0x10959165906551b46594b194619495649054605450a26592b1726172645291526152a0524031402121304320321095ba65ba64ba92baa4b9b4a964a921b850b842a751a7a2b692b6b2a6a7b5a2b5a0b5b8a5b4a574a582a5b1a5a475b0849254b1548143403121304320 box11394_3_gram25_run0_eq (box11394_3_gram25_run32_eq)

def box11394_3_gram25 : Tree 12 := .close 53 0x10959165906551b46594b194619495649054605450a26592b1726172645291526152a0524031402121304320321095ba65ba64ba92baa4b9b4a964a921b850b842a751a7a2b692b6b2a6a7b5a2b5a0b5b8a5b4a574a582a5b1a5a475b0849254b1548143403121304320
private theorem box11394_3_gram25_checked : box11394_3_gram25.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram23_right = true :=
  Tree.checkToFrom_close_eq box11394_3_gram25_run (by decide +kernel)

def box11394_3_gram23 : Tree 12 := .split 41 0xb4a942a7a475324140312130432042a7a2b674b5b2853241403121304320b4a942a782a5a47532414031432042a7a2b674b5b285b4a982a5a4754031432042a7a2b674b5b285b4a982a5a47595ba74b582b5 5 10 (77704271639796) box11394_3_gram24 box11394_3_gram25
private theorem box11394_3_gram23_checked : box11394_3_gram23.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram22_left = true :=
  Tree.checkToFrom_split_eq box11394_3_gram23_run box11394_3_gram23_left_eq box11394_3_gram23_right_eq box11394_3_gram24_checked box11394_3_gram25_checked

private def box11394_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram22_right.bind (run row11394Orientation.signs 3 0x65ba74b582b5))).map Grid.toRows)
private def box11394_3_gram26_run0 : Option (Grid 12) := box11394_3_gram26_run0Rows.map Grid.ofRows
private theorem box11394_3_gram26_run0_eq : (box11394_3_gram22_right.bind (run row11394Orientation.signs 3 0x65ba74b582b5)) = box11394_3_gram26_run0 := by decide +kernel

private theorem box11394_3_gram26_run : box11394_3_gram22_right.bind (run row11394Orientation.signs 3 0x65ba74b582b5) = box11394_3_gram26_run0 :=
  box11394_3_gram26_run0_eq

private def box11394_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram26_run0 0 0 5 10 (77704271639796) false).map Grid.toRows)
private def box11394_3_gram26_left : Option (Grid 12) := box11394_3_gram26_leftRows.map Grid.ofRows
private theorem box11394_3_gram26_left_eq : splitChild? row11394Orientation.signs box11394_3_gram26_run0 0 0 5 10 (77704271639796) false = box11394_3_gram26_left := by decide +kernel

private def box11394_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram26_run0 0 0 5 10 (77704271639796) true).map Grid.toRows)
private def box11394_3_gram26_right : Option (Grid 12) := box11394_3_gram26_rightRows.map Grid.ofRows
private theorem box11394_3_gram26_right_eq : splitChild? row11394Orientation.signs box11394_3_gram26_run0 0 0 5 10 (77704271639796) true = box11394_3_gram26_right := by decide +kernel

private def box11394_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram26_left.bind (run row11394Orientation.signs 27 0xb4a6b496a496a475647576947692645292ba42b8b27697b574b564b576a592a582a5b495a265925495ba65ba42b8b276b8a576a582a5))).map Grid.toRows)
private def box11394_3_gram27_run0 : Option (Grid 12) := box11394_3_gram27_run0Rows.map Grid.ofRows
private theorem box11394_3_gram27_run0_eq : (box11394_3_gram26_left.bind (run row11394Orientation.signs 27 0xb4a6b496a496a475647576947692645292ba42b8b27697b574b564b576a592a582a5b495a265925495ba65ba42b8b276b8a576a582a5)) = box11394_3_gram27_run0 := by decide +kernel

private theorem box11394_3_gram27_run : box11394_3_gram26_left.bind (run row11394Orientation.signs 27 0xb4a6b496a496a475647576947692645292ba42b8b27697b574b564b576a592a582a5b495a265925495ba65ba42b8b276b8a576a582a5) = box11394_3_gram27_run0 :=
  box11394_3_gram27_run0_eq

def box11394_3_gram27 : Tree 12 := .close 27 0xb4a6b496a496a475647576947692645292ba42b8b27697b574b564b576a592a582a5b495a265925495ba65ba42b8b276b8a576a582a5
private theorem box11394_3_gram27_checked : box11394_3_gram27.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box11394_3_gram27_run (by decide +kernel)

private def box11394_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram26_right.bind (run row11394Orientation.signs 20 0x72a9a29692869285986282a5925442b8a2b6b28698b597b586a5928595ba65bab4a9b8a582a5a475))).map Grid.toRows)
private def box11394_3_gram28_run0 : Option (Grid 12) := box11394_3_gram28_run0Rows.map Grid.ofRows
private theorem box11394_3_gram28_run0_eq : (box11394_3_gram26_right.bind (run row11394Orientation.signs 20 0x72a9a29692869285986282a5925442b8a2b6b28698b597b586a5928595ba65bab4a9b8a582a5a475)) = box11394_3_gram28_run0 := by decide +kernel

private theorem box11394_3_gram28_run : box11394_3_gram26_right.bind (run row11394Orientation.signs 20 0x72a9a29692869285986282a5925442b8a2b6b28698b597b586a5928595ba65bab4a9b8a582a5a475) = box11394_3_gram28_run0 :=
  box11394_3_gram28_run0_eq

def box11394_3_gram28 : Tree 12 := .close 20 0x72a9a29692869285986282a5925442b8a2b6b28698b597b586a5928595ba65bab4a9b8a582a5a475
private theorem box11394_3_gram28_checked : box11394_3_gram28.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box11394_3_gram28_run (by decide +kernel)

def box11394_3_gram26 : Tree 12 := .split 3 0x65ba74b582b5 5 10 (77704271639796) box11394_3_gram27 box11394_3_gram28
private theorem box11394_3_gram26_checked : box11394_3_gram26.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram22_right = true :=
  Tree.checkToFrom_split_eq box11394_3_gram26_run box11394_3_gram26_left_eq box11394_3_gram26_right_eq box11394_3_gram27_checked box11394_3_gram28_checked

def box11394_3_gram22 : Tree 12 := .split 0 0x0 5 11 (-77783962565422) box11394_3_gram23 box11394_3_gram26
private theorem box11394_3_gram22_checked : box11394_3_gram22.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box11394_3_gram22_run box11394_3_gram22_left_eq box11394_3_gram22_right_eq box11394_3_gram23_checked box11394_3_gram26_checked

def box11394_3_gram14 : Tree 12 := .split 0 0x0 5 10 (57412269478745) box11394_3_gram15 box11394_3_gram22
private theorem box11394_3_gram14_checked : box11394_3_gram14.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box11394_3_gram14_run box11394_3_gram14_left_eq box11394_3_gram14_right_eq box11394_3_gram15_checked box11394_3_gram22_checked

private theorem box11394_3_gram29_run : box11394_3_gram13_right.bind (run row11394Orientation.signs 0 0x0) = box11394_3_gram13_right :=
  run_from_zero row11394Orientation.signs 0 box11394_3_gram13_right

private def box11394_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram13_right 0 0 5 10 (57412269478745) false).map Grid.toRows)
private def box11394_3_gram29_left : Option (Grid 12) := box11394_3_gram29_leftRows.map Grid.ofRows
private theorem box11394_3_gram29_left_eq : splitChild? row11394Orientation.signs box11394_3_gram13_right 0 0 5 10 (57412269478745) false = box11394_3_gram29_left := by decide +kernel

private def box11394_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram13_right 0 0 5 10 (57412269478745) true).map Grid.toRows)
private def box11394_3_gram29_right : Option (Grid 12) := box11394_3_gram29_rightRows.map Grid.ofRows
private theorem box11394_3_gram29_right_eq : splitChild? row11394Orientation.signs box11394_3_gram13_right 0 0 5 10 (57412269478745) true = box11394_3_gram29_right := by decide +kernel

private def box11394_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram29_left.bind (run row11394Orientation.signs 32 0x829692868295826586946594958498649564925465a2645264ba42baa4b9b4a9a2b698a6b2a6a276a4b586a5b2a565a276b9a4b964b9b4a9a27697b5a4b595b476b9a4b9b49898a698b597b586a576a595ba65ba))).map Grid.toRows)
private def box11394_3_gram30_run0 : Option (Grid 12) := box11394_3_gram30_run0Rows.map Grid.ofRows
private theorem box11394_3_gram30_run0_eq : (box11394_3_gram29_left.bind (run row11394Orientation.signs 32 0x829692868295826586946594958498649564925465a2645264ba42baa4b9b4a9a2b698a6b2a6a276a4b586a5b2a565a276b9a4b964b9b4a9a27697b5a4b595b476b9a4b9b49898a698b597b586a576a595ba65ba)) = box11394_3_gram30_run0 := by decide +kernel

private def box11394_3_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram30_run0.bind (run row11394Orientation.signs 10 0x8296928682958265869465949584986495649254))).map Grid.toRows)
private def box11394_3_gram30_run32 : Option (Grid 12) := box11394_3_gram30_run32Rows.map Grid.ofRows
private theorem box11394_3_gram30_run32_eq : (box11394_3_gram30_run0.bind (run row11394Orientation.signs 10 0x8296928682958265869465949584986495649254)) = box11394_3_gram30_run32 := by decide +kernel

private theorem box11394_3_gram30_run : box11394_3_gram29_left.bind (run row11394Orientation.signs 42 0x829692868295826586946594958498649564925465a2645264ba42baa4b9b4a9a2b698a6b2a6a276a4b586a5b2a565a276b9a4b964b9b4a9a27697b5a4b595b476b9a4b9b49898a698b597b586a576a595ba65ba) = box11394_3_gram30_run32 :=
  run_from_eq row11394Orientation.signs 32 10 0x829692868295826586946594958498649564925465a2645264ba42baa4b9b4a9a2b698a6b2a6a276a4b586a5b2a565a276b9a4b964b9b4a9a27697b5a4b595b476b9a4b9b49898a698b597b586a576a595ba65ba box11394_3_gram30_run0_eq (box11394_3_gram30_run32_eq)

def box11394_3_gram30 : Tree 12 := .close 42 0x829692868295826586946594958498649564925465a2645264ba42baa4b9b4a9a2b698a6b2a6a276a4b586a5b2a565a276b9a4b964b9b4a9a27697b5a4b595b476b9a4b9b49898a698b597b586a576a595ba65ba
private theorem box11394_3_gram30_checked : box11394_3_gram30.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram29_left = true :=
  Tree.checkToFrom_close_eq box11394_3_gram30_run (by decide +kernel)

private def box11394_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram29_right.bind (run row11394Orientation.signs 4 0x51a7b276765265ba))).map Grid.toRows)
private def box11394_3_gram31_run0 : Option (Grid 12) := box11394_3_gram31_run0Rows.map Grid.ofRows
private theorem box11394_3_gram31_run0_eq : (box11394_3_gram29_right.bind (run row11394Orientation.signs 4 0x51a7b276765265ba)) = box11394_3_gram31_run0 := by decide +kernel

private theorem box11394_3_gram31_run : box11394_3_gram29_right.bind (run row11394Orientation.signs 4 0x51a7b276765265ba) = box11394_3_gram31_run0 :=
  box11394_3_gram31_run0_eq

private def box11394_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram31_run0 0 0 5 11 (-37146830959569) false).map Grid.toRows)
private def box11394_3_gram31_left : Option (Grid 12) := box11394_3_gram31_leftRows.map Grid.ofRows
private theorem box11394_3_gram31_left_eq : splitChild? row11394Orientation.signs box11394_3_gram31_run0 0 0 5 11 (-37146830959569) false = box11394_3_gram31_left := by decide +kernel

private def box11394_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram31_run0 0 0 5 11 (-37146830959569) true).map Grid.toRows)
private def box11394_3_gram31_right : Option (Grid 12) := box11394_3_gram31_rightRows.map Grid.ofRows
private theorem box11394_3_gram31_right_eq : splitChild? row11394Orientation.signs box11394_3_gram31_run0 0 0 5 11 (-37146830959569) true = box11394_3_gram31_right := by decide +kernel

private def box11394_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram31_left.bind (run row11394Orientation.signs 6 0x82718750a2b6b27687b576b5))).map Grid.toRows)
private def box11394_3_gram32_run0 : Option (Grid 12) := box11394_3_gram32_run0Rows.map Grid.ofRows
private theorem box11394_3_gram32_run0_eq : (box11394_3_gram31_left.bind (run row11394Orientation.signs 6 0x82718750a2b6b27687b576b5)) = box11394_3_gram32_run0 := by decide +kernel

private theorem box11394_3_gram32_run : box11394_3_gram31_left.bind (run row11394Orientation.signs 6 0x82718750a2b6b27687b576b5) = box11394_3_gram32_run0 :=
  box11394_3_gram32_run0_eq

private def box11394_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram32_run0 0 0 5 10 (77704271639796) false).map Grid.toRows)
private def box11394_3_gram32_left : Option (Grid 12) := box11394_3_gram32_leftRows.map Grid.ofRows
private theorem box11394_3_gram32_left_eq : splitChild? row11394Orientation.signs box11394_3_gram32_run0 0 0 5 10 (77704271639796) false = box11394_3_gram32_left := by decide +kernel

private def box11394_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram32_run0 0 0 5 10 (77704271639796) true).map Grid.toRows)
private def box11394_3_gram32_right : Option (Grid 12) := box11394_3_gram32_rightRows.map Grid.ofRows
private theorem box11394_3_gram32_right_eq : splitChild? row11394Orientation.signs box11394_3_gram32_run0 0 0 5 10 (77704271639796) true = box11394_3_gram32_right := by decide +kernel

private def box11394_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram32_left.bind (run row11394Orientation.signs 21 0x7065769497647692645264ba92ba76b9a4b942b897b574b564b5b4959285a265925495ba65ba42b882a5))).map Grid.toRows)
private def box11394_3_gram33_run0 : Option (Grid 12) := box11394_3_gram33_run0Rows.map Grid.ofRows
private theorem box11394_3_gram33_run0_eq : (box11394_3_gram32_left.bind (run row11394Orientation.signs 21 0x7065769497647692645264ba92ba76b9a4b942b897b574b564b5b4959285a265925495ba65ba42b882a5)) = box11394_3_gram33_run0 := by decide +kernel

private theorem box11394_3_gram33_run : box11394_3_gram32_left.bind (run row11394Orientation.signs 21 0x7065769497647692645264ba92ba76b9a4b942b897b574b564b5b4959285a265925495ba65ba42b882a5) = box11394_3_gram33_run0 :=
  box11394_3_gram33_run0_eq

def box11394_3_gram33 : Tree 12 := .close 21 0x7065769497647692645264ba92ba76b9a4b942b897b574b564b5b4959285a265925495ba65ba42b882a5
private theorem box11394_3_gram33_checked : box11394_3_gram33.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram32_left = true :=
  Tree.checkToFrom_close_eq box11394_3_gram33_run (by decide +kernel)

private def box11394_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram32_right.bind (run row11394Orientation.signs 31 0x9582986295628652827187212130321092baa2b9b2a992b821b8b296a29698b586a582a5b1a59285b175a26592548143a17295ba65ba42b851a7b8a582a5))).map Grid.toRows)
private def box11394_3_gram34_run0 : Option (Grid 12) := box11394_3_gram34_run0Rows.map Grid.ofRows
private theorem box11394_3_gram34_run0_eq : (box11394_3_gram32_right.bind (run row11394Orientation.signs 31 0x9582986295628652827187212130321092baa2b9b2a992b821b8b296a29698b586a582a5b1a59285b175a26592548143a17295ba65ba42b851a7b8a582a5)) = box11394_3_gram34_run0 := by decide +kernel

private theorem box11394_3_gram34_run : box11394_3_gram32_right.bind (run row11394Orientation.signs 31 0x9582986295628652827187212130321092baa2b9b2a992b821b8b296a29698b586a582a5b1a59285b175a26592548143a17295ba65ba42b851a7b8a582a5) = box11394_3_gram34_run0 :=
  box11394_3_gram34_run0_eq

def box11394_3_gram34 : Tree 12 := .close 31 0x9582986295628652827187212130321092baa2b9b2a992b821b8b296a29698b586a582a5b1a59285b175a26592548143a17295ba65ba42b851a7b8a582a5
private theorem box11394_3_gram34_checked : box11394_3_gram34.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram32_right = true :=
  Tree.checkToFrom_close_eq box11394_3_gram34_run (by decide +kernel)

def box11394_3_gram32 : Tree 12 := .split 6 0x82718750a2b6b27687b576b5 5 10 (77704271639796) box11394_3_gram33 box11394_3_gram34
private theorem box11394_3_gram32_checked : box11394_3_gram32.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram31_left = true :=
  Tree.checkToFrom_split_eq box11394_3_gram32_run box11394_3_gram32_left_eq box11394_3_gram32_right_eq box11394_3_gram33_checked box11394_3_gram34_checked

private def box11394_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram31_right.bind (run row11394Orientation.signs 32 0x98628652827187212130321092ba21b892a8a2b698a6b2a698b582a5b1a5b2859254a1728172865282712130321095ba65ba42b821a7a2b6b27687b576b582b5b275b175))).map Grid.toRows)
private def box11394_3_gram35_run0 : Option (Grid 12) := box11394_3_gram35_run0Rows.map Grid.ofRows
private theorem box11394_3_gram35_run0_eq : (box11394_3_gram31_right.bind (run row11394Orientation.signs 32 0x98628652827187212130321092ba21b892a8a2b698a6b2a698b582a5b1a5b2859254a1728172865282712130321095ba65ba42b821a7a2b6b27687b576b582b5b275b175)) = box11394_3_gram35_run0 := by decide +kernel

private def box11394_3_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram35_run0.bind (run row11394Orientation.signs 2 0x98628652))).map Grid.toRows)
private def box11394_3_gram35_run32 : Option (Grid 12) := box11394_3_gram35_run32Rows.map Grid.ofRows
private theorem box11394_3_gram35_run32_eq : (box11394_3_gram35_run0.bind (run row11394Orientation.signs 2 0x98628652)) = box11394_3_gram35_run32 := by decide +kernel

private theorem box11394_3_gram35_run : box11394_3_gram31_right.bind (run row11394Orientation.signs 34 0x98628652827187212130321092ba21b892a8a2b698a6b2a698b582a5b1a5b2859254a1728172865282712130321095ba65ba42b821a7a2b6b27687b576b582b5b275b175) = box11394_3_gram35_run32 :=
  run_from_eq row11394Orientation.signs 32 2 0x98628652827187212130321092ba21b892a8a2b698a6b2a698b582a5b1a5b2859254a1728172865282712130321095ba65ba42b821a7a2b6b27687b576b582b5b275b175 box11394_3_gram35_run0_eq (box11394_3_gram35_run32_eq)

def box11394_3_gram35 : Tree 12 := .close 34 0x98628652827187212130321092ba21b892a8a2b698a6b2a698b582a5b1a5b2859254a1728172865282712130321095ba65ba42b821a7a2b6b27687b576b582b5b275b175
private theorem box11394_3_gram35_checked : box11394_3_gram35.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram31_right = true :=
  Tree.checkToFrom_close_eq box11394_3_gram35_run (by decide +kernel)

def box11394_3_gram31 : Tree 12 := .split 4 0x51a7b276765265ba 5 11 (-37146830959569) box11394_3_gram32 box11394_3_gram35
private theorem box11394_3_gram31_checked : box11394_3_gram31.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram29_right = true :=
  Tree.checkToFrom_split_eq box11394_3_gram31_run box11394_3_gram31_left_eq box11394_3_gram31_right_eq box11394_3_gram32_checked box11394_3_gram35_checked

def box11394_3_gram29 : Tree 12 := .split 0 0x0 5 10 (57412269478745) box11394_3_gram30 box11394_3_gram31
private theorem box11394_3_gram29_checked : box11394_3_gram29.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box11394_3_gram29_run box11394_3_gram29_left_eq box11394_3_gram29_right_eq box11394_3_gram30_checked box11394_3_gram31_checked

def box11394_3_gram13 : Tree 12 := .split 0 0x0 5 11 (-57465396762495) box11394_3_gram14 box11394_3_gram29
private theorem box11394_3_gram13_checked : box11394_3_gram13.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box11394_3_gram13_run box11394_3_gram13_left_eq box11394_3_gram13_right_eq box11394_3_gram14_checked box11394_3_gram29_checked

private def box11394_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram12_right.bind (run row11394Orientation.signs 1 0xa175))).map Grid.toRows)
private def box11394_3_gram36_run0 : Option (Grid 12) := box11394_3_gram36_run0Rows.map Grid.ofRows
private theorem box11394_3_gram36_run0_eq : (box11394_3_gram12_right.bind (run row11394Orientation.signs 1 0xa175)) = box11394_3_gram36_run0 := by decide +kernel

private theorem box11394_3_gram36_run : box11394_3_gram12_right.bind (run row11394Orientation.signs 1 0xa175) = box11394_3_gram36_run0 :=
  box11394_3_gram36_run0_eq

private def box11394_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram36_run0 0 0 5 11 (-57465396762495) false).map Grid.toRows)
private def box11394_3_gram36_left : Option (Grid 12) := box11394_3_gram36_leftRows.map Grid.ofRows
private theorem box11394_3_gram36_left_eq : splitChild? row11394Orientation.signs box11394_3_gram36_run0 0 0 5 11 (-57465396762495) false = box11394_3_gram36_left := by decide +kernel

private def box11394_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram36_run0 0 0 5 11 (-57465396762495) true).map Grid.toRows)
private def box11394_3_gram36_right : Option (Grid 12) := box11394_3_gram36_rightRows.map Grid.ofRows
private theorem box11394_3_gram36_right_eq : splitChild? row11394Orientation.signs box11394_3_gram36_run0 0 0 5 11 (-57465396762495) true = box11394_3_gram36_right := by decide +kernel

private def box11394_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram36_left.bind (run row11394Orientation.signs 31 0x81728732813282b1324121304320321021b8b2a642b582a5b1548143b172a57140314320b4a942a7a2b6b2a674b5b1a5a172a4b9a2b6b2a6a2b582b5b4a5))).map Grid.toRows)
private def box11394_3_gram37_run0 : Option (Grid 12) := box11394_3_gram37_run0Rows.map Grid.ofRows
private theorem box11394_3_gram37_run0_eq : (box11394_3_gram36_left.bind (run row11394Orientation.signs 31 0x81728732813282b1324121304320321021b8b2a642b582a5b1548143b172a57140314320b4a942a7a2b6b2a674b5b1a5a172a4b9a2b6b2a6a2b582b5b4a5)) = box11394_3_gram37_run0 := by decide +kernel

private theorem box11394_3_gram37_run : box11394_3_gram36_left.bind (run row11394Orientation.signs 31 0x81728732813282b1324121304320321021b8b2a642b582a5b1548143b172a57140314320b4a942a7a2b6b2a674b5b1a5a172a4b9a2b6b2a6a2b582b5b4a5) = box11394_3_gram37_run0 :=
  box11394_3_gram37_run0_eq

def box11394_3_gram37 : Tree 12 := .close 31 0x81728732813282b1324121304320321021b8b2a642b582a5b1548143b172a57140314320b4a942a7a2b6b2a674b5b1a5a172a4b9a2b6b2a6a2b582b5b4a5
private theorem box11394_3_gram37_checked : box11394_3_gram37.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram36_left = true :=
  Tree.checkToFrom_close_eq box11394_3_gram37_run (by decide +kernel)

private theorem box11394_3_gram38_run : box11394_3_gram36_right.bind (run row11394Orientation.signs 0 0x0) = box11394_3_gram36_right :=
  run_from_zero row11394Orientation.signs 0 box11394_3_gram36_right

private def box11394_3_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram36_right 0 0 5 10 (138574796069472) false).map Grid.toRows)
private def box11394_3_gram38_left : Option (Grid 12) := box11394_3_gram38_leftRows.map Grid.ofRows
private theorem box11394_3_gram38_left_eq : splitChild? row11394Orientation.signs box11394_3_gram36_right 0 0 5 10 (138574796069472) false = box11394_3_gram38_left := by decide +kernel

private def box11394_3_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram36_right 0 0 5 10 (138574796069472) true).map Grid.toRows)
private def box11394_3_gram38_right : Option (Grid 12) := box11394_3_gram38_rightRows.map Grid.ofRows
private theorem box11394_3_gram38_right_eq : splitChild? row11394Orientation.signs box11394_3_gram36_right 0 0 5 10 (138574796069472) true = box11394_3_gram38_right := by decide +kernel

private def box11394_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram38_left.bind (run row11394Orientation.signs 13 0x4031213081433270875243817081827181438172875265ba82a5))).map Grid.toRows)
private def box11394_3_gram39_run0 : Option (Grid 12) := box11394_3_gram39_run0Rows.map Grid.ofRows
private theorem box11394_3_gram39_run0_eq : (box11394_3_gram38_left.bind (run row11394Orientation.signs 13 0x4031213081433270875243817081827181438172875265ba82a5)) = box11394_3_gram39_run0 := by decide +kernel

private theorem box11394_3_gram39_run : box11394_3_gram38_left.bind (run row11394Orientation.signs 13 0x4031213081433270875243817081827181438172875265ba82a5) = box11394_3_gram39_run0 :=
  box11394_3_gram39_run0_eq

private def box11394_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram39_run0 0 0 5 11 (-37146830959569) false).map Grid.toRows)
private def box11394_3_gram39_left : Option (Grid 12) := box11394_3_gram39_leftRows.map Grid.ofRows
private theorem box11394_3_gram39_left_eq : splitChild? row11394Orientation.signs box11394_3_gram39_run0 0 0 5 11 (-37146830959569) false = box11394_3_gram39_left := by decide +kernel

private def box11394_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_3_gram39_run0 0 0 5 11 (-37146830959569) true).map Grid.toRows)
private def box11394_3_gram39_right : Option (Grid 12) := box11394_3_gram39_rightRows.map Grid.ofRows
private theorem box11394_3_gram39_right_eq : splitChild? row11394Orientation.signs box11394_3_gram39_run0 0 0 5 11 (-37146830959569) true = box11394_3_gram39_right := by decide +kernel

private def box11394_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram39_left.bind (run row11394Orientation.signs 32 0xa2b6b2a6b285a285827187212130321021b8b2a682a5b1a5a285b1758143a1728172827121304320321042b851a72187a2b6b2a682a5a28587528271b4a9a2b6b27687b576b5a4b5))).map Grid.toRows)
private def box11394_3_gram40_run0 : Option (Grid 12) := box11394_3_gram40_run0Rows.map Grid.ofRows
private theorem box11394_3_gram40_run0_eq : (box11394_3_gram39_left.bind (run row11394Orientation.signs 32 0xa2b6b2a6b285a285827187212130321021b8b2a682a5b1a5a285b1758143a1728172827121304320321042b851a72187a2b6b2a682a5a28587528271b4a9a2b6b27687b576b5a4b5)) = box11394_3_gram40_run0 := by decide +kernel

private def box11394_3_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram40_run0.bind (run row11394Orientation.signs 4 0xa2b6b2a6b285a285))).map Grid.toRows)
private def box11394_3_gram40_run32 : Option (Grid 12) := box11394_3_gram40_run32Rows.map Grid.ofRows
private theorem box11394_3_gram40_run32_eq : (box11394_3_gram40_run0.bind (run row11394Orientation.signs 4 0xa2b6b2a6b285a285)) = box11394_3_gram40_run32 := by decide +kernel

private theorem box11394_3_gram40_run : box11394_3_gram39_left.bind (run row11394Orientation.signs 36 0xa2b6b2a6b285a285827187212130321021b8b2a682a5b1a5a285b1758143a1728172827121304320321042b851a72187a2b6b2a682a5a28587528271b4a9a2b6b27687b576b5a4b5) = box11394_3_gram40_run32 :=
  run_from_eq row11394Orientation.signs 32 4 0xa2b6b2a6b285a285827187212130321021b8b2a682a5b1a5a285b1758143a1728172827121304320321042b851a72187a2b6b2a682a5a28587528271b4a9a2b6b27687b576b5a4b5 box11394_3_gram40_run0_eq (box11394_3_gram40_run32_eq)

def box11394_3_gram40 : Tree 12 := .close 36 0xa2b6b2a6b285a285827187212130321021b8b2a682a5b1a5a285b1758143a1728172827121304320321042b851a72187a2b6b2a682a5a28587528271b4a9a2b6b27687b576b5a4b5
private theorem box11394_3_gram40_checked : box11394_3_gram40.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram39_left = true :=
  Tree.checkToFrom_close_eq box11394_3_gram40_run (by decide +kernel)

private def box11394_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram39_right.bind (run row11394Orientation.signs 13 0x82a682a5a2858652827187212130321065ba21a7a2b687b5b275))).map Grid.toRows)
private def box11394_3_gram41_run0 : Option (Grid 12) := box11394_3_gram41_run0Rows.map Grid.ofRows
private theorem box11394_3_gram41_run0_eq : (box11394_3_gram39_right.bind (run row11394Orientation.signs 13 0x82a682a5a2858652827187212130321065ba21a7a2b687b5b275)) = box11394_3_gram41_run0 := by decide +kernel

private theorem box11394_3_gram41_run : box11394_3_gram39_right.bind (run row11394Orientation.signs 13 0x82a682a5a2858652827187212130321065ba21a7a2b687b5b275) = box11394_3_gram41_run0 :=
  box11394_3_gram41_run0_eq

def box11394_3_gram41 : Tree 12 := .close 13 0x82a682a5a2858652827187212130321065ba21a7a2b687b5b275
private theorem box11394_3_gram41_checked : box11394_3_gram41.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram39_right = true :=
  Tree.checkToFrom_close_eq box11394_3_gram41_run (by decide +kernel)

def box11394_3_gram39 : Tree 12 := .split 13 0x4031213081433270875243817081827181438172875265ba82a5 5 11 (-37146830959569) box11394_3_gram40 box11394_3_gram41
private theorem box11394_3_gram39_checked : box11394_3_gram39.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram38_left = true :=
  Tree.checkToFrom_split_eq box11394_3_gram39_run box11394_3_gram39_left_eq box11394_3_gram39_right_eq box11394_3_gram40_checked box11394_3_gram41_checked

private def box11394_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_3_gram38_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175))).map Grid.toRows)
private def box11394_3_gram42_run0 : Option (Grid 12) := box11394_3_gram42_run0Rows.map Grid.ofRows
private theorem box11394_3_gram42_run0_eq : (box11394_3_gram38_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175)) = box11394_3_gram42_run0 := by decide +kernel

private theorem box11394_3_gram42_run : box11394_3_gram38_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175) = box11394_3_gram42_run0 :=
  box11394_3_gram42_run0_eq

def box11394_3_gram42 : Tree 12 := .close 6 0x312021a7a2b6b2a6a275a175
private theorem box11394_3_gram42_checked : box11394_3_gram42.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram38_right = true :=
  Tree.checkToFrom_close_eq box11394_3_gram42_run (by decide +kernel)

def box11394_3_gram38 : Tree 12 := .split 0 0x0 5 10 (138574796069472) box11394_3_gram39 box11394_3_gram42
private theorem box11394_3_gram38_checked : box11394_3_gram38.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram36_right = true :=
  Tree.checkToFrom_split_eq box11394_3_gram38_run box11394_3_gram38_left_eq box11394_3_gram38_right_eq box11394_3_gram39_checked box11394_3_gram42_checked

def box11394_3_gram36 : Tree 12 := .split 1 0xa175 5 11 (-57465396762495) box11394_3_gram37 box11394_3_gram38
private theorem box11394_3_gram36_checked : box11394_3_gram36.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box11394_3_gram36_run box11394_3_gram36_left_eq box11394_3_gram36_right_eq box11394_3_gram37_checked box11394_3_gram38_checked

def box11394_3_gram12 : Tree 12 := .split 0 0x0 5 10 (97996273800848) box11394_3_gram13 box11394_3_gram36
private theorem box11394_3_gram12_checked : box11394_3_gram12.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box11394_3_gram12_run box11394_3_gram12_left_eq box11394_3_gram12_right_eq box11394_3_gram13_checked box11394_3_gram36_checked

def box11394_3_gram0 : Tree 12 := .split 21 0xb4a951a7a172b5802130a4b9b4a9b08440313270a4b9b4a94381a4b9b4a9a2b6b276a1738143b0724381 5 11 (-98102528368348) box11394_3_gram1 box11394_3_gram12
private theorem box11394_3_gram0_checked : box11394_3_gram0.checkToFrom row11394Orientation.signs (fun _ => false) box11394_3_start = true :=
  Tree.checkToFrom_split_eq box11394_3_gram0_run box11394_3_gram0_left_eq box11394_3_gram0_right_eq box11394_3_gram1_checked box11394_3_gram12_checked

def box11394_3 : CoherenceTree 12 := .box box11394_3_gram0

theorem box11394_3_checked : box11394_3.withAngles row11394Pattern row11394Orientation.signs row11394Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11394Pattern) (s := row11394Orientation.signs) (cuts := row11394Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box11394_3_gram0)
    box11394_3_start_eq box11394_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
