module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11394 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11394_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11394Pattern row11394Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box11394_5_start : Option (Grid 12) := box11394_5_startRows.map Grid.ofRows
private theorem box11394_5_start_eq : (some (angleStart row11394Pattern row11394Cuts (205635062673177, 206004498580110))) = box11394_5_start := by decide +kernel

private def box11394_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_start.bind (run row11394Orientation.signs 25 0xb580a4b9b4a9a4b9b4a9b084a4b9b4a9a4b9b4a9213051a7a1724031327021304381a4b9a2b6b276a384a1738143b0724381))).map Grid.toRows)
private def box11394_5_gram0_run0 : Option (Grid 12) := box11394_5_gram0_run0Rows.map Grid.ofRows
private theorem box11394_5_gram0_run0_eq : (box11394_5_start.bind (run row11394Orientation.signs 25 0xb580a4b9b4a9a4b9b4a9b084a4b9b4a9a4b9b4a9213051a7a1724031327021304381a4b9a2b6b276a384a1738143b0724381)) = box11394_5_gram0_run0 := by decide +kernel

private theorem box11394_5_gram0_run : box11394_5_start.bind (run row11394Orientation.signs 25 0xb580a4b9b4a9a4b9b4a9b084a4b9b4a9a4b9b4a9213051a7a1724031327021304381a4b9a2b6b276a384a1738143b0724381) = box11394_5_gram0_run0 :=
  box11394_5_gram0_run0_eq

private def box11394_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram0_run0 0 0 5 11 (-98187020459295) false).map Grid.toRows)
private def box11394_5_gram0_left : Option (Grid 12) := box11394_5_gram0_leftRows.map Grid.ofRows
private theorem box11394_5_gram0_left_eq : splitChild? row11394Orientation.signs box11394_5_gram0_run0 0 0 5 11 (-98187020459295) false = box11394_5_gram0_left := by decide +kernel

private def box11394_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram0_run0 0 0 5 11 (-98187020459295) true).map Grid.toRows)
private def box11394_5_gram0_right : Option (Grid 12) := box11394_5_gram0_rightRows.map Grid.ofRows
private theorem box11394_5_gram0_right_eq : splitChild? row11394Orientation.signs box11394_5_gram0_run0 0 0 5 11 (-98187020459295) true = box11394_5_gram0_right := by decide +kernel

private def box11394_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram0_left.bind (run row11394Orientation.signs 3 0xa5b874b5b154))).map Grid.toRows)
private def box11394_5_gram1_run0 : Option (Grid 12) := box11394_5_gram1_run0Rows.map Grid.ofRows
private theorem box11394_5_gram1_run0_eq : (box11394_5_gram0_left.bind (run row11394Orientation.signs 3 0xa5b874b5b154)) = box11394_5_gram1_run0 := by decide +kernel

private theorem box11394_5_gram1_run : box11394_5_gram0_left.bind (run row11394Orientation.signs 3 0xa5b874b5b154) = box11394_5_gram1_run0 :=
  box11394_5_gram1_run0_eq

private def box11394_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram1_run0 0 0 5 10 (84190386067053) false).map Grid.toRows)
private def box11394_5_gram1_left : Option (Grid 12) := box11394_5_gram1_leftRows.map Grid.ofRows
private theorem box11394_5_gram1_left_eq : splitChild? row11394Orientation.signs box11394_5_gram1_run0 0 0 5 10 (84190386067053) false = box11394_5_gram1_left := by decide +kernel

private def box11394_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram1_run0 0 0 5 10 (84190386067053) true).map Grid.toRows)
private def box11394_5_gram1_right : Option (Grid 12) := box11394_5_gram1_rightRows.map Grid.ofRows
private theorem box11394_5_gram1_right_eq : splitChild? row11394Orientation.signs box11394_5_gram1_run0 0 0 5 10 (84190386067053) true = box11394_5_gram1_right := by decide +kernel

private theorem box11394_5_gram2_run : box11394_5_gram1_left.bind (run row11394Orientation.signs 0 0x0) = box11394_5_gram1_left :=
  run_from_zero row11394Orientation.signs 0 box11394_5_gram1_left

private def box11394_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram1_left 0 0 5 11 (-137788753570100) false).map Grid.toRows)
private def box11394_5_gram2_left : Option (Grid 12) := box11394_5_gram2_leftRows.map Grid.ofRows
private theorem box11394_5_gram2_left_eq : splitChild? row11394Orientation.signs box11394_5_gram1_left 0 0 5 11 (-137788753570100) false = box11394_5_gram2_left := by decide +kernel

private def box11394_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram1_left 0 0 5 11 (-137788753570100) true).map Grid.toRows)
private def box11394_5_gram2_right : Option (Grid 12) := box11394_5_gram2_rightRows.map Grid.ofRows
private theorem box11394_5_gram2_right_eq : splitChild? row11394Orientation.signs box11394_5_gram1_left 0 0 5 11 (-137788753570100) true = box11394_5_gram2_right := by decide +kernel

private def box11394_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram2_left.bind (run row11394Orientation.signs 7 0x74a2a4b9a2b6b2a674b5a2b5b485))).map Grid.toRows)
private def box11394_5_gram3_run0 : Option (Grid 12) := box11394_5_gram3_run0Rows.map Grid.ofRows
private theorem box11394_5_gram3_run0_eq : (box11394_5_gram2_left.bind (run row11394Orientation.signs 7 0x74a2a4b9a2b6b2a674b5a2b5b485)) = box11394_5_gram3_run0 := by decide +kernel

private theorem box11394_5_gram3_run : box11394_5_gram2_left.bind (run row11394Orientation.signs 7 0x74a2a4b9a2b6b2a674b5a2b5b485) = box11394_5_gram3_run0 :=
  box11394_5_gram3_run0_eq

def box11394_5_gram3 : Tree 12 := .close 7 0x74a2a4b9a2b6b2a674b5a2b5b485
private theorem box11394_5_gram3_checked : box11394_5_gram3.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box11394_5_gram3_run (by decide +kernel)

private def box11394_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram2_right.bind (run row11394Orientation.signs 3 0xa17274b582b5))).map Grid.toRows)
private def box11394_5_gram4_run0 : Option (Grid 12) := box11394_5_gram4_run0Rows.map Grid.ofRows
private theorem box11394_5_gram4_run0_eq : (box11394_5_gram2_right.bind (run row11394Orientation.signs 3 0xa17274b582b5)) = box11394_5_gram4_run0 := by decide +kernel

private theorem box11394_5_gram4_run : box11394_5_gram2_right.bind (run row11394Orientation.signs 3 0xa17274b582b5) = box11394_5_gram4_run0 :=
  box11394_5_gram4_run0_eq

private def box11394_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram4_run0 0 0 5 10 (51586970152369) false).map Grid.toRows)
private def box11394_5_gram4_left : Option (Grid 12) := box11394_5_gram4_leftRows.map Grid.ofRows
private theorem box11394_5_gram4_left_eq : splitChild? row11394Orientation.signs box11394_5_gram4_run0 0 0 5 10 (51586970152369) false = box11394_5_gram4_left := by decide +kernel

private def box11394_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram4_run0 0 0 5 10 (51586970152369) true).map Grid.toRows)
private def box11394_5_gram4_right : Option (Grid 12) := box11394_5_gram4_rightRows.map Grid.ofRows
private theorem box11394_5_gram4_right_eq : splitChild? row11394Orientation.signs box11394_5_gram4_run0 0 0 5 10 (51586970152369) true = box11394_5_gram4_right := by decide +kernel

private theorem box11394_5_gram5_run : box11394_5_gram4_left.bind (run row11394Orientation.signs 0 0x0) = box11394_5_gram4_left :=
  run_from_zero row11394Orientation.signs 0 box11394_5_gram4_left

private def box11394_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram4_left 0 0 5 11 (-117987887014698) false).map Grid.toRows)
private def box11394_5_gram5_left : Option (Grid 12) := box11394_5_gram5_leftRows.map Grid.ofRows
private theorem box11394_5_gram5_left_eq : splitChild? row11394Orientation.signs box11394_5_gram4_left 0 0 5 11 (-117987887014698) false = box11394_5_gram5_left := by decide +kernel

private def box11394_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram4_left 0 0 5 11 (-117987887014698) true).map Grid.toRows)
private def box11394_5_gram5_right : Option (Grid 12) := box11394_5_gram5_rightRows.map Grid.ofRows
private theorem box11394_5_gram5_right_eq : splitChild? row11394Orientation.signs box11394_5_gram4_left 0 0 5 11 (-117987887014698) true = box11394_5_gram5_right := by decide +kernel

private def box11394_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram5_left.bind (run row11394Orientation.signs 22 0xa742743232414310a4b9b4a9a2b6b2a642a540a5a085a084a254a4b950b842a7a2b6b2a674b5a2b5a0b5b485))).map Grid.toRows)
private def box11394_5_gram6_run0 : Option (Grid 12) := box11394_5_gram6_run0Rows.map Grid.ofRows
private theorem box11394_5_gram6_run0_eq : (box11394_5_gram5_left.bind (run row11394Orientation.signs 22 0xa742743232414310a4b9b4a9a2b6b2a642a540a5a085a084a254a4b950b842a7a2b6b2a674b5a2b5a0b5b485)) = box11394_5_gram6_run0 := by decide +kernel

private theorem box11394_5_gram6_run : box11394_5_gram5_left.bind (run row11394Orientation.signs 22 0xa742743232414310a4b9b4a9a2b6b2a642a540a5a085a084a254a4b950b842a7a2b6b2a674b5a2b5a0b5b485) = box11394_5_gram6_run0 :=
  box11394_5_gram6_run0_eq

def box11394_5_gram6 : Tree 12 := .close 22 0xa742743232414310a4b9b4a9a2b6b2a642a540a5a085a084a254a4b950b842a7a2b6b2a674b5a2b5a0b5b485
private theorem box11394_5_gram6_checked : box11394_5_gram6.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box11394_5_gram6_run (by decide +kernel)

private def box11394_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram5_right.bind (run row11394Orientation.signs 1 0x74b5))).map Grid.toRows)
private def box11394_5_gram7_run0 : Option (Grid 12) := box11394_5_gram7_run0Rows.map Grid.ofRows
private theorem box11394_5_gram7_run0_eq : (box11394_5_gram5_right.bind (run row11394Orientation.signs 1 0x74b5)) = box11394_5_gram7_run0 := by decide +kernel

private theorem box11394_5_gram7_run : box11394_5_gram5_right.bind (run row11394Orientation.signs 1 0x74b5) = box11394_5_gram7_run0 :=
  box11394_5_gram7_run0_eq

private def box11394_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram7_run0 0 0 5 10 (35285262195027) false).map Grid.toRows)
private def box11394_5_gram7_left : Option (Grid 12) := box11394_5_gram7_leftRows.map Grid.ofRows
private theorem box11394_5_gram7_left_eq : splitChild? row11394Orientation.signs box11394_5_gram7_run0 0 0 5 10 (35285262195027) false = box11394_5_gram7_left := by decide +kernel

private def box11394_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram7_run0 0 0 5 10 (35285262195027) true).map Grid.toRows)
private def box11394_5_gram7_right : Option (Grid 12) := box11394_5_gram7_rightRows.map Grid.ofRows
private theorem box11394_5_gram7_right_eq : splitChild? row11394Orientation.signs box11394_5_gram7_run0 0 0 5 10 (35285262195027) true = box11394_5_gram7_right := by decide +kernel

private def box11394_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram7_left.bind (run row11394Orientation.signs 10 0x9654645295ba65ba64baa4b964b9b4a942a7a485))).map Grid.toRows)
private def box11394_5_gram8_run0 : Option (Grid 12) := box11394_5_gram8_run0Rows.map Grid.ofRows
private theorem box11394_5_gram8_run0_eq : (box11394_5_gram7_left.bind (run row11394Orientation.signs 10 0x9654645295ba65ba64baa4b964b9b4a942a7a485)) = box11394_5_gram8_run0 := by decide +kernel

private theorem box11394_5_gram8_run : box11394_5_gram7_left.bind (run row11394Orientation.signs 10 0x9654645295ba65ba64baa4b964b9b4a942a7a485) = box11394_5_gram8_run0 :=
  box11394_5_gram8_run0_eq

def box11394_5_gram8 : Tree 12 := .close 10 0x9654645295ba65ba64baa4b964b9b4a942a7a485
private theorem box11394_5_gram8_checked : box11394_5_gram8.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box11394_5_gram8_run (by decide +kernel)

private def box11394_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram7_right.bind (run row11394Orientation.signs 32 0x9271213092baa2b9b2a992a7a29797b6a2b692b672b6b2a6a285769492546452324142a7a497a2b6829697b574b598a586a576a5b2a582a5b4956475a2659254915495ba65ba42a7a2b6a7b574a5b2a5a475))).map Grid.toRows)
private def box11394_5_gram9_run0 : Option (Grid 12) := box11394_5_gram9_run0Rows.map Grid.ofRows
private theorem box11394_5_gram9_run0_eq : (box11394_5_gram7_right.bind (run row11394Orientation.signs 32 0x9271213092baa2b9b2a992a7a29797b6a2b692b672b6b2a6a285769492546452324142a7a497a2b6829697b574b598a586a576a5b2a582a5b4956475a2659254915495ba65ba42a7a2b6a7b574a5b2a5a475)) = box11394_5_gram9_run0 := by decide +kernel

private def box11394_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram9_run0.bind (run row11394Orientation.signs 9 0x9271213092baa2b9b2a992a7a29797b6a2b6))).map Grid.toRows)
private def box11394_5_gram9_run32 : Option (Grid 12) := box11394_5_gram9_run32Rows.map Grid.ofRows
private theorem box11394_5_gram9_run32_eq : (box11394_5_gram9_run0.bind (run row11394Orientation.signs 9 0x9271213092baa2b9b2a992a7a29797b6a2b6)) = box11394_5_gram9_run32 := by decide +kernel

private theorem box11394_5_gram9_run : box11394_5_gram7_right.bind (run row11394Orientation.signs 41 0x9271213092baa2b9b2a992a7a29797b6a2b692b672b6b2a6a285769492546452324142a7a497a2b6829697b574b598a586a576a5b2a582a5b4956475a2659254915495ba65ba42a7a2b6a7b574a5b2a5a475) = box11394_5_gram9_run32 :=
  run_from_eq row11394Orientation.signs 32 9 0x9271213092baa2b9b2a992a7a29797b6a2b692b672b6b2a6a285769492546452324142a7a497a2b6829697b574b598a586a576a5b2a582a5b4956475a2659254915495ba65ba42a7a2b6a7b574a5b2a5a475 box11394_5_gram9_run0_eq (box11394_5_gram9_run32_eq)

def box11394_5_gram9 : Tree 12 := .close 41 0x9271213092baa2b9b2a992a7a29797b6a2b692b672b6b2a6a285769492546452324142a7a497a2b6829697b574b598a586a576a5b2a582a5b4956475a2659254915495ba65ba42a7a2b6a7b574a5b2a5a475
private theorem box11394_5_gram9_checked : box11394_5_gram9.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box11394_5_gram9_run (by decide +kernel)

def box11394_5_gram7 : Tree 12 := .split 1 0x74b5 5 10 (35285262195027) box11394_5_gram8 box11394_5_gram9
private theorem box11394_5_gram7_checked : box11394_5_gram7.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box11394_5_gram7_run box11394_5_gram7_left_eq box11394_5_gram7_right_eq box11394_5_gram8_checked box11394_5_gram9_checked

def box11394_5_gram5 : Tree 12 := .split 0 0x0 5 11 (-117987887014698) box11394_5_gram6 box11394_5_gram7
private theorem box11394_5_gram5_checked : box11394_5_gram5.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box11394_5_gram5_run box11394_5_gram5_left_eq box11394_5_gram5_right_eq box11394_5_gram6_checked box11394_5_gram7_checked

private def box11394_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram4_right.bind (run row11394Orientation.signs 32 0x104343b2b372324140212130432042103210b4a921b8b2a682a542a5a274b1548143a4724031213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143b172a17240314320a4b9b4a942a751a7a2b6b2a6a2b5b4a574a5b1a5a475))).map Grid.toRows)
private def box11394_5_gram10_run0 : Option (Grid 12) := box11394_5_gram10_run0Rows.map Grid.ofRows
private theorem box11394_5_gram10_run0_eq : (box11394_5_gram4_right.bind (run row11394Orientation.signs 32 0x104343b2b372324140212130432042103210b4a921b8b2a682a542a5a274b1548143a4724031213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143b172a17240314320a4b9b4a942a751a7a2b6b2a6a2b5b4a574a5b1a5a475)) = box11394_5_gram10_run0 := by decide +kernel

private def box11394_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram10_run0.bind (run row11394Orientation.signs 16 0x104343b2b372324140212130432042103210b4a921b8b2a682a542a5a274b154))).map Grid.toRows)
private def box11394_5_gram10_run32 : Option (Grid 12) := box11394_5_gram10_run32Rows.map Grid.ofRows
private theorem box11394_5_gram10_run32_eq : (box11394_5_gram10_run0.bind (run row11394Orientation.signs 16 0x104343b2b372324140212130432042103210b4a921b8b2a682a542a5a274b154)) = box11394_5_gram10_run32 := by decide +kernel

private theorem box11394_5_gram10_run : box11394_5_gram4_right.bind (run row11394Orientation.signs 48 0x104343b2b372324140212130432042103210b4a921b8b2a682a542a5a274b1548143a4724031213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143b172a17240314320a4b9b4a942a751a7a2b6b2a6a2b5b4a574a5b1a5a475) = box11394_5_gram10_run32 :=
  run_from_eq row11394Orientation.signs 32 16 0x104343b2b372324140212130432042103210b4a921b8b2a682a542a5a274b1548143a4724031213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143b172a17240314320a4b9b4a942a751a7a2b6b2a6a2b5b4a574a5b1a5a475 box11394_5_gram10_run0_eq (box11394_5_gram10_run32_eq)

def box11394_5_gram10 : Tree 12 := .close 48 0x104343b2b372324140212130432042103210b4a921b8b2a682a542a5a274b1548143a4724031213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143b172a17240314320a4b9b4a942a751a7a2b6b2a6a2b5b4a574a5b1a5a475
private theorem box11394_5_gram10_checked : box11394_5_gram10.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box11394_5_gram10_run (by decide +kernel)

def box11394_5_gram4 : Tree 12 := .split 3 0xa17274b582b5 5 10 (51586970152369) box11394_5_gram5 box11394_5_gram10
private theorem box11394_5_gram4_checked : box11394_5_gram4.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box11394_5_gram4_run box11394_5_gram4_left_eq box11394_5_gram4_right_eq box11394_5_gram5_checked box11394_5_gram10_checked

def box11394_5_gram2 : Tree 12 := .split 0 0x0 5 11 (-137788753570100) box11394_5_gram3 box11394_5_gram4
private theorem box11394_5_gram2_checked : box11394_5_gram2.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box11394_5_gram2_run box11394_5_gram2_left_eq box11394_5_gram2_right_eq box11394_5_gram3_checked box11394_5_gram4_checked

private def box11394_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram1_right.bind (run row11394Orientation.signs 19 0xa48343a2a372a342324121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a475))).map Grid.toRows)
private def box11394_5_gram11_run0 : Option (Grid 12) := box11394_5_gram11_run0Rows.map Grid.ofRows
private theorem box11394_5_gram11_run0_eq : (box11394_5_gram1_right.bind (run row11394Orientation.signs 19 0xa48343a2a372a342324121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a475)) = box11394_5_gram11_run0 := by decide +kernel

private theorem box11394_5_gram11_run : box11394_5_gram1_right.bind (run row11394Orientation.signs 19 0xa48343a2a372a342324121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a475) = box11394_5_gram11_run0 :=
  box11394_5_gram11_run0_eq

def box11394_5_gram11 : Tree 12 := .close 19 0xa48343a2a372a342324121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a475
private theorem box11394_5_gram11_checked : box11394_5_gram11.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box11394_5_gram11_run (by decide +kernel)

def box11394_5_gram1 : Tree 12 := .split 3 0xa5b874b5b154 5 10 (84190386067053) box11394_5_gram2 box11394_5_gram11
private theorem box11394_5_gram1_checked : box11394_5_gram1.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box11394_5_gram1_run box11394_5_gram1_left_eq box11394_5_gram1_right_eq box11394_5_gram2_checked box11394_5_gram11_checked

private theorem box11394_5_gram12_run : box11394_5_gram0_right.bind (run row11394Orientation.signs 0 0x0) = box11394_5_gram0_right :=
  run_from_zero row11394Orientation.signs 0 box11394_5_gram0_right

private def box11394_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram0_right 0 0 5 10 (98070421340651) false).map Grid.toRows)
private def box11394_5_gram12_left : Option (Grid 12) := box11394_5_gram12_leftRows.map Grid.ofRows
private theorem box11394_5_gram12_left_eq : splitChild? row11394Orientation.signs box11394_5_gram0_right 0 0 5 10 (98070421340651) false = box11394_5_gram12_left := by decide +kernel

private def box11394_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram0_right 0 0 5 10 (98070421340651) true).map Grid.toRows)
private def box11394_5_gram12_right : Option (Grid 12) := box11394_5_gram12_rightRows.map Grid.ofRows
private theorem box11394_5_gram12_right_eq : splitChild? row11394Orientation.signs box11394_5_gram0_right 0 0 5 10 (98070421340651) true = box11394_5_gram12_right := by decide +kernel

private theorem box11394_5_gram13_run : box11394_5_gram12_left.bind (run row11394Orientation.signs 0 0x0) = box11394_5_gram12_left :=
  run_from_zero row11394Orientation.signs 0 box11394_5_gram12_left

private def box11394_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram12_left 0 0 5 11 (-58585287348491) false).map Grid.toRows)
private def box11394_5_gram13_left : Option (Grid 12) := box11394_5_gram13_leftRows.map Grid.ofRows
private theorem box11394_5_gram13_left_eq : splitChild? row11394Orientation.signs box11394_5_gram12_left 0 0 5 11 (-58585287348491) false = box11394_5_gram13_left := by decide +kernel

private def box11394_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram12_left 0 0 5 11 (-58585287348491) true).map Grid.toRows)
private def box11394_5_gram13_right : Option (Grid 12) := box11394_5_gram13_rightRows.map Grid.ofRows
private theorem box11394_5_gram13_right_eq : splitChild? row11394Orientation.signs box11394_5_gram12_left 0 0 5 11 (-58585287348491) true = box11394_5_gram13_right := by decide +kernel

private theorem box11394_5_gram14_run : box11394_5_gram13_left.bind (run row11394Orientation.signs 0 0x0) = box11394_5_gram13_left :=
  run_from_zero row11394Orientation.signs 0 box11394_5_gram13_left

private def box11394_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram13_left 0 0 5 10 (58526987789168) false).map Grid.toRows)
private def box11394_5_gram14_left : Option (Grid 12) := box11394_5_gram14_leftRows.map Grid.ofRows
private theorem box11394_5_gram14_left_eq : splitChild? row11394Orientation.signs box11394_5_gram13_left 0 0 5 10 (58526987789168) false = box11394_5_gram14_left := by decide +kernel

private def box11394_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram13_left 0 0 5 10 (58526987789168) true).map Grid.toRows)
private def box11394_5_gram14_right : Option (Grid 12) := box11394_5_gram14_rightRows.map Grid.ofRows
private theorem box11394_5_gram14_right_eq : splitChild? row11394Orientation.signs box11394_5_gram13_left 0 0 5 10 (58526987789168) true = box11394_5_gram14_right := by decide +kernel

private theorem box11394_5_gram15_run : box11394_5_gram14_left.bind (run row11394Orientation.signs 0 0x0) = box11394_5_gram14_left :=
  run_from_zero row11394Orientation.signs 0 box11394_5_gram14_left

private def box11394_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram14_left 0 0 5 11 (-78386153903893) false).map Grid.toRows)
private def box11394_5_gram15_left : Option (Grid 12) := box11394_5_gram15_leftRows.map Grid.ofRows
private theorem box11394_5_gram15_left_eq : splitChild? row11394Orientation.signs box11394_5_gram14_left 0 0 5 11 (-78386153903893) false = box11394_5_gram15_left := by decide +kernel

private def box11394_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram14_left 0 0 5 11 (-78386153903893) true).map Grid.toRows)
private def box11394_5_gram15_right : Option (Grid 12) := box11394_5_gram15_rightRows.map Grid.ofRows
private theorem box11394_5_gram15_right_eq : splitChild? row11394Orientation.signs box11394_5_gram14_left 0 0 5 11 (-78386153903893) true = box11394_5_gram15_right := by decide +kernel

private def box11394_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram15_left.bind (run row11394Orientation.signs 2 0x65ba74b5))).map Grid.toRows)
private def box11394_5_gram16_run0 : Option (Grid 12) := box11394_5_gram16_run0Rows.map Grid.ofRows
private theorem box11394_5_gram16_run0_eq : (box11394_5_gram15_left.bind (run row11394Orientation.signs 2 0x65ba74b5)) = box11394_5_gram16_run0 := by decide +kernel

private theorem box11394_5_gram16_run : box11394_5_gram15_left.bind (run row11394Orientation.signs 2 0x65ba74b5) = box11394_5_gram16_run0 :=
  box11394_5_gram16_run0_eq

private def box11394_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram16_run0 0 0 5 10 (38755271013427) false).map Grid.toRows)
private def box11394_5_gram16_left : Option (Grid 12) := box11394_5_gram16_leftRows.map Grid.ofRows
private theorem box11394_5_gram16_left_eq : splitChild? row11394Orientation.signs box11394_5_gram16_run0 0 0 5 10 (38755271013427) false = box11394_5_gram16_left := by decide +kernel

private def box11394_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram16_run0 0 0 5 10 (38755271013427) true).map Grid.toRows)
private def box11394_5_gram16_right : Option (Grid 12) := box11394_5_gram16_rightRows.map Grid.ofRows
private theorem box11394_5_gram16_right_eq : splitChild? row11394Orientation.signs box11394_5_gram16_run0 0 0 5 10 (38755271013427) true = box11394_5_gram16_right := by decide +kernel

private def box11394_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram16_left.bind (run row11394Orientation.signs 13 0x908598649564645295ba65ba64baa4b964b9b4a942a786a5a485))).map Grid.toRows)
private def box11394_5_gram17_run0 : Option (Grid 12) := box11394_5_gram17_run0Rows.map Grid.ofRows
private theorem box11394_5_gram17_run0_eq : (box11394_5_gram16_left.bind (run row11394Orientation.signs 13 0x908598649564645295ba65ba64baa4b964b9b4a942a786a5a485)) = box11394_5_gram17_run0 := by decide +kernel

private theorem box11394_5_gram17_run : box11394_5_gram16_left.bind (run row11394Orientation.signs 13 0x908598649564645295ba65ba64baa4b964b9b4a942a786a5a485) = box11394_5_gram17_run0 :=
  box11394_5_gram17_run0_eq

def box11394_5_gram17 : Tree 12 := .close 13 0x908598649564645295ba65ba64baa4b964b9b4a942a786a5a485
private theorem box11394_5_gram17_checked : box11394_5_gram17.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box11394_5_gram17_run (by decide +kernel)

private def box11394_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram16_right.bind (run row11394Orientation.signs 26 0xa2b9b2a992a7b296a296b2769254769292ba42a797b574b576a5b2a592a5b495a265925495ba65ba42a7a2b6b276a7b576a574a5))).map Grid.toRows)
private def box11394_5_gram18_run0 : Option (Grid 12) := box11394_5_gram18_run0Rows.map Grid.ofRows
private theorem box11394_5_gram18_run0_eq : (box11394_5_gram16_right.bind (run row11394Orientation.signs 26 0xa2b9b2a992a7b296a296b2769254769292ba42a797b574b576a5b2a592a5b495a265925495ba65ba42a7a2b6b276a7b576a574a5)) = box11394_5_gram18_run0 := by decide +kernel

private theorem box11394_5_gram18_run : box11394_5_gram16_right.bind (run row11394Orientation.signs 26 0xa2b9b2a992a7b296a296b2769254769292ba42a797b574b576a5b2a592a5b495a265925495ba65ba42a7a2b6b276a7b576a574a5) = box11394_5_gram18_run0 :=
  box11394_5_gram18_run0_eq

def box11394_5_gram18 : Tree 12 := .close 26 0xa2b9b2a992a7b296a296b2769254769292ba42a797b574b576a5b2a592a5b495a265925495ba65ba42a7a2b6b276a7b576a574a5
private theorem box11394_5_gram18_checked : box11394_5_gram18.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box11394_5_gram18_run (by decide +kernel)

def box11394_5_gram16 : Tree 12 := .split 2 0x65ba74b5 5 10 (38755271013427) box11394_5_gram17 box11394_5_gram18
private theorem box11394_5_gram16_checked : box11394_5_gram16.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box11394_5_gram16_run box11394_5_gram16_left_eq box11394_5_gram16_right_eq box11394_5_gram17_checked box11394_5_gram18_checked

private def box11394_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram15_right.bind (run row11394Orientation.signs 2 0x95ba65ba))).map Grid.toRows)
private def box11394_5_gram19_run0 : Option (Grid 12) := box11394_5_gram19_run0Rows.map Grid.ofRows
private theorem box11394_5_gram19_run0_eq : (box11394_5_gram15_right.bind (run row11394Orientation.signs 2 0x95ba65ba)) = box11394_5_gram19_run0 := by decide +kernel

private theorem box11394_5_gram19_run : box11394_5_gram15_right.bind (run row11394Orientation.signs 2 0x95ba65ba) = box11394_5_gram19_run0 :=
  box11394_5_gram19_run0_eq

private def box11394_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram19_run0 0 0 5 10 (38755271013427) false).map Grid.toRows)
private def box11394_5_gram19_left : Option (Grid 12) := box11394_5_gram19_leftRows.map Grid.ofRows
private theorem box11394_5_gram19_left_eq : splitChild? row11394Orientation.signs box11394_5_gram19_run0 0 0 5 10 (38755271013427) false = box11394_5_gram19_left := by decide +kernel

private def box11394_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram19_run0 0 0 5 10 (38755271013427) true).map Grid.toRows)
private def box11394_5_gram19_right : Option (Grid 12) := box11394_5_gram19_rightRows.map Grid.ofRows
private theorem box11394_5_gram19_right_eq : splitChild? row11394Orientation.signs box11394_5_gram19_run0 0 0 5 10 (38755271013427) true = box11394_5_gram19_right := by decide +kernel

private def box11394_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram19_left.bind (run row11394Orientation.signs 16 0x9864645298ba65ba64baa4b964b942b8b49898a6b276b8a598a586a576a582a5))).map Grid.toRows)
private def box11394_5_gram20_run0 : Option (Grid 12) := box11394_5_gram20_run0Rows.map Grid.ofRows
private theorem box11394_5_gram20_run0_eq : (box11394_5_gram19_left.bind (run row11394Orientation.signs 16 0x9864645298ba65ba64baa4b964b942b8b49898a6b276b8a598a586a576a582a5)) = box11394_5_gram20_run0 := by decide +kernel

private theorem box11394_5_gram20_run : box11394_5_gram19_left.bind (run row11394Orientation.signs 16 0x9864645298ba65ba64baa4b964b942b8b49898a6b276b8a598a586a576a582a5) = box11394_5_gram20_run0 :=
  box11394_5_gram20_run0_eq

def box11394_5_gram20 : Tree 12 := .close 16 0x9864645298ba65ba64baa4b964b942b8b49898a6b276b8a598a586a576a582a5
private theorem box11394_5_gram20_checked : box11394_5_gram20.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box11394_5_gram20_run (by decide +kernel)

private def box11394_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram19_right.bind (run row11394Orientation.signs 30 0x7296928676a582a572a58295a2658694659495849864976495649254645264ba76b9a4b942a798a697b574b564b598a586a576a5b495a26595ba65ba))).map Grid.toRows)
private def box11394_5_gram21_run0 : Option (Grid 12) := box11394_5_gram21_run0Rows.map Grid.ofRows
private theorem box11394_5_gram21_run0_eq : (box11394_5_gram19_right.bind (run row11394Orientation.signs 30 0x7296928676a582a572a58295a2658694659495849864976495649254645264ba76b9a4b942a798a697b574b564b598a586a576a5b495a26595ba65ba)) = box11394_5_gram21_run0 := by decide +kernel

private theorem box11394_5_gram21_run : box11394_5_gram19_right.bind (run row11394Orientation.signs 30 0x7296928676a582a572a58295a2658694659495849864976495649254645264ba76b9a4b942a798a697b574b564b598a586a576a5b495a26595ba65ba) = box11394_5_gram21_run0 :=
  box11394_5_gram21_run0_eq

def box11394_5_gram21 : Tree 12 := .close 30 0x7296928676a582a572a58295a2658694659495849864976495649254645264ba76b9a4b942a798a697b574b564b598a586a576a5b495a26595ba65ba
private theorem box11394_5_gram21_checked : box11394_5_gram21.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box11394_5_gram21_run (by decide +kernel)

def box11394_5_gram19 : Tree 12 := .split 2 0x95ba65ba 5 10 (38755271013427) box11394_5_gram20 box11394_5_gram21
private theorem box11394_5_gram19_checked : box11394_5_gram19.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box11394_5_gram19_run box11394_5_gram19_left_eq box11394_5_gram19_right_eq box11394_5_gram20_checked box11394_5_gram21_checked

def box11394_5_gram15 : Tree 12 := .split 0 0x0 5 11 (-78386153903893) box11394_5_gram16 box11394_5_gram19
private theorem box11394_5_gram15_checked : box11394_5_gram15.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box11394_5_gram15_run box11394_5_gram15_left_eq box11394_5_gram15_right_eq box11394_5_gram16_checked box11394_5_gram19_checked

private def box11394_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram14_right.bind (run row11394Orientation.signs 1 0x74a5))).map Grid.toRows)
private def box11394_5_gram22_run0 : Option (Grid 12) := box11394_5_gram22_run0Rows.map Grid.ofRows
private theorem box11394_5_gram22_run0_eq : (box11394_5_gram14_right.bind (run row11394Orientation.signs 1 0x74a5)) = box11394_5_gram22_run0 := by decide +kernel

private theorem box11394_5_gram22_run : box11394_5_gram14_right.bind (run row11394Orientation.signs 1 0x74a5) = box11394_5_gram22_run0 :=
  box11394_5_gram22_run0_eq

private def box11394_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram22_run0 0 0 5 11 (-78386153903893) false).map Grid.toRows)
private def box11394_5_gram22_left : Option (Grid 12) := box11394_5_gram22_leftRows.map Grid.ofRows
private theorem box11394_5_gram22_left_eq : splitChild? row11394Orientation.signs box11394_5_gram22_run0 0 0 5 11 (-78386153903893) false = box11394_5_gram22_left := by decide +kernel

private def box11394_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram22_run0 0 0 5 11 (-78386153903893) true).map Grid.toRows)
private def box11394_5_gram22_right : Option (Grid 12) := box11394_5_gram22_rightRows.map Grid.ofRows
private theorem box11394_5_gram22_right_eq : splitChild? row11394Orientation.signs box11394_5_gram22_run0 0 0 5 11 (-78386153903893) true = box11394_5_gram22_right := by decide +kernel

private def box11394_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram22_left.bind (run row11394Orientation.signs 32 0xb4a942a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a942a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a982a53241403142a7a2b6b28582a5a475432042a7a2b674b5b285b4a982a5a47595ba74b582b5))).map Grid.toRows)
private def box11394_5_gram23_run0 : Option (Grid 12) := box11394_5_gram23_run0Rows.map Grid.ofRows
private theorem box11394_5_gram23_run0_eq : (box11394_5_gram22_left.bind (run row11394Orientation.signs 32 0xb4a942a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a942a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a982a53241403142a7a2b6b28582a5a475432042a7a2b674b5b285b4a982a5a47595ba74b582b5)) = box11394_5_gram23_run0 := by decide +kernel

private def box11394_5_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram23_run0.bind (run row11394Orientation.signs 20 0xb4a942a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a942a782a5a475))).map Grid.toRows)
private def box11394_5_gram23_run32 : Option (Grid 12) := box11394_5_gram23_run32Rows.map Grid.ofRows
private theorem box11394_5_gram23_run32_eq : (box11394_5_gram23_run0.bind (run row11394Orientation.signs 20 0xb4a942a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a942a782a5a475)) = box11394_5_gram23_run32 := by decide +kernel

private theorem box11394_5_gram23_run : box11394_5_gram22_left.bind (run row11394Orientation.signs 52 0xb4a942a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a942a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a982a53241403142a7a2b6b28582a5a475432042a7a2b674b5b285b4a982a5a47595ba74b582b5) = box11394_5_gram23_run32 :=
  run_from_eq row11394Orientation.signs 32 20 0xb4a942a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a942a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a982a53241403142a7a2b6b28582a5a475432042a7a2b674b5b285b4a982a5a47595ba74b582b5 box11394_5_gram23_run0_eq (box11394_5_gram23_run32_eq)

private def box11394_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram23_run32 0 0 5 10 (78298704564909) false).map Grid.toRows)
private def box11394_5_gram23_left : Option (Grid 12) := box11394_5_gram23_leftRows.map Grid.ofRows
private theorem box11394_5_gram23_left_eq : splitChild? row11394Orientation.signs box11394_5_gram23_run32 0 0 5 10 (78298704564909) false = box11394_5_gram23_left := by decide +kernel

private def box11394_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram23_run32 0 0 5 10 (78298704564909) true).map Grid.toRows)
private def box11394_5_gram23_right : Option (Grid 12) := box11394_5_gram23_rightRows.map Grid.ofRows
private theorem box11394_5_gram23_right_eq : splitChild? row11394Orientation.signs box11394_5_gram23_run32 0 0 5 10 (78298704564909) true = box11394_5_gram23_right := by decide +kernel

private def box11394_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram23_left.bind (run row11394Orientation.signs 32 0x72a992a7a29797b6a2b6b296b285769492546452421042a7a29682a59254403121304320421042a792b6a296b285a47564759254324140312130432042a792b6a29674b582a5b28592543241403121304320b4a942a7a2b692b697b576a582a5b285a475324140312130432095ba65ba42a7a2b6a7b574b5b8a574a582a5b2853241403121304320))).map Grid.toRows)
private def box11394_5_gram24_run0 : Option (Grid 12) := box11394_5_gram24_run0Rows.map Grid.ofRows
private theorem box11394_5_gram24_run0_eq : (box11394_5_gram23_left.bind (run row11394Orientation.signs 32 0x72a992a7a29797b6a2b6b296b285769492546452421042a7a29682a59254403121304320421042a792b6a296b285a47564759254324140312130432042a792b6a29674b582a5b28592543241403121304320b4a942a7a2b692b697b576a582a5b285a475324140312130432095ba65ba42a7a2b6a7b574b5b8a574a582a5b2853241403121304320)) = box11394_5_gram24_run0 := by decide +kernel

private def box11394_5_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram24_run0.bind (run row11394Orientation.signs 32 0x72a992a7a29797b6a2b6b296b285769492546452421042a7a29682a59254403121304320421042a792b6a296b285a47564759254324140312130432042a792b6a29674b582a5b285))).map Grid.toRows)
private def box11394_5_gram24_run32 : Option (Grid 12) := box11394_5_gram24_run32Rows.map Grid.ofRows
private theorem box11394_5_gram24_run32_eq : (box11394_5_gram24_run0.bind (run row11394Orientation.signs 32 0x72a992a7a29797b6a2b6b296b285769492546452421042a7a29682a59254403121304320421042a792b6a296b285a47564759254324140312130432042a792b6a29674b582a5b285)) = box11394_5_gram24_run32 := by decide +kernel

private def box11394_5_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram24_run32.bind (run row11394Orientation.signs 4 0x72a992a7a29797b6))).map Grid.toRows)
private def box11394_5_gram24_run64 : Option (Grid 12) := box11394_5_gram24_run64Rows.map Grid.ofRows
private theorem box11394_5_gram24_run64_eq : (box11394_5_gram24_run32.bind (run row11394Orientation.signs 4 0x72a992a7a29797b6)) = box11394_5_gram24_run64 := by decide +kernel

private theorem box11394_5_gram24_run : box11394_5_gram23_left.bind (run row11394Orientation.signs 68 0x72a992a7a29797b6a2b6b296b285769492546452421042a7a29682a59254403121304320421042a792b6a296b285a47564759254324140312130432042a792b6a29674b582a5b28592543241403121304320b4a942a7a2b692b697b576a582a5b285a475324140312130432095ba65ba42a7a2b6a7b574b5b8a574a582a5b2853241403121304320) = box11394_5_gram24_run64 :=
  run_from_eq row11394Orientation.signs 32 36 0x72a992a7a29797b6a2b6b296b285769492546452421042a7a29682a59254403121304320421042a792b6a296b285a47564759254324140312130432042a792b6a29674b582a5b28592543241403121304320b4a942a7a2b692b697b576a582a5b285a475324140312130432095ba65ba42a7a2b6a7b574b5b8a574a582a5b2853241403121304320 box11394_5_gram24_run0_eq (run_from_eq row11394Orientation.signs 32 4 0x72a992a7a29797b6a2b6b296b285769492546452421042a7a29682a59254403121304320421042a792b6a296b285a47564759254324140312130432042a792b6a29674b582a5b285 box11394_5_gram24_run32_eq (box11394_5_gram24_run64_eq))

def box11394_5_gram24 : Tree 12 := .close 68 0x72a992a7a29797b6a2b6b296b285769492546452421042a7a29682a59254403121304320421042a792b6a296b285a47564759254324140312130432042a792b6a29674b582a5b28592543241403121304320b4a942a7a2b692b697b576a582a5b285a475324140312130432095ba65ba42a7a2b6a7b574b5b8a574a582a5b2853241403121304320
private theorem box11394_5_gram24_checked : box11394_5_gram24.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box11394_5_gram24_run (by decide +kernel)

private def box11394_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram23_right.bind (run row11394Orientation.signs 32 0xb18686a56195916551b486a4b194619495648143b182a472b1726172b45264529152615221304320321095ba65ba64ba92baa4b9b4a964a942b821b851a7a2b692b6b2a6a2b5b8a5b4a574a582a5b1a5a4759254b1548143a172))).map Grid.toRows)
private def box11394_5_gram25_run0 : Option (Grid 12) := box11394_5_gram25_run0Rows.map Grid.ofRows
private theorem box11394_5_gram25_run0_eq : (box11394_5_gram23_right.bind (run row11394Orientation.signs 32 0xb18686a56195916551b486a4b194619495648143b182a472b1726172b45264529152615221304320321095ba65ba64ba92baa4b9b4a964a942b821b851a7a2b692b6b2a6a2b5b8a5b4a574a582a5b1a5a4759254b1548143a172)) = box11394_5_gram25_run0 := by decide +kernel

private def box11394_5_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram25_run0.bind (run row11394Orientation.signs 13 0xb18686a56195916551b486a4b194619495648143b182a472b172))).map Grid.toRows)
private def box11394_5_gram25_run32 : Option (Grid 12) := box11394_5_gram25_run32Rows.map Grid.ofRows
private theorem box11394_5_gram25_run32_eq : (box11394_5_gram25_run0.bind (run row11394Orientation.signs 13 0xb18686a56195916551b486a4b194619495648143b182a472b172)) = box11394_5_gram25_run32 := by decide +kernel

private theorem box11394_5_gram25_run : box11394_5_gram23_right.bind (run row11394Orientation.signs 45 0xb18686a56195916551b486a4b194619495648143b182a472b1726172b45264529152615221304320321095ba65ba64ba92baa4b9b4a964a942b821b851a7a2b692b6b2a6a2b5b8a5b4a574a582a5b1a5a4759254b1548143a172) = box11394_5_gram25_run32 :=
  run_from_eq row11394Orientation.signs 32 13 0xb18686a56195916551b486a4b194619495648143b182a472b1726172b45264529152615221304320321095ba65ba64ba92baa4b9b4a964a942b821b851a7a2b692b6b2a6a2b5b8a5b4a574a582a5b1a5a4759254b1548143a172 box11394_5_gram25_run0_eq (box11394_5_gram25_run32_eq)

def box11394_5_gram25 : Tree 12 := .close 45 0xb18686a56195916551b486a4b194619495648143b182a472b1726172b45264529152615221304320321095ba65ba64ba92baa4b9b4a964a942b821b851a7a2b692b6b2a6a2b5b8a5b4a574a582a5b1a5a4759254b1548143a172
private theorem box11394_5_gram25_checked : box11394_5_gram25.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box11394_5_gram25_run (by decide +kernel)

def box11394_5_gram23 : Tree 12 := .split 52 0xb4a942a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a942a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a982a53241403142a7a2b6b28582a5a475432042a7a2b674b5b285b4a982a5a47595ba74b582b5 5 10 (78298704564909) box11394_5_gram24 box11394_5_gram25
private theorem box11394_5_gram23_checked : box11394_5_gram23.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box11394_5_gram23_run box11394_5_gram23_left_eq box11394_5_gram23_right_eq box11394_5_gram24_checked box11394_5_gram25_checked

private def box11394_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram22_right.bind (run row11394Orientation.signs 2 0x74b582b5))).map Grid.toRows)
private def box11394_5_gram26_run0 : Option (Grid 12) := box11394_5_gram26_run0Rows.map Grid.ofRows
private theorem box11394_5_gram26_run0_eq : (box11394_5_gram22_right.bind (run row11394Orientation.signs 2 0x74b582b5)) = box11394_5_gram26_run0 := by decide +kernel

private theorem box11394_5_gram26_run : box11394_5_gram22_right.bind (run row11394Orientation.signs 2 0x74b582b5) = box11394_5_gram26_run0 :=
  box11394_5_gram26_run0_eq

private def box11394_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram26_run0 0 0 5 10 (78298704564909) false).map Grid.toRows)
private def box11394_5_gram26_left : Option (Grid 12) := box11394_5_gram26_leftRows.map Grid.ofRows
private theorem box11394_5_gram26_left_eq : splitChild? row11394Orientation.signs box11394_5_gram26_run0 0 0 5 10 (78298704564909) false = box11394_5_gram26_left := by decide +kernel

private def box11394_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram26_run0 0 0 5 10 (78298704564909) true).map Grid.toRows)
private def box11394_5_gram26_right : Option (Grid 12) := box11394_5_gram26_rightRows.map Grid.ofRows
private theorem box11394_5_gram26_right_eq : splitChild? row11394Orientation.signs box11394_5_gram26_run0 0 0 5 10 (78298704564909) true = box11394_5_gram26_right := by decide +kernel

private def box11394_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram26_left.bind (run row11394Orientation.signs 20 0x965292baa2b9b2a992b8b296a2969285925442b898a6b27686a576a582a5b495a265985495ba65ba))).map Grid.toRows)
private def box11394_5_gram27_run0 : Option (Grid 12) := box11394_5_gram27_run0Rows.map Grid.ofRows
private theorem box11394_5_gram27_run0_eq : (box11394_5_gram26_left.bind (run row11394Orientation.signs 20 0x965292baa2b9b2a992b8b296a2969285925442b898a6b27686a576a582a5b495a265985495ba65ba)) = box11394_5_gram27_run0 := by decide +kernel

private theorem box11394_5_gram27_run : box11394_5_gram26_left.bind (run row11394Orientation.signs 20 0x965292baa2b9b2a992b8b296a2969285925442b898a6b27686a576a582a5b495a265985495ba65ba) = box11394_5_gram27_run0 :=
  box11394_5_gram27_run0_eq

def box11394_5_gram27 : Tree 12 := .close 20 0x965292baa2b9b2a992b8b296a2969285925442b898a6b27686a576a582a5b495a265985495ba65ba
private theorem box11394_5_gram27_checked : box11394_5_gram27.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram26_left = true :=
  Tree.checkToFrom_close_eq box11394_5_gram27_run (by decide +kernel)

private def box11394_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram26_right.bind (run row11394Orientation.signs 23 0x72a9a29692869285986292b6b28682a5a296925442b8a2b692b6b28698b597b586a595ba65bab4a9b8a582a5a475))).map Grid.toRows)
private def box11394_5_gram28_run0 : Option (Grid 12) := box11394_5_gram28_run0Rows.map Grid.ofRows
private theorem box11394_5_gram28_run0_eq : (box11394_5_gram26_right.bind (run row11394Orientation.signs 23 0x72a9a29692869285986292b6b28682a5a296925442b8a2b692b6b28698b597b586a595ba65bab4a9b8a582a5a475)) = box11394_5_gram28_run0 := by decide +kernel

private theorem box11394_5_gram28_run : box11394_5_gram26_right.bind (run row11394Orientation.signs 23 0x72a9a29692869285986292b6b28682a5a296925442b8a2b692b6b28698b597b586a595ba65bab4a9b8a582a5a475) = box11394_5_gram28_run0 :=
  box11394_5_gram28_run0_eq

def box11394_5_gram28 : Tree 12 := .close 23 0x72a9a29692869285986292b6b28682a5a296925442b8a2b692b6b28698b597b586a595ba65bab4a9b8a582a5a475
private theorem box11394_5_gram28_checked : box11394_5_gram28.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram26_right = true :=
  Tree.checkToFrom_close_eq box11394_5_gram28_run (by decide +kernel)

def box11394_5_gram26 : Tree 12 := .split 2 0x74b582b5 5 10 (78298704564909) box11394_5_gram27 box11394_5_gram28
private theorem box11394_5_gram26_checked : box11394_5_gram26.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram22_right = true :=
  Tree.checkToFrom_split_eq box11394_5_gram26_run box11394_5_gram26_left_eq box11394_5_gram26_right_eq box11394_5_gram27_checked box11394_5_gram28_checked

def box11394_5_gram22 : Tree 12 := .split 1 0x74a5 5 11 (-78386153903893) box11394_5_gram23 box11394_5_gram26
private theorem box11394_5_gram22_checked : box11394_5_gram22.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram14_right = true :=
  Tree.checkToFrom_split_eq box11394_5_gram22_run box11394_5_gram22_left_eq box11394_5_gram22_right_eq box11394_5_gram23_checked box11394_5_gram26_checked

def box11394_5_gram14 : Tree 12 := .split 0 0x0 5 10 (58526987789168) box11394_5_gram15 box11394_5_gram22
private theorem box11394_5_gram14_checked : box11394_5_gram14.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box11394_5_gram14_run box11394_5_gram14_left_eq box11394_5_gram14_right_eq box11394_5_gram15_checked box11394_5_gram22_checked

private theorem box11394_5_gram29_run : box11394_5_gram13_right.bind (run row11394Orientation.signs 0 0x0) = box11394_5_gram13_right :=
  run_from_zero row11394Orientation.signs 0 box11394_5_gram13_right

private def box11394_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram13_right 0 0 5 10 (58526987789168) false).map Grid.toRows)
private def box11394_5_gram29_left : Option (Grid 12) := box11394_5_gram29_leftRows.map Grid.ofRows
private theorem box11394_5_gram29_left_eq : splitChild? row11394Orientation.signs box11394_5_gram13_right 0 0 5 10 (58526987789168) false = box11394_5_gram29_left := by decide +kernel

private def box11394_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram13_right 0 0 5 10 (58526987789168) true).map Grid.toRows)
private def box11394_5_gram29_right : Option (Grid 12) := box11394_5_gram29_rightRows.map Grid.ofRows
private theorem box11394_5_gram29_right_eq : splitChild? row11394Orientation.signs box11394_5_gram13_right 0 0 5 10 (58526987789168) true = box11394_5_gram29_right := by decide +kernel

private def box11394_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram29_left.bind (run row11394Orientation.signs 32 0x64a9a498a4b698a6b496849686949864645242baa4b9b4a96498a2b698a6b2a6a4b586a5b2a565a264baa4b9b4a9a2b6a4b5b2a5a4b964b9b4a9a2b6b276a4b5b2a5a4b9b4a9a276a4b576b9a4b9b49898a698b597b586a576a565a295ba65ba))).map Grid.toRows)
private def box11394_5_gram30_run0 : Option (Grid 12) := box11394_5_gram30_run0Rows.map Grid.ofRows
private theorem box11394_5_gram30_run0_eq : (box11394_5_gram29_left.bind (run row11394Orientation.signs 32 0x64a9a498a4b698a6b496849686949864645242baa4b9b4a96498a2b698a6b2a6a4b586a5b2a565a264baa4b9b4a9a2b6a4b5b2a5a4b964b9b4a9a2b6b276a4b5b2a5a4b9b4a9a276a4b576b9a4b9b49898a698b597b586a576a565a295ba65ba)) = box11394_5_gram30_run0 := by decide +kernel

private def box11394_5_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram30_run0.bind (run row11394Orientation.signs 16 0x64a9a498a4b698a6b496849686949864645242baa4b9b4a96498a2b698a6b2a6))).map Grid.toRows)
private def box11394_5_gram30_run32 : Option (Grid 12) := box11394_5_gram30_run32Rows.map Grid.ofRows
private theorem box11394_5_gram30_run32_eq : (box11394_5_gram30_run0.bind (run row11394Orientation.signs 16 0x64a9a498a4b698a6b496849686949864645242baa4b9b4a96498a2b698a6b2a6)) = box11394_5_gram30_run32 := by decide +kernel

private theorem box11394_5_gram30_run : box11394_5_gram29_left.bind (run row11394Orientation.signs 48 0x64a9a498a4b698a6b496849686949864645242baa4b9b4a96498a2b698a6b2a6a4b586a5b2a565a264baa4b9b4a9a2b6a4b5b2a5a4b964b9b4a9a2b6b276a4b5b2a5a4b9b4a9a276a4b576b9a4b9b49898a698b597b586a576a565a295ba65ba) = box11394_5_gram30_run32 :=
  run_from_eq row11394Orientation.signs 32 16 0x64a9a498a4b698a6b496849686949864645242baa4b9b4a96498a2b698a6b2a6a4b586a5b2a565a264baa4b9b4a9a2b6a4b5b2a5a4b964b9b4a9a2b6b276a4b5b2a5a4b9b4a9a276a4b576b9a4b9b49898a698b597b586a576a565a295ba65ba box11394_5_gram30_run0_eq (box11394_5_gram30_run32_eq)

def box11394_5_gram30 : Tree 12 := .close 48 0x64a9a498a4b698a6b496849686949864645242baa4b9b4a96498a2b698a6b2a6a4b586a5b2a565a264baa4b9b4a9a2b6a4b5b2a5a4b964b9b4a9a2b6b276a4b5b2a5a4b9b4a9a276a4b576b9a4b9b49898a698b597b586a576a565a295ba65ba
private theorem box11394_5_gram30_checked : box11394_5_gram30.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box11394_5_gram30_run (by decide +kernel)

private def box11394_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram29_right.bind (run row11394Orientation.signs 2 0x65ba82a5))).map Grid.toRows)
private def box11394_5_gram31_run0 : Option (Grid 12) := box11394_5_gram31_run0Rows.map Grid.ofRows
private theorem box11394_5_gram31_run0_eq : (box11394_5_gram29_right.bind (run row11394Orientation.signs 2 0x65ba82a5)) = box11394_5_gram31_run0 := by decide +kernel

private theorem box11394_5_gram31_run : box11394_5_gram29_right.bind (run row11394Orientation.signs 2 0x65ba82a5) = box11394_5_gram31_run0 :=
  box11394_5_gram31_run0_eq

private def box11394_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram31_run0 0 0 5 11 (-38784420793089) false).map Grid.toRows)
private def box11394_5_gram31_left : Option (Grid 12) := box11394_5_gram31_leftRows.map Grid.ofRows
private theorem box11394_5_gram31_left_eq : splitChild? row11394Orientation.signs box11394_5_gram31_run0 0 0 5 11 (-38784420793089) false = box11394_5_gram31_left := by decide +kernel

private def box11394_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram31_run0 0 0 5 11 (-38784420793089) true).map Grid.toRows)
private def box11394_5_gram31_right : Option (Grid 12) := box11394_5_gram31_rightRows.map Grid.ofRows
private theorem box11394_5_gram31_right_eq : splitChild? row11394Orientation.signs box11394_5_gram31_run0 0 0 5 11 (-38784420793089) true = box11394_5_gram31_right := by decide +kernel

private def box11394_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram31_left.bind (run row11394Orientation.signs 6 0x8732a2b6b27687b576b582b5))).map Grid.toRows)
private def box11394_5_gram32_run0 : Option (Grid 12) := box11394_5_gram32_run0Rows.map Grid.ofRows
private theorem box11394_5_gram32_run0_eq : (box11394_5_gram31_left.bind (run row11394Orientation.signs 6 0x8732a2b6b27687b576b582b5)) = box11394_5_gram32_run0 := by decide +kernel

private theorem box11394_5_gram32_run : box11394_5_gram31_left.bind (run row11394Orientation.signs 6 0x8732a2b6b27687b576b582b5) = box11394_5_gram32_run0 :=
  box11394_5_gram32_run0_eq

private def box11394_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram32_run0 0 0 5 10 (78298704564909) false).map Grid.toRows)
private def box11394_5_gram32_left : Option (Grid 12) := box11394_5_gram32_leftRows.map Grid.ofRows
private theorem box11394_5_gram32_left_eq : splitChild? row11394Orientation.signs box11394_5_gram32_run0 0 0 5 10 (78298704564909) false = box11394_5_gram32_left := by decide +kernel

private def box11394_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram32_run0 0 0 5 10 (78298704564909) true).map Grid.toRows)
private def box11394_5_gram32_right : Option (Grid 12) := box11394_5_gram32_rightRows.map Grid.ofRows
private theorem box11394_5_gram32_right_eq : splitChild? row11394Orientation.signs box11394_5_gram32_run0 0 0 5 10 (78298704564909) true = box11394_5_gram32_right := by decide +kernel

private def box11394_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram32_left.bind (run row11394Orientation.signs 22 0x7065769497647692645264ba92ba76b9a4b942b8b2a697b574b564b592a582a5b495a265925495ba65ba42b8))).map Grid.toRows)
private def box11394_5_gram33_run0 : Option (Grid 12) := box11394_5_gram33_run0Rows.map Grid.ofRows
private theorem box11394_5_gram33_run0_eq : (box11394_5_gram32_left.bind (run row11394Orientation.signs 22 0x7065769497647692645264ba92ba76b9a4b942b8b2a697b574b564b592a582a5b495a265925495ba65ba42b8)) = box11394_5_gram33_run0 := by decide +kernel

private theorem box11394_5_gram33_run : box11394_5_gram32_left.bind (run row11394Orientation.signs 22 0x7065769497647692645264ba92ba76b9a4b942b8b2a697b574b564b592a582a5b495a265925495ba65ba42b8) = box11394_5_gram33_run0 :=
  box11394_5_gram33_run0_eq

def box11394_5_gram33 : Tree 12 := .close 22 0x7065769497647692645264ba92ba76b9a4b942b8b2a697b574b564b592a582a5b495a265925495ba65ba42b8
private theorem box11394_5_gram33_checked : box11394_5_gram33.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box11394_5_gram33_run (by decide +kernel)

private def box11394_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram32_right.bind (run row11394Orientation.signs 32 0x7165619491847692659281729862865264526152827187212130321092ba92b842b851a72187b29698b597b586a582a5b4959285a2659254a17295ba65ba42b8b8a582a5))).map Grid.toRows)
private def box11394_5_gram34_run0 : Option (Grid 12) := box11394_5_gram34_run0Rows.map Grid.ofRows
private theorem box11394_5_gram34_run0_eq : (box11394_5_gram32_right.bind (run row11394Orientation.signs 32 0x7165619491847692659281729862865264526152827187212130321092ba92b842b851a72187b29698b597b586a582a5b4959285a2659254a17295ba65ba42b8b8a582a5)) = box11394_5_gram34_run0 := by decide +kernel

private def box11394_5_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram34_run0.bind (run row11394Orientation.signs 2 0x71656194))).map Grid.toRows)
private def box11394_5_gram34_run32 : Option (Grid 12) := box11394_5_gram34_run32Rows.map Grid.ofRows
private theorem box11394_5_gram34_run32_eq : (box11394_5_gram34_run0.bind (run row11394Orientation.signs 2 0x71656194)) = box11394_5_gram34_run32 := by decide +kernel

private theorem box11394_5_gram34_run : box11394_5_gram32_right.bind (run row11394Orientation.signs 34 0x7165619491847692659281729862865264526152827187212130321092ba92b842b851a72187b29698b597b586a582a5b4959285a2659254a17295ba65ba42b8b8a582a5) = box11394_5_gram34_run32 :=
  run_from_eq row11394Orientation.signs 32 2 0x7165619491847692659281729862865264526152827187212130321092ba92b842b851a72187b29698b597b586a582a5b4959285a2659254a17295ba65ba42b8b8a582a5 box11394_5_gram34_run0_eq (box11394_5_gram34_run32_eq)

def box11394_5_gram34 : Tree 12 := .close 34 0x7165619491847692659281729862865264526152827187212130321092ba92b842b851a72187b29698b597b586a582a5b4959285a2659254a17295ba65ba42b8b8a582a5
private theorem box11394_5_gram34_checked : box11394_5_gram34.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box11394_5_gram34_run (by decide +kernel)

def box11394_5_gram32 : Tree 12 := .split 6 0x8732a2b6b27687b576b582b5 5 10 (78298704564909) box11394_5_gram33 box11394_5_gram34
private theorem box11394_5_gram32_checked : box11394_5_gram32.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram31_left = true :=
  Tree.checkToFrom_split_eq box11394_5_gram32_run box11394_5_gram32_left_eq box11394_5_gram32_right_eq box11394_5_gram33_checked box11394_5_gram34_checked

private def box11394_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram31_right.bind (run row11394Orientation.signs 30 0xb296b2769276b28592547692827187212130321092ba76b942b821b8b2a692a697b582a5b1a59254a17295ba42b8a2b6b27687b576b582b5b275b175))).map Grid.toRows)
private def box11394_5_gram35_run0 : Option (Grid 12) := box11394_5_gram35_run0Rows.map Grid.ofRows
private theorem box11394_5_gram35_run0_eq : (box11394_5_gram31_right.bind (run row11394Orientation.signs 30 0xb296b2769276b28592547692827187212130321092ba76b942b821b8b2a692a697b582a5b1a59254a17295ba42b8a2b6b27687b576b582b5b275b175)) = box11394_5_gram35_run0 := by decide +kernel

private theorem box11394_5_gram35_run : box11394_5_gram31_right.bind (run row11394Orientation.signs 30 0xb296b2769276b28592547692827187212130321092ba76b942b821b8b2a692a697b582a5b1a59254a17295ba42b8a2b6b27687b576b582b5b275b175) = box11394_5_gram35_run0 :=
  box11394_5_gram35_run0_eq

def box11394_5_gram35 : Tree 12 := .close 30 0xb296b2769276b28592547692827187212130321092ba76b942b821b8b2a692a697b582a5b1a59254a17295ba42b8a2b6b27687b576b582b5b275b175
private theorem box11394_5_gram35_checked : box11394_5_gram35.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram31_right = true :=
  Tree.checkToFrom_close_eq box11394_5_gram35_run (by decide +kernel)

def box11394_5_gram31 : Tree 12 := .split 2 0x65ba82a5 5 11 (-38784420793089) box11394_5_gram32 box11394_5_gram35
private theorem box11394_5_gram31_checked : box11394_5_gram31.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram29_right = true :=
  Tree.checkToFrom_split_eq box11394_5_gram31_run box11394_5_gram31_left_eq box11394_5_gram31_right_eq box11394_5_gram32_checked box11394_5_gram35_checked

def box11394_5_gram29 : Tree 12 := .split 0 0x0 5 10 (58526987789168) box11394_5_gram30 box11394_5_gram31
private theorem box11394_5_gram29_checked : box11394_5_gram29.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box11394_5_gram29_run box11394_5_gram29_left_eq box11394_5_gram29_right_eq box11394_5_gram30_checked box11394_5_gram31_checked

def box11394_5_gram13 : Tree 12 := .split 0 0x0 5 11 (-58585287348491) box11394_5_gram14 box11394_5_gram29
private theorem box11394_5_gram13_checked : box11394_5_gram13.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box11394_5_gram13_run box11394_5_gram13_left_eq box11394_5_gram13_right_eq box11394_5_gram14_checked box11394_5_gram29_checked

private def box11394_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram12_right.bind (run row11394Orientation.signs 3 0x875353a853a7))).map Grid.toRows)
private def box11394_5_gram36_run0 : Option (Grid 12) := box11394_5_gram36_run0Rows.map Grid.ofRows
private theorem box11394_5_gram36_run0_eq : (box11394_5_gram12_right.bind (run row11394Orientation.signs 3 0x875353a853a7)) = box11394_5_gram36_run0 := by decide +kernel

private theorem box11394_5_gram36_run : box11394_5_gram12_right.bind (run row11394Orientation.signs 3 0x875353a853a7) = box11394_5_gram36_run0 :=
  box11394_5_gram36_run0_eq

private def box11394_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram36_run0 0 0 5 11 (-58585287348491) false).map Grid.toRows)
private def box11394_5_gram36_left : Option (Grid 12) := box11394_5_gram36_leftRows.map Grid.ofRows
private theorem box11394_5_gram36_left_eq : splitChild? row11394Orientation.signs box11394_5_gram36_run0 0 0 5 11 (-58585287348491) false = box11394_5_gram36_left := by decide +kernel

private def box11394_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram36_run0 0 0 5 11 (-58585287348491) true).map Grid.toRows)
private def box11394_5_gram36_right : Option (Grid 12) := box11394_5_gram36_rightRows.map Grid.ofRows
private theorem box11394_5_gram36_right_eq : splitChild? row11394Orientation.signs box11394_5_gram36_run0 0 0 5 11 (-58585287348491) true = box11394_5_gram36_right := by decide +kernel

private def box11394_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram36_left.bind (run row11394Orientation.signs 24 0xb8212130321021b882a5a5b4b1948143b172b4524320b4a942a7a2b6b2a674b5b1a591a4a172a4b9a2b6b2a6a2b5b4a5))).map Grid.toRows)
private def box11394_5_gram37_run0 : Option (Grid 12) := box11394_5_gram37_run0Rows.map Grid.ofRows
private theorem box11394_5_gram37_run0_eq : (box11394_5_gram36_left.bind (run row11394Orientation.signs 24 0xb8212130321021b882a5a5b4b1948143b172b4524320b4a942a7a2b6b2a674b5b1a591a4a172a4b9a2b6b2a6a2b5b4a5)) = box11394_5_gram37_run0 := by decide +kernel

private theorem box11394_5_gram37_run : box11394_5_gram36_left.bind (run row11394Orientation.signs 24 0xb8212130321021b882a5a5b4b1948143b172b4524320b4a942a7a2b6b2a674b5b1a591a4a172a4b9a2b6b2a6a2b5b4a5) = box11394_5_gram37_run0 :=
  box11394_5_gram37_run0_eq

def box11394_5_gram37 : Tree 12 := .close 24 0xb8212130321021b882a5a5b4b1948143b172b4524320b4a942a7a2b6b2a674b5b1a591a4a172a4b9a2b6b2a6a2b5b4a5
private theorem box11394_5_gram37_checked : box11394_5_gram37.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram36_left = true :=
  Tree.checkToFrom_close_eq box11394_5_gram37_run (by decide +kernel)

private theorem box11394_5_gram38_run : box11394_5_gram36_right.bind (run row11394Orientation.signs 0 0x0) = box11394_5_gram36_right :=
  run_from_zero row11394Orientation.signs 0 box11394_5_gram36_right

private def box11394_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram36_right 0 0 5 10 (137579650775256) false).map Grid.toRows)
private def box11394_5_gram38_left : Option (Grid 12) := box11394_5_gram38_leftRows.map Grid.ofRows
private theorem box11394_5_gram38_left_eq : splitChild? row11394Orientation.signs box11394_5_gram36_right 0 0 5 10 (137579650775256) false = box11394_5_gram38_left := by decide +kernel

private def box11394_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram36_right 0 0 5 10 (137579650775256) true).map Grid.toRows)
private def box11394_5_gram38_right : Option (Grid 12) := box11394_5_gram38_rightRows.map Grid.ofRows
private theorem box11394_5_gram38_right_eq : splitChild? row11394Orientation.signs box11394_5_gram36_right 0 0 5 10 (137579650775256) true = box11394_5_gram38_right := by decide +kernel

private def box11394_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram38_left.bind (run row11394Orientation.signs 8 0xb175814351a7a1724381817265ba82a5))).map Grid.toRows)
private def box11394_5_gram39_run0 : Option (Grid 12) := box11394_5_gram39_run0Rows.map Grid.ofRows
private theorem box11394_5_gram39_run0_eq : (box11394_5_gram38_left.bind (run row11394Orientation.signs 8 0xb175814351a7a1724381817265ba82a5)) = box11394_5_gram39_run0 := by decide +kernel

private theorem box11394_5_gram39_run : box11394_5_gram38_left.bind (run row11394Orientation.signs 8 0xb175814351a7a1724381817265ba82a5) = box11394_5_gram39_run0 :=
  box11394_5_gram39_run0_eq

private def box11394_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram39_run0 0 0 5 11 (-38784420793089) false).map Grid.toRows)
private def box11394_5_gram39_left : Option (Grid 12) := box11394_5_gram39_leftRows.map Grid.ofRows
private theorem box11394_5_gram39_left_eq : splitChild? row11394Orientation.signs box11394_5_gram39_run0 0 0 5 11 (-38784420793089) false = box11394_5_gram39_left := by decide +kernel

private def box11394_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_5_gram39_run0 0 0 5 11 (-38784420793089) true).map Grid.toRows)
private def box11394_5_gram39_right : Option (Grid 12) := box11394_5_gram39_rightRows.map Grid.ofRows
private theorem box11394_5_gram39_right_eq : splitChild? row11394Orientation.signs box11394_5_gram39_run0 0 0 5 11 (-38784420793089) true = box11394_5_gram39_right := by decide +kernel

private def box11394_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram39_left.bind (run row11394Orientation.signs 31 0x312021b8b2a682a5b1a5a2858143a17281728271872121304320321042b821b8a2b6b2a682a5b1a5a285a17281728271213032102187a2b6b27687b576b5))).map Grid.toRows)
private def box11394_5_gram40_run0 : Option (Grid 12) := box11394_5_gram40_run0Rows.map Grid.ofRows
private theorem box11394_5_gram40_run0_eq : (box11394_5_gram39_left.bind (run row11394Orientation.signs 31 0x312021b8b2a682a5b1a5a2858143a17281728271872121304320321042b821b8a2b6b2a682a5b1a5a285a17281728271213032102187a2b6b27687b576b5)) = box11394_5_gram40_run0 := by decide +kernel

private theorem box11394_5_gram40_run : box11394_5_gram39_left.bind (run row11394Orientation.signs 31 0x312021b8b2a682a5b1a5a2858143a17281728271872121304320321042b821b8a2b6b2a682a5b1a5a285a17281728271213032102187a2b6b27687b576b5) = box11394_5_gram40_run0 :=
  box11394_5_gram40_run0_eq

def box11394_5_gram40 : Tree 12 := .close 31 0x312021b8b2a682a5b1a5a2858143a17281728271872121304320321042b821b8a2b6b2a682a5b1a5a285a17281728271213032102187a2b6b27687b576b5
private theorem box11394_5_gram40_checked : box11394_5_gram40.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram39_left = true :=
  Tree.checkToFrom_close_eq box11394_5_gram40_run (by decide +kernel)

private def box11394_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram39_right.bind (run row11394Orientation.signs 10 0xb2a6a28582718721213032102187a2b687b5b275))).map Grid.toRows)
private def box11394_5_gram41_run0 : Option (Grid 12) := box11394_5_gram41_run0Rows.map Grid.ofRows
private theorem box11394_5_gram41_run0_eq : (box11394_5_gram39_right.bind (run row11394Orientation.signs 10 0xb2a6a28582718721213032102187a2b687b5b275)) = box11394_5_gram41_run0 := by decide +kernel

private theorem box11394_5_gram41_run : box11394_5_gram39_right.bind (run row11394Orientation.signs 10 0xb2a6a28582718721213032102187a2b687b5b275) = box11394_5_gram41_run0 :=
  box11394_5_gram41_run0_eq

def box11394_5_gram41 : Tree 12 := .close 10 0xb2a6a28582718721213032102187a2b687b5b275
private theorem box11394_5_gram41_checked : box11394_5_gram41.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram39_right = true :=
  Tree.checkToFrom_close_eq box11394_5_gram41_run (by decide +kernel)

def box11394_5_gram39 : Tree 12 := .split 8 0xb175814351a7a1724381817265ba82a5 5 11 (-38784420793089) box11394_5_gram40 box11394_5_gram41
private theorem box11394_5_gram39_checked : box11394_5_gram39.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram38_left = true :=
  Tree.checkToFrom_split_eq box11394_5_gram39_run box11394_5_gram39_left_eq box11394_5_gram39_right_eq box11394_5_gram40_checked box11394_5_gram41_checked

private def box11394_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_5_gram38_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175))).map Grid.toRows)
private def box11394_5_gram42_run0 : Option (Grid 12) := box11394_5_gram42_run0Rows.map Grid.ofRows
private theorem box11394_5_gram42_run0_eq : (box11394_5_gram38_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175)) = box11394_5_gram42_run0 := by decide +kernel

private theorem box11394_5_gram42_run : box11394_5_gram38_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175) = box11394_5_gram42_run0 :=
  box11394_5_gram42_run0_eq

def box11394_5_gram42 : Tree 12 := .close 6 0x312021a7a2b6b2a6a275a175
private theorem box11394_5_gram42_checked : box11394_5_gram42.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram38_right = true :=
  Tree.checkToFrom_close_eq box11394_5_gram42_run (by decide +kernel)

def box11394_5_gram38 : Tree 12 := .split 0 0x0 5 10 (137579650775256) box11394_5_gram39 box11394_5_gram42
private theorem box11394_5_gram38_checked : box11394_5_gram38.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram36_right = true :=
  Tree.checkToFrom_split_eq box11394_5_gram38_run box11394_5_gram38_left_eq box11394_5_gram38_right_eq box11394_5_gram39_checked box11394_5_gram42_checked

def box11394_5_gram36 : Tree 12 := .split 3 0x875353a853a7 5 11 (-58585287348491) box11394_5_gram37 box11394_5_gram38
private theorem box11394_5_gram36_checked : box11394_5_gram36.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box11394_5_gram36_run box11394_5_gram36_left_eq box11394_5_gram36_right_eq box11394_5_gram37_checked box11394_5_gram38_checked

def box11394_5_gram12 : Tree 12 := .split 0 0x0 5 10 (98070421340651) box11394_5_gram13 box11394_5_gram36
private theorem box11394_5_gram12_checked : box11394_5_gram12.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box11394_5_gram12_run box11394_5_gram12_left_eq box11394_5_gram12_right_eq box11394_5_gram13_checked box11394_5_gram36_checked

def box11394_5_gram0 : Tree 12 := .split 25 0xb580a4b9b4a9a4b9b4a9b084a4b9b4a9a4b9b4a9213051a7a1724031327021304381a4b9a2b6b276a384a1738143b0724381 5 11 (-98187020459295) box11394_5_gram1 box11394_5_gram12
private theorem box11394_5_gram0_checked : box11394_5_gram0.checkToFrom row11394Orientation.signs (fun _ => false) box11394_5_start = true :=
  Tree.checkToFrom_split_eq box11394_5_gram0_run box11394_5_gram0_left_eq box11394_5_gram0_right_eq box11394_5_gram1_checked box11394_5_gram12_checked

def box11394_5 : CoherenceTree 12 := .box box11394_5_gram0

theorem box11394_5_checked : box11394_5.withAngles row11394Pattern row11394Orientation.signs row11394Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11394Pattern) (s := row11394Orientation.signs) (cuts := row11394Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box11394_5_gram0)
    box11394_5_start_eq box11394_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
