module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11394 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11394_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11394Pattern row11394Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box11394_9_start : Option (Grid 12) := box11394_9_startRows.map Grid.ofRows
private theorem box11394_9_start_eq : (some (angleStart row11394Pattern row11394Cuts (207112806300908, 207482242207841))) = box11394_9_start := by decide +kernel

private def box11394_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_start.bind (run row11394Orientation.signs 27 0xb580b4a9a571a4b9b4a951a7b084a1722130a4b9b4a9a4b9b4a940313270a4b9b4a9a2b6b2764381b384a384a1848143b372b0724381))).map Grid.toRows)
private def box11394_9_gram0_run0 : Option (Grid 12) := box11394_9_gram0_run0Rows.map Grid.ofRows
private theorem box11394_9_gram0_run0_eq : (box11394_9_start.bind (run row11394Orientation.signs 27 0xb580b4a9a571a4b9b4a951a7b084a1722130a4b9b4a9a4b9b4a940313270a4b9b4a9a2b6b2764381b384a384a1848143b372b0724381)) = box11394_9_gram0_run0 := by decide +kernel

private theorem box11394_9_gram0_run : box11394_9_start.bind (run row11394Orientation.signs 27 0xb580b4a9a571a4b9b4a951a7b084a1722130a4b9b4a9a4b9b4a940313270a4b9b4a9a2b6b2764381b384a384a1848143b372b0724381) = box11394_9_gram0_run0 :=
  box11394_9_gram0_run0_eq

private def box11394_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram0_run0 0 0 5 11 (-98288540134080) false).map Grid.toRows)
private def box11394_9_gram0_left : Option (Grid 12) := box11394_9_gram0_leftRows.map Grid.ofRows
private theorem box11394_9_gram0_left_eq : splitChild? row11394Orientation.signs box11394_9_gram0_run0 0 0 5 11 (-98288540134080) false = box11394_9_gram0_left := by decide +kernel

private def box11394_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram0_run0 0 0 5 11 (-98288540134080) true).map Grid.toRows)
private def box11394_9_gram0_right : Option (Grid 12) := box11394_9_gram0_rightRows.map Grid.ofRows
private theorem box11394_9_gram0_right_eq : splitChild? row11394Orientation.signs box11394_9_gram0_run0 0 0 5 11 (-98288540134080) true = box11394_9_gram0_right := by decide +kernel

private def box11394_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram0_left.bind (run row11394Orientation.signs 4 0xa5b874b582b5b154))).map Grid.toRows)
private def box11394_9_gram1_run0 : Option (Grid 12) := box11394_9_gram1_run0Rows.map Grid.ofRows
private theorem box11394_9_gram1_run0_eq : (box11394_9_gram0_left.bind (run row11394Orientation.signs 4 0xa5b874b582b5b154)) = box11394_9_gram1_run0 := by decide +kernel

private theorem box11394_9_gram1_run : box11394_9_gram0_left.bind (run row11394Orientation.signs 4 0xa5b874b582b5b154) = box11394_9_gram1_run0 :=
  box11394_9_gram1_run0_eq

private def box11394_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram1_run0 0 0 5 10 (85749464417840) false).map Grid.toRows)
private def box11394_9_gram1_left : Option (Grid 12) := box11394_9_gram1_leftRows.map Grid.ofRows
private theorem box11394_9_gram1_left_eq : splitChild? row11394Orientation.signs box11394_9_gram1_run0 0 0 5 10 (85749464417840) false = box11394_9_gram1_left := by decide +kernel

private def box11394_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram1_run0 0 0 5 10 (85749464417840) true).map Grid.toRows)
private def box11394_9_gram1_right : Option (Grid 12) := box11394_9_gram1_rightRows.map Grid.ofRows
private theorem box11394_9_gram1_right_eq : splitChild? row11394Orientation.signs box11394_9_gram1_run0 0 0 5 10 (85749464417840) true = box11394_9_gram1_right := by decide +kernel

private theorem box11394_9_gram2_run : box11394_9_gram1_left.bind (run row11394Orientation.signs 0 0x0) = box11394_9_gram1_left :=
  run_from_zero row11394Orientation.signs 0 box11394_9_gram1_left

private def box11394_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram1_left 0 0 5 11 (-135774106770163) false).map Grid.toRows)
private def box11394_9_gram2_left : Option (Grid 12) := box11394_9_gram2_leftRows.map Grid.ofRows
private theorem box11394_9_gram2_left_eq : splitChild? row11394Orientation.signs box11394_9_gram1_left 0 0 5 11 (-135774106770163) false = box11394_9_gram2_left := by decide +kernel

private def box11394_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram1_left 0 0 5 11 (-135774106770163) true).map Grid.toRows)
private def box11394_9_gram2_right : Option (Grid 12) := box11394_9_gram2_rightRows.map Grid.ofRows
private theorem box11394_9_gram2_right_eq : splitChild? row11394Orientation.signs box11394_9_gram1_left 0 0 5 11 (-135774106770163) true = box11394_9_gram2_right := by decide +kernel

private def box11394_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram2_left.bind (run row11394Orientation.signs 16 0x43a2a372a742743232412130432042baa4b932a8a2b6b2a674b5a2b582b5b485))).map Grid.toRows)
private def box11394_9_gram3_run0 : Option (Grid 12) := box11394_9_gram3_run0Rows.map Grid.ofRows
private theorem box11394_9_gram3_run0_eq : (box11394_9_gram2_left.bind (run row11394Orientation.signs 16 0x43a2a372a742743232412130432042baa4b932a8a2b6b2a674b5a2b582b5b485)) = box11394_9_gram3_run0 := by decide +kernel

private theorem box11394_9_gram3_run : box11394_9_gram2_left.bind (run row11394Orientation.signs 16 0x43a2a372a742743232412130432042baa4b932a8a2b6b2a674b5a2b582b5b485) = box11394_9_gram3_run0 :=
  box11394_9_gram3_run0_eq

def box11394_9_gram3 : Tree 12 := .close 16 0x43a2a372a742743232412130432042baa4b932a8a2b6b2a674b5a2b582b5b485
private theorem box11394_9_gram3_checked : box11394_9_gram3.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box11394_9_gram3_run (by decide +kernel)

private def box11394_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram2_right.bind (run row11394Orientation.signs 1 0x74b5))).map Grid.toRows)
private def box11394_9_gram4_run0 : Option (Grid 12) := box11394_9_gram4_run0Rows.map Grid.ofRows
private theorem box11394_9_gram4_run0_eq : (box11394_9_gram2_right.bind (run row11394Orientation.signs 1 0x74b5)) = box11394_9_gram4_run0 := by decide +kernel

private theorem box11394_9_gram4_run : box11394_9_gram2_right.bind (run row11394Orientation.signs 1 0x74b5) = box11394_9_gram4_run0 :=
  box11394_9_gram4_run0_eq

private def box11394_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram4_run0 0 0 5 10 (54533435639877) false).map Grid.toRows)
private def box11394_9_gram4_left : Option (Grid 12) := box11394_9_gram4_leftRows.map Grid.ofRows
private theorem box11394_9_gram4_left_eq : splitChild? row11394Orientation.signs box11394_9_gram4_run0 0 0 5 10 (54533435639877) false = box11394_9_gram4_left := by decide +kernel

private def box11394_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram4_run0 0 0 5 10 (54533435639877) true).map Grid.toRows)
private def box11394_9_gram4_right : Option (Grid 12) := box11394_9_gram4_rightRows.map Grid.ofRows
private theorem box11394_9_gram4_right_eq : splitChild? row11394Orientation.signs box11394_9_gram4_run0 0 0 5 10 (54533435639877) true = box11394_9_gram4_right := by decide +kernel

private theorem box11394_9_gram5_run : box11394_9_gram4_left.bind (run row11394Orientation.signs 0 0x0) = box11394_9_gram4_left :=
  run_from_zero row11394Orientation.signs 0 box11394_9_gram4_left

private def box11394_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram4_left 0 0 5 11 (-117031323452122) false).map Grid.toRows)
private def box11394_9_gram5_left : Option (Grid 12) := box11394_9_gram5_leftRows.map Grid.ofRows
private theorem box11394_9_gram5_left_eq : splitChild? row11394Orientation.signs box11394_9_gram4_left 0 0 5 11 (-117031323452122) false = box11394_9_gram5_left := by decide +kernel

private def box11394_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram4_left 0 0 5 11 (-117031323452122) true).map Grid.toRows)
private def box11394_9_gram5_right : Option (Grid 12) := box11394_9_gram5_rightRows.map Grid.ofRows
private theorem box11394_9_gram5_right_eq : splitChild? row11394Orientation.signs box11394_9_gram4_left 0 0 5 11 (-117031323452122) true = box11394_9_gram5_right := by decide +kernel

private def box11394_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram5_left.bind (run row11394Orientation.signs 27 0xa7427432324121304320a4b9b4a932a8a2b6b2a642a5a3857285a25487534253a372a4b953b853b7a2b6b2a687b574b5a2b582b5b485))).map Grid.toRows)
private def box11394_9_gram6_run0 : Option (Grid 12) := box11394_9_gram6_run0Rows.map Grid.ofRows
private theorem box11394_9_gram6_run0_eq : (box11394_9_gram5_left.bind (run row11394Orientation.signs 27 0xa7427432324121304320a4b9b4a932a8a2b6b2a642a5a3857285a25487534253a372a4b953b853b7a2b6b2a687b574b5a2b582b5b485)) = box11394_9_gram6_run0 := by decide +kernel

private theorem box11394_9_gram6_run : box11394_9_gram5_left.bind (run row11394Orientation.signs 27 0xa7427432324121304320a4b9b4a932a8a2b6b2a642a5a3857285a25487534253a372a4b953b853b7a2b6b2a687b574b5a2b582b5b485) = box11394_9_gram6_run0 :=
  box11394_9_gram6_run0_eq

def box11394_9_gram6 : Tree 12 := .close 27 0xa7427432324121304320a4b9b4a932a8a2b6b2a642a5a3857285a25487534253a372a4b953b853b7a2b6b2a687b574b5a2b582b5b485
private theorem box11394_9_gram6_checked : box11394_9_gram6.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box11394_9_gram6_run (by decide +kernel)

private def box11394_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram5_right.bind (run row11394Orientation.signs 2 0x427574b5))).map Grid.toRows)
private def box11394_9_gram7_run0 : Option (Grid 12) := box11394_9_gram7_run0Rows.map Grid.ofRows
private theorem box11394_9_gram7_run0_eq : (box11394_9_gram5_right.bind (run row11394Orientation.signs 2 0x427574b5)) = box11394_9_gram7_run0 := by decide +kernel

private theorem box11394_9_gram7_run : box11394_9_gram5_right.bind (run row11394Orientation.signs 2 0x427574b5) = box11394_9_gram7_run0 :=
  box11394_9_gram7_run0_eq

private def box11394_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram7_run0 0 0 5 10 (38925421250895) false).map Grid.toRows)
private def box11394_9_gram7_left : Option (Grid 12) := box11394_9_gram7_leftRows.map Grid.ofRows
private theorem box11394_9_gram7_left_eq : splitChild? row11394Orientation.signs box11394_9_gram7_run0 0 0 5 10 (38925421250895) false = box11394_9_gram7_left := by decide +kernel

private def box11394_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram7_run0 0 0 5 10 (38925421250895) true).map Grid.toRows)
private def box11394_9_gram7_right : Option (Grid 12) := box11394_9_gram7_rightRows.map Grid.ofRows
private theorem box11394_9_gram7_right_eq : splitChild? row11394Orientation.signs box11394_9_gram7_run0 0 0 5 10 (38925421250895) true = box11394_9_gram7_right := by decide +kernel

private def box11394_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram7_left.bind (run row11394Orientation.signs 10 0xb0656594645295ba65ba64baa4b964b9b4a9a485))).map Grid.toRows)
private def box11394_9_gram8_run0 : Option (Grid 12) := box11394_9_gram8_run0Rows.map Grid.ofRows
private theorem box11394_9_gram8_run0_eq : (box11394_9_gram7_left.bind (run row11394Orientation.signs 10 0xb0656594645295ba65ba64baa4b964b9b4a9a485)) = box11394_9_gram8_run0 := by decide +kernel

private theorem box11394_9_gram8_run : box11394_9_gram7_left.bind (run row11394Orientation.signs 10 0xb0656594645295ba65ba64baa4b964b9b4a9a485) = box11394_9_gram8_run0 :=
  box11394_9_gram8_run0_eq

def box11394_9_gram8 : Tree 12 := .close 10 0xb0656594645295ba65ba64baa4b964b9b4a9a485
private theorem box11394_9_gram8_checked : box11394_9_gram8.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box11394_9_gram8_run (by decide +kernel)

private def box11394_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram7_right.bind (run row11394Orientation.signs 30 0x96546592956264ba92ba64a7a2b6b296a4756475769492baa2b692b6b2a697b574b576a5b49564759254645295ba65ba42a7a2b6b2a6a7b5a2b5a475))).map Grid.toRows)
private def box11394_9_gram9_run0 : Option (Grid 12) := box11394_9_gram9_run0Rows.map Grid.ofRows
private theorem box11394_9_gram9_run0_eq : (box11394_9_gram7_right.bind (run row11394Orientation.signs 30 0x96546592956264ba92ba64a7a2b6b296a4756475769492baa2b692b6b2a697b574b576a5b49564759254645295ba65ba42a7a2b6b2a6a7b5a2b5a475)) = box11394_9_gram9_run0 := by decide +kernel

private theorem box11394_9_gram9_run : box11394_9_gram7_right.bind (run row11394Orientation.signs 30 0x96546592956264ba92ba64a7a2b6b296a4756475769492baa2b692b6b2a697b574b576a5b49564759254645295ba65ba42a7a2b6b2a6a7b5a2b5a475) = box11394_9_gram9_run0 :=
  box11394_9_gram9_run0_eq

def box11394_9_gram9 : Tree 12 := .close 30 0x96546592956264ba92ba64a7a2b6b296a4756475769492baa2b692b6b2a697b574b576a5b49564759254645295ba65ba42a7a2b6b2a6a7b5a2b5a475
private theorem box11394_9_gram9_checked : box11394_9_gram9.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box11394_9_gram9_run (by decide +kernel)

def box11394_9_gram7 : Tree 12 := .split 2 0x427574b5 5 10 (38925421250895) box11394_9_gram8 box11394_9_gram9
private theorem box11394_9_gram7_checked : box11394_9_gram7.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box11394_9_gram7_run box11394_9_gram7_left_eq box11394_9_gram7_right_eq box11394_9_gram8_checked box11394_9_gram9_checked

def box11394_9_gram5 : Tree 12 := .split 0 0x0 5 11 (-117031323452122) box11394_9_gram6 box11394_9_gram7
private theorem box11394_9_gram5_checked : box11394_9_gram5.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box11394_9_gram5_run box11394_9_gram5_left_eq box11394_9_gram5_right_eq box11394_9_gram6_checked box11394_9_gram7_checked

private def box11394_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram4_right.bind (run row11394Orientation.signs 32 0x4320321021b8b2a682a542a5a254b154814381b2b1724031213043203210a4b9b4a921b842a7a2b6b2a674b582a5b15440314320a4b9b4a942a751a7a2b6b2a6a2b5b4a574a5b1a5a475))).map Grid.toRows)
private def box11394_9_gram10_run0 : Option (Grid 12) := box11394_9_gram10_run0Rows.map Grid.ofRows
private theorem box11394_9_gram10_run0_eq : (box11394_9_gram4_right.bind (run row11394Orientation.signs 32 0x4320321021b8b2a682a542a5a254b154814381b2b1724031213043203210a4b9b4a921b842a7a2b6b2a674b582a5b15440314320a4b9b4a942a751a7a2b6b2a6a2b5b4a574a5b1a5a475)) = box11394_9_gram10_run0 := by decide +kernel

private def box11394_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram10_run0.bind (run row11394Orientation.signs 5 0x4320321021b8b2a682a5))).map Grid.toRows)
private def box11394_9_gram10_run32 : Option (Grid 12) := box11394_9_gram10_run32Rows.map Grid.ofRows
private theorem box11394_9_gram10_run32_eq : (box11394_9_gram10_run0.bind (run row11394Orientation.signs 5 0x4320321021b8b2a682a5)) = box11394_9_gram10_run32 := by decide +kernel

private theorem box11394_9_gram10_run : box11394_9_gram4_right.bind (run row11394Orientation.signs 37 0x4320321021b8b2a682a542a5a254b154814381b2b1724031213043203210a4b9b4a921b842a7a2b6b2a674b582a5b15440314320a4b9b4a942a751a7a2b6b2a6a2b5b4a574a5b1a5a475) = box11394_9_gram10_run32 :=
  run_from_eq row11394Orientation.signs 32 5 0x4320321021b8b2a682a542a5a254b154814381b2b1724031213043203210a4b9b4a921b842a7a2b6b2a674b582a5b15440314320a4b9b4a942a751a7a2b6b2a6a2b5b4a574a5b1a5a475 box11394_9_gram10_run0_eq (box11394_9_gram10_run32_eq)

def box11394_9_gram10 : Tree 12 := .close 37 0x4320321021b8b2a682a542a5a254b154814381b2b1724031213043203210a4b9b4a921b842a7a2b6b2a674b582a5b15440314320a4b9b4a942a751a7a2b6b2a6a2b5b4a574a5b1a5a475
private theorem box11394_9_gram10_checked : box11394_9_gram10.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box11394_9_gram10_run (by decide +kernel)

def box11394_9_gram4 : Tree 12 := .split 1 0x74b5 5 10 (54533435639877) box11394_9_gram5 box11394_9_gram10
private theorem box11394_9_gram4_checked : box11394_9_gram4.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box11394_9_gram4_run box11394_9_gram4_left_eq box11394_9_gram4_right_eq box11394_9_gram5_checked box11394_9_gram10_checked

def box11394_9_gram2 : Tree 12 := .split 0 0x0 5 11 (-135774106770163) box11394_9_gram3 box11394_9_gram4
private theorem box11394_9_gram2_checked : box11394_9_gram2.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box11394_9_gram2_run box11394_9_gram2_left_eq box11394_9_gram2_right_eq box11394_9_gram3_checked box11394_9_gram4_checked

private def box11394_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram1_right.bind (run row11394Orientation.signs 16 0x2041403121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a475))).map Grid.toRows)
private def box11394_9_gram11_run0 : Option (Grid 12) := box11394_9_gram11_run0Rows.map Grid.ofRows
private theorem box11394_9_gram11_run0_eq : (box11394_9_gram1_right.bind (run row11394Orientation.signs 16 0x2041403121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a475)) = box11394_9_gram11_run0 := by decide +kernel

private theorem box11394_9_gram11_run : box11394_9_gram1_right.bind (run row11394Orientation.signs 16 0x2041403121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a475) = box11394_9_gram11_run0 :=
  box11394_9_gram11_run0_eq

def box11394_9_gram11 : Tree 12 := .close 16 0x2041403121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a475
private theorem box11394_9_gram11_checked : box11394_9_gram11.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box11394_9_gram11_run (by decide +kernel)

def box11394_9_gram1 : Tree 12 := .split 4 0xa5b874b582b5b154 5 10 (85749464417840) box11394_9_gram2 box11394_9_gram11
private theorem box11394_9_gram1_checked : box11394_9_gram1.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box11394_9_gram1_run box11394_9_gram1_left_eq box11394_9_gram1_right_eq box11394_9_gram2_checked box11394_9_gram11_checked

private theorem box11394_9_gram12_run : box11394_9_gram0_right.bind (run row11394Orientation.signs 0 0x0) = box11394_9_gram0_right :=
  run_from_zero row11394Orientation.signs 0 box11394_9_gram0_right

private def box11394_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram0_right 0 0 5 10 (98123753841280) false).map Grid.toRows)
private def box11394_9_gram12_left : Option (Grid 12) := box11394_9_gram12_leftRows.map Grid.ofRows
private theorem box11394_9_gram12_left_eq : splitChild? row11394Orientation.signs box11394_9_gram0_right 0 0 5 10 (98123753841280) false = box11394_9_gram12_left := by decide +kernel

private def box11394_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram0_right 0 0 5 10 (98123753841280) true).map Grid.toRows)
private def box11394_9_gram12_right : Option (Grid 12) := box11394_9_gram12_rightRows.map Grid.ofRows
private theorem box11394_9_gram12_right_eq : splitChild? row11394Orientation.signs box11394_9_gram0_right 0 0 5 10 (98123753841280) true = box11394_9_gram12_right := by decide +kernel

private theorem box11394_9_gram13_run : box11394_9_gram12_left.bind (run row11394Orientation.signs 0 0x0) = box11394_9_gram12_left :=
  run_from_zero row11394Orientation.signs 0 box11394_9_gram12_left

private def box11394_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram12_left 0 0 5 11 (-60802973497997) false).map Grid.toRows)
private def box11394_9_gram13_left : Option (Grid 12) := box11394_9_gram13_leftRows.map Grid.ofRows
private theorem box11394_9_gram13_left_eq : splitChild? row11394Orientation.signs box11394_9_gram12_left 0 0 5 11 (-60802973497997) false = box11394_9_gram13_left := by decide +kernel

private def box11394_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram12_left 0 0 5 11 (-60802973497997) true).map Grid.toRows)
private def box11394_9_gram13_right : Option (Grid 12) := box11394_9_gram13_rightRows.map Grid.ofRows
private theorem box11394_9_gram13_right_eq : splitChild? row11394Orientation.signs box11394_9_gram12_left 0 0 5 11 (-60802973497997) true = box11394_9_gram13_right := by decide +kernel

private theorem box11394_9_gram14_run : box11394_9_gram13_left.bind (run row11394Orientation.signs 0 0x0) = box11394_9_gram13_left :=
  run_from_zero row11394Orientation.signs 0 box11394_9_gram13_left

private def box11394_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram13_left 0 0 5 10 (60720580351597) false).map Grid.toRows)
private def box11394_9_gram14_left : Option (Grid 12) := box11394_9_gram14_leftRows.map Grid.ofRows
private theorem box11394_9_gram14_left_eq : splitChild? row11394Orientation.signs box11394_9_gram13_left 0 0 5 10 (60720580351597) false = box11394_9_gram14_left := by decide +kernel

private def box11394_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram13_left 0 0 5 10 (60720580351597) true).map Grid.toRows)
private def box11394_9_gram14_right : Option (Grid 12) := box11394_9_gram14_rightRows.map Grid.ofRows
private theorem box11394_9_gram14_right_eq : splitChild? row11394Orientation.signs box11394_9_gram13_left 0 0 5 10 (60720580351597) true = box11394_9_gram14_right := by decide +kernel

private theorem box11394_9_gram15_run : box11394_9_gram14_left.bind (run row11394Orientation.signs 0 0x0) = box11394_9_gram14_left :=
  run_from_zero row11394Orientation.signs 0 box11394_9_gram14_left

private def box11394_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram14_left 0 0 5 11 (-79545756816039) false).map Grid.toRows)
private def box11394_9_gram15_left : Option (Grid 12) := box11394_9_gram15_leftRows.map Grid.ofRows
private theorem box11394_9_gram15_left_eq : splitChild? row11394Orientation.signs box11394_9_gram14_left 0 0 5 11 (-79545756816039) false = box11394_9_gram15_left := by decide +kernel

private def box11394_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram14_left 0 0 5 11 (-79545756816039) true).map Grid.toRows)
private def box11394_9_gram15_right : Option (Grid 12) := box11394_9_gram15_rightRows.map Grid.ofRows
private theorem box11394_9_gram15_right_eq : splitChild? row11394Orientation.signs box11394_9_gram14_left 0 0 5 11 (-79545756816039) true = box11394_9_gram15_right := by decide +kernel

private theorem box11394_9_gram16_run : box11394_9_gram15_left.bind (run row11394Orientation.signs 0 0x0) = box11394_9_gram15_left :=
  run_from_zero row11394Orientation.signs 0 box11394_9_gram15_left

private def box11394_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram15_left 0 0 5 10 (42018993606755) false).map Grid.toRows)
private def box11394_9_gram16_left : Option (Grid 12) := box11394_9_gram16_leftRows.map Grid.ofRows
private theorem box11394_9_gram16_left_eq : splitChild? row11394Orientation.signs box11394_9_gram15_left 0 0 5 10 (42018993606755) false = box11394_9_gram16_left := by decide +kernel

private def box11394_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram15_left 0 0 5 10 (42018993606755) true).map Grid.toRows)
private def box11394_9_gram16_right : Option (Grid 12) := box11394_9_gram16_rightRows.map Grid.ofRows
private theorem box11394_9_gram16_right_eq : splitChild? row11394Orientation.signs box11394_9_gram15_left 0 0 5 10 (42018993606755) true = box11394_9_gram16_right := by decide +kernel

private def box11394_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram16_left.bind (run row11394Orientation.signs 15 0x908598649564645264baa4b942a774b564b586a572a5b495a26595ba65ba))).map Grid.toRows)
private def box11394_9_gram17_run0 : Option (Grid 12) := box11394_9_gram17_run0Rows.map Grid.ofRows
private theorem box11394_9_gram17_run0_eq : (box11394_9_gram16_left.bind (run row11394Orientation.signs 15 0x908598649564645264baa4b942a774b564b586a572a5b495a26595ba65ba)) = box11394_9_gram17_run0 := by decide +kernel

private theorem box11394_9_gram17_run : box11394_9_gram16_left.bind (run row11394Orientation.signs 15 0x908598649564645264baa4b942a774b564b586a572a5b495a26595ba65ba) = box11394_9_gram17_run0 :=
  box11394_9_gram17_run0_eq

def box11394_9_gram17 : Tree 12 := .close 15 0x908598649564645264baa4b942a774b564b586a572a5b495a26595ba65ba
private theorem box11394_9_gram17_checked : box11394_9_gram17.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box11394_9_gram17_run (by decide +kernel)

private def box11394_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram16_right.bind (run row11394Orientation.signs 29 0x62a992a7a29797b6a296928686a592a582a5a265769465949254645264ba64a742a7a475647597b574b598a576a5b495a26595ba65baa7b574a5))).map Grid.toRows)
private def box11394_9_gram18_run0 : Option (Grid 12) := box11394_9_gram18_run0Rows.map Grid.ofRows
private theorem box11394_9_gram18_run0_eq : (box11394_9_gram16_right.bind (run row11394Orientation.signs 29 0x62a992a7a29797b6a296928686a592a582a5a265769465949254645264ba64a742a7a475647597b574b598a576a5b495a26595ba65baa7b574a5)) = box11394_9_gram18_run0 := by decide +kernel

private theorem box11394_9_gram18_run : box11394_9_gram16_right.bind (run row11394Orientation.signs 29 0x62a992a7a29797b6a296928686a592a582a5a265769465949254645264ba64a742a7a475647597b574b598a576a5b495a26595ba65baa7b574a5) = box11394_9_gram18_run0 :=
  box11394_9_gram18_run0_eq

def box11394_9_gram18 : Tree 12 := .close 29 0x62a992a7a29797b6a296928686a592a582a5a265769465949254645264ba64a742a7a475647597b574b598a576a5b495a26595ba65baa7b574a5
private theorem box11394_9_gram18_checked : box11394_9_gram18.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box11394_9_gram18_run (by decide +kernel)

def box11394_9_gram16 : Tree 12 := .split 0 0x0 5 10 (42018993606755) box11394_9_gram17 box11394_9_gram18
private theorem box11394_9_gram16_checked : box11394_9_gram16.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box11394_9_gram16_run box11394_9_gram16_left_eq box11394_9_gram16_right_eq box11394_9_gram17_checked box11394_9_gram18_checked

private def box11394_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram15_right.bind (run row11394Orientation.signs 2 0x95ba65ba))).map Grid.toRows)
private def box11394_9_gram19_run0 : Option (Grid 12) := box11394_9_gram19_run0Rows.map Grid.ofRows
private theorem box11394_9_gram19_run0_eq : (box11394_9_gram15_right.bind (run row11394Orientation.signs 2 0x95ba65ba)) = box11394_9_gram19_run0 := by decide +kernel

private theorem box11394_9_gram19_run : box11394_9_gram15_right.bind (run row11394Orientation.signs 2 0x95ba65ba) = box11394_9_gram19_run0 :=
  box11394_9_gram19_run0_eq

private def box11394_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram19_run0 0 0 5 10 (42018993606755) false).map Grid.toRows)
private def box11394_9_gram19_left : Option (Grid 12) := box11394_9_gram19_leftRows.map Grid.ofRows
private theorem box11394_9_gram19_left_eq : splitChild? row11394Orientation.signs box11394_9_gram19_run0 0 0 5 10 (42018993606755) false = box11394_9_gram19_left := by decide +kernel

private def box11394_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram19_run0 0 0 5 10 (42018993606755) true).map Grid.toRows)
private def box11394_9_gram19_right : Option (Grid 12) := box11394_9_gram19_rightRows.map Grid.ofRows
private theorem box11394_9_gram19_right_eq : splitChild? row11394Orientation.signs box11394_9_gram19_run0 0 0 5 10 (42018993606755) true = box11394_9_gram19_right := by decide +kernel

private def box11394_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram19_left.bind (run row11394Orientation.signs 21 0x649898a6849686949864645298ba65ba64baa4b964b942b8b49898a6b276b8a598a586a576a582a5a485))).map Grid.toRows)
private def box11394_9_gram20_run0 : Option (Grid 12) := box11394_9_gram20_run0Rows.map Grid.ofRows
private theorem box11394_9_gram20_run0_eq : (box11394_9_gram19_left.bind (run row11394Orientation.signs 21 0x649898a6849686949864645298ba65ba64baa4b964b942b8b49898a6b276b8a598a586a576a582a5a485)) = box11394_9_gram20_run0 := by decide +kernel

private theorem box11394_9_gram20_run : box11394_9_gram19_left.bind (run row11394Orientation.signs 21 0x649898a6849686949864645298ba65ba64baa4b964b942b8b49898a6b276b8a598a586a576a582a5a485) = box11394_9_gram20_run0 :=
  box11394_9_gram20_run0_eq

def box11394_9_gram20 : Tree 12 := .close 21 0x649898a6849686949864645298ba65ba64baa4b964b942b8b49898a6b276b8a598a586a576a582a5a485
private theorem box11394_9_gram20_checked : box11394_9_gram20.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box11394_9_gram20_run (by decide +kernel)

private def box11394_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram19_right.bind (run row11394Orientation.signs 28 0xb2a992a8b296a2968296b2a582a5a265659498649254645264ba92baa4b942a7b276a4b574b564b598a586a576a592a5b495a26595ba65ba))).map Grid.toRows)
private def box11394_9_gram21_run0 : Option (Grid 12) := box11394_9_gram21_run0Rows.map Grid.ofRows
private theorem box11394_9_gram21_run0_eq : (box11394_9_gram19_right.bind (run row11394Orientation.signs 28 0xb2a992a8b296a2968296b2a582a5a265659498649254645264ba92baa4b942a7b276a4b574b564b598a586a576a592a5b495a26595ba65ba)) = box11394_9_gram21_run0 := by decide +kernel

private theorem box11394_9_gram21_run : box11394_9_gram19_right.bind (run row11394Orientation.signs 28 0xb2a992a8b296a2968296b2a582a5a265659498649254645264ba92baa4b942a7b276a4b574b564b598a586a576a592a5b495a26595ba65ba) = box11394_9_gram21_run0 :=
  box11394_9_gram21_run0_eq

def box11394_9_gram21 : Tree 12 := .close 28 0xb2a992a8b296a2968296b2a582a5a265659498649254645264ba92baa4b942a7b276a4b574b564b598a586a576a592a5b495a26595ba65ba
private theorem box11394_9_gram21_checked : box11394_9_gram21.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box11394_9_gram21_run (by decide +kernel)

def box11394_9_gram19 : Tree 12 := .split 2 0x95ba65ba 5 10 (42018993606755) box11394_9_gram20 box11394_9_gram21
private theorem box11394_9_gram19_checked : box11394_9_gram19.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box11394_9_gram19_run box11394_9_gram19_left_eq box11394_9_gram19_right_eq box11394_9_gram20_checked box11394_9_gram21_checked

def box11394_9_gram15 : Tree 12 := .split 0 0x0 5 11 (-79545756816039) box11394_9_gram16 box11394_9_gram19
private theorem box11394_9_gram15_checked : box11394_9_gram15.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box11394_9_gram15_run box11394_9_gram15_left_eq box11394_9_gram15_right_eq box11394_9_gram16_checked box11394_9_gram19_checked

private def box11394_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram14_right.bind (run row11394Orientation.signs 1 0x74a5))).map Grid.toRows)
private def box11394_9_gram22_run0 : Option (Grid 12) := box11394_9_gram22_run0Rows.map Grid.ofRows
private theorem box11394_9_gram22_run0_eq : (box11394_9_gram14_right.bind (run row11394Orientation.signs 1 0x74a5)) = box11394_9_gram22_run0 := by decide +kernel

private theorem box11394_9_gram22_run : box11394_9_gram14_right.bind (run row11394Orientation.signs 1 0x74a5) = box11394_9_gram22_run0 :=
  box11394_9_gram22_run0_eq

private def box11394_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram22_run0 0 0 5 11 (-79545756816039) false).map Grid.toRows)
private def box11394_9_gram22_left : Option (Grid 12) := box11394_9_gram22_leftRows.map Grid.ofRows
private theorem box11394_9_gram22_left_eq : splitChild? row11394Orientation.signs box11394_9_gram22_run0 0 0 5 11 (-79545756816039) false = box11394_9_gram22_left := by decide +kernel

private def box11394_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram22_run0 0 0 5 11 (-79545756816039) true).map Grid.toRows)
private def box11394_9_gram22_right : Option (Grid 12) := box11394_9_gram22_rightRows.map Grid.ofRows
private theorem box11394_9_gram22_right_eq : splitChild? row11394Orientation.signs box11394_9_gram22_run0 0 0 5 11 (-79545756816039) true = box11394_9_gram22_right := by decide +kernel

private def box11394_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram22_left.bind (run row11394Orientation.signs 32 0x42a7a475324140312130432042a774b53241403121304320b4a9324140312130432042a7a2b692b6b2a6a475324140312130432042a7a2b6b2a674b53241403121304320b4a942a7a2b6b2a6a475a2b6b2a674b53241b4a942a7a2b6b2a6a47574b5a2b5))).map Grid.toRows)
private def box11394_9_gram23_run0 : Option (Grid 12) := box11394_9_gram23_run0Rows.map Grid.ofRows
private theorem box11394_9_gram23_run0_eq : (box11394_9_gram22_left.bind (run row11394Orientation.signs 32 0x42a7a475324140312130432042a774b53241403121304320b4a9324140312130432042a7a2b692b6b2a6a475324140312130432042a7a2b6b2a674b53241403121304320b4a942a7a2b6b2a6a475a2b6b2a674b53241b4a942a7a2b6b2a6a47574b5a2b5)) = box11394_9_gram23_run0 := by decide +kernel

private def box11394_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram23_run0.bind (run row11394Orientation.signs 18 0x42a7a475324140312130432042a774b53241403121304320b4a9324140312130432042a7))).map Grid.toRows)
private def box11394_9_gram23_run32 : Option (Grid 12) := box11394_9_gram23_run32Rows.map Grid.ofRows
private theorem box11394_9_gram23_run32_eq : (box11394_9_gram23_run0.bind (run row11394Orientation.signs 18 0x42a7a475324140312130432042a774b53241403121304320b4a9324140312130432042a7)) = box11394_9_gram23_run32 := by decide +kernel

private theorem box11394_9_gram23_run : box11394_9_gram22_left.bind (run row11394Orientation.signs 50 0x42a7a475324140312130432042a774b53241403121304320b4a9324140312130432042a7a2b692b6b2a6a475324140312130432042a7a2b6b2a674b53241403121304320b4a942a7a2b6b2a6a475a2b6b2a674b53241b4a942a7a2b6b2a6a47574b5a2b5) = box11394_9_gram23_run32 :=
  run_from_eq row11394Orientation.signs 32 18 0x42a7a475324140312130432042a774b53241403121304320b4a9324140312130432042a7a2b692b6b2a6a475324140312130432042a7a2b6b2a674b53241403121304320b4a942a7a2b6b2a6a475a2b6b2a674b53241b4a942a7a2b6b2a6a47574b5a2b5 box11394_9_gram23_run0_eq (box11394_9_gram23_run32_eq)

private def box11394_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram23_run32 0 0 5 10 (79422167096438) false).map Grid.toRows)
private def box11394_9_gram23_left : Option (Grid 12) := box11394_9_gram23_leftRows.map Grid.ofRows
private theorem box11394_9_gram23_left_eq : splitChild? row11394Orientation.signs box11394_9_gram23_run32 0 0 5 10 (79422167096438) false = box11394_9_gram23_left := by decide +kernel

private def box11394_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram23_run32 0 0 5 10 (79422167096438) true).map Grid.toRows)
private def box11394_9_gram23_right : Option (Grid 12) := box11394_9_gram23_rightRows.map Grid.ofRows
private theorem box11394_9_gram23_right_eq : splitChild? row11394Orientation.signs box11394_9_gram23_run32 0 0 5 10 (79422167096438) true = box11394_9_gram23_right := by decide +kernel

private def box11394_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram23_left.bind (run row11394Orientation.signs 25 0x92a7a29697b592549562421092ba92b6a296b285925440312130432095ba65ba42a7a7b5b8a574a582a53241403121304320))).map Grid.toRows)
private def box11394_9_gram24_run0 : Option (Grid 12) := box11394_9_gram24_run0Rows.map Grid.ofRows
private theorem box11394_9_gram24_run0_eq : (box11394_9_gram23_left.bind (run row11394Orientation.signs 25 0x92a7a29697b592549562421092ba92b6a296b285925440312130432095ba65ba42a7a7b5b8a574a582a53241403121304320)) = box11394_9_gram24_run0 := by decide +kernel

private theorem box11394_9_gram24_run : box11394_9_gram23_left.bind (run row11394Orientation.signs 25 0x92a7a29697b592549562421092ba92b6a296b285925440312130432095ba65ba42a7a7b5b8a574a582a53241403121304320) = box11394_9_gram24_run0 :=
  box11394_9_gram24_run0_eq

def box11394_9_gram24 : Tree 12 := .close 25 0x92a7a29697b592549562421092ba92b6a296b285925440312130432095ba65ba42a7a7b5b8a574a582a53241403121304320
private theorem box11394_9_gram24_checked : box11394_9_gram24.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box11394_9_gram24_run (by decide +kernel)

private def box11394_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram23_right.bind (run row11394Orientation.signs 32 0x419691b5619561b451b4b1949564b182b172b452645291526152827187212130321095ba65ba64ba92baa4b9b4a964a942b821b851a7a2b6b2a6a2b5b4a582a5b1a5a475b1548143a172))).map Grid.toRows)
private def box11394_9_gram25_run0 : Option (Grid 12) := box11394_9_gram25_run0Rows.map Grid.ofRows
private theorem box11394_9_gram25_run0_eq : (box11394_9_gram23_right.bind (run row11394Orientation.signs 32 0x419691b5619561b451b4b1949564b182b172b452645291526152827187212130321095ba65ba64ba92baa4b9b4a964a942b821b851a7a2b6b2a6a2b5b4a582a5b1a5a475b1548143a172)) = box11394_9_gram25_run0 := by decide +kernel

private def box11394_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram25_run0.bind (run row11394Orientation.signs 5 0x419691b5619561b451b4))).map Grid.toRows)
private def box11394_9_gram25_run32 : Option (Grid 12) := box11394_9_gram25_run32Rows.map Grid.ofRows
private theorem box11394_9_gram25_run32_eq : (box11394_9_gram25_run0.bind (run row11394Orientation.signs 5 0x419691b5619561b451b4)) = box11394_9_gram25_run32 := by decide +kernel

private theorem box11394_9_gram25_run : box11394_9_gram23_right.bind (run row11394Orientation.signs 37 0x419691b5619561b451b4b1949564b182b172b452645291526152827187212130321095ba65ba64ba92baa4b9b4a964a942b821b851a7a2b6b2a6a2b5b4a582a5b1a5a475b1548143a172) = box11394_9_gram25_run32 :=
  run_from_eq row11394Orientation.signs 32 5 0x419691b5619561b451b4b1949564b182b172b452645291526152827187212130321095ba65ba64ba92baa4b9b4a964a942b821b851a7a2b6b2a6a2b5b4a582a5b1a5a475b1548143a172 box11394_9_gram25_run0_eq (box11394_9_gram25_run32_eq)

def box11394_9_gram25 : Tree 12 := .close 37 0x419691b5619561b451b4b1949564b182b172b452645291526152827187212130321095ba65ba64ba92baa4b9b4a964a942b821b851a7a2b6b2a6a2b5b4a582a5b1a5a475b1548143a172
private theorem box11394_9_gram25_checked : box11394_9_gram25.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box11394_9_gram25_run (by decide +kernel)

def box11394_9_gram23 : Tree 12 := .split 50 0x42a7a475324140312130432042a774b53241403121304320b4a9324140312130432042a7a2b692b6b2a6a475324140312130432042a7a2b6b2a674b53241403121304320b4a942a7a2b6b2a6a475a2b6b2a674b53241b4a942a7a2b6b2a6a47574b5a2b5 5 10 (79422167096438) box11394_9_gram24 box11394_9_gram25
private theorem box11394_9_gram23_checked : box11394_9_gram23.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box11394_9_gram23_run box11394_9_gram23_left_eq box11394_9_gram23_right_eq box11394_9_gram24_checked box11394_9_gram25_checked

private def box11394_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram22_right.bind (run row11394Orientation.signs 2 0x74b582b5))).map Grid.toRows)
private def box11394_9_gram26_run0 : Option (Grid 12) := box11394_9_gram26_run0Rows.map Grid.ofRows
private theorem box11394_9_gram26_run0_eq : (box11394_9_gram22_right.bind (run row11394Orientation.signs 2 0x74b582b5)) = box11394_9_gram26_run0 := by decide +kernel

private theorem box11394_9_gram26_run : box11394_9_gram22_right.bind (run row11394Orientation.signs 2 0x74b582b5) = box11394_9_gram26_run0 :=
  box11394_9_gram26_run0_eq

private def box11394_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram26_run0 0 0 5 10 (79422167096438) false).map Grid.toRows)
private def box11394_9_gram26_left : Option (Grid 12) := box11394_9_gram26_leftRows.map Grid.ofRows
private theorem box11394_9_gram26_left_eq : splitChild? row11394Orientation.signs box11394_9_gram26_run0 0 0 5 10 (79422167096438) false = box11394_9_gram26_left := by decide +kernel

private def box11394_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram26_run0 0 0 5 10 (79422167096438) true).map Grid.toRows)
private def box11394_9_gram26_right : Option (Grid 12) := box11394_9_gram26_rightRows.map Grid.ofRows
private theorem box11394_9_gram26_right_eq : splitChild? row11394Orientation.signs box11394_9_gram26_run0 0 0 5 10 (79422167096438) true = box11394_9_gram26_right := by decide +kernel

private def box11394_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram26_left.bind (run row11394Orientation.signs 32 0x9286927697b576b598a586a592657694659492549562645264ba92ba42a7b296a2969285a4756475925442b8b27698b597b574b576a582a5b495a26595ba65baa7b5b8a5))).map Grid.toRows)
private def box11394_9_gram27_run0 : Option (Grid 12) := box11394_9_gram27_run0Rows.map Grid.ofRows
private theorem box11394_9_gram27_run0_eq : (box11394_9_gram26_left.bind (run row11394Orientation.signs 32 0x9286927697b576b598a586a592657694659492549562645264ba92ba42a7b296a2969285a4756475925442b8b27698b597b574b576a582a5b495a26595ba65baa7b5b8a5)) = box11394_9_gram27_run0 := by decide +kernel

private def box11394_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram27_run0.bind (run row11394Orientation.signs 2 0x92869276))).map Grid.toRows)
private def box11394_9_gram27_run32 : Option (Grid 12) := box11394_9_gram27_run32Rows.map Grid.ofRows
private theorem box11394_9_gram27_run32_eq : (box11394_9_gram27_run0.bind (run row11394Orientation.signs 2 0x92869276)) = box11394_9_gram27_run32 := by decide +kernel

private theorem box11394_9_gram27_run : box11394_9_gram26_left.bind (run row11394Orientation.signs 34 0x9286927697b576b598a586a592657694659492549562645264ba92ba42a7b296a2969285a4756475925442b8b27698b597b574b576a582a5b495a26595ba65baa7b5b8a5) = box11394_9_gram27_run32 :=
  run_from_eq row11394Orientation.signs 32 2 0x9286927697b576b598a586a592657694659492549562645264ba92ba42a7b296a2969285a4756475925442b8b27698b597b574b576a582a5b495a26595ba65baa7b5b8a5 box11394_9_gram27_run0_eq (box11394_9_gram27_run32_eq)

def box11394_9_gram27 : Tree 12 := .close 34 0x9286927697b576b598a586a592657694659492549562645264ba92ba42a7b296a2969285a4756475925442b8b27698b597b574b576a582a5b495a26595ba65baa7b5b8a5
private theorem box11394_9_gram27_checked : box11394_9_gram27.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box11394_9_gram27_run (by decide +kernel)

private def box11394_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram26_right.bind (run row11394Orientation.signs 32 0x5296928686a582a59285a26582656594956464bab4a964a9a4759254645242b8b28674b582a5b4a9a2b6b28698b586a595ba65baa4b9b4a9a7b5b8a5b4a582a5a475))).map Grid.toRows)
private def box11394_9_gram28_run0 : Option (Grid 12) := box11394_9_gram28_run0Rows.map Grid.ofRows
private theorem box11394_9_gram28_run0_eq : (box11394_9_gram26_right.bind (run row11394Orientation.signs 32 0x5296928686a582a59285a26582656594956464bab4a964a9a4759254645242b8b28674b582a5b4a9a2b6b28698b586a595ba65baa4b9b4a9a7b5b8a5b4a582a5a475)) = box11394_9_gram28_run0 := by decide +kernel

private def box11394_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram28_run0.bind (run row11394Orientation.signs 1 0x5296))).map Grid.toRows)
private def box11394_9_gram28_run32 : Option (Grid 12) := box11394_9_gram28_run32Rows.map Grid.ofRows
private theorem box11394_9_gram28_run32_eq : (box11394_9_gram28_run0.bind (run row11394Orientation.signs 1 0x5296)) = box11394_9_gram28_run32 := by decide +kernel

private theorem box11394_9_gram28_run : box11394_9_gram26_right.bind (run row11394Orientation.signs 33 0x5296928686a582a59285a26582656594956464bab4a964a9a4759254645242b8b28674b582a5b4a9a2b6b28698b586a595ba65baa4b9b4a9a7b5b8a5b4a582a5a475) = box11394_9_gram28_run32 :=
  run_from_eq row11394Orientation.signs 32 1 0x5296928686a582a59285a26582656594956464bab4a964a9a4759254645242b8b28674b582a5b4a9a2b6b28698b586a595ba65baa4b9b4a9a7b5b8a5b4a582a5a475 box11394_9_gram28_run0_eq (box11394_9_gram28_run32_eq)

def box11394_9_gram28 : Tree 12 := .close 33 0x5296928686a582a59285a26582656594956464bab4a964a9a4759254645242b8b28674b582a5b4a9a2b6b28698b586a595ba65baa4b9b4a9a7b5b8a5b4a582a5a475
private theorem box11394_9_gram28_checked : box11394_9_gram28.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box11394_9_gram28_run (by decide +kernel)

def box11394_9_gram26 : Tree 12 := .split 2 0x74b582b5 5 10 (79422167096438) box11394_9_gram27 box11394_9_gram28
private theorem box11394_9_gram26_checked : box11394_9_gram26.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box11394_9_gram26_run box11394_9_gram26_left_eq box11394_9_gram26_right_eq box11394_9_gram27_checked box11394_9_gram28_checked

def box11394_9_gram22 : Tree 12 := .split 1 0x74a5 5 11 (-79545756816039) box11394_9_gram23 box11394_9_gram26
private theorem box11394_9_gram22_checked : box11394_9_gram22.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box11394_9_gram22_run box11394_9_gram22_left_eq box11394_9_gram22_right_eq box11394_9_gram23_checked box11394_9_gram26_checked

def box11394_9_gram14 : Tree 12 := .split 0 0x0 5 10 (60720580351597) box11394_9_gram15 box11394_9_gram22
private theorem box11394_9_gram14_checked : box11394_9_gram14.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box11394_9_gram14_run box11394_9_gram14_left_eq box11394_9_gram14_right_eq box11394_9_gram15_checked box11394_9_gram22_checked

private theorem box11394_9_gram29_run : box11394_9_gram13_right.bind (run row11394Orientation.signs 0 0x0) = box11394_9_gram13_right :=
  run_from_zero row11394Orientation.signs 0 box11394_9_gram13_right

private def box11394_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram13_right 0 0 5 10 (60720580351597) false).map Grid.toRows)
private def box11394_9_gram29_left : Option (Grid 12) := box11394_9_gram29_leftRows.map Grid.ofRows
private theorem box11394_9_gram29_left_eq : splitChild? row11394Orientation.signs box11394_9_gram13_right 0 0 5 10 (60720580351597) false = box11394_9_gram29_left := by decide +kernel

private def box11394_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram13_right 0 0 5 10 (60720580351597) true).map Grid.toRows)
private def box11394_9_gram29_right : Option (Grid 12) := box11394_9_gram29_rightRows.map Grid.ofRows
private theorem box11394_9_gram29_right_eq : splitChild? row11394Orientation.signs box11394_9_gram13_right 0 0 5 10 (60720580351597) true = box11394_9_gram29_right := by decide +kernel

private def box11394_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram29_left.bind (run row11394Orientation.signs 12 0xb276a27676b997b5506260727652708195ba65ba87a582a5))).map Grid.toRows)
private def box11394_9_gram30_run0 : Option (Grid 12) := box11394_9_gram30_run0Rows.map Grid.ofRows
private theorem box11394_9_gram30_run0_eq : (box11394_9_gram29_left.bind (run row11394Orientation.signs 12 0xb276a27676b997b5506260727652708195ba65ba87a582a5)) = box11394_9_gram30_run0 := by decide +kernel

private theorem box11394_9_gram30_run : box11394_9_gram29_left.bind (run row11394Orientation.signs 12 0xb276a27676b997b5506260727652708195ba65ba87a582a5) = box11394_9_gram30_run0 :=
  box11394_9_gram30_run0_eq

private def box11394_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram30_run0 0 0 5 11 (-42060190179956) false).map Grid.toRows)
private def box11394_9_gram30_left : Option (Grid 12) := box11394_9_gram30_leftRows.map Grid.ofRows
private theorem box11394_9_gram30_left_eq : splitChild? row11394Orientation.signs box11394_9_gram30_run0 0 0 5 11 (-42060190179956) false = box11394_9_gram30_left := by decide +kernel

private def box11394_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram30_run0 0 0 5 11 (-42060190179956) true).map Grid.toRows)
private def box11394_9_gram30_right : Option (Grid 12) := box11394_9_gram30_rightRows.map Grid.ofRows
private theorem box11394_9_gram30_right_eq : splitChild? row11394Orientation.signs box11394_9_gram30_run0 0 0 5 11 (-42060190179956) true = box11394_9_gram30_right := by decide +kernel

private def box11394_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram30_left.bind (run row11394Orientation.signs 32 0x9862829092ba86a990b8b09898a6a296869498649254645292ba649842a7a27674b59580985064ba76b9a4b9b49897b5a4b59054506295809850b498609864b5b495905450629850609892a59054506298506098a27690549580985090545062958060989054506276b9609898b597b586a59085905495ba65ba))).map Grid.toRows)
private def box11394_9_gram31_run0 : Option (Grid 12) := box11394_9_gram31_run0Rows.map Grid.ofRows
private theorem box11394_9_gram31_run0_eq : (box11394_9_gram30_left.bind (run row11394Orientation.signs 32 0x9862829092ba86a990b8b09898a6a296869498649254645292ba649842a7a27674b59580985064ba76b9a4b9b49897b5a4b59054506295809850b498609864b5b495905450629850609892a59054506298506098a27690549580985090545062958060989054506276b9609898b597b586a59085905495ba65ba)) = box11394_9_gram31_run0 := by decide +kernel

private def box11394_9_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram31_run0.bind (run row11394Orientation.signs 29 0x9862829092ba86a990b8b09898a6a296869498649254645292ba649842a7a27674b59580985064ba76b9a4b9b49897b5a4b59054506295809850))).map Grid.toRows)
private def box11394_9_gram31_run32 : Option (Grid 12) := box11394_9_gram31_run32Rows.map Grid.ofRows
private theorem box11394_9_gram31_run32_eq : (box11394_9_gram31_run0.bind (run row11394Orientation.signs 29 0x9862829092ba86a990b8b09898a6a296869498649254645292ba649842a7a27674b59580985064ba76b9a4b9b49897b5a4b59054506295809850)) = box11394_9_gram31_run32 := by decide +kernel

private theorem box11394_9_gram31_run : box11394_9_gram30_left.bind (run row11394Orientation.signs 61 0x9862829092ba86a990b8b09898a6a296869498649254645292ba649842a7a27674b59580985064ba76b9a4b9b49897b5a4b59054506295809850b498609864b5b495905450629850609892a59054506298506098a27690549580985090545062958060989054506276b9609898b597b586a59085905495ba65ba) = box11394_9_gram31_run32 :=
  run_from_eq row11394Orientation.signs 32 29 0x9862829092ba86a990b8b09898a6a296869498649254645292ba649842a7a27674b59580985064ba76b9a4b9b49897b5a4b59054506295809850b498609864b5b495905450629850609892a59054506298506098a27690549580985090545062958060989054506276b9609898b597b586a59085905495ba65ba box11394_9_gram31_run0_eq (box11394_9_gram31_run32_eq)

def box11394_9_gram31 : Tree 12 := .close 61 0x9862829092ba86a990b8b09898a6a296869498649254645292ba649842a7a27674b59580985064ba76b9a4b9b49897b5a4b59054506295809850b498609864b5b495905450629850609892a59054506298506098a27690549580985090545062958060989054506276b9609898b597b586a59085905495ba65ba
private theorem box11394_9_gram31_checked : box11394_9_gram31.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box11394_9_gram31_run (by decide +kernel)

private def box11394_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram30_right.bind (run row11394Orientation.signs 15 0x7296927697b5925476ba95ba92ba42b892a895b7a2b698b5a7b582b5b2a5))).map Grid.toRows)
private def box11394_9_gram32_run0 : Option (Grid 12) := box11394_9_gram32_run0Rows.map Grid.ofRows
private theorem box11394_9_gram32_run0_eq : (box11394_9_gram30_right.bind (run row11394Orientation.signs 15 0x7296927697b5925476ba95ba92ba42b892a895b7a2b698b5a7b582b5b2a5)) = box11394_9_gram32_run0 := by decide +kernel

private theorem box11394_9_gram32_run : box11394_9_gram30_right.bind (run row11394Orientation.signs 15 0x7296927697b5925476ba95ba92ba42b892a895b7a2b698b5a7b582b5b2a5) = box11394_9_gram32_run0 :=
  box11394_9_gram32_run0_eq

def box11394_9_gram32 : Tree 12 := .close 15 0x7296927697b5925476ba95ba92ba42b892a895b7a2b698b5a7b582b5b2a5
private theorem box11394_9_gram32_checked : box11394_9_gram32.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box11394_9_gram32_run (by decide +kernel)

def box11394_9_gram30 : Tree 12 := .split 12 0xb276a27676b997b5506260727652708195ba65ba87a582a5 5 11 (-42060190179956) box11394_9_gram31 box11394_9_gram32
private theorem box11394_9_gram30_checked : box11394_9_gram30.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram29_left = true :=
  Tree.checkToFrom_split_eq box11394_9_gram30_run box11394_9_gram30_left_eq box11394_9_gram30_right_eq box11394_9_gram31_checked box11394_9_gram32_checked

private theorem box11394_9_gram33_run : box11394_9_gram29_right.bind (run row11394Orientation.signs 0 0x0) = box11394_9_gram29_right :=
  run_from_zero row11394Orientation.signs 0 box11394_9_gram29_right

private def box11394_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram29_right 0 0 5 11 (-42060190179956) false).map Grid.toRows)
private def box11394_9_gram33_left : Option (Grid 12) := box11394_9_gram33_leftRows.map Grid.ofRows
private theorem box11394_9_gram33_left_eq : splitChild? row11394Orientation.signs box11394_9_gram29_right 0 0 5 11 (-42060190179956) false = box11394_9_gram33_left := by decide +kernel

private def box11394_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram29_right 0 0 5 11 (-42060190179956) true).map Grid.toRows)
private def box11394_9_gram33_right : Option (Grid 12) := box11394_9_gram33_rightRows.map Grid.ofRows
private theorem box11394_9_gram33_right_eq : splitChild? row11394Orientation.signs box11394_9_gram29_right 0 0 5 11 (-42060190179956) true = box11394_9_gram33_right := by decide +kernel

private def box11394_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram33_left.bind (run row11394Orientation.signs 3 0x8750708187b5))).map Grid.toRows)
private def box11394_9_gram34_run0 : Option (Grid 12) := box11394_9_gram34_run0Rows.map Grid.ofRows
private theorem box11394_9_gram34_run0_eq : (box11394_9_gram33_left.bind (run row11394Orientation.signs 3 0x8750708187b5)) = box11394_9_gram34_run0 := by decide +kernel

private theorem box11394_9_gram34_run : box11394_9_gram33_left.bind (run row11394Orientation.signs 3 0x8750708187b5) = box11394_9_gram34_run0 :=
  box11394_9_gram34_run0_eq

private def box11394_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram34_run0 0 0 5 10 (79422167096438) false).map Grid.toRows)
private def box11394_9_gram34_left : Option (Grid 12) := box11394_9_gram34_leftRows.map Grid.ofRows
private theorem box11394_9_gram34_left_eq : splitChild? row11394Orientation.signs box11394_9_gram34_run0 0 0 5 10 (79422167096438) false = box11394_9_gram34_left := by decide +kernel

private def box11394_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram34_run0 0 0 5 10 (79422167096438) true).map Grid.toRows)
private def box11394_9_gram34_right : Option (Grid 12) := box11394_9_gram34_rightRows.map Grid.ofRows
private theorem box11394_9_gram34_right_eq : splitChild? row11394Orientation.signs box11394_9_gram34_run0 0 0 5 10 (79422167096438) true = box11394_9_gram34_right := by decide +kernel

private def box11394_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram34_left.bind (run row11394Orientation.signs 23 0x52a8a29682969286829598649254645264baa4b942b898a6b27664b598a586a576a592a582a5b495a26595ba65ba))).map Grid.toRows)
private def box11394_9_gram35_run0 : Option (Grid 12) := box11394_9_gram35_run0Rows.map Grid.ofRows
private theorem box11394_9_gram35_run0_eq : (box11394_9_gram34_left.bind (run row11394Orientation.signs 23 0x52a8a29682969286829598649254645264baa4b942b898a6b27664b598a586a576a592a582a5b495a26595ba65ba)) = box11394_9_gram35_run0 := by decide +kernel

private theorem box11394_9_gram35_run : box11394_9_gram34_left.bind (run row11394Orientation.signs 23 0x52a8a29682969286829598649254645264baa4b942b898a6b27664b598a586a576a592a582a5b495a26595ba65ba) = box11394_9_gram35_run0 :=
  box11394_9_gram35_run0_eq

def box11394_9_gram35 : Tree 12 := .close 23 0x52a8a29682969286829598649254645264baa4b942b898a6b27664b598a586a576a592a582a5b495a26595ba65ba
private theorem box11394_9_gram35_checked : box11394_9_gram35.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram34_left = true :=
  Tree.checkToFrom_close_eq box11394_9_gram35_run (by decide +kernel)

private def box11394_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram34_right.bind (run row11394Orientation.signs 21 0xb2a9b296a29692869285925482712130321042b82187b27698b576b586a582a5b495a26595ba65bab8a5))).map Grid.toRows)
private def box11394_9_gram36_run0 : Option (Grid 12) := box11394_9_gram36_run0Rows.map Grid.ofRows
private theorem box11394_9_gram36_run0_eq : (box11394_9_gram34_right.bind (run row11394Orientation.signs 21 0xb2a9b296a29692869285925482712130321042b82187b27698b576b586a582a5b495a26595ba65bab8a5)) = box11394_9_gram36_run0 := by decide +kernel

private theorem box11394_9_gram36_run : box11394_9_gram34_right.bind (run row11394Orientation.signs 21 0xb2a9b296a29692869285925482712130321042b82187b27698b576b586a582a5b495a26595ba65bab8a5) = box11394_9_gram36_run0 :=
  box11394_9_gram36_run0_eq

def box11394_9_gram36 : Tree 12 := .close 21 0xb2a9b296a29692869285925482712130321042b82187b27698b576b586a582a5b495a26595ba65bab8a5
private theorem box11394_9_gram36_checked : box11394_9_gram36.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram34_right = true :=
  Tree.checkToFrom_close_eq box11394_9_gram36_run (by decide +kernel)

def box11394_9_gram34 : Tree 12 := .split 3 0x8750708187b5 5 10 (79422167096438) box11394_9_gram35 box11394_9_gram36
private theorem box11394_9_gram34_checked : box11394_9_gram34.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram33_left = true :=
  Tree.checkToFrom_split_eq box11394_9_gram34_run box11394_9_gram34_left_eq box11394_9_gram34_right_eq box11394_9_gram35_checked box11394_9_gram36_checked

private def box11394_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram33_right.bind (run row11394Orientation.signs 32 0x72a997b692b6b296a2967296b27692769254769292ba76b942b897b6b27682a59254769292ba42b8a2b6b27682a57692827192ba76b9a2b692a6b27697b576b59254425395ba65ba53b7a2b687b5b275))).map Grid.toRows)
private def box11394_9_gram37_run0 : Option (Grid 12) := box11394_9_gram37_run0Rows.map Grid.ofRows
private theorem box11394_9_gram37_run0_eq : (box11394_9_gram33_right.bind (run row11394Orientation.signs 32 0x72a997b692b6b296a2967296b27692769254769292ba76b942b897b6b27682a59254769292ba42b8a2b6b27682a57692827192ba76b9a2b692a6b27697b576b59254425395ba65ba53b7a2b687b5b275)) = box11394_9_gram37_run0 := by decide +kernel

private def box11394_9_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram37_run0.bind (run row11394Orientation.signs 8 0x72a997b692b6b296a2967296b2769276))).map Grid.toRows)
private def box11394_9_gram37_run32 : Option (Grid 12) := box11394_9_gram37_run32Rows.map Grid.ofRows
private theorem box11394_9_gram37_run32_eq : (box11394_9_gram37_run0.bind (run row11394Orientation.signs 8 0x72a997b692b6b296a2967296b2769276)) = box11394_9_gram37_run32 := by decide +kernel

private theorem box11394_9_gram37_run : box11394_9_gram33_right.bind (run row11394Orientation.signs 40 0x72a997b692b6b296a2967296b27692769254769292ba76b942b897b6b27682a59254769292ba42b8a2b6b27682a57692827192ba76b9a2b692a6b27697b576b59254425395ba65ba53b7a2b687b5b275) = box11394_9_gram37_run32 :=
  run_from_eq row11394Orientation.signs 32 8 0x72a997b692b6b296a2967296b27692769254769292ba76b942b897b6b27682a59254769292ba42b8a2b6b27682a57692827192ba76b9a2b692a6b27697b576b59254425395ba65ba53b7a2b687b5b275 box11394_9_gram37_run0_eq (box11394_9_gram37_run32_eq)

def box11394_9_gram37 : Tree 12 := .close 40 0x72a997b692b6b296a2967296b27692769254769292ba76b942b897b6b27682a59254769292ba42b8a2b6b27682a57692827192ba76b9a2b692a6b27697b576b59254425395ba65ba53b7a2b687b5b275
private theorem box11394_9_gram37_checked : box11394_9_gram37.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram33_right = true :=
  Tree.checkToFrom_close_eq box11394_9_gram37_run (by decide +kernel)

def box11394_9_gram33 : Tree 12 := .split 0 0x0 5 11 (-42060190179956) box11394_9_gram34 box11394_9_gram37
private theorem box11394_9_gram33_checked : box11394_9_gram33.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram29_right = true :=
  Tree.checkToFrom_split_eq box11394_9_gram33_run box11394_9_gram33_left_eq box11394_9_gram33_right_eq box11394_9_gram34_checked box11394_9_gram37_checked

def box11394_9_gram29 : Tree 12 := .split 0 0x0 5 10 (60720580351597) box11394_9_gram30 box11394_9_gram33
private theorem box11394_9_gram29_checked : box11394_9_gram29.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box11394_9_gram29_run box11394_9_gram29_left_eq box11394_9_gram29_right_eq box11394_9_gram30_checked box11394_9_gram33_checked

def box11394_9_gram13 : Tree 12 := .split 0 0x0 5 11 (-60802973497997) box11394_9_gram14 box11394_9_gram29
private theorem box11394_9_gram13_checked : box11394_9_gram13.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box11394_9_gram13_run box11394_9_gram13_left_eq box11394_9_gram13_right_eq box11394_9_gram14_checked box11394_9_gram29_checked

private def box11394_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram12_right.bind (run row11394Orientation.signs 4 0x875353a853a782a5))).map Grid.toRows)
private def box11394_9_gram38_run0 : Option (Grid 12) := box11394_9_gram38_run0Rows.map Grid.ofRows
private theorem box11394_9_gram38_run0_eq : (box11394_9_gram12_right.bind (run row11394Orientation.signs 4 0x875353a853a782a5)) = box11394_9_gram38_run0 := by decide +kernel

private theorem box11394_9_gram38_run : box11394_9_gram12_right.bind (run row11394Orientation.signs 4 0x875353a853a782a5) = box11394_9_gram38_run0 :=
  box11394_9_gram38_run0_eq

private def box11394_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram38_run0 0 0 5 11 (-60802973497997) false).map Grid.toRows)
private def box11394_9_gram38_left : Option (Grid 12) := box11394_9_gram38_leftRows.map Grid.ofRows
private theorem box11394_9_gram38_left_eq : splitChild? row11394Orientation.signs box11394_9_gram38_run0 0 0 5 11 (-60802973497997) false = box11394_9_gram38_left := by decide +kernel

private def box11394_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram38_run0 0 0 5 11 (-60802973497997) true).map Grid.toRows)
private def box11394_9_gram38_right : Option (Grid 12) := box11394_9_gram38_rightRows.map Grid.ofRows
private theorem box11394_9_gram38_right_eq : splitChild? row11394Orientation.signs box11394_9_gram38_run0 0 0 5 11 (-60802973497997) true = box11394_9_gram38_right := by decide +kernel

private def box11394_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram38_left.bind (run row11394Orientation.signs 32 0x92b6b2a692a6a28582b4b2548243b452324121304320321092ba42baa4b9b4a921b8b2a692a682a5b1a5b1838143a5b240314320a4b9b4a942b8a2b6b2a6a4b5a2b582b5b4a5))).map Grid.toRows)
private def box11394_9_gram39_run0 : Option (Grid 12) := box11394_9_gram39_run0Rows.map Grid.ofRows
private theorem box11394_9_gram39_run0_eq : (box11394_9_gram38_left.bind (run row11394Orientation.signs 32 0x92b6b2a692a6a28582b4b2548243b452324121304320321092ba42baa4b9b4a921b8b2a692a682a5b1a5b1838143a5b240314320a4b9b4a942b8a2b6b2a6a4b5a2b582b5b4a5)) = box11394_9_gram39_run0 := by decide +kernel

private def box11394_9_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram39_run0.bind (run row11394Orientation.signs 3 0x92b6b2a692a6))).map Grid.toRows)
private def box11394_9_gram39_run32 : Option (Grid 12) := box11394_9_gram39_run32Rows.map Grid.ofRows
private theorem box11394_9_gram39_run32_eq : (box11394_9_gram39_run0.bind (run row11394Orientation.signs 3 0x92b6b2a692a6)) = box11394_9_gram39_run32 := by decide +kernel

private theorem box11394_9_gram39_run : box11394_9_gram38_left.bind (run row11394Orientation.signs 35 0x92b6b2a692a6a28582b4b2548243b452324121304320321092ba42baa4b9b4a921b8b2a692a682a5b1a5b1838143a5b240314320a4b9b4a942b8a2b6b2a6a4b5a2b582b5b4a5) = box11394_9_gram39_run32 :=
  run_from_eq row11394Orientation.signs 32 3 0x92b6b2a692a6a28582b4b2548243b452324121304320321092ba42baa4b9b4a921b8b2a692a682a5b1a5b1838143a5b240314320a4b9b4a942b8a2b6b2a6a4b5a2b582b5b4a5 box11394_9_gram39_run0_eq (box11394_9_gram39_run32_eq)

def box11394_9_gram39 : Tree 12 := .close 35 0x92b6b2a692a6a28582b4b2548243b452324121304320321092ba42baa4b9b4a921b8b2a692a682a5b1a5b1838143a5b240314320a4b9b4a942b8a2b6b2a6a4b5a2b582b5b4a5
private theorem box11394_9_gram39_checked : box11394_9_gram39.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram38_left = true :=
  Tree.checkToFrom_close_eq box11394_9_gram39_run (by decide +kernel)

private def box11394_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram38_right.bind (run row11394Orientation.signs 1 0x87b5))).map Grid.toRows)
private def box11394_9_gram40_run0 : Option (Grid 12) := box11394_9_gram40_run0Rows.map Grid.ofRows
private theorem box11394_9_gram40_run0_eq : (box11394_9_gram38_right.bind (run row11394Orientation.signs 1 0x87b5)) = box11394_9_gram40_run0 := by decide +kernel

private theorem box11394_9_gram40_run : box11394_9_gram38_right.bind (run row11394Orientation.signs 1 0x87b5) = box11394_9_gram40_run0 :=
  box11394_9_gram40_run0_eq

private def box11394_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram40_run0 0 0 5 10 (135408547554543) false).map Grid.toRows)
private def box11394_9_gram40_left : Option (Grid 12) := box11394_9_gram40_leftRows.map Grid.ofRows
private theorem box11394_9_gram40_left_eq : splitChild? row11394Orientation.signs box11394_9_gram40_run0 0 0 5 10 (135408547554543) false = box11394_9_gram40_left := by decide +kernel

private def box11394_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram40_run0 0 0 5 10 (135408547554543) true).map Grid.toRows)
private def box11394_9_gram40_right : Option (Grid 12) := box11394_9_gram40_rightRows.map Grid.ofRows
private theorem box11394_9_gram40_right_eq : splitChild? row11394Orientation.signs box11394_9_gram40_run0 0 0 5 10 (135408547554543) true = box11394_9_gram40_right := by decide +kernel

private def box11394_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram40_left.bind (run row11394Orientation.signs 2 0x814382a5))).map Grid.toRows)
private def box11394_9_gram41_run0 : Option (Grid 12) := box11394_9_gram41_run0Rows.map Grid.ofRows
private theorem box11394_9_gram41_run0_eq : (box11394_9_gram40_left.bind (run row11394Orientation.signs 2 0x814382a5)) = box11394_9_gram41_run0 := by decide +kernel

private theorem box11394_9_gram41_run : box11394_9_gram40_left.bind (run row11394Orientation.signs 2 0x814382a5) = box11394_9_gram41_run0 :=
  box11394_9_gram41_run0_eq

private def box11394_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram41_run0 0 0 5 11 (-42060190179956) false).map Grid.toRows)
private def box11394_9_gram41_left : Option (Grid 12) := box11394_9_gram41_leftRows.map Grid.ofRows
private theorem box11394_9_gram41_left_eq : splitChild? row11394Orientation.signs box11394_9_gram41_run0 0 0 5 11 (-42060190179956) false = box11394_9_gram41_left := by decide +kernel

private def box11394_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_9_gram41_run0 0 0 5 11 (-42060190179956) true).map Grid.toRows)
private def box11394_9_gram41_right : Option (Grid 12) := box11394_9_gram41_rightRows.map Grid.ofRows
private theorem box11394_9_gram41_right_eq : splitChild? row11394Orientation.signs box11394_9_gram41_run0 0 0 5 11 (-42060190179956) true = box11394_9_gram41_right := by decide +kernel

private def box11394_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram41_left.bind (run row11394Orientation.signs 30 0xa2b6b2a6a285b254b4528271872121303210b4a942b821b8a2b6b2a682a5b1a5a285a172827121303210a4b9b4a92187a2b687b5a4b5b4a5b285b175))).map Grid.toRows)
private def box11394_9_gram42_run0 : Option (Grid 12) := box11394_9_gram42_run0Rows.map Grid.ofRows
private theorem box11394_9_gram42_run0_eq : (box11394_9_gram41_left.bind (run row11394Orientation.signs 30 0xa2b6b2a6a285b254b4528271872121303210b4a942b821b8a2b6b2a682a5b1a5a285a172827121303210a4b9b4a92187a2b687b5a4b5b4a5b285b175)) = box11394_9_gram42_run0 := by decide +kernel

private theorem box11394_9_gram42_run : box11394_9_gram41_left.bind (run row11394Orientation.signs 30 0xa2b6b2a6a285b254b4528271872121303210b4a942b821b8a2b6b2a682a5b1a5a285a172827121303210a4b9b4a92187a2b687b5a4b5b4a5b285b175) = box11394_9_gram42_run0 :=
  box11394_9_gram42_run0_eq

def box11394_9_gram42 : Tree 12 := .close 30 0xa2b6b2a6a285b254b4528271872121303210b4a942b821b8a2b6b2a682a5b1a5a285a172827121303210a4b9b4a92187a2b687b5a4b5b4a5b285b175
private theorem box11394_9_gram42_checked : box11394_9_gram42.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram41_left = true :=
  Tree.checkToFrom_close_eq box11394_9_gram42_run (by decide +kernel)

private def box11394_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram41_right.bind (run row11394Orientation.signs 15 0xa2b6b2a6a28582718721213032102187a2b6b27687b576b5b27581728271))).map Grid.toRows)
private def box11394_9_gram43_run0 : Option (Grid 12) := box11394_9_gram43_run0Rows.map Grid.ofRows
private theorem box11394_9_gram43_run0_eq : (box11394_9_gram41_right.bind (run row11394Orientation.signs 15 0xa2b6b2a6a28582718721213032102187a2b6b27687b576b5b27581728271)) = box11394_9_gram43_run0 := by decide +kernel

private theorem box11394_9_gram43_run : box11394_9_gram41_right.bind (run row11394Orientation.signs 15 0xa2b6b2a6a28582718721213032102187a2b6b27687b576b5b27581728271) = box11394_9_gram43_run0 :=
  box11394_9_gram43_run0_eq

def box11394_9_gram43 : Tree 12 := .close 15 0xa2b6b2a6a28582718721213032102187a2b6b27687b576b5b27581728271
private theorem box11394_9_gram43_checked : box11394_9_gram43.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram41_right = true :=
  Tree.checkToFrom_close_eq box11394_9_gram43_run (by decide +kernel)

def box11394_9_gram41 : Tree 12 := .split 2 0x814382a5 5 11 (-42060190179956) box11394_9_gram42 box11394_9_gram43
private theorem box11394_9_gram41_checked : box11394_9_gram41.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram40_left = true :=
  Tree.checkToFrom_split_eq box11394_9_gram41_run box11394_9_gram41_left_eq box11394_9_gram41_right_eq box11394_9_gram42_checked box11394_9_gram43_checked

private def box11394_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_9_gram40_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175))).map Grid.toRows)
private def box11394_9_gram44_run0 : Option (Grid 12) := box11394_9_gram44_run0Rows.map Grid.ofRows
private theorem box11394_9_gram44_run0_eq : (box11394_9_gram40_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175)) = box11394_9_gram44_run0 := by decide +kernel

private theorem box11394_9_gram44_run : box11394_9_gram40_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175) = box11394_9_gram44_run0 :=
  box11394_9_gram44_run0_eq

def box11394_9_gram44 : Tree 12 := .close 6 0x312021a7a2b6b2a6a275a175
private theorem box11394_9_gram44_checked : box11394_9_gram44.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram40_right = true :=
  Tree.checkToFrom_close_eq box11394_9_gram44_run (by decide +kernel)

def box11394_9_gram40 : Tree 12 := .split 1 0x87b5 5 10 (135408547554543) box11394_9_gram41 box11394_9_gram44
private theorem box11394_9_gram40_checked : box11394_9_gram40.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram38_right = true :=
  Tree.checkToFrom_split_eq box11394_9_gram40_run box11394_9_gram40_left_eq box11394_9_gram40_right_eq box11394_9_gram41_checked box11394_9_gram44_checked

def box11394_9_gram38 : Tree 12 := .split 4 0x875353a853a782a5 5 11 (-60802973497997) box11394_9_gram39 box11394_9_gram40
private theorem box11394_9_gram38_checked : box11394_9_gram38.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box11394_9_gram38_run box11394_9_gram38_left_eq box11394_9_gram38_right_eq box11394_9_gram39_checked box11394_9_gram40_checked

def box11394_9_gram12 : Tree 12 := .split 0 0x0 5 10 (98123753841280) box11394_9_gram13 box11394_9_gram38
private theorem box11394_9_gram12_checked : box11394_9_gram12.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box11394_9_gram12_run box11394_9_gram12_left_eq box11394_9_gram12_right_eq box11394_9_gram13_checked box11394_9_gram38_checked

def box11394_9_gram0 : Tree 12 := .split 27 0xb580b4a9a571a4b9b4a951a7b084a1722130a4b9b4a9a4b9b4a940313270a4b9b4a9a2b6b2764381b384a384a1848143b372b0724381 5 11 (-98288540134080) box11394_9_gram1 box11394_9_gram12
private theorem box11394_9_gram0_checked : box11394_9_gram0.checkToFrom row11394Orientation.signs (fun _ => false) box11394_9_start = true :=
  Tree.checkToFrom_split_eq box11394_9_gram0_run box11394_9_gram0_left_eq box11394_9_gram0_right_eq box11394_9_gram1_checked box11394_9_gram12_checked

def box11394_9 : CoherenceTree 12 := .box box11394_9_gram0

theorem box11394_9_checked : box11394_9.withAngles row11394Pattern row11394Orientation.signs row11394Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11394Pattern) (s := row11394Orientation.signs) (cuts := row11394Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box11394_9_gram0)
    box11394_9_start_eq box11394_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
