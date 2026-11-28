module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box08.Bounds

/-! # Gram checks for row 11394 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11394_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram0_left.bind (run row11394Orientation.signs 3 0xa5b874b582b5))).map Grid.toRows)
private def box11394_8_gram1_run0 : Option (Grid 12) := box11394_8_gram1_run0Rows.map Grid.ofRows
private theorem box11394_8_gram1_run0_eq : (box11394_8_gram0_left.bind (run row11394Orientation.signs 3 0xa5b874b582b5)) = box11394_8_gram1_run0 := by decide +kernel

private theorem box11394_8_gram1_run : box11394_8_gram0_left.bind (run row11394Orientation.signs 3 0xa5b874b582b5) = box11394_8_gram1_run0 :=
  box11394_8_gram1_run0_eq

private def box11394_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram1_run0 0 0 5 10 (85360003008407) false).map Grid.toRows)
private def box11394_8_gram1_left : Option (Grid 12) := box11394_8_gram1_leftRows.map Grid.ofRows
private theorem box11394_8_gram1_left_eq : splitChild? row11394Orientation.signs box11394_8_gram1_run0 0 0 5 10 (85360003008407) false = box11394_8_gram1_left := by decide +kernel

private def box11394_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram1_run0 0 0 5 10 (85360003008407) true).map Grid.toRows)
private def box11394_8_gram1_right : Option (Grid 12) := box11394_8_gram1_rightRows.map Grid.ofRows
private theorem box11394_8_gram1_right_eq : splitChild? row11394Orientation.signs box11394_8_gram1_run0 0 0 5 10 (85360003008407) true = box11394_8_gram1_right := by decide +kernel

private theorem box11394_8_gram2_run : box11394_8_gram1_left.bind (run row11394Orientation.signs 0 0x0) = box11394_8_gram1_left :=
  run_from_zero row11394Orientation.signs 0 box11394_8_gram1_left

private def box11394_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram1_left 0 0 5 11 (-136292231574204) false).map Grid.toRows)
private def box11394_8_gram2_left : Option (Grid 12) := box11394_8_gram2_leftRows.map Grid.ofRows
private theorem box11394_8_gram2_left_eq : splitChild? row11394Orientation.signs box11394_8_gram1_left 0 0 5 11 (-136292231574204) false = box11394_8_gram2_left := by decide +kernel

private def box11394_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram1_left 0 0 5 11 (-136292231574204) true).map Grid.toRows)
private def box11394_8_gram2_right : Option (Grid 12) := box11394_8_gram2_rightRows.map Grid.ofRows
private theorem box11394_8_gram2_right_eq : splitChild? row11394Orientation.signs box11394_8_gram1_left 0 0 5 11 (-136292231574204) true = box11394_8_gram2_right := by decide +kernel

private def box11394_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram2_left.bind (run row11394Orientation.signs 14 0x43a2a372a7427432432042baa4b932a8a2b6b2a674b5a2b582b5b485))).map Grid.toRows)
private def box11394_8_gram3_run0 : Option (Grid 12) := box11394_8_gram3_run0Rows.map Grid.ofRows
private theorem box11394_8_gram3_run0_eq : (box11394_8_gram2_left.bind (run row11394Orientation.signs 14 0x43a2a372a7427432432042baa4b932a8a2b6b2a674b5a2b582b5b485)) = box11394_8_gram3_run0 := by decide +kernel

private theorem box11394_8_gram3_run : box11394_8_gram2_left.bind (run row11394Orientation.signs 14 0x43a2a372a7427432432042baa4b932a8a2b6b2a674b5a2b582b5b485) = box11394_8_gram3_run0 :=
  box11394_8_gram3_run0_eq

def box11394_8_gram3 : Tree 12 := .close 14 0x43a2a372a7427432432042baa4b932a8a2b6b2a674b5a2b582b5b485
private theorem box11394_8_gram3_checked : box11394_8_gram3.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box11394_8_gram3_run (by decide +kernel)

private def box11394_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram2_right.bind (run row11394Orientation.signs 2 0x74b582b5))).map Grid.toRows)
private def box11394_8_gram4_run0 : Option (Grid 12) := box11394_8_gram4_run0Rows.map Grid.ofRows
private theorem box11394_8_gram4_run0_eq : (box11394_8_gram2_right.bind (run row11394Orientation.signs 2 0x74b582b5)) = box11394_8_gram4_run0 := by decide +kernel

private theorem box11394_8_gram4_run : box11394_8_gram2_right.bind (run row11394Orientation.signs 2 0x74b582b5) = box11394_8_gram4_run0 :=
  box11394_8_gram4_run0_eq

private def box11394_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram4_run0 0 0 5 10 (53795518703249) false).map Grid.toRows)
private def box11394_8_gram4_left : Option (Grid 12) := box11394_8_gram4_leftRows.map Grid.ofRows
private theorem box11394_8_gram4_left_eq : splitChild? row11394Orientation.signs box11394_8_gram4_run0 0 0 5 10 (53795518703249) false = box11394_8_gram4_left := by decide +kernel

private def box11394_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram4_run0 0 0 5 10 (53795518703249) true).map Grid.toRows)
private def box11394_8_gram4_right : Option (Grid 12) := box11394_8_gram4_rightRows.map Grid.ofRows
private theorem box11394_8_gram4_right_eq : splitChild? row11394Orientation.signs box11394_8_gram4_run0 0 0 5 10 (53795518703249) true = box11394_8_gram4_right := by decide +kernel

private theorem box11394_8_gram5_run : box11394_8_gram4_left.bind (run row11394Orientation.signs 0 0x0) = box11394_8_gram4_left :=
  run_from_zero row11394Orientation.signs 0 box11394_8_gram4_left

private def box11394_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram4_left 0 0 5 11 (-117282032044852) false).map Grid.toRows)
private def box11394_8_gram5_left : Option (Grid 12) := box11394_8_gram5_leftRows.map Grid.ofRows
private theorem box11394_8_gram5_left_eq : splitChild? row11394Orientation.signs box11394_8_gram4_left 0 0 5 11 (-117282032044852) false = box11394_8_gram5_left := by decide +kernel

private def box11394_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram4_left 0 0 5 11 (-117282032044852) true).map Grid.toRows)
private def box11394_8_gram5_right : Option (Grid 12) := box11394_8_gram5_rightRows.map Grid.ofRows
private theorem box11394_8_gram5_right_eq : splitChild? row11394Orientation.signs box11394_8_gram4_left 0 0 5 11 (-117282032044852) true = box11394_8_gram5_right := by decide +kernel

private def box11394_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram5_left.bind (run row11394Orientation.signs 26 0xa7427432324121304320a4b9b4a932a8a2b6b2a642a5a3857285a2548753a4b953b853b742a7a2b6b2a687b574b5a2b582b5b485))).map Grid.toRows)
private def box11394_8_gram6_run0 : Option (Grid 12) := box11394_8_gram6_run0Rows.map Grid.ofRows
private theorem box11394_8_gram6_run0_eq : (box11394_8_gram5_left.bind (run row11394Orientation.signs 26 0xa7427432324121304320a4b9b4a932a8a2b6b2a642a5a3857285a2548753a4b953b853b742a7a2b6b2a687b574b5a2b582b5b485)) = box11394_8_gram6_run0 := by decide +kernel

private theorem box11394_8_gram6_run : box11394_8_gram5_left.bind (run row11394Orientation.signs 26 0xa7427432324121304320a4b9b4a932a8a2b6b2a642a5a3857285a2548753a4b953b853b742a7a2b6b2a687b574b5a2b582b5b485) = box11394_8_gram6_run0 :=
  box11394_8_gram6_run0_eq

def box11394_8_gram6 : Tree 12 := .close 26 0xa7427432324121304320a4b9b4a932a8a2b6b2a642a5a3857285a2548753a4b953b853b742a7a2b6b2a687b574b5a2b582b5b485
private theorem box11394_8_gram6_checked : box11394_8_gram6.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box11394_8_gram6_run (by decide +kernel)

private def box11394_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram5_right.bind (run row11394Orientation.signs 2 0x427574b5))).map Grid.toRows)
private def box11394_8_gram7_run0 : Option (Grid 12) := box11394_8_gram7_run0Rows.map Grid.ofRows
private theorem box11394_8_gram7_run0_eq : (box11394_8_gram5_right.bind (run row11394Orientation.signs 2 0x427574b5)) = box11394_8_gram7_run0 := by decide +kernel

private theorem box11394_8_gram7_run : box11394_8_gram5_right.bind (run row11394Orientation.signs 2 0x427574b5) = box11394_8_gram7_run0 :=
  box11394_8_gram7_run0_eq

private def box11394_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram7_run0 0 0 5 10 (38013276550670) false).map Grid.toRows)
private def box11394_8_gram7_left : Option (Grid 12) := box11394_8_gram7_leftRows.map Grid.ofRows
private theorem box11394_8_gram7_left_eq : splitChild? row11394Orientation.signs box11394_8_gram7_run0 0 0 5 10 (38013276550670) false = box11394_8_gram7_left := by decide +kernel

private def box11394_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram7_run0 0 0 5 10 (38013276550670) true).map Grid.toRows)
private def box11394_8_gram7_right : Option (Grid 12) := box11394_8_gram7_rightRows.map Grid.ofRows
private theorem box11394_8_gram7_right_eq : splitChild? row11394Orientation.signs box11394_8_gram7_run0 0 0 5 10 (38013276550670) true = box11394_8_gram7_right := by decide +kernel

private def box11394_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram7_left.bind (run row11394Orientation.signs 9 0x9654645295ba65ba64baa4b964b9b4a9a485))).map Grid.toRows)
private def box11394_8_gram8_run0 : Option (Grid 12) := box11394_8_gram8_run0Rows.map Grid.ofRows
private theorem box11394_8_gram8_run0_eq : (box11394_8_gram7_left.bind (run row11394Orientation.signs 9 0x9654645295ba65ba64baa4b964b9b4a9a485)) = box11394_8_gram8_run0 := by decide +kernel

private theorem box11394_8_gram8_run : box11394_8_gram7_left.bind (run row11394Orientation.signs 9 0x9654645295ba65ba64baa4b964b9b4a9a485) = box11394_8_gram8_run0 :=
  box11394_8_gram8_run0_eq

def box11394_8_gram8 : Tree 12 := .close 9 0x9654645295ba65ba64baa4b964b9b4a9a485
private theorem box11394_8_gram8_checked : box11394_8_gram8.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box11394_8_gram8_run (by decide +kernel)

private def box11394_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram7_right.bind (run row11394Orientation.signs 22 0x9654645242a7a497649797b664757694645242a7a2b697b574b576a5b2a5b495647595ba65baa7b574a5a475))).map Grid.toRows)
private def box11394_8_gram9_run0 : Option (Grid 12) := box11394_8_gram9_run0Rows.map Grid.ofRows
private theorem box11394_8_gram9_run0_eq : (box11394_8_gram7_right.bind (run row11394Orientation.signs 22 0x9654645242a7a497649797b664757694645242a7a2b697b574b576a5b2a5b495647595ba65baa7b574a5a475)) = box11394_8_gram9_run0 := by decide +kernel

private theorem box11394_8_gram9_run : box11394_8_gram7_right.bind (run row11394Orientation.signs 22 0x9654645242a7a497649797b664757694645242a7a2b697b574b576a5b2a5b495647595ba65baa7b574a5a475) = box11394_8_gram9_run0 :=
  box11394_8_gram9_run0_eq

def box11394_8_gram9 : Tree 12 := .close 22 0x9654645242a7a497649797b664757694645242a7a2b697b574b576a5b2a5b495647595ba65baa7b574a5a475
private theorem box11394_8_gram9_checked : box11394_8_gram9.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box11394_8_gram9_run (by decide +kernel)

def box11394_8_gram7 : Tree 12 := .split 2 0x427574b5 5 10 (38013276550670) box11394_8_gram8 box11394_8_gram9
private theorem box11394_8_gram7_checked : box11394_8_gram7.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box11394_8_gram7_run box11394_8_gram7_left_eq box11394_8_gram7_right_eq box11394_8_gram8_checked box11394_8_gram9_checked

def box11394_8_gram5 : Tree 12 := .split 0 0x0 5 11 (-117282032044852) box11394_8_gram6 box11394_8_gram7
private theorem box11394_8_gram5_checked : box11394_8_gram5.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box11394_8_gram5_run box11394_8_gram5_left_eq box11394_8_gram5_right_eq box11394_8_gram6_checked box11394_8_gram7_checked

private def box11394_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram4_right.bind (run row11394Orientation.signs 32 0x4320321021b8b2a682a542a5a254b154814381b24031213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143b172a17240314320a4b9b4a942a751a7a2b6b2a6a2b5b4a574a5b1a5a475))).map Grid.toRows)
private def box11394_8_gram10_run0 : Option (Grid 12) := box11394_8_gram10_run0Rows.map Grid.ofRows
private theorem box11394_8_gram10_run0_eq : (box11394_8_gram4_right.bind (run row11394Orientation.signs 32 0x4320321021b8b2a682a542a5a254b154814381b24031213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143b172a17240314320a4b9b4a942a751a7a2b6b2a6a2b5b4a574a5b1a5a475)) = box11394_8_gram10_run0 := by decide +kernel

private def box11394_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram10_run0.bind (run row11394Orientation.signs 8 0x4320321021b8b2a682a542a5a254b154))).map Grid.toRows)
private def box11394_8_gram10_run32 : Option (Grid 12) := box11394_8_gram10_run32Rows.map Grid.ofRows
private theorem box11394_8_gram10_run32_eq : (box11394_8_gram10_run0.bind (run row11394Orientation.signs 8 0x4320321021b8b2a682a542a5a254b154)) = box11394_8_gram10_run32 := by decide +kernel

private theorem box11394_8_gram10_run : box11394_8_gram4_right.bind (run row11394Orientation.signs 40 0x4320321021b8b2a682a542a5a254b154814381b24031213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143b172a17240314320a4b9b4a942a751a7a2b6b2a6a2b5b4a574a5b1a5a475) = box11394_8_gram10_run32 :=
  run_from_eq row11394Orientation.signs 32 8 0x4320321021b8b2a682a542a5a254b154814381b24031213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143b172a17240314320a4b9b4a942a751a7a2b6b2a6a2b5b4a574a5b1a5a475 box11394_8_gram10_run0_eq (box11394_8_gram10_run32_eq)

def box11394_8_gram10 : Tree 12 := .close 40 0x4320321021b8b2a682a542a5a254b154814381b24031213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143b172a17240314320a4b9b4a942a751a7a2b6b2a6a2b5b4a574a5b1a5a475
private theorem box11394_8_gram10_checked : box11394_8_gram10.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box11394_8_gram10_run (by decide +kernel)

def box11394_8_gram4 : Tree 12 := .split 2 0x74b582b5 5 10 (53795518703249) box11394_8_gram5 box11394_8_gram10
private theorem box11394_8_gram4_checked : box11394_8_gram4.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box11394_8_gram4_run box11394_8_gram4_left_eq box11394_8_gram4_right_eq box11394_8_gram5_checked box11394_8_gram10_checked

def box11394_8_gram2 : Tree 12 := .split 0 0x0 5 11 (-136292231574204) box11394_8_gram3 box11394_8_gram4
private theorem box11394_8_gram2_checked : box11394_8_gram2.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box11394_8_gram2_run box11394_8_gram2_left_eq box11394_8_gram2_right_eq box11394_8_gram3_checked box11394_8_gram4_checked

private def box11394_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram1_right.bind (run row11394Orientation.signs 18 0x43a2a372324121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a285a475))).map Grid.toRows)
private def box11394_8_gram11_run0 : Option (Grid 12) := box11394_8_gram11_run0Rows.map Grid.ofRows
private theorem box11394_8_gram11_run0_eq : (box11394_8_gram1_right.bind (run row11394Orientation.signs 18 0x43a2a372324121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a285a475)) = box11394_8_gram11_run0 := by decide +kernel

private theorem box11394_8_gram11_run : box11394_8_gram1_right.bind (run row11394Orientation.signs 18 0x43a2a372324121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a285a475) = box11394_8_gram11_run0 :=
  box11394_8_gram11_run0_eq

def box11394_8_gram11 : Tree 12 := .close 18 0x43a2a372324121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a285a475
private theorem box11394_8_gram11_checked : box11394_8_gram11.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box11394_8_gram11_run (by decide +kernel)

def box11394_8_gram1 : Tree 12 := .split 3 0xa5b874b582b5 5 10 (85360003008407) box11394_8_gram2 box11394_8_gram11
theorem box11394_8_gram1_checked : box11394_8_gram1.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box11394_8_gram1_run box11394_8_gram1_left_eq box11394_8_gram1_right_eq box11394_8_gram2_checked box11394_8_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
