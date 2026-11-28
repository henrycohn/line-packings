module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box13.Bounds

/-! # Gram checks for row 22008 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box22008_13_gram2_run : box22008_13_gram1_left.bind (run row22008Orientation.signs 0 0x0) = box22008_13_gram1_left :=
  run_from_zero row22008Orientation.signs 0 box22008_13_gram1_left

private def box22008_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram1_left 0 0 1 11 (69881662560329) false).map Grid.toRows)
private def box22008_13_gram2_left : Option (Grid 12) := box22008_13_gram2_leftRows.map Grid.ofRows
private theorem box22008_13_gram2_left_eq : splitChild? row22008Orientation.signs box22008_13_gram1_left 0 0 1 11 (69881662560329) false = box22008_13_gram2_left := by decide +kernel

private def box22008_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram1_left 0 0 1 11 (69881662560329) true).map Grid.toRows)
private def box22008_13_gram2_right : Option (Grid 12) := box22008_13_gram2_rightRows.map Grid.ofRows
private theorem box22008_13_gram2_right_eq : splitChild? row22008Orientation.signs box22008_13_gram1_left 0 0 1 11 (69881662560329) true = box22008_13_gram2_right := by decide +kernel

private def box22008_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram2_left.bind (run row22008Orientation.signs 1 0xb251))).map Grid.toRows)
private def box22008_13_gram3_run0 : Option (Grid 12) := box22008_13_gram3_run0Rows.map Grid.ofRows
private theorem box22008_13_gram3_run0_eq : (box22008_13_gram2_left.bind (run row22008Orientation.signs 1 0xb251)) = box22008_13_gram3_run0 := by decide +kernel

private theorem box22008_13_gram3_run : box22008_13_gram2_left.bind (run row22008Orientation.signs 1 0xb251) = box22008_13_gram3_run0 :=
  box22008_13_gram3_run0_eq

private def box22008_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram3_run0 0 0 3 11 (-171771638454618) false).map Grid.toRows)
private def box22008_13_gram3_left : Option (Grid 12) := box22008_13_gram3_leftRows.map Grid.ofRows
private theorem box22008_13_gram3_left_eq : splitChild? row22008Orientation.signs box22008_13_gram3_run0 0 0 3 11 (-171771638454618) false = box22008_13_gram3_left := by decide +kernel

private def box22008_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram3_run0 0 0 3 11 (-171771638454618) true).map Grid.toRows)
private def box22008_13_gram3_right : Option (Grid 12) := box22008_13_gram3_rightRows.map Grid.ofRows
private theorem box22008_13_gram3_right_eq : splitChild? row22008Orientation.signs box22008_13_gram3_run0 0 0 3 11 (-171771638454618) true = box22008_13_gram3_right := by decide +kernel

private def box22008_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram3_left.bind (run row22008Orientation.signs 1 0xb031))).map Grid.toRows)
private def box22008_13_gram4_run0 : Option (Grid 12) := box22008_13_gram4_run0Rows.map Grid.ofRows
private theorem box22008_13_gram4_run0_eq : (box22008_13_gram3_left.bind (run row22008Orientation.signs 1 0xb031)) = box22008_13_gram4_run0 := by decide +kernel

private theorem box22008_13_gram4_run : box22008_13_gram3_left.bind (run row22008Orientation.signs 1 0xb031) = box22008_13_gram4_run0 :=
  box22008_13_gram4_run0_eq

def box22008_13_gram4 : Tree 12 := .close 1 0xb031
private theorem box22008_13_gram4_checked : box22008_13_gram4.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box22008_13_gram4_run (by decide +kernel)

private def box22008_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram3_right.bind (run row22008Orientation.signs 2 0xa2b5a5b3))).map Grid.toRows)
private def box22008_13_gram5_run0 : Option (Grid 12) := box22008_13_gram5_run0Rows.map Grid.ofRows
private theorem box22008_13_gram5_run0_eq : (box22008_13_gram3_right.bind (run row22008Orientation.signs 2 0xa2b5a5b3)) = box22008_13_gram5_run0 := by decide +kernel

private theorem box22008_13_gram5_run : box22008_13_gram3_right.bind (run row22008Orientation.signs 2 0xa2b5a5b3) = box22008_13_gram5_run0 :=
  box22008_13_gram5_run0_eq

private def box22008_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram5_run0 0 0 1 11 (49879017256965) false).map Grid.toRows)
private def box22008_13_gram5_left : Option (Grid 12) := box22008_13_gram5_leftRows.map Grid.ofRows
private theorem box22008_13_gram5_left_eq : splitChild? row22008Orientation.signs box22008_13_gram5_run0 0 0 1 11 (49879017256965) false = box22008_13_gram5_left := by decide +kernel

private def box22008_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram5_run0 0 0 1 11 (49879017256965) true).map Grid.toRows)
private def box22008_13_gram5_right : Option (Grid 12) := box22008_13_gram5_rightRows.map Grid.ofRows
private theorem box22008_13_gram5_right_eq : splitChild? row22008Orientation.signs box22008_13_gram5_run0 0 0 1 11 (49879017256965) true = box22008_13_gram5_right := by decide +kernel

private def box22008_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram5_left.bind (run row22008Orientation.signs 3 0xa1b571b5b031))).map Grid.toRows)
private def box22008_13_gram6_run0 : Option (Grid 12) := box22008_13_gram6_run0Rows.map Grid.ofRows
private theorem box22008_13_gram6_run0_eq : (box22008_13_gram5_left.bind (run row22008Orientation.signs 3 0xa1b571b5b031)) = box22008_13_gram6_run0 := by decide +kernel

private theorem box22008_13_gram6_run : box22008_13_gram5_left.bind (run row22008Orientation.signs 3 0xa1b571b5b031) = box22008_13_gram6_run0 :=
  box22008_13_gram6_run0_eq

private def box22008_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram6_run0 0 0 3 11 (-152808028857208) false).map Grid.toRows)
private def box22008_13_gram6_left : Option (Grid 12) := box22008_13_gram6_leftRows.map Grid.ofRows
private theorem box22008_13_gram6_left_eq : splitChild? row22008Orientation.signs box22008_13_gram6_run0 0 0 3 11 (-152808028857208) false = box22008_13_gram6_left := by decide +kernel

private def box22008_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram6_run0 0 0 3 11 (-152808028857208) true).map Grid.toRows)
private def box22008_13_gram6_right : Option (Grid 12) := box22008_13_gram6_rightRows.map Grid.ofRows
private theorem box22008_13_gram6_right_eq : splitChild? row22008Orientation.signs box22008_13_gram6_run0 0 0 3 11 (-152808028857208) true = box22008_13_gram6_right := by decide +kernel

private def box22008_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram6_left.bind (run row22008Orientation.signs 12 0x215321303210a9b898a3215321303210a3b898b3215353b1))).map Grid.toRows)
private def box22008_13_gram7_run0 : Option (Grid 12) := box22008_13_gram7_run0Rows.map Grid.ofRows
private theorem box22008_13_gram7_run0_eq : (box22008_13_gram6_left.bind (run row22008Orientation.signs 12 0x215321303210a9b898a3215321303210a3b898b3215353b1)) = box22008_13_gram7_run0 := by decide +kernel

private theorem box22008_13_gram7_run : box22008_13_gram6_left.bind (run row22008Orientation.signs 12 0x215321303210a9b898a3215321303210a3b898b3215353b1) = box22008_13_gram7_run0 :=
  box22008_13_gram7_run0_eq

private def box22008_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram7_run0 0 0 1 11 (39877694605283) false).map Grid.toRows)
private def box22008_13_gram7_left : Option (Grid 12) := box22008_13_gram7_leftRows.map Grid.ofRows
private theorem box22008_13_gram7_left_eq : splitChild? row22008Orientation.signs box22008_13_gram7_run0 0 0 1 11 (39877694605283) false = box22008_13_gram7_left := by decide +kernel

private def box22008_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram7_run0 0 0 1 11 (39877694605283) true).map Grid.toRows)
private def box22008_13_gram7_right : Option (Grid 12) := box22008_13_gram7_rightRows.map Grid.ofRows
private theorem box22008_13_gram7_right_eq : splitChild? row22008Orientation.signs box22008_13_gram7_run0 0 0 1 11 (39877694605283) true = box22008_13_gram7_right := by decide +kernel

private def box22008_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram7_left.bind (run row22008Orientation.signs 22 0xb4a0b4909460a0b390a3b052a0b1b251b051a05140515031502121303210a1b8a1b52153543254b153b1b031))).map Grid.toRows)
private def box22008_13_gram8_run0 : Option (Grid 12) := box22008_13_gram8_run0Rows.map Grid.ofRows
private theorem box22008_13_gram8_run0_eq : (box22008_13_gram7_left.bind (run row22008Orientation.signs 22 0xb4a0b4909460a0b390a3b052a0b1b251b051a05140515031502121303210a1b8a1b52153543254b153b1b031)) = box22008_13_gram8_run0 := by decide +kernel

private theorem box22008_13_gram8_run : box22008_13_gram7_left.bind (run row22008Orientation.signs 22 0xb4a0b4909460a0b390a3b052a0b1b251b051a05140515031502121303210a1b8a1b52153543254b153b1b031) = box22008_13_gram8_run0 :=
  box22008_13_gram8_run0_eq

def box22008_13_gram8 : Tree 12 := .close 22 0xb4a0b4909460a0b390a3b052a0b1b251b051a05140515031502121303210a1b8a1b52153543254b153b1b031
private theorem box22008_13_gram8_checked : box22008_13_gram8.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box22008_13_gram8_run (by decide +kernel)

private def box22008_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram7_right.bind (run row22008Orientation.signs 27 0xb4a0b4909460a0b390a3a053b352b052b2513251a051405150315421532150212130b2103210a1b8a5b3215354b153b1b03121303210))).map Grid.toRows)
private def box22008_13_gram9_run0 : Option (Grid 12) := box22008_13_gram9_run0Rows.map Grid.ofRows
private theorem box22008_13_gram9_run0_eq : (box22008_13_gram7_right.bind (run row22008Orientation.signs 27 0xb4a0b4909460a0b390a3a053b352b052b2513251a051405150315421532150212130b2103210a1b8a5b3215354b153b1b03121303210)) = box22008_13_gram9_run0 := by decide +kernel

private theorem box22008_13_gram9_run : box22008_13_gram7_right.bind (run row22008Orientation.signs 27 0xb4a0b4909460a0b390a3a053b352b052b2513251a051405150315421532150212130b2103210a1b8a5b3215354b153b1b03121303210) = box22008_13_gram9_run0 :=
  box22008_13_gram9_run0_eq

def box22008_13_gram9 : Tree 12 := .close 27 0xb4a0b4909460a0b390a3a053b352b052b2513251a051405150315421532150212130b2103210a1b8a5b3215354b153b1b03121303210
private theorem box22008_13_gram9_checked : box22008_13_gram9.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box22008_13_gram9_run (by decide +kernel)

def box22008_13_gram7 : Tree 12 := .split 12 0x215321303210a9b898a3215321303210a3b898b3215353b1 1 11 (39877694605283) box22008_13_gram8 box22008_13_gram9
private theorem box22008_13_gram7_checked : box22008_13_gram7.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box22008_13_gram7_run box22008_13_gram7_left_eq box22008_13_gram7_right_eq box22008_13_gram8_checked box22008_13_gram9_checked

private def box22008_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram6_right.bind (run row22008Orientation.signs 10 0x742070b1712070b17120a9b898a3a3b898b3b083))).map Grid.toRows)
private def box22008_13_gram10_run0 : Option (Grid 12) := box22008_13_gram10_run0Rows.map Grid.ofRows
private theorem box22008_13_gram10_run0_eq : (box22008_13_gram6_right.bind (run row22008Orientation.signs 10 0x742070b1712070b17120a9b898a3a3b898b3b083)) = box22008_13_gram10_run0 := by decide +kernel

private theorem box22008_13_gram10_run : box22008_13_gram6_right.bind (run row22008Orientation.signs 10 0x742070b1712070b17120a9b898a3a3b898b3b083) = box22008_13_gram10_run0 :=
  box22008_13_gram10_run0_eq

private def box22008_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram10_run0 0 0 1 11 (39877694605283) false).map Grid.toRows)
private def box22008_13_gram10_left : Option (Grid 12) := box22008_13_gram10_leftRows.map Grid.ofRows
private theorem box22008_13_gram10_left_eq : splitChild? row22008Orientation.signs box22008_13_gram10_run0 0 0 1 11 (39877694605283) false = box22008_13_gram10_left := by decide +kernel

private def box22008_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram10_run0 0 0 1 11 (39877694605283) true).map Grid.toRows)
private def box22008_13_gram10_right : Option (Grid 12) := box22008_13_gram10_rightRows.map Grid.ofRows
private theorem box22008_13_gram10_right_eq : splitChild? row22008Orientation.signs box22008_13_gram10_run0 0 0 1 11 (39877694605283) true = box22008_13_gram10_right := by decide +kernel

private def box22008_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram10_left.bind (run row22008Orientation.signs 32 0x91a4a194a164a19361b094a0a6909460a06491b3a0b39083b062803282b140b1b4a1b25191b0b690a69021303210a1b521b5b2839183b083a0839083a0b1b0318031b021802121303210a1b882b581b521b5b28585b1b251))).map Grid.toRows)
private def box22008_13_gram11_run0 : Option (Grid 12) := box22008_13_gram11_run0Rows.map Grid.ofRows
private theorem box22008_13_gram11_run0_eq : (box22008_13_gram10_left.bind (run row22008Orientation.signs 32 0x91a4a194a164a19361b094a0a6909460a06491b3a0b39083b062803282b140b1b4a1b25191b0b690a69021303210a1b521b5b2839183b083a0839083a0b1b0318031b021802121303210a1b882b581b521b5b28585b1b251)) = box22008_13_gram11_run0 := by decide +kernel

private def box22008_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram11_run0.bind (run row22008Orientation.signs 12 0x91a4a194a164a19361b094a0a6909460a06491b3a0b39083))).map Grid.toRows)
private def box22008_13_gram11_run32 : Option (Grid 12) := box22008_13_gram11_run32Rows.map Grid.ofRows
private theorem box22008_13_gram11_run32_eq : (box22008_13_gram11_run0.bind (run row22008Orientation.signs 12 0x91a4a194a164a19361b094a0a6909460a06491b3a0b39083)) = box22008_13_gram11_run32 := by decide +kernel

private theorem box22008_13_gram11_run : box22008_13_gram10_left.bind (run row22008Orientation.signs 44 0x91a4a194a164a19361b094a0a6909460a06491b3a0b39083b062803282b140b1b4a1b25191b0b690a69021303210a1b521b5b2839183b083a0839083a0b1b0318031b021802121303210a1b882b581b521b5b28585b1b251) = box22008_13_gram11_run32 :=
  run_from_eq row22008Orientation.signs 32 12 0x91a4a194a164a19361b094a0a6909460a06491b3a0b39083b062803282b140b1b4a1b25191b0b690a69021303210a1b521b5b2839183b083a0839083a0b1b0318031b021802121303210a1b882b581b521b5b28585b1b251 box22008_13_gram11_run0_eq (box22008_13_gram11_run32_eq)

def box22008_13_gram11 : Tree 12 := .close 44 0x91a4a194a164a19361b094a0a6909460a06491b3a0b39083b062803282b140b1b4a1b25191b0b690a69021303210a1b521b5b2839183b083a0839083a0b1b0318031b021802121303210a1b882b581b521b5b28585b1b251
private theorem box22008_13_gram11_checked : box22008_13_gram11.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box22008_13_gram11_run (by decide +kernel)

private def box22008_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram10_right.bind (run row22008Orientation.signs 13 0xb083a0517420a5b14051a1b85476654254b180b170b1b451b031))).map Grid.toRows)
private def box22008_13_gram12_run0 : Option (Grid 12) := box22008_13_gram12_run0Rows.map Grid.ofRows
private theorem box22008_13_gram12_run0_eq : (box22008_13_gram10_right.bind (run row22008Orientation.signs 13 0xb083a0517420a5b14051a1b85476654254b180b170b1b451b031)) = box22008_13_gram12_run0 := by decide +kernel

private theorem box22008_13_gram12_run : box22008_13_gram10_right.bind (run row22008Orientation.signs 13 0xb083a0517420a5b14051a1b85476654254b180b170b1b451b031) = box22008_13_gram12_run0 :=
  box22008_13_gram12_run0_eq

private def box22008_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram12_run0 0 0 3 11 (-143326224058503) false).map Grid.toRows)
private def box22008_13_gram12_left : Option (Grid 12) := box22008_13_gram12_leftRows.map Grid.ofRows
private theorem box22008_13_gram12_left_eq : splitChild? row22008Orientation.signs box22008_13_gram12_run0 0 0 3 11 (-143326224058503) false = box22008_13_gram12_left := by decide +kernel

private def box22008_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram12_run0 0 0 3 11 (-143326224058503) true).map Grid.toRows)
private def box22008_13_gram12_right : Option (Grid 12) := box22008_13_gram12_rightRows.map Grid.ofRows
private theorem box22008_13_gram12_right_eq : splitChild? row22008Orientation.signs box22008_13_gram12_run0 0 0 3 11 (-143326224058503) true = box22008_13_gram12_right := by decide +kernel

private def box22008_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram12_left.bind (run row22008Orientation.signs 32 0x9061602161b0b690916021303210219691a461a4a16492a3b0a390a361b094a0b690a690946021303210a094a2b390a3a2532153a0b1b251405194a0946021303210547690a3a19365b1a0b14051502161b0b690213074203210a1b85476a9b3a0b3a19381939183a0839083215365b14051503161b0b6903210a9b8a3b898b391b380b3b0839083215353b180b1b031))).map Grid.toRows)
private def box22008_13_gram13_run0 : Option (Grid 12) := box22008_13_gram13_run0Rows.map Grid.ofRows
private theorem box22008_13_gram13_run0_eq : (box22008_13_gram12_left.bind (run row22008Orientation.signs 32 0x9061602161b0b690916021303210219691a461a4a16492a3b0a390a361b094a0b690a690946021303210a094a2b390a3a2532153a0b1b251405194a0946021303210547690a3a19365b1a0b14051502161b0b690213074203210a1b85476a9b3a0b3a19381939183a0839083215365b14051503161b0b6903210a9b8a3b898b391b380b3b0839083215353b180b1b031)) = box22008_13_gram13_run0 := by decide +kernel

private def box22008_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram13_run0.bind (run row22008Orientation.signs 32 0x9061602161b0b690916021303210219691a461a4a16492a3b0a390a361b094a0b690a690946021303210a094a2b390a3a2532153a0b1b251405194a0946021303210547690a3a19365b1a0b140515021))).map Grid.toRows)
private def box22008_13_gram13_run32 : Option (Grid 12) := box22008_13_gram13_run32Rows.map Grid.ofRows
private theorem box22008_13_gram13_run32_eq : (box22008_13_gram13_run0.bind (run row22008Orientation.signs 32 0x9061602161b0b690916021303210219691a461a4a16492a3b0a390a361b094a0b690a690946021303210a094a2b390a3a2532153a0b1b251405194a0946021303210547690a3a19365b1a0b140515021)) = box22008_13_gram13_run32 := by decide +kernel

private def box22008_13_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram13_run32.bind (run row22008Orientation.signs 8 0x9061602161b0b6909160213032102196))).map Grid.toRows)
private def box22008_13_gram13_run64 : Option (Grid 12) := box22008_13_gram13_run64Rows.map Grid.ofRows
private theorem box22008_13_gram13_run64_eq : (box22008_13_gram13_run32.bind (run row22008Orientation.signs 8 0x9061602161b0b6909160213032102196)) = box22008_13_gram13_run64 := by decide +kernel

private theorem box22008_13_gram13_run : box22008_13_gram12_left.bind (run row22008Orientation.signs 72 0x9061602161b0b690916021303210219691a461a4a16492a3b0a390a361b094a0b690a690946021303210a094a2b390a3a2532153a0b1b251405194a0946021303210547690a3a19365b1a0b14051502161b0b690213074203210a1b85476a9b3a0b3a19381939183a0839083215365b14051503161b0b6903210a9b8a3b898b391b380b3b0839083215353b180b1b031) = box22008_13_gram13_run64 :=
  run_from_eq row22008Orientation.signs 32 40 0x9061602161b0b690916021303210219691a461a4a16492a3b0a390a361b094a0b690a690946021303210a094a2b390a3a2532153a0b1b251405194a0946021303210547690a3a19365b1a0b14051502161b0b690213074203210a1b85476a9b3a0b3a19381939183a0839083215365b14051503161b0b6903210a9b8a3b898b391b380b3b0839083215353b180b1b031 box22008_13_gram13_run0_eq (run_from_eq row22008Orientation.signs 32 8 0x9061602161b0b690916021303210219691a461a4a16492a3b0a390a361b094a0b690a690946021303210a094a2b390a3a2532153a0b1b251405194a0946021303210547690a3a19365b1a0b140515021 box22008_13_gram13_run32_eq (box22008_13_gram13_run64_eq))

def box22008_13_gram13 : Tree 12 := .close 72 0x9061602161b0b690916021303210219691a461a4a16492a3b0a390a361b094a0b690a690946021303210a094a2b390a3a2532153a0b1b251405194a0946021303210547690a3a19365b1a0b14051502161b0b690213074203210a1b85476a9b3a0b3a19381939183a0839083215365b14051503161b0b6903210a9b8a3b898b391b380b3b0839083215353b180b1b031
private theorem box22008_13_gram13_checked : box22008_13_gram13.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box22008_13_gram13_run (by decide +kernel)

private def box22008_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram12_right.bind (run row22008Orientation.signs 32 0xa094a064a06340b1b4a1a64163a961a4a194a19361b094a0b690a6909460a64063b991b3a0b3a693908380b140b191b0b4a0a9b8a3b898b381b3a0b380b390a3a0b1b031))).map Grid.toRows)
private def box22008_13_gram14_run0 : Option (Grid 12) := box22008_13_gram14_run0Rows.map Grid.ofRows
private theorem box22008_13_gram14_run0_eq : (box22008_13_gram12_right.bind (run row22008Orientation.signs 32 0xa094a064a06340b1b4a1a64163a961a4a194a19361b094a0b690a6909460a64063b991b3a0b3a693908380b140b191b0b4a0a9b8a3b898b381b3a0b380b390a3a0b1b031)) = box22008_13_gram14_run0 := by decide +kernel

private def box22008_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram14_run0.bind (run row22008Orientation.signs 2 0xa094a064))).map Grid.toRows)
private def box22008_13_gram14_run32 : Option (Grid 12) := box22008_13_gram14_run32Rows.map Grid.ofRows
private theorem box22008_13_gram14_run32_eq : (box22008_13_gram14_run0.bind (run row22008Orientation.signs 2 0xa094a064)) = box22008_13_gram14_run32 := by decide +kernel

private theorem box22008_13_gram14_run : box22008_13_gram12_right.bind (run row22008Orientation.signs 34 0xa094a064a06340b1b4a1a64163a961a4a194a19361b094a0b690a6909460a64063b991b3a0b3a693908380b140b191b0b4a0a9b8a3b898b381b3a0b380b390a3a0b1b031) = box22008_13_gram14_run32 :=
  run_from_eq row22008Orientation.signs 32 2 0xa094a064a06340b1b4a1a64163a961a4a194a19361b094a0b690a6909460a64063b991b3a0b3a693908380b140b191b0b4a0a9b8a3b898b381b3a0b380b390a3a0b1b031 box22008_13_gram14_run0_eq (box22008_13_gram14_run32_eq)

def box22008_13_gram14 : Tree 12 := .close 34 0xa094a064a06340b1b4a1a64163a961a4a194a19361b094a0b690a6909460a64063b991b3a0b3a693908380b140b191b0b4a0a9b8a3b898b381b3a0b380b390a3a0b1b031
private theorem box22008_13_gram14_checked : box22008_13_gram14.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box22008_13_gram14_run (by decide +kernel)

def box22008_13_gram12 : Tree 12 := .split 13 0xb083a0517420a5b14051a1b85476654254b180b170b1b451b031 3 11 (-143326224058503) box22008_13_gram13 box22008_13_gram14
private theorem box22008_13_gram12_checked : box22008_13_gram12.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box22008_13_gram12_run box22008_13_gram12_left_eq box22008_13_gram12_right_eq box22008_13_gram13_checked box22008_13_gram14_checked

def box22008_13_gram10 : Tree 12 := .split 10 0x742070b1712070b17120a9b898a3a3b898b3b083 1 11 (39877694605283) box22008_13_gram11 box22008_13_gram12
private theorem box22008_13_gram10_checked : box22008_13_gram10.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box22008_13_gram10_run box22008_13_gram10_left_eq box22008_13_gram10_right_eq box22008_13_gram11_checked box22008_13_gram12_checked

def box22008_13_gram6 : Tree 12 := .split 3 0xa1b571b5b031 3 11 (-152808028857208) box22008_13_gram7 box22008_13_gram10
private theorem box22008_13_gram6_checked : box22008_13_gram6.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box22008_13_gram6_run box22008_13_gram6_left_eq box22008_13_gram6_right_eq box22008_13_gram7_checked box22008_13_gram10_checked

private theorem box22008_13_gram15_run : box22008_13_gram5_right.bind (run row22008Orientation.signs 0 0x0) = box22008_13_gram5_right :=
  run_from_zero row22008Orientation.signs 0 box22008_13_gram5_right

private def box22008_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram5_right 0 0 3 11 (-152808028857208) false).map Grid.toRows)
private def box22008_13_gram15_left : Option (Grid 12) := box22008_13_gram15_leftRows.map Grid.ofRows
private theorem box22008_13_gram15_left_eq : splitChild? row22008Orientation.signs box22008_13_gram5_right 0 0 3 11 (-152808028857208) false = box22008_13_gram15_left := by decide +kernel

private def box22008_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram5_right 0 0 3 11 (-152808028857208) true).map Grid.toRows)
private def box22008_13_gram15_right : Option (Grid 12) := box22008_13_gram15_rightRows.map Grid.ofRows
private theorem box22008_13_gram15_right_eq : splitChild? row22008Orientation.signs box22008_13_gram5_right 0 0 3 11 (-152808028857208) true = box22008_13_gram15_right := by decide +kernel

private def box22008_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram15_left.bind (run row22008Orientation.signs 1 0xb031))).map Grid.toRows)
private def box22008_13_gram16_run0 : Option (Grid 12) := box22008_13_gram16_run0Rows.map Grid.ofRows
private theorem box22008_13_gram16_run0_eq : (box22008_13_gram15_left.bind (run row22008Orientation.signs 1 0xb031)) = box22008_13_gram16_run0 := by decide +kernel

private theorem box22008_13_gram16_run : box22008_13_gram15_left.bind (run row22008Orientation.signs 1 0xb031) = box22008_13_gram16_run0 :=
  box22008_13_gram16_run0_eq

def box22008_13_gram16 : Tree 12 := .close 1 0xb031
private theorem box22008_13_gram16_checked : box22008_13_gram16.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box22008_13_gram16_run (by decide +kernel)

private def box22008_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram15_right.bind (run row22008Orientation.signs 8 0x7120b083819370328091a3b898b391b3))).map Grid.toRows)
private def box22008_13_gram17_run0 : Option (Grid 12) := box22008_13_gram17_run0Rows.map Grid.ofRows
private theorem box22008_13_gram17_run0_eq : (box22008_13_gram15_right.bind (run row22008Orientation.signs 8 0x7120b083819370328091a3b898b391b3)) = box22008_13_gram17_run0 := by decide +kernel

private theorem box22008_13_gram17_run : box22008_13_gram15_right.bind (run row22008Orientation.signs 8 0x7120b083819370328091a3b898b391b3) = box22008_13_gram17_run0 :=
  box22008_13_gram17_run0_eq

private def box22008_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram17_run0 0 0 1 11 (59880339908647) false).map Grid.toRows)
private def box22008_13_gram17_left : Option (Grid 12) := box22008_13_gram17_leftRows.map Grid.ofRows
private theorem box22008_13_gram17_left_eq : splitChild? row22008Orientation.signs box22008_13_gram17_run0 0 0 1 11 (59880339908647) false = box22008_13_gram17_left := by decide +kernel

private def box22008_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram17_run0 0 0 1 11 (59880339908647) true).map Grid.toRows)
private def box22008_13_gram17_right : Option (Grid 12) := box22008_13_gram17_rightRows.map Grid.ofRows
private theorem box22008_13_gram17_right_eq : splitChild? row22008Orientation.signs box22008_13_gram17_run0 0 0 1 11 (59880339908647) true = box22008_13_gram17_right := by decide +kernel

private def box22008_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram17_left.bind (run row22008Orientation.signs 8 0x742080b170b171b5b08354b180b1b031))).map Grid.toRows)
private def box22008_13_gram18_run0 : Option (Grid 12) := box22008_13_gram18_run0Rows.map Grid.ofRows
private theorem box22008_13_gram18_run0_eq : (box22008_13_gram17_left.bind (run row22008Orientation.signs 8 0x742080b170b171b5b08354b180b1b031)) = box22008_13_gram18_run0 := by decide +kernel

private theorem box22008_13_gram18_run : box22008_13_gram17_left.bind (run row22008Orientation.signs 8 0x742080b170b171b5b08354b180b1b031) = box22008_13_gram18_run0 :=
  box22008_13_gram18_run0_eq

private def box22008_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram18_run0 0 0 3 11 (-143326224058503) false).map Grid.toRows)
private def box22008_13_gram18_left : Option (Grid 12) := box22008_13_gram18_leftRows.map Grid.ofRows
private theorem box22008_13_gram18_left_eq : splitChild? row22008Orientation.signs box22008_13_gram18_run0 0 0 3 11 (-143326224058503) false = box22008_13_gram18_left := by decide +kernel

private def box22008_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram18_run0 0 0 3 11 (-143326224058503) true).map Grid.toRows)
private def box22008_13_gram18_right : Option (Grid 12) := box22008_13_gram18_rightRows.map Grid.ofRows
private theorem box22008_13_gram18_right_eq : splitChild? row22008Orientation.signs box22008_13_gram18_run0 0 0 3 11 (-143326224058503) true = box22008_13_gram18_right := by decide +kernel

private def box22008_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram18_left.bind (run row22008Orientation.signs 32 0x716221307120321070a971b6219691a461a4a194a16492a3b690a6906190946021303210a1b8a9b3a2b3a0b390a381939183a2532153b25140515031502121303210a9b8a3b8a09898b3a5b391b3a0b3a083215353b180b1b031))).map Grid.toRows)
private def box22008_13_gram19_run0 : Option (Grid 12) := box22008_13_gram19_run0Rows.map Grid.ofRows
private theorem box22008_13_gram19_run0_eq : (box22008_13_gram18_left.bind (run row22008Orientation.signs 32 0x716221307120321070a971b6219691a461a4a194a16492a3b690a6906190946021303210a1b8a9b3a2b3a0b390a381939183a2532153b25140515031502121303210a9b8a3b8a09898b3a5b391b3a0b3a083215353b180b1b031)) = box22008_13_gram19_run0 := by decide +kernel

private def box22008_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram19_run0.bind (run row22008Orientation.signs 13 0x716221307120321070a971b6219691a461a4a194a16492a3b690))).map Grid.toRows)
private def box22008_13_gram19_run32 : Option (Grid 12) := box22008_13_gram19_run32Rows.map Grid.ofRows
private theorem box22008_13_gram19_run32_eq : (box22008_13_gram19_run0.bind (run row22008Orientation.signs 13 0x716221307120321070a971b6219691a461a4a194a16492a3b690)) = box22008_13_gram19_run32 := by decide +kernel

private theorem box22008_13_gram19_run : box22008_13_gram18_left.bind (run row22008Orientation.signs 45 0x716221307120321070a971b6219691a461a4a194a16492a3b690a6906190946021303210a1b8a9b3a2b3a0b390a381939183a2532153b25140515031502121303210a9b8a3b8a09898b3a5b391b3a0b3a083215353b180b1b031) = box22008_13_gram19_run32 :=
  run_from_eq row22008Orientation.signs 32 13 0x716221307120321070a971b6219691a461a4a194a16492a3b690a6906190946021303210a1b8a9b3a2b3a0b390a381939183a2532153b25140515031502121303210a9b8a3b8a09898b3a5b391b3a0b3a083215353b180b1b031 box22008_13_gram19_run0_eq (box22008_13_gram19_run32_eq)

def box22008_13_gram19 : Tree 12 := .close 45 0x716221307120321070a971b6219691a461a4a194a16492a3b690a6906190946021303210a1b8a9b3a2b3a0b390a381939183a2532153b25140515031502121303210a9b8a3b8a09898b3a5b391b3a0b3a083215353b180b1b031
private theorem box22008_13_gram19_checked : box22008_13_gram19.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box22008_13_gram19_run (by decide +kernel)

private def box22008_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram18_right.bind (run row22008Orientation.signs 16 0x5476a0b1658161b0b690a1b881939183a0839083a9b8a3b898b391b380b3b083))).map Grid.toRows)
private def box22008_13_gram20_run0 : Option (Grid 12) := box22008_13_gram20_run0Rows.map Grid.ofRows
private theorem box22008_13_gram20_run0_eq : (box22008_13_gram18_right.bind (run row22008Orientation.signs 16 0x5476a0b1658161b0b690a1b881939183a0839083a9b8a3b898b391b380b3b083)) = box22008_13_gram20_run0 := by decide +kernel

private theorem box22008_13_gram20_run : box22008_13_gram18_right.bind (run row22008Orientation.signs 16 0x5476a0b1658161b0b690a1b881939183a0839083a9b8a3b898b391b380b3b083) = box22008_13_gram20_run0 :=
  box22008_13_gram20_run0_eq

private def box22008_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram20_run0 0 0 1 11 (54879678582806) false).map Grid.toRows)
private def box22008_13_gram20_left : Option (Grid 12) := box22008_13_gram20_leftRows.map Grid.ofRows
private theorem box22008_13_gram20_left_eq : splitChild? row22008Orientation.signs box22008_13_gram20_run0 0 0 1 11 (54879678582806) false = box22008_13_gram20_left := by decide +kernel

private def box22008_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram20_run0 0 0 1 11 (54879678582806) true).map Grid.toRows)
private def box22008_13_gram20_right : Option (Grid 12) := box22008_13_gram20_rightRows.map Grid.ofRows
private theorem box22008_13_gram20_right_eq : splitChild? row22008Orientation.signs box22008_13_gram20_run0 0 0 1 11 (54879678582806) true = box22008_13_gram20_right := by decide +kernel

private def box22008_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram20_left.bind (run row22008Orientation.signs 32 0xa094906494a390a3a04343a240b1b4a1b061b051a2314321502161b0b690b490946021303210a1b8219661a4a194a2b392a38193a253a5b140b1b4a19461b061b25161b0b690a690b4909460916021303210219661a4a094a164a2b392a3b0a390a340b1b4a1b25161b094a0b690a690946021303210a094a164a064a2b390a3a2532153b251405161b094a0b690a69094605476a06490a3a690213074203210a06490a3215365b1405161b0a690213032105476a06490a321534051a690742032105476a0644051a690213074203210547690a365b174b170b1b4a14051503171b021303210a1b8a0b32153a5b154b153b150b1b031))).map Grid.toRows)
private def box22008_13_gram21_run0 : Option (Grid 12) := box22008_13_gram21_run0Rows.map Grid.ofRows
private theorem box22008_13_gram21_run0_eq : (box22008_13_gram20_left.bind (run row22008Orientation.signs 32 0xa094906494a390a3a04343a240b1b4a1b061b051a2314321502161b0b690b490946021303210a1b8219661a4a194a2b392a38193a253a5b140b1b4a19461b061b25161b0b690a690b4909460916021303210219661a4a094a164a2b392a3b0a390a340b1b4a1b25161b094a0b690a690946021303210a094a164a064a2b390a3a2532153b251405161b094a0b690a69094605476a06490a3a690213074203210a06490a3215365b1405161b0a690213032105476a06490a321534051a690742032105476a0644051a690213074203210547690a365b174b170b1b4a14051503171b021303210a1b8a0b32153a5b154b153b150b1b031)) = box22008_13_gram21_run0 := by decide +kernel

private def box22008_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram21_run0.bind (run row22008Orientation.signs 32 0xa094906494a390a3a04343a240b1b4a1b061b051a2314321502161b0b690b490946021303210a1b8219661a4a194a2b392a38193a253a5b140b1b4a19461b061b25161b0b690a690b4909460916021303210219661a4a094a164a2b392a3b0a390a340b1b4a1b25161b094a0b690a690946021303210a094a164a064a2b390a3a2532153b251405161b094a0b690a69094605476a06490a3a690213074203210a06490a3215365b1405161b0a690213032105476a064))).map Grid.toRows)
private def box22008_13_gram21_run32 : Option (Grid 12) := box22008_13_gram21_run32Rows.map Grid.ofRows
private theorem box22008_13_gram21_run32_eq : (box22008_13_gram21_run0.bind (run row22008Orientation.signs 32 0xa094906494a390a3a04343a240b1b4a1b061b051a2314321502161b0b690b490946021303210a1b8219661a4a194a2b392a38193a253a5b140b1b4a19461b061b25161b0b690a690b4909460916021303210219661a4a094a164a2b392a3b0a390a340b1b4a1b25161b094a0b690a690946021303210a094a164a064a2b390a3a2532153b251405161b094a0b690a69094605476a06490a3a690213074203210a06490a3215365b1405161b0a690213032105476a064)) = box22008_13_gram21_run32 := by decide +kernel

private def box22008_13_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram21_run32.bind (run row22008Orientation.signs 32 0xa094906494a390a3a04343a240b1b4a1b061b051a2314321502161b0b690b490946021303210a1b8219661a4a194a2b392a38193a253a5b140b1b4a19461b061b25161b0b690a690b4909460916021303210219661a4a094a164a2b392a3b0a390a340b1b4a1b25161b094a0b690a690946021303210))).map Grid.toRows)
private def box22008_13_gram21_run64 : Option (Grid 12) := box22008_13_gram21_run64Rows.map Grid.ofRows
private theorem box22008_13_gram21_run64_eq : (box22008_13_gram21_run32.bind (run row22008Orientation.signs 32 0xa094906494a390a3a04343a240b1b4a1b061b051a2314321502161b0b690b490946021303210a1b8219661a4a194a2b392a38193a253a5b140b1b4a19461b061b25161b0b690a690b4909460916021303210219661a4a094a164a2b392a3b0a390a340b1b4a1b25161b094a0b690a690946021303210)) = box22008_13_gram21_run64 := by decide +kernel

private def box22008_13_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram21_run64.bind (run row22008Orientation.signs 27 0xa094906494a390a3a04343a240b1b4a1b061b051a2314321502161b0b690b490946021303210a1b8219661a4a194a2b392a38193a253))).map Grid.toRows)
private def box22008_13_gram21_run96 : Option (Grid 12) := box22008_13_gram21_run96Rows.map Grid.ofRows
private theorem box22008_13_gram21_run96_eq : (box22008_13_gram21_run64.bind (run row22008Orientation.signs 27 0xa094906494a390a3a04343a240b1b4a1b061b051a2314321502161b0b690b490946021303210a1b8219661a4a194a2b392a38193a253)) = box22008_13_gram21_run96 := by decide +kernel

private theorem box22008_13_gram21_run : box22008_13_gram20_left.bind (run row22008Orientation.signs 123 0xa094906494a390a3a04343a240b1b4a1b061b051a2314321502161b0b690b490946021303210a1b8219661a4a194a2b392a38193a253a5b140b1b4a19461b061b25161b0b690a690b4909460916021303210219661a4a094a164a2b392a3b0a390a340b1b4a1b25161b094a0b690a690946021303210a094a164a064a2b390a3a2532153b251405161b094a0b690a69094605476a06490a3a690213074203210a06490a3215365b1405161b0a690213032105476a06490a321534051a690742032105476a0644051a690213074203210547690a365b174b170b1b4a14051503171b021303210a1b8a0b32153a5b154b153b150b1b031) = box22008_13_gram21_run96 :=
  run_from_eq row22008Orientation.signs 32 91 0xa094906494a390a3a04343a240b1b4a1b061b051a2314321502161b0b690b490946021303210a1b8219661a4a194a2b392a38193a253a5b140b1b4a19461b061b25161b0b690a690b4909460916021303210219661a4a094a164a2b392a3b0a390a340b1b4a1b25161b094a0b690a690946021303210a094a164a064a2b390a3a2532153b251405161b094a0b690a69094605476a06490a3a690213074203210a06490a3215365b1405161b0a690213032105476a06490a321534051a690742032105476a0644051a690213074203210547690a365b174b170b1b4a14051503171b021303210a1b8a0b32153a5b154b153b150b1b031 box22008_13_gram21_run0_eq (run_from_eq row22008Orientation.signs 32 59 0xa094906494a390a3a04343a240b1b4a1b061b051a2314321502161b0b690b490946021303210a1b8219661a4a194a2b392a38193a253a5b140b1b4a19461b061b25161b0b690a690b4909460916021303210219661a4a094a164a2b392a3b0a390a340b1b4a1b25161b094a0b690a690946021303210a094a164a064a2b390a3a2532153b251405161b094a0b690a69094605476a06490a3a690213074203210a06490a3215365b1405161b0a690213032105476a064 box22008_13_gram21_run32_eq (run_from_eq row22008Orientation.signs 32 27 0xa094906494a390a3a04343a240b1b4a1b061b051a2314321502161b0b690b490946021303210a1b8219661a4a194a2b392a38193a253a5b140b1b4a19461b061b25161b0b690a690b4909460916021303210219661a4a094a164a2b392a3b0a390a340b1b4a1b25161b094a0b690a690946021303210 box22008_13_gram21_run64_eq (box22008_13_gram21_run96_eq)))

def box22008_13_gram21 : Tree 12 := .close 123 0xa094906494a390a3a04343a240b1b4a1b061b051a2314321502161b0b690b490946021303210a1b8219661a4a194a2b392a38193a253a5b140b1b4a19461b061b25161b0b690a690b4909460916021303210219661a4a094a164a2b392a3b0a390a340b1b4a1b25161b094a0b690a690946021303210a094a164a064a2b390a3a2532153b251405161b094a0b690a69094605476a06490a3a690213074203210a06490a3215365b1405161b0a690213032105476a06490a321534051a690742032105476a0644051a690213074203210547690a365b174b170b1b4a14051503171b021303210a1b8a0b32153a5b154b153b150b1b031
private theorem box22008_13_gram21_checked : box22008_13_gram21.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box22008_13_gram21_run (by decide +kernel)

private def box22008_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram20_right.bind (run row22008Orientation.signs 32 0x716261b0b69021307120321071b6219691a461a4a19492a3a253a5b170b1b06194a0a690946021303210219661a4a094a164a2b392a3a253a5b140b1b4a1b25194a0a690b490946021303210a094a164405161b0b690a690946021303210a1b890a38193215354b1b4a140515031a1b8a1b391b3a0b354b153b150b1b031))).map Grid.toRows)
private def box22008_13_gram22_run0 : Option (Grid 12) := box22008_13_gram22_run0Rows.map Grid.ofRows
private theorem box22008_13_gram22_run0_eq : (box22008_13_gram20_right.bind (run row22008Orientation.signs 32 0x716261b0b69021307120321071b6219691a461a4a19492a3a253a5b170b1b06194a0a690946021303210219661a4a094a164a2b392a3a253a5b140b1b4a1b25194a0a690b490946021303210a094a164405161b0b690a690946021303210a1b890a38193215354b1b4a140515031a1b8a1b391b3a0b354b153b150b1b031)) = box22008_13_gram22_run0 := by decide +kernel

private def box22008_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram22_run0.bind (run row22008Orientation.signs 31 0x716261b0b69021307120321071b6219691a461a4a19492a3a253a5b170b1b06194a0a690946021303210219661a4a094a164a2b392a3a253a5b140b1b4a1))).map Grid.toRows)
private def box22008_13_gram22_run32 : Option (Grid 12) := box22008_13_gram22_run32Rows.map Grid.ofRows
private theorem box22008_13_gram22_run32_eq : (box22008_13_gram22_run0.bind (run row22008Orientation.signs 31 0x716261b0b69021307120321071b6219691a461a4a19492a3a253a5b170b1b06194a0a690946021303210219661a4a094a164a2b392a3a253a5b140b1b4a1)) = box22008_13_gram22_run32 := by decide +kernel

private theorem box22008_13_gram22_run : box22008_13_gram20_right.bind (run row22008Orientation.signs 63 0x716261b0b69021307120321071b6219691a461a4a19492a3a253a5b170b1b06194a0a690946021303210219661a4a094a164a2b392a3a253a5b140b1b4a1b25194a0a690b490946021303210a094a164405161b0b690a690946021303210a1b890a38193215354b1b4a140515031a1b8a1b391b3a0b354b153b150b1b031) = box22008_13_gram22_run32 :=
  run_from_eq row22008Orientation.signs 32 31 0x716261b0b69021307120321071b6219691a461a4a19492a3a253a5b170b1b06194a0a690946021303210219661a4a094a164a2b392a3a253a5b140b1b4a1b25194a0a690b490946021303210a094a164405161b0b690a690946021303210a1b890a38193215354b1b4a140515031a1b8a1b391b3a0b354b153b150b1b031 box22008_13_gram22_run0_eq (box22008_13_gram22_run32_eq)

def box22008_13_gram22 : Tree 12 := .close 63 0x716261b0b69021307120321071b6219691a461a4a19492a3a253a5b170b1b06194a0a690946021303210219661a4a094a164a2b392a3a253a5b140b1b4a1b25194a0a690b490946021303210a094a164405161b0b690a690946021303210a1b890a38193215354b1b4a140515031a1b8a1b391b3a0b354b153b150b1b031
private theorem box22008_13_gram22_checked : box22008_13_gram22.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box22008_13_gram22_run (by decide +kernel)

def box22008_13_gram20 : Tree 12 := .split 16 0x5476a0b1658161b0b690a1b881939183a0839083a9b8a3b898b391b380b3b083 1 11 (54879678582806) box22008_13_gram21 box22008_13_gram22
private theorem box22008_13_gram20_checked : box22008_13_gram20.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box22008_13_gram20_run box22008_13_gram20_left_eq box22008_13_gram20_right_eq box22008_13_gram21_checked box22008_13_gram22_checked

def box22008_13_gram18 : Tree 12 := .split 8 0x742080b170b171b5b08354b180b1b031 3 11 (-143326224058503) box22008_13_gram19 box22008_13_gram20
private theorem box22008_13_gram18_checked : box22008_13_gram18.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box22008_13_gram18_run box22008_13_gram18_left_eq box22008_13_gram18_right_eq box22008_13_gram19_checked box22008_13_gram20_checked

private def box22008_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram17_right.bind (run row22008Orientation.signs 8 0xa0832153321080b3215353b180b1b031))).map Grid.toRows)
private def box22008_13_gram23_run0 : Option (Grid 12) := box22008_13_gram23_run0Rows.map Grid.ofRows
private theorem box22008_13_gram23_run0_eq : (box22008_13_gram17_right.bind (run row22008Orientation.signs 8 0xa0832153321080b3215353b180b1b031)) = box22008_13_gram23_run0 := by decide +kernel

private theorem box22008_13_gram23_run : box22008_13_gram17_right.bind (run row22008Orientation.signs 8 0xa0832153321080b3215353b180b1b031) = box22008_13_gram23_run0 :=
  box22008_13_gram23_run0_eq

private def box22008_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram23_run0 0 0 3 11 (-143326224058503) false).map Grid.toRows)
private def box22008_13_gram23_left : Option (Grid 12) := box22008_13_gram23_leftRows.map Grid.ofRows
private theorem box22008_13_gram23_left_eq : splitChild? row22008Orientation.signs box22008_13_gram23_run0 0 0 3 11 (-143326224058503) false = box22008_13_gram23_left := by decide +kernel

private def box22008_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram23_run0 0 0 3 11 (-143326224058503) true).map Grid.toRows)
private def box22008_13_gram23_right : Option (Grid 12) := box22008_13_gram23_rightRows.map Grid.ofRows
private theorem box22008_13_gram23_right_eq : splitChild? row22008Orientation.signs box22008_13_gram23_run0 0 0 3 11 (-143326224058503) true = box22008_13_gram23_right := by decide +kernel

private def box22008_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram23_left.bind (run row22008Orientation.signs 1 0xb031))).map Grid.toRows)
private def box22008_13_gram24_run0 : Option (Grid 12) := box22008_13_gram24_run0Rows.map Grid.ofRows
private theorem box22008_13_gram24_run0_eq : (box22008_13_gram23_left.bind (run row22008Orientation.signs 1 0xb031)) = box22008_13_gram24_run0 := by decide +kernel

private theorem box22008_13_gram24_run : box22008_13_gram23_left.bind (run row22008Orientation.signs 1 0xb031) = box22008_13_gram24_run0 :=
  box22008_13_gram24_run0_eq

def box22008_13_gram24 : Tree 12 := .close 1 0xb031
private theorem box22008_13_gram24_checked : box22008_13_gram24.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box22008_13_gram24_run (by decide +kernel)

private def box22008_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram23_right.bind (run row22008Orientation.signs 32 0x219691a461a4a69494a392a3a253a24343a2a132a5b1a23153214321946021303210219661a4a194a16492a3a253a24343a240314321a690946021303210219661a4a094a2b392a343a24091b25194a0a6909460213032102196a094a2b392a3a253a5b14091b25194a0946021303210219661a4a16492a3a253a5b14091a69061909460a1b8a2b3a0b3819391839083b25121303210a9b8a3b898b391b380b3b08321303210))).map Grid.toRows)
private def box22008_13_gram25_run0 : Option (Grid 12) := box22008_13_gram25_run0Rows.map Grid.ofRows
private theorem box22008_13_gram25_run0_eq : (box22008_13_gram23_right.bind (run row22008Orientation.signs 32 0x219691a461a4a69494a392a3a253a24343a2a132a5b1a23153214321946021303210219661a4a194a16492a3a253a24343a240314321a690946021303210219661a4a094a2b392a343a24091b25194a0a6909460213032102196a094a2b392a3a253a5b14091b25194a0946021303210219661a4a16492a3a253a5b14091a69061909460a1b8a2b3a0b3819391839083b25121303210a9b8a3b898b391b380b3b08321303210)) = box22008_13_gram25_run0 := by decide +kernel

private def box22008_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram25_run0.bind (run row22008Orientation.signs 32 0x219691a461a4a69494a392a3a253a24343a2a132a5b1a23153214321946021303210219661a4a194a16492a3a253a24343a240314321a690946021303210219661a4a094a2b392a343a24091b25194a0a6909460213032102196a094a2b392a3a253a5b14091))).map Grid.toRows)
private def box22008_13_gram25_run32 : Option (Grid 12) := box22008_13_gram25_run32Rows.map Grid.ofRows
private theorem box22008_13_gram25_run32_eq : (box22008_13_gram25_run0.bind (run row22008Orientation.signs 32 0x219691a461a4a69494a392a3a253a24343a2a132a5b1a23153214321946021303210219661a4a194a16492a3a253a24343a240314321a690946021303210219661a4a094a2b392a343a24091b25194a0a6909460213032102196a094a2b392a3a253a5b14091)) = box22008_13_gram25_run32 := by decide +kernel

private def box22008_13_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram25_run32.bind (run row22008Orientation.signs 19 0x219691a461a4a69494a392a3a253a24343a2a132a5b1a23153214321946021303210219661a4))).map Grid.toRows)
private def box22008_13_gram25_run64 : Option (Grid 12) := box22008_13_gram25_run64Rows.map Grid.ofRows
private theorem box22008_13_gram25_run64_eq : (box22008_13_gram25_run32.bind (run row22008Orientation.signs 19 0x219691a461a4a69494a392a3a253a24343a2a132a5b1a23153214321946021303210219661a4)) = box22008_13_gram25_run64 := by decide +kernel

private theorem box22008_13_gram25_run : box22008_13_gram23_right.bind (run row22008Orientation.signs 83 0x219691a461a4a69494a392a3a253a24343a2a132a5b1a23153214321946021303210219661a4a194a16492a3a253a24343a240314321a690946021303210219661a4a094a2b392a343a24091b25194a0a6909460213032102196a094a2b392a3a253a5b14091b25194a0946021303210219661a4a16492a3a253a5b14091a69061909460a1b8a2b3a0b3819391839083b25121303210a9b8a3b898b391b380b3b08321303210) = box22008_13_gram25_run64 :=
  run_from_eq row22008Orientation.signs 32 51 0x219691a461a4a69494a392a3a253a24343a2a132a5b1a23153214321946021303210219661a4a194a16492a3a253a24343a240314321a690946021303210219661a4a094a2b392a343a24091b25194a0a6909460213032102196a094a2b392a3a253a5b14091b25194a0946021303210219661a4a16492a3a253a5b14091a69061909460a1b8a2b3a0b3819391839083b25121303210a9b8a3b898b391b380b3b08321303210 box22008_13_gram25_run0_eq (run_from_eq row22008Orientation.signs 32 19 0x219691a461a4a69494a392a3a253a24343a2a132a5b1a23153214321946021303210219661a4a194a16492a3a253a24343a240314321a690946021303210219661a4a094a2b392a343a24091b25194a0a6909460213032102196a094a2b392a3a253a5b14091 box22008_13_gram25_run32_eq (box22008_13_gram25_run64_eq))

def box22008_13_gram25 : Tree 12 := .close 83 0x219691a461a4a69494a392a3a253a24343a2a132a5b1a23153214321946021303210219661a4a194a16492a3a253a24343a240314321a690946021303210219661a4a094a2b392a343a24091b25194a0a6909460213032102196a094a2b392a3a253a5b14091b25194a0946021303210219661a4a16492a3a253a5b14091a69061909460a1b8a2b3a0b3819391839083b25121303210a9b8a3b898b391b380b3b08321303210
private theorem box22008_13_gram25_checked : box22008_13_gram25.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box22008_13_gram25_run (by decide +kernel)

def box22008_13_gram23 : Tree 12 := .split 8 0xa0832153321080b3215353b180b1b031 3 11 (-143326224058503) box22008_13_gram24 box22008_13_gram25
private theorem box22008_13_gram23_checked : box22008_13_gram23.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box22008_13_gram23_run box22008_13_gram23_left_eq box22008_13_gram23_right_eq box22008_13_gram24_checked box22008_13_gram25_checked

def box22008_13_gram17 : Tree 12 := .split 8 0x7120b083819370328091a3b898b391b3 1 11 (59880339908647) box22008_13_gram18 box22008_13_gram23
private theorem box22008_13_gram17_checked : box22008_13_gram17.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box22008_13_gram17_run box22008_13_gram17_left_eq box22008_13_gram17_right_eq box22008_13_gram18_checked box22008_13_gram23_checked

def box22008_13_gram15 : Tree 12 := .split 0 0x0 3 11 (-152808028857208) box22008_13_gram16 box22008_13_gram17
private theorem box22008_13_gram15_checked : box22008_13_gram15.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box22008_13_gram15_run box22008_13_gram15_left_eq box22008_13_gram15_right_eq box22008_13_gram16_checked box22008_13_gram17_checked

def box22008_13_gram5 : Tree 12 := .split 2 0xa2b5a5b3 1 11 (49879017256965) box22008_13_gram6 box22008_13_gram15
private theorem box22008_13_gram5_checked : box22008_13_gram5.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box22008_13_gram5_run box22008_13_gram5_left_eq box22008_13_gram5_right_eq box22008_13_gram6_checked box22008_13_gram15_checked

def box22008_13_gram3 : Tree 12 := .split 1 0xb251 3 11 (-171771638454618) box22008_13_gram4 box22008_13_gram5
private theorem box22008_13_gram3_checked : box22008_13_gram3.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box22008_13_gram3_run box22008_13_gram3_left_eq box22008_13_gram3_right_eq box22008_13_gram4_checked box22008_13_gram5_checked

private def box22008_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram2_right.bind (run row22008Orientation.signs 1 0xb031))).map Grid.toRows)
private def box22008_13_gram26_run0 : Option (Grid 12) := box22008_13_gram26_run0Rows.map Grid.ofRows
private theorem box22008_13_gram26_run0_eq : (box22008_13_gram2_right.bind (run row22008Orientation.signs 1 0xb031)) = box22008_13_gram26_run0 := by decide +kernel

private theorem box22008_13_gram26_run : box22008_13_gram2_right.bind (run row22008Orientation.signs 1 0xb031) = box22008_13_gram26_run0 :=
  box22008_13_gram26_run0_eq

def box22008_13_gram26 : Tree 12 := .close 1 0xb031
private theorem box22008_13_gram26_checked : box22008_13_gram26.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box22008_13_gram26_run (by decide +kernel)

def box22008_13_gram2 : Tree 12 := .split 0 0x0 1 11 (69881662560329) box22008_13_gram3 box22008_13_gram26
theorem box22008_13_gram2_checked : box22008_13_gram2.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box22008_13_gram2_run box22008_13_gram2_left_eq box22008_13_gram2_right_eq box22008_13_gram3_checked box22008_13_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
