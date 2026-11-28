module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_6_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram695_left.bind (run row17503Orientation.signs 8 0x84a964a991a4a941903191a4a194a94191a8))).map Grid.toRows)
private def box17503_6_gram696_run0 : Option (Grid 11) := box17503_6_gram696_run0Rows.map Grid.ofRows
private theorem box17503_6_gram696_run0_eq : (box17503_6_gram695_left.bind (run row17503Orientation.signs 8 0x84a964a991a4a941903191a4a194a94191a8)) = box17503_6_gram696_run0 := by decide +kernel

private def box17503_6_gram696_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram696_run0.bind (run row17503Orientation.signs 1 0x84a9))).map Grid.toRows)
private def box17503_6_gram696_run8 : Option (Grid 11) := box17503_6_gram696_run8Rows.map Grid.ofRows
private theorem box17503_6_gram696_run8_eq : (box17503_6_gram696_run0.bind (run row17503Orientation.signs 1 0x84a9)) = box17503_6_gram696_run8 := by decide +kernel

private theorem box17503_6_gram696_run : box17503_6_gram695_left.bind (run row17503Orientation.signs 9 0x84a964a991a4a941903191a4a194a94191a8) = box17503_6_gram696_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x84a964a991a4a941903191a4a194a94191a8 box17503_6_gram696_run0_eq (box17503_6_gram696_run8_eq)

private def box17503_6_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram696_run8 0 0 1 8 (127012560625548) false).map Grid.toRows)
private def box17503_6_gram696_left : Option (Grid 11) := box17503_6_gram696_leftRows.map Grid.ofRows
private theorem box17503_6_gram696_left_eq : splitChild? row17503Orientation.signs box17503_6_gram696_run8 0 0 1 8 (127012560625548) false = box17503_6_gram696_left := by decide +kernel

private def box17503_6_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram696_run8 0 0 1 8 (127012560625548) true).map Grid.toRows)
private def box17503_6_gram696_right : Option (Grid 11) := box17503_6_gram696_rightRows.map Grid.ofRows
private theorem box17503_6_gram696_right_eq : splitChild? row17503Orientation.signs box17503_6_gram696_run8 0 0 1 8 (127012560625548) true = box17503_6_gram696_right := by decide +kernel

private def box17503_6_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram696_left.bind (run row17503Orientation.signs 8 0x54a1519895a353a8a3854381a371718387a184919381a081908140818031))).map Grid.toRows)
private def box17503_6_gram697_run0 : Option (Grid 11) := box17503_6_gram697_run0Rows.map Grid.ofRows
private theorem box17503_6_gram697_run0_eq : (box17503_6_gram696_left.bind (run row17503Orientation.signs 8 0x54a1519895a353a8a3854381a371718387a184919381a081908140818031)) = box17503_6_gram697_run0 := by decide +kernel

private def box17503_6_gram697_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram697_run0.bind (run row17503Orientation.signs 7 0x54a1519895a353a8a3854381a371))).map Grid.toRows)
private def box17503_6_gram697_run8 : Option (Grid 11) := box17503_6_gram697_run8Rows.map Grid.ofRows
private theorem box17503_6_gram697_run8_eq : (box17503_6_gram697_run0.bind (run row17503Orientation.signs 7 0x54a1519895a353a8a3854381a371)) = box17503_6_gram697_run8 := by decide +kernel

private theorem box17503_6_gram697_run : box17503_6_gram696_left.bind (run row17503Orientation.signs 15 0x54a1519895a353a8a3854381a371718387a184919381a081908140818031) = box17503_6_gram697_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x54a1519895a353a8a3854381a371718387a184919381a081908140818031 box17503_6_gram697_run0_eq (box17503_6_gram697_run8_eq)

private def box17503_6_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram697_run8 0 0 8 10 (-171787356780043) false).map Grid.toRows)
private def box17503_6_gram697_left : Option (Grid 11) := box17503_6_gram697_leftRows.map Grid.ofRows
private theorem box17503_6_gram697_left_eq : splitChild? row17503Orientation.signs box17503_6_gram697_run8 0 0 8 10 (-171787356780043) false = box17503_6_gram697_left := by decide +kernel

private def box17503_6_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram697_run8 0 0 8 10 (-171787356780043) true).map Grid.toRows)
private def box17503_6_gram697_right : Option (Grid 11) := box17503_6_gram697_rightRows.map Grid.ofRows
private theorem box17503_6_gram697_right_eq : splitChild? row17503Orientation.signs box17503_6_gram697_run8 0 0 8 10 (-171787356780043) true = box17503_6_gram697_right := by decide +kernel

private def box17503_6_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram697_left.bind (run row17503Orientation.signs 1 0xa981))).map Grid.toRows)
private def box17503_6_gram698_run0 : Option (Grid 11) := box17503_6_gram698_run0Rows.map Grid.ofRows
private theorem box17503_6_gram698_run0_eq : (box17503_6_gram697_left.bind (run row17503Orientation.signs 1 0xa981)) = box17503_6_gram698_run0 := by decide +kernel

private theorem box17503_6_gram698_run : box17503_6_gram697_left.bind (run row17503Orientation.signs 1 0xa981) = box17503_6_gram698_run0 :=
  box17503_6_gram698_run0_eq

def box17503_6_gram698 : Tree 11 := .close 1 0xa981
private theorem box17503_6_gram698_checked : box17503_6_gram698.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram697_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram698_run (by decide +kernel)

private def box17503_6_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram697_right.bind (run row17503Orientation.signs 8 0x867161946480867182a5a28561946052648050a85043867153a8a09882a5a2856194))).map Grid.toRows)
private def box17503_6_gram699_run0 : Option (Grid 11) := box17503_6_gram699_run0Rows.map Grid.ofRows
private theorem box17503_6_gram699_run0_eq : (box17503_6_gram697_right.bind (run row17503Orientation.signs 8 0x867161946480867182a5a28561946052648050a85043867153a8a09882a5a2856194)) = box17503_6_gram699_run0 := by decide +kernel

private def box17503_6_gram699_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram699_run0.bind (run row17503Orientation.signs 8 0x867161946480867182a5a285619460526480))).map Grid.toRows)
private def box17503_6_gram699_run8 : Option (Grid 11) := box17503_6_gram699_run8Rows.map Grid.ofRows
private theorem box17503_6_gram699_run8_eq : (box17503_6_gram699_run0.bind (run row17503Orientation.signs 8 0x867161946480867182a5a285619460526480)) = box17503_6_gram699_run8 := by decide +kernel

private def box17503_6_gram699_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram699_run8.bind (run row17503Orientation.signs 1 0x8671))).map Grid.toRows)
private def box17503_6_gram699_run16 : Option (Grid 11) := box17503_6_gram699_run16Rows.map Grid.ofRows
private theorem box17503_6_gram699_run16_eq : (box17503_6_gram699_run8.bind (run row17503Orientation.signs 1 0x8671)) = box17503_6_gram699_run16 := by decide +kernel

private theorem box17503_6_gram699_run : box17503_6_gram697_right.bind (run row17503Orientation.signs 17 0x867161946480867182a5a28561946052648050a85043867153a8a09882a5a2856194) = box17503_6_gram699_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x867161946480867182a5a28561946052648050a85043867153a8a09882a5a2856194 box17503_6_gram699_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x867161946480867182a5a285619460526480 box17503_6_gram699_run8_eq (box17503_6_gram699_run16_eq))

private def box17503_6_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram699_run16 0 0 1 10 (168353891266060) false).map Grid.toRows)
private def box17503_6_gram699_left : Option (Grid 11) := box17503_6_gram699_leftRows.map Grid.ofRows
private theorem box17503_6_gram699_left_eq : splitChild? row17503Orientation.signs box17503_6_gram699_run16 0 0 1 10 (168353891266060) false = box17503_6_gram699_left := by decide +kernel

private def box17503_6_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram699_run16 0 0 1 10 (168353891266060) true).map Grid.toRows)
private def box17503_6_gram699_right : Option (Grid 11) := box17503_6_gram699_rightRows.map Grid.ofRows
private theorem box17503_6_gram699_right_eq : splitChild? row17503Orientation.signs box17503_6_gram699_run16 0 0 1 10 (168353891266060) true = box17503_6_gram699_right := by decide +kernel

private def box17503_6_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram699_left.bind (run row17503Orientation.signs 8 0x92719761726172516180218021506130631050986194609490626152605286716571648061a975a8519891a46194608495a392a3718387a184a1a3716371a9416480))).map Grid.toRows)
private def box17503_6_gram700_run0 : Option (Grid 11) := box17503_6_gram700_run0Rows.map Grid.ofRows
private theorem box17503_6_gram700_run0_eq : (box17503_6_gram699_left.bind (run row17503Orientation.signs 8 0x92719761726172516180218021506130631050986194609490626152605286716571648061a975a8519891a46194608495a392a3718387a184a1a3716371a9416480)) = box17503_6_gram700_run0 := by decide +kernel

private def box17503_6_gram700_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram700_run0.bind (run row17503Orientation.signs 8 0x92719761726172516180218021506130631050986194609490626152605286716571648061a975a8519891a46194608495a3))).map Grid.toRows)
private def box17503_6_gram700_run8 : Option (Grid 11) := box17503_6_gram700_run8Rows.map Grid.ofRows
private theorem box17503_6_gram700_run8_eq : (box17503_6_gram700_run0.bind (run row17503Orientation.signs 8 0x92719761726172516180218021506130631050986194609490626152605286716571648061a975a8519891a46194608495a3)) = box17503_6_gram700_run8 := by decide +kernel

private def box17503_6_gram700_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram700_run8.bind (run row17503Orientation.signs 8 0x92719761726172516180218021506130631050986194609490626152605286716571))).map Grid.toRows)
private def box17503_6_gram700_run16 : Option (Grid 11) := box17503_6_gram700_run16Rows.map Grid.ofRows
private theorem box17503_6_gram700_run16_eq : (box17503_6_gram700_run8.bind (run row17503Orientation.signs 8 0x92719761726172516180218021506130631050986194609490626152605286716571)) = box17503_6_gram700_run16 := by decide +kernel

private def box17503_6_gram700_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram700_run16.bind (run row17503Orientation.signs 8 0x927197617261725161802180215061306310))).map Grid.toRows)
private def box17503_6_gram700_run24 : Option (Grid 11) := box17503_6_gram700_run24Rows.map Grid.ofRows
private theorem box17503_6_gram700_run24_eq : (box17503_6_gram700_run16.bind (run row17503Orientation.signs 8 0x927197617261725161802180215061306310)) = box17503_6_gram700_run24 := by decide +kernel

private def box17503_6_gram700_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram700_run24.bind (run row17503Orientation.signs 1 0x9271))).map Grid.toRows)
private def box17503_6_gram700_run32 : Option (Grid 11) := box17503_6_gram700_run32Rows.map Grid.ofRows
private theorem box17503_6_gram700_run32_eq : (box17503_6_gram700_run24.bind (run row17503Orientation.signs 1 0x9271)) = box17503_6_gram700_run32 := by decide +kernel

private theorem box17503_6_gram700_run : box17503_6_gram699_left.bind (run row17503Orientation.signs 33 0x92719761726172516180218021506130631050986194609490626152605286716571648061a975a8519891a46194608495a392a3718387a184a1a3716371a9416480) = box17503_6_gram700_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x92719761726172516180218021506130631050986194609490626152605286716571648061a975a8519891a46194608495a392a3718387a184a1a3716371a9416480 box17503_6_gram700_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x92719761726172516180218021506130631050986194609490626152605286716571648061a975a8519891a46194608495a3 box17503_6_gram700_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x92719761726172516180218021506130631050986194609490626152605286716571 box17503_6_gram700_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x927197617261725161802180215061306310 box17503_6_gram700_run24_eq (box17503_6_gram700_run32_eq))))

def box17503_6_gram700 : Tree 11 := .close 33 0x92719761726172516180218021506130631050986194609490626152605286716571648061a975a8519891a46194608495a392a3718387a184a1a3716371a9416480
private theorem box17503_6_gram700_checked : box17503_6_gram700.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram699_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram700_run (by decide +kernel)

private def box17503_6_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram699_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_6_gram701_run0 : Option (Grid 11) := box17503_6_gram701_run0Rows.map Grid.ofRows
private theorem box17503_6_gram701_run0_eq : (box17503_6_gram699_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_6_gram701_run0 := by decide +kernel

private theorem box17503_6_gram701_run : box17503_6_gram699_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_6_gram701_run0 :=
  box17503_6_gram701_run0_eq

def box17503_6_gram701 : Tree 11 := .close 1 0x91a8
private theorem box17503_6_gram701_checked : box17503_6_gram701.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram699_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram701_run (by decide +kernel)

def box17503_6_gram699 : Tree 11 := .split 17 0x867161946480867182a5a28561946052648050a85043867153a8a09882a5a2856194 1 10 (168353891266060) box17503_6_gram700 box17503_6_gram701
private theorem box17503_6_gram699_checked : box17503_6_gram699.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram697_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram699_run box17503_6_gram699_left_eq box17503_6_gram699_right_eq box17503_6_gram700_checked box17503_6_gram701_checked

def box17503_6_gram697 : Tree 11 := .split 15 0x54a1519895a353a8a3854381a371718387a184919381a081908140818031 8 10 (-171787356780043) box17503_6_gram698 box17503_6_gram699
private theorem box17503_6_gram697_checked : box17503_6_gram697.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram696_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram697_run box17503_6_gram697_left_eq box17503_6_gram697_right_eq box17503_6_gram698_checked box17503_6_gram699_checked

private def box17503_6_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram696_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_6_gram702_run0 : Option (Grid 11) := box17503_6_gram702_run0Rows.map Grid.ofRows
private theorem box17503_6_gram702_run0_eq : (box17503_6_gram696_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_6_gram702_run0 := by decide +kernel

private theorem box17503_6_gram702_run : box17503_6_gram696_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_6_gram702_run0 :=
  box17503_6_gram702_run0_eq

def box17503_6_gram702 : Tree 11 := .close 1 0x91a8
private theorem box17503_6_gram702_checked : box17503_6_gram702.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram696_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram702_run (by decide +kernel)

def box17503_6_gram696 : Tree 11 := .split 9 0x84a964a991a4a941903191a4a194a94191a8 1 8 (127012560625548) box17503_6_gram697 box17503_6_gram702
theorem box17503_6_gram696_checked : box17503_6_gram696.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram695_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram696_run box17503_6_gram696_left_eq box17503_6_gram696_right_eq box17503_6_gram697_checked box17503_6_gram702_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
