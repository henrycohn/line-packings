module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram115_left.bind (run row27686Orientation.signs 11 0x3210213032102130321021a7a974a471327197417041))).map Grid.toRows)
private def box27686_14_gram116_run0 : Option (Grid 12) := box27686_14_gram116_run0Rows.map Grid.ofRows
private theorem box27686_14_gram116_run0_eq : (box27686_14_gram115_left.bind (run row27686Orientation.signs 11 0x3210213032102130321021a7a974a471327197417041)) = box27686_14_gram116_run0 := by decide +kernel

private theorem box27686_14_gram116_run : box27686_14_gram115_left.bind (run row27686Orientation.signs 11 0x3210213032102130321021a7a974a471327197417041) = box27686_14_gram116_run0 :=
  box27686_14_gram116_run0_eq

private def box27686_14_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram116_run0 0 0 3 7 (-8825760515265) false).map Grid.toRows)
private def box27686_14_gram116_left : Option (Grid 12) := box27686_14_gram116_leftRows.map Grid.ofRows
private theorem box27686_14_gram116_left_eq : splitChild? row27686Orientation.signs box27686_14_gram116_run0 0 0 3 7 (-8825760515265) false = box27686_14_gram116_left := by decide +kernel

private def box27686_14_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram116_run0 0 0 3 7 (-8825760515265) true).map Grid.toRows)
private def box27686_14_gram116_right : Option (Grid 12) := box27686_14_gram116_rightRows.map Grid.ofRows
private theorem box27686_14_gram116_right_eq : splitChild? row27686Orientation.signs box27686_14_gram116_run0 0 0 3 7 (-8825760515265) true = box27686_14_gram116_right := by decide +kernel

private def box27686_14_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram116_left.bind (run row27686Orientation.signs 6 0x974071309073703197407130))).map Grid.toRows)
private def box27686_14_gram117_run0 : Option (Grid 12) := box27686_14_gram117_run0Rows.map Grid.ofRows
private theorem box27686_14_gram117_run0_eq : (box27686_14_gram116_left.bind (run row27686Orientation.signs 6 0x974071309073703197407130)) = box27686_14_gram117_run0 := by decide +kernel

private theorem box27686_14_gram117_run : box27686_14_gram116_left.bind (run row27686Orientation.signs 6 0x974071309073703197407130) = box27686_14_gram117_run0 :=
  box27686_14_gram117_run0_eq

private def box27686_14_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram117_run0 0 0 1 10 (137029133327610) false).map Grid.toRows)
private def box27686_14_gram117_left : Option (Grid 12) := box27686_14_gram117_leftRows.map Grid.ofRows
private theorem box27686_14_gram117_left_eq : splitChild? row27686Orientation.signs box27686_14_gram117_run0 0 0 1 10 (137029133327610) false = box27686_14_gram117_left := by decide +kernel

private def box27686_14_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram117_run0 0 0 1 10 (137029133327610) true).map Grid.toRows)
private def box27686_14_gram117_right : Option (Grid 12) := box27686_14_gram117_rightRows.map Grid.ofRows
private theorem box27686_14_gram117_right_eq : splitChild? row27686Orientation.signs box27686_14_gram117_run0 0 0 1 10 (137029133327610) true = box27686_14_gram117_right := by decide +kernel

private def box27686_14_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram117_left.bind (run row27686Orientation.signs 8 0x8793987080a3a041437087a3a471a341))).map Grid.toRows)
private def box27686_14_gram118_run0 : Option (Grid 12) := box27686_14_gram118_run0Rows.map Grid.ofRows
private theorem box27686_14_gram118_run0_eq : (box27686_14_gram117_left.bind (run row27686Orientation.signs 8 0x8793987080a3a041437087a3a471a341)) = box27686_14_gram118_run0 := by decide +kernel

private theorem box27686_14_gram118_run : box27686_14_gram117_left.bind (run row27686Orientation.signs 8 0x8793987080a3a041437087a3a471a341) = box27686_14_gram118_run0 :=
  box27686_14_gram118_run0_eq

private def box27686_14_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram118_run0 0 0 1 7 (-174448427447323) false).map Grid.toRows)
private def box27686_14_gram118_left : Option (Grid 12) := box27686_14_gram118_leftRows.map Grid.ofRows
private theorem box27686_14_gram118_left_eq : splitChild? row27686Orientation.signs box27686_14_gram118_run0 0 0 1 7 (-174448427447323) false = box27686_14_gram118_left := by decide +kernel

private def box27686_14_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram118_run0 0 0 1 7 (-174448427447323) true).map Grid.toRows)
private def box27686_14_gram118_right : Option (Grid 12) := box27686_14_gram118_rightRows.map Grid.ofRows
private theorem box27686_14_gram118_right_eq : splitChild? row27686Orientation.signs box27686_14_gram118_run0 0 0 1 7 (-174448427447323) true = box27686_14_gram118_right := by decide +kernel

private def box27686_14_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram118_left.bind (run row27686Orientation.signs 2 0x73212170))).map Grid.toRows)
private def box27686_14_gram119_run0 : Option (Grid 12) := box27686_14_gram119_run0Rows.map Grid.ofRows
private theorem box27686_14_gram119_run0_eq : (box27686_14_gram118_left.bind (run row27686Orientation.signs 2 0x73212170)) = box27686_14_gram119_run0 := by decide +kernel

private theorem box27686_14_gram119_run : box27686_14_gram118_left.bind (run row27686Orientation.signs 2 0x73212170) = box27686_14_gram119_run0 :=
  box27686_14_gram119_run0_eq

def box27686_14_gram119 : Tree 12 := .close 2 0x73212170
private theorem box27686_14_gram119_checked : box27686_14_gram119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram118_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram119_run (by decide +kernel)

private def box27686_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram118_right.bind (run row27686Orientation.signs 14 0x73a88793a3419870974087a380a387939073a471a371437170319870))).map Grid.toRows)
private def box27686_14_gram120_run0 : Option (Grid 12) := box27686_14_gram120_run0Rows.map Grid.ofRows
private theorem box27686_14_gram120_run0_eq : (box27686_14_gram118_right.bind (run row27686Orientation.signs 14 0x73a88793a3419870974087a380a387939073a471a371437170319870)) = box27686_14_gram120_run0 := by decide +kernel

private theorem box27686_14_gram120_run : box27686_14_gram118_right.bind (run row27686Orientation.signs 14 0x73a88793a3419870974087a380a387939073a471a371437170319870) = box27686_14_gram120_run0 :=
  box27686_14_gram120_run0_eq

def box27686_14_gram120 : Tree 12 := .close 14 0x73a88793a3419870974087a380a387939073a471a371437170319870
private theorem box27686_14_gram120_checked : box27686_14_gram120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram118_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram120_run (by decide +kernel)

def box27686_14_gram118 : Tree 12 := .split 8 0x8793987080a3a041437087a3a471a341 1 7 (-174448427447323) box27686_14_gram119 box27686_14_gram120
private theorem box27686_14_gram118_checked : box27686_14_gram118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram117_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram118_run box27686_14_gram118_left_eq box27686_14_gram118_right_eq box27686_14_gram119_checked box27686_14_gram120_checked

private def box27686_14_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram117_right.bind (run row27686Orientation.signs 4 0xa051507375a14370))).map Grid.toRows)
private def box27686_14_gram121_run0 : Option (Grid 12) := box27686_14_gram121_run0Rows.map Grid.ofRows
private theorem box27686_14_gram121_run0_eq : (box27686_14_gram117_right.bind (run row27686Orientation.signs 4 0xa051507375a14370)) = box27686_14_gram121_run0 := by decide +kernel

private theorem box27686_14_gram121_run : box27686_14_gram117_right.bind (run row27686Orientation.signs 4 0xa051507375a14370) = box27686_14_gram121_run0 :=
  box27686_14_gram121_run0_eq

private def box27686_14_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram121_run0 0 0 1 7 (-174448427447323) false).map Grid.toRows)
private def box27686_14_gram121_left : Option (Grid 12) := box27686_14_gram121_leftRows.map Grid.ofRows
private theorem box27686_14_gram121_left_eq : splitChild? row27686Orientation.signs box27686_14_gram121_run0 0 0 1 7 (-174448427447323) false = box27686_14_gram121_left := by decide +kernel

private def box27686_14_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram121_run0 0 0 1 7 (-174448427447323) true).map Grid.toRows)
private def box27686_14_gram121_right : Option (Grid 12) := box27686_14_gram121_rightRows.map Grid.ofRows
private theorem box27686_14_gram121_right_eq : splitChild? row27686Orientation.signs box27686_14_gram121_run0 0 0 1 7 (-174448427447323) true = box27686_14_gram121_right := by decide +kernel

private def box27686_14_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram121_left.bind (run row27686Orientation.signs 2 0x73212170))).map Grid.toRows)
private def box27686_14_gram122_run0 : Option (Grid 12) := box27686_14_gram122_run0Rows.map Grid.ofRows
private theorem box27686_14_gram122_run0_eq : (box27686_14_gram121_left.bind (run row27686Orientation.signs 2 0x73212170)) = box27686_14_gram122_run0 := by decide +kernel

private theorem box27686_14_gram122_run : box27686_14_gram121_left.bind (run row27686Orientation.signs 2 0x73212170) = box27686_14_gram122_run0 :=
  box27686_14_gram122_run0_eq

def box27686_14_gram122 : Tree 12 := .close 2 0x73212170
private theorem box27686_14_gram122_checked : box27686_14_gram122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram121_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram122_run (by decide +kernel)

private def box27686_14_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram121_right.bind (run row27686Orientation.signs 15 0xa970987087a38793a3519870974087a380a35371a341403175a143717031))).map Grid.toRows)
private def box27686_14_gram123_run0 : Option (Grid 12) := box27686_14_gram123_run0Rows.map Grid.ofRows
private theorem box27686_14_gram123_run0_eq : (box27686_14_gram121_right.bind (run row27686Orientation.signs 15 0xa970987087a38793a3519870974087a380a35371a341403175a143717031)) = box27686_14_gram123_run0 := by decide +kernel

private theorem box27686_14_gram123_run : box27686_14_gram121_right.bind (run row27686Orientation.signs 15 0xa970987087a38793a3519870974087a380a35371a341403175a143717031) = box27686_14_gram123_run0 :=
  box27686_14_gram123_run0_eq

private def box27686_14_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram123_run0 0 0 3 7 (-20791561235030) false).map Grid.toRows)
private def box27686_14_gram123_left : Option (Grid 12) := box27686_14_gram123_leftRows.map Grid.ofRows
private theorem box27686_14_gram123_left_eq : splitChild? row27686Orientation.signs box27686_14_gram123_run0 0 0 3 7 (-20791561235030) false = box27686_14_gram123_left := by decide +kernel

private def box27686_14_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram123_run0 0 0 3 7 (-20791561235030) true).map Grid.toRows)
private def box27686_14_gram123_right : Option (Grid 12) := box27686_14_gram123_rightRows.map Grid.ofRows
private theorem box27686_14_gram123_right_eq : splitChild? row27686Orientation.signs box27686_14_gram123_run0 0 0 3 7 (-20791561235030) true = box27686_14_gram123_right := by decide +kernel

private def box27686_14_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram123_left.bind (run row27686Orientation.signs 10 0xa983a970a370974073a8a38787a3879390737031))).map Grid.toRows)
private def box27686_14_gram124_run0 : Option (Grid 12) := box27686_14_gram124_run0Rows.map Grid.ofRows
private theorem box27686_14_gram124_run0_eq : (box27686_14_gram123_left.bind (run row27686Orientation.signs 10 0xa983a970a370974073a8a38787a3879390737031)) = box27686_14_gram124_run0 := by decide +kernel

private theorem box27686_14_gram124_run : box27686_14_gram123_left.bind (run row27686Orientation.signs 10 0xa983a970a370974073a8a38787a3879390737031) = box27686_14_gram124_run0 :=
  box27686_14_gram124_run0_eq

def box27686_14_gram124 : Tree 12 := .close 10 0xa983a970a370974073a8a38787a3879390737031
private theorem box27686_14_gram124_checked : box27686_14_gram124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram123_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram124_run (by decide +kernel)

private def box27686_14_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram123_right.bind (run row27686Orientation.signs 11 0x53a885a7a397a37587a38793a983857353717531a370))).map Grid.toRows)
private def box27686_14_gram125_run0 : Option (Grid 12) := box27686_14_gram125_run0Rows.map Grid.ofRows
private theorem box27686_14_gram125_run0_eq : (box27686_14_gram123_right.bind (run row27686Orientation.signs 11 0x53a885a7a397a37587a38793a983857353717531a370)) = box27686_14_gram125_run0 := by decide +kernel

private theorem box27686_14_gram125_run : box27686_14_gram123_right.bind (run row27686Orientation.signs 11 0x53a885a7a397a37587a38793a983857353717531a370) = box27686_14_gram125_run0 :=
  box27686_14_gram125_run0_eq

def box27686_14_gram125 : Tree 12 := .close 11 0x53a885a7a397a37587a38793a983857353717531a370
private theorem box27686_14_gram125_checked : box27686_14_gram125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram123_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram125_run (by decide +kernel)

def box27686_14_gram123 : Tree 12 := .split 15 0xa970987087a38793a3519870974087a380a35371a341403175a143717031 3 7 (-20791561235030) box27686_14_gram124 box27686_14_gram125
private theorem box27686_14_gram123_checked : box27686_14_gram123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram121_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram123_run box27686_14_gram123_left_eq box27686_14_gram123_right_eq box27686_14_gram124_checked box27686_14_gram125_checked

def box27686_14_gram121 : Tree 12 := .split 4 0xa051507375a14370 1 7 (-174448427447323) box27686_14_gram122 box27686_14_gram123
private theorem box27686_14_gram121_checked : box27686_14_gram121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram117_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram121_run box27686_14_gram121_left_eq box27686_14_gram121_right_eq box27686_14_gram122_checked box27686_14_gram123_checked

def box27686_14_gram117 : Tree 12 := .split 6 0x974071309073703197407130 1 10 (137029133327610) box27686_14_gram118 box27686_14_gram121
private theorem box27686_14_gram117_checked : box27686_14_gram117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram116_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram117_run box27686_14_gram117_left_eq box27686_14_gram117_right_eq box27686_14_gram118_checked box27686_14_gram121_checked

private def box27686_14_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram116_right.bind (run row27686Orientation.signs 32 0xa983a372a2515231a321a970974098302130321080a38093a2739073a372a251a0515231703150314031a3217321532150214370974071302130321021734371327170317130))).map Grid.toRows)
private def box27686_14_gram126_run0 : Option (Grid 12) := box27686_14_gram126_run0Rows.map Grid.ofRows
private theorem box27686_14_gram126_run0_eq : (box27686_14_gram116_right.bind (run row27686Orientation.signs 32 0xa983a372a2515231a321a970974098302130321080a38093a2739073a372a251a0515231703150314031a3217321532150214370974071302130321021734371327170317130)) = box27686_14_gram126_run0 := by decide +kernel

private def box27686_14_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram126_run0.bind (run row27686Orientation.signs 3 0xa983a372a251))).map Grid.toRows)
private def box27686_14_gram126_run32 : Option (Grid 12) := box27686_14_gram126_run32Rows.map Grid.ofRows
private theorem box27686_14_gram126_run32_eq : (box27686_14_gram126_run0.bind (run row27686Orientation.signs 3 0xa983a372a251)) = box27686_14_gram126_run32 := by decide +kernel

private theorem box27686_14_gram126_run : box27686_14_gram116_right.bind (run row27686Orientation.signs 35 0xa983a372a2515231a321a970974098302130321080a38093a2739073a372a251a0515231703150314031a3217321532150214370974071302130321021734371327170317130) = box27686_14_gram126_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xa983a372a2515231a321a970974098302130321080a38093a2739073a372a251a0515231703150314031a3217321532150214370974071302130321021734371327170317130 box27686_14_gram126_run0_eq (box27686_14_gram126_run32_eq)

def box27686_14_gram126 : Tree 12 := .close 35 0xa983a372a2515231a321a970974098302130321080a38093a2739073a372a251a0515231703150314031a3217321532150214370974071302130321021734371327170317130
private theorem box27686_14_gram126_checked : box27686_14_gram126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram116_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram126_run (by decide +kernel)

def box27686_14_gram116 : Tree 12 := .split 11 0x3210213032102130321021a7a974a471327197417041 3 7 (-8825760515265) box27686_14_gram117 box27686_14_gram126
theorem box27686_14_gram116_checked : box27686_14_gram116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram115_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram116_run box27686_14_gram116_left_eq box27686_14_gram116_right_eq box27686_14_gram117_checked box27686_14_gram126_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
