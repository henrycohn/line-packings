module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram115_left.bind (run row27686Orientation.signs 10 0x3210a974a341437097402130321021a732717041))).map Grid.toRows)
private def box27686_13_gram116_run0 : Option (Grid 12) := box27686_13_gram116_run0Rows.map Grid.ofRows
private theorem box27686_13_gram116_run0_eq : (box27686_13_gram115_left.bind (run row27686Orientation.signs 10 0x3210a974a341437097402130321021a732717041)) = box27686_13_gram116_run0 := by decide +kernel

private theorem box27686_13_gram116_run : box27686_13_gram115_left.bind (run row27686Orientation.signs 10 0x3210a974a341437097402130321021a732717041) = box27686_13_gram116_run0 :=
  box27686_13_gram116_run0_eq

private def box27686_13_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram116_run0 0 0 3 7 (-9263717389197) false).map Grid.toRows)
private def box27686_13_gram116_left : Option (Grid 12) := box27686_13_gram116_leftRows.map Grid.ofRows
private theorem box27686_13_gram116_left_eq : splitChild? row27686Orientation.signs box27686_13_gram116_run0 0 0 3 7 (-9263717389197) false = box27686_13_gram116_left := by decide +kernel

private def box27686_13_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram116_run0 0 0 3 7 (-9263717389197) true).map Grid.toRows)
private def box27686_13_gram116_right : Option (Grid 12) := box27686_13_gram116_rightRows.map Grid.ofRows
private theorem box27686_13_gram116_right_eq : splitChild? row27686Orientation.signs box27686_13_gram116_run0 0 0 3 7 (-9263717389197) true = box27686_13_gram116_right := by decide +kernel

private def box27686_13_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram116_left.bind (run row27686Orientation.signs 5 0x97407130907370317130))).map Grid.toRows)
private def box27686_13_gram117_run0 : Option (Grid 12) := box27686_13_gram117_run0Rows.map Grid.ofRows
private theorem box27686_13_gram117_run0_eq : (box27686_13_gram116_left.bind (run row27686Orientation.signs 5 0x97407130907370317130)) = box27686_13_gram117_run0 := by decide +kernel

private theorem box27686_13_gram117_run : box27686_13_gram116_left.bind (run row27686Orientation.signs 5 0x97407130907370317130) = box27686_13_gram117_run0 :=
  box27686_13_gram117_run0_eq

private def box27686_13_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram117_run0 0 0 1 10 (136710626180799) false).map Grid.toRows)
private def box27686_13_gram117_left : Option (Grid 12) := box27686_13_gram117_leftRows.map Grid.ofRows
private theorem box27686_13_gram117_left_eq : splitChild? row27686Orientation.signs box27686_13_gram117_run0 0 0 1 10 (136710626180799) false = box27686_13_gram117_left := by decide +kernel

private def box27686_13_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram117_run0 0 0 1 10 (136710626180799) true).map Grid.toRows)
private def box27686_13_gram117_right : Option (Grid 12) := box27686_13_gram117_rightRows.map Grid.ofRows
private theorem box27686_13_gram117_right_eq : splitChild? row27686Orientation.signs box27686_13_gram117_run0 0 0 1 10 (136710626180799) true = box27686_13_gram117_right := by decide +kernel

private def box27686_13_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram117_left.bind (run row27686Orientation.signs 11 0x8793987080a3a051a041504187a354a1a471a3414370))).map Grid.toRows)
private def box27686_13_gram118_run0 : Option (Grid 12) := box27686_13_gram118_run0Rows.map Grid.ofRows
private theorem box27686_13_gram118_run0_eq : (box27686_13_gram117_left.bind (run row27686Orientation.signs 11 0x8793987080a3a051a041504187a354a1a471a3414370)) = box27686_13_gram118_run0 := by decide +kernel

private theorem box27686_13_gram118_run : box27686_13_gram117_left.bind (run row27686Orientation.signs 11 0x8793987080a3a051a041504187a354a1a471a3414370) = box27686_13_gram118_run0 :=
  box27686_13_gram118_run0_eq

private def box27686_13_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram118_run0 0 0 1 7 (-174892525507483) false).map Grid.toRows)
private def box27686_13_gram118_left : Option (Grid 12) := box27686_13_gram118_leftRows.map Grid.ofRows
private theorem box27686_13_gram118_left_eq : splitChild? row27686Orientation.signs box27686_13_gram118_run0 0 0 1 7 (-174892525507483) false = box27686_13_gram118_left := by decide +kernel

private def box27686_13_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram118_run0 0 0 1 7 (-174892525507483) true).map Grid.toRows)
private def box27686_13_gram118_right : Option (Grid 12) := box27686_13_gram118_rightRows.map Grid.ofRows
private theorem box27686_13_gram118_right_eq : splitChild? row27686Orientation.signs box27686_13_gram118_run0 0 0 1 7 (-174892525507483) true = box27686_13_gram118_right := by decide +kernel

private def box27686_13_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram118_left.bind (run row27686Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27686_13_gram119_run0 : Option (Grid 12) := box27686_13_gram119_run0Rows.map Grid.ofRows
private theorem box27686_13_gram119_run0_eq : (box27686_13_gram118_left.bind (run row27686Orientation.signs 1 0x3071)) = box27686_13_gram119_run0 := by decide +kernel

private theorem box27686_13_gram119_run : box27686_13_gram118_left.bind (run row27686Orientation.signs 1 0x3071) = box27686_13_gram119_run0 :=
  box27686_13_gram119_run0_eq

def box27686_13_gram119 : Tree 12 := .close 1 0x3071
private theorem box27686_13_gram119_checked : box27686_13_gram119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram118_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram119_run (by decide +kernel)

private def box27686_13_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram118_right.bind (run row27686Orientation.signs 15 0x73a88793a3419870974080a787a380a387939073a471a371437170319870))).map Grid.toRows)
private def box27686_13_gram120_run0 : Option (Grid 12) := box27686_13_gram120_run0Rows.map Grid.ofRows
private theorem box27686_13_gram120_run0_eq : (box27686_13_gram118_right.bind (run row27686Orientation.signs 15 0x73a88793a3419870974080a787a380a387939073a471a371437170319870)) = box27686_13_gram120_run0 := by decide +kernel

private theorem box27686_13_gram120_run : box27686_13_gram118_right.bind (run row27686Orientation.signs 15 0x73a88793a3419870974080a787a380a387939073a471a371437170319870) = box27686_13_gram120_run0 :=
  box27686_13_gram120_run0_eq

def box27686_13_gram120 : Tree 12 := .close 15 0x73a88793a3419870974080a787a380a387939073a471a371437170319870
private theorem box27686_13_gram120_checked : box27686_13_gram120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram118_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram120_run (by decide +kernel)

def box27686_13_gram118 : Tree 12 := .split 11 0x8793987080a3a051a041504187a354a1a471a3414370 1 7 (-174892525507483) box27686_13_gram119 box27686_13_gram120
private theorem box27686_13_gram118_checked : box27686_13_gram118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram117_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram118_run box27686_13_gram118_left_eq box27686_13_gram118_right_eq box27686_13_gram119_checked box27686_13_gram120_checked

private def box27686_13_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram117_right.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_13_gram121_run0 : Option (Grid 12) := box27686_13_gram121_run0Rows.map Grid.ofRows
private theorem box27686_13_gram121_run0_eq : (box27686_13_gram117_right.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_13_gram121_run0 := by decide +kernel

private theorem box27686_13_gram121_run : box27686_13_gram117_right.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_13_gram121_run0 :=
  box27686_13_gram121_run0_eq

private def box27686_13_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram121_run0 0 0 1 7 (-174892525507483) false).map Grid.toRows)
private def box27686_13_gram121_left : Option (Grid 12) := box27686_13_gram121_leftRows.map Grid.ofRows
private theorem box27686_13_gram121_left_eq : splitChild? row27686Orientation.signs box27686_13_gram121_run0 0 0 1 7 (-174892525507483) false = box27686_13_gram121_left := by decide +kernel

private def box27686_13_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram121_run0 0 0 1 7 (-174892525507483) true).map Grid.toRows)
private def box27686_13_gram121_right : Option (Grid 12) := box27686_13_gram121_rightRows.map Grid.ofRows
private theorem box27686_13_gram121_right_eq : splitChild? row27686Orientation.signs box27686_13_gram121_run0 0 0 1 7 (-174892525507483) true = box27686_13_gram121_right := by decide +kernel

private def box27686_13_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram121_left.bind (run row27686Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27686_13_gram122_run0 : Option (Grid 12) := box27686_13_gram122_run0Rows.map Grid.ofRows
private theorem box27686_13_gram122_run0_eq : (box27686_13_gram121_left.bind (run row27686Orientation.signs 1 0x3071)) = box27686_13_gram122_run0 := by decide +kernel

private theorem box27686_13_gram122_run : box27686_13_gram121_left.bind (run row27686Orientation.signs 1 0x3071) = box27686_13_gram122_run0 :=
  box27686_13_gram122_run0_eq

def box27686_13_gram122 : Tree 12 := .close 1 0x3071
private theorem box27686_13_gram122_checked : box27686_13_gram122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram121_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram122_run (by decide +kernel)

private def box27686_13_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram121_right.bind (run row27686Orientation.signs 11 0xa3519870974087a380a35371a341a04175a1a4717031))).map Grid.toRows)
private def box27686_13_gram123_run0 : Option (Grid 12) := box27686_13_gram123_run0Rows.map Grid.ofRows
private theorem box27686_13_gram123_run0_eq : (box27686_13_gram121_right.bind (run row27686Orientation.signs 11 0xa3519870974087a380a35371a341a04175a1a4717031)) = box27686_13_gram123_run0 := by decide +kernel

private theorem box27686_13_gram123_run : box27686_13_gram121_right.bind (run row27686Orientation.signs 11 0xa3519870974087a380a35371a341a04175a1a4717031) = box27686_13_gram123_run0 :=
  box27686_13_gram123_run0_eq

private def box27686_13_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram123_run0 0 0 3 7 (-21243586937877) false).map Grid.toRows)
private def box27686_13_gram123_left : Option (Grid 12) := box27686_13_gram123_leftRows.map Grid.ofRows
private theorem box27686_13_gram123_left_eq : splitChild? row27686Orientation.signs box27686_13_gram123_run0 0 0 3 7 (-21243586937877) false = box27686_13_gram123_left := by decide +kernel

private def box27686_13_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram123_run0 0 0 3 7 (-21243586937877) true).map Grid.toRows)
private def box27686_13_gram123_right : Option (Grid 12) := box27686_13_gram123_rightRows.map Grid.ofRows
private theorem box27686_13_gram123_right_eq : splitChild? row27686Orientation.signs box27686_13_gram123_run0 0 0 3 7 (-21243586937877) true = box27686_13_gram123_right := by decide +kernel

private def box27686_13_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram123_left.bind (run row27686Orientation.signs 10 0xa983a970a370974073a8a38787a3879390737031))).map Grid.toRows)
private def box27686_13_gram124_run0 : Option (Grid 12) := box27686_13_gram124_run0Rows.map Grid.ofRows
private theorem box27686_13_gram124_run0_eq : (box27686_13_gram123_left.bind (run row27686Orientation.signs 10 0xa983a970a370974073a8a38787a3879390737031)) = box27686_13_gram124_run0 := by decide +kernel

private theorem box27686_13_gram124_run : box27686_13_gram123_left.bind (run row27686Orientation.signs 10 0xa983a970a370974073a8a38787a3879390737031) = box27686_13_gram124_run0 :=
  box27686_13_gram124_run0_eq

def box27686_13_gram124 : Tree 12 := .close 10 0xa983a970a370974073a8a38787a3879390737031
private theorem box27686_13_gram124_checked : box27686_13_gram124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram123_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram124_run (by decide +kernel)

private def box27686_13_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram123_right.bind (run row27686Orientation.signs 3 0x73a88793a370))).map Grid.toRows)
private def box27686_13_gram125_run0 : Option (Grid 12) := box27686_13_gram125_run0Rows.map Grid.ofRows
private theorem box27686_13_gram125_run0_eq : (box27686_13_gram123_right.bind (run row27686Orientation.signs 3 0x73a88793a370)) = box27686_13_gram125_run0 := by decide +kernel

private theorem box27686_13_gram125_run : box27686_13_gram123_right.bind (run row27686Orientation.signs 3 0x73a88793a370) = box27686_13_gram125_run0 :=
  box27686_13_gram125_run0_eq

def box27686_13_gram125 : Tree 12 := .close 3 0x73a88793a370
private theorem box27686_13_gram125_checked : box27686_13_gram125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram123_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram125_run (by decide +kernel)

def box27686_13_gram123 : Tree 12 := .split 11 0xa3519870974087a380a35371a341a04175a1a4717031 3 7 (-21243586937877) box27686_13_gram124 box27686_13_gram125
private theorem box27686_13_gram123_checked : box27686_13_gram123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram121_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram123_run box27686_13_gram123_left_eq box27686_13_gram123_right_eq box27686_13_gram124_checked box27686_13_gram125_checked

def box27686_13_gram121 : Tree 12 := .split 3 0xa051507375a1 1 7 (-174892525507483) box27686_13_gram122 box27686_13_gram123
private theorem box27686_13_gram121_checked : box27686_13_gram121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram117_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram121_run box27686_13_gram121_left_eq box27686_13_gram121_right_eq box27686_13_gram122_checked box27686_13_gram123_checked

def box27686_13_gram117 : Tree 12 := .split 5 0x97407130907370317130 1 10 (136710626180799) box27686_13_gram118 box27686_13_gram121
private theorem box27686_13_gram117_checked : box27686_13_gram117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram116_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram117_run box27686_13_gram117_left_eq box27686_13_gram117_right_eq box27686_13_gram118_checked box27686_13_gram121_checked

private def box27686_13_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram116_right.bind (run row27686Orientation.signs 30 0x53a7a397a983a3217321a9709870a3709740321087a380a3a273a073a251a05152317031a32173215021713021303210a27321739073327175317031))).map Grid.toRows)
private def box27686_13_gram126_run0 : Option (Grid 12) := box27686_13_gram126_run0Rows.map Grid.ofRows
private theorem box27686_13_gram126_run0_eq : (box27686_13_gram116_right.bind (run row27686Orientation.signs 30 0x53a7a397a983a3217321a9709870a3709740321087a380a3a273a073a251a05152317031a32173215021713021303210a27321739073327175317031)) = box27686_13_gram126_run0 := by decide +kernel

private theorem box27686_13_gram126_run : box27686_13_gram116_right.bind (run row27686Orientation.signs 30 0x53a7a397a983a3217321a9709870a3709740321087a380a3a273a073a251a05152317031a32173215021713021303210a27321739073327175317031) = box27686_13_gram126_run0 :=
  box27686_13_gram126_run0_eq

def box27686_13_gram126 : Tree 12 := .close 30 0x53a7a397a983a3217321a9709870a3709740321087a380a3a273a073a251a05152317031a32173215021713021303210a27321739073327175317031
private theorem box27686_13_gram126_checked : box27686_13_gram126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram116_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram126_run (by decide +kernel)

def box27686_13_gram116 : Tree 12 := .split 10 0x3210a974a341437097402130321021a732717041 3 7 (-9263717389197) box27686_13_gram117 box27686_13_gram126
theorem box27686_13_gram116_checked : box27686_13_gram116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram115_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram116_run box27686_13_gram116_left_eq box27686_13_gram116_right_eq box27686_13_gram117_checked box27686_13_gram126_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
