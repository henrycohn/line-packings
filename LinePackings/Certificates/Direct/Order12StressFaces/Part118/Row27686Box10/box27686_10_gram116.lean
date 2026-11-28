module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_10_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram115_left.bind (run row27686Orientation.signs 11 0x974092303210a3412130321021a7a974a47132717041))).map Grid.toRows)
private def box27686_10_gram116_run0 : Option (Grid 12) := box27686_10_gram116_run0Rows.map Grid.ofRows
private theorem box27686_10_gram116_run0_eq : (box27686_10_gram115_left.bind (run row27686Orientation.signs 11 0x974092303210a3412130321021a7a974a47132717041)) = box27686_10_gram116_run0 := by decide +kernel

private theorem box27686_10_gram116_run : box27686_10_gram115_left.bind (run row27686Orientation.signs 11 0x974092303210a3412130321021a7a974a47132717041) = box27686_10_gram116_run0 :=
  box27686_10_gram116_run0_eq

private def box27686_10_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram116_run0 0 0 3 7 (-10570404125121) false).map Grid.toRows)
private def box27686_10_gram116_left : Option (Grid 12) := box27686_10_gram116_leftRows.map Grid.ofRows
private theorem box27686_10_gram116_left_eq : splitChild? row27686Orientation.signs box27686_10_gram116_run0 0 0 3 7 (-10570404125121) false = box27686_10_gram116_left := by decide +kernel

private def box27686_10_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram116_run0 0 0 3 7 (-10570404125121) true).map Grid.toRows)
private def box27686_10_gram116_right : Option (Grid 12) := box27686_10_gram116_rightRows.map Grid.ofRows
private theorem box27686_10_gram116_right_eq : splitChild? row27686Orientation.signs box27686_10_gram116_run0 0 0 3 7 (-10570404125121) true = box27686_10_gram116_right := by decide +kernel

private def box27686_10_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram116_left.bind (run row27686Orientation.signs 8 0x90737031437097407130907370317130))).map Grid.toRows)
private def box27686_10_gram117_run0 : Option (Grid 12) := box27686_10_gram117_run0Rows.map Grid.ofRows
private theorem box27686_10_gram117_run0_eq : (box27686_10_gram116_left.bind (run row27686Orientation.signs 8 0x90737031437097407130907370317130)) = box27686_10_gram117_run0 := by decide +kernel

private theorem box27686_10_gram117_run : box27686_10_gram116_left.bind (run row27686Orientation.signs 8 0x90737031437097407130907370317130) = box27686_10_gram117_run0 :=
  box27686_10_gram117_run0_eq

private def box27686_10_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram117_run0 0 0 1 10 (135756195730783) false).map Grid.toRows)
private def box27686_10_gram117_left : Option (Grid 12) := box27686_10_gram117_leftRows.map Grid.ofRows
private theorem box27686_10_gram117_left_eq : splitChild? row27686Orientation.signs box27686_10_gram117_run0 0 0 1 10 (135756195730783) false = box27686_10_gram117_left := by decide +kernel

private def box27686_10_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram117_run0 0 0 1 10 (135756195730783) true).map Grid.toRows)
private def box27686_10_gram117_right : Option (Grid 12) := box27686_10_gram117_rightRows.map Grid.ofRows
private theorem box27686_10_gram117_right_eq : splitChild? row27686Orientation.signs box27686_10_gram117_run0 0 0 1 10 (135756195730783) true = box27686_10_gram117_right := by decide +kernel

private def box27686_10_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram117_left.bind (run row27686Orientation.signs 10 0x8793987080a3a051a04187a3507375a1a471a341))).map Grid.toRows)
private def box27686_10_gram118_run0 : Option (Grid 12) := box27686_10_gram118_run0Rows.map Grid.ofRows
private theorem box27686_10_gram118_run0_eq : (box27686_10_gram117_left.bind (run row27686Orientation.signs 10 0x8793987080a3a051a04187a3507375a1a471a341)) = box27686_10_gram118_run0 := by decide +kernel

private theorem box27686_10_gram118_run : box27686_10_gram117_left.bind (run row27686Orientation.signs 10 0x8793987080a3a051a04187a3507375a1a471a341) = box27686_10_gram118_run0 :=
  box27686_10_gram118_run0_eq

private def box27686_10_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram118_run0 0 0 1 7 (-176202247312949) false).map Grid.toRows)
private def box27686_10_gram118_left : Option (Grid 12) := box27686_10_gram118_leftRows.map Grid.ofRows
private theorem box27686_10_gram118_left_eq : splitChild? row27686Orientation.signs box27686_10_gram118_run0 0 0 1 7 (-176202247312949) false = box27686_10_gram118_left := by decide +kernel

private def box27686_10_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram118_run0 0 0 1 7 (-176202247312949) true).map Grid.toRows)
private def box27686_10_gram118_right : Option (Grid 12) := box27686_10_gram118_rightRows.map Grid.ofRows
private theorem box27686_10_gram118_right_eq : splitChild? row27686Orientation.signs box27686_10_gram118_run0 0 0 1 7 (-176202247312949) true = box27686_10_gram118_right := by decide +kernel

private def box27686_10_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram118_left.bind (run row27686Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27686_10_gram119_run0 : Option (Grid 12) := box27686_10_gram119_run0Rows.map Grid.ofRows
private theorem box27686_10_gram119_run0_eq : (box27686_10_gram118_left.bind (run row27686Orientation.signs 1 0x3071)) = box27686_10_gram119_run0 := by decide +kernel

private theorem box27686_10_gram119_run : box27686_10_gram118_left.bind (run row27686Orientation.signs 1 0x3071) = box27686_10_gram119_run0 :=
  box27686_10_gram119_run0_eq

def box27686_10_gram119 : Tree 12 := .close 1 0x3071
private theorem box27686_10_gram119_checked : box27686_10_gram119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram118_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram119_run (by decide +kernel)

private def box27686_10_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram118_right.bind (run row27686Orientation.signs 19 0xa983a341a490a940a097a9839073a341a0419870974087a380a390738073a471a37143717031))).map Grid.toRows)
private def box27686_10_gram120_run0 : Option (Grid 12) := box27686_10_gram120_run0Rows.map Grid.ofRows
private theorem box27686_10_gram120_run0_eq : (box27686_10_gram118_right.bind (run row27686Orientation.signs 19 0xa983a341a490a940a097a9839073a341a0419870974087a380a390738073a471a37143717031)) = box27686_10_gram120_run0 := by decide +kernel

private theorem box27686_10_gram120_run : box27686_10_gram118_right.bind (run row27686Orientation.signs 19 0xa983a341a490a940a097a9839073a341a0419870974087a380a390738073a471a37143717031) = box27686_10_gram120_run0 :=
  box27686_10_gram120_run0_eq

def box27686_10_gram120 : Tree 12 := .close 19 0xa983a341a490a940a097a9839073a341a0419870974087a380a390738073a471a37143717031
private theorem box27686_10_gram120_checked : box27686_10_gram120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram118_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram120_run (by decide +kernel)

def box27686_10_gram118 : Tree 12 := .split 10 0x8793987080a3a051a04187a3507375a1a471a341 1 7 (-176202247312949) box27686_10_gram119 box27686_10_gram120
private theorem box27686_10_gram118_checked : box27686_10_gram118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram117_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram118_run box27686_10_gram118_left_eq box27686_10_gram118_right_eq box27686_10_gram119_checked box27686_10_gram120_checked

private def box27686_10_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram117_right.bind (run row27686Orientation.signs 8 0x87a380a3a051a341a041507375a1a471))).map Grid.toRows)
private def box27686_10_gram121_run0 : Option (Grid 12) := box27686_10_gram121_run0Rows.map Grid.ofRows
private theorem box27686_10_gram121_run0_eq : (box27686_10_gram117_right.bind (run row27686Orientation.signs 8 0x87a380a3a051a341a041507375a1a471)) = box27686_10_gram121_run0 := by decide +kernel

private theorem box27686_10_gram121_run : box27686_10_gram117_right.bind (run row27686Orientation.signs 8 0x87a380a3a051a341a041507375a1a471) = box27686_10_gram121_run0 :=
  box27686_10_gram121_run0_eq

private def box27686_10_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram121_run0 0 0 1 7 (-176202247312949) false).map Grid.toRows)
private def box27686_10_gram121_left : Option (Grid 12) := box27686_10_gram121_leftRows.map Grid.ofRows
private theorem box27686_10_gram121_left_eq : splitChild? row27686Orientation.signs box27686_10_gram121_run0 0 0 1 7 (-176202247312949) false = box27686_10_gram121_left := by decide +kernel

private def box27686_10_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram121_run0 0 0 1 7 (-176202247312949) true).map Grid.toRows)
private def box27686_10_gram121_right : Option (Grid 12) := box27686_10_gram121_rightRows.map Grid.ofRows
private theorem box27686_10_gram121_right_eq : splitChild? row27686Orientation.signs box27686_10_gram121_run0 0 0 1 7 (-176202247312949) true = box27686_10_gram121_right := by decide +kernel

private def box27686_10_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram121_left.bind (run row27686Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27686_10_gram122_run0 : Option (Grid 12) := box27686_10_gram122_run0Rows.map Grid.ofRows
private theorem box27686_10_gram122_run0_eq : (box27686_10_gram121_left.bind (run row27686Orientation.signs 1 0x3071)) = box27686_10_gram122_run0 := by decide +kernel

private theorem box27686_10_gram122_run : box27686_10_gram121_left.bind (run row27686Orientation.signs 1 0x3071) = box27686_10_gram122_run0 :=
  box27686_10_gram122_run0_eq

def box27686_10_gram122 : Tree 12 := .close 1 0x3071
private theorem box27686_10_gram122_checked : box27686_10_gram122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram121_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram122_run (by decide +kernel)

private def box27686_10_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram121_right.bind (run row27686Orientation.signs 17 0x73a88793a37073a887937031974073a88793703173a8879340319870974043717031))).map Grid.toRows)
private def box27686_10_gram123_run0 : Option (Grid 12) := box27686_10_gram123_run0Rows.map Grid.ofRows
private theorem box27686_10_gram123_run0_eq : (box27686_10_gram121_right.bind (run row27686Orientation.signs 17 0x73a88793a37073a887937031974073a88793703173a8879340319870974043717031)) = box27686_10_gram123_run0 := by decide +kernel

private theorem box27686_10_gram123_run : box27686_10_gram121_right.bind (run row27686Orientation.signs 17 0x73a88793a37073a887937031974073a88793703173a8879340319870974043717031) = box27686_10_gram123_run0 :=
  box27686_10_gram123_run0_eq

def box27686_10_gram123 : Tree 12 := .close 17 0x73a88793a37073a887937031974073a88793703173a8879340319870974043717031
private theorem box27686_10_gram123_checked : box27686_10_gram123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram121_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram123_run (by decide +kernel)

def box27686_10_gram121 : Tree 12 := .split 8 0x87a380a3a051a341a041507375a1a471 1 7 (-176202247312949) box27686_10_gram122 box27686_10_gram123
private theorem box27686_10_gram121_checked : box27686_10_gram121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram117_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram121_run box27686_10_gram121_left_eq box27686_10_gram121_right_eq box27686_10_gram122_checked box27686_10_gram123_checked

def box27686_10_gram117 : Tree 12 := .split 8 0x90737031437097407130907370317130 1 10 (135756195730783) box27686_10_gram118 box27686_10_gram121
private theorem box27686_10_gram117_checked : box27686_10_gram117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram116_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram117_run box27686_10_gram117_left_eq box27686_10_gram117_right_eq box27686_10_gram118_checked box27686_10_gram121_checked

private def box27686_10_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram116_right.bind (run row27686Orientation.signs 32 0x327173a8879373219870a37097402130321087a380a387938093a073907370319821a3217321a37097407130213032109174a2739273a271a051703197408230713021303210917321739073507375a1327170317130))).map Grid.toRows)
private def box27686_10_gram124_run0 : Option (Grid 12) := box27686_10_gram124_run0Rows.map Grid.ofRows
private theorem box27686_10_gram124_run0_eq : (box27686_10_gram116_right.bind (run row27686Orientation.signs 32 0x327173a8879373219870a37097402130321087a380a387938093a073907370319821a3217321a37097407130213032109174a2739273a271a051703197408230713021303210917321739073507375a1327170317130)) = box27686_10_gram124_run0 := by decide +kernel

private def box27686_10_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram124_run0.bind (run row27686Orientation.signs 11 0x327173a8879373219870a37097402130321087a380a3))).map Grid.toRows)
private def box27686_10_gram124_run32 : Option (Grid 12) := box27686_10_gram124_run32Rows.map Grid.ofRows
private theorem box27686_10_gram124_run32_eq : (box27686_10_gram124_run0.bind (run row27686Orientation.signs 11 0x327173a8879373219870a37097402130321087a380a3)) = box27686_10_gram124_run32 := by decide +kernel

private theorem box27686_10_gram124_run : box27686_10_gram116_right.bind (run row27686Orientation.signs 43 0x327173a8879373219870a37097402130321087a380a387938093a073907370319821a3217321a37097407130213032109174a2739273a271a051703197408230713021303210917321739073507375a1327170317130) = box27686_10_gram124_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x327173a8879373219870a37097402130321087a380a387938093a073907370319821a3217321a37097407130213032109174a2739273a271a051703197408230713021303210917321739073507375a1327170317130 box27686_10_gram124_run0_eq (box27686_10_gram124_run32_eq)

def box27686_10_gram124 : Tree 12 := .close 43 0x327173a8879373219870a37097402130321087a380a387938093a073907370319821a3217321a37097407130213032109174a2739273a271a051703197408230713021303210917321739073507375a1327170317130
private theorem box27686_10_gram124_checked : box27686_10_gram124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram116_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram124_run (by decide +kernel)

def box27686_10_gram116 : Tree 12 := .split 11 0x974092303210a3412130321021a7a974a47132717041 3 7 (-10570404125121) box27686_10_gram117 box27686_10_gram124
theorem box27686_10_gram116_checked : box27686_10_gram116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram115_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram116_run box27686_10_gram116_left_eq box27686_10_gram116_right_eq box27686_10_gram117_checked box27686_10_gram124_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
