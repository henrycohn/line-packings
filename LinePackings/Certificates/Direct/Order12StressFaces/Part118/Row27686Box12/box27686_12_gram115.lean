module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram114_left.bind (run row27686Orientation.signs 16 0x3210213032109740923021303210213032109574217354713271974170417531))).map Grid.toRows)
private def box27686_12_gram115_run0 : Option (Grid 12) := box27686_12_gram115_run0Rows.map Grid.ofRows
private theorem box27686_12_gram115_run0_eq : (box27686_12_gram114_left.bind (run row27686Orientation.signs 16 0x3210213032109740923021303210213032109574217354713271974170417531)) = box27686_12_gram115_run0 := by decide +kernel

private theorem box27686_12_gram115_run : box27686_12_gram114_left.bind (run row27686Orientation.signs 16 0x3210213032109740923021303210213032109574217354713271974170417531) = box27686_12_gram115_run0 :=
  box27686_12_gram115_run0_eq

private def box27686_12_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram115_run0 0 0 1 10 (159657939421676) false).map Grid.toRows)
private def box27686_12_gram115_left : Option (Grid 12) := box27686_12_gram115_leftRows.map Grid.ofRows
private theorem box27686_12_gram115_left_eq : splitChild? row27686Orientation.signs box27686_12_gram115_run0 0 0 1 10 (159657939421676) false = box27686_12_gram115_left := by decide +kernel

private def box27686_12_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram115_run0 0 0 1 10 (159657939421676) true).map Grid.toRows)
private def box27686_12_gram115_right : Option (Grid 12) := box27686_12_gram115_rightRows.map Grid.ofRows
private theorem box27686_12_gram115_right_eq : splitChild? row27686Orientation.signs box27686_12_gram115_run0 0 0 1 10 (159657939421676) true = box27686_12_gram115_right := by decide +kernel

private def box27686_12_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram115_left.bind (run row27686Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27686_12_gram116_run0 : Option (Grid 12) := box27686_12_gram116_run0Rows.map Grid.ofRows
private theorem box27686_12_gram116_run0_eq : (box27686_12_gram115_left.bind (run row27686Orientation.signs 1 0xa974)) = box27686_12_gram116_run0 := by decide +kernel

private theorem box27686_12_gram116_run : box27686_12_gram115_left.bind (run row27686Orientation.signs 1 0xa974) = box27686_12_gram116_run0 :=
  box27686_12_gram116_run0_eq

private def box27686_12_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram116_run0 0 0 3 7 (-9700476232996) false).map Grid.toRows)
private def box27686_12_gram116_left : Option (Grid 12) := box27686_12_gram116_leftRows.map Grid.ofRows
private theorem box27686_12_gram116_left_eq : splitChild? row27686Orientation.signs box27686_12_gram116_run0 0 0 3 7 (-9700476232996) false = box27686_12_gram116_left := by decide +kernel

private def box27686_12_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram116_run0 0 0 3 7 (-9700476232996) true).map Grid.toRows)
private def box27686_12_gram116_right : Option (Grid 12) := box27686_12_gram116_rightRows.map Grid.ofRows
private theorem box27686_12_gram116_right_eq : splitChild? row27686Orientation.signs box27686_12_gram116_run0 0 0 3 7 (-9700476232996) true = box27686_12_gram116_right := by decide +kernel

private def box27686_12_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram116_left.bind (run row27686Orientation.signs 8 0x97407130907370319740713070317130))).map Grid.toRows)
private def box27686_12_gram117_run0 : Option (Grid 12) := box27686_12_gram117_run0Rows.map Grid.ofRows
private theorem box27686_12_gram117_run0_eq : (box27686_12_gram116_left.bind (run row27686Orientation.signs 8 0x97407130907370319740713070317130)) = box27686_12_gram117_run0 := by decide +kernel

private theorem box27686_12_gram117_run : box27686_12_gram116_left.bind (run row27686Orientation.signs 8 0x97407130907370319740713070317130) = box27686_12_gram117_run0 :=
  box27686_12_gram117_run0_eq

private def box27686_12_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram117_run0 0 0 1 10 (136392300865726) false).map Grid.toRows)
private def box27686_12_gram117_left : Option (Grid 12) := box27686_12_gram117_leftRows.map Grid.ofRows
private theorem box27686_12_gram117_left_eq : splitChild? row27686Orientation.signs box27686_12_gram117_run0 0 0 1 10 (136392300865726) false = box27686_12_gram117_left := by decide +kernel

private def box27686_12_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram117_run0 0 0 1 10 (136392300865726) true).map Grid.toRows)
private def box27686_12_gram117_right : Option (Grid 12) := box27686_12_gram117_rightRows.map Grid.ofRows
private theorem box27686_12_gram117_right_eq : splitChild? row27686Orientation.signs box27686_12_gram117_run0 0 0 1 10 (136392300865726) true = box27686_12_gram117_right := by decide +kernel

private def box27686_12_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram117_left.bind (run row27686Orientation.signs 24 0x8793807398708793807398708793807398708793807398708793987080a3a051a04187a3507375a1a471a34140314370))).map Grid.toRows)
private def box27686_12_gram118_run0 : Option (Grid 12) := box27686_12_gram118_run0Rows.map Grid.ofRows
private theorem box27686_12_gram118_run0_eq : (box27686_12_gram117_left.bind (run row27686Orientation.signs 24 0x8793807398708793807398708793807398708793807398708793987080a3a051a04187a3507375a1a471a34140314370)) = box27686_12_gram118_run0 := by decide +kernel

private theorem box27686_12_gram118_run : box27686_12_gram117_left.bind (run row27686Orientation.signs 24 0x8793807398708793807398708793807398708793807398708793987080a3a051a04187a3507375a1a471a34140314370) = box27686_12_gram118_run0 :=
  box27686_12_gram118_run0_eq

private def box27686_12_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram118_run0 0 0 1 7 (-175332830238654) false).map Grid.toRows)
private def box27686_12_gram118_left : Option (Grid 12) := box27686_12_gram118_leftRows.map Grid.ofRows
private theorem box27686_12_gram118_left_eq : splitChild? row27686Orientation.signs box27686_12_gram118_run0 0 0 1 7 (-175332830238654) false = box27686_12_gram118_left := by decide +kernel

private def box27686_12_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram118_run0 0 0 1 7 (-175332830238654) true).map Grid.toRows)
private def box27686_12_gram118_right : Option (Grid 12) := box27686_12_gram118_rightRows.map Grid.ofRows
private theorem box27686_12_gram118_right_eq : splitChild? row27686Orientation.signs box27686_12_gram118_run0 0 0 1 7 (-175332830238654) true = box27686_12_gram118_right := by decide +kernel

private def box27686_12_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram118_left.bind (run row27686Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27686_12_gram119_run0 : Option (Grid 12) := box27686_12_gram119_run0Rows.map Grid.ofRows
private theorem box27686_12_gram119_run0_eq : (box27686_12_gram118_left.bind (run row27686Orientation.signs 1 0x3071)) = box27686_12_gram119_run0 := by decide +kernel

private theorem box27686_12_gram119_run : box27686_12_gram118_left.bind (run row27686Orientation.signs 1 0x3071) = box27686_12_gram119_run0 :=
  box27686_12_gram119_run0_eq

def box27686_12_gram119 : Tree 12 := .close 1 0x3071
private theorem box27686_12_gram119_checked : box27686_12_gram119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram118_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram119_run (by decide +kernel)

private def box27686_12_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram118_right.bind (run row27686Orientation.signs 15 0x73a88793a3419870974080a787a380a387939073a471a371437170319870))).map Grid.toRows)
private def box27686_12_gram120_run0 : Option (Grid 12) := box27686_12_gram120_run0Rows.map Grid.ofRows
private theorem box27686_12_gram120_run0_eq : (box27686_12_gram118_right.bind (run row27686Orientation.signs 15 0x73a88793a3419870974080a787a380a387939073a471a371437170319870)) = box27686_12_gram120_run0 := by decide +kernel

private theorem box27686_12_gram120_run : box27686_12_gram118_right.bind (run row27686Orientation.signs 15 0x73a88793a3419870974080a787a380a387939073a471a371437170319870) = box27686_12_gram120_run0 :=
  box27686_12_gram120_run0_eq

def box27686_12_gram120 : Tree 12 := .close 15 0x73a88793a3419870974080a787a380a387939073a471a371437170319870
private theorem box27686_12_gram120_checked : box27686_12_gram120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram118_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram120_run (by decide +kernel)

def box27686_12_gram118 : Tree 12 := .split 24 0x8793807398708793807398708793807398708793807398708793987080a3a051a04187a3507375a1a471a34140314370 1 7 (-175332830238654) box27686_12_gram119 box27686_12_gram120
private theorem box27686_12_gram118_checked : box27686_12_gram118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram117_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram118_run box27686_12_gram118_left_eq box27686_12_gram118_right_eq box27686_12_gram119_checked box27686_12_gram120_checked

private def box27686_12_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram117_right.bind (run row27686Orientation.signs 4 0xa051507375a14370))).map Grid.toRows)
private def box27686_12_gram121_run0 : Option (Grid 12) := box27686_12_gram121_run0Rows.map Grid.ofRows
private theorem box27686_12_gram121_run0_eq : (box27686_12_gram117_right.bind (run row27686Orientation.signs 4 0xa051507375a14370)) = box27686_12_gram121_run0 := by decide +kernel

private theorem box27686_12_gram121_run : box27686_12_gram117_right.bind (run row27686Orientation.signs 4 0xa051507375a14370) = box27686_12_gram121_run0 :=
  box27686_12_gram121_run0_eq

private def box27686_12_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram121_run0 0 0 1 7 (-175332830238654) false).map Grid.toRows)
private def box27686_12_gram121_left : Option (Grid 12) := box27686_12_gram121_leftRows.map Grid.ofRows
private theorem box27686_12_gram121_left_eq : splitChild? row27686Orientation.signs box27686_12_gram121_run0 0 0 1 7 (-175332830238654) false = box27686_12_gram121_left := by decide +kernel

private def box27686_12_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram121_run0 0 0 1 7 (-175332830238654) true).map Grid.toRows)
private def box27686_12_gram121_right : Option (Grid 12) := box27686_12_gram121_rightRows.map Grid.ofRows
private theorem box27686_12_gram121_right_eq : splitChild? row27686Orientation.signs box27686_12_gram121_run0 0 0 1 7 (-175332830238654) true = box27686_12_gram121_right := by decide +kernel

private def box27686_12_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram121_left.bind (run row27686Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27686_12_gram122_run0 : Option (Grid 12) := box27686_12_gram122_run0Rows.map Grid.ofRows
private theorem box27686_12_gram122_run0_eq : (box27686_12_gram121_left.bind (run row27686Orientation.signs 1 0x3071)) = box27686_12_gram122_run0 := by decide +kernel

private theorem box27686_12_gram122_run : box27686_12_gram121_left.bind (run row27686Orientation.signs 1 0x3071) = box27686_12_gram122_run0 :=
  box27686_12_gram122_run0_eq

def box27686_12_gram122 : Tree 12 := .close 1 0x3071
private theorem box27686_12_gram122_checked : box27686_12_gram122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram121_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram122_run (by decide +kernel)

private def box27686_12_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram121_right.bind (run row27686Orientation.signs 27 0x73a8a37073a88793703173a88793974073a88793703173a8879373a8879373a887939870974087a380a3a341a0414031a47143717031))).map Grid.toRows)
private def box27686_12_gram123_run0 : Option (Grid 12) := box27686_12_gram123_run0Rows.map Grid.ofRows
private theorem box27686_12_gram123_run0_eq : (box27686_12_gram121_right.bind (run row27686Orientation.signs 27 0x73a8a37073a88793703173a88793974073a88793703173a8879373a8879373a887939870974087a380a3a341a0414031a47143717031)) = box27686_12_gram123_run0 := by decide +kernel

private theorem box27686_12_gram123_run : box27686_12_gram121_right.bind (run row27686Orientation.signs 27 0x73a8a37073a88793703173a88793974073a88793703173a8879373a8879373a887939870974087a380a3a341a0414031a47143717031) = box27686_12_gram123_run0 :=
  box27686_12_gram123_run0_eq

def box27686_12_gram123 : Tree 12 := .close 27 0x73a8a37073a88793703173a88793974073a88793703173a8879373a8879373a887939870974087a380a3a341a0414031a47143717031
private theorem box27686_12_gram123_checked : box27686_12_gram123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram121_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram123_run (by decide +kernel)

def box27686_12_gram121 : Tree 12 := .split 4 0xa051507375a14370 1 7 (-175332830238654) box27686_12_gram122 box27686_12_gram123
private theorem box27686_12_gram121_checked : box27686_12_gram121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram117_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram121_run box27686_12_gram121_left_eq box27686_12_gram121_right_eq box27686_12_gram122_checked box27686_12_gram123_checked

def box27686_12_gram117 : Tree 12 := .split 8 0x97407130907370319740713070317130 1 10 (136392300865726) box27686_12_gram118 box27686_12_gram121
private theorem box27686_12_gram117_checked : box27686_12_gram117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram116_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram117_run box27686_12_gram117_left_eq box27686_12_gram117_right_eq box27686_12_gram118_checked box27686_12_gram121_checked

private def box27686_12_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram116_right.bind (run row27686Orientation.signs 32 0xa983a9709870a370974073a8a09787a380a38793a983a0739073703140319821a3217321a370437097407130213032109174a273927391734371a05170315031a3217321532197408230713021303210217390735073327170317130))).map Grid.toRows)
private def box27686_12_gram124_run0 : Option (Grid 12) := box27686_12_gram124_run0Rows.map Grid.ofRows
private theorem box27686_12_gram124_run0_eq : (box27686_12_gram116_right.bind (run row27686Orientation.signs 32 0xa983a9709870a370974073a8a09787a380a38793a983a0739073703140319821a3217321a370437097407130213032109174a273927391734371a05170315031a3217321532197408230713021303210217390735073327170317130)) = box27686_12_gram124_run0 := by decide +kernel

private def box27686_12_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram124_run0.bind (run row27686Orientation.signs 14 0xa983a9709870a370974073a8a09787a380a38793a983a07390737031))).map Grid.toRows)
private def box27686_12_gram124_run32 : Option (Grid 12) := box27686_12_gram124_run32Rows.map Grid.ofRows
private theorem box27686_12_gram124_run32_eq : (box27686_12_gram124_run0.bind (run row27686Orientation.signs 14 0xa983a9709870a370974073a8a09787a380a38793a983a07390737031)) = box27686_12_gram124_run32 := by decide +kernel

private theorem box27686_12_gram124_run : box27686_12_gram116_right.bind (run row27686Orientation.signs 46 0xa983a9709870a370974073a8a09787a380a38793a983a0739073703140319821a3217321a370437097407130213032109174a273927391734371a05170315031a3217321532197408230713021303210217390735073327170317130) = box27686_12_gram124_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xa983a9709870a370974073a8a09787a380a38793a983a0739073703140319821a3217321a370437097407130213032109174a273927391734371a05170315031a3217321532197408230713021303210217390735073327170317130 box27686_12_gram124_run0_eq (box27686_12_gram124_run32_eq)

def box27686_12_gram124 : Tree 12 := .close 46 0xa983a9709870a370974073a8a09787a380a38793a983a0739073703140319821a3217321a370437097407130213032109174a273927391734371a05170315031a3217321532197408230713021303210217390735073327170317130
private theorem box27686_12_gram124_checked : box27686_12_gram124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram116_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram124_run (by decide +kernel)

def box27686_12_gram116 : Tree 12 := .split 1 0xa974 3 7 (-9700476232996) box27686_12_gram117 box27686_12_gram124
private theorem box27686_12_gram116_checked : box27686_12_gram116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram115_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram116_run box27686_12_gram116_left_eq box27686_12_gram116_right_eq box27686_12_gram117_checked box27686_12_gram124_checked

private def box27686_12_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram115_right.bind (run row27686Orientation.signs 32 0xb783b39887939873703197407130703198709740713080a38793a041703140319870974071306320a475437587a380a39073507354717351a051602161a5507475a3a451a351))).map Grid.toRows)
private def box27686_12_gram125_run0 : Option (Grid 12) := box27686_12_gram125_run0Rows.map Grid.ofRows
private theorem box27686_12_gram125_run0_eq : (box27686_12_gram115_right.bind (run row27686Orientation.signs 32 0xb783b39887939873703197407130703198709740713080a38793a041703140319870974071306320a475437587a380a39073507354717351a051602161a5507475a3a451a351)) = box27686_12_gram125_run0 := by decide +kernel

private def box27686_12_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram125_run0.bind (run row27686Orientation.signs 3 0xb783b3988793))).map Grid.toRows)
private def box27686_12_gram125_run32 : Option (Grid 12) := box27686_12_gram125_run32Rows.map Grid.ofRows
private theorem box27686_12_gram125_run32_eq : (box27686_12_gram125_run0.bind (run row27686Orientation.signs 3 0xb783b3988793)) = box27686_12_gram125_run32 := by decide +kernel

private theorem box27686_12_gram125_run : box27686_12_gram115_right.bind (run row27686Orientation.signs 35 0xb783b39887939873703197407130703198709740713080a38793a041703140319870974071306320a475437587a380a39073507354717351a051602161a5507475a3a451a351) = box27686_12_gram125_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xb783b39887939873703197407130703198709740713080a38793a041703140319870974071306320a475437587a380a39073507354717351a051602161a5507475a3a451a351 box27686_12_gram125_run0_eq (box27686_12_gram125_run32_eq)

private def box27686_12_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram125_run32 0 0 1 10 (182923577977626) false).map Grid.toRows)
private def box27686_12_gram125_left : Option (Grid 12) := box27686_12_gram125_leftRows.map Grid.ofRows
private theorem box27686_12_gram125_left_eq : splitChild? row27686Orientation.signs box27686_12_gram125_run32 0 0 1 10 (182923577977626) false = box27686_12_gram125_left := by decide +kernel

private def box27686_12_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram125_run32 0 0 1 10 (182923577977626) true).map Grid.toRows)
private def box27686_12_gram125_right : Option (Grid 12) := box27686_12_gram125_rightRows.map Grid.ofRows
private theorem box27686_12_gram125_right_eq : splitChild? row27686Orientation.signs box27686_12_gram125_run32 0 0 1 10 (182923577977626) true = box27686_12_gram125_right := by decide +kernel

private def box27686_12_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram125_left.bind (run row27686Orientation.signs 32 0x97b5b79575a3b783b5739573b7537351a34197a0a490b3a9a9b8b7a895b6ba8598739673b57385739073974085b9b7a895b6ba8587a375a38793b7837351a341a04170314031a970a470713085b9b598b39885a795b64375879398739673b573957385739740b7a8b39887a375a38793b78398739073ba81a3417031a47097407130b3988793b19398737031403197407130b39891a5437587a3987395737653735170314031a9709740632095b6437587a375a39673b573907376537351a341403163216021a470b7a861a5437587a375a3a983a451a051a341))).map Grid.toRows)
private def box27686_12_gram126_run0 : Option (Grid 12) := box27686_12_gram126_run0Rows.map Grid.ofRows
private theorem box27686_12_gram126_run0_eq : (box27686_12_gram125_left.bind (run row27686Orientation.signs 32 0x97b5b79575a3b783b5739573b7537351a34197a0a490b3a9a9b8b7a895b6ba8598739673b57385739073974085b9b7a895b6ba8587a375a38793b7837351a341a04170314031a970a470713085b9b598b39885a795b64375879398739673b573957385739740b7a8b39887a375a38793b78398739073ba81a3417031a47097407130b3988793b19398737031403197407130b39891a5437587a3987395737653735170314031a9709740632095b6437587a375a39673b573907376537351a341403163216021a470b7a861a5437587a375a3a983a451a051a341)) = box27686_12_gram126_run0 := by decide +kernel

private def box27686_12_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram126_run0.bind (run row27686Orientation.signs 32 0x97b5b79575a3b783b5739573b7537351a34197a0a490b3a9a9b8b7a895b6ba8598739673b57385739073974085b9b7a895b6ba8587a375a38793b7837351a341a04170314031a970a470713085b9b598b39885a795b64375879398739673b573957385739740b7a8b39887a375a38793b78398739073ba81a3417031a47097407130b3988793b19398737031403197407130b39891a5437587a3))).map Grid.toRows)
private def box27686_12_gram126_run32 : Option (Grid 12) := box27686_12_gram126_run32Rows.map Grid.ofRows
private theorem box27686_12_gram126_run32_eq : (box27686_12_gram126_run0.bind (run row27686Orientation.signs 32 0x97b5b79575a3b783b5739573b7537351a34197a0a490b3a9a9b8b7a895b6ba8598739673b57385739073974085b9b7a895b6ba8587a375a38793b7837351a341a04170314031a970a470713085b9b598b39885a795b64375879398739673b573957385739740b7a8b39887a375a38793b78398739073ba81a3417031a47097407130b3988793b19398737031403197407130b39891a5437587a3)) = box27686_12_gram126_run32 := by decide +kernel

private def box27686_12_gram126_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram126_run32.bind (run row27686Orientation.signs 32 0x97b5b79575a3b783b5739573b7537351a34197a0a490b3a9a9b8b7a895b6ba8598739673b57385739073974085b9b7a895b6ba8587a375a38793b7837351a341a04170314031a970a470713085b9b598b39885a795b643758793))).map Grid.toRows)
private def box27686_12_gram126_run64 : Option (Grid 12) := box27686_12_gram126_run64Rows.map Grid.ofRows
private theorem box27686_12_gram126_run64_eq : (box27686_12_gram126_run32.bind (run row27686Orientation.signs 32 0x97b5b79575a3b783b5739573b7537351a34197a0a490b3a9a9b8b7a895b6ba8598739673b57385739073974085b9b7a895b6ba8587a375a38793b7837351a341a04170314031a970a470713085b9b598b39885a795b643758793)) = box27686_12_gram126_run64 := by decide +kernel

private def box27686_12_gram126_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram126_run64.bind (run row27686Orientation.signs 13 0x97b5b79575a3b783b5739573b7537351a34197a0a490b3a9a9b8))).map Grid.toRows)
private def box27686_12_gram126_run96 : Option (Grid 12) := box27686_12_gram126_run96Rows.map Grid.ofRows
private theorem box27686_12_gram126_run96_eq : (box27686_12_gram126_run64.bind (run row27686Orientation.signs 13 0x97b5b79575a3b783b5739573b7537351a34197a0a490b3a9a9b8)) = box27686_12_gram126_run96 := by decide +kernel

private theorem box27686_12_gram126_run : box27686_12_gram125_left.bind (run row27686Orientation.signs 109 0x97b5b79575a3b783b5739573b7537351a34197a0a490b3a9a9b8b7a895b6ba8598739673b57385739073974085b9b7a895b6ba8587a375a38793b7837351a341a04170314031a970a470713085b9b598b39885a795b64375879398739673b573957385739740b7a8b39887a375a38793b78398739073ba81a3417031a47097407130b3988793b19398737031403197407130b39891a5437587a3987395737653735170314031a9709740632095b6437587a375a39673b573907376537351a341403163216021a470b7a861a5437587a375a3a983a451a051a341) = box27686_12_gram126_run96 :=
  run_from_eq row27686Orientation.signs 32 77 0x97b5b79575a3b783b5739573b7537351a34197a0a490b3a9a9b8b7a895b6ba8598739673b57385739073974085b9b7a895b6ba8587a375a38793b7837351a341a04170314031a970a470713085b9b598b39885a795b64375879398739673b573957385739740b7a8b39887a375a38793b78398739073ba81a3417031a47097407130b3988793b19398737031403197407130b39891a5437587a3987395737653735170314031a9709740632095b6437587a375a39673b573907376537351a341403163216021a470b7a861a5437587a375a3a983a451a051a341 box27686_12_gram126_run0_eq (run_from_eq row27686Orientation.signs 32 45 0x97b5b79575a3b783b5739573b7537351a34197a0a490b3a9a9b8b7a895b6ba8598739673b57385739073974085b9b7a895b6ba8587a375a38793b7837351a341a04170314031a970a470713085b9b598b39885a795b64375879398739673b573957385739740b7a8b39887a375a38793b78398739073ba81a3417031a47097407130b3988793b19398737031403197407130b39891a5437587a3 box27686_12_gram126_run32_eq (run_from_eq row27686Orientation.signs 32 13 0x97b5b79575a3b783b5739573b7537351a34197a0a490b3a9a9b8b7a895b6ba8598739673b57385739073974085b9b7a895b6ba8587a375a38793b7837351a341a04170314031a970a470713085b9b598b39885a795b643758793 box27686_12_gram126_run64_eq (box27686_12_gram126_run96_eq)))

def box27686_12_gram126 : Tree 12 := .close 109 0x97b5b79575a3b783b5739573b7537351a34197a0a490b3a9a9b8b7a895b6ba8598739673b57385739073974085b9b7a895b6ba8587a375a38793b7837351a341a04170314031a970a470713085b9b598b39885a795b64375879398739673b573957385739740b7a8b39887a375a38793b78398739073ba81a3417031a47097407130b3988793b19398737031403197407130b39891a5437587a3987395737653735170314031a9709740632095b6437587a375a39673b573907376537351a341403163216021a470b7a861a5437587a375a3a983a451a051a341
private theorem box27686_12_gram126_checked : box27686_12_gram126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram125_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram126_run (by decide +kernel)

private def box27686_12_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram125_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_12_gram127_run0 : Option (Grid 12) := box27686_12_gram127_run0Rows.map Grid.ofRows
private theorem box27686_12_gram127_run0_eq : (box27686_12_gram125_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_12_gram127_run0 := by decide +kernel

private theorem box27686_12_gram127_run : box27686_12_gram125_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_12_gram127_run0 :=
  box27686_12_gram127_run0_eq

def box27686_12_gram127 : Tree 12 := .close 1 0xa031
private theorem box27686_12_gram127_checked : box27686_12_gram127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram125_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram127_run (by decide +kernel)

def box27686_12_gram125 : Tree 12 := .split 35 0xb783b39887939873703197407130703198709740713080a38793a041703140319870974071306320a475437587a380a39073507354717351a051602161a5507475a3a451a351 1 10 (182923577977626) box27686_12_gram126 box27686_12_gram127
private theorem box27686_12_gram125_checked : box27686_12_gram125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram115_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram125_run box27686_12_gram125_left_eq box27686_12_gram125_right_eq box27686_12_gram126_checked box27686_12_gram127_checked

def box27686_12_gram115 : Tree 12 := .split 16 0x3210213032109740923021303210213032109574217354713271974170417531 1 10 (159657939421676) box27686_12_gram116 box27686_12_gram125
theorem box27686_12_gram115_checked : box27686_12_gram115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram114_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram115_run box27686_12_gram115_left_eq box27686_12_gram115_right_eq box27686_12_gram116_checked box27686_12_gram125_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
