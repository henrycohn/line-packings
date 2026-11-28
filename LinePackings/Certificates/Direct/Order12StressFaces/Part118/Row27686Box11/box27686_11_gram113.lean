module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram112_left.bind (run row27686Orientation.signs 7 0x7130321043702173a47175317031))).map Grid.toRows)
private def box27686_11_gram113_run0 : Option (Grid 12) := box27686_11_gram113_run0Rows.map Grid.ofRows
private theorem box27686_11_gram113_run0_eq : (box27686_11_gram112_left.bind (run row27686Orientation.signs 7 0x7130321043702173a47175317031)) = box27686_11_gram113_run0 := by decide +kernel

private theorem box27686_11_gram113_run : box27686_11_gram112_left.bind (run row27686Orientation.signs 7 0x7130321043702173a47175317031) = box27686_11_gram113_run0 :=
  box27686_11_gram113_run0_eq

private def box27686_11_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram113_run0 0 0 1 10 (159384271114961) false).map Grid.toRows)
private def box27686_11_gram113_left : Option (Grid 12) := box27686_11_gram113_leftRows.map Grid.ofRows
private theorem box27686_11_gram113_left_eq : splitChild? row27686Orientation.signs box27686_11_gram113_run0 0 0 1 10 (159384271114961) false = box27686_11_gram113_left := by decide +kernel

private def box27686_11_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram113_run0 0 0 1 10 (159384271114961) true).map Grid.toRows)
private def box27686_11_gram113_right : Option (Grid 12) := box27686_11_gram113_rightRows.map Grid.ofRows
private theorem box27686_11_gram113_right_eq : splitChild? row27686Orientation.signs box27686_11_gram113_run0 0 0 1 10 (159384271114961) true = box27686_11_gram113_right := by decide +kernel

private def box27686_11_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram113_left.bind (run row27686Orientation.signs 3 0xa974a471a341))).map Grid.toRows)
private def box27686_11_gram114_run0 : Option (Grid 12) := box27686_11_gram114_run0Rows.map Grid.ofRows
private theorem box27686_11_gram114_run0_eq : (box27686_11_gram113_left.bind (run row27686Orientation.signs 3 0xa974a471a341)) = box27686_11_gram114_run0 := by decide +kernel

private theorem box27686_11_gram114_run : box27686_11_gram113_left.bind (run row27686Orientation.signs 3 0xa974a471a341) = box27686_11_gram114_run0 :=
  box27686_11_gram114_run0_eq

private def box27686_11_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram114_run0 0 0 3 7 (-10136038120407) false).map Grid.toRows)
private def box27686_11_gram114_left : Option (Grid 12) := box27686_11_gram114_leftRows.map Grid.ofRows
private theorem box27686_11_gram114_left_eq : splitChild? row27686Orientation.signs box27686_11_gram114_run0 0 0 3 7 (-10136038120407) false = box27686_11_gram114_left := by decide +kernel

private def box27686_11_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram114_run0 0 0 3 7 (-10136038120407) true).map Grid.toRows)
private def box27686_11_gram114_right : Option (Grid 12) := box27686_11_gram114_rightRows.map Grid.ofRows
private theorem box27686_11_gram114_right_eq : splitChild? row27686Orientation.signs box27686_11_gram114_run0 0 0 3 7 (-10136038120407) true = box27686_11_gram114_right := by decide +kernel

private def box27686_11_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram114_left.bind (run row27686Orientation.signs 7 0x9740713090737031974071307031))).map Grid.toRows)
private def box27686_11_gram115_run0 : Option (Grid 12) := box27686_11_gram115_run0Rows.map Grid.ofRows
private theorem box27686_11_gram115_run0_eq : (box27686_11_gram114_left.bind (run row27686Orientation.signs 7 0x9740713090737031974071307031)) = box27686_11_gram115_run0 := by decide +kernel

private theorem box27686_11_gram115_run : box27686_11_gram114_left.bind (run row27686Orientation.signs 7 0x9740713090737031974071307031) = box27686_11_gram115_run0 :=
  box27686_11_gram115_run0_eq

private def box27686_11_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram115_run0 0 0 1 10 (136074157382387) false).map Grid.toRows)
private def box27686_11_gram115_left : Option (Grid 12) := box27686_11_gram115_leftRows.map Grid.ofRows
private theorem box27686_11_gram115_left_eq : splitChild? row27686Orientation.signs box27686_11_gram115_run0 0 0 1 10 (136074157382387) false = box27686_11_gram115_left := by decide +kernel

private def box27686_11_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram115_run0 0 0 1 10 (136074157382387) true).map Grid.toRows)
private def box27686_11_gram115_right : Option (Grid 12) := box27686_11_gram115_rightRows.map Grid.ofRows
private theorem box27686_11_gram115_right_eq : splitChild? row27686Orientation.signs box27686_11_gram115_run0 0 0 1 10 (136074157382387) true = box27686_11_gram115_right := by decide +kernel

private def box27686_11_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram115_left.bind (run row27686Orientation.signs 13 0x8793807398708793987080a3a051a041504187a354a1a471a341))).map Grid.toRows)
private def box27686_11_gram116_run0 : Option (Grid 12) := box27686_11_gram116_run0Rows.map Grid.ofRows
private theorem box27686_11_gram116_run0_eq : (box27686_11_gram115_left.bind (run row27686Orientation.signs 13 0x8793807398708793987080a3a051a041504187a354a1a471a341)) = box27686_11_gram116_run0 := by decide +kernel

private theorem box27686_11_gram116_run : box27686_11_gram115_left.bind (run row27686Orientation.signs 13 0x8793807398708793987080a3a051a041504187a354a1a471a341) = box27686_11_gram116_run0 :=
  box27686_11_gram116_run0_eq

private def box27686_11_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram116_run0 0 0 1 7 (-175769388912357) false).map Grid.toRows)
private def box27686_11_gram116_left : Option (Grid 12) := box27686_11_gram116_leftRows.map Grid.ofRows
private theorem box27686_11_gram116_left_eq : splitChild? row27686Orientation.signs box27686_11_gram116_run0 0 0 1 7 (-175769388912357) false = box27686_11_gram116_left := by decide +kernel

private def box27686_11_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram116_run0 0 0 1 7 (-175769388912357) true).map Grid.toRows)
private def box27686_11_gram116_right : Option (Grid 12) := box27686_11_gram116_rightRows.map Grid.ofRows
private theorem box27686_11_gram116_right_eq : splitChild? row27686Orientation.signs box27686_11_gram116_run0 0 0 1 7 (-175769388912357) true = box27686_11_gram116_right := by decide +kernel

private def box27686_11_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram116_left.bind (run row27686Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27686_11_gram117_run0 : Option (Grid 12) := box27686_11_gram117_run0Rows.map Grid.ofRows
private theorem box27686_11_gram117_run0_eq : (box27686_11_gram116_left.bind (run row27686Orientation.signs 1 0x3071)) = box27686_11_gram117_run0 := by decide +kernel

private theorem box27686_11_gram117_run : box27686_11_gram116_left.bind (run row27686Orientation.signs 1 0x3071) = box27686_11_gram117_run0 :=
  box27686_11_gram117_run0_eq

def box27686_11_gram117 : Tree 12 := .close 1 0x3071
private theorem box27686_11_gram117_checked : box27686_11_gram117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram116_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram117_run (by decide +kernel)

private def box27686_11_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram116_right.bind (run row27686Orientation.signs 25 0xa0838091a341a490914040a9a097a98391739073a3414031a9709870974087a380a3879390738073a471a371437170319870))).map Grid.toRows)
private def box27686_11_gram118_run0 : Option (Grid 12) := box27686_11_gram118_run0Rows.map Grid.ofRows
private theorem box27686_11_gram118_run0_eq : (box27686_11_gram116_right.bind (run row27686Orientation.signs 25 0xa0838091a341a490914040a9a097a98391739073a3414031a9709870974087a380a3879390738073a471a371437170319870)) = box27686_11_gram118_run0 := by decide +kernel

private theorem box27686_11_gram118_run : box27686_11_gram116_right.bind (run row27686Orientation.signs 25 0xa0838091a341a490914040a9a097a98391739073a3414031a9709870974087a380a3879390738073a471a371437170319870) = box27686_11_gram118_run0 :=
  box27686_11_gram118_run0_eq

def box27686_11_gram118 : Tree 12 := .close 25 0xa0838091a341a490914040a9a097a98391739073a3414031a9709870974087a380a3879390738073a471a371437170319870
private theorem box27686_11_gram118_checked : box27686_11_gram118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram116_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram118_run (by decide +kernel)

def box27686_11_gram116 : Tree 12 := .split 13 0x8793807398708793987080a3a051a041504187a354a1a471a341 1 7 (-175769388912357) box27686_11_gram117 box27686_11_gram118
private theorem box27686_11_gram116_checked : box27686_11_gram116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram115_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram116_run box27686_11_gram116_left_eq box27686_11_gram116_right_eq box27686_11_gram117_checked box27686_11_gram118_checked

private def box27686_11_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram115_right.bind (run row27686Orientation.signs 8 0x87a380a3a051a341a041507375a1a471))).map Grid.toRows)
private def box27686_11_gram119_run0 : Option (Grid 12) := box27686_11_gram119_run0Rows.map Grid.ofRows
private theorem box27686_11_gram119_run0_eq : (box27686_11_gram115_right.bind (run row27686Orientation.signs 8 0x87a380a3a051a341a041507375a1a471)) = box27686_11_gram119_run0 := by decide +kernel

private theorem box27686_11_gram119_run : box27686_11_gram115_right.bind (run row27686Orientation.signs 8 0x87a380a3a051a341a041507375a1a471) = box27686_11_gram119_run0 :=
  box27686_11_gram119_run0_eq

private def box27686_11_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram119_run0 0 0 1 7 (-175769388912357) false).map Grid.toRows)
private def box27686_11_gram119_left : Option (Grid 12) := box27686_11_gram119_leftRows.map Grid.ofRows
private theorem box27686_11_gram119_left_eq : splitChild? row27686Orientation.signs box27686_11_gram119_run0 0 0 1 7 (-175769388912357) false = box27686_11_gram119_left := by decide +kernel

private def box27686_11_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram119_run0 0 0 1 7 (-175769388912357) true).map Grid.toRows)
private def box27686_11_gram119_right : Option (Grid 12) := box27686_11_gram119_rightRows.map Grid.ofRows
private theorem box27686_11_gram119_right_eq : splitChild? row27686Orientation.signs box27686_11_gram119_run0 0 0 1 7 (-175769388912357) true = box27686_11_gram119_right := by decide +kernel

private def box27686_11_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram119_left.bind (run row27686Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27686_11_gram120_run0 : Option (Grid 12) := box27686_11_gram120_run0Rows.map Grid.ofRows
private theorem box27686_11_gram120_run0_eq : (box27686_11_gram119_left.bind (run row27686Orientation.signs 1 0x3071)) = box27686_11_gram120_run0 := by decide +kernel

private theorem box27686_11_gram120_run : box27686_11_gram119_left.bind (run row27686Orientation.signs 1 0x3071) = box27686_11_gram120_run0 :=
  box27686_11_gram120_run0_eq

def box27686_11_gram120 : Tree 12 := .close 1 0x3071
private theorem box27686_11_gram120_checked : box27686_11_gram120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram119_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram120_run (by decide +kernel)

private def box27686_11_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram119_right.bind (run row27686Orientation.signs 19 0x73a8a37073a887937031974073a88793703173a88793974073a8879340319870974043717031))).map Grid.toRows)
private def box27686_11_gram121_run0 : Option (Grid 12) := box27686_11_gram121_run0Rows.map Grid.ofRows
private theorem box27686_11_gram121_run0_eq : (box27686_11_gram119_right.bind (run row27686Orientation.signs 19 0x73a8a37073a887937031974073a88793703173a88793974073a8879340319870974043717031)) = box27686_11_gram121_run0 := by decide +kernel

private theorem box27686_11_gram121_run : box27686_11_gram119_right.bind (run row27686Orientation.signs 19 0x73a8a37073a887937031974073a88793703173a88793974073a8879340319870974043717031) = box27686_11_gram121_run0 :=
  box27686_11_gram121_run0_eq

def box27686_11_gram121 : Tree 12 := .close 19 0x73a8a37073a887937031974073a88793703173a88793974073a8879340319870974043717031
private theorem box27686_11_gram121_checked : box27686_11_gram121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram119_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram121_run (by decide +kernel)

def box27686_11_gram119 : Tree 12 := .split 8 0x87a380a3a051a341a041507375a1a471 1 7 (-175769388912357) box27686_11_gram120 box27686_11_gram121
private theorem box27686_11_gram119_checked : box27686_11_gram119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram115_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram119_run box27686_11_gram119_left_eq box27686_11_gram119_right_eq box27686_11_gram120_checked box27686_11_gram121_checked

def box27686_11_gram115 : Tree 12 := .split 7 0x9740713090737031974071307031 1 10 (136074157382387) box27686_11_gram116 box27686_11_gram119
private theorem box27686_11_gram115_checked : box27686_11_gram115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram114_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram115_run box27686_11_gram115_left_eq box27686_11_gram115_right_eq box27686_11_gram116_checked box27686_11_gram119_checked

private def box27686_11_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram114_right.bind (run row27686Orientation.signs 32 0x53a7a397a98375a1a3217321a9709870a370974071302130321087a380a38093a273a0739073a2515231703140317321a370437097407130213032104371a05170317130213032102173507375a13271753170317130))).map Grid.toRows)
private def box27686_11_gram122_run0 : Option (Grid 12) := box27686_11_gram122_run0Rows.map Grid.ofRows
private theorem box27686_11_gram122_run0_eq : (box27686_11_gram114_right.bind (run row27686Orientation.signs 32 0x53a7a397a98375a1a3217321a9709870a370974071302130321087a380a38093a273a0739073a2515231703140317321a370437097407130213032104371a05170317130213032102173507375a13271753170317130)) = box27686_11_gram122_run0 := by decide +kernel

private def box27686_11_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram122_run0.bind (run row27686Orientation.signs 11 0x53a7a397a98375a1a3217321a9709870a37097407130))).map Grid.toRows)
private def box27686_11_gram122_run32 : Option (Grid 12) := box27686_11_gram122_run32Rows.map Grid.ofRows
private theorem box27686_11_gram122_run32_eq : (box27686_11_gram122_run0.bind (run row27686Orientation.signs 11 0x53a7a397a98375a1a3217321a9709870a37097407130)) = box27686_11_gram122_run32 := by decide +kernel

private theorem box27686_11_gram122_run : box27686_11_gram114_right.bind (run row27686Orientation.signs 43 0x53a7a397a98375a1a3217321a9709870a370974071302130321087a380a38093a273a0739073a2515231703140317321a370437097407130213032104371a05170317130213032102173507375a13271753170317130) = box27686_11_gram122_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x53a7a397a98375a1a3217321a9709870a370974071302130321087a380a38093a273a0739073a2515231703140317321a370437097407130213032104371a05170317130213032102173507375a13271753170317130 box27686_11_gram122_run0_eq (box27686_11_gram122_run32_eq)

def box27686_11_gram122 : Tree 12 := .close 43 0x53a7a397a98375a1a3217321a9709870a370974071302130321087a380a38093a273a0739073a2515231703140317321a370437097407130213032104371a05170317130213032102173507375a13271753170317130
private theorem box27686_11_gram122_checked : box27686_11_gram122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram114_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram122_run (by decide +kernel)

def box27686_11_gram114 : Tree 12 := .split 3 0xa974a471a341 3 7 (-10136038120407) box27686_11_gram115 box27686_11_gram122
private theorem box27686_11_gram114_checked : box27686_11_gram114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram113_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram114_run box27686_11_gram114_left_eq box27686_11_gram114_right_eq box27686_11_gram115_checked box27686_11_gram122_checked

private def box27686_11_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram113_right.bind (run row27686Orientation.signs 20 0x9870974080a387939073a0417031403198709740a475437587a380a3a07350735471735175a3a351))).map Grid.toRows)
private def box27686_11_gram123_run0 : Option (Grid 12) := box27686_11_gram123_run0Rows.map Grid.ofRows
private theorem box27686_11_gram123_run0_eq : (box27686_11_gram113_right.bind (run row27686Orientation.signs 20 0x9870974080a387939073a0417031403198709740a475437587a380a3a07350735471735175a3a351)) = box27686_11_gram123_run0 := by decide +kernel

private theorem box27686_11_gram123_run : box27686_11_gram113_right.bind (run row27686Orientation.signs 20 0x9870974080a387939073a0417031403198709740a475437587a380a3a07350735471735175a3a351) = box27686_11_gram123_run0 :=
  box27686_11_gram123_run0_eq

private def box27686_11_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram123_run0 0 0 1 10 (182694384847535) false).map Grid.toRows)
private def box27686_11_gram123_left : Option (Grid 12) := box27686_11_gram123_leftRows.map Grid.ofRows
private theorem box27686_11_gram123_left_eq : splitChild? row27686Orientation.signs box27686_11_gram123_run0 0 0 1 10 (182694384847535) false = box27686_11_gram123_left := by decide +kernel

private def box27686_11_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram123_run0 0 0 1 10 (182694384847535) true).map Grid.toRows)
private def box27686_11_gram123_right : Option (Grid 12) := box27686_11_gram123_rightRows.map Grid.ofRows
private theorem box27686_11_gram123_right_eq : splitChild? row27686Orientation.signs box27686_11_gram123_run0 0 0 1 10 (182694384847535) true = box27686_11_gram123_right := by decide +kernel

private def box27686_11_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram123_left.bind (run row27686Orientation.signs 32 0xb39887a375a3879398737351a3417031a4709740713087a375a37351a34170314031a4707130437575a3a3417031a470713070317130735175a3a341a470a451a051))).map Grid.toRows)
private def box27686_11_gram124_run0 : Option (Grid 12) := box27686_11_gram124_run0Rows.map Grid.ofRows
private theorem box27686_11_gram124_run0_eq : (box27686_11_gram123_left.bind (run row27686Orientation.signs 32 0xb39887a375a3879398737351a3417031a4709740713087a375a37351a34170314031a4707130437575a3a3417031a470713070317130735175a3a341a470a451a051)) = box27686_11_gram124_run0 := by decide +kernel

private def box27686_11_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram124_run0.bind (run row27686Orientation.signs 1 0xb398))).map Grid.toRows)
private def box27686_11_gram124_run32 : Option (Grid 12) := box27686_11_gram124_run32Rows.map Grid.ofRows
private theorem box27686_11_gram124_run32_eq : (box27686_11_gram124_run0.bind (run row27686Orientation.signs 1 0xb398)) = box27686_11_gram124_run32 := by decide +kernel

private theorem box27686_11_gram124_run : box27686_11_gram123_left.bind (run row27686Orientation.signs 33 0xb39887a375a3879398737351a3417031a4709740713087a375a37351a34170314031a4707130437575a3a3417031a470713070317130735175a3a341a470a451a051) = box27686_11_gram124_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb39887a375a3879398737351a3417031a4709740713087a375a37351a34170314031a4707130437575a3a3417031a470713070317130735175a3a341a470a451a051 box27686_11_gram124_run0_eq (box27686_11_gram124_run32_eq)

private def box27686_11_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram124_run32 0 0 1 7 (-176603086973437) false).map Grid.toRows)
private def box27686_11_gram124_left : Option (Grid 12) := box27686_11_gram124_leftRows.map Grid.ofRows
private theorem box27686_11_gram124_left_eq : splitChild? row27686Orientation.signs box27686_11_gram124_run32 0 0 1 7 (-176603086973437) false = box27686_11_gram124_left := by decide +kernel

private def box27686_11_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram124_run32 0 0 1 7 (-176603086973437) true).map Grid.toRows)
private def box27686_11_gram124_right : Option (Grid 12) := box27686_11_gram124_rightRows.map Grid.ofRows
private theorem box27686_11_gram124_right_eq : splitChild? row27686Orientation.signs box27686_11_gram124_run32 0 0 1 7 (-176603086973437) true = box27686_11_gram124_right := by decide +kernel

private def box27686_11_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram124_left.bind (run row27686Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27686_11_gram125_run0 : Option (Grid 12) := box27686_11_gram125_run0Rows.map Grid.ofRows
private theorem box27686_11_gram125_run0_eq : (box27686_11_gram124_left.bind (run row27686Orientation.signs 1 0x3071)) = box27686_11_gram125_run0 := by decide +kernel

private theorem box27686_11_gram125_run : box27686_11_gram124_left.bind (run row27686Orientation.signs 1 0x3071) = box27686_11_gram125_run0 :=
  box27686_11_gram125_run0_eq

def box27686_11_gram125 : Tree 12 := .close 1 0x3071
private theorem box27686_11_gram125_checked : box27686_11_gram125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram124_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram125_run (by decide +kernel)

private def box27686_11_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram124_right.bind (run row27686Orientation.signs 32 0x8573753185b995b873a8b59885a7a37587a387939873b5739573857353717351974095b8b39885a787a375a387939873b5738573a35140319740b7a8b398437587a38793b78398735371735170319740))).map Grid.toRows)
private def box27686_11_gram126_run0 : Option (Grid 12) := box27686_11_gram126_run0Rows.map Grid.ofRows
private theorem box27686_11_gram126_run0_eq : (box27686_11_gram124_right.bind (run row27686Orientation.signs 32 0x8573753185b995b873a8b59885a7a37587a387939873b5739573857353717351974095b8b39885a787a375a387939873b5738573a35140319740b7a8b398437587a38793b78398735371735170319740)) = box27686_11_gram126_run0 := by decide +kernel

private def box27686_11_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram126_run0.bind (run row27686Orientation.signs 8 0x8573753185b995b873a8b59885a7a375))).map Grid.toRows)
private def box27686_11_gram126_run32 : Option (Grid 12) := box27686_11_gram126_run32Rows.map Grid.ofRows
private theorem box27686_11_gram126_run32_eq : (box27686_11_gram126_run0.bind (run row27686Orientation.signs 8 0x8573753185b995b873a8b59885a7a375)) = box27686_11_gram126_run32 := by decide +kernel

private theorem box27686_11_gram126_run : box27686_11_gram124_right.bind (run row27686Orientation.signs 40 0x8573753185b995b873a8b59885a7a37587a387939873b5739573857353717351974095b8b39885a787a375a387939873b5738573a35140319740b7a8b398437587a38793b78398735371735170319740) = box27686_11_gram126_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x8573753185b995b873a8b59885a7a37587a387939873b5739573857353717351974095b8b39885a787a375a387939873b5738573a35140319740b7a8b398437587a38793b78398735371735170319740 box27686_11_gram126_run0_eq (box27686_11_gram126_run32_eq)

def box27686_11_gram126 : Tree 12 := .close 40 0x8573753185b995b873a8b59885a7a37587a387939873b5739573857353717351974095b8b39885a787a375a387939873b5738573a35140319740b7a8b398437587a38793b78398735371735170319740
private theorem box27686_11_gram126_checked : box27686_11_gram126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram124_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram126_run (by decide +kernel)

def box27686_11_gram124 : Tree 12 := .split 33 0xb39887a375a3879398737351a3417031a4709740713087a375a37351a34170314031a4707130437575a3a3417031a470713070317130735175a3a341a470a451a051 1 7 (-176603086973437) box27686_11_gram125 box27686_11_gram126
private theorem box27686_11_gram124_checked : box27686_11_gram124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram123_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram124_run box27686_11_gram124_left_eq box27686_11_gram124_right_eq box27686_11_gram125_checked box27686_11_gram126_checked

private def box27686_11_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram123_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_11_gram127_run0 : Option (Grid 12) := box27686_11_gram127_run0Rows.map Grid.ofRows
private theorem box27686_11_gram127_run0_eq : (box27686_11_gram123_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_11_gram127_run0 := by decide +kernel

private theorem box27686_11_gram127_run : box27686_11_gram123_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_11_gram127_run0 :=
  box27686_11_gram127_run0_eq

def box27686_11_gram127 : Tree 12 := .close 1 0xa031
private theorem box27686_11_gram127_checked : box27686_11_gram127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram123_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram127_run (by decide +kernel)

def box27686_11_gram123 : Tree 12 := .split 20 0x9870974080a387939073a0417031403198709740a475437587a380a3a07350735471735175a3a351 1 10 (182694384847535) box27686_11_gram124 box27686_11_gram127
private theorem box27686_11_gram123_checked : box27686_11_gram123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram113_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram123_run box27686_11_gram123_left_eq box27686_11_gram123_right_eq box27686_11_gram124_checked box27686_11_gram127_checked

def box27686_11_gram113 : Tree 12 := .split 7 0x7130321043702173a47175317031 1 10 (159384271114961) box27686_11_gram114 box27686_11_gram123
theorem box27686_11_gram113_checked : box27686_11_gram113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram112_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram113_run box27686_11_gram113_left_eq box27686_11_gram113_right_eq box27686_11_gram114_checked box27686_11_gram123_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
