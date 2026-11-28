module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_5_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram112_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_5_gram113_run0 : Option (Grid 12) := box27686_5_gram113_run0Rows.map Grid.ofRows
private theorem box27686_5_gram113_run0_eq : (box27686_5_gram112_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_5_gram113_run0 := by decide +kernel

private theorem box27686_5_gram113_run : box27686_5_gram112_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_5_gram113_run0 :=
  box27686_5_gram113_run0_eq

private def box27686_5_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram113_run0 0 0 3 7 (-12724333488769) false).map Grid.toRows)
private def box27686_5_gram113_left : Option (Grid 12) := box27686_5_gram113_leftRows.map Grid.ofRows
private theorem box27686_5_gram113_left_eq : splitChild? row27686Orientation.signs box27686_5_gram113_run0 0 0 3 7 (-12724333488769) false = box27686_5_gram113_left := by decide +kernel

private def box27686_5_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram113_run0 0 0 3 7 (-12724333488769) true).map Grid.toRows)
private def box27686_5_gram113_right : Option (Grid 12) := box27686_5_gram113_rightRows.map Grid.ofRows
private theorem box27686_5_gram113_right_eq : splitChild? row27686Orientation.signs box27686_5_gram113_run0 0 0 3 7 (-12724333488769) true = box27686_5_gram113_right := by decide +kernel

private def box27686_5_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram113_left.bind (run row27686Orientation.signs 5 0xa94195414371437575a3))).map Grid.toRows)
private def box27686_5_gram114_run0 : Option (Grid 12) := box27686_5_gram114_run0Rows.map Grid.ofRows
private theorem box27686_5_gram114_run0_eq : (box27686_5_gram113_left.bind (run row27686Orientation.signs 5 0xa94195414371437575a3)) = box27686_5_gram114_run0 := by decide +kernel

private theorem box27686_5_gram114_run : box27686_5_gram113_left.bind (run row27686Orientation.signs 5 0xa94195414371437575a3) = box27686_5_gram114_run0 :=
  box27686_5_gram114_run0_eq

private def box27686_5_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram114_run0 0 0 1 7 (-134169114948801) false).map Grid.toRows)
private def box27686_5_gram114_left : Option (Grid 12) := box27686_5_gram114_leftRows.map Grid.ofRows
private theorem box27686_5_gram114_left_eq : splitChild? row27686Orientation.signs box27686_5_gram114_run0 0 0 1 7 (-134169114948801) false = box27686_5_gram114_left := by decide +kernel

private def box27686_5_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram114_run0 0 0 1 7 (-134169114948801) true).map Grid.toRows)
private def box27686_5_gram114_right : Option (Grid 12) := box27686_5_gram114_rightRows.map Grid.ofRows
private theorem box27686_5_gram114_right_eq : splitChild? row27686Orientation.signs box27686_5_gram114_run0 0 0 1 7 (-134169114948801) true = box27686_5_gram114_right := by decide +kernel

private def box27686_5_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram114_left.bind (run row27686Orientation.signs 14 0x8793849380919831917390739740a04150414031a471547143717031))).map Grid.toRows)
private def box27686_5_gram115_run0 : Option (Grid 12) := box27686_5_gram115_run0Rows.map Grid.ofRows
private theorem box27686_5_gram115_run0_eq : (box27686_5_gram114_left.bind (run row27686Orientation.signs 14 0x8793849380919831917390739740a04150414031a471547143717031)) = box27686_5_gram115_run0 := by decide +kernel

private theorem box27686_5_gram115_run : box27686_5_gram114_left.bind (run row27686Orientation.signs 14 0x8793849380919831917390739740a04150414031a471547143717031) = box27686_5_gram115_run0 :=
  box27686_5_gram115_run0_eq

private def box27686_5_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram115_run0 0 0 1 10 (134169114948800) false).map Grid.toRows)
private def box27686_5_gram115_left : Option (Grid 12) := box27686_5_gram115_leftRows.map Grid.ofRows
private theorem box27686_5_gram115_left_eq : splitChild? row27686Orientation.signs box27686_5_gram115_run0 0 0 1 10 (134169114948800) false = box27686_5_gram115_left := by decide +kernel

private def box27686_5_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram115_run0 0 0 1 10 (134169114948800) true).map Grid.toRows)
private def box27686_5_gram115_right : Option (Grid 12) := box27686_5_gram115_rightRows.map Grid.ofRows
private theorem box27686_5_gram115_right_eq : splitChild? row27686Orientation.signs box27686_5_gram115_run0 0 0 1 10 (134169114948800) true = box27686_5_gram115_right := by decide +kernel

private def box27686_5_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram115_left.bind (run row27686Orientation.signs 19 0xa094a983a341a490984084a787a380a3a983a083a341a041a490a940a983a471a371a051a341))).map Grid.toRows)
private def box27686_5_gram116_run0 : Option (Grid 12) := box27686_5_gram116_run0Rows.map Grid.ofRows
private theorem box27686_5_gram116_run0_eq : (box27686_5_gram115_left.bind (run row27686Orientation.signs 19 0xa094a983a341a490984084a787a380a3a983a083a341a041a490a940a983a471a371a051a341)) = box27686_5_gram116_run0 := by decide +kernel

private theorem box27686_5_gram116_run : box27686_5_gram115_left.bind (run row27686Orientation.signs 19 0xa094a983a341a490984084a787a380a3a983a083a341a041a490a940a983a471a371a051a341) = box27686_5_gram116_run0 :=
  box27686_5_gram116_run0_eq

def box27686_5_gram116 : Tree 12 := .close 19 0xa094a983a341a490984084a787a380a3a983a083a341a041a490a940a983a471a371a051a341
private theorem box27686_5_gram116_checked : box27686_5_gram116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram115_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram116_run (by decide +kernel)

private def box27686_5_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram115_right.bind (run row27686Orientation.signs 8 0x984084a787a380a3a341a041a471a451))).map Grid.toRows)
private def box27686_5_gram117_run0 : Option (Grid 12) := box27686_5_gram117_run0Rows.map Grid.ofRows
private theorem box27686_5_gram117_run0_eq : (box27686_5_gram115_right.bind (run row27686Orientation.signs 8 0x984084a787a380a3a341a041a471a451)) = box27686_5_gram117_run0 := by decide +kernel

private theorem box27686_5_gram117_run : box27686_5_gram115_right.bind (run row27686Orientation.signs 8 0x984084a787a380a3a341a041a471a451) = box27686_5_gram117_run0 :=
  box27686_5_gram117_run0_eq

private def box27686_5_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram117_run0 0 0 3 7 (-24814362619218) false).map Grid.toRows)
private def box27686_5_gram117_left : Option (Grid 12) := box27686_5_gram117_leftRows.map Grid.ofRows
private theorem box27686_5_gram117_left_eq : splitChild? row27686Orientation.signs box27686_5_gram117_run0 0 0 3 7 (-24814362619218) false = box27686_5_gram117_left := by decide +kernel

private def box27686_5_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram117_run0 0 0 3 7 (-24814362619218) true).map Grid.toRows)
private def box27686_5_gram117_right : Option (Grid 12) := box27686_5_gram117_rightRows.map Grid.ofRows
private theorem box27686_5_gram117_right_eq : splitChild? row27686Orientation.signs box27686_5_gram117_run0 0 0 3 7 (-24814362619218) true = box27686_5_gram117_right := by decide +kernel

private def box27686_5_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram117_left.bind (run row27686Orientation.signs 32 0x95b885a484939873b573957385735471b7a8b39885a787a375a39873a38787a3a38787a387939840a38787a3879384938471a3419870974084a787a39073a37143717031))).map Grid.toRows)
private def box27686_5_gram118_run0 : Option (Grid 12) := box27686_5_gram118_run0Rows.map Grid.ofRows
private theorem box27686_5_gram118_run0_eq : (box27686_5_gram117_left.bind (run row27686Orientation.signs 32 0x95b885a484939873b573957385735471b7a8b39885a787a375a39873a38787a3a38787a387939840a38787a3879384938471a3419870974084a787a39073a37143717031)) = box27686_5_gram118_run0 := by decide +kernel

private def box27686_5_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram118_run0.bind (run row27686Orientation.signs 2 0x95b885a4))).map Grid.toRows)
private def box27686_5_gram118_run32 : Option (Grid 12) := box27686_5_gram118_run32Rows.map Grid.ofRows
private theorem box27686_5_gram118_run32_eq : (box27686_5_gram118_run0.bind (run row27686Orientation.signs 2 0x95b885a4)) = box27686_5_gram118_run32 := by decide +kernel

private theorem box27686_5_gram118_run : box27686_5_gram117_left.bind (run row27686Orientation.signs 34 0x95b885a484939873b573957385735471b7a8b39885a787a375a39873a38787a3a38787a387939840a38787a3879384938471a3419870974084a787a39073a37143717031) = box27686_5_gram118_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x95b885a484939873b573957385735471b7a8b39885a787a375a39873a38787a3a38787a387939840a38787a3879384938471a3419870974084a787a39073a37143717031 box27686_5_gram118_run0_eq (box27686_5_gram118_run32_eq)

def box27686_5_gram118 : Tree 12 := .close 34 0x95b885a484939873b573957385735471b7a8b39885a787a375a39873a38787a3a38787a387939840a38787a3879384938471a3419870974084a787a39073a37143717031
private theorem box27686_5_gram118_checked : box27686_5_gram118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram117_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram118_run (by decide +kernel)

private def box27686_5_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram117_right.bind (run row27686Orientation.signs 32 0x75b3b7a375a3b793ba73b573b7a8b398a387b37587a375a3ba83b7839873b573b7a8b398a38787a375a38793b78398739870a38787a3a38787a387939840a38787938493907384719870974084a787a38793907375317031))).map Grid.toRows)
private def box27686_5_gram119_run0 : Option (Grid 12) := box27686_5_gram119_run0Rows.map Grid.ofRows
private theorem box27686_5_gram119_run0_eq : (box27686_5_gram117_right.bind (run row27686Orientation.signs 32 0x75b3b7a375a3b793ba73b573b7a8b398a387b37587a375a3ba83b7839873b573b7a8b398a38787a375a38793b78398739870a38787a3a38787a387939840a38787938493907384719870974084a787a38793907375317031)) = box27686_5_gram119_run0 := by decide +kernel

private def box27686_5_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram119_run0.bind (run row27686Orientation.signs 12 0x75b3b7a375a3b793ba73b573b7a8b398a387b37587a375a3))).map Grid.toRows)
private def box27686_5_gram119_run32 : Option (Grid 12) := box27686_5_gram119_run32Rows.map Grid.ofRows
private theorem box27686_5_gram119_run32_eq : (box27686_5_gram119_run0.bind (run row27686Orientation.signs 12 0x75b3b7a375a3b793ba73b573b7a8b398a387b37587a375a3)) = box27686_5_gram119_run32 := by decide +kernel

private theorem box27686_5_gram119_run : box27686_5_gram117_right.bind (run row27686Orientation.signs 44 0x75b3b7a375a3b793ba73b573b7a8b398a387b37587a375a3ba83b7839873b573b7a8b398a38787a375a38793b78398739870a38787a3a38787a387939840a38787938493907384719870974084a787a38793907375317031) = box27686_5_gram119_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x75b3b7a375a3b793ba73b573b7a8b398a387b37587a375a3ba83b7839873b573b7a8b398a38787a375a38793b78398739870a38787a3a38787a387939840a38787938493907384719870974084a787a38793907375317031 box27686_5_gram119_run0_eq (box27686_5_gram119_run32_eq)

def box27686_5_gram119 : Tree 12 := .close 44 0x75b3b7a375a3b793ba73b573b7a8b398a387b37587a375a3ba83b7839873b573b7a8b398a38787a375a38793b78398739870a38787a3a38787a387939840a38787938493907384719870974084a787a38793907375317031
private theorem box27686_5_gram119_checked : box27686_5_gram119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram117_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram119_run (by decide +kernel)

def box27686_5_gram117 : Tree 12 := .split 8 0x984084a787a380a3a341a041a471a451 3 7 (-24814362619218) box27686_5_gram118 box27686_5_gram119
private theorem box27686_5_gram117_checked : box27686_5_gram117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram115_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram117_run box27686_5_gram117_left_eq box27686_5_gram117_right_eq box27686_5_gram118_checked box27686_5_gram119_checked

def box27686_5_gram115 : Tree 12 := .split 14 0x8793849380919831917390739740a04150414031a471547143717031 1 10 (134169114948800) box27686_5_gram116 box27686_5_gram117
private theorem box27686_5_gram115_checked : box27686_5_gram115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram114_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram115_run box27686_5_gram115_left_eq box27686_5_gram115_right_eq box27686_5_gram116_checked box27686_5_gram117_checked

private def box27686_5_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram114_right.bind (run row27686Orientation.signs 11 0x87938493809198319173974070314031437197417341))).map Grid.toRows)
private def box27686_5_gram120_run0 : Option (Grid 12) := box27686_5_gram120_run0Rows.map Grid.ofRows
private theorem box27686_5_gram120_run0_eq : (box27686_5_gram114_right.bind (run row27686Orientation.signs 11 0x87938493809198319173974070314031437197417341)) = box27686_5_gram120_run0 := by decide +kernel

private theorem box27686_5_gram120_run : box27686_5_gram114_right.bind (run row27686Orientation.signs 11 0x87938493809198319173974070314031437197417341) = box27686_5_gram120_run0 :=
  box27686_5_gram120_run0_eq

private def box27686_5_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram120_run0 0 0 1 10 (134169114948800) false).map Grid.toRows)
private def box27686_5_gram120_left : Option (Grid 12) := box27686_5_gram120_leftRows.map Grid.ofRows
private theorem box27686_5_gram120_left_eq : splitChild? row27686Orientation.signs box27686_5_gram120_run0 0 0 1 10 (134169114948800) false = box27686_5_gram120_left := by decide +kernel

private def box27686_5_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram120_run0 0 0 1 10 (134169114948800) true).map Grid.toRows)
private def box27686_5_gram120_right : Option (Grid 12) := box27686_5_gram120_rightRows.map Grid.ofRows
private theorem box27686_5_gram120_right_eq : splitChild? row27686Orientation.signs box27686_5_gram120_run0 0 0 1 10 (134169114948800) true = box27686_5_gram120_right := by decide +kernel

private def box27686_5_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram120_left.bind (run row27686Orientation.signs 16 0x73a88793a341a490a940984080a3a983a0838471a341a04184a787a3a471a371))).map Grid.toRows)
private def box27686_5_gram121_run0 : Option (Grid 12) := box27686_5_gram121_run0Rows.map Grid.ofRows
private theorem box27686_5_gram121_run0_eq : (box27686_5_gram120_left.bind (run row27686Orientation.signs 16 0x73a88793a341a490a940984080a3a983a0838471a341a04184a787a3a471a371)) = box27686_5_gram121_run0 := by decide +kernel

private theorem box27686_5_gram121_run : box27686_5_gram120_left.bind (run row27686Orientation.signs 16 0x73a88793a341a490a940984080a3a983a0838471a341a04184a787a3a471a371) = box27686_5_gram121_run0 :=
  box27686_5_gram121_run0_eq

def box27686_5_gram121 : Tree 12 := .close 16 0x73a88793a341a490a940984080a3a983a0838471a341a04184a787a3a471a371
private theorem box27686_5_gram121_checked : box27686_5_gram121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram120_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram121_run (by decide +kernel)

private def box27686_5_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram120_right.bind (run row27686Orientation.signs 3 0xa051a041a471))).map Grid.toRows)
private def box27686_5_gram122_run0 : Option (Grid 12) := box27686_5_gram122_run0Rows.map Grid.ofRows
private theorem box27686_5_gram122_run0_eq : (box27686_5_gram120_right.bind (run row27686Orientation.signs 3 0xa051a041a471)) = box27686_5_gram122_run0 := by decide +kernel

private theorem box27686_5_gram122_run : box27686_5_gram120_right.bind (run row27686Orientation.signs 3 0xa051a041a471) = box27686_5_gram122_run0 :=
  box27686_5_gram122_run0_eq

private def box27686_5_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram122_run0 0 0 1 7 (-122381268963716) false).map Grid.toRows)
private def box27686_5_gram122_left : Option (Grid 12) := box27686_5_gram122_leftRows.map Grid.ofRows
private theorem box27686_5_gram122_left_eq : splitChild? row27686Orientation.signs box27686_5_gram122_run0 0 0 1 7 (-122381268963716) false = box27686_5_gram122_left := by decide +kernel

private def box27686_5_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram122_run0 0 0 1 7 (-122381268963716) true).map Grid.toRows)
private def box27686_5_gram122_right : Option (Grid 12) := box27686_5_gram122_rightRows.map Grid.ofRows
private theorem box27686_5_gram122_right_eq : splitChild? row27686Orientation.signs box27686_5_gram122_run0 0 0 1 7 (-122381268963716) true = box27686_5_gram122_right := by decide +kernel

private def box27686_5_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram122_left.bind (run row27686Orientation.signs 16 0x73a88793a371974073a8879370319840974084a787a380a3a471a37173417031))).map Grid.toRows)
private def box27686_5_gram123_run0 : Option (Grid 12) := box27686_5_gram123_run0Rows.map Grid.ofRows
private theorem box27686_5_gram123_run0_eq : (box27686_5_gram122_left.bind (run row27686Orientation.signs 16 0x73a88793a371974073a8879370319840974084a787a380a3a471a37173417031)) = box27686_5_gram123_run0 := by decide +kernel

private theorem box27686_5_gram123_run : box27686_5_gram122_left.bind (run row27686Orientation.signs 16 0x73a88793a371974073a8879370319840974084a787a380a3a471a37173417031) = box27686_5_gram123_run0 :=
  box27686_5_gram123_run0_eq

def box27686_5_gram123 : Tree 12 := .close 16 0x73a88793a371974073a8879370319840974084a787a380a3a471a37173417031
private theorem box27686_5_gram123_checked : box27686_5_gram123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram122_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram123_run (by decide +kernel)

private def box27686_5_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram122_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b193b39898735273a041403132709840974084a787a380a3914375a1a471a371437173417031))).map Grid.toRows)
private def box27686_5_gram124_run0 : Option (Grid 12) := box27686_5_gram124_run0Rows.map Grid.ofRows
private theorem box27686_5_gram124_run0_eq : (box27686_5_gram122_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b193b39898735273a041403132709840974084a787a380a3914375a1a471a371437173417031)) = box27686_5_gram124_run0 := by decide +kernel

private def box27686_5_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram124_run0.bind (run row27686Orientation.signs 1 0xb265))).map Grid.toRows)
private def box27686_5_gram124_run32 : Option (Grid 12) := box27686_5_gram124_run32Rows.map Grid.ofRows
private theorem box27686_5_gram124_run32_eq : (box27686_5_gram124_run0.bind (run row27686Orientation.signs 1 0xb265)) = box27686_5_gram124_run32 := by decide +kernel

private theorem box27686_5_gram124_run : box27686_5_gram122_right.bind (run row27686Orientation.signs 33 0xb265b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b193b39898735273a041403132709840974084a787a380a3914375a1a471a371437173417031) = box27686_5_gram124_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb265b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b193b39898735273a041403132709840974084a787a380a3914375a1a471a371437173417031 box27686_5_gram124_run0_eq (box27686_5_gram124_run32_eq)

def box27686_5_gram124 : Tree 12 := .close 33 0xb265b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b193b39898735273a041403132709840974084a787a380a3914375a1a471a371437173417031
private theorem box27686_5_gram124_checked : box27686_5_gram124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram122_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram124_run (by decide +kernel)

def box27686_5_gram122 : Tree 12 := .split 3 0xa051a041a471 1 7 (-122381268963716) box27686_5_gram123 box27686_5_gram124
private theorem box27686_5_gram122_checked : box27686_5_gram122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram120_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram122_run box27686_5_gram122_left_eq box27686_5_gram122_right_eq box27686_5_gram123_checked box27686_5_gram124_checked

def box27686_5_gram120 : Tree 12 := .split 11 0x87938493809198319173974070314031437197417341 1 10 (134169114948800) box27686_5_gram121 box27686_5_gram122
private theorem box27686_5_gram120_checked : box27686_5_gram120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram114_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram120_run box27686_5_gram120_left_eq box27686_5_gram120_right_eq box27686_5_gram121_checked box27686_5_gram122_checked

def box27686_5_gram114 : Tree 12 := .split 5 0xa94195414371437575a3 1 7 (-134169114948801) box27686_5_gram115 box27686_5_gram120
private theorem box27686_5_gram114_checked : box27686_5_gram114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram113_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram114_run box27686_5_gram114_left_eq box27686_5_gram114_right_eq box27686_5_gram115_checked box27686_5_gram120_checked

private theorem box27686_5_gram125_run : box27686_5_gram113_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram113_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram113_right

private def box27686_5_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram113_right 0 0 1 7 (-134169114948801) false).map Grid.toRows)
private def box27686_5_gram125_left : Option (Grid 12) := box27686_5_gram125_leftRows.map Grid.ofRows
private theorem box27686_5_gram125_left_eq : splitChild? row27686Orientation.signs box27686_5_gram113_right 0 0 1 7 (-134169114948801) false = box27686_5_gram125_left := by decide +kernel

private def box27686_5_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram113_right 0 0 1 7 (-134169114948801) true).map Grid.toRows)
private def box27686_5_gram125_right : Option (Grid 12) := box27686_5_gram125_rightRows.map Grid.ofRows
private theorem box27686_5_gram125_right_eq : splitChild? row27686Orientation.signs box27686_5_gram113_right 0 0 1 7 (-134169114948801) true = box27686_5_gram125_right := by decide +kernel

private def box27686_5_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram125_left.bind (run row27686Orientation.signs 11 0x9740907340319740a974957450734371974175317031))).map Grid.toRows)
private def box27686_5_gram126_run0 : Option (Grid 12) := box27686_5_gram126_run0Rows.map Grid.ofRows
private theorem box27686_5_gram126_run0_eq : (box27686_5_gram125_left.bind (run row27686Orientation.signs 11 0x9740907340319740a974957450734371974175317031)) = box27686_5_gram126_run0 := by decide +kernel

private theorem box27686_5_gram126_run : box27686_5_gram125_left.bind (run row27686Orientation.signs 11 0x9740907340319740a974957450734371974175317031) = box27686_5_gram126_run0 :=
  box27686_5_gram126_run0_eq

private def box27686_5_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram126_run0 0 0 1 10 (134169114948800) false).map Grid.toRows)
private def box27686_5_gram126_left : Option (Grid 12) := box27686_5_gram126_leftRows.map Grid.ofRows
private theorem box27686_5_gram126_left_eq : splitChild? row27686Orientation.signs box27686_5_gram126_run0 0 0 1 10 (134169114948800) false = box27686_5_gram126_left := by decide +kernel

private def box27686_5_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram126_run0 0 0 1 10 (134169114948800) true).map Grid.toRows)
private def box27686_5_gram126_right : Option (Grid 12) := box27686_5_gram126_rightRows.map Grid.ofRows
private theorem box27686_5_gram126_right_eq : splitChild? row27686Orientation.signs box27686_5_gram126_run0 0 0 1 10 (134169114948800) true = box27686_5_gram126_right := by decide +kernel

private def box27686_5_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram126_left.bind (run row27686Orientation.signs 32 0xa09790a4a094a983a341a490984080a984a787a387938493a983a341a490987080a987a380a3a983a341a490a983a341a490a940a9839853a341a041957375a1a471a051))).map Grid.toRows)
private def box27686_5_gram127_run0 : Option (Grid 12) := box27686_5_gram127_run0Rows.map Grid.ofRows
private theorem box27686_5_gram127_run0_eq : (box27686_5_gram126_left.bind (run row27686Orientation.signs 32 0xa09790a4a094a983a341a490984080a984a787a387938493a983a341a490987080a987a380a3a983a341a490a983a341a490a940a9839853a341a041957375a1a471a051)) = box27686_5_gram127_run0 := by decide +kernel

private def box27686_5_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram127_run0.bind (run row27686Orientation.signs 2 0xa09790a4))).map Grid.toRows)
private def box27686_5_gram127_run32 : Option (Grid 12) := box27686_5_gram127_run32Rows.map Grid.ofRows
private theorem box27686_5_gram127_run32_eq : (box27686_5_gram127_run0.bind (run row27686Orientation.signs 2 0xa09790a4)) = box27686_5_gram127_run32 := by decide +kernel

private theorem box27686_5_gram127_run : box27686_5_gram126_left.bind (run row27686Orientation.signs 34 0xa09790a4a094a983a341a490984080a984a787a387938493a983a341a490987080a987a380a3a983a341a490a983a341a490a940a9839853a341a041957375a1a471a051) = box27686_5_gram127_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa09790a4a094a983a341a490984080a984a787a387938493a983a341a490987080a987a380a3a983a341a490a983a341a490a940a9839853a341a041957375a1a471a051 box27686_5_gram127_run0_eq (box27686_5_gram127_run32_eq)

def box27686_5_gram127 : Tree 12 := .close 34 0xa09790a4a094a983a341a490984080a984a787a387938493a983a341a490987080a987a380a3a983a341a490a983a341a490a940a9839853a341a041957375a1a471a051
private theorem box27686_5_gram127_checked : box27686_5_gram127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram126_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram127_run (by decide +kernel)

private def box27686_5_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram126_right.bind (run row27686Orientation.signs 9 0x987087a380a3a341a04175a1a471a451a051))).map Grid.toRows)
private def box27686_5_gram128_run0 : Option (Grid 12) := box27686_5_gram128_run0Rows.map Grid.ofRows
private theorem box27686_5_gram128_run0_eq : (box27686_5_gram126_right.bind (run row27686Orientation.signs 9 0x987087a380a3a341a04175a1a471a451a051)) = box27686_5_gram128_run0 := by decide +kernel

private theorem box27686_5_gram128_run : box27686_5_gram126_right.bind (run row27686Orientation.signs 9 0x987087a380a3a341a04175a1a471a451a051) = box27686_5_gram128_run0 :=
  box27686_5_gram128_run0_eq

private def box27686_5_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram128_run0 0 0 3 7 (-634304358320) false).map Grid.toRows)
private def box27686_5_gram128_left : Option (Grid 12) := box27686_5_gram128_leftRows.map Grid.ofRows
private theorem box27686_5_gram128_left_eq : splitChild? row27686Orientation.signs box27686_5_gram128_run0 0 0 3 7 (-634304358320) false = box27686_5_gram128_left := by decide +kernel

private def box27686_5_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram128_run0 0 0 3 7 (-634304358320) true).map Grid.toRows)
private def box27686_5_gram128_right : Option (Grid 12) := box27686_5_gram128_rightRows.map Grid.ofRows
private theorem box27686_5_gram128_right_eq : splitChild? row27686Orientation.signs box27686_5_gram128_run0 0 0 3 7 (-634304358320) true = box27686_5_gram128_right := by decide +kernel

private def box27686_5_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram128_left.bind (run row27686Orientation.signs 32 0xa1959174a983978395839873857398535371a94085b995b885a7a38787a375a39873b5738573b7a8b398a38787a38793b78398739870a38787a387938073987080a7a38787a387938073987080a7a38787a38793984080a7a38787938493984080a78793849395739073807384719870974084a780a787a3879390738073a34140319870974087a38793907343717031))).map Grid.toRows)
private def box27686_5_gram129_run0 : Option (Grid 12) := box27686_5_gram129_run0Rows.map Grid.ofRows
private theorem box27686_5_gram129_run0_eq : (box27686_5_gram128_left.bind (run row27686Orientation.signs 32 0xa1959174a983978395839873857398535371a94085b995b885a7a38787a375a39873b5738573b7a8b398a38787a38793b78398739870a38787a387938073987080a7a38787a387938073987080a7a38787a38793984080a7a38787938493984080a78793849395739073807384719870974084a780a787a3879390738073a34140319870974087a38793907343717031)) = box27686_5_gram129_run0 := by decide +kernel

private def box27686_5_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram129_run0.bind (run row27686Orientation.signs 32 0xa1959174a983978395839873857398535371a94085b995b885a7a38787a375a39873b5738573b7a8b398a38787a38793b78398739870a38787a387938073987080a7a38787a387938073987080a7a387))).map Grid.toRows)
private def box27686_5_gram129_run32 : Option (Grid 12) := box27686_5_gram129_run32Rows.map Grid.ofRows
private theorem box27686_5_gram129_run32_eq : (box27686_5_gram129_run0.bind (run row27686Orientation.signs 32 0xa1959174a983978395839873857398535371a94085b995b885a7a38787a375a39873b5738573b7a8b398a38787a38793b78398739870a38787a387938073987080a7a38787a387938073987080a7a387)) = box27686_5_gram129_run32 := by decide +kernel

private def box27686_5_gram129_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram129_run32.bind (run row27686Orientation.signs 8 0xa1959174a98397839583987385739853))).map Grid.toRows)
private def box27686_5_gram129_run64 : Option (Grid 12) := box27686_5_gram129_run64Rows.map Grid.ofRows
private theorem box27686_5_gram129_run64_eq : (box27686_5_gram129_run32.bind (run row27686Orientation.signs 8 0xa1959174a98397839583987385739853)) = box27686_5_gram129_run64 := by decide +kernel

private theorem box27686_5_gram129_run : box27686_5_gram128_left.bind (run row27686Orientation.signs 72 0xa1959174a983978395839873857398535371a94085b995b885a7a38787a375a39873b5738573b7a8b398a38787a38793b78398739870a38787a387938073987080a7a38787a387938073987080a7a38787a38793984080a7a38787938493984080a78793849395739073807384719870974084a780a787a3879390738073a34140319870974087a38793907343717031) = box27686_5_gram129_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0xa1959174a983978395839873857398535371a94085b995b885a7a38787a375a39873b5738573b7a8b398a38787a38793b78398739870a38787a387938073987080a7a38787a387938073987080a7a38787a38793984080a7a38787938493984080a78793849395739073807384719870974084a780a787a3879390738073a34140319870974087a38793907343717031 box27686_5_gram129_run0_eq (run_from_eq row27686Orientation.signs 32 8 0xa1959174a983978395839873857398535371a94085b995b885a7a38787a375a39873b5738573b7a8b398a38787a38793b78398739870a38787a387938073987080a7a38787a387938073987080a7a387 box27686_5_gram129_run32_eq (box27686_5_gram129_run64_eq))

def box27686_5_gram129 : Tree 12 := .close 72 0xa1959174a983978395839873857398535371a94085b995b885a7a38787a375a39873b5738573b7a8b398a38787a38793b78398739870a38787a387938073987080a7a38787a387938073987080a7a38787a38793984080a7a38787938493984080a78793849395739073807384719870974084a780a787a3879390738073a34140319870974087a38793907343717031
private theorem box27686_5_gram129_checked : box27686_5_gram129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram128_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram129_run (by decide +kernel)

private def box27686_5_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram128_right.bind (run row27686Orientation.signs 32 0xa9839853a370a94085b995b873a885a7a387a37587a375a39873b5738573a073b7a8b398a38787a38793b7839873a341a490987080a787a38793a983957390738073a3519870a370974087a390738073537175317031))).map Grid.toRows)
private def box27686_5_gram130_run0 : Option (Grid 12) := box27686_5_gram130_run0Rows.map Grid.ofRows
private theorem box27686_5_gram130_run0_eq : (box27686_5_gram128_right.bind (run row27686Orientation.signs 32 0xa9839853a370a94085b995b873a885a7a387a37587a375a39873b5738573a073b7a8b398a38787a38793b7839873a341a490987080a787a38793a983957390738073a3519870a370974087a390738073537175317031)) = box27686_5_gram130_run0 := by decide +kernel

private def box27686_5_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram130_run0.bind (run row27686Orientation.signs 11 0xa9839853a370a94085b995b873a885a7a387a37587a3))).map Grid.toRows)
private def box27686_5_gram130_run32 : Option (Grid 12) := box27686_5_gram130_run32Rows.map Grid.ofRows
private theorem box27686_5_gram130_run32_eq : (box27686_5_gram130_run0.bind (run row27686Orientation.signs 11 0xa9839853a370a94085b995b873a885a7a387a37587a3)) = box27686_5_gram130_run32 := by decide +kernel

private theorem box27686_5_gram130_run : box27686_5_gram128_right.bind (run row27686Orientation.signs 43 0xa9839853a370a94085b995b873a885a7a387a37587a375a39873b5738573a073b7a8b398a38787a38793b7839873a341a490987080a787a38793a983957390738073a3519870a370974087a390738073537175317031) = box27686_5_gram130_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xa9839853a370a94085b995b873a885a7a387a37587a375a39873b5738573a073b7a8b398a38787a38793b7839873a341a490987080a787a38793a983957390738073a3519870a370974087a390738073537175317031 box27686_5_gram130_run0_eq (box27686_5_gram130_run32_eq)

def box27686_5_gram130 : Tree 12 := .close 43 0xa9839853a370a94085b995b873a885a7a387a37587a375a39873b5738573a073b7a8b398a38787a38793b7839873a341a490987080a787a38793a983957390738073a3519870a370974087a390738073537175317031
private theorem box27686_5_gram130_checked : box27686_5_gram130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram128_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram130_run (by decide +kernel)

def box27686_5_gram128 : Tree 12 := .split 9 0x987087a380a3a341a04175a1a471a451a051 3 7 (-634304358320) box27686_5_gram129 box27686_5_gram130
private theorem box27686_5_gram128_checked : box27686_5_gram128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram126_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram128_run box27686_5_gram128_left_eq box27686_5_gram128_right_eq box27686_5_gram129_checked box27686_5_gram130_checked

def box27686_5_gram126 : Tree 12 := .split 11 0x9740907340319740a974957450734371974175317031 1 10 (134169114948800) box27686_5_gram127 box27686_5_gram128
private theorem box27686_5_gram126_checked : box27686_5_gram126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram125_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram126_run box27686_5_gram126_left_eq box27686_5_gram126_right_eq box27686_5_gram127_checked box27686_5_gram128_checked

private def box27686_5_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram125_right.bind (run row27686Orientation.signs 6 0x9740a9419741403143717031))).map Grid.toRows)
private def box27686_5_gram131_run0 : Option (Grid 12) := box27686_5_gram131_run0Rows.map Grid.ofRows
private theorem box27686_5_gram131_run0_eq : (box27686_5_gram125_right.bind (run row27686Orientation.signs 6 0x9740a9419741403143717031)) = box27686_5_gram131_run0 := by decide +kernel

private theorem box27686_5_gram131_run : box27686_5_gram125_right.bind (run row27686Orientation.signs 6 0x9740a9419741403143717031) = box27686_5_gram131_run0 :=
  box27686_5_gram131_run0_eq

private def box27686_5_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram131_run0 0 0 1 10 (134169114948800) false).map Grid.toRows)
private def box27686_5_gram131_left : Option (Grid 12) := box27686_5_gram131_leftRows.map Grid.ofRows
private theorem box27686_5_gram131_left_eq : splitChild? row27686Orientation.signs box27686_5_gram131_run0 0 0 1 10 (134169114948800) false = box27686_5_gram131_left := by decide +kernel

private def box27686_5_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram131_run0 0 0 1 10 (134169114948800) true).map Grid.toRows)
private def box27686_5_gram131_right : Option (Grid 12) := box27686_5_gram131_rightRows.map Grid.ofRows
private theorem box27686_5_gram131_right_eq : splitChild? row27686Orientation.signs box27686_5_gram131_run0 0 0 1 10 (134169114948800) true = box27686_5_gram131_right := by decide +kernel

private def box27686_5_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram131_left.bind (run row27686Orientation.signs 5 0xa051a341a0415041a471))).map Grid.toRows)
private def box27686_5_gram132_run0 : Option (Grid 12) := box27686_5_gram132_run0Rows.map Grid.ofRows
private theorem box27686_5_gram132_run0_eq : (box27686_5_gram131_left.bind (run row27686Orientation.signs 5 0xa051a341a0415041a471)) = box27686_5_gram132_run0 := by decide +kernel

private theorem box27686_5_gram132_run : box27686_5_gram131_left.bind (run row27686Orientation.signs 5 0xa051a341a0415041a471) = box27686_5_gram132_run0 :=
  box27686_5_gram132_run0_eq

private def box27686_5_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram132_run0 0 0 3 7 (-634304358320) false).map Grid.toRows)
private def box27686_5_gram132_left : Option (Grid 12) := box27686_5_gram132_leftRows.map Grid.ofRows
private theorem box27686_5_gram132_left_eq : splitChild? row27686Orientation.signs box27686_5_gram132_run0 0 0 3 7 (-634304358320) false = box27686_5_gram132_left := by decide +kernel

private def box27686_5_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram132_run0 0 0 3 7 (-634304358320) true).map Grid.toRows)
private def box27686_5_gram132_right : Option (Grid 12) := box27686_5_gram132_rightRows.map Grid.ofRows
private theorem box27686_5_gram132_right_eq : splitChild? row27686Orientation.signs box27686_5_gram132_run0 0 0 3 7 (-634304358320) true = box27686_5_gram132_right := by decide +kernel

private def box27686_5_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram132_left.bind (run row27686Orientation.signs 24 0x73a88793a341a490a9409840974084a787a387938493a9839073807380919871a3414031974087a39173a37143717031))).map Grid.toRows)
private def box27686_5_gram133_run0 : Option (Grid 12) := box27686_5_gram133_run0Rows.map Grid.ofRows
private theorem box27686_5_gram133_run0_eq : (box27686_5_gram132_left.bind (run row27686Orientation.signs 24 0x73a88793a341a490a9409840974084a787a387938493a9839073807380919871a3414031974087a39173a37143717031)) = box27686_5_gram133_run0 := by decide +kernel

private theorem box27686_5_gram133_run : box27686_5_gram132_left.bind (run row27686Orientation.signs 24 0x73a88793a341a490a9409840974084a787a387938493a9839073807380919871a3414031974087a39173a37143717031) = box27686_5_gram133_run0 :=
  box27686_5_gram133_run0_eq

def box27686_5_gram133 : Tree 12 := .close 24 0x73a88793a341a490a9409840974084a787a387938493a9839073807380919871a3414031974087a39173a37143717031
private theorem box27686_5_gram133_checked : box27686_5_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram132_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram133_run (by decide +kernel)

private def box27686_5_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram132_right.bind (run row27686Orientation.signs 22 0x73a88793a341a490a940984084a787938493a983984084a787938493907380739871974087a39173a3717031))).map Grid.toRows)
private def box27686_5_gram134_run0 : Option (Grid 12) := box27686_5_gram134_run0Rows.map Grid.ofRows
private theorem box27686_5_gram134_run0_eq : (box27686_5_gram132_right.bind (run row27686Orientation.signs 22 0x73a88793a341a490a940984084a787938493a983984084a787938493907380739871974087a39173a3717031)) = box27686_5_gram134_run0 := by decide +kernel

private theorem box27686_5_gram134_run : box27686_5_gram132_right.bind (run row27686Orientation.signs 22 0x73a88793a341a490a940984084a787938493a983984084a787938493907380739871974087a39173a3717031) = box27686_5_gram134_run0 :=
  box27686_5_gram134_run0_eq

def box27686_5_gram134 : Tree 12 := .close 22 0x73a88793a341a490a940984084a787938493a983984084a787938493907380739871974087a39173a3717031
private theorem box27686_5_gram134_checked : box27686_5_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram132_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram134_run (by decide +kernel)

def box27686_5_gram132 : Tree 12 := .split 5 0xa051a341a0415041a471 3 7 (-634304358320) box27686_5_gram133 box27686_5_gram134
private theorem box27686_5_gram132_checked : box27686_5_gram132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram131_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram132_run box27686_5_gram132_left_eq box27686_5_gram132_right_eq box27686_5_gram133_checked box27686_5_gram134_checked

private def box27686_5_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram131_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471))).map Grid.toRows)
private def box27686_5_gram135_run0 : Option (Grid 12) := box27686_5_gram135_run0Rows.map Grid.ofRows
private theorem box27686_5_gram135_run0_eq : (box27686_5_gram131_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471)) = box27686_5_gram135_run0 := by decide +kernel

private theorem box27686_5_gram135_run : box27686_5_gram131_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471) = box27686_5_gram135_run0 :=
  box27686_5_gram135_run0_eq

private def box27686_5_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram135_run0 0 0 3 7 (-634304358320) false).map Grid.toRows)
private def box27686_5_gram135_left : Option (Grid 12) := box27686_5_gram135_leftRows.map Grid.ofRows
private theorem box27686_5_gram135_left_eq : splitChild? row27686Orientation.signs box27686_5_gram135_run0 0 0 3 7 (-634304358320) false = box27686_5_gram135_left := by decide +kernel

private def box27686_5_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram135_run0 0 0 3 7 (-634304358320) true).map Grid.toRows)
private def box27686_5_gram135_right : Option (Grid 12) := box27686_5_gram135_rightRows.map Grid.ofRows
private theorem box27686_5_gram135_right_eq : splitChild? row27686Orientation.signs box27686_5_gram135_run0 0 0 3 7 (-634304358320) true = box27686_5_gram135_right := by decide +kernel

private def box27686_5_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram135_left.bind (run row27686Orientation.signs 16 0x974084a7879384939073807380919871a0414031a940974087a3917343717031))).map Grid.toRows)
private def box27686_5_gram136_run0 : Option (Grid 12) := box27686_5_gram136_run0Rows.map Grid.ofRows
private theorem box27686_5_gram136_run0_eq : (box27686_5_gram135_left.bind (run row27686Orientation.signs 16 0x974084a7879384939073807380919871a0414031a940974087a3917343717031)) = box27686_5_gram136_run0 := by decide +kernel

private theorem box27686_5_gram136_run : box27686_5_gram135_left.bind (run row27686Orientation.signs 16 0x974084a7879384939073807380919871a0414031a940974087a3917343717031) = box27686_5_gram136_run0 :=
  box27686_5_gram136_run0_eq

private def box27686_5_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram136_run0 0 0 1 7 (-122381268963716) false).map Grid.toRows)
private def box27686_5_gram136_left : Option (Grid 12) := box27686_5_gram136_leftRows.map Grid.ofRows
private theorem box27686_5_gram136_left_eq : splitChild? row27686Orientation.signs box27686_5_gram136_run0 0 0 1 7 (-122381268963716) false = box27686_5_gram136_left := by decide +kernel

private def box27686_5_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram136_run0 0 0 1 7 (-122381268963716) true).map Grid.toRows)
private def box27686_5_gram136_right : Option (Grid 12) := box27686_5_gram136_rightRows.map Grid.ofRows
private theorem box27686_5_gram136_right_eq : splitChild? row27686Orientation.signs box27686_5_gram136_run0 0 0 1 7 (-122381268963716) true = box27686_5_gram136_right := by decide +kernel

private def box27686_5_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram136_left.bind (run row27686Orientation.signs 7 0x73a88793984097408471a3717031))).map Grid.toRows)
private def box27686_5_gram137_run0 : Option (Grid 12) := box27686_5_gram137_run0Rows.map Grid.ofRows
private theorem box27686_5_gram137_run0_eq : (box27686_5_gram136_left.bind (run row27686Orientation.signs 7 0x73a88793984097408471a3717031)) = box27686_5_gram137_run0 := by decide +kernel

private theorem box27686_5_gram137_run : box27686_5_gram136_left.bind (run row27686Orientation.signs 7 0x73a88793984097408471a3717031) = box27686_5_gram137_run0 :=
  box27686_5_gram137_run0_eq

def box27686_5_gram137 : Tree 12 := .close 7 0x73a88793984097408471a3717031
private theorem box27686_5_gram137_checked : box27686_5_gram137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram136_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram137_run (by decide +kernel)

private def box27686_5_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram136_right.bind (run row27686Orientation.signs 32 0xb753b762b562b352b732b5327532b3a952b6b265b2a3b783b5735273a940b3a9b7a8b39875a38793a983b7839873a27390735371a04140313270a9409840974084a797a387a38793a983907375a1a471a371437170319840))).map Grid.toRows)
private def box27686_5_gram138_run0 : Option (Grid 12) := box27686_5_gram138_run0Rows.map Grid.ofRows
private theorem box27686_5_gram138_run0_eq : (box27686_5_gram136_right.bind (run row27686Orientation.signs 32 0xb753b762b562b352b732b5327532b3a952b6b265b2a3b783b5735273a940b3a9b7a8b39875a38793a983b7839873a27390735371a04140313270a9409840974084a797a387a38793a983907375a1a471a371437170319840)) = box27686_5_gram138_run0 := by decide +kernel

private def box27686_5_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram138_run0.bind (run row27686Orientation.signs 12 0xb753b762b562b352b732b5327532b3a952b6b265b2a3b783))).map Grid.toRows)
private def box27686_5_gram138_run32 : Option (Grid 12) := box27686_5_gram138_run32Rows.map Grid.ofRows
private theorem box27686_5_gram138_run32_eq : (box27686_5_gram138_run0.bind (run row27686Orientation.signs 12 0xb753b762b562b352b732b5327532b3a952b6b265b2a3b783)) = box27686_5_gram138_run32 := by decide +kernel

private theorem box27686_5_gram138_run : box27686_5_gram136_right.bind (run row27686Orientation.signs 44 0xb753b762b562b352b732b5327532b3a952b6b265b2a3b783b5735273a940b3a9b7a8b39875a38793a983b7839873a27390735371a04140313270a9409840974084a797a387a38793a983907375a1a471a371437170319840) = box27686_5_gram138_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xb753b762b562b352b732b5327532b3a952b6b265b2a3b783b5735273a940b3a9b7a8b39875a38793a983b7839873a27390735371a04140313270a9409840974084a797a387a38793a983907375a1a471a371437170319840 box27686_5_gram138_run0_eq (box27686_5_gram138_run32_eq)

def box27686_5_gram138 : Tree 12 := .close 44 0xb753b762b562b352b732b5327532b3a952b6b265b2a3b783b5735273a940b3a9b7a8b39875a38793a983b7839873a27390735371a04140313270a9409840974084a797a387a38793a983907375a1a471a371437170319840
private theorem box27686_5_gram138_checked : box27686_5_gram138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram136_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram138_run (by decide +kernel)

def box27686_5_gram136 : Tree 12 := .split 16 0x974084a7879384939073807380919871a0414031a940974087a3917343717031 1 7 (-122381268963716) box27686_5_gram137 box27686_5_gram138
private theorem box27686_5_gram136_checked : box27686_5_gram136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram135_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram136_run box27686_5_gram136_left_eq box27686_5_gram136_right_eq box27686_5_gram137_checked box27686_5_gram138_checked

private def box27686_5_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram135_right.bind (run row27686Orientation.signs 31 0xb783b3989873a940984084a7879384938073984084a78793849380739840974084a7879384939073984084a787938493807380919871974087a391737031))).map Grid.toRows)
private def box27686_5_gram139_run0 : Option (Grid 12) := box27686_5_gram139_run0Rows.map Grid.ofRows
private theorem box27686_5_gram139_run0_eq : (box27686_5_gram135_right.bind (run row27686Orientation.signs 31 0xb783b3989873a940984084a7879384938073984084a78793849380739840974084a7879384939073984084a787938493807380919871974087a391737031)) = box27686_5_gram139_run0 := by decide +kernel

private theorem box27686_5_gram139_run : box27686_5_gram135_right.bind (run row27686Orientation.signs 31 0xb783b3989873a940984084a7879384938073984084a78793849380739840974084a7879384939073984084a787938493807380919871974087a391737031) = box27686_5_gram139_run0 :=
  box27686_5_gram139_run0_eq

private def box27686_5_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram139_run0 0 0 1 7 (-122381268963716) false).map Grid.toRows)
private def box27686_5_gram139_left : Option (Grid 12) := box27686_5_gram139_leftRows.map Grid.ofRows
private theorem box27686_5_gram139_left_eq : splitChild? row27686Orientation.signs box27686_5_gram139_run0 0 0 1 7 (-122381268963716) false = box27686_5_gram139_left := by decide +kernel

private def box27686_5_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram139_run0 0 0 1 7 (-122381268963716) true).map Grid.toRows)
private def box27686_5_gram139_right : Option (Grid 12) := box27686_5_gram139_rightRows.map Grid.ofRows
private theorem box27686_5_gram139_right_eq : splitChild? row27686Orientation.signs box27686_5_gram139_run0 0 0 1 7 (-122381268963716) true = box27686_5_gram139_right := by decide +kernel

private def box27686_5_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram139_left.bind (run row27686Orientation.signs 10 0xa094a983a073a37173a887939740a471a3717031))).map Grid.toRows)
private def box27686_5_gram140_run0 : Option (Grid 12) := box27686_5_gram140_run0Rows.map Grid.ofRows
private theorem box27686_5_gram140_run0_eq : (box27686_5_gram139_left.bind (run row27686Orientation.signs 10 0xa094a983a073a37173a887939740a471a3717031)) = box27686_5_gram140_run0 := by decide +kernel

private theorem box27686_5_gram140_run : box27686_5_gram139_left.bind (run row27686Orientation.signs 10 0xa094a983a073a37173a887939740a471a3717031) = box27686_5_gram140_run0 :=
  box27686_5_gram140_run0_eq

def box27686_5_gram140 : Tree 12 := .close 10 0xa094a983a073a37173a887939740a471a3717031
private theorem box27686_5_gram140_checked : box27686_5_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram139_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram140_run (by decide +kernel)

private def box27686_5_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram139_right.bind (run row27686Orientation.signs 23 0xa152a25152b6b2a3b5735273b3a9b3989873a27321733270a940b79497a387a3a983a073907375a1a471a3717031))).map Grid.toRows)
private def box27686_5_gram141_run0 : Option (Grid 12) := box27686_5_gram141_run0Rows.map Grid.ofRows
private theorem box27686_5_gram141_run0_eq : (box27686_5_gram139_right.bind (run row27686Orientation.signs 23 0xa152a25152b6b2a3b5735273b3a9b3989873a27321733270a940b79497a387a3a983a073907375a1a471a3717031)) = box27686_5_gram141_run0 := by decide +kernel

private theorem box27686_5_gram141_run : box27686_5_gram139_right.bind (run row27686Orientation.signs 23 0xa152a25152b6b2a3b5735273b3a9b3989873a27321733270a940b79497a387a3a983a073907375a1a471a3717031) = box27686_5_gram141_run0 :=
  box27686_5_gram141_run0_eq

def box27686_5_gram141 : Tree 12 := .close 23 0xa152a25152b6b2a3b5735273b3a9b3989873a27321733270a940b79497a387a3a983a073907375a1a471a3717031
private theorem box27686_5_gram141_checked : box27686_5_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram139_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram141_run (by decide +kernel)

def box27686_5_gram139 : Tree 12 := .split 31 0xb783b3989873a940984084a7879384938073984084a78793849380739840974084a7879384939073984084a787938493807380919871974087a391737031 1 7 (-122381268963716) box27686_5_gram140 box27686_5_gram141
private theorem box27686_5_gram139_checked : box27686_5_gram139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram135_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram139_run box27686_5_gram139_left_eq box27686_5_gram139_right_eq box27686_5_gram140_checked box27686_5_gram141_checked

def box27686_5_gram135 : Tree 12 := .split 5 0xa051a341507375a1a471 3 7 (-634304358320) box27686_5_gram136 box27686_5_gram139
private theorem box27686_5_gram135_checked : box27686_5_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram131_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram135_run box27686_5_gram135_left_eq box27686_5_gram135_right_eq box27686_5_gram136_checked box27686_5_gram139_checked

def box27686_5_gram131 : Tree 12 := .split 6 0x9740a9419741403143717031 1 10 (134169114948800) box27686_5_gram132 box27686_5_gram135
private theorem box27686_5_gram131_checked : box27686_5_gram131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram125_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram131_run box27686_5_gram131_left_eq box27686_5_gram131_right_eq box27686_5_gram132_checked box27686_5_gram135_checked

def box27686_5_gram125 : Tree 12 := .split 0 0x0 1 7 (-134169114948801) box27686_5_gram126 box27686_5_gram131
private theorem box27686_5_gram125_checked : box27686_5_gram125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram113_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram125_run box27686_5_gram125_left_eq box27686_5_gram125_right_eq box27686_5_gram126_checked box27686_5_gram131_checked

def box27686_5_gram113 : Tree 12 := .split 4 0x437575a154a1a471 3 7 (-12724333488769) box27686_5_gram114 box27686_5_gram125
theorem box27686_5_gram113_checked : box27686_5_gram113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram112_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram113_run box27686_5_gram113_left_eq box27686_5_gram113_right_eq box27686_5_gram114_checked box27686_5_gram125_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
