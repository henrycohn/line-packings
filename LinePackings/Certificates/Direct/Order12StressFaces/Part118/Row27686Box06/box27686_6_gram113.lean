module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_6_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram112_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_6_gram113_run0 : Option (Grid 12) := box27686_6_gram113_run0Rows.map Grid.ofRows
private theorem box27686_6_gram113_run0_eq : (box27686_6_gram112_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_6_gram113_run0 := by decide +kernel

private theorem box27686_6_gram113_run : box27686_6_gram112_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_6_gram113_run0 :=
  box27686_6_gram113_run0_eq

private def box27686_6_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram113_run0 0 0 3 7 (-12295930791605) false).map Grid.toRows)
private def box27686_6_gram113_left : Option (Grid 12) := box27686_6_gram113_leftRows.map Grid.ofRows
private theorem box27686_6_gram113_left_eq : splitChild? row27686Orientation.signs box27686_6_gram113_run0 0 0 3 7 (-12295930791605) false = box27686_6_gram113_left := by decide +kernel

private def box27686_6_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram113_run0 0 0 3 7 (-12295930791605) true).map Grid.toRows)
private def box27686_6_gram113_right : Option (Grid 12) := box27686_6_gram113_rightRows.map Grid.ofRows
private theorem box27686_6_gram113_right_eq : splitChild? row27686Orientation.signs box27686_6_gram113_run0 0 0 3 7 (-12295930791605) true = box27686_6_gram113_right := by decide +kernel

private def box27686_6_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram113_left.bind (run row27686Orientation.signs 5 0xa94195414371437575a3))).map Grid.toRows)
private def box27686_6_gram114_run0 : Option (Grid 12) := box27686_6_gram114_run0Rows.map Grid.ofRows
private theorem box27686_6_gram114_run0_eq : (box27686_6_gram113_left.bind (run row27686Orientation.signs 5 0xa94195414371437575a3)) = box27686_6_gram114_run0 := by decide +kernel

private theorem box27686_6_gram114_run : box27686_6_gram113_left.bind (run row27686Orientation.signs 5 0xa94195414371437575a3) = box27686_6_gram114_run0 :=
  box27686_6_gram114_run0_eq

private def box27686_6_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram114_run0 0 0 1 7 (-134486167441727) false).map Grid.toRows)
private def box27686_6_gram114_left : Option (Grid 12) := box27686_6_gram114_leftRows.map Grid.ofRows
private theorem box27686_6_gram114_left_eq : splitChild? row27686Orientation.signs box27686_6_gram114_run0 0 0 1 7 (-134486167441727) false = box27686_6_gram114_left := by decide +kernel

private def box27686_6_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram114_run0 0 0 1 7 (-134486167441727) true).map Grid.toRows)
private def box27686_6_gram114_right : Option (Grid 12) := box27686_6_gram114_rightRows.map Grid.ofRows
private theorem box27686_6_gram114_right_eq : splitChild? row27686Orientation.signs box27686_6_gram114_run0 0 0 1 7 (-134486167441727) true = box27686_6_gram114_right := by decide +kernel

private def box27686_6_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram114_left.bind (run row27686Orientation.signs 16 0x80919831917390739740914090739740a04150414031a4715471437175417031))).map Grid.toRows)
private def box27686_6_gram115_run0 : Option (Grid 12) := box27686_6_gram115_run0Rows.map Grid.ofRows
private theorem box27686_6_gram115_run0_eq : (box27686_6_gram114_left.bind (run row27686Orientation.signs 16 0x80919831917390739740914090739740a04150414031a4715471437175417031)) = box27686_6_gram115_run0 := by decide +kernel

private theorem box27686_6_gram115_run : box27686_6_gram114_left.bind (run row27686Orientation.signs 16 0x80919831917390739740914090739740a04150414031a4715471437175417031) = box27686_6_gram115_run0 :=
  box27686_6_gram115_run0_eq

private def box27686_6_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram115_run0 0 0 1 10 (134486167441727) false).map Grid.toRows)
private def box27686_6_gram115_left : Option (Grid 12) := box27686_6_gram115_leftRows.map Grid.ofRows
private theorem box27686_6_gram115_left_eq : splitChild? row27686Orientation.signs box27686_6_gram115_run0 0 0 1 10 (134486167441727) false = box27686_6_gram115_left := by decide +kernel

private def box27686_6_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram115_run0 0 0 1 10 (134486167441727) true).map Grid.toRows)
private def box27686_6_gram115_right : Option (Grid 12) := box27686_6_gram115_rightRows.map Grid.ofRows
private theorem box27686_6_gram115_right_eq : splitChild? row27686Orientation.signs box27686_6_gram115_run0 0 0 1 10 (134486167441727) true = box27686_6_gram115_right := by decide +kernel

private def box27686_6_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram115_left.bind (run row27686Orientation.signs 20 0x90a7a09790a4a094a983a341a490a983a051a341a041a490a940a983507375a1a471a371a051a341))).map Grid.toRows)
private def box27686_6_gram116_run0 : Option (Grid 12) := box27686_6_gram116_run0Rows.map Grid.ofRows
private theorem box27686_6_gram116_run0_eq : (box27686_6_gram115_left.bind (run row27686Orientation.signs 20 0x90a7a09790a4a094a983a341a490a983a051a341a041a490a940a983507375a1a471a371a051a341)) = box27686_6_gram116_run0 := by decide +kernel

private theorem box27686_6_gram116_run : box27686_6_gram115_left.bind (run row27686Orientation.signs 20 0x90a7a09790a4a094a983a341a490a983a051a341a041a490a940a983507375a1a471a371a051a341) = box27686_6_gram116_run0 :=
  box27686_6_gram116_run0_eq

def box27686_6_gram116 : Tree 12 := .close 20 0x90a7a09790a4a094a983a341a490a983a051a341a041a490a940a983507375a1a471a371a051a341
private theorem box27686_6_gram116_checked : box27686_6_gram116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram115_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram116_run (by decide +kernel)

private def box27686_6_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram115_right.bind (run row27686Orientation.signs 5 0x981080a3a341a041a471))).map Grid.toRows)
private def box27686_6_gram117_run0 : Option (Grid 12) := box27686_6_gram117_run0Rows.map Grid.ofRows
private theorem box27686_6_gram117_run0_eq : (box27686_6_gram115_right.bind (run row27686Orientation.signs 5 0x981080a3a341a041a471)) = box27686_6_gram117_run0 := by decide +kernel

private theorem box27686_6_gram117_run : box27686_6_gram115_right.bind (run row27686Orientation.signs 5 0x981080a3a341a041a471) = box27686_6_gram117_run0 :=
  box27686_6_gram117_run0_eq

private def box27686_6_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram117_run0 0 0 3 7 (-24372421880738) false).map Grid.toRows)
private def box27686_6_gram117_left : Option (Grid 12) := box27686_6_gram117_leftRows.map Grid.ofRows
private theorem box27686_6_gram117_left_eq : splitChild? row27686Orientation.signs box27686_6_gram117_run0 0 0 3 7 (-24372421880738) false = box27686_6_gram117_left := by decide +kernel

private def box27686_6_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram117_run0 0 0 3 7 (-24372421880738) true).map Grid.toRows)
private def box27686_6_gram117_right : Option (Grid 12) := box27686_6_gram117_rightRows.map Grid.ofRows
private theorem box27686_6_gram117_right_eq : splitChild? row27686Orientation.signs box27686_6_gram117_run0 0 0 3 7 (-24372421880738) true = box27686_6_gram117_right := by decide +kernel

private def box27686_6_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram117_left.bind (run row27686Orientation.signs 32 0x95b885a484939873b573957385735471b7a8b39885a787a375a39873a38787a3a38787a3879398409740a38787a3879384938471a34140319870974084a787a387939073a37143717031))).map Grid.toRows)
private def box27686_6_gram118_run0 : Option (Grid 12) := box27686_6_gram118_run0Rows.map Grid.ofRows
private theorem box27686_6_gram118_run0_eq : (box27686_6_gram117_left.bind (run row27686Orientation.signs 32 0x95b885a484939873b573957385735471b7a8b39885a787a375a39873a38787a3a38787a3879398409740a38787a3879384938471a34140319870974084a787a387939073a37143717031)) = box27686_6_gram118_run0 := by decide +kernel

private def box27686_6_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram118_run0.bind (run row27686Orientation.signs 5 0x95b885a484939873b573))).map Grid.toRows)
private def box27686_6_gram118_run32 : Option (Grid 12) := box27686_6_gram118_run32Rows.map Grid.ofRows
private theorem box27686_6_gram118_run32_eq : (box27686_6_gram118_run0.bind (run row27686Orientation.signs 5 0x95b885a484939873b573)) = box27686_6_gram118_run32 := by decide +kernel

private theorem box27686_6_gram118_run : box27686_6_gram117_left.bind (run row27686Orientation.signs 37 0x95b885a484939873b573957385735471b7a8b39885a787a375a39873a38787a3a38787a3879398409740a38787a3879384938471a34140319870974084a787a387939073a37143717031) = box27686_6_gram118_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x95b885a484939873b573957385735471b7a8b39885a787a375a39873a38787a3a38787a3879398409740a38787a3879384938471a34140319870974084a787a387939073a37143717031 box27686_6_gram118_run0_eq (box27686_6_gram118_run32_eq)

def box27686_6_gram118 : Tree 12 := .close 37 0x95b885a484939873b573957385735471b7a8b39885a787a375a39873a38787a3a38787a3879398409740a38787a3879384938471a34140319870974084a787a387939073a37143717031
private theorem box27686_6_gram118_checked : box27686_6_gram118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram117_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram118_run (by decide +kernel)

private def box27686_6_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram117_right.bind (run row27686Orientation.signs 32 0x85b995b885a484939873b573957385735471b39885a787a375a39873b7a8a38787a387939870a38787a3a38787a387939840a3878793849384719870974084a787a38793907375317031))).map Grid.toRows)
private def box27686_6_gram119_run0 : Option (Grid 12) := box27686_6_gram119_run0Rows.map Grid.ofRows
private theorem box27686_6_gram119_run0_eq : (box27686_6_gram117_right.bind (run row27686Orientation.signs 32 0x85b995b885a484939873b573957385735471b39885a787a375a39873b7a8a38787a387939870a38787a3a38787a387939840a3878793849384719870974084a787a38793907375317031)) = box27686_6_gram119_run0 := by decide +kernel

private def box27686_6_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram119_run0.bind (run row27686Orientation.signs 5 0x85b995b885a484939873))).map Grid.toRows)
private def box27686_6_gram119_run32 : Option (Grid 12) := box27686_6_gram119_run32Rows.map Grid.ofRows
private theorem box27686_6_gram119_run32_eq : (box27686_6_gram119_run0.bind (run row27686Orientation.signs 5 0x85b995b885a484939873)) = box27686_6_gram119_run32 := by decide +kernel

private theorem box27686_6_gram119_run : box27686_6_gram117_right.bind (run row27686Orientation.signs 37 0x85b995b885a484939873b573957385735471b39885a787a375a39873b7a8a38787a387939870a38787a3a38787a387939840a3878793849384719870974084a787a38793907375317031) = box27686_6_gram119_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x85b995b885a484939873b573957385735471b39885a787a375a39873b7a8a38787a387939870a38787a3a38787a387939840a3878793849384719870974084a787a38793907375317031 box27686_6_gram119_run0_eq (box27686_6_gram119_run32_eq)

def box27686_6_gram119 : Tree 12 := .close 37 0x85b995b885a484939873b573957385735471b39885a787a375a39873b7a8a38787a387939870a38787a3a38787a387939840a3878793849384719870974084a787a38793907375317031
private theorem box27686_6_gram119_checked : box27686_6_gram119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram117_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram119_run (by decide +kernel)

def box27686_6_gram117 : Tree 12 := .split 5 0x981080a3a341a041a471 3 7 (-24372421880738) box27686_6_gram118 box27686_6_gram119
private theorem box27686_6_gram117_checked : box27686_6_gram117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram115_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram117_run box27686_6_gram117_left_eq box27686_6_gram117_right_eq box27686_6_gram118_checked box27686_6_gram119_checked

def box27686_6_gram115 : Tree 12 := .split 16 0x80919831917390739740914090739740a04150414031a4715471437175417031 1 10 (134486167441727) box27686_6_gram116 box27686_6_gram117
private theorem box27686_6_gram115_checked : box27686_6_gram115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram114_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram115_run box27686_6_gram115_left_eq box27686_6_gram115_right_eq box27686_6_gram116_checked box27686_6_gram117_checked

private def box27686_6_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram114_right.bind (run row27686Orientation.signs 11 0x87938493809198319173403197404371974173417031))).map Grid.toRows)
private def box27686_6_gram120_run0 : Option (Grid 12) := box27686_6_gram120_run0Rows.map Grid.ofRows
private theorem box27686_6_gram120_run0_eq : (box27686_6_gram114_right.bind (run row27686Orientation.signs 11 0x87938493809198319173403197404371974173417031)) = box27686_6_gram120_run0 := by decide +kernel

private theorem box27686_6_gram120_run : box27686_6_gram114_right.bind (run row27686Orientation.signs 11 0x87938493809198319173403197404371974173417031) = box27686_6_gram120_run0 :=
  box27686_6_gram120_run0_eq

private def box27686_6_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram120_run0 0 0 1 10 (134486167441727) false).map Grid.toRows)
private def box27686_6_gram120_left : Option (Grid 12) := box27686_6_gram120_leftRows.map Grid.ofRows
private theorem box27686_6_gram120_left_eq : splitChild? row27686Orientation.signs box27686_6_gram120_run0 0 0 1 10 (134486167441727) false = box27686_6_gram120_left := by decide +kernel

private def box27686_6_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram120_run0 0 0 1 10 (134486167441727) true).map Grid.toRows)
private def box27686_6_gram120_right : Option (Grid 12) := box27686_6_gram120_rightRows.map Grid.ofRows
private theorem box27686_6_gram120_right_eq : splitChild? row27686Orientation.signs box27686_6_gram120_run0 0 0 1 10 (134486167441727) true = box27686_6_gram120_right := by decide +kernel

private def box27686_6_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram120_left.bind (run row27686Orientation.signs 22 0x73a88793a341a490984080a38493a983a0838471a341a490a940984084a787a380a3a983a083a341a041a471))).map Grid.toRows)
private def box27686_6_gram121_run0 : Option (Grid 12) := box27686_6_gram121_run0Rows.map Grid.ofRows
private theorem box27686_6_gram121_run0_eq : (box27686_6_gram120_left.bind (run row27686Orientation.signs 22 0x73a88793a341a490984080a38493a983a0838471a341a490a940984084a787a380a3a983a083a341a041a471)) = box27686_6_gram121_run0 := by decide +kernel

private theorem box27686_6_gram121_run : box27686_6_gram120_left.bind (run row27686Orientation.signs 22 0x73a88793a341a490984080a38493a983a0838471a341a490a940984084a787a380a3a983a083a341a041a471) = box27686_6_gram121_run0 :=
  box27686_6_gram121_run0_eq

def box27686_6_gram121 : Tree 12 := .close 22 0x73a88793a341a490984080a38493a983a0838471a341a490a940984084a787a380a3a983a083a341a041a471
private theorem box27686_6_gram121_checked : box27686_6_gram121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram120_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram121_run (by decide +kernel)

private def box27686_6_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram120_right.bind (run row27686Orientation.signs 18 0x98408493984084938471a940984087a380a3a051a341a04184a787a3507375a1a471a371))).map Grid.toRows)
private def box27686_6_gram122_run0 : Option (Grid 12) := box27686_6_gram122_run0Rows.map Grid.ofRows
private theorem box27686_6_gram122_run0_eq : (box27686_6_gram120_right.bind (run row27686Orientation.signs 18 0x98408493984084938471a940984087a380a3a051a341a04184a787a3507375a1a471a371)) = box27686_6_gram122_run0 := by decide +kernel

private theorem box27686_6_gram122_run : box27686_6_gram120_right.bind (run row27686Orientation.signs 18 0x98408493984084938471a940984087a380a3a051a341a04184a787a3507375a1a471a371) = box27686_6_gram122_run0 :=
  box27686_6_gram122_run0_eq

private def box27686_6_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram122_run0 0 0 3 7 (-24309996458562) false).map Grid.toRows)
private def box27686_6_gram122_left : Option (Grid 12) := box27686_6_gram122_leftRows.map Grid.ofRows
private theorem box27686_6_gram122_left_eq : splitChild? row27686Orientation.signs box27686_6_gram122_run0 0 0 3 7 (-24309996458562) false = box27686_6_gram122_left := by decide +kernel

private def box27686_6_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram122_run0 0 0 3 7 (-24309996458562) true).map Grid.toRows)
private def box27686_6_gram122_right : Option (Grid 12) := box27686_6_gram122_rightRows.map Grid.ofRows
private theorem box27686_6_gram122_right_eq : splitChild? row27686Orientation.signs box27686_6_gram122_run0 0 0 3 7 (-24309996458562) true = box27686_6_gram122_right := by decide +kernel

private def box27686_6_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram122_left.bind (run row27686Orientation.signs 32 0x31b991b8b397b197b1a5b37597a3b793b57397a19140b3a9a9b8b7a8a387b37587a3b783a9739873b573ba81b7a8b398b198a38787a3b193b7839873b398a38787a398739840a38787a380a3809184a7a38787a375a38793849391739743a3714371))).map Grid.toRows)
private def box27686_6_gram123_run0 : Option (Grid 12) := box27686_6_gram123_run0Rows.map Grid.ofRows
private theorem box27686_6_gram123_run0_eq : (box27686_6_gram122_left.bind (run row27686Orientation.signs 32 0x31b991b8b397b197b1a5b37597a3b793b57397a19140b3a9a9b8b7a8a387b37587a3b783a9739873b573ba81b7a8b398b198a38787a3b193b7839873b398a38787a398739840a38787a380a3809184a7a38787a375a38793849391739743a3714371)) = box27686_6_gram123_run0 := by decide +kernel

private def box27686_6_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram123_run0.bind (run row27686Orientation.signs 17 0x31b991b8b397b197b1a5b37597a3b793b57397a19140b3a9a9b8b7a8a387b37587a3))).map Grid.toRows)
private def box27686_6_gram123_run32 : Option (Grid 12) := box27686_6_gram123_run32Rows.map Grid.ofRows
private theorem box27686_6_gram123_run32_eq : (box27686_6_gram123_run0.bind (run row27686Orientation.signs 17 0x31b991b8b397b197b1a5b37597a3b793b57397a19140b3a9a9b8b7a8a387b37587a3)) = box27686_6_gram123_run32 := by decide +kernel

private theorem box27686_6_gram123_run : box27686_6_gram122_left.bind (run row27686Orientation.signs 49 0x31b991b8b397b197b1a5b37597a3b793b57397a19140b3a9a9b8b7a8a387b37587a3b783a9739873b573ba81b7a8b398b198a38787a3b193b7839873b398a38787a398739840a38787a380a3809184a7a38787a375a38793849391739743a3714371) = box27686_6_gram123_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x31b991b8b397b197b1a5b37597a3b793b57397a19140b3a9a9b8b7a8a387b37587a3b783a9739873b573ba81b7a8b398b198a38787a3b193b7839873b398a38787a398739840a38787a380a3809184a7a38787a375a38793849391739743a3714371 box27686_6_gram123_run0_eq (box27686_6_gram123_run32_eq)

def box27686_6_gram123 : Tree 12 := .close 49 0x31b991b8b397b197b1a5b37597a3b793b57397a19140b3a9a9b8b7a8a387b37587a3b783a9739873b573ba81b7a8b398b198a38787a3b193b7839873b398a38787a398739840a38787a380a3809184a7a38787a375a38793849391739743a3714371
private theorem box27686_6_gram123_checked : box27686_6_gram123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram122_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram123_run (by decide +kernel)

private def box27686_6_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram122_right.bind (run row27686Orientation.signs 2 0xb7838793))).map Grid.toRows)
private def box27686_6_gram124_run0 : Option (Grid 12) := box27686_6_gram124_run0Rows.map Grid.ofRows
private theorem box27686_6_gram124_run0_eq : (box27686_6_gram122_right.bind (run row27686Orientation.signs 2 0xb7838793)) = box27686_6_gram124_run0 := by decide +kernel

private theorem box27686_6_gram124_run : box27686_6_gram122_right.bind (run row27686Orientation.signs 2 0xb7838793) = box27686_6_gram124_run0 :=
  box27686_6_gram124_run0_eq

private def box27686_6_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram124_run0 0 0 1 7 (-122720377213219) false).map Grid.toRows)
private def box27686_6_gram124_left : Option (Grid 12) := box27686_6_gram124_leftRows.map Grid.ofRows
private theorem box27686_6_gram124_left_eq : splitChild? row27686Orientation.signs box27686_6_gram124_run0 0 0 1 7 (-122720377213219) false = box27686_6_gram124_left := by decide +kernel

private def box27686_6_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram124_run0 0 0 1 7 (-122720377213219) true).map Grid.toRows)
private def box27686_6_gram124_right : Option (Grid 12) := box27686_6_gram124_rightRows.map Grid.ofRows
private theorem box27686_6_gram124_right_eq : splitChild? row27686Orientation.signs box27686_6_gram124_run0 0 0 1 7 (-122720377213219) true = box27686_6_gram124_right := by decide +kernel

private def box27686_6_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram124_left.bind (run row27686Orientation.signs 5 0x73a887939740a3717031))).map Grid.toRows)
private def box27686_6_gram125_run0 : Option (Grid 12) := box27686_6_gram125_run0Rows.map Grid.ofRows
private theorem box27686_6_gram125_run0_eq : (box27686_6_gram124_left.bind (run row27686Orientation.signs 5 0x73a887939740a3717031)) = box27686_6_gram125_run0 := by decide +kernel

private theorem box27686_6_gram125_run : box27686_6_gram124_left.bind (run row27686Orientation.signs 5 0x73a887939740a3717031) = box27686_6_gram125_run0 :=
  box27686_6_gram125_run0_eq

def box27686_6_gram125 : Tree 12 := .close 5 0x73a887939740a3717031
private theorem box27686_6_gram125_checked : box27686_6_gram125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram124_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram125_run (by decide +kernel)

private def box27686_6_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram124_right.bind (run row27686Orientation.signs 32 0x52b6b584b2a3b4938573ba3285b9b3a995b8b375b26585a487938493b7839873b5739573a9409740b7a8b39875a38793908398738573a27352738073857154715371a041804140313270974087a375a3a98375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_6_gram126_run0 : Option (Grid 12) := box27686_6_gram126_run0Rows.map Grid.ofRows
private theorem box27686_6_gram126_run0_eq : (box27686_6_gram124_right.bind (run row27686Orientation.signs 32 0x52b6b584b2a3b4938573ba3285b9b3a995b8b375b26585a487938493b7839873b5739573a9409740b7a8b39875a38793908398738573a27352738073857154715371a041804140313270974087a375a3a98375a1a4718471a37143717031)) = box27686_6_gram126_run0 := by decide +kernel

private def box27686_6_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram126_run0.bind (run row27686Orientation.signs 15 0x52b6b584b2a3b4938573ba3285b9b3a995b8b375b26585a487938493b783))).map Grid.toRows)
private def box27686_6_gram126_run32 : Option (Grid 12) := box27686_6_gram126_run32Rows.map Grid.ofRows
private theorem box27686_6_gram126_run32_eq : (box27686_6_gram126_run0.bind (run row27686Orientation.signs 15 0x52b6b584b2a3b4938573ba3285b9b3a995b8b375b26585a487938493b783)) = box27686_6_gram126_run32 := by decide +kernel

private theorem box27686_6_gram126_run : box27686_6_gram124_right.bind (run row27686Orientation.signs 47 0x52b6b584b2a3b4938573ba3285b9b3a995b8b375b26585a487938493b7839873b5739573a9409740b7a8b39875a38793908398738573a27352738073857154715371a041804140313270974087a375a3a98375a1a4718471a37143717031) = box27686_6_gram126_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x52b6b584b2a3b4938573ba3285b9b3a995b8b375b26585a487938493b7839873b5739573a9409740b7a8b39875a38793908398738573a27352738073857154715371a041804140313270974087a375a3a98375a1a4718471a37143717031 box27686_6_gram126_run0_eq (box27686_6_gram126_run32_eq)

def box27686_6_gram126 : Tree 12 := .close 47 0x52b6b584b2a3b4938573ba3285b9b3a995b8b375b26585a487938493b7839873b5739573a9409740b7a8b39875a38793908398738573a27352738073857154715371a041804140313270974087a375a3a98375a1a4718471a37143717031
private theorem box27686_6_gram126_checked : box27686_6_gram126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram124_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram126_run (by decide +kernel)

def box27686_6_gram124 : Tree 12 := .split 2 0xb7838793 1 7 (-122720377213219) box27686_6_gram125 box27686_6_gram126
private theorem box27686_6_gram124_checked : box27686_6_gram124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram122_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram124_run box27686_6_gram124_left_eq box27686_6_gram124_right_eq box27686_6_gram125_checked box27686_6_gram126_checked

def box27686_6_gram122 : Tree 12 := .split 18 0x98408493984084938471a940984087a380a3a051a341a04184a787a3507375a1a471a371 3 7 (-24309996458562) box27686_6_gram123 box27686_6_gram124
private theorem box27686_6_gram122_checked : box27686_6_gram122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram120_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram122_run box27686_6_gram122_left_eq box27686_6_gram122_right_eq box27686_6_gram123_checked box27686_6_gram124_checked

def box27686_6_gram120 : Tree 12 := .split 11 0x87938493809198319173403197404371974173417031 1 10 (134486167441727) box27686_6_gram121 box27686_6_gram122
private theorem box27686_6_gram120_checked : box27686_6_gram120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram114_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram120_run box27686_6_gram120_left_eq box27686_6_gram120_right_eq box27686_6_gram121_checked box27686_6_gram122_checked

def box27686_6_gram114 : Tree 12 := .split 5 0xa94195414371437575a3 1 7 (-134486167441727) box27686_6_gram115 box27686_6_gram120
private theorem box27686_6_gram114_checked : box27686_6_gram114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram113_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram114_run box27686_6_gram114_left_eq box27686_6_gram114_right_eq box27686_6_gram115_checked box27686_6_gram120_checked

private theorem box27686_6_gram127_run : box27686_6_gram113_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram113_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram113_right

private def box27686_6_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram113_right 0 0 1 7 (-134486167441727) false).map Grid.toRows)
private def box27686_6_gram127_left : Option (Grid 12) := box27686_6_gram127_leftRows.map Grid.ofRows
private theorem box27686_6_gram127_left_eq : splitChild? row27686Orientation.signs box27686_6_gram113_right 0 0 1 7 (-134486167441727) false = box27686_6_gram127_left := by decide +kernel

private def box27686_6_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram113_right 0 0 1 7 (-134486167441727) true).map Grid.toRows)
private def box27686_6_gram127_right : Option (Grid 12) := box27686_6_gram127_rightRows.map Grid.ofRows
private theorem box27686_6_gram127_right_eq : splitChild? row27686Orientation.signs box27686_6_gram113_right 0 0 1 7 (-134486167441727) true = box27686_6_gram127_right := by decide +kernel

private def box27686_6_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram127_left.bind (run row27686Orientation.signs 13 0x9073974090734031974043714375a97495745073974175317031))).map Grid.toRows)
private def box27686_6_gram128_run0 : Option (Grid 12) := box27686_6_gram128_run0Rows.map Grid.ofRows
private theorem box27686_6_gram128_run0_eq : (box27686_6_gram127_left.bind (run row27686Orientation.signs 13 0x9073974090734031974043714375a97495745073974175317031)) = box27686_6_gram128_run0 := by decide +kernel

private theorem box27686_6_gram128_run : box27686_6_gram127_left.bind (run row27686Orientation.signs 13 0x9073974090734031974043714375a97495745073974175317031) = box27686_6_gram128_run0 :=
  box27686_6_gram128_run0_eq

private def box27686_6_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram128_run0 0 0 1 10 (134486167441727) false).map Grid.toRows)
private def box27686_6_gram128_left : Option (Grid 12) := box27686_6_gram128_leftRows.map Grid.ofRows
private theorem box27686_6_gram128_left_eq : splitChild? row27686Orientation.signs box27686_6_gram128_run0 0 0 1 10 (134486167441727) false = box27686_6_gram128_left := by decide +kernel

private def box27686_6_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram128_run0 0 0 1 10 (134486167441727) true).map Grid.toRows)
private def box27686_6_gram128_right : Option (Grid 12) := box27686_6_gram128_rightRows.map Grid.ofRows
private theorem box27686_6_gram128_right_eq : splitChild? row27686Orientation.signs box27686_6_gram128_run0 0 0 1 10 (134486167441727) true = box27686_6_gram128_right := by decide +kernel

private def box27686_6_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram128_left.bind (run row27686Orientation.signs 32 0xa09790a4a094a983a341a490984080a984a787a387938493a983a341a490987087a380a3a983a341a490987087a380a3a983a341a49080a9a983a341a490a983a341a490a983a341a490a940a9839853a341a041957375a1a471a051))).map Grid.toRows)
private def box27686_6_gram129_run0 : Option (Grid 12) := box27686_6_gram129_run0Rows.map Grid.ofRows
private theorem box27686_6_gram129_run0_eq : (box27686_6_gram128_left.bind (run row27686Orientation.signs 32 0xa09790a4a094a983a341a490984080a984a787a387938493a983a341a490987087a380a3a983a341a490987087a380a3a983a341a49080a9a983a341a490a983a341a490a983a341a490a940a9839853a341a041957375a1a471a051)) = box27686_6_gram129_run0 := by decide +kernel

private def box27686_6_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram129_run0.bind (run row27686Orientation.signs 14 0xa09790a4a094a983a341a490984080a984a787a387938493a983a341))).map Grid.toRows)
private def box27686_6_gram129_run32 : Option (Grid 12) := box27686_6_gram129_run32Rows.map Grid.ofRows
private theorem box27686_6_gram129_run32_eq : (box27686_6_gram129_run0.bind (run row27686Orientation.signs 14 0xa09790a4a094a983a341a490984080a984a787a387938493a983a341)) = box27686_6_gram129_run32 := by decide +kernel

private theorem box27686_6_gram129_run : box27686_6_gram128_left.bind (run row27686Orientation.signs 46 0xa09790a4a094a983a341a490984080a984a787a387938493a983a341a490987087a380a3a983a341a490987087a380a3a983a341a49080a9a983a341a490a983a341a490a983a341a490a940a9839853a341a041957375a1a471a051) = box27686_6_gram129_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xa09790a4a094a983a341a490984080a984a787a387938493a983a341a490987087a380a3a983a341a490987087a380a3a983a341a49080a9a983a341a490a983a341a490a983a341a490a940a9839853a341a041957375a1a471a051 box27686_6_gram129_run0_eq (box27686_6_gram129_run32_eq)

def box27686_6_gram129 : Tree 12 := .close 46 0xa09790a4a094a983a341a490984080a984a787a387938493a983a341a490987087a380a3a983a341a490987087a380a3a983a341a49080a9a983a341a490a983a341a490a983a341a490a940a9839853a341a041957375a1a471a051
private theorem box27686_6_gram129_checked : box27686_6_gram129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram128_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram129_run (by decide +kernel)

private def box27686_6_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram128_right.bind (run row27686Orientation.signs 9 0x8793987087a380a3a341a041a471a451a051))).map Grid.toRows)
private def box27686_6_gram130_run0 : Option (Grid 12) := box27686_6_gram130_run0Rows.map Grid.ofRows
private theorem box27686_6_gram130_run0_eq : (box27686_6_gram128_right.bind (run row27686Orientation.signs 9 0x8793987087a380a3a341a041a471a451a051)) = box27686_6_gram130_run0 := by decide +kernel

private theorem box27686_6_gram130_run : box27686_6_gram128_right.bind (run row27686Orientation.signs 9 0x8793987087a380a3a341a041a471a451a051) = box27686_6_gram130_run0 :=
  box27686_6_gram130_run0_eq

private def box27686_6_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram130_run0 0 0 3 7 (-219439702473) false).map Grid.toRows)
private def box27686_6_gram130_left : Option (Grid 12) := box27686_6_gram130_leftRows.map Grid.ofRows
private theorem box27686_6_gram130_left_eq : splitChild? row27686Orientation.signs box27686_6_gram130_run0 0 0 3 7 (-219439702473) false = box27686_6_gram130_left := by decide +kernel

private def box27686_6_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram130_run0 0 0 3 7 (-219439702473) true).map Grid.toRows)
private def box27686_6_gram130_right : Option (Grid 12) := box27686_6_gram130_rightRows.map Grid.ofRows
private theorem box27686_6_gram130_right_eq : splitChild? row27686Orientation.signs box27686_6_gram130_run0 0 0 3 7 (-219439702473) true = box27686_6_gram130_right := by decide +kernel

private def box27686_6_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram130_left.bind (run row27686Orientation.signs 32 0xa175758385b995b885a787a375a39873b57395738573b7a8b398a38787a375a38793b78398739870a38787a38793987080a7a38787a387938073987080a7a38787a3879380739870a38787a387938073987080a7a38787a38793987080a7a3878793987080a78793907380739870974080a787a3879390738073a34140319870974087a3879390738073437170319870))).map Grid.toRows)
private def box27686_6_gram131_run0 : Option (Grid 12) := box27686_6_gram131_run0Rows.map Grid.ofRows
private theorem box27686_6_gram131_run0_eq : (box27686_6_gram130_left.bind (run row27686Orientation.signs 32 0xa175758385b995b885a787a375a39873b57395738573b7a8b398a38787a375a38793b78398739870a38787a38793987080a7a38787a387938073987080a7a38787a3879380739870a38787a387938073987080a7a38787a38793987080a7a3878793987080a78793907380739870974080a787a3879390738073a34140319870974087a3879390738073437170319870)) = box27686_6_gram131_run0 := by decide +kernel

private def box27686_6_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram131_run0.bind (run row27686Orientation.signs 32 0xa175758385b995b885a787a375a39873b57395738573b7a8b398a38787a375a38793b78398739870a38787a38793987080a7a38787a387938073987080a7a38787a3879380739870a38787a387938073))).map Grid.toRows)
private def box27686_6_gram131_run32 : Option (Grid 12) := box27686_6_gram131_run32Rows.map Grid.ofRows
private theorem box27686_6_gram131_run32_eq : (box27686_6_gram131_run0.bind (run row27686Orientation.signs 32 0xa175758385b995b885a787a375a39873b57395738573b7a8b398a38787a375a38793b78398739870a38787a38793987080a7a38787a387938073987080a7a38787a3879380739870a38787a387938073)) = box27686_6_gram131_run32 := by decide +kernel

private def box27686_6_gram131_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram131_run32.bind (run row27686Orientation.signs 8 0xa175758385b995b885a787a375a39873))).map Grid.toRows)
private def box27686_6_gram131_run64 : Option (Grid 12) := box27686_6_gram131_run64Rows.map Grid.ofRows
private theorem box27686_6_gram131_run64_eq : (box27686_6_gram131_run32.bind (run row27686Orientation.signs 8 0xa175758385b995b885a787a375a39873)) = box27686_6_gram131_run64 := by decide +kernel

private theorem box27686_6_gram131_run : box27686_6_gram130_left.bind (run row27686Orientation.signs 72 0xa175758385b995b885a787a375a39873b57395738573b7a8b398a38787a375a38793b78398739870a38787a38793987080a7a38787a387938073987080a7a38787a3879380739870a38787a387938073987080a7a38787a38793987080a7a3878793987080a78793907380739870974080a787a3879390738073a34140319870974087a3879390738073437170319870) = box27686_6_gram131_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0xa175758385b995b885a787a375a39873b57395738573b7a8b398a38787a375a38793b78398739870a38787a38793987080a7a38787a387938073987080a7a38787a3879380739870a38787a387938073987080a7a38787a38793987080a7a3878793987080a78793907380739870974080a787a3879390738073a34140319870974087a3879390738073437170319870 box27686_6_gram131_run0_eq (run_from_eq row27686Orientation.signs 32 8 0xa175758385b995b885a787a375a39873b57395738573b7a8b398a38787a375a38793b78398739870a38787a38793987080a7a38787a387938073987080a7a38787a3879380739870a38787a387938073 box27686_6_gram131_run32_eq (box27686_6_gram131_run64_eq))

def box27686_6_gram131 : Tree 12 := .close 72 0xa175758385b995b885a787a375a39873b57395738573b7a8b398a38787a375a38793b78398739870a38787a38793987080a7a38787a387938073987080a7a38787a3879380739870a38787a387938073987080a7a38787a38793987080a7a3878793987080a78793907380739870974080a787a3879390738073a34140319870974087a3879390738073437170319870
private theorem box27686_6_gram131_checked : box27686_6_gram131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram130_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram131_run (by decide +kernel)

private def box27686_6_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram130_right.bind (run row27686Orientation.signs 20 0x73a8a37575a3a38787a3a3878793987080a787a38793907380739870a370974087a3807375317031))).map Grid.toRows)
private def box27686_6_gram132_run0 : Option (Grid 12) := box27686_6_gram132_run0Rows.map Grid.ofRows
private theorem box27686_6_gram132_run0_eq : (box27686_6_gram130_right.bind (run row27686Orientation.signs 20 0x73a8a37575a3a38787a3a3878793987080a787a38793907380739870a370974087a3807375317031)) = box27686_6_gram132_run0 := by decide +kernel

private theorem box27686_6_gram132_run : box27686_6_gram130_right.bind (run row27686Orientation.signs 20 0x73a8a37575a3a38787a3a3878793987080a787a38793907380739870a370974087a3807375317031) = box27686_6_gram132_run0 :=
  box27686_6_gram132_run0_eq

def box27686_6_gram132 : Tree 12 := .close 20 0x73a8a37575a3a38787a3a3878793987080a787a38793907380739870a370974087a3807375317031
private theorem box27686_6_gram132_checked : box27686_6_gram132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram130_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram132_run (by decide +kernel)

def box27686_6_gram130 : Tree 12 := .split 9 0x8793987087a380a3a341a041a471a451a051 3 7 (-219439702473) box27686_6_gram131 box27686_6_gram132
private theorem box27686_6_gram130_checked : box27686_6_gram130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram128_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram130_run box27686_6_gram130_left_eq box27686_6_gram130_right_eq box27686_6_gram131_checked box27686_6_gram132_checked

def box27686_6_gram128 : Tree 12 := .split 13 0x9073974090734031974043714375a97495745073974175317031 1 10 (134486167441727) box27686_6_gram129 box27686_6_gram130
private theorem box27686_6_gram128_checked : box27686_6_gram128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram127_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram128_run box27686_6_gram128_left_eq box27686_6_gram128_right_eq box27686_6_gram129_checked box27686_6_gram130_checked

private def box27686_6_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram127_right.bind (run row27686Orientation.signs 6 0x9740a9419741403143717031))).map Grid.toRows)
private def box27686_6_gram133_run0 : Option (Grid 12) := box27686_6_gram133_run0Rows.map Grid.ofRows
private theorem box27686_6_gram133_run0_eq : (box27686_6_gram127_right.bind (run row27686Orientation.signs 6 0x9740a9419741403143717031)) = box27686_6_gram133_run0 := by decide +kernel

private theorem box27686_6_gram133_run : box27686_6_gram127_right.bind (run row27686Orientation.signs 6 0x9740a9419741403143717031) = box27686_6_gram133_run0 :=
  box27686_6_gram133_run0_eq

private def box27686_6_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram133_run0 0 0 1 10 (134486167441727) false).map Grid.toRows)
private def box27686_6_gram133_left : Option (Grid 12) := box27686_6_gram133_leftRows.map Grid.ofRows
private theorem box27686_6_gram133_left_eq : splitChild? row27686Orientation.signs box27686_6_gram133_run0 0 0 1 10 (134486167441727) false = box27686_6_gram133_left := by decide +kernel

private def box27686_6_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram133_run0 0 0 1 10 (134486167441727) true).map Grid.toRows)
private def box27686_6_gram133_right : Option (Grid 12) := box27686_6_gram133_rightRows.map Grid.ofRows
private theorem box27686_6_gram133_right_eq : splitChild? row27686Orientation.signs box27686_6_gram133_run0 0 0 1 10 (134486167441727) true = box27686_6_gram133_right := by decide +kernel

private def box27686_6_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram133_left.bind (run row27686Orientation.signs 6 0xa051a341a041504154a1a471))).map Grid.toRows)
private def box27686_6_gram134_run0 : Option (Grid 12) := box27686_6_gram134_run0Rows.map Grid.ofRows
private theorem box27686_6_gram134_run0_eq : (box27686_6_gram133_left.bind (run row27686Orientation.signs 6 0xa051a341a041504154a1a471)) = box27686_6_gram134_run0 := by decide +kernel

private theorem box27686_6_gram134_run : box27686_6_gram133_left.bind (run row27686Orientation.signs 6 0xa051a341a041504154a1a471) = box27686_6_gram134_run0 :=
  box27686_6_gram134_run0_eq

private def box27686_6_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram134_run0 0 0 3 7 (-219439702473) false).map Grid.toRows)
private def box27686_6_gram134_left : Option (Grid 12) := box27686_6_gram134_leftRows.map Grid.ofRows
private theorem box27686_6_gram134_left_eq : splitChild? row27686Orientation.signs box27686_6_gram134_run0 0 0 3 7 (-219439702473) false = box27686_6_gram134_left := by decide +kernel

private def box27686_6_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram134_run0 0 0 3 7 (-219439702473) true).map Grid.toRows)
private def box27686_6_gram134_right : Option (Grid 12) := box27686_6_gram134_rightRows.map Grid.ofRows
private theorem box27686_6_gram134_right_eq : splitChild? row27686Orientation.signs box27686_6_gram134_run0 0 0 3 7 (-219439702473) true = box27686_6_gram134_right := by decide +kernel

private def box27686_6_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram134_left.bind (run row27686Orientation.signs 21 0x73a887939840974084a787a3a341a490a94087938493a9839073807380919871974087a39173a3717031))).map Grid.toRows)
private def box27686_6_gram135_run0 : Option (Grid 12) := box27686_6_gram135_run0Rows.map Grid.ofRows
private theorem box27686_6_gram135_run0_eq : (box27686_6_gram134_left.bind (run row27686Orientation.signs 21 0x73a887939840974084a787a3a341a490a94087938493a9839073807380919871974087a39173a3717031)) = box27686_6_gram135_run0 := by decide +kernel

private theorem box27686_6_gram135_run : box27686_6_gram134_left.bind (run row27686Orientation.signs 21 0x73a887939840974084a787a3a341a490a94087938493a9839073807380919871974087a39173a3717031) = box27686_6_gram135_run0 :=
  box27686_6_gram135_run0_eq

def box27686_6_gram135 : Tree 12 := .close 21 0x73a887939840974084a787a3a341a490a94087938493a9839073807380919871974087a39173a3717031
private theorem box27686_6_gram135_checked : box27686_6_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram134_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram135_run (by decide +kernel)

private def box27686_6_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram134_right.bind (run row27686Orientation.signs 27 0x73a88793a341a4909840974084a787a387938493a983a341a490a940984084a787938493a983907380739871974087a39173a3717031))).map Grid.toRows)
private def box27686_6_gram136_run0 : Option (Grid 12) := box27686_6_gram136_run0Rows.map Grid.ofRows
private theorem box27686_6_gram136_run0_eq : (box27686_6_gram134_right.bind (run row27686Orientation.signs 27 0x73a88793a341a4909840974084a787a387938493a983a341a490a940984084a787938493a983907380739871974087a39173a3717031)) = box27686_6_gram136_run0 := by decide +kernel

private theorem box27686_6_gram136_run : box27686_6_gram134_right.bind (run row27686Orientation.signs 27 0x73a88793a341a4909840974084a787a387938493a983a341a490a940984084a787938493a983907380739871974087a39173a3717031) = box27686_6_gram136_run0 :=
  box27686_6_gram136_run0_eq

def box27686_6_gram136 : Tree 12 := .close 27 0x73a88793a341a4909840974084a787a387938493a983a341a490a940984084a787938493a983907380739871974087a39173a3717031
private theorem box27686_6_gram136_checked : box27686_6_gram136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram134_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram136_run (by decide +kernel)

def box27686_6_gram134 : Tree 12 := .split 6 0xa051a341a041504154a1a471 3 7 (-219439702473) box27686_6_gram135 box27686_6_gram136
private theorem box27686_6_gram134_checked : box27686_6_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram133_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram134_run box27686_6_gram134_left_eq box27686_6_gram134_right_eq box27686_6_gram135_checked box27686_6_gram136_checked

private def box27686_6_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram133_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471))).map Grid.toRows)
private def box27686_6_gram137_run0 : Option (Grid 12) := box27686_6_gram137_run0Rows.map Grid.ofRows
private theorem box27686_6_gram137_run0_eq : (box27686_6_gram133_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471)) = box27686_6_gram137_run0 := by decide +kernel

private theorem box27686_6_gram137_run : box27686_6_gram133_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471) = box27686_6_gram137_run0 :=
  box27686_6_gram137_run0_eq

private def box27686_6_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram137_run0 0 0 3 7 (-219439702473) false).map Grid.toRows)
private def box27686_6_gram137_left : Option (Grid 12) := box27686_6_gram137_leftRows.map Grid.ofRows
private theorem box27686_6_gram137_left_eq : splitChild? row27686Orientation.signs box27686_6_gram137_run0 0 0 3 7 (-219439702473) false = box27686_6_gram137_left := by decide +kernel

private def box27686_6_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram137_run0 0 0 3 7 (-219439702473) true).map Grid.toRows)
private def box27686_6_gram137_right : Option (Grid 12) := box27686_6_gram137_rightRows.map Grid.ofRows
private theorem box27686_6_gram137_right_eq : splitChild? row27686Orientation.signs box27686_6_gram137_run0 0 0 3 7 (-219439702473) true = box27686_6_gram137_right := by decide +kernel

private def box27686_6_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram137_left.bind (run row27686Orientation.signs 7 0x9871a0419740914087a391437031))).map Grid.toRows)
private def box27686_6_gram138_run0 : Option (Grid 12) := box27686_6_gram138_run0Rows.map Grid.ofRows
private theorem box27686_6_gram138_run0_eq : (box27686_6_gram137_left.bind (run row27686Orientation.signs 7 0x9871a0419740914087a391437031)) = box27686_6_gram138_run0 := by decide +kernel

private theorem box27686_6_gram138_run : box27686_6_gram137_left.bind (run row27686Orientation.signs 7 0x9871a0419740914087a391437031) = box27686_6_gram138_run0 :=
  box27686_6_gram138_run0_eq

private def box27686_6_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram138_run0 0 0 1 7 (-122720377213219) false).map Grid.toRows)
private def box27686_6_gram138_left : Option (Grid 12) := box27686_6_gram138_leftRows.map Grid.ofRows
private theorem box27686_6_gram138_left_eq : splitChild? row27686Orientation.signs box27686_6_gram138_run0 0 0 1 7 (-122720377213219) false = box27686_6_gram138_left := by decide +kernel

private def box27686_6_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram138_run0 0 0 1 7 (-122720377213219) true).map Grid.toRows)
private def box27686_6_gram138_right : Option (Grid 12) := box27686_6_gram138_rightRows.map Grid.ofRows
private theorem box27686_6_gram138_right_eq : splitChild? row27686Orientation.signs box27686_6_gram138_run0 0 0 1 7 (-122720377213219) true = box27686_6_gram138_right := by decide +kernel

private def box27686_6_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram138_left.bind (run row27686Orientation.signs 14 0x73a887939840974084a787a38793849390738073a471a37143717031))).map Grid.toRows)
private def box27686_6_gram139_run0 : Option (Grid 12) := box27686_6_gram139_run0Rows.map Grid.ofRows
private theorem box27686_6_gram139_run0_eq : (box27686_6_gram138_left.bind (run row27686Orientation.signs 14 0x73a887939840974084a787a38793849390738073a471a37143717031)) = box27686_6_gram139_run0 := by decide +kernel

private theorem box27686_6_gram139_run : box27686_6_gram138_left.bind (run row27686Orientation.signs 14 0x73a887939840974084a787a38793849390738073a471a37143717031) = box27686_6_gram139_run0 :=
  box27686_6_gram139_run0_eq

def box27686_6_gram139 : Tree 12 := .close 14 0x73a887939840974084a787a38793849390738073a471a37143717031
private theorem box27686_6_gram139_checked : box27686_6_gram139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram138_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram139_run (by decide +kernel)

private def box27686_6_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram138_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b762ba32b732b3a9b375b265b2a3b783b573a940b3a9b7a8b3988793a983b7839873a27352735371a04140313270a9409840974084a787a375a3879384939073807375a1a471a371537143717031))).map Grid.toRows)
private def box27686_6_gram140_run0 : Option (Grid 12) := box27686_6_gram140_run0Rows.map Grid.ofRows
private theorem box27686_6_gram140_run0_eq : (box27686_6_gram138_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b762ba32b732b3a9b375b265b2a3b783b573a940b3a9b7a8b3988793a983b7839873a27352735371a04140313270a9409840974084a787a375a3879384939073807375a1a471a371537143717031)) = box27686_6_gram140_run0 := by decide +kernel

private def box27686_6_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram140_run0.bind (run row27686Orientation.signs 10 0x52b6b2a3b573b762ba32b732b3a9b375b265b2a3))).map Grid.toRows)
private def box27686_6_gram140_run32 : Option (Grid 12) := box27686_6_gram140_run32Rows.map Grid.ofRows
private theorem box27686_6_gram140_run32_eq : (box27686_6_gram140_run0.bind (run row27686Orientation.signs 10 0x52b6b2a3b573b762ba32b732b3a9b375b265b2a3)) = box27686_6_gram140_run32 := by decide +kernel

private theorem box27686_6_gram140_run : box27686_6_gram138_right.bind (run row27686Orientation.signs 42 0x52b6b2a3b573b762ba32b732b3a9b375b265b2a3b783b573a940b3a9b7a8b3988793a983b7839873a27352735371a04140313270a9409840974084a787a375a3879384939073807375a1a471a371537143717031) = box27686_6_gram140_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x52b6b2a3b573b762ba32b732b3a9b375b265b2a3b783b573a940b3a9b7a8b3988793a983b7839873a27352735371a04140313270a9409840974084a787a375a3879384939073807375a1a471a371537143717031 box27686_6_gram140_run0_eq (box27686_6_gram140_run32_eq)

def box27686_6_gram140 : Tree 12 := .close 42 0x52b6b2a3b573b762ba32b732b3a9b375b265b2a3b783b573a940b3a9b7a8b3988793a983b7839873a27352735371a04140313270a9409840974084a787a375a3879384939073807375a1a471a371537143717031
private theorem box27686_6_gram140_checked : box27686_6_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram138_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram140_run (by decide +kernel)

def box27686_6_gram138 : Tree 12 := .split 7 0x9871a0419740914087a391437031 1 7 (-122720377213219) box27686_6_gram139 box27686_6_gram140
private theorem box27686_6_gram138_checked : box27686_6_gram138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram137_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram138_run box27686_6_gram138_left_eq box27686_6_gram138_right_eq box27686_6_gram139_checked box27686_6_gram140_checked

private def box27686_6_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram137_right.bind (run row27686Orientation.signs 21 0xb783984087938493984084a787938493984084a787938493907380739871a940974087a3917390737031))).map Grid.toRows)
private def box27686_6_gram141_run0 : Option (Grid 12) := box27686_6_gram141_run0Rows.map Grid.ofRows
private theorem box27686_6_gram141_run0_eq : (box27686_6_gram137_right.bind (run row27686Orientation.signs 21 0xb783984087938493984084a787938493984084a787938493907380739871a940974087a3917390737031)) = box27686_6_gram141_run0 := by decide +kernel

private theorem box27686_6_gram141_run : box27686_6_gram137_right.bind (run row27686Orientation.signs 21 0xb783984087938493984084a787938493984084a787938493907380739871a940974087a3917390737031) = box27686_6_gram141_run0 :=
  box27686_6_gram141_run0_eq

private def box27686_6_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram141_run0 0 0 1 7 (-122720377213219) false).map Grid.toRows)
private def box27686_6_gram141_left : Option (Grid 12) := box27686_6_gram141_leftRows.map Grid.ofRows
private theorem box27686_6_gram141_left_eq : splitChild? row27686Orientation.signs box27686_6_gram141_run0 0 0 1 7 (-122720377213219) false = box27686_6_gram141_left := by decide +kernel

private def box27686_6_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram141_run0 0 0 1 7 (-122720377213219) true).map Grid.toRows)
private def box27686_6_gram141_right : Option (Grid 12) := box27686_6_gram141_rightRows.map Grid.ofRows
private theorem box27686_6_gram141_right_eq : splitChild? row27686Orientation.signs box27686_6_gram141_run0 0 0 1 7 (-122720377213219) true = box27686_6_gram141_right := by decide +kernel

private def box27686_6_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram141_left.bind (run row27686Orientation.signs 28 0x52b6b2a3b573a27352733270b3a9b7a873a8b398a38787a38793a9839873a341a490a940974087a3a983a073907375a1a471a37143717031))).map Grid.toRows)
private def box27686_6_gram142_run0 : Option (Grid 12) := box27686_6_gram142_run0Rows.map Grid.ofRows
private theorem box27686_6_gram142_run0_eq : (box27686_6_gram141_left.bind (run row27686Orientation.signs 28 0x52b6b2a3b573a27352733270b3a9b7a873a8b398a38787a38793a9839873a341a490a940974087a3a983a073907375a1a471a37143717031)) = box27686_6_gram142_run0 := by decide +kernel

private theorem box27686_6_gram142_run : box27686_6_gram141_left.bind (run row27686Orientation.signs 28 0x52b6b2a3b573a27352733270b3a9b7a873a8b398a38787a38793a9839873a341a490a940974087a3a983a073907375a1a471a37143717031) = box27686_6_gram142_run0 :=
  box27686_6_gram142_run0_eq

def box27686_6_gram142 : Tree 12 := .close 28 0x52b6b2a3b573a27352733270b3a9b7a873a8b398a38787a38793a9839873a341a490a940974087a3a983a073907375a1a471a37143717031
private theorem box27686_6_gram142_checked : box27686_6_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram141_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram142_run (by decide +kernel)

private def box27686_6_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram141_right.bind (run row27686Orientation.signs 32 0xb265b573b253b762b562b732b532b3a952b6b265b2a3b783b573a940b3a9b7a8b39887939873a27352739073537140313270a940974097a387a3a983a073907375a1a471a37143717031))).map Grid.toRows)
private def box27686_6_gram143_run0 : Option (Grid 12) := box27686_6_gram143_run0Rows.map Grid.ofRows
private theorem box27686_6_gram143_run0_eq : (box27686_6_gram141_right.bind (run row27686Orientation.signs 32 0xb265b573b253b762b562b732b532b3a952b6b265b2a3b783b573a940b3a9b7a8b39887939873a27352739073537140313270a940974097a387a3a983a073907375a1a471a37143717031)) = box27686_6_gram143_run0 := by decide +kernel

private def box27686_6_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram143_run0.bind (run row27686Orientation.signs 5 0xb265b573b253b762b562))).map Grid.toRows)
private def box27686_6_gram143_run32 : Option (Grid 12) := box27686_6_gram143_run32Rows.map Grid.ofRows
private theorem box27686_6_gram143_run32_eq : (box27686_6_gram143_run0.bind (run row27686Orientation.signs 5 0xb265b573b253b762b562)) = box27686_6_gram143_run32 := by decide +kernel

private theorem box27686_6_gram143_run : box27686_6_gram141_right.bind (run row27686Orientation.signs 37 0xb265b573b253b762b562b732b532b3a952b6b265b2a3b783b573a940b3a9b7a8b39887939873a27352739073537140313270a940974097a387a3a983a073907375a1a471a37143717031) = box27686_6_gram143_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xb265b573b253b762b562b732b532b3a952b6b265b2a3b783b573a940b3a9b7a8b39887939873a27352739073537140313270a940974097a387a3a983a073907375a1a471a37143717031 box27686_6_gram143_run0_eq (box27686_6_gram143_run32_eq)

def box27686_6_gram143 : Tree 12 := .close 37 0xb265b573b253b762b562b732b532b3a952b6b265b2a3b783b573a940b3a9b7a8b39887939873a27352739073537140313270a940974097a387a3a983a073907375a1a471a37143717031
private theorem box27686_6_gram143_checked : box27686_6_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram141_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram143_run (by decide +kernel)

def box27686_6_gram141 : Tree 12 := .split 21 0xb783984087938493984084a787938493984084a787938493907380739871a940974087a3917390737031 1 7 (-122720377213219) box27686_6_gram142 box27686_6_gram143
private theorem box27686_6_gram141_checked : box27686_6_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram137_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram141_run box27686_6_gram141_left_eq box27686_6_gram141_right_eq box27686_6_gram142_checked box27686_6_gram143_checked

def box27686_6_gram137 : Tree 12 := .split 5 0xa051a341507375a1a471 3 7 (-219439702473) box27686_6_gram138 box27686_6_gram141
private theorem box27686_6_gram137_checked : box27686_6_gram137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram133_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram137_run box27686_6_gram137_left_eq box27686_6_gram137_right_eq box27686_6_gram138_checked box27686_6_gram141_checked

def box27686_6_gram133 : Tree 12 := .split 6 0x9740a9419741403143717031 1 10 (134486167441727) box27686_6_gram134 box27686_6_gram137
private theorem box27686_6_gram133_checked : box27686_6_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram127_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram133_run box27686_6_gram133_left_eq box27686_6_gram133_right_eq box27686_6_gram134_checked box27686_6_gram137_checked

def box27686_6_gram127 : Tree 12 := .split 0 0x0 1 7 (-134486167441727) box27686_6_gram128 box27686_6_gram133
private theorem box27686_6_gram127_checked : box27686_6_gram127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram113_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram127_run box27686_6_gram127_left_eq box27686_6_gram127_right_eq box27686_6_gram128_checked box27686_6_gram133_checked

def box27686_6_gram113 : Tree 12 := .split 4 0x437575a154a1a471 3 7 (-12295930791605) box27686_6_gram114 box27686_6_gram127
theorem box27686_6_gram113_checked : box27686_6_gram113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram112_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram113_run box27686_6_gram113_left_eq box27686_6_gram113_right_eq box27686_6_gram114_checked box27686_6_gram127_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
