module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds

/-! # Gram checks for row 12112 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_6_gram112_run : box12112_6_gram111_left.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram111_left :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram111_left

private def box12112_6_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram111_left 0 0 2 3 (47158011418269) false).map Grid.toRows)
private def box12112_6_gram112_left : Option (Grid 12) := box12112_6_gram112_leftRows.map Grid.ofRows
private theorem box12112_6_gram112_left_eq : splitChild? row12112Orientation.signs box12112_6_gram111_left 0 0 2 3 (47158011418269) false = box12112_6_gram112_left := by decide +kernel

private def box12112_6_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram111_left 0 0 2 3 (47158011418269) true).map Grid.toRows)
private def box12112_6_gram112_right : Option (Grid 12) := box12112_6_gram112_rightRows.map Grid.ofRows
private theorem box12112_6_gram112_right_eq : splitChild? row12112Orientation.signs box12112_6_gram111_left 0 0 2 3 (47158011418269) true = box12112_6_gram112_right := by decide +kernel

private def box12112_6_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram112_left.bind (run row12112Orientation.signs 3 0x728386322130))).map Grid.toRows)
private def box12112_6_gram113_run0 : Option (Grid 12) := box12112_6_gram113_run0Rows.map Grid.ofRows
private theorem box12112_6_gram113_run0_eq : (box12112_6_gram112_left.bind (run row12112Orientation.signs 3 0x728386322130)) = box12112_6_gram113_run0 := by decide +kernel

private theorem box12112_6_gram113_run : box12112_6_gram112_left.bind (run row12112Orientation.signs 3 0x728386322130) = box12112_6_gram113_run0 :=
  box12112_6_gram113_run0_eq

private def box12112_6_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram113_run0 0 0 3 6 (-12295930791605) false).map Grid.toRows)
private def box12112_6_gram113_left : Option (Grid 12) := box12112_6_gram113_leftRows.map Grid.ofRows
private theorem box12112_6_gram113_left_eq : splitChild? row12112Orientation.signs box12112_6_gram113_run0 0 0 3 6 (-12295930791605) false = box12112_6_gram113_left := by decide +kernel

private def box12112_6_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram113_run0 0 0 3 6 (-12295930791605) true).map Grid.toRows)
private def box12112_6_gram113_right : Option (Grid 12) := box12112_6_gram113_rightRows.map Grid.ofRows
private theorem box12112_6_gram113_right_eq : splitChild? row12112Orientation.signs box12112_6_gram113_run0 0 0 3 6 (-12295930791605) true = box12112_6_gram113_right := by decide +kernel

private def box12112_6_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram113_left.bind (run row12112Orientation.signs 6 0x756376838673726386326532))).map Grid.toRows)
private def box12112_6_gram114_run0 : Option (Grid 12) := box12112_6_gram114_run0Rows.map Grid.ofRows
private theorem box12112_6_gram114_run0_eq : (box12112_6_gram113_left.bind (run row12112Orientation.signs 6 0x756376838673726386326532)) = box12112_6_gram114_run0 := by decide +kernel

private theorem box12112_6_gram114_run : box12112_6_gram113_left.bind (run row12112Orientation.signs 6 0x756376838673726386326532) = box12112_6_gram114_run0 :=
  box12112_6_gram114_run0_eq

private def box12112_6_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram114_run0 0 0 2 8 (-181549328355761) false).map Grid.toRows)
private def box12112_6_gram114_left : Option (Grid 12) := box12112_6_gram114_leftRows.map Grid.ofRows
private theorem box12112_6_gram114_left_eq : splitChild? row12112Orientation.signs box12112_6_gram114_run0 0 0 2 8 (-181549328355761) false = box12112_6_gram114_left := by decide +kernel

private def box12112_6_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram114_run0 0 0 2 8 (-181549328355761) true).map Grid.toRows)
private def box12112_6_gram114_right : Option (Grid 12) := box12112_6_gram114_rightRows.map Grid.ofRows
private theorem box12112_6_gram114_right_eq : splitChild? row12112Orientation.signs box12112_6_gram114_run0 0 0 2 8 (-181549328355761) true = box12112_6_gram114_right := by decide +kernel

private def box12112_6_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram114_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_6_gram115_run0 : Option (Grid 12) := box12112_6_gram115_run0Rows.map Grid.ofRows
private theorem box12112_6_gram115_run0_eq : (box12112_6_gram114_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_6_gram115_run0 := by decide +kernel

private theorem box12112_6_gram115_run : box12112_6_gram114_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_6_gram115_run0 :=
  box12112_6_gram115_run0_eq

def box12112_6_gram115 : Tree 12 := .close 1 0x8120
private theorem box12112_6_gram115_checked : box12112_6_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram114_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram115_run (by decide +kernel)

private def box12112_6_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram114_right.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_6_gram116_run0 : Option (Grid 12) := box12112_6_gram116_run0Rows.map Grid.ofRows
private theorem box12112_6_gram116_run0_eq : (box12112_6_gram114_right.bind (run row12112Orientation.signs 1 0xa285)) = box12112_6_gram116_run0 := by decide +kernel

private theorem box12112_6_gram116_run : box12112_6_gram114_right.bind (run row12112Orientation.signs 1 0xa285) = box12112_6_gram116_run0 :=
  box12112_6_gram116_run0_eq

private def box12112_6_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram116_run0 0 0 2 3 (31993138287455) false).map Grid.toRows)
private def box12112_6_gram116_left : Option (Grid 12) := box12112_6_gram116_leftRows.map Grid.ofRows
private theorem box12112_6_gram116_left_eq : splitChild? row12112Orientation.signs box12112_6_gram116_run0 0 0 2 3 (31993138287455) false = box12112_6_gram116_left := by decide +kernel

private def box12112_6_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram116_run0 0 0 2 3 (31993138287455) true).map Grid.toRows)
private def box12112_6_gram116_right : Option (Grid 12) := box12112_6_gram116_rightRows.map Grid.ofRows
private theorem box12112_6_gram116_right_eq : splitChild? row12112Orientation.signs box12112_6_gram116_run0 0 0 2 3 (31993138287455) true = box12112_6_gram116_right := by decide +kernel

private def box12112_6_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram116_left.bind (run row12112Orientation.signs 6 0x728572835162863275322130))).map Grid.toRows)
private def box12112_6_gram117_run0 : Option (Grid 12) := box12112_6_gram117_run0Rows.map Grid.ofRows
private theorem box12112_6_gram117_run0_eq : (box12112_6_gram116_left.bind (run row12112Orientation.signs 6 0x728572835162863275322130)) = box12112_6_gram117_run0 := by decide +kernel

private theorem box12112_6_gram117_run : box12112_6_gram116_left.bind (run row12112Orientation.signs 6 0x728572835162863275322130) = box12112_6_gram117_run0 :=
  box12112_6_gram117_run0_eq

private def box12112_6_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram117_run0 0 0 3 6 (-24372421880738) false).map Grid.toRows)
private def box12112_6_gram117_left : Option (Grid 12) := box12112_6_gram117_leftRows.map Grid.ofRows
private theorem box12112_6_gram117_left_eq : splitChild? row12112Orientation.signs box12112_6_gram117_run0 0 0 3 6 (-24372421880738) false = box12112_6_gram117_left := by decide +kernel

private def box12112_6_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram117_run0 0 0 3 6 (-24372421880738) true).map Grid.toRows)
private def box12112_6_gram117_right : Option (Grid 12) := box12112_6_gram117_rightRows.map Grid.ofRows
private theorem box12112_6_gram117_right_eq : splitChild? row12112Orientation.signs box12112_6_gram117_run0 0 0 3 6 (-24372421880738) true = box12112_6_gram117_right := by decide +kernel

private def box12112_6_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram117_left.bind (run row12112Orientation.signs 3 0x516365326132))).map Grid.toRows)
private def box12112_6_gram118_run0 : Option (Grid 12) := box12112_6_gram118_run0Rows.map Grid.ofRows
private theorem box12112_6_gram118_run0_eq : (box12112_6_gram117_left.bind (run row12112Orientation.signs 3 0x516365326132)) = box12112_6_gram118_run0 := by decide +kernel

private theorem box12112_6_gram118_run : box12112_6_gram117_left.bind (run row12112Orientation.signs 3 0x516365326132) = box12112_6_gram118_run0 :=
  box12112_6_gram118_run0_eq

private def box12112_6_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram118_run0 0 0 2 8 (-169783538127253) false).map Grid.toRows)
private def box12112_6_gram118_left : Option (Grid 12) := box12112_6_gram118_leftRows.map Grid.ofRows
private theorem box12112_6_gram118_left_eq : splitChild? row12112Orientation.signs box12112_6_gram118_run0 0 0 2 8 (-169783538127253) false = box12112_6_gram118_left := by decide +kernel

private def box12112_6_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram118_run0 0 0 2 8 (-169783538127253) true).map Grid.toRows)
private def box12112_6_gram118_right : Option (Grid 12) := box12112_6_gram118_rightRows.map Grid.ofRows
private theorem box12112_6_gram118_right_eq : splitChild? row12112Orientation.signs box12112_6_gram118_run0 0 0 2 8 (-169783538127253) true = box12112_6_gram118_right := by decide +kernel

private def box12112_6_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram118_left.bind (run row12112Orientation.signs 22 0x4031431043989365a19495829271403143989176936595827132927172859172753292867683728386528632))).map Grid.toRows)
private def box12112_6_gram119_run0 : Option (Grid 12) := box12112_6_gram119_run0Rows.map Grid.ofRows
private theorem box12112_6_gram119_run0_eq : (box12112_6_gram118_left.bind (run row12112Orientation.signs 22 0x4031431043989365a19495829271403143989176936595827132927172859172753292867683728386528632)) = box12112_6_gram119_run0 := by decide +kernel

private theorem box12112_6_gram119_run : box12112_6_gram118_left.bind (run row12112Orientation.signs 22 0x4031431043989365a19495829271403143989176936595827132927172859172753292867683728386528632) = box12112_6_gram119_run0 :=
  box12112_6_gram119_run0_eq

private def box12112_6_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram119_run0 0 0 2 3 (24410701722048) false).map Grid.toRows)
private def box12112_6_gram119_left : Option (Grid 12) := box12112_6_gram119_leftRows.map Grid.ofRows
private theorem box12112_6_gram119_left_eq : splitChild? row12112Orientation.signs box12112_6_gram119_run0 0 0 2 3 (24410701722048) false = box12112_6_gram119_left := by decide +kernel

private def box12112_6_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram119_run0 0 0 2 3 (24410701722048) true).map Grid.toRows)
private def box12112_6_gram119_right : Option (Grid 12) := box12112_6_gram119_rightRows.map Grid.ofRows
private theorem box12112_6_gram119_right_eq : splitChild? row12112Orientation.signs box12112_6_gram119_run0 0 0 2 3 (24410701722048) true = box12112_6_gram119_right := by decide +kernel

private def box12112_6_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram119_left.bind (run row12112Orientation.signs 32 0x72a4a76474834263a653a253a342a632743264327691a251a341423143214398a3b76197b376917676957285936584934293748342635163216364539582b372a1729362763275326532713292714361a721431042104398619792869176769572859365978376837283b263958253828652863275326532713261329271403121304310))).map Grid.toRows)
private def box12112_6_gram120_run0 : Option (Grid 12) := box12112_6_gram120_run0Rows.map Grid.ofRows
private theorem box12112_6_gram120_run0_eq : (box12112_6_gram119_left.bind (run row12112Orientation.signs 32 0x72a4a76474834263a653a253a342a632743264327691a251a341423143214398a3b76197b376917676957285936584934293748342635163216364539582b372a1729362763275326532713292714361a721431042104398619792869176769572859365978376837283b263958253828652863275326532713261329271403121304310)) = box12112_6_gram120_run0 := by decide +kernel

private def box12112_6_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram120_run0.bind (run row12112Orientation.signs 32 0x72a4a76474834263a653a253a342a632743264327691a251a341423143214398a3b76197b376917676957285936584934293748342635163216364539582b372a1729362))).map Grid.toRows)
private def box12112_6_gram120_run32 : Option (Grid 12) := box12112_6_gram120_run32Rows.map Grid.ofRows
private theorem box12112_6_gram120_run32_eq : (box12112_6_gram120_run0.bind (run row12112Orientation.signs 32 0x72a4a76474834263a653a253a342a632743264327691a251a341423143214398a3b76197b376917676957285936584934293748342635163216364539582b372a1729362)) = box12112_6_gram120_run32 := by decide +kernel

private def box12112_6_gram120_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram120_run32.bind (run row12112Orientation.signs 2 0x72a4a764))).map Grid.toRows)
private def box12112_6_gram120_run64 : Option (Grid 12) := box12112_6_gram120_run64Rows.map Grid.ofRows
private theorem box12112_6_gram120_run64_eq : (box12112_6_gram120_run32.bind (run row12112Orientation.signs 2 0x72a4a764)) = box12112_6_gram120_run64 := by decide +kernel

private theorem box12112_6_gram120_run : box12112_6_gram119_left.bind (run row12112Orientation.signs 66 0x72a4a76474834263a653a253a342a632743264327691a251a341423143214398a3b76197b376917676957285936584934293748342635163216364539582b372a1729362763275326532713292714361a721431042104398619792869176769572859365978376837283b263958253828652863275326532713261329271403121304310) = box12112_6_gram120_run64 :=
  run_from_eq row12112Orientation.signs 32 34 0x72a4a76474834263a653a253a342a632743264327691a251a341423143214398a3b76197b376917676957285936584934293748342635163216364539582b372a1729362763275326532713292714361a721431042104398619792869176769572859365978376837283b263958253828652863275326532713261329271403121304310 box12112_6_gram120_run0_eq (run_from_eq row12112Orientation.signs 32 2 0x72a4a76474834263a653a253a342a632743264327691a251a341423143214398a3b76197b376917676957285936584934293748342635163216364539582b372a1729362 box12112_6_gram120_run32_eq (box12112_6_gram120_run64_eq))

def box12112_6_gram120 : Tree 12 := .close 66 0x72a4a76474834263a653a253a342a632743264327691a251a341423143214398a3b76197b376917676957285936584934293748342635163216364539582b372a1729362763275326532713292714361a721431042104398619792869176769572859365978376837283b263958253828652863275326532713261329271403121304310
private theorem box12112_6_gram120_checked : box12112_6_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram119_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram120_run (by decide +kernel)

private def box12112_6_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram119_right.bind (run row12112Orientation.signs 6 0x928692638692863292712130))).map Grid.toRows)
private def box12112_6_gram121_run0 : Option (Grid 12) := box12112_6_gram121_run0Rows.map Grid.ofRows
private theorem box12112_6_gram121_run0_eq : (box12112_6_gram119_right.bind (run row12112Orientation.signs 6 0x928692638692863292712130)) = box12112_6_gram121_run0 := by decide +kernel

private theorem box12112_6_gram121_run : box12112_6_gram119_right.bind (run row12112Orientation.signs 6 0x928692638692863292712130) = box12112_6_gram121_run0 :=
  box12112_6_gram121_run0_eq

def box12112_6_gram121 : Tree 12 := .close 6 0x928692638692863292712130
private theorem box12112_6_gram121_checked : box12112_6_gram121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram119_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram121_run (by decide +kernel)

def box12112_6_gram119 : Tree 12 := .split 22 0x4031431043989365a19495829271403143989176936595827132927172859172753292867683728386528632 2 3 (24410701722048) box12112_6_gram120 box12112_6_gram121
private theorem box12112_6_gram119_checked : box12112_6_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram118_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram119_run box12112_6_gram119_left_eq box12112_6_gram119_right_eq box12112_6_gram120_checked box12112_6_gram121_checked

private def box12112_6_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram118_right.bind (run row12112Orientation.signs 3 0xa28572858652))).map Grid.toRows)
private def box12112_6_gram122_run0 : Option (Grid 12) := box12112_6_gram122_run0Rows.map Grid.ofRows
private theorem box12112_6_gram122_run0_eq : (box12112_6_gram118_right.bind (run row12112Orientation.signs 3 0xa28572858652)) = box12112_6_gram122_run0 := by decide +kernel

private theorem box12112_6_gram122_run : box12112_6_gram118_right.bind (run row12112Orientation.signs 3 0xa28572858652) = box12112_6_gram122_run0 :=
  box12112_6_gram122_run0_eq

private def box12112_6_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram122_run0 0 0 2 3 (24410701722048) false).map Grid.toRows)
private def box12112_6_gram122_left : Option (Grid 12) := box12112_6_gram122_leftRows.map Grid.ofRows
private theorem box12112_6_gram122_left_eq : splitChild? row12112Orientation.signs box12112_6_gram122_run0 0 0 2 3 (24410701722048) false = box12112_6_gram122_left := by decide +kernel

private def box12112_6_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram122_run0 0 0 2 3 (24410701722048) true).map Grid.toRows)
private def box12112_6_gram122_right : Option (Grid 12) := box12112_6_gram122_rightRows.map Grid.ofRows
private theorem box12112_6_gram122_right_eq : splitChild? row12112Orientation.signs box12112_6_gram122_run0 0 0 2 3 (24410701722048) true = box12112_6_gram122_right := by decide +kernel

private def box12112_6_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram122_left.bind (run row12112Orientation.signs 31 0x51baa1b8a8b5b1a5b563b163b372b871b1a5a194b873b563b263b372b172a1729172813271329286b276b165768372838163516386326532613251322130))).map Grid.toRows)
private def box12112_6_gram123_run0 : Option (Grid 12) := box12112_6_gram123_run0Rows.map Grid.ofRows
private theorem box12112_6_gram123_run0_eq : (box12112_6_gram122_left.bind (run row12112Orientation.signs 31 0x51baa1b8a8b5b1a5b563b163b372b871b1a5a194b873b563b263b372b172a1729172813271329286b276b165768372838163516386326532613251322130)) = box12112_6_gram123_run0 := by decide +kernel

private theorem box12112_6_gram123_run : box12112_6_gram122_left.bind (run row12112Orientation.signs 31 0x51baa1b8a8b5b1a5b563b163b372b871b1a5a194b873b563b263b372b172a1729172813271329286b276b165768372838163516386326532613251322130) = box12112_6_gram123_run0 :=
  box12112_6_gram123_run0_eq

def box12112_6_gram123 : Tree 12 := .close 31 0x51baa1b8a8b5b1a5b563b163b372b871b1a5a194b873b563b263b372b172a1729172813271329286b276b165768372838163516386326532613251322130
private theorem box12112_6_gram123_checked : box12112_6_gram123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram122_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram123_run (by decide +kernel)

private def box12112_6_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram122_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130))).map Grid.toRows)
private def box12112_6_gram124_run0 : Option (Grid 12) := box12112_6_gram124_run0Rows.map Grid.ofRows
private theorem box12112_6_gram124_run0_eq : (box12112_6_gram122_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130)) = box12112_6_gram124_run0 := by decide +kernel

private theorem box12112_6_gram124_run : box12112_6_gram122_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130) = box12112_6_gram124_run0 :=
  box12112_6_gram124_run0_eq

def box12112_6_gram124 : Tree 12 := .close 7 0x8296928692639362863292712130
private theorem box12112_6_gram124_checked : box12112_6_gram124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram122_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram124_run (by decide +kernel)

def box12112_6_gram122 : Tree 12 := .split 3 0xa28572858652 2 3 (24410701722048) box12112_6_gram123 box12112_6_gram124
private theorem box12112_6_gram122_checked : box12112_6_gram122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram118_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram122_run box12112_6_gram122_left_eq box12112_6_gram122_right_eq box12112_6_gram123_checked box12112_6_gram124_checked

def box12112_6_gram118 : Tree 12 := .split 3 0x516365326132 2 8 (-169783538127253) box12112_6_gram119 box12112_6_gram122
private theorem box12112_6_gram118_checked : box12112_6_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram117_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram118_run box12112_6_gram118_left_eq box12112_6_gram118_right_eq box12112_6_gram119_checked box12112_6_gram122_checked

private def box12112_6_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram117_right.bind (run row12112Orientation.signs 3 0x516365326132))).map Grid.toRows)
private def box12112_6_gram125_run0 : Option (Grid 12) := box12112_6_gram125_run0Rows.map Grid.ofRows
private theorem box12112_6_gram125_run0_eq : (box12112_6_gram117_right.bind (run row12112Orientation.signs 3 0x516365326132)) = box12112_6_gram125_run0 := by decide +kernel

private theorem box12112_6_gram125_run : box12112_6_gram117_right.bind (run row12112Orientation.signs 3 0x516365326132) = box12112_6_gram125_run0 :=
  box12112_6_gram125_run0_eq

private def box12112_6_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram125_run0 0 0 2 8 (-169783538127253) false).map Grid.toRows)
private def box12112_6_gram125_left : Option (Grid 12) := box12112_6_gram125_leftRows.map Grid.ofRows
private theorem box12112_6_gram125_left_eq : splitChild? row12112Orientation.signs box12112_6_gram125_run0 0 0 2 8 (-169783538127253) false = box12112_6_gram125_left := by decide +kernel

private def box12112_6_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram125_run0 0 0 2 8 (-169783538127253) true).map Grid.toRows)
private def box12112_6_gram125_right : Option (Grid 12) := box12112_6_gram125_rightRows.map Grid.ofRows
private theorem box12112_6_gram125_right_eq : splitChild? row12112Orientation.signs box12112_6_gram125_run0 0 0 2 8 (-169783538127253) true = box12112_6_gram125_right := by decide +kernel

private def box12112_6_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram125_left.bind (run row12112Orientation.signs 32 0xa285a19497839183b263b372a172a8b5a2859365b563b2639582b372b8329271a8b59183b863b563b263b372b263b372b263b372b263b37272859365b263b372b2639582b372753271327285b165b2639271b37676327532728575329286768372838163508286528632))).map Grid.toRows)
private def box12112_6_gram126_run0 : Option (Grid 12) := box12112_6_gram126_run0Rows.map Grid.ofRows
private theorem box12112_6_gram126_run0_eq : (box12112_6_gram125_left.bind (run row12112Orientation.signs 32 0xa285a19497839183b263b372a172a8b5a2859365b563b2639582b372b8329271a8b59183b863b563b263b372b263b372b263b372b263b37272859365b263b372b2639582b372753271327285b165b2639271b37676327532728575329286768372838163508286528632)) = box12112_6_gram126_run0 := by decide +kernel

private def box12112_6_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram126_run0.bind (run row12112Orientation.signs 21 0xa285a19497839183b263b372a172a8b5a2859365b563b2639582b372b8329271a8b59183b863b563b263))).map Grid.toRows)
private def box12112_6_gram126_run32 : Option (Grid 12) := box12112_6_gram126_run32Rows.map Grid.ofRows
private theorem box12112_6_gram126_run32_eq : (box12112_6_gram126_run0.bind (run row12112Orientation.signs 21 0xa285a19497839183b263b372a172a8b5a2859365b563b2639582b372b8329271a8b59183b863b563b263)) = box12112_6_gram126_run32 := by decide +kernel

private theorem box12112_6_gram126_run : box12112_6_gram125_left.bind (run row12112Orientation.signs 53 0xa285a19497839183b263b372a172a8b5a2859365b563b2639582b372b8329271a8b59183b863b563b263b372b263b372b263b372b263b37272859365b263b372b2639582b372753271327285b165b2639271b37676327532728575329286768372838163508286528632) = box12112_6_gram126_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0xa285a19497839183b263b372a172a8b5a2859365b563b2639582b372b8329271a8b59183b863b563b263b372b263b372b263b372b263b37272859365b263b372b2639582b372753271327285b165b2639271b37676327532728575329286768372838163508286528632 box12112_6_gram126_run0_eq (box12112_6_gram126_run32_eq)

private def box12112_6_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram126_run32 0 0 2 3 (24410701722048) false).map Grid.toRows)
private def box12112_6_gram126_left : Option (Grid 12) := box12112_6_gram126_leftRows.map Grid.ofRows
private theorem box12112_6_gram126_left_eq : splitChild? row12112Orientation.signs box12112_6_gram126_run32 0 0 2 3 (24410701722048) false = box12112_6_gram126_left := by decide +kernel

private def box12112_6_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram126_run32 0 0 2 3 (24410701722048) true).map Grid.toRows)
private def box12112_6_gram126_right : Option (Grid 12) := box12112_6_gram126_rightRows.map Grid.ofRows
private theorem box12112_6_gram126_right_eq : splitChild? row12112Orientation.signs box12112_6_gram126_run32 0 0 2 3 (24410701722048) true = box12112_6_gram126_right := by decide +kernel

private def box12112_6_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram126_left.bind (run row12112Orientation.signs 32 0xb1a2a152b132a2b1a251a15051baa0b8a0b7a8b5b1a5a1949183b563b2635163b0635382b372a17293625062b8326532b1328132713261325132b0328032703260329271a7212130))).map Grid.toRows)
private def box12112_6_gram127_run0 : Option (Grid 12) := box12112_6_gram127_run0Rows.map Grid.ofRows
private theorem box12112_6_gram127_run0_eq : (box12112_6_gram126_left.bind (run row12112Orientation.signs 32 0xb1a2a152b132a2b1a251a15051baa0b8a0b7a8b5b1a5a1949183b563b2635163b0635382b372a17293625062b8326532b1328132713261325132b0328032703260329271a7212130)) = box12112_6_gram127_run0 := by decide +kernel

private def box12112_6_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram127_run0.bind (run row12112Orientation.signs 4 0xb1a2a152b132a2b1))).map Grid.toRows)
private def box12112_6_gram127_run32 : Option (Grid 12) := box12112_6_gram127_run32Rows.map Grid.ofRows
private theorem box12112_6_gram127_run32_eq : (box12112_6_gram127_run0.bind (run row12112Orientation.signs 4 0xb1a2a152b132a2b1)) = box12112_6_gram127_run32 := by decide +kernel

private theorem box12112_6_gram127_run : box12112_6_gram126_left.bind (run row12112Orientation.signs 36 0xb1a2a152b132a2b1a251a15051baa0b8a0b7a8b5b1a5a1949183b563b2635163b0635382b372a17293625062b8326532b1328132713261325132b0328032703260329271a7212130) = box12112_6_gram127_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a2a152b132a2b1a251a15051baa0b8a0b7a8b5b1a5a1949183b563b2635163b0635382b372a17293625062b8326532b1328132713261325132b0328032703260329271a7212130 box12112_6_gram127_run0_eq (box12112_6_gram127_run32_eq)

def box12112_6_gram127 : Tree 12 := .close 36 0xb1a2a152b132a2b1a251a15051baa0b8a0b7a8b5b1a5a1949183b563b2635163b0635382b372a17293625062b8326532b1328132713261325132b0328032703260329271a7212130
private theorem box12112_6_gram127_checked : box12112_6_gram127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram126_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram127_run (by decide +kernel)

private def box12112_6_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram126_right.bind (run row12112Orientation.signs 7 0xb1a5a1949183b132813251322130))).map Grid.toRows)
private def box12112_6_gram128_run0 : Option (Grid 12) := box12112_6_gram128_run0Rows.map Grid.ofRows
private theorem box12112_6_gram128_run0_eq : (box12112_6_gram126_right.bind (run row12112Orientation.signs 7 0xb1a5a1949183b132813251322130)) = box12112_6_gram128_run0 := by decide +kernel

private theorem box12112_6_gram128_run : box12112_6_gram126_right.bind (run row12112Orientation.signs 7 0xb1a5a1949183b132813251322130) = box12112_6_gram128_run0 :=
  box12112_6_gram128_run0_eq

def box12112_6_gram128 : Tree 12 := .close 7 0xb1a5a1949183b132813251322130
private theorem box12112_6_gram128_checked : box12112_6_gram128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram126_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram128_run (by decide +kernel)

def box12112_6_gram126 : Tree 12 := .split 53 0xa285a19497839183b263b372a172a8b5a2859365b563b2639582b372b8329271a8b59183b863b563b263b372b263b372b263b372b263b37272859365b263b372b2639582b372753271327285b165b2639271b37676327532728575329286768372838163508286528632 2 3 (24410701722048) box12112_6_gram127 box12112_6_gram128
private theorem box12112_6_gram126_checked : box12112_6_gram126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram125_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram126_run box12112_6_gram126_left_eq box12112_6_gram126_right_eq box12112_6_gram127_checked box12112_6_gram128_checked

private def box12112_6_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram125_right.bind (run row12112Orientation.signs 26 0xa8b5b873b563b263b372b263b372b263b372b263b372b263b372b263b3727285b165b263b3767632753272857532728576838652))).map Grid.toRows)
private def box12112_6_gram129_run0 : Option (Grid 12) := box12112_6_gram129_run0Rows.map Grid.ofRows
private theorem box12112_6_gram129_run0_eq : (box12112_6_gram125_right.bind (run row12112Orientation.signs 26 0xa8b5b873b563b263b372b263b372b263b372b263b372b263b372b263b3727285b165b263b3767632753272857532728576838652)) = box12112_6_gram129_run0 := by decide +kernel

private theorem box12112_6_gram129_run : box12112_6_gram125_right.bind (run row12112Orientation.signs 26 0xa8b5b873b563b263b372b263b372b263b372b263b372b263b372b263b3727285b165b263b3767632753272857532728576838652) = box12112_6_gram129_run0 :=
  box12112_6_gram129_run0_eq

private def box12112_6_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram129_run0 0 0 2 3 (24410701722048) false).map Grid.toRows)
private def box12112_6_gram129_left : Option (Grid 12) := box12112_6_gram129_leftRows.map Grid.ofRows
private theorem box12112_6_gram129_left_eq : splitChild? row12112Orientation.signs box12112_6_gram129_run0 0 0 2 3 (24410701722048) false = box12112_6_gram129_left := by decide +kernel

private def box12112_6_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram129_run0 0 0 2 3 (24410701722048) true).map Grid.toRows)
private def box12112_6_gram129_right : Option (Grid 12) := box12112_6_gram129_rightRows.map Grid.ofRows
private theorem box12112_6_gram129_right_eq : splitChild? row12112Orientation.signs box12112_6_gram129_run0 0 0 2 3 (24410701722048) true = box12112_6_gram129_right := by decide +kernel

private def box12112_6_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram129_left.bind (run row12112Orientation.signs 30 0x51baa1b8a8b5b1a4a194b873b563b372a1729172b432b132813271324251421054ba9286a7b5a2857283b563b26381635163b3728632653261322130))).map Grid.toRows)
private def box12112_6_gram130_run0 : Option (Grid 12) := box12112_6_gram130_run0Rows.map Grid.ofRows
private theorem box12112_6_gram130_run0_eq : (box12112_6_gram129_left.bind (run row12112Orientation.signs 30 0x51baa1b8a8b5b1a4a194b873b563b372a1729172b432b132813271324251421054ba9286a7b5a2857283b563b26381635163b3728632653261322130)) = box12112_6_gram130_run0 := by decide +kernel

private theorem box12112_6_gram130_run : box12112_6_gram129_left.bind (run row12112Orientation.signs 30 0x51baa1b8a8b5b1a4a194b873b563b372a1729172b432b132813271324251421054ba9286a7b5a2857283b563b26381635163b3728632653261322130) = box12112_6_gram130_run0 :=
  box12112_6_gram130_run0_eq

def box12112_6_gram130 : Tree 12 := .close 30 0x51baa1b8a8b5b1a4a194b873b563b372a1729172b432b132813271324251421054ba9286a7b5a2857283b563b26381635163b3728632653261322130
private theorem box12112_6_gram130_checked : box12112_6_gram130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram129_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram130_run (by decide +kernel)

private def box12112_6_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram129_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130))).map Grid.toRows)
private def box12112_6_gram131_run0 : Option (Grid 12) := box12112_6_gram131_run0Rows.map Grid.ofRows
private theorem box12112_6_gram131_run0_eq : (box12112_6_gram129_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130)) = box12112_6_gram131_run0 := by decide +kernel

private theorem box12112_6_gram131_run : box12112_6_gram129_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130) = box12112_6_gram131_run0 :=
  box12112_6_gram131_run0_eq

def box12112_6_gram131 : Tree 12 := .close 9 0xb1a5a19491839362b1328132513292712130
private theorem box12112_6_gram131_checked : box12112_6_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram129_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram131_run (by decide +kernel)

def box12112_6_gram129 : Tree 12 := .split 26 0xa8b5b873b563b263b372b263b372b263b372b263b372b263b372b263b3727285b165b263b3767632753272857532728576838652 2 3 (24410701722048) box12112_6_gram130 box12112_6_gram131
private theorem box12112_6_gram129_checked : box12112_6_gram129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram125_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram129_run box12112_6_gram129_left_eq box12112_6_gram129_right_eq box12112_6_gram130_checked box12112_6_gram131_checked

def box12112_6_gram125 : Tree 12 := .split 3 0x516365326132 2 8 (-169783538127253) box12112_6_gram126 box12112_6_gram129
private theorem box12112_6_gram125_checked : box12112_6_gram125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram117_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram125_run box12112_6_gram125_left_eq box12112_6_gram125_right_eq box12112_6_gram126_checked box12112_6_gram129_checked

def box12112_6_gram117 : Tree 12 := .split 6 0x728572835162863275322130 3 6 (-24372421880738) box12112_6_gram118 box12112_6_gram125
private theorem box12112_6_gram117_checked : box12112_6_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram116_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram117_run box12112_6_gram117_left_eq box12112_6_gram117_right_eq box12112_6_gram118_checked box12112_6_gram125_checked

private def box12112_6_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram116_right.bind (run row12112Orientation.signs 27 0x618484638163645365328691849143618621632161988196867381525132769143916198819391839362516286328132613292712130))).map Grid.toRows)
private def box12112_6_gram132_run0 : Option (Grid 12) := box12112_6_gram132_run0Rows.map Grid.ofRows
private theorem box12112_6_gram132_run0_eq : (box12112_6_gram116_right.bind (run row12112Orientation.signs 27 0x618484638163645365328691849143618621632161988196867381525132769143916198819391839362516286328132613292712130)) = box12112_6_gram132_run0 := by decide +kernel

private theorem box12112_6_gram132_run : box12112_6_gram116_right.bind (run row12112Orientation.signs 27 0x618484638163645365328691849143618621632161988196867381525132769143916198819391839362516286328132613292712130) = box12112_6_gram132_run0 :=
  box12112_6_gram132_run0_eq

def box12112_6_gram132 : Tree 12 := .close 27 0x618484638163645365328691849143618621632161988196867381525132769143916198819391839362516286328132613292712130
private theorem box12112_6_gram132_checked : box12112_6_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram116_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram132_run (by decide +kernel)

def box12112_6_gram116 : Tree 12 := .split 1 0xa285 2 3 (31993138287455) box12112_6_gram117 box12112_6_gram132
private theorem box12112_6_gram116_checked : box12112_6_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram114_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram116_run box12112_6_gram116_left_eq box12112_6_gram116_right_eq box12112_6_gram117_checked box12112_6_gram132_checked

def box12112_6_gram114 : Tree 12 := .split 6 0x756376838673726386326532 2 8 (-181549328355761) box12112_6_gram115 box12112_6_gram116
private theorem box12112_6_gram114_checked : box12112_6_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram113_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram114_run box12112_6_gram114_left_eq box12112_6_gram114_right_eq box12112_6_gram115_checked box12112_6_gram116_checked

private def box12112_6_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram113_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132))).map Grid.toRows)
private def box12112_6_gram133_run0 : Option (Grid 12) := box12112_6_gram133_run0Rows.map Grid.ofRows
private theorem box12112_6_gram133_run0_eq : (box12112_6_gram113_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132)) = box12112_6_gram133_run0 := by decide +kernel

private theorem box12112_6_gram133_run : box12112_6_gram113_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132) = box12112_6_gram133_run0 :=
  box12112_6_gram133_run0_eq

private def box12112_6_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram133_run0 0 0 2 8 (-181549328355761) false).map Grid.toRows)
private def box12112_6_gram133_left : Option (Grid 12) := box12112_6_gram133_leftRows.map Grid.ofRows
private theorem box12112_6_gram133_left_eq : splitChild? row12112Orientation.signs box12112_6_gram133_run0 0 0 2 8 (-181549328355761) false = box12112_6_gram133_left := by decide +kernel

private def box12112_6_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram133_run0 0 0 2 8 (-181549328355761) true).map Grid.toRows)
private def box12112_6_gram133_right : Option (Grid 12) := box12112_6_gram133_rightRows.map Grid.ofRows
private theorem box12112_6_gram133_right_eq : splitChild? row12112Orientation.signs box12112_6_gram133_run0 0 0 2 8 (-181549328355761) true = box12112_6_gram133_right := by decide +kernel

private def box12112_6_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram133_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_6_gram134_run0 : Option (Grid 12) := box12112_6_gram134_run0Rows.map Grid.ofRows
private theorem box12112_6_gram134_run0_eq : (box12112_6_gram133_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_6_gram134_run0 := by decide +kernel

private theorem box12112_6_gram134_run : box12112_6_gram133_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_6_gram134_run0 :=
  box12112_6_gram134_run0_eq

def box12112_6_gram134 : Tree 12 := .close 1 0x8120
private theorem box12112_6_gram134_checked : box12112_6_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram133_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram134_run (by decide +kernel)

private def box12112_6_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram133_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_6_gram135_run0 : Option (Grid 12) := box12112_6_gram135_run0Rows.map Grid.ofRows
private theorem box12112_6_gram135_run0_eq : (box12112_6_gram133_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_6_gram135_run0 := by decide +kernel

private theorem box12112_6_gram135_run : box12112_6_gram133_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_6_gram135_run0 :=
  box12112_6_gram135_run0_eq

private def box12112_6_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram135_run0 0 0 2 3 (31993138287455) false).map Grid.toRows)
private def box12112_6_gram135_left : Option (Grid 12) := box12112_6_gram135_leftRows.map Grid.ofRows
private theorem box12112_6_gram135_left_eq : splitChild? row12112Orientation.signs box12112_6_gram135_run0 0 0 2 3 (31993138287455) false = box12112_6_gram135_left := by decide +kernel

private def box12112_6_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram135_run0 0 0 2 3 (31993138287455) true).map Grid.toRows)
private def box12112_6_gram135_right : Option (Grid 12) := box12112_6_gram135_rightRows.map Grid.ofRows
private theorem box12112_6_gram135_right_eq : splitChild? row12112Orientation.signs box12112_6_gram135_run0 0 0 2 3 (31993138287455) true = box12112_6_gram135_right := by decide +kernel

private def box12112_6_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram135_left.bind (run row12112Orientation.signs 10 0x7285753272857532421072857283753251322130))).map Grid.toRows)
private def box12112_6_gram136_run0 : Option (Grid 12) := box12112_6_gram136_run0Rows.map Grid.ofRows
private theorem box12112_6_gram136_run0_eq : (box12112_6_gram135_left.bind (run row12112Orientation.signs 10 0x7285753272857532421072857283753251322130)) = box12112_6_gram136_run0 := by decide +kernel

private theorem box12112_6_gram136_run : box12112_6_gram135_left.bind (run row12112Orientation.signs 10 0x7285753272857532421072857283753251322130) = box12112_6_gram136_run0 :=
  box12112_6_gram136_run0_eq

private def box12112_6_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram136_run0 0 0 3 6 (-219439702473) false).map Grid.toRows)
private def box12112_6_gram136_left : Option (Grid 12) := box12112_6_gram136_leftRows.map Grid.ofRows
private theorem box12112_6_gram136_left_eq : splitChild? row12112Orientation.signs box12112_6_gram136_run0 0 0 3 6 (-219439702473) false = box12112_6_gram136_left := by decide +kernel

private def box12112_6_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram136_run0 0 0 3 6 (-219439702473) true).map Grid.toRows)
private def box12112_6_gram136_right : Option (Grid 12) := box12112_6_gram136_rightRows.map Grid.ofRows
private theorem box12112_6_gram136_right_eq : splitChild? row12112Orientation.signs box12112_6_gram136_run0 0 0 3 6 (-219439702473) true = box12112_6_gram136_right := by decide +kernel

private def box12112_6_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram136_left.bind (run row12112Orientation.signs 6 0xb26351635063763265326132))).map Grid.toRows)
private def box12112_6_gram137_run0 : Option (Grid 12) := box12112_6_gram137_run0Rows.map Grid.ofRows
private theorem box12112_6_gram137_run0_eq : (box12112_6_gram136_left.bind (run row12112Orientation.signs 6 0xb26351635063763265326132)) = box12112_6_gram137_run0 := by decide +kernel

private theorem box12112_6_gram137_run : box12112_6_gram136_left.bind (run row12112Orientation.signs 6 0xb26351635063763265326132) = box12112_6_gram137_run0 :=
  box12112_6_gram137_run0_eq

private def box12112_6_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram137_run0 0 0 2 8 (-169783538127253) false).map Grid.toRows)
private def box12112_6_gram137_left : Option (Grid 12) := box12112_6_gram137_leftRows.map Grid.ofRows
private theorem box12112_6_gram137_left_eq : splitChild? row12112Orientation.signs box12112_6_gram137_run0 0 0 2 8 (-169783538127253) false = box12112_6_gram137_left := by decide +kernel

private def box12112_6_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram137_run0 0 0 2 8 (-169783538127253) true).map Grid.toRows)
private def box12112_6_gram137_right : Option (Grid 12) := box12112_6_gram137_rightRows.map Grid.ofRows
private theorem box12112_6_gram137_right_eq : splitChild? row12112Orientation.signs box12112_6_gram137_run0 0 0 2 8 (-169783538127253) true = box12112_6_gram137_right := by decide +kernel

private def box12112_6_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram137_left.bind (run row12112Orientation.signs 32 0x43b2b4324361634164314231432143104296436561949183645342514051431054ba9365b563b372b43242514051431054bab563b2639582b3729271405154bab563b263b372b263b372b263b3729172713272857563b2639286b376768372838163508286528632))).map Grid.toRows)
private def box12112_6_gram138_run0 : Option (Grid 12) := box12112_6_gram138_run0Rows.map Grid.ofRows
private theorem box12112_6_gram138_run0_eq : (box12112_6_gram137_left.bind (run row12112Orientation.signs 32 0x43b2b4324361634164314231432143104296436561949183645342514051431054ba9365b563b372b43242514051431054bab563b2639582b3729271405154bab563b263b372b263b372b263b3729172713272857563b2639286b376768372838163508286528632)) = box12112_6_gram138_run0 := by decide +kernel

private def box12112_6_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram138_run0.bind (run row12112Orientation.signs 20 0x43b2b4324361634164314231432143104296436561949183645342514051431054ba9365b563b372))).map Grid.toRows)
private def box12112_6_gram138_run32 : Option (Grid 12) := box12112_6_gram138_run32Rows.map Grid.ofRows
private theorem box12112_6_gram138_run32_eq : (box12112_6_gram138_run0.bind (run row12112Orientation.signs 20 0x43b2b4324361634164314231432143104296436561949183645342514051431054ba9365b563b372)) = box12112_6_gram138_run32 := by decide +kernel

private theorem box12112_6_gram138_run : box12112_6_gram137_left.bind (run row12112Orientation.signs 52 0x43b2b4324361634164314231432143104296436561949183645342514051431054ba9365b563b372b43242514051431054bab563b2639582b3729271405154bab563b263b372b263b372b263b3729172713272857563b2639286b376768372838163508286528632) = box12112_6_gram138_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x43b2b4324361634164314231432143104296436561949183645342514051431054ba9365b563b372b43242514051431054bab563b2639582b3729271405154bab563b263b372b263b372b263b3729172713272857563b2639286b376768372838163508286528632 box12112_6_gram138_run0_eq (box12112_6_gram138_run32_eq)

def box12112_6_gram138 : Tree 12 := .close 52 0x43b2b4324361634164314231432143104296436561949183645342514051431054ba9365b563b372b43242514051431054bab563b2639582b3729271405154bab563b263b372b263b372b263b3729172713272857563b2639286b376768372838163508286528632
private theorem box12112_6_gram138_checked : box12112_6_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram137_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram138_run (by decide +kernel)

private def box12112_6_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram137_right.bind (run row12112Orientation.signs 32 0xb1a4a154b463b4536453431054bab432b1324031431043b2b3724031b563b26343b2b372425154ba7285b563b263b3727532b263b372b263b163b372b263b3727285))).map Grid.toRows)
private def box12112_6_gram139_run0 : Option (Grid 12) := box12112_6_gram139_run0Rows.map Grid.ofRows
private theorem box12112_6_gram139_run0_eq : (box12112_6_gram137_right.bind (run row12112Orientation.signs 32 0xb1a4a154b463b4536453431054bab432b1324031431043b2b3724031b563b26343b2b372425154ba7285b563b263b3727532b263b372b263b163b372b263b3727285)) = box12112_6_gram139_run0 := by decide +kernel

private def box12112_6_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram139_run0.bind (run row12112Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box12112_6_gram139_run32 : Option (Grid 12) := box12112_6_gram139_run32Rows.map Grid.ofRows
private theorem box12112_6_gram139_run32_eq : (box12112_6_gram139_run0.bind (run row12112Orientation.signs 1 0xb1a4)) = box12112_6_gram139_run32 := by decide +kernel

private theorem box12112_6_gram139_run : box12112_6_gram137_right.bind (run row12112Orientation.signs 33 0xb1a4a154b463b4536453431054bab432b1324031431043b2b3724031b563b26343b2b372425154ba7285b563b263b3727532b263b372b263b163b372b263b3727285) = box12112_6_gram139_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb1a4a154b463b4536453431054bab432b1324031431043b2b3724031b563b26343b2b372425154ba7285b563b263b3727532b263b372b263b163b372b263b3727285 box12112_6_gram139_run0_eq (box12112_6_gram139_run32_eq)

def box12112_6_gram139 : Tree 12 := .close 33 0xb1a4a154b463b4536453431054bab432b1324031431043b2b3724031b563b26343b2b372425154ba7285b563b263b3727532b263b372b263b163b372b263b3727285
private theorem box12112_6_gram139_checked : box12112_6_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram137_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram139_run (by decide +kernel)

def box12112_6_gram137 : Tree 12 := .split 6 0xb26351635063763265326132 2 8 (-169783538127253) box12112_6_gram138 box12112_6_gram139
private theorem box12112_6_gram137_checked : box12112_6_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram136_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram137_run box12112_6_gram137_left_eq box12112_6_gram137_right_eq box12112_6_gram138_checked box12112_6_gram139_checked

private def box12112_6_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram136_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b165b263516365326132))).map Grid.toRows)
private def box12112_6_gram140_run0 : Option (Grid 12) := box12112_6_gram140_run0Rows.map Grid.ofRows
private theorem box12112_6_gram140_run0_eq : (box12112_6_gram136_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b165b263516365326132)) = box12112_6_gram140_run0 := by decide +kernel

private theorem box12112_6_gram140_run : box12112_6_gram136_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b165b263516365326132) = box12112_6_gram140_run0 :=
  box12112_6_gram140_run0_eq

private def box12112_6_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram140_run0 0 0 2 8 (-169783538127253) false).map Grid.toRows)
private def box12112_6_gram140_left : Option (Grid 12) := box12112_6_gram140_leftRows.map Grid.ofRows
private theorem box12112_6_gram140_left_eq : splitChild? row12112Orientation.signs box12112_6_gram140_run0 0 0 2 8 (-169783538127253) false = box12112_6_gram140_left := by decide +kernel

private def box12112_6_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram140_run0 0 0 2 8 (-169783538127253) true).map Grid.toRows)
private def box12112_6_gram140_right : Option (Grid 12) := box12112_6_gram140_rightRows.map Grid.ofRows
private theorem box12112_6_gram140_right_eq : splitChild? row12112Orientation.signs box12112_6_gram140_run0 0 0 2 8 (-169783538127253) true = box12112_6_gram140_right := by decide +kernel

private def box12112_6_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram140_left.bind (run row12112Orientation.signs 29 0x51bab1a4b563a172b432b1324310b263a7b2b37271324251405154baa7b5a2857285b563b2635063b3727532a8b57283b563b2635082b372b832))).map Grid.toRows)
private def box12112_6_gram141_run0 : Option (Grid 12) := box12112_6_gram141_run0Rows.map Grid.ofRows
private theorem box12112_6_gram141_run0_eq : (box12112_6_gram140_left.bind (run row12112Orientation.signs 29 0x51bab1a4b563a172b432b1324310b263a7b2b37271324251405154baa7b5a2857285b563b2635063b3727532a8b57283b563b2635082b372b832)) = box12112_6_gram141_run0 := by decide +kernel

private theorem box12112_6_gram141_run : box12112_6_gram140_left.bind (run row12112Orientation.signs 29 0x51bab1a4b563a172b432b1324310b263a7b2b37271324251405154baa7b5a2857285b563b2635063b3727532a8b57283b563b2635082b372b832) = box12112_6_gram141_run0 :=
  box12112_6_gram141_run0_eq

def box12112_6_gram141 : Tree 12 := .close 29 0x51bab1a4b563a172b432b1324310b263a7b2b37271324251405154baa7b5a2857285b563b2635063b3727532a8b57283b563b2635082b372b832
private theorem box12112_6_gram141_checked : box12112_6_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram140_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram141_run (by decide +kernel)

private def box12112_6_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram140_right.bind (run row12112Orientation.signs 26 0xb1a4b432b132a132a3414310a3b543b2b372a1724031a3b6a7b5a285b563b26343b2b372425154baa8b57285b873b563b263b372))).map Grid.toRows)
private def box12112_6_gram142_run0 : Option (Grid 12) := box12112_6_gram142_run0Rows.map Grid.ofRows
private theorem box12112_6_gram142_run0_eq : (box12112_6_gram140_right.bind (run row12112Orientation.signs 26 0xb1a4b432b132a132a3414310a3b543b2b372a1724031a3b6a7b5a285b563b26343b2b372425154baa8b57285b873b563b263b372)) = box12112_6_gram142_run0 := by decide +kernel

private theorem box12112_6_gram142_run : box12112_6_gram140_right.bind (run row12112Orientation.signs 26 0xb1a4b432b132a132a3414310a3b543b2b372a1724031a3b6a7b5a285b563b26343b2b372425154baa8b57285b873b563b263b372) = box12112_6_gram142_run0 :=
  box12112_6_gram142_run0_eq

def box12112_6_gram142 : Tree 12 := .close 26 0xb1a4b432b132a132a3414310a3b543b2b372a1724031a3b6a7b5a285b563b26343b2b372425154baa8b57285b873b563b263b372
private theorem box12112_6_gram142_checked : box12112_6_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram140_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram142_run (by decide +kernel)

def box12112_6_gram140 : Tree 12 := .split 11 0xb263b372b263b372b263b372b165b263516365326132 2 8 (-169783538127253) box12112_6_gram141 box12112_6_gram142
private theorem box12112_6_gram140_checked : box12112_6_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram136_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram140_run box12112_6_gram140_left_eq box12112_6_gram140_right_eq box12112_6_gram141_checked box12112_6_gram142_checked

def box12112_6_gram136 : Tree 12 := .split 10 0x7285753272857532421072857283753251322130 3 6 (-219439702473) box12112_6_gram137 box12112_6_gram140
private theorem box12112_6_gram136_checked : box12112_6_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram135_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram136_run box12112_6_gram136_left_eq box12112_6_gram136_right_eq box12112_6_gram137_checked box12112_6_gram140_checked

private def box12112_6_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram135_right.bind (run row12112Orientation.signs 31 0x6194648186908490648061989086869090714031805270325032849143917283918371835063865393629062815286326532813261325132603292712130))).map Grid.toRows)
private def box12112_6_gram143_run0 : Option (Grid 12) := box12112_6_gram143_run0Rows.map Grid.ofRows
private theorem box12112_6_gram143_run0_eq : (box12112_6_gram135_right.bind (run row12112Orientation.signs 31 0x6194648186908490648061989086869090714031805270325032849143917283918371835063865393629062815286326532813261325132603292712130)) = box12112_6_gram143_run0 := by decide +kernel

private theorem box12112_6_gram143_run : box12112_6_gram135_right.bind (run row12112Orientation.signs 31 0x6194648186908490648061989086869090714031805270325032849143917283918371835063865393629062815286326532813261325132603292712130) = box12112_6_gram143_run0 :=
  box12112_6_gram143_run0_eq

def box12112_6_gram143 : Tree 12 := .close 31 0x6194648186908490648061989086869090714031805270325032849143917283918371835063865393629062815286326532813261325132603292712130
private theorem box12112_6_gram143_checked : box12112_6_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram135_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram143_run (by decide +kernel)

def box12112_6_gram135 : Tree 12 := .split 1 0x7285 2 3 (31993138287455) box12112_6_gram136 box12112_6_gram143
private theorem box12112_6_gram135_checked : box12112_6_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram133_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram135_run box12112_6_gram135_left_eq box12112_6_gram135_right_eq box12112_6_gram136_checked box12112_6_gram143_checked

def box12112_6_gram133 : Tree 12 := .split 6 0x756376835163516265326132 2 8 (-181549328355761) box12112_6_gram134 box12112_6_gram135
private theorem box12112_6_gram133_checked : box12112_6_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram113_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram133_run box12112_6_gram133_left_eq box12112_6_gram133_right_eq box12112_6_gram134_checked box12112_6_gram135_checked

def box12112_6_gram113 : Tree 12 := .split 3 0x728386322130 3 6 (-12295930791605) box12112_6_gram114 box12112_6_gram133
private theorem box12112_6_gram113_checked : box12112_6_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram112_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram113_run box12112_6_gram113_left_eq box12112_6_gram113_right_eq box12112_6_gram114_checked box12112_6_gram133_checked

private def box12112_6_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram112_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_6_gram144_run0 : Option (Grid 12) := box12112_6_gram144_run0Rows.map Grid.ofRows
private theorem box12112_6_gram144_run0_eq : (box12112_6_gram112_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_6_gram144_run0 := by decide +kernel

private theorem box12112_6_gram144_run : box12112_6_gram112_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_6_gram144_run0 :=
  box12112_6_gram144_run0_eq

def box12112_6_gram144 : Tree 12 := .close 1 0x8032
private theorem box12112_6_gram144_checked : box12112_6_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram112_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram144_run (by decide +kernel)

def box12112_6_gram112 : Tree 12 := .split 0 0x0 2 3 (47158011418269) box12112_6_gram113 box12112_6_gram144
theorem box12112_6_gram112_checked : box12112_6_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram111_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram112_run box12112_6_gram112_left_eq box12112_6_gram112_right_eq box12112_6_gram113_checked box12112_6_gram144_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
