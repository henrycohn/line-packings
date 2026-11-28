module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds

/-! # Gram checks for row 12112 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_5_gram112_run : box12112_5_gram111_left.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram111_left :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram111_left

private def box12112_5_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram111_left 0 0 2 3 (46871255693952) false).map Grid.toRows)
private def box12112_5_gram112_left : Option (Grid 12) := box12112_5_gram112_leftRows.map Grid.ofRows
private theorem box12112_5_gram112_left_eq : splitChild? row12112Orientation.signs box12112_5_gram111_left 0 0 2 3 (46871255693952) false = box12112_5_gram112_left := by decide +kernel

private def box12112_5_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram111_left 0 0 2 3 (46871255693952) true).map Grid.toRows)
private def box12112_5_gram112_right : Option (Grid 12) := box12112_5_gram112_rightRows.map Grid.ofRows
private theorem box12112_5_gram112_right_eq : splitChild? row12112Orientation.signs box12112_5_gram111_left 0 0 2 3 (46871255693952) true = box12112_5_gram112_right := by decide +kernel

private def box12112_5_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram112_left.bind (run row12112Orientation.signs 3 0x728386322130))).map Grid.toRows)
private def box12112_5_gram113_run0 : Option (Grid 12) := box12112_5_gram113_run0Rows.map Grid.ofRows
private theorem box12112_5_gram113_run0_eq : (box12112_5_gram112_left.bind (run row12112Orientation.signs 3 0x728386322130)) = box12112_5_gram113_run0 := by decide +kernel

private theorem box12112_5_gram113_run : box12112_5_gram112_left.bind (run row12112Orientation.signs 3 0x728386322130) = box12112_5_gram113_run0 :=
  box12112_5_gram113_run0_eq

private def box12112_5_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram113_run0 0 0 3 6 (-12724333488769) false).map Grid.toRows)
private def box12112_5_gram113_left : Option (Grid 12) := box12112_5_gram113_leftRows.map Grid.ofRows
private theorem box12112_5_gram113_left_eq : splitChild? row12112Orientation.signs box12112_5_gram113_run0 0 0 3 6 (-12724333488769) false = box12112_5_gram113_left := by decide +kernel

private def box12112_5_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram113_run0 0 0 3 6 (-12724333488769) true).map Grid.toRows)
private def box12112_5_gram113_right : Option (Grid 12) := box12112_5_gram113_rightRows.map Grid.ofRows
private theorem box12112_5_gram113_right_eq : splitChild? row12112Orientation.signs box12112_5_gram113_run0 0 0 3 6 (-12724333488769) true = box12112_5_gram113_right := by decide +kernel

private def box12112_5_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram113_left.bind (run row12112Orientation.signs 5 0x75637683726386326532))).map Grid.toRows)
private def box12112_5_gram114_run0 : Option (Grid 12) := box12112_5_gram114_run0Rows.map Grid.ofRows
private theorem box12112_5_gram114_run0_eq : (box12112_5_gram113_left.bind (run row12112Orientation.signs 5 0x75637683726386326532)) = box12112_5_gram114_run0 := by decide +kernel

private theorem box12112_5_gram114_run : box12112_5_gram113_left.bind (run row12112Orientation.signs 5 0x75637683726386326532) = box12112_5_gram114_run0 :=
  box12112_5_gram114_run0_eq

private def box12112_5_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram114_run0 0 0 2 8 (-181320498889142) false).map Grid.toRows)
private def box12112_5_gram114_left : Option (Grid 12) := box12112_5_gram114_leftRows.map Grid.ofRows
private theorem box12112_5_gram114_left_eq : splitChild? row12112Orientation.signs box12112_5_gram114_run0 0 0 2 8 (-181320498889142) false = box12112_5_gram114_left := by decide +kernel

private def box12112_5_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram114_run0 0 0 2 8 (-181320498889142) true).map Grid.toRows)
private def box12112_5_gram114_right : Option (Grid 12) := box12112_5_gram114_rightRows.map Grid.ofRows
private theorem box12112_5_gram114_right_eq : splitChild? row12112Orientation.signs box12112_5_gram114_run0 0 0 2 8 (-181320498889142) true = box12112_5_gram114_right := by decide +kernel

private def box12112_5_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram114_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_5_gram115_run0 : Option (Grid 12) := box12112_5_gram115_run0Rows.map Grid.ofRows
private theorem box12112_5_gram115_run0_eq : (box12112_5_gram114_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_5_gram115_run0 := by decide +kernel

private theorem box12112_5_gram115_run : box12112_5_gram114_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_5_gram115_run0 :=
  box12112_5_gram115_run0_eq

def box12112_5_gram115 : Tree 12 := .close 1 0x8120
private theorem box12112_5_gram115_checked : box12112_5_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram114_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram115_run (by decide +kernel)

private def box12112_5_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram114_right.bind (run row12112Orientation.signs 2 0xa2855082))).map Grid.toRows)
private def box12112_5_gram116_run0 : Option (Grid 12) := box12112_5_gram116_run0Rows.map Grid.ofRows
private theorem box12112_5_gram116_run0_eq : (box12112_5_gram114_right.bind (run row12112Orientation.signs 2 0xa2855082)) = box12112_5_gram116_run0 := by decide +kernel

private theorem box12112_5_gram116_run : box12112_5_gram114_right.bind (run row12112Orientation.signs 2 0xa2855082) = box12112_5_gram116_run0 :=
  box12112_5_gram116_run0_eq

private def box12112_5_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram116_run0 0 0 2 3 (31580955395950) false).map Grid.toRows)
private def box12112_5_gram116_left : Option (Grid 12) := box12112_5_gram116_leftRows.map Grid.ofRows
private theorem box12112_5_gram116_left_eq : splitChild? row12112Orientation.signs box12112_5_gram116_run0 0 0 2 3 (31580955395950) false = box12112_5_gram116_left := by decide +kernel

private def box12112_5_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram116_run0 0 0 2 3 (31580955395950) true).map Grid.toRows)
private def box12112_5_gram116_right : Option (Grid 12) := box12112_5_gram116_rightRows.map Grid.ofRows
private theorem box12112_5_gram116_right_eq : splitChild? row12112Orientation.signs box12112_5_gram116_run0 0 0 2 3 (31580955395950) true = box12112_5_gram116_right := by decide +kernel

private def box12112_5_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram116_left.bind (run row12112Orientation.signs 5 0x72857283516275326132))).map Grid.toRows)
private def box12112_5_gram117_run0 : Option (Grid 12) := box12112_5_gram117_run0Rows.map Grid.ofRows
private theorem box12112_5_gram117_run0_eq : (box12112_5_gram116_left.bind (run row12112Orientation.signs 5 0x72857283516275326132)) = box12112_5_gram117_run0 := by decide +kernel

private theorem box12112_5_gram117_run : box12112_5_gram116_left.bind (run row12112Orientation.signs 5 0x72857283516275326132) = box12112_5_gram117_run0 :=
  box12112_5_gram117_run0_eq

private def box12112_5_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram117_run0 0 0 3 6 (-24814362619218) false).map Grid.toRows)
private def box12112_5_gram117_left : Option (Grid 12) := box12112_5_gram117_leftRows.map Grid.ofRows
private theorem box12112_5_gram117_left_eq : splitChild? row12112Orientation.signs box12112_5_gram117_run0 0 0 3 6 (-24814362619218) false = box12112_5_gram117_left := by decide +kernel

private def box12112_5_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram117_run0 0 0 3 6 (-24814362619218) true).map Grid.toRows)
private def box12112_5_gram117_right : Option (Grid 12) := box12112_5_gram117_rightRows.map Grid.ofRows
private theorem box12112_5_gram117_right_eq : splitChild? row12112Orientation.signs box12112_5_gram117_run0 0 0 3 6 (-24814362619218) true = box12112_5_gram117_right := by decide +kernel

private def box12112_5_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram117_left.bind (run row12112Orientation.signs 2 0x51636532))).map Grid.toRows)
private def box12112_5_gram118_run0 : Option (Grid 12) := box12112_5_gram118_run0Rows.map Grid.ofRows
private theorem box12112_5_gram118_run0_eq : (box12112_5_gram117_left.bind (run row12112Orientation.signs 2 0x51636532)) = box12112_5_gram118_run0 := by decide +kernel

private theorem box12112_5_gram118_run : box12112_5_gram117_left.bind (run row12112Orientation.signs 2 0x51636532) = box12112_5_gram118_run0 :=
  box12112_5_gram118_run0_eq

private def box12112_5_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram118_run0 0 0 2 8 (-169532652904057) false).map Grid.toRows)
private def box12112_5_gram118_left : Option (Grid 12) := box12112_5_gram118_leftRows.map Grid.ofRows
private theorem box12112_5_gram118_left_eq : splitChild? row12112Orientation.signs box12112_5_gram118_run0 0 0 2 8 (-169532652904057) false = box12112_5_gram118_left := by decide +kernel

private def box12112_5_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram118_run0 0 0 2 8 (-169532652904057) true).map Grid.toRows)
private def box12112_5_gram118_right : Option (Grid 12) := box12112_5_gram118_rightRows.map Grid.ofRows
private theorem box12112_5_gram118_right_eq : splitChild? row12112Orientation.signs box12112_5_gram118_run0 0 0 2 8 (-169532652904057) true = box12112_5_gram118_right := by decide +kernel

private def box12112_5_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram118_left.bind (run row12112Orientation.signs 32 0x9783403143104031431043989365958292714031431043989783936595827132927140314310439872859365978395827532713292714031439872859365958291727532713292719286728386528632))).map Grid.toRows)
private def box12112_5_gram119_run0 : Option (Grid 12) := box12112_5_gram119_run0Rows.map Grid.ofRows
private theorem box12112_5_gram119_run0_eq : (box12112_5_gram118_left.bind (run row12112Orientation.signs 32 0x9783403143104031431043989365958292714031431043989783936595827132927140314310439872859365978395827532713292714031439872859365958291727532713292719286728386528632)) = box12112_5_gram119_run0 := by decide +kernel

private def box12112_5_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram119_run0.bind (run row12112Orientation.signs 8 0x97834031431040314310439893659582))).map Grid.toRows)
private def box12112_5_gram119_run32 : Option (Grid 12) := box12112_5_gram119_run32Rows.map Grid.ofRows
private theorem box12112_5_gram119_run32_eq : (box12112_5_gram119_run0.bind (run row12112Orientation.signs 8 0x97834031431040314310439893659582)) = box12112_5_gram119_run32 := by decide +kernel

private theorem box12112_5_gram119_run : box12112_5_gram118_left.bind (run row12112Orientation.signs 40 0x9783403143104031431043989365958292714031431043989783936595827132927140314310439872859365978395827532713292714031439872859365958291727532713292719286728386528632) = box12112_5_gram119_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x9783403143104031431043989365958292714031431043989783936595827132927140314310439872859365978395827532713292714031439872859365958291727532713292719286728386528632 box12112_5_gram119_run0_eq (box12112_5_gram119_run32_eq)

private def box12112_5_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram119_run32 0 0 2 3 (23935805246949) false).map Grid.toRows)
private def box12112_5_gram119_left : Option (Grid 12) := box12112_5_gram119_leftRows.map Grid.ofRows
private theorem box12112_5_gram119_left_eq : splitChild? row12112Orientation.signs box12112_5_gram119_run32 0 0 2 3 (23935805246949) false = box12112_5_gram119_left := by decide +kernel

private def box12112_5_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram119_run32 0 0 2 3 (23935805246949) true).map Grid.toRows)
private def box12112_5_gram119_right : Option (Grid 12) := box12112_5_gram119_rightRows.map Grid.ofRows
private theorem box12112_5_gram119_right_eq : splitChild? row12112Orientation.signs box12112_5_gram119_run32 0 0 2 3 (23935805246949) true = box12112_5_gram119_right := by decide +kernel

private def box12112_5_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram119_left.bind (run row12112Orientation.signs 32 0x72a4a76474834263a653a253a342a63274326432a251a341423143214398a3b7b37676959365849342635163216364539582b372a1729362763275326532927143617431a721431042104398619792869176769572859365a194768372839183b2639582538286528632753265328132713261329271403121304310))).map Grid.toRows)
private def box12112_5_gram120_run0 : Option (Grid 12) := box12112_5_gram120_run0Rows.map Grid.ofRows
private theorem box12112_5_gram120_run0_eq : (box12112_5_gram119_left.bind (run row12112Orientation.signs 32 0x72a4a76474834263a653a253a342a63274326432a251a341423143214398a3b7b37676959365849342635163216364539582b372a1729362763275326532927143617431a721431042104398619792869176769572859365a194768372839183b2639582538286528632753265328132713261329271403121304310)) = box12112_5_gram120_run0 := by decide +kernel

private def box12112_5_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram120_run0.bind (run row12112Orientation.signs 30 0x72a4a76474834263a653a253a342a63274326432a251a341423143214398a3b7b37676959365849342635163216364539582b372a172936276327532))).map Grid.toRows)
private def box12112_5_gram120_run32 : Option (Grid 12) := box12112_5_gram120_run32Rows.map Grid.ofRows
private theorem box12112_5_gram120_run32_eq : (box12112_5_gram120_run0.bind (run row12112Orientation.signs 30 0x72a4a76474834263a653a253a342a63274326432a251a341423143214398a3b7b37676959365849342635163216364539582b372a172936276327532)) = box12112_5_gram120_run32 := by decide +kernel

private theorem box12112_5_gram120_run : box12112_5_gram119_left.bind (run row12112Orientation.signs 62 0x72a4a76474834263a653a253a342a63274326432a251a341423143214398a3b7b37676959365849342635163216364539582b372a1729362763275326532927143617431a721431042104398619792869176769572859365a194768372839183b2639582538286528632753265328132713261329271403121304310) = box12112_5_gram120_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0x72a4a76474834263a653a253a342a63274326432a251a341423143214398a3b7b37676959365849342635163216364539582b372a1729362763275326532927143617431a721431042104398619792869176769572859365a194768372839183b2639582538286528632753265328132713261329271403121304310 box12112_5_gram120_run0_eq (box12112_5_gram120_run32_eq)

def box12112_5_gram120 : Tree 12 := .close 62 0x72a4a76474834263a653a253a342a63274326432a251a341423143214398a3b7b37676959365849342635163216364539582b372a1729362763275326532927143617431a721431042104398619792869176769572859365a194768372839183b2639582538286528632753265328132713261329271403121304310
private theorem box12112_5_gram120_checked : box12112_5_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram119_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram120_run (by decide +kernel)

private def box12112_5_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram119_right.bind (run row12112Orientation.signs 6 0x928692638692863292712130))).map Grid.toRows)
private def box12112_5_gram121_run0 : Option (Grid 12) := box12112_5_gram121_run0Rows.map Grid.ofRows
private theorem box12112_5_gram121_run0_eq : (box12112_5_gram119_right.bind (run row12112Orientation.signs 6 0x928692638692863292712130)) = box12112_5_gram121_run0 := by decide +kernel

private theorem box12112_5_gram121_run : box12112_5_gram119_right.bind (run row12112Orientation.signs 6 0x928692638692863292712130) = box12112_5_gram121_run0 :=
  box12112_5_gram121_run0_eq

def box12112_5_gram121 : Tree 12 := .close 6 0x928692638692863292712130
private theorem box12112_5_gram121_checked : box12112_5_gram121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram119_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram121_run (by decide +kernel)

def box12112_5_gram119 : Tree 12 := .split 40 0x9783403143104031431043989365958292714031431043989783936595827132927140314310439872859365978395827532713292714031439872859365958291727532713292719286728386528632 2 3 (23935805246949) box12112_5_gram120 box12112_5_gram121
private theorem box12112_5_gram119_checked : box12112_5_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram118_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram119_run box12112_5_gram119_left_eq box12112_5_gram119_right_eq box12112_5_gram120_checked box12112_5_gram121_checked

private def box12112_5_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram118_right.bind (run row12112Orientation.signs 2 0xa2858652))).map Grid.toRows)
private def box12112_5_gram122_run0 : Option (Grid 12) := box12112_5_gram122_run0Rows.map Grid.ofRows
private theorem box12112_5_gram122_run0_eq : (box12112_5_gram118_right.bind (run row12112Orientation.signs 2 0xa2858652)) = box12112_5_gram122_run0 := by decide +kernel

private theorem box12112_5_gram122_run : box12112_5_gram118_right.bind (run row12112Orientation.signs 2 0xa2858652) = box12112_5_gram122_run0 :=
  box12112_5_gram122_run0_eq

private def box12112_5_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram122_run0 0 0 2 3 (23935805246949) false).map Grid.toRows)
private def box12112_5_gram122_left : Option (Grid 12) := box12112_5_gram122_leftRows.map Grid.ofRows
private theorem box12112_5_gram122_left_eq : splitChild? row12112Orientation.signs box12112_5_gram122_run0 0 0 2 3 (23935805246949) false = box12112_5_gram122_left := by decide +kernel

private def box12112_5_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram122_run0 0 0 2 3 (23935805246949) true).map Grid.toRows)
private def box12112_5_gram122_right : Option (Grid 12) := box12112_5_gram122_rightRows.map Grid.ofRows
private theorem box12112_5_gram122_right_eq : splitChild? row12112Orientation.signs box12112_5_gram122_run0 0 0 2 3 (23935805246949) true = box12112_5_gram122_right := by decide +kernel

private def box12112_5_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram122_left.bind (run row12112Orientation.signs 27 0xb1a5b563b372b172b32151bab1a5a194b563b263b163b372b172a172917271329286b276b16576837283516386326532613251322130))).map Grid.toRows)
private def box12112_5_gram123_run0 : Option (Grid 12) := box12112_5_gram123_run0Rows.map Grid.ofRows
private theorem box12112_5_gram123_run0_eq : (box12112_5_gram122_left.bind (run row12112Orientation.signs 27 0xb1a5b563b372b172b32151bab1a5a194b563b263b163b372b172a172917271329286b276b16576837283516386326532613251322130)) = box12112_5_gram123_run0 := by decide +kernel

private theorem box12112_5_gram123_run : box12112_5_gram122_left.bind (run row12112Orientation.signs 27 0xb1a5b563b372b172b32151bab1a5a194b563b263b163b372b172a172917271329286b276b16576837283516386326532613251322130) = box12112_5_gram123_run0 :=
  box12112_5_gram123_run0_eq

def box12112_5_gram123 : Tree 12 := .close 27 0xb1a5b563b372b172b32151bab1a5a194b563b263b163b372b172a172917271329286b276b16576837283516386326532613251322130
private theorem box12112_5_gram123_checked : box12112_5_gram123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram122_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram123_run (by decide +kernel)

private def box12112_5_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram122_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130))).map Grid.toRows)
private def box12112_5_gram124_run0 : Option (Grid 12) := box12112_5_gram124_run0Rows.map Grid.ofRows
private theorem box12112_5_gram124_run0_eq : (box12112_5_gram122_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130)) = box12112_5_gram124_run0 := by decide +kernel

private theorem box12112_5_gram124_run : box12112_5_gram122_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130) = box12112_5_gram124_run0 :=
  box12112_5_gram124_run0_eq

def box12112_5_gram124 : Tree 12 := .close 7 0x8296928692639362863292712130
private theorem box12112_5_gram124_checked : box12112_5_gram124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram122_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram124_run (by decide +kernel)

def box12112_5_gram122 : Tree 12 := .split 2 0xa2858652 2 3 (23935805246949) box12112_5_gram123 box12112_5_gram124
private theorem box12112_5_gram122_checked : box12112_5_gram122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram118_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram122_run box12112_5_gram122_left_eq box12112_5_gram122_right_eq box12112_5_gram123_checked box12112_5_gram124_checked

def box12112_5_gram118 : Tree 12 := .split 2 0x51636532 2 8 (-169532652904057) box12112_5_gram119 box12112_5_gram122
private theorem box12112_5_gram118_checked : box12112_5_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram117_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram118_run box12112_5_gram118_left_eq box12112_5_gram118_right_eq box12112_5_gram119_checked box12112_5_gram122_checked

private def box12112_5_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram117_right.bind (run row12112Orientation.signs 2 0x51636532))).map Grid.toRows)
private def box12112_5_gram125_run0 : Option (Grid 12) := box12112_5_gram125_run0Rows.map Grid.ofRows
private theorem box12112_5_gram125_run0_eq : (box12112_5_gram117_right.bind (run row12112Orientation.signs 2 0x51636532)) = box12112_5_gram125_run0 := by decide +kernel

private theorem box12112_5_gram125_run : box12112_5_gram117_right.bind (run row12112Orientation.signs 2 0x51636532) = box12112_5_gram125_run0 :=
  box12112_5_gram125_run0_eq

private def box12112_5_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram125_run0 0 0 2 8 (-169532652904057) false).map Grid.toRows)
private def box12112_5_gram125_left : Option (Grid 12) := box12112_5_gram125_leftRows.map Grid.ofRows
private theorem box12112_5_gram125_left_eq : splitChild? row12112Orientation.signs box12112_5_gram125_run0 0 0 2 8 (-169532652904057) false = box12112_5_gram125_left := by decide +kernel

private def box12112_5_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram125_run0 0 0 2 8 (-169532652904057) true).map Grid.toRows)
private def box12112_5_gram125_right : Option (Grid 12) := box12112_5_gram125_rightRows.map Grid.ofRows
private theorem box12112_5_gram125_right_eq : splitChild? row12112Orientation.signs box12112_5_gram125_run0 0 0 2 8 (-169532652904057) true = box12112_5_gram125_right := by decide +kernel

private def box12112_5_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram125_left.bind (run row12112Orientation.signs 32 0xa8b5a28597839183b563b263b372a8b59365b563b2639582b372b8329271b263b372b263b372b263b372b263b372b263b37672857632753271327285b1657532928676837283865286328132))).map Grid.toRows)
private def box12112_5_gram126_run0 : Option (Grid 12) := box12112_5_gram126_run0Rows.map Grid.ofRows
private theorem box12112_5_gram126_run0_eq : (box12112_5_gram125_left.bind (run row12112Orientation.signs 32 0xa8b5a28597839183b563b263b372a8b59365b563b2639582b372b8329271b263b372b263b372b263b372b263b372b263b37672857632753271327285b1657532928676837283865286328132)) = box12112_5_gram126_run0 := by decide +kernel

private def box12112_5_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram126_run0.bind (run row12112Orientation.signs 6 0xa8b5a28597839183b563b263))).map Grid.toRows)
private def box12112_5_gram126_run32 : Option (Grid 12) := box12112_5_gram126_run32Rows.map Grid.ofRows
private theorem box12112_5_gram126_run32_eq : (box12112_5_gram126_run0.bind (run row12112Orientation.signs 6 0xa8b5a28597839183b563b263)) = box12112_5_gram126_run32 := by decide +kernel

private theorem box12112_5_gram126_run : box12112_5_gram125_left.bind (run row12112Orientation.signs 38 0xa8b5a28597839183b563b263b372a8b59365b563b2639582b372b8329271b263b372b263b372b263b372b263b372b263b37672857632753271327285b1657532928676837283865286328132) = box12112_5_gram126_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xa8b5a28597839183b563b263b372a8b59365b563b2639582b372b8329271b263b372b263b372b263b372b263b372b263b37672857632753271327285b1657532928676837283865286328132 box12112_5_gram126_run0_eq (box12112_5_gram126_run32_eq)

private def box12112_5_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram126_run32 0 0 2 3 (23935805246949) false).map Grid.toRows)
private def box12112_5_gram126_left : Option (Grid 12) := box12112_5_gram126_leftRows.map Grid.ofRows
private theorem box12112_5_gram126_left_eq : splitChild? row12112Orientation.signs box12112_5_gram126_run32 0 0 2 3 (23935805246949) false = box12112_5_gram126_left := by decide +kernel

private def box12112_5_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram126_run32 0 0 2 3 (23935805246949) true).map Grid.toRows)
private def box12112_5_gram126_right : Option (Grid 12) := box12112_5_gram126_rightRows.map Grid.ofRows
private theorem box12112_5_gram126_right_eq : splitChild? row12112Orientation.signs box12112_5_gram126_run32 0 0 2 3 (23935805246949) true = box12112_5_gram126_right := by decide +kernel

private def box12112_5_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram126_left.bind (run row12112Orientation.signs 32 0xb1a4a19491839362a152b432b132a2b192714251421054ba51ba92869176b1a5a2857285a19497839183b563b26351635382b372a172936286528632763275326532b132813271326132513292712130))).map Grid.toRows)
private def box12112_5_gram127_run0 : Option (Grid 12) := box12112_5_gram127_run0Rows.map Grid.ofRows
private theorem box12112_5_gram127_run0_eq : (box12112_5_gram126_left.bind (run row12112Orientation.signs 32 0xb1a4a19491839362a152b432b132a2b192714251421054ba51ba92869176b1a5a2857285a19497839183b563b26351635382b372a172936286528632763275326532b132813271326132513292712130)) = box12112_5_gram127_run0 := by decide +kernel

private def box12112_5_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram127_run0.bind (run row12112Orientation.signs 8 0xb1a4a19491839362a152b432b132a2b1))).map Grid.toRows)
private def box12112_5_gram127_run32 : Option (Grid 12) := box12112_5_gram127_run32Rows.map Grid.ofRows
private theorem box12112_5_gram127_run32_eq : (box12112_5_gram127_run0.bind (run row12112Orientation.signs 8 0xb1a4a19491839362a152b432b132a2b1)) = box12112_5_gram127_run32 := by decide +kernel

private theorem box12112_5_gram127_run : box12112_5_gram126_left.bind (run row12112Orientation.signs 40 0xb1a4a19491839362a152b432b132a2b192714251421054ba51ba92869176b1a5a2857285a19497839183b563b26351635382b372a172936286528632763275326532b132813271326132513292712130) = box12112_5_gram127_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb1a4a19491839362a152b432b132a2b192714251421054ba51ba92869176b1a5a2857285a19497839183b563b26351635382b372a172936286528632763275326532b132813271326132513292712130 box12112_5_gram127_run0_eq (box12112_5_gram127_run32_eq)

def box12112_5_gram127 : Tree 12 := .close 40 0xb1a4a19491839362a152b432b132a2b192714251421054ba51ba92869176b1a5a2857285a19497839183b563b26351635382b372a172936286528632763275326532b132813271326132513292712130
private theorem box12112_5_gram127_checked : box12112_5_gram127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram126_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram127_run (by decide +kernel)

private def box12112_5_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram126_right.bind (run row12112Orientation.signs 7 0xb1a5a1949183b132813251322130))).map Grid.toRows)
private def box12112_5_gram128_run0 : Option (Grid 12) := box12112_5_gram128_run0Rows.map Grid.ofRows
private theorem box12112_5_gram128_run0_eq : (box12112_5_gram126_right.bind (run row12112Orientation.signs 7 0xb1a5a1949183b132813251322130)) = box12112_5_gram128_run0 := by decide +kernel

private theorem box12112_5_gram128_run : box12112_5_gram126_right.bind (run row12112Orientation.signs 7 0xb1a5a1949183b132813251322130) = box12112_5_gram128_run0 :=
  box12112_5_gram128_run0_eq

def box12112_5_gram128 : Tree 12 := .close 7 0xb1a5a1949183b132813251322130
private theorem box12112_5_gram128_checked : box12112_5_gram128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram126_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram128_run (by decide +kernel)

def box12112_5_gram126 : Tree 12 := .split 38 0xa8b5a28597839183b563b263b372a8b59365b563b2639582b372b8329271b263b372b263b372b263b372b263b372b263b37672857632753271327285b1657532928676837283865286328132 2 3 (23935805246949) box12112_5_gram127 box12112_5_gram128
private theorem box12112_5_gram126_checked : box12112_5_gram126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram125_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram126_run box12112_5_gram126_left_eq box12112_5_gram126_right_eq box12112_5_gram127_checked box12112_5_gram128_checked

private def box12112_5_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram125_right.bind (run row12112Orientation.signs 26 0xa8b5b873b563b263b372b263b372b263b372b263b372b263b372b263b3727285b165b263b3767632753272857532728576838652))).map Grid.toRows)
private def box12112_5_gram129_run0 : Option (Grid 12) := box12112_5_gram129_run0Rows.map Grid.ofRows
private theorem box12112_5_gram129_run0_eq : (box12112_5_gram125_right.bind (run row12112Orientation.signs 26 0xa8b5b873b563b263b372b263b372b263b372b263b372b263b372b263b3727285b165b263b3767632753272857532728576838652)) = box12112_5_gram129_run0 := by decide +kernel

private theorem box12112_5_gram129_run : box12112_5_gram125_right.bind (run row12112Orientation.signs 26 0xa8b5b873b563b263b372b263b372b263b372b263b372b263b372b263b3727285b165b263b3767632753272857532728576838652) = box12112_5_gram129_run0 :=
  box12112_5_gram129_run0_eq

private def box12112_5_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram129_run0 0 0 2 3 (23935805246949) false).map Grid.toRows)
private def box12112_5_gram129_left : Option (Grid 12) := box12112_5_gram129_leftRows.map Grid.ofRows
private theorem box12112_5_gram129_left_eq : splitChild? row12112Orientation.signs box12112_5_gram129_run0 0 0 2 3 (23935805246949) false = box12112_5_gram129_left := by decide +kernel

private def box12112_5_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram129_run0 0 0 2 3 (23935805246949) true).map Grid.toRows)
private def box12112_5_gram129_right : Option (Grid 12) := box12112_5_gram129_rightRows.map Grid.ofRows
private theorem box12112_5_gram129_right_eq : splitChild? row12112Orientation.signs box12112_5_gram129_run0 0 0 2 3 (23935805246949) true = box12112_5_gram129_right := by decide +kernel

private def box12112_5_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram129_left.bind (run row12112Orientation.signs 24 0x31b6b1a4a194b372a1729172b432b13271324251421054ba9286a7b5a2857283b563b2635163b3728632653261322130))).map Grid.toRows)
private def box12112_5_gram130_run0 : Option (Grid 12) := box12112_5_gram130_run0Rows.map Grid.ofRows
private theorem box12112_5_gram130_run0_eq : (box12112_5_gram129_left.bind (run row12112Orientation.signs 24 0x31b6b1a4a194b372a1729172b432b13271324251421054ba9286a7b5a2857283b563b2635163b3728632653261322130)) = box12112_5_gram130_run0 := by decide +kernel

private theorem box12112_5_gram130_run : box12112_5_gram129_left.bind (run row12112Orientation.signs 24 0x31b6b1a4a194b372a1729172b432b13271324251421054ba9286a7b5a2857283b563b2635163b3728632653261322130) = box12112_5_gram130_run0 :=
  box12112_5_gram130_run0_eq

def box12112_5_gram130 : Tree 12 := .close 24 0x31b6b1a4a194b372a1729172b432b13271324251421054ba9286a7b5a2857283b563b2635163b3728632653261322130
private theorem box12112_5_gram130_checked : box12112_5_gram130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram129_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram130_run (by decide +kernel)

private def box12112_5_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram129_right.bind (run row12112Orientation.signs 7 0xb1a5a1949172b132713251322130))).map Grid.toRows)
private def box12112_5_gram131_run0 : Option (Grid 12) := box12112_5_gram131_run0Rows.map Grid.ofRows
private theorem box12112_5_gram131_run0_eq : (box12112_5_gram129_right.bind (run row12112Orientation.signs 7 0xb1a5a1949172b132713251322130)) = box12112_5_gram131_run0 := by decide +kernel

private theorem box12112_5_gram131_run : box12112_5_gram129_right.bind (run row12112Orientation.signs 7 0xb1a5a1949172b132713251322130) = box12112_5_gram131_run0 :=
  box12112_5_gram131_run0_eq

def box12112_5_gram131 : Tree 12 := .close 7 0xb1a5a1949172b132713251322130
private theorem box12112_5_gram131_checked : box12112_5_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram129_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram131_run (by decide +kernel)

def box12112_5_gram129 : Tree 12 := .split 26 0xa8b5b873b563b263b372b263b372b263b372b263b372b263b372b263b3727285b165b263b3767632753272857532728576838652 2 3 (23935805246949) box12112_5_gram130 box12112_5_gram131
private theorem box12112_5_gram129_checked : box12112_5_gram129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram125_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram129_run box12112_5_gram129_left_eq box12112_5_gram129_right_eq box12112_5_gram130_checked box12112_5_gram131_checked

def box12112_5_gram125 : Tree 12 := .split 2 0x51636532 2 8 (-169532652904057) box12112_5_gram126 box12112_5_gram129
private theorem box12112_5_gram125_checked : box12112_5_gram125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram117_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram125_run box12112_5_gram125_left_eq box12112_5_gram125_right_eq box12112_5_gram126_checked box12112_5_gram129_checked

def box12112_5_gram117 : Tree 12 := .split 5 0x72857283516275326132 3 6 (-24814362619218) box12112_5_gram118 box12112_5_gram125
private theorem box12112_5_gram117_checked : box12112_5_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram116_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram117_run box12112_5_gram117_left_eq box12112_5_gram117_right_eq box12112_5_gram118_checked box12112_5_gram125_checked

private def box12112_5_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram116_right.bind (run row12112Orientation.signs 32 0x6310619860988196906591838673958293627691927190716198928672857183867381528052753251327032503276917283918375637263506393625162906286327632653281326132603292712130))).map Grid.toRows)
private def box12112_5_gram132_run0 : Option (Grid 12) := box12112_5_gram132_run0Rows.map Grid.ofRows
private theorem box12112_5_gram132_run0_eq : (box12112_5_gram116_right.bind (run row12112Orientation.signs 32 0x6310619860988196906591838673958293627691927190716198928672857183867381528052753251327032503276917283918375637263506393625162906286327632653281326132603292712130)) = box12112_5_gram132_run0 := by decide +kernel

private def box12112_5_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram132_run0.bind (run row12112Orientation.signs 8 0x63106198609881969065918386739582))).map Grid.toRows)
private def box12112_5_gram132_run32 : Option (Grid 12) := box12112_5_gram132_run32Rows.map Grid.ofRows
private theorem box12112_5_gram132_run32_eq : (box12112_5_gram132_run0.bind (run row12112Orientation.signs 8 0x63106198609881969065918386739582)) = box12112_5_gram132_run32 := by decide +kernel

private theorem box12112_5_gram132_run : box12112_5_gram116_right.bind (run row12112Orientation.signs 40 0x6310619860988196906591838673958293627691927190716198928672857183867381528052753251327032503276917283918375637263506393625162906286327632653281326132603292712130) = box12112_5_gram132_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x6310619860988196906591838673958293627691927190716198928672857183867381528052753251327032503276917283918375637263506393625162906286327632653281326132603292712130 box12112_5_gram132_run0_eq (box12112_5_gram132_run32_eq)

def box12112_5_gram132 : Tree 12 := .close 40 0x6310619860988196906591838673958293627691927190716198928672857183867381528052753251327032503276917283918375637263506393625162906286327632653281326132603292712130
private theorem box12112_5_gram132_checked : box12112_5_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram116_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram132_run (by decide +kernel)

def box12112_5_gram116 : Tree 12 := .split 2 0xa2855082 2 3 (31580955395950) box12112_5_gram117 box12112_5_gram132
private theorem box12112_5_gram116_checked : box12112_5_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram114_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram116_run box12112_5_gram116_left_eq box12112_5_gram116_right_eq box12112_5_gram117_checked box12112_5_gram132_checked

def box12112_5_gram114 : Tree 12 := .split 5 0x75637683726386326532 2 8 (-181320498889142) box12112_5_gram115 box12112_5_gram116
private theorem box12112_5_gram114_checked : box12112_5_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram113_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram114_run box12112_5_gram114_left_eq box12112_5_gram114_right_eq box12112_5_gram115_checked box12112_5_gram116_checked

private def box12112_5_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram113_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132))).map Grid.toRows)
private def box12112_5_gram133_run0 : Option (Grid 12) := box12112_5_gram133_run0Rows.map Grid.ofRows
private theorem box12112_5_gram133_run0_eq : (box12112_5_gram113_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132)) = box12112_5_gram133_run0 := by decide +kernel

private theorem box12112_5_gram133_run : box12112_5_gram113_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132) = box12112_5_gram133_run0 :=
  box12112_5_gram133_run0_eq

private def box12112_5_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram133_run0 0 0 2 8 (-181320498889142) false).map Grid.toRows)
private def box12112_5_gram133_left : Option (Grid 12) := box12112_5_gram133_leftRows.map Grid.ofRows
private theorem box12112_5_gram133_left_eq : splitChild? row12112Orientation.signs box12112_5_gram133_run0 0 0 2 8 (-181320498889142) false = box12112_5_gram133_left := by decide +kernel

private def box12112_5_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram133_run0 0 0 2 8 (-181320498889142) true).map Grid.toRows)
private def box12112_5_gram133_right : Option (Grid 12) := box12112_5_gram133_rightRows.map Grid.ofRows
private theorem box12112_5_gram133_right_eq : splitChild? row12112Orientation.signs box12112_5_gram133_run0 0 0 2 8 (-181320498889142) true = box12112_5_gram133_right := by decide +kernel

private def box12112_5_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram133_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_5_gram134_run0 : Option (Grid 12) := box12112_5_gram134_run0Rows.map Grid.ofRows
private theorem box12112_5_gram134_run0_eq : (box12112_5_gram133_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_5_gram134_run0 := by decide +kernel

private theorem box12112_5_gram134_run : box12112_5_gram133_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_5_gram134_run0 :=
  box12112_5_gram134_run0_eq

def box12112_5_gram134 : Tree 12 := .close 1 0x8120
private theorem box12112_5_gram134_checked : box12112_5_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram133_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram134_run (by decide +kernel)

private def box12112_5_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram133_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_5_gram135_run0 : Option (Grid 12) := box12112_5_gram135_run0Rows.map Grid.ofRows
private theorem box12112_5_gram135_run0_eq : (box12112_5_gram133_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_5_gram135_run0 := by decide +kernel

private theorem box12112_5_gram135_run : box12112_5_gram133_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_5_gram135_run0 :=
  box12112_5_gram135_run0_eq

private def box12112_5_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram135_run0 0 0 2 3 (31580955395950) false).map Grid.toRows)
private def box12112_5_gram135_left : Option (Grid 12) := box12112_5_gram135_leftRows.map Grid.ofRows
private theorem box12112_5_gram135_left_eq : splitChild? row12112Orientation.signs box12112_5_gram135_run0 0 0 2 3 (31580955395950) false = box12112_5_gram135_left := by decide +kernel

private def box12112_5_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram135_run0 0 0 2 3 (31580955395950) true).map Grid.toRows)
private def box12112_5_gram135_right : Option (Grid 12) := box12112_5_gram135_rightRows.map Grid.ofRows
private theorem box12112_5_gram135_right_eq : splitChild? row12112Orientation.signs box12112_5_gram135_run0 0 0 2 3 (31580955395950) true = box12112_5_gram135_right := by decide +kernel

private def box12112_5_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram135_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372728575327285753242107285b1657283b263753251322130))).map Grid.toRows)
private def box12112_5_gram136_run0 : Option (Grid 12) := box12112_5_gram136_run0Rows.map Grid.ofRows
private theorem box12112_5_gram136_run0_eq : (box12112_5_gram135_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372728575327285753242107285b1657283b263753251322130)) = box12112_5_gram136_run0 := by decide +kernel

private theorem box12112_5_gram136_run : box12112_5_gram135_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372728575327285753242107285b1657283b263753251322130) = box12112_5_gram136_run0 :=
  box12112_5_gram136_run0_eq

private def box12112_5_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram136_run0 0 0 3 6 (-634304358320) false).map Grid.toRows)
private def box12112_5_gram136_left : Option (Grid 12) := box12112_5_gram136_leftRows.map Grid.ofRows
private theorem box12112_5_gram136_left_eq : splitChild? row12112Orientation.signs box12112_5_gram136_run0 0 0 3 6 (-634304358320) false = box12112_5_gram136_left := by decide +kernel

private def box12112_5_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram136_run0 0 0 3 6 (-634304358320) true).map Grid.toRows)
private def box12112_5_gram136_right : Option (Grid 12) := box12112_5_gram136_rightRows.map Grid.ofRows
private theorem box12112_5_gram136_right_eq : splitChild? row12112Orientation.signs box12112_5_gram136_run0 0 0 3 6 (-634304358320) true = box12112_5_gram136_right := by decide +kernel

private def box12112_5_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram136_left.bind (run row12112Orientation.signs 13 0x54bab563b263b372b263b372b26351635063b372653261326032))).map Grid.toRows)
private def box12112_5_gram137_run0 : Option (Grid 12) := box12112_5_gram137_run0Rows.map Grid.ofRows
private theorem box12112_5_gram137_run0_eq : (box12112_5_gram136_left.bind (run row12112Orientation.signs 13 0x54bab563b263b372b263b372b26351635063b372653261326032)) = box12112_5_gram137_run0 := by decide +kernel

private theorem box12112_5_gram137_run : box12112_5_gram136_left.bind (run row12112Orientation.signs 13 0x54bab563b263b372b263b372b26351635063b372653261326032) = box12112_5_gram137_run0 :=
  box12112_5_gram137_run0_eq

private def box12112_5_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram137_run0 0 0 2 8 (-169532652904057) false).map Grid.toRows)
private def box12112_5_gram137_left : Option (Grid 12) := box12112_5_gram137_leftRows.map Grid.ofRows
private theorem box12112_5_gram137_left_eq : splitChild? row12112Orientation.signs box12112_5_gram137_run0 0 0 2 8 (-169532652904057) false = box12112_5_gram137_left := by decide +kernel

private def box12112_5_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram137_run0 0 0 2 8 (-169532652904057) true).map Grid.toRows)
private def box12112_5_gram137_right : Option (Grid 12) := box12112_5_gram137_rightRows.map Grid.ofRows
private theorem box12112_5_gram137_right_eq : splitChild? row12112Orientation.signs box12112_5_gram137_run0 0 0 2 8 (-169532652904057) true = box12112_5_gram137_right := by decide +kernel

private def box12112_5_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram137_left.bind (run row12112Orientation.signs 32 0xa2b3a253b372a34143214310a3b742964365b2636453425343b2b372a17292714251405154baa7b5a285b563b263b3729172b43271324251431054baa8b57285b5637563b263b372405192867683728350828652b8328632))).map Grid.toRows)
private def box12112_5_gram138_run0 : Option (Grid 12) := box12112_5_gram138_run0Rows.map Grid.ofRows
private theorem box12112_5_gram138_run0_eq : (box12112_5_gram137_left.bind (run row12112Orientation.signs 32 0xa2b3a253b372a34143214310a3b742964365b2636453425343b2b372a17292714251405154baa7b5a285b563b263b3729172b43271324251431054baa8b57285b5637563b263b372405192867683728350828652b8328632)) = box12112_5_gram138_run0 := by decide +kernel

private def box12112_5_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram138_run0.bind (run row12112Orientation.signs 12 0xa2b3a253b372a34143214310a3b742964365b26364534253))).map Grid.toRows)
private def box12112_5_gram138_run32 : Option (Grid 12) := box12112_5_gram138_run32Rows.map Grid.ofRows
private theorem box12112_5_gram138_run32_eq : (box12112_5_gram138_run0.bind (run row12112Orientation.signs 12 0xa2b3a253b372a34143214310a3b742964365b26364534253)) = box12112_5_gram138_run32 := by decide +kernel

private theorem box12112_5_gram138_run : box12112_5_gram137_left.bind (run row12112Orientation.signs 44 0xa2b3a253b372a34143214310a3b742964365b2636453425343b2b372a17292714251405154baa7b5a285b563b263b3729172b43271324251431054baa8b57285b5637563b263b372405192867683728350828652b8328632) = box12112_5_gram138_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xa2b3a253b372a34143214310a3b742964365b2636453425343b2b372a17292714251405154baa7b5a285b563b263b3729172b43271324251431054baa8b57285b5637563b263b372405192867683728350828652b8328632 box12112_5_gram138_run0_eq (box12112_5_gram138_run32_eq)

def box12112_5_gram138 : Tree 12 := .close 44 0xa2b3a253b372a34143214310a3b742964365b2636453425343b2b372a17292714251405154baa7b5a285b563b263b3729172b43271324251431054baa8b57285b5637563b263b372405192867683728350828652b8328632
private theorem box12112_5_gram138_checked : box12112_5_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram137_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram138_run (by decide +kernel)

private def box12112_5_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram137_right.bind (run row12112Orientation.signs 16 0xb1a4a154b45354bab432b1324310403143b2b372425154bab563b263b3727285))).map Grid.toRows)
private def box12112_5_gram139_run0 : Option (Grid 12) := box12112_5_gram139_run0Rows.map Grid.ofRows
private theorem box12112_5_gram139_run0_eq : (box12112_5_gram137_right.bind (run row12112Orientation.signs 16 0xb1a4a154b45354bab432b1324310403143b2b372425154bab563b263b3727285)) = box12112_5_gram139_run0 := by decide +kernel

private theorem box12112_5_gram139_run : box12112_5_gram137_right.bind (run row12112Orientation.signs 16 0xb1a4a154b45354bab432b1324310403143b2b372425154bab563b263b3727285) = box12112_5_gram139_run0 :=
  box12112_5_gram139_run0_eq

def box12112_5_gram139 : Tree 12 := .close 16 0xb1a4a154b45354bab432b1324310403143b2b372425154bab563b263b3727285
private theorem box12112_5_gram139_checked : box12112_5_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram137_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram139_run (by decide +kernel)

def box12112_5_gram137 : Tree 12 := .split 13 0x54bab563b263b372b263b372b26351635063b372653261326032 2 8 (-169532652904057) box12112_5_gram138 box12112_5_gram139
private theorem box12112_5_gram137_checked : box12112_5_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram136_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram137_run box12112_5_gram137_left_eq box12112_5_gram137_right_eq box12112_5_gram138_checked box12112_5_gram139_checked

private def box12112_5_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram136_right.bind (run row12112Orientation.signs 19 0x3041436554bab563b4324310403143b2b372425154bab563b263b372b2635163b37265326132))).map Grid.toRows)
private def box12112_5_gram140_run0 : Option (Grid 12) := box12112_5_gram140_run0Rows.map Grid.ofRows
private theorem box12112_5_gram140_run0_eq : (box12112_5_gram136_right.bind (run row12112Orientation.signs 19 0x3041436554bab563b4324310403143b2b372425154bab563b263b372b2635163b37265326132)) = box12112_5_gram140_run0 := by decide +kernel

private theorem box12112_5_gram140_run : box12112_5_gram136_right.bind (run row12112Orientation.signs 19 0x3041436554bab563b4324310403143b2b372425154bab563b263b372b2635163b37265326132) = box12112_5_gram140_run0 :=
  box12112_5_gram140_run0_eq

def box12112_5_gram140 : Tree 12 := .close 19 0x3041436554bab563b4324310403143b2b372425154bab563b263b372b2635163b37265326132
private theorem box12112_5_gram140_checked : box12112_5_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram136_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram140_run (by decide +kernel)

def box12112_5_gram136 : Tree 12 := .split 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372728575327285753242107285b1657283b263753251322130 3 6 (-634304358320) box12112_5_gram137 box12112_5_gram140
private theorem box12112_5_gram136_checked : box12112_5_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram135_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram136_run box12112_5_gram136_left_eq box12112_5_gram136_right_eq box12112_5_gram137_checked box12112_5_gram140_checked

private def box12112_5_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram135_right.bind (run row12112Orientation.signs 29 0x61946481869084906480908686909071403180527032503284914391728391837183506386539362906281528632813261325132603292712130))).map Grid.toRows)
private def box12112_5_gram141_run0 : Option (Grid 12) := box12112_5_gram141_run0Rows.map Grid.ofRows
private theorem box12112_5_gram141_run0_eq : (box12112_5_gram135_right.bind (run row12112Orientation.signs 29 0x61946481869084906480908686909071403180527032503284914391728391837183506386539362906281528632813261325132603292712130)) = box12112_5_gram141_run0 := by decide +kernel

private theorem box12112_5_gram141_run : box12112_5_gram135_right.bind (run row12112Orientation.signs 29 0x61946481869084906480908686909071403180527032503284914391728391837183506386539362906281528632813261325132603292712130) = box12112_5_gram141_run0 :=
  box12112_5_gram141_run0_eq

def box12112_5_gram141 : Tree 12 := .close 29 0x61946481869084906480908686909071403180527032503284914391728391837183506386539362906281528632813261325132603292712130
private theorem box12112_5_gram141_checked : box12112_5_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram135_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram141_run (by decide +kernel)

def box12112_5_gram135 : Tree 12 := .split 1 0x7285 2 3 (31580955395950) box12112_5_gram136 box12112_5_gram141
private theorem box12112_5_gram135_checked : box12112_5_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram133_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram135_run box12112_5_gram135_left_eq box12112_5_gram135_right_eq box12112_5_gram136_checked box12112_5_gram141_checked

def box12112_5_gram133 : Tree 12 := .split 6 0x756376835163516265326132 2 8 (-181320498889142) box12112_5_gram134 box12112_5_gram135
private theorem box12112_5_gram133_checked : box12112_5_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram113_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram133_run box12112_5_gram133_left_eq box12112_5_gram133_right_eq box12112_5_gram134_checked box12112_5_gram135_checked

def box12112_5_gram113 : Tree 12 := .split 3 0x728386322130 3 6 (-12724333488769) box12112_5_gram114 box12112_5_gram133
private theorem box12112_5_gram113_checked : box12112_5_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram112_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram113_run box12112_5_gram113_left_eq box12112_5_gram113_right_eq box12112_5_gram114_checked box12112_5_gram133_checked

private def box12112_5_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram112_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_5_gram142_run0 : Option (Grid 12) := box12112_5_gram142_run0Rows.map Grid.ofRows
private theorem box12112_5_gram142_run0_eq : (box12112_5_gram112_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_5_gram142_run0 := by decide +kernel

private theorem box12112_5_gram142_run : box12112_5_gram112_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_5_gram142_run0 :=
  box12112_5_gram142_run0_eq

def box12112_5_gram142 : Tree 12 := .close 1 0x8032
private theorem box12112_5_gram142_checked : box12112_5_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram112_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram142_run (by decide +kernel)

def box12112_5_gram112 : Tree 12 := .split 0 0x0 2 3 (46871255693952) box12112_5_gram113 box12112_5_gram142
theorem box12112_5_gram112_checked : box12112_5_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram111_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram112_run box12112_5_gram112_left_eq box12112_5_gram112_right_eq box12112_5_gram113_checked box12112_5_gram142_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
