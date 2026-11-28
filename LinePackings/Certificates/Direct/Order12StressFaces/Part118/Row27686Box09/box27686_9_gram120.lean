module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_9_gram120_run : box27686_9_gram119_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram119_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram119_left

private def box27686_9_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram119_left 0 0 1 7 (-135438415910918) false).map Grid.toRows)
private def box27686_9_gram120_left : Option (Grid 12) := box27686_9_gram120_leftRows.map Grid.ofRows
private theorem box27686_9_gram120_left_eq : splitChild? row27686Orientation.signs box27686_9_gram119_left 0 0 1 7 (-135438415910918) false = box27686_9_gram120_left := by decide +kernel

private def box27686_9_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram119_left 0 0 1 7 (-135438415910918) true).map Grid.toRows)
private def box27686_9_gram120_right : Option (Grid 12) := box27686_9_gram120_rightRows.map Grid.ofRows
private theorem box27686_9_gram120_right_eq : splitChild? row27686Orientation.signs box27686_9_gram119_left 0 0 1 7 (-135438415910918) true = box27686_9_gram120_right := by decide +kernel

private def box27686_9_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram120_left.bind (run row27686Orientation.signs 15 0x87938493809198319173907397409140907397404031a974437197417031))).map Grid.toRows)
private def box27686_9_gram121_run0 : Option (Grid 12) := box27686_9_gram121_run0Rows.map Grid.ofRows
private theorem box27686_9_gram121_run0_eq : (box27686_9_gram120_left.bind (run row27686Orientation.signs 15 0x87938493809198319173907397409140907397404031a974437197417031)) = box27686_9_gram121_run0 := by decide +kernel

private theorem box27686_9_gram121_run : box27686_9_gram120_left.bind (run row27686Orientation.signs 15 0x87938493809198319173907397409140907397404031a974437197417031) = box27686_9_gram121_run0 :=
  box27686_9_gram121_run0_eq

private def box27686_9_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram121_run0 0 0 1 10 (135438415910916) false).map Grid.toRows)
private def box27686_9_gram121_left : Option (Grid 12) := box27686_9_gram121_leftRows.map Grid.ofRows
private theorem box27686_9_gram121_left_eq : splitChild? row27686Orientation.signs box27686_9_gram121_run0 0 0 1 10 (135438415910916) false = box27686_9_gram121_left := by decide +kernel

private def box27686_9_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram121_run0 0 0 1 10 (135438415910916) true).map Grid.toRows)
private def box27686_9_gram121_right : Option (Grid 12) := box27686_9_gram121_rightRows.map Grid.ofRows
private theorem box27686_9_gram121_right_eq : splitChild? row27686Orientation.signs box27686_9_gram121_run0 0 0 1 10 (135438415910916) true = box27686_9_gram121_right := by decide +kernel

private def box27686_9_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram121_left.bind (run row27686Orientation.signs 22 0x90a7a09790a4a094a983a341a490984084a787a380a3a983a341a490a940a983a051a341a041507375a1a471))).map Grid.toRows)
private def box27686_9_gram122_run0 : Option (Grid 12) := box27686_9_gram122_run0Rows.map Grid.ofRows
private theorem box27686_9_gram122_run0_eq : (box27686_9_gram121_left.bind (run row27686Orientation.signs 22 0x90a7a09790a4a094a983a341a490984084a787a380a3a983a341a490a940a983a051a341a041507375a1a471)) = box27686_9_gram122_run0 := by decide +kernel

private theorem box27686_9_gram122_run : box27686_9_gram121_left.bind (run row27686Orientation.signs 22 0x90a7a09790a4a094a983a341a490984084a787a380a3a983a341a490a940a983a051a341a041507375a1a471) = box27686_9_gram122_run0 :=
  box27686_9_gram122_run0_eq

def box27686_9_gram122 : Tree 12 := .close 22 0x90a7a09790a4a094a983a341a490984084a787a380a3a983a341a490a940a983a051a341a041507375a1a471
private theorem box27686_9_gram122_checked : box27686_9_gram122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram121_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram122_run (by decide +kernel)

private def box27686_9_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram121_right.bind (run row27686Orientation.signs 16 0x84a787938493984084a78793984084a787a380a3a051a341a041507375a1a471))).map Grid.toRows)
private def box27686_9_gram123_run0 : Option (Grid 12) := box27686_9_gram123_run0Rows.map Grid.ofRows
private theorem box27686_9_gram123_run0_eq : (box27686_9_gram121_right.bind (run row27686Orientation.signs 16 0x84a787938493984084a78793984084a787a380a3a051a341a041507375a1a471)) = box27686_9_gram123_run0 := by decide +kernel

private theorem box27686_9_gram123_run : box27686_9_gram121_right.bind (run row27686Orientation.signs 16 0x84a787938493984084a78793984084a787a380a3a051a341a041507375a1a471) = box27686_9_gram123_run0 :=
  box27686_9_gram123_run0_eq

private def box27686_9_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram123_run0 0 0 3 7 (-23039055209433) false).map Grid.toRows)
private def box27686_9_gram123_left : Option (Grid 12) := box27686_9_gram123_leftRows.map Grid.ofRows
private theorem box27686_9_gram123_left_eq : splitChild? row27686Orientation.signs box27686_9_gram123_run0 0 0 3 7 (-23039055209433) false = box27686_9_gram123_left := by decide +kernel

private def box27686_9_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram123_run0 0 0 3 7 (-23039055209433) true).map Grid.toRows)
private def box27686_9_gram123_right : Option (Grid 12) := box27686_9_gram123_rightRows.map Grid.ofRows
private theorem box27686_9_gram123_right_eq : splitChild? row27686Orientation.signs box27686_9_gram123_run0 0 0 3 7 (-23039055209433) true = box27686_9_gram123_right := by decide +kernel

private def box27686_9_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram123_left.bind (run row27686Orientation.signs 32 0x73b575b3b7a375a3b793b573ba81b3a9b7a8b198a387b37587a375a3b193ba83a983b783a973b573b7a8b398a38787a375a398739870a38787a3a38787a3879398409740a38787a3879384938471a34140319870a940974084a787a387939073a371437170319840))).map Grid.toRows)
private def box27686_9_gram124_run0 : Option (Grid 12) := box27686_9_gram124_run0Rows.map Grid.ofRows
private theorem box27686_9_gram124_run0_eq : (box27686_9_gram123_left.bind (run row27686Orientation.signs 32 0x73b575b3b7a375a3b793b573ba81b3a9b7a8b198a387b37587a375a3b193ba83a983b783a973b573b7a8b398a38787a375a398739870a38787a3a38787a3879398409740a38787a3879384938471a34140319870a940974084a787a387939073a371437170319840)) = box27686_9_gram124_run0 := by decide +kernel

private def box27686_9_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram124_run0.bind (run row27686Orientation.signs 20 0x73b575b3b7a375a3b793b573ba81b3a9b7a8b198a387b37587a375a3b193ba83a983b783a973b573))).map Grid.toRows)
private def box27686_9_gram124_run32 : Option (Grid 12) := box27686_9_gram124_run32Rows.map Grid.ofRows
private theorem box27686_9_gram124_run32_eq : (box27686_9_gram124_run0.bind (run row27686Orientation.signs 20 0x73b575b3b7a375a3b793b573ba81b3a9b7a8b198a387b37587a375a3b193ba83a983b783a973b573)) = box27686_9_gram124_run32 := by decide +kernel

private theorem box27686_9_gram124_run : box27686_9_gram123_left.bind (run row27686Orientation.signs 52 0x73b575b3b7a375a3b793b573ba81b3a9b7a8b198a387b37587a375a3b193ba83a983b783a973b573b7a8b398a38787a375a398739870a38787a3a38787a3879398409740a38787a3879384938471a34140319870a940974084a787a387939073a371437170319840) = box27686_9_gram124_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x73b575b3b7a375a3b793b573ba81b3a9b7a8b198a387b37587a375a3b193ba83a983b783a973b573b7a8b398a38787a375a398739870a38787a3a38787a3879398409740a38787a3879384938471a34140319870a940974084a787a387939073a371437170319840 box27686_9_gram124_run0_eq (box27686_9_gram124_run32_eq)

def box27686_9_gram124 : Tree 12 := .close 52 0x73b575b3b7a375a3b793b573ba81b3a9b7a8b198a387b37587a375a3b193ba83a983b783a973b573b7a8b398a38787a375a398739870a38787a3a38787a3879398409740a38787a3879384938471a34140319870a940974084a787a387939073a371437170319840
private theorem box27686_9_gram124_checked : box27686_9_gram124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram123_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram124_run (by decide +kernel)

private def box27686_9_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram123_right.bind (run row27686Orientation.signs 32 0x40a9a9b89873a073ba81a940b198a38787a3b19398738173a073b398a38787a3879398739870a38787a3a38787a387939870a38787a3a38787a380a387939840a38787938493809198409140849391739073809184719870974084a787a387939173907370319840))).map Grid.toRows)
private def box27686_9_gram125_run0 : Option (Grid 12) := box27686_9_gram125_run0Rows.map Grid.ofRows
private theorem box27686_9_gram125_run0_eq : (box27686_9_gram123_right.bind (run row27686Orientation.signs 32 0x40a9a9b89873a073ba81a940b198a38787a3b19398738173a073b398a38787a3879398739870a38787a3a38787a387939870a38787a3a38787a380a387939840a38787938493809198409140849391739073809184719870974084a787a387939173907370319840)) = box27686_9_gram125_run0 := by decide +kernel

private def box27686_9_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram125_run0.bind (run row27686Orientation.signs 20 0x40a9a9b89873a073ba81a940b198a38787a3b19398738173a073b398a38787a3879398739870a387))).map Grid.toRows)
private def box27686_9_gram125_run32 : Option (Grid 12) := box27686_9_gram125_run32Rows.map Grid.ofRows
private theorem box27686_9_gram125_run32_eq : (box27686_9_gram125_run0.bind (run row27686Orientation.signs 20 0x40a9a9b89873a073ba81a940b198a38787a3b19398738173a073b398a38787a3879398739870a387)) = box27686_9_gram125_run32 := by decide +kernel

private theorem box27686_9_gram125_run : box27686_9_gram123_right.bind (run row27686Orientation.signs 52 0x40a9a9b89873a073ba81a940b198a38787a3b19398738173a073b398a38787a3879398739870a38787a3a38787a387939870a38787a3a38787a380a387939840a38787938493809198409140849391739073809184719870974084a787a387939173907370319840) = box27686_9_gram125_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x40a9a9b89873a073ba81a940b198a38787a3b19398738173a073b398a38787a3879398739870a38787a3a38787a387939870a38787a3a38787a380a387939840a38787938493809198409140849391739073809184719870974084a787a387939173907370319840 box27686_9_gram125_run0_eq (box27686_9_gram125_run32_eq)

def box27686_9_gram125 : Tree 12 := .close 52 0x40a9a9b89873a073ba81a940b198a38787a3b19398738173a073b398a38787a3879398739870a38787a3a38787a387939870a38787a3a38787a380a387939840a38787938493809198409140849391739073809184719870974084a787a387939173907370319840
private theorem box27686_9_gram125_checked : box27686_9_gram125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram123_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram125_run (by decide +kernel)

def box27686_9_gram123 : Tree 12 := .split 16 0x84a787938493984084a78793984084a787a380a3a051a341a041507375a1a471 3 7 (-23039055209433) box27686_9_gram124 box27686_9_gram125
private theorem box27686_9_gram123_checked : box27686_9_gram123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram121_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram123_run box27686_9_gram123_left_eq box27686_9_gram123_right_eq box27686_9_gram124_checked box27686_9_gram125_checked

def box27686_9_gram121 : Tree 12 := .split 15 0x87938493809198319173907397409140907397404031a974437197417031 1 10 (135438415910916) box27686_9_gram122 box27686_9_gram123
private theorem box27686_9_gram121_checked : box27686_9_gram121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram120_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram121_run box27686_9_gram121_left_eq box27686_9_gram121_right_eq box27686_9_gram122_checked box27686_9_gram123_checked

private def box27686_9_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram120_right.bind (run row27686Orientation.signs 11 0x9831974091738091a941403197409143437197417031))).map Grid.toRows)
private def box27686_9_gram126_run0 : Option (Grid 12) := box27686_9_gram126_run0Rows.map Grid.ofRows
private theorem box27686_9_gram126_run0_eq : (box27686_9_gram120_right.bind (run row27686Orientation.signs 11 0x9831974091738091a941403197409143437197417031)) = box27686_9_gram126_run0 := by decide +kernel

private theorem box27686_9_gram126_run : box27686_9_gram120_right.bind (run row27686Orientation.signs 11 0x9831974091738091a941403197409143437197417031) = box27686_9_gram126_run0 :=
  box27686_9_gram126_run0_eq

private def box27686_9_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram126_run0 0 0 1 10 (135438415910916) false).map Grid.toRows)
private def box27686_9_gram126_left : Option (Grid 12) := box27686_9_gram126_leftRows.map Grid.ofRows
private theorem box27686_9_gram126_left_eq : splitChild? row27686Orientation.signs box27686_9_gram126_run0 0 0 1 10 (135438415910916) false = box27686_9_gram126_left := by decide +kernel

private def box27686_9_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram126_run0 0 0 1 10 (135438415910916) true).map Grid.toRows)
private def box27686_9_gram126_right : Option (Grid 12) := box27686_9_gram126_rightRows.map Grid.ofRows
private theorem box27686_9_gram126_right_eq : splitChild? row27686Orientation.signs box27686_9_gram126_run0 0 0 1 10 (135438415910916) true = box27686_9_gram126_right := by decide +kernel

private def box27686_9_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram126_left.bind (run row27686Orientation.signs 6 0xa051a341a041504154a1a471))).map Grid.toRows)
private def box27686_9_gram127_run0 : Option (Grid 12) := box27686_9_gram127_run0Rows.map Grid.ofRows
private theorem box27686_9_gram127_run0_eq : (box27686_9_gram126_left.bind (run row27686Orientation.signs 6 0xa051a341a041504154a1a471)) = box27686_9_gram127_run0 := by decide +kernel

private theorem box27686_9_gram127_run : box27686_9_gram126_left.bind (run row27686Orientation.signs 6 0xa051a341a041504154a1a471) = box27686_9_gram127_run0 :=
  box27686_9_gram127_run0_eq

private def box27686_9_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram127_run0 0 0 3 7 (-23039055209433) false).map Grid.toRows)
private def box27686_9_gram127_left : Option (Grid 12) := box27686_9_gram127_leftRows.map Grid.ofRows
private theorem box27686_9_gram127_left_eq : splitChild? row27686Orientation.signs box27686_9_gram127_run0 0 0 3 7 (-23039055209433) false = box27686_9_gram127_left := by decide +kernel

private def box27686_9_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram127_run0 0 0 3 7 (-23039055209433) true).map Grid.toRows)
private def box27686_9_gram127_right : Option (Grid 12) := box27686_9_gram127_rightRows.map Grid.ofRows
private theorem box27686_9_gram127_right_eq : splitChild? row27686Orientation.signs box27686_9_gram127_run0 0 0 3 7 (-23039055209433) true = box27686_9_gram127_right := by decide +kernel

private def box27686_9_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram127_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031))).map Grid.toRows)
private def box27686_9_gram128_run0 : Option (Grid 12) := box27686_9_gram128_run0Rows.map Grid.ofRows
private theorem box27686_9_gram128_run0_eq : (box27686_9_gram127_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031)) = box27686_9_gram128_run0 := by decide +kernel

private theorem box27686_9_gram128_run : box27686_9_gram127_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031) = box27686_9_gram128_run0 :=
  box27686_9_gram128_run0_eq

def box27686_9_gram128 : Tree 12 := .close 7 0x73a887939871974087a3a3717031
private theorem box27686_9_gram128_checked : box27686_9_gram128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram127_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram128_run (by decide +kernel)

private def box27686_9_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram127_right.bind (run row27686Orientation.signs 26 0x73a88793a341a490984097408493a9839073809198718471a341a490a9409740914084a787a380a38793a98391739073a3717031))).map Grid.toRows)
private def box27686_9_gram129_run0 : Option (Grid 12) := box27686_9_gram129_run0Rows.map Grid.ofRows
private theorem box27686_9_gram129_run0_eq : (box27686_9_gram127_right.bind (run row27686Orientation.signs 26 0x73a88793a341a490984097408493a9839073809198718471a341a490a9409740914084a787a380a38793a98391739073a3717031)) = box27686_9_gram129_run0 := by decide +kernel

private theorem box27686_9_gram129_run : box27686_9_gram127_right.bind (run row27686Orientation.signs 26 0x73a88793a341a490984097408493a9839073809198718471a341a490a9409740914084a787a380a38793a98391739073a3717031) = box27686_9_gram129_run0 :=
  box27686_9_gram129_run0_eq

def box27686_9_gram129 : Tree 12 := .close 26 0x73a88793a341a490984097408493a9839073809198718471a341a490a9409740914084a787a380a38793a98391739073a3717031
private theorem box27686_9_gram129_checked : box27686_9_gram129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram127_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram129_run (by decide +kernel)

def box27686_9_gram127 : Tree 12 := .split 6 0xa051a341a041504154a1a471 3 7 (-23039055209433) box27686_9_gram128 box27686_9_gram129
private theorem box27686_9_gram127_checked : box27686_9_gram127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram126_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram127_run box27686_9_gram127_left_eq box27686_9_gram127_right_eq box27686_9_gram128_checked box27686_9_gram129_checked

private def box27686_9_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram126_right.bind (run row27686Orientation.signs 14 0x984087938493984084a787a380a387938493a051a341a04175a1a471))).map Grid.toRows)
private def box27686_9_gram130_run0 : Option (Grid 12) := box27686_9_gram130_run0Rows.map Grid.ofRows
private theorem box27686_9_gram130_run0_eq : (box27686_9_gram126_right.bind (run row27686Orientation.signs 14 0x984087938493984084a787a380a387938493a051a341a04175a1a471)) = box27686_9_gram130_run0 := by decide +kernel

private theorem box27686_9_gram130_run : box27686_9_gram126_right.bind (run row27686Orientation.signs 14 0x984087938493984084a787a380a387938493a051a341a04175a1a471) = box27686_9_gram130_run0 :=
  box27686_9_gram130_run0_eq

private def box27686_9_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram130_run0 0 0 3 7 (-23039055209433) false).map Grid.toRows)
private def box27686_9_gram130_left : Option (Grid 12) := box27686_9_gram130_leftRows.map Grid.ofRows
private theorem box27686_9_gram130_left_eq : splitChild? row27686Orientation.signs box27686_9_gram130_run0 0 0 3 7 (-23039055209433) false = box27686_9_gram130_left := by decide +kernel

private def box27686_9_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram130_run0 0 0 3 7 (-23039055209433) true).map Grid.toRows)
private def box27686_9_gram130_right : Option (Grid 12) := box27686_9_gram130_rightRows.map Grid.ofRows
private theorem box27686_9_gram130_right_eq : splitChild? row27686Orientation.signs box27686_9_gram130_run0 0 0 3 7 (-23039055209433) true = box27686_9_gram130_right := by decide +kernel

private def box27686_9_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram130_left.bind (run row27686Orientation.signs 31 0x98b1b1a5b573b397b7a8ba81b781b1988793b193b398987391739840974080a3849380918471a0414031984084a787a38793849391738073a37143717031))).map Grid.toRows)
private def box27686_9_gram131_run0 : Option (Grid 12) := box27686_9_gram131_run0Rows.map Grid.ofRows
private theorem box27686_9_gram131_run0_eq : (box27686_9_gram130_left.bind (run row27686Orientation.signs 31 0x98b1b1a5b573b397b7a8ba81b781b1988793b193b398987391739840974080a3849380918471a0414031984084a787a38793849391738073a37143717031)) = box27686_9_gram131_run0 := by decide +kernel

private theorem box27686_9_gram131_run : box27686_9_gram130_left.bind (run row27686Orientation.signs 31 0x98b1b1a5b573b397b7a8ba81b781b1988793b193b398987391739840974080a3849380918471a0414031984084a787a38793849391738073a37143717031) = box27686_9_gram131_run0 :=
  box27686_9_gram131_run0_eq

def box27686_9_gram131 : Tree 12 := .close 31 0x98b1b1a5b573b397b7a8ba81b781b1988793b193b398987391739840974080a3849380918471a0414031984084a787a38793849391738073a37143717031
private theorem box27686_9_gram131_checked : box27686_9_gram131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram130_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram131_run (by decide +kernel)

private theorem box27686_9_gram132_run : box27686_9_gram130_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram130_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram130_right

private def box27686_9_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram130_right 0 0 1 7 (-123738974783875) false).map Grid.toRows)
private def box27686_9_gram132_left : Option (Grid 12) := box27686_9_gram132_leftRows.map Grid.ofRows
private theorem box27686_9_gram132_left_eq : splitChild? row27686Orientation.signs box27686_9_gram130_right 0 0 1 7 (-123738974783875) false = box27686_9_gram132_left := by decide +kernel

private def box27686_9_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram130_right 0 0 1 7 (-123738974783875) true).map Grid.toRows)
private def box27686_9_gram132_right : Option (Grid 12) := box27686_9_gram132_rightRows.map Grid.ofRows
private theorem box27686_9_gram132_right_eq : splitChild? row27686Orientation.signs box27686_9_gram130_right 0 0 1 7 (-123738974783875) true = box27686_9_gram132_right := by decide +kernel

private def box27686_9_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram132_left.bind (run row27686Orientation.signs 23 0x71a9a9b89873ba81b19887a3b1939873917381739740b398a3878793987340319840974087a38471a37143717031))).map Grid.toRows)
private def box27686_9_gram133_run0 : Option (Grid 12) := box27686_9_gram133_run0Rows.map Grid.ofRows
private theorem box27686_9_gram133_run0_eq : (box27686_9_gram132_left.bind (run row27686Orientation.signs 23 0x71a9a9b89873ba81b19887a3b1939873917381739740b398a3878793987340319840974087a38471a37143717031)) = box27686_9_gram133_run0 := by decide +kernel

private theorem box27686_9_gram133_run : box27686_9_gram132_left.bind (run row27686Orientation.signs 23 0x71a9a9b89873ba81b19887a3b1939873917381739740b398a3878793987340319840974087a38471a37143717031) = box27686_9_gram133_run0 :=
  box27686_9_gram133_run0_eq

def box27686_9_gram133 : Tree 12 := .close 23 0x71a9a9b89873ba81b19887a3b1939873917381739740b398a3878793987340319840974087a38471a37143717031
private theorem box27686_9_gram133_checked : box27686_9_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram132_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram133_run (by decide +kernel)

private def box27686_9_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram132_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b3a9a9b8b7a8b375b265b573ba81b781a940b7a8b398b1988793b1939083987391738173809197409140b39875a3879398735273917390738073a041403132709840974087a375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_9_gram134_run0 : Option (Grid 12) := box27686_9_gram134_run0Rows.map Grid.ofRows
private theorem box27686_9_gram134_run0_eq : (box27686_9_gram132_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b3a9a9b8b7a8b375b265b573ba81b781a940b7a8b398b1988793b1939083987391738173809197409140b39875a3879398735273917390738073a041403132709840974087a375a1a4718471a37143717031)) = box27686_9_gram134_run0 := by decide +kernel

private def box27686_9_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram134_run0.bind (run row27686Orientation.signs 14 0xb265b573b273b753b732b3a9a9b8b7a8b375b265b573ba81b781a940))).map Grid.toRows)
private def box27686_9_gram134_run32 : Option (Grid 12) := box27686_9_gram134_run32Rows.map Grid.ofRows
private theorem box27686_9_gram134_run32_eq : (box27686_9_gram134_run0.bind (run row27686Orientation.signs 14 0xb265b573b273b753b732b3a9a9b8b7a8b375b265b573ba81b781a940)) = box27686_9_gram134_run32 := by decide +kernel

private theorem box27686_9_gram134_run : box27686_9_gram132_right.bind (run row27686Orientation.signs 46 0xb265b573b273b753b732b3a9a9b8b7a8b375b265b573ba81b781a940b7a8b398b1988793b1939083987391738173809197409140b39875a3879398735273917390738073a041403132709840974087a375a1a4718471a37143717031) = box27686_9_gram134_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xb265b573b273b753b732b3a9a9b8b7a8b375b265b573ba81b781a940b7a8b398b1988793b1939083987391738173809197409140b39875a3879398735273917390738073a041403132709840974087a375a1a4718471a37143717031 box27686_9_gram134_run0_eq (box27686_9_gram134_run32_eq)

def box27686_9_gram134 : Tree 12 := .close 46 0xb265b573b273b753b732b3a9a9b8b7a8b375b265b573ba81b781a940b7a8b398b1988793b1939083987391738173809197409140b39875a3879398735273917390738073a041403132709840974087a375a1a4718471a37143717031
private theorem box27686_9_gram134_checked : box27686_9_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram132_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram134_run (by decide +kernel)

def box27686_9_gram132 : Tree 12 := .split 0 0x0 1 7 (-123738974783875) box27686_9_gram133 box27686_9_gram134
private theorem box27686_9_gram132_checked : box27686_9_gram132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram130_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram132_run box27686_9_gram132_left_eq box27686_9_gram132_right_eq box27686_9_gram133_checked box27686_9_gram134_checked

def box27686_9_gram130 : Tree 12 := .split 14 0x984087938493984084a787a380a387938493a051a341a04175a1a471 3 7 (-23039055209433) box27686_9_gram131 box27686_9_gram132
private theorem box27686_9_gram130_checked : box27686_9_gram130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram126_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram130_run box27686_9_gram130_left_eq box27686_9_gram130_right_eq box27686_9_gram131_checked box27686_9_gram132_checked

def box27686_9_gram126 : Tree 12 := .split 11 0x9831974091738091a941403197409143437197417031 1 10 (135438415910916) box27686_9_gram127 box27686_9_gram130
private theorem box27686_9_gram126_checked : box27686_9_gram126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram120_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram126_run box27686_9_gram126_left_eq box27686_9_gram126_right_eq box27686_9_gram127_checked box27686_9_gram130_checked

def box27686_9_gram120 : Tree 12 := .split 0 0x0 1 7 (-135438415910918) box27686_9_gram121 box27686_9_gram126
theorem box27686_9_gram120_checked : box27686_9_gram120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram119_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram120_run box27686_9_gram120_left_eq box27686_9_gram120_right_eq box27686_9_gram121_checked box27686_9_gram126_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
