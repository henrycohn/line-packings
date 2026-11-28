module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_18_gram1152_run : box27686_18_gram1151_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1151_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1151_left

private def box27686_18_gram1152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1151_left 0 0 1 7 (-92309950884087) false).map Grid.toRows)
private def box27686_18_gram1152_left : Option (Grid 12) := box27686_18_gram1152_leftRows.map Grid.ofRows
private theorem box27686_18_gram1152_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1151_left 0 0 1 7 (-92309950884087) false = box27686_18_gram1152_left := by decide +kernel

private def box27686_18_gram1152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1151_left 0 0 1 7 (-92309950884087) true).map Grid.toRows)
private def box27686_18_gram1152_right : Option (Grid 12) := box27686_18_gram1152_rightRows.map Grid.ofRows
private theorem box27686_18_gram1152_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1151_left 0 0 1 7 (-92309950884087) true = box27686_18_gram1152_right := by decide +kernel

private def box27686_18_gram1153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1152_left.bind (run row27686Orientation.signs 7 0x9741954192303210917321735471))).map Grid.toRows)
private def box27686_18_gram1153_run0 : Option (Grid 12) := box27686_18_gram1153_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1153_run0_eq : (box27686_18_gram1152_left.bind (run row27686Orientation.signs 7 0x9741954192303210917321735471)) = box27686_18_gram1153_run0 := by decide +kernel

private theorem box27686_18_gram1153_run : box27686_18_gram1152_left.bind (run row27686Orientation.signs 7 0x9741954192303210917321735471) = box27686_18_gram1153_run0 :=
  box27686_18_gram1153_run0_eq

private def box27686_18_gram1153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1153_run0 0 0 1 10 (181157075435972) false).map Grid.toRows)
private def box27686_18_gram1153_left : Option (Grid 12) := box27686_18_gram1153_leftRows.map Grid.ofRows
private theorem box27686_18_gram1153_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1153_run0 0 0 1 10 (181157075435972) false = box27686_18_gram1153_left := by decide +kernel

private def box27686_18_gram1153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1153_run0 0 0 1 10 (181157075435972) true).map Grid.toRows)
private def box27686_18_gram1153_right : Option (Grid 12) := box27686_18_gram1153_rightRows.map Grid.ofRows
private theorem box27686_18_gram1153_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1153_run0 0 0 1 10 (181157075435972) true = box27686_18_gram1153_right := by decide +kernel

private def box27686_18_gram1154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1153_left.bind (run row27686Orientation.signs 17 0xa98398408493984081a380a3a341a031403184a743a787a3a34143a787a1a471a341))).map Grid.toRows)
private def box27686_18_gram1154_run0 : Option (Grid 12) := box27686_18_gram1154_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1154_run0_eq : (box27686_18_gram1153_left.bind (run row27686Orientation.signs 17 0xa98398408493984081a380a3a341a031403184a743a787a3a34143a787a1a471a341)) = box27686_18_gram1154_run0 := by decide +kernel

private theorem box27686_18_gram1154_run : box27686_18_gram1153_left.bind (run row27686Orientation.signs 17 0xa98398408493984081a380a3a341a031403184a743a787a3a34143a787a1a471a341) = box27686_18_gram1154_run0 :=
  box27686_18_gram1154_run0_eq

private def box27686_18_gram1154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1154_run0 0 0 3 7 (28664644672305) false).map Grid.toRows)
private def box27686_18_gram1154_left : Option (Grid 12) := box27686_18_gram1154_leftRows.map Grid.ofRows
private theorem box27686_18_gram1154_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1154_run0 0 0 3 7 (28664644672305) false = box27686_18_gram1154_left := by decide +kernel

private def box27686_18_gram1154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1154_run0 0 0 3 7 (28664644672305) true).map Grid.toRows)
private def box27686_18_gram1154_right : Option (Grid 12) := box27686_18_gram1154_rightRows.map Grid.ofRows
private theorem box27686_18_gram1154_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1154_run0 0 0 3 7 (28664644672305) true = box27686_18_gram1154_right := by decide +kernel

private def box27686_18_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1154_left.bind (run row27686Orientation.signs 3 0x9840847187a3))).map Grid.toRows)
private def box27686_18_gram1155_run0 : Option (Grid 12) := box27686_18_gram1155_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1155_run0_eq : (box27686_18_gram1154_left.bind (run row27686Orientation.signs 3 0x9840847187a3)) = box27686_18_gram1155_run0 := by decide +kernel

private theorem box27686_18_gram1155_run : box27686_18_gram1154_left.bind (run row27686Orientation.signs 3 0x9840847187a3) = box27686_18_gram1155_run0 :=
  box27686_18_gram1155_run0_eq

private def box27686_18_gram1155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1155_run0 0 0 1 7 (-103808708221116) false).map Grid.toRows)
private def box27686_18_gram1155_left : Option (Grid 12) := box27686_18_gram1155_leftRows.map Grid.ofRows
private theorem box27686_18_gram1155_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1155_run0 0 0 1 7 (-103808708221116) false = box27686_18_gram1155_left := by decide +kernel

private def box27686_18_gram1155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1155_run0 0 0 1 7 (-103808708221116) true).map Grid.toRows)
private def box27686_18_gram1155_right : Option (Grid 12) := box27686_18_gram1155_rightRows.map Grid.ofRows
private theorem box27686_18_gram1155_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1155_run0 0 0 1 7 (-103808708221116) true = box27686_18_gram1155_right := by decide +kernel

private def box27686_18_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1155_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b7a8ba93b793b792ba32b398b375b2659873b573b792b265b573527392a0b7a88793ba83b783a9739740b39875a38793987390735371974087a375a392a3a983a273a0735371a051a34140313270a94075a3a0735073a47143717031))).map Grid.toRows)
private def box27686_18_gram1156_run0 : Option (Grid 12) := box27686_18_gram1156_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1156_run0_eq : (box27686_18_gram1155_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b7a8ba93b793b792ba32b398b375b2659873b573b792b265b573527392a0b7a88793ba83b783a9739740b39875a38793987390735371974087a375a392a3a983a273a0735371a051a34140313270a94075a3a0735073a47143717031)) = box27686_18_gram1156_run0 := by decide +kernel

private def box27686_18_gram1156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1156_run0.bind (run row27686Orientation.signs 17 0x52b6b573b273b7a8ba93b793b792ba32b398b375b2659873b573b792b265b5735273))).map Grid.toRows)
private def box27686_18_gram1156_run32 : Option (Grid 12) := box27686_18_gram1156_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1156_run32_eq : (box27686_18_gram1156_run0.bind (run row27686Orientation.signs 17 0x52b6b573b273b7a8ba93b793b792ba32b398b375b2659873b573b792b265b5735273)) = box27686_18_gram1156_run32 := by decide +kernel

private theorem box27686_18_gram1156_run : box27686_18_gram1155_left.bind (run row27686Orientation.signs 49 0x52b6b573b273b7a8ba93b793b792ba32b398b375b2659873b573b792b265b573527392a0b7a88793ba83b783a9739740b39875a38793987390735371974087a375a392a3a983a273a0735371a051a34140313270a94075a3a0735073a47143717031) = box27686_18_gram1156_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x52b6b573b273b7a8ba93b793b792ba32b398b375b2659873b573b792b265b573527392a0b7a88793ba83b783a9739740b39875a38793987390735371974087a375a392a3a983a273a0735371a051a34140313270a94075a3a0735073a47143717031 box27686_18_gram1156_run0_eq (box27686_18_gram1156_run32_eq)

def box27686_18_gram1156 : Tree 12 := .close 49 0x52b6b573b273b7a8ba93b793b792ba32b398b375b2659873b573b792b265b573527392a0b7a88793ba83b783a9739740b39875a38793987390735371974087a375a392a3a983a273a0735371a051a34140313270a94075a3a0735073a47143717031
private theorem box27686_18_gram1156_checked : box27686_18_gram1156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1155_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1156_run (by decide +kernel)

private def box27686_18_gram1157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1155_right.bind (run row27686Orientation.signs 23 0x503197409140b3a881a390a35371a3414031a94043a787a375a3a34140313270b193a07350739143a47143717031))).map Grid.toRows)
private def box27686_18_gram1157_run0 : Option (Grid 12) := box27686_18_gram1157_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1157_run0_eq : (box27686_18_gram1155_right.bind (run row27686Orientation.signs 23 0x503197409140b3a881a390a35371a3414031a94043a787a375a3a34140313270b193a07350739143a47143717031)) = box27686_18_gram1157_run0 := by decide +kernel

private theorem box27686_18_gram1157_run : box27686_18_gram1155_right.bind (run row27686Orientation.signs 23 0x503197409140b3a881a390a35371a3414031a94043a787a375a3a34140313270b193a07350739143a47143717031) = box27686_18_gram1157_run0 :=
  box27686_18_gram1157_run0_eq

private def box27686_18_gram1157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1157_run0 0 0 1 10 (171229785171115) false).map Grid.toRows)
private def box27686_18_gram1157_left : Option (Grid 12) := box27686_18_gram1157_leftRows.map Grid.ofRows
private theorem box27686_18_gram1157_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1157_run0 0 0 1 10 (171229785171115) false = box27686_18_gram1157_left := by decide +kernel

private def box27686_18_gram1157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1157_run0 0 0 1 10 (171229785171115) true).map Grid.toRows)
private def box27686_18_gram1157_right : Option (Grid 12) := box27686_18_gram1157_rightRows.map Grid.ofRows
private theorem box27686_18_gram1157_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1157_run0 0 0 1 10 (171229785171115) true = box27686_18_gram1157_right := by decide +kernel

private def box27686_18_gram1158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1157_left.bind (run row27686Orientation.signs 32 0x81628691826186b996b898b661a598739671a651a6218621762161a5827321737692a62196a092a032a0974061a5a67587a375a392a381a390a3a2732173a653914363526052a341403132a043a7a273527363725371a34132a0a94075a3a273a471a051a341))).map Grid.toRows)
private def box27686_18_gram1158_run0 : Option (Grid 12) := box27686_18_gram1158_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1158_run0_eq : (box27686_18_gram1157_left.bind (run row27686Orientation.signs 32 0x81628691826186b996b898b661a598739671a651a6218621762161a5827321737692a62196a092a032a0974061a5a67587a375a392a381a390a3a2732173a653914363526052a341403132a043a7a273527363725371a34132a0a94075a3a273a471a051a341)) = box27686_18_gram1158_run0 := by decide +kernel

private def box27686_18_gram1158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1158_run0.bind (run row27686Orientation.signs 19 0x81628691826186b996b898b661a598739671a651a6218621762161a5827321737692a62196a0))).map Grid.toRows)
private def box27686_18_gram1158_run32 : Option (Grid 12) := box27686_18_gram1158_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1158_run32_eq : (box27686_18_gram1158_run0.bind (run row27686Orientation.signs 19 0x81628691826186b996b898b661a598739671a651a6218621762161a5827321737692a62196a0)) = box27686_18_gram1158_run32 := by decide +kernel

private theorem box27686_18_gram1158_run : box27686_18_gram1157_left.bind (run row27686Orientation.signs 51 0x81628691826186b996b898b661a598739671a651a6218621762161a5827321737692a62196a092a032a0974061a5a67587a375a392a381a390a3a2732173a653914363526052a341403132a043a7a273527363725371a34132a0a94075a3a273a471a051a341) = box27686_18_gram1158_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x81628691826186b996b898b661a598739671a651a6218621762161a5827321737692a62196a092a032a0974061a5a67587a375a392a381a390a3a2732173a653914363526052a341403132a043a7a273527363725371a34132a0a94075a3a273a471a051a341 box27686_18_gram1158_run0_eq (box27686_18_gram1158_run32_eq)

def box27686_18_gram1158 : Tree 12 := .close 51 0x81628691826186b996b898b661a598739671a651a6218621762161a5827321737692a62196a092a032a0974061a5a67587a375a392a381a390a3a2732173a653914363526052a341403132a043a7a273527363725371a34132a0a94075a3a273a471a051a341
private theorem box27686_18_gram1158_checked : box27686_18_gram1158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1157_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1158_run (by decide +kernel)

private def box27686_18_gram1159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1157_right.bind (run row27686Orientation.signs 32 0x52b652a3b573a273b781b2815371a34132a08270b7a8b1a8b39843a787a375a381a371a321a380a370a3b1939873a2738273914387a173a153a143a180a1ba81a471a051a341a431a031))).map Grid.toRows)
private def box27686_18_gram1159_run0 : Option (Grid 12) := box27686_18_gram1159_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1159_run0_eq : (box27686_18_gram1157_right.bind (run row27686Orientation.signs 32 0x52b652a3b573a273b781b2815371a34132a08270b7a8b1a8b39843a787a375a381a371a321a380a370a3b1939873a2738273914387a173a153a143a180a1ba81a471a051a341a431a031)) = box27686_18_gram1159_run0 := by decide +kernel

private def box27686_18_gram1159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1159_run0.bind (run row27686Orientation.signs 5 0x52b652a3b573a273b781))).map Grid.toRows)
private def box27686_18_gram1159_run32 : Option (Grid 12) := box27686_18_gram1159_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1159_run32_eq : (box27686_18_gram1159_run0.bind (run row27686Orientation.signs 5 0x52b652a3b573a273b781)) = box27686_18_gram1159_run32 := by decide +kernel

private theorem box27686_18_gram1159_run : box27686_18_gram1157_right.bind (run row27686Orientation.signs 37 0x52b652a3b573a273b781b2815371a34132a08270b7a8b1a8b39843a787a375a381a371a321a380a370a3b1939873a2738273914387a173a153a143a180a1ba81a471a051a341a431a031) = box27686_18_gram1159_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x52b652a3b573a273b781b2815371a34132a08270b7a8b1a8b39843a787a375a381a371a321a380a370a3b1939873a2738273914387a173a153a143a180a1ba81a471a051a341a431a031 box27686_18_gram1159_run0_eq (box27686_18_gram1159_run32_eq)

def box27686_18_gram1159 : Tree 12 := .close 37 0x52b652a3b573a273b781b2815371a34132a08270b7a8b1a8b39843a787a375a381a371a321a380a370a3b1939873a2738273914387a173a153a143a180a1ba81a471a051a341a431a031
private theorem box27686_18_gram1159_checked : box27686_18_gram1159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1157_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1159_run (by decide +kernel)

def box27686_18_gram1157 : Tree 12 := .split 23 0x503197409140b3a881a390a35371a3414031a94043a787a375a3a34140313270b193a07350739143a47143717031 1 10 (171229785171115) box27686_18_gram1158 box27686_18_gram1159
private theorem box27686_18_gram1157_checked : box27686_18_gram1157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1155_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1157_run box27686_18_gram1157_left_eq box27686_18_gram1157_right_eq box27686_18_gram1158_checked box27686_18_gram1159_checked

def box27686_18_gram1155 : Tree 12 := .split 3 0x9840847187a3 1 7 (-103808708221116) box27686_18_gram1156 box27686_18_gram1157
private theorem box27686_18_gram1155_checked : box27686_18_gram1155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1154_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1155_run box27686_18_gram1155_left_eq box27686_18_gram1155_right_eq box27686_18_gram1156_checked box27686_18_gram1157_checked

private def box27686_18_gram1160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1154_right.bind (run row27686Orientation.signs 32 0xa27332a0a27332a0a27332a087a375a3a2735371a051a3415031403132a043a775a3a2735371a34132a0984043a775a3a2738471a051a34143a787a3807350737031))).map Grid.toRows)
private def box27686_18_gram1160_run0 : Option (Grid 12) := box27686_18_gram1160_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1160_run0_eq : (box27686_18_gram1154_right.bind (run row27686Orientation.signs 32 0xa27332a0a27332a0a27332a087a375a3a2735371a051a3415031403132a043a775a3a2735371a34132a0984043a775a3a2738471a051a34143a787a3807350737031)) = box27686_18_gram1160_run0 := by decide +kernel

private def box27686_18_gram1160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1160_run0.bind (run row27686Orientation.signs 1 0xa273))).map Grid.toRows)
private def box27686_18_gram1160_run32 : Option (Grid 12) := box27686_18_gram1160_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1160_run32_eq : (box27686_18_gram1160_run0.bind (run row27686Orientation.signs 1 0xa273)) = box27686_18_gram1160_run32 := by decide +kernel

private theorem box27686_18_gram1160_run : box27686_18_gram1154_right.bind (run row27686Orientation.signs 33 0xa27332a0a27332a0a27332a087a375a3a2735371a051a3415031403132a043a775a3a2735371a34132a0984043a775a3a2738471a051a34143a787a3807350737031) = box27686_18_gram1160_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xa27332a0a27332a0a27332a087a375a3a2735371a051a3415031403132a043a775a3a2735371a34132a0984043a775a3a2738471a051a34143a787a3807350737031 box27686_18_gram1160_run0_eq (box27686_18_gram1160_run32_eq)

private def box27686_18_gram1160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1160_run32 0 0 1 7 (-103808708221116) false).map Grid.toRows)
private def box27686_18_gram1160_left : Option (Grid 12) := box27686_18_gram1160_leftRows.map Grid.ofRows
private theorem box27686_18_gram1160_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1160_run32 0 0 1 7 (-103808708221116) false = box27686_18_gram1160_left := by decide +kernel

private def box27686_18_gram1160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1160_run32 0 0 1 7 (-103808708221116) true).map Grid.toRows)
private def box27686_18_gram1160_right : Option (Grid 12) := box27686_18_gram1160_rightRows.map Grid.ofRows
private theorem box27686_18_gram1160_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1160_run32 0 0 1 7 (-103808708221116) true = box27686_18_gram1160_right := by decide +kernel

private def box27686_18_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1160_left.bind (run row27686Orientation.signs 32 0x95b6b586967575a3b5739573b78185715371862176219740954086b996b8b7a8b39896a561a58793b1938193ba83a9739873957382739173217390737051543150314031a621862196a032a0974095409140b3a8b39861a5a675437587a375a381a3a9839873a27382732173a0739073a653765363526052547153717051a34154315031403132a0a940974075a3a2735273a0736372a4715371437132717531703132a0))).map Grid.toRows)
private def box27686_18_gram1161_run0 : Option (Grid 12) := box27686_18_gram1161_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1161_run0_eq : (box27686_18_gram1160_left.bind (run row27686Orientation.signs 32 0x95b6b586967575a3b5739573b78185715371862176219740954086b996b8b7a8b39896a561a58793b1938193ba83a9739873957382739173217390737051543150314031a621862196a032a0974095409140b3a8b39861a5a675437587a375a381a3a9839873a27382732173a0739073a653765363526052547153717051a34154315031403132a0a940974075a3a2735273a0736372a4715371437132717531703132a0)) = box27686_18_gram1161_run0 := by decide +kernel

private def box27686_18_gram1161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1161_run0.bind (run row27686Orientation.signs 32 0x95b6b586967575a3b5739573b78185715371862176219740954086b996b8b7a8b39896a561a58793b1938193ba83a9739873957382739173217390737051543150314031a621862196a032a0974095409140b3a8b39861a5a675437587a375a381a3a983))).map Grid.toRows)
private def box27686_18_gram1161_run32 : Option (Grid 12) := box27686_18_gram1161_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1161_run32_eq : (box27686_18_gram1161_run0.bind (run row27686Orientation.signs 32 0x95b6b586967575a3b5739573b78185715371862176219740954086b996b8b7a8b39896a561a58793b1938193ba83a9739873957382739173217390737051543150314031a621862196a032a0974095409140b3a8b39861a5a675437587a375a381a3a983)) = box27686_18_gram1161_run32 := by decide +kernel

private def box27686_18_gram1161_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1161_run32.bind (run row27686Orientation.signs 18 0x95b6b586967575a3b5739573b78185715371862176219740954086b996b8b7a8b39896a5))).map Grid.toRows)
private def box27686_18_gram1161_run64 : Option (Grid 12) := box27686_18_gram1161_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1161_run64_eq : (box27686_18_gram1161_run32.bind (run row27686Orientation.signs 18 0x95b6b586967575a3b5739573b78185715371862176219740954086b996b8b7a8b39896a5)) = box27686_18_gram1161_run64 := by decide +kernel

private theorem box27686_18_gram1161_run : box27686_18_gram1160_left.bind (run row27686Orientation.signs 82 0x95b6b586967575a3b5739573b78185715371862176219740954086b996b8b7a8b39896a561a58793b1938193ba83a9739873957382739173217390737051543150314031a621862196a032a0974095409140b3a8b39861a5a675437587a375a381a3a9839873a27382732173a0739073a653765363526052547153717051a34154315031403132a0a940974075a3a2735273a0736372a4715371437132717531703132a0) = box27686_18_gram1161_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x95b6b586967575a3b5739573b78185715371862176219740954086b996b8b7a8b39896a561a58793b1938193ba83a9739873957382739173217390737051543150314031a621862196a032a0974095409140b3a8b39861a5a675437587a375a381a3a9839873a27382732173a0739073a653765363526052547153717051a34154315031403132a0a940974075a3a2735273a0736372a4715371437132717531703132a0 box27686_18_gram1161_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x95b6b586967575a3b5739573b78185715371862176219740954086b996b8b7a8b39896a561a58793b1938193ba83a9739873957382739173217390737051543150314031a621862196a032a0974095409140b3a8b39861a5a675437587a375a381a3a983 box27686_18_gram1161_run32_eq (box27686_18_gram1161_run64_eq))

def box27686_18_gram1161 : Tree 12 := .close 82 0x95b6b586967575a3b5739573b78185715371862176219740954086b996b8b7a8b39896a561a58793b1938193ba83a9739873957382739173217390737051543150314031a621862196a032a0974095409140b3a8b39861a5a675437587a375a381a3a9839873a27382732173a0739073a653765363526052547153717051a34154315031403132a0a940974075a3a2735273a0736372a4715371437132717531703132a0
private theorem box27686_18_gram1161_checked : box27686_18_gram1161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1160_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1161_run (by decide +kernel)

private def box27686_18_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1160_right.bind (run row27686Orientation.signs 32 0x8162869186b996b898b661a596718261a62186217621974086b996b861a596a390a3a973987376a29671a621862163219740914061a58273217376a2a62161a5a675a65391436352403132a0a273527321736372537132a075a381a3a2735371a34132a0a94043a787a375a390a3a27332a0a940a273a073a341403132a043a7a341a4716371537143717031))).map Grid.toRows)
private def box27686_18_gram1162_run0 : Option (Grid 12) := box27686_18_gram1162_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1162_run0_eq : (box27686_18_gram1160_right.bind (run row27686Orientation.signs 32 0x8162869186b996b898b661a596718261a62186217621974086b996b861a596a390a3a973987376a29671a621862163219740914061a58273217376a2a62161a5a675a65391436352403132a0a273527321736372537132a075a381a3a2735371a34132a0a94043a787a375a390a3a27332a0a940a273a073a341403132a043a7a341a4716371537143717031)) = box27686_18_gram1162_run0 := by decide +kernel

private def box27686_18_gram1162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1162_run0.bind (run row27686Orientation.signs 32 0x8162869186b996b898b661a596718261a62186217621974086b996b861a596a390a3a973987376a29671a621862163219740914061a58273217376a2a62161a5a675a65391436352403132a0))).map Grid.toRows)
private def box27686_18_gram1162_run32 : Option (Grid 12) := box27686_18_gram1162_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1162_run32_eq : (box27686_18_gram1162_run0.bind (run row27686Orientation.signs 32 0x8162869186b996b898b661a596718261a62186217621974086b996b861a596a390a3a973987376a29671a621862163219740914061a58273217376a2a62161a5a675a65391436352403132a0)) = box27686_18_gram1162_run32 := by decide +kernel

private def box27686_18_gram1162_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1162_run32.bind (run row27686Orientation.signs 6 0x8162869186b996b898b661a5))).map Grid.toRows)
private def box27686_18_gram1162_run64 : Option (Grid 12) := box27686_18_gram1162_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1162_run64_eq : (box27686_18_gram1162_run32.bind (run row27686Orientation.signs 6 0x8162869186b996b898b661a5)) = box27686_18_gram1162_run64 := by decide +kernel

private theorem box27686_18_gram1162_run : box27686_18_gram1160_right.bind (run row27686Orientation.signs 70 0x8162869186b996b898b661a596718261a62186217621974086b996b861a596a390a3a973987376a29671a621862163219740914061a58273217376a2a62161a5a675a65391436352403132a0a273527321736372537132a075a381a3a2735371a34132a0a94043a787a375a390a3a27332a0a940a273a073a341403132a043a7a341a4716371537143717031) = box27686_18_gram1162_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x8162869186b996b898b661a596718261a62186217621974086b996b861a596a390a3a973987376a29671a621862163219740914061a58273217376a2a62161a5a675a65391436352403132a0a273527321736372537132a075a381a3a2735371a34132a0a94043a787a375a390a3a27332a0a940a273a073a341403132a043a7a341a4716371537143717031 box27686_18_gram1162_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x8162869186b996b898b661a596718261a62186217621974086b996b861a596a390a3a973987376a29671a621862163219740914061a58273217376a2a62161a5a675a65391436352403132a0 box27686_18_gram1162_run32_eq (box27686_18_gram1162_run64_eq))

def box27686_18_gram1162 : Tree 12 := .close 70 0x8162869186b996b898b661a596718261a62186217621974086b996b861a596a390a3a973987376a29671a621862163219740914061a58273217376a2a62161a5a675a65391436352403132a0a273527321736372537132a075a381a3a2735371a34132a0a94043a787a375a390a3a27332a0a940a273a073a341403132a043a7a341a4716371537143717031
private theorem box27686_18_gram1162_checked : box27686_18_gram1162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1160_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1162_run (by decide +kernel)

def box27686_18_gram1160 : Tree 12 := .split 33 0xa27332a0a27332a0a27332a087a375a3a2735371a051a3415031403132a043a775a3a2735371a34132a0984043a775a3a2738471a051a34143a787a3807350737031 1 7 (-103808708221116) box27686_18_gram1161 box27686_18_gram1162
private theorem box27686_18_gram1160_checked : box27686_18_gram1160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1154_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1160_run box27686_18_gram1160_left_eq box27686_18_gram1160_right_eq box27686_18_gram1161_checked box27686_18_gram1162_checked

def box27686_18_gram1154 : Tree 12 := .split 17 0xa98398408493984081a380a3a341a031403184a743a787a3a34143a787a1a471a341 3 7 (28664644672305) box27686_18_gram1155 box27686_18_gram1160
private theorem box27686_18_gram1154_checked : box27686_18_gram1154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1153_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1154_run box27686_18_gram1154_left_eq box27686_18_gram1154_right_eq box27686_18_gram1155_checked box27686_18_gram1160_checked

private def box27686_18_gram1163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1153_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_18_gram1163_run0 : Option (Grid 12) := box27686_18_gram1163_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1163_run0_eq : (box27686_18_gram1153_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_18_gram1163_run0 := by decide +kernel

private theorem box27686_18_gram1163_run : box27686_18_gram1153_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_18_gram1163_run0 :=
  box27686_18_gram1163_run0_eq

def box27686_18_gram1163 : Tree 12 := .close 1 0xa031
private theorem box27686_18_gram1163_checked : box27686_18_gram1163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1153_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1163_run (by decide +kernel)

def box27686_18_gram1153 : Tree 12 := .split 7 0x9741954192303210917321735471 1 10 (181157075435972) box27686_18_gram1154 box27686_18_gram1163
private theorem box27686_18_gram1153_checked : box27686_18_gram1153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1152_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1153_run box27686_18_gram1153_left_eq box27686_18_gram1153_right_eq box27686_18_gram1154_checked box27686_18_gram1163_checked

private def box27686_18_gram1164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1152_right.bind (run row27686Orientation.signs 10 0x5041403192305471954143a775a3a4715471a371))).map Grid.toRows)
private def box27686_18_gram1164_run0 : Option (Grid 12) := box27686_18_gram1164_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1164_run0_eq : (box27686_18_gram1152_right.bind (run row27686Orientation.signs 10 0x5041403192305471954143a775a3a4715471a371)) = box27686_18_gram1164_run0 := by decide +kernel

private theorem box27686_18_gram1164_run : box27686_18_gram1152_right.bind (run row27686Orientation.signs 10 0x5041403192305471954143a775a3a4715471a371) = box27686_18_gram1164_run0 :=
  box27686_18_gram1164_run0_eq

private def box27686_18_gram1164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1164_run0 0 0 1 10 (177037049945546) false).map Grid.toRows)
private def box27686_18_gram1164_left : Option (Grid 12) := box27686_18_gram1164_leftRows.map Grid.ofRows
private theorem box27686_18_gram1164_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1164_run0 0 0 1 10 (177037049945546) false = box27686_18_gram1164_left := by decide +kernel

private def box27686_18_gram1164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1164_run0 0 0 1 10 (177037049945546) true).map Grid.toRows)
private def box27686_18_gram1164_right : Option (Grid 12) := box27686_18_gram1164_rightRows.map Grid.ofRows
private theorem box27686_18_gram1164_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1164_run0 0 0 1 10 (177037049945546) true = box27686_18_gram1164_right := by decide +kernel

private def box27686_18_gram1165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1164_left.bind (run row27686Orientation.signs 7 0xa273a34184a743a787a1a471a051))).map Grid.toRows)
private def box27686_18_gram1165_run0 : Option (Grid 12) := box27686_18_gram1165_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1165_run0_eq : (box27686_18_gram1164_left.bind (run row27686Orientation.signs 7 0xa273a34184a743a787a1a471a051)) = box27686_18_gram1165_run0 := by decide +kernel

private theorem box27686_18_gram1165_run : box27686_18_gram1164_left.bind (run row27686Orientation.signs 7 0xa273a34184a743a787a1a471a051) = box27686_18_gram1165_run0 :=
  box27686_18_gram1165_run0_eq

private def box27686_18_gram1165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1165_run0 0 0 3 7 (28664644672305) false).map Grid.toRows)
private def box27686_18_gram1165_left : Option (Grid 12) := box27686_18_gram1165_leftRows.map Grid.ofRows
private theorem box27686_18_gram1165_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1165_run0 0 0 3 7 (28664644672305) false = box27686_18_gram1165_left := by decide +kernel

private def box27686_18_gram1165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1165_run0 0 0 3 7 (28664644672305) true).map Grid.toRows)
private def box27686_18_gram1165_right : Option (Grid 12) := box27686_18_gram1165_rightRows.map Grid.ofRows
private theorem box27686_18_gram1165_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1165_run0 0 0 3 7 (28664644672305) true = box27686_18_gram1165_right := by decide +kernel

private def box27686_18_gram1166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1165_left.bind (run row27686Orientation.signs 32 0x605292a3a273527332a0a273ba8132a0a940b193a2735371a031403132a0b3a843a787a375a381a380a3a273a07363725371a341a03132a043a7a273a0739143a34132a0914043a7a273a073703132a0))).map Grid.toRows)
private def box27686_18_gram1166_run0 : Option (Grid 12) := box27686_18_gram1166_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1166_run0_eq : (box27686_18_gram1165_left.bind (run row27686Orientation.signs 32 0x605292a3a273527332a0a273ba8132a0a940b193a2735371a031403132a0b3a843a787a375a381a380a3a273a07363725371a341a03132a043a7a273a0739143a34132a0914043a7a273a073703132a0)) = box27686_18_gram1166_run0 := by decide +kernel

private def box27686_18_gram1166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1166_run0.bind (run row27686Orientation.signs 8 0x605292a3a273527332a0a273ba8132a0))).map Grid.toRows)
private def box27686_18_gram1166_run32 : Option (Grid 12) := box27686_18_gram1166_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1166_run32_eq : (box27686_18_gram1166_run0.bind (run row27686Orientation.signs 8 0x605292a3a273527332a0a273ba8132a0)) = box27686_18_gram1166_run32 := by decide +kernel

private theorem box27686_18_gram1166_run : box27686_18_gram1165_left.bind (run row27686Orientation.signs 40 0x605292a3a273527332a0a273ba8132a0a940b193a2735371a031403132a0b3a843a787a375a381a380a3a273a07363725371a341a03132a043a7a273a0739143a34132a0914043a7a273a073703132a0) = box27686_18_gram1166_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x605292a3a273527332a0a273ba8132a0a940b193a2735371a031403132a0b3a843a787a375a381a380a3a273a07363725371a341a03132a043a7a273a0739143a34132a0914043a7a273a073703132a0 box27686_18_gram1166_run0_eq (box27686_18_gram1166_run32_eq)

private def box27686_18_gram1166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1166_run32 0 0 1 7 (-80811193547058) false).map Grid.toRows)
private def box27686_18_gram1166_left : Option (Grid 12) := box27686_18_gram1166_leftRows.map Grid.ofRows
private theorem box27686_18_gram1166_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1166_run32 0 0 1 7 (-80811193547058) false = box27686_18_gram1166_left := by decide +kernel

private def box27686_18_gram1166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1166_run32 0 0 1 7 (-80811193547058) true).map Grid.toRows)
private def box27686_18_gram1166_right : Option (Grid 12) := box27686_18_gram1166_rightRows.map Grid.ofRows
private theorem box27686_18_gram1166_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1166_run32 0 0 1 7 (-80811193547058) true = box27686_18_gram1166_right := by decide +kernel

private def box27686_18_gram1167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1166_left.bind (run row27686Orientation.signs 32 0x9863637276919671862132a086b963b996b8b3a8b39898b661a597a39873a27391439671a6218621762132a0a9409740914043a761a5a67597a387a375a381a390a3a27382732173914376925371a3414031a62196a092a032a0a9409840974043a761a5a67575a390a32173a073a6536352a4718471537197417031))).map Grid.toRows)
private def box27686_18_gram1167_run0 : Option (Grid 12) := box27686_18_gram1167_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1167_run0_eq : (box27686_18_gram1166_left.bind (run row27686Orientation.signs 32 0x9863637276919671862132a086b963b996b8b3a8b39898b661a597a39873a27391439671a6218621762132a0a9409740914043a761a5a67597a387a375a381a390a3a27382732173914376925371a3414031a62196a092a032a0a9409840974043a761a5a67575a390a32173a073a6536352a4718471537197417031)) = box27686_18_gram1167_run0 := by decide +kernel

private def box27686_18_gram1167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1167_run0.bind (run row27686Orientation.signs 30 0x9863637276919671862132a086b963b996b8b3a8b39898b661a597a39873a27391439671a6218621762132a0a9409740914043a761a5a67597a387a3))).map Grid.toRows)
private def box27686_18_gram1167_run32 : Option (Grid 12) := box27686_18_gram1167_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1167_run32_eq : (box27686_18_gram1167_run0.bind (run row27686Orientation.signs 30 0x9863637276919671862132a086b963b996b8b3a8b39898b661a597a39873a27391439671a6218621762132a0a9409740914043a761a5a67597a387a3)) = box27686_18_gram1167_run32 := by decide +kernel

private theorem box27686_18_gram1167_run : box27686_18_gram1166_left.bind (run row27686Orientation.signs 62 0x9863637276919671862132a086b963b996b8b3a8b39898b661a597a39873a27391439671a6218621762132a0a9409740914043a761a5a67597a387a375a381a390a3a27382732173914376925371a3414031a62196a092a032a0a9409840974043a761a5a67575a390a32173a073a6536352a4718471537197417031) = box27686_18_gram1167_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x9863637276919671862132a086b963b996b8b3a8b39898b661a597a39873a27391439671a6218621762132a0a9409740914043a761a5a67597a387a375a381a390a3a27382732173914376925371a3414031a62196a092a032a0a9409840974043a761a5a67575a390a32173a073a6536352a4718471537197417031 box27686_18_gram1167_run0_eq (box27686_18_gram1167_run32_eq)

def box27686_18_gram1167 : Tree 12 := .close 62 0x9863637276919671862132a086b963b996b8b3a8b39898b661a597a39873a27391439671a6218621762132a0a9409740914043a761a5a67597a387a375a381a390a3a27382732173914376925371a3414031a62196a092a032a0a9409840974043a761a5a67575a390a32173a073a6536352a4718471537197417031
private theorem box27686_18_gram1167_checked : box27686_18_gram1167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1166_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1167_run (by decide +kernel)

private def box27686_18_gram1168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1166_right.bind (run row27686Orientation.signs 32 0x98b696759574975497537692956296525471862192a0a94098409740954086b995b661a5a67597a396a375a392a381a321a390a380a3b573a273827352732173a6536352b781a47154715371a341a0315031403196a032a0a9409840b7a884a743a7a67575a390a3b1935273a173a0738073914387a1a47184716371537143717031))).map Grid.toRows)
private def box27686_18_gram1168_run0 : Option (Grid 12) := box27686_18_gram1168_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1168_run0_eq : (box27686_18_gram1166_right.bind (run row27686Orientation.signs 32 0x98b696759574975497537692956296525471862192a0a94098409740954086b995b661a5a67597a396a375a392a381a321a390a380a3b573a273827352732173a6536352b781a47154715371a341a0315031403196a032a0a9409840b7a884a743a7a67575a390a3b1935273a173a0738073914387a1a47184716371537143717031)) = box27686_18_gram1168_run0 := by decide +kernel

private def box27686_18_gram1168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1168_run0.bind (run row27686Orientation.signs 32 0x98b696759574975497537692956296525471862192a0a94098409740954086b995b661a5a67597a396a375a392a381a321a390a380a3b573a273827352732173a653))).map Grid.toRows)
private def box27686_18_gram1168_run32 : Option (Grid 12) := box27686_18_gram1168_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1168_run32_eq : (box27686_18_gram1168_run0.bind (run row27686Orientation.signs 32 0x98b696759574975497537692956296525471862192a0a94098409740954086b995b661a5a67597a396a375a392a381a321a390a380a3b573a273827352732173a653)) = box27686_18_gram1168_run32 := by decide +kernel

private def box27686_18_gram1168_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1168_run32.bind (run row27686Orientation.signs 1 0x98b6))).map Grid.toRows)
private def box27686_18_gram1168_run64 : Option (Grid 12) := box27686_18_gram1168_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1168_run64_eq : (box27686_18_gram1168_run32.bind (run row27686Orientation.signs 1 0x98b6)) = box27686_18_gram1168_run64 := by decide +kernel

private theorem box27686_18_gram1168_run : box27686_18_gram1166_right.bind (run row27686Orientation.signs 65 0x98b696759574975497537692956296525471862192a0a94098409740954086b995b661a5a67597a396a375a392a381a321a390a380a3b573a273827352732173a6536352b781a47154715371a341a0315031403196a032a0a9409840b7a884a743a7a67575a390a3b1935273a173a0738073914387a1a47184716371537143717031) = box27686_18_gram1168_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x98b696759574975497537692956296525471862192a0a94098409740954086b995b661a5a67597a396a375a392a381a321a390a380a3b573a273827352732173a6536352b781a47154715371a341a0315031403196a032a0a9409840b7a884a743a7a67575a390a3b1935273a173a0738073914387a1a47184716371537143717031 box27686_18_gram1168_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x98b696759574975497537692956296525471862192a0a94098409740954086b995b661a5a67597a396a375a392a381a321a390a380a3b573a273827352732173a653 box27686_18_gram1168_run32_eq (box27686_18_gram1168_run64_eq))

def box27686_18_gram1168 : Tree 12 := .close 65 0x98b696759574975497537692956296525471862192a0a94098409740954086b995b661a5a67597a396a375a392a381a321a390a380a3b573a273827352732173a6536352b781a47154715371a341a0315031403196a032a0a9409840b7a884a743a7a67575a390a3b1935273a173a0738073914387a1a47184716371537143717031
private theorem box27686_18_gram1168_checked : box27686_18_gram1168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1166_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1168_run (by decide +kernel)

def box27686_18_gram1166 : Tree 12 := .split 40 0x605292a3a273527332a0a273ba8132a0a940b193a2735371a031403132a0b3a843a787a375a381a380a3a273a07363725371a341a03132a043a7a273a0739143a34132a0914043a7a273a073703132a0 1 7 (-80811193547058) box27686_18_gram1167 box27686_18_gram1168
private theorem box27686_18_gram1166_checked : box27686_18_gram1166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1165_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1166_run box27686_18_gram1166_left_eq box27686_18_gram1166_right_eq box27686_18_gram1167_checked box27686_18_gram1168_checked

private def box27686_18_gram1169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1165_right.bind (run row27686Orientation.signs 16 0xa27332a0a27332a075a381a3a273a341a031403132a043a787a3a273a34143a7))).map Grid.toRows)
private def box27686_18_gram1169_run0 : Option (Grid 12) := box27686_18_gram1169_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1169_run0_eq : (box27686_18_gram1165_right.bind (run row27686Orientation.signs 16 0xa27332a0a27332a075a381a3a273a341a031403132a043a787a3a273a34143a7)) = box27686_18_gram1169_run0 := by decide +kernel

private theorem box27686_18_gram1169_run : box27686_18_gram1165_right.bind (run row27686Orientation.signs 16 0xa27332a0a27332a075a381a3a273a341a031403132a043a787a3a273a34143a7) = box27686_18_gram1169_run0 :=
  box27686_18_gram1169_run0_eq

private def box27686_18_gram1169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1169_run0 0 0 1 7 (-80811193547058) false).map Grid.toRows)
private def box27686_18_gram1169_left : Option (Grid 12) := box27686_18_gram1169_leftRows.map Grid.ofRows
private theorem box27686_18_gram1169_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1169_run0 0 0 1 7 (-80811193547058) false = box27686_18_gram1169_left := by decide +kernel

private def box27686_18_gram1169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1169_run0 0 0 1 7 (-80811193547058) true).map Grid.toRows)
private def box27686_18_gram1169_right : Option (Grid 12) := box27686_18_gram1169_rightRows.map Grid.ofRows
private theorem box27686_18_gram1169_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1169_run0 0 0 1 7 (-80811193547058) true = box27686_18_gram1169_right := by decide +kernel

private def box27686_18_gram1170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1169_left.bind (run row27686Orientation.signs 32 0x76939673769263729762769196b898b661a59671a62186217621914086b961a596a39873a27382732173769263529671a62132a0a940974061a5a67575a392a381a390a3a27352732173a65391437692967263525371a051a3415031403132a0a9409740914043a797a387a375a392a390a3a273527363725371a051a341503140313270a940984043a775a3a0738073904376a2a47184716371537143717031))).map Grid.toRows)
private def box27686_18_gram1170_run0 : Option (Grid 12) := box27686_18_gram1170_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1170_run0_eq : (box27686_18_gram1169_left.bind (run row27686Orientation.signs 32 0x76939673769263729762769196b898b661a59671a62186217621914086b961a596a39873a27382732173769263529671a62132a0a940974061a5a67575a392a381a390a3a27352732173a65391437692967263525371a051a3415031403132a0a9409740914043a797a387a375a392a390a3a273527363725371a051a341503140313270a940984043a775a3a0738073904376a2a47184716371537143717031)) = box27686_18_gram1170_run0 := by decide +kernel

private def box27686_18_gram1170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1170_run0.bind (run row27686Orientation.signs 32 0x76939673769263729762769196b898b661a59671a62186217621914086b961a596a39873a27382732173769263529671a62132a0a940974061a5a67575a392a381a390a3a27352732173a65391437692967263525371a051a3415031403132a0))).map Grid.toRows)
private def box27686_18_gram1170_run32 : Option (Grid 12) := box27686_18_gram1170_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1170_run32_eq : (box27686_18_gram1170_run0.bind (run row27686Orientation.signs 32 0x76939673769263729762769196b898b661a59671a62186217621914086b961a596a39873a27382732173769263529671a62132a0a940974061a5a67575a392a381a390a3a27352732173a65391437692967263525371a051a3415031403132a0)) = box27686_18_gram1170_run32 := by decide +kernel

private def box27686_18_gram1170_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1170_run32.bind (run row27686Orientation.signs 16 0x76939673769263729762769196b898b661a59671a62186217621914086b961a5))).map Grid.toRows)
private def box27686_18_gram1170_run64 : Option (Grid 12) := box27686_18_gram1170_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1170_run64_eq : (box27686_18_gram1170_run32.bind (run row27686Orientation.signs 16 0x76939673769263729762769196b898b661a59671a62186217621914086b961a5)) = box27686_18_gram1170_run64 := by decide +kernel

private theorem box27686_18_gram1170_run : box27686_18_gram1169_left.bind (run row27686Orientation.signs 80 0x76939673769263729762769196b898b661a59671a62186217621914086b961a596a39873a27382732173769263529671a62132a0a940974061a5a67575a392a381a390a3a27352732173a65391437692967263525371a051a3415031403132a0a9409740914043a797a387a375a392a390a3a273527363725371a051a341503140313270a940984043a775a3a0738073904376a2a47184716371537143717031) = box27686_18_gram1170_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x76939673769263729762769196b898b661a59671a62186217621914086b961a596a39873a27382732173769263529671a62132a0a940974061a5a67575a392a381a390a3a27352732173a65391437692967263525371a051a3415031403132a0a9409740914043a797a387a375a392a390a3a273527363725371a051a341503140313270a940984043a775a3a0738073904376a2a47184716371537143717031 box27686_18_gram1170_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x76939673769263729762769196b898b661a59671a62186217621914086b961a596a39873a27382732173769263529671a62132a0a940974061a5a67575a392a381a390a3a27352732173a65391437692967263525371a051a3415031403132a0 box27686_18_gram1170_run32_eq (box27686_18_gram1170_run64_eq))

def box27686_18_gram1170 : Tree 12 := .close 80 0x76939673769263729762769196b898b661a59671a62186217621914086b961a596a39873a27382732173769263529671a62132a0a940974061a5a67575a392a381a390a3a27352732173a65391437692967263525371a051a3415031403132a0a9409740914043a797a387a375a392a390a3a273527363725371a051a341503140313270a940984043a775a3a0738073904376a2a47184716371537143717031
private theorem box27686_18_gram1170_checked : box27686_18_gram1170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1169_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1170_run (by decide +kernel)

private def box27686_18_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1169_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762198409740914086b961a596a390a380a38273217391437692635296718471a0314031a62192a032a0a940984043a761a5a67597a387a375a381a390a380a38493a27352732173a073a6537653914363525371a341403132a0a940984043a775a35273a07380739043637287a1a4718471637153714371703132a0))).map Grid.toRows)
private def box27686_18_gram1171_run0 : Option (Grid 12) := box27686_18_gram1171_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1171_run0_eq : (box27686_18_gram1169_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762198409740914086b961a596a390a380a38273217391437692635296718471a0314031a62192a032a0a940984043a761a5a67597a387a375a381a390a380a38493a27352732173a073a6537653914363525371a341403132a0a940984043a775a35273a07380739043637287a1a4718471637153714371703132a0)) = box27686_18_gram1171_run0 := by decide +kernel

private def box27686_18_gram1171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1171_run0.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762198409740914086b961a596a390a380a38273217391437692635296718471a0314031a62192a032a0a940984043a761a5a67597a387a375a381a3))).map Grid.toRows)
private def box27686_18_gram1171_run32 : Option (Grid 12) := box27686_18_gram1171_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1171_run32_eq : (box27686_18_gram1171_run0.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762198409740914086b961a596a390a380a38273217391437692635296718471a0314031a62192a032a0a940984043a761a5a67597a387a375a381a3)) = box27686_18_gram1171_run32 := by decide +kernel

private def box27686_18_gram1171_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1171_run32.bind (run row27686Orientation.signs 3 0x86b996b898b6))).map Grid.toRows)
private def box27686_18_gram1171_run64 : Option (Grid 12) := box27686_18_gram1171_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1171_run64_eq : (box27686_18_gram1171_run32.bind (run row27686Orientation.signs 3 0x86b996b898b6)) = box27686_18_gram1171_run64 := by decide +kernel

private theorem box27686_18_gram1171_run : box27686_18_gram1169_right.bind (run row27686Orientation.signs 67 0x86b996b898b696718621762198409740914086b961a596a390a380a38273217391437692635296718471a0314031a62192a032a0a940984043a761a5a67597a387a375a381a390a380a38493a27352732173a073a6537653914363525371a341403132a0a940984043a775a35273a07380739043637287a1a4718471637153714371703132a0) = box27686_18_gram1171_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x86b996b898b696718621762198409740914086b961a596a390a380a38273217391437692635296718471a0314031a62192a032a0a940984043a761a5a67597a387a375a381a390a380a38493a27352732173a073a6537653914363525371a341403132a0a940984043a775a35273a07380739043637287a1a4718471637153714371703132a0 box27686_18_gram1171_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x86b996b898b696718621762198409740914086b961a596a390a380a38273217391437692635296718471a0314031a62192a032a0a940984043a761a5a67597a387a375a381a3 box27686_18_gram1171_run32_eq (box27686_18_gram1171_run64_eq))

def box27686_18_gram1171 : Tree 12 := .close 67 0x86b996b898b696718621762198409740914086b961a596a390a380a38273217391437692635296718471a0314031a62192a032a0a940984043a761a5a67597a387a375a381a390a380a38493a27352732173a073a6537653914363525371a341403132a0a940984043a775a35273a07380739043637287a1a4718471637153714371703132a0
private theorem box27686_18_gram1171_checked : box27686_18_gram1171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1169_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1171_run (by decide +kernel)

def box27686_18_gram1169 : Tree 12 := .split 16 0xa27332a0a27332a075a381a3a273a341a031403132a043a787a3a273a34143a7 1 7 (-80811193547058) box27686_18_gram1170 box27686_18_gram1171
private theorem box27686_18_gram1169_checked : box27686_18_gram1169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1165_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1169_run box27686_18_gram1169_left_eq box27686_18_gram1169_right_eq box27686_18_gram1170_checked box27686_18_gram1171_checked

def box27686_18_gram1165 : Tree 12 := .split 7 0xa273a34184a743a787a1a471a051 3 7 (28664644672305) box27686_18_gram1166 box27686_18_gram1169
private theorem box27686_18_gram1165_checked : box27686_18_gram1165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1164_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1165_run box27686_18_gram1165_left_eq box27686_18_gram1165_right_eq box27686_18_gram1166_checked box27686_18_gram1169_checked

private def box27686_18_gram1172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1164_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_18_gram1172_run0 : Option (Grid 12) := box27686_18_gram1172_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1172_run0_eq : (box27686_18_gram1164_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_18_gram1172_run0 := by decide +kernel

private theorem box27686_18_gram1172_run : box27686_18_gram1164_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_18_gram1172_run0 :=
  box27686_18_gram1172_run0_eq

def box27686_18_gram1172 : Tree 12 := .close 1 0xa031
private theorem box27686_18_gram1172_checked : box27686_18_gram1172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1164_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1172_run (by decide +kernel)

def box27686_18_gram1164 : Tree 12 := .split 10 0x5041403192305471954143a775a3a4715471a371 1 10 (177037049945546) box27686_18_gram1165 box27686_18_gram1172
private theorem box27686_18_gram1164_checked : box27686_18_gram1164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1152_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1164_run box27686_18_gram1164_left_eq box27686_18_gram1164_right_eq box27686_18_gram1165_checked box27686_18_gram1172_checked

def box27686_18_gram1152 : Tree 12 := .split 0 0x0 1 7 (-92309950884087) box27686_18_gram1153 box27686_18_gram1164
theorem box27686_18_gram1152_checked : box27686_18_gram1152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1151_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1152_run box27686_18_gram1152_left_eq box27686_18_gram1152_right_eq box27686_18_gram1153_checked box27686_18_gram1164_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
