module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram1324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1310_right.bind (run row27686Orientation.signs 3 0x923091733270))).map Grid.toRows)
private def box27686_21_gram1324_run0 : Option (Grid 12) := box27686_21_gram1324_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1324_run0_eq : (box27686_21_gram1310_right.bind (run row27686Orientation.signs 3 0x923091733270)) = box27686_21_gram1324_run0 := by decide +kernel

private theorem box27686_21_gram1324_run : box27686_21_gram1310_right.bind (run row27686Orientation.signs 3 0x923091733270) = box27686_21_gram1324_run0 :=
  box27686_21_gram1324_run0_eq

private def box27686_21_gram1324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1324_run0 0 0 1 7 (-82107188418115) false).map Grid.toRows)
private def box27686_21_gram1324_left : Option (Grid 12) := box27686_21_gram1324_leftRows.map Grid.ofRows
private theorem box27686_21_gram1324_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1324_run0 0 0 1 7 (-82107188418115) false = box27686_21_gram1324_left := by decide +kernel

private def box27686_21_gram1324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1324_run0 0 0 1 7 (-82107188418115) true).map Grid.toRows)
private def box27686_21_gram1324_right : Option (Grid 12) := box27686_21_gram1324_rightRows.map Grid.ofRows
private theorem box27686_21_gram1324_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1324_run0 0 0 1 7 (-82107188418115) true = box27686_21_gram1324_right := by decide +kernel

private def box27686_21_gram1325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1324_left.bind (run row27686Orientation.signs 12 0x4031327084a787a380735073a471a3716371437197317031))).map Grid.toRows)
private def box27686_21_gram1325_run0 : Option (Grid 12) := box27686_21_gram1325_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1325_run0_eq : (box27686_21_gram1324_left.bind (run row27686Orientation.signs 12 0x4031327084a787a380735073a471a3716371437197317031)) = box27686_21_gram1325_run0 := by decide +kernel

private theorem box27686_21_gram1325_run : box27686_21_gram1324_left.bind (run row27686Orientation.signs 12 0x4031327084a787a380735073a471a3716371437197317031) = box27686_21_gram1325_run0 :=
  box27686_21_gram1325_run0_eq

private def box27686_21_gram1325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1325_run0 0 0 1 10 (150695091889019) false).map Grid.toRows)
private def box27686_21_gram1325_left : Option (Grid 12) := box27686_21_gram1325_leftRows.map Grid.ofRows
private theorem box27686_21_gram1325_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1325_run0 0 0 1 10 (150695091889019) false = box27686_21_gram1325_left := by decide +kernel

private def box27686_21_gram1325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1325_run0 0 0 1 10 (150695091889019) true).map Grid.toRows)
private def box27686_21_gram1325_right : Option (Grid 12) := box27686_21_gram1325_rightRows.map Grid.ofRows
private theorem box27686_21_gram1325_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1325_run0 0 0 1 10 (150695091889019) true = box27686_21_gram1325_right := by decide +kernel

private def box27686_21_gram1326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1325_left.bind (run row27686Orientation.signs 21 0xa27332a09840974084a787a390a3a983a273a073a341a940984084a787a3a073807375a1a471a051a341))).map Grid.toRows)
private def box27686_21_gram1326_run0 : Option (Grid 12) := box27686_21_gram1326_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1326_run0_eq : (box27686_21_gram1325_left.bind (run row27686Orientation.signs 21 0xa27332a09840974084a787a390a3a983a273a073a341a940984084a787a3a073807375a1a471a051a341)) = box27686_21_gram1326_run0 := by decide +kernel

private theorem box27686_21_gram1326_run : box27686_21_gram1325_left.bind (run row27686Orientation.signs 21 0xa27332a09840974084a787a390a3a983a273a073a341a940984084a787a3a073807375a1a471a051a341) = box27686_21_gram1326_run0 :=
  box27686_21_gram1326_run0_eq

private def box27686_21_gram1326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1326_run0 0 0 3 7 (59533549310976) false).map Grid.toRows)
private def box27686_21_gram1326_left : Option (Grid 12) := box27686_21_gram1326_leftRows.map Grid.ofRows
private theorem box27686_21_gram1326_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1326_run0 0 0 3 7 (59533549310976) false = box27686_21_gram1326_left := by decide +kernel

private def box27686_21_gram1326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1326_run0 0 0 3 7 (59533549310976) true).map Grid.toRows)
private def box27686_21_gram1326_right : Option (Grid 12) := box27686_21_gram1326_rightRows.map Grid.ofRows
private theorem box27686_21_gram1326_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1326_run0 0 0 3 7 (59533549310976) true = box27686_21_gram1326_right := by decide +kernel

private def box27686_21_gram1327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1326_left.bind (run row27686Orientation.signs 32 0x862186b996b896a561a598a3a6218621a940954086b982a761a598a396a390a38793819398739573a2738273a6539672635232a0a9409740914087a392a390a3a98352732173a07376536372a34154315031403132709143537143717031))).map Grid.toRows)
private def box27686_21_gram1327_run0 : Option (Grid 12) := box27686_21_gram1327_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1327_run0_eq : (box27686_21_gram1326_left.bind (run row27686Orientation.signs 32 0x862186b996b896a561a598a3a6218621a940954086b982a761a598a396a390a38793819398739573a2738273a6539672635232a0a9409740914087a392a390a3a98352732173a07376536372a34154315031403132709143537143717031)) = box27686_21_gram1327_run0 := by decide +kernel

private def box27686_21_gram1327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1327_run0.bind (run row27686Orientation.signs 15 0x862186b996b896a561a598a3a6218621a940954086b982a761a598a396a3))).map Grid.toRows)
private def box27686_21_gram1327_run32 : Option (Grid 12) := box27686_21_gram1327_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1327_run32_eq : (box27686_21_gram1327_run0.bind (run row27686Orientation.signs 15 0x862186b996b896a561a598a3a6218621a940954086b982a761a598a396a3)) = box27686_21_gram1327_run32 := by decide +kernel

private theorem box27686_21_gram1327_run : box27686_21_gram1326_left.bind (run row27686Orientation.signs 47 0x862186b996b896a561a598a3a6218621a940954086b982a761a598a396a390a38793819398739573a2738273a6539672635232a0a9409740914087a392a390a3a98352732173a07376536372a34154315031403132709143537143717031) = box27686_21_gram1327_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x862186b996b896a561a598a3a6218621a940954086b982a761a598a396a390a38793819398739573a2738273a6539672635232a0a9409740914087a392a390a3a98352732173a07376536372a34154315031403132709143537143717031 box27686_21_gram1327_run0_eq (box27686_21_gram1327_run32_eq)

def box27686_21_gram1327 : Tree 12 := .close 47 0x862186b996b896a561a598a3a6218621a940954086b982a761a598a396a390a38793819398739573a2738273a6539672635232a0a9409740914087a392a390a3a98352732173a07376536372a34154315031403132709143537143717031
private theorem box27686_21_gram1327_checked : box27686_21_gram1327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1326_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1327_run (by decide +kernel)

private def box27686_21_gram1328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1326_right.bind (run row27686Orientation.signs 32 0x8162826182a086b996b896a561a58193987395738073a621862182a097409540914086b982a761a587a396a390a38793a9839873a27321738073a6536352a3415431503140313270a9409740a67587a3819398735273a0739143637263715371437132717531703132a0))).map Grid.toRows)
private def box27686_21_gram1328_run0 : Option (Grid 12) := box27686_21_gram1328_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1328_run0_eq : (box27686_21_gram1326_right.bind (run row27686Orientation.signs 32 0x8162826182a086b996b896a561a58193987395738073a621862182a097409540914086b982a761a587a396a390a38793a9839873a27321738073a6536352a3415431503140313270a9409740a67587a3819398735273a0739143637263715371437132717531703132a0)) = box27686_21_gram1328_run0 := by decide +kernel

private def box27686_21_gram1328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1328_run0.bind (run row27686Orientation.signs 21 0x8162826182a086b996b896a561a58193987395738073a621862182a097409540914086b982a761a587a3))).map Grid.toRows)
private def box27686_21_gram1328_run32 : Option (Grid 12) := box27686_21_gram1328_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1328_run32_eq : (box27686_21_gram1328_run0.bind (run row27686Orientation.signs 21 0x8162826182a086b996b896a561a58193987395738073a621862182a097409540914086b982a761a587a3)) = box27686_21_gram1328_run32 := by decide +kernel

private theorem box27686_21_gram1328_run : box27686_21_gram1326_right.bind (run row27686Orientation.signs 53 0x8162826182a086b996b896a561a58193987395738073a621862182a097409540914086b982a761a587a396a390a38793a9839873a27321738073a6536352a3415431503140313270a9409740a67587a3819398735273a0739143637263715371437132717531703132a0) = box27686_21_gram1328_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x8162826182a086b996b896a561a58193987395738073a621862182a097409540914086b982a761a587a396a390a38793a9839873a27321738073a6536352a3415431503140313270a9409740a67587a3819398735273a0739143637263715371437132717531703132a0 box27686_21_gram1328_run0_eq (box27686_21_gram1328_run32_eq)

def box27686_21_gram1328 : Tree 12 := .close 53 0x8162826182a086b996b896a561a58193987395738073a621862182a097409540914086b982a761a587a396a390a38793a9839873a27321738073a6536352a3415431503140313270a9409740a67587a3819398735273a0739143637263715371437132717531703132a0
private theorem box27686_21_gram1328_checked : box27686_21_gram1328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1326_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1328_run (by decide +kernel)

def box27686_21_gram1326 : Tree 12 := .split 21 0xa27332a09840974084a787a390a3a983a273a073a341a940984084a787a3a073807375a1a471a051a341 3 7 (59533549310976) box27686_21_gram1327 box27686_21_gram1328
private theorem box27686_21_gram1326_checked : box27686_21_gram1326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1325_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1326_run box27686_21_gram1326_left_eq box27686_21_gram1326_right_eq box27686_21_gram1327_checked box27686_21_gram1328_checked

private def box27686_21_gram1329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1325_right.bind (run row27686Orientation.signs 32 0x81628691826186b996b898b661a59671a6218621762186b961a581939873a273827321739671a621762132a09740914061a590a3a2732173a62161a54031a62132a0a94043a761a587a390a3a2732173914376a2a051705150314031a62132a0a2732173a0735371a34132a0a940984084a743a761a5a67587a380a38493a273a07375a1a471a051a3419840))).map Grid.toRows)
private def box27686_21_gram1329_run0 : Option (Grid 12) := box27686_21_gram1329_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1329_run0_eq : (box27686_21_gram1325_right.bind (run row27686Orientation.signs 32 0x81628691826186b996b898b661a59671a6218621762186b961a581939873a273827321739671a621762132a09740914061a590a3a2732173a62161a54031a62132a0a94043a761a587a390a3a2732173914376a2a051705150314031a62132a0a2732173a0735371a34132a0a940984084a743a761a5a67587a380a38493a273a07375a1a471a051a3419840)) = box27686_21_gram1329_run0 := by decide +kernel

private def box27686_21_gram1329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1329_run0.bind (run row27686Orientation.signs 32 0x81628691826186b996b898b661a59671a6218621762186b961a581939873a273827321739671a621762132a09740914061a590a3a2732173a62161a54031a62132a0a94043a761a587a390a3))).map Grid.toRows)
private def box27686_21_gram1329_run32 : Option (Grid 12) := box27686_21_gram1329_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1329_run32_eq : (box27686_21_gram1329_run0.bind (run row27686Orientation.signs 32 0x81628691826186b996b898b661a59671a6218621762186b961a581939873a273827321739671a621762132a09740914061a590a3a2732173a62161a54031a62132a0a94043a761a587a390a3)) = box27686_21_gram1329_run32 := by decide +kernel

private def box27686_21_gram1329_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1329_run32.bind (run row27686Orientation.signs 6 0x81628691826186b996b898b6))).map Grid.toRows)
private def box27686_21_gram1329_run64 : Option (Grid 12) := box27686_21_gram1329_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1329_run64_eq : (box27686_21_gram1329_run32.bind (run row27686Orientation.signs 6 0x81628691826186b996b898b6)) = box27686_21_gram1329_run64 := by decide +kernel

private theorem box27686_21_gram1329_run : box27686_21_gram1325_right.bind (run row27686Orientation.signs 70 0x81628691826186b996b898b661a59671a6218621762186b961a581939873a273827321739671a621762132a09740914061a590a3a2732173a62161a54031a62132a0a94043a761a587a390a3a2732173914376a2a051705150314031a62132a0a2732173a0735371a34132a0a940984084a743a761a5a67587a380a38493a273a07375a1a471a051a3419840) = box27686_21_gram1329_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x81628691826186b996b898b661a59671a6218621762186b961a581939873a273827321739671a621762132a09740914061a590a3a2732173a62161a54031a62132a0a94043a761a587a390a3a2732173914376a2a051705150314031a62132a0a2732173a0735371a34132a0a940984084a743a761a5a67587a380a38493a273a07375a1a471a051a3419840 box27686_21_gram1329_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x81628691826186b996b898b661a59671a6218621762186b961a581939873a273827321739671a621762132a09740914061a590a3a2732173a62161a54031a62132a0a94043a761a587a390a3 box27686_21_gram1329_run32_eq (box27686_21_gram1329_run64_eq))

def box27686_21_gram1329 : Tree 12 := .close 70 0x81628691826186b996b898b661a59671a6218621762186b961a581939873a273827321739671a621762132a09740914061a590a3a2732173a62161a54031a62132a0a94043a761a587a390a3a2732173914376a2a051705150314031a62132a0a2732173a0735371a34132a0a940984084a743a761a5a67587a380a38493a273a07375a1a471a051a3419840
private theorem box27686_21_gram1329_checked : box27686_21_gram1329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1325_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1329_run (by decide +kernel)

def box27686_21_gram1325 : Tree 12 := .split 12 0x4031327084a787a380735073a471a3716371437197317031 1 10 (150695091889019) box27686_21_gram1326 box27686_21_gram1329
private theorem box27686_21_gram1325_checked : box27686_21_gram1325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1324_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1325_run box27686_21_gram1325_left_eq box27686_21_gram1325_right_eq box27686_21_gram1326_checked box27686_21_gram1329_checked

private def box27686_21_gram1330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1324_right.bind (run row27686Orientation.signs 4 0x3270437197417031))).map Grid.toRows)
private def box27686_21_gram1330_run0 : Option (Grid 12) := box27686_21_gram1330_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1330_run0_eq : (box27686_21_gram1324_right.bind (run row27686Orientation.signs 4 0x3270437197417031)) = box27686_21_gram1330_run0 := by decide +kernel

private theorem box27686_21_gram1330_run : box27686_21_gram1324_right.bind (run row27686Orientation.signs 4 0x3270437197417031) = box27686_21_gram1330_run0 :=
  box27686_21_gram1330_run0_eq

private def box27686_21_gram1330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1330_run0 0 0 1 10 (150695091889019) false).map Grid.toRows)
private def box27686_21_gram1330_left : Option (Grid 12) := box27686_21_gram1330_leftRows.map Grid.ofRows
private theorem box27686_21_gram1330_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1330_run0 0 0 1 10 (150695091889019) false = box27686_21_gram1330_left := by decide +kernel

private def box27686_21_gram1330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1330_run0 0 0 1 10 (150695091889019) true).map Grid.toRows)
private def box27686_21_gram1330_right : Option (Grid 12) := box27686_21_gram1330_rightRows.map Grid.ofRows
private theorem box27686_21_gram1330_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1330_run0 0 0 1 10 (150695091889019) true = box27686_21_gram1330_right := by decide +kernel

private def box27686_21_gram1331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1330_left.bind (run row27686Orientation.signs 7 0x76a2a341a27375a182a1a471a371))).map Grid.toRows)
private def box27686_21_gram1331_run0 : Option (Grid 12) := box27686_21_gram1331_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1331_run0_eq : (box27686_21_gram1330_left.bind (run row27686Orientation.signs 7 0x76a2a341a27375a182a1a471a371)) = box27686_21_gram1331_run0 := by decide +kernel

private theorem box27686_21_gram1331_run : box27686_21_gram1330_left.bind (run row27686Orientation.signs 7 0x76a2a341a27375a182a1a471a371) = box27686_21_gram1331_run0 :=
  box27686_21_gram1331_run0_eq

private def box27686_21_gram1331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1331_run0 0 0 3 7 (59533549310976) false).map Grid.toRows)
private def box27686_21_gram1331_left : Option (Grid 12) := box27686_21_gram1331_leftRows.map Grid.ofRows
private theorem box27686_21_gram1331_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1331_run0 0 0 3 7 (59533549310976) false = box27686_21_gram1331_left := by decide +kernel

private def box27686_21_gram1331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1331_run0 0 0 3 7 (59533549310976) true).map Grid.toRows)
private def box27686_21_gram1331_right : Option (Grid 12) := box27686_21_gram1331_rightRows.map Grid.ofRows
private theorem box27686_21_gram1331_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1331_run0 0 0 3 7 (59533549310976) true = box27686_21_gram1331_right := by decide +kernel

private def box27686_21_gram1332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1331_left.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974061a58193987382739143904376a24031a62198409740914084a743a761a587a3a27321738073a6536352a3414031327043a787a352736372a371537170313270))).map Grid.toRows)
private def box27686_21_gram1332_run0 : Option (Grid 12) := box27686_21_gram1332_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1332_run0_eq : (box27686_21_gram1331_left.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974061a58193987382739143904376a24031a62198409740914084a743a761a587a3a27321738073a6536352a3414031327043a787a352736372a371537170313270)) = box27686_21_gram1332_run0 := by decide +kernel

private def box27686_21_gram1332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1332_run0.bind (run row27686Orientation.signs 8 0x86b996b898b698739671862176219740))).map Grid.toRows)
private def box27686_21_gram1332_run32 : Option (Grid 12) := box27686_21_gram1332_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1332_run32_eq : (box27686_21_gram1332_run0.bind (run row27686Orientation.signs 8 0x86b996b898b698739671862176219740)) = box27686_21_gram1332_run32 := by decide +kernel

private theorem box27686_21_gram1332_run : box27686_21_gram1331_left.bind (run row27686Orientation.signs 40 0x86b996b898b69873967186217621974061a58193987382739143904376a24031a62198409740914084a743a761a587a3a27321738073a6536352a3414031327043a787a352736372a371537170313270) = box27686_21_gram1332_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b898b69873967186217621974061a58193987382739143904376a24031a62198409740914084a743a761a587a3a27321738073a6536352a3414031327043a787a352736372a371537170313270 box27686_21_gram1332_run0_eq (box27686_21_gram1332_run32_eq)

def box27686_21_gram1332 : Tree 12 := .close 40 0x86b996b898b69873967186217621974061a58193987382739143904376a24031a62198409740914084a743a761a587a3a27321738073a6536352a3414031327043a787a352736372a371537170313270
private theorem box27686_21_gram1332_checked : box27686_21_gram1332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1331_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1332_run (by decide +kernel)

private def box27686_21_gram1333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1331_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b661a587a39671a341a62186217621974061a581939873827380739143904376a2a6219840974084a743a761a587a3a27321738073a65390436352a3414031327043a787a352736372a371537170313270))).map Grid.toRows)
private def box27686_21_gram1333_run0 : Option (Grid 12) := box27686_21_gram1333_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1333_run0_eq : (box27686_21_gram1331_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b661a587a39671a341a62186217621974061a581939873827380739143904376a2a6219840974084a743a761a587a3a27321738073a65390436352a3414031327043a787a352736372a371537170313270)) = box27686_21_gram1333_run0 := by decide +kernel

private def box27686_21_gram1333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1333_run0.bind (run row27686Orientation.signs 17 0x60828072607276816081826186b996b898b661a587a39671a341a621862176219740))).map Grid.toRows)
private def box27686_21_gram1333_run32 : Option (Grid 12) := box27686_21_gram1333_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1333_run32_eq : (box27686_21_gram1333_run0.bind (run row27686Orientation.signs 17 0x60828072607276816081826186b996b898b661a587a39671a341a621862176219740)) = box27686_21_gram1333_run32 := by decide +kernel

private theorem box27686_21_gram1333_run : box27686_21_gram1331_right.bind (run row27686Orientation.signs 49 0x60828072607276816081826186b996b898b661a587a39671a341a62186217621974061a581939873827380739143904376a2a6219840974084a743a761a587a3a27321738073a65390436352a3414031327043a787a352736372a371537170313270) = box27686_21_gram1333_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x60828072607276816081826186b996b898b661a587a39671a341a62186217621974061a581939873827380739143904376a2a6219840974084a743a761a587a3a27321738073a65390436352a3414031327043a787a352736372a371537170313270 box27686_21_gram1333_run0_eq (box27686_21_gram1333_run32_eq)

def box27686_21_gram1333 : Tree 12 := .close 49 0x60828072607276816081826186b996b898b661a587a39671a341a62186217621974061a581939873827380739143904376a2a6219840974084a743a761a587a3a27321738073a65390436352a3414031327043a787a352736372a371537170313270
private theorem box27686_21_gram1333_checked : box27686_21_gram1333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1331_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1333_run (by decide +kernel)

def box27686_21_gram1331 : Tree 12 := .split 7 0x76a2a341a27375a182a1a471a371 3 7 (59533549310976) box27686_21_gram1332 box27686_21_gram1333
private theorem box27686_21_gram1331_checked : box27686_21_gram1331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1330_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1331_run box27686_21_gram1331_left_eq box27686_21_gram1331_right_eq box27686_21_gram1332_checked box27686_21_gram1333_checked

private def box27686_21_gram1334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1330_right.bind (run row27686Orientation.signs 20 0x6372a94084a787a35273a07380735073904376a25371a341403143a7a67587a3a27375a1a471a341))).map Grid.toRows)
private def box27686_21_gram1334_run0 : Option (Grid 12) := box27686_21_gram1334_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1334_run0_eq : (box27686_21_gram1330_right.bind (run row27686Orientation.signs 20 0x6372a94084a787a35273a07380735073904376a25371a341403143a7a67587a3a27375a1a471a341)) = box27686_21_gram1334_run0 := by decide +kernel

private theorem box27686_21_gram1334_run : box27686_21_gram1330_right.bind (run row27686Orientation.signs 20 0x6372a94084a787a35273a07380735073904376a25371a341403143a7a67587a3a27375a1a471a341) = box27686_21_gram1334_run0 :=
  box27686_21_gram1334_run0_eq

private def box27686_21_gram1334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1334_run0 0 0 3 7 (59533549310976) false).map Grid.toRows)
private def box27686_21_gram1334_left : Option (Grid 12) := box27686_21_gram1334_leftRows.map Grid.ofRows
private theorem box27686_21_gram1334_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1334_run0 0 0 3 7 (59533549310976) false = box27686_21_gram1334_left := by decide +kernel

private def box27686_21_gram1334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1334_run0 0 0 3 7 (59533549310976) true).map Grid.toRows)
private def box27686_21_gram1334_right : Option (Grid 12) := box27686_21_gram1334_rightRows.map Grid.ofRows
private theorem box27686_21_gram1334_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1334_run0 0 0 3 7 (59533549310976) true = box27686_21_gram1334_right := by decide +kernel

private def box27686_21_gram1335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1334_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996a561a598739571a621a940974061a5a27382732173a6539143904396726352a051a341503140313270974043a787a392a35273703132709840))).map Grid.toRows)
private def box27686_21_gram1335_run0 : Option (Grid 12) := box27686_21_gram1335_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1335_run0_eq : (box27686_21_gram1334_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996a561a598739571a621a940974061a5a27382732173a6539143904396726352a051a341503140313270974043a787a392a35273703132709840)) = box27686_21_gram1335_run0 := by decide +kernel

private def box27686_21_gram1335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1335_run0.bind (run row27686Orientation.signs 3 0x96b898b69671))).map Grid.toRows)
private def box27686_21_gram1335_run32 : Option (Grid 12) := box27686_21_gram1335_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1335_run32_eq : (box27686_21_gram1335_run0.bind (run row27686Orientation.signs 3 0x96b898b69671)) = box27686_21_gram1335_run32 := by decide +kernel

private theorem box27686_21_gram1335_run : box27686_21_gram1334_left.bind (run row27686Orientation.signs 35 0x96b898b696718621762186b996a561a598739571a621a940974061a5a27382732173a6539143904396726352a051a341503140313270974043a787a392a35273703132709840) = box27686_21_gram1335_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x96b898b696718621762186b996a561a598739571a621a940974061a5a27382732173a6539143904396726352a051a341503140313270974043a787a392a35273703132709840 box27686_21_gram1335_run0_eq (box27686_21_gram1335_run32_eq)

def box27686_21_gram1335 : Tree 12 := .close 35 0x96b898b696718621762186b996a561a598739571a621a940974061a5a27382732173a6539143904396726352a051a341503140313270974043a787a392a35273703132709840
private theorem box27686_21_gram1335_checked : box27686_21_gram1335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1334_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1335_run (by decide +kernel)

private def box27686_21_gram1336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1334_right.bind (run row27686Orientation.signs 32 0x409884a798b68732967182618621762186b961a5967581939873827396719571a6217621974032a761a587a3a2732173807391439043a3414031a621327043a761a5a2732173a653765363525371703132709840))).map Grid.toRows)
private def box27686_21_gram1336_run0 : Option (Grid 12) := box27686_21_gram1336_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1336_run0_eq : (box27686_21_gram1334_right.bind (run row27686Orientation.signs 32 0x409884a798b68732967182618621762186b961a5967581939873827396719571a6217621974032a761a587a3a2732173807391439043a3414031a621327043a761a5a2732173a653765363525371703132709840)) = box27686_21_gram1336_run0 := by decide +kernel

private def box27686_21_gram1336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1336_run0.bind (run row27686Orientation.signs 10 0x409884a798b68732967182618621762186b961a5))).map Grid.toRows)
private def box27686_21_gram1336_run32 : Option (Grid 12) := box27686_21_gram1336_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1336_run32_eq : (box27686_21_gram1336_run0.bind (run row27686Orientation.signs 10 0x409884a798b68732967182618621762186b961a5)) = box27686_21_gram1336_run32 := by decide +kernel

private theorem box27686_21_gram1336_run : box27686_21_gram1334_right.bind (run row27686Orientation.signs 42 0x409884a798b68732967182618621762186b961a5967581939873827396719571a6217621974032a761a587a3a2732173807391439043a3414031a621327043a761a5a2732173a653765363525371703132709840) = box27686_21_gram1336_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x409884a798b68732967182618621762186b961a5967581939873827396719571a6217621974032a761a587a3a2732173807391439043a3414031a621327043a761a5a2732173a653765363525371703132709840 box27686_21_gram1336_run0_eq (box27686_21_gram1336_run32_eq)

def box27686_21_gram1336 : Tree 12 := .close 42 0x409884a798b68732967182618621762186b961a5967581939873827396719571a6217621974032a761a587a3a2732173807391439043a3414031a621327043a761a5a2732173a653765363525371703132709840
private theorem box27686_21_gram1336_checked : box27686_21_gram1336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1334_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1336_run (by decide +kernel)

def box27686_21_gram1334 : Tree 12 := .split 20 0x6372a94084a787a35273a07380735073904376a25371a341403143a7a67587a3a27375a1a471a341 3 7 (59533549310976) box27686_21_gram1335 box27686_21_gram1336
private theorem box27686_21_gram1334_checked : box27686_21_gram1334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1330_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1334_run box27686_21_gram1334_left_eq box27686_21_gram1334_right_eq box27686_21_gram1335_checked box27686_21_gram1336_checked

def box27686_21_gram1330 : Tree 12 := .split 4 0x3270437197417031 1 10 (150695091889019) box27686_21_gram1331 box27686_21_gram1334
private theorem box27686_21_gram1330_checked : box27686_21_gram1330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1324_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1330_run box27686_21_gram1330_left_eq box27686_21_gram1330_right_eq box27686_21_gram1331_checked box27686_21_gram1334_checked

def box27686_21_gram1324 : Tree 12 := .split 3 0x923091733270 1 7 (-82107188418115) box27686_21_gram1325 box27686_21_gram1330
theorem box27686_21_gram1324_checked : box27686_21_gram1324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1310_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1324_run box27686_21_gram1324_left_eq box27686_21_gram1324_right_eq box27686_21_gram1325_checked box27686_21_gram1330_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
