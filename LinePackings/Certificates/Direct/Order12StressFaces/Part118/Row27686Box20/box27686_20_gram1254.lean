module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram1254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1242_right.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_20_gram1254_run0 : Option (Grid 12) := box27686_20_gram1254_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1254_run0_eq : (box27686_20_gram1242_right.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_20_gram1254_run0 := by decide +kernel

private theorem box27686_20_gram1254_run : box27686_20_gram1242_right.bind (run row27686Orientation.signs 2 0x92303270) = box27686_20_gram1254_run0 :=
  box27686_20_gram1254_run0_eq

private def box27686_20_gram1254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1254_run0 0 0 1 7 (-81674856769581) false).map Grid.toRows)
private def box27686_20_gram1254_left : Option (Grid 12) := box27686_20_gram1254_leftRows.map Grid.ofRows
private theorem box27686_20_gram1254_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1254_run0 0 0 1 7 (-81674856769581) false = box27686_20_gram1254_left := by decide +kernel

private def box27686_20_gram1254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1254_run0 0 0 1 7 (-81674856769581) true).map Grid.toRows)
private def box27686_20_gram1254_right : Option (Grid 12) := box27686_20_gram1254_rightRows.map Grid.ofRows
private theorem box27686_20_gram1254_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1254_run0 0 0 1 7 (-81674856769581) true = box27686_20_gram1254_right := by decide +kernel

private def box27686_20_gram1255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1254_left.bind (run row27686Orientation.signs 12 0x4031327084a787a3849380735073a471a371437197317031))).map Grid.toRows)
private def box27686_20_gram1255_run0 : Option (Grid 12) := box27686_20_gram1255_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1255_run0_eq : (box27686_20_gram1254_left.bind (run row27686Orientation.signs 12 0x4031327084a787a3849380735073a471a371437197317031)) = box27686_20_gram1255_run0 := by decide +kernel

private theorem box27686_20_gram1255_run : box27686_20_gram1254_left.bind (run row27686Orientation.signs 12 0x4031327084a787a3849380735073a471a371437197317031) = box27686_20_gram1255_run0 :=
  box27686_20_gram1255_run0_eq

private def box27686_20_gram1255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1255_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram1255_left : Option (Grid 12) := box27686_20_gram1255_leftRows.map Grid.ofRows
private theorem box27686_20_gram1255_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1255_run0 0 0 1 10 (150397822255976) false = box27686_20_gram1255_left := by decide +kernel

private def box27686_20_gram1255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1255_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram1255_right : Option (Grid 12) := box27686_20_gram1255_rightRows.map Grid.ofRows
private theorem box27686_20_gram1255_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1255_run0 0 0 1 10 (150397822255976) true = box27686_20_gram1255_right := by decide +kernel

private def box27686_20_gram1256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1255_left.bind (run row27686Orientation.signs 24 0xa27332a090a3a273a051503132a0a9409840974084a787a3a983a273a0735371a341984084a7849375a1a471a0519840))).map Grid.toRows)
private def box27686_20_gram1256_run0 : Option (Grid 12) := box27686_20_gram1256_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1256_run0_eq : (box27686_20_gram1255_left.bind (run row27686Orientation.signs 24 0xa27332a090a3a273a051503132a0a9409840974084a787a3a983a273a0735371a341984084a7849375a1a471a0519840)) = box27686_20_gram1256_run0 := by decide +kernel

private theorem box27686_20_gram1256_run : box27686_20_gram1255_left.bind (run row27686Orientation.signs 24 0xa27332a090a3a273a051503132a0a9409840974084a787a3a983a273a0735371a341984084a7849375a1a471a0519840) = box27686_20_gram1256_run0 :=
  box27686_20_gram1256_run0_eq

private def box27686_20_gram1256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1256_run0 0 0 3 7 (59167126360859) false).map Grid.toRows)
private def box27686_20_gram1256_left : Option (Grid 12) := box27686_20_gram1256_leftRows.map Grid.ofRows
private theorem box27686_20_gram1256_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1256_run0 0 0 3 7 (59167126360859) false = box27686_20_gram1256_left := by decide +kernel

private def box27686_20_gram1256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1256_run0 0 0 3 7 (59167126360859) true).map Grid.toRows)
private def box27686_20_gram1256_right : Option (Grid 12) := box27686_20_gram1256_rightRows.map Grid.ofRows
private theorem box27686_20_gram1256_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1256_run0 0 0 3 7 (59167126360859) true = box27686_20_gram1256_right := by decide +kernel

private def box27686_20_gram1257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1256_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba81b781b398b19898a3b79387938193b183a9409140b39898a397a390a3a9839873a2735273a34140313270a940974087a381939873914343717031))).map Grid.toRows)
private def box27686_20_gram1257_run0 : Option (Grid 12) := box27686_20_gram1257_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1257_run0_eq : (box27686_20_gram1256_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba81b781b398b19898a3b79387938193b183a9409140b39898a397a390a3a9839873a2735273a34140313270a940974087a381939873914343717031)) = box27686_20_gram1257_run0 := by decide +kernel

private def box27686_20_gram1257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1257_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_20_gram1257_run32 : Option (Grid 12) := box27686_20_gram1257_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1257_run32_eq : (box27686_20_gram1257_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_20_gram1257_run32 := by decide +kernel

private theorem box27686_20_gram1257_run : box27686_20_gram1256_left.bind (run row27686Orientation.signs 33 0x52b6b2a3b573ba81b781b398b19898a3b79387938193b183a9409140b39898a397a390a3a9839873a2735273a34140313270a940974087a381939873914343717031) = box27686_20_gram1257_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b2a3b573ba81b781b398b19898a3b79387938193b183a9409140b39898a397a390a3a9839873a2735273a34140313270a940974087a381939873914343717031 box27686_20_gram1257_run0_eq (box27686_20_gram1257_run32_eq)

def box27686_20_gram1257 : Tree 12 := .close 33 0x52b6b2a3b573ba81b781b398b19898a3b79387938193b183a9409140b39898a397a390a3a9839873a2735273a34140313270a940974087a381939873914343717031
private theorem box27686_20_gram1257_checked : box27686_20_gram1257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1256_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1257_run (by decide +kernel)

private def box27686_20_gram1258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1256_right.bind (run row27686Orientation.signs 32 0x86b996b898b696a598a39573a621862182a0a94098409740954086b982a761a596a390a38193a9839873a273917321738073a65363528741a34154315031403184a03270a9409740a67587a384938193978398735273a07380739143637263715371437132717531703132a0))).map Grid.toRows)
private def box27686_20_gram1258_run0 : Option (Grid 12) := box27686_20_gram1258_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1258_run0_eq : (box27686_20_gram1256_right.bind (run row27686Orientation.signs 32 0x86b996b898b696a598a39573a621862182a0a94098409740954086b982a761a596a390a38193a9839873a273917321738073a65363528741a34154315031403184a03270a9409740a67587a384938193978398735273a07380739143637263715371437132717531703132a0)) = box27686_20_gram1258_run0 := by decide +kernel

private def box27686_20_gram1258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1258_run0.bind (run row27686Orientation.signs 22 0x86b996b898b696a598a39573a621862182a0a94098409740954086b982a761a596a390a38193a9839873a273))).map Grid.toRows)
private def box27686_20_gram1258_run32 : Option (Grid 12) := box27686_20_gram1258_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1258_run32_eq : (box27686_20_gram1258_run0.bind (run row27686Orientation.signs 22 0x86b996b898b696a598a39573a621862182a0a94098409740954086b982a761a596a390a38193a9839873a273)) = box27686_20_gram1258_run32 := by decide +kernel

private theorem box27686_20_gram1258_run : box27686_20_gram1256_right.bind (run row27686Orientation.signs 54 0x86b996b898b696a598a39573a621862182a0a94098409740954086b982a761a596a390a38193a9839873a273917321738073a65363528741a34154315031403184a03270a9409740a67587a384938193978398735273a07380739143637263715371437132717531703132a0) = box27686_20_gram1258_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x86b996b898b696a598a39573a621862182a0a94098409740954086b982a761a596a390a38193a9839873a273917321738073a65363528741a34154315031403184a03270a9409740a67587a384938193978398735273a07380739143637263715371437132717531703132a0 box27686_20_gram1258_run0_eq (box27686_20_gram1258_run32_eq)

def box27686_20_gram1258 : Tree 12 := .close 54 0x86b996b898b696a598a39573a621862182a0a94098409740954086b982a761a596a390a38193a9839873a273917321738073a65363528741a34154315031403184a03270a9409740a67587a384938193978398735273a07380739143637263715371437132717531703132a0
private theorem box27686_20_gram1258_checked : box27686_20_gram1258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1256_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1258_run (by decide +kernel)

def box27686_20_gram1256 : Tree 12 := .split 24 0xa27332a090a3a273a051503132a0a9409840974084a787a3a983a273a0735371a341984084a7849375a1a471a0519840 3 7 (59167126360859) box27686_20_gram1257 box27686_20_gram1258
private theorem box27686_20_gram1256_checked : box27686_20_gram1256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1255_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1256_run box27686_20_gram1256_left_eq box27686_20_gram1256_right_eq box27686_20_gram1257_checked box27686_20_gram1258_checked

private def box27686_20_gram1259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1255_right.bind (run row27686Orientation.signs 32 0x976276919761926196b898b661a592a398739671a62186217621a940974086b961a5967590a3819398739573a273827321739671a621762132a0a9409740914061a590a3a273217376a2a62132a061a587a3a2732173914395714031a62132a0a2732173a073a34132a0a94098409740914084a743a761a5a67587a380a38493a273a07375a1a471a051a3419840))).map Grid.toRows)
private def box27686_20_gram1259_run0 : Option (Grid 12) := box27686_20_gram1259_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1259_run0_eq : (box27686_20_gram1255_right.bind (run row27686Orientation.signs 32 0x976276919761926196b898b661a592a398739671a62186217621a940974086b961a5967590a3819398739573a273827321739671a621762132a0a9409740914061a590a3a273217376a2a62132a061a587a3a2732173914395714031a62132a0a2732173a073a34132a0a94098409740914084a743a761a5a67587a380a38493a273a07375a1a471a051a3419840)) = box27686_20_gram1259_run0 := by decide +kernel

private def box27686_20_gram1259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1259_run0.bind (run row27686Orientation.signs 32 0x976276919761926196b898b661a592a398739671a62186217621a940974086b961a5967590a3819398739573a273827321739671a621762132a0a9409740914061a590a3a273217376a2a62132a0))).map Grid.toRows)
private def box27686_20_gram1259_run32 : Option (Grid 12) := box27686_20_gram1259_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1259_run32_eq : (box27686_20_gram1259_run0.bind (run row27686Orientation.signs 32 0x976276919761926196b898b661a592a398739671a62186217621a940974086b961a5967590a3819398739573a273827321739671a621762132a0a9409740914061a590a3a273217376a2a62132a0)) = box27686_20_gram1259_run32 := by decide +kernel

private def box27686_20_gram1259_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1259_run32.bind (run row27686Orientation.signs 7 0x976276919761926196b898b661a5))).map Grid.toRows)
private def box27686_20_gram1259_run64 : Option (Grid 12) := box27686_20_gram1259_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1259_run64_eq : (box27686_20_gram1259_run32.bind (run row27686Orientation.signs 7 0x976276919761926196b898b661a5)) = box27686_20_gram1259_run64 := by decide +kernel

private theorem box27686_20_gram1259_run : box27686_20_gram1255_right.bind (run row27686Orientation.signs 71 0x976276919761926196b898b661a592a398739671a62186217621a940974086b961a5967590a3819398739573a273827321739671a621762132a0a9409740914061a590a3a273217376a2a62132a061a587a3a2732173914395714031a62132a0a2732173a073a34132a0a94098409740914084a743a761a5a67587a380a38493a273a07375a1a471a051a3419840) = box27686_20_gram1259_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x976276919761926196b898b661a592a398739671a62186217621a940974086b961a5967590a3819398739573a273827321739671a621762132a0a9409740914061a590a3a273217376a2a62132a061a587a3a2732173914395714031a62132a0a2732173a073a34132a0a94098409740914084a743a761a5a67587a380a38493a273a07375a1a471a051a3419840 box27686_20_gram1259_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x976276919761926196b898b661a592a398739671a62186217621a940974086b961a5967590a3819398739573a273827321739671a621762132a0a9409740914061a590a3a273217376a2a62132a0 box27686_20_gram1259_run32_eq (box27686_20_gram1259_run64_eq))

def box27686_20_gram1259 : Tree 12 := .close 71 0x976276919761926196b898b661a592a398739671a62186217621a940974086b961a5967590a3819398739573a273827321739671a621762132a0a9409740914061a590a3a273217376a2a62132a061a587a3a2732173914395714031a62132a0a2732173a073a34132a0a94098409740914084a743a761a5a67587a380a38493a273a07375a1a471a051a3419840
private theorem box27686_20_gram1259_checked : box27686_20_gram1259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1255_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1259_run (by decide +kernel)

def box27686_20_gram1255 : Tree 12 := .split 12 0x4031327084a787a3849380735073a471a371437197317031 1 10 (150397822255976) box27686_20_gram1256 box27686_20_gram1259
private theorem box27686_20_gram1255_checked : box27686_20_gram1255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1254_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1255_run box27686_20_gram1255_left_eq box27686_20_gram1255_right_eq box27686_20_gram1256_checked box27686_20_gram1259_checked

private def box27686_20_gram1260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1254_right.bind (run row27686Orientation.signs 13 0x6372765363727653637253713270507375a1a471437197317031))).map Grid.toRows)
private def box27686_20_gram1260_run0 : Option (Grid 12) := box27686_20_gram1260_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1260_run0_eq : (box27686_20_gram1254_right.bind (run row27686Orientation.signs 13 0x6372765363727653637253713270507375a1a471437197317031)) = box27686_20_gram1260_run0 := by decide +kernel

private theorem box27686_20_gram1260_run : box27686_20_gram1254_right.bind (run row27686Orientation.signs 13 0x6372765363727653637253713270507375a1a471437197317031) = box27686_20_gram1260_run0 :=
  box27686_20_gram1260_run0_eq

private def box27686_20_gram1260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1260_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram1260_left : Option (Grid 12) := box27686_20_gram1260_leftRows.map Grid.ofRows
private theorem box27686_20_gram1260_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1260_run0 0 0 1 10 (150397822255976) false = box27686_20_gram1260_left := by decide +kernel

private def box27686_20_gram1260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1260_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram1260_right : Option (Grid 12) := box27686_20_gram1260_rightRows.map Grid.ofRows
private theorem box27686_20_gram1260_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1260_run0 0 0 1 10 (150397822255976) true = box27686_20_gram1260_right := by decide +kernel

private def box27686_20_gram1261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1260_left.bind (run row27686Orientation.signs 10 0xa3414031984084a787a3807387a175a1a471a371))).map Grid.toRows)
private def box27686_20_gram1261_run0 : Option (Grid 12) := box27686_20_gram1261_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1261_run0_eq : (box27686_20_gram1260_left.bind (run row27686Orientation.signs 10 0xa3414031984084a787a3807387a175a1a471a371)) = box27686_20_gram1261_run0 := by decide +kernel

private theorem box27686_20_gram1261_run : box27686_20_gram1260_left.bind (run row27686Orientation.signs 10 0xa3414031984084a787a3807387a175a1a471a371) = box27686_20_gram1261_run0 :=
  box27686_20_gram1261_run0_eq

private def box27686_20_gram1261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1261_run0 0 0 3 7 (59167126360859) false).map Grid.toRows)
private def box27686_20_gram1261_left : Option (Grid 12) := box27686_20_gram1261_leftRows.map Grid.ofRows
private theorem box27686_20_gram1261_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1261_run0 0 0 3 7 (59167126360859) false = box27686_20_gram1261_left := by decide +kernel

private def box27686_20_gram1261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1261_run0 0 0 3 7 (59167126360859) true).map Grid.toRows)
private def box27686_20_gram1261_right : Option (Grid 12) := box27686_20_gram1261_rightRows.map Grid.ofRows
private theorem box27686_20_gram1261_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1261_run0 0 0 3 7 (59167126360859) true = box27686_20_gram1261_right := by decide +kernel

private def box27686_20_gram1262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1261_left.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621974061a587a381939873827391439043a3414031a6219740914043a761a587a3a2732173a65376536352a34140313270984084a743a787a3849352738073a371537170313270))).map Grid.toRows)
private def box27686_20_gram1262_run0 : Option (Grid 12) := box27686_20_gram1262_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1262_run0_eq : (box27686_20_gram1261_left.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621974061a587a381939873827391439043a3414031a6219740914043a761a587a3a2732173a65376536352a34140313270984084a743a787a3849352738073a371537170313270)) = box27686_20_gram1262_run0 := by decide +kernel

private def box27686_20_gram1262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1262_run0.bind (run row27686Orientation.signs 9 0x96b898b69873967186217621974061a587a3))).map Grid.toRows)
private def box27686_20_gram1262_run32 : Option (Grid 12) := box27686_20_gram1262_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1262_run32_eq : (box27686_20_gram1262_run0.bind (run row27686Orientation.signs 9 0x96b898b69873967186217621974061a587a3)) = box27686_20_gram1262_run32 := by decide +kernel

private theorem box27686_20_gram1262_run : box27686_20_gram1261_left.bind (run row27686Orientation.signs 41 0x96b898b69873967186217621974061a587a381939873827391439043a3414031a6219740914043a761a587a3a2732173a65376536352a34140313270984084a743a787a3849352738073a371537170313270) = box27686_20_gram1262_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x96b898b69873967186217621974061a587a381939873827391439043a3414031a6219740914043a761a587a3a2732173a65376536352a34140313270984084a743a787a3849352738073a371537170313270 box27686_20_gram1262_run0_eq (box27686_20_gram1262_run32_eq)

def box27686_20_gram1262 : Tree 12 := .close 41 0x96b898b69873967186217621974061a587a381939873827391439043a3414031a6219740914043a761a587a3a2732173a65376536352a34140313270984084a743a787a3849352738073a371537170313270
private theorem box27686_20_gram1262_checked : box27686_20_gram1262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1261_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1262_run (by decide +kernel)

private def box27686_20_gram1263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1261_right.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621974086b996a561a587a38193a983987382739143904396729571a3414031a621a940974043a761a587a392a3a983a2732173a6537653914390436352a051a34140313270a940984084a743a787a35273a0738073a371537170313270))).map Grid.toRows)
private def box27686_20_gram1263_run0 : Option (Grid 12) := box27686_20_gram1263_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1263_run0_eq : (box27686_20_gram1261_right.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621974086b996a561a587a38193a983987382739143904396729571a3414031a621a940974043a761a587a392a3a983a2732173a6537653914390436352a051a34140313270a940984084a743a787a35273a0738073a371537170313270)) = box27686_20_gram1263_run0 := by decide +kernel

private def box27686_20_gram1263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1263_run0.bind (run row27686Orientation.signs 20 0x96b898b69873967186217621974086b996a561a587a38193a983987382739143904396729571a341))).map Grid.toRows)
private def box27686_20_gram1263_run32 : Option (Grid 12) := box27686_20_gram1263_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1263_run32_eq : (box27686_20_gram1263_run0.bind (run row27686Orientation.signs 20 0x96b898b69873967186217621974086b996a561a587a38193a983987382739143904396729571a341)) = box27686_20_gram1263_run32 := by decide +kernel

private theorem box27686_20_gram1263_run : box27686_20_gram1261_right.bind (run row27686Orientation.signs 52 0x96b898b69873967186217621974086b996a561a587a38193a983987382739143904396729571a3414031a621a940974043a761a587a392a3a983a2732173a6537653914390436352a051a34140313270a940984084a743a787a35273a0738073a371537170313270) = box27686_20_gram1263_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x96b898b69873967186217621974086b996a561a587a38193a983987382739143904396729571a3414031a621a940974043a761a587a392a3a983a2732173a6537653914390436352a051a34140313270a940984084a743a787a35273a0738073a371537170313270 box27686_20_gram1263_run0_eq (box27686_20_gram1263_run32_eq)

def box27686_20_gram1263 : Tree 12 := .close 52 0x96b898b69873967186217621974086b996a561a587a38193a983987382739143904396729571a3414031a621a940974043a761a587a392a3a983a2732173a6537653914390436352a051a34140313270a940984084a743a787a35273a0738073a371537170313270
private theorem box27686_20_gram1263_checked : box27686_20_gram1263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1261_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1263_run (by decide +kernel)

def box27686_20_gram1261 : Tree 12 := .split 10 0xa3414031984084a787a3807387a175a1a471a371 3 7 (59167126360859) box27686_20_gram1262 box27686_20_gram1263
private theorem box27686_20_gram1261_checked : box27686_20_gram1261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1260_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1261_run box27686_20_gram1261_left_eq box27686_20_gram1261_right_eq box27686_20_gram1262_checked box27686_20_gram1263_checked

private def box27686_20_gram1264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1260_right.bind (run row27686Orientation.signs 32 0x86b998b661a59671a651a6218621762186b961a581939671a6217621984084a761a5a27382732173807387a1a62161a58193a62161a5a621984084a761a5a62161a587a19741a6219740914061a58493a653765391439043635232a0984087a380a3a27352732173403132a0a273a051a341503132a084a743a787a3a2735371a34143a7a67575a1a471a051a341))).map Grid.toRows)
private def box27686_20_gram1264_run0 : Option (Grid 12) := box27686_20_gram1264_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1264_run0_eq : (box27686_20_gram1260_right.bind (run row27686Orientation.signs 32 0x86b998b661a59671a651a6218621762186b961a581939671a6217621984084a761a5a27382732173807387a1a62161a58193a62161a5a621984084a761a5a62161a587a19741a6219740914061a58493a653765391439043635232a0984087a380a3a27352732173403132a0a273a051a341503132a084a743a787a3a2735371a34143a7a67575a1a471a051a341)) = box27686_20_gram1264_run0 := by decide +kernel

private def box27686_20_gram1264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1264_run0.bind (run row27686Orientation.signs 32 0x86b998b661a59671a651a6218621762186b961a581939671a6217621984084a761a5a27382732173807387a1a62161a58193a62161a5a621984084a761a5a62161a587a19741a6219740914061a5))).map Grid.toRows)
private def box27686_20_gram1264_run32 : Option (Grid 12) := box27686_20_gram1264_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1264_run32_eq : (box27686_20_gram1264_run0.bind (run row27686Orientation.signs 32 0x86b998b661a59671a651a6218621762186b961a581939671a6217621984084a761a5a27382732173807387a1a62161a58193a62161a5a621984084a761a5a62161a587a19741a6219740914061a5)) = box27686_20_gram1264_run32 := by decide +kernel

private def box27686_20_gram1264_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1264_run32.bind (run row27686Orientation.signs 7 0x86b998b661a59671a651a6218621))).map Grid.toRows)
private def box27686_20_gram1264_run64 : Option (Grid 12) := box27686_20_gram1264_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1264_run64_eq : (box27686_20_gram1264_run32.bind (run row27686Orientation.signs 7 0x86b998b661a59671a651a6218621)) = box27686_20_gram1264_run64 := by decide +kernel

private theorem box27686_20_gram1264_run : box27686_20_gram1260_right.bind (run row27686Orientation.signs 71 0x86b998b661a59671a651a6218621762186b961a581939671a6217621984084a761a5a27382732173807387a1a62161a58193a62161a5a621984084a761a5a62161a587a19741a6219740914061a58493a653765391439043635232a0984087a380a3a27352732173403132a0a273a051a341503132a084a743a787a3a2735371a34143a7a67575a1a471a051a341) = box27686_20_gram1264_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x86b998b661a59671a651a6218621762186b961a581939671a6217621984084a761a5a27382732173807387a1a62161a58193a62161a5a621984084a761a5a62161a587a19741a6219740914061a58493a653765391439043635232a0984087a380a3a27352732173403132a0a273a051a341503132a084a743a787a3a2735371a34143a7a67575a1a471a051a341 box27686_20_gram1264_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x86b998b661a59671a651a6218621762186b961a581939671a6217621984084a761a5a27382732173807387a1a62161a58193a62161a5a621984084a761a5a62161a587a19741a6219740914061a5 box27686_20_gram1264_run32_eq (box27686_20_gram1264_run64_eq))

private def box27686_20_gram1264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1264_run64 0 0 3 7 (59167126360859) false).map Grid.toRows)
private def box27686_20_gram1264_left : Option (Grid 12) := box27686_20_gram1264_leftRows.map Grid.ofRows
private theorem box27686_20_gram1264_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1264_run64 0 0 3 7 (59167126360859) false = box27686_20_gram1264_left := by decide +kernel

private def box27686_20_gram1264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1264_run64 0 0 3 7 (59167126360859) true).map Grid.toRows)
private def box27686_20_gram1264_right : Option (Grid 12) := box27686_20_gram1264_rightRows.map Grid.ofRows
private theorem box27686_20_gram1264_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1264_run64 0 0 3 7 (59167126360859) true = box27686_20_gram1264_right := by decide +kernel

private def box27686_20_gram1265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1264_left.bind (run row27686Orientation.signs 29 0x63b8b39898b6987396718621762163213270974086b996b898b661a587a38193987382732173914390439671437197317031a621862176213270))).map Grid.toRows)
private def box27686_20_gram1265_run0 : Option (Grid 12) := box27686_20_gram1265_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1265_run0_eq : (box27686_20_gram1264_left.bind (run row27686Orientation.signs 29 0x63b8b39898b6987396718621762163213270974086b996b898b661a587a38193987382732173914390439671437197317031a621862176213270)) = box27686_20_gram1265_run0 := by decide +kernel

private theorem box27686_20_gram1265_run : box27686_20_gram1264_left.bind (run row27686Orientation.signs 29 0x63b8b39898b6987396718621762163213270974086b996b898b661a587a38193987382732173914390439671437197317031a621862176213270) = box27686_20_gram1265_run0 :=
  box27686_20_gram1265_run0_eq

def box27686_20_gram1265 : Tree 12 := .close 29 0x63b8b39898b6987396718621762163213270974086b996b898b661a587a38193987382732173914390439671437197317031a621862176213270
private theorem box27686_20_gram1265_checked : box27686_20_gram1265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1264_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1265_run (by decide +kernel)

private def box27686_20_gram1266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1264_right.bind (run row27686Orientation.signs 23 0x63b8b39898b663759873967186217621974086b996b898b661a587a3819398738273217396718261a65170318621))).map Grid.toRows)
private def box27686_20_gram1266_run0 : Option (Grid 12) := box27686_20_gram1266_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1266_run0_eq : (box27686_20_gram1264_right.bind (run row27686Orientation.signs 23 0x63b8b39898b663759873967186217621974086b996b898b661a587a3819398738273217396718261a65170318621)) = box27686_20_gram1266_run0 := by decide +kernel

private theorem box27686_20_gram1266_run : box27686_20_gram1264_right.bind (run row27686Orientation.signs 23 0x63b8b39898b663759873967186217621974086b996b898b661a587a3819398738273217396718261a65170318621) = box27686_20_gram1266_run0 :=
  box27686_20_gram1266_run0_eq

def box27686_20_gram1266 : Tree 12 := .close 23 0x63b8b39898b663759873967186217621974086b996b898b661a587a3819398738273217396718261a65170318621
private theorem box27686_20_gram1266_checked : box27686_20_gram1266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1264_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1266_run (by decide +kernel)

def box27686_20_gram1264 : Tree 12 := .split 71 0x86b998b661a59671a651a6218621762186b961a581939671a6217621984084a761a5a27382732173807387a1a62161a58193a62161a5a621984084a761a5a62161a587a19741a6219740914061a58493a653765391439043635232a0984087a380a3a27352732173403132a0a273a051a341503132a084a743a787a3a2735371a34143a7a67575a1a471a051a341 3 7 (59167126360859) box27686_20_gram1265 box27686_20_gram1266
private theorem box27686_20_gram1264_checked : box27686_20_gram1264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1260_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1264_run box27686_20_gram1264_left_eq box27686_20_gram1264_right_eq box27686_20_gram1265_checked box27686_20_gram1266_checked

def box27686_20_gram1260 : Tree 12 := .split 13 0x6372765363727653637253713270507375a1a471437197317031 1 10 (150397822255976) box27686_20_gram1261 box27686_20_gram1264
private theorem box27686_20_gram1260_checked : box27686_20_gram1260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1254_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1260_run box27686_20_gram1260_left_eq box27686_20_gram1260_right_eq box27686_20_gram1261_checked box27686_20_gram1264_checked

def box27686_20_gram1254 : Tree 12 := .split 2 0x92303270 1 7 (-81674856769581) box27686_20_gram1255 box27686_20_gram1260
theorem box27686_20_gram1254_checked : box27686_20_gram1254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1242_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1254_run box27686_20_gram1254_left_eq box27686_20_gram1254_right_eq box27686_20_gram1255_checked box27686_20_gram1260_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
