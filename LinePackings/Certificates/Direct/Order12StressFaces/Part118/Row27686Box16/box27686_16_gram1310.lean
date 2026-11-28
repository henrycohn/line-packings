module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram1310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1284_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_16_gram1310_run0 : Option (Grid 12) := box27686_16_gram1310_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1310_run0_eq : (box27686_16_gram1284_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_16_gram1310_run0 := by decide +kernel

private theorem box27686_16_gram1310_run : box27686_16_gram1284_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_16_gram1310_run0 :=
  box27686_16_gram1310_run0_eq

private def box27686_16_gram1310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1310_run0 0 0 3 7 (75615993679327) false).map Grid.toRows)
private def box27686_16_gram1310_left : Option (Grid 12) := box27686_16_gram1310_leftRows.map Grid.ofRows
private theorem box27686_16_gram1310_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1310_run0 0 0 3 7 (75615993679327) false = box27686_16_gram1310_left := by decide +kernel

private def box27686_16_gram1310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1310_run0 0 0 3 7 (75615993679327) true).map Grid.toRows)
private def box27686_16_gram1310_right : Option (Grid 12) := box27686_16_gram1310_rightRows.map Grid.ofRows
private theorem box27686_16_gram1310_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1310_run0 0 0 3 7 (75615993679327) true = box27686_16_gram1310_right := by decide +kernel

private def box27686_16_gram1311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1310_left.bind (run row27686Orientation.signs 3 0x43a7a3719230))).map Grid.toRows)
private def box27686_16_gram1311_run0 : Option (Grid 12) := box27686_16_gram1311_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1311_run0_eq : (box27686_16_gram1310_left.bind (run row27686Orientation.signs 3 0x43a7a3719230)) = box27686_16_gram1311_run0 := by decide +kernel

private theorem box27686_16_gram1311_run : box27686_16_gram1310_left.bind (run row27686Orientation.signs 3 0x43a7a3719230) = box27686_16_gram1311_run0 :=
  box27686_16_gram1311_run0_eq

private def box27686_16_gram1311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1311_run0 0 0 1 7 (-56861732013596) false).map Grid.toRows)
private def box27686_16_gram1311_left : Option (Grid 12) := box27686_16_gram1311_leftRows.map Grid.ofRows
private theorem box27686_16_gram1311_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1311_run0 0 0 1 7 (-56861732013596) false = box27686_16_gram1311_left := by decide +kernel

private def box27686_16_gram1311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1311_run0 0 0 1 7 (-56861732013596) true).map Grid.toRows)
private def box27686_16_gram1311_right : Option (Grid 12) := box27686_16_gram1311_rightRows.map Grid.ofRows
private theorem box27686_16_gram1311_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1311_run0 0 0 1 7 (-56861732013596) true = box27686_16_gram1311_right := by decide +kernel

private def box27686_16_gram1312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1311_left.bind (run row27686Orientation.signs 13 0x637250317653637253719731327050739143a07275a143717031))).map Grid.toRows)
private def box27686_16_gram1312_run0 : Option (Grid 12) := box27686_16_gram1312_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1312_run0_eq : (box27686_16_gram1311_left.bind (run row27686Orientation.signs 13 0x637250317653637253719731327050739143a07275a143717031)) = box27686_16_gram1312_run0 := by decide +kernel

private theorem box27686_16_gram1312_run : box27686_16_gram1311_left.bind (run row27686Orientation.signs 13 0x637250317653637253719731327050739143a07275a143717031) = box27686_16_gram1312_run0 :=
  box27686_16_gram1312_run0_eq

private def box27686_16_gram1312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1312_run0 0 0 1 10 (149210258988269) false).map Grid.toRows)
private def box27686_16_gram1312_left : Option (Grid 12) := box27686_16_gram1312_leftRows.map Grid.ofRows
private theorem box27686_16_gram1312_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1312_run0 0 0 1 10 (149210258988269) false = box27686_16_gram1312_left := by decide +kernel

private def box27686_16_gram1312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1312_run0 0 0 1 10 (149210258988269) true).map Grid.toRows)
private def box27686_16_gram1312_right : Option (Grid 12) := box27686_16_gram1312_rightRows.map Grid.ofRows
private theorem box27686_16_gram1312_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1312_run0 0 0 1 10 (149210258988269) true = box27686_16_gram1312_right := by decide +kernel

private def box27686_16_gram1313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1312_left.bind (run row27686Orientation.signs 16 0x8493637298405273807376a25371403184a743a7a27387a175a1a471a371a051))).map Grid.toRows)
private def box27686_16_gram1313_run0 : Option (Grid 12) := box27686_16_gram1313_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1313_run0_eq : (box27686_16_gram1312_left.bind (run row27686Orientation.signs 16 0x8493637298405273807376a25371403184a743a7a27387a175a1a471a371a051)) = box27686_16_gram1313_run0 := by decide +kernel

private theorem box27686_16_gram1313_run : box27686_16_gram1312_left.bind (run row27686Orientation.signs 16 0x8493637298405273807376a25371403184a743a7a27387a175a1a471a371a051) = box27686_16_gram1313_run0 :=
  box27686_16_gram1313_run0_eq

private def box27686_16_gram1313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1313_run0 0 0 3 7 (69647262103504) false).map Grid.toRows)
private def box27686_16_gram1313_left : Option (Grid 12) := box27686_16_gram1313_leftRows.map Grid.ofRows
private theorem box27686_16_gram1313_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1313_run0 0 0 3 7 (69647262103504) false = box27686_16_gram1313_left := by decide +kernel

private def box27686_16_gram1313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1313_run0 0 0 3 7 (69647262103504) true).map Grid.toRows)
private def box27686_16_gram1313_right : Option (Grid 12) := box27686_16_gram1313_rightRows.map Grid.ofRows
private theorem box27686_16_gram1313_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1313_run0 0 0 3 7 (69647262103504) true = box27686_16_gram1313_right := by decide +kernel

private def box27686_16_gram1314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1313_left.bind (run row27686Orientation.signs 32 0x862186b996b898b6967561759671957186217621974061a58193987382732173a6539143769296726352403192a03270a9409840974084a743a787a380a352739043a072a3715371437170313270))).map Grid.toRows)
private def box27686_16_gram1314_run0 : Option (Grid 12) := box27686_16_gram1314_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1314_run0_eq : (box27686_16_gram1313_left.bind (run row27686Orientation.signs 32 0x862186b996b898b6967561759671957186217621974061a58193987382732173a6539143769296726352403192a03270a9409840974084a743a787a380a352739043a072a3715371437170313270)) = box27686_16_gram1314_run0 := by decide +kernel

private def box27686_16_gram1314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1314_run0.bind (run row27686Orientation.signs 7 0x862186b996b898b6967561759671))).map Grid.toRows)
private def box27686_16_gram1314_run32 : Option (Grid 12) := box27686_16_gram1314_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1314_run32_eq : (box27686_16_gram1314_run0.bind (run row27686Orientation.signs 7 0x862186b996b898b6967561759671)) = box27686_16_gram1314_run32 := by decide +kernel

private theorem box27686_16_gram1314_run : box27686_16_gram1313_left.bind (run row27686Orientation.signs 39 0x862186b996b898b6967561759671957186217621974061a58193987382732173a6539143769296726352403192a03270a9409840974084a743a787a380a352739043a072a3715371437170313270) = box27686_16_gram1314_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x862186b996b898b6967561759671957186217621974061a58193987382732173a6539143769296726352403192a03270a9409840974084a743a787a380a352739043a072a3715371437170313270 box27686_16_gram1314_run0_eq (box27686_16_gram1314_run32_eq)

def box27686_16_gram1314 : Tree 12 := .close 39 0x862186b996b898b6967561759671957186217621974061a58193987382732173a6539143769296726352403192a03270a9409840974084a743a787a380a352739043a072a3715371437170313270
private theorem box27686_16_gram1314_checked : box27686_16_gram1314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1313_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1314_run (by decide +kernel)

private def box27686_16_gram1315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1313_right.bind (run row27686Orientation.signs 32 0x96b898b6967596719571862176219840974061a584938193827321738073765398439143904384714031a6213270984084a743a732a761a587a380a3a2732173a6536352a371537170313270))).map Grid.toRows)
private def box27686_16_gram1315_run0 : Option (Grid 12) := box27686_16_gram1315_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1315_run0_eq : (box27686_16_gram1313_right.bind (run row27686Orientation.signs 32 0x96b898b6967596719571862176219840974061a584938193827321738073765398439143904384714031a6213270984084a743a732a761a587a380a3a2732173a6536352a371537170313270)) = box27686_16_gram1315_run0 := by decide +kernel

private def box27686_16_gram1315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1315_run0.bind (run row27686Orientation.signs 6 0x96b898b69675967195718621))).map Grid.toRows)
private def box27686_16_gram1315_run32 : Option (Grid 12) := box27686_16_gram1315_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1315_run32_eq : (box27686_16_gram1315_run0.bind (run row27686Orientation.signs 6 0x96b898b69675967195718621)) = box27686_16_gram1315_run32 := by decide +kernel

private theorem box27686_16_gram1315_run : box27686_16_gram1313_right.bind (run row27686Orientation.signs 38 0x96b898b6967596719571862176219840974061a584938193827321738073765398439143904384714031a6213270984084a743a732a761a587a380a3a2732173a6536352a371537170313270) = box27686_16_gram1315_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x96b898b6967596719571862176219840974061a584938193827321738073765398439143904384714031a6213270984084a743a732a761a587a380a3a2732173a6536352a371537170313270 box27686_16_gram1315_run0_eq (box27686_16_gram1315_run32_eq)

def box27686_16_gram1315 : Tree 12 := .close 38 0x96b898b6967596719571862176219840974061a584938193827321738073765398439143904384714031a6213270984084a743a732a761a587a380a3a2732173a6536352a371537170313270
private theorem box27686_16_gram1315_checked : box27686_16_gram1315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1313_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1315_run (by decide +kernel)

def box27686_16_gram1313 : Tree 12 := .split 16 0x8493637298405273807376a25371403184a743a7a27387a175a1a471a371a051 3 7 (69647262103504) box27686_16_gram1314 box27686_16_gram1315
private theorem box27686_16_gram1313_checked : box27686_16_gram1313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1312_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1313_run box27686_16_gram1313_left_eq box27686_16_gram1313_right_eq box27686_16_gram1314_checked box27686_16_gram1315_checked

private def box27686_16_gram1316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1312_right.bind (run row27686Orientation.signs 32 0x106363726072763232617631603163b996b8b39898b661a5a67196718621984086b996b884a798b661a580a28732a6719671826186217621984086b984a798b661a58273217380a28732a6719671826186219840974086b984a721a798b661a5637590a380738732a671967182618621762132a0a94098409740914086b998b661a590a3a27382732173a6719671862186b998b661a5a6719671a6518621762132a0a94098409740914086b921a761a590a3a2738273217370a282a1a6719671a651762132a0a94098409740617590a3a273217370a2762132a0a94021a761a590a380a3a273217380737653a0515031a62132a0a94021a761a5a2732173a6539143904363525371403132a084a743a732a7a67587a3a273527387a175a1a471a371a051))).map Grid.toRows)
private def box27686_16_gram1316_run0 : Option (Grid 12) := box27686_16_gram1316_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1316_run0_eq : (box27686_16_gram1312_right.bind (run row27686Orientation.signs 32 0x106363726072763232617631603163b996b8b39898b661a5a67196718621984086b996b884a798b661a580a28732a6719671826186217621984086b984a798b661a58273217380a28732a6719671826186219840974086b984a721a798b661a5637590a380738732a671967182618621762132a0a94098409740914086b998b661a590a3a27382732173a6719671862186b998b661a5a6719671a6518621762132a0a94098409740914086b921a761a590a3a2738273217370a282a1a6719671a651762132a0a94098409740617590a3a273217370a2762132a0a94021a761a590a380a3a273217380737653a0515031a62132a0a94021a761a5a2732173a6539143904363525371403132a084a743a732a7a67587a3a273527387a175a1a471a371a051)) = box27686_16_gram1316_run0 := by decide +kernel

private def box27686_16_gram1316_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1316_run0.bind (run row27686Orientation.signs 32 0x106363726072763232617631603163b996b8b39898b661a5a67196718621984086b996b884a798b661a580a28732a6719671826186217621984086b984a798b661a58273217380a28732a6719671826186219840974086b984a721a798b661a5637590a380738732a671967182618621762132a0a94098409740914086b998b661a590a3a27382732173a6719671862186b998b661a5a6719671a6518621762132a0a94098409740914086b921a761a590a3a2738273217370a282a1a6719671a651762132a0a94098409740617590a3a273217370a2762132a0a94021a761a590a380a3))).map Grid.toRows)
private def box27686_16_gram1316_run32 : Option (Grid 12) := box27686_16_gram1316_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1316_run32_eq : (box27686_16_gram1316_run0.bind (run row27686Orientation.signs 32 0x106363726072763232617631603163b996b8b39898b661a5a67196718621984086b996b884a798b661a580a28732a6719671826186217621984086b984a798b661a58273217380a28732a6719671826186219840974086b984a721a798b661a5637590a380738732a671967182618621762132a0a94098409740914086b998b661a590a3a27382732173a6719671862186b998b661a5a6719671a6518621762132a0a94098409740914086b921a761a590a3a2738273217370a282a1a6719671a651762132a0a94098409740617590a3a273217370a2762132a0a94021a761a590a380a3)) = box27686_16_gram1316_run32 := by decide +kernel

private def box27686_16_gram1316_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1316_run32.bind (run row27686Orientation.signs 32 0x106363726072763232617631603163b996b8b39898b661a5a67196718621984086b996b884a798b661a580a28732a6719671826186217621984086b984a798b661a58273217380a28732a6719671826186219840974086b984a721a798b661a5637590a380738732a671967182618621762132a0a94098409740914086b998b661a590a3a27382732173a6719671862186b998b661a5a6719671a6518621762132a0a940))).map Grid.toRows)
private def box27686_16_gram1316_run64 : Option (Grid 12) := box27686_16_gram1316_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1316_run64_eq : (box27686_16_gram1316_run32.bind (run row27686Orientation.signs 32 0x106363726072763232617631603163b996b8b39898b661a5a67196718621984086b996b884a798b661a580a28732a6719671826186217621984086b984a798b661a58273217380a28732a6719671826186219840974086b984a721a798b661a5637590a380738732a671967182618621762132a0a94098409740914086b998b661a590a3a27382732173a6719671862186b998b661a5a6719671a6518621762132a0a940)) = box27686_16_gram1316_run64 := by decide +kernel

private def box27686_16_gram1316_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1316_run64.bind (run row27686Orientation.signs 32 0x106363726072763232617631603163b996b8b39898b661a5a67196718621984086b996b884a798b661a580a28732a6719671826186217621984086b984a798b661a58273217380a28732a6719671826186219840974086b984a721a798b661a5637590a3))).map Grid.toRows)
private def box27686_16_gram1316_run96 : Option (Grid 12) := box27686_16_gram1316_run96Rows.map Grid.ofRows
private theorem box27686_16_gram1316_run96_eq : (box27686_16_gram1316_run64.bind (run row27686Orientation.signs 32 0x106363726072763232617631603163b996b8b39898b661a5a67196718621984086b996b884a798b661a580a28732a6719671826186217621984086b984a798b661a58273217380a28732a6719671826186219840974086b984a721a798b661a5637590a3)) = box27686_16_gram1316_run96 := by decide +kernel

private def box27686_16_gram1316_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1316_run96.bind (run row27686Orientation.signs 18 0x106363726072763232617631603163b996b8b39898b661a5a67196718621984086b996b8))).map Grid.toRows)
private def box27686_16_gram1316_run128 : Option (Grid 12) := box27686_16_gram1316_run128Rows.map Grid.ofRows
private theorem box27686_16_gram1316_run128_eq : (box27686_16_gram1316_run96.bind (run row27686Orientation.signs 18 0x106363726072763232617631603163b996b8b39898b661a5a67196718621984086b996b8)) = box27686_16_gram1316_run128 := by decide +kernel

private theorem box27686_16_gram1316_run : box27686_16_gram1312_right.bind (run row27686Orientation.signs 146 0x106363726072763232617631603163b996b8b39898b661a5a67196718621984086b996b884a798b661a580a28732a6719671826186217621984086b984a798b661a58273217380a28732a6719671826186219840974086b984a721a798b661a5637590a380738732a671967182618621762132a0a94098409740914086b998b661a590a3a27382732173a6719671862186b998b661a5a6719671a6518621762132a0a94098409740914086b921a761a590a3a2738273217370a282a1a6719671a651762132a0a94098409740617590a3a273217370a2762132a0a94021a761a590a380a3a273217380737653a0515031a62132a0a94021a761a5a2732173a6539143904363525371403132a084a743a732a7a67587a3a273527387a175a1a471a371a051) = box27686_16_gram1316_run128 :=
  run_from_eq row27686Orientation.signs 32 114 0x106363726072763232617631603163b996b8b39898b661a5a67196718621984086b996b884a798b661a580a28732a6719671826186217621984086b984a798b661a58273217380a28732a6719671826186219840974086b984a721a798b661a5637590a380738732a671967182618621762132a0a94098409740914086b998b661a590a3a27382732173a6719671862186b998b661a5a6719671a6518621762132a0a94098409740914086b921a761a590a3a2738273217370a282a1a6719671a651762132a0a94098409740617590a3a273217370a2762132a0a94021a761a590a380a3a273217380737653a0515031a62132a0a94021a761a5a2732173a6539143904363525371403132a084a743a732a7a67587a3a273527387a175a1a471a371a051 box27686_16_gram1316_run0_eq (run_from_eq row27686Orientation.signs 32 82 0x106363726072763232617631603163b996b8b39898b661a5a67196718621984086b996b884a798b661a580a28732a6719671826186217621984086b984a798b661a58273217380a28732a6719671826186219840974086b984a721a798b661a5637590a380738732a671967182618621762132a0a94098409740914086b998b661a590a3a27382732173a6719671862186b998b661a5a6719671a6518621762132a0a94098409740914086b921a761a590a3a2738273217370a282a1a6719671a651762132a0a94098409740617590a3a273217370a2762132a0a94021a761a590a380a3 box27686_16_gram1316_run32_eq (run_from_eq row27686Orientation.signs 32 50 0x106363726072763232617631603163b996b8b39898b661a5a67196718621984086b996b884a798b661a580a28732a6719671826186217621984086b984a798b661a58273217380a28732a6719671826186219840974086b984a721a798b661a5637590a380738732a671967182618621762132a0a94098409740914086b998b661a590a3a27382732173a6719671862186b998b661a5a6719671a6518621762132a0a940 box27686_16_gram1316_run64_eq (run_from_eq row27686Orientation.signs 32 18 0x106363726072763232617631603163b996b8b39898b661a5a67196718621984086b996b884a798b661a580a28732a6719671826186217621984086b984a798b661a58273217380a28732a6719671826186219840974086b984a721a798b661a5637590a3 box27686_16_gram1316_run96_eq (box27686_16_gram1316_run128_eq))))

def box27686_16_gram1316 : Tree 12 := .close 146 0x106363726072763232617631603163b996b8b39898b661a5a67196718621984086b996b884a798b661a580a28732a6719671826186217621984086b984a798b661a58273217380a28732a6719671826186219840974086b984a721a798b661a5637590a380738732a671967182618621762132a0a94098409740914086b998b661a590a3a27382732173a6719671862186b998b661a5a6719671a6518621762132a0a94098409740914086b921a761a590a3a2738273217370a282a1a6719671a651762132a0a94098409740617590a3a273217370a2762132a0a94021a761a590a380a3a273217380737653a0515031a62132a0a94021a761a5a2732173a6539143904363525371403132a084a743a732a7a67587a3a273527387a175a1a471a371a051
private theorem box27686_16_gram1316_checked : box27686_16_gram1316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1312_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1316_run (by decide +kernel)

def box27686_16_gram1312 : Tree 12 := .split 13 0x637250317653637253719731327050739143a07275a143717031 1 10 (149210258988269) box27686_16_gram1313 box27686_16_gram1316
private theorem box27686_16_gram1312_checked : box27686_16_gram1312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1311_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1312_run box27686_16_gram1312_left_eq box27686_16_gram1312_right_eq box27686_16_gram1313_checked box27686_16_gram1316_checked

private def box27686_16_gram1317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1311_right.bind (run row27686Orientation.signs 11 0x6372957153719741403132709143a07275a143717031))).map Grid.toRows)
private def box27686_16_gram1317_run0 : Option (Grid 12) := box27686_16_gram1317_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1317_run0_eq : (box27686_16_gram1311_right.bind (run row27686Orientation.signs 11 0x6372957153719741403132709143a07275a143717031)) = box27686_16_gram1317_run0 := by decide +kernel

private theorem box27686_16_gram1317_run : box27686_16_gram1311_right.bind (run row27686Orientation.signs 11 0x6372957153719741403132709143a07275a143717031) = box27686_16_gram1317_run0 :=
  box27686_16_gram1317_run0_eq

private def box27686_16_gram1317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1317_run0 0 0 1 10 (149210258988269) false).map Grid.toRows)
private def box27686_16_gram1317_left : Option (Grid 12) := box27686_16_gram1317_leftRows.map Grid.ofRows
private theorem box27686_16_gram1317_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1317_run0 0 0 1 10 (149210258988269) false = box27686_16_gram1317_left := by decide +kernel

private def box27686_16_gram1317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1317_run0 0 0 1 10 (149210258988269) true).map Grid.toRows)
private def box27686_16_gram1317_right : Option (Grid 12) := box27686_16_gram1317_rightRows.map Grid.ofRows
private theorem box27686_16_gram1317_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1317_run0 0 0 1 10 (149210258988269) true = box27686_16_gram1317_right := by decide +kernel

private def box27686_16_gram1318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1317_left.bind (run row27686Orientation.signs 25 0x762132a061752173a0515031762132a021a761a5a27321735073a65376536352537132a087a3a2735273a07375a1a471a371))).map Grid.toRows)
private def box27686_16_gram1318_run0 : Option (Grid 12) := box27686_16_gram1318_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1318_run0_eq : (box27686_16_gram1317_left.bind (run row27686Orientation.signs 25 0x762132a061752173a0515031762132a021a761a5a27321735073a65376536352537132a087a3a2735273a07375a1a471a371)) = box27686_16_gram1318_run0 := by decide +kernel

private theorem box27686_16_gram1318_run : box27686_16_gram1317_left.bind (run row27686Orientation.signs 25 0x762132a061752173a0515031762132a021a761a5a27321735073a65376536352537132a087a3a2735273a07375a1a471a371) = box27686_16_gram1318_run0 :=
  box27686_16_gram1318_run0_eq

private def box27686_16_gram1318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1318_run0 0 0 3 7 (69647262103504) false).map Grid.toRows)
private def box27686_16_gram1318_left : Option (Grid 12) := box27686_16_gram1318_leftRows.map Grid.ofRows
private theorem box27686_16_gram1318_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1318_run0 0 0 3 7 (69647262103504) false = box27686_16_gram1318_left := by decide +kernel

private def box27686_16_gram1318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1318_run0 0 0 3 7 (69647262103504) true).map Grid.toRows)
private def box27686_16_gram1318_right : Option (Grid 12) := box27686_16_gram1318_rightRows.map Grid.ofRows
private theorem box27686_16_gram1318_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1318_run0 0 0 3 7 (69647262103504) true = box27686_16_gram1318_right := by decide +kernel

private def box27686_16_gram1319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1318_left.bind (run row27686Orientation.signs 32 0x862186b996b821a798b661a582a3a27382732173a372a67196718671826197318621762198a082a032a0a94061a587a380a3a2732173807391439043a072a671a37143717031))).map Grid.toRows)
private def box27686_16_gram1319_run0 : Option (Grid 12) := box27686_16_gram1319_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1319_run0_eq : (box27686_16_gram1318_left.bind (run row27686Orientation.signs 32 0x862186b996b821a798b661a582a3a27382732173a372a67196718671826197318621762198a082a032a0a94061a587a380a3a2732173807391439043a072a671a37143717031)) = box27686_16_gram1319_run0 := by decide +kernel

private def box27686_16_gram1319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1319_run0.bind (run row27686Orientation.signs 3 0x862186b996b8))).map Grid.toRows)
private def box27686_16_gram1319_run32 : Option (Grid 12) := box27686_16_gram1319_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1319_run32_eq : (box27686_16_gram1319_run0.bind (run row27686Orientation.signs 3 0x862186b996b8)) = box27686_16_gram1319_run32 := by decide +kernel

private theorem box27686_16_gram1319_run : box27686_16_gram1318_left.bind (run row27686Orientation.signs 35 0x862186b996b821a798b661a582a3a27382732173a372a67196718671826197318621762198a082a032a0a94061a587a380a3a2732173807391439043a072a671a37143717031) = box27686_16_gram1319_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x862186b996b821a798b661a582a3a27382732173a372a67196718671826197318621762198a082a032a0a94061a587a380a3a2732173807391439043a072a671a37143717031 box27686_16_gram1319_run0_eq (box27686_16_gram1319_run32_eq)

def box27686_16_gram1319 : Tree 12 := .close 35 0x862186b996b821a798b661a582a3a27382732173a372a67196718671826197318621762198a082a032a0a94061a587a380a3a2732173807391439043a072a671a37143717031
private theorem box27686_16_gram1319_checked : box27686_16_gram1319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1318_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1319_run (by decide +kernel)

private def box27686_16_gram1320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1318_right.bind (run row27686Orientation.signs 27 0x63b996b8b39898b66375967186719731762198a0a9409740213032a721a761a587a380a3a273807391439043a072a671a37143717031))).map Grid.toRows)
private def box27686_16_gram1320_run0 : Option (Grid 12) := box27686_16_gram1320_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1320_run0_eq : (box27686_16_gram1318_right.bind (run row27686Orientation.signs 27 0x63b996b8b39898b66375967186719731762198a0a9409740213032a721a761a587a380a3a273807391439043a072a671a37143717031)) = box27686_16_gram1320_run0 := by decide +kernel

private theorem box27686_16_gram1320_run : box27686_16_gram1318_right.bind (run row27686Orientation.signs 27 0x63b996b8b39898b66375967186719731762198a0a9409740213032a721a761a587a380a3a273807391439043a072a671a37143717031) = box27686_16_gram1320_run0 :=
  box27686_16_gram1320_run0_eq

def box27686_16_gram1320 : Tree 12 := .close 27 0x63b996b8b39898b66375967186719731762198a0a9409740213032a721a761a587a380a3a273807391439043a072a671a37143717031
private theorem box27686_16_gram1320_checked : box27686_16_gram1320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1318_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1320_run (by decide +kernel)

def box27686_16_gram1318 : Tree 12 := .split 25 0x762132a061752173a0515031762132a021a761a5a27321735073a65376536352537132a087a3a2735273a07375a1a471a371 3 7 (69647262103504) box27686_16_gram1319 box27686_16_gram1320
private theorem box27686_16_gram1318_checked : box27686_16_gram1318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1317_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1318_run box27686_16_gram1318_left_eq box27686_16_gram1318_right_eq box27686_16_gram1319_checked box27686_16_gram1320_checked

private def box27686_16_gram1321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1317_right.bind (run row27686Orientation.signs 32 0x409884a798b686a5967597a387a395a385a390a380a38573a073a672a472a372703287a1967142317621a321a94098402130321084a742a721a761a587a380a3a2739543a37254715371a051a62132a0213032a721a761a5a675a273a073507375a180a1a471a371))).map Grid.toRows)
private def box27686_16_gram1321_run0 : Option (Grid 12) := box27686_16_gram1321_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1321_run0_eq : (box27686_16_gram1317_right.bind (run row27686Orientation.signs 32 0x409884a798b686a5967597a387a395a385a390a380a38573a073a672a472a372703287a1967142317621a321a94098402130321084a742a721a761a587a380a3a2739543a37254715371a051a62132a0213032a721a761a5a675a273a073507375a180a1a471a371)) = box27686_16_gram1321_run0 := by decide +kernel

private def box27686_16_gram1321_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1321_run0.bind (run row27686Orientation.signs 20 0x409884a798b686a5967597a387a395a385a390a380a38573a073a672a472a372703287a196714231))).map Grid.toRows)
private def box27686_16_gram1321_run32 : Option (Grid 12) := box27686_16_gram1321_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1321_run32_eq : (box27686_16_gram1321_run0.bind (run row27686Orientation.signs 20 0x409884a798b686a5967597a387a395a385a390a380a38573a073a672a472a372703287a196714231)) = box27686_16_gram1321_run32 := by decide +kernel

private theorem box27686_16_gram1321_run : box27686_16_gram1317_right.bind (run row27686Orientation.signs 52 0x409884a798b686a5967597a387a395a385a390a380a38573a073a672a472a372703287a1967142317621a321a94098402130321084a742a721a761a587a380a3a2739543a37254715371a051a62132a0213032a721a761a5a675a273a073507375a180a1a471a371) = box27686_16_gram1321_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x409884a798b686a5967597a387a395a385a390a380a38573a073a672a472a372703287a1967142317621a321a94098402130321084a742a721a761a587a380a3a2739543a37254715371a051a62132a0213032a721a761a5a675a273a073507375a180a1a471a371 box27686_16_gram1321_run0_eq (box27686_16_gram1321_run32_eq)

def box27686_16_gram1321 : Tree 12 := .close 52 0x409884a798b686a5967597a387a395a385a390a380a38573a073a672a472a372703287a1967142317621a321a94098402130321084a742a721a761a587a380a3a2739543a37254715371a051a62132a0213032a721a761a5a675a273a073507375a180a1a471a371
private theorem box27686_16_gram1321_checked : box27686_16_gram1321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1317_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1321_run (by decide +kernel)

def box27686_16_gram1317 : Tree 12 := .split 11 0x6372957153719741403132709143a07275a143717031 1 10 (149210258988269) box27686_16_gram1318 box27686_16_gram1321
private theorem box27686_16_gram1317_checked : box27686_16_gram1317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1311_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1317_run box27686_16_gram1317_left_eq box27686_16_gram1317_right_eq box27686_16_gram1318_checked box27686_16_gram1321_checked

def box27686_16_gram1311 : Tree 12 := .split 3 0x43a7a3719230 1 7 (-56861732013596) box27686_16_gram1312 box27686_16_gram1317
private theorem box27686_16_gram1311_checked : box27686_16_gram1311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1310_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1311_run box27686_16_gram1311_left_eq box27686_16_gram1311_right_eq box27686_16_gram1312_checked box27686_16_gram1317_checked

private def box27686_16_gram1322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1310_right.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_16_gram1322_run0 : Option (Grid 12) := box27686_16_gram1322_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1322_run0_eq : (box27686_16_gram1310_right.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_16_gram1322_run0 := by decide +kernel

private theorem box27686_16_gram1322_run : box27686_16_gram1310_right.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_16_gram1322_run0 :=
  box27686_16_gram1322_run0_eq

private def box27686_16_gram1322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1322_run0 0 0 1 7 (-56861732013596) false).map Grid.toRows)
private def box27686_16_gram1322_left : Option (Grid 12) := box27686_16_gram1322_leftRows.map Grid.ofRows
private theorem box27686_16_gram1322_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1322_run0 0 0 1 7 (-56861732013596) false = box27686_16_gram1322_left := by decide +kernel

private def box27686_16_gram1322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1322_run0 0 0 1 7 (-56861732013596) true).map Grid.toRows)
private def box27686_16_gram1322_right : Option (Grid 12) := box27686_16_gram1322_rightRows.map Grid.ofRows
private theorem box27686_16_gram1322_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1322_run0 0 0 1 7 (-56861732013596) true = box27686_16_gram1322_right := by decide +kernel

private def box27686_16_gram1323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1322_left.bind (run row27686Orientation.signs 10 0x503153719731327032a7507375a1a37143717031))).map Grid.toRows)
private def box27686_16_gram1323_run0 : Option (Grid 12) := box27686_16_gram1323_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1323_run0_eq : (box27686_16_gram1322_left.bind (run row27686Orientation.signs 10 0x503153719731327032a7507375a1a37143717031)) = box27686_16_gram1323_run0 := by decide +kernel

private theorem box27686_16_gram1323_run : box27686_16_gram1322_left.bind (run row27686Orientation.signs 10 0x503153719731327032a7507375a1a37143717031) = box27686_16_gram1323_run0 :=
  box27686_16_gram1323_run0_eq

private def box27686_16_gram1323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1323_run0 0 0 1 10 (149210258988269) false).map Grid.toRows)
private def box27686_16_gram1323_left : Option (Grid 12) := box27686_16_gram1323_leftRows.map Grid.ofRows
private theorem box27686_16_gram1323_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1323_run0 0 0 1 10 (149210258988269) false = box27686_16_gram1323_left := by decide +kernel

private def box27686_16_gram1323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1323_run0 0 0 1 10 (149210258988269) true).map Grid.toRows)
private def box27686_16_gram1323_right : Option (Grid 12) := box27686_16_gram1323_rightRows.map Grid.ofRows
private theorem box27686_16_gram1323_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1323_run0 0 0 1 10 (149210258988269) true = box27686_16_gram1323_right := by decide +kernel

private def box27686_16_gram1324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1323_left.bind (run row27686Orientation.signs 3 0x403175a1a471))).map Grid.toRows)
private def box27686_16_gram1324_run0 : Option (Grid 12) := box27686_16_gram1324_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1324_run0_eq : (box27686_16_gram1323_left.bind (run row27686Orientation.signs 3 0x403175a1a471)) = box27686_16_gram1324_run0 := by decide +kernel

private theorem box27686_16_gram1324_run : box27686_16_gram1323_left.bind (run row27686Orientation.signs 3 0x403175a1a471) = box27686_16_gram1324_run0 :=
  box27686_16_gram1324_run0_eq

private def box27686_16_gram1324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1324_run0 0 0 3 7 (81584725255150) false).map Grid.toRows)
private def box27686_16_gram1324_left : Option (Grid 12) := box27686_16_gram1324_leftRows.map Grid.ofRows
private theorem box27686_16_gram1324_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1324_run0 0 0 3 7 (81584725255150) false = box27686_16_gram1324_left := by decide +kernel

private def box27686_16_gram1324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1324_run0 0 0 3 7 (81584725255150) true).map Grid.toRows)
private def box27686_16_gram1324_right : Option (Grid 12) := box27686_16_gram1324_rightRows.map Grid.ofRows
private theorem box27686_16_gram1324_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1324_run0 0 0 3 7 (81584725255150) true = box27686_16_gram1324_right := by decide +kernel

private def box27686_16_gram1325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1324_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675984395718621762198a084a0a9409740213061a5819382738073a6537653914390436352a05140313270984084a743a732a787a3527380736372a072a371537170313270))).map Grid.toRows)
private def box27686_16_gram1325_run0 : Option (Grid 12) := box27686_16_gram1325_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1325_run0_eq : (box27686_16_gram1324_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675984395718621762198a084a0a9409740213061a5819382738073a6537653914390436352a05140313270984084a743a732a787a3527380736372a072a371537170313270)) = box27686_16_gram1325_run0 := by decide +kernel

private def box27686_16_gram1325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1325_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967598439571))).map Grid.toRows)
private def box27686_16_gram1325_run32 : Option (Grid 12) := box27686_16_gram1325_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1325_run32_eq : (box27686_16_gram1325_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967598439571)) = box27686_16_gram1325_run32 := by decide +kernel

private theorem box27686_16_gram1325_run : box27686_16_gram1324_left.bind (run row27686Orientation.signs 38 0x86b996b898b69675984395718621762198a084a0a9409740213061a5819382738073a6537653914390436352a05140313270984084a743a732a787a3527380736372a072a371537170313270) = box27686_16_gram1325_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x86b996b898b69675984395718621762198a084a0a9409740213061a5819382738073a6537653914390436352a05140313270984084a743a732a787a3527380736372a072a371537170313270 box27686_16_gram1325_run0_eq (box27686_16_gram1325_run32_eq)

def box27686_16_gram1325 : Tree 12 := .close 38 0x86b996b898b69675984395718621762198a084a0a9409740213061a5819382738073a6537653914390436352a05140313270984084a743a732a787a3527380736372a072a371537170313270
private theorem box27686_16_gram1325_checked : box27686_16_gram1325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1324_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1325_run (by decide +kernel)

private def box27686_16_gram1326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1324_right.bind (run row27686Orientation.signs 32 0x96b898b69675984395718621762184a09740213061a5819382738073a6537653914390436352a05140313270984084a743a732a787a380a35273a0736372a371537170313270))).map Grid.toRows)
private def box27686_16_gram1326_run0 : Option (Grid 12) := box27686_16_gram1326_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1326_run0_eq : (box27686_16_gram1324_right.bind (run row27686Orientation.signs 32 0x96b898b69675984395718621762184a09740213061a5819382738073a6537653914390436352a05140313270984084a743a732a787a380a35273a0736372a371537170313270)) = box27686_16_gram1326_run0 := by decide +kernel

private def box27686_16_gram1326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1326_run0.bind (run row27686Orientation.signs 3 0x96b898b69675))).map Grid.toRows)
private def box27686_16_gram1326_run32 : Option (Grid 12) := box27686_16_gram1326_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1326_run32_eq : (box27686_16_gram1326_run0.bind (run row27686Orientation.signs 3 0x96b898b69675)) = box27686_16_gram1326_run32 := by decide +kernel

private theorem box27686_16_gram1326_run : box27686_16_gram1324_right.bind (run row27686Orientation.signs 35 0x96b898b69675984395718621762184a09740213061a5819382738073a6537653914390436352a05140313270984084a743a732a787a380a35273a0736372a371537170313270) = box27686_16_gram1326_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x96b898b69675984395718621762184a09740213061a5819382738073a6537653914390436352a05140313270984084a743a732a787a380a35273a0736372a371537170313270 box27686_16_gram1326_run0_eq (box27686_16_gram1326_run32_eq)

def box27686_16_gram1326 : Tree 12 := .close 35 0x96b898b69675984395718621762184a09740213061a5819382738073a6537653914390436352a05140313270984084a743a732a787a380a35273a0736372a371537170313270
private theorem box27686_16_gram1326_checked : box27686_16_gram1326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1324_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1326_run (by decide +kernel)

def box27686_16_gram1324 : Tree 12 := .split 3 0x403175a1a471 3 7 (81584725255150) box27686_16_gram1325 box27686_16_gram1326
private theorem box27686_16_gram1324_checked : box27686_16_gram1324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1323_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1324_run box27686_16_gram1324_left_eq box27686_16_gram1324_right_eq box27686_16_gram1325_checked box27686_16_gram1326_checked

private def box27686_16_gram1327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1323_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762198409740213086b998b6917661a58273807370a2a6719671a621862176213270984097402130321061752174a2738273807370a24271a05150317621327021306320321061a52174914376a253714271705142314031a621213084a743a742a732a761a5a675a27387a175a1a471a371))).map Grid.toRows)
private def box27686_16_gram1327_run0 : Option (Grid 12) := box27686_16_gram1327_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1327_run0_eq : (box27686_16_gram1323_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762198409740213086b998b6917661a58273807370a2a6719671a621862176213270984097402130321061752174a2738273807370a24271a05150317621327021306320321061a52174914376a253714271705142314031a621213084a743a742a732a761a5a675a27387a175a1a471a371)) = box27686_16_gram1327_run0 := by decide +kernel

private def box27686_16_gram1327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1327_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762198409740213086b998b6917661a58273807370a2a6719671a621862176213270984097402130321061752174a2738273))).map Grid.toRows)
private def box27686_16_gram1327_run32 : Option (Grid 12) := box27686_16_gram1327_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1327_run32_eq : (box27686_16_gram1327_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762198409740213086b998b6917661a58273807370a2a6719671a621862176213270984097402130321061752174a2738273)) = box27686_16_gram1327_run32 := by decide +kernel

private theorem box27686_16_gram1327_run : box27686_16_gram1323_right.bind (run row27686Orientation.signs 64 0x63b996b8b39898b6637596718621762198409740213086b998b6917661a58273807370a2a6719671a621862176213270984097402130321061752174a2738273807370a24271a05150317621327021306320321061a52174914376a253714271705142314031a621213084a743a742a732a761a5a675a27387a175a1a471a371) = box27686_16_gram1327_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x63b996b8b39898b6637596718621762198409740213086b998b6917661a58273807370a2a6719671a621862176213270984097402130321061752174a2738273807370a24271a05150317621327021306320321061a52174914376a253714271705142314031a621213084a743a742a732a761a5a675a27387a175a1a471a371 box27686_16_gram1327_run0_eq (box27686_16_gram1327_run32_eq)

def box27686_16_gram1327 : Tree 12 := .close 64 0x63b996b8b39898b6637596718621762198409740213086b998b6917661a58273807370a2a6719671a621862176213270984097402130321061752174a2738273807370a24271a05150317621327021306320321061a52174914376a253714271705142314031a621213084a743a742a732a761a5a675a27387a175a1a471a371
private theorem box27686_16_gram1327_checked : box27686_16_gram1327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1323_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1327_run (by decide +kernel)

def box27686_16_gram1323 : Tree 12 := .split 10 0x503153719731327032a7507375a1a37143717031 1 10 (149210258988269) box27686_16_gram1324 box27686_16_gram1327
private theorem box27686_16_gram1323_checked : box27686_16_gram1323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1322_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1323_run box27686_16_gram1323_left_eq box27686_16_gram1323_right_eq box27686_16_gram1324_checked box27686_16_gram1327_checked

private def box27686_16_gram1328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1322_right.bind (run row27686Orientation.signs 32 0x61a587a3a2738273a372a671762132a061a587a3a273a372a671762132a0213061a5a62161a5a273a62132a061a5a62121a761a5a273a37232a02130a273a37232a0a273a372a051503132a09740a273a073537197314031327032a750739143a07275a1a37143717031))).map Grid.toRows)
private def box27686_16_gram1328_run0 : Option (Grid 12) := box27686_16_gram1328_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1328_run0_eq : (box27686_16_gram1322_right.bind (run row27686Orientation.signs 32 0x61a587a3a2738273a372a671762132a061a587a3a273a372a671762132a0213061a5a62161a5a273a62132a061a5a62121a761a5a273a37232a02130a273a37232a0a273a372a051503132a09740a273a073537197314031327032a750739143a07275a1a37143717031)) = box27686_16_gram1328_run0 := by decide +kernel

private def box27686_16_gram1328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1328_run0.bind (run row27686Orientation.signs 21 0x61a587a3a2738273a372a671762132a061a587a3a273a372a671762132a0213061a5a62161a5a273a621))).map Grid.toRows)
private def box27686_16_gram1328_run32 : Option (Grid 12) := box27686_16_gram1328_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1328_run32_eq : (box27686_16_gram1328_run0.bind (run row27686Orientation.signs 21 0x61a587a3a2738273a372a671762132a061a587a3a273a372a671762132a0213061a5a62161a5a273a621)) = box27686_16_gram1328_run32 := by decide +kernel

private theorem box27686_16_gram1328_run : box27686_16_gram1322_right.bind (run row27686Orientation.signs 53 0x61a587a3a2738273a372a671762132a061a587a3a273a372a671762132a0213061a5a62161a5a273a62132a061a5a62121a761a5a273a37232a02130a273a37232a0a273a372a051503132a09740a273a073537197314031327032a750739143a07275a1a37143717031) = box27686_16_gram1328_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x61a587a3a2738273a372a671762132a061a587a3a273a372a671762132a0213061a5a62161a5a273a62132a061a5a62121a761a5a273a37232a02130a273a37232a0a273a372a051503132a09740a273a073537197314031327032a750739143a07275a1a37143717031 box27686_16_gram1328_run0_eq (box27686_16_gram1328_run32_eq)

private def box27686_16_gram1328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1328_run32 0 0 1 10 (149210258988269) false).map Grid.toRows)
private def box27686_16_gram1328_left : Option (Grid 12) := box27686_16_gram1328_leftRows.map Grid.ofRows
private theorem box27686_16_gram1328_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1328_run32 0 0 1 10 (149210258988269) false = box27686_16_gram1328_left := by decide +kernel

private def box27686_16_gram1328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1328_run32 0 0 1 10 (149210258988269) true).map Grid.toRows)
private def box27686_16_gram1328_right : Option (Grid 12) := box27686_16_gram1328_rightRows.map Grid.ofRows
private theorem box27686_16_gram1328_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1328_run32 0 0 1 10 (149210258988269) true = box27686_16_gram1328_right := by decide +kernel

private def box27686_16_gram1329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1328_left.bind (run row27686Orientation.signs 32 0x108381738073876381a270a2a082807263718271826176212130321086b963b996b8b39832a721a798b661a587a380a3a273a382a372a671967182618621762198a032a0213086b921a798b661a580a3a983a273827380a2a372a671967182618621762198a032a0a9409740213086b998b661a5a2738273807370a2a6719671a05150318621762198a032a0213086b921a798b661a5a27382738073a671967153718621762132a0a9409840213084a721a761a587a3a2738273807387a175a1a671a471a3718261a0518621762132a02130))).map Grid.toRows)
private def box27686_16_gram1329_run0 : Option (Grid 12) := box27686_16_gram1329_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1329_run0_eq : (box27686_16_gram1328_left.bind (run row27686Orientation.signs 32 0x108381738073876381a270a2a082807263718271826176212130321086b963b996b8b39832a721a798b661a587a380a3a273a382a372a671967182618621762198a032a0213086b921a798b661a580a3a983a273827380a2a372a671967182618621762198a032a0a9409740213086b998b661a5a2738273807370a2a6719671a05150318621762198a032a0213086b921a798b661a5a27382738073a671967153718621762132a0a9409840213084a721a761a587a3a2738273807387a175a1a671a471a3718261a0518621762132a02130)) = box27686_16_gram1329_run0 := by decide +kernel

private def box27686_16_gram1329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1329_run0.bind (run row27686Orientation.signs 32 0x108381738073876381a270a2a082807263718271826176212130321086b963b996b8b39832a721a798b661a587a380a3a273a382a372a671967182618621762198a032a0213086b921a798b661a580a3a983a273827380a2a372a671967182618621762198a032a0a9409740213086b998b661a5a2738273807370a2a6719671a05150318621762198a032a0213086b921a7))).map Grid.toRows)
private def box27686_16_gram1329_run32 : Option (Grid 12) := box27686_16_gram1329_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1329_run32_eq : (box27686_16_gram1329_run0.bind (run row27686Orientation.signs 32 0x108381738073876381a270a2a082807263718271826176212130321086b963b996b8b39832a721a798b661a587a380a3a273a382a372a671967182618621762198a032a0213086b921a798b661a580a3a983a273827380a2a372a671967182618621762198a032a0a9409740213086b998b661a5a2738273807370a2a6719671a05150318621762198a032a0213086b921a7)) = box27686_16_gram1329_run32 := by decide +kernel

private def box27686_16_gram1329_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1329_run32.bind (run row27686Orientation.signs 32 0x108381738073876381a270a2a082807263718271826176212130321086b963b996b8b39832a721a798b661a587a380a3a273a382a372a671967182618621762198a032a0213086b921a798b661a580a3a983))).map Grid.toRows)
private def box27686_16_gram1329_run64 : Option (Grid 12) := box27686_16_gram1329_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1329_run64_eq : (box27686_16_gram1329_run32.bind (run row27686Orientation.signs 32 0x108381738073876381a270a2a082807263718271826176212130321086b963b996b8b39832a721a798b661a587a380a3a273a382a372a671967182618621762198a032a0213086b921a798b661a580a3a983)) = box27686_16_gram1329_run64 := by decide +kernel

private def box27686_16_gram1329_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1329_run64.bind (run row27686Orientation.signs 9 0x108381738073876381a270a2a08280726371))).map Grid.toRows)
private def box27686_16_gram1329_run96 : Option (Grid 12) := box27686_16_gram1329_run96Rows.map Grid.ofRows
private theorem box27686_16_gram1329_run96_eq : (box27686_16_gram1329_run64.bind (run row27686Orientation.signs 9 0x108381738073876381a270a2a08280726371)) = box27686_16_gram1329_run96 := by decide +kernel

private theorem box27686_16_gram1329_run : box27686_16_gram1328_left.bind (run row27686Orientation.signs 105 0x108381738073876381a270a2a082807263718271826176212130321086b963b996b8b39832a721a798b661a587a380a3a273a382a372a671967182618621762198a032a0213086b921a798b661a580a3a983a273827380a2a372a671967182618621762198a032a0a9409740213086b998b661a5a2738273807370a2a6719671a05150318621762198a032a0213086b921a798b661a5a27382738073a671967153718621762132a0a9409840213084a721a761a587a3a2738273807387a175a1a671a471a3718261a0518621762132a02130) = box27686_16_gram1329_run96 :=
  run_from_eq row27686Orientation.signs 32 73 0x108381738073876381a270a2a082807263718271826176212130321086b963b996b8b39832a721a798b661a587a380a3a273a382a372a671967182618621762198a032a0213086b921a798b661a580a3a983a273827380a2a372a671967182618621762198a032a0a9409740213086b998b661a5a2738273807370a2a6719671a05150318621762198a032a0213086b921a798b661a5a27382738073a671967153718621762132a0a9409840213084a721a761a587a3a2738273807387a175a1a671a471a3718261a0518621762132a02130 box27686_16_gram1329_run0_eq (run_from_eq row27686Orientation.signs 32 41 0x108381738073876381a270a2a082807263718271826176212130321086b963b996b8b39832a721a798b661a587a380a3a273a382a372a671967182618621762198a032a0213086b921a798b661a580a3a983a273827380a2a372a671967182618621762198a032a0a9409740213086b998b661a5a2738273807370a2a6719671a05150318621762198a032a0213086b921a7 box27686_16_gram1329_run32_eq (run_from_eq row27686Orientation.signs 32 9 0x108381738073876381a270a2a082807263718271826176212130321086b963b996b8b39832a721a798b661a587a380a3a273a382a372a671967182618621762198a032a0213086b921a798b661a580a3a983 box27686_16_gram1329_run64_eq (box27686_16_gram1329_run96_eq)))

def box27686_16_gram1329 : Tree 12 := .close 105 0x108381738073876381a270a2a082807263718271826176212130321086b963b996b8b39832a721a798b661a587a380a3a273a382a372a671967182618621762198a032a0213086b921a798b661a580a3a983a273827380a2a372a671967182618621762198a032a0a9409740213086b998b661a5a2738273807370a2a6719671a05150318621762198a032a0213086b921a798b661a5a27382738073a671967153718621762132a0a9409840213084a721a761a587a3a2738273807387a175a1a671a471a3718261a0518621762132a02130
private theorem box27686_16_gram1329_checked : box27686_16_gram1329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1328_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1329_run (by decide +kernel)

private def box27686_16_gram1330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1328_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371))).map Grid.toRows)
private def box27686_16_gram1330_run0 : Option (Grid 12) := box27686_16_gram1330_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1330_run0_eq : (box27686_16_gram1328_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371)) = box27686_16_gram1330_run0 := by decide +kernel

private theorem box27686_16_gram1330_run : box27686_16_gram1328_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371) = box27686_16_gram1330_run0 :=
  box27686_16_gram1330_run0_eq

def box27686_16_gram1330 : Tree 12 := .close 4 0x312032a721a7a371
private theorem box27686_16_gram1330_checked : box27686_16_gram1330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1328_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1330_run (by decide +kernel)

def box27686_16_gram1328 : Tree 12 := .split 53 0x61a587a3a2738273a372a671762132a061a587a3a273a372a671762132a0213061a5a62161a5a273a62132a061a5a62121a761a5a273a37232a02130a273a37232a0a273a372a051503132a09740a273a073537197314031327032a750739143a07275a1a37143717031 1 10 (149210258988269) box27686_16_gram1329 box27686_16_gram1330
private theorem box27686_16_gram1328_checked : box27686_16_gram1328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1322_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1328_run box27686_16_gram1328_left_eq box27686_16_gram1328_right_eq box27686_16_gram1329_checked box27686_16_gram1330_checked

def box27686_16_gram1322 : Tree 12 := .split 2 0x43a7a371 1 7 (-56861732013596) box27686_16_gram1323 box27686_16_gram1328
private theorem box27686_16_gram1322_checked : box27686_16_gram1322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1310_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1322_run box27686_16_gram1322_left_eq box27686_16_gram1322_right_eq box27686_16_gram1323_checked box27686_16_gram1328_checked

def box27686_16_gram1310 : Tree 12 := .split 1 0xa471 3 7 (75615993679327) box27686_16_gram1311 box27686_16_gram1322
theorem box27686_16_gram1310_checked : box27686_16_gram1310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1284_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1310_run box27686_16_gram1310_left_eq box27686_16_gram1310_right_eq box27686_16_gram1311_checked box27686_16_gram1322_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
