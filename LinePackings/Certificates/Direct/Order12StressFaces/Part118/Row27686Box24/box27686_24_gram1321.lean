module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram1321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1305_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_24_gram1321_run0 : Option (Grid 12) := box27686_24_gram1321_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1321_run0_eq : (box27686_24_gram1305_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_24_gram1321_run0 := by decide +kernel

private theorem box27686_24_gram1321_run : box27686_24_gram1305_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_24_gram1321_run0 :=
  box27686_24_gram1321_run0_eq

private def box27686_24_gram1321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1321_run0 0 0 1 7 (-37951765890128) false).map Grid.toRows)
private def box27686_24_gram1321_left : Option (Grid 12) := box27686_24_gram1321_leftRows.map Grid.ofRows
private theorem box27686_24_gram1321_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1321_run0 0 0 1 7 (-37951765890128) false = box27686_24_gram1321_left := by decide +kernel

private def box27686_24_gram1321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1321_run0 0 0 1 7 (-37951765890128) true).map Grid.toRows)
private def box27686_24_gram1321_right : Option (Grid 12) := box27686_24_gram1321_rightRows.map Grid.ofRows
private theorem box27686_24_gram1321_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1321_run0 0 0 1 7 (-37951765890128) true = box27686_24_gram1321_right := by decide +kernel

private def box27686_24_gram1322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1321_left.bind (run row27686Orientation.signs 5 0x4371403143a7a471a371))).map Grid.toRows)
private def box27686_24_gram1322_run0 : Option (Grid 12) := box27686_24_gram1322_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1322_run0_eq : (box27686_24_gram1321_left.bind (run row27686Orientation.signs 5 0x4371403143a7a471a371)) = box27686_24_gram1322_run0 := by decide +kernel

private theorem box27686_24_gram1322_run : box27686_24_gram1321_left.bind (run row27686Orientation.signs 5 0x4371403143a7a471a371) = box27686_24_gram1322_run0 :=
  box27686_24_gram1322_run0_eq

private def box27686_24_gram1322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1322_run0 0 0 1 10 (106133392324145) false).map Grid.toRows)
private def box27686_24_gram1322_left : Option (Grid 12) := box27686_24_gram1322_leftRows.map Grid.ofRows
private theorem box27686_24_gram1322_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1322_run0 0 0 1 10 (106133392324145) false = box27686_24_gram1322_left := by decide +kernel

private def box27686_24_gram1322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1322_run0 0 0 1 10 (106133392324145) true).map Grid.toRows)
private def box27686_24_gram1322_right : Option (Grid 12) := box27686_24_gram1322_rightRows.map Grid.ofRows
private theorem box27686_24_gram1322_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1322_run0 0 0 1 10 (106133392324145) true = box27686_24_gram1322_right := by decide +kernel

private def box27686_24_gram1323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1322_left.bind (run row27686Orientation.signs 9 0x984084935471984084a7807387a175a1a471))).map Grid.toRows)
private def box27686_24_gram1323_run0 : Option (Grid 12) := box27686_24_gram1323_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1323_run0_eq : (box27686_24_gram1322_left.bind (run row27686Orientation.signs 9 0x984084935471984084a7807387a175a1a471)) = box27686_24_gram1323_run0 := by decide +kernel

private theorem box27686_24_gram1323_run : box27686_24_gram1322_left.bind (run row27686Orientation.signs 9 0x984084935471984084a7807387a175a1a471) = box27686_24_gram1323_run0 :=
  box27686_24_gram1323_run0_eq

private def box27686_24_gram1323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1323_run0 0 0 3 7 (84280726046032) false).map Grid.toRows)
private def box27686_24_gram1323_left : Option (Grid 12) := box27686_24_gram1323_leftRows.map Grid.ofRows
private theorem box27686_24_gram1323_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1323_run0 0 0 3 7 (84280726046032) false = box27686_24_gram1323_left := by decide +kernel

private def box27686_24_gram1323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1323_run0 0 0 3 7 (84280726046032) true).map Grid.toRows)
private def box27686_24_gram1323_right : Option (Grid 12) := box27686_24_gram1323_rightRows.map Grid.ofRows
private theorem box27686_24_gram1323_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1323_run0 0 0 3 7 (84280726046032) true = box27686_24_gram1323_right := by decide +kernel

private def box27686_24_gram1324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1323_left.bind (run row27686Orientation.signs 32 0x826186b996b86175827387a196718671762198406175819384717621917497838073769287a196b88193862161a591749783a653635287a192a0a940984084938193a273827352732173637287a184a153414031327098408193a983a0738073765391436372a371537143717031))).map Grid.toRows)
private def box27686_24_gram1324_run0 : Option (Grid 12) := box27686_24_gram1324_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1324_run0_eq : (box27686_24_gram1323_left.bind (run row27686Orientation.signs 32 0x826186b996b86175827387a196718671762198406175819384717621917497838073769287a196b88193862161a591749783a653635287a192a0a940984084938193a273827352732173637287a184a153414031327098408193a983a0738073765391436372a371537143717031)) = box27686_24_gram1324_run0 := by decide +kernel

private def box27686_24_gram1324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1324_run0.bind (run row27686Orientation.signs 23 0x826186b996b86175827387a196718671762198406175819384717621917497838073769287a196b88193862161a5))).map Grid.toRows)
private def box27686_24_gram1324_run32 : Option (Grid 12) := box27686_24_gram1324_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1324_run32_eq : (box27686_24_gram1324_run0.bind (run row27686Orientation.signs 23 0x826186b996b86175827387a196718671762198406175819384717621917497838073769287a196b88193862161a5)) = box27686_24_gram1324_run32 := by decide +kernel

private theorem box27686_24_gram1324_run : box27686_24_gram1323_left.bind (run row27686Orientation.signs 55 0x826186b996b86175827387a196718671762198406175819384717621917497838073769287a196b88193862161a591749783a653635287a192a0a940984084938193a273827352732173637287a184a153414031327098408193a983a0738073765391436372a371537143717031) = box27686_24_gram1324_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x826186b996b86175827387a196718671762198406175819384717621917497838073769287a196b88193862161a591749783a653635287a192a0a940984084938193a273827352732173637287a184a153414031327098408193a983a0738073765391436372a371537143717031 box27686_24_gram1324_run0_eq (box27686_24_gram1324_run32_eq)

def box27686_24_gram1324 : Tree 12 := .close 55 0x826186b996b86175827387a196718671762198406175819384717621917497838073769287a196b88193862161a591749783a653635287a192a0a940984084938193a273827352732173637287a184a153414031327098408193a983a0738073765391436372a371537143717031
private theorem box27686_24_gram1324_checked : box27686_24_gram1324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1323_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1324_run (by decide +kernel)

private def box27686_24_gram1325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1323_right.bind (run row27686Orientation.signs 17 0x637276536372765363725273403184a032708193a07380739143a371537143717031))).map Grid.toRows)
private def box27686_24_gram1325_run0 : Option (Grid 12) := box27686_24_gram1325_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1325_run0_eq : (box27686_24_gram1323_right.bind (run row27686Orientation.signs 17 0x637276536372765363725273403184a032708193a07380739143a371537143717031)) = box27686_24_gram1325_run0 := by decide +kernel

private theorem box27686_24_gram1325_run : box27686_24_gram1323_right.bind (run row27686Orientation.signs 17 0x637276536372765363725273403184a032708193a07380739143a371537143717031) = box27686_24_gram1325_run0 :=
  box27686_24_gram1325_run0_eq

private def box27686_24_gram1325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1325_run0 0 0 1 7 (-43633568092963) false).map Grid.toRows)
private def box27686_24_gram1325_left : Option (Grid 12) := box27686_24_gram1325_leftRows.map Grid.ofRows
private theorem box27686_24_gram1325_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1325_run0 0 0 1 7 (-43633568092963) false = box27686_24_gram1325_left := by decide +kernel

private def box27686_24_gram1325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1325_run0 0 0 1 7 (-43633568092963) true).map Grid.toRows)
private def box27686_24_gram1325_right : Option (Grid 12) := box27686_24_gram1325_rightRows.map Grid.ofRows
private theorem box27686_24_gram1325_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1325_run0 0 0 1 7 (-43633568092963) true = box27686_24_gram1325_right := by decide +kernel

private def box27686_24_gram1326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1325_left.bind (run row27686Orientation.signs 32 0x86b996b896758675978386738573984387a19671957197318731762184a061a581932173a0738073a653765398439143635287a175a1a471a371637153714371))).map Grid.toRows)
private def box27686_24_gram1326_run0 : Option (Grid 12) := box27686_24_gram1326_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1326_run0_eq : (box27686_24_gram1325_left.bind (run row27686Orientation.signs 32 0x86b996b896758675978386738573984387a19671957197318731762184a061a581932173a0738073a653765398439143635287a175a1a471a371637153714371)) = box27686_24_gram1326_run0 := by decide +kernel

private theorem box27686_24_gram1326_run : box27686_24_gram1325_left.bind (run row27686Orientation.signs 32 0x86b996b896758675978386738573984387a19671957197318731762184a061a581932173a0738073a653765398439143635287a175a1a471a371637153714371) = box27686_24_gram1326_run0 :=
  box27686_24_gram1326_run0_eq

def box27686_24_gram1326 : Tree 12 := .close 32 0x86b996b896758675978386738573984387a19671957197318731762184a061a581932173a0738073a653765398439143635287a175a1a471a371637153714371
private theorem box27686_24_gram1326_checked : box27686_24_gram1326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1325_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1326_run (by decide +kernel)

private def box27686_24_gram1327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1325_right.bind (run row27686Orientation.signs 32 0x85628671826185418621762186b996b896a586a561a5827352732173a6539843635287a185715371954184a03270a94087a384938193a9835273a073807398439143a07287a175a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_24_gram1327_run0 : Option (Grid 12) := box27686_24_gram1327_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1327_run0_eq : (box27686_24_gram1325_right.bind (run row27686Orientation.signs 32 0x85628671826185418621762186b996b896a586a561a5827352732173a6539843635287a185715371954184a03270a94087a384938193a9835273a073807398439143a07287a175a1a4715471a371537143717031)) = box27686_24_gram1327_run0 := by decide +kernel

private def box27686_24_gram1327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1327_run0.bind (run row27686Orientation.signs 10 0x85628671826185418621762186b996b896a586a5))).map Grid.toRows)
private def box27686_24_gram1327_run32 : Option (Grid 12) := box27686_24_gram1327_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1327_run32_eq : (box27686_24_gram1327_run0.bind (run row27686Orientation.signs 10 0x85628671826185418621762186b996b896a586a5)) = box27686_24_gram1327_run32 := by decide +kernel

private theorem box27686_24_gram1327_run : box27686_24_gram1325_right.bind (run row27686Orientation.signs 42 0x85628671826185418621762186b996b896a586a561a5827352732173a6539843635287a185715371954184a03270a94087a384938193a9835273a073807398439143a07287a175a1a4715471a371537143717031) = box27686_24_gram1327_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x85628671826185418621762186b996b896a586a561a5827352732173a6539843635287a185715371954184a03270a94087a384938193a9835273a073807398439143a07287a175a1a4715471a371537143717031 box27686_24_gram1327_run0_eq (box27686_24_gram1327_run32_eq)

def box27686_24_gram1327 : Tree 12 := .close 42 0x85628671826185418621762186b996b896a586a561a5827352732173a6539843635287a185715371954184a03270a94087a384938193a9835273a073807398439143a07287a175a1a4715471a371537143717031
private theorem box27686_24_gram1327_checked : box27686_24_gram1327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1325_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1327_run (by decide +kernel)

def box27686_24_gram1325 : Tree 12 := .split 17 0x637276536372765363725273403184a032708193a07380739143a371537143717031 1 7 (-43633568092963) box27686_24_gram1326 box27686_24_gram1327
private theorem box27686_24_gram1325_checked : box27686_24_gram1325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1323_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1325_run box27686_24_gram1325_left_eq box27686_24_gram1325_right_eq box27686_24_gram1326_checked box27686_24_gram1327_checked

def box27686_24_gram1323 : Tree 12 := .split 9 0x984084935471984084a7807387a175a1a471 3 7 (84280726046032) box27686_24_gram1324 box27686_24_gram1325
private theorem box27686_24_gram1323_checked : box27686_24_gram1323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1322_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1323_run box27686_24_gram1323_left_eq box27686_24_gram1323_right_eq box27686_24_gram1324_checked box27686_24_gram1325_checked

private def box27686_24_gram1328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1322_right.bind (run row27686Orientation.signs 4 0x403187a375a1a471))).map Grid.toRows)
private def box27686_24_gram1328_run0 : Option (Grid 12) := box27686_24_gram1328_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1328_run0_eq : (box27686_24_gram1322_right.bind (run row27686Orientation.signs 4 0x403187a375a1a471)) = box27686_24_gram1328_run0 := by decide +kernel

private theorem box27686_24_gram1328_run : box27686_24_gram1322_right.bind (run row27686Orientation.signs 4 0x403187a375a1a471) = box27686_24_gram1328_run0 :=
  box27686_24_gram1328_run0_eq

private def box27686_24_gram1328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1328_run0 0 0 3 7 (84280726046032) false).map Grid.toRows)
private def box27686_24_gram1328_left : Option (Grid 12) := box27686_24_gram1328_leftRows.map Grid.ofRows
private theorem box27686_24_gram1328_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1328_run0 0 0 3 7 (84280726046032) false = box27686_24_gram1328_left := by decide +kernel

private def box27686_24_gram1328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1328_run0 0 0 3 7 (84280726046032) true).map Grid.toRows)
private def box27686_24_gram1328_right : Option (Grid 12) := box27686_24_gram1328_rightRows.map Grid.ofRows
private theorem box27686_24_gram1328_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1328_run0 0 0 3 7 (84280726046032) true = box27686_24_gram1328_right := by decide +kernel

private def box27686_24_gram1329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1328_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762196b86175762161a5a6218621984061a5a62184a061a5a65376536352849381939783a2738273527321738073914363729731403198a03270a94043a787a3a0738073765391436372a072a371537143717031))).map Grid.toRows)
private def box27686_24_gram1329_run0 : Option (Grid 12) := box27686_24_gram1329_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1329_run0_eq : (box27686_24_gram1328_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762196b86175762161a5a6218621984061a5a62184a061a5a65376536352849381939783a2738273527321738073914363729731403198a03270a94043a787a3a0738073765391436372a072a371537143717031)) = box27686_24_gram1329_run0 := by decide +kernel

private def box27686_24_gram1329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1329_run0.bind (run row27686Orientation.signs 15 0x86b996b898b696718671762196b86175762161a5a6218621984061a5a621))).map Grid.toRows)
private def box27686_24_gram1329_run32 : Option (Grid 12) := box27686_24_gram1329_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1329_run32_eq : (box27686_24_gram1329_run0.bind (run row27686Orientation.signs 15 0x86b996b898b696718671762196b86175762161a5a6218621984061a5a621)) = box27686_24_gram1329_run32 := by decide +kernel

private theorem box27686_24_gram1329_run : box27686_24_gram1328_left.bind (run row27686Orientation.signs 47 0x86b996b898b696718671762196b86175762161a5a6218621984061a5a62184a061a5a65376536352849381939783a2738273527321738073914363729731403198a03270a94043a787a3a0738073765391436372a072a371537143717031) = box27686_24_gram1329_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x86b996b898b696718671762196b86175762161a5a6218621984061a5a62184a061a5a65376536352849381939783a2738273527321738073914363729731403198a03270a94043a787a3a0738073765391436372a072a371537143717031 box27686_24_gram1329_run0_eq (box27686_24_gram1329_run32_eq)

def box27686_24_gram1329 : Tree 12 := .close 47 0x86b996b898b696718671762196b86175762161a5a6218621984061a5a62184a061a5a65376536352849381939783a2738273527321738073914363729731403198a03270a94043a787a3a0738073765391436372a072a371537143717031
private theorem box27686_24_gram1329_checked : box27686_24_gram1329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1328_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1329_run (by decide +kernel)

private def box27686_24_gram1330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1328_right.bind (run row27686Orientation.signs 10 0x637298a03270a940a073807376536372a3717031))).map Grid.toRows)
private def box27686_24_gram1330_run0 : Option (Grid 12) := box27686_24_gram1330_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1330_run0_eq : (box27686_24_gram1328_right.bind (run row27686Orientation.signs 10 0x637298a03270a940a073807376536372a3717031)) = box27686_24_gram1330_run0 := by decide +kernel

private theorem box27686_24_gram1330_run : box27686_24_gram1328_right.bind (run row27686Orientation.signs 10 0x637298a03270a940a073807376536372a3717031) = box27686_24_gram1330_run0 :=
  box27686_24_gram1330_run0_eq

private def box27686_24_gram1330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1330_run0 0 0 1 7 (-43633568092963) false).map Grid.toRows)
private def box27686_24_gram1330_left : Option (Grid 12) := box27686_24_gram1330_leftRows.map Grid.ofRows
private theorem box27686_24_gram1330_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1330_run0 0 0 1 7 (-43633568092963) false = box27686_24_gram1330_left := by decide +kernel

private def box27686_24_gram1330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1330_run0 0 0 1 7 (-43633568092963) true).map Grid.toRows)
private def box27686_24_gram1330_right : Option (Grid 12) := box27686_24_gram1330_rightRows.map Grid.ofRows
private theorem box27686_24_gram1330_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1330_run0 0 0 1 7 (-43633568092963) true = box27686_24_gram1330_right := by decide +kernel

private def box27686_24_gram1331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1330_left.bind (run row27686Orientation.signs 32 0x98b6967586759783984387a1867195718571954185419731762184a061a58493819321738073a65391436352327043a787a35273a073765375a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_24_gram1331_run0 : Option (Grid 12) := box27686_24_gram1331_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1331_run0_eq : (box27686_24_gram1330_left.bind (run row27686Orientation.signs 32 0x98b6967586759783984387a1867195718571954185419731762184a061a58493819321738073a65391436352327043a787a35273a073765375a1a4715471a371537143717031)) = box27686_24_gram1331_run0 := by decide +kernel

private def box27686_24_gram1331_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1331_run0.bind (run row27686Orientation.signs 3 0x98b696758675))).map Grid.toRows)
private def box27686_24_gram1331_run32 : Option (Grid 12) := box27686_24_gram1331_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1331_run32_eq : (box27686_24_gram1331_run0.bind (run row27686Orientation.signs 3 0x98b696758675)) = box27686_24_gram1331_run32 := by decide +kernel

private theorem box27686_24_gram1331_run : box27686_24_gram1330_left.bind (run row27686Orientation.signs 35 0x98b6967586759783984387a1867195718571954185419731762184a061a58493819321738073a65391436352327043a787a35273a073765375a1a4715471a371537143717031) = box27686_24_gram1331_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x98b6967586759783984387a1867195718571954185419731762184a061a58493819321738073a65391436352327043a787a35273a073765375a1a4715471a371537143717031 box27686_24_gram1331_run0_eq (box27686_24_gram1331_run32_eq)

def box27686_24_gram1331 : Tree 12 := .close 35 0x98b6967586759783984387a1867195718571954185419731762184a061a58493819321738073a65391436352327043a787a35273a073765375a1a4715471a371537143717031
private theorem box27686_24_gram1331_checked : box27686_24_gram1331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1330_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1331_run (by decide +kernel)

private def box27686_24_gram1332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1330_right.bind (run row27686Orientation.signs 32 0x98b69675978398438671957195419731762184a096b886a561a598a38193857321738073a65398439143635254715371403184a03270a94043a787a384935273a07375a1a471a371537143717031))).map Grid.toRows)
private def box27686_24_gram1332_run0 : Option (Grid 12) := box27686_24_gram1332_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1332_run0_eq : (box27686_24_gram1330_right.bind (run row27686Orientation.signs 32 0x98b69675978398438671957195419731762184a096b886a561a598a38193857321738073a65398439143635254715371403184a03270a94043a787a384935273a07375a1a471a371537143717031)) = box27686_24_gram1332_run0 := by decide +kernel

private def box27686_24_gram1332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1332_run0.bind (run row27686Orientation.signs 7 0x98b6967597839843867195719541))).map Grid.toRows)
private def box27686_24_gram1332_run32 : Option (Grid 12) := box27686_24_gram1332_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1332_run32_eq : (box27686_24_gram1332_run0.bind (run row27686Orientation.signs 7 0x98b6967597839843867195719541)) = box27686_24_gram1332_run32 := by decide +kernel

private theorem box27686_24_gram1332_run : box27686_24_gram1330_right.bind (run row27686Orientation.signs 39 0x98b69675978398438671957195419731762184a096b886a561a598a38193857321738073a65398439143635254715371403184a03270a94043a787a384935273a07375a1a471a371537143717031) = box27686_24_gram1332_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x98b69675978398438671957195419731762184a096b886a561a598a38193857321738073a65398439143635254715371403184a03270a94043a787a384935273a07375a1a471a371537143717031 box27686_24_gram1332_run0_eq (box27686_24_gram1332_run32_eq)

def box27686_24_gram1332 : Tree 12 := .close 39 0x98b69675978398438671957195419731762184a096b886a561a598a38193857321738073a65398439143635254715371403184a03270a94043a787a384935273a07375a1a471a371537143717031
private theorem box27686_24_gram1332_checked : box27686_24_gram1332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1330_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1332_run (by decide +kernel)

def box27686_24_gram1330 : Tree 12 := .split 10 0x637298a03270a940a073807376536372a3717031 1 7 (-43633568092963) box27686_24_gram1331 box27686_24_gram1332
private theorem box27686_24_gram1330_checked : box27686_24_gram1330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1328_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1330_run box27686_24_gram1330_left_eq box27686_24_gram1330_right_eq box27686_24_gram1331_checked box27686_24_gram1332_checked

def box27686_24_gram1328 : Tree 12 := .split 4 0x403187a375a1a471 3 7 (84280726046032) box27686_24_gram1329 box27686_24_gram1330
private theorem box27686_24_gram1328_checked : box27686_24_gram1328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1322_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1328_run box27686_24_gram1328_left_eq box27686_24_gram1328_right_eq box27686_24_gram1329_checked box27686_24_gram1330_checked

def box27686_24_gram1322 : Tree 12 := .split 5 0x4371403143a7a471a371 1 10 (106133392324145) box27686_24_gram1323 box27686_24_gram1328
private theorem box27686_24_gram1322_checked : box27686_24_gram1322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1321_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1322_run box27686_24_gram1322_left_eq box27686_24_gram1322_right_eq box27686_24_gram1323_checked box27686_24_gram1328_checked

private def box27686_24_gram1333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1321_right.bind (run row27686Orientation.signs 4 0xa974765197317031))).map Grid.toRows)
private def box27686_24_gram1333_run0 : Option (Grid 12) := box27686_24_gram1333_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1333_run0_eq : (box27686_24_gram1321_right.bind (run row27686Orientation.signs 4 0xa974765197317031)) = box27686_24_gram1333_run0 := by decide +kernel

private theorem box27686_24_gram1333_run : box27686_24_gram1321_right.bind (run row27686Orientation.signs 4 0xa974765197317031) = box27686_24_gram1333_run0 :=
  box27686_24_gram1333_run0_eq

private def box27686_24_gram1333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1333_run0 0 0 1 10 (106133392324145) false).map Grid.toRows)
private def box27686_24_gram1333_left : Option (Grid 12) := box27686_24_gram1333_leftRows.map Grid.ofRows
private theorem box27686_24_gram1333_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1333_run0 0 0 1 10 (106133392324145) false = box27686_24_gram1333_left := by decide +kernel

private def box27686_24_gram1333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1333_run0 0 0 1 10 (106133392324145) true).map Grid.toRows)
private def box27686_24_gram1333_right : Option (Grid 12) := box27686_24_gram1333_rightRows.map Grid.ofRows
private theorem box27686_24_gram1333_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1333_run0 0 0 1 10 (106133392324145) true = box27686_24_gram1333_right := by decide +kernel

private def box27686_24_gram1334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1333_left.bind (run row27686Orientation.signs 8 0x817387a18173547187a175a154a1a471))).map Grid.toRows)
private def box27686_24_gram1334_run0 : Option (Grid 12) := box27686_24_gram1334_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1334_run0_eq : (box27686_24_gram1333_left.bind (run row27686Orientation.signs 8 0x817387a18173547187a175a154a1a471)) = box27686_24_gram1334_run0 := by decide +kernel

private theorem box27686_24_gram1334_run : box27686_24_gram1333_left.bind (run row27686Orientation.signs 8 0x817387a18173547187a175a154a1a471) = box27686_24_gram1334_run0 :=
  box27686_24_gram1334_run0_eq

private def box27686_24_gram1334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1334_run0 0 0 3 7 (84280726046032) false).map Grid.toRows)
private def box27686_24_gram1334_left : Option (Grid 12) := box27686_24_gram1334_leftRows.map Grid.ofRows
private theorem box27686_24_gram1334_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1334_run0 0 0 3 7 (84280726046032) false = box27686_24_gram1334_left := by decide +kernel

private def box27686_24_gram1334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1334_run0 0 0 3 7 (84280726046032) true).map Grid.toRows)
private def box27686_24_gram1334_right : Option (Grid 12) := box27686_24_gram1334_rightRows.map Grid.ofRows
private theorem box27686_24_gram1334_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1334_run0 0 0 3 7 (84280726046032) true = box27686_24_gram1334_right := by decide +kernel

private def box27686_24_gram1335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1334_left.bind (run row27686Orientation.signs 32 0x60a8a09898b6a096a9748064978390838073607264a1a6817681a67196718671762184a084906490918086b996b898b6617587a160819671867164717621983096b898b6617597838173807387a19671867184717621983096b8617597838173807387a1867176219830617581738073975387a19541762161a581732173a65376539143635287a140513270632043a752738173a0735073a072607287a1a371537170313270))).map Grid.toRows)
private def box27686_24_gram1335_run0 : Option (Grid 12) := box27686_24_gram1335_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1335_run0_eq : (box27686_24_gram1334_left.bind (run row27686Orientation.signs 32 0x60a8a09898b6a096a9748064978390838073607264a1a6817681a67196718671762184a084906490918086b996b898b6617587a160819671867164717621983096b898b6617597838173807387a19671867184717621983096b8617597838173807387a1867176219830617581738073975387a19541762161a581732173a65376539143635287a140513270632043a752738173a0735073a072607287a1a371537170313270)) = box27686_24_gram1335_run0 := by decide +kernel

private def box27686_24_gram1335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1335_run0.bind (run row27686Orientation.signs 32 0x60a8a09898b6a096a9748064978390838073607264a1a6817681a67196718671762184a084906490918086b996b898b6617587a160819671867164717621983096b898b6617597838173807387a19671867184717621983096b8617597838173807387a18671))).map Grid.toRows)
private def box27686_24_gram1335_run32 : Option (Grid 12) := box27686_24_gram1335_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1335_run32_eq : (box27686_24_gram1335_run0.bind (run row27686Orientation.signs 32 0x60a8a09898b6a096a9748064978390838073607264a1a6817681a67196718671762184a084906490918086b996b898b6617587a160819671867164717621983096b898b6617597838173807387a19671867184717621983096b8617597838173807387a18671)) = box27686_24_gram1335_run32 := by decide +kernel

private def box27686_24_gram1335_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1335_run32.bind (run row27686Orientation.signs 19 0x60a8a09898b6a096a9748064978390838073607264a1a6817681a67196718671762184a08490))).map Grid.toRows)
private def box27686_24_gram1335_run64 : Option (Grid 12) := box27686_24_gram1335_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1335_run64_eq : (box27686_24_gram1335_run32.bind (run row27686Orientation.signs 19 0x60a8a09898b6a096a9748064978390838073607264a1a6817681a67196718671762184a08490)) = box27686_24_gram1335_run64 := by decide +kernel

private theorem box27686_24_gram1335_run : box27686_24_gram1334_left.bind (run row27686Orientation.signs 83 0x60a8a09898b6a096a9748064978390838073607264a1a6817681a67196718671762184a084906490918086b996b898b6617587a160819671867164717621983096b898b6617597838173807387a19671867184717621983096b8617597838173807387a1867176219830617581738073975387a19541762161a581732173a65376539143635287a140513270632043a752738173a0735073a072607287a1a371537170313270) = box27686_24_gram1335_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x60a8a09898b6a096a9748064978390838073607264a1a6817681a67196718671762184a084906490918086b996b898b6617587a160819671867164717621983096b898b6617597838173807387a19671867184717621983096b8617597838173807387a1867176219830617581738073975387a19541762161a581732173a65376539143635287a140513270632043a752738173a0735073a072607287a1a371537170313270 box27686_24_gram1335_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x60a8a09898b6a096a9748064978390838073607264a1a6817681a67196718671762184a084906490918086b996b898b6617587a160819671867164717621983096b898b6617597838173807387a19671867184717621983096b8617597838173807387a18671 box27686_24_gram1335_run32_eq (box27686_24_gram1335_run64_eq))

def box27686_24_gram1335 : Tree 12 := .close 83 0x60a8a09898b6a096a9748064978390838073607264a1a6817681a67196718671762184a084906490918086b996b898b6617587a160819671867164717621983096b898b6617597838173807387a19671867184717621983096b8617597838173807387a1867176219830617581738073975387a19541762161a581732173a65376539143635287a140513270632043a752738173a0735073a072607287a1a371537170313270
private theorem box27686_24_gram1335_checked : box27686_24_gram1335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1334_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1335_run (by decide +kernel)

private def box27686_24_gram1336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1334_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b66175817387a1967186717621984096b898b6617596718671762184a096b8617597838173807387a186717621984061758173807387a1762184a061a59753a6537653635252738173217391434051954150313270632084a743a7a073807350739143a072607287a1a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram1336_run0 : Option (Grid 12) := box27686_24_gram1336_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1336_run0_eq : (box27686_24_gram1334_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b66175817387a1967186717621984096b898b6617596718671762184a096b8617597838173807387a186717621984061758173807387a1762184a061a59753a6537653635252738173217391434051954150313270632084a743a7a073807350739143a072607287a1a3715371437170313270)) = box27686_24_gram1336_run0 := by decide +kernel

private def box27686_24_gram1336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1336_run0.bind (run row27686Orientation.signs 31 0x70627681608186b996b898b66175817387a1967186717621984096b898b6617596718671762184a096b8617597838173807387a186717621984061758173))).map Grid.toRows)
private def box27686_24_gram1336_run32 : Option (Grid 12) := box27686_24_gram1336_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1336_run32_eq : (box27686_24_gram1336_run0.bind (run row27686Orientation.signs 31 0x70627681608186b996b898b66175817387a1967186717621984096b898b6617596718671762184a096b8617597838173807387a186717621984061758173)) = box27686_24_gram1336_run32 := by decide +kernel

private theorem box27686_24_gram1336_run : box27686_24_gram1334_right.bind (run row27686Orientation.signs 63 0x70627681608186b996b898b66175817387a1967186717621984096b898b6617596718671762184a096b8617597838173807387a186717621984061758173807387a1762184a061a59753a6537653635252738173217391434051954150313270632084a743a7a073807350739143a072607287a1a3715371437170313270) = box27686_24_gram1336_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x70627681608186b996b898b66175817387a1967186717621984096b898b6617596718671762184a096b8617597838173807387a186717621984061758173807387a1762184a061a59753a6537653635252738173217391434051954150313270632084a743a7a073807350739143a072607287a1a3715371437170313270 box27686_24_gram1336_run0_eq (box27686_24_gram1336_run32_eq)

def box27686_24_gram1336 : Tree 12 := .close 63 0x70627681608186b996b898b66175817387a1967186717621984096b898b6617596718671762184a096b8617597838173807387a186717621984061758173807387a1762184a061a59753a6537653635252738173217391434051954150313270632084a743a7a073807350739143a072607287a1a3715371437170313270
private theorem box27686_24_gram1336_checked : box27686_24_gram1336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1334_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1336_run (by decide +kernel)

def box27686_24_gram1334 : Tree 12 := .split 8 0x817387a18173547187a175a154a1a471 3 7 (84280726046032) box27686_24_gram1335 box27686_24_gram1336
private theorem box27686_24_gram1334_checked : box27686_24_gram1334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1333_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1334_run box27686_24_gram1334_left_eq box27686_24_gram1334_right_eq box27686_24_gram1335_checked box27686_24_gram1336_checked

private def box27686_24_gram1337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1333_right.bind (run row27686Orientation.signs 9 0x87a18173547187a387a175a154a1a471a371))).map Grid.toRows)
private def box27686_24_gram1337_run0 : Option (Grid 12) := box27686_24_gram1337_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1337_run0_eq : (box27686_24_gram1333_right.bind (run row27686Orientation.signs 9 0x87a18173547187a387a175a154a1a471a371)) = box27686_24_gram1337_run0 := by decide +kernel

private theorem box27686_24_gram1337_run : box27686_24_gram1333_right.bind (run row27686Orientation.signs 9 0x87a18173547187a387a175a154a1a471a371) = box27686_24_gram1337_run0 :=
  box27686_24_gram1337_run0_eq

private def box27686_24_gram1337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1337_run0 0 0 3 7 (84280726046032) false).map Grid.toRows)
private def box27686_24_gram1337_left : Option (Grid 12) := box27686_24_gram1337_leftRows.map Grid.ofRows
private theorem box27686_24_gram1337_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1337_run0 0 0 3 7 (84280726046032) false = box27686_24_gram1337_left := by decide +kernel

private def box27686_24_gram1337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1337_run0 0 0 3 7 (84280726046032) true).map Grid.toRows)
private def box27686_24_gram1337_right : Option (Grid 12) := box27686_24_gram1337_rightRows.map Grid.ofRows
private theorem box27686_24_gram1337_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1337_run0 0 0 3 7 (84280726046032) true = box27686_24_gram1337_right := by decide +kernel

private def box27686_24_gram1338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1337_left.bind (run row27686Orientation.signs 32 0x986086b996b860a898b6a685908385738073607287327681a67196718671857187618261984086b996b898b6617597838173807387a196718671762184a0984096b898b661758173807387a196718671762184a0984096b8617582738173807387a18671762184a09840617581738073975387a19541762184a0974061a5817321738073a65376539143635287a18471405150313270632043a787a352738173a0735073a0726072a371537170313270))).map Grid.toRows)
private def box27686_24_gram1338_run0 : Option (Grid 12) := box27686_24_gram1338_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1338_run0_eq : (box27686_24_gram1337_left.bind (run row27686Orientation.signs 32 0x986086b996b860a898b6a685908385738073607287327681a67196718671857187618261984086b996b898b6617597838173807387a196718671762184a0984096b898b661758173807387a196718671762184a0984096b8617582738173807387a18671762184a09840617581738073975387a19541762184a0974061a5817321738073a65376539143635287a18471405150313270632043a787a352738173a0735073a0726072a371537170313270)) = box27686_24_gram1338_run0 := by decide +kernel

private def box27686_24_gram1338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1338_run0.bind (run row27686Orientation.signs 32 0x986086b996b860a898b6a685908385738073607287327681a67196718671857187618261984086b996b898b6617597838173807387a196718671762184a0984096b898b661758173807387a196718671762184a0984096b8617582738173807387a18671762184a09840617581738073))).map Grid.toRows)
private def box27686_24_gram1338_run32 : Option (Grid 12) := box27686_24_gram1338_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1338_run32_eq : (box27686_24_gram1338_run0.bind (run row27686Orientation.signs 32 0x986086b996b860a898b6a685908385738073607287327681a67196718671857187618261984086b996b898b6617597838173807387a196718671762184a0984096b898b661758173807387a196718671762184a0984096b8617582738173807387a18671762184a09840617581738073)) = box27686_24_gram1338_run32 := by decide +kernel

private def box27686_24_gram1338_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1338_run32.bind (run row27686Orientation.signs 24 0x986086b996b860a898b6a685908385738073607287327681a67196718671857187618261984086b996b898b661759783))).map Grid.toRows)
private def box27686_24_gram1338_run64 : Option (Grid 12) := box27686_24_gram1338_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1338_run64_eq : (box27686_24_gram1338_run32.bind (run row27686Orientation.signs 24 0x986086b996b860a898b6a685908385738073607287327681a67196718671857187618261984086b996b898b661759783)) = box27686_24_gram1338_run64 := by decide +kernel

private theorem box27686_24_gram1338_run : box27686_24_gram1337_left.bind (run row27686Orientation.signs 88 0x986086b996b860a898b6a685908385738073607287327681a67196718671857187618261984086b996b898b6617597838173807387a196718671762184a0984096b898b661758173807387a196718671762184a0984096b8617582738173807387a18671762184a09840617581738073975387a19541762184a0974061a5817321738073a65376539143635287a18471405150313270632043a787a352738173a0735073a0726072a371537170313270) = box27686_24_gram1338_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0x986086b996b860a898b6a685908385738073607287327681a67196718671857187618261984086b996b898b6617597838173807387a196718671762184a0984096b898b661758173807387a196718671762184a0984096b8617582738173807387a18671762184a09840617581738073975387a19541762184a0974061a5817321738073a65376539143635287a18471405150313270632043a787a352738173a0735073a0726072a371537170313270 box27686_24_gram1338_run0_eq (run_from_eq row27686Orientation.signs 32 24 0x986086b996b860a898b6a685908385738073607287327681a67196718671857187618261984086b996b898b6617597838173807387a196718671762184a0984096b898b661758173807387a196718671762184a0984096b8617582738173807387a18671762184a09840617581738073 box27686_24_gram1338_run32_eq (box27686_24_gram1338_run64_eq))

def box27686_24_gram1338 : Tree 12 := .close 88 0x986086b996b860a898b6a685908385738073607287327681a67196718671857187618261984086b996b898b6617597838173807387a196718671762184a0984096b898b661758173807387a196718671762184a0984096b8617582738173807387a18671762184a09840617581738073975387a19541762184a0974061a5817321738073a65376539143635287a18471405150313270632043a787a352738173a0735073a0726072a371537170313270
private theorem box27686_24_gram1338_checked : box27686_24_gram1338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1337_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1338_run (by decide +kernel)

private def box27686_24_gram1339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1337_right.bind (run row27686Orientation.signs 32 0x63b8b39898b698a3a983a382826186b996b898b66175967186716371762196b861758671762198406175762184a0a940974061a58173807397537653847140519541a62161a5a27382732173a6539143635250a13270632043a787a35273a0735073a0726072a371537170313270))).map Grid.toRows)
private def box27686_24_gram1339_run0 : Option (Grid 12) := box27686_24_gram1339_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1339_run0_eq : (box27686_24_gram1337_right.bind (run row27686Orientation.signs 32 0x63b8b39898b698a3a983a382826186b996b898b66175967186716371762196b861758671762198406175762184a0a940974061a58173807397537653847140519541a62161a5a27382732173a6539143635250a13270632043a787a35273a0735073a0726072a371537170313270)) = box27686_24_gram1339_run0 := by decide +kernel

private def box27686_24_gram1339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1339_run0.bind (run row27686Orientation.signs 23 0x63b8b39898b698a3a983a382826186b996b898b66175967186716371762196b861758671762198406175762184a0))).map Grid.toRows)
private def box27686_24_gram1339_run32 : Option (Grid 12) := box27686_24_gram1339_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1339_run32_eq : (box27686_24_gram1339_run0.bind (run row27686Orientation.signs 23 0x63b8b39898b698a3a983a382826186b996b898b66175967186716371762196b861758671762198406175762184a0)) = box27686_24_gram1339_run32 := by decide +kernel

private theorem box27686_24_gram1339_run : box27686_24_gram1337_right.bind (run row27686Orientation.signs 55 0x63b8b39898b698a3a983a382826186b996b898b66175967186716371762196b861758671762198406175762184a0a940974061a58173807397537653847140519541a62161a5a27382732173a6539143635250a13270632043a787a35273a0735073a0726072a371537170313270) = box27686_24_gram1339_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x63b8b39898b698a3a983a382826186b996b898b66175967186716371762196b861758671762198406175762184a0a940974061a58173807397537653847140519541a62161a5a27382732173a6539143635250a13270632043a787a35273a0735073a0726072a371537170313270 box27686_24_gram1339_run0_eq (box27686_24_gram1339_run32_eq)

def box27686_24_gram1339 : Tree 12 := .close 55 0x63b8b39898b698a3a983a382826186b996b898b66175967186716371762196b861758671762198406175762184a0a940974061a58173807397537653847140519541a62161a5a27382732173a6539143635250a13270632043a787a35273a0735073a0726072a371537170313270
private theorem box27686_24_gram1339_checked : box27686_24_gram1339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1337_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1339_run (by decide +kernel)

def box27686_24_gram1337 : Tree 12 := .split 9 0x87a18173547187a387a175a154a1a471a371 3 7 (84280726046032) box27686_24_gram1338 box27686_24_gram1339
private theorem box27686_24_gram1337_checked : box27686_24_gram1337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1333_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1337_run box27686_24_gram1337_left_eq box27686_24_gram1337_right_eq box27686_24_gram1338_checked box27686_24_gram1339_checked

def box27686_24_gram1333 : Tree 12 := .split 4 0xa974765197317031 1 10 (106133392324145) box27686_24_gram1334 box27686_24_gram1337
private theorem box27686_24_gram1333_checked : box27686_24_gram1333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1321_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1333_run box27686_24_gram1333_left_eq box27686_24_gram1333_right_eq box27686_24_gram1334_checked box27686_24_gram1337_checked

def box27686_24_gram1321 : Tree 12 := .split 3 0x923032707031 1 7 (-37951765890128) box27686_24_gram1322 box27686_24_gram1333
theorem box27686_24_gram1321_checked : box27686_24_gram1321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1305_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1321_run box27686_24_gram1321_left_eq box27686_24_gram1321_right_eq box27686_24_gram1322_checked box27686_24_gram1333_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
