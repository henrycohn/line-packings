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
private def box27686_24_gram1938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1922_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_24_gram1938_run0 : Option (Grid 12) := box27686_24_gram1938_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1938_run0_eq : (box27686_24_gram1922_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_24_gram1938_run0 := by decide +kernel

private theorem box27686_24_gram1938_run : box27686_24_gram1922_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_24_gram1938_run0 :=
  box27686_24_gram1938_run0_eq

private def box27686_24_gram1938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1938_run0 0 0 3 7 (78370006716073) false).map Grid.toRows)
private def box27686_24_gram1938_left : Option (Grid 12) := box27686_24_gram1938_leftRows.map Grid.ofRows
private theorem box27686_24_gram1938_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1938_run0 0 0 3 7 (78370006716073) false = box27686_24_gram1938_left := by decide +kernel

private def box27686_24_gram1938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1938_run0 0 0 3 7 (78370006716073) true).map Grid.toRows)
private def box27686_24_gram1938_right : Option (Grid 12) := box27686_24_gram1938_rightRows.map Grid.ofRows
private theorem box27686_24_gram1938_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1938_run0 0 0 3 7 (78370006716073) true = box27686_24_gram1938_right := by decide +kernel

private def box27686_24_gram1939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1938_left.bind (run row27686Orientation.signs 1 0x9753))).map Grid.toRows)
private def box27686_24_gram1939_run0 : Option (Grid 12) := box27686_24_gram1939_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1939_run0_eq : (box27686_24_gram1938_left.bind (run row27686Orientation.signs 1 0x9753)) = box27686_24_gram1939_run0 := by decide +kernel

private theorem box27686_24_gram1939_run : box27686_24_gram1938_left.bind (run row27686Orientation.signs 1 0x9753) = box27686_24_gram1939_run0 :=
  box27686_24_gram1939_run0_eq

private def box27686_24_gram1939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1939_run0 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram1939_left : Option (Grid 12) := box27686_24_gram1939_leftRows.map Grid.ofRows
private theorem box27686_24_gram1939_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1939_run0 0 0 1 7 (-83406183512807) false = box27686_24_gram1939_left := by decide +kernel

private def box27686_24_gram1939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1939_run0 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram1939_right : Option (Grid 12) := box27686_24_gram1939_rightRows.map Grid.ofRows
private theorem box27686_24_gram1939_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1939_run0 0 0 1 7 (-83406183512807) true = box27686_24_gram1939_right := by decide +kernel

private def box27686_24_gram1940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1939_left.bind (run row27686Orientation.signs 31 0x615254715371213087a3a273527375a15371a35170513270a375a175637275a1537170513270a17575a1a4515431a1759173507375a14371327175317031))).map Grid.toRows)
private def box27686_24_gram1940_run0 : Option (Grid 12) := box27686_24_gram1940_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1940_run0_eq : (box27686_24_gram1939_left.bind (run row27686Orientation.signs 31 0x615254715371213087a3a273527375a15371a35170513270a375a175637275a1537170513270a17575a1a4515431a1759173507375a14371327175317031)) = box27686_24_gram1940_run0 := by decide +kernel

private theorem box27686_24_gram1940_run : box27686_24_gram1939_left.bind (run row27686Orientation.signs 31 0x615254715371213087a3a273527375a15371a35170513270a375a175637275a1537170513270a17575a1a4515431a1759173507375a14371327175317031) = box27686_24_gram1940_run0 :=
  box27686_24_gram1940_run0_eq

private def box27686_24_gram1940_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1940_run0 0 0 1 10 (151080101342385) false).map Grid.toRows)
private def box27686_24_gram1940_left : Option (Grid 12) := box27686_24_gram1940_leftRows.map Grid.ofRows
private theorem box27686_24_gram1940_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1940_run0 0 0 1 10 (151080101342385) false = box27686_24_gram1940_left := by decide +kernel

private def box27686_24_gram1940_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1940_run0 0 0 1 10 (151080101342385) true).map Grid.toRows)
private def box27686_24_gram1940_right : Option (Grid 12) := box27686_24_gram1940_rightRows.map Grid.ofRows
private theorem box27686_24_gram1940_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1940_run0 0 0 1 10 (151080101342385) true = box27686_24_gram1940_right := by decide +kernel

private def box27686_24_gram1941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1940_left.bind (run row27686Orientation.signs 32 0x218661a582a38193a283a2739143a3828261a621862182a032a0213086b996b843a761a5967581939873a27380739543914396719571a451a3514351a05154315031a6218621762182a032709740213043a761a5a37587a390a380a38193a983a273a0737653914354715371a4517051a341543150314031a62198a032a0a9409840213084a743a761a5a375a273a073807375a182a1a471a3514351a0514031a6213270))).map Grid.toRows)
private def box27686_24_gram1941_run0 : Option (Grid 12) := box27686_24_gram1941_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1941_run0_eq : (box27686_24_gram1940_left.bind (run row27686Orientation.signs 32 0x218661a582a38193a283a2739143a3828261a621862182a032a0213086b996b843a761a5967581939873a27380739543914396719571a451a3514351a05154315031a6218621762182a032709740213043a761a5a37587a390a380a38193a983a273a0737653914354715371a4517051a341543150314031a62198a032a0a9409840213084a743a761a5a375a273a073807375a182a1a471a3514351a0514031a6213270)) = box27686_24_gram1941_run0 := by decide +kernel

private def box27686_24_gram1941_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1941_run0.bind (run row27686Orientation.signs 32 0x218661a582a38193a283a2739143a3828261a621862182a032a0213086b996b843a761a5967581939873a27380739543914396719571a451a3514351a05154315031a6218621762182a032709740213043a761a5a37587a390a380a38193a983a273a073))).map Grid.toRows)
private def box27686_24_gram1941_run32 : Option (Grid 12) := box27686_24_gram1941_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1941_run32_eq : (box27686_24_gram1941_run0.bind (run row27686Orientation.signs 32 0x218661a582a38193a283a2739143a3828261a621862182a032a0213086b996b843a761a5967581939873a27380739543914396719571a451a3514351a05154315031a6218621762182a032709740213043a761a5a37587a390a380a38193a983a273a073)) = box27686_24_gram1941_run32 := by decide +kernel

private def box27686_24_gram1941_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1941_run32.bind (run row27686Orientation.signs 18 0x218661a582a38193a283a2739143a3828261a621862182a032a0213086b996b843a761a5))).map Grid.toRows)
private def box27686_24_gram1941_run64 : Option (Grid 12) := box27686_24_gram1941_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1941_run64_eq : (box27686_24_gram1941_run32.bind (run row27686Orientation.signs 18 0x218661a582a38193a283a2739143a3828261a621862182a032a0213086b996b843a761a5)) = box27686_24_gram1941_run64 := by decide +kernel

private theorem box27686_24_gram1941_run : box27686_24_gram1940_left.bind (run row27686Orientation.signs 82 0x218661a582a38193a283a2739143a3828261a621862182a032a0213086b996b843a761a5967581939873a27380739543914396719571a451a3514351a05154315031a6218621762182a032709740213043a761a5a37587a390a380a38193a983a273a0737653914354715371a4517051a341543150314031a62198a032a0a9409840213084a743a761a5a375a273a073807375a182a1a471a3514351a0514031a6213270) = box27686_24_gram1941_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x218661a582a38193a283a2739143a3828261a621862182a032a0213086b996b843a761a5967581939873a27380739543914396719571a451a3514351a05154315031a6218621762182a032709740213043a761a5a37587a390a380a38193a983a273a0737653914354715371a4517051a341543150314031a62198a032a0a9409840213084a743a761a5a375a273a073807375a182a1a471a3514351a0514031a6213270 box27686_24_gram1941_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x218661a582a38193a283a2739143a3828261a621862182a032a0213086b996b843a761a5967581939873a27380739543914396719571a451a3514351a05154315031a6218621762182a032709740213043a761a5a37587a390a380a38193a983a273a073 box27686_24_gram1941_run32_eq (box27686_24_gram1941_run64_eq))

def box27686_24_gram1941 : Tree 12 := .close 82 0x218661a582a38193a283a2739143a3828261a621862182a032a0213086b996b843a761a5967581939873a27380739543914396719571a451a3514351a05154315031a6218621762182a032709740213043a761a5a37587a390a380a38193a983a273a0737653914354715371a4517051a341543150314031a62198a032a0a9409840213084a743a761a5a375a273a073807375a182a1a471a3514351a0514031a6213270
private theorem box27686_24_gram1941_checked : box27686_24_gram1941.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1940_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1941_run (by decide +kernel)

private def box27686_24_gram1942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1940_right.bind (run row27686Orientation.signs 3 0x753171a575a1))).map Grid.toRows)
private def box27686_24_gram1942_run0 : Option (Grid 12) := box27686_24_gram1942_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1942_run0_eq : (box27686_24_gram1940_right.bind (run row27686Orientation.signs 3 0x753171a575a1)) = box27686_24_gram1942_run0 := by decide +kernel

private theorem box27686_24_gram1942_run : box27686_24_gram1940_right.bind (run row27686Orientation.signs 3 0x753171a575a1) = box27686_24_gram1942_run0 :=
  box27686_24_gram1942_run0_eq

def box27686_24_gram1942 : Tree 12 := .close 3 0x753171a575a1
private theorem box27686_24_gram1942_checked : box27686_24_gram1942.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1940_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1942_run (by decide +kernel)

def box27686_24_gram1940 : Tree 12 := .split 31 0x615254715371213087a3a273527375a15371a35170513270a375a175637275a1537170513270a17575a1a4515431a1759173507375a14371327175317031 1 10 (151080101342385) box27686_24_gram1941 box27686_24_gram1942
private theorem box27686_24_gram1940_checked : box27686_24_gram1940.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1939_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1940_run box27686_24_gram1940_left_eq box27686_24_gram1940_right_eq box27686_24_gram1941_checked box27686_24_gram1942_checked

private def box27686_24_gram1943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1939_right.bind (run row27686Orientation.signs 3 0x507353717031))).map Grid.toRows)
private def box27686_24_gram1943_run0 : Option (Grid 12) := box27686_24_gram1943_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1943_run0_eq : (box27686_24_gram1939_right.bind (run row27686Orientation.signs 3 0x507353717031)) = box27686_24_gram1943_run0 := by decide +kernel

private theorem box27686_24_gram1943_run : box27686_24_gram1939_right.bind (run row27686Orientation.signs 3 0x507353717031) = box27686_24_gram1943_run0 :=
  box27686_24_gram1943_run0_eq

private def box27686_24_gram1943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1943_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram1943_left : Option (Grid 12) := box27686_24_gram1943_leftRows.map Grid.ofRows
private theorem box27686_24_gram1943_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1943_run0 0 0 1 10 (151587809946824) false = box27686_24_gram1943_left := by decide +kernel

private def box27686_24_gram1943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1943_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram1943_right : Option (Grid 12) := box27686_24_gram1943_rightRows.map Grid.ofRows
private theorem box27686_24_gram1943_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1943_run0 0 0 1 10 (151587809946824) true = box27686_24_gram1943_right := by decide +kernel

private def box27686_24_gram1944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1943_left.bind (run row27686Orientation.signs 5 0x5471705175a182a1a471))).map Grid.toRows)
private def box27686_24_gram1944_run0 : Option (Grid 12) := box27686_24_gram1944_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1944_run0_eq : (box27686_24_gram1943_left.bind (run row27686Orientation.signs 5 0x5471705175a182a1a471)) = box27686_24_gram1944_run0 := by decide +kernel

private theorem box27686_24_gram1944_run : box27686_24_gram1943_left.bind (run row27686Orientation.signs 5 0x5471705175a182a1a471) = box27686_24_gram1944_run0 :=
  box27686_24_gram1944_run0_eq

private def box27686_24_gram1944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1944_run0 0 0 3 7 (72459287386114) false).map Grid.toRows)
private def box27686_24_gram1944_left : Option (Grid 12) := box27686_24_gram1944_leftRows.map Grid.ofRows
private theorem box27686_24_gram1944_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1944_run0 0 0 3 7 (72459287386114) false = box27686_24_gram1944_left := by decide +kernel

private def box27686_24_gram1944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1944_run0 0 0 3 7 (72459287386114) true).map Grid.toRows)
private def box27686_24_gram1944_right : Option (Grid 12) := box27686_24_gram1944_rightRows.map Grid.ofRows
private theorem box27686_24_gram1944_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1944_run0 0 0 3 7 (72459287386114) true = box27686_24_gram1944_right := by decide +kernel

private def box27686_24_gram1945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1944_left.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b661a59671a6218621762186b996b898b661a59671a6218621762186b961a596759671a621762161a581939873a621984061a587938493a65376536352957198409740a273827352732173807395439143904363724031327084a743a787a376536372a371537170313270))).map Grid.toRows)
private def box27686_24_gram1945_run0 : Option (Grid 12) := box27686_24_gram1945_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1945_run0_eq : (box27686_24_gram1944_left.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b661a59671a6218621762186b996b898b661a59671a6218621762186b961a596759671a621762161a581939873a621984061a587938493a65376536352957198409740a273827352732173807395439143904363724031327084a743a787a376536372a371537170313270)) = box27686_24_gram1945_run0 := by decide +kernel

private def box27686_24_gram1945_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1945_run0.bind (run row27686Orientation.signs 30 0x60828072607276816081826186b996b898b661a59671a6218621762186b996b898b661a59671a6218621762186b961a596759671a621762161a58193))).map Grid.toRows)
private def box27686_24_gram1945_run32 : Option (Grid 12) := box27686_24_gram1945_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1945_run32_eq : (box27686_24_gram1945_run0.bind (run row27686Orientation.signs 30 0x60828072607276816081826186b996b898b661a59671a6218621762186b996b898b661a59671a6218621762186b961a596759671a621762161a58193)) = box27686_24_gram1945_run32 := by decide +kernel

private theorem box27686_24_gram1945_run : box27686_24_gram1944_left.bind (run row27686Orientation.signs 62 0x60828072607276816081826186b996b898b661a59671a6218621762186b996b898b661a59671a6218621762186b961a596759671a621762161a581939873a621984061a587938493a65376536352957198409740a273827352732173807395439143904363724031327084a743a787a376536372a371537170313270) = box27686_24_gram1945_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x60828072607276816081826186b996b898b661a59671a6218621762186b996b898b661a59671a6218621762186b961a596759671a621762161a581939873a621984061a587938493a65376536352957198409740a273827352732173807395439143904363724031327084a743a787a376536372a371537170313270 box27686_24_gram1945_run0_eq (box27686_24_gram1945_run32_eq)

def box27686_24_gram1945 : Tree 12 := .close 62 0x60828072607276816081826186b996b898b661a59671a6218621762186b996b898b661a59671a6218621762186b961a596759671a621762161a581939873a621984061a587938493a65376536352957198409740a273827352732173807395439143904363724031327084a743a787a376536372a371537170313270
private theorem box27686_24_gram1945_checked : box27686_24_gram1945.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1944_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1945_run (by decide +kernel)

private def box27686_24_gram1946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1944_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762186b996b898b661a59671a621862186b961a5967581939873a62176219840974061a596a38493827376539543914390434031a62184a0a940984084a743a761a5a27321738073a6536352a451a351a05154315031327043a7a67587a352736372a3716371537132717051753170313270))).map Grid.toRows)
private def box27686_24_gram1946_run0 : Option (Grid 12) := box27686_24_gram1946_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1946_run0_eq : (box27686_24_gram1944_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762186b996b898b661a59671a621862186b961a5967581939873a62176219840974061a596a38493827376539543914390434031a62184a0a940984084a743a761a5a27321738073a6536352a451a351a05154315031327043a7a67587a352736372a3716371537132717051753170313270)) = box27686_24_gram1946_run0 := by decide +kernel

private def box27686_24_gram1946_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1946_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762186b996b898b661a59671a621862186b961a5967581939873a62176219840974061a596a3849382737653954391439043))).map Grid.toRows)
private def box27686_24_gram1946_run32 : Option (Grid 12) := box27686_24_gram1946_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1946_run32_eq : (box27686_24_gram1946_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762186b996b898b661a59671a621862186b961a5967581939873a62176219840974061a596a3849382737653954391439043)) = box27686_24_gram1946_run32 := by decide +kernel

private theorem box27686_24_gram1946_run : box27686_24_gram1944_right.bind (run row27686Orientation.signs 64 0x63b996b8b39898b6637596718621762186b996b898b661a59671a621862186b961a5967581939873a62176219840974061a596a38493827376539543914390434031a62184a0a940984084a743a761a5a27321738073a6536352a451a351a05154315031327043a7a67587a352736372a3716371537132717051753170313270) = box27686_24_gram1946_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x63b996b8b39898b6637596718621762186b996b898b661a59671a621862186b961a5967581939873a62176219840974061a596a38493827376539543914390434031a62184a0a940984084a743a761a5a27321738073a6536352a451a351a05154315031327043a7a67587a352736372a3716371537132717051753170313270 box27686_24_gram1946_run0_eq (box27686_24_gram1946_run32_eq)

def box27686_24_gram1946 : Tree 12 := .close 64 0x63b996b8b39898b6637596718621762186b996b898b661a59671a621862186b961a5967581939873a62176219840974061a596a38493827376539543914390434031a62184a0a940984084a743a761a5a27321738073a6536352a451a351a05154315031327043a7a67587a352736372a3716371537132717051753170313270
private theorem box27686_24_gram1946_checked : box27686_24_gram1946.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1944_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1946_run (by decide +kernel)

def box27686_24_gram1944 : Tree 12 := .split 5 0x5471705175a182a1a471 3 7 (72459287386114) box27686_24_gram1945 box27686_24_gram1946
private theorem box27686_24_gram1944_checked : box27686_24_gram1944.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1943_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1944_run box27686_24_gram1944_left_eq box27686_24_gram1944_right_eq box27686_24_gram1945_checked box27686_24_gram1946_checked

private def box27686_24_gram1947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1943_right.bind (run row27686Orientation.signs 32 0x61a52173a62132a061a5a273a62161a5a62161a52173a653635232a0a2735273637232a032a787a3a27376536372a351a0515031403132705371705143a732a7a67575a1a471a371))).map Grid.toRows)
private def box27686_24_gram1947_run0 : Option (Grid 12) := box27686_24_gram1947_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1947_run0_eq : (box27686_24_gram1943_right.bind (run row27686Orientation.signs 32 0x61a52173a62132a061a5a273a62161a5a62161a52173a653635232a0a2735273637232a032a787a3a27376536372a351a0515031403132705371705143a732a7a67575a1a471a371)) = box27686_24_gram1947_run0 := by decide +kernel

private def box27686_24_gram1947_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1947_run0.bind (run row27686Orientation.signs 4 0x61a52173a62132a0))).map Grid.toRows)
private def box27686_24_gram1947_run32 : Option (Grid 12) := box27686_24_gram1947_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1947_run32_eq : (box27686_24_gram1947_run0.bind (run row27686Orientation.signs 4 0x61a52173a62132a0)) = box27686_24_gram1947_run32 := by decide +kernel

private theorem box27686_24_gram1947_run : box27686_24_gram1943_right.bind (run row27686Orientation.signs 36 0x61a52173a62132a061a5a273a62161a5a62161a52173a653635232a0a2735273637232a032a787a3a27376536372a351a0515031403132705371705143a732a7a67575a1a471a371) = box27686_24_gram1947_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x61a52173a62132a061a5a273a62161a5a62161a52173a653635232a0a2735273637232a032a787a3a27376536372a351a0515031403132705371705143a732a7a67575a1a471a371 box27686_24_gram1947_run0_eq (box27686_24_gram1947_run32_eq)

private def box27686_24_gram1947_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1947_run32 0 0 3 7 (72459287386114) false).map Grid.toRows)
private def box27686_24_gram1947_left : Option (Grid 12) := box27686_24_gram1947_leftRows.map Grid.ofRows
private theorem box27686_24_gram1947_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1947_run32 0 0 3 7 (72459287386114) false = box27686_24_gram1947_left := by decide +kernel

private def box27686_24_gram1947_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1947_run32 0 0 3 7 (72459287386114) true).map Grid.toRows)
private def box27686_24_gram1947_right : Option (Grid 12) := box27686_24_gram1947_rightRows.map Grid.ofRows
private theorem box27686_24_gram1947_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1947_run32 0 0 3 7 (72459287386114) true = box27686_24_gram1947_right := by decide +kernel

private def box27686_24_gram1948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1947_left.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974086b961a587a38193987382732173914390439671a3414031a621762132709840974084a743a761a587a3a273217380739143904343717031a6213270))).map Grid.toRows)
private def box27686_24_gram1948_run0 : Option (Grid 12) := box27686_24_gram1948_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1948_run0_eq : (box27686_24_gram1947_left.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974086b961a587a38193987382732173914390439671a3414031a621762132709840974084a743a761a587a3a273217380739143904343717031a6213270)) = box27686_24_gram1948_run0 := by decide +kernel

private def box27686_24_gram1948_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1948_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6987396718621))).map Grid.toRows)
private def box27686_24_gram1948_run32 : Option (Grid 12) := box27686_24_gram1948_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1948_run32_eq : (box27686_24_gram1948_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6987396718621)) = box27686_24_gram1948_run32 := by decide +kernel

private theorem box27686_24_gram1948_run : box27686_24_gram1947_left.bind (run row27686Orientation.signs 38 0x86b996b898b69873967186217621974086b961a587a38193987382732173914390439671a3414031a621762132709840974084a743a761a587a3a273217380739143904343717031a6213270) = box27686_24_gram1948_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x86b996b898b69873967186217621974086b961a587a38193987382732173914390439671a3414031a621762132709840974084a743a761a587a3a273217380739143904343717031a6213270 box27686_24_gram1948_run0_eq (box27686_24_gram1948_run32_eq)

def box27686_24_gram1948 : Tree 12 := .close 38 0x86b996b898b69873967186217621974086b961a587a38193987382732173914390439671a3414031a621762132709840974084a743a761a587a3a273217380739143904343717031a6213270
private theorem box27686_24_gram1948_checked : box27686_24_gram1948.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1947_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1948_run (by decide +kernel)

private def box27686_24_gram1949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1947_right.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740213086b932a761a59675819398738273954391439043a35154314031a6217621327098409740213084a743a732a761a587a3a27380735371705175317031a621))).map Grid.toRows)
private def box27686_24_gram1949_run0 : Option (Grid 12) := box27686_24_gram1949_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1949_run0_eq : (box27686_24_gram1947_right.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740213086b932a761a59675819398738273954391439043a35154314031a6217621327098409740213084a743a732a761a587a3a27380735371705175317031a621)) = box27686_24_gram1949_run0 := by decide +kernel

private def box27686_24_gram1949_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1949_run0.bind (run row27686Orientation.signs 7 0x96b898b698739671862176219740))).map Grid.toRows)
private def box27686_24_gram1949_run32 : Option (Grid 12) := box27686_24_gram1949_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1949_run32_eq : (box27686_24_gram1949_run0.bind (run row27686Orientation.signs 7 0x96b898b698739671862176219740)) = box27686_24_gram1949_run32 := by decide +kernel

private theorem box27686_24_gram1949_run : box27686_24_gram1947_right.bind (run row27686Orientation.signs 39 0x96b898b698739671862176219740213086b932a761a59675819398738273954391439043a35154314031a6217621327098409740213084a743a732a761a587a3a27380735371705175317031a621) = box27686_24_gram1949_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x96b898b698739671862176219740213086b932a761a59675819398738273954391439043a35154314031a6217621327098409740213084a743a732a761a587a3a27380735371705175317031a621 box27686_24_gram1949_run0_eq (box27686_24_gram1949_run32_eq)

def box27686_24_gram1949 : Tree 12 := .close 39 0x96b898b698739671862176219740213086b932a761a59675819398738273954391439043a35154314031a6217621327098409740213084a743a732a761a587a3a27380735371705175317031a621
private theorem box27686_24_gram1949_checked : box27686_24_gram1949.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1947_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1949_run (by decide +kernel)

def box27686_24_gram1947 : Tree 12 := .split 36 0x61a52173a62132a061a5a273a62161a5a62161a52173a653635232a0a2735273637232a032a787a3a27376536372a351a0515031403132705371705143a732a7a67575a1a471a371 3 7 (72459287386114) box27686_24_gram1948 box27686_24_gram1949
private theorem box27686_24_gram1947_checked : box27686_24_gram1947.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1943_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1947_run box27686_24_gram1947_left_eq box27686_24_gram1947_right_eq box27686_24_gram1948_checked box27686_24_gram1949_checked

def box27686_24_gram1943 : Tree 12 := .split 3 0x507353717031 1 10 (151587809946824) box27686_24_gram1944 box27686_24_gram1947
private theorem box27686_24_gram1943_checked : box27686_24_gram1943.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1939_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1943_run box27686_24_gram1943_left_eq box27686_24_gram1943_right_eq box27686_24_gram1944_checked box27686_24_gram1947_checked

def box27686_24_gram1939 : Tree 12 := .split 1 0x9753 1 7 (-83406183512807) box27686_24_gram1940 box27686_24_gram1943
private theorem box27686_24_gram1939_checked : box27686_24_gram1939.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1938_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1939_run box27686_24_gram1939_left_eq box27686_24_gram1939_right_eq box27686_24_gram1940_checked box27686_24_gram1943_checked

private def box27686_24_gram1950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1938_right.bind (run row27686Orientation.signs 4 0x5073327170517531))).map Grid.toRows)
private def box27686_24_gram1950_run0 : Option (Grid 12) := box27686_24_gram1950_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1950_run0_eq : (box27686_24_gram1938_right.bind (run row27686Orientation.signs 4 0x5073327170517531)) = box27686_24_gram1950_run0 := by decide +kernel

private theorem box27686_24_gram1950_run : box27686_24_gram1938_right.bind (run row27686Orientation.signs 4 0x5073327170517531) = box27686_24_gram1950_run0 :=
  box27686_24_gram1950_run0_eq

private def box27686_24_gram1950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1950_run0 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram1950_left : Option (Grid 12) := box27686_24_gram1950_leftRows.map Grid.ofRows
private theorem box27686_24_gram1950_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1950_run0 0 0 1 7 (-83406183512807) false = box27686_24_gram1950_left := by decide +kernel

private def box27686_24_gram1950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1950_run0 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram1950_right : Option (Grid 12) := box27686_24_gram1950_rightRows.map Grid.ofRows
private theorem box27686_24_gram1950_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1950_run0 0 0 1 7 (-83406183512807) true = box27686_24_gram1950_right := by decide +kernel

private def box27686_24_gram1951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1950_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_24_gram1951_run0 : Option (Grid 12) := box27686_24_gram1951_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1951_run0_eq : (box27686_24_gram1950_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_24_gram1951_run0 := by decide +kernel

private theorem box27686_24_gram1951_run : box27686_24_gram1950_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_24_gram1951_run0 :=
  box27686_24_gram1951_run0_eq

def box27686_24_gram1951 : Tree 12 := .close 2 0xa7517531
private theorem box27686_24_gram1951_checked : box27686_24_gram1951.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1950_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1951_run (by decide +kernel)

private def box27686_24_gram1952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1950_right.bind (run row27686Orientation.signs 11 0x63727653637221305031327053717051807375a17031))).map Grid.toRows)
private def box27686_24_gram1952_run0 : Option (Grid 12) := box27686_24_gram1952_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1952_run0_eq : (box27686_24_gram1950_right.bind (run row27686Orientation.signs 11 0x63727653637221305031327053717051807375a17031)) = box27686_24_gram1952_run0 := by decide +kernel

private theorem box27686_24_gram1952_run : box27686_24_gram1950_right.bind (run row27686Orientation.signs 11 0x63727653637221305031327053717051807375a17031) = box27686_24_gram1952_run0 :=
  box27686_24_gram1952_run0_eq

private def box27686_24_gram1952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1952_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram1952_left : Option (Grid 12) := box27686_24_gram1952_leftRows.map Grid.ofRows
private theorem box27686_24_gram1952_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1952_run0 0 0 1 10 (151587809946824) false = box27686_24_gram1952_left := by decide +kernel

private def box27686_24_gram1952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1952_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram1952_right : Option (Grid 12) := box27686_24_gram1952_rightRows.map Grid.ofRows
private theorem box27686_24_gram1952_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1952_run0 0 0 1 10 (151587809946824) true = box27686_24_gram1952_right := by decide +kernel

private def box27686_24_gram1953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1952_left.bind (run row27686Orientation.signs 32 0x8162826186b996b898b661a596759843a67195718621762184a082a09740213086b99675617597548193a2738073984395439143904354314031762132a09840213084a743a761a587a38493a273a451a3514351a05154315031a6213270984043a761a5a375a273a653635254715371a45170515431403184a743a7a37587a3527375a1a471a351))).map Grid.toRows)
private def box27686_24_gram1953_run0 : Option (Grid 12) := box27686_24_gram1953_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1953_run0_eq : (box27686_24_gram1952_left.bind (run row27686Orientation.signs 32 0x8162826186b996b898b661a596759843a67195718621762184a082a09740213086b99675617597548193a2738073984395439143904354314031762132a09840213084a743a761a587a38493a273a451a3514351a05154315031a6213270984043a761a5a375a273a653635254715371a45170515431403184a743a7a37587a3527375a1a471a351)) = box27686_24_gram1953_run0 := by decide +kernel

private def box27686_24_gram1953_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1953_run0.bind (run row27686Orientation.signs 32 0x8162826186b996b898b661a596759843a67195718621762184a082a09740213086b99675617597548193a2738073984395439143904354314031762132a09840213084a743a761a5))).map Grid.toRows)
private def box27686_24_gram1953_run32 : Option (Grid 12) := box27686_24_gram1953_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1953_run32_eq : (box27686_24_gram1953_run0.bind (run row27686Orientation.signs 32 0x8162826186b996b898b661a596759843a67195718621762184a082a09740213086b99675617597548193a2738073984395439143904354314031762132a09840213084a743a761a5)) = box27686_24_gram1953_run32 := by decide +kernel

private def box27686_24_gram1953_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1953_run32.bind (run row27686Orientation.signs 4 0x8162826186b996b8))).map Grid.toRows)
private def box27686_24_gram1953_run64 : Option (Grid 12) := box27686_24_gram1953_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1953_run64_eq : (box27686_24_gram1953_run32.bind (run row27686Orientation.signs 4 0x8162826186b996b8)) = box27686_24_gram1953_run64 := by decide +kernel

private theorem box27686_24_gram1953_run : box27686_24_gram1952_left.bind (run row27686Orientation.signs 68 0x8162826186b996b898b661a596759843a67195718621762184a082a09740213086b99675617597548193a2738073984395439143904354314031762132a09840213084a743a761a587a38493a273a451a3514351a05154315031a6213270984043a761a5a375a273a653635254715371a45170515431403184a743a7a37587a3527375a1a471a351) = box27686_24_gram1953_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x8162826186b996b898b661a596759843a67195718621762184a082a09740213086b99675617597548193a2738073984395439143904354314031762132a09840213084a743a761a587a38493a273a451a3514351a05154315031a6213270984043a761a5a375a273a653635254715371a45170515431403184a743a7a37587a3527375a1a471a351 box27686_24_gram1953_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x8162826186b996b898b661a596759843a67195718621762184a082a09740213086b99675617597548193a2738073984395439143904354314031762132a09840213084a743a761a5 box27686_24_gram1953_run32_eq (box27686_24_gram1953_run64_eq))

def box27686_24_gram1953 : Tree 12 := .close 68 0x8162826186b996b898b661a596759843a67195718621762184a082a09740213086b99675617597548193a2738073984395439143904354314031762132a09840213084a743a761a587a38493a273a451a3514351a05154315031a6213270984043a761a5a375a273a653635254715371a45170515431403184a743a7a37587a3527375a1a471a351
private theorem box27686_24_gram1953_checked : box27686_24_gram1953.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1952_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1953_run (by decide +kernel)

private def box27686_24_gram1954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1952_right.bind (run row27686Orientation.signs 3 0xa751753171a5))).map Grid.toRows)
private def box27686_24_gram1954_run0 : Option (Grid 12) := box27686_24_gram1954_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1954_run0_eq : (box27686_24_gram1952_right.bind (run row27686Orientation.signs 3 0xa751753171a5)) = box27686_24_gram1954_run0 := by decide +kernel

private theorem box27686_24_gram1954_run : box27686_24_gram1952_right.bind (run row27686Orientation.signs 3 0xa751753171a5) = box27686_24_gram1954_run0 :=
  box27686_24_gram1954_run0_eq

def box27686_24_gram1954 : Tree 12 := .close 3 0xa751753171a5
private theorem box27686_24_gram1954_checked : box27686_24_gram1954.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1952_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1954_run (by decide +kernel)

def box27686_24_gram1952 : Tree 12 := .split 11 0x63727653637221305031327053717051807375a17031 1 10 (151587809946824) box27686_24_gram1953 box27686_24_gram1954
private theorem box27686_24_gram1952_checked : box27686_24_gram1952.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1950_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1952_run box27686_24_gram1952_left_eq box27686_24_gram1952_right_eq box27686_24_gram1953_checked box27686_24_gram1954_checked

def box27686_24_gram1950 : Tree 12 := .split 4 0x5073327170517531 1 7 (-83406183512807) box27686_24_gram1951 box27686_24_gram1952
private theorem box27686_24_gram1950_checked : box27686_24_gram1950.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1938_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1950_run box27686_24_gram1950_left_eq box27686_24_gram1950_right_eq box27686_24_gram1951_checked box27686_24_gram1952_checked

def box27686_24_gram1938 : Tree 12 := .split 1 0x75a1 3 7 (78370006716073) box27686_24_gram1939 box27686_24_gram1950
theorem box27686_24_gram1938_checked : box27686_24_gram1938.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1922_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1938_run box27686_24_gram1938_left_eq box27686_24_gram1938_right_eq box27686_24_gram1939_checked box27686_24_gram1950_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
