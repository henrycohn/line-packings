module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram3149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3133_right.bind (run row27686Orientation.signs 3 0x5073537175a1))).map Grid.toRows)
private def box27686_31_gram3149_run0 : Option (Grid 12) := box27686_31_gram3149_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3149_run0_eq : (box27686_31_gram3133_right.bind (run row27686Orientation.signs 3 0x5073537175a1)) = box27686_31_gram3149_run0 := by decide +kernel

private theorem box27686_31_gram3149_run : box27686_31_gram3133_right.bind (run row27686Orientation.signs 3 0x5073537175a1) = box27686_31_gram3149_run0 :=
  box27686_31_gram3149_run0_eq

private def box27686_31_gram3149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3149_run0 0 0 1 7 (-63048999460579) false).map Grid.toRows)
private def box27686_31_gram3149_left : Option (Grid 12) := box27686_31_gram3149_leftRows.map Grid.ofRows
private theorem box27686_31_gram3149_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3149_run0 0 0 1 7 (-63048999460579) false = box27686_31_gram3149_left := by decide +kernel

private def box27686_31_gram3149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3149_run0 0 0 1 7 (-63048999460579) true).map Grid.toRows)
private def box27686_31_gram3149_right : Option (Grid 12) := box27686_31_gram3149_rightRows.map Grid.ofRows
private theorem box27686_31_gram3149_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3149_run0 0 0 1 7 (-63048999460579) true = box27686_31_gram3149_right := by decide +kernel

private def box27686_31_gram3150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3149_left.bind (run row27686Orientation.signs 6 0xa051503175a1a47153713271))).map Grid.toRows)
private def box27686_31_gram3150_run0 : Option (Grid 12) := box27686_31_gram3150_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3150_run0_eq : (box27686_31_gram3149_left.bind (run row27686Orientation.signs 6 0xa051503175a1a47153713271)) = box27686_31_gram3150_run0 := by decide +kernel

private theorem box27686_31_gram3150_run : box27686_31_gram3149_left.bind (run row27686Orientation.signs 6 0xa051503175a1a47153713271) = box27686_31_gram3150_run0 :=
  box27686_31_gram3150_run0_eq

private def box27686_31_gram3150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3150_run0 0 0 3 7 (86676767153146) false).map Grid.toRows)
private def box27686_31_gram3150_left : Option (Grid 12) := box27686_31_gram3150_leftRows.map Grid.ofRows
private theorem box27686_31_gram3150_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3150_run0 0 0 3 7 (86676767153146) false = box27686_31_gram3150_left := by decide +kernel

private def box27686_31_gram3150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3150_run0 0 0 3 7 (86676767153146) true).map Grid.toRows)
private def box27686_31_gram3150_right : Option (Grid 12) := box27686_31_gram3150_rightRows.map Grid.ofRows
private theorem box27686_31_gram3150_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3150_run0 0 0 3 7 (86676767153146) true = box27686_31_gram3150_right := by decide +kernel

private def box27686_31_gram3151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3150_left.bind (run row27686Orientation.signs 10 0x6372765363725031403132702130537143717031))).map Grid.toRows)
private def box27686_31_gram3151_run0 : Option (Grid 12) := box27686_31_gram3151_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3151_run0_eq : (box27686_31_gram3150_left.bind (run row27686Orientation.signs 10 0x6372765363725031403132702130537143717031)) = box27686_31_gram3151_run0 := by decide +kernel

private theorem box27686_31_gram3151_run : box27686_31_gram3150_left.bind (run row27686Orientation.signs 10 0x6372765363725031403132702130537143717031) = box27686_31_gram3151_run0 :=
  box27686_31_gram3151_run0_eq

private def box27686_31_gram3151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3151_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram3151_left : Option (Grid 12) := box27686_31_gram3151_leftRows.map Grid.ofRows
private theorem box27686_31_gram3151_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3151_run0 0 0 1 10 (136869301531349) false = box27686_31_gram3151_left := by decide +kernel

private def box27686_31_gram3151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3151_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram3151_right : Option (Grid 12) := box27686_31_gram3151_rightRows.map Grid.ofRows
private theorem box27686_31_gram3151_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3151_run0 0 0 1 10 (136869301531349) true = box27686_31_gram3151_right := by decide +kernel

private def box27686_31_gram3152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3151_left.bind (run row27686Orientation.signs 32 0x98b6967598438621762184a021a086b996756175a27382738073984387a19571a05197415031762184a0327061a581938073a65376539143635282a15371705121a0984084a743a787a380a3a273527375a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram3152_run0 : Option (Grid 12) := box27686_31_gram3152_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3152_run0_eq : (box27686_31_gram3151_left.bind (run row27686Orientation.signs 32 0x98b6967598438621762184a021a086b996756175a27382738073984387a19571a05197415031762184a0327061a581938073a65376539143635282a15371705121a0984084a743a787a380a3a273527375a1a471a371a051)) = box27686_31_gram3152_run0 := by decide +kernel

private def box27686_31_gram3152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3152_run0.bind (run row27686Orientation.signs 12 0x98b6967598438621762184a021a086b996756175a2738273))).map Grid.toRows)
private def box27686_31_gram3152_run32 : Option (Grid 12) := box27686_31_gram3152_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3152_run32_eq : (box27686_31_gram3152_run0.bind (run row27686Orientation.signs 12 0x98b6967598438621762184a021a086b996756175a2738273)) = box27686_31_gram3152_run32 := by decide +kernel

private theorem box27686_31_gram3152_run : box27686_31_gram3151_left.bind (run row27686Orientation.signs 44 0x98b6967598438621762184a021a086b996756175a27382738073984387a19571a05197415031762184a0327061a581938073a65376539143635282a15371705121a0984084a743a787a380a3a273527375a1a471a371a051) = box27686_31_gram3152_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b6967598438621762184a021a086b996756175a27382738073984387a19571a05197415031762184a0327061a581938073a65376539143635282a15371705121a0984084a743a787a380a3a273527375a1a471a371a051 box27686_31_gram3152_run0_eq (box27686_31_gram3152_run32_eq)

def box27686_31_gram3152 : Tree 12 := .close 44 0x98b6967598438621762184a021a086b996756175a27382738073984387a19571a05197415031762184a0327061a581938073a65376539143635282a15371705121a0984084a743a787a380a3a273527375a1a471a371a051
private theorem box27686_31_gram3152_checked : box27686_31_gram3152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3151_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3152_run (by decide +kernel)

private def box27686_31_gram3153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3151_right.bind (run row27686Orientation.signs 32 0x862186b996b898b69675617598438621762184a021a086b996756175827398439571a05197415031762184a03270974061a5849381938073a653765391439043635253717051403121a0984084a743a787a3a2735273a073807375a182a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram3153_run0 : Option (Grid 12) := box27686_31_gram3153_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3153_run0_eq : (box27686_31_gram3151_right.bind (run row27686Orientation.signs 32 0x862186b996b898b69675617598438621762184a021a086b996756175827398439571a05197415031762184a03270974061a5849381938073a653765391439043635253717051403121a0984084a743a787a3a2735273a073807375a182a1a471a371a051)) = box27686_31_gram3153_run0 := by decide +kernel

private def box27686_31_gram3153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3153_run0.bind (run row27686Orientation.signs 18 0x862186b996b898b69675617598438621762184a021a086b996756175827398439571a051))).map Grid.toRows)
private def box27686_31_gram3153_run32 : Option (Grid 12) := box27686_31_gram3153_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3153_run32_eq : (box27686_31_gram3153_run0.bind (run row27686Orientation.signs 18 0x862186b996b898b69675617598438621762184a021a086b996756175827398439571a051)) = box27686_31_gram3153_run32 := by decide +kernel

private theorem box27686_31_gram3153_run : box27686_31_gram3151_right.bind (run row27686Orientation.signs 50 0x862186b996b898b69675617598438621762184a021a086b996756175827398439571a05197415031762184a03270974061a5849381938073a653765391439043635253717051403121a0984084a743a787a3a2735273a073807375a182a1a471a371a051) = box27686_31_gram3153_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x862186b996b898b69675617598438621762184a021a086b996756175827398439571a05197415031762184a03270974061a5849381938073a653765391439043635253717051403121a0984084a743a787a3a2735273a073807375a182a1a471a371a051 box27686_31_gram3153_run0_eq (box27686_31_gram3153_run32_eq)

def box27686_31_gram3153 : Tree 12 := .close 50 0x862186b996b898b69675617598438621762184a021a086b996756175827398439571a05197415031762184a03270974061a5849381938073a653765391439043635253717051403121a0984084a743a787a3a2735273a073807375a182a1a471a371a051
private theorem box27686_31_gram3153_checked : box27686_31_gram3153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3151_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3153_run (by decide +kernel)

def box27686_31_gram3151 : Tree 12 := .split 10 0x6372765363725031403132702130537143717031 1 10 (136869301531349) box27686_31_gram3152 box27686_31_gram3153
private theorem box27686_31_gram3151_checked : box27686_31_gram3151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3150_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3151_run box27686_31_gram3151_left_eq box27686_31_gram3151_right_eq box27686_31_gram3152_checked box27686_31_gram3153_checked

private def box27686_31_gram3154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3150_right.bind (run row27686Orientation.signs 32 0x86b961a5a6719671762161a5a671762161a5a671762161a5a62161a5a62161a5a62161a5a62161a58193a621984084a09143904361529740213043a7a2738273527380737653a45154314031327084a743a787a3a0736372a371537132717051973175317031))).map Grid.toRows)
private def box27686_31_gram3154_run0 : Option (Grid 12) := box27686_31_gram3154_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3154_run0_eq : (box27686_31_gram3150_right.bind (run row27686Orientation.signs 32 0x86b961a5a6719671762161a5a671762161a5a671762161a5a62161a5a62161a5a62161a5a62161a58193a621984084a09143904361529740213043a7a2738273527380737653a45154314031327084a743a787a3a0736372a371537132717051973175317031)) = box27686_31_gram3154_run0 := by decide +kernel

private def box27686_31_gram3154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3154_run0.bind (run row27686Orientation.signs 19 0x86b961a5a6719671762161a5a671762161a5a671762161a5a62161a5a62161a5a62161a5a621))).map Grid.toRows)
private def box27686_31_gram3154_run32 : Option (Grid 12) := box27686_31_gram3154_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3154_run32_eq : (box27686_31_gram3154_run0.bind (run row27686Orientation.signs 19 0x86b961a5a6719671762161a5a671762161a5a671762161a5a62161a5a62161a5a62161a5a621)) = box27686_31_gram3154_run32 := by decide +kernel

private theorem box27686_31_gram3154_run : box27686_31_gram3150_right.bind (run row27686Orientation.signs 51 0x86b961a5a6719671762161a5a671762161a5a671762161a5a62161a5a62161a5a62161a5a62161a58193a621984084a09143904361529740213043a7a2738273527380737653a45154314031327084a743a787a3a0736372a371537132717051973175317031) = box27686_31_gram3154_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x86b961a5a6719671762161a5a671762161a5a671762161a5a62161a5a62161a5a62161a5a62161a58193a621984084a09143904361529740213043a7a2738273527380737653a45154314031327084a743a787a3a0736372a371537132717051973175317031 box27686_31_gram3154_run0_eq (box27686_31_gram3154_run32_eq)

private def box27686_31_gram3154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3154_run32 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram3154_left : Option (Grid 12) := box27686_31_gram3154_leftRows.map Grid.ofRows
private theorem box27686_31_gram3154_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3154_run32 0 0 1 10 (136869301531349) false = box27686_31_gram3154_left := by decide +kernel

private def box27686_31_gram3154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3154_run32 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram3154_right : Option (Grid 12) := box27686_31_gram3154_rightRows.map Grid.ofRows
private theorem box27686_31_gram3154_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3154_run32 0 0 1 10 (136869301531349) true = box27686_31_gram3154_right := by decide +kernel

private def box27686_31_gram3155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3154_left.bind (run row27686Orientation.signs 32 0x862182a086b996b898b661a58193807398439143a671967182618621762184a082a0984086b984a743a761a587a380a3a273a073a6719671a471a3718261a0517621))).map Grid.toRows)
private def box27686_31_gram3155_run0 : Option (Grid 12) := box27686_31_gram3155_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3155_run0_eq : (box27686_31_gram3154_left.bind (run row27686Orientation.signs 32 0x862182a086b996b898b661a58193807398439143a671967182618621762184a082a0984086b984a743a761a587a380a3a273a073a6719671a471a3718261a0517621)) = box27686_31_gram3155_run0 := by decide +kernel

private def box27686_31_gram3155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3155_run0.bind (run row27686Orientation.signs 1 0x8621))).map Grid.toRows)
private def box27686_31_gram3155_run32 : Option (Grid 12) := box27686_31_gram3155_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3155_run32_eq : (box27686_31_gram3155_run0.bind (run row27686Orientation.signs 1 0x8621)) = box27686_31_gram3155_run32 := by decide +kernel

private theorem box27686_31_gram3155_run : box27686_31_gram3154_left.bind (run row27686Orientation.signs 33 0x862182a086b996b898b661a58193807398439143a671967182618621762184a082a0984086b984a743a761a587a380a3a273a073a6719671a471a3718261a0517621) = box27686_31_gram3155_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x862182a086b996b898b661a58193807398439143a671967182618621762184a082a0984086b984a743a761a587a380a3a273a073a6719671a471a3718261a0517621 box27686_31_gram3155_run0_eq (box27686_31_gram3155_run32_eq)

def box27686_31_gram3155 : Tree 12 := .close 33 0x862182a086b996b898b661a58193807398439143a671967182618621762184a082a0984086b984a743a761a587a380a3a273a073a6719671a471a3718261a0517621
private theorem box27686_31_gram3155_checked : box27686_31_gram3155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3154_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3155_run (by decide +kernel)

private def box27686_31_gram3156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3154_right.bind (run row27686Orientation.signs 30 0x96b898b6984396719741862184a082a0974086b961a58193807391439043a671967140317621984084a743a761a587a3a273a073a3718261a451a051))).map Grid.toRows)
private def box27686_31_gram3156_run0 : Option (Grid 12) := box27686_31_gram3156_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3156_run0_eq : (box27686_31_gram3154_right.bind (run row27686Orientation.signs 30 0x96b898b6984396719741862184a082a0974086b961a58193807391439043a671967140317621984084a743a761a587a3a273a073a3718261a451a051)) = box27686_31_gram3156_run0 := by decide +kernel

private theorem box27686_31_gram3156_run : box27686_31_gram3154_right.bind (run row27686Orientation.signs 30 0x96b898b6984396719741862184a082a0974086b961a58193807391439043a671967140317621984084a743a761a587a3a273a073a3718261a451a051) = box27686_31_gram3156_run0 :=
  box27686_31_gram3156_run0_eq

def box27686_31_gram3156 : Tree 12 := .close 30 0x96b898b6984396719741862184a082a0974086b961a58193807391439043a671967140317621984084a743a761a587a3a273a073a3718261a451a051
private theorem box27686_31_gram3156_checked : box27686_31_gram3156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3154_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3156_run (by decide +kernel)

def box27686_31_gram3154 : Tree 12 := .split 51 0x86b961a5a6719671762161a5a671762161a5a671762161a5a62161a5a62161a5a62161a5a62161a58193a621984084a09143904361529740213043a7a2738273527380737653a45154314031327084a743a787a3a0736372a371537132717051973175317031 1 10 (136869301531349) box27686_31_gram3155 box27686_31_gram3156
private theorem box27686_31_gram3154_checked : box27686_31_gram3154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3150_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3154_run box27686_31_gram3154_left_eq box27686_31_gram3154_right_eq box27686_31_gram3155_checked box27686_31_gram3156_checked

def box27686_31_gram3150 : Tree 12 := .split 6 0xa051503175a1a47153713271 3 7 (86676767153146) box27686_31_gram3151 box27686_31_gram3154
private theorem box27686_31_gram3150_checked : box27686_31_gram3150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3149_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3150_run box27686_31_gram3150_left_eq box27686_31_gram3150_right_eq box27686_31_gram3151_checked box27686_31_gram3154_checked

private def box27686_31_gram3157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3149_right.bind (run row27686Orientation.signs 3 0x75a1a4717031))).map Grid.toRows)
private def box27686_31_gram3157_run0 : Option (Grid 12) := box27686_31_gram3157_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3157_run0_eq : (box27686_31_gram3149_right.bind (run row27686Orientation.signs 3 0x75a1a4717031)) = box27686_31_gram3157_run0 := by decide +kernel

private theorem box27686_31_gram3157_run : box27686_31_gram3149_right.bind (run row27686Orientation.signs 3 0x75a1a4717031) = box27686_31_gram3157_run0 :=
  box27686_31_gram3157_run0_eq

private def box27686_31_gram3157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3157_run0 0 0 3 7 (86676767153146) false).map Grid.toRows)
private def box27686_31_gram3157_left : Option (Grid 12) := box27686_31_gram3157_leftRows.map Grid.ofRows
private theorem box27686_31_gram3157_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3157_run0 0 0 3 7 (86676767153146) false = box27686_31_gram3157_left := by decide +kernel

private def box27686_31_gram3157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3157_run0 0 0 3 7 (86676767153146) true).map Grid.toRows)
private def box27686_31_gram3157_right : Option (Grid 12) := box27686_31_gram3157_rightRows.map Grid.ofRows
private theorem box27686_31_gram3157_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3157_run0 0 0 3 7 (86676767153146) true = box27686_31_gram3157_right := by decide +kernel

private def box27686_31_gram3158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3157_left.bind (run row27686Orientation.signs 10 0x217363724031327043a732a787a3a37153717031))).map Grid.toRows)
private def box27686_31_gram3158_run0 : Option (Grid 12) := box27686_31_gram3158_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3158_run0_eq : (box27686_31_gram3157_left.bind (run row27686Orientation.signs 10 0x217363724031327043a732a787a3a37153717031)) = box27686_31_gram3158_run0 := by decide +kernel

private theorem box27686_31_gram3158_run : box27686_31_gram3157_left.bind (run row27686Orientation.signs 10 0x217363724031327043a732a787a3a37153717031) = box27686_31_gram3158_run0 :=
  box27686_31_gram3158_run0_eq

private def box27686_31_gram3158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3158_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram3158_left : Option (Grid 12) := box27686_31_gram3158_leftRows.map Grid.ofRows
private theorem box27686_31_gram3158_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3158_run0 0 0 1 10 (136869301531349) false = box27686_31_gram3158_left := by decide +kernel

private def box27686_31_gram3158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3158_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram3158_right : Option (Grid 12) := box27686_31_gram3158_rightRows.map Grid.ofRows
private theorem box27686_31_gram3158_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3158_run0 0 0 1 10 (136869301531349) true = box27686_31_gram3158_right := by decide +kernel

private def box27686_31_gram3159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3158_left.bind (run row27686Orientation.signs 32 0x8162826186b996b898b6617596718621762121a086b996756175984395718471a05195419731503176219840974061a5819382738073a653765391439043635253714031984084a743a787a3a2735273807375a154a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram3159_run0 : Option (Grid 12) := box27686_31_gram3159_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3159_run0_eq : (box27686_31_gram3158_left.bind (run row27686Orientation.signs 32 0x8162826186b996b898b6617596718621762121a086b996756175984395718471a05195419731503176219840974061a5819382738073a653765391439043635253714031984084a743a787a3a2735273807375a154a182a1a471a371)) = box27686_31_gram3159_run0 := by decide +kernel

private def box27686_31_gram3159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3159_run0.bind (run row27686Orientation.signs 14 0x8162826186b996b898b6617596718621762121a086b9967561759843))).map Grid.toRows)
private def box27686_31_gram3159_run32 : Option (Grid 12) := box27686_31_gram3159_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3159_run32_eq : (box27686_31_gram3159_run0.bind (run row27686Orientation.signs 14 0x8162826186b996b898b6617596718621762121a086b9967561759843)) = box27686_31_gram3159_run32 := by decide +kernel

private theorem box27686_31_gram3159_run : box27686_31_gram3158_left.bind (run row27686Orientation.signs 46 0x8162826186b996b898b6617596718621762121a086b996756175984395718471a05195419731503176219840974061a5819382738073a653765391439043635253714031984084a743a787a3a2735273807375a154a182a1a471a371) = box27686_31_gram3159_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x8162826186b996b898b6617596718621762121a086b996756175984395718471a05195419731503176219840974061a5819382738073a653765391439043635253714031984084a743a787a3a2735273807375a154a182a1a471a371 box27686_31_gram3159_run0_eq (box27686_31_gram3159_run32_eq)

def box27686_31_gram3159 : Tree 12 := .close 46 0x8162826186b996b898b6617596718621762121a086b996756175984395718471a05195419731503176219840974061a5819382738073a653765391439043635253714031984084a743a787a3a2735273807375a154a182a1a471a371
private theorem box27686_31_gram3159_checked : box27686_31_gram3159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3158_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3159_run (by decide +kernel)

private def box27686_31_gram3160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3158_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a58193a671967182618621762186b996b898b66175967186217621984084a76175819387a1973176219840974061a5819382738073a6537653914390436352537140319840213084a743a732a787a35273807387a175a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram3160_run0 : Option (Grid 12) := box27686_31_gram3160_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3160_run0_eq : (box27686_31_gram3158_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a58193a671967182618621762186b996b898b66175967186217621984084a76175819387a1973176219840974061a5819382738073a6537653914390436352537140319840213084a743a732a787a35273807387a175a182a1a471a371)) = box27686_31_gram3160_run0 := by decide +kernel

private def box27686_31_gram3160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3160_run0.bind (run row27686Orientation.signs 19 0x862186b996b898b661a58193a671967182618621762186b996b898b661759671862176219840))).map Grid.toRows)
private def box27686_31_gram3160_run32 : Option (Grid 12) := box27686_31_gram3160_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3160_run32_eq : (box27686_31_gram3160_run0.bind (run row27686Orientation.signs 19 0x862186b996b898b661a58193a671967182618621762186b996b898b661759671862176219840)) = box27686_31_gram3160_run32 := by decide +kernel

private theorem box27686_31_gram3160_run : box27686_31_gram3158_right.bind (run row27686Orientation.signs 51 0x862186b996b898b661a58193a671967182618621762186b996b898b66175967186217621984084a76175819387a1973176219840974061a5819382738073a6537653914390436352537140319840213084a743a732a787a35273807387a175a182a1a471a371) = box27686_31_gram3160_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x862186b996b898b661a58193a671967182618621762186b996b898b66175967186217621984084a76175819387a1973176219840974061a5819382738073a6537653914390436352537140319840213084a743a732a787a35273807387a175a182a1a471a371 box27686_31_gram3160_run0_eq (box27686_31_gram3160_run32_eq)

def box27686_31_gram3160 : Tree 12 := .close 51 0x862186b996b898b661a58193a671967182618621762186b996b898b66175967186217621984084a76175819387a1973176219840974061a5819382738073a6537653914390436352537140319840213084a743a732a787a35273807387a175a182a1a471a371
private theorem box27686_31_gram3160_checked : box27686_31_gram3160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3158_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3160_run (by decide +kernel)

def box27686_31_gram3158 : Tree 12 := .split 10 0x217363724031327043a732a787a3a37153717031 1 10 (136869301531349) box27686_31_gram3159 box27686_31_gram3160
private theorem box27686_31_gram3158_checked : box27686_31_gram3158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3157_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3158_run box27686_31_gram3158_left_eq box27686_31_gram3158_right_eq box27686_31_gram3159_checked box27686_31_gram3160_checked

private def box27686_31_gram3161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3157_right.bind (run row27686Orientation.signs 17 0x6352213052739143637250314031327043a732a776536372a3715371973170313270))).map Grid.toRows)
private def box27686_31_gram3161_run0 : Option (Grid 12) := box27686_31_gram3161_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3161_run0_eq : (box27686_31_gram3157_right.bind (run row27686Orientation.signs 17 0x6352213052739143637250314031327043a732a776536372a3715371973170313270)) = box27686_31_gram3161_run0 := by decide +kernel

private theorem box27686_31_gram3161_run : box27686_31_gram3157_right.bind (run row27686Orientation.signs 17 0x6352213052739143637250314031327043a732a776536372a3715371973170313270) = box27686_31_gram3161_run0 :=
  box27686_31_gram3161_run0_eq

private def box27686_31_gram3161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3161_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram3161_left : Option (Grid 12) := box27686_31_gram3161_leftRows.map Grid.ofRows
private theorem box27686_31_gram3161_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3161_run0 0 0 1 10 (136869301531349) false = box27686_31_gram3161_left := by decide +kernel

private def box27686_31_gram3161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3161_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram3161_right : Option (Grid 12) := box27686_31_gram3161_rightRows.map Grid.ofRows
private theorem box27686_31_gram3161_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3161_run0 0 0 1 10 (136869301531349) true = box27686_31_gram3161_right := by decide +kernel

private def box27686_31_gram3162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3161_left.bind (run row27686Orientation.signs 32 0x86b996b898b6984396718621762184a086b99675617576219840974061a58193827380739753765395439143904395714031a621984084a743a761a587a380a3a273a65375a154a182a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram3162_run0 : Option (Grid 12) := box27686_31_gram3162_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3162_run0_eq : (box27686_31_gram3161_left.bind (run row27686Orientation.signs 32 0x86b996b898b6984396718621762184a086b99675617576219840974061a58193827380739753765395439143904395714031a621984084a743a761a587a380a3a273a65375a154a182a1a471a371a051)) = box27686_31_gram3162_run0 := by decide +kernel

private def box27686_31_gram3162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3162_run0.bind (run row27686Orientation.signs 8 0x86b996b898b6984396718621762184a0))).map Grid.toRows)
private def box27686_31_gram3162_run32 : Option (Grid 12) := box27686_31_gram3162_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3162_run32_eq : (box27686_31_gram3162_run0.bind (run row27686Orientation.signs 8 0x86b996b898b6984396718621762184a0)) = box27686_31_gram3162_run32 := by decide +kernel

private theorem box27686_31_gram3162_run : box27686_31_gram3161_left.bind (run row27686Orientation.signs 40 0x86b996b898b6984396718621762184a086b99675617576219840974061a58193827380739753765395439143904395714031a621984084a743a761a587a380a3a273a65375a154a182a1a471a371a051) = box27686_31_gram3162_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b898b6984396718621762184a086b99675617576219840974061a58193827380739753765395439143904395714031a621984084a743a761a587a380a3a273a65375a154a182a1a471a371a051 box27686_31_gram3162_run0_eq (box27686_31_gram3162_run32_eq)

def box27686_31_gram3162 : Tree 12 := .close 40 0x86b996b898b6984396718621762184a086b99675617576219840974061a58193827380739753765395439143904395714031a621984084a743a761a587a380a3a273a65375a154a182a1a471a371a051
private theorem box27686_31_gram3162_checked : box27686_31_gram3162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3161_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3162_run (by decide +kernel)

private def box27686_31_gram3163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3161_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996b898b661a58193a671967186217621984086b99675617581939571762184a09840974061a582738073975395439143957153714031a621213084a743a732a761a587a3a273a65375a154a182a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram3163_run0 : Option (Grid 12) := box27686_31_gram3163_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3163_run0_eq : (box27686_31_gram3161_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996b898b661a58193a671967186217621984086b99675617581939571762184a09840974061a582738073975395439143957153714031a621213084a743a732a761a587a3a273a65375a154a182a1a471a371a051)) = box27686_31_gram3163_run0 := by decide +kernel

private def box27686_31_gram3163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3163_run0.bind (run row27686Orientation.signs 16 0x96b898b696718621762186b996b898b661a58193a671967186217621984086b9))).map Grid.toRows)
private def box27686_31_gram3163_run32 : Option (Grid 12) := box27686_31_gram3163_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3163_run32_eq : (box27686_31_gram3163_run0.bind (run row27686Orientation.signs 16 0x96b898b696718621762186b996b898b661a58193a671967186217621984086b9)) = box27686_31_gram3163_run32 := by decide +kernel

private theorem box27686_31_gram3163_run : box27686_31_gram3161_right.bind (run row27686Orientation.signs 48 0x96b898b696718621762186b996b898b661a58193a671967186217621984086b99675617581939571762184a09840974061a582738073975395439143957153714031a621213084a743a732a761a587a3a273a65375a154a182a1a471a371a051) = box27686_31_gram3163_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x96b898b696718621762186b996b898b661a58193a671967186217621984086b99675617581939571762184a09840974061a582738073975395439143957153714031a621213084a743a732a761a587a3a273a65375a154a182a1a471a371a051 box27686_31_gram3163_run0_eq (box27686_31_gram3163_run32_eq)

def box27686_31_gram3163 : Tree 12 := .close 48 0x96b898b696718621762186b996b898b661a58193a671967186217621984086b99675617581939571762184a09840974061a582738073975395439143957153714031a621213084a743a732a761a587a3a273a65375a154a182a1a471a371a051
private theorem box27686_31_gram3163_checked : box27686_31_gram3163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3161_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3163_run (by decide +kernel)

def box27686_31_gram3161 : Tree 12 := .split 17 0x6352213052739143637250314031327043a732a776536372a3715371973170313270 1 10 (136869301531349) box27686_31_gram3162 box27686_31_gram3163
private theorem box27686_31_gram3161_checked : box27686_31_gram3161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3157_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3161_run box27686_31_gram3161_left_eq box27686_31_gram3161_right_eq box27686_31_gram3162_checked box27686_31_gram3163_checked

def box27686_31_gram3157 : Tree 12 := .split 3 0x75a1a4717031 3 7 (86676767153146) box27686_31_gram3158 box27686_31_gram3161
private theorem box27686_31_gram3157_checked : box27686_31_gram3157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3149_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3157_run box27686_31_gram3157_left_eq box27686_31_gram3157_right_eq box27686_31_gram3158_checked box27686_31_gram3161_checked

def box27686_31_gram3149 : Tree 12 := .split 3 0x5073537175a1 1 7 (-63048999460579) box27686_31_gram3150 box27686_31_gram3157
theorem box27686_31_gram3149_checked : box27686_31_gram3149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3133_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3149_run box27686_31_gram3149_left_eq box27686_31_gram3149_right_eq box27686_31_gram3150_checked box27686_31_gram3157_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
