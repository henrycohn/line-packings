module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram896_right.bind (run row27686Orientation.signs 5 0x923061a587a175a1a471))).map Grid.toRows)
private def box27686_8_gram908_run0 : Option (Grid 12) := box27686_8_gram908_run0Rows.map Grid.ofRows
private theorem box27686_8_gram908_run0_eq : (box27686_8_gram896_right.bind (run row27686Orientation.signs 5 0x923061a587a175a1a471)) = box27686_8_gram908_run0 := by decide +kernel

private theorem box27686_8_gram908_run : box27686_8_gram896_right.bind (run row27686Orientation.signs 5 0x923061a587a175a1a471) = box27686_8_gram908_run0 :=
  box27686_8_gram908_run0_eq

private def box27686_8_gram908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram908_run0 0 0 3 7 (72908962913483) false).map Grid.toRows)
private def box27686_8_gram908_left : Option (Grid 12) := box27686_8_gram908_leftRows.map Grid.ofRows
private theorem box27686_8_gram908_left_eq : splitChild? row27686Orientation.signs box27686_8_gram908_run0 0 0 3 7 (72908962913483) false = box27686_8_gram908_left := by decide +kernel

private def box27686_8_gram908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram908_run0 0 0 3 7 (72908962913483) true).map Grid.toRows)
private def box27686_8_gram908_right : Option (Grid 12) := box27686_8_gram908_rightRows.map Grid.ofRows
private theorem box27686_8_gram908_right_eq : splitChild? row27686Orientation.signs box27686_8_gram908_run0 0 0 3 7 (72908962913483) true = box27686_8_gram908_right := by decide +kernel

private def box27686_8_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram908_left.bind (run row27686Orientation.signs 4 0x327043a7a3717031))).map Grid.toRows)
private def box27686_8_gram909_run0 : Option (Grid 12) := box27686_8_gram909_run0Rows.map Grid.ofRows
private theorem box27686_8_gram909_run0_eq : (box27686_8_gram908_left.bind (run row27686Orientation.signs 4 0x327043a7a3717031)) = box27686_8_gram909_run0 := by decide +kernel

private theorem box27686_8_gram909_run : box27686_8_gram908_left.bind (run row27686Orientation.signs 4 0x327043a7a3717031) = box27686_8_gram909_run0 :=
  box27686_8_gram909_run0_eq

private def box27686_8_gram909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram909_run0 0 0 1 7 (-53069703326374) false).map Grid.toRows)
private def box27686_8_gram909_left : Option (Grid 12) := box27686_8_gram909_leftRows.map Grid.ofRows
private theorem box27686_8_gram909_left_eq : splitChild? row27686Orientation.signs box27686_8_gram909_run0 0 0 1 7 (-53069703326374) false = box27686_8_gram909_left := by decide +kernel

private def box27686_8_gram909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram909_run0 0 0 1 7 (-53069703326374) true).map Grid.toRows)
private def box27686_8_gram909_right : Option (Grid 12) := box27686_8_gram909_rightRows.map Grid.ofRows
private theorem box27686_8_gram909_right_eq : splitChild? row27686Orientation.signs box27686_8_gram909_run0 0 0 1 7 (-53069703326374) true = box27686_8_gram909_right := by decide +kernel

private def box27686_8_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram909_left.bind (run row27686Orientation.signs 14 0x6372974150312173765391436372537132705073a07275a143717031))).map Grid.toRows)
private def box27686_8_gram910_run0 : Option (Grid 12) := box27686_8_gram910_run0Rows.map Grid.ofRows
private theorem box27686_8_gram910_run0_eq : (box27686_8_gram909_left.bind (run row27686Orientation.signs 14 0x6372974150312173765391436372537132705073a07275a143717031)) = box27686_8_gram910_run0 := by decide +kernel

private theorem box27686_8_gram910_run : box27686_8_gram909_left.bind (run row27686Orientation.signs 14 0x6372974150312173765391436372537132705073a07275a143717031) = box27686_8_gram910_run0 :=
  box27686_8_gram910_run0_eq

private def box27686_8_gram910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram910_run0 0 0 1 10 (146842405722272) false).map Grid.toRows)
private def box27686_8_gram910_left : Option (Grid 12) := box27686_8_gram910_leftRows.map Grid.ofRows
private theorem box27686_8_gram910_left_eq : splitChild? row27686Orientation.signs box27686_8_gram910_run0 0 0 1 10 (146842405722272) false = box27686_8_gram910_left := by decide +kernel

private def box27686_8_gram910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram910_run0 0 0 1 10 (146842405722272) true).map Grid.toRows)
private def box27686_8_gram910_right : Option (Grid 12) := box27686_8_gram910_rightRows.map Grid.ofRows
private theorem box27686_8_gram910_right_eq : splitChild? row27686Orientation.signs box27686_8_gram910_run0 0 0 1 10 (146842405722272) true = box27686_8_gram910_right := by decide +kernel

private def box27686_8_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram910_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762161a58193a62198409740914061a5849382738073a653765391436352847153714031984084a743a787a3a2735273807387a175a1a471a371))).map Grid.toRows)
private def box27686_8_gram911_run0 : Option (Grid 12) := box27686_8_gram911_run0Rows.map Grid.ofRows
private theorem box27686_8_gram911_run0_eq : (box27686_8_gram910_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762161a58193a62198409740914061a5849382738073a653765391436352847153714031984084a743a787a3a2735273807387a175a1a471a371)) = box27686_8_gram911_run0 := by decide +kernel

private def box27686_8_gram911_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram911_run0.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6))).map Grid.toRows)
private def box27686_8_gram911_run32 : Option (Grid 12) := box27686_8_gram911_run32Rows.map Grid.ofRows
private theorem box27686_8_gram911_run32_eq : (box27686_8_gram911_run0.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6)) = box27686_8_gram911_run32 := by decide +kernel

private theorem box27686_8_gram911_run : box27686_8_gram910_left.bind (run row27686Orientation.signs 36 0x63b996b8b39898b6637596718621762161a58193a62198409740914061a5849382738073a653765391436352847153714031984084a743a787a3a2735273807387a175a1a471a371) = box27686_8_gram911_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x63b996b8b39898b6637596718621762161a58193a62198409740914061a5849382738073a653765391436352847153714031984084a743a787a3a2735273807387a175a1a471a371 box27686_8_gram911_run0_eq (box27686_8_gram911_run32_eq)

def box27686_8_gram911 : Tree 12 := .close 36 0x63b996b8b39898b6637596718621762161a58193a62198409740914061a5849382738073a653765391436352847153714031984084a743a787a3a2735273807387a175a1a471a371
private theorem box27686_8_gram911_checked : box27686_8_gram911.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram910_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram911_run (by decide +kernel)

private def box27686_8_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram910_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762198a0a940974086b921a79675617590a380a3a27382732173914370a2a37282a196719571a05150314031762132a0a94098409740914084a743a721a761a5a27321738073a65376539143a37263525371403132a043a787a3a273527387a175a1a471a371a051))).map Grid.toRows)
private def box27686_8_gram912_run0 : Option (Grid 12) := box27686_8_gram912_run0Rows.map Grid.ofRows
private theorem box27686_8_gram912_run0_eq : (box27686_8_gram910_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762198a0a940974086b921a79675617590a380a3a27382732173914370a2a37282a196719571a05150314031762132a0a94098409740914084a743a721a761a5a27321738073a65376539143a37263525371403132a043a787a3a273527387a175a1a471a371a051)) = box27686_8_gram912_run0 := by decide +kernel

private def box27686_8_gram912_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram912_run0.bind (run row27686Orientation.signs 27 0x63b996b8b39898b6637596718621762198a0a940974086b921a79675617590a380a3a27382732173914370a2a37282a196719571a051))).map Grid.toRows)
private def box27686_8_gram912_run32 : Option (Grid 12) := box27686_8_gram912_run32Rows.map Grid.ofRows
private theorem box27686_8_gram912_run32_eq : (box27686_8_gram912_run0.bind (run row27686Orientation.signs 27 0x63b996b8b39898b6637596718621762198a0a940974086b921a79675617590a380a3a27382732173914370a2a37282a196719571a051)) = box27686_8_gram912_run32 := by decide +kernel

private theorem box27686_8_gram912_run : box27686_8_gram910_right.bind (run row27686Orientation.signs 59 0x63b996b8b39898b6637596718621762198a0a940974086b921a79675617590a380a3a27382732173914370a2a37282a196719571a05150314031762132a0a94098409740914084a743a721a761a5a27321738073a65376539143a37263525371403132a043a787a3a273527387a175a1a471a371a051) = box27686_8_gram912_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x63b996b8b39898b6637596718621762198a0a940974086b921a79675617590a380a3a27382732173914370a2a37282a196719571a05150314031762132a0a94098409740914084a743a721a761a5a27321738073a65376539143a37263525371403132a043a787a3a273527387a175a1a471a371a051 box27686_8_gram912_run0_eq (box27686_8_gram912_run32_eq)

def box27686_8_gram912 : Tree 12 := .close 59 0x63b996b8b39898b6637596718621762198a0a940974086b921a79675617590a380a3a27382732173914370a2a37282a196719571a05150314031762132a0a94098409740914084a743a721a761a5a27321738073a65376539143a37263525371403132a043a787a3a273527387a175a1a471a371a051
private theorem box27686_8_gram912_checked : box27686_8_gram912.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram910_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram912_run (by decide +kernel)

def box27686_8_gram910 : Tree 12 := .split 14 0x6372974150312173765391436372537132705073a07275a143717031 1 10 (146842405722272) box27686_8_gram911 box27686_8_gram912
private theorem box27686_8_gram910_checked : box27686_8_gram910.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram909_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram910_run box27686_8_gram910_left_eq box27686_8_gram910_right_eq box27686_8_gram911_checked box27686_8_gram912_checked

private def box27686_8_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram909_right.bind (run row27686Orientation.signs 32 0x21868675617587a385a375a382a38573a2738173a382a37287327632826186b963b996b8b39898b6967186717621632198a0617587a3a27382732173a0738073a372762132a0a94021a761a587a3a2732173a073a6537653a372635270519741503132a09140a2735273a073a37263725371705197315031403132a0a273a07350739143a07275a1a471a371537143717031))).map Grid.toRows)
private def box27686_8_gram913_run0 : Option (Grid 12) := box27686_8_gram913_run0Rows.map Grid.ofRows
private theorem box27686_8_gram913_run0_eq : (box27686_8_gram909_right.bind (run row27686Orientation.signs 32 0x21868675617587a385a375a382a38573a2738173a382a37287327632826186b963b996b8b39898b6967186717621632198a0617587a3a27382732173a0738073a372762132a0a94021a761a587a3a2732173a073a6537653a372635270519741503132a09140a2735273a073a37263725371705197315031403132a0a273a07350739143a07275a1a471a371537143717031)) = box27686_8_gram913_run0 := by decide +kernel

private def box27686_8_gram913_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram913_run0.bind (run row27686Orientation.signs 32 0x21868675617587a385a375a382a38573a2738173a382a37287327632826186b963b996b8b39898b6967186717621632198a0617587a3a27382732173a0738073a372762132a0a94021a761a587a3a2732173))).map Grid.toRows)
private def box27686_8_gram913_run32 : Option (Grid 12) := box27686_8_gram913_run32Rows.map Grid.ofRows
private theorem box27686_8_gram913_run32_eq : (box27686_8_gram913_run0.bind (run row27686Orientation.signs 32 0x21868675617587a385a375a382a38573a2738173a382a37287327632826186b963b996b8b39898b6967186717621632198a0617587a3a27382732173a0738073a372762132a0a94021a761a587a3a2732173)) = box27686_8_gram913_run32 := by decide +kernel

private def box27686_8_gram913_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram913_run32.bind (run row27686Orientation.signs 9 0x21868675617587a385a375a382a38573a273))).map Grid.toRows)
private def box27686_8_gram913_run64 : Option (Grid 12) := box27686_8_gram913_run64Rows.map Grid.ofRows
private theorem box27686_8_gram913_run64_eq : (box27686_8_gram913_run32.bind (run row27686Orientation.signs 9 0x21868675617587a385a375a382a38573a273)) = box27686_8_gram913_run64 := by decide +kernel

private theorem box27686_8_gram913_run : box27686_8_gram909_right.bind (run row27686Orientation.signs 73 0x21868675617587a385a375a382a38573a2738173a382a37287327632826186b963b996b8b39898b6967186717621632198a0617587a3a27382732173a0738073a372762132a0a94021a761a587a3a2732173a073a6537653a372635270519741503132a09140a2735273a073a37263725371705197315031403132a0a273a07350739143a07275a1a471a371537143717031) = box27686_8_gram913_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x21868675617587a385a375a382a38573a2738173a382a37287327632826186b963b996b8b39898b6967186717621632198a0617587a3a27382732173a0738073a372762132a0a94021a761a587a3a2732173a073a6537653a372635270519741503132a09140a2735273a073a37263725371705197315031403132a0a273a07350739143a07275a1a471a371537143717031 box27686_8_gram913_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x21868675617587a385a375a382a38573a2738173a382a37287327632826186b963b996b8b39898b6967186717621632198a0617587a3a27382732173a0738073a372762132a0a94021a761a587a3a2732173 box27686_8_gram913_run32_eq (box27686_8_gram913_run64_eq))

def box27686_8_gram913 : Tree 12 := .close 73 0x21868675617587a385a375a382a38573a2738173a382a37287327632826186b963b996b8b39898b6967186717621632198a0617587a3a27382732173a0738073a372762132a0a94021a761a587a3a2732173a073a6537653a372635270519741503132a09140a2735273a073a37263725371705197315031403132a0a273a07350739143a07275a1a471a371537143717031
private theorem box27686_8_gram913_checked : box27686_8_gram913.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram909_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram913_run (by decide +kernel)

def box27686_8_gram909 : Tree 12 := .split 4 0x327043a7a3717031 1 7 (-53069703326374) box27686_8_gram910 box27686_8_gram913
private theorem box27686_8_gram909_checked : box27686_8_gram909.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram908_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram909_run box27686_8_gram909_left_eq box27686_8_gram909_right_eq box27686_8_gram910_checked box27686_8_gram913_checked

private def box27686_8_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram908_right.bind (run row27686Orientation.signs 4 0x327043a7a3717031))).map Grid.toRows)
private def box27686_8_gram914_run0 : Option (Grid 12) := box27686_8_gram914_run0Rows.map Grid.ofRows
private theorem box27686_8_gram914_run0_eq : (box27686_8_gram908_right.bind (run row27686Orientation.signs 4 0x327043a7a3717031)) = box27686_8_gram914_run0 := by decide +kernel

private theorem box27686_8_gram914_run : box27686_8_gram908_right.bind (run row27686Orientation.signs 4 0x327043a7a3717031) = box27686_8_gram914_run0 :=
  box27686_8_gram914_run0_eq

private def box27686_8_gram914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram914_run0 0 0 1 7 (-53069703326374) false).map Grid.toRows)
private def box27686_8_gram914_left : Option (Grid 12) := box27686_8_gram914_leftRows.map Grid.ofRows
private theorem box27686_8_gram914_left_eq : splitChild? row27686Orientation.signs box27686_8_gram914_run0 0 0 1 7 (-53069703326374) false = box27686_8_gram914_left := by decide +kernel

private def box27686_8_gram914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram914_run0 0 0 1 7 (-53069703326374) true).map Grid.toRows)
private def box27686_8_gram914_right : Option (Grid 12) := box27686_8_gram914_rightRows.map Grid.ofRows
private theorem box27686_8_gram914_right_eq : splitChild? row27686Orientation.signs box27686_8_gram914_run0 0 0 1 7 (-53069703326374) true = box27686_8_gram914_right := by decide +kernel

private def box27686_8_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram914_left.bind (run row27686Orientation.signs 17 0x849398405031537197314031327084a732a780735073a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_8_gram915_run0 : Option (Grid 12) := box27686_8_gram915_run0Rows.map Grid.ofRows
private theorem box27686_8_gram915_run0_eq : (box27686_8_gram914_left.bind (run row27686Orientation.signs 17 0x849398405031537197314031327084a732a780735073a07275a1a471a37143717031)) = box27686_8_gram915_run0 := by decide +kernel

private theorem box27686_8_gram915_run : box27686_8_gram914_left.bind (run row27686Orientation.signs 17 0x849398405031537197314031327084a732a780735073a07275a1a471a37143717031) = box27686_8_gram915_run0 :=
  box27686_8_gram915_run0_eq

private def box27686_8_gram915_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram915_run0 0 0 1 10 (146842405722272) false).map Grid.toRows)
private def box27686_8_gram915_left : Option (Grid 12) := box27686_8_gram915_leftRows.map Grid.ofRows
private theorem box27686_8_gram915_left_eq : splitChild? row27686Orientation.signs box27686_8_gram915_run0 0 0 1 10 (146842405722272) false = box27686_8_gram915_left := by decide +kernel

private def box27686_8_gram915_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram915_run0 0 0 1 10 (146842405722272) true).map Grid.toRows)
private def box27686_8_gram915_right : Option (Grid 12) := box27686_8_gram915_rightRows.map Grid.ofRows
private theorem box27686_8_gram915_right_eq : splitChild? row27686Orientation.signs box27686_8_gram915_run0 0 0 1 10 (146842405722272) true = box27686_8_gram915_right := by decide +kernel

private def box27686_8_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram915_left.bind (run row27686Orientation.signs 32 0x964364926472637276919671762063b960a996b8b39861a5a6218621984082a761a58073a65363528471874184a0978382738073637287a1217481937692967292a042a021a0984097838073769287a1a0515031974092a384938193a983527398439143904384715371403184a092a0a940984084a743a742a7a67587a380a3a27387a175a1a471a371a051))).map Grid.toRows)
private def box27686_8_gram916_run0 : Option (Grid 12) := box27686_8_gram916_run0Rows.map Grid.ofRows
private theorem box27686_8_gram916_run0_eq : (box27686_8_gram915_left.bind (run row27686Orientation.signs 32 0x964364926472637276919671762063b960a996b8b39861a5a6218621984082a761a58073a65363528471874184a0978382738073637287a1217481937692967292a042a021a0984097838073769287a1a0515031974092a384938193a983527398439143904384715371403184a092a0a940984084a743a742a7a67587a380a3a27387a175a1a471a371a051)) = box27686_8_gram916_run0 := by decide +kernel

private def box27686_8_gram916_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram916_run0.bind (run row27686Orientation.signs 32 0x964364926472637276919671762063b960a996b8b39861a5a6218621984082a761a58073a65363528471874184a0978382738073637287a1217481937692967292a042a021a0984097838073))).map Grid.toRows)
private def box27686_8_gram916_run32 : Option (Grid 12) := box27686_8_gram916_run32Rows.map Grid.ofRows
private theorem box27686_8_gram916_run32_eq : (box27686_8_gram916_run0.bind (run row27686Orientation.signs 32 0x964364926472637276919671762063b960a996b8b39861a5a6218621984082a761a58073a65363528471874184a0978382738073637287a1217481937692967292a042a021a0984097838073)) = box27686_8_gram916_run32 := by decide +kernel

private def box27686_8_gram916_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram916_run32.bind (run row27686Orientation.signs 6 0x964364926472637276919671))).map Grid.toRows)
private def box27686_8_gram916_run64 : Option (Grid 12) := box27686_8_gram916_run64Rows.map Grid.ofRows
private theorem box27686_8_gram916_run64_eq : (box27686_8_gram916_run32.bind (run row27686Orientation.signs 6 0x964364926472637276919671)) = box27686_8_gram916_run64 := by decide +kernel

private theorem box27686_8_gram916_run : box27686_8_gram915_left.bind (run row27686Orientation.signs 70 0x964364926472637276919671762063b960a996b8b39861a5a6218621984082a761a58073a65363528471874184a0978382738073637287a1217481937692967292a042a021a0984097838073769287a1a0515031974092a384938193a983527398439143904384715371403184a092a0a940984084a743a742a7a67587a380a3a27387a175a1a471a371a051) = box27686_8_gram916_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x964364926472637276919671762063b960a996b8b39861a5a6218621984082a761a58073a65363528471874184a0978382738073637287a1217481937692967292a042a021a0984097838073769287a1a0515031974092a384938193a983527398439143904384715371403184a092a0a940984084a743a742a7a67587a380a3a27387a175a1a471a371a051 box27686_8_gram916_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x964364926472637276919671762063b960a996b8b39861a5a6218621984082a761a58073a65363528471874184a0978382738073637287a1217481937692967292a042a021a0984097838073 box27686_8_gram916_run32_eq (box27686_8_gram916_run64_eq))

def box27686_8_gram916 : Tree 12 := .close 70 0x964364926472637276919671762063b960a996b8b39861a5a6218621984082a761a58073a65363528471874184a0978382738073637287a1217481937692967292a042a021a0984097838073769287a1a0515031974092a384938193a983527398439143904384715371403184a092a0a940984084a743a742a7a67587a380a3a27387a175a1a471a371a051
private theorem box27686_8_gram916_checked : box27686_8_gram916.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram915_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram916_run (by decide +kernel)

private def box27686_8_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram915_right.bind (run row27686Orientation.signs 32 0x90a898b69675867597a387a380a3a98385739543a372867195718571a05150317621a321a940984097402130321084a743a721a761a587a390a380a3a2739143a372547153714031a62132a0a940213043a732a721a761a5a27387a175a1a471a371a051))).map Grid.toRows)
private def box27686_8_gram917_run0 : Option (Grid 12) := box27686_8_gram917_run0Rows.map Grid.ofRows
private theorem box27686_8_gram917_run0_eq : (box27686_8_gram915_right.bind (run row27686Orientation.signs 32 0x90a898b69675867597a387a380a3a98385739543a372867195718571a05150317621a321a940984097402130321084a743a721a761a587a390a380a3a2739143a372547153714031a62132a0a940213043a732a721a761a5a27387a175a1a471a371a051)) = box27686_8_gram917_run0 := by decide +kernel

private def box27686_8_gram917_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram917_run0.bind (run row27686Orientation.signs 18 0x90a898b69675867597a387a380a3a98385739543a372867195718571a05150317621a321))).map Grid.toRows)
private def box27686_8_gram917_run32 : Option (Grid 12) := box27686_8_gram917_run32Rows.map Grid.ofRows
private theorem box27686_8_gram917_run32_eq : (box27686_8_gram917_run0.bind (run row27686Orientation.signs 18 0x90a898b69675867597a387a380a3a98385739543a372867195718571a05150317621a321)) = box27686_8_gram917_run32 := by decide +kernel

private theorem box27686_8_gram917_run : box27686_8_gram915_right.bind (run row27686Orientation.signs 50 0x90a898b69675867597a387a380a3a98385739543a372867195718571a05150317621a321a940984097402130321084a743a721a761a587a390a380a3a2739143a372547153714031a62132a0a940213043a732a721a761a5a27387a175a1a471a371a051) = box27686_8_gram917_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x90a898b69675867597a387a380a3a98385739543a372867195718571a05150317621a321a940984097402130321084a743a721a761a587a390a380a3a2739143a372547153714031a62132a0a940213043a732a721a761a5a27387a175a1a471a371a051 box27686_8_gram917_run0_eq (box27686_8_gram917_run32_eq)

def box27686_8_gram917 : Tree 12 := .close 50 0x90a898b69675867597a387a380a3a98385739543a372867195718571a05150317621a321a940984097402130321084a743a721a761a587a390a380a3a2739143a372547153714031a62132a0a940213043a732a721a761a5a27387a175a1a471a371a051
private theorem box27686_8_gram917_checked : box27686_8_gram917.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram915_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram917_run (by decide +kernel)

def box27686_8_gram915 : Tree 12 := .split 17 0x849398405031537197314031327084a732a780735073a07275a1a471a37143717031 1 10 (146842405722272) box27686_8_gram916 box27686_8_gram917
private theorem box27686_8_gram915_checked : box27686_8_gram915.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram914_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram915_run box27686_8_gram915_left_eq box27686_8_gram915_right_eq box27686_8_gram916_checked box27686_8_gram917_checked

private def box27686_8_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram914_right.bind (run row27686Orientation.signs 32 0x218686a585a382a38573a273a382a3728261a62186212130321086b921a796756175a2738273a3729671762198a0a9402130321021a761a587a380a3a27376a2a372a0515031a62132a0213021a7a2739543a3729571547153719731403132a032a7a273a073807350739143a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_8_gram918_run0 : Option (Grid 12) := box27686_8_gram918_run0Rows.map Grid.ofRows
private theorem box27686_8_gram918_run0_eq : (box27686_8_gram914_right.bind (run row27686Orientation.signs 32 0x218686a585a382a38573a273a382a3728261a62186212130321086b921a796756175a2738273a3729671762198a0a9402130321021a761a587a380a3a27376a2a372a0515031a62132a0213021a7a2739543a3729571547153719731403132a032a7a273a073807350739143a07287a175a1a471a37143717031)) = box27686_8_gram918_run0 := by decide +kernel

private def box27686_8_gram918_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram918_run0.bind (run row27686Orientation.signs 29 0x218686a585a382a38573a273a382a3728261a62186212130321086b921a796756175a2738273a3729671762198a0a9402130321021a761a587a3))).map Grid.toRows)
private def box27686_8_gram918_run32 : Option (Grid 12) := box27686_8_gram918_run32Rows.map Grid.ofRows
private theorem box27686_8_gram918_run32_eq : (box27686_8_gram918_run0.bind (run row27686Orientation.signs 29 0x218686a585a382a38573a273a382a3728261a62186212130321086b921a796756175a2738273a3729671762198a0a9402130321021a761a587a3)) = box27686_8_gram918_run32 := by decide +kernel

private theorem box27686_8_gram918_run : box27686_8_gram914_right.bind (run row27686Orientation.signs 61 0x218686a585a382a38573a273a382a3728261a62186212130321086b921a796756175a2738273a3729671762198a0a9402130321021a761a587a380a3a27376a2a372a0515031a62132a0213021a7a2739543a3729571547153719731403132a032a7a273a073807350739143a07287a175a1a471a37143717031) = box27686_8_gram918_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x218686a585a382a38573a273a382a3728261a62186212130321086b921a796756175a2738273a3729671762198a0a9402130321021a761a587a380a3a27376a2a372a0515031a62132a0213021a7a2739543a3729571547153719731403132a032a7a273a073807350739143a07287a175a1a471a37143717031 box27686_8_gram918_run0_eq (box27686_8_gram918_run32_eq)

def box27686_8_gram918 : Tree 12 := .close 61 0x218686a585a382a38573a273a382a3728261a62186212130321086b921a796756175a2738273a3729671762198a0a9402130321021a761a587a380a3a27376a2a372a0515031a62132a0213021a7a2739543a3729571547153719731403132a032a7a273a073807350739143a07287a175a1a471a37143717031
private theorem box27686_8_gram918_checked : box27686_8_gram918.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram914_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram918_run (by decide +kernel)

def box27686_8_gram914 : Tree 12 := .split 4 0x327043a7a3717031 1 7 (-53069703326374) box27686_8_gram915 box27686_8_gram918
private theorem box27686_8_gram914_checked : box27686_8_gram914.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram908_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram914_run box27686_8_gram914_left_eq box27686_8_gram914_right_eq box27686_8_gram915_checked box27686_8_gram918_checked

def box27686_8_gram908 : Tree 12 := .split 5 0x923061a587a175a1a471 3 7 (72908962913483) box27686_8_gram909 box27686_8_gram914
theorem box27686_8_gram908_checked : box27686_8_gram908.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram896_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram908_run box27686_8_gram908_left_eq box27686_8_gram908_right_eq box27686_8_gram909_checked box27686_8_gram914_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
