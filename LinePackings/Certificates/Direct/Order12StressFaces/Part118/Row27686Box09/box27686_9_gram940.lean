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
private def box27686_9_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram928_right.bind (run row27686Orientation.signs 4 0x923061a575a1a471))).map Grid.toRows)
private def box27686_9_gram940_run0 : Option (Grid 12) := box27686_9_gram940_run0Rows.map Grid.ofRows
private theorem box27686_9_gram940_run0_eq : (box27686_9_gram928_right.bind (run row27686Orientation.signs 4 0x923061a575a1a471)) = box27686_9_gram940_run0 := by decide +kernel

private theorem box27686_9_gram940_run : box27686_9_gram928_right.bind (run row27686Orientation.signs 4 0x923061a575a1a471) = box27686_9_gram940_run0 :=
  box27686_9_gram940_run0_eq

private def box27686_9_gram940_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram940_run0 0 0 3 7 (73244783899034) false).map Grid.toRows)
private def box27686_9_gram940_left : Option (Grid 12) := box27686_9_gram940_leftRows.map Grid.ofRows
private theorem box27686_9_gram940_left_eq : splitChild? row27686Orientation.signs box27686_9_gram940_run0 0 0 3 7 (73244783899034) false = box27686_9_gram940_left := by decide +kernel

private def box27686_9_gram940_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram940_run0 0 0 3 7 (73244783899034) true).map Grid.toRows)
private def box27686_9_gram940_right : Option (Grid 12) := box27686_9_gram940_rightRows.map Grid.ofRows
private theorem box27686_9_gram940_right_eq : splitChild? row27686Orientation.signs box27686_9_gram940_run0 0 0 3 7 (73244783899034) true = box27686_9_gram940_right := by decide +kernel

private def box27686_9_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram940_left.bind (run row27686Orientation.signs 4 0x327043a7a3717031))).map Grid.toRows)
private def box27686_9_gram941_run0 : Option (Grid 12) := box27686_9_gram941_run0Rows.map Grid.ofRows
private theorem box27686_9_gram941_run0_eq : (box27686_9_gram940_left.bind (run row27686Orientation.signs 4 0x327043a7a3717031)) = box27686_9_gram941_run0 := by decide +kernel

private theorem box27686_9_gram941_run : box27686_9_gram940_left.bind (run row27686Orientation.signs 4 0x327043a7a3717031) = box27686_9_gram941_run0 :=
  box27686_9_gram941_run0_eq

private def box27686_9_gram941_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram941_run0 0 0 1 7 (-53542328021615) false).map Grid.toRows)
private def box27686_9_gram941_left : Option (Grid 12) := box27686_9_gram941_leftRows.map Grid.ofRows
private theorem box27686_9_gram941_left_eq : splitChild? row27686Orientation.signs box27686_9_gram941_run0 0 0 1 7 (-53542328021615) false = box27686_9_gram941_left := by decide +kernel

private def box27686_9_gram941_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram941_run0 0 0 1 7 (-53542328021615) true).map Grid.toRows)
private def box27686_9_gram941_right : Option (Grid 12) := box27686_9_gram941_rightRows.map Grid.ofRows
private theorem box27686_9_gram941_right_eq : splitChild? row27686Orientation.signs box27686_9_gram941_run0 0 0 1 7 (-53542328021615) true = box27686_9_gram941_right := by decide +kernel

private def box27686_9_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram941_left.bind (run row27686Orientation.signs 14 0x637276a297415031a27321739143537132705073a07275a143717031))).map Grid.toRows)
private def box27686_9_gram942_run0 : Option (Grid 12) := box27686_9_gram942_run0Rows.map Grid.ofRows
private theorem box27686_9_gram942_run0_eq : (box27686_9_gram941_left.bind (run row27686Orientation.signs 14 0x637276a297415031a27321739143537132705073a07275a143717031)) = box27686_9_gram942_run0 := by decide +kernel

private theorem box27686_9_gram942_run : box27686_9_gram941_left.bind (run row27686Orientation.signs 14 0x637276a297415031a27321739143537132705073a07275a143717031) = box27686_9_gram942_run0 :=
  box27686_9_gram942_run0_eq

private def box27686_9_gram942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram942_run0 0 0 1 10 (147137857037959) false).map Grid.toRows)
private def box27686_9_gram942_left : Option (Grid 12) := box27686_9_gram942_leftRows.map Grid.ofRows
private theorem box27686_9_gram942_left_eq : splitChild? row27686Orientation.signs box27686_9_gram942_run0 0 0 1 10 (147137857037959) false = box27686_9_gram942_left := by decide +kernel

private def box27686_9_gram942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram942_run0 0 0 1 10 (147137857037959) true).map Grid.toRows)
private def box27686_9_gram942_right : Option (Grid 12) := box27686_9_gram942_rightRows.map Grid.ofRows
private theorem box27686_9_gram942_right_eq : splitChild? row27686Orientation.signs box27686_9_gram942_run0 0 0 1 10 (147137857037959) true = box27686_9_gram942_right := by decide +kernel

private def box27686_9_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram942_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762161a581939741a62198409740914061a582a3849382738073a6537653914390436352847153714031984084a743a787a380a3a273527387a175a1a471a371a051))).map Grid.toRows)
private def box27686_9_gram943_run0 : Option (Grid 12) := box27686_9_gram943_run0Rows.map Grid.ofRows
private theorem box27686_9_gram943_run0_eq : (box27686_9_gram942_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762161a581939741a62198409740914061a582a3849382738073a6537653914390436352847153714031984084a743a787a380a3a273527387a175a1a471a371a051)) = box27686_9_gram943_run0 := by decide +kernel

private def box27686_9_gram943_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram943_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967186217621))).map Grid.toRows)
private def box27686_9_gram943_run32 : Option (Grid 12) := box27686_9_gram943_run32Rows.map Grid.ofRows
private theorem box27686_9_gram943_run32_eq : (box27686_9_gram943_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967186217621)) = box27686_9_gram943_run32 := by decide +kernel

private theorem box27686_9_gram943_run : box27686_9_gram942_left.bind (run row27686Orientation.signs 38 0x86b996b898b696718621762161a581939741a62198409740914061a582a3849382738073a6537653914390436352847153714031984084a743a787a380a3a273527387a175a1a471a371a051) = box27686_9_gram943_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x86b996b898b696718621762161a581939741a62198409740914061a582a3849382738073a6537653914390436352847153714031984084a743a787a380a3a273527387a175a1a471a371a051 box27686_9_gram943_run0_eq (box27686_9_gram943_run32_eq)

def box27686_9_gram943 : Tree 12 := .close 38 0x86b996b898b696718621762161a581939741a62198409740914061a582a3849382738073a6537653914390436352847153714031984084a743a787a380a3a273527387a175a1a471a371a051
private theorem box27686_9_gram943_checked : box27686_9_gram943.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram942_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram943_run (by decide +kernel)

private def box27686_9_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram942_right.bind (run row27686Orientation.signs 32 0x976176317621974063b996b8b39898b661a590a32173a6719671a65140318621762132a0a94098409740914086b984a743a721a79675617587a390a380a3a27382732173914370a2a37282a196719571a0515031762132a0a94098409740914084a743a721a761a587a390a3a27321738073a65376539143a37263525371403132a0a94043a732a787a3a273527387a175a1a471a371a051))).map Grid.toRows)
private def box27686_9_gram944_run0 : Option (Grid 12) := box27686_9_gram944_run0Rows.map Grid.ofRows
private theorem box27686_9_gram944_run0_eq : (box27686_9_gram942_right.bind (run row27686Orientation.signs 32 0x976176317621974063b996b8b39898b661a590a32173a6719671a65140318621762132a0a94098409740914086b984a743a721a79675617587a390a380a3a27382732173914370a2a37282a196719571a0515031762132a0a94098409740914084a743a721a761a587a390a3a27321738073a65376539143a37263525371403132a0a94043a732a787a3a273527387a175a1a471a371a051)) = box27686_9_gram944_run0 := by decide +kernel

private def box27686_9_gram944_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram944_run0.bind (run row27686Orientation.signs 32 0x976176317621974063b996b8b39898b661a590a32173a6719671a65140318621762132a0a94098409740914086b984a743a721a79675617587a390a380a3a27382732173914370a2a37282a196719571a0515031762132a0))).map Grid.toRows)
private def box27686_9_gram944_run32 : Option (Grid 12) := box27686_9_gram944_run32Rows.map Grid.ofRows
private theorem box27686_9_gram944_run32_eq : (box27686_9_gram944_run0.bind (run row27686Orientation.signs 32 0x976176317621974063b996b8b39898b661a590a32173a6719671a65140318621762132a0a94098409740914086b984a743a721a79675617587a390a380a3a27382732173914370a2a37282a196719571a0515031762132a0)) = box27686_9_gram944_run32 := by decide +kernel

private def box27686_9_gram944_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram944_run32.bind (run row27686Orientation.signs 12 0x976176317621974063b996b8b39898b661a590a32173a671))).map Grid.toRows)
private def box27686_9_gram944_run64 : Option (Grid 12) := box27686_9_gram944_run64Rows.map Grid.ofRows
private theorem box27686_9_gram944_run64_eq : (box27686_9_gram944_run32.bind (run row27686Orientation.signs 12 0x976176317621974063b996b8b39898b661a590a32173a671)) = box27686_9_gram944_run64 := by decide +kernel

private theorem box27686_9_gram944_run : box27686_9_gram942_right.bind (run row27686Orientation.signs 76 0x976176317621974063b996b8b39898b661a590a32173a6719671a65140318621762132a0a94098409740914086b984a743a721a79675617587a390a380a3a27382732173914370a2a37282a196719571a0515031762132a0a94098409740914084a743a721a761a587a390a3a27321738073a65376539143a37263525371403132a0a94043a732a787a3a273527387a175a1a471a371a051) = box27686_9_gram944_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x976176317621974063b996b8b39898b661a590a32173a6719671a65140318621762132a0a94098409740914086b984a743a721a79675617587a390a380a3a27382732173914370a2a37282a196719571a0515031762132a0a94098409740914084a743a721a761a587a390a3a27321738073a65376539143a37263525371403132a0a94043a732a787a3a273527387a175a1a471a371a051 box27686_9_gram944_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x976176317621974063b996b8b39898b661a590a32173a6719671a65140318621762132a0a94098409740914086b984a743a721a79675617587a390a380a3a27382732173914370a2a37282a196719571a0515031762132a0 box27686_9_gram944_run32_eq (box27686_9_gram944_run64_eq))

def box27686_9_gram944 : Tree 12 := .close 76 0x976176317621974063b996b8b39898b661a590a32173a6719671a65140318621762132a0a94098409740914086b984a743a721a79675617587a390a380a3a27382732173914370a2a37282a196719571a0515031762132a0a94098409740914084a743a721a761a587a390a3a27321738073a65376539143a37263525371403132a0a94043a732a787a3a273527387a175a1a471a371a051
private theorem box27686_9_gram944_checked : box27686_9_gram944.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram942_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram944_run (by decide +kernel)

def box27686_9_gram942 : Tree 12 := .split 14 0x637276a297415031a27321739143537132705073a07275a143717031 1 10 (147137857037959) box27686_9_gram943 box27686_9_gram944
private theorem box27686_9_gram942_checked : box27686_9_gram942.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram941_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram942_run box27686_9_gram942_left_eq box27686_9_gram942_right_eq box27686_9_gram943_checked box27686_9_gram944_checked

private def box27686_9_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram941_right.bind (run row27686Orientation.signs 32 0xa283a273a382a372826186b996b898b661a5a6719671862198a032a061758273a073807382618621762121a7617587a3a27382732173a372762132a0a94021a761a587a3a2732173a073a6537653a372635270519741503132a091406320a2735273a073a3725371705197315031403132a082a7a273a07350739143a072607287a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_9_gram945_run0 : Option (Grid 12) := box27686_9_gram945_run0Rows.map Grid.ofRows
private theorem box27686_9_gram945_run0_eq : (box27686_9_gram941_right.bind (run row27686Orientation.signs 32 0xa283a273a382a372826186b996b898b661a5a6719671862198a032a061758273a073807382618621762121a7617587a3a27382732173a372762132a0a94021a761a587a3a2732173a073a6537653a372635270519741503132a091406320a2735273a073a3725371705197315031403132a082a7a273a07350739143a072607287a175a1a471a371537143717031)) = box27686_9_gram945_run0 := by decide +kernel

private def box27686_9_gram945_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram945_run0.bind (run row27686Orientation.signs 32 0xa283a273a382a372826186b996b898b661a5a6719671862198a032a061758273a073807382618621762121a7617587a3a27382732173a372762132a0a94021a761a587a3a2732173a073a6537653))).map Grid.toRows)
private def box27686_9_gram945_run32 : Option (Grid 12) := box27686_9_gram945_run32Rows.map Grid.ofRows
private theorem box27686_9_gram945_run32_eq : (box27686_9_gram945_run0.bind (run row27686Orientation.signs 32 0xa283a273a382a372826186b996b898b661a5a6719671862198a032a061758273a073807382618621762121a7617587a3a27382732173a372762132a0a94021a761a587a3a2732173a073a6537653)) = box27686_9_gram945_run32 := by decide +kernel

private def box27686_9_gram945_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram945_run32.bind (run row27686Orientation.signs 7 0xa283a273a382a372826186b996b8))).map Grid.toRows)
private def box27686_9_gram945_run64 : Option (Grid 12) := box27686_9_gram945_run64Rows.map Grid.ofRows
private theorem box27686_9_gram945_run64_eq : (box27686_9_gram945_run32.bind (run row27686Orientation.signs 7 0xa283a273a382a372826186b996b8)) = box27686_9_gram945_run64 := by decide +kernel

private theorem box27686_9_gram945_run : box27686_9_gram941_right.bind (run row27686Orientation.signs 71 0xa283a273a382a372826186b996b898b661a5a6719671862198a032a061758273a073807382618621762121a7617587a3a27382732173a372762132a0a94021a761a587a3a2732173a073a6537653a372635270519741503132a091406320a2735273a073a3725371705197315031403132a082a7a273a07350739143a072607287a175a1a471a371537143717031) = box27686_9_gram945_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0xa283a273a382a372826186b996b898b661a5a6719671862198a032a061758273a073807382618621762121a7617587a3a27382732173a372762132a0a94021a761a587a3a2732173a073a6537653a372635270519741503132a091406320a2735273a073a3725371705197315031403132a082a7a273a07350739143a072607287a175a1a471a371537143717031 box27686_9_gram945_run0_eq (run_from_eq row27686Orientation.signs 32 7 0xa283a273a382a372826186b996b898b661a5a6719671862198a032a061758273a073807382618621762121a7617587a3a27382732173a372762132a0a94021a761a587a3a2732173a073a6537653 box27686_9_gram945_run32_eq (box27686_9_gram945_run64_eq))

def box27686_9_gram945 : Tree 12 := .close 71 0xa283a273a382a372826186b996b898b661a5a6719671862198a032a061758273a073807382618621762121a7617587a3a27382732173a372762132a0a94021a761a587a3a2732173a073a6537653a372635270519741503132a091406320a2735273a073a3725371705197315031403132a082a7a273a07350739143a072607287a175a1a471a371537143717031
private theorem box27686_9_gram945_checked : box27686_9_gram945.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram941_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram945_run (by decide +kernel)

def box27686_9_gram941 : Tree 12 := .split 4 0x327043a7a3717031 1 7 (-53542328021615) box27686_9_gram942 box27686_9_gram945
private theorem box27686_9_gram941_checked : box27686_9_gram941.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram940_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram941_run box27686_9_gram941_left_eq box27686_9_gram941_right_eq box27686_9_gram942_checked box27686_9_gram945_checked

private def box27686_9_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram940_right.bind (run row27686Orientation.signs 4 0x327043a7a3717031))).map Grid.toRows)
private def box27686_9_gram946_run0 : Option (Grid 12) := box27686_9_gram946_run0Rows.map Grid.ofRows
private theorem box27686_9_gram946_run0_eq : (box27686_9_gram940_right.bind (run row27686Orientation.signs 4 0x327043a7a3717031)) = box27686_9_gram946_run0 := by decide +kernel

private theorem box27686_9_gram946_run : box27686_9_gram940_right.bind (run row27686Orientation.signs 4 0x327043a7a3717031) = box27686_9_gram946_run0 :=
  box27686_9_gram946_run0_eq

private def box27686_9_gram946_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram946_run0 0 0 1 7 (-53542328021615) false).map Grid.toRows)
private def box27686_9_gram946_left : Option (Grid 12) := box27686_9_gram946_leftRows.map Grid.ofRows
private theorem box27686_9_gram946_left_eq : splitChild? row27686Orientation.signs box27686_9_gram946_run0 0 0 1 7 (-53542328021615) false = box27686_9_gram946_left := by decide +kernel

private def box27686_9_gram946_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram946_run0 0 0 1 7 (-53542328021615) true).map Grid.toRows)
private def box27686_9_gram946_right : Option (Grid 12) := box27686_9_gram946_rightRows.map Grid.ofRows
private theorem box27686_9_gram946_right_eq : splitChild? row27686Orientation.signs box27686_9_gram946_run0 0 0 1 7 (-53542328021615) true = box27686_9_gram946_right := by decide +kernel

private def box27686_9_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram946_left.bind (run row27686Orientation.signs 9 0x97314031327032a7a0735073a072a3717031))).map Grid.toRows)
private def box27686_9_gram947_run0 : Option (Grid 12) := box27686_9_gram947_run0Rows.map Grid.ofRows
private theorem box27686_9_gram947_run0_eq : (box27686_9_gram946_left.bind (run row27686Orientation.signs 9 0x97314031327032a7a0735073a072a3717031)) = box27686_9_gram947_run0 := by decide +kernel

private theorem box27686_9_gram947_run : box27686_9_gram946_left.bind (run row27686Orientation.signs 9 0x97314031327032a7a0735073a072a3717031) = box27686_9_gram947_run0 :=
  box27686_9_gram947_run0_eq

private def box27686_9_gram947_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram947_run0 0 0 1 10 (147137857037959) false).map Grid.toRows)
private def box27686_9_gram947_left : Option (Grid 12) := box27686_9_gram947_leftRows.map Grid.ofRows
private theorem box27686_9_gram947_left_eq : splitChild? row27686Orientation.signs box27686_9_gram947_run0 0 0 1 10 (147137857037959) false = box27686_9_gram947_left := by decide +kernel

private def box27686_9_gram947_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram947_run0 0 0 1 10 (147137857037959) true).map Grid.toRows)
private def box27686_9_gram947_right : Option (Grid 12) := box27686_9_gram947_rightRows.map Grid.ofRows
private theorem box27686_9_gram947_right_eq : splitChild? row27686Orientation.signs box27686_9_gram947_run0 0 0 1 10 (147137857037959) true = box27686_9_gram947_right := by decide +kernel

private def box27686_9_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram947_left.bind (run row27686Orientation.signs 32 0x976595629671762196b861a5a621862161a5a65363529840807363727692957184719783827387a1819392a021a098409672a051503184a092a0a94097408493a983527380739143904376a253714031984084a743a787a380a3a27375a1a471a371))).map Grid.toRows)
private def box27686_9_gram948_run0 : Option (Grid 12) := box27686_9_gram948_run0Rows.map Grid.ofRows
private theorem box27686_9_gram948_run0_eq : (box27686_9_gram947_left.bind (run row27686Orientation.signs 32 0x976595629671762196b861a5a621862161a5a65363529840807363727692957184719783827387a1819392a021a098409672a051503184a092a0a94097408493a983527380739143904376a253714031984084a743a787a380a3a27375a1a471a371)) = box27686_9_gram948_run0 := by decide +kernel

private def box27686_9_gram948_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram948_run0.bind (run row27686Orientation.signs 17 0x976595629671762196b861a5a621862161a5a6536352984080736372769295718471))).map Grid.toRows)
private def box27686_9_gram948_run32 : Option (Grid 12) := box27686_9_gram948_run32Rows.map Grid.ofRows
private theorem box27686_9_gram948_run32_eq : (box27686_9_gram948_run0.bind (run row27686Orientation.signs 17 0x976595629671762196b861a5a621862161a5a6536352984080736372769295718471)) = box27686_9_gram948_run32 := by decide +kernel

private theorem box27686_9_gram948_run : box27686_9_gram947_left.bind (run row27686Orientation.signs 49 0x976595629671762196b861a5a621862161a5a65363529840807363727692957184719783827387a1819392a021a098409672a051503184a092a0a94097408493a983527380739143904376a253714031984084a743a787a380a3a27375a1a471a371) = box27686_9_gram948_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x976595629671762196b861a5a621862161a5a65363529840807363727692957184719783827387a1819392a021a098409672a051503184a092a0a94097408493a983527380739143904376a253714031984084a743a787a380a3a27375a1a471a371 box27686_9_gram948_run0_eq (box27686_9_gram948_run32_eq)

def box27686_9_gram948 : Tree 12 := .close 49 0x976595629671762196b861a5a621862161a5a65363529840807363727692957184719783827387a1819392a021a098409672a051503184a092a0a94097408493a983527380739143904376a253714031984084a743a787a380a3a27375a1a471a371
private theorem box27686_9_gram948_checked : box27686_9_gram948.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram947_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram948_run (by decide +kernel)

private def box27686_9_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram947_right.bind (run row27686Orientation.signs 32 0x8732827182612130321086b921a798b661a59675867587a3a2739543a372a671957186217621a321984097402130321084a743a721a761a587a3a273827380739143a3728571547153714031a62132a0213043a732a721a761a5a6758573a27387a175a1a471a371))).map Grid.toRows)
private def box27686_9_gram949_run0 : Option (Grid 12) := box27686_9_gram949_run0Rows.map Grid.ofRows
private theorem box27686_9_gram949_run0_eq : (box27686_9_gram947_right.bind (run row27686Orientation.signs 32 0x8732827182612130321086b921a798b661a59675867587a3a2739543a372a671957186217621a321984097402130321084a743a721a761a587a3a273827380739143a3728571547153714031a62132a0213043a732a721a761a5a6758573a27387a175a1a471a371)) = box27686_9_gram949_run0 := by decide +kernel

private def box27686_9_gram949_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram949_run0.bind (run row27686Orientation.signs 20 0x8732827182612130321086b921a798b661a59675867587a3a2739543a372a671957186217621a321))).map Grid.toRows)
private def box27686_9_gram949_run32 : Option (Grid 12) := box27686_9_gram949_run32Rows.map Grid.ofRows
private theorem box27686_9_gram949_run32_eq : (box27686_9_gram949_run0.bind (run row27686Orientation.signs 20 0x8732827182612130321086b921a798b661a59675867587a3a2739543a372a671957186217621a321)) = box27686_9_gram949_run32 := by decide +kernel

private theorem box27686_9_gram949_run : box27686_9_gram947_right.bind (run row27686Orientation.signs 52 0x8732827182612130321086b921a798b661a59675867587a3a2739543a372a671957186217621a321984097402130321084a743a721a761a587a3a273827380739143a3728571547153714031a62132a0213043a732a721a761a5a6758573a27387a175a1a471a371) = box27686_9_gram949_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x8732827182612130321086b921a798b661a59675867587a3a2739543a372a671957186217621a321984097402130321084a743a721a761a587a3a273827380739143a3728571547153714031a62132a0213043a732a721a761a5a6758573a27387a175a1a471a371 box27686_9_gram949_run0_eq (box27686_9_gram949_run32_eq)

def box27686_9_gram949 : Tree 12 := .close 52 0x8732827182612130321086b921a798b661a59675867587a3a2739543a372a671957186217621a321984097402130321084a743a721a761a587a3a273827380739143a3728571547153714031a62132a0213043a732a721a761a5a6758573a27387a175a1a471a371
private theorem box27686_9_gram949_checked : box27686_9_gram949.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram947_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram949_run (by decide +kernel)

def box27686_9_gram947 : Tree 12 := .split 9 0x97314031327032a7a0735073a072a3717031 1 10 (147137857037959) box27686_9_gram948 box27686_9_gram949
private theorem box27686_9_gram947_checked : box27686_9_gram947.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram946_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram947_run box27686_9_gram947_left_eq box27686_9_gram947_right_eq box27686_9_gram948_checked box27686_9_gram949_checked

private def box27686_9_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram946_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3807380a2a382a372873296718671826186217621321086b921a79675617587a3a2738273a3729671762198a0a9402130321021a761a587a380a3a273807376a2a372a0515031a62132a09740213021a787a3a273a07350739543a3729571547153719731403132a032a7a273a0739143a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_9_gram950_run0 : Option (Grid 12) := box27686_9_gram950_run0Rows.map Grid.ofRows
private theorem box27686_9_gram950_run0_eq : (box27686_9_gram946_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3807380a2a382a372873296718671826186217621321086b921a79675617587a3a2738273a3729671762198a0a9402130321021a761a587a380a3a273807376a2a372a0515031a62132a09740213021a787a3a273a07350739543a3729571547153719731403132a032a7a273a0739143a07275a1a471a37143717031)) = box27686_9_gram950_run0 := by decide +kernel

private def box27686_9_gram950_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram950_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a3807380a2a382a372873296718671826186217621321086b921a79675617587a3a2738273a3729671762198a0a9402130321021a761a587a380a3a273))).map Grid.toRows)
private def box27686_9_gram950_run32 : Option (Grid 12) := box27686_9_gram950_run32Rows.map Grid.ofRows
private theorem box27686_9_gram950_run32_eq : (box27686_9_gram950_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a3807380a2a382a372873296718671826186217621321086b921a79675617587a3a2738273a3729671762198a0a9402130321021a761a587a380a3a273)) = box27686_9_gram950_run32 := by decide +kernel

private def box27686_9_gram950_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram950_run32.bind (run row27686Orientation.signs 2 0x409884a7))).map Grid.toRows)
private def box27686_9_gram950_run64 : Option (Grid 12) := box27686_9_gram950_run64Rows.map Grid.ofRows
private theorem box27686_9_gram950_run64_eq : (box27686_9_gram950_run32.bind (run row27686Orientation.signs 2 0x409884a7)) = box27686_9_gram950_run64 := by decide +kernel

private theorem box27686_9_gram950_run : box27686_9_gram946_right.bind (run row27686Orientation.signs 66 0x409884a798b687a3807380a2a382a372873296718671826186217621321086b921a79675617587a3a2738273a3729671762198a0a9402130321021a761a587a380a3a273807376a2a372a0515031a62132a09740213021a787a3a273a07350739543a3729571547153719731403132a032a7a273a0739143a07275a1a471a37143717031) = box27686_9_gram950_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x409884a798b687a3807380a2a382a372873296718671826186217621321086b921a79675617587a3a2738273a3729671762198a0a9402130321021a761a587a380a3a273807376a2a372a0515031a62132a09740213021a787a3a273a07350739543a3729571547153719731403132a032a7a273a0739143a07275a1a471a37143717031 box27686_9_gram950_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x409884a798b687a3807380a2a382a372873296718671826186217621321086b921a79675617587a3a2738273a3729671762198a0a9402130321021a761a587a380a3a273 box27686_9_gram950_run32_eq (box27686_9_gram950_run64_eq))

def box27686_9_gram950 : Tree 12 := .close 66 0x409884a798b687a3807380a2a382a372873296718671826186217621321086b921a79675617587a3a2738273a3729671762198a0a9402130321021a761a587a380a3a273807376a2a372a0515031a62132a09740213021a787a3a273a07350739543a3729571547153719731403132a032a7a273a0739143a07275a1a471a37143717031
private theorem box27686_9_gram950_checked : box27686_9_gram950.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram946_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram950_run (by decide +kernel)

def box27686_9_gram946 : Tree 12 := .split 4 0x327043a7a3717031 1 7 (-53542328021615) box27686_9_gram947 box27686_9_gram950
private theorem box27686_9_gram946_checked : box27686_9_gram946.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram940_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram946_run box27686_9_gram946_left_eq box27686_9_gram946_right_eq box27686_9_gram947_checked box27686_9_gram950_checked

def box27686_9_gram940 : Tree 12 := .split 4 0x923061a575a1a471 3 7 (73244783899034) box27686_9_gram941 box27686_9_gram946
theorem box27686_9_gram940_checked : box27686_9_gram940.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram928_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram940_run box27686_9_gram940_left_eq box27686_9_gram940_right_eq box27686_9_gram941_checked box27686_9_gram946_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
