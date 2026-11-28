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
private def box27686_31_gram2957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2956_left.bind (run row27686Orientation.signs 9 0x63724031327043a7507375a1a471a3717031))).map Grid.toRows)
private def box27686_31_gram2957_run0 : Option (Grid 12) := box27686_31_gram2957_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2957_run0_eq : (box27686_31_gram2956_left.bind (run row27686Orientation.signs 9 0x63724031327043a7507375a1a471a3717031)) = box27686_31_gram2957_run0 := by decide +kernel

private theorem box27686_31_gram2957_run : box27686_31_gram2956_left.bind (run row27686Orientation.signs 9 0x63724031327043a7507375a1a471a3717031) = box27686_31_gram2957_run0 :=
  box27686_31_gram2957_run0_eq

private def box27686_31_gram2957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2957_run0 0 0 3 7 (51527598439919) false).map Grid.toRows)
private def box27686_31_gram2957_left : Option (Grid 12) := box27686_31_gram2957_leftRows.map Grid.ofRows
private theorem box27686_31_gram2957_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2957_run0 0 0 3 7 (51527598439919) false = box27686_31_gram2957_left := by decide +kernel

private def box27686_31_gram2957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2957_run0 0 0 3 7 (51527598439919) true).map Grid.toRows)
private def box27686_31_gram2957_right : Option (Grid 12) := box27686_31_gram2957_rightRows.map Grid.ofRows
private theorem box27686_31_gram2957_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2957_run0 0 0 3 7 (51527598439919) true = box27686_31_gram2957_right := by decide +kernel

private def box27686_31_gram2958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2957_left.bind (run row27686Orientation.signs 26 0x61a5a62161a5a62161a59731a6219740914061a5a2732173a6537653635297314031327087a3527391439043a371537143717031))).map Grid.toRows)
private def box27686_31_gram2958_run0 : Option (Grid 12) := box27686_31_gram2958_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2958_run0_eq : (box27686_31_gram2957_left.bind (run row27686Orientation.signs 26 0x61a5a62161a5a62161a59731a6219740914061a5a2732173a6537653635297314031327087a3527391439043a371537143717031)) = box27686_31_gram2958_run0 := by decide +kernel

private theorem box27686_31_gram2958_run : box27686_31_gram2957_left.bind (run row27686Orientation.signs 26 0x61a5a62161a5a62161a59731a6219740914061a5a2732173a6537653635297314031327087a3527391439043a371537143717031) = box27686_31_gram2958_run0 :=
  box27686_31_gram2958_run0_eq

private def box27686_31_gram2958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2958_run0 0 0 1 10 (148073848626440) false).map Grid.toRows)
private def box27686_31_gram2958_left : Option (Grid 12) := box27686_31_gram2958_leftRows.map Grid.ofRows
private theorem box27686_31_gram2958_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2958_run0 0 0 1 10 (148073848626440) false = box27686_31_gram2958_left := by decide +kernel

private def box27686_31_gram2958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2958_run0 0 0 1 10 (148073848626440) true).map Grid.toRows)
private def box27686_31_gram2958_right : Option (Grid 12) := box27686_31_gram2958_rightRows.map Grid.ofRows
private theorem box27686_31_gram2958_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2958_run0 0 0 1 10 (148073848626440) true = box27686_31_gram2958_right := by decide +kernel

private def box27686_31_gram2959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2958_left.bind (run row27686Orientation.signs 32 0x976196b898b686b996b898b6862186b998b661a581939873827396719731a6218621762198409740914086b984a761a587a38193a27382738073914390439671a3414031a6217621984084a743a761a587a3807387a1a471a371a621))).map Grid.toRows)
private def box27686_31_gram2959_run0 : Option (Grid 12) := box27686_31_gram2959_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2959_run0_eq : (box27686_31_gram2958_left.bind (run row27686Orientation.signs 32 0x976196b898b686b996b898b6862186b998b661a581939873827396719731a6218621762198409740914086b984a761a587a38193a27382738073914390439671a3414031a6217621984084a743a761a587a3807387a1a471a371a621)) = box27686_31_gram2959_run0 := by decide +kernel

private def box27686_31_gram2959_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2959_run0.bind (run row27686Orientation.signs 14 0x976196b898b686b996b898b6862186b998b661a58193987382739671))).map Grid.toRows)
private def box27686_31_gram2959_run32 : Option (Grid 12) := box27686_31_gram2959_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2959_run32_eq : (box27686_31_gram2959_run0.bind (run row27686Orientation.signs 14 0x976196b898b686b996b898b6862186b998b661a58193987382739671)) = box27686_31_gram2959_run32 := by decide +kernel

private theorem box27686_31_gram2959_run : box27686_31_gram2958_left.bind (run row27686Orientation.signs 46 0x976196b898b686b996b898b6862186b998b661a581939873827396719731a6218621762198409740914086b984a761a587a38193a27382738073914390439671a3414031a6217621984084a743a761a587a3807387a1a471a371a621) = box27686_31_gram2959_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x976196b898b686b996b898b6862186b998b661a581939873827396719731a6218621762198409740914086b984a761a587a38193a27382738073914390439671a3414031a6217621984084a743a761a587a3807387a1a471a371a621 box27686_31_gram2959_run0_eq (box27686_31_gram2959_run32_eq)

def box27686_31_gram2959 : Tree 12 := .close 46 0x976196b898b686b996b898b6862186b998b661a581939873827396719731a6218621762198409740914086b984a761a587a38193a27382738073914390439671a3414031a6217621984084a743a761a587a3807387a1a471a371a621
private theorem box27686_31_gram2959_checked : box27686_31_gram2959.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2958_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2959_run (by decide +kernel)

private def box27686_31_gram2960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2958_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696716371862186b996b898b661a58193987396719731a62186217621974086b961a58193987382739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621))).map Grid.toRows)
private def box27686_31_gram2960_run0 : Option (Grid 12) := box27686_31_gram2960_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2960_run0_eq : (box27686_31_gram2958_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696716371862186b996b898b661a58193987396719731a62186217621974086b961a58193987382739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621)) = box27686_31_gram2960_run0 := by decide +kernel

private def box27686_31_gram2960_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2960_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b696716371862186b996b8))).map Grid.toRows)
private def box27686_31_gram2960_run32 : Option (Grid 12) := box27686_31_gram2960_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2960_run32_eq : (box27686_31_gram2960_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b696716371862186b996b8)) = box27686_31_gram2960_run32 := by decide +kernel

private theorem box27686_31_gram2960_run : box27686_31_gram2958_right.bind (run row27686Orientation.signs 41 0x63b996b8b39898b696716371862186b996b898b661a58193987396719731a62186217621974086b961a58193987382739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621) = box27686_31_gram2960_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63b996b8b39898b696716371862186b996b898b661a58193987396719731a62186217621974086b961a58193987382739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621 box27686_31_gram2960_run0_eq (box27686_31_gram2960_run32_eq)

def box27686_31_gram2960 : Tree 12 := .close 41 0x63b996b8b39898b696716371862186b996b898b661a58193987396719731a62186217621974086b961a58193987382739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621
private theorem box27686_31_gram2960_checked : box27686_31_gram2960.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2958_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2960_run (by decide +kernel)

def box27686_31_gram2958 : Tree 12 := .split 26 0x61a5a62161a5a62161a59731a6219740914061a5a2732173a6537653635297314031327087a3527391439043a371537143717031 1 10 (148073848626440) box27686_31_gram2959 box27686_31_gram2960
private theorem box27686_31_gram2958_checked : box27686_31_gram2958.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2957_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2958_run box27686_31_gram2958_left_eq box27686_31_gram2958_right_eq box27686_31_gram2959_checked box27686_31_gram2960_checked

private def box27686_31_gram2961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2957_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a6216175762161a576929731a62192a0a940974061a592a3a2732173a653914390436352a051503140313270a94043a787a35273a073a3715371973170313270))).map Grid.toRows)
private def box27686_31_gram2961_run0 : Option (Grid 12) := box27686_31_gram2961_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2961_run0_eq : (box27686_31_gram2957_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a6216175762161a576929731a62192a0a940974061a592a3a2732173a653914390436352a051503140313270a94043a787a35273a073a3715371973170313270)) = box27686_31_gram2961_run0 := by decide +kernel

private def box27686_31_gram2961_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2961_run0.bind (run row27686Orientation.signs 15 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5))).map Grid.toRows)
private def box27686_31_gram2961_run32 : Option (Grid 12) := box27686_31_gram2961_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2961_run32_eq : (box27686_31_gram2961_run0.bind (run row27686Orientation.signs 15 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5)) = box27686_31_gram2961_run32 := by decide +kernel

private theorem box27686_31_gram2961_run : box27686_31_gram2957_right.bind (run row27686Orientation.signs 47 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a6216175762161a576929731a62192a0a940974061a592a3a2732173a653914390436352a051503140313270a94043a787a35273a073a3715371973170313270) = box27686_31_gram2961_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a6216175762161a576929731a62192a0a940974061a592a3a2732173a653914390436352a051503140313270a94043a787a35273a073a3715371973170313270 box27686_31_gram2961_run0_eq (box27686_31_gram2961_run32_eq)

private def box27686_31_gram2961_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2961_run32 0 0 1 10 (148073848626440) false).map Grid.toRows)
private def box27686_31_gram2961_left : Option (Grid 12) := box27686_31_gram2961_leftRows.map Grid.ofRows
private theorem box27686_31_gram2961_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2961_run32 0 0 1 10 (148073848626440) false = box27686_31_gram2961_left := by decide +kernel

private def box27686_31_gram2961_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2961_run32 0 0 1 10 (148073848626440) true).map Grid.toRows)
private def box27686_31_gram2961_right : Option (Grid 12) := box27686_31_gram2961_rightRows.map Grid.ofRows
private theorem box27686_31_gram2961_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2961_run32 0 0 1 10 (148073848626440) true = box27686_31_gram2961_right := by decide +kernel

private def box27686_31_gram2962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2961_left.bind (run row27686Orientation.signs 32 0x409884a798b687a3a3828732967182618621762186b996b898b661a580739671a6218621762186b996b898b661a581939873a273827387a19671a6218621762132a0984086b984a798b661a58193827387a19671a05197315031a621862176219840974086b984a761a587a38193a273827380739143904396715371a3414031a6217621984084a743a761a587a3a273807387a175a1a471a371a621))).map Grid.toRows)
private def box27686_31_gram2962_run0 : Option (Grid 12) := box27686_31_gram2962_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2962_run0_eq : (box27686_31_gram2961_left.bind (run row27686Orientation.signs 32 0x409884a798b687a3a3828732967182618621762186b996b898b661a580739671a6218621762186b996b898b661a581939873a273827387a19671a6218621762132a0984086b984a798b661a58193827387a19671a05197315031a621862176219840974086b984a761a587a38193a273827380739143904396715371a3414031a6217621984084a743a761a587a3a273807387a175a1a471a371a621)) = box27686_31_gram2962_run0 := by decide +kernel

private def box27686_31_gram2962_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2962_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a3a3828732967182618621762186b996b898b661a580739671a6218621762186b996b898b661a581939873a273827387a19671a6218621762132a0984086b984a798b661a58193827387a19671a05197315031a621))).map Grid.toRows)
private def box27686_31_gram2962_run32 : Option (Grid 12) := box27686_31_gram2962_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2962_run32_eq : (box27686_31_gram2962_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a3a3828732967182618621762186b996b898b661a580739671a6218621762186b996b898b661a581939873a273827387a19671a6218621762132a0984086b984a798b661a58193827387a19671a05197315031a621)) = box27686_31_gram2962_run32 := by decide +kernel

private def box27686_31_gram2962_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2962_run32.bind (run row27686Orientation.signs 14 0x409884a798b687a3a3828732967182618621762186b996b898b661a5))).map Grid.toRows)
private def box27686_31_gram2962_run64 : Option (Grid 12) := box27686_31_gram2962_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2962_run64_eq : (box27686_31_gram2962_run32.bind (run row27686Orientation.signs 14 0x409884a798b687a3a3828732967182618621762186b996b898b661a5)) = box27686_31_gram2962_run64 := by decide +kernel

private theorem box27686_31_gram2962_run : box27686_31_gram2961_left.bind (run row27686Orientation.signs 78 0x409884a798b687a3a3828732967182618621762186b996b898b661a580739671a6218621762186b996b898b661a581939873a273827387a19671a6218621762132a0984086b984a798b661a58193827387a19671a05197315031a621862176219840974086b984a761a587a38193a273827380739143904396715371a3414031a6217621984084a743a761a587a3a273807387a175a1a471a371a621) = box27686_31_gram2962_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x409884a798b687a3a3828732967182618621762186b996b898b661a580739671a6218621762186b996b898b661a581939873a273827387a19671a6218621762132a0984086b984a798b661a58193827387a19671a05197315031a621862176219840974086b984a761a587a38193a273827380739143904396715371a3414031a6217621984084a743a761a587a3a273807387a175a1a471a371a621 box27686_31_gram2962_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x409884a798b687a3a3828732967182618621762186b996b898b661a580739671a6218621762186b996b898b661a581939873a273827387a19671a6218621762132a0984086b984a798b661a58193827387a19671a05197315031a621 box27686_31_gram2962_run32_eq (box27686_31_gram2962_run64_eq))

def box27686_31_gram2962 : Tree 12 := .close 78 0x409884a798b687a3a3828732967182618621762186b996b898b661a580739671a6218621762186b996b898b661a581939873a273827387a19671a6218621762132a0984086b984a798b661a58193827387a19671a05197315031a621862176219840974086b984a761a587a38193a273827380739143904396715371a3414031a6217621984084a743a761a587a3a273807387a175a1a471a371a621
private theorem box27686_31_gram2962_checked : box27686_31_gram2962.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2961_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2962_run (by decide +kernel)

private def box27686_31_gram2963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2961_right.bind (run row27686Orientation.signs 32 0x869186b996b898b6862186b996b898b661a58193987396719731a62186217621974086b961a58193987382739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621))).map Grid.toRows)
private def box27686_31_gram2963_run0 : Option (Grid 12) := box27686_31_gram2963_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2963_run0_eq : (box27686_31_gram2961_right.bind (run row27686Orientation.signs 32 0x869186b996b898b6862186b996b898b661a58193987396719731a62186217621974086b961a58193987382739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621)) = box27686_31_gram2963_run0 := by decide +kernel

private def box27686_31_gram2963_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2963_run0.bind (run row27686Orientation.signs 7 0x869186b996b898b6862186b996b8))).map Grid.toRows)
private def box27686_31_gram2963_run32 : Option (Grid 12) := box27686_31_gram2963_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2963_run32_eq : (box27686_31_gram2963_run0.bind (run row27686Orientation.signs 7 0x869186b996b898b6862186b996b8)) = box27686_31_gram2963_run32 := by decide +kernel

private theorem box27686_31_gram2963_run : box27686_31_gram2961_right.bind (run row27686Orientation.signs 39 0x869186b996b898b6862186b996b898b661a58193987396719731a62186217621974086b961a58193987382739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621) = box27686_31_gram2963_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x869186b996b898b6862186b996b898b661a58193987396719731a62186217621974086b961a58193987382739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621 box27686_31_gram2963_run0_eq (box27686_31_gram2963_run32_eq)

def box27686_31_gram2963 : Tree 12 := .close 39 0x869186b996b898b6862186b996b898b661a58193987396719731a62186217621974086b961a58193987382739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621
private theorem box27686_31_gram2963_checked : box27686_31_gram2963.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2961_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2963_run (by decide +kernel)

def box27686_31_gram2961 : Tree 12 := .split 47 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a6216175762161a576929731a62192a0a940974061a592a3a2732173a653914390436352a051503140313270a94043a787a35273a073a3715371973170313270 1 10 (148073848626440) box27686_31_gram2962 box27686_31_gram2963
private theorem box27686_31_gram2961_checked : box27686_31_gram2961.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2957_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2961_run box27686_31_gram2961_left_eq box27686_31_gram2961_right_eq box27686_31_gram2962_checked box27686_31_gram2963_checked

def box27686_31_gram2957 : Tree 12 := .split 9 0x63724031327043a7507375a1a471a3717031 3 7 (51527598439919) box27686_31_gram2958 box27686_31_gram2961
theorem box27686_31_gram2957_checked : box27686_31_gram2957.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2956_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2957_run box27686_31_gram2957_left_eq box27686_31_gram2957_right_eq box27686_31_gram2958_checked box27686_31_gram2961_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
