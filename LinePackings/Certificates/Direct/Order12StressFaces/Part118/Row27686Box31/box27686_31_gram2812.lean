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
private theorem box27686_31_gram2812_run : box27686_31_gram2802_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2802_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2802_right

private def box27686_31_gram2812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2802_right 0 0 1 7 (-63048999460579) false).map Grid.toRows)
private def box27686_31_gram2812_left : Option (Grid 12) := box27686_31_gram2812_leftRows.map Grid.ofRows
private theorem box27686_31_gram2812_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2802_right 0 0 1 7 (-63048999460579) false = box27686_31_gram2812_left := by decide +kernel

private def box27686_31_gram2812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2802_right 0 0 1 7 (-63048999460579) true).map Grid.toRows)
private def box27686_31_gram2812_right : Option (Grid 12) := box27686_31_gram2812_rightRows.map Grid.ofRows
private theorem box27686_31_gram2812_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2802_right 0 0 1 7 (-63048999460579) true = box27686_31_gram2812_right := by decide +kernel

private def box27686_31_gram2813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2812_left.bind (run row27686Orientation.signs 5 0x43a775a1a471a3717031))).map Grid.toRows)
private def box27686_31_gram2813_run0 : Option (Grid 12) := box27686_31_gram2813_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2813_run0_eq : (box27686_31_gram2812_left.bind (run row27686Orientation.signs 5 0x43a775a1a471a3717031)) = box27686_31_gram2813_run0 := by decide +kernel

private theorem box27686_31_gram2813_run : box27686_31_gram2812_left.bind (run row27686Orientation.signs 5 0x43a775a1a471a3717031) = box27686_31_gram2813_run0 :=
  box27686_31_gram2813_run0_eq

private def box27686_31_gram2813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2813_run0 0 0 3 7 (51527598439919) false).map Grid.toRows)
private def box27686_31_gram2813_left : Option (Grid 12) := box27686_31_gram2813_leftRows.map Grid.ofRows
private theorem box27686_31_gram2813_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2813_run0 0 0 3 7 (51527598439919) false = box27686_31_gram2813_left := by decide +kernel

private def box27686_31_gram2813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2813_run0 0 0 3 7 (51527598439919) true).map Grid.toRows)
private def box27686_31_gram2813_right : Option (Grid 12) := box27686_31_gram2813_rightRows.map Grid.ofRows
private theorem box27686_31_gram2813_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2813_run0 0 0 3 7 (51527598439919) true = box27686_31_gram2813_right := by decide +kernel

private def box27686_31_gram2814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2813_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a584937653a62198409740914061a5a27321738073a65391439043635297314031327084a743a787a3527391436372a3715371437170313270))).map Grid.toRows)
private def box27686_31_gram2814_run0 : Option (Grid 12) := box27686_31_gram2814_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2814_run0_eq : (box27686_31_gram2813_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a584937653a62198409740914061a5a27321738073a65391439043635297314031327084a743a787a3527391436372a3715371437170313270)) = box27686_31_gram2814_run0 := by decide +kernel

private def box27686_31_gram2814_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2814_run0.bind (run row27686Orientation.signs 7 0x61a5a62161a5a62161a5a62161a5))).map Grid.toRows)
private def box27686_31_gram2814_run32 : Option (Grid 12) := box27686_31_gram2814_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2814_run32_eq : (box27686_31_gram2814_run0.bind (run row27686Orientation.signs 7 0x61a5a62161a5a62161a5a62161a5)) = box27686_31_gram2814_run32 := by decide +kernel

private theorem box27686_31_gram2814_run : box27686_31_gram2813_left.bind (run row27686Orientation.signs 39 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a584937653a62198409740914061a5a27321738073a65391439043635297314031327084a743a787a3527391436372a3715371437170313270) = box27686_31_gram2814_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a584937653a62198409740914061a5a27321738073a65391439043635297314031327084a743a787a3527391436372a3715371437170313270 box27686_31_gram2814_run0_eq (box27686_31_gram2814_run32_eq)

private def box27686_31_gram2814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2814_run32 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2814_left : Option (Grid 12) := box27686_31_gram2814_leftRows.map Grid.ofRows
private theorem box27686_31_gram2814_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2814_run32 0 0 1 10 (136869301531349) false = box27686_31_gram2814_left := by decide +kernel

private def box27686_31_gram2814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2814_run32 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2814_right : Option (Grid 12) := box27686_31_gram2814_rightRows.map Grid.ofRows
private theorem box27686_31_gram2814_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2814_run32 0 0 1 10 (136869301531349) true = box27686_31_gram2814_right := by decide +kernel

private def box27686_31_gram2815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2814_left.bind (run row27686Orientation.signs 26 0x96b898b696718621984086b961a584938193987382738073914396718471a6217621984084a743a761a587a382a1a471a371a621))).map Grid.toRows)
private def box27686_31_gram2815_run0 : Option (Grid 12) := box27686_31_gram2815_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2815_run0_eq : (box27686_31_gram2814_left.bind (run row27686Orientation.signs 26 0x96b898b696718621984086b961a584938193987382738073914396718471a6217621984084a743a761a587a382a1a471a371a621)) = box27686_31_gram2815_run0 := by decide +kernel

private theorem box27686_31_gram2815_run : box27686_31_gram2814_left.bind (run row27686Orientation.signs 26 0x96b898b696718621984086b961a584938193987382738073914396718471a6217621984084a743a761a587a382a1a471a371a621) = box27686_31_gram2815_run0 :=
  box27686_31_gram2815_run0_eq

def box27686_31_gram2815 : Tree 12 := .close 26 0x96b898b696718621984086b961a584938193987382738073914396718471a6217621984084a743a761a587a382a1a471a371a621
private theorem box27686_31_gram2815_checked : box27686_31_gram2815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2814_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2815_run (by decide +kernel)

private def box27686_31_gram2816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2814_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3a382873296718261862186b996b898b661a5819398738273807396719731a621862176219740914086b961a587a3a27382738173914390439671a3414031a6217621984084a743a761a587a3a273807387a182a1a471a371a621))).map Grid.toRows)
private def box27686_31_gram2816_run0 : Option (Grid 12) := box27686_31_gram2816_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2816_run0_eq : (box27686_31_gram2814_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3a382873296718261862186b996b898b661a5819398738273807396719731a621862176219740914086b961a587a3a27382738173914390439671a3414031a6217621984084a743a761a587a3a273807387a182a1a471a371a621)) = box27686_31_gram2816_run0 := by decide +kernel

private def box27686_31_gram2816_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2816_run0.bind (run row27686Orientation.signs 17 0x409884a798b687a3a382873296718261862186b996b898b661a58193987382738073))).map Grid.toRows)
private def box27686_31_gram2816_run32 : Option (Grid 12) := box27686_31_gram2816_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2816_run32_eq : (box27686_31_gram2816_run0.bind (run row27686Orientation.signs 17 0x409884a798b687a3a382873296718261862186b996b898b661a58193987382738073)) = box27686_31_gram2816_run32 := by decide +kernel

private theorem box27686_31_gram2816_run : box27686_31_gram2814_right.bind (run row27686Orientation.signs 49 0x409884a798b687a3a382873296718261862186b996b898b661a5819398738273807396719731a621862176219740914086b961a587a3a27382738173914390439671a3414031a6217621984084a743a761a587a3a273807387a182a1a471a371a621) = box27686_31_gram2816_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x409884a798b687a3a382873296718261862186b996b898b661a5819398738273807396719731a621862176219740914086b961a587a3a27382738173914390439671a3414031a6217621984084a743a761a587a3a273807387a182a1a471a371a621 box27686_31_gram2816_run0_eq (box27686_31_gram2816_run32_eq)

def box27686_31_gram2816 : Tree 12 := .close 49 0x409884a798b687a3a382873296718261862186b996b898b661a5819398738273807396719731a621862176219740914086b961a587a3a27382738173914390439671a3414031a6217621984084a743a761a587a3a273807387a182a1a471a371a621
private theorem box27686_31_gram2816_checked : box27686_31_gram2816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2814_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2816_run (by decide +kernel)

def box27686_31_gram2814 : Tree 12 := .split 39 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a584937653a62198409740914061a5a27321738073a65391439043635297314031327084a743a787a3527391436372a3715371437170313270 1 10 (136869301531349) box27686_31_gram2815 box27686_31_gram2816
private theorem box27686_31_gram2814_checked : box27686_31_gram2814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2813_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2814_run box27686_31_gram2814_left_eq box27686_31_gram2814_right_eq box27686_31_gram2815_checked box27686_31_gram2816_checked

private def box27686_31_gram2817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2813_right.bind (run row27686Orientation.signs 32 0x61a5a6216175762161a576a2a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a58493a6536352974198409740a27352732173807391439043974150314031327084a743a787a3507391436372a371537170313270))).map Grid.toRows)
private def box27686_31_gram2817_run0 : Option (Grid 12) := box27686_31_gram2817_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2817_run0_eq : (box27686_31_gram2813_right.bind (run row27686Orientation.signs 32 0x61a5a6216175762161a576a2a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a58493a6536352974198409740a27352732173807391439043974150314031327084a743a787a3507391436372a371537170313270)) = box27686_31_gram2817_run0 := by decide +kernel

private def box27686_31_gram2817_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2817_run0.bind (run row27686Orientation.signs 14 0x61a5a6216175762161a576a2a62161a5a62161a5a62161a5a62161a5))).map Grid.toRows)
private def box27686_31_gram2817_run32 : Option (Grid 12) := box27686_31_gram2817_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2817_run32_eq : (box27686_31_gram2817_run0.bind (run row27686Orientation.signs 14 0x61a5a6216175762161a576a2a62161a5a62161a5a62161a5a62161a5)) = box27686_31_gram2817_run32 := by decide +kernel

private theorem box27686_31_gram2817_run : box27686_31_gram2813_right.bind (run row27686Orientation.signs 46 0x61a5a6216175762161a576a2a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a58493a6536352974198409740a27352732173807391439043974150314031327084a743a787a3507391436372a371537170313270) = box27686_31_gram2817_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x61a5a6216175762161a576a2a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a58493a6536352974198409740a27352732173807391439043974150314031327084a743a787a3507391436372a371537170313270 box27686_31_gram2817_run0_eq (box27686_31_gram2817_run32_eq)

private def box27686_31_gram2817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2817_run32 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2817_left : Option (Grid 12) := box27686_31_gram2817_leftRows.map Grid.ofRows
private theorem box27686_31_gram2817_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2817_run32 0 0 1 10 (136869301531349) false = box27686_31_gram2817_left := by decide +kernel

private def box27686_31_gram2817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2817_run32 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2817_right : Option (Grid 12) := box27686_31_gram2817_rightRows.map Grid.ofRows
private theorem box27686_31_gram2817_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2817_run32 0 0 1 10 (136869301531349) true = box27686_31_gram2817_right := by decide +kernel

private def box27686_31_gram2818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2817_left.bind (run row27686Orientation.signs 27 0x96b898b69671974186217621984086b961a584938193987382738073914396718471a621984084a743a761a587a382a1a471a371a621))).map Grid.toRows)
private def box27686_31_gram2818_run0 : Option (Grid 12) := box27686_31_gram2818_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2818_run0_eq : (box27686_31_gram2817_left.bind (run row27686Orientation.signs 27 0x96b898b69671974186217621984086b961a584938193987382738073914396718471a621984084a743a761a587a382a1a471a371a621)) = box27686_31_gram2818_run0 := by decide +kernel

private theorem box27686_31_gram2818_run : box27686_31_gram2817_left.bind (run row27686Orientation.signs 27 0x96b898b69671974186217621984086b961a584938193987382738073914396718471a621984084a743a761a587a382a1a471a371a621) = box27686_31_gram2818_run0 :=
  box27686_31_gram2818_run0_eq

def box27686_31_gram2818 : Tree 12 := .close 27 0x96b898b69671974186217621984086b961a584938193987382738073914396718471a621984084a743a761a587a382a1a471a371a621
private theorem box27686_31_gram2818_checked : box27686_31_gram2818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2817_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2818_run (by decide +kernel)

private def box27686_31_gram2819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2817_right.bind (run row27686Orientation.signs 32 0x8162826186b996b898b661a58193987396719741a62186217621974086b961a58193987382739143904396714031a6217621984084a743a7617587a380a3a27387a175a182a1a471a371a0517621))).map Grid.toRows)
private def box27686_31_gram2819_run0 : Option (Grid 12) := box27686_31_gram2819_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2819_run0_eq : (box27686_31_gram2817_right.bind (run row27686Orientation.signs 32 0x8162826186b996b898b661a58193987396719741a62186217621974086b961a58193987382739143904396714031a6217621984084a743a7617587a380a3a27387a175a182a1a471a371a0517621)) = box27686_31_gram2819_run0 := by decide +kernel

private def box27686_31_gram2819_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2819_run0.bind (run row27686Orientation.signs 7 0x8162826186b996b898b661a58193))).map Grid.toRows)
private def box27686_31_gram2819_run32 : Option (Grid 12) := box27686_31_gram2819_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2819_run32_eq : (box27686_31_gram2819_run0.bind (run row27686Orientation.signs 7 0x8162826186b996b898b661a58193)) = box27686_31_gram2819_run32 := by decide +kernel

private theorem box27686_31_gram2819_run : box27686_31_gram2817_right.bind (run row27686Orientation.signs 39 0x8162826186b996b898b661a58193987396719741a62186217621974086b961a58193987382739143904396714031a6217621984084a743a7617587a380a3a27387a175a182a1a471a371a0517621) = box27686_31_gram2819_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x8162826186b996b898b661a58193987396719741a62186217621974086b961a58193987382739143904396714031a6217621984084a743a7617587a380a3a27387a175a182a1a471a371a0517621 box27686_31_gram2819_run0_eq (box27686_31_gram2819_run32_eq)

def box27686_31_gram2819 : Tree 12 := .close 39 0x8162826186b996b898b661a58193987396719741a62186217621974086b961a58193987382739143904396714031a6217621984084a743a7617587a380a3a27387a175a182a1a471a371a0517621
private theorem box27686_31_gram2819_checked : box27686_31_gram2819.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2817_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2819_run (by decide +kernel)

def box27686_31_gram2817 : Tree 12 := .split 46 0x61a5a6216175762161a576a2a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a58493a6536352974198409740a27352732173807391439043974150314031327084a743a787a3507391436372a371537170313270 1 10 (136869301531349) box27686_31_gram2818 box27686_31_gram2819
private theorem box27686_31_gram2817_checked : box27686_31_gram2817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2813_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2817_run box27686_31_gram2817_left_eq box27686_31_gram2817_right_eq box27686_31_gram2818_checked box27686_31_gram2819_checked

def box27686_31_gram2813 : Tree 12 := .split 5 0x43a775a1a471a3717031 3 7 (51527598439919) box27686_31_gram2814 box27686_31_gram2817
private theorem box27686_31_gram2813_checked : box27686_31_gram2813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2812_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2813_run box27686_31_gram2813_left_eq box27686_31_gram2813_right_eq box27686_31_gram2814_checked box27686_31_gram2817_checked

private def box27686_31_gram2820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2812_right.bind (run row27686Orientation.signs 7 0x6372327043a775a1a471a3717031))).map Grid.toRows)
private def box27686_31_gram2820_run0 : Option (Grid 12) := box27686_31_gram2820_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2820_run0_eq : (box27686_31_gram2812_right.bind (run row27686Orientation.signs 7 0x6372327043a775a1a471a3717031)) = box27686_31_gram2820_run0 := by decide +kernel

private theorem box27686_31_gram2820_run : box27686_31_gram2812_right.bind (run row27686Orientation.signs 7 0x6372327043a775a1a471a3717031) = box27686_31_gram2820_run0 :=
  box27686_31_gram2820_run0_eq

private def box27686_31_gram2820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2820_run0 0 0 3 7 (51527598439919) false).map Grid.toRows)
private def box27686_31_gram2820_left : Option (Grid 12) := box27686_31_gram2820_leftRows.map Grid.ofRows
private theorem box27686_31_gram2820_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2820_run0 0 0 3 7 (51527598439919) false = box27686_31_gram2820_left := by decide +kernel

private def box27686_31_gram2820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2820_run0 0 0 3 7 (51527598439919) true).map Grid.toRows)
private def box27686_31_gram2820_right : Option (Grid 12) := box27686_31_gram2820_rightRows.map Grid.ofRows
private theorem box27686_31_gram2820_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2820_run0 0 0 3 7 (51527598439919) true = box27686_31_gram2820_right := by decide +kernel

private def box27686_31_gram2821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2820_left.bind (run row27686Orientation.signs 26 0x61a5a621327061a5a2732173705132705073a65376539043635270519731503140313270527350739143a3715371437170313270))).map Grid.toRows)
private def box27686_31_gram2821_run0 : Option (Grid 12) := box27686_31_gram2821_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2821_run0_eq : (box27686_31_gram2820_left.bind (run row27686Orientation.signs 26 0x61a5a621327061a5a2732173705132705073a65376539043635270519731503140313270527350739143a3715371437170313270)) = box27686_31_gram2821_run0 := by decide +kernel

private theorem box27686_31_gram2821_run : box27686_31_gram2820_left.bind (run row27686Orientation.signs 26 0x61a5a621327061a5a2732173705132705073a65376539043635270519731503140313270527350739143a3715371437170313270) = box27686_31_gram2821_run0 :=
  box27686_31_gram2821_run0_eq

private def box27686_31_gram2821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2821_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2821_left : Option (Grid 12) := box27686_31_gram2821_leftRows.map Grid.ofRows
private theorem box27686_31_gram2821_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2821_run0 0 0 1 10 (136869301531349) false = box27686_31_gram2821_left := by decide +kernel

private def box27686_31_gram2821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2821_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2821_right : Option (Grid 12) := box27686_31_gram2821_rightRows.map Grid.ofRows
private theorem box27686_31_gram2821_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2821_run0 0 0 1 10 (136869301531349) true = box27686_31_gram2821_right := by decide +kernel

private def box27686_31_gram2822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2821_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671973186217621984086b961a5827381738073914390439671847170514031a6217621984084a743a7617587a380a3a273a073807387a175a182a1a471a3717621))).map Grid.toRows)
private def box27686_31_gram2822_run0 : Option (Grid 12) := box27686_31_gram2822_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2822_run0_eq : (box27686_31_gram2821_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671973186217621984086b961a5827381738073914390439671847170514031a6217621984084a743a7617587a380a3a273a073807387a175a182a1a471a3717621)) = box27686_31_gram2822_run0 := by decide +kernel

private def box27686_31_gram2822_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2822_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69671))).map Grid.toRows)
private def box27686_31_gram2822_run32 : Option (Grid 12) := box27686_31_gram2822_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2822_run32_eq : (box27686_31_gram2822_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69671)) = box27686_31_gram2822_run32 := by decide +kernel

private theorem box27686_31_gram2822_run : box27686_31_gram2821_left.bind (run row27686Orientation.signs 36 0x86b996b898b69671973186217621984086b961a5827381738073914390439671847170514031a6217621984084a743a7617587a380a3a273a073807387a175a182a1a471a3717621) = box27686_31_gram2822_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b69671973186217621984086b961a5827381738073914390439671847170514031a6217621984084a743a7617587a380a3a273a073807387a175a182a1a471a3717621 box27686_31_gram2822_run0_eq (box27686_31_gram2822_run32_eq)

def box27686_31_gram2822 : Tree 12 := .close 36 0x86b996b898b69671973186217621984086b961a5827381738073914390439671847170514031a6217621984084a743a7617587a380a3a273a073807387a175a182a1a471a3717621
private theorem box27686_31_gram2822_checked : box27686_31_gram2822.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2821_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2822_run (by decide +kernel)

private def box27686_31_gram2823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2821_right.bind (run row27686Orientation.signs 32 0x86b998b69671862186b998b661a59671a6218621762186b998b661a5a2738273217332a086b998b6a2739671a6218621762132a086b961a5a273827382a19671a62176218173217387a132a0984084a761a5a2738173807387a1a62132a061a5a27381732173a0517051973150319143904387a153714031a62132a043a761a587a3a273a07375a1a471a371a051a621))).map Grid.toRows)
private def box27686_31_gram2823_run0 : Option (Grid 12) := box27686_31_gram2823_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2823_run0_eq : (box27686_31_gram2821_right.bind (run row27686Orientation.signs 32 0x86b998b69671862186b998b661a59671a6218621762186b998b661a5a2738273217332a086b998b6a2739671a6218621762132a086b961a5a273827382a19671a62176218173217387a132a0984084a761a5a2738173807387a1a62132a061a5a27381732173a0517051973150319143904387a153714031a62132a043a761a587a3a273a07375a1a471a371a051a621)) = box27686_31_gram2823_run0 := by decide +kernel

private def box27686_31_gram2823_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2823_run0.bind (run row27686Orientation.signs 32 0x86b998b69671862186b998b661a59671a6218621762186b998b661a5a2738273217332a086b998b6a2739671a6218621762132a086b961a5a273827382a19671a62176218173217387a132a0984084a7))).map Grid.toRows)
private def box27686_31_gram2823_run32 : Option (Grid 12) := box27686_31_gram2823_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2823_run32_eq : (box27686_31_gram2823_run0.bind (run row27686Orientation.signs 32 0x86b998b69671862186b998b661a59671a6218621762186b998b661a5a2738273217332a086b998b6a2739671a6218621762132a086b961a5a273827382a19671a62176218173217387a132a0984084a7)) = box27686_31_gram2823_run32 := by decide +kernel

private def box27686_31_gram2823_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2823_run32.bind (run row27686Orientation.signs 8 0x86b998b69671862186b998b661a59671))).map Grid.toRows)
private def box27686_31_gram2823_run64 : Option (Grid 12) := box27686_31_gram2823_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2823_run64_eq : (box27686_31_gram2823_run32.bind (run row27686Orientation.signs 8 0x86b998b69671862186b998b661a59671)) = box27686_31_gram2823_run64 := by decide +kernel

private theorem box27686_31_gram2823_run : box27686_31_gram2821_right.bind (run row27686Orientation.signs 72 0x86b998b69671862186b998b661a59671a6218621762186b998b661a5a2738273217332a086b998b6a2739671a6218621762132a086b961a5a273827382a19671a62176218173217387a132a0984084a761a5a2738173807387a1a62132a061a5a27381732173a0517051973150319143904387a153714031a62132a043a761a587a3a273a07375a1a471a371a051a621) = box27686_31_gram2823_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x86b998b69671862186b998b661a59671a6218621762186b998b661a5a2738273217332a086b998b6a2739671a6218621762132a086b961a5a273827382a19671a62176218173217387a132a0984084a761a5a2738173807387a1a62132a061a5a27381732173a0517051973150319143904387a153714031a62132a043a761a587a3a273a07375a1a471a371a051a621 box27686_31_gram2823_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x86b998b69671862186b998b661a59671a6218621762186b998b661a5a2738273217332a086b998b6a2739671a6218621762132a086b961a5a273827382a19671a62176218173217387a132a0984084a7 box27686_31_gram2823_run32_eq (box27686_31_gram2823_run64_eq))

private def box27686_31_gram2823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2823_run64 0 0 1 7 (-57611850238481) false).map Grid.toRows)
private def box27686_31_gram2823_left : Option (Grid 12) := box27686_31_gram2823_leftRows.map Grid.ofRows
private theorem box27686_31_gram2823_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2823_run64 0 0 1 7 (-57611850238481) false = box27686_31_gram2823_left := by decide +kernel

private def box27686_31_gram2823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2823_run64 0 0 1 7 (-57611850238481) true).map Grid.toRows)
private def box27686_31_gram2823_right : Option (Grid 12) := box27686_31_gram2823_rightRows.map Grid.ofRows
private theorem box27686_31_gram2823_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2823_run64 0 0 1 7 (-57611850238481) true = box27686_31_gram2823_right := by decide +kernel

private def box27686_31_gram2824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2823_left.bind (run row27686Orientation.signs 31 0x61b8b19898b6867585a3b193819398738573914396718571537197317621984086b984a743a781a798b687a32173914375a19671a471a371437197317621))).map Grid.toRows)
private def box27686_31_gram2824_run0 : Option (Grid 12) := box27686_31_gram2824_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2824_run0_eq : (box27686_31_gram2823_left.bind (run row27686Orientation.signs 31 0x61b8b19898b6867585a3b193819398738573914396718571537197317621984086b984a743a781a798b687a32173914375a19671a471a371437197317621)) = box27686_31_gram2824_run0 := by decide +kernel

private theorem box27686_31_gram2824_run : box27686_31_gram2823_left.bind (run row27686Orientation.signs 31 0x61b8b19898b6867585a3b193819398738573914396718571537197317621984086b984a743a781a798b687a32173914375a19671a471a371437197317621) = box27686_31_gram2824_run0 :=
  box27686_31_gram2824_run0_eq

def box27686_31_gram2824 : Tree 12 := .close 31 0x61b8b19898b6867585a3b193819398738573914396718571537197317621984086b984a743a781a798b687a32173914375a19671a471a371437197317621
private theorem box27686_31_gram2824_checked : box27686_31_gram2824.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2823_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2824_run (by decide +kernel)

private def box27686_31_gram2825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2823_right.bind (run row27686Orientation.signs 20 0x96b898b69873967186719731984086b984a781a798b6617587a3914387a175a19671a37143717621))).map Grid.toRows)
private def box27686_31_gram2825_run0 : Option (Grid 12) := box27686_31_gram2825_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2825_run0_eq : (box27686_31_gram2823_right.bind (run row27686Orientation.signs 20 0x96b898b69873967186719731984086b984a781a798b6617587a3914387a175a19671a37143717621)) = box27686_31_gram2825_run0 := by decide +kernel

private theorem box27686_31_gram2825_run : box27686_31_gram2823_right.bind (run row27686Orientation.signs 20 0x96b898b69873967186719731984086b984a781a798b6617587a3914387a175a19671a37143717621) = box27686_31_gram2825_run0 :=
  box27686_31_gram2825_run0_eq

def box27686_31_gram2825 : Tree 12 := .close 20 0x96b898b69873967186719731984086b984a781a798b6617587a3914387a175a19671a37143717621
private theorem box27686_31_gram2825_checked : box27686_31_gram2825.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2823_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2825_run (by decide +kernel)

def box27686_31_gram2823 : Tree 12 := .split 72 0x86b998b69671862186b998b661a59671a6218621762186b998b661a5a2738273217332a086b998b6a2739671a6218621762132a086b961a5a273827382a19671a62176218173217387a132a0984084a761a5a2738173807387a1a62132a061a5a27381732173a0517051973150319143904387a153714031a62132a043a761a587a3a273a07375a1a471a371a051a621 1 7 (-57611850238481) box27686_31_gram2824 box27686_31_gram2825
private theorem box27686_31_gram2823_checked : box27686_31_gram2823.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2821_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2823_run box27686_31_gram2823_left_eq box27686_31_gram2823_right_eq box27686_31_gram2824_checked box27686_31_gram2825_checked

def box27686_31_gram2821 : Tree 12 := .split 26 0x61a5a621327061a5a2732173705132705073a65376539043635270519731503140313270527350739143a3715371437170313270 1 10 (136869301531349) box27686_31_gram2822 box27686_31_gram2823
private theorem box27686_31_gram2821_checked : box27686_31_gram2821.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2820_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2821_run box27686_31_gram2821_left_eq box27686_31_gram2821_right_eq box27686_31_gram2822_checked box27686_31_gram2823_checked

private def box27686_31_gram2826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2820_right.bind (run row27686Orientation.signs 21 0x76216175762121739731327061a5a65376539143635270515031403152735073a3715371437170313270))).map Grid.toRows)
private def box27686_31_gram2826_run0 : Option (Grid 12) := box27686_31_gram2826_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2826_run0_eq : (box27686_31_gram2820_right.bind (run row27686Orientation.signs 21 0x76216175762121739731327061a5a65376539143635270515031403152735073a3715371437170313270)) = box27686_31_gram2826_run0 := by decide +kernel

private theorem box27686_31_gram2826_run : box27686_31_gram2820_right.bind (run row27686Orientation.signs 21 0x76216175762121739731327061a5a65376539143635270515031403152735073a3715371437170313270) = box27686_31_gram2826_run0 :=
  box27686_31_gram2826_run0_eq

private def box27686_31_gram2826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2826_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2826_left : Option (Grid 12) := box27686_31_gram2826_leftRows.map Grid.ofRows
private theorem box27686_31_gram2826_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2826_run0 0 0 1 10 (136869301531349) false = box27686_31_gram2826_left := by decide +kernel

private def box27686_31_gram2826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2826_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2826_right : Option (Grid 12) := box27686_31_gram2826_rightRows.map Grid.ofRows
private theorem box27686_31_gram2826_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2826_run0 0 0 1 10 (136869301531349) true = box27686_31_gram2826_right := by decide +kernel

private def box27686_31_gram2827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2826_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671973186217621984086b961a582738173807391439043967184714031a621984084a743a7617587a380a3a273a073807387a175a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram2827_run0 : Option (Grid 12) := box27686_31_gram2827_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2827_run0_eq : (box27686_31_gram2826_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671973186217621984086b961a582738173807391439043967184714031a621984084a743a7617587a380a3a273a073807387a175a182a1a471a371)) = box27686_31_gram2827_run0 := by decide +kernel

private def box27686_31_gram2827_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2827_run0.bind (run row27686Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box27686_31_gram2827_run32 : Option (Grid 12) := box27686_31_gram2827_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2827_run32_eq : (box27686_31_gram2827_run0.bind (run row27686Orientation.signs 1 0x86b9)) = box27686_31_gram2827_run32 := by decide +kernel

private theorem box27686_31_gram2827_run : box27686_31_gram2826_left.bind (run row27686Orientation.signs 33 0x86b996b898b69671973186217621984086b961a582738173807391439043967184714031a621984084a743a7617587a380a3a273a073807387a175a182a1a471a371) = box27686_31_gram2827_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x86b996b898b69671973186217621984086b961a582738173807391439043967184714031a621984084a743a7617587a380a3a273a073807387a175a182a1a471a371 box27686_31_gram2827_run0_eq (box27686_31_gram2827_run32_eq)

def box27686_31_gram2827 : Tree 12 := .close 33 0x86b996b898b69671973186217621984086b961a582738173807391439043967184714031a621984084a743a7617587a380a3a273a073807387a175a182a1a471a371
private theorem box27686_31_gram2827_checked : box27686_31_gram2827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2826_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2827_run (by decide +kernel)

private def box27686_31_gram2828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2826_right.bind (run row27686Orientation.signs 31 0x61a5a62161a5a621a273217332a0a27332a0984084a761a5807387a1a05170515031a6218173914390435371403143a7617587a3a27387a175a1a471a371))).map Grid.toRows)
private def box27686_31_gram2828_run0 : Option (Grid 12) := box27686_31_gram2828_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2828_run0_eq : (box27686_31_gram2826_right.bind (run row27686Orientation.signs 31 0x61a5a62161a5a621a273217332a0a27332a0984084a761a5807387a1a05170515031a6218173914390435371403143a7617587a3a27387a175a1a471a371)) = box27686_31_gram2828_run0 := by decide +kernel

private theorem box27686_31_gram2828_run : box27686_31_gram2826_right.bind (run row27686Orientation.signs 31 0x61a5a62161a5a621a273217332a0a27332a0984084a761a5807387a1a05170515031a6218173914390435371403143a7617587a3a27387a175a1a471a371) = box27686_31_gram2828_run0 :=
  box27686_31_gram2828_run0_eq

private def box27686_31_gram2828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2828_run0 0 0 1 7 (-57611850238481) false).map Grid.toRows)
private def box27686_31_gram2828_left : Option (Grid 12) := box27686_31_gram2828_leftRows.map Grid.ofRows
private theorem box27686_31_gram2828_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2828_run0 0 0 1 7 (-57611850238481) false = box27686_31_gram2828_left := by decide +kernel

private def box27686_31_gram2828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2828_run0 0 0 1 7 (-57611850238481) true).map Grid.toRows)
private def box27686_31_gram2828_right : Option (Grid 12) := box27686_31_gram2828_rightRows.map Grid.ofRows
private theorem box27686_31_gram2828_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2828_run0 0 0 1 7 (-57611850238481) true = box27686_31_gram2828_right := by decide +kernel

private def box27686_31_gram2829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2828_left.bind (run row27686Orientation.signs 25 0x96b898b6867585739843967185718471537197317621984086b984a743a7617587a32173914375a19671a371437197317621))).map Grid.toRows)
private def box27686_31_gram2829_run0 : Option (Grid 12) := box27686_31_gram2829_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2829_run0_eq : (box27686_31_gram2828_left.bind (run row27686Orientation.signs 25 0x96b898b6867585739843967185718471537197317621984086b984a743a7617587a32173914375a19671a371437197317621)) = box27686_31_gram2829_run0 := by decide +kernel

private theorem box27686_31_gram2829_run : box27686_31_gram2828_left.bind (run row27686Orientation.signs 25 0x96b898b6867585739843967185718471537197317621984086b984a743a7617587a32173914375a19671a371437197317621) = box27686_31_gram2829_run0 :=
  box27686_31_gram2829_run0_eq

def box27686_31_gram2829 : Tree 12 := .close 25 0x96b898b6867585739843967185718471537197317621984086b984a743a7617587a32173914375a19671a371437197317621
private theorem box27686_31_gram2829_checked : box27686_31_gram2829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2828_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2829_run (by decide +kernel)

private def box27686_31_gram2830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2828_right.bind (run row27686Orientation.signs 26 0x63b996b8b39898b66375987396718671537197317621984086b984a781a7617587a32173914387a175a19671a371437197317621))).map Grid.toRows)
private def box27686_31_gram2830_run0 : Option (Grid 12) := box27686_31_gram2830_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2830_run0_eq : (box27686_31_gram2828_right.bind (run row27686Orientation.signs 26 0x63b996b8b39898b66375987396718671537197317621984086b984a781a7617587a32173914387a175a19671a371437197317621)) = box27686_31_gram2830_run0 := by decide +kernel

private theorem box27686_31_gram2830_run : box27686_31_gram2828_right.bind (run row27686Orientation.signs 26 0x63b996b8b39898b66375987396718671537197317621984086b984a781a7617587a32173914387a175a19671a371437197317621) = box27686_31_gram2830_run0 :=
  box27686_31_gram2830_run0_eq

def box27686_31_gram2830 : Tree 12 := .close 26 0x63b996b8b39898b66375987396718671537197317621984086b984a781a7617587a32173914387a175a19671a371437197317621
private theorem box27686_31_gram2830_checked : box27686_31_gram2830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2828_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2830_run (by decide +kernel)

def box27686_31_gram2828 : Tree 12 := .split 31 0x61a5a62161a5a621a273217332a0a27332a0984084a761a5807387a1a05170515031a6218173914390435371403143a7617587a3a27387a175a1a471a371 1 7 (-57611850238481) box27686_31_gram2829 box27686_31_gram2830
private theorem box27686_31_gram2828_checked : box27686_31_gram2828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2826_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2828_run box27686_31_gram2828_left_eq box27686_31_gram2828_right_eq box27686_31_gram2829_checked box27686_31_gram2830_checked

def box27686_31_gram2826 : Tree 12 := .split 21 0x76216175762121739731327061a5a65376539143635270515031403152735073a3715371437170313270 1 10 (136869301531349) box27686_31_gram2827 box27686_31_gram2828
private theorem box27686_31_gram2826_checked : box27686_31_gram2826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2820_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2826_run box27686_31_gram2826_left_eq box27686_31_gram2826_right_eq box27686_31_gram2827_checked box27686_31_gram2828_checked

def box27686_31_gram2820 : Tree 12 := .split 7 0x6372327043a775a1a471a3717031 3 7 (51527598439919) box27686_31_gram2821 box27686_31_gram2826
private theorem box27686_31_gram2820_checked : box27686_31_gram2820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2812_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2820_run box27686_31_gram2820_left_eq box27686_31_gram2820_right_eq box27686_31_gram2821_checked box27686_31_gram2826_checked

def box27686_31_gram2812 : Tree 12 := .split 0 0x0 1 7 (-63048999460579) box27686_31_gram2813 box27686_31_gram2820
theorem box27686_31_gram2812_checked : box27686_31_gram2812.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2802_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2812_run box27686_31_gram2812_left_eq box27686_31_gram2812_right_eq box27686_31_gram2813_checked box27686_31_gram2820_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
