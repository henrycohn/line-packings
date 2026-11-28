module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram2289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2288_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_27_gram2289_run0 : Option (Grid 12) := box27686_27_gram2289_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2289_run0_eq : (box27686_27_gram2288_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_27_gram2289_run0 := by decide +kernel

private theorem box27686_27_gram2289_run : box27686_27_gram2288_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_27_gram2289_run0 :=
  box27686_27_gram2289_run0_eq

private def box27686_27_gram2289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2289_run0 0 0 1 7 (-61789466856046) false).map Grid.toRows)
private def box27686_27_gram2289_left : Option (Grid 12) := box27686_27_gram2289_leftRows.map Grid.ofRows
private theorem box27686_27_gram2289_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2289_run0 0 0 1 7 (-61789466856046) false = box27686_27_gram2289_left := by decide +kernel

private def box27686_27_gram2289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2289_run0 0 0 1 7 (-61789466856046) true).map Grid.toRows)
private def box27686_27_gram2289_right : Option (Grid 12) := box27686_27_gram2289_rightRows.map Grid.ofRows
private theorem box27686_27_gram2289_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2289_run0 0 0 1 7 (-61789466856046) true = box27686_27_gram2289_right := by decide +kernel

private def box27686_27_gram2290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2289_left.bind (run row27686Orientation.signs 5 0x7653637275a1a4717031))).map Grid.toRows)
private def box27686_27_gram2290_run0 : Option (Grid 12) := box27686_27_gram2290_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2290_run0_eq : (box27686_27_gram2289_left.bind (run row27686Orientation.signs 5 0x7653637275a1a4717031)) = box27686_27_gram2290_run0 := by decide +kernel

private theorem box27686_27_gram2290_run : box27686_27_gram2289_left.bind (run row27686Orientation.signs 5 0x7653637275a1a4717031) = box27686_27_gram2290_run0 :=
  box27686_27_gram2290_run0_eq

private def box27686_27_gram2290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2290_run0 0 0 3 7 (61749709646715) false).map Grid.toRows)
private def box27686_27_gram2290_left : Option (Grid 12) := box27686_27_gram2290_leftRows.map Grid.ofRows
private theorem box27686_27_gram2290_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2290_run0 0 0 3 7 (61749709646715) false = box27686_27_gram2290_left := by decide +kernel

private def box27686_27_gram2290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2290_run0 0 0 3 7 (61749709646715) true).map Grid.toRows)
private def box27686_27_gram2290_right : Option (Grid 12) := box27686_27_gram2290_rightRows.map Grid.ofRows
private theorem box27686_27_gram2290_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2290_run0 0 0 3 7 (61749709646715) true = box27686_27_gram2290_right := by decide +kernel

private def box27686_27_gram2291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2290_left.bind (run row27686Orientation.signs 32 0x86b998b661a5a621862186b998b661a59671a6218621762186b998b661a59671a6218621762186b961a596718261a621762186b961a59671a62161a5a6216175762161a59731a6219840974061a5a273827321738073a653765391439043635297314031327084a743a787a352736372a371537170313270))).map Grid.toRows)
private def box27686_27_gram2291_run0 : Option (Grid 12) := box27686_27_gram2291_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2291_run0_eq : (box27686_27_gram2290_left.bind (run row27686Orientation.signs 32 0x86b998b661a5a621862186b998b661a59671a6218621762186b998b661a59671a6218621762186b961a596718261a621762186b961a59671a62161a5a6216175762161a59731a6219840974061a5a273827321738073a653765391439043635297314031327084a743a787a352736372a371537170313270)) = box27686_27_gram2291_run0 := by decide +kernel

private def box27686_27_gram2291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2291_run0.bind (run row27686Orientation.signs 28 0x86b998b661a5a621862186b998b661a59671a6218621762186b998b661a59671a6218621762186b961a596718261a621762186b961a59671))).map Grid.toRows)
private def box27686_27_gram2291_run32 : Option (Grid 12) := box27686_27_gram2291_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2291_run32_eq : (box27686_27_gram2291_run0.bind (run row27686Orientation.signs 28 0x86b998b661a5a621862186b998b661a59671a6218621762186b998b661a59671a6218621762186b961a596718261a621762186b961a59671)) = box27686_27_gram2291_run32 := by decide +kernel

private theorem box27686_27_gram2291_run : box27686_27_gram2290_left.bind (run row27686Orientation.signs 60 0x86b998b661a5a621862186b998b661a59671a6218621762186b998b661a59671a6218621762186b961a596718261a621762186b961a59671a62161a5a6216175762161a59731a6219840974061a5a273827321738073a653765391439043635297314031327084a743a787a352736372a371537170313270) = box27686_27_gram2291_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x86b998b661a5a621862186b998b661a59671a6218621762186b998b661a59671a6218621762186b961a596718261a621762186b961a59671a62161a5a6216175762161a59731a6219840974061a5a273827321738073a653765391439043635297314031327084a743a787a352736372a371537170313270 box27686_27_gram2291_run0_eq (box27686_27_gram2291_run32_eq)

private def box27686_27_gram2291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2291_run32 0 0 1 10 (146834082333351) false).map Grid.toRows)
private def box27686_27_gram2291_left : Option (Grid 12) := box27686_27_gram2291_leftRows.map Grid.ofRows
private theorem box27686_27_gram2291_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2291_run32 0 0 1 10 (146834082333351) false = box27686_27_gram2291_left := by decide +kernel

private def box27686_27_gram2291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2291_run32 0 0 1 10 (146834082333351) true).map Grid.toRows)
private def box27686_27_gram2291_right : Option (Grid 12) := box27686_27_gram2291_rightRows.map Grid.ofRows
private theorem box27686_27_gram2291_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2291_run32 0 0 1 10 (146834082333351) true = box27686_27_gram2291_right := by decide +kernel

private def box27686_27_gram2292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2291_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6819398739671973186217621974086b998b661a587a3b193819382739143904396718261a3414031a6218621984086b984a743a798b661a587a3a273807387a1a471a371a621))).map Grid.toRows)
private def box27686_27_gram2292_run0 : Option (Grid 12) := box27686_27_gram2292_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2292_run0_eq : (box27686_27_gram2291_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6819398739671973186217621974086b998b661a587a3b193819382739143904396718261a3414031a6218621984086b984a743a798b661a587a3a273807387a1a471a371a621)) = box27686_27_gram2292_run0 := by decide +kernel

private def box27686_27_gram2292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2292_run0.bind (run row27686Orientation.signs 6 0x61b8b19898b6819398739671))).map Grid.toRows)
private def box27686_27_gram2292_run32 : Option (Grid 12) := box27686_27_gram2292_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2292_run32_eq : (box27686_27_gram2292_run0.bind (run row27686Orientation.signs 6 0x61b8b19898b6819398739671)) = box27686_27_gram2292_run32 := by decide +kernel

private theorem box27686_27_gram2292_run : box27686_27_gram2291_left.bind (run row27686Orientation.signs 38 0x61b8b19898b6819398739671973186217621974086b998b661a587a3b193819382739143904396718261a3414031a6218621984086b984a743a798b661a587a3a273807387a1a471a371a621) = box27686_27_gram2292_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x61b8b19898b6819398739671973186217621974086b998b661a587a3b193819382739143904396718261a3414031a6218621984086b984a743a798b661a587a3a273807387a1a471a371a621 box27686_27_gram2292_run0_eq (box27686_27_gram2292_run32_eq)

def box27686_27_gram2292 : Tree 12 := .close 38 0x61b8b19898b6819398739671973186217621974086b998b661a587a3b193819382739143904396718261a3414031a6218621984086b984a743a798b661a587a3a273807387a1a471a371a621
private theorem box27686_27_gram2292_checked : box27686_27_gram2292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2291_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2292_run (by decide +kernel)

private def box27686_27_gram2293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2291_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a581939873827391438732967182619741a62186217621974086b943a798b661a587a38193a2738273914390439671a3414031a62186217621984086b984a743a798b661a587a3a273807387a19671a471a371a62186217621))).map Grid.toRows)
private def box27686_27_gram2293_run0 : Option (Grid 12) := box27686_27_gram2293_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2293_run0_eq : (box27686_27_gram2291_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a581939873827391438732967182619741a62186217621974086b943a798b661a587a38193a2738273914390439671a3414031a62186217621984086b984a743a798b661a587a3a273807387a19671a471a371a62186217621)) = box27686_27_gram2293_run0 := by decide +kernel

private def box27686_27_gram2293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2293_run0.bind (run row27686Orientation.signs 17 0x862186b996b898b661a581939873827391438732967182619741a621862176219740))).map Grid.toRows)
private def box27686_27_gram2293_run32 : Option (Grid 12) := box27686_27_gram2293_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2293_run32_eq : (box27686_27_gram2293_run0.bind (run row27686Orientation.signs 17 0x862186b996b898b661a581939873827391438732967182619741a621862176219740)) = box27686_27_gram2293_run32 := by decide +kernel

private theorem box27686_27_gram2293_run : box27686_27_gram2291_right.bind (run row27686Orientation.signs 49 0x862186b996b898b661a581939873827391438732967182619741a62186217621974086b943a798b661a587a38193a2738273914390439671a3414031a62186217621984086b984a743a798b661a587a3a273807387a19671a471a371a62186217621) = box27686_27_gram2293_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x862186b996b898b661a581939873827391438732967182619741a62186217621974086b943a798b661a587a38193a2738273914390439671a3414031a62186217621984086b984a743a798b661a587a3a273807387a19671a471a371a62186217621 box27686_27_gram2293_run0_eq (box27686_27_gram2293_run32_eq)

def box27686_27_gram2293 : Tree 12 := .close 49 0x862186b996b898b661a581939873827391438732967182619741a62186217621974086b943a798b661a587a38193a2738273914390439671a3414031a62186217621984086b984a743a798b661a587a3a273807387a19671a471a371a62186217621
private theorem box27686_27_gram2293_checked : box27686_27_gram2293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2291_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2293_run (by decide +kernel)

def box27686_27_gram2291 : Tree 12 := .split 60 0x86b998b661a5a621862186b998b661a59671a6218621762186b998b661a59671a6218621762186b961a596718261a621762186b961a59671a62161a5a6216175762161a59731a6219840974061a5a273827321738073a653765391439043635297314031327084a743a787a352736372a371537170313270 1 10 (146834082333351) box27686_27_gram2292 box27686_27_gram2293
private theorem box27686_27_gram2291_checked : box27686_27_gram2291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2290_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2291_run box27686_27_gram2291_left_eq box27686_27_gram2291_right_eq box27686_27_gram2292_checked box27686_27_gram2293_checked

private def box27686_27_gram2294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2290_right.bind (run row27686Orientation.signs 32 0x86b984a798b661a587a19671a6218621762186b961a5819396718261a621762186b961a59671a6216175762161757621984084a761a5a62161a5a621974061a5a273827321738073a65376539143904363524031327043a787a352736372a3715371973170313270))).map Grid.toRows)
private def box27686_27_gram2294_run0 : Option (Grid 12) := box27686_27_gram2294_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2294_run0_eq : (box27686_27_gram2290_right.bind (run row27686Orientation.signs 32 0x86b984a798b661a587a19671a6218621762186b961a5819396718261a621762186b961a59671a6216175762161757621984084a761a5a62161a5a621974061a5a273827321738073a65376539143904363524031327043a787a352736372a3715371973170313270)) = box27686_27_gram2294_run0 := by decide +kernel

private def box27686_27_gram2294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2294_run0.bind (run row27686Orientation.signs 20 0x86b984a798b661a587a19671a6218621762186b961a5819396718261a621762186b961a59671a621))).map Grid.toRows)
private def box27686_27_gram2294_run32 : Option (Grid 12) := box27686_27_gram2294_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2294_run32_eq : (box27686_27_gram2294_run0.bind (run row27686Orientation.signs 20 0x86b984a798b661a587a19671a6218621762186b961a5819396718261a621762186b961a59671a621)) = box27686_27_gram2294_run32 := by decide +kernel

private theorem box27686_27_gram2294_run : box27686_27_gram2290_right.bind (run row27686Orientation.signs 52 0x86b984a798b661a587a19671a6218621762186b961a5819396718261a621762186b961a59671a6216175762161757621984084a761a5a62161a5a621974061a5a273827321738073a65376539143904363524031327043a787a352736372a3715371973170313270) = box27686_27_gram2294_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x86b984a798b661a587a19671a6218621762186b961a5819396718261a621762186b961a59671a6216175762161757621984084a761a5a62161a5a621974061a5a273827321738073a65376539143904363524031327043a787a352736372a3715371973170313270 box27686_27_gram2294_run0_eq (box27686_27_gram2294_run32_eq)

private def box27686_27_gram2294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2294_run32 0 0 1 10 (146834082333351) false).map Grid.toRows)
private def box27686_27_gram2294_left : Option (Grid 12) := box27686_27_gram2294_leftRows.map Grid.ofRows
private theorem box27686_27_gram2294_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2294_run32 0 0 1 10 (146834082333351) false = box27686_27_gram2294_left := by decide +kernel

private def box27686_27_gram2294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2294_run32 0 0 1 10 (146834082333351) true).map Grid.toRows)
private def box27686_27_gram2294_right : Option (Grid 12) := box27686_27_gram2294_rightRows.map Grid.ofRows
private theorem box27686_27_gram2294_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2294_run32 0 0 1 10 (146834082333351) true = box27686_27_gram2294_right := by decide +kernel

private def box27686_27_gram2295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2294_left.bind (run row27686Orientation.signs 32 0x98b698739671974186217621974086b996b898b661a58193987382739143904387a1967182614031a62186217621984086b984a743a798b661a587a384938193a2739671a471a371a62186219840))).map Grid.toRows)
private def box27686_27_gram2295_run0 : Option (Grid 12) := box27686_27_gram2295_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2295_run0_eq : (box27686_27_gram2294_left.bind (run row27686Orientation.signs 32 0x98b698739671974186217621974086b996b898b661a58193987382739143904387a1967182614031a62186217621984086b984a743a798b661a587a384938193a2739671a471a371a62186219840)) = box27686_27_gram2295_run0 := by decide +kernel

private def box27686_27_gram2295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2295_run0.bind (run row27686Orientation.signs 7 0x98b6987396719741862176219740))).map Grid.toRows)
private def box27686_27_gram2295_run32 : Option (Grid 12) := box27686_27_gram2295_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2295_run32_eq : (box27686_27_gram2295_run0.bind (run row27686Orientation.signs 7 0x98b6987396719741862176219740)) = box27686_27_gram2295_run32 := by decide +kernel

private theorem box27686_27_gram2295_run : box27686_27_gram2294_left.bind (run row27686Orientation.signs 39 0x98b698739671974186217621974086b996b898b661a58193987382739143904387a1967182614031a62186217621984086b984a743a798b661a587a384938193a2739671a471a371a62186219840) = box27686_27_gram2295_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x98b698739671974186217621974086b996b898b661a58193987382739143904387a1967182614031a62186217621984086b984a743a798b661a587a384938193a2739671a471a371a62186219840 box27686_27_gram2295_run0_eq (box27686_27_gram2295_run32_eq)

def box27686_27_gram2295 : Tree 12 := .close 39 0x98b698739671974186217621974086b996b898b661a58193987382739143904387a1967182614031a62186217621984086b984a743a798b661a587a384938193a2739671a471a371a62186219840
private theorem box27686_27_gram2295_checked : box27686_27_gram2295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2294_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2295_run (by decide +kernel)

private def box27686_27_gram2296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2294_right.bind (run row27686Orientation.signs 32 0x869186b996b898b661a59671a621862176219840974086b998b661a58193827380739143904396714031a62186217621984086b984a743a798b661a587a3a273807387a19671a471a371a621))).map Grid.toRows)
private def box27686_27_gram2296_run0 : Option (Grid 12) := box27686_27_gram2296_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2296_run0_eq : (box27686_27_gram2294_right.bind (run row27686Orientation.signs 32 0x869186b996b898b661a59671a621862176219840974086b998b661a58193827380739143904396714031a62186217621984086b984a743a798b661a587a3a273807387a19671a471a371a621)) = box27686_27_gram2296_run0 := by decide +kernel

private def box27686_27_gram2296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2296_run0.bind (run row27686Orientation.signs 6 0x869186b996b898b661a59671))).map Grid.toRows)
private def box27686_27_gram2296_run32 : Option (Grid 12) := box27686_27_gram2296_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2296_run32_eq : (box27686_27_gram2296_run0.bind (run row27686Orientation.signs 6 0x869186b996b898b661a59671)) = box27686_27_gram2296_run32 := by decide +kernel

private theorem box27686_27_gram2296_run : box27686_27_gram2294_right.bind (run row27686Orientation.signs 38 0x869186b996b898b661a59671a621862176219840974086b998b661a58193827380739143904396714031a62186217621984086b984a743a798b661a587a3a273807387a19671a471a371a621) = box27686_27_gram2296_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x869186b996b898b661a59671a621862176219840974086b998b661a58193827380739143904396714031a62186217621984086b984a743a798b661a587a3a273807387a19671a471a371a621 box27686_27_gram2296_run0_eq (box27686_27_gram2296_run32_eq)

def box27686_27_gram2296 : Tree 12 := .close 38 0x869186b996b898b661a59671a621862176219840974086b998b661a58193827380739143904396714031a62186217621984086b984a743a798b661a587a3a273807387a19671a471a371a621
private theorem box27686_27_gram2296_checked : box27686_27_gram2296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2294_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2296_run (by decide +kernel)

def box27686_27_gram2294 : Tree 12 := .split 52 0x86b984a798b661a587a19671a6218621762186b961a5819396718261a621762186b961a59671a6216175762161757621984084a761a5a62161a5a621974061a5a273827321738073a65376539143904363524031327043a787a352736372a3715371973170313270 1 10 (146834082333351) box27686_27_gram2295 box27686_27_gram2296
private theorem box27686_27_gram2294_checked : box27686_27_gram2294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2290_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2294_run box27686_27_gram2294_left_eq box27686_27_gram2294_right_eq box27686_27_gram2295_checked box27686_27_gram2296_checked

def box27686_27_gram2290 : Tree 12 := .split 5 0x7653637275a1a4717031 3 7 (61749709646715) box27686_27_gram2291 box27686_27_gram2294
private theorem box27686_27_gram2290_checked : box27686_27_gram2290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2289_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2290_run box27686_27_gram2290_left_eq box27686_27_gram2290_right_eq box27686_27_gram2291_checked box27686_27_gram2294_checked

private def box27686_27_gram2297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2289_right.bind (run row27686Orientation.signs 8 0x5273507363725371327075a1a4717031))).map Grid.toRows)
private def box27686_27_gram2297_run0 : Option (Grid 12) := box27686_27_gram2297_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2297_run0_eq : (box27686_27_gram2289_right.bind (run row27686Orientation.signs 8 0x5273507363725371327075a1a4717031)) = box27686_27_gram2297_run0 := by decide +kernel

private theorem box27686_27_gram2297_run : box27686_27_gram2289_right.bind (run row27686Orientation.signs 8 0x5273507363725371327075a1a4717031) = box27686_27_gram2297_run0 :=
  box27686_27_gram2297_run0_eq

private def box27686_27_gram2297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2297_run0 0 0 3 7 (61749709646715) false).map Grid.toRows)
private def box27686_27_gram2297_left : Option (Grid 12) := box27686_27_gram2297_leftRows.map Grid.ofRows
private theorem box27686_27_gram2297_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2297_run0 0 0 3 7 (61749709646715) false = box27686_27_gram2297_left := by decide +kernel

private def box27686_27_gram2297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2297_run0 0 0 3 7 (61749709646715) true).map Grid.toRows)
private def box27686_27_gram2297_right : Option (Grid 12) := box27686_27_gram2297_rightRows.map Grid.ofRows
private theorem box27686_27_gram2297_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2297_run0 0 0 3 7 (61749709646715) true = box27686_27_gram2297_right := by decide +kernel

private def box27686_27_gram2298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2297_left.bind (run row27686Orientation.signs 32 0x61a5a621762161a582732173a62132a061a5a273a62132a061a5a27321739731a62132a0a2732173765391439043a051705150314031327043a761a587a3a653a0726352a371537143717031))).map Grid.toRows)
private def box27686_27_gram2298_run0 : Option (Grid 12) := box27686_27_gram2298_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2298_run0_eq : (box27686_27_gram2297_left.bind (run row27686Orientation.signs 32 0x61a5a621762161a582732173a62132a061a5a273a62132a061a5a27321739731a62132a0a2732173765391439043a051705150314031327043a761a587a3a653a0726352a371537143717031)) = box27686_27_gram2298_run0 := by decide +kernel

private def box27686_27_gram2298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2298_run0.bind (run row27686Orientation.signs 6 0x61a5a621762161a582732173))).map Grid.toRows)
private def box27686_27_gram2298_run32 : Option (Grid 12) := box27686_27_gram2298_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2298_run32_eq : (box27686_27_gram2298_run0.bind (run row27686Orientation.signs 6 0x61a5a621762161a582732173)) = box27686_27_gram2298_run32 := by decide +kernel

private theorem box27686_27_gram2298_run : box27686_27_gram2297_left.bind (run row27686Orientation.signs 38 0x61a5a621762161a582732173a62132a061a5a273a62132a061a5a27321739731a62132a0a2732173765391439043a051705150314031327043a761a587a3a653a0726352a371537143717031) = box27686_27_gram2298_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x61a5a621762161a582732173a62132a061a5a273a62132a061a5a27321739731a62132a0a2732173765391439043a051705150314031327043a761a587a3a653a0726352a371537143717031 box27686_27_gram2298_run0_eq (box27686_27_gram2298_run32_eq)

private def box27686_27_gram2298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2298_run32 0 0 1 10 (146834082333351) false).map Grid.toRows)
private def box27686_27_gram2298_left : Option (Grid 12) := box27686_27_gram2298_leftRows.map Grid.ofRows
private theorem box27686_27_gram2298_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2298_run32 0 0 1 10 (146834082333351) false = box27686_27_gram2298_left := by decide +kernel

private def box27686_27_gram2298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2298_run32 0 0 1 10 (146834082333351) true).map Grid.toRows)
private def box27686_27_gram2298_right : Option (Grid 12) := box27686_27_gram2298_rightRows.map Grid.ofRows
private theorem box27686_27_gram2298_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2298_run32 0 0 1 10 (146834082333351) true = box27686_27_gram2298_right := by decide +kernel

private def box27686_27_gram2299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2298_left.bind (run row27686Orientation.signs 32 0x81b6b17661a5b79497a3b193a983a6738173a6537653b792a382b16287327632826132a0a940984086b963b996b8b2a8b39884a798b6b29661a592a390a3a273827381732173ba928732967163718261a6218621762192a032a0a940984086b984a798b6b29661a592a390a3a27382738173217387a19671a05197315031a6218621762192a032a0a940984086b998b661a5a273827381732173807391439043967153714031a621862132a0984084a743a761a587a3a273807387a175a182a1a471a371a051a621))).map Grid.toRows)
private def box27686_27_gram2299_run0 : Option (Grid 12) := box27686_27_gram2299_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2299_run0_eq : (box27686_27_gram2298_left.bind (run row27686Orientation.signs 32 0x81b6b17661a5b79497a3b193a983a6738173a6537653b792a382b16287327632826132a0a940984086b963b996b8b2a8b39884a798b6b29661a592a390a3a273827381732173ba928732967163718261a6218621762192a032a0a940984086b984a798b6b29661a592a390a3a27382738173217387a19671a05197315031a6218621762192a032a0a940984086b998b661a5a273827381732173807391439043967153714031a621862132a0984084a743a761a587a3a273807387a175a182a1a471a371a051a621)) = box27686_27_gram2299_run0 := by decide +kernel

private def box27686_27_gram2299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2299_run0.bind (run row27686Orientation.signs 32 0x81b6b17661a5b79497a3b193a983a6738173a6537653b792a382b16287327632826132a0a940984086b963b996b8b2a8b39884a798b6b29661a592a390a3a273827381732173ba928732967163718261a6218621762192a032a0a940984086b984a798b6b29661a592a390a3a27382738173217387a19671a05197315031a6218621762192a032a0))).map Grid.toRows)
private def box27686_27_gram2299_run32 : Option (Grid 12) := box27686_27_gram2299_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2299_run32_eq : (box27686_27_gram2299_run0.bind (run row27686Orientation.signs 32 0x81b6b17661a5b79497a3b193a983a6738173a6537653b792a382b16287327632826132a0a940984086b963b996b8b2a8b39884a798b6b29661a592a390a3a273827381732173ba928732967163718261a6218621762192a032a0a940984086b984a798b6b29661a592a390a3a27382738173217387a19671a05197315031a6218621762192a032a0)) = box27686_27_gram2299_run32 := by decide +kernel

private def box27686_27_gram2299_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2299_run32.bind (run row27686Orientation.signs 32 0x81b6b17661a5b79497a3b193a983a6738173a6537653b792a382b16287327632826132a0a940984086b963b996b8b2a8b39884a798b6b29661a592a390a3a273827381732173ba92))).map Grid.toRows)
private def box27686_27_gram2299_run64 : Option (Grid 12) := box27686_27_gram2299_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2299_run64_eq : (box27686_27_gram2299_run32.bind (run row27686Orientation.signs 32 0x81b6b17661a5b79497a3b193a983a6738173a6537653b792a382b16287327632826132a0a940984086b963b996b8b2a8b39884a798b6b29661a592a390a3a273827381732173ba92)) = box27686_27_gram2299_run64 := by decide +kernel

private def box27686_27_gram2299_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2299_run64.bind (run row27686Orientation.signs 4 0x81b6b17661a5b794))).map Grid.toRows)
private def box27686_27_gram2299_run96 : Option (Grid 12) := box27686_27_gram2299_run96Rows.map Grid.ofRows
private theorem box27686_27_gram2299_run96_eq : (box27686_27_gram2299_run64.bind (run row27686Orientation.signs 4 0x81b6b17661a5b794)) = box27686_27_gram2299_run96 := by decide +kernel

private theorem box27686_27_gram2299_run : box27686_27_gram2298_left.bind (run row27686Orientation.signs 100 0x81b6b17661a5b79497a3b193a983a6738173a6537653b792a382b16287327632826132a0a940984086b963b996b8b2a8b39884a798b6b29661a592a390a3a273827381732173ba928732967163718261a6218621762192a032a0a940984086b984a798b6b29661a592a390a3a27382738173217387a19671a05197315031a6218621762192a032a0a940984086b998b661a5a273827381732173807391439043967153714031a621862132a0984084a743a761a587a3a273807387a175a182a1a471a371a051a621) = box27686_27_gram2299_run96 :=
  run_from_eq row27686Orientation.signs 32 68 0x81b6b17661a5b79497a3b193a983a6738173a6537653b792a382b16287327632826132a0a940984086b963b996b8b2a8b39884a798b6b29661a592a390a3a273827381732173ba928732967163718261a6218621762192a032a0a940984086b984a798b6b29661a592a390a3a27382738173217387a19671a05197315031a6218621762192a032a0a940984086b998b661a5a273827381732173807391439043967153714031a621862132a0984084a743a761a587a3a273807387a175a182a1a471a371a051a621 box27686_27_gram2299_run0_eq (run_from_eq row27686Orientation.signs 32 36 0x81b6b17661a5b79497a3b193a983a6738173a6537653b792a382b16287327632826132a0a940984086b963b996b8b2a8b39884a798b6b29661a592a390a3a273827381732173ba928732967163718261a6218621762192a032a0a940984086b984a798b6b29661a592a390a3a27382738173217387a19671a05197315031a6218621762192a032a0 box27686_27_gram2299_run32_eq (run_from_eq row27686Orientation.signs 32 4 0x81b6b17661a5b79497a3b193a983a6738173a6537653b792a382b16287327632826132a0a940984086b963b996b8b2a8b39884a798b6b29661a592a390a3a273827381732173ba92 box27686_27_gram2299_run64_eq (box27686_27_gram2299_run96_eq)))

def box27686_27_gram2299 : Tree 12 := .close 100 0x81b6b17661a5b79497a3b193a983a6738173a6537653b792a382b16287327632826132a0a940984086b963b996b8b2a8b39884a798b6b29661a592a390a3a273827381732173ba928732967163718261a6218621762192a032a0a940984086b984a798b6b29661a592a390a3a27382738173217387a19671a05197315031a6218621762192a032a0a940984086b998b661a5a273827381732173807391439043967153714031a621862132a0984084a743a761a587a3a273807387a175a182a1a471a371a051a621
private theorem box27686_27_gram2299_checked : box27686_27_gram2299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2298_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2299_run (by decide +kernel)

private def box27686_27_gram2300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2298_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696716371862186b996b898b661a5a62186217621984086b984a721a798b661a590a3a273827381732173807387a19671a621862132a0a940984084a721a761a587a3a2738173807387a182a1a471a371a051a621))).map Grid.toRows)
private def box27686_27_gram2300_run0 : Option (Grid 12) := box27686_27_gram2300_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2300_run0_eq : (box27686_27_gram2298_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696716371862186b996b898b661a5a62186217621984086b984a721a798b661a590a3a273827381732173807387a19671a621862132a0a940984084a721a761a587a3a2738173807387a182a1a471a371a051a621)) = box27686_27_gram2300_run0 := by decide +kernel

private def box27686_27_gram2300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2300_run0.bind (run row27686Orientation.signs 14 0x63b996b8b39898b696716371862186b996b898b661a5a62186217621))).map Grid.toRows)
private def box27686_27_gram2300_run32 : Option (Grid 12) := box27686_27_gram2300_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2300_run32_eq : (box27686_27_gram2300_run0.bind (run row27686Orientation.signs 14 0x63b996b8b39898b696716371862186b996b898b661a5a62186217621)) = box27686_27_gram2300_run32 := by decide +kernel

private theorem box27686_27_gram2300_run : box27686_27_gram2298_right.bind (run row27686Orientation.signs 46 0x63b996b8b39898b696716371862186b996b898b661a5a62186217621984086b984a721a798b661a590a3a273827381732173807387a19671a621862132a0a940984084a721a761a587a3a2738173807387a182a1a471a371a051a621) = box27686_27_gram2300_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x63b996b8b39898b696716371862186b996b898b661a5a62186217621984086b984a721a798b661a590a3a273827381732173807387a19671a621862132a0a940984084a721a761a587a3a2738173807387a182a1a471a371a051a621 box27686_27_gram2300_run0_eq (box27686_27_gram2300_run32_eq)

def box27686_27_gram2300 : Tree 12 := .close 46 0x63b996b8b39898b696716371862186b996b898b661a5a62186217621984086b984a721a798b661a590a3a273827381732173807387a19671a621862132a0a940984084a721a761a587a3a2738173807387a182a1a471a371a051a621
private theorem box27686_27_gram2300_checked : box27686_27_gram2300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2298_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2300_run (by decide +kernel)

def box27686_27_gram2298 : Tree 12 := .split 38 0x61a5a621762161a582732173a62132a061a5a273a62132a061a5a27321739731a62132a0a2732173765391439043a051705150314031327043a761a587a3a653a0726352a371537143717031 1 10 (146834082333351) box27686_27_gram2299 box27686_27_gram2300
private theorem box27686_27_gram2298_checked : box27686_27_gram2298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2297_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2298_run box27686_27_gram2298_left_eq box27686_27_gram2298_right_eq box27686_27_gram2299_checked box27686_27_gram2300_checked

private def box27686_27_gram2301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2297_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a58273217332a021a7a273a621973132a0a273217391439043a0515031403132a043a761a587a3a273a073a653a0726352a371537143717031))).map Grid.toRows)
private def box27686_27_gram2301_run0 : Option (Grid 12) := box27686_27_gram2301_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2301_run0_eq : (box27686_27_gram2297_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a58273217332a021a7a273a621973132a0a273217391439043a0515031403132a043a761a587a3a273a073a653a0726352a371537143717031)) = box27686_27_gram2301_run0 := by decide +kernel

private def box27686_27_gram2301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2301_run0.bind (run row27686Orientation.signs 3 0x61a5a62161a5))).map Grid.toRows)
private def box27686_27_gram2301_run32 : Option (Grid 12) := box27686_27_gram2301_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2301_run32_eq : (box27686_27_gram2301_run0.bind (run row27686Orientation.signs 3 0x61a5a62161a5)) = box27686_27_gram2301_run32 := by decide +kernel

private theorem box27686_27_gram2301_run : box27686_27_gram2297_right.bind (run row27686Orientation.signs 35 0x61a5a62161a5a62161a5a62161a58273217332a021a7a273a621973132a0a273217391439043a0515031403132a043a761a587a3a273a073a653a0726352a371537143717031) = box27686_27_gram2301_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x61a5a62161a5a62161a5a62161a58273217332a021a7a273a621973132a0a273217391439043a0515031403132a043a761a587a3a273a073a653a0726352a371537143717031 box27686_27_gram2301_run0_eq (box27686_27_gram2301_run32_eq)

private def box27686_27_gram2301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2301_run32 0 0 1 10 (146834082333351) false).map Grid.toRows)
private def box27686_27_gram2301_left : Option (Grid 12) := box27686_27_gram2301_leftRows.map Grid.ofRows
private theorem box27686_27_gram2301_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2301_run32 0 0 1 10 (146834082333351) false = box27686_27_gram2301_left := by decide +kernel

private def box27686_27_gram2301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2301_run32 0 0 1 10 (146834082333351) true).map Grid.toRows)
private def box27686_27_gram2301_right : Option (Grid 12) := box27686_27_gram2301_rightRows.map Grid.ofRows
private theorem box27686_27_gram2301_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2301_run32 0 0 1 10 (146834082333351) true = box27686_27_gram2301_right := by decide +kernel

private def box27686_27_gram2302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2301_left.bind (run row27686Orientation.signs 32 0x76535362763232a063b996b8b39898b6862186b996b821a798b661a5a273827352732173967163718261a6218621762132a086b998b661a5827321739671a05197315031a6218621762132a0984086b921a798b661a5a2738273217380739143904382a1967153714031a6218621762132a0984084a743a721a761a587a3a273807387a175a182a1a471a371a051a621))).map Grid.toRows)
private def box27686_27_gram2302_run0 : Option (Grid 12) := box27686_27_gram2302_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2302_run0_eq : (box27686_27_gram2301_left.bind (run row27686Orientation.signs 32 0x76535362763232a063b996b8b39898b6862186b996b821a798b661a5a273827352732173967163718261a6218621762132a086b998b661a5827321739671a05197315031a6218621762132a0984086b921a798b661a5a2738273217380739143904382a1967153714031a6218621762132a0984084a743a721a761a587a3a273807387a175a182a1a471a371a051a621)) = box27686_27_gram2302_run0 := by decide +kernel

private def box27686_27_gram2302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2302_run0.bind (run row27686Orientation.signs 32 0x76535362763232a063b996b8b39898b6862186b996b821a798b661a5a273827352732173967163718261a6218621762132a086b998b661a5827321739671a05197315031a6218621762132a0984086b9))).map Grid.toRows)
private def box27686_27_gram2302_run32 : Option (Grid 12) := box27686_27_gram2302_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2302_run32_eq : (box27686_27_gram2302_run0.bind (run row27686Orientation.signs 32 0x76535362763232a063b996b8b39898b6862186b996b821a798b661a5a273827352732173967163718261a6218621762132a086b998b661a5827321739671a05197315031a6218621762132a0984086b9)) = box27686_27_gram2302_run32 := by decide +kernel

private def box27686_27_gram2302_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2302_run32.bind (run row27686Orientation.signs 8 0x76535362763232a063b996b8b39898b6))).map Grid.toRows)
private def box27686_27_gram2302_run64 : Option (Grid 12) := box27686_27_gram2302_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2302_run64_eq : (box27686_27_gram2302_run32.bind (run row27686Orientation.signs 8 0x76535362763232a063b996b8b39898b6)) = box27686_27_gram2302_run64 := by decide +kernel

private theorem box27686_27_gram2302_run : box27686_27_gram2301_left.bind (run row27686Orientation.signs 72 0x76535362763232a063b996b8b39898b6862186b996b821a798b661a5a273827352732173967163718261a6218621762132a086b998b661a5827321739671a05197315031a6218621762132a0984086b921a798b661a5a2738273217380739143904382a1967153714031a6218621762132a0984084a743a721a761a587a3a273807387a175a182a1a471a371a051a621) = box27686_27_gram2302_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x76535362763232a063b996b8b39898b6862186b996b821a798b661a5a273827352732173967163718261a6218621762132a086b998b661a5827321739671a05197315031a6218621762132a0984086b921a798b661a5a2738273217380739143904382a1967153714031a6218621762132a0984084a743a721a761a587a3a273807387a175a182a1a471a371a051a621 box27686_27_gram2302_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x76535362763232a063b996b8b39898b6862186b996b821a798b661a5a273827352732173967163718261a6218621762132a086b998b661a5827321739671a05197315031a6218621762132a0984086b9 box27686_27_gram2302_run32_eq (box27686_27_gram2302_run64_eq))

def box27686_27_gram2302 : Tree 12 := .close 72 0x76535362763232a063b996b8b39898b6862186b996b821a798b661a5a273827352732173967163718261a6218621762132a086b998b661a5827321739671a05197315031a6218621762132a0984086b921a798b661a5a2738273217380739143904382a1967153714031a6218621762132a0984084a743a721a761a587a3a273807387a175a182a1a471a371a051a621
private theorem box27686_27_gram2302_checked : box27686_27_gram2302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2301_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2302_run (by decide +kernel)

private def box27686_27_gram2303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2301_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b764b4936493b193a673b1627632813264718261643186b963b996b8b7a8b2a8b39898b6b29661a5ba92967164718261a62186217621632192a032a0a9409840974086b984a721a798b6b29661a592a390a3a27382738173217387a19671a05197315031a6218621762192a032a0a9409840974086b921a798b661a590a3a27382738173217380739143967153714031a6218621762132a0a940984084a743a732a721a761a587a3a273807387a175a182a1a471a371a051a621))).map Grid.toRows)
private def box27686_27_gram2303_run0 : Option (Grid 12) := box27686_27_gram2303_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2303_run0_eq : (box27686_27_gram2301_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b764b4936493b193a673b1627632813264718261643186b963b996b8b7a8b2a8b39898b6b29661a5ba92967164718261a62186217621632192a032a0a9409840974086b984a721a798b6b29661a592a390a3a27382738173217387a19671a05197315031a6218621762192a032a0a9409840974086b921a798b661a590a3a27382738173217380739143967153714031a6218621762132a0a940984084a743a732a721a761a587a3a273807387a175a182a1a471a371a051a621)) = box27686_27_gram2303_run0 := by decide +kernel

private def box27686_27_gram2303_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2303_run0.bind (run row27686Orientation.signs 32 0x81b6b17661a5b764b4936493b193a673b1627632813264718261643186b963b996b8b7a8b2a8b39898b6b29661a5ba92967164718261a62186217621632192a032a0a9409840974086b984a721a798b6b29661a592a390a3a27382738173217387a19671a05197315031a6218621762192a032a0a9409840974086b921a798b6))).map Grid.toRows)
private def box27686_27_gram2303_run32 : Option (Grid 12) := box27686_27_gram2303_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2303_run32_eq : (box27686_27_gram2303_run0.bind (run row27686Orientation.signs 32 0x81b6b17661a5b764b4936493b193a673b1627632813264718261643186b963b996b8b7a8b2a8b39898b6b29661a5ba92967164718261a62186217621632192a032a0a9409840974086b984a721a798b6b29661a592a390a3a27382738173217387a19671a05197315031a6218621762192a032a0a9409840974086b921a798b6)) = box27686_27_gram2303_run32 := by decide +kernel

private def box27686_27_gram2303_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2303_run32.bind (run row27686Orientation.signs 32 0x81b6b17661a5b764b4936493b193a673b1627632813264718261643186b963b996b8b7a8b2a8b39898b6b29661a5ba92967164718261a62186217621632192a0))).map Grid.toRows)
private def box27686_27_gram2303_run64 : Option (Grid 12) := box27686_27_gram2303_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2303_run64_eq : (box27686_27_gram2303_run32.bind (run row27686Orientation.signs 32 0x81b6b17661a5b764b4936493b193a673b1627632813264718261643186b963b996b8b7a8b2a8b39898b6b29661a5ba92967164718261a62186217621632192a0)) = box27686_27_gram2303_run64 := by decide +kernel

private theorem box27686_27_gram2303_run : box27686_27_gram2301_right.bind (run row27686Orientation.signs 96 0x81b6b17661a5b764b4936493b193a673b1627632813264718261643186b963b996b8b7a8b2a8b39898b6b29661a5ba92967164718261a62186217621632192a032a0a9409840974086b984a721a798b6b29661a592a390a3a27382738173217387a19671a05197315031a6218621762192a032a0a9409840974086b921a798b661a590a3a27382738173217380739143967153714031a6218621762132a0a940984084a743a732a721a761a587a3a273807387a175a182a1a471a371a051a621) = box27686_27_gram2303_run64 :=
  run_from_eq row27686Orientation.signs 32 64 0x81b6b17661a5b764b4936493b193a673b1627632813264718261643186b963b996b8b7a8b2a8b39898b6b29661a5ba92967164718261a62186217621632192a032a0a9409840974086b984a721a798b6b29661a592a390a3a27382738173217387a19671a05197315031a6218621762192a032a0a9409840974086b921a798b661a590a3a27382738173217380739143967153714031a6218621762132a0a940984084a743a732a721a761a587a3a273807387a175a182a1a471a371a051a621 box27686_27_gram2303_run0_eq (run_from_eq row27686Orientation.signs 32 32 0x81b6b17661a5b764b4936493b193a673b1627632813264718261643186b963b996b8b7a8b2a8b39898b6b29661a5ba92967164718261a62186217621632192a032a0a9409840974086b984a721a798b6b29661a592a390a3a27382738173217387a19671a05197315031a6218621762192a032a0a9409840974086b921a798b6 box27686_27_gram2303_run32_eq (box27686_27_gram2303_run64_eq))

def box27686_27_gram2303 : Tree 12 := .close 96 0x81b6b17661a5b764b4936493b193a673b1627632813264718261643186b963b996b8b7a8b2a8b39898b6b29661a5ba92967164718261a62186217621632192a032a0a9409840974086b984a721a798b6b29661a592a390a3a27382738173217387a19671a05197315031a6218621762192a032a0a9409840974086b921a798b661a590a3a27382738173217380739143967153714031a6218621762132a0a940984084a743a732a721a761a587a3a273807387a175a182a1a471a371a051a621
private theorem box27686_27_gram2303_checked : box27686_27_gram2303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2301_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2303_run (by decide +kernel)

def box27686_27_gram2301 : Tree 12 := .split 35 0x61a5a62161a5a62161a5a62161a58273217332a021a7a273a621973132a0a273217391439043a0515031403132a043a761a587a3a273a073a653a0726352a371537143717031 1 10 (146834082333351) box27686_27_gram2302 box27686_27_gram2303
private theorem box27686_27_gram2301_checked : box27686_27_gram2301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2297_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2301_run box27686_27_gram2301_left_eq box27686_27_gram2301_right_eq box27686_27_gram2302_checked box27686_27_gram2303_checked

def box27686_27_gram2297 : Tree 12 := .split 8 0x5273507363725371327075a1a4717031 3 7 (61749709646715) box27686_27_gram2298 box27686_27_gram2301
private theorem box27686_27_gram2297_checked : box27686_27_gram2297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2289_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2297_run box27686_27_gram2297_left_eq box27686_27_gram2297_right_eq box27686_27_gram2298_checked box27686_27_gram2301_checked

def box27686_27_gram2289 : Tree 12 := .split 1 0x87a1 1 7 (-61789466856046) box27686_27_gram2290 box27686_27_gram2297
theorem box27686_27_gram2289_checked : box27686_27_gram2289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2288_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2289_run box27686_27_gram2289_left_eq box27686_27_gram2289_right_eq box27686_27_gram2290_checked box27686_27_gram2297_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
