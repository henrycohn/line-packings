module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_29_gram2617_run : box27686_29_gram2616_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2616_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2616_left

private def box27686_29_gram2617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2616_left 0 0 1 7 (-62419363790849) false).map Grid.toRows)
private def box27686_29_gram2617_left : Option (Grid 12) := box27686_29_gram2617_leftRows.map Grid.ofRows
private theorem box27686_29_gram2617_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2616_left 0 0 1 7 (-62419363790849) false = box27686_29_gram2617_left := by decide +kernel

private def box27686_29_gram2617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2616_left 0 0 1 7 (-62419363790849) true).map Grid.toRows)
private def box27686_29_gram2617_right : Option (Grid 12) := box27686_29_gram2617_rightRows.map Grid.ofRows
private theorem box27686_29_gram2617_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2616_left 0 0 1 7 (-62419363790849) true = box27686_29_gram2617_right := by decide +kernel

private def box27686_29_gram2618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2617_left.bind (run row27686Orientation.signs 3 0x75a1a4717031))).map Grid.toRows)
private def box27686_29_gram2618_run0 : Option (Grid 12) := box27686_29_gram2618_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2618_run0_eq : (box27686_29_gram2617_left.bind (run row27686Orientation.signs 3 0x75a1a4717031)) = box27686_29_gram2618_run0 := by decide +kernel

private theorem box27686_29_gram2618_run : box27686_29_gram2617_left.bind (run row27686Orientation.signs 3 0x75a1a4717031) = box27686_29_gram2618_run0 :=
  box27686_29_gram2618_run0_eq

private def box27686_29_gram2618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2618_run0 0 0 3 7 (62495161038212) false).map Grid.toRows)
private def box27686_29_gram2618_left : Option (Grid 12) := box27686_29_gram2618_leftRows.map Grid.ofRows
private theorem box27686_29_gram2618_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2618_run0 0 0 3 7 (62495161038212) false = box27686_29_gram2618_left := by decide +kernel

private def box27686_29_gram2618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2618_run0 0 0 3 7 (62495161038212) true).map Grid.toRows)
private def box27686_29_gram2618_right : Option (Grid 12) := box27686_29_gram2618_rightRows.map Grid.ofRows
private theorem box27686_29_gram2618_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2618_run0 0 0 3 7 (62495161038212) true = box27686_29_gram2618_right := by decide +kernel

private def box27686_29_gram2619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2618_left.bind (run row27686Orientation.signs 28 0x61a5a62161a5a62161a5a62161a5a621974061a5a2732173a653765391439043635297314031327043a787a352736372a371537170313270))).map Grid.toRows)
private def box27686_29_gram2619_run0 : Option (Grid 12) := box27686_29_gram2619_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2619_run0_eq : (box27686_29_gram2618_left.bind (run row27686Orientation.signs 28 0x61a5a62161a5a62161a5a62161a5a621974061a5a2732173a653765391439043635297314031327043a787a352736372a371537170313270)) = box27686_29_gram2619_run0 := by decide +kernel

private theorem box27686_29_gram2619_run : box27686_29_gram2618_left.bind (run row27686Orientation.signs 28 0x61a5a62161a5a62161a5a62161a5a621974061a5a2732173a653765391439043635297314031327043a787a352736372a371537170313270) = box27686_29_gram2619_run0 :=
  box27686_29_gram2619_run0_eq

private def box27686_29_gram2619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2619_run0 0 0 1 10 (147453632121714) false).map Grid.toRows)
private def box27686_29_gram2619_left : Option (Grid 12) := box27686_29_gram2619_leftRows.map Grid.ofRows
private theorem box27686_29_gram2619_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2619_run0 0 0 1 10 (147453632121714) false = box27686_29_gram2619_left := by decide +kernel

private def box27686_29_gram2619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2619_run0 0 0 1 10 (147453632121714) true).map Grid.toRows)
private def box27686_29_gram2619_right : Option (Grid 12) := box27686_29_gram2619_rightRows.map Grid.ofRows
private theorem box27686_29_gram2619_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2619_run0 0 0 1 10 (147453632121714) true = box27686_29_gram2619_right := by decide +kernel

private def box27686_29_gram2620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2619_left.bind (run row27686Orientation.signs 32 0x96b898b698738621984086b996b884a798b661a58193827387a196719731a621862176219840974086b984a761a587a3819382738073914390439671a3414031a6217621984084a743a761a587a3a273807387a182a1a471a371a621))).map Grid.toRows)
private def box27686_29_gram2620_run0 : Option (Grid 12) := box27686_29_gram2620_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2620_run0_eq : (box27686_29_gram2619_left.bind (run row27686Orientation.signs 32 0x96b898b698738621984086b996b884a798b661a58193827387a196719731a621862176219840974086b984a761a587a3819382738073914390439671a3414031a6217621984084a743a761a587a3a273807387a182a1a471a371a621)) = box27686_29_gram2620_run0 := by decide +kernel

private def box27686_29_gram2620_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2620_run0.bind (run row27686Orientation.signs 14 0x96b898b698738621984086b996b884a798b661a58193827387a19671))).map Grid.toRows)
private def box27686_29_gram2620_run32 : Option (Grid 12) := box27686_29_gram2620_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2620_run32_eq : (box27686_29_gram2620_run0.bind (run row27686Orientation.signs 14 0x96b898b698738621984086b996b884a798b661a58193827387a19671)) = box27686_29_gram2620_run32 := by decide +kernel

private theorem box27686_29_gram2620_run : box27686_29_gram2619_left.bind (run row27686Orientation.signs 46 0x96b898b698738621984086b996b884a798b661a58193827387a196719731a621862176219840974086b984a761a587a3819382738073914390439671a3414031a6217621984084a743a761a587a3a273807387a182a1a471a371a621) = box27686_29_gram2620_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x96b898b698738621984086b996b884a798b661a58193827387a196719731a621862176219840974086b984a761a587a3819382738073914390439671a3414031a6217621984084a743a761a587a3a273807387a182a1a471a371a621 box27686_29_gram2620_run0_eq (box27686_29_gram2620_run32_eq)

def box27686_29_gram2620 : Tree 12 := .close 46 0x96b898b698738621984086b996b884a798b661a58193827387a196719731a621862176219840974086b984a761a587a3819382738073914390439671a3414031a6217621984084a743a761a587a3a273807387a182a1a471a371a621
private theorem box27686_29_gram2620_checked : box27686_29_gram2620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2619_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2620_run (by decide +kernel)

private def box27686_29_gram2621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2619_right.bind (run row27686Orientation.signs 32 0x96b898b69671862186b996b898b661a58193987387a19671a62186219840974086b961a58193827380739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621))).map Grid.toRows)
private def box27686_29_gram2621_run0 : Option (Grid 12) := box27686_29_gram2621_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2621_run0_eq : (box27686_29_gram2619_right.bind (run row27686Orientation.signs 32 0x96b898b69671862186b996b898b661a58193987387a19671a62186219840974086b961a58193827380739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621)) = box27686_29_gram2621_run0 := by decide +kernel

private def box27686_29_gram2621_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2621_run0.bind (run row27686Orientation.signs 6 0x96b898b69671862186b996b8))).map Grid.toRows)
private def box27686_29_gram2621_run32 : Option (Grid 12) := box27686_29_gram2621_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2621_run32_eq : (box27686_29_gram2621_run0.bind (run row27686Orientation.signs 6 0x96b898b69671862186b996b8)) = box27686_29_gram2621_run32 := by decide +kernel

private theorem box27686_29_gram2621_run : box27686_29_gram2619_right.bind (run row27686Orientation.signs 38 0x96b898b69671862186b996b898b661a58193987387a19671a62186219840974086b961a58193827380739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621) = box27686_29_gram2621_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x96b898b69671862186b996b898b661a58193987387a19671a62186219840974086b961a58193827380739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621 box27686_29_gram2621_run0_eq (box27686_29_gram2621_run32_eq)

def box27686_29_gram2621 : Tree 12 := .close 38 0x96b898b69671862186b996b898b661a58193987387a19671a62186219840974086b961a58193827380739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621
private theorem box27686_29_gram2621_checked : box27686_29_gram2621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2619_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2621_run (by decide +kernel)

def box27686_29_gram2619 : Tree 12 := .split 28 0x61a5a62161a5a62161a5a62161a5a621974061a5a2732173a653765391439043635297314031327043a787a352736372a371537170313270 1 10 (147453632121714) box27686_29_gram2620 box27686_29_gram2621
private theorem box27686_29_gram2619_checked : box27686_29_gram2619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2618_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2619_run box27686_29_gram2619_left_eq box27686_29_gram2619_right_eq box27686_29_gram2620_checked box27686_29_gram2621_checked

private def box27686_29_gram2622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2618_right.bind (run row27686Orientation.signs 28 0x61a5a62161a5a62161a5a62161a5a62161a5a653765363529740a27352732173914390434031327043a787a36372a3715371973170313270))).map Grid.toRows)
private def box27686_29_gram2622_run0 : Option (Grid 12) := box27686_29_gram2622_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2622_run0_eq : (box27686_29_gram2618_right.bind (run row27686Orientation.signs 28 0x61a5a62161a5a62161a5a62161a5a62161a5a653765363529740a27352732173914390434031327043a787a36372a3715371973170313270)) = box27686_29_gram2622_run0 := by decide +kernel

private theorem box27686_29_gram2622_run : box27686_29_gram2618_right.bind (run row27686Orientation.signs 28 0x61a5a62161a5a62161a5a62161a5a62161a5a653765363529740a27352732173914390434031327043a787a36372a3715371973170313270) = box27686_29_gram2622_run0 :=
  box27686_29_gram2622_run0_eq

private def box27686_29_gram2622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2622_run0 0 0 1 10 (147453632121714) false).map Grid.toRows)
private def box27686_29_gram2622_left : Option (Grid 12) := box27686_29_gram2622_leftRows.map Grid.ofRows
private theorem box27686_29_gram2622_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2622_run0 0 0 1 10 (147453632121714) false = box27686_29_gram2622_left := by decide +kernel

private def box27686_29_gram2622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2622_run0 0 0 1 10 (147453632121714) true).map Grid.toRows)
private def box27686_29_gram2622_right : Option (Grid 12) := box27686_29_gram2622_rightRows.map Grid.ofRows
private theorem box27686_29_gram2622_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2622_run0 0 0 1 10 (147453632121714) true = box27686_29_gram2622_right := by decide +kernel

private def box27686_29_gram2623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2622_left.bind (run row27686Orientation.signs 32 0x96b898b69873967187618621762186b996b898b661a5819396719741a62186219840974086b961a58193827380739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621))).map Grid.toRows)
private def box27686_29_gram2623_run0 : Option (Grid 12) := box27686_29_gram2623_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2623_run0_eq : (box27686_29_gram2622_left.bind (run row27686Orientation.signs 32 0x96b898b69873967187618621762186b996b898b661a5819396719741a62186219840974086b961a58193827380739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621)) = box27686_29_gram2623_run0 := by decide +kernel

private def box27686_29_gram2623_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2623_run0.bind (run row27686Orientation.signs 8 0x96b898b69873967187618621762186b9))).map Grid.toRows)
private def box27686_29_gram2623_run32 : Option (Grid 12) := box27686_29_gram2623_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2623_run32_eq : (box27686_29_gram2623_run0.bind (run row27686Orientation.signs 8 0x96b898b69873967187618621762186b9)) = box27686_29_gram2623_run32 := by decide +kernel

private theorem box27686_29_gram2623_run : box27686_29_gram2622_left.bind (run row27686Orientation.signs 40 0x96b898b69873967187618621762186b996b898b661a5819396719741a62186219840974086b961a58193827380739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621) = box27686_29_gram2623_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x96b898b69873967187618621762186b996b898b661a5819396719741a62186219840974086b961a58193827380739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621 box27686_29_gram2623_run0_eq (box27686_29_gram2623_run32_eq)

def box27686_29_gram2623 : Tree 12 := .close 40 0x96b898b69873967187618621762186b996b898b661a5819396719741a62186219840974086b961a58193827380739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621
private theorem box27686_29_gram2623_checked : box27686_29_gram2623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2622_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2623_run (by decide +kernel)

private def box27686_29_gram2624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2622_right.bind (run row27686Orientation.signs 32 0x409884a798b6807287328261862186b996b898b661a59671a62186217621984086b984a798b661a58193807387a196719741a621862176219840974086b961a58193827380739143904396714031a6217621984084a743a732a761a587a3a273807387a1a471a371))).map Grid.toRows)
private def box27686_29_gram2624_run0 : Option (Grid 12) := box27686_29_gram2624_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2624_run0_eq : (box27686_29_gram2622_right.bind (run row27686Orientation.signs 32 0x409884a798b6807287328261862186b996b898b661a59671a62186217621984086b984a798b661a58193807387a196719741a621862176219840974086b961a58193827380739143904396714031a6217621984084a743a732a761a587a3a273807387a1a471a371)) = box27686_29_gram2624_run0 := by decide +kernel

private def box27686_29_gram2624_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2624_run0.bind (run row27686Orientation.signs 20 0x409884a798b6807287328261862186b996b898b661a59671a62186217621984086b984a798b661a5))).map Grid.toRows)
private def box27686_29_gram2624_run32 : Option (Grid 12) := box27686_29_gram2624_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2624_run32_eq : (box27686_29_gram2624_run0.bind (run row27686Orientation.signs 20 0x409884a798b6807287328261862186b996b898b661a59671a62186217621984086b984a798b661a5)) = box27686_29_gram2624_run32 := by decide +kernel

private theorem box27686_29_gram2624_run : box27686_29_gram2622_right.bind (run row27686Orientation.signs 52 0x409884a798b6807287328261862186b996b898b661a59671a62186217621984086b984a798b661a58193807387a196719741a621862176219840974086b961a58193827380739143904396714031a6217621984084a743a732a761a587a3a273807387a1a471a371) = box27686_29_gram2624_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x409884a798b6807287328261862186b996b898b661a59671a62186217621984086b984a798b661a58193807387a196719741a621862176219840974086b961a58193827380739143904396714031a6217621984084a743a732a761a587a3a273807387a1a471a371 box27686_29_gram2624_run0_eq (box27686_29_gram2624_run32_eq)

def box27686_29_gram2624 : Tree 12 := .close 52 0x409884a798b6807287328261862186b996b898b661a59671a62186217621984086b984a798b661a58193807387a196719741a621862176219840974086b961a58193827380739143904396714031a6217621984084a743a732a761a587a3a273807387a1a471a371
private theorem box27686_29_gram2624_checked : box27686_29_gram2624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2622_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2624_run (by decide +kernel)

def box27686_29_gram2622 : Tree 12 := .split 28 0x61a5a62161a5a62161a5a62161a5a62161a5a653765363529740a27352732173914390434031327043a787a36372a3715371973170313270 1 10 (147453632121714) box27686_29_gram2623 box27686_29_gram2624
private theorem box27686_29_gram2622_checked : box27686_29_gram2622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2618_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2622_run box27686_29_gram2622_left_eq box27686_29_gram2622_right_eq box27686_29_gram2623_checked box27686_29_gram2624_checked

def box27686_29_gram2618 : Tree 12 := .split 3 0x75a1a4717031 3 7 (62495161038212) box27686_29_gram2619 box27686_29_gram2622
private theorem box27686_29_gram2618_checked : box27686_29_gram2618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2617_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2618_run box27686_29_gram2618_left_eq box27686_29_gram2618_right_eq box27686_29_gram2619_checked box27686_29_gram2622_checked

private def box27686_29_gram2625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2617_right.bind (run row27686Orientation.signs 5 0x50736372327075a17031))).map Grid.toRows)
private def box27686_29_gram2625_run0 : Option (Grid 12) := box27686_29_gram2625_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2625_run0_eq : (box27686_29_gram2617_right.bind (run row27686Orientation.signs 5 0x50736372327075a17031)) = box27686_29_gram2625_run0 := by decide +kernel

private theorem box27686_29_gram2625_run : box27686_29_gram2617_right.bind (run row27686Orientation.signs 5 0x50736372327075a17031) = box27686_29_gram2625_run0 :=
  box27686_29_gram2625_run0_eq

private def box27686_29_gram2625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2625_run0 0 0 3 7 (62495161038212) false).map Grid.toRows)
private def box27686_29_gram2625_left : Option (Grid 12) := box27686_29_gram2625_leftRows.map Grid.ofRows
private theorem box27686_29_gram2625_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2625_run0 0 0 3 7 (62495161038212) false = box27686_29_gram2625_left := by decide +kernel

private def box27686_29_gram2625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2625_run0 0 0 3 7 (62495161038212) true).map Grid.toRows)
private def box27686_29_gram2625_right : Option (Grid 12) := box27686_29_gram2625_rightRows.map Grid.ofRows
private theorem box27686_29_gram2625_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2625_run0 0 0 3 7 (62495161038212) true = box27686_29_gram2625_right := by decide +kernel

private def box27686_29_gram2626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2625_left.bind (run row27686Orientation.signs 32 0x32a061a5a2732173a62132a061a5a2732173a62132a061a5a273217332a0a653765390436352a05170515031403143a787a3a2735273a072a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram2626_run0 : Option (Grid 12) := box27686_29_gram2626_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2626_run0_eq : (box27686_29_gram2625_left.bind (run row27686Orientation.signs 32 0x32a061a5a2732173a62132a061a5a2732173a62132a061a5a273217332a0a653765390436352a05170515031403143a787a3a2735273a072a3715371437170313270)) = box27686_29_gram2626_run0 := by decide +kernel

private def box27686_29_gram2626_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2626_run0.bind (run row27686Orientation.signs 1 0x32a0))).map Grid.toRows)
private def box27686_29_gram2626_run32 : Option (Grid 12) := box27686_29_gram2626_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2626_run32_eq : (box27686_29_gram2626_run0.bind (run row27686Orientation.signs 1 0x32a0)) = box27686_29_gram2626_run32 := by decide +kernel

private theorem box27686_29_gram2626_run : box27686_29_gram2625_left.bind (run row27686Orientation.signs 33 0x32a061a5a2732173a62132a061a5a2732173a62132a061a5a273217332a0a653765390436352a05170515031403143a787a3a2735273a072a3715371437170313270) = box27686_29_gram2626_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x32a061a5a2732173a62132a061a5a2732173a62132a061a5a273217332a0a653765390436352a05170515031403143a787a3a2735273a072a3715371437170313270 box27686_29_gram2626_run0_eq (box27686_29_gram2626_run32_eq)

private def box27686_29_gram2626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2626_run32 0 0 1 10 (147453632121714) false).map Grid.toRows)
private def box27686_29_gram2626_left : Option (Grid 12) := box27686_29_gram2626_leftRows.map Grid.ofRows
private theorem box27686_29_gram2626_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2626_run32 0 0 1 10 (147453632121714) false = box27686_29_gram2626_left := by decide +kernel

private def box27686_29_gram2626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2626_run32 0 0 1 10 (147453632121714) true).map Grid.toRows)
private def box27686_29_gram2626_right : Option (Grid 12) := box27686_29_gram2626_rightRows.map Grid.ofRows
private theorem box27686_29_gram2626_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2626_run32 0 0 1 10 (147453632121714) true = box27686_29_gram2626_right := by decide +kernel

private def box27686_29_gram2627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2626_left.bind (run row27686Orientation.signs 32 0x86b998b696718621762186b998b661a59671a6218621762186b998b661a5827321739671a6218621762132a086b998b661a5a273827332a086b9a273817387a19671a05197315031a6218621762132a0a940984061a582738173217380739143904353714031a62184a743a787a3a27387a175a182a1a471a371))).map Grid.toRows)
private def box27686_29_gram2627_run0 : Option (Grid 12) := box27686_29_gram2627_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2627_run0_eq : (box27686_29_gram2626_left.bind (run row27686Orientation.signs 32 0x86b998b696718621762186b998b661a59671a6218621762186b998b661a5827321739671a6218621762132a086b998b661a5a273827332a086b9a273817387a19671a05197315031a6218621762132a0a940984061a582738173217380739143904353714031a62184a743a787a3a27387a175a182a1a471a371)) = box27686_29_gram2627_run0 := by decide +kernel

private def box27686_29_gram2627_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2627_run0.bind (run row27686Orientation.signs 29 0x86b998b696718621762186b998b661a59671a6218621762186b998b661a5827321739671a6218621762132a086b998b661a5a273827332a086b9))).map Grid.toRows)
private def box27686_29_gram2627_run32 : Option (Grid 12) := box27686_29_gram2627_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2627_run32_eq : (box27686_29_gram2627_run0.bind (run row27686Orientation.signs 29 0x86b998b696718621762186b998b661a59671a6218621762186b998b661a5827321739671a6218621762132a086b998b661a5a273827332a086b9)) = box27686_29_gram2627_run32 := by decide +kernel

private theorem box27686_29_gram2627_run : box27686_29_gram2626_left.bind (run row27686Orientation.signs 61 0x86b998b696718621762186b998b661a59671a6218621762186b998b661a5827321739671a6218621762132a086b998b661a5a273827332a086b9a273817387a19671a05197315031a6218621762132a0a940984061a582738173217380739143904353714031a62184a743a787a3a27387a175a182a1a471a371) = box27686_29_gram2627_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x86b998b696718621762186b998b661a59671a6218621762186b998b661a5827321739671a6218621762132a086b998b661a5a273827332a086b9a273817387a19671a05197315031a6218621762132a0a940984061a582738173217380739143904353714031a62184a743a787a3a27387a175a182a1a471a371 box27686_29_gram2627_run0_eq (box27686_29_gram2627_run32_eq)

private def box27686_29_gram2627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2627_run32 0 0 1 7 (-56903990603014) false).map Grid.toRows)
private def box27686_29_gram2627_left : Option (Grid 12) := box27686_29_gram2627_leftRows.map Grid.ofRows
private theorem box27686_29_gram2627_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2627_run32 0 0 1 7 (-56903990603014) false = box27686_29_gram2627_left := by decide +kernel

private def box27686_29_gram2627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2627_run32 0 0 1 7 (-56903990603014) true).map Grid.toRows)
private def box27686_29_gram2627_right : Option (Grid 12) := box27686_29_gram2627_rightRows.map Grid.ofRows
private theorem box27686_29_gram2627_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2627_run32 0 0 1 7 (-56903990603014) true = box27686_29_gram2627_right := by decide +kernel

private def box27686_29_gram2628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2627_left.bind (run row27686Orientation.signs 27 0x409898b69873807390439671847197318621762182a0984086b984a781a798b687a380a32173a0739143a0729671a371437197317031))).map Grid.toRows)
private def box27686_29_gram2628_run0 : Option (Grid 12) := box27686_29_gram2628_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2628_run0_eq : (box27686_29_gram2627_left.bind (run row27686Orientation.signs 27 0x409898b69873807390439671847197318621762182a0984086b984a781a798b687a380a32173a0739143a0729671a371437197317031)) = box27686_29_gram2628_run0 := by decide +kernel

private theorem box27686_29_gram2628_run : box27686_29_gram2627_left.bind (run row27686Orientation.signs 27 0x409898b69873807390439671847197318621762182a0984086b984a781a798b687a380a32173a0739143a0729671a371437197317031) = box27686_29_gram2628_run0 :=
  box27686_29_gram2628_run0_eq

def box27686_29_gram2628 : Tree 12 := .close 27 0x409898b69873807390439671847197318621762182a0984086b984a781a798b687a380a32173a0739143a0729671a371437197317031
private theorem box27686_29_gram2628_checked : box27686_29_gram2628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2627_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2628_run (by decide +kernel)

private def box27686_29_gram2629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2627_right.bind (run row27686Orientation.signs 32 0xb3a8ba98b39898b69873ba92967197318621762192a082a0a940984086b984a781a721a798b6b296617587a392a390a380a3a2739143a07287a175a19671a471a3714371973170317621))).map Grid.toRows)
private def box27686_29_gram2629_run0 : Option (Grid 12) := box27686_29_gram2629_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2629_run0_eq : (box27686_29_gram2627_right.bind (run row27686Orientation.signs 32 0xb3a8ba98b39898b69873ba92967197318621762192a082a0a940984086b984a781a721a798b6b296617587a392a390a380a3a2739143a07287a175a19671a471a3714371973170317621)) = box27686_29_gram2629_run0 := by decide +kernel

private def box27686_29_gram2629_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2629_run0.bind (run row27686Orientation.signs 5 0xb3a8ba98b39898b69873))).map Grid.toRows)
private def box27686_29_gram2629_run32 : Option (Grid 12) := box27686_29_gram2629_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2629_run32_eq : (box27686_29_gram2629_run0.bind (run row27686Orientation.signs 5 0xb3a8ba98b39898b69873)) = box27686_29_gram2629_run32 := by decide +kernel

private theorem box27686_29_gram2629_run : box27686_29_gram2627_right.bind (run row27686Orientation.signs 37 0xb3a8ba98b39898b69873ba92967197318621762192a082a0a940984086b984a781a721a798b6b296617587a392a390a380a3a2739143a07287a175a19671a471a3714371973170317621) = box27686_29_gram2629_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xb3a8ba98b39898b69873ba92967197318621762192a082a0a940984086b984a781a721a798b6b296617587a392a390a380a3a2739143a07287a175a19671a471a3714371973170317621 box27686_29_gram2629_run0_eq (box27686_29_gram2629_run32_eq)

def box27686_29_gram2629 : Tree 12 := .close 37 0xb3a8ba98b39898b69873ba92967197318621762192a082a0a940984086b984a781a721a798b6b296617587a392a390a380a3a2739143a07287a175a19671a471a3714371973170317621
private theorem box27686_29_gram2629_checked : box27686_29_gram2629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2627_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2629_run (by decide +kernel)

def box27686_29_gram2627 : Tree 12 := .split 61 0x86b998b696718621762186b998b661a59671a6218621762186b998b661a5827321739671a6218621762132a086b998b661a5a273827332a086b9a273817387a19671a05197315031a6218621762132a0a940984061a582738173217380739143904353714031a62184a743a787a3a27387a175a182a1a471a371 1 7 (-56903990603014) box27686_29_gram2628 box27686_29_gram2629
private theorem box27686_29_gram2627_checked : box27686_29_gram2627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2626_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2627_run box27686_29_gram2627_left_eq box27686_29_gram2627_right_eq box27686_29_gram2628_checked box27686_29_gram2629_checked

private def box27686_29_gram2630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2626_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671637186217621984086b996b884a721a798b661a597a390a3a27382738173217387a19671a6218621762132a0a940984086b984a721a798b661a590a380a3a273827381732173807387a19671a05197315031a6218621762132a0a940984084a721a761a590a3a2738273817321738073914387a153714031a62132a0a94043a721a761a587a3a273817387a175a1a471a371a051a621))).map Grid.toRows)
private def box27686_29_gram2630_run0 : Option (Grid 12) := box27686_29_gram2630_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2630_run0_eq : (box27686_29_gram2626_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671637186217621984086b996b884a721a798b661a597a390a3a27382738173217387a19671a6218621762132a0a940984086b984a721a798b661a590a380a3a273827381732173807387a19671a05197315031a6218621762132a0a940984084a721a761a590a3a2738273817321738073914387a153714031a62132a0a94043a721a761a587a3a273817387a175a1a471a371a051a621)) = box27686_29_gram2630_run0 := by decide +kernel

private def box27686_29_gram2630_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2630_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671637186217621984086b996b884a721a798b661a597a390a3a27382738173217387a19671a6218621762132a0a940984086b984a721a798b661a590a380a3a273827381732173807387a19671a05197315031a6218621))).map Grid.toRows)
private def box27686_29_gram2630_run32 : Option (Grid 12) := box27686_29_gram2630_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2630_run32_eq : (box27686_29_gram2630_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671637186217621984086b996b884a721a798b661a597a390a3a27382738173217387a19671a6218621762132a0a940984086b984a721a798b661a590a380a3a273827381732173807387a19671a05197315031a6218621)) = box27686_29_gram2630_run32 := by decide +kernel

private def box27686_29_gram2630_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2630_run32.bind (run row27686Orientation.signs 16 0x63b996b8b39898b69671637186217621984086b996b884a721a798b661a597a3))).map Grid.toRows)
private def box27686_29_gram2630_run64 : Option (Grid 12) := box27686_29_gram2630_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2630_run64_eq : (box27686_29_gram2630_run32.bind (run row27686Orientation.signs 16 0x63b996b8b39898b69671637186217621984086b996b884a721a798b661a597a3)) = box27686_29_gram2630_run64 := by decide +kernel

private theorem box27686_29_gram2630_run : box27686_29_gram2626_right.bind (run row27686Orientation.signs 80 0x63b996b8b39898b69671637186217621984086b996b884a721a798b661a597a390a3a27382738173217387a19671a6218621762132a0a940984086b984a721a798b661a590a380a3a273827381732173807387a19671a05197315031a6218621762132a0a940984084a721a761a590a3a2738273817321738073914387a153714031a62132a0a94043a721a761a587a3a273817387a175a1a471a371a051a621) = box27686_29_gram2630_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x63b996b8b39898b69671637186217621984086b996b884a721a798b661a597a390a3a27382738173217387a19671a6218621762132a0a940984086b984a721a798b661a590a380a3a273827381732173807387a19671a05197315031a6218621762132a0a940984084a721a761a590a3a2738273817321738073914387a153714031a62132a0a94043a721a761a587a3a273817387a175a1a471a371a051a621 box27686_29_gram2630_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x63b996b8b39898b69671637186217621984086b996b884a721a798b661a597a390a3a27382738173217387a19671a6218621762132a0a940984086b984a721a798b661a590a380a3a273827381732173807387a19671a05197315031a6218621 box27686_29_gram2630_run32_eq (box27686_29_gram2630_run64_eq))

def box27686_29_gram2630 : Tree 12 := .close 80 0x63b996b8b39898b69671637186217621984086b996b884a721a798b661a597a390a3a27382738173217387a19671a6218621762132a0a940984086b984a721a798b661a590a380a3a273827381732173807387a19671a05197315031a6218621762132a0a940984084a721a761a590a3a2738273817321738073914387a153714031a62132a0a94043a721a761a587a3a273817387a175a1a471a371a051a621
private theorem box27686_29_gram2630_checked : box27686_29_gram2630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2626_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2630_run (by decide +kernel)

def box27686_29_gram2626 : Tree 12 := .split 33 0x32a061a5a2732173a62132a061a5a2732173a62132a061a5a273217332a0a653765390436352a05170515031403143a787a3a2735273a072a3715371437170313270 1 10 (147453632121714) box27686_29_gram2627 box27686_29_gram2630
private theorem box27686_29_gram2626_checked : box27686_29_gram2626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2625_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2626_run box27686_29_gram2626_left_eq box27686_29_gram2626_right_eq box27686_29_gram2627_checked box27686_29_gram2630_checked

private def box27686_29_gram2631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2625_right.bind (run row27686Orientation.signs 26 0x2173762132a021a76175a2732173762121a761a5a6537653904363525031403132a0a27352732173a073a072a371537143717031))).map Grid.toRows)
private def box27686_29_gram2631_run0 : Option (Grid 12) := box27686_29_gram2631_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2631_run0_eq : (box27686_29_gram2625_right.bind (run row27686Orientation.signs 26 0x2173762132a021a76175a2732173762121a761a5a6537653904363525031403132a0a27352732173a073a072a371537143717031)) = box27686_29_gram2631_run0 := by decide +kernel

private theorem box27686_29_gram2631_run : box27686_29_gram2625_right.bind (run row27686Orientation.signs 26 0x2173762132a021a76175a2732173762121a761a5a6537653904363525031403132a0a27352732173a073a072a371537143717031) = box27686_29_gram2631_run0 :=
  box27686_29_gram2631_run0_eq

private def box27686_29_gram2631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2631_run0 0 0 1 10 (147453632121714) false).map Grid.toRows)
private def box27686_29_gram2631_left : Option (Grid 12) := box27686_29_gram2631_leftRows.map Grid.ofRows
private theorem box27686_29_gram2631_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2631_run0 0 0 1 10 (147453632121714) false = box27686_29_gram2631_left := by decide +kernel

private def box27686_29_gram2631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2631_run0 0 0 1 10 (147453632121714) true).map Grid.toRows)
private def box27686_29_gram2631_right : Option (Grid 12) := box27686_29_gram2631_rightRows.map Grid.ofRows
private theorem box27686_29_gram2631_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2631_run0 0 0 1 10 (147453632121714) true = box27686_29_gram2631_right := by decide +kernel

private def box27686_29_gram2632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2631_left.bind (run row27686Orientation.signs 32 0x86b998b661a59671a6218621762186b998b661a59671a6218621762186b921a798b661a5a273827321739671a6218621762132a086b921a761a5a2738273217382a19671a621762132a0a94021a761a5a2732173a05197315031a62132a09840a27321738073914390435371403132a084a743a7617587a3a27387a175a1a471a371a051))).map Grid.toRows)
private def box27686_29_gram2632_run0 : Option (Grid 12) := box27686_29_gram2632_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2632_run0_eq : (box27686_29_gram2631_left.bind (run row27686Orientation.signs 32 0x86b998b661a59671a6218621762186b998b661a59671a6218621762186b921a798b661a5a273827321739671a6218621762132a086b921a761a5a2738273217382a19671a621762132a0a94021a761a5a2732173a05197315031a62132a09840a27321738073914390435371403132a084a743a7617587a3a27387a175a1a471a371a051)) = box27686_29_gram2632_run0 := by decide +kernel

private def box27686_29_gram2632_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2632_run0.bind (run row27686Orientation.signs 32 0x86b998b661a59671a6218621762186b998b661a59671a6218621762186b921a798b661a5a273827321739671a6218621762132a086b921a761a5a2738273217382a19671))).map Grid.toRows)
private def box27686_29_gram2632_run32 : Option (Grid 12) := box27686_29_gram2632_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2632_run32_eq : (box27686_29_gram2632_run0.bind (run row27686Orientation.signs 32 0x86b998b661a59671a6218621762186b998b661a59671a6218621762186b921a798b661a5a273827321739671a6218621762132a086b921a761a5a2738273217382a19671)) = box27686_29_gram2632_run32 := by decide +kernel

private def box27686_29_gram2632_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2632_run32.bind (run row27686Orientation.signs 2 0x86b998b6))).map Grid.toRows)
private def box27686_29_gram2632_run64 : Option (Grid 12) := box27686_29_gram2632_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2632_run64_eq : (box27686_29_gram2632_run32.bind (run row27686Orientation.signs 2 0x86b998b6)) = box27686_29_gram2632_run64 := by decide +kernel

private theorem box27686_29_gram2632_run : box27686_29_gram2631_left.bind (run row27686Orientation.signs 66 0x86b998b661a59671a6218621762186b998b661a59671a6218621762186b921a798b661a5a273827321739671a6218621762132a086b921a761a5a2738273217382a19671a621762132a0a94021a761a5a2732173a05197315031a62132a09840a27321738073914390435371403132a084a743a7617587a3a27387a175a1a471a371a051) = box27686_29_gram2632_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x86b998b661a59671a6218621762186b998b661a59671a6218621762186b921a798b661a5a273827321739671a6218621762132a086b921a761a5a2738273217382a19671a621762132a0a94021a761a5a2732173a05197315031a62132a09840a27321738073914390435371403132a084a743a7617587a3a27387a175a1a471a371a051 box27686_29_gram2632_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x86b998b661a59671a6218621762186b998b661a59671a6218621762186b921a798b661a5a273827321739671a6218621762132a086b921a761a5a2738273217382a19671 box27686_29_gram2632_run32_eq (box27686_29_gram2632_run64_eq))

private def box27686_29_gram2632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2632_run64 0 0 1 7 (-56903990603014) false).map Grid.toRows)
private def box27686_29_gram2632_left : Option (Grid 12) := box27686_29_gram2632_leftRows.map Grid.ofRows
private theorem box27686_29_gram2632_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2632_run64 0 0 1 7 (-56903990603014) false = box27686_29_gram2632_left := by decide +kernel

private def box27686_29_gram2632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2632_run64 0 0 1 7 (-56903990603014) true).map Grid.toRows)
private def box27686_29_gram2632_right : Option (Grid 12) := box27686_29_gram2632_rightRows.map Grid.ofRows
private theorem box27686_29_gram2632_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2632_run64 0 0 1 7 (-56903990603014) true = box27686_29_gram2632_right := by decide +kernel

private def box27686_29_gram2633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2632_left.bind (run row27686Orientation.signs 32 0x409898b680739843904396718471974197318621762182a0984086b984a743a781a721a798b6617587a380a3a2732173a0739143a07275a19671a371437197317031))).map Grid.toRows)
private def box27686_29_gram2633_run0 : Option (Grid 12) := box27686_29_gram2633_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2633_run0_eq : (box27686_29_gram2632_left.bind (run row27686Orientation.signs 32 0x409898b680739843904396718471974197318621762182a0984086b984a743a781a721a798b6617587a380a3a2732173a0739143a07275a19671a371437197317031)) = box27686_29_gram2633_run0 := by decide +kernel

private def box27686_29_gram2633_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2633_run0.bind (run row27686Orientation.signs 1 0x4098))).map Grid.toRows)
private def box27686_29_gram2633_run32 : Option (Grid 12) := box27686_29_gram2633_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2633_run32_eq : (box27686_29_gram2633_run0.bind (run row27686Orientation.signs 1 0x4098)) = box27686_29_gram2633_run32 := by decide +kernel

private theorem box27686_29_gram2633_run : box27686_29_gram2632_left.bind (run row27686Orientation.signs 33 0x409898b680739843904396718471974197318621762182a0984086b984a743a781a721a798b6617587a380a3a2732173a0739143a07275a19671a371437197317031) = box27686_29_gram2633_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x409898b680739843904396718471974197318621762182a0984086b984a743a781a721a798b6617587a380a3a2732173a0739143a07275a19671a371437197317031 box27686_29_gram2633_run0_eq (box27686_29_gram2633_run32_eq)

def box27686_29_gram2633 : Tree 12 := .close 33 0x409898b680739843904396718471974197318621762182a0984086b984a743a781a721a798b6617587a380a3a2732173a0739143a07275a19671a371437197317031
private theorem box27686_29_gram2633_checked : box27686_29_gram2633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2632_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2633_run (by decide +kernel)

private def box27686_29_gram2634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2632_right.bind (run row27686Orientation.signs 31 0x90a898b68073967197318621762182a0a94086b982a781a721a798b6617587a390a380a3a2739143a07287a175a19671a471a37143719731703186217621))).map Grid.toRows)
private def box27686_29_gram2634_run0 : Option (Grid 12) := box27686_29_gram2634_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2634_run0_eq : (box27686_29_gram2632_right.bind (run row27686Orientation.signs 31 0x90a898b68073967197318621762182a0a94086b982a781a721a798b6617587a390a380a3a2739143a07287a175a19671a471a37143719731703186217621)) = box27686_29_gram2634_run0 := by decide +kernel

private theorem box27686_29_gram2634_run : box27686_29_gram2632_right.bind (run row27686Orientation.signs 31 0x90a898b68073967197318621762182a0a94086b982a781a721a798b6617587a390a380a3a2739143a07287a175a19671a471a37143719731703186217621) = box27686_29_gram2634_run0 :=
  box27686_29_gram2634_run0_eq

def box27686_29_gram2634 : Tree 12 := .close 31 0x90a898b68073967197318621762182a0a94086b982a781a721a798b6617587a390a380a3a2739143a07287a175a19671a471a37143719731703186217621
private theorem box27686_29_gram2634_checked : box27686_29_gram2634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2632_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2634_run (by decide +kernel)

def box27686_29_gram2632 : Tree 12 := .split 66 0x86b998b661a59671a6218621762186b998b661a59671a6218621762186b921a798b661a5a273827321739671a6218621762132a086b921a761a5a2738273217382a19671a621762132a0a94021a761a5a2732173a05197315031a62132a09840a27321738073914390435371403132a084a743a7617587a3a27387a175a1a471a371a051 1 7 (-56903990603014) box27686_29_gram2633 box27686_29_gram2634
private theorem box27686_29_gram2632_checked : box27686_29_gram2632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2631_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2632_run box27686_29_gram2632_left_eq box27686_29_gram2632_right_eq box27686_29_gram2633_checked box27686_29_gram2634_checked

private def box27686_29_gram2635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2631_right.bind (run row27686Orientation.signs 32 0x76323261763163b996b8b39898b661a59671a6218621762163219840974086b996b821a798b661a590a3a273827321739671a6218621762132a0a9409840974086b984a721a798b661a590a3a273827381732173807370a287a19671a6218621762132a0a9409840974086b984a721a798b661a590a3a273827381732173807370a287a19671a05197315031a6218621762132a0a9409840974084a721a761a590a3a2738273817321738073914387a153714031a62132a0a94043a732a721a7617587a3a27375a1a471a371a051))).map Grid.toRows)
private def box27686_29_gram2635_run0 : Option (Grid 12) := box27686_29_gram2635_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2635_run0_eq : (box27686_29_gram2631_right.bind (run row27686Orientation.signs 32 0x76323261763163b996b8b39898b661a59671a6218621762163219840974086b996b821a798b661a590a3a273827321739671a6218621762132a0a9409840974086b984a721a798b661a590a3a273827381732173807370a287a19671a6218621762132a0a9409840974086b984a721a798b661a590a3a273827381732173807370a287a19671a05197315031a6218621762132a0a9409840974084a721a761a590a3a2738273817321738073914387a153714031a62132a0a94043a732a721a7617587a3a27375a1a471a371a051)) = box27686_29_gram2635_run0 := by decide +kernel

private def box27686_29_gram2635_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2635_run0.bind (run row27686Orientation.signs 32 0x76323261763163b996b8b39898b661a59671a6218621762163219840974086b996b821a798b661a590a3a273827321739671a6218621762132a0a9409840974086b984a721a798b661a590a3a273827381732173807370a287a19671a6218621762132a0a9409840974086b984a721a798b661a590a3a273827381732173807370a287a19671a05197315031a621))).map Grid.toRows)
private def box27686_29_gram2635_run32 : Option (Grid 12) := box27686_29_gram2635_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2635_run32_eq : (box27686_29_gram2635_run0.bind (run row27686Orientation.signs 32 0x76323261763163b996b8b39898b661a59671a6218621762163219840974086b996b821a798b661a590a3a273827321739671a6218621762132a0a9409840974086b984a721a798b661a590a3a273827381732173807370a287a19671a6218621762132a0a9409840974086b984a721a798b661a590a3a273827381732173807370a287a19671a05197315031a621)) = box27686_29_gram2635_run32 := by decide +kernel

private def box27686_29_gram2635_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2635_run32.bind (run row27686Orientation.signs 32 0x76323261763163b996b8b39898b661a59671a6218621762163219840974086b996b821a798b661a590a3a273827321739671a6218621762132a0a9409840974086b984a721a798b661a590a3a273))).map Grid.toRows)
private def box27686_29_gram2635_run64 : Option (Grid 12) := box27686_29_gram2635_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2635_run64_eq : (box27686_29_gram2635_run32.bind (run row27686Orientation.signs 32 0x76323261763163b996b8b39898b661a59671a6218621762163219840974086b996b821a798b661a590a3a273827321739671a6218621762132a0a9409840974086b984a721a798b661a590a3a273)) = box27686_29_gram2635_run64 := by decide +kernel

private def box27686_29_gram2635_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2635_run64.bind (run row27686Orientation.signs 7 0x76323261763163b996b8b39898b6))).map Grid.toRows)
private def box27686_29_gram2635_run96 : Option (Grid 12) := box27686_29_gram2635_run96Rows.map Grid.ofRows
private theorem box27686_29_gram2635_run96_eq : (box27686_29_gram2635_run64.bind (run row27686Orientation.signs 7 0x76323261763163b996b8b39898b6)) = box27686_29_gram2635_run96 := by decide +kernel

private theorem box27686_29_gram2635_run : box27686_29_gram2631_right.bind (run row27686Orientation.signs 103 0x76323261763163b996b8b39898b661a59671a6218621762163219840974086b996b821a798b661a590a3a273827321739671a6218621762132a0a9409840974086b984a721a798b661a590a3a273827381732173807370a287a19671a6218621762132a0a9409840974086b984a721a798b661a590a3a273827381732173807370a287a19671a05197315031a6218621762132a0a9409840974084a721a761a590a3a2738273817321738073914387a153714031a62132a0a94043a732a721a7617587a3a27375a1a471a371a051) = box27686_29_gram2635_run96 :=
  run_from_eq row27686Orientation.signs 32 71 0x76323261763163b996b8b39898b661a59671a6218621762163219840974086b996b821a798b661a590a3a273827321739671a6218621762132a0a9409840974086b984a721a798b661a590a3a273827381732173807370a287a19671a6218621762132a0a9409840974086b984a721a798b661a590a3a273827381732173807370a287a19671a05197315031a6218621762132a0a9409840974084a721a761a590a3a2738273817321738073914387a153714031a62132a0a94043a732a721a7617587a3a27375a1a471a371a051 box27686_29_gram2635_run0_eq (run_from_eq row27686Orientation.signs 32 39 0x76323261763163b996b8b39898b661a59671a6218621762163219840974086b996b821a798b661a590a3a273827321739671a6218621762132a0a9409840974086b984a721a798b661a590a3a273827381732173807370a287a19671a6218621762132a0a9409840974086b984a721a798b661a590a3a273827381732173807370a287a19671a05197315031a621 box27686_29_gram2635_run32_eq (run_from_eq row27686Orientation.signs 32 7 0x76323261763163b996b8b39898b661a59671a6218621762163219840974086b996b821a798b661a590a3a273827321739671a6218621762132a0a9409840974086b984a721a798b661a590a3a273 box27686_29_gram2635_run64_eq (box27686_29_gram2635_run96_eq)))

def box27686_29_gram2635 : Tree 12 := .close 103 0x76323261763163b996b8b39898b661a59671a6218621762163219840974086b996b821a798b661a590a3a273827321739671a6218621762132a0a9409840974086b984a721a798b661a590a3a273827381732173807370a287a19671a6218621762132a0a9409840974086b984a721a798b661a590a3a273827381732173807370a287a19671a05197315031a6218621762132a0a9409840974084a721a761a590a3a2738273817321738073914387a153714031a62132a0a94043a732a721a7617587a3a27375a1a471a371a051
private theorem box27686_29_gram2635_checked : box27686_29_gram2635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2631_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2635_run (by decide +kernel)

def box27686_29_gram2631 : Tree 12 := .split 26 0x2173762132a021a76175a2732173762121a761a5a6537653904363525031403132a0a27352732173a073a072a371537143717031 1 10 (147453632121714) box27686_29_gram2632 box27686_29_gram2635
private theorem box27686_29_gram2631_checked : box27686_29_gram2631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2625_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2631_run box27686_29_gram2631_left_eq box27686_29_gram2631_right_eq box27686_29_gram2632_checked box27686_29_gram2635_checked

def box27686_29_gram2625 : Tree 12 := .split 5 0x50736372327075a17031 3 7 (62495161038212) box27686_29_gram2626 box27686_29_gram2631
private theorem box27686_29_gram2625_checked : box27686_29_gram2625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2617_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2625_run box27686_29_gram2625_left_eq box27686_29_gram2625_right_eq box27686_29_gram2626_checked box27686_29_gram2631_checked

def box27686_29_gram2617 : Tree 12 := .split 0 0x0 1 7 (-62419363790849) box27686_29_gram2618 box27686_29_gram2625
theorem box27686_29_gram2617_checked : box27686_29_gram2617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2616_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2617_run box27686_29_gram2617_left_eq box27686_29_gram2617_right_eq box27686_29_gram2618_checked box27686_29_gram2625_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
