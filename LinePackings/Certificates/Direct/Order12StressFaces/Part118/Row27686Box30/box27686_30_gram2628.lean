module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_30_gram2628_run : box27686_30_gram2618_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2618_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2618_right

private def box27686_30_gram2628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2618_right 0 0 1 7 (-62734214503372) false).map Grid.toRows)
private def box27686_30_gram2628_left : Option (Grid 12) := box27686_30_gram2628_leftRows.map Grid.ofRows
private theorem box27686_30_gram2628_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2618_right 0 0 1 7 (-62734214503372) false = box27686_30_gram2628_left := by decide +kernel

private def box27686_30_gram2628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2618_right 0 0 1 7 (-62734214503372) true).map Grid.toRows)
private def box27686_30_gram2628_right : Option (Grid 12) := box27686_30_gram2628_rightRows.map Grid.ofRows
private theorem box27686_30_gram2628_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2618_right 0 0 1 7 (-62734214503372) true = box27686_30_gram2628_right := by decide +kernel

private def box27686_30_gram2629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2628_left.bind (run row27686Orientation.signs 5 0x43a775a1a471a3717031))).map Grid.toRows)
private def box27686_30_gram2629_run0 : Option (Grid 12) := box27686_30_gram2629_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2629_run0_eq : (box27686_30_gram2628_left.bind (run row27686Orientation.signs 5 0x43a775a1a471a3717031)) = box27686_30_gram2629_run0 := by decide +kernel

private theorem box27686_30_gram2629_run : box27686_30_gram2628_left.bind (run row27686Orientation.signs 5 0x43a775a1a471a3717031) = box27686_30_gram2629_run0 :=
  box27686_30_gram2629_run0_eq

private def box27686_30_gram2629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2629_run0 0 0 3 7 (51137553204794) false).map Grid.toRows)
private def box27686_30_gram2629_left : Option (Grid 12) := box27686_30_gram2629_leftRows.map Grid.ofRows
private theorem box27686_30_gram2629_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2629_run0 0 0 3 7 (51137553204794) false = box27686_30_gram2629_left := by decide +kernel

private def box27686_30_gram2629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2629_run0 0 0 3 7 (51137553204794) true).map Grid.toRows)
private def box27686_30_gram2629_right : Option (Grid 12) := box27686_30_gram2629_rightRows.map Grid.ofRows
private theorem box27686_30_gram2629_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2629_run0 0 0 3 7 (51137553204794) true = box27686_30_gram2629_right := by decide +kernel

private def box27686_30_gram2630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2629_left.bind (run row27686Orientation.signs 27 0x61a5a62161a5a62161a5a62161a5a621974061a5a2732173a653765390436352973140313270527391436372a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram2630_run0 : Option (Grid 12) := box27686_30_gram2630_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2630_run0_eq : (box27686_30_gram2629_left.bind (run row27686Orientation.signs 27 0x61a5a62161a5a62161a5a62161a5a621974061a5a2732173a653765390436352973140313270527391436372a3715371437170313270)) = box27686_30_gram2630_run0 := by decide +kernel

private theorem box27686_30_gram2630_run : box27686_30_gram2629_left.bind (run row27686Orientation.signs 27 0x61a5a62161a5a62161a5a62161a5a621974061a5a2732173a653765390436352973140313270527391436372a3715371437170313270) = box27686_30_gram2630_run0 :=
  box27686_30_gram2630_run0_eq

private def box27686_30_gram2630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2630_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2630_left : Option (Grid 12) := box27686_30_gram2630_leftRows.map Grid.ofRows
private theorem box27686_30_gram2630_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2630_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2630_left := by decide +kernel

private def box27686_30_gram2630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2630_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2630_right : Option (Grid 12) := box27686_30_gram2630_rightRows.map Grid.ofRows
private theorem box27686_30_gram2630_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2630_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2630_right := by decide +kernel

private def box27686_30_gram2631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2630_left.bind (run row27686Orientation.signs 32 0x409898b680738732967184718261862198409740914086b961a584938193978398738273807391439043967184714031a6217621984084a743a761a587a380a3a273a07382a1a471a371a621))).map Grid.toRows)
private def box27686_30_gram2631_run0 : Option (Grid 12) := box27686_30_gram2631_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2631_run0_eq : (box27686_30_gram2630_left.bind (run row27686Orientation.signs 32 0x409898b680738732967184718261862198409740914086b961a584938193978398738273807391439043967184714031a6217621984084a743a761a587a380a3a273a07382a1a471a371a621)) = box27686_30_gram2631_run0 := by decide +kernel

private def box27686_30_gram2631_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2631_run0.bind (run row27686Orientation.signs 6 0x409898b68073873296718471))).map Grid.toRows)
private def box27686_30_gram2631_run32 : Option (Grid 12) := box27686_30_gram2631_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2631_run32_eq : (box27686_30_gram2631_run0.bind (run row27686Orientation.signs 6 0x409898b68073873296718471)) = box27686_30_gram2631_run32 := by decide +kernel

private theorem box27686_30_gram2631_run : box27686_30_gram2630_left.bind (run row27686Orientation.signs 38 0x409898b680738732967184718261862198409740914086b961a584938193978398738273807391439043967184714031a6217621984084a743a761a587a380a3a273a07382a1a471a371a621) = box27686_30_gram2631_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x409898b680738732967184718261862198409740914086b961a584938193978398738273807391439043967184714031a6217621984084a743a761a587a380a3a273a07382a1a471a371a621 box27686_30_gram2631_run0_eq (box27686_30_gram2631_run32_eq)

def box27686_30_gram2631 : Tree 12 := .close 38 0x409898b680738732967184718261862198409740914086b961a584938193978398738273807391439043967184714031a6217621984084a743a761a587a380a3a273a07382a1a471a371a621
private theorem box27686_30_gram2631_checked : box27686_30_gram2631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2630_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2631_run (by decide +kernel)

private def box27686_30_gram2632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2630_right.bind (run row27686Orientation.signs 32 0x86b996b898b698739671973186217621974086b961a587a381939873827391439671a3414031a6217621984084a743a761a587a380a3a273a073807387a182a1a471a371a621))).map Grid.toRows)
private def box27686_30_gram2632_run0 : Option (Grid 12) := box27686_30_gram2632_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2632_run0_eq : (box27686_30_gram2630_right.bind (run row27686Orientation.signs 32 0x86b996b898b698739671973186217621974086b961a587a381939873827391439671a3414031a6217621984084a743a761a587a380a3a273a073807387a182a1a471a371a621)) = box27686_30_gram2632_run0 := by decide +kernel

private def box27686_30_gram2632_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2632_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6))).map Grid.toRows)
private def box27686_30_gram2632_run32 : Option (Grid 12) := box27686_30_gram2632_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2632_run32_eq : (box27686_30_gram2632_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6)) = box27686_30_gram2632_run32 := by decide +kernel

private theorem box27686_30_gram2632_run : box27686_30_gram2630_right.bind (run row27686Orientation.signs 35 0x86b996b898b698739671973186217621974086b961a587a381939873827391439671a3414031a6217621984084a743a761a587a380a3a273a073807387a182a1a471a371a621) = box27686_30_gram2632_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x86b996b898b698739671973186217621974086b961a587a381939873827391439671a3414031a6217621984084a743a761a587a380a3a273a073807387a182a1a471a371a621 box27686_30_gram2632_run0_eq (box27686_30_gram2632_run32_eq)

def box27686_30_gram2632 : Tree 12 := .close 35 0x86b996b898b698739671973186217621974086b961a587a381939873827391439671a3414031a6217621984084a743a761a587a380a3a273a073807387a182a1a471a371a621
private theorem box27686_30_gram2632_checked : box27686_30_gram2632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2630_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2632_run (by decide +kernel)

def box27686_30_gram2630 : Tree 12 := .split 27 0x61a5a62161a5a62161a5a62161a5a621974061a5a2732173a653765390436352973140313270527391436372a3715371437170313270 1 10 (136536296550634) box27686_30_gram2631 box27686_30_gram2632
private theorem box27686_30_gram2630_checked : box27686_30_gram2630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2629_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2630_run box27686_30_gram2630_left_eq box27686_30_gram2630_right_eq box27686_30_gram2631_checked box27686_30_gram2632_checked

private def box27686_30_gram2633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2629_right.bind (run row27686Orientation.signs 29 0x6175762161a576a2a62161a5a62161a5a62161a5a65363529740a273527321739143904397414031327043a787a391436372a371537170313270))).map Grid.toRows)
private def box27686_30_gram2633_run0 : Option (Grid 12) := box27686_30_gram2633_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2633_run0_eq : (box27686_30_gram2629_right.bind (run row27686Orientation.signs 29 0x6175762161a576a2a62161a5a62161a5a62161a5a65363529740a273527321739143904397414031327043a787a391436372a371537170313270)) = box27686_30_gram2633_run0 := by decide +kernel

private theorem box27686_30_gram2633_run : box27686_30_gram2629_right.bind (run row27686Orientation.signs 29 0x6175762161a576a2a62161a5a62161a5a62161a5a65363529740a273527321739143904397414031327043a787a391436372a371537170313270) = box27686_30_gram2633_run0 :=
  box27686_30_gram2633_run0_eq

private def box27686_30_gram2633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2633_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2633_left : Option (Grid 12) := box27686_30_gram2633_leftRows.map Grid.ofRows
private theorem box27686_30_gram2633_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2633_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2633_left := by decide +kernel

private def box27686_30_gram2633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2633_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2633_right : Option (Grid 12) := box27686_30_gram2633_rightRows.map Grid.ofRows
private theorem box27686_30_gram2633_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2633_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2633_right := by decide +kernel

private def box27686_30_gram2634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2633_left.bind (run row27686Orientation.signs 32 0x409898b696718471862176219840974086b961a58493819397839873827380739143967184714031a6217621984084a743a761a587a380a3a273a07382a1a471a371a621))).map Grid.toRows)
private def box27686_30_gram2634_run0 : Option (Grid 12) := box27686_30_gram2634_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2634_run0_eq : (box27686_30_gram2633_left.bind (run row27686Orientation.signs 32 0x409898b696718471862176219840974086b961a58493819397839873827380739143967184714031a6217621984084a743a761a587a380a3a273a07382a1a471a371a621)) = box27686_30_gram2634_run0 := by decide +kernel

private def box27686_30_gram2634_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2634_run0.bind (run row27686Orientation.signs 2 0x409898b6))).map Grid.toRows)
private def box27686_30_gram2634_run32 : Option (Grid 12) := box27686_30_gram2634_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2634_run32_eq : (box27686_30_gram2634_run0.bind (run row27686Orientation.signs 2 0x409898b6)) = box27686_30_gram2634_run32 := by decide +kernel

private theorem box27686_30_gram2634_run : box27686_30_gram2633_left.bind (run row27686Orientation.signs 34 0x409898b696718471862176219840974086b961a58493819397839873827380739143967184714031a6217621984084a743a761a587a380a3a273a07382a1a471a371a621) = box27686_30_gram2634_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x409898b696718471862176219840974086b961a58493819397839873827380739143967184714031a6217621984084a743a761a587a380a3a273a07382a1a471a371a621 box27686_30_gram2634_run0_eq (box27686_30_gram2634_run32_eq)

def box27686_30_gram2634 : Tree 12 := .close 34 0x409898b696718471862176219840974086b961a58493819397839873827380739143967184714031a6217621984084a743a761a587a380a3a273a07382a1a471a371a621
private theorem box27686_30_gram2634_checked : box27686_30_gram2634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2633_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2634_run (by decide +kernel)

private def box27686_30_gram2635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2633_right.bind (run row27686Orientation.signs 29 0x86b996b898b698739671974186217621974086b961a5819398738273914396714031a621984084a743a7617587a3a273807387a175a1a471a371))).map Grid.toRows)
private def box27686_30_gram2635_run0 : Option (Grid 12) := box27686_30_gram2635_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2635_run0_eq : (box27686_30_gram2633_right.bind (run row27686Orientation.signs 29 0x86b996b898b698739671974186217621974086b961a5819398738273914396714031a621984084a743a7617587a3a273807387a175a1a471a371)) = box27686_30_gram2635_run0 := by decide +kernel

private theorem box27686_30_gram2635_run : box27686_30_gram2633_right.bind (run row27686Orientation.signs 29 0x86b996b898b698739671974186217621974086b961a5819398738273914396714031a621984084a743a7617587a3a273807387a175a1a471a371) = box27686_30_gram2635_run0 :=
  box27686_30_gram2635_run0_eq

def box27686_30_gram2635 : Tree 12 := .close 29 0x86b996b898b698739671974186217621974086b961a5819398738273914396714031a621984084a743a7617587a3a273807387a175a1a471a371
private theorem box27686_30_gram2635_checked : box27686_30_gram2635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2633_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2635_run (by decide +kernel)

def box27686_30_gram2633 : Tree 12 := .split 29 0x6175762161a576a2a62161a5a62161a5a62161a5a65363529740a273527321739143904397414031327043a787a391436372a371537170313270 1 10 (136536296550634) box27686_30_gram2634 box27686_30_gram2635
private theorem box27686_30_gram2633_checked : box27686_30_gram2633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2629_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2633_run box27686_30_gram2633_left_eq box27686_30_gram2633_right_eq box27686_30_gram2634_checked box27686_30_gram2635_checked

def box27686_30_gram2629 : Tree 12 := .split 5 0x43a775a1a471a3717031 3 7 (51137553204794) box27686_30_gram2630 box27686_30_gram2633
private theorem box27686_30_gram2629_checked : box27686_30_gram2629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2628_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2629_run box27686_30_gram2629_left_eq box27686_30_gram2629_right_eq box27686_30_gram2630_checked box27686_30_gram2633_checked

private def box27686_30_gram2636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2628_right.bind (run row27686Orientation.signs 9 0x527363725371327043a775a1a471a3717031))).map Grid.toRows)
private def box27686_30_gram2636_run0 : Option (Grid 12) := box27686_30_gram2636_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2636_run0_eq : (box27686_30_gram2628_right.bind (run row27686Orientation.signs 9 0x527363725371327043a775a1a471a3717031)) = box27686_30_gram2636_run0 := by decide +kernel

private theorem box27686_30_gram2636_run : box27686_30_gram2628_right.bind (run row27686Orientation.signs 9 0x527363725371327043a775a1a471a3717031) = box27686_30_gram2636_run0 :=
  box27686_30_gram2636_run0_eq

private def box27686_30_gram2636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2636_run0 0 0 3 7 (51137553204794) false).map Grid.toRows)
private def box27686_30_gram2636_left : Option (Grid 12) := box27686_30_gram2636_leftRows.map Grid.ofRows
private theorem box27686_30_gram2636_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2636_run0 0 0 3 7 (51137553204794) false = box27686_30_gram2636_left := by decide +kernel

private def box27686_30_gram2636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2636_run0 0 0 3 7 (51137553204794) true).map Grid.toRows)
private def box27686_30_gram2636_right : Option (Grid 12) := box27686_30_gram2636_rightRows.map Grid.ofRows
private theorem box27686_30_gram2636_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2636_run0 0 0 3 7 (51137553204794) true = box27686_30_gram2636_right := by decide +kernel

private def box27686_30_gram2637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2636_left.bind (run row27686Orientation.signs 32 0x61a5a621327061a5a27321737051a621327061a550737051a621a2732173507376537051973150314031327061a587a35073a65391436352a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram2637_run0 : Option (Grid 12) := box27686_30_gram2637_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2637_run0_eq : (box27686_30_gram2636_left.bind (run row27686Orientation.signs 32 0x61a5a621327061a5a27321737051a621327061a550737051a621a2732173507376537051973150314031327061a587a35073a65391436352a3715371437170313270)) = box27686_30_gram2637_run0 := by decide +kernel

private def box27686_30_gram2637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2637_run0.bind (run row27686Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box27686_30_gram2637_run32 : Option (Grid 12) := box27686_30_gram2637_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2637_run32_eq : (box27686_30_gram2637_run0.bind (run row27686Orientation.signs 1 0x61a5)) = box27686_30_gram2637_run32 := by decide +kernel

private theorem box27686_30_gram2637_run : box27686_30_gram2636_left.bind (run row27686Orientation.signs 33 0x61a5a621327061a5a27321737051a621327061a550737051a621a2732173507376537051973150314031327061a587a35073a65391436352a3715371437170313270) = box27686_30_gram2637_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x61a5a621327061a5a27321737051a621327061a550737051a621a2732173507376537051973150314031327061a587a35073a65391436352a3715371437170313270 box27686_30_gram2637_run0_eq (box27686_30_gram2637_run32_eq)

private def box27686_30_gram2637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2637_run32 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2637_left : Option (Grid 12) := box27686_30_gram2637_leftRows.map Grid.ofRows
private theorem box27686_30_gram2637_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2637_run32 0 0 1 10 (136536296550634) false = box27686_30_gram2637_left := by decide +kernel

private def box27686_30_gram2637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2637_run32 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2637_right : Option (Grid 12) := box27686_30_gram2637_rightRows.map Grid.ofRows
private theorem box27686_30_gram2637_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2637_run32 0 0 1 10 (136536296550634) true = box27686_30_gram2637_right := by decide +kernel

private def box27686_30_gram2638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2637_left.bind (run row27686Orientation.signs 32 0x96b898b69671973186217621984086b961a58493827381738073914390439671847170514031a6217621984084a743a761a587a380a3a273a073807387a175a182a1a471a371a621))).map Grid.toRows)
private def box27686_30_gram2638_run0 : Option (Grid 12) := box27686_30_gram2638_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2638_run0_eq : (box27686_30_gram2637_left.bind (run row27686Orientation.signs 32 0x96b898b69671973186217621984086b961a58493827381738073914390439671847170514031a6217621984084a743a761a587a380a3a273a073807387a175a182a1a471a371a621)) = box27686_30_gram2638_run0 := by decide +kernel

private def box27686_30_gram2638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2638_run0.bind (run row27686Orientation.signs 4 0x96b898b696719731))).map Grid.toRows)
private def box27686_30_gram2638_run32 : Option (Grid 12) := box27686_30_gram2638_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2638_run32_eq : (box27686_30_gram2638_run0.bind (run row27686Orientation.signs 4 0x96b898b696719731)) = box27686_30_gram2638_run32 := by decide +kernel

private theorem box27686_30_gram2638_run : box27686_30_gram2637_left.bind (run row27686Orientation.signs 36 0x96b898b69671973186217621984086b961a58493827381738073914390439671847170514031a6217621984084a743a761a587a380a3a273a073807387a175a182a1a471a371a621) = box27686_30_gram2638_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x96b898b69671973186217621984086b961a58493827381738073914390439671847170514031a6217621984084a743a761a587a380a3a273a073807387a175a182a1a471a371a621 box27686_30_gram2638_run0_eq (box27686_30_gram2638_run32_eq)

def box27686_30_gram2638 : Tree 12 := .close 36 0x96b898b69671973186217621984086b961a58493827381738073914390439671847170514031a6217621984084a743a761a587a380a3a273a073807387a175a182a1a471a371a621
private theorem box27686_30_gram2638_checked : box27686_30_gram2638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2637_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2638_run (by decide +kernel)

private def box27686_30_gram2639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2637_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6862186b996b898b661a586b996b898b686b996b898b69671a6218621762192a086b998b661a582735273217396716471a6218621762132a0984086b984a798b661a592a390a3a273827381732173807387a196718261a6218621762132a0a940984086b984a798b661a590a3a273827381732173807387a182a19671a6218621762132a0a940984086b998b661a590a3a27382738173217382a19671a6218621762132a0a940984086b984a798b661a590a3a27382732173807387a182a19671a6218621762132a0a940984086b984a761a5a273827381732173807387a182a19671a051705197315031a621762132a0984084a761a5a27381732173a07380739143904387a1537170514031a62132a043a761a587a3a2738173a07387a175a1a471a371a051a621))).map Grid.toRows)
private def box27686_30_gram2639_run0 : Option (Grid 12) := box27686_30_gram2639_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2639_run0_eq : (box27686_30_gram2637_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6862186b996b898b661a586b996b898b686b996b898b69671a6218621762192a086b998b661a582735273217396716471a6218621762132a0984086b984a798b661a592a390a3a273827381732173807387a196718261a6218621762132a0a940984086b984a798b661a590a3a273827381732173807387a182a19671a6218621762132a0a940984086b998b661a590a3a27382738173217382a19671a6218621762132a0a940984086b984a798b661a590a3a27382732173807387a182a19671a6218621762132a0a940984086b984a761a5a273827381732173807387a182a19671a051705197315031a621762132a0984084a761a5a27381732173a07380739143904387a1537170514031a62132a043a761a587a3a2738173a07387a175a1a471a371a051a621)) = box27686_30_gram2639_run0 := by decide +kernel

private def box27686_30_gram2639_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2639_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6862186b996b898b661a586b996b898b686b996b898b69671a6218621762192a086b998b661a582735273217396716471a6218621762132a0984086b984a798b661a592a390a3a273827381732173807387a196718261a6218621762132a0a940984086b984a798b661a590a3a273827381732173807387a182a19671a6218621762132a0a940984086b998b661a590a3a27382738173217382a19671a6218621762132a0a940984086b984a798b661a590a3a27382732173807387a182a19671a6218621762132a0a940984086b984a761a5a273827381732173807387a182a19671a05170519731))).map Grid.toRows)
private def box27686_30_gram2639_run32 : Option (Grid 12) := box27686_30_gram2639_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2639_run32_eq : (box27686_30_gram2639_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6862186b996b898b661a586b996b898b686b996b898b69671a6218621762192a086b998b661a582735273217396716471a6218621762132a0984086b984a798b661a592a390a3a273827381732173807387a196718261a6218621762132a0a940984086b984a798b661a590a3a273827381732173807387a182a19671a6218621762132a0a940984086b998b661a590a3a27382738173217382a19671a6218621762132a0a940984086b984a798b661a590a3a27382732173807387a182a19671a6218621762132a0a940984086b984a761a5a273827381732173807387a182a19671a05170519731)) = box27686_30_gram2639_run32 := by decide +kernel

private def box27686_30_gram2639_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2639_run32.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6862186b996b898b661a586b996b898b686b996b898b69671a6218621762192a086b998b661a582735273217396716471a6218621762132a0984086b984a798b661a592a390a3a273827381732173807387a196718261a6218621762132a0a940984086b984a798b661a590a3a273827381732173807387a182a19671a6218621762132a0a940984086b998b661a590a3a27382738173217382a19671a6218621762132a0a9409840))).map Grid.toRows)
private def box27686_30_gram2639_run64 : Option (Grid 12) := box27686_30_gram2639_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2639_run64_eq : (box27686_30_gram2639_run32.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6862186b996b898b661a586b996b898b686b996b898b69671a6218621762192a086b998b661a582735273217396716471a6218621762132a0984086b984a798b661a592a390a3a273827381732173807387a196718261a6218621762132a0a940984086b984a798b661a590a3a273827381732173807387a182a19671a6218621762132a0a940984086b998b661a590a3a27382738173217382a19671a6218621762132a0a9409840)) = box27686_30_gram2639_run64 := by decide +kernel

private def box27686_30_gram2639_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2639_run64.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6862186b996b898b661a586b996b898b686b996b898b69671a6218621762192a086b998b661a582735273217396716471a6218621762132a0984086b984a798b661a592a390a3a273827381732173807387a196718261a6218621762132a0a940984086b984a798b6))).map Grid.toRows)
private def box27686_30_gram2639_run96 : Option (Grid 12) := box27686_30_gram2639_run96Rows.map Grid.ofRows
private theorem box27686_30_gram2639_run96_eq : (box27686_30_gram2639_run64.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6862186b996b898b661a586b996b898b686b996b898b69671a6218621762192a086b998b661a582735273217396716471a6218621762132a0984086b984a798b661a592a390a3a273827381732173807387a196718261a6218621762132a0a940984086b984a798b6)) = box27686_30_gram2639_run96 := by decide +kernel

private def box27686_30_gram2639_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2639_run96.bind (run row27686Orientation.signs 24 0x63b996b8b39898b6862186b996b898b661a586b996b898b686b996b898b69671a6218621762192a086b998b661a58273))).map Grid.toRows)
private def box27686_30_gram2639_run128 : Option (Grid 12) := box27686_30_gram2639_run128Rows.map Grid.ofRows
private theorem box27686_30_gram2639_run128_eq : (box27686_30_gram2639_run96.bind (run row27686Orientation.signs 24 0x63b996b8b39898b6862186b996b898b661a586b996b898b686b996b898b69671a6218621762192a086b998b661a58273)) = box27686_30_gram2639_run128 := by decide +kernel

private theorem box27686_30_gram2639_run : box27686_30_gram2637_right.bind (run row27686Orientation.signs 152 0x63b996b8b39898b6862186b996b898b661a586b996b898b686b996b898b69671a6218621762192a086b998b661a582735273217396716471a6218621762132a0984086b984a798b661a592a390a3a273827381732173807387a196718261a6218621762132a0a940984086b984a798b661a590a3a273827381732173807387a182a19671a6218621762132a0a940984086b998b661a590a3a27382738173217382a19671a6218621762132a0a940984086b984a798b661a590a3a27382732173807387a182a19671a6218621762132a0a940984086b984a761a5a273827381732173807387a182a19671a051705197315031a621762132a0984084a761a5a27381732173a07380739143904387a1537170514031a62132a043a761a587a3a2738173a07387a175a1a471a371a051a621) = box27686_30_gram2639_run128 :=
  run_from_eq row27686Orientation.signs 32 120 0x63b996b8b39898b6862186b996b898b661a586b996b898b686b996b898b69671a6218621762192a086b998b661a582735273217396716471a6218621762132a0984086b984a798b661a592a390a3a273827381732173807387a196718261a6218621762132a0a940984086b984a798b661a590a3a273827381732173807387a182a19671a6218621762132a0a940984086b998b661a590a3a27382738173217382a19671a6218621762132a0a940984086b984a798b661a590a3a27382732173807387a182a19671a6218621762132a0a940984086b984a761a5a273827381732173807387a182a19671a051705197315031a621762132a0984084a761a5a27381732173a07380739143904387a1537170514031a62132a043a761a587a3a2738173a07387a175a1a471a371a051a621 box27686_30_gram2639_run0_eq (run_from_eq row27686Orientation.signs 32 88 0x63b996b8b39898b6862186b996b898b661a586b996b898b686b996b898b69671a6218621762192a086b998b661a582735273217396716471a6218621762132a0984086b984a798b661a592a390a3a273827381732173807387a196718261a6218621762132a0a940984086b984a798b661a590a3a273827381732173807387a182a19671a6218621762132a0a940984086b998b661a590a3a27382738173217382a19671a6218621762132a0a940984086b984a798b661a590a3a27382732173807387a182a19671a6218621762132a0a940984086b984a761a5a273827381732173807387a182a19671a05170519731 box27686_30_gram2639_run32_eq (run_from_eq row27686Orientation.signs 32 56 0x63b996b8b39898b6862186b996b898b661a586b996b898b686b996b898b69671a6218621762192a086b998b661a582735273217396716471a6218621762132a0984086b984a798b661a592a390a3a273827381732173807387a196718261a6218621762132a0a940984086b984a798b661a590a3a273827381732173807387a182a19671a6218621762132a0a940984086b998b661a590a3a27382738173217382a19671a6218621762132a0a9409840 box27686_30_gram2639_run64_eq (run_from_eq row27686Orientation.signs 32 24 0x63b996b8b39898b6862186b996b898b661a586b996b898b686b996b898b69671a6218621762192a086b998b661a582735273217396716471a6218621762132a0984086b984a798b661a592a390a3a273827381732173807387a196718261a6218621762132a0a940984086b984a798b6 box27686_30_gram2639_run96_eq (box27686_30_gram2639_run128_eq))))

private def box27686_30_gram2639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2639_run128 0 0 1 7 (-57257907411744) false).map Grid.toRows)
private def box27686_30_gram2639_left : Option (Grid 12) := box27686_30_gram2639_leftRows.map Grid.ofRows
private theorem box27686_30_gram2639_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2639_run128 0 0 1 7 (-57257907411744) false = box27686_30_gram2639_left := by decide +kernel

private def box27686_30_gram2639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2639_run128 0 0 1 7 (-57257907411744) true).map Grid.toRows)
private def box27686_30_gram2639_right : Option (Grid 12) := box27686_30_gram2639_rightRows.map Grid.ofRows
private theorem box27686_30_gram2639_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2639_run128 0 0 1 7 (-57257907411744) true = box27686_30_gram2639_right := by decide +kernel

private def box27686_30_gram2640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2639_left.bind (run row27686Orientation.signs 9 0x765464937563765376325471637143716431))).map Grid.toRows)
private def box27686_30_gram2640_run0 : Option (Grid 12) := box27686_30_gram2640_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2640_run0_eq : (box27686_30_gram2639_left.bind (run row27686Orientation.signs 9 0x765464937563765376325471637143716431)) = box27686_30_gram2640_run0 := by decide +kernel

private theorem box27686_30_gram2640_run : box27686_30_gram2639_left.bind (run row27686Orientation.signs 9 0x765464937563765376325471637143716431) = box27686_30_gram2640_run0 :=
  box27686_30_gram2640_run0_eq

def box27686_30_gram2640 : Tree 12 := .close 9 0x765464937563765376325471637143716431
private theorem box27686_30_gram2640_checked : box27686_30_gram2640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2639_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2640_run (by decide +kernel)

private def box27686_30_gram2641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2639_right.bind (run row27686Orientation.signs 16 0x6354649354939563965364539543956254a19671a47163715371437164317621))).map Grid.toRows)
private def box27686_30_gram2641_run0 : Option (Grid 12) := box27686_30_gram2641_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2641_run0_eq : (box27686_30_gram2639_right.bind (run row27686Orientation.signs 16 0x6354649354939563965364539543956254a19671a47163715371437164317621)) = box27686_30_gram2641_run0 := by decide +kernel

private theorem box27686_30_gram2641_run : box27686_30_gram2639_right.bind (run row27686Orientation.signs 16 0x6354649354939563965364539543956254a19671a47163715371437164317621) = box27686_30_gram2641_run0 :=
  box27686_30_gram2641_run0_eq

def box27686_30_gram2641 : Tree 12 := .close 16 0x6354649354939563965364539543956254a19671a47163715371437164317621
private theorem box27686_30_gram2641_checked : box27686_30_gram2641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2639_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2641_run (by decide +kernel)

def box27686_30_gram2639 : Tree 12 := .split 152 0x63b996b8b39898b6862186b996b898b661a586b996b898b686b996b898b69671a6218621762192a086b998b661a582735273217396716471a6218621762132a0984086b984a798b661a592a390a3a273827381732173807387a196718261a6218621762132a0a940984086b984a798b661a590a3a273827381732173807387a182a19671a6218621762132a0a940984086b998b661a590a3a27382738173217382a19671a6218621762132a0a940984086b984a798b661a590a3a27382732173807387a182a19671a6218621762132a0a940984086b984a761a5a273827381732173807387a182a19671a051705197315031a621762132a0984084a761a5a27381732173a07380739143904387a1537170514031a62132a043a761a587a3a2738173a07387a175a1a471a371a051a621 1 7 (-57257907411744) box27686_30_gram2640 box27686_30_gram2641
private theorem box27686_30_gram2639_checked : box27686_30_gram2639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2637_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2639_run box27686_30_gram2639_left_eq box27686_30_gram2639_right_eq box27686_30_gram2640_checked box27686_30_gram2641_checked

def box27686_30_gram2637 : Tree 12 := .split 33 0x61a5a621327061a5a27321737051a621327061a550737051a621a2732173507376537051973150314031327061a587a35073a65391436352a3715371437170313270 1 10 (136536296550634) box27686_30_gram2638 box27686_30_gram2639
private theorem box27686_30_gram2637_checked : box27686_30_gram2637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2636_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2637_run box27686_30_gram2637_left_eq box27686_30_gram2637_right_eq box27686_30_gram2638_checked box27686_30_gram2639_checked

private def box27686_30_gram2642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2636_right.bind (run row27686Orientation.signs 27 0x61a5a62161a5a62161a5a621217397313270a273765391439043705150314031327043a761a587a35073a6536352a371537143717031))).map Grid.toRows)
private def box27686_30_gram2642_run0 : Option (Grid 12) := box27686_30_gram2642_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2642_run0_eq : (box27686_30_gram2636_right.bind (run row27686Orientation.signs 27 0x61a5a62161a5a62161a5a621217397313270a273765391439043705150314031327043a761a587a35073a6536352a371537143717031)) = box27686_30_gram2642_run0 := by decide +kernel

private theorem box27686_30_gram2642_run : box27686_30_gram2636_right.bind (run row27686Orientation.signs 27 0x61a5a62161a5a62161a5a621217397313270a273765391439043705150314031327043a761a587a35073a6536352a371537143717031) = box27686_30_gram2642_run0 :=
  box27686_30_gram2642_run0_eq

private def box27686_30_gram2642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2642_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2642_left : Option (Grid 12) := box27686_30_gram2642_leftRows.map Grid.ofRows
private theorem box27686_30_gram2642_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2642_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2642_left := by decide +kernel

private def box27686_30_gram2642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2642_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2642_right : Option (Grid 12) := box27686_30_gram2642_rightRows.map Grid.ofRows
private theorem box27686_30_gram2642_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2642_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2642_right := by decide +kernel

private def box27686_30_gram2643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2642_left.bind (run row27686Orientation.signs 28 0x96b898b6967186217621984086b961a5849382738173807396718471a6217621984084a761a587a380a3a273a073807387a1a471a371a621))).map Grid.toRows)
private def box27686_30_gram2643_run0 : Option (Grid 12) := box27686_30_gram2643_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2643_run0_eq : (box27686_30_gram2642_left.bind (run row27686Orientation.signs 28 0x96b898b6967186217621984086b961a5849382738173807396718471a6217621984084a761a587a380a3a273a073807387a1a471a371a621)) = box27686_30_gram2643_run0 := by decide +kernel

private theorem box27686_30_gram2643_run : box27686_30_gram2642_left.bind (run row27686Orientation.signs 28 0x96b898b6967186217621984086b961a5849382738173807396718471a6217621984084a761a587a380a3a273a073807387a1a471a371a621) = box27686_30_gram2643_run0 :=
  box27686_30_gram2643_run0_eq

def box27686_30_gram2643 : Tree 12 := .close 28 0x96b898b6967186217621984086b961a5849382738173807396718471a6217621984084a761a587a380a3a273a073807387a1a471a371a621
private theorem box27686_30_gram2643_checked : box27686_30_gram2643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2642_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2643_run (by decide +kernel)

private def box27686_30_gram2644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2642_right.bind (run row27686Orientation.signs 32 0x769196719761763163b996b8b39898b661a59671a6218621762186b996b898b661a5a2738273217396718261a6218621762132a0984086b984a798b661a5a2738273217387a19671a6218621762132a0984086b984a798b661a58173807387a19671a051705197315031a62186217621984086b961a582738173807391439043967153714031a6217621984084a743a7617587a3a273807387a175a182a1a471a3717621))).map Grid.toRows)
private def box27686_30_gram2644_run0 : Option (Grid 12) := box27686_30_gram2644_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2644_run0_eq : (box27686_30_gram2642_right.bind (run row27686Orientation.signs 32 0x769196719761763163b996b8b39898b661a59671a6218621762186b996b898b661a5a2738273217396718261a6218621762132a0984086b984a798b661a5a2738273217387a19671a6218621762132a0984086b984a798b661a58173807387a19671a051705197315031a62186217621984086b961a582738173807391439043967153714031a6217621984084a743a7617587a3a273807387a175a182a1a471a3717621)) = box27686_30_gram2644_run0 := by decide +kernel

private def box27686_30_gram2644_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2644_run0.bind (run row27686Orientation.signs 32 0x769196719761763163b996b8b39898b661a59671a6218621762186b996b898b661a5a2738273217396718261a6218621762132a0984086b984a798b661a5a2738273217387a19671a6218621762132a0984086b984a798b661a58173807387a19671a051))).map Grid.toRows)
private def box27686_30_gram2644_run32 : Option (Grid 12) := box27686_30_gram2644_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2644_run32_eq : (box27686_30_gram2644_run0.bind (run row27686Orientation.signs 32 0x769196719761763163b996b8b39898b661a59671a6218621762186b996b898b661a5a2738273217396718261a6218621762132a0984086b984a798b661a5a2738273217387a19671a6218621762132a0984086b984a798b661a58173807387a19671a051)) = box27686_30_gram2644_run32 := by decide +kernel

private def box27686_30_gram2644_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2644_run32.bind (run row27686Orientation.signs 18 0x769196719761763163b996b8b39898b661a59671a6218621762186b996b898b661a5a273))).map Grid.toRows)
private def box27686_30_gram2644_run64 : Option (Grid 12) := box27686_30_gram2644_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2644_run64_eq : (box27686_30_gram2644_run32.bind (run row27686Orientation.signs 18 0x769196719761763163b996b8b39898b661a59671a6218621762186b996b898b661a5a273)) = box27686_30_gram2644_run64 := by decide +kernel

private theorem box27686_30_gram2644_run : box27686_30_gram2642_right.bind (run row27686Orientation.signs 82 0x769196719761763163b996b8b39898b661a59671a6218621762186b996b898b661a5a2738273217396718261a6218621762132a0984086b984a798b661a5a2738273217387a19671a6218621762132a0984086b984a798b661a58173807387a19671a051705197315031a62186217621984086b961a582738173807391439043967153714031a6217621984084a743a7617587a3a273807387a175a182a1a471a3717621) = box27686_30_gram2644_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x769196719761763163b996b8b39898b661a59671a6218621762186b996b898b661a5a2738273217396718261a6218621762132a0984086b984a798b661a5a2738273217387a19671a6218621762132a0984086b984a798b661a58173807387a19671a051705197315031a62186217621984086b961a582738173807391439043967153714031a6217621984084a743a7617587a3a273807387a175a182a1a471a3717621 box27686_30_gram2644_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x769196719761763163b996b8b39898b661a59671a6218621762186b996b898b661a5a2738273217396718261a6218621762132a0984086b984a798b661a5a2738273217387a19671a6218621762132a0984086b984a798b661a58173807387a19671a051 box27686_30_gram2644_run32_eq (box27686_30_gram2644_run64_eq))

def box27686_30_gram2644 : Tree 12 := .close 82 0x769196719761763163b996b8b39898b661a59671a6218621762186b996b898b661a5a2738273217396718261a6218621762132a0984086b984a798b661a5a2738273217387a19671a6218621762132a0984086b984a798b661a58173807387a19671a051705197315031a62186217621984086b961a582738173807391439043967153714031a6217621984084a743a7617587a3a273807387a175a182a1a471a3717621
private theorem box27686_30_gram2644_checked : box27686_30_gram2644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2642_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2644_run (by decide +kernel)

def box27686_30_gram2642 : Tree 12 := .split 27 0x61a5a62161a5a62161a5a621217397313270a273765391439043705150314031327043a761a587a35073a6536352a371537143717031 1 10 (136536296550634) box27686_30_gram2643 box27686_30_gram2644
private theorem box27686_30_gram2642_checked : box27686_30_gram2642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2636_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2642_run box27686_30_gram2642_left_eq box27686_30_gram2642_right_eq box27686_30_gram2643_checked box27686_30_gram2644_checked

def box27686_30_gram2636 : Tree 12 := .split 9 0x527363725371327043a775a1a471a3717031 3 7 (51137553204794) box27686_30_gram2637 box27686_30_gram2642
private theorem box27686_30_gram2636_checked : box27686_30_gram2636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2628_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2636_run box27686_30_gram2636_left_eq box27686_30_gram2636_right_eq box27686_30_gram2637_checked box27686_30_gram2642_checked

def box27686_30_gram2628 : Tree 12 := .split 0 0x0 1 7 (-62734214503372) box27686_30_gram2629 box27686_30_gram2636
theorem box27686_30_gram2628_checked : box27686_30_gram2628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2618_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2628_run box27686_30_gram2628_left_eq box27686_30_gram2628_right_eq box27686_30_gram2629_checked box27686_30_gram2636_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
