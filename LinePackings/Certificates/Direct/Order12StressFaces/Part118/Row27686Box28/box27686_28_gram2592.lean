module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_28_gram2592_run : box27686_28_gram2578_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2578_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2578_right

private def box27686_28_gram2592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2578_right 0 0 1 7 (-62104447762052) false).map Grid.toRows)
private def box27686_28_gram2592_left : Option (Grid 12) := box27686_28_gram2592_leftRows.map Grid.ofRows
private theorem box27686_28_gram2592_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2578_right 0 0 1 7 (-62104447762052) false = box27686_28_gram2592_left := by decide +kernel

private def box27686_28_gram2592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2578_right 0 0 1 7 (-62104447762052) true).map Grid.toRows)
private def box27686_28_gram2592_right : Option (Grid 12) := box27686_28_gram2592_rightRows.map Grid.ofRows
private theorem box27686_28_gram2592_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2578_right 0 0 1 7 (-62104447762052) true = box27686_28_gram2592_right := by decide +kernel

private def box27686_28_gram2593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2592_left.bind (run row27686Orientation.signs 18 0x76536372984080735371a05197314031327084a743a787a3a073507375a1a471a3717031))).map Grid.toRows)
private def box27686_28_gram2593_run0 : Option (Grid 12) := box27686_28_gram2593_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2593_run0_eq : (box27686_28_gram2592_left.bind (run row27686Orientation.signs 18 0x76536372984080735371a05197314031327084a743a787a3a073507375a1a471a3717031)) = box27686_28_gram2593_run0 := by decide +kernel

private theorem box27686_28_gram2593_run : box27686_28_gram2592_left.bind (run row27686Orientation.signs 18 0x76536372984080735371a05197314031327084a743a787a3a073507375a1a471a3717031) = box27686_28_gram2593_run0 :=
  box27686_28_gram2593_run0_eq

private def box27686_28_gram2593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2593_run0 0 0 3 7 (73883828969325) false).map Grid.toRows)
private def box27686_28_gram2593_left : Option (Grid 12) := box27686_28_gram2593_leftRows.map Grid.ofRows
private theorem box27686_28_gram2593_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2593_run0 0 0 3 7 (73883828969325) false = box27686_28_gram2593_left := by decide +kernel

private def box27686_28_gram2593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2593_run0 0 0 3 7 (73883828969325) true).map Grid.toRows)
private def box27686_28_gram2593_right : Option (Grid 12) := box27686_28_gram2593_rightRows.map Grid.ofRows
private theorem box27686_28_gram2593_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2593_run0 0 0 3 7 (73883828969325) true = box27686_28_gram2593_right := by decide +kernel

private def box27686_28_gram2594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2593_left.bind (run row27686Orientation.signs 32 0x81939840807387a18471819387a1984081936352847198408193987384719840974084938193527321738073914390436372503140313270984084a743a787a380a38493765390436372a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram2594_run0 : Option (Grid 12) := box27686_28_gram2594_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2594_run0_eq : (box27686_28_gram2593_left.bind (run row27686Orientation.signs 32 0x81939840807387a18471819387a1984081936352847198408193987384719840974084938193527321738073914390436372503140313270984084a743a787a380a38493765390436372a3715371437170313270)) = box27686_28_gram2594_run0 := by decide +kernel

private def box27686_28_gram2594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2594_run0.bind (run row27686Orientation.signs 10 0x81939840807387a18471819387a1984081936352))).map Grid.toRows)
private def box27686_28_gram2594_run32 : Option (Grid 12) := box27686_28_gram2594_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2594_run32_eq : (box27686_28_gram2594_run0.bind (run row27686Orientation.signs 10 0x81939840807387a18471819387a1984081936352)) = box27686_28_gram2594_run32 := by decide +kernel

private theorem box27686_28_gram2594_run : box27686_28_gram2593_left.bind (run row27686Orientation.signs 42 0x81939840807387a18471819387a1984081936352847198408193987384719840974084938193527321738073914390436372503140313270984084a743a787a380a38493765390436372a3715371437170313270) = box27686_28_gram2594_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x81939840807387a18471819387a1984081936352847198408193987384719840974084938193527321738073914390436372503140313270984084a743a787a380a38493765390436372a3715371437170313270 box27686_28_gram2594_run0_eq (box27686_28_gram2594_run32_eq)

private def box27686_28_gram2594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2594_run32 0 0 1 10 (135870877542342) false).map Grid.toRows)
private def box27686_28_gram2594_left : Option (Grid 12) := box27686_28_gram2594_leftRows.map Grid.ofRows
private theorem box27686_28_gram2594_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2594_run32 0 0 1 10 (135870877542342) false = box27686_28_gram2594_left := by decide +kernel

private def box27686_28_gram2594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2594_run32 0 0 1 10 (135870877542342) true).map Grid.toRows)
private def box27686_28_gram2594_right : Option (Grid 12) := box27686_28_gram2594_rightRows.map Grid.ofRows
private theorem box27686_28_gram2594_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2594_run32 0 0 1 10 (135870877542342) true = box27686_28_gram2594_right := by decide +kernel

private def box27686_28_gram2595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2594_left.bind (run row27686Orientation.signs 32 0x862121a086b996b898b6967561759783827387a196719571a0515031862176219840974096b861a584938193a2738273a653765391439043635253714031862132a0984043a761a5827352738073a65387a175a184a182a1a471a371a051))).map Grid.toRows)
private def box27686_28_gram2595_run0 : Option (Grid 12) := box27686_28_gram2595_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2595_run0_eq : (box27686_28_gram2594_left.bind (run row27686Orientation.signs 32 0x862121a086b996b898b6967561759783827387a196719571a0515031862176219840974096b861a584938193a2738273a653765391439043635253714031862132a0984043a761a5827352738073a65387a175a184a182a1a471a371a051)) = box27686_28_gram2595_run0 := by decide +kernel

private def box27686_28_gram2595_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2595_run0.bind (run row27686Orientation.signs 15 0x862121a086b996b898b6967561759783827387a196719571a05150318621))).map Grid.toRows)
private def box27686_28_gram2595_run32 : Option (Grid 12) := box27686_28_gram2595_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2595_run32_eq : (box27686_28_gram2595_run0.bind (run row27686Orientation.signs 15 0x862121a086b996b898b6967561759783827387a196719571a05150318621)) = box27686_28_gram2595_run32 := by decide +kernel

private theorem box27686_28_gram2595_run : box27686_28_gram2594_left.bind (run row27686Orientation.signs 47 0x862121a086b996b898b6967561759783827387a196719571a0515031862176219840974096b861a584938193a2738273a653765391439043635253714031862132a0984043a761a5827352738073a65387a175a184a182a1a471a371a051) = box27686_28_gram2595_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x862121a086b996b898b6967561759783827387a196719571a0515031862176219840974096b861a584938193a2738273a653765391439043635253714031862132a0984043a761a5827352738073a65387a175a184a182a1a471a371a051 box27686_28_gram2595_run0_eq (box27686_28_gram2595_run32_eq)

def box27686_28_gram2595 : Tree 12 := .close 47 0x862121a086b996b898b6967561759783827387a196719571a0515031862176219840974096b861a584938193a2738273a653765391439043635253714031862132a0984043a761a5827352738073a65387a175a184a182a1a471a371a051
private theorem box27686_28_gram2595_checked : box27686_28_gram2595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2594_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2595_run (by decide +kernel)

private def box27686_28_gram2596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2594_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b896756175819380739843607287a184a19671957186217621974061a581938273a6537653984391439043635284715371403132a043a7527387a175a182a1a471a371a051))).map Grid.toRows)
private def box27686_28_gram2596_run0 : Option (Grid 12) := box27686_28_gram2596_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2596_run0_eq : (box27686_28_gram2594_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b896756175819380739843607287a184a19671957186217621974061a581938273a6537653984391439043635284715371403132a043a7527387a175a182a1a471a371a051)) = box27686_28_gram2596_run0 := by decide +kernel

private def box27686_28_gram2596_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2596_run0.bind (run row27686Orientation.signs 7 0x70627681608186b996b896756175))).map Grid.toRows)
private def box27686_28_gram2596_run32 : Option (Grid 12) := box27686_28_gram2596_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2596_run32_eq : (box27686_28_gram2596_run0.bind (run row27686Orientation.signs 7 0x70627681608186b996b896756175)) = box27686_28_gram2596_run32 := by decide +kernel

private theorem box27686_28_gram2596_run : box27686_28_gram2594_right.bind (run row27686Orientation.signs 39 0x70627681608186b996b896756175819380739843607287a184a19671957186217621974061a581938273a6537653984391439043635284715371403132a043a7527387a175a182a1a471a371a051) = box27686_28_gram2596_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x70627681608186b996b896756175819380739843607287a184a19671957186217621974061a581938273a6537653984391439043635284715371403132a043a7527387a175a182a1a471a371a051 box27686_28_gram2596_run0_eq (box27686_28_gram2596_run32_eq)

def box27686_28_gram2596 : Tree 12 := .close 39 0x70627681608186b996b896756175819380739843607287a184a19671957186217621974061a581938273a6537653984391439043635284715371403132a043a7527387a175a182a1a471a371a051
private theorem box27686_28_gram2596_checked : box27686_28_gram2596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2594_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2596_run (by decide +kernel)

def box27686_28_gram2594 : Tree 12 := .split 42 0x81939840807387a18471819387a1984081936352847198408193987384719840974084938193527321738073914390436372503140313270984084a743a787a380a38493765390436372a3715371437170313270 1 10 (135870877542342) box27686_28_gram2595 box27686_28_gram2596
private theorem box27686_28_gram2594_checked : box27686_28_gram2594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2593_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2594_run box27686_28_gram2594_left_eq box27686_28_gram2594_right_eq box27686_28_gram2595_checked box27686_28_gram2596_checked

private def box27686_28_gram2597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2593_right.bind (run row27686Orientation.signs 19 0x819398436372847184938193217391433270984084a743a787a380a38493a073a37153717031))).map Grid.toRows)
private def box27686_28_gram2597_run0 : Option (Grid 12) := box27686_28_gram2597_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2597_run0_eq : (box27686_28_gram2593_right.bind (run row27686Orientation.signs 19 0x819398436372847184938193217391433270984084a743a787a380a38493a073a37153717031)) = box27686_28_gram2597_run0 := by decide +kernel

private theorem box27686_28_gram2597_run : box27686_28_gram2593_right.bind (run row27686Orientation.signs 19 0x819398436372847184938193217391433270984084a743a787a380a38493a073a37153717031) = box27686_28_gram2597_run0 :=
  box27686_28_gram2597_run0_eq

private def box27686_28_gram2597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2597_run0 0 0 1 10 (135870877542342) false).map Grid.toRows)
private def box27686_28_gram2597_left : Option (Grid 12) := box27686_28_gram2597_leftRows.map Grid.ofRows
private theorem box27686_28_gram2597_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2597_run0 0 0 1 10 (135870877542342) false = box27686_28_gram2597_left := by decide +kernel

private def box27686_28_gram2597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2597_run0 0 0 1 10 (135870877542342) true).map Grid.toRows)
private def box27686_28_gram2597_right : Option (Grid 12) := box27686_28_gram2597_rightRows.map Grid.ofRows
private theorem box27686_28_gram2597_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2597_run0 0 0 1 10 (135870877542342) true = box27686_28_gram2597_right := by decide +kernel

private def box27686_28_gram2598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2597_left.bind (run row27686Orientation.signs 32 0x862121a086b996b89675617597838273984387a184a196719571a051503186217621974061a58193a2738273a653765391436352537143a7527387a175a182a1a471a371))).map Grid.toRows)
private def box27686_28_gram2598_run0 : Option (Grid 12) := box27686_28_gram2598_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2598_run0_eq : (box27686_28_gram2597_left.bind (run row27686Orientation.signs 32 0x862121a086b996b89675617597838273984387a184a196719571a051503186217621974061a58193a2738273a653765391436352537143a7527387a175a182a1a471a371)) = box27686_28_gram2598_run0 := by decide +kernel

private def box27686_28_gram2598_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2598_run0.bind (run row27686Orientation.signs 2 0x862121a0))).map Grid.toRows)
private def box27686_28_gram2598_run32 : Option (Grid 12) := box27686_28_gram2598_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2598_run32_eq : (box27686_28_gram2598_run0.bind (run row27686Orientation.signs 2 0x862121a0)) = box27686_28_gram2598_run32 := by decide +kernel

private theorem box27686_28_gram2598_run : box27686_28_gram2597_left.bind (run row27686Orientation.signs 34 0x862121a086b996b89675617597838273984387a184a196719571a051503186217621974061a58193a2738273a653765391436352537143a7527387a175a182a1a471a371) = box27686_28_gram2598_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x862121a086b996b89675617597838273984387a184a196719571a051503186217621974061a58193a2738273a653765391436352537143a7527387a175a182a1a471a371 box27686_28_gram2598_run0_eq (box27686_28_gram2598_run32_eq)

def box27686_28_gram2598 : Tree 12 := .close 34 0x862121a086b996b89675617597838273984387a184a196719571a051503186217621974061a58193a2738273a653765391436352537143a7527387a175a182a1a471a371
private theorem box27686_28_gram2598_checked : box27686_28_gram2598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2597_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2598_run (by decide +kernel)

private def box27686_28_gram2599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2597_right.bind (run row27686Orientation.signs 32 0x826121a086b996b8967561758273984387a184a195718471a051974150318621762161a58193a2738273a6537653984391436352537132a043a75273a07387a175a182a1a471a371a051))).map Grid.toRows)
private def box27686_28_gram2599_run0 : Option (Grid 12) := box27686_28_gram2599_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2599_run0_eq : (box27686_28_gram2597_right.bind (run row27686Orientation.signs 32 0x826121a086b996b8967561758273984387a184a195718471a051974150318621762161a58193a2738273a6537653984391436352537132a043a75273a07387a175a182a1a471a371a051)) = box27686_28_gram2599_run0 := by decide +kernel

private def box27686_28_gram2599_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2599_run0.bind (run row27686Orientation.signs 5 0x826121a086b996b89675))).map Grid.toRows)
private def box27686_28_gram2599_run32 : Option (Grid 12) := box27686_28_gram2599_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2599_run32_eq : (box27686_28_gram2599_run0.bind (run row27686Orientation.signs 5 0x826121a086b996b89675)) = box27686_28_gram2599_run32 := by decide +kernel

private theorem box27686_28_gram2599_run : box27686_28_gram2597_right.bind (run row27686Orientation.signs 37 0x826121a086b996b8967561758273984387a184a195718471a051974150318621762161a58193a2738273a6537653984391436352537132a043a75273a07387a175a182a1a471a371a051) = box27686_28_gram2599_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x826121a086b996b8967561758273984387a184a195718471a051974150318621762161a58193a2738273a6537653984391436352537132a043a75273a07387a175a182a1a471a371a051 box27686_28_gram2599_run0_eq (box27686_28_gram2599_run32_eq)

def box27686_28_gram2599 : Tree 12 := .close 37 0x826121a086b996b8967561758273984387a184a195718471a051974150318621762161a58193a2738273a6537653984391436352537132a043a75273a07387a175a182a1a471a371a051
private theorem box27686_28_gram2599_checked : box27686_28_gram2599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2597_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2599_run (by decide +kernel)

def box27686_28_gram2597 : Tree 12 := .split 19 0x819398436372847184938193217391433270984084a743a787a380a38493a073a37153717031 1 10 (135870877542342) box27686_28_gram2598 box27686_28_gram2599
private theorem box27686_28_gram2597_checked : box27686_28_gram2597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2593_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2597_run box27686_28_gram2597_left_eq box27686_28_gram2597_right_eq box27686_28_gram2598_checked box27686_28_gram2599_checked

def box27686_28_gram2593 : Tree 12 := .split 18 0x76536372984080735371a05197314031327084a743a787a3a073507375a1a471a3717031 3 7 (73883828969325) box27686_28_gram2594 box27686_28_gram2597
private theorem box27686_28_gram2593_checked : box27686_28_gram2593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2592_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2593_run box27686_28_gram2593_left_eq box27686_28_gram2593_right_eq box27686_28_gram2594_checked box27686_28_gram2597_checked

private def box27686_28_gram2600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2592_right.bind (run row27686Orientation.signs 10 0x76536372327043a7507387a175a1a471a3717031))).map Grid.toRows)
private def box27686_28_gram2600_run0 : Option (Grid 12) := box27686_28_gram2600_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2600_run0_eq : (box27686_28_gram2592_right.bind (run row27686Orientation.signs 10 0x76536372327043a7507387a175a1a471a3717031)) = box27686_28_gram2600_run0 := by decide +kernel

private theorem box27686_28_gram2600_run : box27686_28_gram2592_right.bind (run row27686Orientation.signs 10 0x76536372327043a7507387a175a1a471a3717031) = box27686_28_gram2600_run0 :=
  box27686_28_gram2600_run0_eq

private def box27686_28_gram2600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2600_run0 0 0 3 7 (73883828969325) false).map Grid.toRows)
private def box27686_28_gram2600_left : Option (Grid 12) := box27686_28_gram2600_leftRows.map Grid.ofRows
private theorem box27686_28_gram2600_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2600_run0 0 0 3 7 (73883828969325) false = box27686_28_gram2600_left := by decide +kernel

private def box27686_28_gram2600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2600_run0 0 0 3 7 (73883828969325) true).map Grid.toRows)
private def box27686_28_gram2600_right : Option (Grid 12) := box27686_28_gram2600_rightRows.map Grid.ofRows
private theorem box27686_28_gram2600_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2600_run0 0 0 3 7 (73883828969325) true = box27686_28_gram2600_right := by decide +kernel

private def box27686_28_gram2601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2600_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671862186b996b898b66175967182618621762186b9617581939671762198406175762184a061a576a2a62161a584939731a62161a5a273827321738073a653914390436352a05150314031327043a787a352736372a072a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram2601_run0 : Option (Grid 12) := box27686_28_gram2601_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2601_run0_eq : (box27686_28_gram2600_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671862186b996b898b66175967182618621762186b9617581939671762198406175762184a061a576a2a62161a584939731a62161a5a273827321738073a653914390436352a05150314031327043a787a352736372a072a3715371437170313270)) = box27686_28_gram2601_run0 := by decide +kernel

private def box27686_28_gram2601_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2601_run0.bind (run row27686Orientation.signs 20 0x86b996b898b69671862186b996b898b66175967182618621762186b9617581939671762198406175))).map Grid.toRows)
private def box27686_28_gram2601_run32 : Option (Grid 12) := box27686_28_gram2601_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2601_run32_eq : (box27686_28_gram2601_run0.bind (run row27686Orientation.signs 20 0x86b996b898b69671862186b996b898b66175967182618621762186b9617581939671762198406175)) = box27686_28_gram2601_run32 := by decide +kernel

private theorem box27686_28_gram2601_run : box27686_28_gram2600_left.bind (run row27686Orientation.signs 52 0x86b996b898b69671862186b996b898b66175967182618621762186b9617581939671762198406175762184a061a576a2a62161a584939731a62161a5a273827321738073a653914390436352a05150314031327043a787a352736372a072a3715371437170313270) = box27686_28_gram2601_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x86b996b898b69671862186b996b898b66175967182618621762186b9617581939671762198406175762184a061a576a2a62161a584939731a62161a5a273827321738073a653914390436352a05150314031327043a787a352736372a072a3715371437170313270 box27686_28_gram2601_run0_eq (box27686_28_gram2601_run32_eq)

def box27686_28_gram2601 : Tree 12 := .close 52 0x86b996b898b69671862186b996b898b66175967182618621762186b9617581939671762198406175762184a061a576a2a62161a584939731a62161a5a273827321738073a653914390436352a05150314031327043a787a352736372a072a3715371437170313270
private theorem box27686_28_gram2601_checked : box27686_28_gram2601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2600_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2601_run (by decide +kernel)

private def box27686_28_gram2602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2600_right.bind (run row27686Orientation.signs 16 0x635284a05273217380736372a05150314031327084a787a3a072a37153717031))).map Grid.toRows)
private def box27686_28_gram2602_run0 : Option (Grid 12) := box27686_28_gram2602_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2602_run0_eq : (box27686_28_gram2600_right.bind (run row27686Orientation.signs 16 0x635284a05273217380736372a05150314031327084a787a3a072a37153717031)) = box27686_28_gram2602_run0 := by decide +kernel

private theorem box27686_28_gram2602_run : box27686_28_gram2600_right.bind (run row27686Orientation.signs 16 0x635284a05273217380736372a05150314031327084a787a3a072a37153717031) = box27686_28_gram2602_run0 :=
  box27686_28_gram2602_run0_eq

private def box27686_28_gram2602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2602_run0 0 0 1 10 (135870877542342) false).map Grid.toRows)
private def box27686_28_gram2602_left : Option (Grid 12) := box27686_28_gram2602_leftRows.map Grid.ofRows
private theorem box27686_28_gram2602_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2602_run0 0 0 1 10 (135870877542342) false = box27686_28_gram2602_left := by decide +kernel

private def box27686_28_gram2602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2602_run0 0 0 1 10 (135870877542342) true).map Grid.toRows)
private def box27686_28_gram2602_right : Option (Grid 12) := box27686_28_gram2602_rightRows.map Grid.ofRows
private theorem box27686_28_gram2602_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2602_run0 0 0 1 10 (135870877542342) true = box27686_28_gram2602_right := by decide +kernel

private def box27686_28_gram2603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2602_left.bind (run row27686Orientation.signs 30 0x98b696718621762186b996b896756175984384a19671957197318621762161a58193827376539143a621984084a743a761a587a3a273a653a471a371))).map Grid.toRows)
private def box27686_28_gram2603_run0 : Option (Grid 12) := box27686_28_gram2603_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2603_run0_eq : (box27686_28_gram2602_left.bind (run row27686Orientation.signs 30 0x98b696718621762186b996b896756175984384a19671957197318621762161a58193827376539143a621984084a743a761a587a3a273a653a471a371)) = box27686_28_gram2603_run0 := by decide +kernel

private theorem box27686_28_gram2603_run : box27686_28_gram2602_left.bind (run row27686Orientation.signs 30 0x98b696718621762186b996b896756175984384a19671957197318621762161a58193827376539143a621984084a743a761a587a3a273a653a471a371) = box27686_28_gram2603_run0 :=
  box27686_28_gram2603_run0_eq

def box27686_28_gram2603 : Tree 12 := .close 30 0x98b696718621762186b996b896756175984384a19671957197318621762161a58193827376539143a621984084a743a761a587a3a273a653a471a371
private theorem box27686_28_gram2603_checked : box27686_28_gram2603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2602_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2603_run (by decide +kernel)

private def box27686_28_gram2604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2602_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b982a796756175807387a196719571847197317621984061a58193827380737653914390434031a621984043a761a587a3a273a65375a1a371))).map Grid.toRows)
private def box27686_28_gram2604_run0 : Option (Grid 12) := box27686_28_gram2604_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2604_run0_eq : (box27686_28_gram2602_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b982a796756175807387a196719571847197317621984061a58193827380737653914390434031a621984043a761a587a3a273a65375a1a371)) = box27686_28_gram2604_run0 := by decide +kernel

private def box27686_28_gram2604_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2604_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69671))).map Grid.toRows)
private def box27686_28_gram2604_run32 : Option (Grid 12) := box27686_28_gram2604_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2604_run32_eq : (box27686_28_gram2604_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69671)) = box27686_28_gram2604_run32 := by decide +kernel

private theorem box27686_28_gram2604_run : box27686_28_gram2602_right.bind (run row27686Orientation.signs 36 0x86b996b898b6967186217621984086b982a796756175807387a196719571847197317621984061a58193827380737653914390434031a621984043a761a587a3a273a65375a1a371) = box27686_28_gram2604_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b6967186217621984086b982a796756175807387a196719571847197317621984061a58193827380737653914390434031a621984043a761a587a3a273a65375a1a371 box27686_28_gram2604_run0_eq (box27686_28_gram2604_run32_eq)

def box27686_28_gram2604 : Tree 12 := .close 36 0x86b996b898b6967186217621984086b982a796756175807387a196719571847197317621984061a58193827380737653914390434031a621984043a761a587a3a273a65375a1a371
private theorem box27686_28_gram2604_checked : box27686_28_gram2604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2602_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2604_run (by decide +kernel)

def box27686_28_gram2602 : Tree 12 := .split 16 0x635284a05273217380736372a05150314031327084a787a3a072a37153717031 1 10 (135870877542342) box27686_28_gram2603 box27686_28_gram2604
private theorem box27686_28_gram2602_checked : box27686_28_gram2602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2600_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2602_run box27686_28_gram2602_left_eq box27686_28_gram2602_right_eq box27686_28_gram2603_checked box27686_28_gram2604_checked

def box27686_28_gram2600 : Tree 12 := .split 10 0x76536372327043a7507387a175a1a471a3717031 3 7 (73883828969325) box27686_28_gram2601 box27686_28_gram2602
private theorem box27686_28_gram2600_checked : box27686_28_gram2600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2592_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2600_run box27686_28_gram2600_left_eq box27686_28_gram2600_right_eq box27686_28_gram2601_checked box27686_28_gram2602_checked

def box27686_28_gram2592 : Tree 12 := .split 0 0x0 1 7 (-62104447762052) box27686_28_gram2593 box27686_28_gram2600
theorem box27686_28_gram2592_checked : box27686_28_gram2592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2578_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2592_run box27686_28_gram2592_left_eq box27686_28_gram2592_right_eq box27686_28_gram2593_checked box27686_28_gram2600_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
