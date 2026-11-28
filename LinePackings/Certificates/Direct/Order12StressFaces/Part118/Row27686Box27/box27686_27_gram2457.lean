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
private def box27686_27_gram2457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2431_right.bind (run row27686Orientation.signs 2 0x95419173))).map Grid.toRows)
private def box27686_27_gram2457_run0 : Option (Grid 12) := box27686_27_gram2457_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2457_run0_eq : (box27686_27_gram2431_right.bind (run row27686Orientation.signs 2 0x95419173)) = box27686_27_gram2457_run0 := by decide +kernel

private theorem box27686_27_gram2457_run : box27686_27_gram2431_right.bind (run row27686Orientation.signs 2 0x95419173) = box27686_27_gram2457_run0 :=
  box27686_27_gram2457_run0_eq

private def box27686_27_gram2457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2457_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram2457_left : Option (Grid 12) := box27686_27_gram2457_leftRows.map Grid.ofRows
private theorem box27686_27_gram2457_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2457_run0 0 0 1 10 (129890654105473) false = box27686_27_gram2457_left := by decide +kernel

private def box27686_27_gram2457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2457_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram2457_right : Option (Grid 12) := box27686_27_gram2457_rightRows.map Grid.ofRows
private theorem box27686_27_gram2457_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2457_run0 0 0 1 10 (129890654105473) true = box27686_27_gram2457_right := by decide +kernel

private theorem box27686_27_gram2458_run : box27686_27_gram2457_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2457_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2457_left

private def box27686_27_gram2458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2457_left 0 0 1 7 (-61789466856046) false).map Grid.toRows)
private def box27686_27_gram2458_left : Option (Grid 12) := box27686_27_gram2458_leftRows.map Grid.ofRows
private theorem box27686_27_gram2458_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2457_left 0 0 1 7 (-61789466856046) false = box27686_27_gram2458_left := by decide +kernel

private def box27686_27_gram2458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2457_left 0 0 1 7 (-61789466856046) true).map Grid.toRows)
private def box27686_27_gram2458_right : Option (Grid 12) := box27686_27_gram2458_rightRows.map Grid.ofRows
private theorem box27686_27_gram2458_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2457_left 0 0 1 7 (-61789466856046) true = box27686_27_gram2458_right := by decide +kernel

private def box27686_27_gram2459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2458_left.bind (run row27686Orientation.signs 14 0x984084a08073a051403184a743a787a3507375a1a471a37132717031))).map Grid.toRows)
private def box27686_27_gram2459_run0 : Option (Grid 12) := box27686_27_gram2459_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2459_run0_eq : (box27686_27_gram2458_left.bind (run row27686Orientation.signs 14 0x984084a08073a051403184a743a787a3507375a1a471a37132717031)) = box27686_27_gram2459_run0 := by decide +kernel

private theorem box27686_27_gram2459_run : box27686_27_gram2458_left.bind (run row27686Orientation.signs 14 0x984084a08073a051403184a743a787a3507375a1a471a37132717031) = box27686_27_gram2459_run0 :=
  box27686_27_gram2459_run0_eq

private def box27686_27_gram2459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2459_run0 0 0 3 7 (85303353836932) false).map Grid.toRows)
private def box27686_27_gram2459_left : Option (Grid 12) := box27686_27_gram2459_leftRows.map Grid.ofRows
private theorem box27686_27_gram2459_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2459_run0 0 0 3 7 (85303353836932) false = box27686_27_gram2459_left := by decide +kernel

private def box27686_27_gram2459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2459_run0 0 0 3 7 (85303353836932) true).map Grid.toRows)
private def box27686_27_gram2459_right : Option (Grid 12) := box27686_27_gram2459_rightRows.map Grid.ofRows
private theorem box27686_27_gram2459_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2459_run0 0 0 3 7 (85303353836932) true = box27686_27_gram2459_right := by decide +kernel

private def box27686_27_gram2460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2459_left.bind (run row27686Orientation.signs 12 0x8193217391436372327043a776536372a371537170313270))).map Grid.toRows)
private def box27686_27_gram2460_run0 : Option (Grid 12) := box27686_27_gram2460_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2460_run0_eq : (box27686_27_gram2459_left.bind (run row27686Orientation.signs 12 0x8193217391436372327043a776536372a371537170313270)) = box27686_27_gram2460_run0 := by decide +kernel

private theorem box27686_27_gram2460_run : box27686_27_gram2459_left.bind (run row27686Orientation.signs 12 0x8193217391436372327043a776536372a371537170313270) = box27686_27_gram2460_run0 :=
  box27686_27_gram2460_run0_eq

private def box27686_27_gram2460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2460_run0 0 0 1 10 (124242844696180) false).map Grid.toRows)
private def box27686_27_gram2460_left : Option (Grid 12) := box27686_27_gram2460_leftRows.map Grid.ofRows
private theorem box27686_27_gram2460_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2460_run0 0 0 1 10 (124242844696180) false = box27686_27_gram2460_left := by decide +kernel

private def box27686_27_gram2460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2460_run0 0 0 1 10 (124242844696180) true).map Grid.toRows)
private def box27686_27_gram2460_right : Option (Grid 12) := box27686_27_gram2460_rightRows.map Grid.ofRows
private theorem box27686_27_gram2460_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2460_run0 0 0 1 10 (124242844696180) true = box27686_27_gram2460_right := by decide +kernel

private def box27686_27_gram2461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2460_left.bind (run row27686Orientation.signs 32 0x819798b6967586759574917497838573817387a185a154a1967195718571974187318621762161a581939173a65376536352537121a091749783a27382735273a07387a175a1a471a371a051))).map Grid.toRows)
private def box27686_27_gram2461_run0 : Option (Grid 12) := box27686_27_gram2461_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2461_run0_eq : (box27686_27_gram2460_left.bind (run row27686Orientation.signs 32 0x819798b6967586759574917497838573817387a185a154a1967195718571974187318621762161a581939173a65376536352537121a091749783a27382735273a07387a175a1a471a371a051)) = box27686_27_gram2461_run0 := by decide +kernel

private def box27686_27_gram2461_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2461_run0.bind (run row27686Orientation.signs 6 0x819798b69675867595749174))).map Grid.toRows)
private def box27686_27_gram2461_run32 : Option (Grid 12) := box27686_27_gram2461_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2461_run32_eq : (box27686_27_gram2461_run0.bind (run row27686Orientation.signs 6 0x819798b69675867595749174)) = box27686_27_gram2461_run32 := by decide +kernel

private theorem box27686_27_gram2461_run : box27686_27_gram2460_left.bind (run row27686Orientation.signs 38 0x819798b6967586759574917497838573817387a185a154a1967195718571974187318621762161a581939173a65376536352537121a091749783a27382735273a07387a175a1a471a371a051) = box27686_27_gram2461_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x819798b6967586759574917497838573817387a185a154a1967195718571974187318621762161a581939173a65376536352537121a091749783a27382735273a07387a175a1a471a371a051 box27686_27_gram2461_run0_eq (box27686_27_gram2461_run32_eq)

def box27686_27_gram2461 : Tree 12 := .close 38 0x819798b6967586759574917497838573817387a185a154a1967195718571974187318621762161a581939173a65376536352537121a091749783a27382735273a07387a175a1a471a371a051
private theorem box27686_27_gram2461_checked : box27686_27_gram2461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2460_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2461_run (by decide +kernel)

private def box27686_27_gram2462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2460_right.bind (run row27686Orientation.signs 32 0x862186b996b896756175967186217621974061a58193a6537653984395439143635295715371403184a021a043a79783a27382735273a073807387a175a154a1a471a371a051))).map Grid.toRows)
private def box27686_27_gram2462_run0 : Option (Grid 12) := box27686_27_gram2462_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2462_run0_eq : (box27686_27_gram2460_right.bind (run row27686Orientation.signs 32 0x862186b996b896756175967186217621974061a58193a6537653984395439143635295715371403184a021a043a79783a27382735273a073807387a175a154a1a471a371a051)) = box27686_27_gram2462_run0 := by decide +kernel

private def box27686_27_gram2462_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2462_run0.bind (run row27686Orientation.signs 3 0x862186b996b8))).map Grid.toRows)
private def box27686_27_gram2462_run32 : Option (Grid 12) := box27686_27_gram2462_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2462_run32_eq : (box27686_27_gram2462_run0.bind (run row27686Orientation.signs 3 0x862186b996b8)) = box27686_27_gram2462_run32 := by decide +kernel

private theorem box27686_27_gram2462_run : box27686_27_gram2460_right.bind (run row27686Orientation.signs 35 0x862186b996b896756175967186217621974061a58193a6537653984395439143635295715371403184a021a043a79783a27382735273a073807387a175a154a1a471a371a051) = box27686_27_gram2462_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x862186b996b896756175967186217621974061a58193a6537653984395439143635295715371403184a021a043a79783a27382735273a073807387a175a154a1a471a371a051 box27686_27_gram2462_run0_eq (box27686_27_gram2462_run32_eq)

def box27686_27_gram2462 : Tree 12 := .close 35 0x862186b996b896756175967186217621974061a58193a6537653984395439143635295715371403184a021a043a79783a27382735273a073807387a175a154a1a471a371a051
private theorem box27686_27_gram2462_checked : box27686_27_gram2462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2460_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2462_run (by decide +kernel)

def box27686_27_gram2460 : Tree 12 := .split 12 0x8193217391436372327043a776536372a371537170313270 1 10 (124242844696180) box27686_27_gram2461 box27686_27_gram2462
private theorem box27686_27_gram2460_checked : box27686_27_gram2460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2459_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2460_run box27686_27_gram2460_left_eq box27686_27_gram2460_right_eq box27686_27_gram2461_checked box27686_27_gram2462_checked

private def box27686_27_gram2463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2459_right.bind (run row27686Orientation.signs 12 0x63723270213087a376536372a37163715371327170313270))).map Grid.toRows)
private def box27686_27_gram2463_run0 : Option (Grid 12) := box27686_27_gram2463_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2463_run0_eq : (box27686_27_gram2459_right.bind (run row27686Orientation.signs 12 0x63723270213087a376536372a37163715371327170313270)) = box27686_27_gram2463_run0 := by decide +kernel

private theorem box27686_27_gram2463_run : box27686_27_gram2459_right.bind (run row27686Orientation.signs 12 0x63723270213087a376536372a37163715371327170313270) = box27686_27_gram2463_run0 :=
  box27686_27_gram2463_run0_eq

private def box27686_27_gram2463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2463_run0 0 0 1 10 (124242844696180) false).map Grid.toRows)
private def box27686_27_gram2463_left : Option (Grid 12) := box27686_27_gram2463_leftRows.map Grid.ofRows
private theorem box27686_27_gram2463_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2463_run0 0 0 1 10 (124242844696180) false = box27686_27_gram2463_left := by decide +kernel

private def box27686_27_gram2463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2463_run0 0 0 1 10 (124242844696180) true).map Grid.toRows)
private def box27686_27_gram2463_right : Option (Grid 12) := box27686_27_gram2463_rightRows.map Grid.ofRows
private theorem box27686_27_gram2463_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2463_run0 0 0 1 10 (124242844696180) true = box27686_27_gram2463_right := by decide +kernel

private def box27686_27_gram2464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2463_left.bind (run row27686Orientation.signs 32 0x862182a021a086b996b896758675617597838573827387a185a19571a0515031862176219840974061a596a384938193a6537653914363525371403184a082a021a0a94043a7a67597838573a2735273a073807375a1a471a371a051))).map Grid.toRows)
private def box27686_27_gram2464_run0 : Option (Grid 12) := box27686_27_gram2464_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2464_run0_eq : (box27686_27_gram2463_left.bind (run row27686Orientation.signs 32 0x862182a021a086b996b896758675617597838573827387a185a19571a0515031862176219840974061a596a384938193a6537653914363525371403184a082a021a0a94043a7a67597838573a2735273a073807375a1a471a371a051)) = box27686_27_gram2464_run0 := by decide +kernel

private def box27686_27_gram2464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2464_run0.bind (run row27686Orientation.signs 14 0x862182a021a086b996b896758675617597838573827387a185a19571))).map Grid.toRows)
private def box27686_27_gram2464_run32 : Option (Grid 12) := box27686_27_gram2464_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2464_run32_eq : (box27686_27_gram2464_run0.bind (run row27686Orientation.signs 14 0x862182a021a086b996b896758675617597838573827387a185a19571)) = box27686_27_gram2464_run32 := by decide +kernel

private theorem box27686_27_gram2464_run : box27686_27_gram2463_left.bind (run row27686Orientation.signs 46 0x862182a021a086b996b896758675617597838573827387a185a19571a0515031862176219840974061a596a384938193a6537653914363525371403184a082a021a0a94043a7a67597838573a2735273a073807375a1a471a371a051) = box27686_27_gram2464_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x862182a021a086b996b896758675617597838573827387a185a19571a0515031862176219840974061a596a384938193a6537653914363525371403184a082a021a0a94043a7a67597838573a2735273a073807375a1a471a371a051 box27686_27_gram2464_run0_eq (box27686_27_gram2464_run32_eq)

def box27686_27_gram2464 : Tree 12 := .close 46 0x862182a021a086b996b896758675617597838573827387a185a19571a0515031862176219840974061a596a384938193a6537653914363525371403184a082a021a0a94043a7a67597838573a2735273a073807375a1a471a371a051
private theorem box27686_27_gram2464_checked : box27686_27_gram2464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2463_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2464_run (by decide +kernel)

private def box27686_27_gram2465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2463_right.bind (run row27686Orientation.signs 32 0x862186b996b8967586756175978385738273984387a185a195718621762184a0974061a581938573a653765391436352537121a043a79783a27382735273a073807375a182a1a471a371a051))).map Grid.toRows)
private def box27686_27_gram2465_run0 : Option (Grid 12) := box27686_27_gram2465_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2465_run0_eq : (box27686_27_gram2463_right.bind (run row27686Orientation.signs 32 0x862186b996b8967586756175978385738273984387a185a195718621762184a0974061a581938573a653765391436352537121a043a79783a27382735273a073807375a182a1a471a371a051)) = box27686_27_gram2465_run0 := by decide +kernel

private def box27686_27_gram2465_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2465_run0.bind (run row27686Orientation.signs 6 0x862186b996b8967586756175))).map Grid.toRows)
private def box27686_27_gram2465_run32 : Option (Grid 12) := box27686_27_gram2465_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2465_run32_eq : (box27686_27_gram2465_run0.bind (run row27686Orientation.signs 6 0x862186b996b8967586756175)) = box27686_27_gram2465_run32 := by decide +kernel

private theorem box27686_27_gram2465_run : box27686_27_gram2463_right.bind (run row27686Orientation.signs 38 0x862186b996b8967586756175978385738273984387a185a195718621762184a0974061a581938573a653765391436352537121a043a79783a27382735273a073807375a182a1a471a371a051) = box27686_27_gram2465_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x862186b996b8967586756175978385738273984387a185a195718621762184a0974061a581938573a653765391436352537121a043a79783a27382735273a073807375a182a1a471a371a051 box27686_27_gram2465_run0_eq (box27686_27_gram2465_run32_eq)

def box27686_27_gram2465 : Tree 12 := .close 38 0x862186b996b8967586756175978385738273984387a185a195718621762184a0974061a581938573a653765391436352537121a043a79783a27382735273a073807375a182a1a471a371a051
private theorem box27686_27_gram2465_checked : box27686_27_gram2465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2463_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2465_run (by decide +kernel)

def box27686_27_gram2463 : Tree 12 := .split 12 0x63723270213087a376536372a37163715371327170313270 1 10 (124242844696180) box27686_27_gram2464 box27686_27_gram2465
private theorem box27686_27_gram2463_checked : box27686_27_gram2463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2459_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2463_run box27686_27_gram2463_left_eq box27686_27_gram2463_right_eq box27686_27_gram2464_checked box27686_27_gram2465_checked

def box27686_27_gram2459 : Tree 12 := .split 14 0x984084a08073a051403184a743a787a3507375a1a471a37132717031 3 7 (85303353836932) box27686_27_gram2460 box27686_27_gram2463
private theorem box27686_27_gram2459_checked : box27686_27_gram2459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2458_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2459_run box27686_27_gram2459_left_eq box27686_27_gram2459_right_eq box27686_27_gram2460_checked box27686_27_gram2463_checked

private def box27686_27_gram2466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2458_right.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_27_gram2466_run0 : Option (Grid 12) := box27686_27_gram2466_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2466_run0_eq : (box27686_27_gram2458_right.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_27_gram2466_run0 := by decide +kernel

private theorem box27686_27_gram2466_run : box27686_27_gram2458_right.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_27_gram2466_run0 :=
  box27686_27_gram2466_run0_eq

private def box27686_27_gram2466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2466_run0 0 0 3 7 (85303353836932) false).map Grid.toRows)
private def box27686_27_gram2466_left : Option (Grid 12) := box27686_27_gram2466_leftRows.map Grid.ofRows
private theorem box27686_27_gram2466_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2466_run0 0 0 3 7 (85303353836932) false = box27686_27_gram2466_left := by decide +kernel

private def box27686_27_gram2466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2466_run0 0 0 3 7 (85303353836932) true).map Grid.toRows)
private def box27686_27_gram2466_right : Option (Grid 12) := box27686_27_gram2466_rightRows.map Grid.ofRows
private theorem box27686_27_gram2466_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2466_run0 0 0 3 7 (85303353836932) true = box27686_27_gram2466_right := by decide +kernel

private def box27686_27_gram2467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2466_left.bind (run row27686Orientation.signs 17 0x984063727653637284a084932173807385714031327043a787a3a073a37153717031))).map Grid.toRows)
private def box27686_27_gram2467_run0 : Option (Grid 12) := box27686_27_gram2467_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2467_run0_eq : (box27686_27_gram2466_left.bind (run row27686Orientation.signs 17 0x984063727653637284a084932173807385714031327043a787a3a073a37153717031)) = box27686_27_gram2467_run0 := by decide +kernel

private theorem box27686_27_gram2467_run : box27686_27_gram2466_left.bind (run row27686Orientation.signs 17 0x984063727653637284a084932173807385714031327043a787a3a073a37153717031) = box27686_27_gram2467_run0 :=
  box27686_27_gram2467_run0_eq

private def box27686_27_gram2467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2467_run0 0 0 1 10 (124242844696180) false).map Grid.toRows)
private def box27686_27_gram2467_left : Option (Grid 12) := box27686_27_gram2467_leftRows.map Grid.ofRows
private theorem box27686_27_gram2467_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2467_run0 0 0 1 10 (124242844696180) false = box27686_27_gram2467_left := by decide +kernel

private def box27686_27_gram2467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2467_run0 0 0 1 10 (124242844696180) true).map Grid.toRows)
private def box27686_27_gram2467_right : Option (Grid 12) := box27686_27_gram2467_rightRows.map Grid.ofRows
private theorem box27686_27_gram2467_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2467_run0 0 0 1 10 (124242844696180) true = box27686_27_gram2467_right := by decide +kernel

private def box27686_27_gram2468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2467_left.bind (run row27686Orientation.signs 29 0x826186b996b89675867561758273984387a185a184a19671957197318621762161a581938273a653765391436352537143a7527375a1a471a371))).map Grid.toRows)
private def box27686_27_gram2468_run0 : Option (Grid 12) := box27686_27_gram2468_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2468_run0_eq : (box27686_27_gram2467_left.bind (run row27686Orientation.signs 29 0x826186b996b89675867561758273984387a185a184a19671957197318621762161a581938273a653765391436352537143a7527375a1a471a371)) = box27686_27_gram2468_run0 := by decide +kernel

private theorem box27686_27_gram2468_run : box27686_27_gram2467_left.bind (run row27686Orientation.signs 29 0x826186b996b89675867561758273984387a185a184a19671957197318621762161a581938273a653765391436352537143a7527375a1a471a371) = box27686_27_gram2468_run0 :=
  box27686_27_gram2468_run0_eq

def box27686_27_gram2468 : Tree 12 := .close 29 0x826186b996b89675867561758273984387a185a184a19671957197318621762161a581938273a653765391436352537143a7527375a1a471a371
private theorem box27686_27_gram2468_checked : box27686_27_gram2468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2467_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2468_run (by decide +kernel)

private def box27686_27_gram2469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2467_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b896758675617597838073984387a185a184a19671957197418621762161a581938273a653765391436352537143a7527375a1a471a371))).map Grid.toRows)
private def box27686_27_gram2469_run0 : Option (Grid 12) := box27686_27_gram2469_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2469_run0_eq : (box27686_27_gram2467_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b896758675617597838073984387a185a184a19671957197418621762161a581938273a653765391436352537143a7527375a1a471a371)) = box27686_27_gram2469_run0 := by decide +kernel

private theorem box27686_27_gram2469_run : box27686_27_gram2467_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b896758675617597838073984387a185a184a19671957197418621762161a581938273a653765391436352537143a7527375a1a471a371) = box27686_27_gram2469_run0 :=
  box27686_27_gram2469_run0_eq

def box27686_27_gram2469 : Tree 12 := .close 32 0x70627681608186b996b896758675617597838073984387a185a184a19671957197418621762161a581938273a653765391436352537143a7527375a1a471a371
private theorem box27686_27_gram2469_checked : box27686_27_gram2469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2467_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2469_run (by decide +kernel)

def box27686_27_gram2467 : Tree 12 := .split 17 0x984063727653637284a084932173807385714031327043a787a3a073a37153717031 1 10 (124242844696180) box27686_27_gram2468 box27686_27_gram2469
private theorem box27686_27_gram2467_checked : box27686_27_gram2467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2466_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2467_run box27686_27_gram2467_left_eq box27686_27_gram2467_right_eq box27686_27_gram2468_checked box27686_27_gram2469_checked

private def box27686_27_gram2470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2466_right.bind (run row27686Orientation.signs 18 0x637276539840637284a0849321738073403132a0327087a3a073a072a371537143717031))).map Grid.toRows)
private def box27686_27_gram2470_run0 : Option (Grid 12) := box27686_27_gram2470_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2470_run0_eq : (box27686_27_gram2466_right.bind (run row27686Orientation.signs 18 0x637276539840637284a0849321738073403132a0327087a3a073a072a371537143717031)) = box27686_27_gram2470_run0 := by decide +kernel

private theorem box27686_27_gram2470_run : box27686_27_gram2466_right.bind (run row27686Orientation.signs 18 0x637276539840637284a0849321738073403132a0327087a3a073a072a371537143717031) = box27686_27_gram2470_run0 :=
  box27686_27_gram2470_run0_eq

private def box27686_27_gram2470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2470_run0 0 0 1 10 (124242844696180) false).map Grid.toRows)
private def box27686_27_gram2470_left : Option (Grid 12) := box27686_27_gram2470_leftRows.map Grid.ofRows
private theorem box27686_27_gram2470_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2470_run0 0 0 1 10 (124242844696180) false = box27686_27_gram2470_left := by decide +kernel

private def box27686_27_gram2470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2470_run0 0 0 1 10 (124242844696180) true).map Grid.toRows)
private def box27686_27_gram2470_right : Option (Grid 12) := box27686_27_gram2470_rightRows.map Grid.ofRows
private theorem box27686_27_gram2470_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2470_run0 0 0 1 10 (124242844696180) true = box27686_27_gram2470_right := by decide +kernel

private def box27686_27_gram2471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2470_left.bind (run row27686Orientation.signs 32 0x826186b996b8967561759671957186217621984061a5978382738073a65376539843635287a184a1849381935273954391439043637253719541403132a043a7765375a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram2471_run0 : Option (Grid 12) := box27686_27_gram2471_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2471_run0_eq : (box27686_27_gram2470_left.bind (run row27686Orientation.signs 32 0x826186b996b8967561759671957186217621984061a5978382738073a65376539843635287a184a1849381935273954391439043637253719541403132a043a7765375a154a1a471a371)) = box27686_27_gram2471_run0 := by decide +kernel

private def box27686_27_gram2471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2471_run0.bind (run row27686Orientation.signs 5 0x826186b996b896756175))).map Grid.toRows)
private def box27686_27_gram2471_run32 : Option (Grid 12) := box27686_27_gram2471_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2471_run32_eq : (box27686_27_gram2471_run0.bind (run row27686Orientation.signs 5 0x826186b996b896756175)) = box27686_27_gram2471_run32 := by decide +kernel

private theorem box27686_27_gram2471_run : box27686_27_gram2470_left.bind (run row27686Orientation.signs 37 0x826186b996b8967561759671957186217621984061a5978382738073a65376539843635287a184a1849381935273954391439043637253719541403132a043a7765375a154a1a471a371) = box27686_27_gram2471_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x826186b996b8967561759671957186217621984061a5978382738073a65376539843635287a184a1849381935273954391439043637253719541403132a043a7765375a154a1a471a371 box27686_27_gram2471_run0_eq (box27686_27_gram2471_run32_eq)

def box27686_27_gram2471 : Tree 12 := .close 37 0x826186b996b8967561759671957186217621984061a5978382738073a65376539843635287a184a1849381935273954391439043637253719541403132a043a7765375a154a1a471a371
private theorem box27686_27_gram2471_checked : box27686_27_gram2471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2470_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2471_run (by decide +kernel)

private def box27686_27_gram2472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2470_right.bind (run row27686Orientation.signs 32 0x6082607276816081826186b996b89675617598a3978382738073984387a1957197418621762121a0a94061a58193a2738273a65376539143904363525371403143a732a787a35273a07375a182a1a471a371))).map Grid.toRows)
private def box27686_27_gram2472_run0 : Option (Grid 12) := box27686_27_gram2472_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2472_run0_eq : (box27686_27_gram2470_right.bind (run row27686Orientation.signs 32 0x6082607276816081826186b996b89675617598a3978382738073984387a1957197418621762121a0a94061a58193a2738273a65376539143904363525371403143a732a787a35273a07375a182a1a471a371)) = box27686_27_gram2472_run0 := by decide +kernel

private def box27686_27_gram2472_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2472_run0.bind (run row27686Orientation.signs 9 0x6082607276816081826186b996b896756175))).map Grid.toRows)
private def box27686_27_gram2472_run32 : Option (Grid 12) := box27686_27_gram2472_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2472_run32_eq : (box27686_27_gram2472_run0.bind (run row27686Orientation.signs 9 0x6082607276816081826186b996b896756175)) = box27686_27_gram2472_run32 := by decide +kernel

private theorem box27686_27_gram2472_run : box27686_27_gram2470_right.bind (run row27686Orientation.signs 41 0x6082607276816081826186b996b89675617598a3978382738073984387a1957197418621762121a0a94061a58193a2738273a65376539143904363525371403143a732a787a35273a07375a182a1a471a371) = box27686_27_gram2472_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x6082607276816081826186b996b89675617598a3978382738073984387a1957197418621762121a0a94061a58193a2738273a65376539143904363525371403143a732a787a35273a07375a182a1a471a371 box27686_27_gram2472_run0_eq (box27686_27_gram2472_run32_eq)

def box27686_27_gram2472 : Tree 12 := .close 41 0x6082607276816081826186b996b89675617598a3978382738073984387a1957197418621762121a0a94061a58193a2738273a65376539143904363525371403143a732a787a35273a07375a182a1a471a371
private theorem box27686_27_gram2472_checked : box27686_27_gram2472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2470_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2472_run (by decide +kernel)

def box27686_27_gram2470 : Tree 12 := .split 18 0x637276539840637284a0849321738073403132a0327087a3a073a072a371537143717031 1 10 (124242844696180) box27686_27_gram2471 box27686_27_gram2472
private theorem box27686_27_gram2470_checked : box27686_27_gram2470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2466_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2470_run box27686_27_gram2470_left_eq box27686_27_gram2470_right_eq box27686_27_gram2471_checked box27686_27_gram2472_checked

def box27686_27_gram2466 : Tree 12 := .split 2 0x75a1a471 3 7 (85303353836932) box27686_27_gram2467 box27686_27_gram2470
private theorem box27686_27_gram2466_checked : box27686_27_gram2466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2458_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2466_run box27686_27_gram2466_left_eq box27686_27_gram2466_right_eq box27686_27_gram2467_checked box27686_27_gram2470_checked

def box27686_27_gram2458 : Tree 12 := .split 0 0x0 1 7 (-61789466856046) box27686_27_gram2459 box27686_27_gram2466
private theorem box27686_27_gram2458_checked : box27686_27_gram2458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2457_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2458_run box27686_27_gram2458_left_eq box27686_27_gram2458_right_eq box27686_27_gram2459_checked box27686_27_gram2466_checked

private def box27686_27_gram2473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2457_right.bind (run row27686Orientation.signs 1 0x82a1))).map Grid.toRows)
private def box27686_27_gram2473_run0 : Option (Grid 12) := box27686_27_gram2473_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2473_run0_eq : (box27686_27_gram2457_right.bind (run row27686Orientation.signs 1 0x82a1)) = box27686_27_gram2473_run0 := by decide +kernel

private theorem box27686_27_gram2473_run : box27686_27_gram2457_right.bind (run row27686Orientation.signs 1 0x82a1) = box27686_27_gram2473_run0 :=
  box27686_27_gram2473_run0_eq

private def box27686_27_gram2473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2473_run0 0 0 1 7 (-61789466856046) false).map Grid.toRows)
private def box27686_27_gram2473_left : Option (Grid 12) := box27686_27_gram2473_leftRows.map Grid.ofRows
private theorem box27686_27_gram2473_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2473_run0 0 0 1 7 (-61789466856046) false = box27686_27_gram2473_left := by decide +kernel

private def box27686_27_gram2473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2473_run0 0 0 1 7 (-61789466856046) true).map Grid.toRows)
private def box27686_27_gram2473_right : Option (Grid 12) := box27686_27_gram2473_rightRows.map Grid.ofRows
private theorem box27686_27_gram2473_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2473_run0 0 0 1 7 (-61789466856046) true = box27686_27_gram2473_right := by decide +kernel

private def box27686_27_gram2474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2473_left.bind (run row27686Orientation.signs 20 0x7653637298408073765363725371a05170514031327084a787a3507375a1a471a371437132717031))).map Grid.toRows)
private def box27686_27_gram2474_run0 : Option (Grid 12) := box27686_27_gram2474_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2474_run0_eq : (box27686_27_gram2473_left.bind (run row27686Orientation.signs 20 0x7653637298408073765363725371a05170514031327084a787a3507375a1a471a371437132717031)) = box27686_27_gram2474_run0 := by decide +kernel

private theorem box27686_27_gram2474_run : box27686_27_gram2473_left.bind (run row27686Orientation.signs 20 0x7653637298408073765363725371a05170514031327084a787a3507375a1a471a371437132717031) = box27686_27_gram2474_run0 :=
  box27686_27_gram2474_run0_eq

private def box27686_27_gram2474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2474_run0 0 0 3 7 (85303353836932) false).map Grid.toRows)
private def box27686_27_gram2474_left : Option (Grid 12) := box27686_27_gram2474_leftRows.map Grid.ofRows
private theorem box27686_27_gram2474_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2474_run0 0 0 3 7 (85303353836932) false = box27686_27_gram2474_left := by decide +kernel

private def box27686_27_gram2474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2474_run0 0 0 3 7 (85303353836932) true).map Grid.toRows)
private def box27686_27_gram2474_right : Option (Grid 12) := box27686_27_gram2474_rightRows.map Grid.ofRows
private theorem box27686_27_gram2474_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2474_run0 0 0 3 7 (85303353836932) true = box27686_27_gram2474_right := by decide +kernel

private def box27686_27_gram2475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2474_left.bind (run row27686Orientation.signs 17 0x81932173914350313270984084a743a787a380a38493a0736372a371537170313270))).map Grid.toRows)
private def box27686_27_gram2475_run0 : Option (Grid 12) := box27686_27_gram2475_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2475_run0_eq : (box27686_27_gram2474_left.bind (run row27686Orientation.signs 17 0x81932173914350313270984084a743a787a380a38493a0736372a371537170313270)) = box27686_27_gram2475_run0 := by decide +kernel

private theorem box27686_27_gram2475_run : box27686_27_gram2474_left.bind (run row27686Orientation.signs 17 0x81932173914350313270984084a743a787a380a38493a0736372a371537170313270) = box27686_27_gram2475_run0 :=
  box27686_27_gram2475_run0_eq

private def box27686_27_gram2475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2475_run0 0 0 1 10 (135538463514766) false).map Grid.toRows)
private def box27686_27_gram2475_left : Option (Grid 12) := box27686_27_gram2475_leftRows.map Grid.ofRows
private theorem box27686_27_gram2475_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2475_run0 0 0 1 10 (135538463514766) false = box27686_27_gram2475_left := by decide +kernel

private def box27686_27_gram2475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2475_run0 0 0 1 10 (135538463514766) true).map Grid.toRows)
private def box27686_27_gram2475_right : Option (Grid 12) := box27686_27_gram2475_rightRows.map Grid.ofRows
private theorem box27686_27_gram2475_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2475_run0 0 0 1 10 (135538463514766) true = box27686_27_gram2475_right := by decide +kernel

private def box27686_27_gram2476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2475_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675978387a19571862176219840974061a5849381939783a65376539143904363525371403184a021a043a7a27382735273807387a175a182a1a471a371a051))).map Grid.toRows)
private def box27686_27_gram2476_run0 : Option (Grid 12) := box27686_27_gram2476_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2476_run0_eq : (box27686_27_gram2475_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675978387a19571862176219840974061a5849381939783a65376539143904363525371403184a021a043a7a27382735273807387a175a182a1a471a371a051)) = box27686_27_gram2476_run0 := by decide +kernel

private def box27686_27_gram2476_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2476_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6))).map Grid.toRows)
private def box27686_27_gram2476_run32 : Option (Grid 12) := box27686_27_gram2476_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2476_run32_eq : (box27686_27_gram2476_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6)) = box27686_27_gram2476_run32 := by decide +kernel

private theorem box27686_27_gram2476_run : box27686_27_gram2475_left.bind (run row27686Orientation.signs 35 0x86b996b898b69675978387a19571862176219840974061a5849381939783a65376539143904363525371403184a021a043a7a27382735273807387a175a182a1a471a371a051) = box27686_27_gram2476_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x86b996b898b69675978387a19571862176219840974061a5849381939783a65376539143904363525371403184a021a043a7a27382735273807387a175a182a1a471a371a051 box27686_27_gram2476_run0_eq (box27686_27_gram2476_run32_eq)

def box27686_27_gram2476 : Tree 12 := .close 35 0x86b996b898b69675978387a19571862176219840974061a5849381939783a65376539143904363525371403184a021a043a7a27382735273807387a175a182a1a471a371a051
private theorem box27686_27_gram2476_checked : box27686_27_gram2476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2475_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2476_run (by decide +kernel)

private def box27686_27_gram2477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2475_right.bind (run row27686Orientation.signs 32 0x862121a086b996b8967561758273984387a184a19571a051974150318621762184a021a061a58193a2738273a653765391436352537143a732a75273a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_27_gram2477_run0 : Option (Grid 12) := box27686_27_gram2477_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2477_run0_eq : (box27686_27_gram2475_right.bind (run row27686Orientation.signs 32 0x862121a086b996b8967561758273984387a184a19571a051974150318621762184a021a061a58193a2738273a653765391436352537143a732a75273a073807387a175a1a471a371)) = box27686_27_gram2477_run0 := by decide +kernel

private def box27686_27_gram2477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2477_run0.bind (run row27686Orientation.signs 4 0x862121a086b996b8))).map Grid.toRows)
private def box27686_27_gram2477_run32 : Option (Grid 12) := box27686_27_gram2477_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2477_run32_eq : (box27686_27_gram2477_run0.bind (run row27686Orientation.signs 4 0x862121a086b996b8)) = box27686_27_gram2477_run32 := by decide +kernel

private theorem box27686_27_gram2477_run : box27686_27_gram2475_right.bind (run row27686Orientation.signs 36 0x862121a086b996b8967561758273984387a184a19571a051974150318621762184a021a061a58193a2738273a653765391436352537143a732a75273a073807387a175a1a471a371) = box27686_27_gram2477_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x862121a086b996b8967561758273984387a184a19571a051974150318621762184a021a061a58193a2738273a653765391436352537143a732a75273a073807387a175a1a471a371 box27686_27_gram2477_run0_eq (box27686_27_gram2477_run32_eq)

def box27686_27_gram2477 : Tree 12 := .close 36 0x862121a086b996b8967561758273984387a184a19571a051974150318621762184a021a061a58193a2738273a653765391436352537143a732a75273a073807387a175a1a471a371
private theorem box27686_27_gram2477_checked : box27686_27_gram2477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2475_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2477_run (by decide +kernel)

def box27686_27_gram2475 : Tree 12 := .split 17 0x81932173914350313270984084a743a787a380a38493a0736372a371537170313270 1 10 (135538463514766) box27686_27_gram2476 box27686_27_gram2477
private theorem box27686_27_gram2475_checked : box27686_27_gram2475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2474_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2475_run box27686_27_gram2475_left_eq box27686_27_gram2475_right_eq box27686_27_gram2476_checked box27686_27_gram2477_checked

private def box27686_27_gram2478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2474_right.bind (run row27686Orientation.signs 26 0x635221308193527391439043637250313270984084a743a787a380a38493a07376536372a3716371537132717051753170313270))).map Grid.toRows)
private def box27686_27_gram2478_run0 : Option (Grid 12) := box27686_27_gram2478_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2478_run0_eq : (box27686_27_gram2474_right.bind (run row27686Orientation.signs 26 0x635221308193527391439043637250313270984084a743a787a380a38493a07376536372a3716371537132717051753170313270)) = box27686_27_gram2478_run0 := by decide +kernel

private theorem box27686_27_gram2478_run : box27686_27_gram2474_right.bind (run row27686Orientation.signs 26 0x635221308193527391439043637250313270984084a743a787a380a38493a07376536372a3716371537132717051753170313270) = box27686_27_gram2478_run0 :=
  box27686_27_gram2478_run0_eq

private def box27686_27_gram2478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2478_run0 0 0 1 10 (135538463514766) false).map Grid.toRows)
private def box27686_27_gram2478_left : Option (Grid 12) := box27686_27_gram2478_leftRows.map Grid.ofRows
private theorem box27686_27_gram2478_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2478_run0 0 0 1 10 (135538463514766) false = box27686_27_gram2478_left := by decide +kernel

private def box27686_27_gram2478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2478_run0 0 0 1 10 (135538463514766) true).map Grid.toRows)
private def box27686_27_gram2478_right : Option (Grid 12) := box27686_27_gram2478_rightRows.map Grid.ofRows
private theorem box27686_27_gram2478_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2478_run0 0 0 1 10 (135538463514766) true = box27686_27_gram2478_right := by decide +kernel

private def box27686_27_gram2479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2478_left.bind (run row27686Orientation.signs 32 0x98b696759783984387a1957197418621762184a086b996b861a596a381939843954391436352957153714031a621862184a021a0a94043a761a5a6759783a273827352738073a65387a175a154a182a1a471a371a051))).map Grid.toRows)
private def box27686_27_gram2479_run0 : Option (Grid 12) := box27686_27_gram2479_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2479_run0_eq : (box27686_27_gram2478_left.bind (run row27686Orientation.signs 32 0x98b696759783984387a1957197418621762184a086b996b861a596a381939843954391436352957153714031a621862184a021a0a94043a761a5a6759783a273827352738073a65387a175a154a182a1a471a371a051)) = box27686_27_gram2479_run0 := by decide +kernel

private def box27686_27_gram2479_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2479_run0.bind (run row27686Orientation.signs 11 0x98b696759783984387a1957197418621762184a086b9))).map Grid.toRows)
private def box27686_27_gram2479_run32 : Option (Grid 12) := box27686_27_gram2479_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2479_run32_eq : (box27686_27_gram2479_run0.bind (run row27686Orientation.signs 11 0x98b696759783984387a1957197418621762184a086b9)) = box27686_27_gram2479_run32 := by decide +kernel

private theorem box27686_27_gram2479_run : box27686_27_gram2478_left.bind (run row27686Orientation.signs 43 0x98b696759783984387a1957197418621762184a086b996b861a596a381939843954391436352957153714031a621862184a021a0a94043a761a5a6759783a273827352738073a65387a175a154a182a1a471a371a051) = box27686_27_gram2479_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b696759783984387a1957197418621762184a086b996b861a596a381939843954391436352957153714031a621862184a021a0a94043a761a5a6759783a273827352738073a65387a175a154a182a1a471a371a051 box27686_27_gram2479_run0_eq (box27686_27_gram2479_run32_eq)

def box27686_27_gram2479 : Tree 12 := .close 43 0x98b696759783984387a1957197418621762184a086b996b861a596a381939843954391436352957153714031a621862184a021a0a94043a761a5a6759783a273827352738073a65387a175a154a182a1a471a371a051
private theorem box27686_27_gram2479_checked : box27686_27_gram2479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2478_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2479_run (by decide +kernel)

private def box27686_27_gram2480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2478_right.bind (run row27686Orientation.signs 32 0x826182a021a086b996b8967561758193a273807398439543914387a19571a351a051974150318621762184a082a021a03270974043a761a58193a27380737653914390435371a451705154314031a621213043a732a761a587a3a273a073a65375a154a182a1a471a371a051))).map Grid.toRows)
private def box27686_27_gram2480_run0 : Option (Grid 12) := box27686_27_gram2480_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2480_run0_eq : (box27686_27_gram2478_right.bind (run row27686Orientation.signs 32 0x826182a021a086b996b8967561758193a273807398439543914387a19571a351a051974150318621762184a082a021a03270974043a761a58193a27380737653914390435371a451705154314031a621213043a732a761a587a3a273a073a65375a154a182a1a471a371a051)) = box27686_27_gram2480_run0 := by decide +kernel

private def box27686_27_gram2480_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2480_run0.bind (run row27686Orientation.signs 22 0x826182a021a086b996b8967561758193a273807398439543914387a19571a351a051974150318621762184a0))).map Grid.toRows)
private def box27686_27_gram2480_run32 : Option (Grid 12) := box27686_27_gram2480_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2480_run32_eq : (box27686_27_gram2480_run0.bind (run row27686Orientation.signs 22 0x826182a021a086b996b8967561758193a273807398439543914387a19571a351a051974150318621762184a0)) = box27686_27_gram2480_run32 := by decide +kernel

private theorem box27686_27_gram2480_run : box27686_27_gram2478_right.bind (run row27686Orientation.signs 54 0x826182a021a086b996b8967561758193a273807398439543914387a19571a351a051974150318621762184a082a021a03270974043a761a58193a27380737653914390435371a451705154314031a621213043a732a761a587a3a273a073a65375a154a182a1a471a371a051) = box27686_27_gram2480_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x826182a021a086b996b8967561758193a273807398439543914387a19571a351a051974150318621762184a082a021a03270974043a761a58193a27380737653914390435371a451705154314031a621213043a732a761a587a3a273a073a65375a154a182a1a471a371a051 box27686_27_gram2480_run0_eq (box27686_27_gram2480_run32_eq)

def box27686_27_gram2480 : Tree 12 := .close 54 0x826182a021a086b996b8967561758193a273807398439543914387a19571a351a051974150318621762184a082a021a03270974043a761a58193a27380737653914390435371a451705154314031a621213043a732a761a587a3a273a073a65375a154a182a1a471a371a051
private theorem box27686_27_gram2480_checked : box27686_27_gram2480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2478_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2480_run (by decide +kernel)

def box27686_27_gram2478 : Tree 12 := .split 26 0x635221308193527391439043637250313270984084a743a787a380a38493a07376536372a3716371537132717051753170313270 1 10 (135538463514766) box27686_27_gram2479 box27686_27_gram2480
private theorem box27686_27_gram2478_checked : box27686_27_gram2478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2474_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2478_run box27686_27_gram2478_left_eq box27686_27_gram2478_right_eq box27686_27_gram2479_checked box27686_27_gram2480_checked

def box27686_27_gram2474 : Tree 12 := .split 20 0x7653637298408073765363725371a05170514031327084a787a3507375a1a471a371437132717031 3 7 (85303353836932) box27686_27_gram2475 box27686_27_gram2478
private theorem box27686_27_gram2474_checked : box27686_27_gram2474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2473_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2474_run box27686_27_gram2474_left_eq box27686_27_gram2474_right_eq box27686_27_gram2475_checked box27686_27_gram2478_checked

private def box27686_27_gram2481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2473_right.bind (run row27686Orientation.signs 4 0x547175a1a4717031))).map Grid.toRows)
private def box27686_27_gram2481_run0 : Option (Grid 12) := box27686_27_gram2481_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2481_run0_eq : (box27686_27_gram2473_right.bind (run row27686Orientation.signs 4 0x547175a1a4717031)) = box27686_27_gram2481_run0 := by decide +kernel

private theorem box27686_27_gram2481_run : box27686_27_gram2473_right.bind (run row27686Orientation.signs 4 0x547175a1a4717031) = box27686_27_gram2481_run0 :=
  box27686_27_gram2481_run0_eq

private def box27686_27_gram2481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2481_run0 0 0 3 7 (85303353836932) false).map Grid.toRows)
private def box27686_27_gram2481_left : Option (Grid 12) := box27686_27_gram2481_leftRows.map Grid.ofRows
private theorem box27686_27_gram2481_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2481_run0 0 0 3 7 (85303353836932) false = box27686_27_gram2481_left := by decide +kernel

private def box27686_27_gram2481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2481_run0 0 0 3 7 (85303353836932) true).map Grid.toRows)
private def box27686_27_gram2481_right : Option (Grid 12) := box27686_27_gram2481_rightRows.map Grid.ofRows
private theorem box27686_27_gram2481_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2481_run0 0 0 3 7 (85303353836932) true = box27686_27_gram2481_right := by decide +kernel

private def box27686_27_gram2482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2481_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b996b861759671862176216175762161a5a621984061a58471a62161a584938193a65376536352973198a084a0a940a27382735273217380739143904363724031327084a743a732a787a3a07376536372a072a371537170313270))).map Grid.toRows)
private def box27686_27_gram2482_run0 : Option (Grid 12) := box27686_27_gram2482_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2482_run0_eq : (box27686_27_gram2481_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b996b861759671862176216175762161a5a621984061a58471a62161a584938193a65376536352973198a084a0a940a27382735273217380739143904363724031327084a743a732a787a3a07376536372a072a371537170313270)) = box27686_27_gram2482_run0 := by decide +kernel

private def box27686_27_gram2482_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2482_run0.bind (run row27686Orientation.signs 20 0x86b996b898b696718621762186b996b861759671862176216175762161a5a621984061a58471a621))).map Grid.toRows)
private def box27686_27_gram2482_run32 : Option (Grid 12) := box27686_27_gram2482_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2482_run32_eq : (box27686_27_gram2482_run0.bind (run row27686Orientation.signs 20 0x86b996b898b696718621762186b996b861759671862176216175762161a5a621984061a58471a621)) = box27686_27_gram2482_run32 := by decide +kernel

private theorem box27686_27_gram2482_run : box27686_27_gram2481_left.bind (run row27686Orientation.signs 52 0x86b996b898b696718621762186b996b861759671862176216175762161a5a621984061a58471a62161a584938193a65376536352973198a084a0a940a27382735273217380739143904363724031327084a743a732a787a3a07376536372a072a371537170313270) = box27686_27_gram2482_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x86b996b898b696718621762186b996b861759671862176216175762161a5a621984061a58471a62161a584938193a65376536352973198a084a0a940a27382735273217380739143904363724031327084a743a732a787a3a07376536372a072a371537170313270 box27686_27_gram2482_run0_eq (box27686_27_gram2482_run32_eq)

def box27686_27_gram2482 : Tree 12 := .close 52 0x86b996b898b696718621762186b996b861759671862176216175762161a5a621984061a58471a62161a584938193a65376536352973198a084a0a940a27382735273217380739143904363724031327084a743a732a787a3a07376536372a072a371537170313270
private theorem box27686_27_gram2482_checked : box27686_27_gram2482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2481_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2482_run (by decide +kernel)

private def box27686_27_gram2483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2481_right.bind (run row27686Orientation.signs 32 0x218682a38193a273a382826186b996b898b6617596718621762186b9967561757621984061a5a62161a58193a653765363529571973198a084a0a94097402130a27382735273807395439143637295714031327084a743a732a787a3a073765391436372a072a37153714371973170313270))).map Grid.toRows)
private def box27686_27_gram2483_run0 : Option (Grid 12) := box27686_27_gram2483_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2483_run0_eq : (box27686_27_gram2481_right.bind (run row27686Orientation.signs 32 0x218682a38193a273a382826186b996b898b6617596718621762186b9967561757621984061a5a62161a58193a653765363529571973198a084a0a94097402130a27382735273807395439143637295714031327084a743a732a787a3a073765391436372a072a37153714371973170313270)) = box27686_27_gram2483_run0 := by decide +kernel

private def box27686_27_gram2483_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2483_run0.bind (run row27686Orientation.signs 25 0x218682a38193a273a382826186b996b898b6617596718621762186b9967561757621984061a5a62161a58193a65376536352))).map Grid.toRows)
private def box27686_27_gram2483_run32 : Option (Grid 12) := box27686_27_gram2483_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2483_run32_eq : (box27686_27_gram2483_run0.bind (run row27686Orientation.signs 25 0x218682a38193a273a382826186b996b898b6617596718621762186b9967561757621984061a5a62161a58193a65376536352)) = box27686_27_gram2483_run32 := by decide +kernel

private theorem box27686_27_gram2483_run : box27686_27_gram2481_right.bind (run row27686Orientation.signs 57 0x218682a38193a273a382826186b996b898b6617596718621762186b9967561757621984061a5a62161a58193a653765363529571973198a084a0a94097402130a27382735273807395439143637295714031327084a743a732a787a3a073765391436372a072a37153714371973170313270) = box27686_27_gram2483_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x218682a38193a273a382826186b996b898b6617596718621762186b9967561757621984061a5a62161a58193a653765363529571973198a084a0a94097402130a27382735273807395439143637295714031327084a743a732a787a3a073765391436372a072a37153714371973170313270 box27686_27_gram2483_run0_eq (box27686_27_gram2483_run32_eq)

def box27686_27_gram2483 : Tree 12 := .close 57 0x218682a38193a273a382826186b996b898b6617596718621762186b9967561757621984061a5a62161a58193a653765363529571973198a084a0a94097402130a27382735273807395439143637295714031327084a743a732a787a3a073765391436372a072a37153714371973170313270
private theorem box27686_27_gram2483_checked : box27686_27_gram2483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2481_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2483_run (by decide +kernel)

def box27686_27_gram2481 : Tree 12 := .split 4 0x547175a1a4717031 3 7 (85303353836932) box27686_27_gram2482 box27686_27_gram2483
private theorem box27686_27_gram2481_checked : box27686_27_gram2481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2473_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2481_run box27686_27_gram2481_left_eq box27686_27_gram2481_right_eq box27686_27_gram2482_checked box27686_27_gram2483_checked

def box27686_27_gram2473 : Tree 12 := .split 1 0x82a1 1 7 (-61789466856046) box27686_27_gram2474 box27686_27_gram2481
private theorem box27686_27_gram2473_checked : box27686_27_gram2473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2457_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2473_run box27686_27_gram2473_left_eq box27686_27_gram2473_right_eq box27686_27_gram2474_checked box27686_27_gram2481_checked

def box27686_27_gram2457 : Tree 12 := .split 2 0x95419173 1 10 (129890654105473) box27686_27_gram2458 box27686_27_gram2473
theorem box27686_27_gram2457_checked : box27686_27_gram2457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2431_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2457_run box27686_27_gram2457_left_eq box27686_27_gram2457_right_eq box27686_27_gram2458_checked box27686_27_gram2473_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
