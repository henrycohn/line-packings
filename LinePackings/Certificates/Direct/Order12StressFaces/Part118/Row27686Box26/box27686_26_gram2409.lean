module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram2409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2393_right.bind (run row27686Orientation.signs 2 0x61a587a1))).map Grid.toRows)
private def box27686_26_gram2409_run0 : Option (Grid 12) := box27686_26_gram2409_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2409_run0_eq : (box27686_26_gram2393_right.bind (run row27686Orientation.signs 2 0x61a587a1)) = box27686_26_gram2409_run0 := by decide +kernel

private theorem box27686_26_gram2409_run : box27686_26_gram2393_right.bind (run row27686Orientation.signs 2 0x61a587a1) = box27686_26_gram2409_run0 :=
  box27686_26_gram2409_run0_eq

private def box27686_26_gram2409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2409_run0 0 0 1 7 (-61474421511911) false).map Grid.toRows)
private def box27686_26_gram2409_left : Option (Grid 12) := box27686_26_gram2409_leftRows.map Grid.ofRows
private theorem box27686_26_gram2409_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2409_run0 0 0 1 7 (-61474421511911) false = box27686_26_gram2409_left := by decide +kernel

private def box27686_26_gram2409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2409_run0 0 0 1 7 (-61474421511911) true).map Grid.toRows)
private def box27686_26_gram2409_right : Option (Grid 12) := box27686_26_gram2409_rightRows.map Grid.ofRows
private theorem box27686_26_gram2409_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2409_run0 0 0 1 7 (-61474421511911) true = box27686_26_gram2409_right := by decide +kernel

private def box27686_26_gram2410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2409_left.bind (run row27686Orientation.signs 16 0x6372527376536372547153719731327032a7a675a273a07375a1a471a3717031))).map Grid.toRows)
private def box27686_26_gram2410_run0 : Option (Grid 12) := box27686_26_gram2410_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2410_run0_eq : (box27686_26_gram2409_left.bind (run row27686Orientation.signs 16 0x6372527376536372547153719731327032a7a675a273a07375a1a471a3717031)) = box27686_26_gram2410_run0 := by decide +kernel

private theorem box27686_26_gram2410_run : box27686_26_gram2409_left.bind (run row27686Orientation.signs 16 0x6372527376536372547153719731327032a7a675a273a07375a1a471a3717031) = box27686_26_gram2410_run0 :=
  box27686_26_gram2410_run0_eq

private def box27686_26_gram2410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2410_run0 0 0 3 7 (73170009526101) false).map Grid.toRows)
private def box27686_26_gram2410_left : Option (Grid 12) := box27686_26_gram2410_leftRows.map Grid.ofRows
private theorem box27686_26_gram2410_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2410_run0 0 0 3 7 (73170009526101) false = box27686_26_gram2410_left := by decide +kernel

private def box27686_26_gram2410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2410_run0 0 0 3 7 (73170009526101) true).map Grid.toRows)
private def box27686_26_gram2410_right : Option (Grid 12) := box27686_26_gram2410_rightRows.map Grid.ofRows
private theorem box27686_26_gram2410_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2410_run0 0 0 3 7 (73170009526101) true = box27686_26_gram2410_right := by decide +kernel

private def box27686_26_gram2411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2410_left.bind (run row27686Orientation.signs 32 0x81b6b1a6ba96ba86b1848493b1939873a67398639163a653a3828732763296716371826186b963b996b8b39898b661a59671a62186217621984086b984a798b661a587a19671a6218621762186b9967561758193967195717621a94098409740213021a761a5a27382738073a65376539143904363524031327084a743a732a787a35273a072a371537170313270))).map Grid.toRows)
private def box27686_26_gram2411_run0 : Option (Grid 12) := box27686_26_gram2411_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2411_run0_eq : (box27686_26_gram2410_left.bind (run row27686Orientation.signs 32 0x81b6b1a6ba96ba86b1848493b1939873a67398639163a653a3828732763296716371826186b963b996b8b39898b661a59671a62186217621984086b984a798b661a587a19671a6218621762186b9967561758193967195717621a94098409740213021a761a5a27382738073a65376539143904363524031327084a743a732a787a35273a072a371537170313270)) = box27686_26_gram2411_run0 := by decide +kernel

private def box27686_26_gram2411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2411_run0.bind (run row27686Orientation.signs 32 0x81b6b1a6ba96ba86b1848493b1939873a67398639163a653a3828732763296716371826186b963b996b8b39898b661a59671a62186217621984086b984a798b661a587a19671a6218621762186b9))).map Grid.toRows)
private def box27686_26_gram2411_run32 : Option (Grid 12) := box27686_26_gram2411_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2411_run32_eq : (box27686_26_gram2411_run0.bind (run row27686Orientation.signs 32 0x81b6b1a6ba96ba86b1848493b1939873a67398639163a653a3828732763296716371826186b963b996b8b39898b661a59671a62186217621984086b984a798b661a587a19671a6218621762186b9)) = box27686_26_gram2411_run32 := by decide +kernel

private def box27686_26_gram2411_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2411_run32.bind (run row27686Orientation.signs 7 0x81b6b1a6ba96ba86b1848493b193))).map Grid.toRows)
private def box27686_26_gram2411_run64 : Option (Grid 12) := box27686_26_gram2411_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2411_run64_eq : (box27686_26_gram2411_run32.bind (run row27686Orientation.signs 7 0x81b6b1a6ba96ba86b1848493b193)) = box27686_26_gram2411_run64 := by decide +kernel

private theorem box27686_26_gram2411_run : box27686_26_gram2410_left.bind (run row27686Orientation.signs 71 0x81b6b1a6ba96ba86b1848493b1939873a67398639163a653a3828732763296716371826186b963b996b8b39898b661a59671a62186217621984086b984a798b661a587a19671a6218621762186b9967561758193967195717621a94098409740213021a761a5a27382738073a65376539143904363524031327084a743a732a787a35273a072a371537170313270) = box27686_26_gram2411_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x81b6b1a6ba96ba86b1848493b1939873a67398639163a653a3828732763296716371826186b963b996b8b39898b661a59671a62186217621984086b984a798b661a587a19671a6218621762186b9967561758193967195717621a94098409740213021a761a5a27382738073a65376539143904363524031327084a743a732a787a35273a072a371537170313270 box27686_26_gram2411_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x81b6b1a6ba96ba86b1848493b1939873a67398639163a653a3828732763296716371826186b963b996b8b39898b661a59671a62186217621984086b984a798b661a587a19671a6218621762186b9 box27686_26_gram2411_run32_eq (box27686_26_gram2411_run64_eq))

def box27686_26_gram2411 : Tree 12 := .close 71 0x81b6b1a6ba96ba86b1848493b1939873a67398639163a653a3828732763296716371826186b963b996b8b39898b661a59671a62186217621984086b984a798b661a587a19671a6218621762186b9967561758193967195717621a94098409740213021a761a5a27382738073a65376539143904363524031327084a743a732a787a35273a072a371537170313270
private theorem box27686_26_gram2411_checked : box27686_26_gram2411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2410_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2411_run (by decide +kernel)

private def box27686_26_gram2412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2410_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186217621984086b996b884a798b661a587a1a67196718621762186b961a5967581939571a621762198409740213021a761a5a2738273807395439143904395714031a6213270213084a743a732a761a587a3a273a65391436352a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram2412_run0 : Option (Grid 12) := box27686_26_gram2412_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2412_run0_eq : (box27686_26_gram2410_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186217621984086b996b884a798b661a587a1a67196718621762186b961a5967581939571a621762198409740213021a761a5a2738273807395439143904395714031a6213270213084a743a732a761a587a3a273a65391436352a3715371437170313270)) = box27686_26_gram2412_run0 := by decide +kernel

private def box27686_26_gram2412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2412_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b66375967186217621984086b996b884a798b661a587a1a67196718621762186b961a5967581939571))).map Grid.toRows)
private def box27686_26_gram2412_run32 : Option (Grid 12) := box27686_26_gram2412_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2412_run32_eq : (box27686_26_gram2412_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b66375967186217621984086b996b884a798b661a587a1a67196718621762186b961a5967581939571)) = box27686_26_gram2412_run32 := by decide +kernel

private theorem box27686_26_gram2412_run : box27686_26_gram2410_right.bind (run row27686Orientation.signs 56 0x63b996b8b39898b66375967186217621984086b996b884a798b661a587a1a67196718621762186b961a5967581939571a621762198409740213021a761a5a2738273807395439143904395714031a6213270213084a743a732a761a587a3a273a65391436352a3715371437170313270) = box27686_26_gram2412_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x63b996b8b39898b66375967186217621984086b996b884a798b661a587a1a67196718621762186b961a5967581939571a621762198409740213021a761a5a2738273807395439143904395714031a6213270213084a743a732a761a587a3a273a65391436352a3715371437170313270 box27686_26_gram2412_run0_eq (box27686_26_gram2412_run32_eq)

def box27686_26_gram2412 : Tree 12 := .close 56 0x63b996b8b39898b66375967186217621984086b996b884a798b661a587a1a67196718621762186b961a5967581939571a621762198409740213021a761a5a2738273807395439143904395714031a6213270213084a743a732a761a587a3a273a65391436352a3715371437170313270
private theorem box27686_26_gram2412_checked : box27686_26_gram2412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2410_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2412_run (by decide +kernel)

def box27686_26_gram2410 : Tree 12 := .split 16 0x6372527376536372547153719731327032a7a675a273a07375a1a471a3717031 3 7 (73170009526101) box27686_26_gram2411 box27686_26_gram2412
private theorem box27686_26_gram2410_checked : box27686_26_gram2410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2409_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2410_run box27686_26_gram2410_left_eq box27686_26_gram2410_right_eq box27686_26_gram2411_checked box27686_26_gram2412_checked

private def box27686_26_gram2413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2409_right.bind (run row27686Orientation.signs 32 0x63a996b898b696a38673a6217621a321632198402130321084a732a721a761a587a380a3a273a372a621a321a9402130321021a761a5a273a0515031a62132a02130321021a7a273637280a15371403132a0213032a7a273a0735073a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_26_gram2413_run0 : Option (Grid 12) := box27686_26_gram2413_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2413_run0_eq : (box27686_26_gram2409_right.bind (run row27686Orientation.signs 32 0x63a996b898b696a38673a6217621a321632198402130321084a732a721a761a587a380a3a273a372a621a321a9402130321021a761a5a273a0515031a62132a02130321021a7a273637280a15371403132a0213032a7a273a0735073a07287a175a1a471a37143717031)) = box27686_26_gram2413_run0 := by decide +kernel

private def box27686_26_gram2413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2413_run0.bind (run row27686Orientation.signs 21 0x63a996b898b696a38673a6217621a321632198402130321084a732a721a761a587a380a3a273a372a621))).map Grid.toRows)
private def box27686_26_gram2413_run32 : Option (Grid 12) := box27686_26_gram2413_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2413_run32_eq : (box27686_26_gram2413_run0.bind (run row27686Orientation.signs 21 0x63a996b898b696a38673a6217621a321632198402130321084a732a721a761a587a380a3a273a372a621)) = box27686_26_gram2413_run32 := by decide +kernel

private theorem box27686_26_gram2413_run : box27686_26_gram2409_right.bind (run row27686Orientation.signs 53 0x63a996b898b696a38673a6217621a321632198402130321084a732a721a761a587a380a3a273a372a621a321a9402130321021a761a5a273a0515031a62132a02130321021a7a273637280a15371403132a0213032a7a273a0735073a07287a175a1a471a37143717031) = box27686_26_gram2413_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63a996b898b696a38673a6217621a321632198402130321084a732a721a761a587a380a3a273a372a621a321a9402130321021a761a5a273a0515031a62132a02130321021a7a273637280a15371403132a0213032a7a273a0735073a07287a175a1a471a37143717031 box27686_26_gram2413_run0_eq (box27686_26_gram2413_run32_eq)

def box27686_26_gram2413 : Tree 12 := .close 53 0x63a996b898b696a38673a6217621a321632198402130321084a732a721a761a587a380a3a273a372a621a321a9402130321021a761a5a273a0515031a62132a02130321021a7a273637280a15371403132a0213032a7a273a0735073a07287a175a1a471a37143717031
private theorem box27686_26_gram2413_checked : box27686_26_gram2413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2409_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2413_run (by decide +kernel)

def box27686_26_gram2409 : Tree 12 := .split 2 0x61a587a1 1 7 (-61474421511911) box27686_26_gram2410 box27686_26_gram2413
theorem box27686_26_gram2409_checked : box27686_26_gram2409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2393_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2409_run box27686_26_gram2409_left_eq box27686_26_gram2409_right_eq box27686_26_gram2410_checked box27686_26_gram2413_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
