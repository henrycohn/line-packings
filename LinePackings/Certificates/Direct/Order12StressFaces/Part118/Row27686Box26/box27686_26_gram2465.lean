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
private theorem box27686_26_gram2465_run : box27686_26_gram2437_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2437_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2437_right

private def box27686_26_gram2465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2437_right 0 0 3 7 (102649413516536) false).map Grid.toRows)
private def box27686_26_gram2465_left : Option (Grid 12) := box27686_26_gram2465_leftRows.map Grid.ofRows
private theorem box27686_26_gram2465_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2437_right 0 0 3 7 (102649413516536) false = box27686_26_gram2465_left := by decide +kernel

private def box27686_26_gram2465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2437_right 0 0 3 7 (102649413516536) true).map Grid.toRows)
private def box27686_26_gram2465_right : Option (Grid 12) := box27686_26_gram2465_rightRows.map Grid.ofRows
private theorem box27686_26_gram2465_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2437_right 0 0 3 7 (102649413516536) true = box27686_26_gram2465_right := by decide +kernel

private def box27686_26_gram2466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2465_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_26_gram2466_run0 : Option (Grid 12) := box27686_26_gram2466_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2466_run0_eq : (box27686_26_gram2465_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_26_gram2466_run0 := by decide +kernel

private theorem box27686_26_gram2466_run : box27686_26_gram2465_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_26_gram2466_run0 :=
  box27686_26_gram2466_run0_eq

private def box27686_26_gram2466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2466_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
private def box27686_26_gram2466_left : Option (Grid 12) := box27686_26_gram2466_leftRows.map Grid.ofRows
private theorem box27686_26_gram2466_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2466_run0 0 0 1 10 (129547090978453) false = box27686_26_gram2466_left := by decide +kernel

private def box27686_26_gram2466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2466_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
private def box27686_26_gram2466_right : Option (Grid 12) := box27686_26_gram2466_rightRows.map Grid.ofRows
private theorem box27686_26_gram2466_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2466_run0 0 0 1 10 (129547090978453) true = box27686_26_gram2466_right := by decide +kernel

private def box27686_26_gram2467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2466_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_26_gram2467_run0 : Option (Grid 12) := box27686_26_gram2467_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2467_run0_eq : (box27686_26_gram2466_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_26_gram2467_run0 := by decide +kernel

private theorem box27686_26_gram2467_run : box27686_26_gram2466_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_26_gram2467_run0 :=
  box27686_26_gram2467_run0_eq

private def box27686_26_gram2467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2467_run0 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram2467_left : Option (Grid 12) := box27686_26_gram2467_leftRows.map Grid.ofRows
private theorem box27686_26_gram2467_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2467_run0 0 0 1 7 (-38946335238856) false = box27686_26_gram2467_left := by decide +kernel

private def box27686_26_gram2467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2467_run0 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram2467_right : Option (Grid 12) := box27686_26_gram2467_rightRows.map Grid.ofRows
private theorem box27686_26_gram2467_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2467_run0 0 0 1 7 (-38946335238856) true = box27686_26_gram2467_right := by decide +kernel

private def box27686_26_gram2468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2467_left.bind (run row27686Orientation.signs 8 0x547184a743a787a375a1a471a3717031))).map Grid.toRows)
private def box27686_26_gram2468_run0 : Option (Grid 12) := box27686_26_gram2468_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2468_run0_eq : (box27686_26_gram2467_left.bind (run row27686Orientation.signs 8 0x547184a743a787a375a1a471a3717031)) = box27686_26_gram2468_run0 := by decide +kernel

private theorem box27686_26_gram2468_run : box27686_26_gram2467_left.bind (run row27686Orientation.signs 8 0x547184a743a787a375a1a471a3717031) = box27686_26_gram2468_run0 :=
  box27686_26_gram2468_run0_eq

private def box27686_26_gram2468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2468_run0 0 0 3 7 (96753532718449) false).map Grid.toRows)
private def box27686_26_gram2468_left : Option (Grid 12) := box27686_26_gram2468_leftRows.map Grid.ofRows
private theorem box27686_26_gram2468_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2468_run0 0 0 3 7 (96753532718449) false = box27686_26_gram2468_left := by decide +kernel

private def box27686_26_gram2468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2468_run0 0 0 3 7 (96753532718449) true).map Grid.toRows)
private def box27686_26_gram2468_right : Option (Grid 12) := box27686_26_gram2468_rightRows.map Grid.ofRows
private theorem box27686_26_gram2468_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2468_run0 0 0 3 7 (96753532718449) true = box27686_26_gram2468_right := by decide +kernel

private def box27686_26_gram2469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2468_left.bind (run row27686Orientation.signs 20 0x6372765384a021305273807363724031327032a787a3a07376536372a072a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram2469_run0 : Option (Grid 12) := box27686_26_gram2469_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2469_run0_eq : (box27686_26_gram2468_left.bind (run row27686Orientation.signs 20 0x6372765384a021305273807363724031327032a787a3a07376536372a072a3715371437170313270)) = box27686_26_gram2469_run0 := by decide +kernel

private theorem box27686_26_gram2469_run : box27686_26_gram2468_left.bind (run row27686Orientation.signs 20 0x6372765384a021305273807363724031327032a787a3a07376536372a072a3715371437170313270) = box27686_26_gram2469_run0 :=
  box27686_26_gram2469_run0_eq

private def box27686_26_gram2469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2469_run0 0 0 1 10 (123887935485335) false).map Grid.toRows)
private def box27686_26_gram2469_left : Option (Grid 12) := box27686_26_gram2469_leftRows.map Grid.ofRows
private theorem box27686_26_gram2469_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2469_run0 0 0 1 10 (123887935485335) false = box27686_26_gram2469_left := by decide +kernel

private def box27686_26_gram2469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2469_run0 0 0 1 10 (123887935485335) true).map Grid.toRows)
private def box27686_26_gram2469_right : Option (Grid 12) := box27686_26_gram2469_rightRows.map Grid.ofRows
private theorem box27686_26_gram2469_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2469_run0 0 0 1 10 (123887935485335) true = box27686_26_gram2469_right := by decide +kernel

private def box27686_26_gram2470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2469_left.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b896758675617598a39753954186217621a94061a5819397838573827380739843914353714031a62184a0984043a761a587a3a273a653635275a154a152a1a471a371))).map Grid.toRows)
private def box27686_26_gram2470_run0 : Option (Grid 12) := box27686_26_gram2470_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2470_run0_eq : (box27686_26_gram2469_left.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b896758675617598a39753954186217621a94061a5819397838573827380739843914353714031a62184a0984043a761a587a3a273a653635275a154a152a1a471a371)) = box27686_26_gram2470_run0 := by decide +kernel

private def box27686_26_gram2470_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2470_run0.bind (run row27686Orientation.signs 9 0x60828072607276816081826186b996b89675))).map Grid.toRows)
private def box27686_26_gram2470_run32 : Option (Grid 12) := box27686_26_gram2470_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2470_run32_eq : (box27686_26_gram2470_run0.bind (run row27686Orientation.signs 9 0x60828072607276816081826186b996b89675)) = box27686_26_gram2470_run32 := by decide +kernel

private theorem box27686_26_gram2470_run : box27686_26_gram2469_left.bind (run row27686Orientation.signs 41 0x60828072607276816081826186b996b896758675617598a39753954186217621a94061a5819397838573827380739843914353714031a62184a0984043a761a587a3a273a653635275a154a152a1a471a371) = box27686_26_gram2470_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x60828072607276816081826186b996b896758675617598a39753954186217621a94061a5819397838573827380739843914353714031a62184a0984043a761a587a3a273a653635275a154a152a1a471a371 box27686_26_gram2470_run0_eq (box27686_26_gram2470_run32_eq)

def box27686_26_gram2470 : Tree 12 := .close 41 0x60828072607276816081826186b996b896758675617598a39753954186217621a94061a5819397838573827380739843914353714031a62184a0984043a761a587a3a273a653635275a154a152a1a471a371
private theorem box27686_26_gram2470_checked : box27686_26_gram2470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2469_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2470_run (by decide +kernel)

private def box27686_26_gram2471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2469_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b696758675617585739753957185719541862176219840974021a761a5a273827380739753a6539143635252a15371213043a732a721a787a3a273527375a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram2471_run0 : Option (Grid 12) := box27686_26_gram2471_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2471_run0_eq : (box27686_26_gram2469_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b696758675617585739753957185719541862176219840974021a761a5a273827380739753a6539143635252a15371213043a732a721a787a3a273527375a154a1a471a371)) = box27686_26_gram2471_run0 := by decide +kernel

private def box27686_26_gram2471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2471_run0.bind (run row27686Orientation.signs 8 0x81628132826186b996b898b696758675))).map Grid.toRows)
private def box27686_26_gram2471_run32 : Option (Grid 12) := box27686_26_gram2471_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2471_run32_eq : (box27686_26_gram2471_run0.bind (run row27686Orientation.signs 8 0x81628132826186b996b898b696758675)) = box27686_26_gram2471_run32 := by decide +kernel

private theorem box27686_26_gram2471_run : box27686_26_gram2469_right.bind (run row27686Orientation.signs 40 0x81628132826186b996b898b696758675617585739753957185719541862176219840974021a761a5a273827380739753a6539143635252a15371213043a732a721a787a3a273527375a154a1a471a371) = box27686_26_gram2471_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x81628132826186b996b898b696758675617585739753957185719541862176219840974021a761a5a273827380739753a6539143635252a15371213043a732a721a787a3a273527375a154a1a471a371 box27686_26_gram2471_run0_eq (box27686_26_gram2471_run32_eq)

def box27686_26_gram2471 : Tree 12 := .close 40 0x81628132826186b996b898b696758675617585739753957185719541862176219840974021a761a5a273827380739753a6539143635252a15371213043a732a721a787a3a273527375a154a1a471a371
private theorem box27686_26_gram2471_checked : box27686_26_gram2471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2469_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2471_run (by decide +kernel)

def box27686_26_gram2469 : Tree 12 := .split 20 0x6372765384a021305273807363724031327032a787a3a07376536372a072a3715371437170313270 1 10 (123887935485335) box27686_26_gram2470 box27686_26_gram2471
private theorem box27686_26_gram2469_checked : box27686_26_gram2469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2468_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2469_run box27686_26_gram2469_left_eq box27686_26_gram2469_right_eq box27686_26_gram2470_checked box27686_26_gram2471_checked

private def box27686_26_gram2472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2468_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b6967561758671762161757621984076536352615252a1957184a09740213063208273527380739541403160213270213032a787a3a0739143a0726072a37153714371973170313270))).map Grid.toRows)
private def box27686_26_gram2472_run0 : Option (Grid 12) := box27686_26_gram2472_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2472_run0_eq : (box27686_26_gram2468_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b6967561758671762161757621984076536352615252a1957184a09740213063208273527380739541403160213270213032a787a3a0739143a0726072a37153714371973170313270)) = box27686_26_gram2472_run0 := by decide +kernel

private def box27686_26_gram2472_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2472_run0.bind (run row27686Orientation.signs 10 0x81628132826186b996b898b69675617586717621))).map Grid.toRows)
private def box27686_26_gram2472_run32 : Option (Grid 12) := box27686_26_gram2472_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2472_run32_eq : (box27686_26_gram2472_run0.bind (run row27686Orientation.signs 10 0x81628132826186b996b898b69675617586717621)) = box27686_26_gram2472_run32 := by decide +kernel

private theorem box27686_26_gram2472_run : box27686_26_gram2468_right.bind (run row27686Orientation.signs 42 0x81628132826186b996b898b6967561758671762161757621984076536352615252a1957184a09740213063208273527380739541403160213270213032a787a3a0739143a0726072a37153714371973170313270) = box27686_26_gram2472_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x81628132826186b996b898b6967561758671762161757621984076536352615252a1957184a09740213063208273527380739541403160213270213032a787a3a0739143a0726072a37153714371973170313270 box27686_26_gram2472_run0_eq (box27686_26_gram2472_run32_eq)

def box27686_26_gram2472 : Tree 12 := .close 42 0x81628132826186b996b898b6967561758671762161757621984076536352615252a1957184a09740213063208273527380739541403160213270213032a787a3a0739143a0726072a37153714371973170313270
private theorem box27686_26_gram2472_checked : box27686_26_gram2472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2468_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2472_run (by decide +kernel)

def box27686_26_gram2468 : Tree 12 := .split 8 0x547184a743a787a375a1a471a3717031 3 7 (96753532718449) box27686_26_gram2469 box27686_26_gram2472
private theorem box27686_26_gram2468_checked : box27686_26_gram2468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2467_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2468_run box27686_26_gram2468_left_eq box27686_26_gram2468_right_eq box27686_26_gram2469_checked box27686_26_gram2472_checked

private def box27686_26_gram2473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2467_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718671637198a086b996b898b661a587a38073a372a67196718671762198a02130321086b996b821a798b661a587a38073a372a67196718671a27176212130321021a7617587a3a372a27176212130321021a76175a27176212130321021a761a576536352a271a62121306320321021a76152a271527160212130321021a76152a27198a0a94097402130321021a7527380739753a271a0517051405195415031213021a7a2735073914350a15371327032a787a3a072607287a175a1a4715471a37143717031))).map Grid.toRows)
private def box27686_26_gram2473_run0 : Option (Grid 12) := box27686_26_gram2473_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2473_run0_eq : (box27686_26_gram2467_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718671637198a086b996b898b661a587a38073a372a67196718671762198a02130321086b996b821a798b661a587a38073a372a67196718671a27176212130321021a7617587a3a372a27176212130321021a76175a27176212130321021a761a576536352a271a62121306320321021a76152a271527160212130321021a76152a27198a0a94097402130321021a7527380739753a271a0517051405195415031213021a7a2735073914350a15371327032a787a3a072607287a175a1a4715471a37143717031)) = box27686_26_gram2473_run0 := by decide +kernel

private def box27686_26_gram2473_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2473_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718671637198a086b996b898b661a587a38073a372a67196718671762198a02130321086b996b821a798b661a587a38073a372a67196718671a27176212130321021a7617587a3a372a27176212130321021a76175a27176212130321021a761a576536352a271a62121306320321021a76152a271527160212130321021a76152a27198a0a940))).map Grid.toRows)
private def box27686_26_gram2473_run32 : Option (Grid 12) := box27686_26_gram2473_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2473_run32_eq : (box27686_26_gram2473_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718671637198a086b996b898b661a587a38073a372a67196718671762198a02130321086b996b821a798b661a587a38073a372a67196718671a27176212130321021a7617587a3a372a27176212130321021a76175a27176212130321021a761a576536352a271a62121306320321021a76152a271527160212130321021a76152a27198a0a940)) = box27686_26_gram2473_run32 := by decide +kernel

private def box27686_26_gram2473_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2473_run32.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718671637198a086b996b898b661a587a38073a372a67196718671762198a02130321086b996b821a798b661a587a38073a372a67196718671a27176212130321021a7617587a3))).map Grid.toRows)
private def box27686_26_gram2473_run64 : Option (Grid 12) := box27686_26_gram2473_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2473_run64_eq : (box27686_26_gram2473_run32.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718671637198a086b996b898b661a587a38073a372a67196718671762198a02130321086b996b821a798b661a587a38073a372a67196718671a27176212130321021a7617587a3)) = box27686_26_gram2473_run64 := by decide +kernel

private def box27686_26_gram2473_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2473_run64.bind (run row27686Orientation.signs 8 0x63b996b8b39898b696718671637198a0))).map Grid.toRows)
private def box27686_26_gram2473_run96 : Option (Grid 12) := box27686_26_gram2473_run96Rows.map Grid.ofRows
private theorem box27686_26_gram2473_run96_eq : (box27686_26_gram2473_run64.bind (run row27686Orientation.signs 8 0x63b996b8b39898b696718671637198a0)) = box27686_26_gram2473_run96 := by decide +kernel

private theorem box27686_26_gram2473_run : box27686_26_gram2467_right.bind (run row27686Orientation.signs 104 0x63b996b8b39898b696718671637198a086b996b898b661a587a38073a372a67196718671762198a02130321086b996b821a798b661a587a38073a372a67196718671a27176212130321021a7617587a3a372a27176212130321021a76175a27176212130321021a761a576536352a271a62121306320321021a76152a271527160212130321021a76152a27198a0a94097402130321021a7527380739753a271a0517051405195415031213021a7a2735073914350a15371327032a787a3a072607287a175a1a4715471a37143717031) = box27686_26_gram2473_run96 :=
  run_from_eq row27686Orientation.signs 32 72 0x63b996b8b39898b696718671637198a086b996b898b661a587a38073a372a67196718671762198a02130321086b996b821a798b661a587a38073a372a67196718671a27176212130321021a7617587a3a372a27176212130321021a76175a27176212130321021a761a576536352a271a62121306320321021a76152a271527160212130321021a76152a27198a0a94097402130321021a7527380739753a271a0517051405195415031213021a7a2735073914350a15371327032a787a3a072607287a175a1a4715471a37143717031 box27686_26_gram2473_run0_eq (run_from_eq row27686Orientation.signs 32 40 0x63b996b8b39898b696718671637198a086b996b898b661a587a38073a372a67196718671762198a02130321086b996b821a798b661a587a38073a372a67196718671a27176212130321021a7617587a3a372a27176212130321021a76175a27176212130321021a761a576536352a271a62121306320321021a76152a271527160212130321021a76152a27198a0a940 box27686_26_gram2473_run32_eq (run_from_eq row27686Orientation.signs 32 8 0x63b996b8b39898b696718671637198a086b996b898b661a587a38073a372a67196718671762198a02130321086b996b821a798b661a587a38073a372a67196718671a27176212130321021a7617587a3 box27686_26_gram2473_run64_eq (box27686_26_gram2473_run96_eq)))

def box27686_26_gram2473 : Tree 12 := .close 104 0x63b996b8b39898b696718671637198a086b996b898b661a587a38073a372a67196718671762198a02130321086b996b821a798b661a587a38073a372a67196718671a27176212130321021a7617587a3a372a27176212130321021a76175a27176212130321021a761a576536352a271a62121306320321021a76152a271527160212130321021a76152a27198a0a94097402130321021a7527380739753a271a0517051405195415031213021a7a2735073914350a15371327032a787a3a072607287a175a1a4715471a37143717031
private theorem box27686_26_gram2473_checked : box27686_26_gram2473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2467_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2473_run (by decide +kernel)

def box27686_26_gram2467 : Tree 12 := .split 1 0x54a1 1 7 (-38946335238856) box27686_26_gram2468 box27686_26_gram2473
private theorem box27686_26_gram2467_checked : box27686_26_gram2467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2466_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2467_run box27686_26_gram2467_left_eq box27686_26_gram2467_right_eq box27686_26_gram2468_checked box27686_26_gram2473_checked

private def box27686_26_gram2474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2466_right.bind (run row27686Orientation.signs 6 0x2130327043a732a7a471a371))).map Grid.toRows)
private def box27686_26_gram2474_run0 : Option (Grid 12) := box27686_26_gram2474_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2474_run0_eq : (box27686_26_gram2466_right.bind (run row27686Orientation.signs 6 0x2130327043a732a7a471a371)) = box27686_26_gram2474_run0 := by decide +kernel

private theorem box27686_26_gram2474_run : box27686_26_gram2466_right.bind (run row27686Orientation.signs 6 0x2130327043a732a7a471a371) = box27686_26_gram2474_run0 :=
  box27686_26_gram2474_run0_eq

private def box27686_26_gram2474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2474_run0 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram2474_left : Option (Grid 12) := box27686_26_gram2474_leftRows.map Grid.ofRows
private theorem box27686_26_gram2474_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2474_run0 0 0 1 7 (-38946335238856) false = box27686_26_gram2474_left := by decide +kernel

private def box27686_26_gram2474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2474_run0 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram2474_right : Option (Grid 12) := box27686_26_gram2474_rightRows.map Grid.ofRows
private theorem box27686_26_gram2474_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2474_run0 0 0 1 7 (-38946335238856) true = box27686_26_gram2474_right := by decide +kernel

private def box27686_26_gram2475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2474_left.bind (run row27686Orientation.signs 32 0x409884a798b687a3a382a3729671876182618621321086b996b821a798b661a582a38073a372a6719671a27182618621762198a097402130321021a761a587a382a380a38273a372a671a2718261862176212130321021a7617587a3a372a27176212130321021a761a58273a271a621a9402130321021a7975376a26152a2715271a05195415031213021a7a2735273547153714031327032a787a391435043a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_26_gram2475_run0 : Option (Grid 12) := box27686_26_gram2475_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2475_run0_eq : (box27686_26_gram2474_left.bind (run row27686Orientation.signs 32 0x409884a798b687a3a382a3729671876182618621321086b996b821a798b661a582a38073a372a6719671a27182618621762198a097402130321021a761a587a382a380a38273a372a671a2718261862176212130321021a7617587a3a372a27176212130321021a761a58273a271a621a9402130321021a7975376a26152a2715271a05195415031213021a7a2735273547153714031327032a787a391435043a07275a1a471a37143717031)) = box27686_26_gram2475_run0 := by decide +kernel

private def box27686_26_gram2475_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2475_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a3a382a3729671876182618621321086b996b821a798b661a582a38073a372a6719671a27182618621762198a097402130321021a761a587a382a380a38273a372a671a2718261862176212130321021a7617587a3a372a27176212130321021a761a58273))).map Grid.toRows)
private def box27686_26_gram2475_run32 : Option (Grid 12) := box27686_26_gram2475_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2475_run32_eq : (box27686_26_gram2475_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a3a382a3729671876182618621321086b996b821a798b661a582a38073a372a6719671a27182618621762198a097402130321021a761a587a382a380a38273a372a671a2718261862176212130321021a7617587a3a372a27176212130321021a761a58273)) = box27686_26_gram2475_run32 := by decide +kernel

private def box27686_26_gram2475_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2475_run32.bind (run row27686Orientation.signs 22 0x409884a798b687a3a382a3729671876182618621321086b996b821a798b661a582a38073a372a6719671a271))).map Grid.toRows)
private def box27686_26_gram2475_run64 : Option (Grid 12) := box27686_26_gram2475_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2475_run64_eq : (box27686_26_gram2475_run32.bind (run row27686Orientation.signs 22 0x409884a798b687a3a382a3729671876182618621321086b996b821a798b661a582a38073a372a6719671a271)) = box27686_26_gram2475_run64 := by decide +kernel

private theorem box27686_26_gram2475_run : box27686_26_gram2474_left.bind (run row27686Orientation.signs 86 0x409884a798b687a3a382a3729671876182618621321086b996b821a798b661a582a38073a372a6719671a27182618621762198a097402130321021a761a587a382a380a38273a372a671a2718261862176212130321021a7617587a3a372a27176212130321021a761a58273a271a621a9402130321021a7975376a26152a2715271a05195415031213021a7a2735273547153714031327032a787a391435043a07275a1a471a37143717031) = box27686_26_gram2475_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x409884a798b687a3a382a3729671876182618621321086b996b821a798b661a582a38073a372a6719671a27182618621762198a097402130321021a761a587a382a380a38273a372a671a2718261862176212130321021a7617587a3a372a27176212130321021a761a58273a271a621a9402130321021a7975376a26152a2715271a05195415031213021a7a2735273547153714031327032a787a391435043a07275a1a471a37143717031 box27686_26_gram2475_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x409884a798b687a3a382a3729671876182618621321086b996b821a798b661a582a38073a372a6719671a27182618621762198a097402130321021a761a587a382a380a38273a372a671a2718261862176212130321021a7617587a3a372a27176212130321021a761a58273 box27686_26_gram2475_run32_eq (box27686_26_gram2475_run64_eq))

def box27686_26_gram2475 : Tree 12 := .close 86 0x409884a798b687a3a382a3729671876182618621321086b996b821a798b661a582a38073a372a6719671a27182618621762198a097402130321021a761a587a382a380a38273a372a671a2718261862176212130321021a7617587a3a372a27176212130321021a761a58273a271a621a9402130321021a7975376a26152a2715271a05195415031213021a7a2735273547153714031327032a787a391435043a07275a1a471a37143717031
private theorem box27686_26_gram2475_checked : box27686_26_gram2475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2474_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2475_run (by decide +kernel)

private def box27686_26_gram2476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2474_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a273a371))).map Grid.toRows)
private def box27686_26_gram2476_run0 : Option (Grid 12) := box27686_26_gram2476_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2476_run0_eq : (box27686_26_gram2474_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a273a371)) = box27686_26_gram2476_run0 := by decide +kernel

private theorem box27686_26_gram2476_run : box27686_26_gram2474_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a273a371) = box27686_26_gram2476_run0 :=
  box27686_26_gram2476_run0_eq

def box27686_26_gram2476 : Tree 12 := .close 9 0x321021a7a2712130321032a721a7a273a371
private theorem box27686_26_gram2476_checked : box27686_26_gram2476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2474_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2476_run (by decide +kernel)

def box27686_26_gram2474 : Tree 12 := .split 6 0x2130327043a732a7a471a371 1 7 (-38946335238856) box27686_26_gram2475 box27686_26_gram2476
private theorem box27686_26_gram2474_checked : box27686_26_gram2474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2466_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2474_run box27686_26_gram2474_left_eq box27686_26_gram2474_right_eq box27686_26_gram2475_checked box27686_26_gram2476_checked

def box27686_26_gram2466 : Tree 12 := .split 1 0x7031 1 10 (129547090978453) box27686_26_gram2467 box27686_26_gram2474
private theorem box27686_26_gram2466_checked : box27686_26_gram2466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2465_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2466_run box27686_26_gram2466_left_eq box27686_26_gram2466_right_eq box27686_26_gram2467_checked box27686_26_gram2474_checked

private def box27686_26_gram2477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2465_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031))).map Grid.toRows)
private def box27686_26_gram2477_run0 : Option (Grid 12) := box27686_26_gram2477_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2477_run0_eq : (box27686_26_gram2465_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031)) = box27686_26_gram2477_run0 := by decide +kernel

private theorem box27686_26_gram2477_run : box27686_26_gram2465_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031) = box27686_26_gram2477_run0 :=
  box27686_26_gram2477_run0_eq

private def box27686_26_gram2477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2477_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
private def box27686_26_gram2477_left : Option (Grid 12) := box27686_26_gram2477_leftRows.map Grid.ofRows
private theorem box27686_26_gram2477_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2477_run0 0 0 1 10 (129547090978453) false = box27686_26_gram2477_left := by decide +kernel

private def box27686_26_gram2477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2477_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
private def box27686_26_gram2477_right : Option (Grid 12) := box27686_26_gram2477_rightRows.map Grid.ofRows
private theorem box27686_26_gram2477_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2477_run0 0 0 1 10 (129547090978453) true = box27686_26_gram2477_right := by decide +kernel

private theorem box27686_26_gram2478_run : box27686_26_gram2477_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2477_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2477_left

private def box27686_26_gram2478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2477_left 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram2478_left : Option (Grid 12) := box27686_26_gram2478_leftRows.map Grid.ofRows
private theorem box27686_26_gram2478_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2477_left 0 0 1 7 (-38946335238856) false = box27686_26_gram2478_left := by decide +kernel

private def box27686_26_gram2478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2477_left 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram2478_right : Option (Grid 12) := box27686_26_gram2478_rightRows.map Grid.ofRows
private theorem box27686_26_gram2478_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2477_left 0 0 1 7 (-38946335238856) true = box27686_26_gram2478_right := by decide +kernel

private def box27686_26_gram2479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2478_left.bind (run row27686Orientation.signs 13 0x9541403160212130914354714371327032a775a1a471a3717031))).map Grid.toRows)
private def box27686_26_gram2479_run0 : Option (Grid 12) := box27686_26_gram2479_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2479_run0_eq : (box27686_26_gram2478_left.bind (run row27686Orientation.signs 13 0x9541403160212130914354714371327032a775a1a471a3717031)) = box27686_26_gram2479_run0 := by decide +kernel

private theorem box27686_26_gram2479_run : box27686_26_gram2478_left.bind (run row27686Orientation.signs 13 0x9541403160212130914354714371327032a775a1a471a3717031) = box27686_26_gram2479_run0 :=
  box27686_26_gram2479_run0_eq

private def box27686_26_gram2479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2479_run0 0 0 3 7 (108545294314623) false).map Grid.toRows)
private def box27686_26_gram2479_left : Option (Grid 12) := box27686_26_gram2479_leftRows.map Grid.ofRows
private theorem box27686_26_gram2479_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2479_run0 0 0 3 7 (108545294314623) false = box27686_26_gram2479_left := by decide +kernel

private def box27686_26_gram2479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2479_run0 0 0 3 7 (108545294314623) true).map Grid.toRows)
private def box27686_26_gram2479_right : Option (Grid 12) := box27686_26_gram2479_rightRows.map Grid.ofRows
private theorem box27686_26_gram2479_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2479_run0 0 0 3 7 (108545294314623) true = box27686_26_gram2479_right := by decide +kernel

private def box27686_26_gram2480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2479_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762198406175762184a0974021308493807376536352615252a19571403198a03270a9402130632043a732a787a35273a07380739753a0726072a371537170313270))).map Grid.toRows)
private def box27686_26_gram2480_run0 : Option (Grid 12) := box27686_26_gram2480_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2480_run0_eq : (box27686_26_gram2479_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762198406175762184a0974021308493807376536352615252a19571403198a03270a9402130632043a732a787a35273a07380739753a0726072a371537170313270)) = box27686_26_gram2480_run0 := by decide +kernel

private def box27686_26_gram2480_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2480_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967586717621))).map Grid.toRows)
private def box27686_26_gram2480_run32 : Option (Grid 12) := box27686_26_gram2480_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2480_run32_eq : (box27686_26_gram2480_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967586717621)) = box27686_26_gram2480_run32 := by decide +kernel

private theorem box27686_26_gram2480_run : box27686_26_gram2479_left.bind (run row27686Orientation.signs 38 0x86b996b898b696758671762198406175762184a0974021308493807376536352615252a19571403198a03270a9402130632043a732a787a35273a07380739753a0726072a371537170313270) = box27686_26_gram2480_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x86b996b898b696758671762198406175762184a0974021308493807376536352615252a19571403198a03270a9402130632043a732a787a35273a07380739753a0726072a371537170313270 box27686_26_gram2480_run0_eq (box27686_26_gram2480_run32_eq)

def box27686_26_gram2480 : Tree 12 := .close 38 0x86b996b898b696758671762198406175762184a0974021308493807376536352615252a19571403198a03270a9402130632043a732a787a35273a07380739753a0726072a371537170313270
private theorem box27686_26_gram2480_checked : box27686_26_gram2480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2479_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2480_run (by decide +kernel)

private def box27686_26_gram2481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2479_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762182a098402130321086b921a7967561759571a271762198a084a0a9409740213021a784938273807376539143615252a1a2715271403198a03270a9402130632043a732a787a3a0738073a0726072a37197317031))).map Grid.toRows)
private def box27686_26_gram2481_run0 : Option (Grid 12) := box27686_26_gram2481_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2481_run0_eq : (box27686_26_gram2479_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762182a098402130321086b921a7967561759571a271762198a084a0a9409740213021a784938273807376539143615252a1a2715271403198a03270a9402130632043a732a787a3a0738073a0726072a37197317031)) = box27686_26_gram2481_run0 := by decide +kernel

private def box27686_26_gram2481_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2481_run0.bind (run row27686Orientation.signs 18 0x63b996b8b39898b6637596718621762182a098402130321086b921a7967561759571a271))).map Grid.toRows)
private def box27686_26_gram2481_run32 : Option (Grid 12) := box27686_26_gram2481_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2481_run32_eq : (box27686_26_gram2481_run0.bind (run row27686Orientation.signs 18 0x63b996b8b39898b6637596718621762182a098402130321086b921a7967561759571a271)) = box27686_26_gram2481_run32 := by decide +kernel

private theorem box27686_26_gram2481_run : box27686_26_gram2479_right.bind (run row27686Orientation.signs 50 0x63b996b8b39898b6637596718621762182a098402130321086b921a7967561759571a271762198a084a0a9409740213021a784938273807376539143615252a1a2715271403198a03270a9402130632043a732a787a3a0738073a0726072a37197317031) = box27686_26_gram2481_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x63b996b8b39898b6637596718621762182a098402130321086b921a7967561759571a271762198a084a0a9409740213021a784938273807376539143615252a1a2715271403198a03270a9402130632043a732a787a3a0738073a0726072a37197317031 box27686_26_gram2481_run0_eq (box27686_26_gram2481_run32_eq)

def box27686_26_gram2481 : Tree 12 := .close 50 0x63b996b8b39898b6637596718621762182a098402130321086b921a7967561759571a271762198a084a0a9409740213021a784938273807376539143615252a1a2715271403198a03270a9402130632043a732a787a3a0738073a0726072a37197317031
private theorem box27686_26_gram2481_checked : box27686_26_gram2481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2479_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2481_run (by decide +kernel)

def box27686_26_gram2479 : Tree 12 := .split 13 0x9541403160212130914354714371327032a775a1a471a3717031 3 7 (108545294314623) box27686_26_gram2480 box27686_26_gram2481
private theorem box27686_26_gram2479_checked : box27686_26_gram2479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2478_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2479_run box27686_26_gram2479_left_eq box27686_26_gram2479_right_eq box27686_26_gram2480_checked box27686_26_gram2481_checked

private def box27686_26_gram2482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2478_right.bind (run row27686Orientation.signs 12 0x21a7a2712130321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_26_gram2482_run0 : Option (Grid 12) := box27686_26_gram2482_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2482_run0_eq : (box27686_26_gram2478_right.bind (run row27686Orientation.signs 12 0x21a7a2712130321021a7a2712130321032a721a7a371a271)) = box27686_26_gram2482_run0 := by decide +kernel

private theorem box27686_26_gram2482_run : box27686_26_gram2478_right.bind (run row27686Orientation.signs 12 0x21a7a2712130321021a7a2712130321032a721a7a371a271) = box27686_26_gram2482_run0 :=
  box27686_26_gram2482_run0_eq

def box27686_26_gram2482 : Tree 12 := .close 12 0x21a7a2712130321021a7a2712130321032a721a7a371a271
private theorem box27686_26_gram2482_checked : box27686_26_gram2482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2478_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2482_run (by decide +kernel)

def box27686_26_gram2478 : Tree 12 := .split 0 0x0 1 7 (-38946335238856) box27686_26_gram2479 box27686_26_gram2482
private theorem box27686_26_gram2478_checked : box27686_26_gram2478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2477_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2478_run box27686_26_gram2478_left_eq box27686_26_gram2478_right_eq box27686_26_gram2479_checked box27686_26_gram2482_checked

private def box27686_26_gram2483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2477_right.bind (run row27686Orientation.signs 2 0x32a7a371))).map Grid.toRows)
private def box27686_26_gram2483_run0 : Option (Grid 12) := box27686_26_gram2483_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2483_run0_eq : (box27686_26_gram2477_right.bind (run row27686Orientation.signs 2 0x32a7a371)) = box27686_26_gram2483_run0 := by decide +kernel

private theorem box27686_26_gram2483_run : box27686_26_gram2477_right.bind (run row27686Orientation.signs 2 0x32a7a371) = box27686_26_gram2483_run0 :=
  box27686_26_gram2483_run0_eq

private def box27686_26_gram2483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2483_run0 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram2483_left : Option (Grid 12) := box27686_26_gram2483_leftRows.map Grid.ofRows
private theorem box27686_26_gram2483_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2483_run0 0 0 1 7 (-38946335238856) false = box27686_26_gram2483_left := by decide +kernel

private def box27686_26_gram2483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2483_run0 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram2483_right : Option (Grid 12) := box27686_26_gram2483_rightRows.map Grid.ofRows
private theorem box27686_26_gram2483_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2483_run0 0 0 1 7 (-38946335238856) true = box27686_26_gram2483_right := by decide +kernel

private def box27686_26_gram2484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2483_left.bind (run row27686Orientation.signs 10 0x312021a7a2712130321032a721a7a371a2712130))).map Grid.toRows)
private def box27686_26_gram2484_run0 : Option (Grid 12) := box27686_26_gram2484_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2484_run0_eq : (box27686_26_gram2483_left.bind (run row27686Orientation.signs 10 0x312021a7a2712130321032a721a7a371a2712130)) = box27686_26_gram2484_run0 := by decide +kernel

private theorem box27686_26_gram2484_run : box27686_26_gram2483_left.bind (run row27686Orientation.signs 10 0x312021a7a2712130321032a721a7a371a2712130) = box27686_26_gram2484_run0 :=
  box27686_26_gram2484_run0_eq

def box27686_26_gram2484 : Tree 12 := .close 10 0x312021a7a2712130321032a721a7a371a2712130
private theorem box27686_26_gram2484_checked : box27686_26_gram2484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2483_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2484_run (by decide +kernel)

private def box27686_26_gram2485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2483_right.bind (run row27686Orientation.signs 6 0x321032a721a7a371a2712130))).map Grid.toRows)
private def box27686_26_gram2485_run0 : Option (Grid 12) := box27686_26_gram2485_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2485_run0_eq : (box27686_26_gram2483_right.bind (run row27686Orientation.signs 6 0x321032a721a7a371a2712130)) = box27686_26_gram2485_run0 := by decide +kernel

private theorem box27686_26_gram2485_run : box27686_26_gram2483_right.bind (run row27686Orientation.signs 6 0x321032a721a7a371a2712130) = box27686_26_gram2485_run0 :=
  box27686_26_gram2485_run0_eq

def box27686_26_gram2485 : Tree 12 := .close 6 0x321032a721a7a371a2712130
private theorem box27686_26_gram2485_checked : box27686_26_gram2485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2483_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2485_run (by decide +kernel)

def box27686_26_gram2483 : Tree 12 := .split 2 0x32a7a371 1 7 (-38946335238856) box27686_26_gram2484 box27686_26_gram2485
private theorem box27686_26_gram2483_checked : box27686_26_gram2483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2477_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2483_run box27686_26_gram2483_left_eq box27686_26_gram2483_right_eq box27686_26_gram2484_checked box27686_26_gram2485_checked

def box27686_26_gram2477 : Tree 12 := .split 6 0x2130327032a7a273a3717031 1 10 (129547090978453) box27686_26_gram2478 box27686_26_gram2483
private theorem box27686_26_gram2477_checked : box27686_26_gram2477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2465_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2477_run box27686_26_gram2477_left_eq box27686_26_gram2477_right_eq box27686_26_gram2478_checked box27686_26_gram2483_checked

def box27686_26_gram2465 : Tree 12 := .split 0 0x0 3 7 (102649413516536) box27686_26_gram2466 box27686_26_gram2477
theorem box27686_26_gram2465_checked : box27686_26_gram2465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2437_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2465_run box27686_26_gram2465_left_eq box27686_26_gram2465_right_eq box27686_26_gram2466_checked box27686_26_gram2477_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
