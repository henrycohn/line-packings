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
private theorem box27686_26_gram2584_run : box27686_26_gram2524_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2524_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2524_right

private def box27686_26_gram2584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2524_right 0 0 1 7 (-77801898360547) false).map Grid.toRows)
private def box27686_26_gram2584_left : Option (Grid 12) := box27686_26_gram2584_leftRows.map Grid.ofRows
private theorem box27686_26_gram2584_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2524_right 0 0 1 7 (-77801898360547) false = box27686_26_gram2584_left := by decide +kernel

private def box27686_26_gram2584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2524_right 0 0 1 7 (-77801898360547) true).map Grid.toRows)
private def box27686_26_gram2584_right : Option (Grid 12) := box27686_26_gram2584_rightRows.map Grid.ofRows
private theorem box27686_26_gram2584_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2524_right 0 0 1 7 (-77801898360547) true = box27686_26_gram2584_right := by decide +kernel

private def box27686_26_gram2585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2584_left.bind (run row27686Orientation.signs 3 0x71a571327531))).map Grid.toRows)
private def box27686_26_gram2585_run0 : Option (Grid 12) := box27686_26_gram2585_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2585_run0_eq : (box27686_26_gram2584_left.bind (run row27686Orientation.signs 3 0x71a571327531)) = box27686_26_gram2585_run0 := by decide +kernel

private theorem box27686_26_gram2585_run : box27686_26_gram2584_left.bind (run row27686Orientation.signs 3 0x71a571327531) = box27686_26_gram2585_run0 :=
  box27686_26_gram2585_run0_eq

def box27686_26_gram2585 : Tree 12 := .close 3 0x71a571327531
private theorem box27686_26_gram2585_checked : box27686_26_gram2585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2584_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2585_run (by decide +kernel)

private theorem box27686_26_gram2586_run : box27686_26_gram2584_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2584_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2584_right

private def box27686_26_gram2586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2584_right 0 0 3 7 (161608221497408) false).map Grid.toRows)
private def box27686_26_gram2586_left : Option (Grid 12) := box27686_26_gram2586_leftRows.map Grid.ofRows
private theorem box27686_26_gram2586_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2584_right 0 0 3 7 (161608221497408) false = box27686_26_gram2586_left := by decide +kernel

private def box27686_26_gram2586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2584_right 0 0 3 7 (161608221497408) true).map Grid.toRows)
private def box27686_26_gram2586_right : Option (Grid 12) := box27686_26_gram2586_rightRows.map Grid.ofRows
private theorem box27686_26_gram2586_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2584_right 0 0 3 7 (161608221497408) true = box27686_26_gram2586_right := by decide +kernel

private theorem box27686_26_gram2587_run : box27686_26_gram2586_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2586_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2586_left

private def box27686_26_gram2587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2586_left 0 0 1 10 (163502023937161) false).map Grid.toRows)
private def box27686_26_gram2587_left : Option (Grid 12) := box27686_26_gram2587_leftRows.map Grid.ofRows
private theorem box27686_26_gram2587_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2586_left 0 0 1 10 (163502023937161) false = box27686_26_gram2587_left := by decide +kernel

private def box27686_26_gram2587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2586_left 0 0 1 10 (163502023937161) true).map Grid.toRows)
private def box27686_26_gram2587_right : Option (Grid 12) := box27686_26_gram2587_rightRows.map Grid.ofRows
private theorem box27686_26_gram2587_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2586_left 0 0 1 10 (163502023937161) true = box27686_26_gram2587_right := by decide +kernel

private theorem box27686_26_gram2588_run : box27686_26_gram2587_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2587_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2587_left

private def box27686_26_gram2588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2587_left 0 0 1 7 (-52742095231438) false).map Grid.toRows)
private def box27686_26_gram2588_left : Option (Grid 12) := box27686_26_gram2588_leftRows.map Grid.ofRows
private theorem box27686_26_gram2588_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2587_left 0 0 1 7 (-52742095231438) false = box27686_26_gram2588_left := by decide +kernel

private def box27686_26_gram2588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2587_left 0 0 1 7 (-52742095231438) true).map Grid.toRows)
private def box27686_26_gram2588_right : Option (Grid 12) := box27686_26_gram2588_rightRows.map Grid.ofRows
private theorem box27686_26_gram2588_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2587_left 0 0 1 7 (-52742095231438) true = box27686_26_gram2588_right := by decide +kernel

private def box27686_26_gram2589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2588_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531))).map Grid.toRows)
private def box27686_26_gram2589_run0 : Option (Grid 12) := box27686_26_gram2589_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2589_run0_eq : (box27686_26_gram2588_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531)) = box27686_26_gram2589_run0 := by decide +kernel

private theorem box27686_26_gram2589_run : box27686_26_gram2588_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531) = box27686_26_gram2589_run0 :=
  box27686_26_gram2589_run0_eq

def box27686_26_gram2589 : Tree 12 := .close 5 0xa751753171a575a17531
private theorem box27686_26_gram2589_checked : box27686_26_gram2589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2588_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2589_run (by decide +kernel)

private def box27686_26_gram2590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2588_right.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
private def box27686_26_gram2590_run0 : Option (Grid 12) := box27686_26_gram2590_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2590_run0_eq : (box27686_26_gram2588_right.bind (run row27686Orientation.signs 1 0x4371)) = box27686_26_gram2590_run0 := by decide +kernel

private theorem box27686_26_gram2590_run : box27686_26_gram2588_right.bind (run row27686Orientation.signs 1 0x4371) = box27686_26_gram2590_run0 :=
  box27686_26_gram2590_run0_eq

private def box27686_26_gram2590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2590_run0 0 0 3 7 (138024698305059) false).map Grid.toRows)
private def box27686_26_gram2590_left : Option (Grid 12) := box27686_26_gram2590_leftRows.map Grid.ofRows
private theorem box27686_26_gram2590_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2590_run0 0 0 3 7 (138024698305059) false = box27686_26_gram2590_left := by decide +kernel

private def box27686_26_gram2590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2590_run0 0 0 3 7 (138024698305059) true).map Grid.toRows)
private def box27686_26_gram2590_right : Option (Grid 12) := box27686_26_gram2590_rightRows.map Grid.ofRows
private theorem box27686_26_gram2590_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2590_run0 0 0 3 7 (138024698305059) true = box27686_26_gram2590_right := by decide +kernel

private def box27686_26_gram2591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2590_left.bind (run row27686Orientation.signs 6 0x21303210213032a7a273a371))).map Grid.toRows)
private def box27686_26_gram2591_run0 : Option (Grid 12) := box27686_26_gram2591_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2591_run0_eq : (box27686_26_gram2590_left.bind (run row27686Orientation.signs 6 0x21303210213032a7a273a371)) = box27686_26_gram2591_run0 := by decide +kernel

private theorem box27686_26_gram2591_run : box27686_26_gram2590_left.bind (run row27686Orientation.signs 6 0x21303210213032a7a273a371) = box27686_26_gram2591_run0 :=
  box27686_26_gram2591_run0_eq

private def box27686_26_gram2591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2591_run0 0 0 1 10 (140865401964689) false).map Grid.toRows)
private def box27686_26_gram2591_left : Option (Grid 12) := box27686_26_gram2591_leftRows.map Grid.ofRows
private theorem box27686_26_gram2591_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2591_run0 0 0 1 10 (140865401964689) false = box27686_26_gram2591_left := by decide +kernel

private def box27686_26_gram2591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2591_run0 0 0 1 10 (140865401964689) true).map Grid.toRows)
private def box27686_26_gram2591_right : Option (Grid 12) := box27686_26_gram2591_rightRows.map Grid.ofRows
private theorem box27686_26_gram2591_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2591_run0 0 0 1 10 (140865401964689) true = box27686_26_gram2591_right := by decide +kernel

private theorem box27686_26_gram2592_run : box27686_26_gram2591_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2591_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2591_left

private def box27686_26_gram2592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2591_left 0 0 1 7 (-40212193666883) false).map Grid.toRows)
private def box27686_26_gram2592_left : Option (Grid 12) := box27686_26_gram2592_leftRows.map Grid.ofRows
private theorem box27686_26_gram2592_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2591_left 0 0 1 7 (-40212193666883) false = box27686_26_gram2592_left := by decide +kernel

private def box27686_26_gram2592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2591_left 0 0 1 7 (-40212193666883) true).map Grid.toRows)
private def box27686_26_gram2592_right : Option (Grid 12) := box27686_26_gram2592_rightRows.map Grid.ofRows
private theorem box27686_26_gram2592_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2591_left 0 0 1 7 (-40212193666883) true = box27686_26_gram2592_right := by decide +kernel

private def box27686_26_gram2593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2592_left.bind (run row27686Orientation.signs 3 0x5471504375a1))).map Grid.toRows)
private def box27686_26_gram2593_run0 : Option (Grid 12) := box27686_26_gram2593_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2593_run0_eq : (box27686_26_gram2592_left.bind (run row27686Orientation.signs 3 0x5471504375a1)) = box27686_26_gram2593_run0 := by decide +kernel

private theorem box27686_26_gram2593_run : box27686_26_gram2592_left.bind (run row27686Orientation.signs 3 0x5471504375a1) = box27686_26_gram2593_run0 :=
  box27686_26_gram2593_run0_eq

private def box27686_26_gram2593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2593_run0 0 0 3 7 (126232936708885) false).map Grid.toRows)
private def box27686_26_gram2593_left : Option (Grid 12) := box27686_26_gram2593_leftRows.map Grid.ofRows
private theorem box27686_26_gram2593_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2593_run0 0 0 3 7 (126232936708885) false = box27686_26_gram2593_left := by decide +kernel

private def box27686_26_gram2593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2593_run0 0 0 3 7 (126232936708885) true).map Grid.toRows)
private def box27686_26_gram2593_right : Option (Grid 12) := box27686_26_gram2593_rightRows.map Grid.ofRows
private theorem box27686_26_gram2593_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2593_run0 0 0 3 7 (126232936708885) true = box27686_26_gram2593_right := by decide +kernel

private def box27686_26_gram2594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2593_left.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762182a061a5a073a6212130321061a5a62161a5a621213032106152a2715271523121303210405197315031213032a7827380739143a371537143717031))).map Grid.toRows)
private def box27686_26_gram2594_run0 : Option (Grid 12) := box27686_26_gram2594_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2594_run0_eq : (box27686_26_gram2593_left.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762182a061a5a073a6212130321061a5a62161a5a621213032106152a2715271523121303210405197315031213032a7827380739143a371537143717031)) = box27686_26_gram2594_run0 := by decide +kernel

private def box27686_26_gram2594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2594_run0.bind (run row27686Orientation.signs 4 0x61a5a671762161a5))).map Grid.toRows)
private def box27686_26_gram2594_run32 : Option (Grid 12) := box27686_26_gram2594_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2594_run32_eq : (box27686_26_gram2594_run0.bind (run row27686Orientation.signs 4 0x61a5a671762161a5)) = box27686_26_gram2594_run32 := by decide +kernel

private theorem box27686_26_gram2594_run : box27686_26_gram2593_left.bind (run row27686Orientation.signs 36 0x61a5a671762161a5a671762182a061a5a073a6212130321061a5a62161a5a621213032106152a2715271523121303210405197315031213032a7827380739143a371537143717031) = box27686_26_gram2594_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x61a5a671762161a5a671762182a061a5a073a6212130321061a5a62161a5a621213032106152a2715271523121303210405197315031213032a7827380739143a371537143717031 box27686_26_gram2594_run0_eq (box27686_26_gram2594_run32_eq)

private def box27686_26_gram2594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2594_run32 0 0 1 10 (129547090978453) false).map Grid.toRows)
private def box27686_26_gram2594_left : Option (Grid 12) := box27686_26_gram2594_leftRows.map Grid.ofRows
private theorem box27686_26_gram2594_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2594_run32 0 0 1 10 (129547090978453) false = box27686_26_gram2594_left := by decide +kernel

private def box27686_26_gram2594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2594_run32 0 0 1 10 (129547090978453) true).map Grid.toRows)
private def box27686_26_gram2594_right : Option (Grid 12) := box27686_26_gram2594_rightRows.map Grid.ofRows
private theorem box27686_26_gram2594_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2594_run32 0 0 1 10 (129547090978453) true = box27686_26_gram2594_right := by decide +kernel

private def box27686_26_gram2595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2594_left.bind (run row27686Orientation.signs 32 0x862182a0213086b996b832a798b661a58193807387a281a2a382a671967182618621762198a082a0a94086b996b898b661a58073904387a2a6719671826140518621762198a082a0a94061a5a07354a1a671a471a371a2718261a05186217621))).map Grid.toRows)
private def box27686_26_gram2595_run0 : Option (Grid 12) := box27686_26_gram2595_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2595_run0_eq : (box27686_26_gram2594_left.bind (run row27686Orientation.signs 32 0x862182a0213086b996b832a798b661a58193807387a281a2a382a671967182618621762198a082a0a94086b996b898b661a58073904387a2a6719671826140518621762198a082a0a94061a5a07354a1a671a471a371a2718261a05186217621)) = box27686_26_gram2595_run0 := by decide +kernel

private def box27686_26_gram2595_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2595_run0.bind (run row27686Orientation.signs 16 0x862182a0213086b996b832a798b661a58193807387a281a2a382a67196718261))).map Grid.toRows)
private def box27686_26_gram2595_run32 : Option (Grid 12) := box27686_26_gram2595_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2595_run32_eq : (box27686_26_gram2595_run0.bind (run row27686Orientation.signs 16 0x862182a0213086b996b832a798b661a58193807387a281a2a382a67196718261)) = box27686_26_gram2595_run32 := by decide +kernel

private theorem box27686_26_gram2595_run : box27686_26_gram2594_left.bind (run row27686Orientation.signs 48 0x862182a0213086b996b832a798b661a58193807387a281a2a382a671967182618621762198a082a0a94086b996b898b661a58073904387a2a6719671826140518621762198a082a0a94061a5a07354a1a671a471a371a2718261a05186217621) = box27686_26_gram2595_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x862182a0213086b996b832a798b661a58193807387a281a2a382a671967182618621762198a082a0a94086b996b898b661a58073904387a2a6719671826140518621762198a082a0a94061a5a07354a1a671a471a371a2718261a05186217621 box27686_26_gram2595_run0_eq (box27686_26_gram2595_run32_eq)

def box27686_26_gram2595 : Tree 12 := .close 48 0x862182a0213086b996b832a798b661a58193807387a281a2a382a671967182618621762198a082a0a94086b996b898b661a58073904387a2a6719671826140518621762198a082a0a94061a5a07354a1a671a471a371a2718261a05186217621
private theorem box27686_26_gram2595_checked : box27686_26_gram2595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2594_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2595_run (by decide +kernel)

private def box27686_26_gram2596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2594_right.bind (run row27686Orientation.signs 5 0x312032a721a7a371a271))).map Grid.toRows)
private def box27686_26_gram2596_run0 : Option (Grid 12) := box27686_26_gram2596_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2596_run0_eq : (box27686_26_gram2594_right.bind (run row27686Orientation.signs 5 0x312032a721a7a371a271)) = box27686_26_gram2596_run0 := by decide +kernel

private theorem box27686_26_gram2596_run : box27686_26_gram2594_right.bind (run row27686Orientation.signs 5 0x312032a721a7a371a271) = box27686_26_gram2596_run0 :=
  box27686_26_gram2596_run0_eq

def box27686_26_gram2596 : Tree 12 := .close 5 0x312032a721a7a371a271
private theorem box27686_26_gram2596_checked : box27686_26_gram2596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2594_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2596_run (by decide +kernel)

def box27686_26_gram2594 : Tree 12 := .split 36 0x61a5a671762161a5a671762182a061a5a073a6212130321061a5a62161a5a621213032106152a2715271523121303210405197315031213032a7827380739143a371537143717031 1 10 (129547090978453) box27686_26_gram2595 box27686_26_gram2596
private theorem box27686_26_gram2594_checked : box27686_26_gram2594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2593_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2594_run box27686_26_gram2594_left_eq box27686_26_gram2594_right_eq box27686_26_gram2595_checked box27686_26_gram2596_checked

private def box27686_26_gram2597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2593_right.bind (run row27686Orientation.signs 3 0x753171a57531))).map Grid.toRows)
private def box27686_26_gram2597_run0 : Option (Grid 12) := box27686_26_gram2597_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2597_run0_eq : (box27686_26_gram2593_right.bind (run row27686Orientation.signs 3 0x753171a57531)) = box27686_26_gram2597_run0 := by decide +kernel

private theorem box27686_26_gram2597_run : box27686_26_gram2593_right.bind (run row27686Orientation.signs 3 0x753171a57531) = box27686_26_gram2597_run0 :=
  box27686_26_gram2597_run0_eq

def box27686_26_gram2597 : Tree 12 := .close 3 0x753171a57531
private theorem box27686_26_gram2597_checked : box27686_26_gram2597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2593_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2597_run (by decide +kernel)

def box27686_26_gram2593 : Tree 12 := .split 3 0x5471504375a1 3 7 (126232936708885) box27686_26_gram2594 box27686_26_gram2597
private theorem box27686_26_gram2593_checked : box27686_26_gram2593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2592_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2593_run box27686_26_gram2593_left_eq box27686_26_gram2593_right_eq box27686_26_gram2594_checked box27686_26_gram2597_checked

private def box27686_26_gram2598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2592_right.bind (run row27686Orientation.signs 13 0x10a3a372a2712130321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_26_gram2598_run0 : Option (Grid 12) := box27686_26_gram2598_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2598_run0_eq : (box27686_26_gram2592_right.bind (run row27686Orientation.signs 13 0x10a3a372a2712130321021a7a2712130321032a721a7a371a271)) = box27686_26_gram2598_run0 := by decide +kernel

private theorem box27686_26_gram2598_run : box27686_26_gram2592_right.bind (run row27686Orientation.signs 13 0x10a3a372a2712130321021a7a2712130321032a721a7a371a271) = box27686_26_gram2598_run0 :=
  box27686_26_gram2598_run0_eq

def box27686_26_gram2598 : Tree 12 := .close 13 0x10a3a372a2712130321021a7a2712130321032a721a7a371a271
private theorem box27686_26_gram2598_checked : box27686_26_gram2598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2592_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2598_run (by decide +kernel)

def box27686_26_gram2592 : Tree 12 := .split 0 0x0 1 7 (-40212193666883) box27686_26_gram2593 box27686_26_gram2598
private theorem box27686_26_gram2592_checked : box27686_26_gram2592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2591_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2592_run box27686_26_gram2592_left_eq box27686_26_gram2592_right_eq box27686_26_gram2593_checked box27686_26_gram2598_checked

private def box27686_26_gram2599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2591_right.bind (run row27686Orientation.signs 18 0x321032a721a7a273a372a321321021a7a2712130321032a7a3515341213032a754a1a351))).map Grid.toRows)
private def box27686_26_gram2599_run0 : Option (Grid 12) := box27686_26_gram2599_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2599_run0_eq : (box27686_26_gram2591_right.bind (run row27686Orientation.signs 18 0x321032a721a7a273a372a321321021a7a2712130321032a7a3515341213032a754a1a351)) = box27686_26_gram2599_run0 := by decide +kernel

private theorem box27686_26_gram2599_run : box27686_26_gram2591_right.bind (run row27686Orientation.signs 18 0x321032a721a7a273a372a321321021a7a2712130321032a7a3515341213032a754a1a351) = box27686_26_gram2599_run0 :=
  box27686_26_gram2599_run0_eq

def box27686_26_gram2599 : Tree 12 := .close 18 0x321032a721a7a273a372a321321021a7a2712130321032a7a3515341213032a754a1a351
private theorem box27686_26_gram2599_checked : box27686_26_gram2599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2591_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2599_run (by decide +kernel)

def box27686_26_gram2591 : Tree 12 := .split 6 0x21303210213032a7a273a371 1 10 (140865401964689) box27686_26_gram2592 box27686_26_gram2599
private theorem box27686_26_gram2591_checked : box27686_26_gram2591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2590_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2591_run box27686_26_gram2591_left_eq box27686_26_gram2591_right_eq box27686_26_gram2592_checked box27686_26_gram2599_checked

private def box27686_26_gram2600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2590_right.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531))).map Grid.toRows)
private def box27686_26_gram2600_run0 : Option (Grid 12) := box27686_26_gram2600_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2600_run0_eq : (box27686_26_gram2590_right.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531)) = box27686_26_gram2600_run0 := by decide +kernel

private theorem box27686_26_gram2600_run : box27686_26_gram2590_right.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531) = box27686_26_gram2600_run0 :=
  box27686_26_gram2600_run0_eq

def box27686_26_gram2600 : Tree 12 := .close 5 0xa17575a1753171a57531
private theorem box27686_26_gram2600_checked : box27686_26_gram2600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2590_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2600_run (by decide +kernel)

def box27686_26_gram2590 : Tree 12 := .split 1 0x4371 3 7 (138024698305059) box27686_26_gram2591 box27686_26_gram2600
private theorem box27686_26_gram2590_checked : box27686_26_gram2590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2588_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2590_run box27686_26_gram2590_left_eq box27686_26_gram2590_right_eq box27686_26_gram2591_checked box27686_26_gram2600_checked

def box27686_26_gram2588 : Tree 12 := .split 0 0x0 1 7 (-52742095231438) box27686_26_gram2589 box27686_26_gram2590
private theorem box27686_26_gram2588_checked : box27686_26_gram2588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2587_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2588_run box27686_26_gram2588_left_eq box27686_26_gram2588_right_eq box27686_26_gram2589_checked box27686_26_gram2590_checked

private def box27686_26_gram2601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2587_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351))).map Grid.toRows)
private def box27686_26_gram2601_run0 : Option (Grid 12) := box27686_26_gram2601_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2601_run0_eq : (box27686_26_gram2587_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351)) = box27686_26_gram2601_run0 := by decide +kernel

private theorem box27686_26_gram2601_run : box27686_26_gram2587_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351) = box27686_26_gram2601_run0 :=
  box27686_26_gram2601_run0_eq

def box27686_26_gram2601 : Tree 12 := .close 11 0xa372a25152312130321032a7a273213032a7a273a351
private theorem box27686_26_gram2601_checked : box27686_26_gram2601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2587_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2601_run (by decide +kernel)

def box27686_26_gram2587 : Tree 12 := .split 0 0x0 1 10 (163502023937161) box27686_26_gram2588 box27686_26_gram2601
private theorem box27686_26_gram2587_checked : box27686_26_gram2587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2586_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2587_run box27686_26_gram2587_left_eq box27686_26_gram2587_right_eq box27686_26_gram2588_checked box27686_26_gram2601_checked

private def box27686_26_gram2602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2586_right.bind (run row27686Orientation.signs 1 0x9731))).map Grid.toRows)
private def box27686_26_gram2602_run0 : Option (Grid 12) := box27686_26_gram2602_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2602_run0_eq : (box27686_26_gram2586_right.bind (run row27686Orientation.signs 1 0x9731)) = box27686_26_gram2602_run0 := by decide +kernel

private theorem box27686_26_gram2602_run : box27686_26_gram2586_right.bind (run row27686Orientation.signs 1 0x9731) = box27686_26_gram2602_run0 :=
  box27686_26_gram2602_run0_eq

def box27686_26_gram2602 : Tree 12 := .close 1 0x9731
private theorem box27686_26_gram2602_checked : box27686_26_gram2602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2586_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2602_run (by decide +kernel)

def box27686_26_gram2586 : Tree 12 := .split 0 0x0 3 7 (161608221497408) box27686_26_gram2587 box27686_26_gram2602
private theorem box27686_26_gram2586_checked : box27686_26_gram2586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2584_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2586_run box27686_26_gram2586_left_eq box27686_26_gram2586_right_eq box27686_26_gram2587_checked box27686_26_gram2602_checked

def box27686_26_gram2584 : Tree 12 := .split 0 0x0 1 7 (-77801898360547) box27686_26_gram2585 box27686_26_gram2586
theorem box27686_26_gram2584_checked : box27686_26_gram2584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2524_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2584_run box27686_26_gram2584_left_eq box27686_26_gram2584_right_eq box27686_26_gram2585_checked box27686_26_gram2586_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
