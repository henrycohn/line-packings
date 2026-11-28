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
private def box27686_26_gram2486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2436_right.bind (run row27686Orientation.signs 2 0xa273a351))).map Grid.toRows)
private def box27686_26_gram2486_run0 : Option (Grid 12) := box27686_26_gram2486_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2486_run0_eq : (box27686_26_gram2436_right.bind (run row27686Orientation.signs 2 0xa273a351)) = box27686_26_gram2486_run0 := by decide +kernel

private theorem box27686_26_gram2486_run : box27686_26_gram2436_right.bind (run row27686Orientation.signs 2 0xa273a351) = box27686_26_gram2486_run0 :=
  box27686_26_gram2486_run0_eq

private def box27686_26_gram2486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2486_run0 0 0 1 7 (-50210378375383) false).map Grid.toRows)
private def box27686_26_gram2486_left : Option (Grid 12) := box27686_26_gram2486_leftRows.map Grid.ofRows
private theorem box27686_26_gram2486_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2486_run0 0 0 1 7 (-50210378375383) false = box27686_26_gram2486_left := by decide +kernel

private def box27686_26_gram2486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2486_run0 0 0 1 7 (-50210378375383) true).map Grid.toRows)
private def box27686_26_gram2486_right : Option (Grid 12) := box27686_26_gram2486_rightRows.map Grid.ofRows
private theorem box27686_26_gram2486_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2486_run0 0 0 1 7 (-50210378375383) true = box27686_26_gram2486_right := by decide +kernel

private def box27686_26_gram2487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2486_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_26_gram2487_run0 : Option (Grid 12) := box27686_26_gram2487_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2487_run0_eq : (box27686_26_gram2486_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_26_gram2487_run0 := by decide +kernel

private theorem box27686_26_gram2487_run : box27686_26_gram2486_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_26_gram2487_run0 :=
  box27686_26_gram2487_run0_eq

private def box27686_26_gram2487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2487_run0 0 0 3 7 (102649413516536) false).map Grid.toRows)
private def box27686_26_gram2487_left : Option (Grid 12) := box27686_26_gram2487_leftRows.map Grid.ofRows
private theorem box27686_26_gram2487_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2487_run0 0 0 3 7 (102649413516536) false = box27686_26_gram2487_left := by decide +kernel

private def box27686_26_gram2487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2487_run0 0 0 3 7 (102649413516536) true).map Grid.toRows)
private def box27686_26_gram2487_right : Option (Grid 12) := box27686_26_gram2487_rightRows.map Grid.ofRows
private theorem box27686_26_gram2487_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2487_run0 0 0 3 7 (102649413516536) true = box27686_26_gram2487_right := by decide +kernel

private theorem box27686_26_gram2488_run : box27686_26_gram2487_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2487_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2487_left

private def box27686_26_gram2488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2487_left 0 0 1 10 (152183712950925) false).map Grid.toRows)
private def box27686_26_gram2488_left : Option (Grid 12) := box27686_26_gram2488_leftRows.map Grid.ofRows
private theorem box27686_26_gram2488_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2487_left 0 0 1 10 (152183712950925) false = box27686_26_gram2488_left := by decide +kernel

private def box27686_26_gram2488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2487_left 0 0 1 10 (152183712950925) true).map Grid.toRows)
private def box27686_26_gram2488_right : Option (Grid 12) := box27686_26_gram2488_rightRows.map Grid.ofRows
private theorem box27686_26_gram2488_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2487_left 0 0 1 10 (152183712950925) true = box27686_26_gram2488_right := by decide +kernel

private def box27686_26_gram2489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2488_left.bind (run row27686Orientation.signs 3 0x5073705175a1))).map Grid.toRows)
private def box27686_26_gram2489_run0 : Option (Grid 12) := box27686_26_gram2489_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2489_run0_eq : (box27686_26_gram2488_left.bind (run row27686Orientation.signs 3 0x5073705175a1)) = box27686_26_gram2489_run0 := by decide +kernel

private theorem box27686_26_gram2489_run : box27686_26_gram2488_left.bind (run row27686Orientation.signs 3 0x5073705175a1) = box27686_26_gram2489_run0 :=
  box27686_26_gram2489_run0_eq

private def box27686_26_gram2489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2489_run0 0 0 1 7 (-61474421511911) false).map Grid.toRows)
private def box27686_26_gram2489_left : Option (Grid 12) := box27686_26_gram2489_leftRows.map Grid.ofRows
private theorem box27686_26_gram2489_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2489_run0 0 0 1 7 (-61474421511911) false = box27686_26_gram2489_left := by decide +kernel

private def box27686_26_gram2489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2489_run0 0 0 1 7 (-61474421511911) true).map Grid.toRows)
private def box27686_26_gram2489_right : Option (Grid 12) := box27686_26_gram2489_rightRows.map Grid.ofRows
private theorem box27686_26_gram2489_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2489_run0 0 0 1 7 (-61474421511911) true = box27686_26_gram2489_right := by decide +kernel

private def box27686_26_gram2490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2489_left.bind (run row27686Orientation.signs 32 0x21a7a283a372826132a086b996b898b661a58193a6719671a2718621762182a0213086b998b661a596758193a6719571a2718621762198a082a032a0a940213086b996756175a2714031762198a032a0a940213032a761a581939753a6537653954391436352a271a451a3514351a0515431503198a03270a94052302130632043a732a7a3756075527354715371a351a051705195415431503140313270807375a1a471537143713271705175317031))).map Grid.toRows)
private def box27686_26_gram2490_run0 : Option (Grid 12) := box27686_26_gram2490_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2490_run0_eq : (box27686_26_gram2489_left.bind (run row27686Orientation.signs 32 0x21a7a283a372826132a086b996b898b661a58193a6719671a2718621762182a0213086b998b661a596758193a6719571a2718621762198a082a032a0a940213086b996756175a2714031762198a032a0a940213032a761a581939753a6537653954391436352a271a451a3514351a0515431503198a03270a94052302130632043a732a7a3756075527354715371a351a051705195415431503140313270807375a1a471537143713271705175317031)) = box27686_26_gram2490_run0 := by decide +kernel

private def box27686_26_gram2490_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2490_run0.bind (run row27686Orientation.signs 32 0x21a7a283a372826132a086b996b898b661a58193a6719671a2718621762182a0213086b998b661a596758193a6719571a2718621762198a082a032a0a940213086b996756175a2714031762198a032a0a940213032a761a581939753a6537653954391436352a271a451a3514351a051))).map Grid.toRows)
private def box27686_26_gram2490_run32 : Option (Grid 12) := box27686_26_gram2490_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2490_run32_eq : (box27686_26_gram2490_run0.bind (run row27686Orientation.signs 32 0x21a7a283a372826132a086b996b898b661a58193a6719671a2718621762182a0213086b998b661a596758193a6719571a2718621762198a082a032a0a940213086b996756175a2714031762198a032a0a940213032a761a581939753a6537653954391436352a271a451a3514351a051)) = box27686_26_gram2490_run32 := by decide +kernel

private def box27686_26_gram2490_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2490_run32.bind (run row27686Orientation.signs 24 0x21a7a283a372826132a086b996b898b661a58193a6719671a2718621762182a0213086b998b661a596758193a6719571))).map Grid.toRows)
private def box27686_26_gram2490_run64 : Option (Grid 12) := box27686_26_gram2490_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2490_run64_eq : (box27686_26_gram2490_run32.bind (run row27686Orientation.signs 24 0x21a7a283a372826132a086b996b898b661a58193a6719671a2718621762182a0213086b998b661a596758193a6719571)) = box27686_26_gram2490_run64 := by decide +kernel

private theorem box27686_26_gram2490_run : box27686_26_gram2489_left.bind (run row27686Orientation.signs 88 0x21a7a283a372826132a086b996b898b661a58193a6719671a2718621762182a0213086b998b661a596758193a6719571a2718621762198a082a032a0a940213086b996756175a2714031762198a032a0a940213032a761a581939753a6537653954391436352a271a451a3514351a0515431503198a03270a94052302130632043a732a7a3756075527354715371a351a051705195415431503140313270807375a1a471537143713271705175317031) = box27686_26_gram2490_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0x21a7a283a372826132a086b996b898b661a58193a6719671a2718621762182a0213086b998b661a596758193a6719571a2718621762198a082a032a0a940213086b996756175a2714031762198a032a0a940213032a761a581939753a6537653954391436352a271a451a3514351a0515431503198a03270a94052302130632043a732a7a3756075527354715371a351a051705195415431503140313270807375a1a471537143713271705175317031 box27686_26_gram2490_run0_eq (run_from_eq row27686Orientation.signs 32 24 0x21a7a283a372826132a086b996b898b661a58193a6719671a2718621762182a0213086b998b661a596758193a6719571a2718621762198a082a032a0a940213086b996756175a2714031762198a032a0a940213032a761a581939753a6537653954391436352a271a451a3514351a051 box27686_26_gram2490_run32_eq (box27686_26_gram2490_run64_eq))

def box27686_26_gram2490 : Tree 12 := .close 88 0x21a7a283a372826132a086b996b898b661a58193a6719671a2718621762182a0213086b998b661a596758193a6719571a2718621762198a082a032a0a940213086b996756175a2714031762198a032a0a940213032a761a581939753a6537653954391436352a271a451a3514351a0515431503198a03270a94052302130632043a732a7a3756075527354715371a351a051705195415431503140313270807375a1a471537143713271705175317031
private theorem box27686_26_gram2490_checked : box27686_26_gram2490.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2489_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2490_run (by decide +kernel)

private def box27686_26_gram2491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2489_right.bind (run row27686Orientation.signs 31 0x21a761a5a671a2717621213061a5a6213270213061a570a2a621327061a5a271a051503121306320537170514031327032a775a1a471a371437170517031))).map Grid.toRows)
private def box27686_26_gram2491_run0 : Option (Grid 12) := box27686_26_gram2491_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2491_run0_eq : (box27686_26_gram2489_right.bind (run row27686Orientation.signs 31 0x21a761a5a671a2717621213061a5a6213270213061a570a2a621327061a5a271a051503121306320537170514031327032a775a1a471a371437170517031)) = box27686_26_gram2491_run0 := by decide +kernel

private theorem box27686_26_gram2491_run : box27686_26_gram2489_right.bind (run row27686Orientation.signs 31 0x21a761a5a671a2717621213061a5a6213270213061a570a2a621327061a5a271a051503121306320537170514031327032a775a1a471a371437170517031) = box27686_26_gram2491_run0 :=
  box27686_26_gram2491_run0_eq

private def box27686_26_gram2491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2491_run0 0 0 3 7 (96753532718449) false).map Grid.toRows)
private def box27686_26_gram2491_left : Option (Grid 12) := box27686_26_gram2491_leftRows.map Grid.ofRows
private theorem box27686_26_gram2491_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2491_run0 0 0 3 7 (96753532718449) false = box27686_26_gram2491_left := by decide +kernel

private def box27686_26_gram2491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2491_run0 0 0 3 7 (96753532718449) true).map Grid.toRows)
private def box27686_26_gram2491_right : Option (Grid 12) := box27686_26_gram2491_rightRows.map Grid.ofRows
private theorem box27686_26_gram2491_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2491_run0 0 0 3 7 (96753532718449) true = box27686_26_gram2491_right := by decide +kernel

private def box27686_26_gram2492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2491_left.bind (run row27686Orientation.signs 32 0x21b661a5b193b28382739143a6212130321043a721a7b3a687a3a273a372a6716371a2713271a621762163212130321032a721a761a5a273a372a671a371437176213270))).map Grid.toRows)
private def box27686_26_gram2492_run0 : Option (Grid 12) := box27686_26_gram2492_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2492_run0_eq : (box27686_26_gram2491_left.bind (run row27686Orientation.signs 32 0x21b661a5b193b28382739143a6212130321043a721a7b3a687a3a273a372a6716371a2713271a621762163212130321032a721a761a5a273a372a671a371437176213270)) = box27686_26_gram2492_run0 := by decide +kernel

private def box27686_26_gram2492_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2492_run0.bind (run row27686Orientation.signs 2 0x21b661a5))).map Grid.toRows)
private def box27686_26_gram2492_run32 : Option (Grid 12) := box27686_26_gram2492_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2492_run32_eq : (box27686_26_gram2492_run0.bind (run row27686Orientation.signs 2 0x21b661a5)) = box27686_26_gram2492_run32 := by decide +kernel

private theorem box27686_26_gram2492_run : box27686_26_gram2491_left.bind (run row27686Orientation.signs 34 0x21b661a5b193b28382739143a6212130321043a721a7b3a687a3a273a372a6716371a2713271a621762163212130321032a721a761a5a273a372a671a371437176213270) = box27686_26_gram2492_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x21b661a5b193b28382739143a6212130321043a721a7b3a687a3a273a372a6716371a2713271a621762163212130321032a721a761a5a273a372a671a371437176213270 box27686_26_gram2492_run0_eq (box27686_26_gram2492_run32_eq)

def box27686_26_gram2492 : Tree 12 := .close 34 0x21b661a5b193b28382739143a6212130321043a721a7b3a687a3a273a372a6716371a2713271a621762163212130321032a721a761a5a273a372a671a371437176213270
private theorem box27686_26_gram2492_checked : box27686_26_gram2492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2491_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2492_run (by decide +kernel)

private def box27686_26_gram2493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2491_right.bind (run row27686Orientation.signs 32 0x86b996b898b686a38673a372a6716371a27132719631a6217621632198402130321084a732a721a761a5637587a380a3a273a0739143a372a671a3714371a27170317621))).map Grid.toRows)
private def box27686_26_gram2493_run0 : Option (Grid 12) := box27686_26_gram2493_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2493_run0_eq : (box27686_26_gram2491_right.bind (run row27686Orientation.signs 32 0x86b996b898b686a38673a372a6716371a27132719631a6217621632198402130321084a732a721a761a5637587a380a3a273a0739143a372a671a3714371a27170317621)) = box27686_26_gram2493_run0 := by decide +kernel

private def box27686_26_gram2493_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2493_run0.bind (run row27686Orientation.signs 2 0x86b996b8))).map Grid.toRows)
private def box27686_26_gram2493_run32 : Option (Grid 12) := box27686_26_gram2493_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2493_run32_eq : (box27686_26_gram2493_run0.bind (run row27686Orientation.signs 2 0x86b996b8)) = box27686_26_gram2493_run32 := by decide +kernel

private theorem box27686_26_gram2493_run : box27686_26_gram2491_right.bind (run row27686Orientation.signs 34 0x86b996b898b686a38673a372a6716371a27132719631a6217621632198402130321084a732a721a761a5637587a380a3a273a0739143a372a671a3714371a27170317621) = box27686_26_gram2493_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x86b996b898b686a38673a372a6716371a27132719631a6217621632198402130321084a732a721a761a5637587a380a3a273a0739143a372a671a3714371a27170317621 box27686_26_gram2493_run0_eq (box27686_26_gram2493_run32_eq)

def box27686_26_gram2493 : Tree 12 := .close 34 0x86b996b898b686a38673a372a6716371a27132719631a6217621632198402130321084a732a721a761a5637587a380a3a273a0739143a372a671a3714371a27170317621
private theorem box27686_26_gram2493_checked : box27686_26_gram2493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2491_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2493_run (by decide +kernel)

def box27686_26_gram2491 : Tree 12 := .split 31 0x21a761a5a671a2717621213061a5a6213270213061a570a2a621327061a5a271a051503121306320537170514031327032a775a1a471a371437170517031 3 7 (96753532718449) box27686_26_gram2492 box27686_26_gram2493
private theorem box27686_26_gram2491_checked : box27686_26_gram2491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2489_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2491_run box27686_26_gram2491_left_eq box27686_26_gram2491_right_eq box27686_26_gram2492_checked box27686_26_gram2493_checked

def box27686_26_gram2489 : Tree 12 := .split 3 0x5073705175a1 1 7 (-61474421511911) box27686_26_gram2490 box27686_26_gram2491
private theorem box27686_26_gram2489_checked : box27686_26_gram2489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2488_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2489_run box27686_26_gram2489_left_eq box27686_26_gram2489_right_eq box27686_26_gram2490_checked box27686_26_gram2491_checked

private def box27686_26_gram2494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2488_right.bind (run row27686Orientation.signs 15 0x32a0a273321032a7a351a05150312130321050735371213032a775a1a351))).map Grid.toRows)
private def box27686_26_gram2494_run0 : Option (Grid 12) := box27686_26_gram2494_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2494_run0_eq : (box27686_26_gram2488_right.bind (run row27686Orientation.signs 15 0x32a0a273321032a7a351a05150312130321050735371213032a775a1a351)) = box27686_26_gram2494_run0 := by decide +kernel

private theorem box27686_26_gram2494_run : box27686_26_gram2488_right.bind (run row27686Orientation.signs 15 0x32a0a273321032a7a351a05150312130321050735371213032a775a1a351) = box27686_26_gram2494_run0 :=
  box27686_26_gram2494_run0_eq

private def box27686_26_gram2494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2494_run0 0 0 1 7 (-61474421511911) false).map Grid.toRows)
private def box27686_26_gram2494_left : Option (Grid 12) := box27686_26_gram2494_leftRows.map Grid.ofRows
private theorem box27686_26_gram2494_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2494_run0 0 0 1 7 (-61474421511911) false = box27686_26_gram2494_left := by decide +kernel

private def box27686_26_gram2494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2494_run0 0 0 1 7 (-61474421511911) true).map Grid.toRows)
private def box27686_26_gram2494_right : Option (Grid 12) := box27686_26_gram2494_rightRows.map Grid.ofRows
private theorem box27686_26_gram2494_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2494_run0 0 0 1 7 (-61474421511911) true = box27686_26_gram2494_right := by decide +kernel

private def box27686_26_gram2495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2494_left.bind (run row27686Orientation.signs 4 0xa751753171a57531))).map Grid.toRows)
private def box27686_26_gram2495_run0 : Option (Grid 12) := box27686_26_gram2495_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2495_run0_eq : (box27686_26_gram2494_left.bind (run row27686Orientation.signs 4 0xa751753171a57531)) = box27686_26_gram2495_run0 := by decide +kernel

private theorem box27686_26_gram2495_run : box27686_26_gram2494_left.bind (run row27686Orientation.signs 4 0xa751753171a57531) = box27686_26_gram2495_run0 :=
  box27686_26_gram2495_run0_eq

def box27686_26_gram2495 : Tree 12 := .close 4 0xa751753171a57531
private theorem box27686_26_gram2495_checked : box27686_26_gram2495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2494_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2495_run (by decide +kernel)

private def box27686_26_gram2496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2494_right.bind (run row27686Orientation.signs 8 0x321032a721a7a273a372a37132712130))).map Grid.toRows)
private def box27686_26_gram2496_run0 : Option (Grid 12) := box27686_26_gram2496_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2496_run0_eq : (box27686_26_gram2494_right.bind (run row27686Orientation.signs 8 0x321032a721a7a273a372a37132712130)) = box27686_26_gram2496_run0 := by decide +kernel

private theorem box27686_26_gram2496_run : box27686_26_gram2494_right.bind (run row27686Orientation.signs 8 0x321032a721a7a273a372a37132712130) = box27686_26_gram2496_run0 :=
  box27686_26_gram2496_run0_eq

def box27686_26_gram2496 : Tree 12 := .close 8 0x321032a721a7a273a372a37132712130
private theorem box27686_26_gram2496_checked : box27686_26_gram2496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2494_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2496_run (by decide +kernel)

def box27686_26_gram2494 : Tree 12 := .split 15 0x32a0a273321032a7a351a05150312130321050735371213032a775a1a351 1 7 (-61474421511911) box27686_26_gram2495 box27686_26_gram2496
private theorem box27686_26_gram2494_checked : box27686_26_gram2494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2488_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2494_run box27686_26_gram2494_left_eq box27686_26_gram2494_right_eq box27686_26_gram2495_checked box27686_26_gram2496_checked

def box27686_26_gram2488 : Tree 12 := .split 0 0x0 1 10 (152183712950925) box27686_26_gram2489 box27686_26_gram2494
private theorem box27686_26_gram2488_checked : box27686_26_gram2488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2487_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2488_run box27686_26_gram2488_left_eq box27686_26_gram2488_right_eq box27686_26_gram2489_checked box27686_26_gram2494_checked

private def box27686_26_gram2497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2487_right.bind (run row27686Orientation.signs 12 0x602132102130321032a7a3515031213032a75073a3715371))).map Grid.toRows)
private def box27686_26_gram2497_run0 : Option (Grid 12) := box27686_26_gram2497_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2497_run0_eq : (box27686_26_gram2487_right.bind (run row27686Orientation.signs 12 0x602132102130321032a7a3515031213032a75073a3715371)) = box27686_26_gram2497_run0 := by decide +kernel

private theorem box27686_26_gram2497_run : box27686_26_gram2487_right.bind (run row27686Orientation.signs 12 0x602132102130321032a7a3515031213032a75073a3715371) = box27686_26_gram2497_run0 :=
  box27686_26_gram2497_run0_eq

private def box27686_26_gram2497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2497_run0 0 0 1 10 (152183712950925) false).map Grid.toRows)
private def box27686_26_gram2497_left : Option (Grid 12) := box27686_26_gram2497_leftRows.map Grid.ofRows
private theorem box27686_26_gram2497_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2497_run0 0 0 1 10 (152183712950925) false = box27686_26_gram2497_left := by decide +kernel

private def box27686_26_gram2497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2497_run0 0 0 1 10 (152183712950925) true).map Grid.toRows)
private def box27686_26_gram2497_right : Option (Grid 12) := box27686_26_gram2497_rightRows.map Grid.ofRows
private theorem box27686_26_gram2497_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2497_run0 0 0 1 10 (152183712950925) true = box27686_26_gram2497_right := by decide +kernel

private def box27686_26_gram2498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2497_left.bind (run row27686Orientation.signs 32 0xa283a273a382a372a271826186b996b898b6819386b996b898b6862198a082a032a0a940213086b996b898b661a5a07380739143a3727032a671a271963186217621632198a082a032a0a940213086b998b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a082a032a0a940213043a761a5637587a3a07380739143a3727032a671a271a45154314031762132a0213043a761a587a3a372a671a271762132a0213061a5a671a271762132a0213082a761a5a271a62132a02130321032a7617587a3a271a351a0517621213032107653635261525371435152312130527375a154a1a4716320))).map Grid.toRows)
private def box27686_26_gram2498_run0 : Option (Grid 12) := box27686_26_gram2498_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2498_run0_eq : (box27686_26_gram2497_left.bind (run row27686Orientation.signs 32 0xa283a273a382a372a271826186b996b898b6819386b996b898b6862198a082a032a0a940213086b996b898b661a5a07380739143a3727032a671a271963186217621632198a082a032a0a940213086b998b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a082a032a0a940213043a761a5637587a3a07380739143a3727032a671a271a45154314031762132a0213043a761a587a3a372a671a271762132a0213061a5a671a271762132a0213082a761a5a271a62132a02130321032a7617587a3a271a351a0517621213032107653635261525371435152312130527375a154a1a4716320)) = box27686_26_gram2498_run0 := by decide +kernel

private def box27686_26_gram2498_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2498_run0.bind (run row27686Orientation.signs 32 0xa283a273a382a372a271826186b996b898b6819386b996b898b6862198a082a032a0a940213086b996b898b661a5a07380739143a3727032a671a271963186217621632198a082a032a0a940213086b998b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a082a032a0a940213043a761a5637587a3a07380739143a3727032a671a271a45154314031762132a0213043a761a587a3a372a671a271762132a0213061a5a671))).map Grid.toRows)
private def box27686_26_gram2498_run32 : Option (Grid 12) := box27686_26_gram2498_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2498_run32_eq : (box27686_26_gram2498_run0.bind (run row27686Orientation.signs 32 0xa283a273a382a372a271826186b996b898b6819386b996b898b6862198a082a032a0a940213086b996b898b661a5a07380739143a3727032a671a271963186217621632198a082a032a0a940213086b998b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a082a032a0a940213043a761a5637587a3a07380739143a3727032a671a271a45154314031762132a0213043a761a587a3a372a671a271762132a0213061a5a671)) = box27686_26_gram2498_run32 := by decide +kernel

private def box27686_26_gram2498_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2498_run32.bind (run row27686Orientation.signs 32 0xa283a273a382a372a271826186b996b898b6819386b996b898b6862198a082a032a0a940213086b996b898b661a5a07380739143a3727032a671a271963186217621632198a082a032a0a940213086b998b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a0))).map Grid.toRows)
private def box27686_26_gram2498_run64 : Option (Grid 12) := box27686_26_gram2498_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2498_run64_eq : (box27686_26_gram2498_run32.bind (run row27686Orientation.signs 32 0xa283a273a382a372a271826186b996b898b6819386b996b898b6862198a082a032a0a940213086b996b898b661a5a07380739143a3727032a671a271963186217621632198a082a032a0a940213086b998b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a0)) = box27686_26_gram2498_run64 := by decide +kernel

private def box27686_26_gram2498_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2498_run64.bind (run row27686Orientation.signs 26 0xa283a273a382a372a271826186b996b898b6819386b996b898b6862198a082a032a0a940213086b996b898b661a5a07380739143))).map Grid.toRows)
private def box27686_26_gram2498_run96 : Option (Grid 12) := box27686_26_gram2498_run96Rows.map Grid.ofRows
private theorem box27686_26_gram2498_run96_eq : (box27686_26_gram2498_run64.bind (run row27686Orientation.signs 26 0xa283a273a382a372a271826186b996b898b6819386b996b898b6862198a082a032a0a940213086b996b898b661a5a07380739143)) = box27686_26_gram2498_run96 := by decide +kernel

private theorem box27686_26_gram2498_run : box27686_26_gram2497_left.bind (run row27686Orientation.signs 122 0xa283a273a382a372a271826186b996b898b6819386b996b898b6862198a082a032a0a940213086b996b898b661a5a07380739143a3727032a671a271963186217621632198a082a032a0a940213086b998b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a082a032a0a940213043a761a5637587a3a07380739143a3727032a671a271a45154314031762132a0213043a761a587a3a372a671a271762132a0213061a5a671a271762132a0213082a761a5a271a62132a02130321032a7617587a3a271a351a0517621213032107653635261525371435152312130527375a154a1a4716320) = box27686_26_gram2498_run96 :=
  run_from_eq row27686Orientation.signs 32 90 0xa283a273a382a372a271826186b996b898b6819386b996b898b6862198a082a032a0a940213086b996b898b661a5a07380739143a3727032a671a271963186217621632198a082a032a0a940213086b998b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a082a032a0a940213043a761a5637587a3a07380739143a3727032a671a271a45154314031762132a0213043a761a587a3a372a671a271762132a0213061a5a671a271762132a0213082a761a5a271a62132a02130321032a7617587a3a271a351a0517621213032107653635261525371435152312130527375a154a1a4716320 box27686_26_gram2498_run0_eq (run_from_eq row27686Orientation.signs 32 58 0xa283a273a382a372a271826186b996b898b6819386b996b898b6862198a082a032a0a940213086b996b898b661a5a07380739143a3727032a671a271963186217621632198a082a032a0a940213086b998b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a082a032a0a940213043a761a5637587a3a07380739143a3727032a671a271a45154314031762132a0213043a761a587a3a372a671a271762132a0213061a5a671 box27686_26_gram2498_run32_eq (run_from_eq row27686Orientation.signs 32 26 0xa283a273a382a372a271826186b996b898b6819386b996b898b6862198a082a032a0a940213086b996b898b661a5a07380739143a3727032a671a271963186217621632198a082a032a0a940213086b998b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a0 box27686_26_gram2498_run64_eq (box27686_26_gram2498_run96_eq)))

def box27686_26_gram2498 : Tree 12 := .close 122 0xa283a273a382a372a271826186b996b898b6819386b996b898b6862198a082a032a0a940213086b996b898b661a5a07380739143a3727032a671a271963186217621632198a082a032a0a940213086b998b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a082a032a0a940213043a761a5637587a3a07380739143a3727032a671a271a45154314031762132a0213043a761a587a3a372a671a271762132a0213061a5a671a271762132a0213082a761a5a271a62132a02130321032a7617587a3a271a351a0517621213032107653635261525371435152312130527375a154a1a4716320
private theorem box27686_26_gram2498_checked : box27686_26_gram2498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2497_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2498_run (by decide +kernel)

private def box27686_26_gram2499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2497_right.bind (run row27686Orientation.signs 16 0xa031a32032a7a273a372a271a351532132a0213032a7a273527375a1a351a051))).map Grid.toRows)
private def box27686_26_gram2499_run0 : Option (Grid 12) := box27686_26_gram2499_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2499_run0_eq : (box27686_26_gram2497_right.bind (run row27686Orientation.signs 16 0xa031a32032a7a273a372a271a351532132a0213032a7a273527375a1a351a051)) = box27686_26_gram2499_run0 := by decide +kernel

private theorem box27686_26_gram2499_run : box27686_26_gram2497_right.bind (run row27686Orientation.signs 16 0xa031a32032a7a273a372a271a351532132a0213032a7a273527375a1a351a051) = box27686_26_gram2499_run0 :=
  box27686_26_gram2499_run0_eq

def box27686_26_gram2499 : Tree 12 := .close 16 0xa031a32032a7a273a372a271a351532132a0213032a7a273527375a1a351a051
private theorem box27686_26_gram2499_checked : box27686_26_gram2499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2497_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2499_run (by decide +kernel)

def box27686_26_gram2497 : Tree 12 := .split 12 0x602132102130321032a7a3515031213032a75073a3715371 1 10 (152183712950925) box27686_26_gram2498 box27686_26_gram2499
private theorem box27686_26_gram2497_checked : box27686_26_gram2497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2487_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2497_run box27686_26_gram2497_left_eq box27686_26_gram2497_right_eq box27686_26_gram2498_checked box27686_26_gram2499_checked

def box27686_26_gram2487 : Tree 12 := .split 1 0x75a1 3 7 (102649413516536) box27686_26_gram2488 box27686_26_gram2497
private theorem box27686_26_gram2487_checked : box27686_26_gram2487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2486_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2487_run box27686_26_gram2487_left_eq box27686_26_gram2487_right_eq box27686_26_gram2488_checked box27686_26_gram2497_checked

private def box27686_26_gram2500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2486_right.bind (run row27686Orientation.signs 8 0x32102130321021303210213032a7a371))).map Grid.toRows)
private def box27686_26_gram2500_run0 : Option (Grid 12) := box27686_26_gram2500_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2500_run0_eq : (box27686_26_gram2486_right.bind (run row27686Orientation.signs 8 0x32102130321021303210213032a7a371)) = box27686_26_gram2500_run0 := by decide +kernel

private theorem box27686_26_gram2500_run : box27686_26_gram2486_right.bind (run row27686Orientation.signs 8 0x32102130321021303210213032a7a371) = box27686_26_gram2500_run0 :=
  box27686_26_gram2500_run0_eq

private def box27686_26_gram2500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2500_run0 0 0 3 7 (102649413516536) false).map Grid.toRows)
private def box27686_26_gram2500_left : Option (Grid 12) := box27686_26_gram2500_leftRows.map Grid.ofRows
private theorem box27686_26_gram2500_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2500_run0 0 0 3 7 (102649413516536) false = box27686_26_gram2500_left := by decide +kernel

private def box27686_26_gram2500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2500_run0 0 0 3 7 (102649413516536) true).map Grid.toRows)
private def box27686_26_gram2500_right : Option (Grid 12) := box27686_26_gram2500_rightRows.map Grid.ofRows
private theorem box27686_26_gram2500_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2500_run0 0 0 3 7 (102649413516536) true = box27686_26_gram2500_right := by decide +kernel

private def box27686_26_gram2501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2500_left.bind (run row27686Orientation.signs 16 0x10a3a372321021a7a273a37232712130321021a7a2733271213032a7a3713271))).map Grid.toRows)
private def box27686_26_gram2501_run0 : Option (Grid 12) := box27686_26_gram2501_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2501_run0_eq : (box27686_26_gram2500_left.bind (run row27686Orientation.signs 16 0x10a3a372321021a7a273a37232712130321021a7a2733271213032a7a3713271)) = box27686_26_gram2501_run0 := by decide +kernel

private theorem box27686_26_gram2501_run : box27686_26_gram2500_left.bind (run row27686Orientation.signs 16 0x10a3a372321021a7a273a37232712130321021a7a2733271213032a7a3713271) = box27686_26_gram2501_run0 :=
  box27686_26_gram2501_run0_eq

def box27686_26_gram2501 : Tree 12 := .close 16 0x10a3a372321021a7a273a37232712130321021a7a2733271213032a7a3713271
private theorem box27686_26_gram2501_checked : box27686_26_gram2501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2500_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2501_run (by decide +kernel)

private def box27686_26_gram2502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2500_right.bind (run row27686Orientation.signs 11 0x10a3a372321021a7a273a372a2713271213032a7a371))).map Grid.toRows)
private def box27686_26_gram2502_run0 : Option (Grid 12) := box27686_26_gram2502_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2502_run0_eq : (box27686_26_gram2500_right.bind (run row27686Orientation.signs 11 0x10a3a372321021a7a273a372a2713271213032a7a371)) = box27686_26_gram2502_run0 := by decide +kernel

private theorem box27686_26_gram2502_run : box27686_26_gram2500_right.bind (run row27686Orientation.signs 11 0x10a3a372321021a7a273a372a2713271213032a7a371) = box27686_26_gram2502_run0 :=
  box27686_26_gram2502_run0_eq

def box27686_26_gram2502 : Tree 12 := .close 11 0x10a3a372321021a7a273a372a2713271213032a7a371
private theorem box27686_26_gram2502_checked : box27686_26_gram2502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2500_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2502_run (by decide +kernel)

def box27686_26_gram2500 : Tree 12 := .split 8 0x32102130321021303210213032a7a371 3 7 (102649413516536) box27686_26_gram2501 box27686_26_gram2502
private theorem box27686_26_gram2500_checked : box27686_26_gram2500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2486_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2500_run box27686_26_gram2500_left_eq box27686_26_gram2500_right_eq box27686_26_gram2501_checked box27686_26_gram2502_checked

def box27686_26_gram2486 : Tree 12 := .split 2 0xa273a351 1 7 (-50210378375383) box27686_26_gram2487 box27686_26_gram2500
theorem box27686_26_gram2486_checked : box27686_26_gram2486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2436_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2486_run box27686_26_gram2486_left_eq box27686_26_gram2486_right_eq box27686_26_gram2487_checked box27686_26_gram2500_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
