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
private def box27686_27_gram2252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2240_right.bind (run row27686Orientation.signs 11 0x6372321043a721737653637275a154a1a471a3712130))).map Grid.toRows)
private def box27686_27_gram2252_run0 : Option (Grid 12) := box27686_27_gram2252_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2252_run0_eq : (box27686_27_gram2240_right.bind (run row27686Orientation.signs 11 0x6372321043a721737653637275a154a1a471a3712130)) = box27686_27_gram2252_run0 := by decide +kernel

private theorem box27686_27_gram2252_run : box27686_27_gram2240_right.bind (run row27686Orientation.signs 11 0x6372321043a721737653637275a154a1a471a3712130) = box27686_27_gram2252_run0 :=
  box27686_27_gram2252_run0_eq

private def box27686_27_gram2252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2252_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram2252_left : Option (Grid 12) := box27686_27_gram2252_leftRows.map Grid.ofRows
private theorem box27686_27_gram2252_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2252_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram2252_left := by decide +kernel

private def box27686_27_gram2252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2252_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram2252_right : Option (Grid 12) := box27686_27_gram2252_rightRows.map Grid.ofRows
private theorem box27686_27_gram2252_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2252_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram2252_right := by decide +kernel

private def box27686_27_gram2253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2252_left.bind (run row27686Orientation.signs 10 0x61a5a65376536352527353713270974075a17031))).map Grid.toRows)
private def box27686_27_gram2253_run0 : Option (Grid 12) := box27686_27_gram2253_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2253_run0_eq : (box27686_27_gram2252_left.bind (run row27686Orientation.signs 10 0x61a5a65376536352527353713270974075a17031)) = box27686_27_gram2253_run0 := by decide +kernel

private theorem box27686_27_gram2253_run : box27686_27_gram2252_left.bind (run row27686Orientation.signs 10 0x61a5a65376536352527353713270974075a17031) = box27686_27_gram2253_run0 :=
  box27686_27_gram2253_run0_eq

private def box27686_27_gram2253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2253_run0 0 0 3 7 (61749709646715) false).map Grid.toRows)
private def box27686_27_gram2253_left : Option (Grid 12) := box27686_27_gram2253_leftRows.map Grid.ofRows
private theorem box27686_27_gram2253_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2253_run0 0 0 3 7 (61749709646715) false = box27686_27_gram2253_left := by decide +kernel

private def box27686_27_gram2253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2253_run0 0 0 3 7 (61749709646715) true).map Grid.toRows)
private def box27686_27_gram2253_right : Option (Grid 12) := box27686_27_gram2253_rightRows.map Grid.ofRows
private theorem box27686_27_gram2253_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2253_run0 0 0 3 7 (61749709646715) true = box27686_27_gram2253_right := by decide +kernel

private def box27686_27_gram2254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2253_left.bind (run row27686Orientation.signs 18 0x7621617521739731762132a0a2732173403132a09574a273a0739143a072a37143717031))).map Grid.toRows)
private def box27686_27_gram2254_run0 : Option (Grid 12) := box27686_27_gram2254_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2254_run0_eq : (box27686_27_gram2253_left.bind (run row27686Orientation.signs 18 0x7621617521739731762132a0a2732173403132a09574a273a0739143a072a37143717031)) = box27686_27_gram2254_run0 := by decide +kernel

private theorem box27686_27_gram2254_run : box27686_27_gram2253_left.bind (run row27686Orientation.signs 18 0x7621617521739731762132a0a2732173403132a09574a273a0739143a072a37143717031) = box27686_27_gram2254_run0 :=
  box27686_27_gram2254_run0_eq

private def box27686_27_gram2254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2254_run0 0 0 1 10 (135538463514766) false).map Grid.toRows)
private def box27686_27_gram2254_left : Option (Grid 12) := box27686_27_gram2254_leftRows.map Grid.ofRows
private theorem box27686_27_gram2254_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2254_run0 0 0 1 10 (135538463514766) false = box27686_27_gram2254_left := by decide +kernel

private def box27686_27_gram2254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2254_run0 0 0 1 10 (135538463514766) true).map Grid.toRows)
private def box27686_27_gram2254_right : Option (Grid 12) := box27686_27_gram2254_rightRows.map Grid.ofRows
private theorem box27686_27_gram2254_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2254_run0 0 0 1 10 (135538463514766) true = box27686_27_gram2254_right := by decide +kernel

private def box27686_27_gram2255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2254_left.bind (run row27686Orientation.signs 31 0x63b996b8b39898b69671637197318621984086b996b898b68273817380739143904396718671984084a743a7617587a380a3a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_27_gram2255_run0 : Option (Grid 12) := box27686_27_gram2255_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2255_run0_eq : (box27686_27_gram2254_left.bind (run row27686Orientation.signs 31 0x63b996b8b39898b69671637197318621984086b996b898b68273817380739143904396718671984084a743a7617587a380a3a073807387a175a1a471a371)) = box27686_27_gram2255_run0 := by decide +kernel

private theorem box27686_27_gram2255_run : box27686_27_gram2254_left.bind (run row27686Orientation.signs 31 0x63b996b8b39898b69671637197318621984086b996b898b68273817380739143904396718671984084a743a7617587a380a3a073807387a175a1a471a371) = box27686_27_gram2255_run0 :=
  box27686_27_gram2255_run0_eq

def box27686_27_gram2255 : Tree 12 := .close 31 0x63b996b8b39898b69671637197318621984086b996b898b68273817380739143904396718671984084a743a7617587a380a3a073807387a175a1a471a371
private theorem box27686_27_gram2255_checked : box27686_27_gram2255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2254_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2255_run (by decide +kernel)

private def box27686_27_gram2256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2254_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b690a36072605296716471862186b996b898b66175967186217621a940984086b984a798b6617590a38273527381732173807387a19671a0517051973150318621762132a0a940984084a790a3a273827381732173a073807397539543914387a153717051403132a0a94043a7617587a3a273a073507375a154a182a1a471a371))).map Grid.toRows)
private def box27686_27_gram2256_run0 : Option (Grid 12) := box27686_27_gram2256_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2256_run0_eq : (box27686_27_gram2254_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b690a36072605296716471862186b996b898b66175967186217621a940984086b984a798b6617590a38273527381732173807387a19671a0517051973150318621762132a0a940984084a790a3a273827381732173a073807397539543914387a153717051403132a0a94043a7617587a3a273a073507375a154a182a1a471a371)) = box27686_27_gram2256_run0 := by decide +kernel

private def box27686_27_gram2256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2256_run0.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b690a36072605296716471862186b996b898b66175967186217621a940984086b984a798b6617590a38273527381732173807387a19671a0517051973150318621))).map Grid.toRows)
private def box27686_27_gram2256_run32 : Option (Grid 12) := box27686_27_gram2256_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2256_run32_eq : (box27686_27_gram2256_run0.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b690a36072605296716471862186b996b898b66175967186217621a940984086b984a798b6617590a38273527381732173807387a19671a0517051973150318621)) = box27686_27_gram2256_run32 := by decide +kernel

private def box27686_27_gram2256_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2256_run32.bind (run row27686Orientation.signs 6 0x6431649063b996b8b39898b6))).map Grid.toRows)
private def box27686_27_gram2256_run64 : Option (Grid 12) := box27686_27_gram2256_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2256_run64_eq : (box27686_27_gram2256_run32.bind (run row27686Orientation.signs 6 0x6431649063b996b8b39898b6)) = box27686_27_gram2256_run64 := by decide +kernel

private theorem box27686_27_gram2256_run : box27686_27_gram2254_right.bind (run row27686Orientation.signs 70 0x6431649063b996b8b39898b690a36072605296716471862186b996b898b66175967186217621a940984086b984a798b6617590a38273527381732173807387a19671a0517051973150318621762132a0a940984084a790a3a273827381732173a073807397539543914387a153717051403132a0a94043a7617587a3a273a073507375a154a182a1a471a371) = box27686_27_gram2256_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x6431649063b996b8b39898b690a36072605296716471862186b996b898b66175967186217621a940984086b984a798b6617590a38273527381732173807387a19671a0517051973150318621762132a0a940984084a790a3a273827381732173a073807397539543914387a153717051403132a0a94043a7617587a3a273a073507375a154a182a1a471a371 box27686_27_gram2256_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x6431649063b996b8b39898b690a36072605296716471862186b996b898b66175967186217621a940984086b984a798b6617590a38273527381732173807387a19671a0517051973150318621 box27686_27_gram2256_run32_eq (box27686_27_gram2256_run64_eq))

def box27686_27_gram2256 : Tree 12 := .close 70 0x6431649063b996b8b39898b690a36072605296716471862186b996b898b66175967186217621a940984086b984a798b6617590a38273527381732173807387a19671a0517051973150318621762132a0a940984084a790a3a273827381732173a073807397539543914387a153717051403132a0a94043a7617587a3a273a073507375a154a182a1a471a371
private theorem box27686_27_gram2256_checked : box27686_27_gram2256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2254_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2256_run (by decide +kernel)

def box27686_27_gram2254 : Tree 12 := .split 18 0x7621617521739731762132a0a2732173403132a09574a273a0739143a072a37143717031 1 10 (135538463514766) box27686_27_gram2255 box27686_27_gram2256
private theorem box27686_27_gram2254_checked : box27686_27_gram2254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2253_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2254_run box27686_27_gram2254_left_eq box27686_27_gram2254_right_eq box27686_27_gram2255_checked box27686_27_gram2256_checked

private def box27686_27_gram2257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2253_right.bind (run row27686Orientation.signs 28 0x762161752173762132a0a27382738173217387a132a0a2737051954197315031403132a087a3a273a07350739143a072a371537143717031))).map Grid.toRows)
private def box27686_27_gram2257_run0 : Option (Grid 12) := box27686_27_gram2257_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2257_run0_eq : (box27686_27_gram2253_right.bind (run row27686Orientation.signs 28 0x762161752173762132a0a27382738173217387a132a0a2737051954197315031403132a087a3a273a07350739143a072a371537143717031)) = box27686_27_gram2257_run0 := by decide +kernel

private theorem box27686_27_gram2257_run : box27686_27_gram2253_right.bind (run row27686Orientation.signs 28 0x762161752173762132a0a27382738173217387a132a0a2737051954197315031403132a087a3a273a07350739143a072a371537143717031) = box27686_27_gram2257_run0 :=
  box27686_27_gram2257_run0_eq

private def box27686_27_gram2257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2257_run0 0 0 1 10 (135538463514766) false).map Grid.toRows)
private def box27686_27_gram2257_left : Option (Grid 12) := box27686_27_gram2257_leftRows.map Grid.ofRows
private theorem box27686_27_gram2257_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2257_run0 0 0 1 10 (135538463514766) false = box27686_27_gram2257_left := by decide +kernel

private def box27686_27_gram2257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2257_run0 0 0 1 10 (135538463514766) true).map Grid.toRows)
private def box27686_27_gram2257_right : Option (Grid 12) := box27686_27_gram2257_rightRows.map Grid.ofRows
private theorem box27686_27_gram2257_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2257_run0 0 0 1 10 (135538463514766) true = box27686_27_gram2257_right := by decide +kernel

private def box27686_27_gram2258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2257_left.bind (run row27686Orientation.signs 29 0x81628132826186b996b898b6827381739671862132a0984084a7617587a382a380a3a2738173a07380739753954387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_27_gram2258_run0 : Option (Grid 12) := box27686_27_gram2258_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2258_run0_eq : (box27686_27_gram2257_left.bind (run row27686Orientation.signs 29 0x81628132826186b996b898b6827381739671862132a0984084a7617587a382a380a3a2738173a07380739753954387a175a154a182a1a471a371)) = box27686_27_gram2258_run0 := by decide +kernel

private theorem box27686_27_gram2258_run : box27686_27_gram2257_left.bind (run row27686Orientation.signs 29 0x81628132826186b996b898b6827381739671862132a0984084a7617587a382a380a3a2738173a07380739753954387a175a154a182a1a471a371) = box27686_27_gram2258_run0 :=
  box27686_27_gram2258_run0_eq

def box27686_27_gram2258 : Tree 12 := .close 29 0x81628132826186b996b898b6827381739671862132a0984084a7617587a382a380a3a2738173a07380739753954387a175a154a182a1a471a371
private theorem box27686_27_gram2258_checked : box27686_27_gram2258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2257_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2258_run (by decide +kernel)

private def box27686_27_gram2259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2257_right.bind (run row27686Orientation.signs 32 0x409884a798b687a390a380a3a07380a2a3828732967182618621762186b996b821a798b6617582a3a2738173217387a196717051973150318621762198a032a0a940617582a3a273827381732173a073807397539543914387a182a1537170514031762132a043a721a7617587a3a273a073507375a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram2259_run0 : Option (Grid 12) := box27686_27_gram2259_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2259_run0_eq : (box27686_27_gram2257_right.bind (run row27686Orientation.signs 32 0x409884a798b687a390a380a3a07380a2a3828732967182618621762186b996b821a798b6617582a3a2738173217387a196717051973150318621762198a032a0a940617582a3a273827381732173a073807397539543914387a182a1537170514031762132a043a721a7617587a3a273a073507375a154a1a471a371)) = box27686_27_gram2259_run0 := by decide +kernel

private def box27686_27_gram2259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2259_run0.bind (run row27686Orientation.signs 30 0x409884a798b687a390a380a3a07380a2a3828732967182618621762186b996b821a798b6617582a3a2738173217387a1967170519731503186217621))).map Grid.toRows)
private def box27686_27_gram2259_run32 : Option (Grid 12) := box27686_27_gram2259_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2259_run32_eq : (box27686_27_gram2259_run0.bind (run row27686Orientation.signs 30 0x409884a798b687a390a380a3a07380a2a3828732967182618621762186b996b821a798b6617582a3a2738173217387a1967170519731503186217621)) = box27686_27_gram2259_run32 := by decide +kernel

private theorem box27686_27_gram2259_run : box27686_27_gram2257_right.bind (run row27686Orientation.signs 62 0x409884a798b687a390a380a3a07380a2a3828732967182618621762186b996b821a798b6617582a3a2738173217387a196717051973150318621762198a032a0a940617582a3a273827381732173a073807397539543914387a182a1537170514031762132a043a721a7617587a3a273a073507375a154a1a471a371) = box27686_27_gram2259_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x409884a798b687a390a380a3a07380a2a3828732967182618621762186b996b821a798b6617582a3a2738173217387a196717051973150318621762198a032a0a940617582a3a273827381732173a073807397539543914387a182a1537170514031762132a043a721a7617587a3a273a073507375a154a1a471a371 box27686_27_gram2259_run0_eq (box27686_27_gram2259_run32_eq)

def box27686_27_gram2259 : Tree 12 := .close 62 0x409884a798b687a390a380a3a07380a2a3828732967182618621762186b996b821a798b6617582a3a2738173217387a196717051973150318621762198a032a0a940617582a3a273827381732173a073807397539543914387a182a1537170514031762132a043a721a7617587a3a273a073507375a154a1a471a371
private theorem box27686_27_gram2259_checked : box27686_27_gram2259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2257_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2259_run (by decide +kernel)

def box27686_27_gram2257 : Tree 12 := .split 28 0x762161752173762132a0a27382738173217387a132a0a2737051954197315031403132a087a3a273a07350739143a072a371537143717031 1 10 (135538463514766) box27686_27_gram2258 box27686_27_gram2259
private theorem box27686_27_gram2257_checked : box27686_27_gram2257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2253_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2257_run box27686_27_gram2257_left_eq box27686_27_gram2257_right_eq box27686_27_gram2258_checked box27686_27_gram2259_checked

def box27686_27_gram2253 : Tree 12 := .split 10 0x61a5a65376536352527353713270974075a17031 3 7 (61749709646715) box27686_27_gram2254 box27686_27_gram2257
private theorem box27686_27_gram2253_checked : box27686_27_gram2253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2252_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2253_run box27686_27_gram2253_left_eq box27686_27_gram2253_right_eq box27686_27_gram2254_checked box27686_27_gram2257_checked

private def box27686_27_gram2260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2252_right.bind (run row27686Orientation.signs 27 0x32a0a273a051503132a061a5a273a65376536352537153416320321052732173a0735073a072607287a175a15471a371537143717031))).map Grid.toRows)
private def box27686_27_gram2260_run0 : Option (Grid 12) := box27686_27_gram2260_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2260_run0_eq : (box27686_27_gram2252_right.bind (run row27686Orientation.signs 27 0x32a0a273a051503132a061a5a273a65376536352537153416320321052732173a0735073a072607287a175a15471a371537143717031)) = box27686_27_gram2260_run0 := by decide +kernel

private theorem box27686_27_gram2260_run : box27686_27_gram2252_right.bind (run row27686Orientation.signs 27 0x32a0a273a051503132a061a5a273a65376536352537153416320321052732173a0735073a072607287a175a15471a371537143717031) = box27686_27_gram2260_run0 :=
  box27686_27_gram2260_run0_eq

private def box27686_27_gram2260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2260_run0 0 0 3 7 (61749709646715) false).map Grid.toRows)
private def box27686_27_gram2260_left : Option (Grid 12) := box27686_27_gram2260_leftRows.map Grid.ofRows
private theorem box27686_27_gram2260_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2260_run0 0 0 3 7 (61749709646715) false = box27686_27_gram2260_left := by decide +kernel

private def box27686_27_gram2260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2260_run0 0 0 3 7 (61749709646715) true).map Grid.toRows)
private def box27686_27_gram2260_right : Option (Grid 12) := box27686_27_gram2260_rightRows.map Grid.ofRows
private theorem box27686_27_gram2260_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2260_run0 0 0 3 7 (61749709646715) true = box27686_27_gram2260_right := by decide +kernel

private def box27686_27_gram2261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2260_left.bind (run row27686Orientation.signs 18 0x762132a06175a273217391434031762132a043a787a3a2732173a073a072a37153717031))).map Grid.toRows)
private def box27686_27_gram2261_run0 : Option (Grid 12) := box27686_27_gram2261_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2261_run0_eq : (box27686_27_gram2260_left.bind (run row27686Orientation.signs 18 0x762132a06175a273217391434031762132a043a787a3a2732173a073a072a37153717031)) = box27686_27_gram2261_run0 := by decide +kernel

private theorem box27686_27_gram2261_run : box27686_27_gram2260_left.bind (run row27686Orientation.signs 18 0x762132a06175a273217391434031762132a043a787a3a2732173a073a072a37153717031) = box27686_27_gram2261_run0 :=
  box27686_27_gram2261_run0_eq

private def box27686_27_gram2261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2261_run0 0 0 1 10 (135538463514766) false).map Grid.toRows)
private def box27686_27_gram2261_left : Option (Grid 12) := box27686_27_gram2261_leftRows.map Grid.ofRows
private theorem box27686_27_gram2261_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2261_run0 0 0 1 10 (135538463514766) false = box27686_27_gram2261_left := by decide +kernel

private def box27686_27_gram2261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2261_run0 0 0 1 10 (135538463514766) true).map Grid.toRows)
private def box27686_27_gram2261_right : Option (Grid 12) := box27686_27_gram2261_rightRows.map Grid.ofRows
private theorem box27686_27_gram2261_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2261_run0 0 0 1 10 (135538463514766) true = box27686_27_gram2261_right := by decide +kernel

private def box27686_27_gram2262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2261_left.bind (run row27686Orientation.signs 31 0x63b996b8b39898b6984086b996b884a798b687a1967163718621984084a782a3a2738273817321738073975395415341617587a387a175a154a182a1a371))).map Grid.toRows)
private def box27686_27_gram2262_run0 : Option (Grid 12) := box27686_27_gram2262_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2262_run0_eq : (box27686_27_gram2261_left.bind (run row27686Orientation.signs 31 0x63b996b8b39898b6984086b996b884a798b687a1967163718621984084a782a3a2738273817321738073975395415341617587a387a175a154a182a1a371)) = box27686_27_gram2262_run0 := by decide +kernel

private theorem box27686_27_gram2262_run : box27686_27_gram2261_left.bind (run row27686Orientation.signs 31 0x63b996b8b39898b6984086b996b884a798b687a1967163718621984084a782a3a2738273817321738073975395415341617587a387a175a154a182a1a371) = box27686_27_gram2262_run0 :=
  box27686_27_gram2262_run0_eq

def box27686_27_gram2262 : Tree 12 := .close 31 0x63b996b8b39898b6984086b996b884a798b687a1967163718621984084a782a3a2738273817321738073975395415341617587a387a175a154a182a1a371
private theorem box27686_27_gram2262_checked : box27686_27_gram2262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2261_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2262_run (by decide +kernel)

private def box27686_27_gram2263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2261_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637186217621984086b984a721a798b6617587a382a390a3a2738273817321738073a37287a182a196718671705197315031762132a0a940984084a721a7617587a390a380a3a273817321738073975395439143a37287a15371a05195415341403132a0a94043a787a3a2738173a073507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram2263_run0 : Option (Grid 12) := box27686_27_gram2263_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2263_run0_eq : (box27686_27_gram2261_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637186217621984086b984a721a798b6617587a382a390a3a2738273817321738073a37287a182a196718671705197315031762132a0a940984084a721a7617587a390a380a3a273817321738073975395439143a37287a15371a05195415341403132a0a94043a787a3a2738173a073507387a175a154a1a471a371)) = box27686_27_gram2263_run0 := by decide +kernel

private def box27686_27_gram2263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2263_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637186217621984086b984a721a798b6617587a382a390a3a2738273817321738073a37287a182a196718671705197315031762132a0a940984084a7))).map Grid.toRows)
private def box27686_27_gram2263_run32 : Option (Grid 12) := box27686_27_gram2263_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2263_run32_eq : (box27686_27_gram2263_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637186217621984086b984a721a798b6617587a382a390a3a2738273817321738073a37287a182a196718671705197315031762132a0a940984084a7)) = box27686_27_gram2263_run32 := by decide +kernel

private def box27686_27_gram2263_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2263_run32.bind (run row27686Orientation.signs 2 0x63b996b8))).map Grid.toRows)
private def box27686_27_gram2263_run64 : Option (Grid 12) := box27686_27_gram2263_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2263_run64_eq : (box27686_27_gram2263_run32.bind (run row27686Orientation.signs 2 0x63b996b8)) = box27686_27_gram2263_run64 := by decide +kernel

private theorem box27686_27_gram2263_run : box27686_27_gram2261_right.bind (run row27686Orientation.signs 66 0x63b996b8b39898b6637186217621984086b984a721a798b6617587a382a390a3a2738273817321738073a37287a182a196718671705197315031762132a0a940984084a721a7617587a390a380a3a273817321738073975395439143a37287a15371a05195415341403132a0a94043a787a3a2738173a073507387a175a154a1a471a371) = box27686_27_gram2263_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x63b996b8b39898b6637186217621984086b984a721a798b6617587a382a390a3a2738273817321738073a37287a182a196718671705197315031762132a0a940984084a721a7617587a390a380a3a273817321738073975395439143a37287a15371a05195415341403132a0a94043a787a3a2738173a073507387a175a154a1a471a371 box27686_27_gram2263_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x63b996b8b39898b6637186217621984086b984a721a798b6617587a382a390a3a2738273817321738073a37287a182a196718671705197315031762132a0a940984084a7 box27686_27_gram2263_run32_eq (box27686_27_gram2263_run64_eq))

def box27686_27_gram2263 : Tree 12 := .close 66 0x63b996b8b39898b6637186217621984086b984a721a798b6617587a382a390a3a2738273817321738073a37287a182a196718671705197315031762132a0a940984084a721a7617587a390a380a3a273817321738073975395439143a37287a15371a05195415341403132a0a94043a787a3a2738173a073507387a175a154a1a471a371
private theorem box27686_27_gram2263_checked : box27686_27_gram2263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2261_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2263_run (by decide +kernel)

def box27686_27_gram2261 : Tree 12 := .split 18 0x762132a06175a273217391434031762132a043a787a3a2732173a073a072a37153717031 1 10 (135538463514766) box27686_27_gram2262 box27686_27_gram2263
private theorem box27686_27_gram2261_checked : box27686_27_gram2261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2260_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2261_run box27686_27_gram2261_left_eq box27686_27_gram2261_right_eq box27686_27_gram2262_checked box27686_27_gram2263_checked

private def box27686_27_gram2264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2260_right.bind (run row27686Orientation.signs 32 0x536263b996b8b39898b6984086b996b884a798b6807387a1967186217621984096b884a782a798b6617587a382a3a2735273817321738073a37287a196718621762132a0984084a7617587a382a3a273827381732173a07380739753a37295419731762132a0617587a3a2732173a0739143a37282a153414031762132a043a7a2732173a073a072a37143717031))).map Grid.toRows)
private def box27686_27_gram2264_run0 : Option (Grid 12) := box27686_27_gram2264_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2264_run0_eq : (box27686_27_gram2260_right.bind (run row27686Orientation.signs 32 0x536263b996b8b39898b6984086b996b884a798b6807387a1967186217621984096b884a782a798b6617587a382a3a2735273817321738073a37287a196718621762132a0984084a7617587a382a3a273827381732173a07380739753a37295419731762132a0617587a3a2732173a0739143a37282a153414031762132a043a7a2732173a073a072a37143717031)) = box27686_27_gram2264_run0 := by decide +kernel

private def box27686_27_gram2264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2264_run0.bind (run row27686Orientation.signs 32 0x536263b996b8b39898b6984086b996b884a798b6807387a1967186217621984096b884a782a798b6617587a382a3a2735273817321738073a37287a196718621762132a0984084a7617587a382a3))).map Grid.toRows)
private def box27686_27_gram2264_run32 : Option (Grid 12) := box27686_27_gram2264_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2264_run32_eq : (box27686_27_gram2264_run0.bind (run row27686Orientation.signs 32 0x536263b996b8b39898b6984086b996b884a798b6807387a1967186217621984096b884a782a798b6617587a382a3a2735273817321738073a37287a196718621762132a0984084a7617587a382a3)) = box27686_27_gram2264_run32 := by decide +kernel

private def box27686_27_gram2264_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2264_run32.bind (run row27686Orientation.signs 7 0x536263b996b8b39898b6984086b9))).map Grid.toRows)
private def box27686_27_gram2264_run64 : Option (Grid 12) := box27686_27_gram2264_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2264_run64_eq : (box27686_27_gram2264_run32.bind (run row27686Orientation.signs 7 0x536263b996b8b39898b6984086b9)) = box27686_27_gram2264_run64 := by decide +kernel

private theorem box27686_27_gram2264_run : box27686_27_gram2260_right.bind (run row27686Orientation.signs 71 0x536263b996b8b39898b6984086b996b884a798b6807387a1967186217621984096b884a782a798b6617587a382a3a2735273817321738073a37287a196718621762132a0984084a7617587a382a3a273827381732173a07380739753a37295419731762132a0617587a3a2732173a0739143a37282a153414031762132a043a7a2732173a073a072a37143717031) = box27686_27_gram2264_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x536263b996b8b39898b6984086b996b884a798b6807387a1967186217621984096b884a782a798b6617587a382a3a2735273817321738073a37287a196718621762132a0984084a7617587a382a3a273827381732173a07380739753a37295419731762132a0617587a3a2732173a0739143a37282a153414031762132a043a7a2732173a073a072a37143717031 box27686_27_gram2264_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x536263b996b8b39898b6984086b996b884a798b6807387a1967186217621984096b884a782a798b6617587a382a3a2735273817321738073a37287a196718621762132a0984084a7617587a382a3 box27686_27_gram2264_run32_eq (box27686_27_gram2264_run64_eq))

def box27686_27_gram2264 : Tree 12 := .close 71 0x536263b996b8b39898b6984086b996b884a798b6807387a1967186217621984096b884a782a798b6617587a382a3a2735273817321738073a37287a196718621762132a0984084a7617587a382a3a273827381732173a07380739753a37295419731762132a0617587a3a2732173a0739143a37282a153414031762132a043a7a2732173a073a072a37143717031
private theorem box27686_27_gram2264_checked : box27686_27_gram2264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2260_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2264_run (by decide +kernel)

def box27686_27_gram2260 : Tree 12 := .split 27 0x32a0a273a051503132a061a5a273a65376536352537153416320321052732173a0735073a072607287a175a15471a371537143717031 3 7 (61749709646715) box27686_27_gram2261 box27686_27_gram2264
private theorem box27686_27_gram2260_checked : box27686_27_gram2260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2252_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2260_run box27686_27_gram2260_left_eq box27686_27_gram2260_right_eq box27686_27_gram2261_checked box27686_27_gram2264_checked

def box27686_27_gram2252 : Tree 12 := .split 11 0x6372321043a721737653637275a154a1a471a3712130 1 7 (-39416545444152) box27686_27_gram2253 box27686_27_gram2260
theorem box27686_27_gram2252_checked : box27686_27_gram2252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2240_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2252_run box27686_27_gram2252_left_eq box27686_27_gram2252_right_eq box27686_27_gram2253_checked box27686_27_gram2260_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
