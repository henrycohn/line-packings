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
private def box27686_26_gram2182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2170_right.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_26_gram2182_run0 : Option (Grid 12) := box27686_26_gram2182_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2182_run0_eq : (box27686_26_gram2170_right.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_26_gram2182_run0 := by decide +kernel

private theorem box27686_26_gram2182_run : box27686_26_gram2170_right.bind (run row27686Orientation.signs 1 0x87a1) = box27686_26_gram2182_run0 :=
  box27686_26_gram2182_run0_eq

private def box27686_26_gram2182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2182_run0 0 0 1 7 (-61474421511911) false).map Grid.toRows)
private def box27686_26_gram2182_left : Option (Grid 12) := box27686_26_gram2182_leftRows.map Grid.ofRows
private theorem box27686_26_gram2182_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2182_run0 0 0 1 7 (-61474421511911) false = box27686_26_gram2182_left := by decide +kernel

private def box27686_26_gram2182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2182_run0 0 0 1 7 (-61474421511911) true).map Grid.toRows)
private def box27686_26_gram2182_right : Option (Grid 12) := box27686_26_gram2182_rightRows.map Grid.ofRows
private theorem box27686_26_gram2182_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2182_run0 0 0 1 7 (-61474421511911) true = box27686_26_gram2182_right := by decide +kernel

private def box27686_26_gram2183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2182_left.bind (run row27686Orientation.signs 6 0x63723270507375a1a4717031))).map Grid.toRows)
private def box27686_26_gram2183_run0 : Option (Grid 12) := box27686_26_gram2183_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2183_run0_eq : (box27686_26_gram2182_left.bind (run row27686Orientation.signs 6 0x63723270507375a1a4717031)) = box27686_26_gram2183_run0 := by decide +kernel

private theorem box27686_26_gram2183_run : box27686_26_gram2182_left.bind (run row27686Orientation.signs 6 0x63723270507375a1a4717031) = box27686_26_gram2183_run0 :=
  box27686_26_gram2183_run0_eq

private def box27686_26_gram2183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2183_run0 0 0 3 7 (61378247929926) false).map Grid.toRows)
private def box27686_26_gram2183_left : Option (Grid 12) := box27686_26_gram2183_leftRows.map Grid.ofRows
private theorem box27686_26_gram2183_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2183_run0 0 0 3 7 (61378247929926) false = box27686_26_gram2183_left := by decide +kernel

private def box27686_26_gram2183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2183_run0 0 0 3 7 (61378247929926) true).map Grid.toRows)
private def box27686_26_gram2183_right : Option (Grid 12) := box27686_26_gram2183_rightRows.map Grid.ofRows
private theorem box27686_26_gram2183_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2183_run0 0 0 3 7 (61378247929926) true = box27686_26_gram2183_right := by decide +kernel

private def box27686_26_gram2184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2183_left.bind (run row27686Orientation.signs 32 0x96b898b69873873296718261862132a086b996b821a798b661a5a273817387a19671a62186217621984086b961a5827381732173807387a196718471a621762132a0984084a721a761a597a3a273a62132a0a940974021a761a5a273817321738073a653914390436352a05150314031327043a787a352737653a072a3715371973170313270))).map Grid.toRows)
private def box27686_26_gram2184_run0 : Option (Grid 12) := box27686_26_gram2184_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2184_run0_eq : (box27686_26_gram2183_left.bind (run row27686Orientation.signs 32 0x96b898b69873873296718261862132a086b996b821a798b661a5a273817387a19671a62186217621984086b961a5827381732173807387a196718471a621762132a0984084a721a761a597a3a273a62132a0a940974021a761a5a273817321738073a653914390436352a05150314031327043a787a352737653a072a3715371973170313270)) = box27686_26_gram2184_run0 := by decide +kernel

private def box27686_26_gram2184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2184_run0.bind (run row27686Orientation.signs 32 0x96b898b69873873296718261862132a086b996b821a798b661a5a273817387a19671a62186217621984086b961a5827381732173807387a196718471a621762132a0984084a7))).map Grid.toRows)
private def box27686_26_gram2184_run32 : Option (Grid 12) := box27686_26_gram2184_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2184_run32_eq : (box27686_26_gram2184_run0.bind (run row27686Orientation.signs 32 0x96b898b69873873296718261862132a086b996b821a798b661a5a273817387a19671a62186217621984086b961a5827381732173807387a196718471a621762132a0984084a7)) = box27686_26_gram2184_run32 := by decide +kernel

private def box27686_26_gram2184_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2184_run32.bind (run row27686Orientation.signs 3 0x96b898b69873))).map Grid.toRows)
private def box27686_26_gram2184_run64 : Option (Grid 12) := box27686_26_gram2184_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2184_run64_eq : (box27686_26_gram2184_run32.bind (run row27686Orientation.signs 3 0x96b898b69873)) = box27686_26_gram2184_run64 := by decide +kernel

private theorem box27686_26_gram2184_run : box27686_26_gram2183_left.bind (run row27686Orientation.signs 67 0x96b898b69873873296718261862132a086b996b821a798b661a5a273817387a19671a62186217621984086b961a5827381732173807387a196718471a621762132a0984084a721a761a597a3a273a62132a0a940974021a761a5a273817321738073a653914390436352a05150314031327043a787a352737653a072a3715371973170313270) = box27686_26_gram2184_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x96b898b69873873296718261862132a086b996b821a798b661a5a273817387a19671a62186217621984086b961a5827381732173807387a196718471a621762132a0984084a721a761a597a3a273a62132a0a940974021a761a5a273817321738073a653914390436352a05150314031327043a787a352737653a072a3715371973170313270 box27686_26_gram2184_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x96b898b69873873296718261862132a086b996b821a798b661a5a273817387a19671a62186217621984086b961a5827381732173807387a196718471a621762132a0984084a7 box27686_26_gram2184_run32_eq (box27686_26_gram2184_run64_eq))

def box27686_26_gram2184 : Tree 12 := .close 67 0x96b898b69873873296718261862132a086b996b821a798b661a5a273817387a19671a62186217621984086b961a5827381732173807387a196718471a621762132a0984084a721a761a597a3a273a62132a0a940974021a761a5a273817321738073a653914390436352a05150314031327043a787a352737653a072a3715371973170313270
private theorem box27686_26_gram2184_checked : box27686_26_gram2184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2183_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2184_run (by decide +kernel)

private def box27686_26_gram2185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2183_right.bind (run row27686Orientation.signs 32 0x409884a798b6987380a2873296718261862186b996b898b661a59671a6218621762186b998b661a581939671a62186217621984086b984a761a5807387a19671a62176216175819376219840974021a761a5a273827321738073a6537653914390436352a0514031327084a743a732a787a35273a072a3715371973170313270))).map Grid.toRows)
private def box27686_26_gram2185_run0 : Option (Grid 12) := box27686_26_gram2185_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2185_run0_eq : (box27686_26_gram2183_right.bind (run row27686Orientation.signs 32 0x409884a798b6987380a2873296718261862186b996b898b661a59671a6218621762186b998b661a581939671a62186217621984086b984a761a5807387a19671a62176216175819376219840974021a761a5a273827321738073a6537653914390436352a0514031327084a743a732a787a35273a072a3715371973170313270)) = box27686_26_gram2185_run0 := by decide +kernel

private def box27686_26_gram2185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2185_run0.bind (run row27686Orientation.signs 32 0x409884a798b6987380a2873296718261862186b996b898b661a59671a6218621762186b998b661a581939671a62186217621984086b984a761a5807387a19671))).map Grid.toRows)
private def box27686_26_gram2185_run32 : Option (Grid 12) := box27686_26_gram2185_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2185_run32_eq : (box27686_26_gram2185_run0.bind (run row27686Orientation.signs 32 0x409884a798b6987380a2873296718261862186b996b898b661a59671a6218621762186b998b661a581939671a62186217621984086b984a761a5807387a19671)) = box27686_26_gram2185_run32 := by decide +kernel

private theorem box27686_26_gram2185_run : box27686_26_gram2183_right.bind (run row27686Orientation.signs 64 0x409884a798b6987380a2873296718261862186b996b898b661a59671a6218621762186b998b661a581939671a62186217621984086b984a761a5807387a19671a62176216175819376219840974021a761a5a273827321738073a6537653914390436352a0514031327084a743a732a787a35273a072a3715371973170313270) = box27686_26_gram2185_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x409884a798b6987380a2873296718261862186b996b898b661a59671a6218621762186b998b661a581939671a62186217621984086b984a761a5807387a19671a62176216175819376219840974021a761a5a273827321738073a6537653914390436352a0514031327084a743a732a787a35273a072a3715371973170313270 box27686_26_gram2185_run0_eq (box27686_26_gram2185_run32_eq)

def box27686_26_gram2185 : Tree 12 := .close 64 0x409884a798b6987380a2873296718261862186b996b898b661a59671a6218621762186b998b661a581939671a62186217621984086b984a761a5807387a19671a62176216175819376219840974021a761a5a273827321738073a6537653914390436352a0514031327084a743a732a787a35273a072a3715371973170313270
private theorem box27686_26_gram2185_checked : box27686_26_gram2185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2183_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2185_run (by decide +kernel)

def box27686_26_gram2183 : Tree 12 := .split 6 0x63723270507375a1a4717031 3 7 (61378247929926) box27686_26_gram2184 box27686_26_gram2185
private theorem box27686_26_gram2183_checked : box27686_26_gram2183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2182_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2183_run box27686_26_gram2183_left_eq box27686_26_gram2183_right_eq box27686_26_gram2184_checked box27686_26_gram2185_checked

private def box27686_26_gram2186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2182_right.bind (run row27686Orientation.signs 32 0x61a5a621a94061a590a32173a62132a0a94021a761a5a2732173a6536352a051503132a0a27352735073637287a180a15371a031403132a087a381a3a273a073a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_26_gram2186_run0 : Option (Grid 12) := box27686_26_gram2186_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2186_run0_eq : (box27686_26_gram2182_right.bind (run row27686Orientation.signs 32 0x61a5a621a94061a590a32173a62132a0a94021a761a5a2732173a6536352a051503132a0a27352735073637287a180a15371a031403132a087a381a3a273a073a07275a1a471a37143717031)) = box27686_26_gram2186_run0 := by decide +kernel

private def box27686_26_gram2186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2186_run0.bind (run row27686Orientation.signs 6 0x61a5a621a94061a590a32173))).map Grid.toRows)
private def box27686_26_gram2186_run32 : Option (Grid 12) := box27686_26_gram2186_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2186_run32_eq : (box27686_26_gram2186_run0.bind (run row27686Orientation.signs 6 0x61a5a621a94061a590a32173)) = box27686_26_gram2186_run32 := by decide +kernel

private theorem box27686_26_gram2186_run : box27686_26_gram2182_right.bind (run row27686Orientation.signs 38 0x61a5a621a94061a590a32173a62132a0a94021a761a5a2732173a6536352a051503132a0a27352735073637287a180a15371a031403132a087a381a3a273a073a07275a1a471a37143717031) = box27686_26_gram2186_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x61a5a621a94061a590a32173a62132a0a94021a761a5a2732173a6536352a051503132a0a27352735073637287a180a15371a031403132a087a381a3a273a073a07275a1a471a37143717031 box27686_26_gram2186_run0_eq (box27686_26_gram2186_run32_eq)

private def box27686_26_gram2186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2186_run32 0 0 3 7 (61378247929926) false).map Grid.toRows)
private def box27686_26_gram2186_left : Option (Grid 12) := box27686_26_gram2186_leftRows.map Grid.ofRows
private theorem box27686_26_gram2186_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2186_run32 0 0 3 7 (61378247929926) false = box27686_26_gram2186_left := by decide +kernel

private def box27686_26_gram2186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2186_run32 0 0 3 7 (61378247929926) true).map Grid.toRows)
private def box27686_26_gram2186_right : Option (Grid 12) := box27686_26_gram2186_rightRows.map Grid.ofRows
private theorem box27686_26_gram2186_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2186_run32 0 0 3 7 (61378247929926) true = box27686_26_gram2186_right := by decide +kernel

private def box27686_26_gram2187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2186_left.bind (run row27686Orientation.signs 32 0x76919761763163b996b8b39898b661a596719731a62186217621984086b984a721a798b661a597a390a3a2738273817321738073914387a180a1967197314031a6218621762132a0a940984084a743a732a781a721a797a387a390a380a3a2738273217380739143a072a37143717031))).map Grid.toRows)
private def box27686_26_gram2187_run0 : Option (Grid 12) := box27686_26_gram2187_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2187_run0_eq : (box27686_26_gram2186_left.bind (run row27686Orientation.signs 32 0x76919761763163b996b8b39898b661a596719731a62186217621984086b984a721a798b661a597a390a3a2738273817321738073914387a180a1967197314031a6218621762132a0a940984084a743a732a781a721a797a387a390a380a3a2738273217380739143a072a37143717031)) = box27686_26_gram2187_run0 := by decide +kernel

private def box27686_26_gram2187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2187_run0.bind (run row27686Orientation.signs 24 0x76919761763163b996b8b39898b661a596719731a62186217621984086b984a721a798b661a597a390a3a27382738173))).map Grid.toRows)
private def box27686_26_gram2187_run32 : Option (Grid 12) := box27686_26_gram2187_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2187_run32_eq : (box27686_26_gram2187_run0.bind (run row27686Orientation.signs 24 0x76919761763163b996b8b39898b661a596719731a62186217621984086b984a721a798b661a597a390a3a27382738173)) = box27686_26_gram2187_run32 := by decide +kernel

private theorem box27686_26_gram2187_run : box27686_26_gram2186_left.bind (run row27686Orientation.signs 56 0x76919761763163b996b8b39898b661a596719731a62186217621984086b984a721a798b661a597a390a3a2738273817321738073914387a180a1967197314031a6218621762132a0a940984084a743a732a781a721a797a387a390a380a3a2738273217380739143a072a37143717031) = box27686_26_gram2187_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x76919761763163b996b8b39898b661a596719731a62186217621984086b984a721a798b661a597a390a3a2738273817321738073914387a180a1967197314031a6218621762132a0a940984084a743a732a781a721a797a387a390a380a3a2738273217380739143a072a37143717031 box27686_26_gram2187_run0_eq (box27686_26_gram2187_run32_eq)

def box27686_26_gram2187 : Tree 12 := .close 56 0x76919761763163b996b8b39898b661a596719731a62186217621984086b984a721a798b661a597a390a3a2738273817321738073914387a180a1967197314031a6218621762132a0a940984084a743a732a781a721a797a387a390a380a3a2738273217380739143a072a37143717031
private theorem box27686_26_gram2187_checked : box27686_26_gram2187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2186_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2187_run (by decide +kernel)

private def box27686_26_gram2188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2186_right.bind (run row27686Orientation.signs 32 0x429884a798b687a396a392a382a3a2738273a472a37287a182614231a6218621a3216321a9402130321086b942a721a798b661a590a3a273827381a2a3729671a051973150314031a6218621762132a0a94098409740213084a743a732a721a787a390a3a2738273817380739143a072a371537143717031))).map Grid.toRows)
private def box27686_26_gram2188_run0 : Option (Grid 12) := box27686_26_gram2188_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2188_run0_eq : (box27686_26_gram2186_right.bind (run row27686Orientation.signs 32 0x429884a798b687a396a392a382a3a2738273a472a37287a182614231a6218621a3216321a9402130321086b942a721a798b661a590a3a273827381a2a3729671a051973150314031a6218621762132a0a94098409740213084a743a732a721a787a390a3a2738273817380739143a072a371537143717031)) = box27686_26_gram2188_run0 := by decide +kernel

private def box27686_26_gram2188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2188_run0.bind (run row27686Orientation.signs 28 0x429884a798b687a396a392a382a3a2738273a472a37287a182614231a6218621a3216321a9402130321086b942a721a798b661a590a3a273))).map Grid.toRows)
private def box27686_26_gram2188_run32 : Option (Grid 12) := box27686_26_gram2188_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2188_run32_eq : (box27686_26_gram2188_run0.bind (run row27686Orientation.signs 28 0x429884a798b687a396a392a382a3a2738273a472a37287a182614231a6218621a3216321a9402130321086b942a721a798b661a590a3a273)) = box27686_26_gram2188_run32 := by decide +kernel

private theorem box27686_26_gram2188_run : box27686_26_gram2186_right.bind (run row27686Orientation.signs 60 0x429884a798b687a396a392a382a3a2738273a472a37287a182614231a6218621a3216321a9402130321086b942a721a798b661a590a3a273827381a2a3729671a051973150314031a6218621762132a0a94098409740213084a743a732a721a787a390a3a2738273817380739143a072a371537143717031) = box27686_26_gram2188_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x429884a798b687a396a392a382a3a2738273a472a37287a182614231a6218621a3216321a9402130321086b942a721a798b661a590a3a273827381a2a3729671a051973150314031a6218621762132a0a94098409740213084a743a732a721a787a390a3a2738273817380739143a072a371537143717031 box27686_26_gram2188_run0_eq (box27686_26_gram2188_run32_eq)

def box27686_26_gram2188 : Tree 12 := .close 60 0x429884a798b687a396a392a382a3a2738273a472a37287a182614231a6218621a3216321a9402130321086b942a721a798b661a590a3a273827381a2a3729671a051973150314031a6218621762132a0a94098409740213084a743a732a721a787a390a3a2738273817380739143a072a371537143717031
private theorem box27686_26_gram2188_checked : box27686_26_gram2188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2186_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2188_run (by decide +kernel)

def box27686_26_gram2186 : Tree 12 := .split 38 0x61a5a621a94061a590a32173a62132a0a94021a761a5a2732173a6536352a051503132a0a27352735073637287a180a15371a031403132a087a381a3a273a073a07275a1a471a37143717031 3 7 (61378247929926) box27686_26_gram2187 box27686_26_gram2188
private theorem box27686_26_gram2186_checked : box27686_26_gram2186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2182_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2186_run box27686_26_gram2186_left_eq box27686_26_gram2186_right_eq box27686_26_gram2187_checked box27686_26_gram2188_checked

def box27686_26_gram2182 : Tree 12 := .split 1 0x87a1 1 7 (-61474421511911) box27686_26_gram2183 box27686_26_gram2186
theorem box27686_26_gram2182_checked : box27686_26_gram2182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2170_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2182_run box27686_26_gram2182_left_eq box27686_26_gram2182_right_eq box27686_26_gram2183_checked box27686_26_gram2186_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
