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
private def box27686_29_gram2962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2908_right.bind (run row27686Orientation.signs 2 0xa273a351))).map Grid.toRows)
private def box27686_29_gram2962_run0 : Option (Grid 12) := box27686_29_gram2962_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2962_run0_eq : (box27686_29_gram2908_right.bind (run row27686Orientation.signs 2 0xa273a351)) = box27686_29_gram2962_run0 := by decide +kernel

private theorem box27686_29_gram2962_run : box27686_29_gram2908_right.bind (run row27686Orientation.signs 2 0xa273a351) = box27686_29_gram2962_run0 :=
  box27686_29_gram2962_run0_eq

private def box27686_29_gram2962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2962_run0 0 0 1 7 (-51388617415179) false).map Grid.toRows)
private def box27686_29_gram2962_left : Option (Grid 12) := box27686_29_gram2962_leftRows.map Grid.ofRows
private theorem box27686_29_gram2962_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2962_run0 0 0 1 7 (-51388617415179) false = box27686_29_gram2962_left := by decide +kernel

private def box27686_29_gram2962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2962_run0 0 0 1 7 (-51388617415179) true).map Grid.toRows)
private def box27686_29_gram2962_right : Option (Grid 12) := box27686_29_gram2962_rightRows.map Grid.ofRows
private theorem box27686_29_gram2962_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2962_run0 0 0 1 7 (-51388617415179) true = box27686_29_gram2962_right := by decide +kernel

private def box27686_29_gram2963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2962_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_29_gram2963_run0 : Option (Grid 12) := box27686_29_gram2963_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2963_run0_eq : (box27686_29_gram2962_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_29_gram2963_run0 := by decide +kernel

private theorem box27686_29_gram2963_run : box27686_29_gram2962_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_29_gram2963_run0 :=
  box27686_29_gram2963_run0_eq

private def box27686_29_gram2963_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2963_run0 0 0 3 7 (103608754035414) false).map Grid.toRows)
private def box27686_29_gram2963_left : Option (Grid 12) := box27686_29_gram2963_leftRows.map Grid.ofRows
private theorem box27686_29_gram2963_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2963_run0 0 0 3 7 (103608754035414) false = box27686_29_gram2963_left := by decide +kernel

private def box27686_29_gram2963_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2963_run0 0 0 3 7 (103608754035414) true).map Grid.toRows)
private def box27686_29_gram2963_right : Option (Grid 12) := box27686_29_gram2963_rightRows.map Grid.ofRows
private theorem box27686_29_gram2963_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2963_run0 0 0 3 7 (103608754035414) true = box27686_29_gram2963_right := by decide +kernel

private theorem box27686_29_gram2964_run : box27686_29_gram2963_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2963_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2963_left

private def box27686_29_gram2964_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2963_left 0 0 1 10 (153078703905422) false).map Grid.toRows)
private def box27686_29_gram2964_left : Option (Grid 12) := box27686_29_gram2964_leftRows.map Grid.ofRows
private theorem box27686_29_gram2964_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2963_left 0 0 1 10 (153078703905422) false = box27686_29_gram2964_left := by decide +kernel

private def box27686_29_gram2964_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2963_left 0 0 1 10 (153078703905422) true).map Grid.toRows)
private def box27686_29_gram2964_right : Option (Grid 12) := box27686_29_gram2964_rightRows.map Grid.ofRows
private theorem box27686_29_gram2964_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2963_left 0 0 1 10 (153078703905422) true = box27686_29_gram2964_right := by decide +kernel

private def box27686_29_gram2965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2964_left.bind (run row27686Orientation.signs 7 0x3210213032a7a3515073537175a1))).map Grid.toRows)
private def box27686_29_gram2965_run0 : Option (Grid 12) := box27686_29_gram2965_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2965_run0_eq : (box27686_29_gram2964_left.bind (run row27686Orientation.signs 7 0x3210213032a7a3515073537175a1)) = box27686_29_gram2965_run0 := by decide +kernel

private theorem box27686_29_gram2965_run : box27686_29_gram2964_left.bind (run row27686Orientation.signs 7 0x3210213032a7a3515073537175a1) = box27686_29_gram2965_run0 :=
  box27686_29_gram2965_run0_eq

private def box27686_29_gram2965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2965_run0 0 0 1 7 (-62419363790849) false).map Grid.toRows)
private def box27686_29_gram2965_left : Option (Grid 12) := box27686_29_gram2965_leftRows.map Grid.ofRows
private theorem box27686_29_gram2965_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2965_run0 0 0 1 7 (-62419363790849) false = box27686_29_gram2965_left := by decide +kernel

private def box27686_29_gram2965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2965_run0 0 0 1 7 (-62419363790849) true).map Grid.toRows)
private def box27686_29_gram2965_right : Option (Grid 12) := box27686_29_gram2965_rightRows.map Grid.ofRows
private theorem box27686_29_gram2965_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2965_run0 0 0 1 7 (-62419363790849) true = box27686_29_gram2965_right := by decide +kernel

private def box27686_29_gram2966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2965_left.bind (run row27686Orientation.signs 32 0x96b898b6967598438621762184a082a0213086b99675617582a38193807398439571a2714031762132a09840213084a732a787a3a27380739753954391436152a451a3514351a05154315031403132705230213043a732a7a37587a3a27352737653637254715371a351705195415031327032a7a37575a1a4715471a371537175317031))).map Grid.toRows)
private def box27686_29_gram2966_run0 : Option (Grid 12) := box27686_29_gram2966_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2966_run0_eq : (box27686_29_gram2965_left.bind (run row27686Orientation.signs 32 0x96b898b6967598438621762184a082a0213086b99675617582a38193807398439571a2714031762132a09840213084a732a787a3a27380739753954391436152a451a3514351a05154315031403132705230213043a732a7a37587a3a27352737653637254715371a351705195415031327032a7a37575a1a4715471a371537175317031)) = box27686_29_gram2966_run0 := by decide +kernel

private def box27686_29_gram2966_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2966_run0.bind (run row27686Orientation.signs 32 0x96b898b6967598438621762184a082a0213086b99675617582a38193807398439571a2714031762132a09840213084a732a787a3a27380739753954391436152a451a351))).map Grid.toRows)
private def box27686_29_gram2966_run32 : Option (Grid 12) := box27686_29_gram2966_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2966_run32_eq : (box27686_29_gram2966_run0.bind (run row27686Orientation.signs 32 0x96b898b6967598438621762184a082a0213086b99675617582a38193807398439571a2714031762132a09840213084a732a787a3a27380739753954391436152a451a351)) = box27686_29_gram2966_run32 := by decide +kernel

private def box27686_29_gram2966_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2966_run32.bind (run row27686Orientation.signs 2 0x96b898b6))).map Grid.toRows)
private def box27686_29_gram2966_run64 : Option (Grid 12) := box27686_29_gram2966_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2966_run64_eq : (box27686_29_gram2966_run32.bind (run row27686Orientation.signs 2 0x96b898b6)) = box27686_29_gram2966_run64 := by decide +kernel

private theorem box27686_29_gram2966_run : box27686_29_gram2965_left.bind (run row27686Orientation.signs 66 0x96b898b6967598438621762184a082a0213086b99675617582a38193807398439571a2714031762132a09840213084a732a787a3a27380739753954391436152a451a3514351a05154315031403132705230213043a732a7a37587a3a27352737653637254715371a351705195415031327032a7a37575a1a4715471a371537175317031) = box27686_29_gram2966_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x96b898b6967598438621762184a082a0213086b99675617582a38193807398439571a2714031762132a09840213084a732a787a3a27380739753954391436152a451a3514351a05154315031403132705230213043a732a7a37587a3a27352737653637254715371a351705195415031327032a7a37575a1a4715471a371537175317031 box27686_29_gram2966_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x96b898b6967598438621762184a082a0213086b99675617582a38193807398439571a2714031762132a09840213084a732a787a3a27380739753954391436152a451a351 box27686_29_gram2966_run32_eq (box27686_29_gram2966_run64_eq))

def box27686_29_gram2966 : Tree 12 := .close 66 0x96b898b6967598438621762184a082a0213086b99675617582a38193807398439571a2714031762132a09840213084a732a787a3a27380739753954391436152a451a3514351a05154315031403132705230213043a732a7a37587a3a27352737653637254715371a351705195415031327032a7a37575a1a4715471a371537175317031
private theorem box27686_29_gram2966_checked : box27686_29_gram2966.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2965_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2966_run (by decide +kernel)

private def box27686_29_gram2967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2965_right.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762161a5a62170a264726152a2714271523132702130527370a2a271a051503132702130537170514231503132702130632032a775a1a37143717031))).map Grid.toRows)
private def box27686_29_gram2967_run0 : Option (Grid 12) := box27686_29_gram2967_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2967_run0_eq : (box27686_29_gram2965_right.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762161a5a62170a264726152a2714271523132702130527370a2a271a051503132702130537170514231503132702130632032a775a1a37143717031)) = box27686_29_gram2967_run0 := by decide +kernel

private def box27686_29_gram2967_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2967_run0.bind (run row27686Orientation.signs 3 0x61a5a6717621))).map Grid.toRows)
private def box27686_29_gram2967_run32 : Option (Grid 12) := box27686_29_gram2967_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2967_run32_eq : (box27686_29_gram2967_run0.bind (run row27686Orientation.signs 3 0x61a5a6717621)) = box27686_29_gram2967_run32 := by decide +kernel

private theorem box27686_29_gram2967_run : box27686_29_gram2965_right.bind (run row27686Orientation.signs 35 0x61a5a671762161a5a671762161a5a62170a264726152a2714271523132702130527370a2a271a051503132702130537170514231503132702130632032a775a1a37143717031) = box27686_29_gram2967_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x61a5a671762161a5a671762161a5a62170a264726152a2714271523132702130527370a2a271a051503132702130537170514231503132702130632032a775a1a37143717031 box27686_29_gram2967_run0_eq (box27686_29_gram2967_run32_eq)

private def box27686_29_gram2967_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2967_run32 0 0 3 7 (97735383607242) false).map Grid.toRows)
private def box27686_29_gram2967_left : Option (Grid 12) := box27686_29_gram2967_leftRows.map Grid.ofRows
private theorem box27686_29_gram2967_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2967_run32 0 0 3 7 (97735383607242) false = box27686_29_gram2967_left := by decide +kernel

private def box27686_29_gram2967_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2967_run32 0 0 3 7 (97735383607242) true).map Grid.toRows)
private def box27686_29_gram2967_right : Option (Grid 12) := box27686_29_gram2967_rightRows.map Grid.ofRows
private theorem box27686_29_gram2967_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2967_run32 0 0 3 7 (97735383607242) true = box27686_29_gram2967_right := by decide +kernel

private def box27686_29_gram2968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2967_left.bind (run row27686Orientation.signs 32 0xb2818271b26182612130321021a781b6b276b17661a5b76487a382a3b493b193b7838673a273a372a67164716371a271762163212130321021a7b3a661a5637587a3a273a372a671a2713271a62176216321213032a721a761a5a2739143a372a671a371437176213270))).map Grid.toRows)
private def box27686_29_gram2968_run0 : Option (Grid 12) := box27686_29_gram2968_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2968_run0_eq : (box27686_29_gram2967_left.bind (run row27686Orientation.signs 32 0xb2818271b26182612130321021a781b6b276b17661a5b76487a382a3b493b193b7838673a273a372a67164716371a271762163212130321021a7b3a661a5637587a3a273a372a671a2713271a62176216321213032a721a761a5a2739143a372a671a371437176213270)) = box27686_29_gram2968_run0 := by decide +kernel

private def box27686_29_gram2968_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2968_run0.bind (run row27686Orientation.signs 21 0xb2818271b26182612130321021a781b6b276b17661a5b76487a382a3b493b193b7838673a273a372a671))).map Grid.toRows)
private def box27686_29_gram2968_run32 : Option (Grid 12) := box27686_29_gram2968_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2968_run32_eq : (box27686_29_gram2968_run0.bind (run row27686Orientation.signs 21 0xb2818271b26182612130321021a781b6b276b17661a5b76487a382a3b493b193b7838673a273a372a671)) = box27686_29_gram2968_run32 := by decide +kernel

private theorem box27686_29_gram2968_run : box27686_29_gram2967_left.bind (run row27686Orientation.signs 53 0xb2818271b26182612130321021a781b6b276b17661a5b76487a382a3b493b193b7838673a273a372a67164716371a271762163212130321021a7b3a661a5637587a3a273a372a671a2713271a62176216321213032a721a761a5a2739143a372a671a371437176213270) = box27686_29_gram2968_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xb2818271b26182612130321021a781b6b276b17661a5b76487a382a3b493b193b7838673a273a372a67164716371a271762163212130321021a7b3a661a5637587a3a273a372a671a2713271a62176216321213032a721a761a5a2739143a372a671a371437176213270 box27686_29_gram2968_run0_eq (box27686_29_gram2968_run32_eq)

def box27686_29_gram2968 : Tree 12 := .close 53 0xb2818271b26182612130321021a781b6b276b17661a5b76487a382a3b493b193b7838673a273a372a67164716371a271762163212130321021a7b3a661a5637587a3a273a372a671a2713271a62176216321213032a721a761a5a2739143a372a671a371437176213270
private theorem box27686_29_gram2968_checked : box27686_29_gram2968.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2967_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2968_run (by decide +kernel)

private def box27686_29_gram2969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2967_right.bind (run row27686Orientation.signs 15 0xa072a032a2515231a3212130321021a7a273a372a2713271213032a7a371))).map Grid.toRows)
private def box27686_29_gram2969_run0 : Option (Grid 12) := box27686_29_gram2969_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2969_run0_eq : (box27686_29_gram2967_right.bind (run row27686Orientation.signs 15 0xa072a032a2515231a3212130321021a7a273a372a2713271213032a7a371)) = box27686_29_gram2969_run0 := by decide +kernel

private theorem box27686_29_gram2969_run : box27686_29_gram2967_right.bind (run row27686Orientation.signs 15 0xa072a032a2515231a3212130321021a7a273a372a2713271213032a7a371) = box27686_29_gram2969_run0 :=
  box27686_29_gram2969_run0_eq

def box27686_29_gram2969 : Tree 12 := .close 15 0xa072a032a2515231a3212130321021a7a273a372a2713271213032a7a371
private theorem box27686_29_gram2969_checked : box27686_29_gram2969.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2967_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2969_run (by decide +kernel)

def box27686_29_gram2967 : Tree 12 := .split 35 0x61a5a671762161a5a671762161a5a62170a264726152a2714271523132702130527370a2a271a051503132702130537170514231503132702130632032a775a1a37143717031 3 7 (97735383607242) box27686_29_gram2968 box27686_29_gram2969
private theorem box27686_29_gram2967_checked : box27686_29_gram2967.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2965_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2967_run box27686_29_gram2967_left_eq box27686_29_gram2967_right_eq box27686_29_gram2968_checked box27686_29_gram2969_checked

def box27686_29_gram2965 : Tree 12 := .split 7 0x3210213032a7a3515073537175a1 1 7 (-62419363790849) box27686_29_gram2966 box27686_29_gram2967
private theorem box27686_29_gram2965_checked : box27686_29_gram2965.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2964_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2965_run box27686_29_gram2965_left_eq box27686_29_gram2965_right_eq box27686_29_gram2966_checked box27686_29_gram2967_checked

private def box27686_29_gram2970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2964_right.bind (run row27686Orientation.signs 18 0x32a732a0a27332a0a27332a032a7a273a351a0515031321050735371213032a775a1a351))).map Grid.toRows)
private def box27686_29_gram2970_run0 : Option (Grid 12) := box27686_29_gram2970_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2970_run0_eq : (box27686_29_gram2964_right.bind (run row27686Orientation.signs 18 0x32a732a0a27332a0a27332a032a7a273a351a0515031321050735371213032a775a1a351)) = box27686_29_gram2970_run0 := by decide +kernel

private theorem box27686_29_gram2970_run : box27686_29_gram2964_right.bind (run row27686Orientation.signs 18 0x32a732a0a27332a0a27332a032a7a273a351a0515031321050735371213032a775a1a351) = box27686_29_gram2970_run0 :=
  box27686_29_gram2970_run0_eq

private def box27686_29_gram2970_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2970_run0 0 0 1 7 (-62419363790849) false).map Grid.toRows)
private def box27686_29_gram2970_left : Option (Grid 12) := box27686_29_gram2970_leftRows.map Grid.ofRows
private theorem box27686_29_gram2970_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2970_run0 0 0 1 7 (-62419363790849) false = box27686_29_gram2970_left := by decide +kernel

private def box27686_29_gram2970_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2970_run0 0 0 1 7 (-62419363790849) true).map Grid.toRows)
private def box27686_29_gram2970_right : Option (Grid 12) := box27686_29_gram2970_rightRows.map Grid.ofRows
private theorem box27686_29_gram2970_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2970_run0 0 0 1 7 (-62419363790849) true = box27686_29_gram2970_right := by decide +kernel

private def box27686_29_gram2971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2970_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_29_gram2971_run0 : Option (Grid 12) := box27686_29_gram2971_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2971_run0_eq : (box27686_29_gram2970_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_29_gram2971_run0 := by decide +kernel

private theorem box27686_29_gram2971_run : box27686_29_gram2970_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_29_gram2971_run0 :=
  box27686_29_gram2971_run0_eq

def box27686_29_gram2971 : Tree 12 := .close 2 0x71a57531
private theorem box27686_29_gram2971_checked : box27686_29_gram2971.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2970_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2971_run (by decide +kernel)

private def box27686_29_gram2972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2970_right.bind (run row27686Orientation.signs 6 0x321032a721a7a371a2712130))).map Grid.toRows)
private def box27686_29_gram2972_run0 : Option (Grid 12) := box27686_29_gram2972_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2972_run0_eq : (box27686_29_gram2970_right.bind (run row27686Orientation.signs 6 0x321032a721a7a371a2712130)) = box27686_29_gram2972_run0 := by decide +kernel

private theorem box27686_29_gram2972_run : box27686_29_gram2970_right.bind (run row27686Orientation.signs 6 0x321032a721a7a371a2712130) = box27686_29_gram2972_run0 :=
  box27686_29_gram2972_run0_eq

def box27686_29_gram2972 : Tree 12 := .close 6 0x321032a721a7a371a2712130
private theorem box27686_29_gram2972_checked : box27686_29_gram2972.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2970_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2972_run (by decide +kernel)

def box27686_29_gram2970 : Tree 12 := .split 18 0x32a732a0a27332a0a27332a032a7a273a351a0515031321050735371213032a775a1a351 1 7 (-62419363790849) box27686_29_gram2971 box27686_29_gram2972
private theorem box27686_29_gram2970_checked : box27686_29_gram2970.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2964_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2970_run box27686_29_gram2970_left_eq box27686_29_gram2970_right_eq box27686_29_gram2971_checked box27686_29_gram2972_checked

def box27686_29_gram2964 : Tree 12 := .split 0 0x0 1 10 (153078703905422) box27686_29_gram2965 box27686_29_gram2970
private theorem box27686_29_gram2964_checked : box27686_29_gram2964.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2963_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2964_run box27686_29_gram2964_left_eq box27686_29_gram2964_right_eq box27686_29_gram2965_checked box27686_29_gram2970_checked

private def box27686_29_gram2973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2963_right.bind (run row27686Orientation.signs 3 0x5073a3717531))).map Grid.toRows)
private def box27686_29_gram2973_run0 : Option (Grid 12) := box27686_29_gram2973_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2973_run0_eq : (box27686_29_gram2963_right.bind (run row27686Orientation.signs 3 0x5073a3717531)) = box27686_29_gram2973_run0 := by decide +kernel

private theorem box27686_29_gram2973_run : box27686_29_gram2963_right.bind (run row27686Orientation.signs 3 0x5073a3717531) = box27686_29_gram2973_run0 :=
  box27686_29_gram2973_run0_eq

private def box27686_29_gram2973_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2973_run0 0 0 1 10 (153078703905422) false).map Grid.toRows)
private def box27686_29_gram2973_left : Option (Grid 12) := box27686_29_gram2973_leftRows.map Grid.ofRows
private theorem box27686_29_gram2973_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2973_run0 0 0 1 10 (153078703905422) false = box27686_29_gram2973_left := by decide +kernel

private def box27686_29_gram2973_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2973_run0 0 0 1 10 (153078703905422) true).map Grid.toRows)
private def box27686_29_gram2973_right : Option (Grid 12) := box27686_29_gram2973_rightRows.map Grid.ofRows
private theorem box27686_29_gram2973_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2973_run0 0 0 1 10 (153078703905422) true = box27686_29_gram2973_right := by decide +kernel

private def box27686_29_gram2974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2973_left.bind (run row27686Orientation.signs 15 0x32a032a7a2712130321032a7a351a0515031213032105371213032a775a1))).map Grid.toRows)
private def box27686_29_gram2974_run0 : Option (Grid 12) := box27686_29_gram2974_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2974_run0_eq : (box27686_29_gram2973_left.bind (run row27686Orientation.signs 15 0x32a032a7a2712130321032a7a351a0515031213032105371213032a775a1)) = box27686_29_gram2974_run0 := by decide +kernel

private theorem box27686_29_gram2974_run : box27686_29_gram2973_left.bind (run row27686Orientation.signs 15 0x32a032a7a2712130321032a7a351a0515031213032105371213032a775a1) = box27686_29_gram2974_run0 :=
  box27686_29_gram2974_run0_eq

private def box27686_29_gram2974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2974_run0 0 0 1 7 (-62419363790849) false).map Grid.toRows)
private def box27686_29_gram2974_left : Option (Grid 12) := box27686_29_gram2974_leftRows.map Grid.ofRows
private theorem box27686_29_gram2974_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2974_run0 0 0 1 7 (-62419363790849) false = box27686_29_gram2974_left := by decide +kernel

private def box27686_29_gram2974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2974_run0 0 0 1 7 (-62419363790849) true).map Grid.toRows)
private def box27686_29_gram2974_right : Option (Grid 12) := box27686_29_gram2974_rightRows.map Grid.ofRows
private theorem box27686_29_gram2974_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2974_run0 0 0 1 7 (-62419363790849) true = box27686_29_gram2974_right := by decide +kernel

private def box27686_29_gram2975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2974_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_29_gram2975_run0 : Option (Grid 12) := box27686_29_gram2975_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2975_run0_eq : (box27686_29_gram2974_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_29_gram2975_run0 := by decide +kernel

private theorem box27686_29_gram2975_run : box27686_29_gram2974_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_29_gram2975_run0 :=
  box27686_29_gram2975_run0_eq

def box27686_29_gram2975 : Tree 12 := .close 2 0xa7517531
private theorem box27686_29_gram2975_checked : box27686_29_gram2975.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2974_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2975_run (by decide +kernel)

private def box27686_29_gram2976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2974_right.bind (run row27686Orientation.signs 13 0xa072a032a271a251705152312130321032a721a775a1a2712130))).map Grid.toRows)
private def box27686_29_gram2976_run0 : Option (Grid 12) := box27686_29_gram2976_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2976_run0_eq : (box27686_29_gram2974_right.bind (run row27686Orientation.signs 13 0xa072a032a271a251705152312130321032a721a775a1a2712130)) = box27686_29_gram2976_run0 := by decide +kernel

private theorem box27686_29_gram2976_run : box27686_29_gram2974_right.bind (run row27686Orientation.signs 13 0xa072a032a271a251705152312130321032a721a775a1a2712130) = box27686_29_gram2976_run0 :=
  box27686_29_gram2976_run0_eq

def box27686_29_gram2976 : Tree 12 := .close 13 0xa072a032a271a251705152312130321032a721a775a1a2712130
private theorem box27686_29_gram2976_checked : box27686_29_gram2976.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2974_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2976_run (by decide +kernel)

def box27686_29_gram2974 : Tree 12 := .split 15 0x32a032a7a2712130321032a7a351a0515031213032105371213032a775a1 1 7 (-62419363790849) box27686_29_gram2975 box27686_29_gram2976
private theorem box27686_29_gram2974_checked : box27686_29_gram2974.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2973_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2974_run box27686_29_gram2974_left_eq box27686_29_gram2974_right_eq box27686_29_gram2975_checked box27686_29_gram2976_checked

private def box27686_29_gram2977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2973_right.bind (run row27686Orientation.signs 3 0xa751753171a5))).map Grid.toRows)
private def box27686_29_gram2977_run0 : Option (Grid 12) := box27686_29_gram2977_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2977_run0_eq : (box27686_29_gram2973_right.bind (run row27686Orientation.signs 3 0xa751753171a5)) = box27686_29_gram2977_run0 := by decide +kernel

private theorem box27686_29_gram2977_run : box27686_29_gram2973_right.bind (run row27686Orientation.signs 3 0xa751753171a5) = box27686_29_gram2977_run0 :=
  box27686_29_gram2977_run0_eq

def box27686_29_gram2977 : Tree 12 := .close 3 0xa751753171a5
private theorem box27686_29_gram2977_checked : box27686_29_gram2977.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2973_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2977_run (by decide +kernel)

def box27686_29_gram2973 : Tree 12 := .split 3 0x5073a3717531 1 10 (153078703905422) box27686_29_gram2974 box27686_29_gram2977
private theorem box27686_29_gram2973_checked : box27686_29_gram2973.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2963_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2973_run box27686_29_gram2973_left_eq box27686_29_gram2973_right_eq box27686_29_gram2974_checked box27686_29_gram2977_checked

def box27686_29_gram2963 : Tree 12 := .split 1 0x75a1 3 7 (103608754035414) box27686_29_gram2964 box27686_29_gram2973
private theorem box27686_29_gram2963_checked : box27686_29_gram2963.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2962_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2963_run box27686_29_gram2963_left_eq box27686_29_gram2963_right_eq box27686_29_gram2964_checked box27686_29_gram2973_checked

private def box27686_29_gram2978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2962_right.bind (run row27686Orientation.signs 8 0x21303210213032102130321032a7a371))).map Grid.toRows)
private def box27686_29_gram2978_run0 : Option (Grid 12) := box27686_29_gram2978_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2978_run0_eq : (box27686_29_gram2962_right.bind (run row27686Orientation.signs 8 0x21303210213032102130321032a7a371)) = box27686_29_gram2978_run0 := by decide +kernel

private theorem box27686_29_gram2978_run : box27686_29_gram2962_right.bind (run row27686Orientation.signs 8 0x21303210213032102130321032a7a371) = box27686_29_gram2978_run0 :=
  box27686_29_gram2978_run0_eq

private def box27686_29_gram2978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2978_run0 0 0 3 7 (103608754035414) false).map Grid.toRows)
private def box27686_29_gram2978_left : Option (Grid 12) := box27686_29_gram2978_leftRows.map Grid.ofRows
private theorem box27686_29_gram2978_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2978_run0 0 0 3 7 (103608754035414) false = box27686_29_gram2978_left := by decide +kernel

private def box27686_29_gram2978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2978_run0 0 0 3 7 (103608754035414) true).map Grid.toRows)
private def box27686_29_gram2978_right : Option (Grid 12) := box27686_29_gram2978_rightRows.map Grid.ofRows
private theorem box27686_29_gram2978_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2978_run0 0 0 3 7 (103608754035414) true = box27686_29_gram2978_right := by decide +kernel

private def box27686_29_gram2979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2978_left.bind (run row27686Orientation.signs 21 0x321032a721a7a273a372a3212130321021a7a273a37232712130321021a7a2733271213032a7a3713271))).map Grid.toRows)
private def box27686_29_gram2979_run0 : Option (Grid 12) := box27686_29_gram2979_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2979_run0_eq : (box27686_29_gram2978_left.bind (run row27686Orientation.signs 21 0x321032a721a7a273a372a3212130321021a7a273a37232712130321021a7a2733271213032a7a3713271)) = box27686_29_gram2979_run0 := by decide +kernel

private theorem box27686_29_gram2979_run : box27686_29_gram2978_left.bind (run row27686Orientation.signs 21 0x321032a721a7a273a372a3212130321021a7a273a37232712130321021a7a2733271213032a7a3713271) = box27686_29_gram2979_run0 :=
  box27686_29_gram2979_run0_eq

def box27686_29_gram2979 : Tree 12 := .close 21 0x321032a721a7a273a372a3212130321021a7a273a37232712130321021a7a2733271213032a7a3713271
private theorem box27686_29_gram2979_checked : box27686_29_gram2979.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2978_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2979_run (by decide +kernel)

private def box27686_29_gram2980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2978_right.bind (run row27686Orientation.signs 15 0x321021a7a273a3722130321021a7a273a372a2713271213032a7a273a371))).map Grid.toRows)
private def box27686_29_gram2980_run0 : Option (Grid 12) := box27686_29_gram2980_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2980_run0_eq : (box27686_29_gram2978_right.bind (run row27686Orientation.signs 15 0x321021a7a273a3722130321021a7a273a372a2713271213032a7a273a371)) = box27686_29_gram2980_run0 := by decide +kernel

private theorem box27686_29_gram2980_run : box27686_29_gram2978_right.bind (run row27686Orientation.signs 15 0x321021a7a273a3722130321021a7a273a372a2713271213032a7a273a371) = box27686_29_gram2980_run0 :=
  box27686_29_gram2980_run0_eq

def box27686_29_gram2980 : Tree 12 := .close 15 0x321021a7a273a3722130321021a7a273a372a2713271213032a7a273a371
private theorem box27686_29_gram2980_checked : box27686_29_gram2980.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2978_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2980_run (by decide +kernel)

def box27686_29_gram2978 : Tree 12 := .split 8 0x21303210213032102130321032a7a371 3 7 (103608754035414) box27686_29_gram2979 box27686_29_gram2980
private theorem box27686_29_gram2978_checked : box27686_29_gram2978.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2962_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2978_run box27686_29_gram2978_left_eq box27686_29_gram2978_right_eq box27686_29_gram2979_checked box27686_29_gram2980_checked

def box27686_29_gram2962 : Tree 12 := .split 2 0xa273a351 1 7 (-51388617415179) box27686_29_gram2963 box27686_29_gram2978
theorem box27686_29_gram2962_checked : box27686_29_gram2962.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2908_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2962_run box27686_29_gram2962_left_eq box27686_29_gram2962_right_eq box27686_29_gram2963_checked box27686_29_gram2978_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
