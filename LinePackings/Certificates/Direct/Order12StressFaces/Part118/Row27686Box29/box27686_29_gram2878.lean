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
private def box27686_29_gram2878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2852_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_29_gram2878_run0 : Option (Grid 12) := box27686_29_gram2878_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2878_run0_eq : (box27686_29_gram2852_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_29_gram2878_run0 := by decide +kernel

private theorem box27686_29_gram2878_run : box27686_29_gram2852_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_29_gram2878_run0 :=
  box27686_29_gram2878_run0_eq

private def box27686_29_gram2878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2878_run0 0 0 1 10 (153078703905422) false).map Grid.toRows)
private def box27686_29_gram2878_left : Option (Grid 12) := box27686_29_gram2878_leftRows.map Grid.ofRows
private theorem box27686_29_gram2878_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2878_run0 0 0 1 10 (153078703905422) false = box27686_29_gram2878_left := by decide +kernel

private def box27686_29_gram2878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2878_run0 0 0 1 10 (153078703905422) true).map Grid.toRows)
private def box27686_29_gram2878_right : Option (Grid 12) := box27686_29_gram2878_rightRows.map Grid.ofRows
private theorem box27686_29_gram2878_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2878_run0 0 0 1 10 (153078703905422) true = box27686_29_gram2878_right := by decide +kernel

private def box27686_29_gram2879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2878_left.bind (run row27686Orientation.signs 2 0x507375a1))).map Grid.toRows)
private def box27686_29_gram2879_run0 : Option (Grid 12) := box27686_29_gram2879_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2879_run0_eq : (box27686_29_gram2878_left.bind (run row27686Orientation.signs 2 0x507375a1)) = box27686_29_gram2879_run0 := by decide +kernel

private theorem box27686_29_gram2879_run : box27686_29_gram2878_left.bind (run row27686Orientation.signs 2 0x507375a1) = box27686_29_gram2879_run0 :=
  box27686_29_gram2879_run0_eq

private def box27686_29_gram2879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2879_run0 0 0 1 7 (-62419363790849) false).map Grid.toRows)
private def box27686_29_gram2879_left : Option (Grid 12) := box27686_29_gram2879_leftRows.map Grid.ofRows
private theorem box27686_29_gram2879_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2879_run0 0 0 1 7 (-62419363790849) false = box27686_29_gram2879_left := by decide +kernel

private def box27686_29_gram2879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2879_run0 0 0 1 7 (-62419363790849) true).map Grid.toRows)
private def box27686_29_gram2879_right : Option (Grid 12) := box27686_29_gram2879_rightRows.map Grid.ofRows
private theorem box27686_29_gram2879_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2879_run0 0 0 1 7 (-62419363790849) true = box27686_29_gram2879_right := by decide +kernel

private def box27686_29_gram2880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2879_left.bind (run row27686Orientation.signs 10 0x705132a77653637275a1a471a371537197317031))).map Grid.toRows)
private def box27686_29_gram2880_run0 : Option (Grid 12) := box27686_29_gram2880_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2880_run0_eq : (box27686_29_gram2879_left.bind (run row27686Orientation.signs 10 0x705132a77653637275a1a471a371537197317031)) = box27686_29_gram2880_run0 := by decide +kernel

private theorem box27686_29_gram2880_run : box27686_29_gram2879_left.bind (run row27686Orientation.signs 10 0x705132a77653637275a1a471a371537197317031) = box27686_29_gram2880_run0 :=
  box27686_29_gram2880_run0_eq

private def box27686_29_gram2880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2880_run0 0 0 3 7 (85988642750899) false).map Grid.toRows)
private def box27686_29_gram2880_left : Option (Grid 12) := box27686_29_gram2880_leftRows.map Grid.ofRows
private theorem box27686_29_gram2880_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2880_run0 0 0 3 7 (85988642750899) false = box27686_29_gram2880_left := by decide +kernel

private def box27686_29_gram2880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2880_run0 0 0 3 7 (85988642750899) true).map Grid.toRows)
private def box27686_29_gram2880_right : Option (Grid 12) := box27686_29_gram2880_rightRows.map Grid.ofRows
private theorem box27686_29_gram2880_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2880_run0 0 0 3 7 (85988642750899) true = box27686_29_gram2880_right := by decide +kernel

private def box27686_29_gram2881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2880_left.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762161a5a671762161a5a671762161a5a671762161a5a6216175762161a581937653a62198409740213061a5a2738073a65391439043635250314031327084a743a732a787a3a27352736372a371537170313270))).map Grid.toRows)
private def box27686_29_gram2881_run0 : Option (Grid 12) := box27686_29_gram2881_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2881_run0_eq : (box27686_29_gram2880_left.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762161a5a671762161a5a671762161a5a671762161a5a6216175762161a581937653a62198409740213061a5a2738073a65391439043635250314031327084a743a732a787a3a27352736372a371537170313270)) = box27686_29_gram2881_run0 := by decide +kernel

private def box27686_29_gram2881_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2881_run0.bind (run row27686Orientation.signs 15 0x61a5a671762161a5a671762161a5a671762161a5a671762161a5a6717621))).map Grid.toRows)
private def box27686_29_gram2881_run32 : Option (Grid 12) := box27686_29_gram2881_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2881_run32_eq : (box27686_29_gram2881_run0.bind (run row27686Orientation.signs 15 0x61a5a671762161a5a671762161a5a671762161a5a671762161a5a6717621)) = box27686_29_gram2881_run32 := by decide +kernel

private theorem box27686_29_gram2881_run : box27686_29_gram2880_left.bind (run row27686Orientation.signs 47 0x61a5a671762161a5a671762161a5a671762161a5a671762161a5a671762161a5a6216175762161a581937653a62198409740213061a5a2738073a65391439043635250314031327084a743a732a787a3a27352736372a371537170313270) = box27686_29_gram2881_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x61a5a671762161a5a671762161a5a671762161a5a671762161a5a671762161a5a6216175762161a581937653a62198409740213061a5a2738073a65391439043635250314031327084a743a732a787a3a27352736372a371537170313270 box27686_29_gram2881_run0_eq (box27686_29_gram2881_run32_eq)

private def box27686_29_gram2881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2881_run32 0 0 1 10 (147453632121714) false).map Grid.toRows)
private def box27686_29_gram2881_left : Option (Grid 12) := box27686_29_gram2881_leftRows.map Grid.ofRows
private theorem box27686_29_gram2881_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2881_run32 0 0 1 10 (147453632121714) false = box27686_29_gram2881_left := by decide +kernel

private def box27686_29_gram2881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2881_run32 0 0 1 10 (147453632121714) true).map Grid.toRows)
private def box27686_29_gram2881_right : Option (Grid 12) := box27686_29_gram2881_rightRows.map Grid.ofRows
private theorem box27686_29_gram2881_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2881_run32 0 0 1 10 (147453632121714) true = box27686_29_gram2881_right := by decide +kernel

private def box27686_29_gram2882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2881_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b68621984086b984a798b661a5819387a1a671967186219840974086b961a581938273807391439043a671967140317621984084a743a761a587a3a671a471a371))).map Grid.toRows)
private def box27686_29_gram2882_run0 : Option (Grid 12) := box27686_29_gram2882_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2882_run0_eq : (box27686_29_gram2881_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b68621984086b984a798b661a5819387a1a671967186219840974086b961a581938273807391439043a671967140317621984084a743a761a587a3a671a471a371)) = box27686_29_gram2882_run0 := by decide +kernel

private def box27686_29_gram2882_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2882_run0.bind (run row27686Orientation.signs 7 0xa283a273a382826186b996b898b6))).map Grid.toRows)
private def box27686_29_gram2882_run32 : Option (Grid 12) := box27686_29_gram2882_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2882_run32_eq : (box27686_29_gram2882_run0.bind (run row27686Orientation.signs 7 0xa283a273a382826186b996b898b6)) = box27686_29_gram2882_run32 := by decide +kernel

private theorem box27686_29_gram2882_run : box27686_29_gram2881_left.bind (run row27686Orientation.signs 39 0xa283a273a382826186b996b898b68621984086b984a798b661a5819387a1a671967186219840974086b961a581938273807391439043a671967140317621984084a743a761a587a3a671a471a371) = box27686_29_gram2882_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa283a273a382826186b996b898b68621984086b984a798b661a5819387a1a671967186219840974086b961a581938273807391439043a671967140317621984084a743a761a587a3a671a471a371 box27686_29_gram2882_run0_eq (box27686_29_gram2882_run32_eq)

def box27686_29_gram2882 : Tree 12 := .close 39 0xa283a273a382826186b996b898b68621984086b984a798b661a5819387a1a671967186219840974086b961a581938273807391439043a671967140317621984084a743a761a587a3a671a471a371
private theorem box27686_29_gram2882_checked : box27686_29_gram2882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2881_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2882_run (by decide +kernel)

private def box27686_29_gram2883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2881_right.bind (run row27686Orientation.signs 32 0x975395629671927197617621213096b898b661a592a3a2735273a67196718621762132a0a9409840213086b984a732a798b661a587a38193a2738273807387a1a6719671a351a051503186217621327098409740213086b961a581938273807391439043a6719671537170514031762132a09840213084a743a732a761a587a3a273807387a175a1a671a471a371a0517621))).map Grid.toRows)
private def box27686_29_gram2883_run0 : Option (Grid 12) := box27686_29_gram2883_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2883_run0_eq : (box27686_29_gram2881_right.bind (run row27686Orientation.signs 32 0x975395629671927197617621213096b898b661a592a3a2735273a67196718621762132a0a9409840213086b984a732a798b661a587a38193a2738273807387a1a6719671a351a051503186217621327098409740213086b961a581938273807391439043a6719671537170514031762132a09840213084a743a732a761a587a3a273807387a175a1a671a471a371a0517621)) = box27686_29_gram2883_run0 := by decide +kernel

private def box27686_29_gram2883_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2883_run0.bind (run row27686Orientation.signs 32 0x975395629671927197617621213096b898b661a592a3a2735273a67196718621762132a0a9409840213086b984a732a798b661a587a38193a2738273807387a1a6719671a351a05150318621762132709840))).map Grid.toRows)
private def box27686_29_gram2883_run32 : Option (Grid 12) := box27686_29_gram2883_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2883_run32_eq : (box27686_29_gram2883_run0.bind (run row27686Orientation.signs 32 0x975395629671927197617621213096b898b661a592a3a2735273a67196718621762132a0a9409840213086b984a732a798b661a587a38193a2738273807387a1a6719671a351a05150318621762132709840)) = box27686_29_gram2883_run32 := by decide +kernel

private def box27686_29_gram2883_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2883_run32.bind (run row27686Orientation.signs 9 0x975395629671927197617621213096b898b6))).map Grid.toRows)
private def box27686_29_gram2883_run64 : Option (Grid 12) := box27686_29_gram2883_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2883_run64_eq : (box27686_29_gram2883_run32.bind (run row27686Orientation.signs 9 0x975395629671927197617621213096b898b6)) = box27686_29_gram2883_run64 := by decide +kernel

private theorem box27686_29_gram2883_run : box27686_29_gram2881_right.bind (run row27686Orientation.signs 73 0x975395629671927197617621213096b898b661a592a3a2735273a67196718621762132a0a9409840213086b984a732a798b661a587a38193a2738273807387a1a6719671a351a051503186217621327098409740213086b961a581938273807391439043a6719671537170514031762132a09840213084a743a732a761a587a3a273807387a175a1a671a471a371a0517621) = box27686_29_gram2883_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x975395629671927197617621213096b898b661a592a3a2735273a67196718621762132a0a9409840213086b984a732a798b661a587a38193a2738273807387a1a6719671a351a051503186217621327098409740213086b961a581938273807391439043a6719671537170514031762132a09840213084a743a732a761a587a3a273807387a175a1a671a471a371a0517621 box27686_29_gram2883_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x975395629671927197617621213096b898b661a592a3a2735273a67196718621762132a0a9409840213086b984a732a798b661a587a38193a2738273807387a1a6719671a351a05150318621762132709840 box27686_29_gram2883_run32_eq (box27686_29_gram2883_run64_eq))

def box27686_29_gram2883 : Tree 12 := .close 73 0x975395629671927197617621213096b898b661a592a3a2735273a67196718621762132a0a9409840213086b984a732a798b661a587a38193a2738273807387a1a6719671a351a051503186217621327098409740213086b961a581938273807391439043a6719671537170514031762132a09840213084a743a732a761a587a3a273807387a175a1a671a471a371a0517621
private theorem box27686_29_gram2883_checked : box27686_29_gram2883.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2881_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2883_run (by decide +kernel)

def box27686_29_gram2881 : Tree 12 := .split 47 0x61a5a671762161a5a671762161a5a671762161a5a671762161a5a671762161a5a6216175762161a581937653a62198409740213061a5a2738073a65391439043635250314031327084a743a732a787a3a27352736372a371537170313270 1 10 (147453632121714) box27686_29_gram2882 box27686_29_gram2883
private theorem box27686_29_gram2881_checked : box27686_29_gram2881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2880_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2881_run box27686_29_gram2881_left_eq box27686_29_gram2881_right_eq box27686_29_gram2882_checked box27686_29_gram2883_checked

private def box27686_29_gram2884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2880_right.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762161a5a62161a5819391434031a621a94098409740213084a743a732a761a587a3a2738073a6536352a451a351a051543150314031327043a732a787a3a27352736372a37153717051753170313270))).map Grid.toRows)
private def box27686_29_gram2884_run0 : Option (Grid 12) := box27686_29_gram2884_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2884_run0_eq : (box27686_29_gram2880_right.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762161a5a62161a5819391434031a621a94098409740213084a743a732a761a587a3a2738073a6536352a451a351a051543150314031327043a732a787a3a27352736372a37153717051753170313270)) = box27686_29_gram2884_run0 := by decide +kernel

private def box27686_29_gram2884_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2884_run0.bind (run row27686Orientation.signs 13 0x61a5a671762161a5a671762161a5a62161a5819391434031a621))).map Grid.toRows)
private def box27686_29_gram2884_run32 : Option (Grid 12) := box27686_29_gram2884_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2884_run32_eq : (box27686_29_gram2884_run0.bind (run row27686Orientation.signs 13 0x61a5a671762161a5a671762161a5a62161a5819391434031a621)) = box27686_29_gram2884_run32 := by decide +kernel

private theorem box27686_29_gram2884_run : box27686_29_gram2880_right.bind (run row27686Orientation.signs 45 0x61a5a671762161a5a671762161a5a62161a5819391434031a621a94098409740213084a743a732a761a587a3a2738073a6536352a451a351a051543150314031327043a732a787a3a27352736372a37153717051753170313270) = box27686_29_gram2884_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x61a5a671762161a5a671762161a5a62161a5819391434031a621a94098409740213084a743a732a761a587a3a2738073a6536352a451a351a051543150314031327043a732a787a3a27352736372a37153717051753170313270 box27686_29_gram2884_run0_eq (box27686_29_gram2884_run32_eq)

private def box27686_29_gram2884_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2884_run32 0 0 1 10 (147453632121714) false).map Grid.toRows)
private def box27686_29_gram2884_left : Option (Grid 12) := box27686_29_gram2884_leftRows.map Grid.ofRows
private theorem box27686_29_gram2884_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2884_run32 0 0 1 10 (147453632121714) false = box27686_29_gram2884_left := by decide +kernel

private def box27686_29_gram2884_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2884_run32 0 0 1 10 (147453632121714) true).map Grid.toRows)
private def box27686_29_gram2884_right : Option (Grid 12) := box27686_29_gram2884_rightRows.map Grid.ofRows
private theorem box27686_29_gram2884_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2884_run32 0 0 1 10 (147453632121714) true = box27686_29_gram2884_right := by decide +kernel

private def box27686_29_gram2885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2884_left.bind (run row27686Orientation.signs 32 0x807370828072826182a0213086b996b832a798b661a587a38193a2739143a6719671a3518621762198a082a03270a9409740213086b943a798b661a58193a273807391439043a67196715371a4517051543140318621762182a032a09840213086b984a743a732a761a587a3a27375a1a6719671a471a371a351a0517621))).map Grid.toRows)
private def box27686_29_gram2885_run0 : Option (Grid 12) := box27686_29_gram2885_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2885_run0_eq : (box27686_29_gram2884_left.bind (run row27686Orientation.signs 32 0x807370828072826182a0213086b996b832a798b661a587a38193a2739143a6719671a3518621762198a082a03270a9409740213086b943a798b661a58193a273807391439043a67196715371a4517051543140318621762182a032a09840213086b984a743a732a761a587a3a27375a1a6719671a471a371a351a0517621)) = box27686_29_gram2885_run0 := by decide +kernel

private def box27686_29_gram2885_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2885_run0.bind (run row27686Orientation.signs 31 0x807370828072826182a0213086b996b832a798b661a587a38193a2739143a6719671a3518621762198a082a03270a9409740213086b943a798b661a58193))).map Grid.toRows)
private def box27686_29_gram2885_run32 : Option (Grid 12) := box27686_29_gram2885_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2885_run32_eq : (box27686_29_gram2885_run0.bind (run row27686Orientation.signs 31 0x807370828072826182a0213086b996b832a798b661a587a38193a2739143a6719671a3518621762198a082a03270a9409740213086b943a798b661a58193)) = box27686_29_gram2885_run32 := by decide +kernel

private theorem box27686_29_gram2885_run : box27686_29_gram2884_left.bind (run row27686Orientation.signs 63 0x807370828072826182a0213086b996b832a798b661a587a38193a2739143a6719671a3518621762198a082a03270a9409740213086b943a798b661a58193a273807391439043a67196715371a4517051543140318621762182a032a09840213086b984a743a732a761a587a3a27375a1a6719671a471a371a351a0517621) = box27686_29_gram2885_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x807370828072826182a0213086b996b832a798b661a587a38193a2739143a6719671a3518621762198a082a03270a9409740213086b943a798b661a58193a273807391439043a67196715371a4517051543140318621762182a032a09840213086b984a743a732a761a587a3a27375a1a6719671a471a371a351a0517621 box27686_29_gram2885_run0_eq (box27686_29_gram2885_run32_eq)

def box27686_29_gram2885 : Tree 12 := .close 63 0x807370828072826182a0213086b996b832a798b661a587a38193a2739143a6719671a3518621762198a082a03270a9409740213086b943a798b661a58193a273807391439043a67196715371a4517051543140318621762182a032a09840213086b984a743a732a761a587a3a27375a1a6719671a471a371a351a0517621
private theorem box27686_29_gram2885_checked : box27686_29_gram2885.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2884_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2885_run (by decide +kernel)

private def box27686_29_gram2886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2884_right.bind (run row27686Orientation.signs 32 0x10a881b6b1a661a5ba93b1939143a67186217621213043a7b3a661a56375819382739143ba92a372a671a2719231a6217621632132a0a9409840213084a743a732a7b29661a587a392a390a3a273807387a175a1a6719671a471a451a351a051))).map Grid.toRows)
private def box27686_29_gram2886_run0 : Option (Grid 12) := box27686_29_gram2886_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2886_run0_eq : (box27686_29_gram2884_right.bind (run row27686Orientation.signs 32 0x10a881b6b1a661a5ba93b1939143a67186217621213043a7b3a661a56375819382739143ba92a372a671a2719231a6217621632132a0a9409840213084a743a732a7b29661a587a392a390a3a273807387a175a1a6719671a471a451a351a051)) = box27686_29_gram2886_run0 := by decide +kernel

private def box27686_29_gram2886_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2886_run0.bind (run row27686Orientation.signs 16 0x10a881b6b1a661a5ba93b1939143a67186217621213043a7b3a661a563758193))).map Grid.toRows)
private def box27686_29_gram2886_run32 : Option (Grid 12) := box27686_29_gram2886_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2886_run32_eq : (box27686_29_gram2886_run0.bind (run row27686Orientation.signs 16 0x10a881b6b1a661a5ba93b1939143a67186217621213043a7b3a661a563758193)) = box27686_29_gram2886_run32 := by decide +kernel

private theorem box27686_29_gram2886_run : box27686_29_gram2884_right.bind (run row27686Orientation.signs 48 0x10a881b6b1a661a5ba93b1939143a67186217621213043a7b3a661a56375819382739143ba92a372a671a2719231a6217621632132a0a9409840213084a743a732a7b29661a587a392a390a3a273807387a175a1a6719671a471a451a351a051) = box27686_29_gram2886_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x10a881b6b1a661a5ba93b1939143a67186217621213043a7b3a661a56375819382739143ba92a372a671a2719231a6217621632132a0a9409840213084a743a732a7b29661a587a392a390a3a273807387a175a1a6719671a471a451a351a051 box27686_29_gram2886_run0_eq (box27686_29_gram2886_run32_eq)

def box27686_29_gram2886 : Tree 12 := .close 48 0x10a881b6b1a661a5ba93b1939143a67186217621213043a7b3a661a56375819382739143ba92a372a671a2719231a6217621632132a0a9409840213084a743a732a7b29661a587a392a390a3a273807387a175a1a6719671a471a451a351a051
private theorem box27686_29_gram2886_checked : box27686_29_gram2886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2884_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2886_run (by decide +kernel)

def box27686_29_gram2884 : Tree 12 := .split 45 0x61a5a671762161a5a671762161a5a62161a5819391434031a621a94098409740213084a743a732a761a587a3a2738073a6536352a451a351a051543150314031327043a732a787a3a27352736372a37153717051753170313270 1 10 (147453632121714) box27686_29_gram2885 box27686_29_gram2886
private theorem box27686_29_gram2884_checked : box27686_29_gram2884.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2880_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2884_run box27686_29_gram2884_left_eq box27686_29_gram2884_right_eq box27686_29_gram2885_checked box27686_29_gram2886_checked

def box27686_29_gram2880 : Tree 12 := .split 10 0x705132a77653637275a1a471a371537197317031 3 7 (85988642750899) box27686_29_gram2881 box27686_29_gram2884
private theorem box27686_29_gram2880_checked : box27686_29_gram2880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2879_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2880_run box27686_29_gram2880_left_eq box27686_29_gram2880_right_eq box27686_29_gram2881_checked box27686_29_gram2884_checked

private def box27686_29_gram2887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2879_right.bind (run row27686Orientation.signs 5 0x32a775a15471a3717031))).map Grid.toRows)
private def box27686_29_gram2887_run0 : Option (Grid 12) := box27686_29_gram2887_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2887_run0_eq : (box27686_29_gram2879_right.bind (run row27686Orientation.signs 5 0x32a775a15471a3717031)) = box27686_29_gram2887_run0 := by decide +kernel

private theorem box27686_29_gram2887_run : box27686_29_gram2879_right.bind (run row27686Orientation.signs 5 0x32a775a15471a3717031) = box27686_29_gram2887_run0 :=
  box27686_29_gram2887_run0_eq

private def box27686_29_gram2887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2887_run0 0 0 3 7 (85988642750899) false).map Grid.toRows)
private def box27686_29_gram2887_left : Option (Grid 12) := box27686_29_gram2887_leftRows.map Grid.ofRows
private theorem box27686_29_gram2887_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2887_run0 0 0 3 7 (85988642750899) false = box27686_29_gram2887_left := by decide +kernel

private def box27686_29_gram2887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2887_run0 0 0 3 7 (85988642750899) true).map Grid.toRows)
private def box27686_29_gram2887_right : Option (Grid 12) := box27686_29_gram2887_rightRows.map Grid.ofRows
private theorem box27686_29_gram2887_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2887_run0 0 0 3 7 (85988642750899) true = box27686_29_gram2887_right := by decide +kernel

private def box27686_29_gram2888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2887_left.bind (run row27686Orientation.signs 21 0x61a56451a62161757621213076536352615250313270213032a7a27352736372a072a371537170313270))).map Grid.toRows)
private def box27686_29_gram2888_run0 : Option (Grid 12) := box27686_29_gram2888_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2888_run0_eq : (box27686_29_gram2887_left.bind (run row27686Orientation.signs 21 0x61a56451a62161757621213076536352615250313270213032a7a27352736372a072a371537170313270)) = box27686_29_gram2888_run0 := by decide +kernel

private theorem box27686_29_gram2888_run : box27686_29_gram2887_left.bind (run row27686Orientation.signs 21 0x61a56451a62161757621213076536352615250313270213032a7a27352736372a072a371537170313270) = box27686_29_gram2888_run0 :=
  box27686_29_gram2888_run0_eq

private def box27686_29_gram2888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2888_run0 0 0 1 10 (147453632121714) false).map Grid.toRows)
private def box27686_29_gram2888_left : Option (Grid 12) := box27686_29_gram2888_leftRows.map Grid.ofRows
private theorem box27686_29_gram2888_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2888_run0 0 0 1 10 (147453632121714) false = box27686_29_gram2888_left := by decide +kernel

private def box27686_29_gram2888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2888_run0 0 0 1 10 (147453632121714) true).map Grid.toRows)
private def box27686_29_gram2888_right : Option (Grid 12) := box27686_29_gram2888_rightRows.map Grid.ofRows
private theorem box27686_29_gram2888_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2888_run0 0 0 1 10 (147453632121714) true = box27686_29_gram2888_right := by decide +kernel

private def box27686_29_gram2889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2888_left.bind (run row27686Orientation.signs 32 0x81b6b176b193b783b764b364b493b3a6b39898b6ba92b162a671967164716371a62186217621213086b921a798b6b29661a592a3a2738273a6719671862176213270a9409840974086b998b661a5807370a2a6719671a051973150318621762198409740213061a5827380739143a67153714031762132a084a743a721a761a587a3a27387a175a1a671a471a371a0517621))).map Grid.toRows)
private def box27686_29_gram2889_run0 : Option (Grid 12) := box27686_29_gram2889_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2889_run0_eq : (box27686_29_gram2888_left.bind (run row27686Orientation.signs 32 0x81b6b176b193b783b764b364b493b3a6b39898b6ba92b162a671967164716371a62186217621213086b921a798b6b29661a592a3a2738273a6719671862176213270a9409840974086b998b661a5807370a2a6719671a051973150318621762198409740213061a5827380739143a67153714031762132a084a743a721a761a587a3a27387a175a1a671a471a371a0517621)) = box27686_29_gram2889_run0 := by decide +kernel

private def box27686_29_gram2889_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2889_run0.bind (run row27686Orientation.signs 32 0x81b6b176b193b783b764b364b493b3a6b39898b6ba92b162a671967164716371a62186217621213086b921a798b6b29661a592a3a2738273a6719671862176213270a9409840974086b998b661a5807370a2))).map Grid.toRows)
private def box27686_29_gram2889_run32 : Option (Grid 12) := box27686_29_gram2889_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2889_run32_eq : (box27686_29_gram2889_run0.bind (run row27686Orientation.signs 32 0x81b6b176b193b783b764b364b493b3a6b39898b6ba92b162a671967164716371a62186217621213086b921a798b6b29661a592a3a2738273a6719671862176213270a9409840974086b998b661a5807370a2)) = box27686_29_gram2889_run32 := by decide +kernel

private def box27686_29_gram2889_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2889_run32.bind (run row27686Orientation.signs 9 0x81b6b176b193b783b764b364b493b3a6b398))).map Grid.toRows)
private def box27686_29_gram2889_run64 : Option (Grid 12) := box27686_29_gram2889_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2889_run64_eq : (box27686_29_gram2889_run32.bind (run row27686Orientation.signs 9 0x81b6b176b193b783b764b364b493b3a6b398)) = box27686_29_gram2889_run64 := by decide +kernel

private theorem box27686_29_gram2889_run : box27686_29_gram2888_left.bind (run row27686Orientation.signs 73 0x81b6b176b193b783b764b364b493b3a6b39898b6ba92b162a671967164716371a62186217621213086b921a798b6b29661a592a3a2738273a6719671862176213270a9409840974086b998b661a5807370a2a6719671a051973150318621762198409740213061a5827380739143a67153714031762132a084a743a721a761a587a3a27387a175a1a671a471a371a0517621) = box27686_29_gram2889_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x81b6b176b193b783b764b364b493b3a6b39898b6ba92b162a671967164716371a62186217621213086b921a798b6b29661a592a3a2738273a6719671862176213270a9409840974086b998b661a5807370a2a6719671a051973150318621762198409740213061a5827380739143a67153714031762132a084a743a721a761a587a3a27387a175a1a671a471a371a0517621 box27686_29_gram2889_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x81b6b176b193b783b764b364b493b3a6b39898b6ba92b162a671967164716371a62186217621213086b921a798b6b29661a592a3a2738273a6719671862176213270a9409840974086b998b661a5807370a2 box27686_29_gram2889_run32_eq (box27686_29_gram2889_run64_eq))

def box27686_29_gram2889 : Tree 12 := .close 73 0x81b6b176b193b783b764b364b493b3a6b39898b6ba92b162a671967164716371a62186217621213086b921a798b6b29661a592a3a2738273a6719671862176213270a9409840974086b998b661a5807370a2a6719671a051973150318621762198409740213061a5827380739143a67153714031762132a084a743a721a761a587a3a27387a175a1a671a471a371a0517621
private theorem box27686_29_gram2889_checked : box27686_29_gram2889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2888_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2889_run (by decide +kernel)

private def box27686_29_gram2890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2888_right.bind (run row27686Orientation.signs 12 0x10a3a372321021a7a273a3722130321032a721a7a273a371))).map Grid.toRows)
private def box27686_29_gram2890_run0 : Option (Grid 12) := box27686_29_gram2890_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2890_run0_eq : (box27686_29_gram2888_right.bind (run row27686Orientation.signs 12 0x10a3a372321021a7a273a3722130321032a721a7a273a371)) = box27686_29_gram2890_run0 := by decide +kernel

private theorem box27686_29_gram2890_run : box27686_29_gram2888_right.bind (run row27686Orientation.signs 12 0x10a3a372321021a7a273a3722130321032a721a7a273a371) = box27686_29_gram2890_run0 :=
  box27686_29_gram2890_run0_eq

def box27686_29_gram2890 : Tree 12 := .close 12 0x10a3a372321021a7a273a3722130321032a721a7a273a371
private theorem box27686_29_gram2890_checked : box27686_29_gram2890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2888_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2890_run (by decide +kernel)

def box27686_29_gram2888 : Tree 12 := .split 21 0x61a56451a62161757621213076536352615250313270213032a7a27352736372a072a371537170313270 1 10 (147453632121714) box27686_29_gram2889 box27686_29_gram2890
private theorem box27686_29_gram2888_checked : box27686_29_gram2888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2887_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2888_run box27686_29_gram2888_left_eq box27686_29_gram2888_right_eq box27686_29_gram2889_checked box27686_29_gram2890_checked

private def box27686_29_gram2891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2887_right.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762161a5a671762161a5a621213021a761a5a273a65364536472a3726352a2714231503163213270213032a7a27352736372a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram2891_run0 : Option (Grid 12) := box27686_29_gram2891_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2891_run0_eq : (box27686_29_gram2887_right.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762161a5a671762161a5a621213021a761a5a273a65364536472a3726352a2714231503163213270213032a7a27352736372a3715371437170313270)) = box27686_29_gram2891_run0 := by decide +kernel

private def box27686_29_gram2891_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2891_run0.bind (run row27686Orientation.signs 3 0x61a5a6717621))).map Grid.toRows)
private def box27686_29_gram2891_run32 : Option (Grid 12) := box27686_29_gram2891_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2891_run32_eq : (box27686_29_gram2891_run0.bind (run row27686Orientation.signs 3 0x61a5a6717621)) = box27686_29_gram2891_run32 := by decide +kernel

private theorem box27686_29_gram2891_run : box27686_29_gram2887_right.bind (run row27686Orientation.signs 35 0x61a5a671762161a5a671762161a5a671762161a5a621213021a761a5a273a65364536472a3726352a2714231503163213270213032a7a27352736372a3715371437170313270) = box27686_29_gram2891_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x61a5a671762161a5a671762161a5a671762161a5a621213021a761a5a273a65364536472a3726352a2714231503163213270213032a7a27352736372a3715371437170313270 box27686_29_gram2891_run0_eq (box27686_29_gram2891_run32_eq)

private def box27686_29_gram2891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2891_run32 0 0 1 10 (147453632121714) false).map Grid.toRows)
private def box27686_29_gram2891_left : Option (Grid 12) := box27686_29_gram2891_leftRows.map Grid.ofRows
private theorem box27686_29_gram2891_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2891_run32 0 0 1 10 (147453632121714) false = box27686_29_gram2891_left := by decide +kernel

private def box27686_29_gram2891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2891_run32 0 0 1 10 (147453632121714) true).map Grid.toRows)
private def box27686_29_gram2891_right : Option (Grid 12) := box27686_29_gram2891_rightRows.map Grid.ofRows
private theorem box27686_29_gram2891_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2891_run32 0 0 1 10 (147453632121714) true = box27686_29_gram2891_right := by decide +kernel

private def box27686_29_gram2892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2891_left.bind (run row27686Orientation.signs 32 0x81b6b17661a5b193b783a671a62186217621213021a761a5b364b493a27382739143a6716471637176216321327043a721a7b3a661a5637587a3a27370a275a1a671a471a371a051a62176216321))).map Grid.toRows)
private def box27686_29_gram2892_run0 : Option (Grid 12) := box27686_29_gram2892_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2892_run0_eq : (box27686_29_gram2891_left.bind (run row27686Orientation.signs 32 0x81b6b17661a5b193b783a671a62186217621213021a761a5b364b493a27382739143a6716471637176216321327043a721a7b3a661a5637587a3a27370a275a1a671a471a371a051a62176216321)) = box27686_29_gram2892_run0 := by decide +kernel

private def box27686_29_gram2892_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2892_run0.bind (run row27686Orientation.signs 7 0x81b6b17661a5b193b783a671a621))).map Grid.toRows)
private def box27686_29_gram2892_run32 : Option (Grid 12) := box27686_29_gram2892_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2892_run32_eq : (box27686_29_gram2892_run0.bind (run row27686Orientation.signs 7 0x81b6b17661a5b193b783a671a621)) = box27686_29_gram2892_run32 := by decide +kernel

private theorem box27686_29_gram2892_run : box27686_29_gram2891_left.bind (run row27686Orientation.signs 39 0x81b6b17661a5b193b783a671a62186217621213021a761a5b364b493a27382739143a6716471637176216321327043a721a7b3a661a5637587a3a27370a275a1a671a471a371a051a62176216321) = box27686_29_gram2892_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x81b6b17661a5b193b783a671a62186217621213021a761a5b364b493a27382739143a6716471637176216321327043a721a7b3a661a5637587a3a27370a275a1a671a471a371a051a62176216321 box27686_29_gram2892_run0_eq (box27686_29_gram2892_run32_eq)

def box27686_29_gram2892 : Tree 12 := .close 39 0x81b6b17661a5b193b783a671a62186217621213021a761a5b364b493a27382739143a6716471637176216321327043a721a7b3a661a5637587a3a27370a275a1a671a471a371a051a62176216321
private theorem box27686_29_gram2892_checked : box27686_29_gram2892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2891_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2892_run (by decide +kernel)

private def box27686_29_gram2893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2891_right.bind (run row27686Orientation.signs 29 0x81b6b1a661a5ba93b193ba83a67386739143a372a32163214321a9402130321042a732a721a7b3a661a587a3a273a671a471a3716371a051a621))).map Grid.toRows)
private def box27686_29_gram2893_run0 : Option (Grid 12) := box27686_29_gram2893_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2893_run0_eq : (box27686_29_gram2891_right.bind (run row27686Orientation.signs 29 0x81b6b1a661a5ba93b193ba83a67386739143a372a32163214321a9402130321042a732a721a7b3a661a587a3a273a671a471a3716371a051a621)) = box27686_29_gram2893_run0 := by decide +kernel

private theorem box27686_29_gram2893_run : box27686_29_gram2891_right.bind (run row27686Orientation.signs 29 0x81b6b1a661a5ba93b193ba83a67386739143a372a32163214321a9402130321042a732a721a7b3a661a587a3a273a671a471a3716371a051a621) = box27686_29_gram2893_run0 :=
  box27686_29_gram2893_run0_eq

def box27686_29_gram2893 : Tree 12 := .close 29 0x81b6b1a661a5ba93b193ba83a67386739143a372a32163214321a9402130321042a732a721a7b3a661a587a3a273a671a471a3716371a051a621
private theorem box27686_29_gram2893_checked : box27686_29_gram2893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2891_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2893_run (by decide +kernel)

def box27686_29_gram2891 : Tree 12 := .split 35 0x61a5a671762161a5a671762161a5a671762161a5a621213021a761a5a273a65364536472a3726352a2714231503163213270213032a7a27352736372a3715371437170313270 1 10 (147453632121714) box27686_29_gram2892 box27686_29_gram2893
private theorem box27686_29_gram2891_checked : box27686_29_gram2891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2887_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2891_run box27686_29_gram2891_left_eq box27686_29_gram2891_right_eq box27686_29_gram2892_checked box27686_29_gram2893_checked

def box27686_29_gram2887 : Tree 12 := .split 5 0x32a775a15471a3717031 3 7 (85988642750899) box27686_29_gram2888 box27686_29_gram2891
private theorem box27686_29_gram2887_checked : box27686_29_gram2887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2879_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2887_run box27686_29_gram2887_left_eq box27686_29_gram2887_right_eq box27686_29_gram2888_checked box27686_29_gram2891_checked

def box27686_29_gram2879 : Tree 12 := .split 2 0x507375a1 1 7 (-62419363790849) box27686_29_gram2880 box27686_29_gram2887
private theorem box27686_29_gram2879_checked : box27686_29_gram2879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2878_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2879_run box27686_29_gram2879_left_eq box27686_29_gram2879_right_eq box27686_29_gram2880_checked box27686_29_gram2887_checked

private theorem box27686_29_gram2894_run : box27686_29_gram2878_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2878_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2878_right

private def box27686_29_gram2894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2878_right 0 0 1 7 (-62419363790849) false).map Grid.toRows)
private def box27686_29_gram2894_left : Option (Grid 12) := box27686_29_gram2894_leftRows.map Grid.ofRows
private theorem box27686_29_gram2894_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2878_right 0 0 1 7 (-62419363790849) false = box27686_29_gram2894_left := by decide +kernel

private def box27686_29_gram2894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2878_right 0 0 1 7 (-62419363790849) true).map Grid.toRows)
private def box27686_29_gram2894_right : Option (Grid 12) := box27686_29_gram2894_rightRows.map Grid.ofRows
private theorem box27686_29_gram2894_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2878_right 0 0 1 7 (-62419363790849) true = box27686_29_gram2894_right := by decide +kernel

private def box27686_29_gram2895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2894_left.bind (run row27686Orientation.signs 32 0x61a5a671762132a0213061a5a273a671762132a0213061a5a273a671762132a0213032a761a5a273a62132a0213061a5a62161a5a273a62132a0a940213032a761a5a27364724271a351a0515371423140313270213043a732a7a273a0735073637275a1a471a3717031))).map Grid.toRows)
private def box27686_29_gram2895_run0 : Option (Grid 12) := box27686_29_gram2895_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2895_run0_eq : (box27686_29_gram2894_left.bind (run row27686Orientation.signs 32 0x61a5a671762132a0213061a5a273a671762132a0213061a5a273a671762132a0213032a761a5a273a62132a0213061a5a62161a5a273a62132a0a940213032a761a5a27364724271a351a0515371423140313270213043a732a7a273a0735073637275a1a471a3717031)) = box27686_29_gram2895_run0 := by decide +kernel

private def box27686_29_gram2895_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2895_run0.bind (run row27686Orientation.signs 21 0x61a5a671762132a0213061a5a273a671762132a0213061a5a273a671762132a0213032a761a5a273a621))).map Grid.toRows)
private def box27686_29_gram2895_run32 : Option (Grid 12) := box27686_29_gram2895_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2895_run32_eq : (box27686_29_gram2895_run0.bind (run row27686Orientation.signs 21 0x61a5a671762132a0213061a5a273a671762132a0213061a5a273a671762132a0213032a761a5a273a621)) = box27686_29_gram2895_run32 := by decide +kernel

private theorem box27686_29_gram2895_run : box27686_29_gram2894_left.bind (run row27686Orientation.signs 53 0x61a5a671762132a0213061a5a273a671762132a0213061a5a273a671762132a0213032a761a5a273a62132a0213061a5a62161a5a273a62132a0a940213032a761a5a27364724271a351a0515371423140313270213043a732a7a273a0735073637275a1a471a3717031) = box27686_29_gram2895_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x61a5a671762132a0213061a5a273a671762132a0213061a5a273a671762132a0213032a761a5a273a62132a0213061a5a62161a5a273a62132a0a940213032a761a5a27364724271a351a0515371423140313270213043a732a7a273a0735073637275a1a471a3717031 box27686_29_gram2895_run0_eq (box27686_29_gram2895_run32_eq)

private def box27686_29_gram2895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2895_run32 0 0 3 7 (85988642750899) false).map Grid.toRows)
private def box27686_29_gram2895_left : Option (Grid 12) := box27686_29_gram2895_leftRows.map Grid.ofRows
private theorem box27686_29_gram2895_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2895_run32 0 0 3 7 (85988642750899) false = box27686_29_gram2895_left := by decide +kernel

private def box27686_29_gram2895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2895_run32 0 0 3 7 (85988642750899) true).map Grid.toRows)
private def box27686_29_gram2895_right : Option (Grid 12) := box27686_29_gram2895_rightRows.map Grid.ofRows
private theorem box27686_29_gram2895_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2895_run32 0 0 3 7 (85988642750899) true = box27686_29_gram2895_right := by decide +kernel

private def box27686_29_gram2896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2895_left.bind (run row27686Orientation.signs 32 0x81b6b193b3a2ba92b162b281b2618621b176b193a2738273914381a2b162b761b26132a0b7a843a7b296b764b36487a392a3ba93b493b193a27382736471a3519631b3a6637587a39143a67153714371a621762163212130))).map Grid.toRows)
private def box27686_29_gram2896_run0 : Option (Grid 12) := box27686_29_gram2896_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2896_run0_eq : (box27686_29_gram2895_left.bind (run row27686Orientation.signs 32 0x81b6b193b3a2ba92b162b281b2618621b176b193a2738273914381a2b162b761b26132a0b7a843a7b296b764b36487a392a3ba93b493b193a27382736471a3519631b3a6637587a39143a67153714371a621762163212130)) = box27686_29_gram2896_run0 := by decide +kernel

private def box27686_29_gram2896_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2896_run0.bind (run row27686Orientation.signs 12 0x81b6b193b3a2ba92b162b281b2618621b176b193a2738273))).map Grid.toRows)
private def box27686_29_gram2896_run32 : Option (Grid 12) := box27686_29_gram2896_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2896_run32_eq : (box27686_29_gram2896_run0.bind (run row27686Orientation.signs 12 0x81b6b193b3a2ba92b162b281b2618621b176b193a2738273)) = box27686_29_gram2896_run32 := by decide +kernel

private theorem box27686_29_gram2896_run : box27686_29_gram2895_left.bind (run row27686Orientation.signs 44 0x81b6b193b3a2ba92b162b281b2618621b176b193a2738273914381a2b162b761b26132a0b7a843a7b296b764b36487a392a3ba93b493b193a27382736471a3519631b3a6637587a39143a67153714371a621762163212130) = box27686_29_gram2896_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x81b6b193b3a2ba92b162b281b2618621b176b193a2738273914381a2b162b761b26132a0b7a843a7b296b764b36487a392a3ba93b493b193a27382736471a3519631b3a6637587a39143a67153714371a621762163212130 box27686_29_gram2896_run0_eq (box27686_29_gram2896_run32_eq)

def box27686_29_gram2896 : Tree 12 := .close 44 0x81b6b193b3a2ba92b162b281b2618621b176b193a2738273914381a2b162b761b26132a0b7a843a7b296b764b36487a392a3ba93b493b193a27382736471a3519631b3a6637587a39143a67153714371a621762163212130
private theorem box27686_29_gram2896_checked : box27686_29_gram2896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2895_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2896_run (by decide +kernel)

private def box27686_29_gram2897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2895_right.bind (run row27686Orientation.signs 32 0x81b6b17661a581a3b19386739143a671b761762163212130b7a843a732a7b3a661a56375b76487a3ba93b493b193a6539143a6716471a35176216321213032a7b3a66375637153717531a621))).map Grid.toRows)
private def box27686_29_gram2897_run0 : Option (Grid 12) := box27686_29_gram2897_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2897_run0_eq : (box27686_29_gram2895_right.bind (run row27686Orientation.signs 32 0x81b6b17661a581a3b19386739143a671b761762163212130b7a843a732a7b3a661a56375b76487a3ba93b493b193a6539143a6716471a35176216321213032a7b3a66375637153717531a621)) = box27686_29_gram2897_run0 := by decide +kernel

private def box27686_29_gram2897_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2897_run0.bind (run row27686Orientation.signs 6 0x81b6b17661a581a3b1938673))).map Grid.toRows)
private def box27686_29_gram2897_run32 : Option (Grid 12) := box27686_29_gram2897_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2897_run32_eq : (box27686_29_gram2897_run0.bind (run row27686Orientation.signs 6 0x81b6b17661a581a3b1938673)) = box27686_29_gram2897_run32 := by decide +kernel

private theorem box27686_29_gram2897_run : box27686_29_gram2895_right.bind (run row27686Orientation.signs 38 0x81b6b17661a581a3b19386739143a671b761762163212130b7a843a732a7b3a661a56375b76487a3ba93b493b193a6539143a6716471a35176216321213032a7b3a66375637153717531a621) = box27686_29_gram2897_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x81b6b17661a581a3b19386739143a671b761762163212130b7a843a732a7b3a661a56375b76487a3ba93b493b193a6539143a6716471a35176216321213032a7b3a66375637153717531a621 box27686_29_gram2897_run0_eq (box27686_29_gram2897_run32_eq)

def box27686_29_gram2897 : Tree 12 := .close 38 0x81b6b17661a581a3b19386739143a671b761762163212130b7a843a732a7b3a661a56375b76487a3ba93b493b193a6539143a6716471a35176216321213032a7b3a66375637153717531a621
private theorem box27686_29_gram2897_checked : box27686_29_gram2897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2895_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2897_run (by decide +kernel)

def box27686_29_gram2895 : Tree 12 := .split 53 0x61a5a671762132a0213061a5a273a671762132a0213061a5a273a671762132a0213032a761a5a273a62132a0213061a5a62161a5a273a62132a0a940213032a761a5a27364724271a351a0515371423140313270213043a732a7a273a0735073637275a1a471a3717031 3 7 (85988642750899) box27686_29_gram2896 box27686_29_gram2897
private theorem box27686_29_gram2895_checked : box27686_29_gram2895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2894_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2895_run box27686_29_gram2895_left_eq box27686_29_gram2895_right_eq box27686_29_gram2896_checked box27686_29_gram2897_checked

private def box27686_29_gram2898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2894_right.bind (run row27686Orientation.signs 14 0x321021a7a273a3212130321021a7a2733270213032a7a273a3717031))).map Grid.toRows)
private def box27686_29_gram2898_run0 : Option (Grid 12) := box27686_29_gram2898_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2898_run0_eq : (box27686_29_gram2894_right.bind (run row27686Orientation.signs 14 0x321021a7a273a3212130321021a7a2733270213032a7a273a3717031)) = box27686_29_gram2898_run0 := by decide +kernel

private theorem box27686_29_gram2898_run : box27686_29_gram2894_right.bind (run row27686Orientation.signs 14 0x321021a7a273a3212130321021a7a2733270213032a7a273a3717031) = box27686_29_gram2898_run0 :=
  box27686_29_gram2898_run0_eq

def box27686_29_gram2898 : Tree 12 := .close 14 0x321021a7a273a3212130321021a7a2733270213032a7a273a3717031
private theorem box27686_29_gram2898_checked : box27686_29_gram2898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2894_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2898_run (by decide +kernel)

def box27686_29_gram2894 : Tree 12 := .split 0 0x0 1 7 (-62419363790849) box27686_29_gram2895 box27686_29_gram2898
private theorem box27686_29_gram2894_checked : box27686_29_gram2894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2878_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2894_run box27686_29_gram2894_left_eq box27686_29_gram2894_right_eq box27686_29_gram2895_checked box27686_29_gram2898_checked

def box27686_29_gram2878 : Tree 12 := .split 3 0x923032707031 1 10 (153078703905422) box27686_29_gram2879 box27686_29_gram2894
theorem box27686_29_gram2878_checked : box27686_29_gram2878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2852_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2878_run box27686_29_gram2878_left_eq box27686_29_gram2878_right_eq box27686_29_gram2879_checked box27686_29_gram2894_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
