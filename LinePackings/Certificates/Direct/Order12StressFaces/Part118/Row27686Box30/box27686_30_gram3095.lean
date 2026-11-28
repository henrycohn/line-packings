module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_30_gram3095_run : box27686_30_gram3065_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram3065_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram3065_right

private def box27686_30_gram3095_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3065_right 0 0 3 7 (103929748701853) false).map Grid.toRows)
private def box27686_30_gram3095_left : Option (Grid 12) := box27686_30_gram3095_leftRows.map Grid.ofRows
private theorem box27686_30_gram3095_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3065_right 0 0 3 7 (103929748701853) false = box27686_30_gram3095_left := by decide +kernel

private def box27686_30_gram3095_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3065_right 0 0 3 7 (103929748701853) true).map Grid.toRows)
private def box27686_30_gram3095_right : Option (Grid 12) := box27686_30_gram3095_rightRows.map Grid.ofRows
private theorem box27686_30_gram3095_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3065_right 0 0 3 7 (103929748701853) true = box27686_30_gram3095_right := by decide +kernel

private def box27686_30_gram3096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3095_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_30_gram3096_run0 : Option (Grid 12) := box27686_30_gram3096_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3096_run0_eq : (box27686_30_gram3095_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_30_gram3096_run0 := by decide +kernel

private theorem box27686_30_gram3096_run : box27686_30_gram3095_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_30_gram3096_run0 :=
  box27686_30_gram3096_run0_eq

private def box27686_30_gram3096_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3096_run0 0 0 1 10 (130922616308685) false).map Grid.toRows)
private def box27686_30_gram3096_left : Option (Grid 12) := box27686_30_gram3096_leftRows.map Grid.ofRows
private theorem box27686_30_gram3096_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3096_run0 0 0 1 10 (130922616308685) false = box27686_30_gram3096_left := by decide +kernel

private def box27686_30_gram3096_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3096_run0 0 0 1 10 (130922616308685) true).map Grid.toRows)
private def box27686_30_gram3096_right : Option (Grid 12) := box27686_30_gram3096_rightRows.map Grid.ofRows
private theorem box27686_30_gram3096_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3096_run0 0 0 1 10 (130922616308685) true = box27686_30_gram3096_right := by decide +kernel

private def box27686_30_gram3097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3096_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_30_gram3097_run0 : Option (Grid 12) := box27686_30_gram3097_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3097_run0_eq : (box27686_30_gram3096_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_30_gram3097_run0 := by decide +kernel

private theorem box27686_30_gram3097_run : box27686_30_gram3096_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_30_gram3097_run0 :=
  box27686_30_gram3097_run0_eq

private def box27686_30_gram3097_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3097_run0 0 0 1 7 (-40828986136859) false).map Grid.toRows)
private def box27686_30_gram3097_left : Option (Grid 12) := box27686_30_gram3097_leftRows.map Grid.ofRows
private theorem box27686_30_gram3097_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3097_run0 0 0 1 7 (-40828986136859) false = box27686_30_gram3097_left := by decide +kernel

private def box27686_30_gram3097_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3097_run0 0 0 1 7 (-40828986136859) true).map Grid.toRows)
private def box27686_30_gram3097_right : Option (Grid 12) := box27686_30_gram3097_rightRows.map Grid.ofRows
private theorem box27686_30_gram3097_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3097_run0 0 0 1 7 (-40828986136859) true = box27686_30_gram3097_right := by decide +kernel

private def box27686_30_gram3098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3097_left.bind (run row27686Orientation.signs 6 0x547143a775a1a471a3717031))).map Grid.toRows)
private def box27686_30_gram3098_run0 : Option (Grid 12) := box27686_30_gram3098_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3098_run0_eq : (box27686_30_gram3097_left.bind (run row27686Orientation.signs 6 0x547143a775a1a471a3717031)) = box27686_30_gram3098_run0 := by decide +kernel

private theorem box27686_30_gram3098_run : box27686_30_gram3097_left.bind (run row27686Orientation.signs 6 0x547143a775a1a471a3717031) = box27686_30_gram3098_run0 :=
  box27686_30_gram3098_run0_eq

private def box27686_30_gram3098_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3098_run0 0 0 3 7 (98063949202180) false).map Grid.toRows)
private def box27686_30_gram3098_left : Option (Grid 12) := box27686_30_gram3098_leftRows.map Grid.ofRows
private theorem box27686_30_gram3098_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3098_run0 0 0 3 7 (98063949202180) false = box27686_30_gram3098_left := by decide +kernel

private def box27686_30_gram3098_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3098_run0 0 0 3 7 (98063949202180) true).map Grid.toRows)
private def box27686_30_gram3098_right : Option (Grid 12) := box27686_30_gram3098_rightRows.map Grid.ofRows
private theorem box27686_30_gram3098_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3098_run0 0 0 3 7 (98063949202180) true = box27686_30_gram3098_right := by decide +kernel

private def box27686_30_gram3099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3098_left.bind (run row27686Orientation.signs 13 0x63722130327032a7765391436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram3099_run0 : Option (Grid 12) := box27686_30_gram3099_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3099_run0_eq : (box27686_30_gram3098_left.bind (run row27686Orientation.signs 13 0x63722130327032a7765391436372a072a3715371437170313270)) = box27686_30_gram3099_run0 := by decide +kernel

private theorem box27686_30_gram3099_run : box27686_30_gram3098_left.bind (run row27686Orientation.signs 13 0x63722130327032a7765391436372a072a3715371437170313270) = box27686_30_gram3099_run0 :=
  box27686_30_gram3099_run0_eq

private def box27686_30_gram3099_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3099_run0 0 0 1 10 (125308936066736) false).map Grid.toRows)
private def box27686_30_gram3099_left : Option (Grid 12) := box27686_30_gram3099_leftRows.map Grid.ofRows
private theorem box27686_30_gram3099_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3099_run0 0 0 1 10 (125308936066736) false = box27686_30_gram3099_left := by decide +kernel

private def box27686_30_gram3099_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3099_run0 0 0 1 10 (125308936066736) true).map Grid.toRows)
private def box27686_30_gram3099_right : Option (Grid 12) := box27686_30_gram3099_rightRows.map Grid.ofRows
private theorem box27686_30_gram3099_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3099_run0 0 0 1 10 (125308936066736) true = box27686_30_gram3099_right := by decide +kernel

private def box27686_30_gram3100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3099_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b69675617598a3867195717621a94098406175762184a0974061a58493827380739753a65376539143635253719541403143a787a35273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram3100_run0 : Option (Grid 12) := box27686_30_gram3100_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3100_run0_eq : (box27686_30_gram3099_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b69675617598a3867195717621a94098406175762184a0974061a58493827380739753a65376539143635253719541403143a787a35273a07375a154a1a471a371)) = box27686_30_gram3100_run0 := by decide +kernel

private def box27686_30_gram3100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3100_run0.bind (run row27686Orientation.signs 6 0x81628132826186b996b898b6))).map Grid.toRows)
private def box27686_30_gram3100_run32 : Option (Grid 12) := box27686_30_gram3100_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3100_run32_eq : (box27686_30_gram3100_run0.bind (run row27686Orientation.signs 6 0x81628132826186b996b898b6)) = box27686_30_gram3100_run32 := by decide +kernel

private theorem box27686_30_gram3100_run : box27686_30_gram3099_left.bind (run row27686Orientation.signs 38 0x81628132826186b996b898b69675617598a3867195717621a94098406175762184a0974061a58493827380739753a65376539143635253719541403143a787a35273a07375a154a1a471a371) = box27686_30_gram3100_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x81628132826186b996b898b69675617598a3867195717621a94098406175762184a0974061a58493827380739753a65376539143635253719541403143a787a35273a07375a154a1a471a371 box27686_30_gram3100_run0_eq (box27686_30_gram3100_run32_eq)

def box27686_30_gram3100 : Tree 12 := .close 38 0x81628132826186b996b898b69675617598a3867195717621a94098406175762184a0974061a58493827380739753a65376539143635253719541403143a787a35273a07375a154a1a471a371
private theorem box27686_30_gram3100_checked : box27686_30_gram3100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3099_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3100_run (by decide +kernel)

private def box27686_30_gram3101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3099_right.bind (run row27686Orientation.signs 32 0x826186b996b898b696756175867195717621984097406175762184a021a761a58493a273827380739753a653635252a195414031213043a732a787a35273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram3101_run0 : Option (Grid 12) := box27686_30_gram3101_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3101_run0_eq : (box27686_30_gram3099_right.bind (run row27686Orientation.signs 32 0x826186b996b898b696756175867195717621984097406175762184a021a761a58493a273827380739753a653635252a195414031213043a732a787a35273a07375a154a1a471a371)) = box27686_30_gram3101_run0 := by decide +kernel

private def box27686_30_gram3101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3101_run0.bind (run row27686Orientation.signs 4 0x826186b996b898b6))).map Grid.toRows)
private def box27686_30_gram3101_run32 : Option (Grid 12) := box27686_30_gram3101_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3101_run32_eq : (box27686_30_gram3101_run0.bind (run row27686Orientation.signs 4 0x826186b996b898b6)) = box27686_30_gram3101_run32 := by decide +kernel

private theorem box27686_30_gram3101_run : box27686_30_gram3099_right.bind (run row27686Orientation.signs 36 0x826186b996b898b696756175867195717621984097406175762184a021a761a58493a273827380739753a653635252a195414031213043a732a787a35273a07375a154a1a471a371) = box27686_30_gram3101_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x826186b996b898b696756175867195717621984097406175762184a021a761a58493a273827380739753a653635252a195414031213043a732a787a35273a07375a154a1a471a371 box27686_30_gram3101_run0_eq (box27686_30_gram3101_run32_eq)

def box27686_30_gram3101 : Tree 12 := .close 36 0x826186b996b898b696756175867195717621984097406175762184a021a761a58493a273827380739753a653635252a195414031213043a732a787a35273a07375a154a1a471a371
private theorem box27686_30_gram3101_checked : box27686_30_gram3101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3099_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3101_run (by decide +kernel)

def box27686_30_gram3099 : Tree 12 := .split 13 0x63722130327032a7765391436372a072a3715371437170313270 1 10 (125308936066736) box27686_30_gram3100 box27686_30_gram3101
private theorem box27686_30_gram3099_checked : box27686_30_gram3099.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3098_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3099_run box27686_30_gram3099_left_eq box27686_30_gram3099_right_eq box27686_30_gram3100_checked box27686_30_gram3101_checked

private def box27686_30_gram3102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3098_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b696718671762186b996b8967561758621762161757621984076536352615252a1957184a09740213063208273527380739541403160213270213084a732a787a3a0739143a0726072a37153714371973170313270))).map Grid.toRows)
private def box27686_30_gram3102_run0 : Option (Grid 12) := box27686_30_gram3102_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3102_run0_eq : (box27686_30_gram3098_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b696718671762186b996b8967561758621762161757621984076536352615252a1957184a09740213063208273527380739541403160213270213084a732a787a3a0739143a0726072a37153714371973170313270)) = box27686_30_gram3102_run0 := by decide +kernel

private def box27686_30_gram3102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3102_run0.bind (run row27686Orientation.signs 16 0x81628132826186b996b898b696718671762186b996b896756175862176216175))).map Grid.toRows)
private def box27686_30_gram3102_run32 : Option (Grid 12) := box27686_30_gram3102_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3102_run32_eq : (box27686_30_gram3102_run0.bind (run row27686Orientation.signs 16 0x81628132826186b996b898b696718671762186b996b896756175862176216175)) = box27686_30_gram3102_run32 := by decide +kernel

private theorem box27686_30_gram3102_run : box27686_30_gram3098_right.bind (run row27686Orientation.signs 48 0x81628132826186b996b898b696718671762186b996b8967561758621762161757621984076536352615252a1957184a09740213063208273527380739541403160213270213084a732a787a3a0739143a0726072a37153714371973170313270) = box27686_30_gram3102_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x81628132826186b996b898b696718671762186b996b8967561758621762161757621984076536352615252a1957184a09740213063208273527380739541403160213270213084a732a787a3a0739143a0726072a37153714371973170313270 box27686_30_gram3102_run0_eq (box27686_30_gram3102_run32_eq)

def box27686_30_gram3102 : Tree 12 := .close 48 0x81628132826186b996b898b696718671762186b996b8967561758621762161757621984076536352615252a1957184a09740213063208273527380739541403160213270213084a732a787a3a0739143a0726072a37153714371973170313270
private theorem box27686_30_gram3102_checked : box27686_30_gram3102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3098_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3102_run (by decide +kernel)

def box27686_30_gram3098 : Tree 12 := .split 6 0x547143a775a1a471a3717031 3 7 (98063949202180) box27686_30_gram3099 box27686_30_gram3102
private theorem box27686_30_gram3098_checked : box27686_30_gram3098.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3097_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3098_run box27686_30_gram3098_left_eq box27686_30_gram3098_right_eq box27686_30_gram3099_checked box27686_30_gram3102_checked

private def box27686_30_gram3103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3097_right.bind (run row27686Orientation.signs 8 0x327032a7507375a1a4715471a3717031))).map Grid.toRows)
private def box27686_30_gram3103_run0 : Option (Grid 12) := box27686_30_gram3103_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3103_run0_eq : (box27686_30_gram3097_right.bind (run row27686Orientation.signs 8 0x327032a7507375a1a4715471a3717031)) = box27686_30_gram3103_run0 := by decide +kernel

private theorem box27686_30_gram3103_run : box27686_30_gram3097_right.bind (run row27686Orientation.signs 8 0x327032a7507375a1a4715471a3717031) = box27686_30_gram3103_run0 :=
  box27686_30_gram3103_run0_eq

private def box27686_30_gram3103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3103_run0 0 0 3 7 (98063949202180) false).map Grid.toRows)
private def box27686_30_gram3103_left : Option (Grid 12) := box27686_30_gram3103_leftRows.map Grid.ofRows
private theorem box27686_30_gram3103_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3103_run0 0 0 3 7 (98063949202180) false = box27686_30_gram3103_left := by decide +kernel

private def box27686_30_gram3103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3103_run0 0 0 3 7 (98063949202180) true).map Grid.toRows)
private def box27686_30_gram3103_right : Option (Grid 12) := box27686_30_gram3103_rightRows.map Grid.ofRows
private theorem box27686_30_gram3103_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3103_run0 0 0 3 7 (98063949202180) true = box27686_30_gram3103_right := by decide +kernel

private def box27686_30_gram3104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3103_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762198a0a94097402130321021a7617587a3a2738173a07380739753a37287a1a2714051954176212130321021a761a587a3a273a653914363525271503132a021306320321043a732a721a7a2735273a0737653a0726072a3715371703121306320))).map Grid.toRows)
private def box27686_30_gram3104_run0 : Option (Grid 12) := box27686_30_gram3104_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3104_run0_eq : (box27686_30_gram3103_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762198a0a94097402130321021a7617587a3a2738173a07380739753a37287a1a2714051954176212130321021a761a587a3a273a653914363525271503132a021306320321043a732a721a7a2735273a0737653a0726072a3715371703121306320)) = box27686_30_gram3104_run0 := by decide +kernel

private def box27686_30_gram3104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3104_run0.bind (run row27686Orientation.signs 22 0x86b996b898b696758671762198a0a94097402130321021a7617587a3a2738173a07380739753a37287a1a271))).map Grid.toRows)
private def box27686_30_gram3104_run32 : Option (Grid 12) := box27686_30_gram3104_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3104_run32_eq : (box27686_30_gram3104_run0.bind (run row27686Orientation.signs 22 0x86b996b898b696758671762198a0a94097402130321021a7617587a3a2738173a07380739753a37287a1a271)) = box27686_30_gram3104_run32 := by decide +kernel

private theorem box27686_30_gram3104_run : box27686_30_gram3103_left.bind (run row27686Orientation.signs 54 0x86b996b898b696758671762198a0a94097402130321021a7617587a3a2738173a07380739753a37287a1a2714051954176212130321021a761a587a3a273a653914363525271503132a021306320321043a732a721a7a2735273a0737653a0726072a3715371703121306320) = box27686_30_gram3104_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x86b996b898b696758671762198a0a94097402130321021a7617587a3a2738173a07380739753a37287a1a2714051954176212130321021a761a587a3a273a653914363525271503132a021306320321043a732a721a7a2735273a0737653a0726072a3715371703121306320 box27686_30_gram3104_run0_eq (box27686_30_gram3104_run32_eq)

def box27686_30_gram3104 : Tree 12 := .close 54 0x86b996b898b696758671762198a0a94097402130321021a7617587a3a2738173a07380739753a37287a1a2714051954176212130321021a761a587a3a273a653914363525271503132a021306320321043a732a721a7a2735273a0737653a0726072a3715371703121306320
private theorem box27686_30_gram3104_checked : box27686_30_gram3104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3103_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3104_run (by decide +kernel)

private def box27686_30_gram3105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3103_right.bind (run row27686Orientation.signs 18 0x21a7a273a372a3212130321021a7a273a372a27132712130321032a721a7a273a3712130))).map Grid.toRows)
private def box27686_30_gram3105_run0 : Option (Grid 12) := box27686_30_gram3105_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3105_run0_eq : (box27686_30_gram3103_right.bind (run row27686Orientation.signs 18 0x21a7a273a372a3212130321021a7a273a372a27132712130321032a721a7a273a3712130)) = box27686_30_gram3105_run0 := by decide +kernel

private theorem box27686_30_gram3105_run : box27686_30_gram3103_right.bind (run row27686Orientation.signs 18 0x21a7a273a372a3212130321021a7a273a372a27132712130321032a721a7a273a3712130) = box27686_30_gram3105_run0 :=
  box27686_30_gram3105_run0_eq

def box27686_30_gram3105 : Tree 12 := .close 18 0x21a7a273a372a3212130321021a7a273a372a27132712130321032a721a7a273a3712130
private theorem box27686_30_gram3105_checked : box27686_30_gram3105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3103_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3105_run (by decide +kernel)

def box27686_30_gram3103 : Tree 12 := .split 8 0x327032a7507375a1a4715471a3717031 3 7 (98063949202180) box27686_30_gram3104 box27686_30_gram3105
private theorem box27686_30_gram3103_checked : box27686_30_gram3103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3097_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3103_run box27686_30_gram3103_left_eq box27686_30_gram3103_right_eq box27686_30_gram3104_checked box27686_30_gram3105_checked

def box27686_30_gram3097 : Tree 12 := .split 1 0x54a1 1 7 (-40828986136859) box27686_30_gram3098 box27686_30_gram3103
private theorem box27686_30_gram3097_checked : box27686_30_gram3097.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3096_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3097_run box27686_30_gram3097_left_eq box27686_30_gram3097_right_eq box27686_30_gram3098_checked box27686_30_gram3103_checked

private def box27686_30_gram3106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3096_right.bind (run row27686Orientation.signs 7 0x2130327043a732a7a273a471a371))).map Grid.toRows)
private def box27686_30_gram3106_run0 : Option (Grid 12) := box27686_30_gram3106_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3106_run0_eq : (box27686_30_gram3096_right.bind (run row27686Orientation.signs 7 0x2130327043a732a7a273a471a371)) = box27686_30_gram3106_run0 := by decide +kernel

private theorem box27686_30_gram3106_run : box27686_30_gram3096_right.bind (run row27686Orientation.signs 7 0x2130327043a732a7a273a471a371) = box27686_30_gram3106_run0 :=
  box27686_30_gram3106_run0_eq

private def box27686_30_gram3106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3106_run0 0 0 1 7 (-40828986136859) false).map Grid.toRows)
private def box27686_30_gram3106_left : Option (Grid 12) := box27686_30_gram3106_leftRows.map Grid.ofRows
private theorem box27686_30_gram3106_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3106_run0 0 0 1 7 (-40828986136859) false = box27686_30_gram3106_left := by decide +kernel

private def box27686_30_gram3106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3106_run0 0 0 1 7 (-40828986136859) true).map Grid.toRows)
private def box27686_30_gram3106_right : Option (Grid 12) := box27686_30_gram3106_rightRows.map Grid.ofRows
private theorem box27686_30_gram3106_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3106_run0 0 0 1 7 (-40828986136859) true = box27686_30_gram3106_right := by decide +kernel

private def box27686_30_gram3107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3106_left.bind (run row27686Orientation.signs 32 0x61a5a67176216175762161a5a62121a761a5a6216152a2715271213021a7a271327021a776a270a26372a271a051954150312130527354715371327032a79143504375a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram3107_run0 : Option (Grid 12) := box27686_30_gram3107_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3107_run0_eq : (box27686_30_gram3106_left.bind (run row27686Orientation.signs 32 0x61a5a67176216175762161a5a62121a761a5a6216152a2715271213021a7a271327021a776a270a26372a271a051954150312130527354715371327032a79143504375a1a471a37143717031)) = box27686_30_gram3107_run0 := by decide +kernel

private def box27686_30_gram3107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3107_run0.bind (run row27686Orientation.signs 6 0x61a5a67176216175762161a5))).map Grid.toRows)
private def box27686_30_gram3107_run32 : Option (Grid 12) := box27686_30_gram3107_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3107_run32_eq : (box27686_30_gram3107_run0.bind (run row27686Orientation.signs 6 0x61a5a67176216175762161a5)) = box27686_30_gram3107_run32 := by decide +kernel

private theorem box27686_30_gram3107_run : box27686_30_gram3106_left.bind (run row27686Orientation.signs 38 0x61a5a67176216175762161a5a62121a761a5a6216152a2715271213021a7a271327021a776a270a26372a271a051954150312130527354715371327032a79143504375a1a471a37143717031) = box27686_30_gram3107_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x61a5a67176216175762161a5a62121a761a5a6216152a2715271213021a7a271327021a776a270a26372a271a051954150312130527354715371327032a79143504375a1a471a37143717031 box27686_30_gram3107_run0_eq (box27686_30_gram3107_run32_eq)

private def box27686_30_gram3107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3107_run32 0 0 3 7 (98063949202180) false).map Grid.toRows)
private def box27686_30_gram3107_left : Option (Grid 12) := box27686_30_gram3107_leftRows.map Grid.ofRows
private theorem box27686_30_gram3107_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3107_run32 0 0 3 7 (98063949202180) false = box27686_30_gram3107_left := by decide +kernel

private def box27686_30_gram3107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3107_run32 0 0 3 7 (98063949202180) true).map Grid.toRows)
private def box27686_30_gram3107_right : Option (Grid 12) := box27686_30_gram3107_rightRows.map Grid.ofRows
private theorem box27686_30_gram3107_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3107_run32 0 0 3 7 (98063949202180) true = box27686_30_gram3107_right := by decide +kernel

private def box27686_30_gram3108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3107_left.bind (run row27686Orientation.signs 32 0xa283a273a382a372a27182612130321086b996b821a798b661a582a38673a2738273a372a67196716371a2717621632198a0a94097402130321021a761a587a3a273a0738073a3727032a671a2714031762132a02130321032a721a761a587a3a2739753a072a671a3714371327170317621))).map Grid.toRows)
private def box27686_30_gram3108_run0 : Option (Grid 12) := box27686_30_gram3108_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3108_run0_eq : (box27686_30_gram3107_left.bind (run row27686Orientation.signs 32 0xa283a273a382a372a27182612130321086b996b821a798b661a582a38673a2738273a372a67196716371a2717621632198a0a94097402130321021a761a587a3a273a0738073a3727032a671a2714031762132a02130321032a721a761a587a3a2739753a072a671a3714371327170317621)) = box27686_30_gram3108_run0 := by decide +kernel

private def box27686_30_gram3108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3108_run0.bind (run row27686Orientation.signs 25 0xa283a273a382a372a27182612130321086b996b821a798b661a582a38673a2738273a372a67196716371a2717621632198a0))).map Grid.toRows)
private def box27686_30_gram3108_run32 : Option (Grid 12) := box27686_30_gram3108_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3108_run32_eq : (box27686_30_gram3108_run0.bind (run row27686Orientation.signs 25 0xa283a273a382a372a27182612130321086b996b821a798b661a582a38673a2738273a372a67196716371a2717621632198a0)) = box27686_30_gram3108_run32 := by decide +kernel

private theorem box27686_30_gram3108_run : box27686_30_gram3107_left.bind (run row27686Orientation.signs 57 0xa283a273a382a372a27182612130321086b996b821a798b661a582a38673a2738273a372a67196716371a2717621632198a0a94097402130321021a761a587a3a273a0738073a3727032a671a2714031762132a02130321032a721a761a587a3a2739753a072a671a3714371327170317621) = box27686_30_gram3108_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xa283a273a382a372a27182612130321086b996b821a798b661a582a38673a2738273a372a67196716371a2717621632198a0a94097402130321021a761a587a3a273a0738073a3727032a671a2714031762132a02130321032a721a761a587a3a2739753a072a671a3714371327170317621 box27686_30_gram3108_run0_eq (box27686_30_gram3108_run32_eq)

def box27686_30_gram3108 : Tree 12 := .close 57 0xa283a273a382a372a27182612130321086b996b821a798b661a582a38673a2738273a372a67196716371a2717621632198a0a94097402130321021a761a587a3a273a0738073a3727032a671a2714031762132a02130321032a721a761a587a3a2739753a072a671a3714371327170317621
private theorem box27686_30_gram3108_checked : box27686_30_gram3108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3107_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3108_run (by decide +kernel)

private def box27686_30_gram3109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3107_right.bind (run row27686Orientation.signs 13 0x10a3a372a2712130321021a7a273a372a2713271213032a7a371))).map Grid.toRows)
private def box27686_30_gram3109_run0 : Option (Grid 12) := box27686_30_gram3109_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3109_run0_eq : (box27686_30_gram3107_right.bind (run row27686Orientation.signs 13 0x10a3a372a2712130321021a7a273a372a2713271213032a7a371)) = box27686_30_gram3109_run0 := by decide +kernel

private theorem box27686_30_gram3109_run : box27686_30_gram3107_right.bind (run row27686Orientation.signs 13 0x10a3a372a2712130321021a7a273a372a2713271213032a7a371) = box27686_30_gram3109_run0 :=
  box27686_30_gram3109_run0_eq

def box27686_30_gram3109 : Tree 12 := .close 13 0x10a3a372a2712130321021a7a273a372a2713271213032a7a371
private theorem box27686_30_gram3109_checked : box27686_30_gram3109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3107_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3109_run (by decide +kernel)

def box27686_30_gram3107 : Tree 12 := .split 38 0x61a5a67176216175762161a5a62121a761a5a6216152a2715271213021a7a271327021a776a270a26372a271a051954150312130527354715371327032a79143504375a1a471a37143717031 3 7 (98063949202180) box27686_30_gram3108 box27686_30_gram3109
private theorem box27686_30_gram3107_checked : box27686_30_gram3107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3106_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3107_run box27686_30_gram3107_left_eq box27686_30_gram3107_right_eq box27686_30_gram3108_checked box27686_30_gram3109_checked

private def box27686_30_gram3110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3106_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_30_gram3110_run0 : Option (Grid 12) := box27686_30_gram3110_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3110_run0_eq : (box27686_30_gram3106_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271)) = box27686_30_gram3110_run0 := by decide +kernel

private theorem box27686_30_gram3110_run : box27686_30_gram3106_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271) = box27686_30_gram3110_run0 :=
  box27686_30_gram3110_run0_eq

def box27686_30_gram3110 : Tree 12 := .close 9 0x321021a7a2712130321032a721a7a371a271
private theorem box27686_30_gram3110_checked : box27686_30_gram3110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3106_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3110_run (by decide +kernel)

def box27686_30_gram3106 : Tree 12 := .split 7 0x2130327043a732a7a273a471a371 1 7 (-40828986136859) box27686_30_gram3107 box27686_30_gram3110
private theorem box27686_30_gram3106_checked : box27686_30_gram3106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3096_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3106_run box27686_30_gram3106_left_eq box27686_30_gram3106_right_eq box27686_30_gram3107_checked box27686_30_gram3110_checked

def box27686_30_gram3096 : Tree 12 := .split 1 0x7031 1 10 (130922616308685) box27686_30_gram3097 box27686_30_gram3106
private theorem box27686_30_gram3096_checked : box27686_30_gram3096.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3095_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3096_run box27686_30_gram3096_left_eq box27686_30_gram3096_right_eq box27686_30_gram3097_checked box27686_30_gram3106_checked

private def box27686_30_gram3111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3095_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031))).map Grid.toRows)
private def box27686_30_gram3111_run0 : Option (Grid 12) := box27686_30_gram3111_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3111_run0_eq : (box27686_30_gram3095_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031)) = box27686_30_gram3111_run0 := by decide +kernel

private theorem box27686_30_gram3111_run : box27686_30_gram3095_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031) = box27686_30_gram3111_run0 :=
  box27686_30_gram3111_run0_eq

private def box27686_30_gram3111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3111_run0 0 0 1 10 (130922616308685) false).map Grid.toRows)
private def box27686_30_gram3111_left : Option (Grid 12) := box27686_30_gram3111_leftRows.map Grid.ofRows
private theorem box27686_30_gram3111_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3111_run0 0 0 1 10 (130922616308685) false = box27686_30_gram3111_left := by decide +kernel

private def box27686_30_gram3111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3111_run0 0 0 1 10 (130922616308685) true).map Grid.toRows)
private def box27686_30_gram3111_right : Option (Grid 12) := box27686_30_gram3111_rightRows.map Grid.ofRows
private theorem box27686_30_gram3111_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3111_run0 0 0 1 10 (130922616308685) true = box27686_30_gram3111_right := by decide +kernel

private theorem box27686_30_gram3112_run : box27686_30_gram3111_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram3111_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram3111_left

private def box27686_30_gram3112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3111_left 0 0 1 7 (-40828986136859) false).map Grid.toRows)
private def box27686_30_gram3112_left : Option (Grid 12) := box27686_30_gram3112_leftRows.map Grid.ofRows
private theorem box27686_30_gram3112_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3111_left 0 0 1 7 (-40828986136859) false = box27686_30_gram3112_left := by decide +kernel

private def box27686_30_gram3112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3111_left 0 0 1 7 (-40828986136859) true).map Grid.toRows)
private def box27686_30_gram3112_right : Option (Grid 12) := box27686_30_gram3112_rightRows.map Grid.ofRows
private theorem box27686_30_gram3112_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3111_left 0 0 1 7 (-40828986136859) true = box27686_30_gram3112_right := by decide +kernel

private def box27686_30_gram3113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3112_left.bind (run row27686Orientation.signs 13 0x602121305471a051327043a732a7507375a1a471a37197317031))).map Grid.toRows)
private def box27686_30_gram3113_run0 : Option (Grid 12) := box27686_30_gram3113_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3113_run0_eq : (box27686_30_gram3112_left.bind (run row27686Orientation.signs 13 0x602121305471a051327043a732a7507375a1a471a37197317031)) = box27686_30_gram3113_run0 := by decide +kernel

private theorem box27686_30_gram3113_run : box27686_30_gram3112_left.bind (run row27686Orientation.signs 13 0x602121305471a051327043a732a7507375a1a471a37197317031) = box27686_30_gram3113_run0 :=
  box27686_30_gram3113_run0_eq

private def box27686_30_gram3113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3113_run0 0 0 3 7 (109795548201526) false).map Grid.toRows)
private def box27686_30_gram3113_left : Option (Grid 12) := box27686_30_gram3113_leftRows.map Grid.ofRows
private theorem box27686_30_gram3113_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3113_run0 0 0 3 7 (109795548201526) false = box27686_30_gram3113_left := by decide +kernel

private def box27686_30_gram3113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3113_run0 0 0 3 7 (109795548201526) true).map Grid.toRows)
private def box27686_30_gram3113_right : Option (Grid 12) := box27686_30_gram3113_rightRows.map Grid.ofRows
private theorem box27686_30_gram3113_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3113_run0 0 0 3 7 (109795548201526) true = box27686_30_gram3113_right := by decide +kernel

private def box27686_30_gram3114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3113_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762186b996b8967561758621762182a0984061759571a271762184a0974021308273807376536352615252a1403132702130632084a743a732a787a35273a0739143a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram3114_run0 : Option (Grid 12) := box27686_30_gram3114_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3114_run0_eq : (box27686_30_gram3113_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762186b996b8967561758621762182a0984061759571a271762184a0974021308273807376536352615252a1403132702130632084a743a732a787a35273a0739143a0726072a3715371437170313270)) = box27686_30_gram3114_run0 := by decide +kernel

private def box27686_30_gram3114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3114_run0.bind (run row27686Orientation.signs 13 0x86b996b898b696718671762186b996b8967561758621762182a0))).map Grid.toRows)
private def box27686_30_gram3114_run32 : Option (Grid 12) := box27686_30_gram3114_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3114_run32_eq : (box27686_30_gram3114_run0.bind (run row27686Orientation.signs 13 0x86b996b898b696718671762186b996b8967561758621762182a0)) = box27686_30_gram3114_run32 := by decide +kernel

private theorem box27686_30_gram3114_run : box27686_30_gram3113_left.bind (run row27686Orientation.signs 45 0x86b996b898b696718671762186b996b8967561758621762182a0984061759571a271762184a0974021308273807376536352615252a1403132702130632084a743a732a787a35273a0739143a0726072a3715371437170313270) = box27686_30_gram3114_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x86b996b898b696718671762186b996b8967561758621762182a0984061759571a271762184a0974021308273807376536352615252a1403132702130632084a743a732a787a35273a0739143a0726072a3715371437170313270 box27686_30_gram3114_run0_eq (box27686_30_gram3114_run32_eq)

def box27686_30_gram3114 : Tree 12 := .close 45 0x86b996b898b696718671762186b996b8967561758621762182a0984061759571a271762184a0974021308273807376536352615252a1403132702130632084a743a732a787a35273a0739143a0726072a3715371437170313270
private theorem box27686_30_gram3114_checked : box27686_30_gram3114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3113_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3114_run (by decide +kernel)

private def box27686_30_gram3115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3113_right.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b898b661a5a67196718621762182a09840213061758273a2713271762184a021308073975376539043615252a1527195415431403132702130632084a732a787a3a0739143a371537143717031))).map Grid.toRows)
private def box27686_30_gram3115_run0 : Option (Grid 12) := box27686_30_gram3115_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3115_run0_eq : (box27686_30_gram3113_right.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b898b661a5a67196718621762182a09840213061758273a2713271762184a021308073975376539043615252a1527195415431403132702130632084a732a787a3a0739143a371537143717031)) = box27686_30_gram3115_run0 := by decide +kernel

private def box27686_30_gram3115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3115_run0.bind (run row27686Orientation.signs 12 0x108381a280a2826186b996b898b661a5a671967186217621))).map Grid.toRows)
private def box27686_30_gram3115_run32 : Option (Grid 12) := box27686_30_gram3115_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3115_run32_eq : (box27686_30_gram3115_run0.bind (run row27686Orientation.signs 12 0x108381a280a2826186b996b898b661a5a671967186217621)) = box27686_30_gram3115_run32 := by decide +kernel

private theorem box27686_30_gram3115_run : box27686_30_gram3113_right.bind (run row27686Orientation.signs 44 0x108381a280a2826186b996b898b661a5a67196718621762182a09840213061758273a2713271762184a021308073975376539043615252a1527195415431403132702130632084a732a787a3a0739143a371537143717031) = box27686_30_gram3115_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x108381a280a2826186b996b898b661a5a67196718621762182a09840213061758273a2713271762184a021308073975376539043615252a1527195415431403132702130632084a732a787a3a0739143a371537143717031 box27686_30_gram3115_run0_eq (box27686_30_gram3115_run32_eq)

def box27686_30_gram3115 : Tree 12 := .close 44 0x108381a280a2826186b996b898b661a5a67196718621762182a09840213061758273a2713271762184a021308073975376539043615252a1527195415431403132702130632084a732a787a3a0739143a371537143717031
private theorem box27686_30_gram3115_checked : box27686_30_gram3115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3113_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3115_run (by decide +kernel)

def box27686_30_gram3113 : Tree 12 := .split 13 0x602121305471a051327043a732a7507375a1a471a37197317031 3 7 (109795548201526) box27686_30_gram3114 box27686_30_gram3115
private theorem box27686_30_gram3113_checked : box27686_30_gram3113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3112_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3113_run box27686_30_gram3113_left_eq box27686_30_gram3113_right_eq box27686_30_gram3114_checked box27686_30_gram3115_checked

private def box27686_30_gram3116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3112_right.bind (run row27686Orientation.signs 15 0x321032a721a7a271a3212130321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_30_gram3116_run0 : Option (Grid 12) := box27686_30_gram3116_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3116_run0_eq : (box27686_30_gram3112_right.bind (run row27686Orientation.signs 15 0x321032a721a7a271a3212130321021a7a2712130321032a721a7a371a271)) = box27686_30_gram3116_run0 := by decide +kernel

private theorem box27686_30_gram3116_run : box27686_30_gram3112_right.bind (run row27686Orientation.signs 15 0x321032a721a7a271a3212130321021a7a2712130321032a721a7a371a271) = box27686_30_gram3116_run0 :=
  box27686_30_gram3116_run0_eq

def box27686_30_gram3116 : Tree 12 := .close 15 0x321032a721a7a271a3212130321021a7a2712130321032a721a7a371a271
private theorem box27686_30_gram3116_checked : box27686_30_gram3116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3112_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3116_run (by decide +kernel)

def box27686_30_gram3112 : Tree 12 := .split 0 0x0 1 7 (-40828986136859) box27686_30_gram3113 box27686_30_gram3116
private theorem box27686_30_gram3112_checked : box27686_30_gram3112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3111_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3112_run box27686_30_gram3112_left_eq box27686_30_gram3112_right_eq box27686_30_gram3113_checked box27686_30_gram3116_checked

private def box27686_30_gram3117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3111_right.bind (run row27686Orientation.signs 7 0x2130321021303210213032a7a371))).map Grid.toRows)
private def box27686_30_gram3117_run0 : Option (Grid 12) := box27686_30_gram3117_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3117_run0_eq : (box27686_30_gram3111_right.bind (run row27686Orientation.signs 7 0x2130321021303210213032a7a371)) = box27686_30_gram3117_run0 := by decide +kernel

private theorem box27686_30_gram3117_run : box27686_30_gram3111_right.bind (run row27686Orientation.signs 7 0x2130321021303210213032a7a371) = box27686_30_gram3117_run0 :=
  box27686_30_gram3117_run0_eq

private def box27686_30_gram3117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3117_run0 0 0 1 7 (-40828986136859) false).map Grid.toRows)
private def box27686_30_gram3117_left : Option (Grid 12) := box27686_30_gram3117_leftRows.map Grid.ofRows
private theorem box27686_30_gram3117_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3117_run0 0 0 1 7 (-40828986136859) false = box27686_30_gram3117_left := by decide +kernel

private def box27686_30_gram3117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3117_run0 0 0 1 7 (-40828986136859) true).map Grid.toRows)
private def box27686_30_gram3117_right : Option (Grid 12) := box27686_30_gram3117_rightRows.map Grid.ofRows
private theorem box27686_30_gram3117_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3117_run0 0 0 1 7 (-40828986136859) true = box27686_30_gram3117_right := by decide +kernel

private def box27686_30_gram3118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3117_left.bind (run row27686Orientation.signs 13 0x10a3a372a2712130321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_30_gram3118_run0 : Option (Grid 12) := box27686_30_gram3118_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3118_run0_eq : (box27686_30_gram3117_left.bind (run row27686Orientation.signs 13 0x10a3a372a2712130321021a7a2712130321032a721a7a371a271)) = box27686_30_gram3118_run0 := by decide +kernel

private theorem box27686_30_gram3118_run : box27686_30_gram3117_left.bind (run row27686Orientation.signs 13 0x10a3a372a2712130321021a7a2712130321032a721a7a371a271) = box27686_30_gram3118_run0 :=
  box27686_30_gram3118_run0_eq

def box27686_30_gram3118 : Tree 12 := .close 13 0x10a3a372a2712130321021a7a2712130321032a721a7a371a271
private theorem box27686_30_gram3118_checked : box27686_30_gram3118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3117_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3118_run (by decide +kernel)

private def box27686_30_gram3119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3117_right.bind (run row27686Orientation.signs 5 0x321032a721a7a371a271))).map Grid.toRows)
private def box27686_30_gram3119_run0 : Option (Grid 12) := box27686_30_gram3119_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3119_run0_eq : (box27686_30_gram3117_right.bind (run row27686Orientation.signs 5 0x321032a721a7a371a271)) = box27686_30_gram3119_run0 := by decide +kernel

private theorem box27686_30_gram3119_run : box27686_30_gram3117_right.bind (run row27686Orientation.signs 5 0x321032a721a7a371a271) = box27686_30_gram3119_run0 :=
  box27686_30_gram3119_run0_eq

def box27686_30_gram3119 : Tree 12 := .close 5 0x321032a721a7a371a271
private theorem box27686_30_gram3119_checked : box27686_30_gram3119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3117_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3119_run (by decide +kernel)

def box27686_30_gram3117 : Tree 12 := .split 7 0x2130321021303210213032a7a371 1 7 (-40828986136859) box27686_30_gram3118 box27686_30_gram3119
private theorem box27686_30_gram3117_checked : box27686_30_gram3117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3111_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3117_run box27686_30_gram3117_left_eq box27686_30_gram3117_right_eq box27686_30_gram3118_checked box27686_30_gram3119_checked

def box27686_30_gram3111 : Tree 12 := .split 6 0x2130327032a7a273a3717031 1 10 (130922616308685) box27686_30_gram3112 box27686_30_gram3117
private theorem box27686_30_gram3111_checked : box27686_30_gram3111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3095_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3111_run box27686_30_gram3111_left_eq box27686_30_gram3111_right_eq box27686_30_gram3112_checked box27686_30_gram3117_checked

def box27686_30_gram3095 : Tree 12 := .split 0 0x0 3 7 (103929748701853) box27686_30_gram3096 box27686_30_gram3111
theorem box27686_30_gram3095_checked : box27686_30_gram3095.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3065_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3095_run box27686_30_gram3095_left_eq box27686_30_gram3095_right_eq box27686_30_gram3096_checked box27686_30_gram3111_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
